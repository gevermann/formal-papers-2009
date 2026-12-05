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
public import Papers.arxiv_0908_3416.TaylorDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Central-Ray Identities and Uniform Coefficient Bounds

Central-ray derivative identities and uniform $C_b^k$ bounds for the Taylor expansion
coefficients, inverse central-ray map `m = X⁻¹`, and leading error coefficients $\bar{C}$ and
$C^*$ in Section 4.1 of Motamed and Runborg (2010).

## Main declarations

* `Papers.«arxiv-0908.3416».rTilde_one_eq_zero`,
  `Papers.«arxiv-0908.3416».rTilde_two_im_eq`,
  `Papers.«arxiv-0908.3416».pTilde_zero_deriv_add_pTilde_one_eq_zero`:
  central-ray derivative identities along `s = m x`.
* `Papers.«arxiv-0908.3416».bounded_iteratedDeriv_inv_symm`,
  `Papers.«arxiv-0908.3416».bounded_iteratedDeriv_aTilde`,
  `Papers.«arxiv-0908.3416».bounded_iteratedDeriv_pTilde`,
  `Papers.«arxiv-0908.3416».bounded_bTilde`,
  `Papers.«arxiv-0908.3416».bounded_rTilde`,
  `Papers.«arxiv-0908.3416».bounded_coeffA1`,
  `Papers.«arxiv-0908.3416».bounded_coeffA2`,
  `Papers.«arxiv-0908.3416».bounded_coeffB1`,
  `Papers.«arxiv-0908.3416».bounded_coeffB2`,
  `Papers.«arxiv-0908.3416».bounded_coeffC1`,
  `Papers.«arxiv-0908.3416».bounded_coeffC2`:
  uniform central-ray derivative and coefficient bounds.
* `Papers.«arxiv-0908.3416».norm_cBar_le`,
  `Papers.«arxiv-0908.3416».cBar_div_cexp_omega_indep`,
  `Papers.«arxiv-0908.3416».norm_cStar_le`,
  `Papers.«arxiv-0908.3416».cStar_div_cexp_omega_indep`:
  uniform bounds and $\omega$-factorization of $\bar{C}$ and $C^*$.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1):
  * Central-ray identities for $\tilde{r}_1, \tilde{r}_2, \tilde{p}_0, \tilde{p}_1$.
  * Eqs. (37) and (39): uniform bounds and $\omega$-factorization.

## Formalization notes

* In `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1, Eq. (37)),
  $\bar{C}(x)$ carries the factor $\exp(i \omega \phi(x, m(x)))$; it is
  $\exp(-i \omega \phi(x, m(x))) \bar{C}(x)$ and $\|\bar{C}(x)\|$ that are independent of $\omega$
  and $h$.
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

private lemma norm_iteratedFDeriv_iteratedFDeriv_eq {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (j r : ℕ) (F : E → G) (p : E) :
    ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ j F) p‖ = ‖iteratedFDeriv ℝ (r + j) F p‖ := by
  induction j generalizing G F with
  | zero =>
    have heq : iteratedFDeriv ℝ 0 F =
        (continuousMultilinearCurryFin0 ℝ E G).symm ∘ F := by
      ext x m
      simp
    rw [heq, (continuousMultilinearCurryFin0 ℝ E G).symm.norm_iteratedFDeriv_comp_left,
      add_zero]
  | succ j ih =>
    have heq : iteratedFDeriv ℝ (j + 1) F =
        (continuousMultilinearCurryRightEquiv' ℝ j E G).symm ∘
          iteratedFDeriv ℝ j (fderiv ℝ F) := by
      ext x m
      simp [iteratedFDeriv_succ_eq_comp_right]
    rw [heq, (continuousMultilinearCurryRightEquiv' ℝ j E G).symm.norm_iteratedFDeriv_comp_left,
      ih (fderiv ℝ F), norm_iteratedFDeriv_fderiv, show r + (j + 1) = r + j + 1 by omega]

private def fstSliceEval (j : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ L (fun _ ↦ (1, 0))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun L ↦ by simpa [Prod.norm_def] using L.le_opNorm (fun _ ↦ ((1 : ℝ), (0 : ℝ))))

private lemma norm_fstSliceEval_le (j : ℕ) : ‖fstSliceEval j‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma iteratedDeriv_fst_slice_eq {n : ℕ} {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (n : ℕ) F) :
    ∀ j : ℕ, j ≤ n → ∀ x y : ℝ,
      iteratedDeriv j (fun u ↦ F (u, y)) x = iteratedFDeriv ℝ j F (x, y) (fun _ ↦ (1, 0)) := by
  intro j
  induction j with
  | zero =>
    intro _ x y
    simp [iteratedDeriv_zero]
  | succ j ih =>
    intro hj x y
    have hj_n : j ≤ n := Nat.le_of_succ_le hj
    have hfn : (iteratedDeriv j fun v ↦ F (v, y)) =
        fun u ↦ iteratedFDeriv ℝ j F (u, y) (fun _ ↦ (1, 0)) := funext fun u ↦ ih hj_n u y
    rw [iteratedDeriv_succ, hfn]
    have hcd_iter : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ j F) := by
      have hcd1 : ContDiff ℝ ((n - j : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ j F) :=
        hF.iteratedFDeriv_right (by exact_mod_cast (by omega : (n - j) + j ≤ n))
      exact hcd1.of_le (by exact_mod_cast (by omega : 1 ≤ n - j))
    have hfd : HasFDerivAt (iteratedFDeriv ℝ j F)
        (fderiv ℝ (iteratedFDeriv ℝ j F) (x, y)) (x, y) :=
      ((hcd_iter.differentiable one_ne_zero) (x, y)).hasFDerivAt
    have hcurve : HasDerivAt (fun u : ℝ ↦ (u, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hcomp := hfd.comp_hasDerivAt x hcurve
    have hev := ((fstSliceEval j).hasFDerivAt.comp_hasDerivAt x hcomp).deriv
    change deriv (fun u ↦ iteratedFDeriv ℝ j F (u, y) (fun _ ↦ (1, 0))) x = _ at hev
    rw [hev]
    change (fderiv ℝ (iteratedFDeriv ℝ j F) (x, y) ((1 : ℝ), (0 : ℝ))) (fun _ ↦ (1, 0)) = _
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- Norm bound on the first-slot `iteratedDeriv j (fun u ↦ F (u, y)) x` by
`‖iteratedFDeriv ℝ j F (x, y)‖`. -/
theorem norm_iteratedDeriv_fst_slice_le {n : ℕ} {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (n : ℕ) F) {j : ℕ} (hj : j ≤ n) (x y : ℝ) :
    ‖iteratedDeriv j (fun u ↦ F (u, y)) x‖ ≤ ‖iteratedFDeriv ℝ j F (x, y)‖ := by
  rw [iteratedDeriv_fst_slice_eq hF j hj x y]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hnorm : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  simp [hnorm]

/-- Smoothness of `(x, y) ↦ iteratedDeriv j (fun u ↦ F (u, y)) x` of order `k` when `j + k ≤ n`. -/
theorem contDiff_iteratedDeriv_fst_slice {n k j : ℕ} {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (n : ℕ) F) (hjk : j + k ≤ n) :
    ContDiff ℝ (k : ℕ) (fun p : ℝ × ℝ ↦ iteratedDeriv j (fun u ↦ F (u, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv j (fun u ↦ F (u, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ j F p (fun _ ↦ (1, 0)) := by
    ext ⟨x, y⟩
    exact iteratedDeriv_fst_slice_eq hF j (by omega) x y
  rw [heq]
  have hcd_iter : ContDiff ℝ (k : ℕ) (iteratedFDeriv ℝ j F) := by
    have hcd1 : ContDiff ℝ ((n - j : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ j F) :=
      hF.iteratedFDeriv_right (by exact_mod_cast (by omega : (n - j) + j ≤ n))
    exact hcd1.of_le (by exact_mod_cast (by omega : k ≤ n - j))
  exact (fstSliceEval j).contDiff.comp hcd_iter

private lemma norm_iteratedFDeriv_fst_slice_eval_le {n j r : ℕ} {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (n : ℕ) F) (hjr : j + r ≤ n) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ r (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun u ↦ F (u, q.2)) q.1) p‖ ≤
      ‖iteratedFDeriv ℝ (j + r) F p‖ := by
  have heq : (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun u ↦ F (u, q.2)) q.1) =
      fun q : ℝ × ℝ ↦ iteratedFDeriv ℝ j F q (fun _ ↦ (1, 0)) := by
    ext ⟨x, y⟩
    exact iteratedDeriv_fst_slice_eq hF j (by omega) x y
  rw [heq]
  have hcd_iter : ContDiff ℝ (r : ℕ) (iteratedFDeriv ℝ j F) := by
    have hcd1 : ContDiff ℝ ((n - j : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ j F) :=
      hF.iteratedFDeriv_right (by exact_mod_cast (by omega : (n - j) + j ≤ n))
    exact hcd1.of_le (by exact_mod_cast (by omega : r ≤ n - j))
  have hcomp := (fstSliceEval j).norm_iteratedFDeriv_comp_left hcd_iter.contDiffAt le_rfl (x := p)
  rw [norm_iteratedFDeriv_iteratedFDeriv_eq] at hcomp
  rw [show r + j = j + r by omega] at hcomp
  exact hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_fstSliceEval_le j))

private lemma norm_iteratedFDeriv_graph_le {k : ℕ} {m : ℝ → ℝ}
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    {D : ℝ} (hD1 : 1 ≤ D) (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ x : ℝ, |iteratedDeriv i m x| ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (fun u : ℝ ↦ (u, m u)) x‖ ≤ D ^ i := by
  let inlI : ℝ →ₗᵢ[ℝ] ℝ × ℝ :=
    { toLinearMap := (ContinuousLinearMap.inl ℝ ℝ ℝ : ℝ →L[ℝ] ℝ × ℝ).toLinearMap
      norm_map' := fun v ↦ by simp [Prod.norm_def] }
  let inrI : ℝ →ₗᵢ[ℝ] ℝ × ℝ :=
    { toLinearMap := (ContinuousLinearMap.inr ℝ ℝ ℝ : ℝ →L[ℝ] ℝ × ℝ).toLinearMap
      norm_map' := fun v ↦ by simp [Prod.norm_def] }
  have hcm : ContDiff ℝ (i : ℕ) m := hm_cd.of_le (by exact_mod_cast hik)
  cases i with
  | zero => omega
  | succ i' =>
    cases i' with
    | zero =>
      rw [norm_iteratedFDeriv_one]
      have hd : HasFDerivAt (fun u : ℝ ↦ (u, m u))
          ((ContinuousLinearMap.id ℝ ℝ).prod (fderiv ℝ m x)) x :=
        (hasFDerivAt_id x).prodMk ((hcm.differentiable one_ne_zero x).hasFDerivAt)
      rw [hd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
        Prod.norm_def, Real.norm_eq_abs]
      have hm1 : |v| ≤ D * |v| := le_mul_of_one_le_left (abs_nonneg v) hD1
      have hm2 : |v| * |deriv m x| ≤ D * |v| := by
        have hdm : |deriv m x| ≤ D := by
          simpa [iteratedDeriv_one] using hm_bd 1 le_rfl hik x
        calc |v| * |deriv m x| ≤ |v| * D := mul_le_mul_of_nonneg_left hdm (abs_nonneg v)
          _ = D * |v| := mul_comm _ _
      simpa [pow_one, max_le_iff] using ⟨hm1, hm2⟩
    | succ i'' =>
      have heq : (fun u : ℝ ↦ (u, m u)) =
          (fun u : ℝ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ u) + fun u : ℝ ↦ inrI (m u) := by
        ext u <;> simp [inrI]
      rw [heq]
      have hadd := iteratedFDeriv_add (i := i'' + 2)
        ((ContinuousLinearMap.inl ℝ ℝ ℝ).contDiff.of_le le_top)
        ((inrI.contDiff.comp hcm).of_le le_rfl)
      have hzero : iteratedFDeriv ℝ (i'' + 2) (ContinuousLinearMap.inl ℝ ℝ ℝ) x = 0 := by
        rw [← norm_eq_zero, show (i'' + 2 : ℕ) = (i'' + 1) + 1 from rfl,
          ← norm_iteratedFDeriv_fderiv]
        have hf : fderiv ℝ (ContinuousLinearMap.inl ℝ ℝ ℝ) =
            fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ :=
          funext fun _ ↦ (ContinuousLinearMap.inl ℝ ℝ ℝ).fderiv
        rw [hf, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
      have hadd' : iteratedFDeriv ℝ (i'' + 2) (fun u : ℝ ↦ (u, m u)) x =
          iteratedFDeriv ℝ (i'' + 2) (ContinuousLinearMap.inl ℝ ℝ ℝ) x +
            iteratedFDeriv ℝ (i'' + 2) (inrI ∘ m) x := by
        rw [heq]
        exact congrFun hadd x
      rw [show i'' + 1 + 1 = i'' + 2 from rfl, ← heq, hadd', hzero, zero_add]
      rw [inrI.norm_iteratedFDeriv_comp_left hcm.contDiffAt le_rfl (x := x),
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (hm_bd (i'' + 2) (by omega) hik x).trans (le_self_pow₀ hD1 (by omega))

private lemma bounded_iteratedDeriv_comp_graph {k : ℕ} {G : ℝ × ℝ → ℂ} {m : ℝ → ℝ}
    (hG : ContDiff ℝ (k : ℕ) G) (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hG_bd : ∀ i ≤ k, ∃ Bg : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ i G (x, m x)‖ ≤ Bg)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ContDiff ℝ (k : ℕ) (fun x ↦ G (x, m x)) ∧
      ∀ r ≤ k, ∃ B : ℝ, ∀ x : ℝ, ‖iteratedDeriv r (fun u ↦ G (u, m u)) x‖ ≤ B := by
  refine ⟨hG.comp (contDiff_id.prodMk hm_cd), fun r hr ↦ ?_⟩
  choose Bg hBg using fun i : Fin (k + 1) ↦ hG_bd i.1 (Nat.lt_succ_iff.1 i.2)
  have hm_bd' : ∀ i : Fin (k + 1), ∃ Bm : ℝ, ∀ x : ℝ, 1 ≤ i.1 → |iteratedDeriv i.1 m x| ≤ Bm :=
    fun i ↦ if hi : 1 ≤ i.1 then
      let ⟨B, hB⟩ := hm_bd i.1 hi (Nat.lt_succ_iff.1 i.2)
      ⟨B, fun x _ ↦ hB x⟩
    else ⟨0, fun _ hi' ↦ absurd hi' hi⟩
  choose Bm hBm using hm_bd'
  let C : ℝ := ∑ i : Fin (k + 1), max (Bg i) 0
  let D : ℝ := max 1 (∑ i : Fin (k + 1), max (Bm i) 0)
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨(Nat.factorial r : ℝ) * C * D ^ r, fun x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedFDeriv ℝ r (G ∘ fun u : ℝ ↦ (u, m u)) x‖ ≤ _
  refine norm_iteratedFDeriv_comp_le hG (contDiff_id.prodMk hm_cd) (by exact_mod_cast hr) x ?_ ?_
  · intro i hi
    have hik : i < k + 1 := Nat.lt_succ_of_le (hi.trans hr)
    refine (hBg ⟨i, hik⟩ x).trans ((le_max_left (Bg ⟨i, hik⟩) 0).trans ?_)
    exact Finset.single_le_sum (fun j : Fin (k + 1) ↦ fun _ ↦ le_max_right (Bg j) 0)
      (Finset.mem_univ (⟨i, hik⟩ : Fin (k + 1)))
  · intro i hi1 hir
    refine norm_iteratedFDeriv_graph_le hm_cd hD1 (fun j hj1 hjk u ↦ ?_) hi1 (hir.trans hr) x
    have hjk' : j < k + 1 := Nat.lt_succ_of_le hjk
    refine (hBm ⟨j, hjk'⟩ u hj1).trans ((le_max_left (Bm ⟨j, hjk'⟩) 0).trans ?_)
    refine (Finset.single_le_sum (fun l _ ↦ le_max_right (Bm l) 0)
      (Finset.mem_univ ⟨j, hjk'⟩)).trans (le_max_right _ _)

/-- Norm bound on the `i`-th Fréchet derivative of `t ↦ (x, m (x + t))`. -/
theorem norm_iteratedFDeriv_snd_shift_le {k : ℕ} {m : ℝ → ℝ}
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    {D : ℝ} (hD1 : 1 ≤ D) (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ u : ℝ, |iteratedDeriv i m u| ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (x z : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ (x, m (x + t))) z‖ ≤ D ^ i := by
  let inrI : ℝ →ₗᵢ[ℝ] ℝ × ℝ :=
    { toLinearMap := (ContinuousLinearMap.inr ℝ ℝ ℝ : ℝ →L[ℝ] ℝ × ℝ).toLinearMap
      norm_map' := fun v ↦ by simp [Prod.norm_def] }
  have heq : (fun t : ℝ ↦ (x, m (x + t))) =
      (fun _ : ℝ ↦ (x, (0 : ℝ))) + (inrI ∘ fun t : ℝ ↦ m (x + t)) := by
    ext t <;> simp [inrI]
  have hconst : iteratedFDeriv ℝ i (fun _ : ℝ ↦ (x, (0 : ℝ))) z = 0 := by
    rw [iteratedFDeriv_const_of_ne (by omega)]
    rfl
  have hm_shift : ContDiff ℝ (i : ℕ) (fun t : ℝ ↦ m (x + t)) :=
    (hm_cd.of_le (by exact_mod_cast hik)).comp (contDiff_const.add contDiff_id)
  have hadd := congrFun (iteratedFDeriv_add (i := i)
    ((contDiff_const (c := (x, (0 : ℝ)))).of_le le_top)
    ((inrI.contDiff.comp hm_shift).of_le le_rfl)) z
  have hadd' : iteratedFDeriv ℝ i (fun t : ℝ ↦ (x, m (x + t))) z =
      iteratedFDeriv ℝ i (fun _ : ℝ ↦ (x, (0 : ℝ))) z +
        iteratedFDeriv ℝ i (inrI ∘ fun t : ℝ ↦ m (x + t)) z := by
    rw [heq]
    exact hadd
  rw [hadd', hconst, zero_add]
  rw [inrI.norm_iteratedFDeriv_comp_left hm_shift.contDiffAt le_rfl (x := z)]
  rw [iteratedFDeriv_comp_add_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact (hm_bd i hi1 hik (x + z)).trans (le_self_pow₀ hD1 (by omega))

/-- Uniform bound on `iteratedDeriv r (fun t ↦ F (x, m (x + t))) z` from derivative bounds on `F`
and `m`. -/
theorem bounded_iteratedDeriv_snd_shift {k : ℕ} {F : ℝ × ℝ → ℂ} {m : ℝ → ℝ}
    (hF : ContDiff ℝ (k : ℕ) F) (hm_cd : ContDiff ℝ (k : ℕ) m)
    {C : ℝ} (hF_bd : ∀ i ≤ k, ∀ x z : ℝ, ‖iteratedFDeriv ℝ i F (x, m (x + z))‖ ≤ C)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ u : ℝ, |iteratedDeriv i m u| ≤ Bm) :
    ∀ r ≤ k, ∃ B : ℝ, ∀ x z : ℝ, ‖iteratedDeriv r (fun t ↦ F (x, m (x + t))) z‖ ≤ B := by
  intro r hr
  have hm_bd' : ∀ i : Fin (k + 1), ∃ Bm : ℝ, ∀ x : ℝ, 1 ≤ i.1 → |iteratedDeriv i.1 m x| ≤ Bm :=
    fun i ↦ if hi : 1 ≤ i.1 then
      let ⟨B, hB⟩ := hm_bd i.1 hi (Nat.lt_succ_iff.1 i.2)
      ⟨B, fun x _ ↦ hB x⟩
    else ⟨0, fun _ hi' ↦ absurd hi' hi⟩
  choose Bm hBm using hm_bd'
  let D : ℝ := max 1 (∑ i : Fin (k + 1), max (Bm i) 0)
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨(Nat.factorial r : ℝ) * C * D ^ r, fun x z ↦ ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedFDeriv ℝ r (F ∘ fun t : ℝ ↦ (x, m (x + t))) z‖ ≤ _
  have hcd_f : ContDiff ℝ (k : ℕ) (fun t : ℝ ↦ (x, m (x + t))) :=
    contDiff_const.prodMk (hm_cd.comp (contDiff_const.add contDiff_id))
  refine norm_iteratedFDeriv_comp_le hF hcd_f (by exact_mod_cast hr) z
    (fun i hi ↦ hF_bd i (hi.trans hr) x z) ?_
  intro i hi1 hir
  refine norm_iteratedFDeriv_snd_shift_le hm_cd hD1 (fun j hj1 hjk u ↦ ?_) hi1 (hir.trans hr) x z
  have hjk' : j < k + 1 := Nat.lt_succ_of_le hjk
  refine (hBm ⟨j, hjk'⟩ u hj1).trans ((le_max_left (Bm ⟨j, hjk'⟩) 0).trans ?_)
  refine (Finset.single_le_sum (fun l _ ↦ le_max_right (Bm l) 0)
    (Finset.mem_univ ⟨j, hjk'⟩)).trans (le_max_right _ _)

/-- Central-ray first $z$-derivative of phase vanishes: $\tilde{r}_1(x) = 0$. -/
theorem rTilde_one_eq_zero {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ}
    (hϕ : ContDiff ℝ (1 : ℕ) ϕ) (hm_cd : ContDiff ℝ (1 : ℕ) m)
    (hm : ∀ x : ℝ, X (m x) = x) (hCR : IsCentralRayPhase ϕ X) (x : ℝ) :
    rTilde ϕ m 1 x = 0 := by
  rw [rTilde_def, iteratedDeriv_one]
  have hϕ_diff : HasFDerivAt ϕ (fderiv ℝ ϕ (x, m x)) (x, m x) :=
    ((hϕ.differentiable one_ne_zero) (x, m x)).hasFDerivAt
  have hϕ_snd : HasDerivAt (fun y : ℝ ↦ ϕ (x, y)) (partialSnd ϕ (x, m x)) (m x) := by
    simpa [partialSnd_eq_of_hasFDerivAt hϕ_diff] using hasDerivAt_snd_of_hasFDerivAt hϕ_diff
  have hm_deriv : HasDerivAt (fun z : ℝ ↦ m (x + z)) (deriv m x) 0 := by
    have hm_d : HasDerivAt m (deriv m x) (x + 0) := by
      simpa only [add_zero] using ((hm_cd.differentiable one_ne_zero) x).hasDerivAt
    have hshift : HasDerivAt (fun z : ℝ ↦ x + z) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) x).fun_add (hasDerivAt_id (0 : ℝ))
    simpa [Function.comp_def] using hm_d.comp (0 : ℝ) hshift
  have hϕ_snd' : HasDerivAt (fun y : ℝ ↦ ϕ (x, y)) (partialSnd ϕ (x, m x)) (m (x + 0)) := by
    simpa only [add_zero] using hϕ_snd
  have hcomp : HasDerivAt (fun z : ℝ ↦ ϕ (x, m (x + z)))
      (deriv m x • partialSnd ϕ (x, m x)) 0 := by
    simpa [Function.comp_def] using hϕ_snd'.scomp (0 : ℝ) hm_deriv
  have hsnd0 : partialSnd ϕ (x, m x) = 0 := by
    simpa [hm x] using (hCR (m x)).2.2
  rw [hcomp.deriv, hsnd0, smul_zero, mul_zero]

/-- Central-ray second $z$-derivative imaginary part identity:
$\mathrm{Im}\,\tilde{r}_2(x) = \mathrm{Im}\,\phi_{xx}(x, m(x)) / 2$. -/
theorem rTilde_two_im_eq {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ}
    (hϕ : ContDiff ℝ (2 : ℕ) ϕ) (hm_cd : ContDiff ℝ (2 : ℕ) m)
    (hm : ∀ x : ℝ, X (m x) = x) (hCR : IsCentralRayPhase ϕ X) (x : ℝ) :
    (rTilde ϕ m 2 x).im = imPhiXX ϕ m x / 2 := by
  have hϕ1 : ContDiff ℝ (1 : ℕ) ϕ := hϕ.of_le (by exact_mod_cast (by omega : 1 ≤ 2))
  have hm1 : ContDiff ℝ (1 : ℕ) m := hm_cd.of_le (by exact_mod_cast (by omega : 1 ≤ 2))
  have h1 : deriv (fun z : ℝ ↦ ϕ (x, m (x + z))) =
      fun z : ℝ ↦ ((deriv m (x + z) : ℝ) : ℂ) * partialSnd ϕ (x, m (x + z)) := by
    ext z
    have hϕ_diff : HasFDerivAt ϕ (fderiv ℝ ϕ (x, m (x + z))) (x, m (x + z)) :=
      ((hϕ1.differentiable one_ne_zero) (x, m (x + z))).hasFDerivAt
    have hϕ_snd : HasDerivAt (fun y : ℝ ↦ ϕ (x, y))
        (partialSnd ϕ (x, m (x + z))) (m (x + z)) := by
      simpa [partialSnd_eq_of_hasFDerivAt hϕ_diff] using hasDerivAt_snd_of_hasFDerivAt hϕ_diff
    have hm_d := ((hm1.differentiable one_ne_zero) (x + z)).hasDerivAt
    have hshift : HasDerivAt (fun t : ℝ ↦ x + t) 1 z := by
      simpa using (hasDerivAt_const z x).fun_add (hasDerivAt_id z)
    have hm_comp : HasDerivAt (fun t : ℝ ↦ m (x + t)) (deriv m (x + z)) z := by
      simpa [Function.comp_def] using hm_d.comp z hshift
    have hcomp := hϕ_snd.scomp z hm_comp
    simpa [Function.comp_def, Complex.real_smul] using hcomp.deriv
  have h2_val : iteratedDeriv 2 (fun z : ℝ ↦ ϕ (x, m (x + z))) 0 =
      ((deriv m x ^ 2 : ℝ) : ℂ) * partialSnd (partialSnd ϕ) (x, m x) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1]
    have hm'_cd : ContDiff ℝ (1 : ℕ) (deriv m) := contDiff_deriv_of_succ hm_cd
    have hm'_d : HasDerivAt (fun z : ℝ ↦ ((deriv m (x + z) : ℝ) : ℂ))
        ((deriv (deriv m) x : ℝ) : ℂ) 0 := by
      have hd : HasDerivAt (deriv m) (deriv (deriv m) x) (x + 0) := by
        simpa only [add_zero] using ((hm'_cd.differentiable one_ne_zero) x).hasDerivAt
      have hshift : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add (hasDerivAt_id (0 : ℝ))
      have hc := hd.comp (0 : ℝ) hshift
      have hc2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hc
      simpa [Function.comp_def] using hc2
    have hps_cd : ContDiffOn ℝ 1 (partialSnd ϕ) univ :=
      contDiffOn_partialSnd
        (show ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) ϕ univ by exact_mod_cast hϕ.contDiffOn)
        isOpen_univ
    have hps_d : HasDerivAt (fun y : ℝ ↦ partialSnd ϕ (x, y))
        (partialSnd (partialSnd ϕ) (x, m x)) (m (x + 0)) := by
      have hd := ((hps_cd.contDiffAt (isOpen_univ.mem_nhds (mem_univ (x, m x)))).differentiableAt
        one_ne_zero).hasFDerivAt
      simpa [partialSnd_eq_of_hasFDerivAt hd, add_zero] using hasDerivAt_snd_of_hasFDerivAt hd
    have hm_d0 : HasDerivAt (fun z : ℝ ↦ m (x + z)) (deriv m x) 0 := by
      have hd : HasDerivAt m (deriv m x) (x + 0) := by
        simpa only [add_zero] using ((hm1.differentiable one_ne_zero) x).hasDerivAt
      have hshift : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add (hasDerivAt_id (0 : ℝ))
      simpa [Function.comp_def] using hd.comp (0 : ℝ) hshift
    have hps_comp : HasDerivAt (fun z : ℝ ↦ partialSnd ϕ (x, m (x + z)))
        ((deriv m x : ℝ) • partialSnd (partialSnd ϕ) (x, m x)) 0 := by
      simpa [Function.comp_def] using hps_d.scomp (0 : ℝ) hm_d0
    have hmul := (hm'_d.fun_mul hps_comp).deriv
    have hsnd0 : partialSnd ϕ (x, m x) = 0 := by simpa [hm x] using (hCR (m x)).2.2
    rw [hmul, add_zero, hsnd0, mul_zero, zero_add, Complex.real_smul]
    push_cast
    ring
  have hsnd_zero : ∀ u : ℝ, partialSnd ϕ (u, m u) = 0 := fun u ↦ by
    simpa [hm u] using (hCR (m u)).2.2
  have hps_cd : ContDiffOn ℝ 1 (partialSnd ϕ) univ :=
    contDiffOn_partialSnd
      (show ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) ϕ univ by exact_mod_cast hϕ.contDiffOn)
      isOpen_univ
  have hm_da : HasDerivAt m (deriv m x) x := ((hm1.differentiable one_ne_zero) x).hasDerivAt
  have hgraph1 := hasDerivAt_comp_graph isOpen_univ hps_cd (mem_univ (x, m x)) hm_da
  have hzero_fun1 : (fun u : ℝ ↦ partialSnd ϕ (u, m u)) = fun _ ↦ (0 : ℂ) := funext hsnd_zero
  rw [hzero_fun1] at hgraph1
  have heq1 : partialFst (partialSnd ϕ) (x, m x) + deriv m x • partialSnd (partialSnd ϕ) (x, m x) =
      0 :=
    hgraph1.unique (hasDerivAt_const x (0 : ℂ))
  have hsymm : partialFst (partialSnd ϕ) (x, m x) = partialSnd (partialFst ϕ) (x, m x) :=
    partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ
      (by exact_mod_cast hϕ.contDiffOn) (mem_univ (x, m x))
  have hpf_cd : ContDiffOn ℝ 1 (partialFst ϕ) univ :=
    contDiffOn_partialFst
      (show ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) ϕ univ by exact_mod_cast hϕ.contDiffOn)
      isOpen_univ
  have hpf_im_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (partialFst ϕ q).im) univ :=
    Complex.imCLM.contDiff.comp_contDiffOn hpf_cd
  have hpf_im_zero : (fun u : ℝ ↦ (partialFst ϕ (u, m u)).im) = fun _ ↦ (0 : ℝ) := funext fun u ↦ by
    simpa [hm u] using (hCR (m u)).2.1
  have hgraph2 := hasDerivAt_comp_graph_real isOpen_univ hpf_im_cd (mem_univ (x, m x)) hm_da
  rw [hpf_im_zero] at hgraph2
  have heq2 : partialFst (fun q : ℝ × ℝ ↦ (partialFst ϕ q).im) (x, m x) +
      partialSnd (fun q : ℝ × ℝ ↦ (partialFst ϕ q).im) (x, m x) * deriv m x = 0 :=
    hgraph2.unique (hasDerivAt_const x (0 : ℝ))
  have hfst_im : partialFst (fun q : ℝ × ℝ ↦ (partialFst ϕ q).im) (x, m x) =
      (partialFst (partialFst ϕ) (x, m x)).im := by
    have hd :=
      (differentiableAt_fst_of_contDiffOn hpf_cd isOpen_univ le_rfl (mem_univ (x, m x))).hasDerivAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv
  have hsnd_im : partialSnd (fun q : ℝ × ℝ ↦ (partialFst ϕ q).im) (x, m x) =
      (partialSnd (partialFst ϕ) (x, m x)).im := by
    have hd :=
      (differentiableAt_snd_of_contDiffOn hpf_cd isOpen_univ le_rfl (mem_univ (x, m x))).hasDerivAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (m x) hd).deriv
  have him_xx : (partialFst (partialFst ϕ) (x, m x)).im = imPhiXX ϕ m x := by
    rw [imPhiXX_def, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rfl
  have heq1_im : (partialSnd (partialFst ϕ) (x, m x)).im +
      deriv m x * (partialSnd (partialSnd ϕ) (x, m x)).im = 0 := by
    have := congrArg Complex.im heq1
    simpa [hsymm, Complex.real_smul] using this
  rw [hfst_im, hsnd_im, him_xx] at heq2
  have hmain : (deriv m x ^ 2) * (partialSnd (partialSnd ϕ) (x, m x)).im = imPhiXX ϕ m x := by
    linear_combination deriv m x * heq1_im - heq2
  rw [rTilde_def, h2_val]
  simp only [Nat.factorial_two, Nat.cast_ofNat, one_div]
  have hhalf : ((2 : ℂ)⁻¹ * (((deriv m x ^ 2 : ℝ) : ℂ) * partialSnd (partialSnd ϕ) (x, m x))).im =
      (deriv m x ^ 2 * (partialSnd (partialSnd ϕ) (x, m x)).im) / 2 := by
    rw [Complex.mul_im]
    simp only [Complex.inv_re, Complex.re_ofNat, Complex.inv_im, Complex.im_ofNat, neg_zero,
      Complex.normSq_ofNat, zero_div, zero_mul, add_zero, Complex.im_ofReal_mul]
    norm_num
    ring
  rw [hhalf, hmain]

/-- Central-ray recurrence $\tilde{p}_0'(x) + \tilde{p}_1(x) = 0$. -/
theorem pTilde_zero_deriv_add_pTilde_one_eq_zero {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ}
    (hϕ : ContDiff ℝ (1 : ℕ) ϕ) (hm_cd : ContDiff ℝ (1 : ℕ) m)
    (hm : ∀ x : ℝ, X (m x) = x) (hCR : IsCentralRayPhase ϕ X) (x : ℝ) :
    deriv (pTilde ϕ m 0) x + pTilde ϕ m 1 x = 0 := by
  have hp0 : pTilde ϕ m 0 = fun u : ℝ ↦ ϕ (u, m u) := by
    ext u
    simp [pTilde_def]
  have hm_da : HasDerivAt m (deriv m x) x := ((hm_cd.differentiable one_ne_zero) x).hasDerivAt
  have hgraph := hasDerivAt_comp_graph isOpen_univ (by exact_mod_cast hϕ.contDiffOn)
    (mem_univ (x, m x)) hm_da
  have hsnd0 : partialSnd ϕ (x, m x) = 0 := by simpa [hm x] using (hCR (m x)).2.2
  rw [hp0, hgraph.deriv, hsnd0, smul_zero, add_zero]
  rw [pTilde_def, iteratedDeriv_one, partialFst_def]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  ring

/-- Uniform bounds on `iteratedDeriv j m` and `c₁X⁻¹ ≤ deriv m x ≤ c₀X⁻¹` for the inverse
`m = X⁻¹` constructed via `contDiffDiffeomorph_of_deriv_bounds`. -/
theorem bounded_iteratedDeriv_inv_symm {X : ℝ → ℝ} {p : ℕ} {c₀ c₁ : ℝ}
    (hA3 : AssumpA3 X c₀ c₁) (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ContDiff ℝ (p + 1 : ℕ) m ∧ (∀ x : ℝ, X (m x) = x) ∧
      (∀ x : ℝ, c₁⁻¹ ≤ deriv m x ∧ deriv m x ≤ c₀⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv j m x| ≤ B) := by
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2
  let m : ℝ → ℝ := e.symm
  have hm_cd : ContDiff ℝ (p + 1 : ℕ) m :=
    contDiff_contDiffDiffeomorph_of_deriv_bounds_symm hA3.1 hX_cd hA3.2
  have hm_inv : ∀ x : ℝ, X (m x) = x := e.apply_symm_apply
  have he_diff : Differentiable ℝ e :=
    hX_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero p)
  have hm_diff : Differentiable ℝ e.symm :=
    hm_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero p)
  have hm_deriv : ∀ x : ℝ, c₁⁻¹ ≤ deriv m x ∧ deriv m x ≤ c₀⁻¹ := fun x ↦ by
    have hd : deriv m x = (deriv X (m x))⁻¹ := by
      simpa [e, m] using deriv_diffeomorph_symm e he_diff hm_diff x
    have hbounds := hA3.2 (m x)
    have hpos : 0 < deriv X (m x) := hA3.1.trans_le hbounds.1
    rw [hd]
    exact ⟨inv_anti₀ hpos hbounds.2, inv_anti₀ hA3.1 hbounds.1⟩
  have hm_bd := bounded_iteratedDeriv_deriv_symm e rfl hX_cd hm_cd hA3.1 hA3.2 hX_bd
  refine ⟨hm_cd, hm_inv, hm_deriv, fun j hj1 hjp ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  obtain ⟨B, hB⟩ := hm_bd r (by omega)
  refine ⟨B, fun x ↦ ?_⟩
  change |iteratedDeriv (r + 1) e.symm x| ≤ B
  rw [iteratedDeriv_succ']
  exact hB x

/-- Uniform bounds on `iteratedDeriv r (aTilde Ak m j)` when `j + r ≤ n` and `r ≤ k`. -/
theorem bounded_iteratedDeriv_aTilde {Ak : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {n k : ℕ}
    (hAk_cd : ContDiff ℝ (n : ℕ) Ak)
    (hAk_bd : ∀ i ≤ n, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ak z‖ ≤ B)
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ∀ j r : ℕ, j + r ≤ n → r ≤ k →
      ContDiff ℝ (r : ℕ) (aTilde Ak m j) ∧
        ∃ B : ℝ, ∀ x : ℝ, ‖iteratedDeriv r (aTilde Ak m j) x‖ ≤ B := by
  intro j r hjr hrk
  let G : ℝ × ℝ → ℂ := fun p ↦ iteratedDeriv j (fun u ↦ Ak (u, p.2)) p.1
  have hG_cd : ContDiff ℝ (r : ℕ) G := contDiff_iteratedDeriv_fst_slice hAk_cd hjr
  have hG_bd : ∀ i ≤ r, ∃ Bg : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ i G (x, m x)‖ ≤ Bg := by
    intro i hi
    obtain ⟨B, hB⟩ := hAk_bd (j + i) (by omega)
    exact ⟨B, fun x ↦ (norm_iteratedFDeriv_fst_slice_eval_le hAk_cd (by omega) (x, m x)).trans
      (hB (x, m x))⟩
  have hcomp := bounded_iteratedDeriv_comp_graph hG_cd (hm_cd.of_le (by exact_mod_cast hrk)) hG_bd
    (fun i hi1 hir ↦ hm_bd i hi1 (hir.trans hrk))
  let c : ℂ := (-1 : ℂ) ^ j / (Nat.factorial j : ℂ)
  have ha_eq : aTilde Ak m j = fun x : ℝ ↦ c * G (x, m x) := by
    ext x
    rfl
  rw [ha_eq]
  refine ⟨contDiff_const.mul hcomp.1, ?_⟩
  obtain ⟨B, hB⟩ := hcomp.2 r le_rfl
  refine ⟨‖c‖ * max B 0, fun x ↦ ?_⟩
  have hid : iteratedDeriv r (fun u : ℝ ↦ c * G (u, m u)) x =
      c * iteratedDeriv r (fun u : ℝ ↦ G (u, m u)) x := by
    change iteratedDeriv r (c • fun u : ℝ ↦ G (u, m u)) x = _
    rw [iteratedDeriv_const_smul_field, smul_eq_mul]
  rw [hid, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hB x).trans (le_max_left _ _)) (norm_nonneg _)

/-- Uniform bounds on `iteratedDeriv r (pTilde ϕ m j)` using `(A2)` on the central ray. -/
theorem bounded_iteratedDeriv_pTilde {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 : ℝ} {k : ℕ}
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hm_inv : ∀ x : ℝ, X (m x) = x)
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ∀ j r : ℕ, j + r ≤ p + q + 4 → r ≤ k →
      ContDiff ℝ (r : ℕ) (pTilde ϕ m j) ∧
        ∃ B : ℝ, ∀ x : ℝ, ‖iteratedDeriv r (pTilde ϕ m j) x‖ ≤ B := by
  intro j r hjr hrk
  let G : ℝ × ℝ → ℂ := fun q' ↦ iteratedDeriv j (fun u ↦ ϕ (u, q'.2)) q'.1
  have hG_cd : ContDiff ℝ (r : ℕ) G := contDiff_iteratedDeriv_fst_slice hϕ_cd hjr
  have hG_bd : ∀ i ≤ r, ∃ Bg : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ i G (x, m x)‖ ≤ Bg := by
    intro i hi
    refine ⟨2 * C_A2, fun x ↦ ?_⟩
    refine (norm_iteratedFDeriv_fst_slice_eval_le hϕ_cd (by omega) (x, m x)).trans ?_
    have ha2 := hA2.2.2 (j + i) (by omega) x (m x)
    rw [hm_inv x, sub_self, abs_zero] at ha2
    have h0pow : (0 : ℝ) ^ pbar ≤ 1 := by
      rcases eq_or_lt_of_le hA2.1 with hp0 | hp0
      · rw [← hp0, Real.rpow_zero]
      · rw [Real.zero_rpow hp0.ne']; norm_num
    have hle : C_A2 * (1 + (0 : ℝ) ^ pbar) ≤ 2 * C_A2 := by nlinarith [hA2.2.1]
    exact ha2.trans hle
  have hcomp := bounded_iteratedDeriv_comp_graph hG_cd (hm_cd.of_le (by exact_mod_cast hrk)) hG_bd
    (fun i hi1 hir ↦ hm_bd i hi1 (hir.trans hrk))
  let c : ℂ := (-1 : ℂ) ^ j / (Nat.factorial j : ℂ)
  have hp_eq : pTilde ϕ m j = fun x : ℝ ↦ c * G (x, m x) := by
    ext x
    rfl
  rw [hp_eq]
  refine ⟨contDiff_const.mul hcomp.1, ?_⟩
  obtain ⟨B, hB⟩ := hcomp.2 r le_rfl
  refine ⟨‖c‖ * max B 0, fun x ↦ ?_⟩
  have hid : iteratedDeriv r (fun u : ℝ ↦ c * G (u, m u)) x =
      c * iteratedDeriv r (fun u : ℝ ↦ G (u, m u)) x := by
    change iteratedDeriv r (c • fun u : ℝ ↦ G (u, m u)) x = _
    rw [iteratedDeriv_const_smul_field, smul_eq_mul]
  rw [hid, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hB x).trans (le_max_left _ _)) (norm_nonneg _)

/-- Uniform bound on `bTilde Ak m j x`. -/
theorem bounded_bTilde {Ak : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {n k : ℕ}
    (hAk_cd : ContDiff ℝ (n : ℕ) Ak)
    (hAk_bd : ∀ i ≤ n, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ak z‖ ≤ B)
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ∀ j : ℕ, j ≤ n → j ≤ k → ∃ B : ℝ, ∀ x : ℝ, ‖bTilde Ak m j x‖ ≤ B := by
  intro j hjn hjk
  choose B0 hB0 using fun i : Fin (j + 1) ↦ hAk_bd i.1 (by omega)
  let C : ℝ := ∑ i : Fin (j + 1), max (B0 i) 0
  have hshift := bounded_iteratedDeriv_snd_shift (C := C) (hAk_cd.of_le (by exact_mod_cast hjn))
    (hm_cd.of_le (by exact_mod_cast hjk))
    (fun i hi x z ↦ (hB0 ⟨i, Nat.lt_succ_of_le hi⟩ (x, m (x + z))).trans
      ((le_max_left (B0 ⟨i, Nat.lt_succ_of_le hi⟩) 0).trans
        (Finset.single_le_sum (fun l : Fin (j + 1) ↦ fun _ ↦ le_max_right (B0 l) 0)
          (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1))))))
    (fun i hi1 hij ↦ hm_bd i hi1 (hij.trans hjk)) j le_rfl
  obtain ⟨B, hB⟩ := hshift
  refine ⟨‖(1 : ℂ) / (Nat.factorial j : ℂ)‖ * max B 0, fun x ↦ ?_⟩
  rw [bTilde_def, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hB x 0).trans (le_max_left B 0)) (norm_nonneg _)

/-- Uniform bound on `rTilde ϕ m j x` via `(A2)` on the central ray. -/
theorem bounded_rTilde {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q k : ℕ} {pbar C_A2 : ℝ}
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hm_inv : ∀ x : ℝ, X (m x) = x)
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ∀ j : ℕ, j ≤ p + q + 4 → j ≤ k → ∃ B : ℝ, ∀ x : ℝ, ‖rTilde ϕ m j x‖ ≤ B := by
  intro j hjn hjk
  have hF_bd : ∀ i ≤ j, ∀ x z : ℝ, ‖iteratedFDeriv ℝ i ϕ (x, m (x + z))‖ ≤
      C_A2 * (1 + |z| ^ pbar) := fun i hi x z ↦ by
    have ha2 := hA2.2.2 i (hi.trans hjn) x (m (x + z))
    rw [hm_inv (x + z)] at ha2
    simpa [show x - (x + z) = -z by ring, abs_neg] using ha2
  have hm_bd' : ∀ i : Fin (j + 1), ∃ Bm : ℝ, ∀ x : ℝ, 1 ≤ i.1 → |iteratedDeriv i.1 m x| ≤ Bm :=
    fun i ↦ if hi : 1 ≤ i.1 then
      let ⟨B, hB⟩ := hm_bd i.1 hi (Nat.lt_succ_iff.1 i.2 |>.trans hjk)
      ⟨B, fun x _ ↦ hB x⟩
    else ⟨0, fun _ hi' ↦ absurd hi' hi⟩
  choose Bm hBm using hm_bd'
  let D : ℝ := max 1 (∑ i : Fin (j + 1), max (Bm i) 0)
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨‖(1 : ℂ) / (Nat.factorial j : ℂ)‖ *
      ((Nat.factorial j : ℝ) * (2 * C_A2) * D ^ j), fun x ↦ ?_⟩
  rw [rTilde_def, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedFDeriv ℝ j (ϕ ∘ fun t : ℝ ↦ (x, m (x + t))) 0‖ ≤ _
  have hcd_f : ContDiff ℝ (j : ℕ) (fun t : ℝ ↦ (x, m (x + t))) :=
    contDiff_const.prodMk ((hm_cd.of_le (by exact_mod_cast hjk)).comp
      (contDiff_const.add contDiff_id))
  refine norm_iteratedFDeriv_comp_le (hϕ_cd.of_le (by exact_mod_cast hjn)) hcd_f le_rfl 0 ?_ ?_
  · intro i hi
    have h0 := hF_bd i hi x 0
    have h0pow : (0 : ℝ) ^ pbar ≤ 1 := by
      rcases eq_or_lt_of_le hA2.1 with hp0 | hp0
      · rw [← hp0, Real.rpow_zero]
      · rw [Real.zero_rpow hp0.ne']; norm_num
    rw [add_zero, abs_zero] at h0
    rw [add_zero]
    calc ‖iteratedFDeriv ℝ i ϕ (x, m x)‖
        ≤ C_A2 * (1 + (0 : ℝ) ^ pbar) := h0
      _ ≤ C_A2 * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add_right h0pow 1) hA2.2.1.le
      _ = 2 * C_A2 := by ring
  · intro i hi1 hij
    refine norm_iteratedFDeriv_snd_shift_le (hm_cd.of_le (by exact_mod_cast hjk)) hD1
      (fun l hl1 hlj u ↦ ?_) hi1 hij x 0
    refine (hBm ⟨l, Nat.lt_succ_of_le hlj⟩ u hl1).trans
      ((le_max_left (Bm ⟨l, Nat.lt_succ_of_le hlj⟩) 0).trans ?_)
    refine (Finset.single_le_sum (fun r _ ↦ le_max_right (Bm r) 0)
      (Finset.mem_univ ⟨l, Nat.lt_succ_of_le hlj⟩)).trans (le_max_right _ _)

/-- Uniform bound on `coeffA1 Ak m qa x`. -/
theorem bounded_coeffA1 {Ak : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {n qa : ℕ}
    (hqa : qa + 1 ≤ n)
    (hAk_cd : ContDiff ℝ (n : ℕ) Ak)
    (hAk_bd : ∀ i ≤ n, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ak z‖ ≤ B) :
    ∃ B : ℝ, ∀ x : ℝ, ‖coeffA1 Ak m qa x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hAk_bd (qa + 1) hqa
  refine ⟨‖(-1 : ℂ) ^ (qa + 1) / (Nat.factorial (qa + 1) : ℂ)‖ * max B 0, fun x ↦ ?_⟩
  rw [coeffA1_def, aTilde_def, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_iteratedDeriv_fst_slice_le hAk_cd hqa x (m x)).trans
    ((hB (x, m x)).trans (le_max_left _ _))

/-- Uniform bound on `coeffA2 Ak m qa x`. -/
theorem bounded_coeffA2 {Ak : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {n k qa : ℕ}
    (hqa : qa + 2 ≤ n) (hk : 1 ≤ k)
    (hAk_cd : ContDiff ℝ (n : ℕ) Ak)
    (hAk_bd : ∀ i ≤ n, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ak z‖ ≤ B)
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ∃ B : ℝ, ∀ x : ℝ, ‖coeffA2 Ak m qa x‖ ≤ B := by
  have ha := bounded_iteratedDeriv_aTilde hAk_cd hAk_bd hm_cd hm_bd
  obtain ⟨B1, hB1⟩ := (ha (qa + 2) 0 hqa (Nat.zero_le k)).2
  obtain ⟨B2, hB2⟩ := (ha (qa + 1) 1 hqa hk).2
  rw [iteratedDeriv_zero] at hB1
  rw [iteratedDeriv_one] at hB2
  refine ⟨max B1 0 + max B2 0, fun x ↦ ?_⟩
  rw [coeffA2_def]
  exact (norm_add_le _ _).trans (add_le_add ((hB1 x).trans (le_max_left _ _))
    ((hB2 x).trans (le_max_left _ _)))

/-- Uniform bound on `coeffB1 ϕ m q x`. -/
theorem bounded_coeffB1 {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q : ℕ} {pbar C_A2 c₀φ c₁φ : ℝ}
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hm_inv : ∀ x : ℝ, X (m x) = x) :
    ∃ B : ℝ, ∀ x : ℝ, ‖coeffB1 ϕ m q x‖ ≤ B := by
  have hp3 : q + 3 ≤ p + q + 4 := by omega
  have hC0 : 0 ≤ C_A2 := hA2.2.1.le
  let c : ℂ := (-1 : ℂ) ^ (q + 3) / (Nat.factorial (q + 3) : ℂ)
  refine ⟨‖c‖ * (2 * C_A2) / c₀φ, fun x ↦ ?_⟩
  rw [coeffB1_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have him := (hA4.imPhiXX_bounds hm_inv x).1
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him
  rw [abs_of_pos him_pos]
  have hp_bd : ‖pTilde ϕ m (q + 3) x‖ ≤ ‖c‖ * (2 * C_A2) := by
    rw [pTilde_def, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_iteratedDeriv_fst_slice_le hϕ_cd hp3 x (m x)).trans ?_
    have ha2 := hA2.2.2 (q + 3) hp3 x (m x)
    rw [hm_inv x, sub_self, abs_zero] at ha2
    have h0pow : (0 : ℝ) ^ pbar ≤ 1 := by
      rcases eq_or_lt_of_le hA2.1 with hp0 | hp0
      · rw [← hp0, Real.rpow_zero]
      · rw [Real.zero_rpow hp0.ne']; norm_num
    exact ha2.trans (by nlinarith [hA2.2.1])
  exact div_le_div₀ (by positivity) hp_bd hA4.1 him

/-- Uniform bound on `coeffB2 ϕ m q x`. -/
theorem bounded_coeffB2 {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q k : ℕ} {pbar C_A2 c₀φ c₁φ : ℝ}
    (hk : 1 ≤ k)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hm_inv : ∀ x : ℝ, X (m x) = x)
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ∃ B : ℝ, ∀ x : ℝ, ‖coeffB2 ϕ m q x‖ ≤ B := by
  have hp := bounded_iteratedDeriv_pTilde hϕ_cd hA2 hm_inv hm_cd hm_bd
  obtain ⟨B1, hB1⟩ := (hp (q + 4) 0 (by omega) (Nat.zero_le k)).2
  obtain ⟨B2, hB2⟩ := (hp (q + 3) 1 (by omega) hk).2
  rw [iteratedDeriv_zero] at hB1
  rw [iteratedDeriv_one] at hB2
  refine ⟨(max B1 0 + max B2 0) / c₀φ, fun x ↦ ?_⟩
  rw [coeffB2_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have him := (hA4.imPhiXX_bounds hm_inv x).1
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him
  rw [abs_of_pos him_pos]
  have hnum : ‖pTilde ϕ m (q + 4) x + deriv (pTilde ϕ m (q + 3)) x‖ ≤ max B1 0 + max B2 0 :=
    (norm_add_le _ _).trans (add_le_add ((hB1 x).trans (le_max_left _ _))
      ((hB2 x).trans (le_max_left _ _)))
  exact div_le_div₀ (by positivity) hnum hA4.1 him

/-- Uniform bound on `coeffC1 ϕ m x`. -/
theorem bounded_coeffC1 {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q k : ℕ} {pbar C_A2 c₀φ c₁φ : ℝ}
    (hk : 2 ≤ k)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hm_inv : ∀ x : ℝ, X (m x) = x)
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ∃ B : ℝ, ∀ x : ℝ, |coeffC1 ϕ m x| ≤ B := by
  obtain ⟨B, hB⟩ := bounded_rTilde hϕ_cd hA2 hm_inv hm_cd hm_bd 2 (by omega) hk
  refine ⟨max B 0 / c₀φ, fun x ↦ ?_⟩
  rw [coeffC1_def, abs_div]
  have him := (hA4.imPhiXX_bounds hm_inv x).1
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him
  rw [abs_of_pos him_pos]
  exact div_le_div₀ (by positivity) ((Complex.abs_re_le_norm _).trans ((hB x).trans
    (le_max_left _ _))) hA4.1 him

/-- Uniform bound on `coeffC2 ϕ m q x`. -/
theorem bounded_coeffC2 {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q k : ℕ} {pbar C_A2 c₀φ c₁φ : ℝ}
    (hp : 2 ≤ p) (hk : 3 ≤ k)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hm_inv : ∀ x : ℝ, X (m x) = x)
    (hm_cd : ContDiff ℝ (k : ℕ) m)
    (hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ Bm : ℝ, ∀ x : ℝ, |iteratedDeriv i m x| ≤ Bm) :
    ∃ B : ℝ, ∀ x : ℝ, ‖coeffC2 ϕ m q x‖ ≤ B := by
  obtain ⟨Br, hBr⟩ := bounded_rTilde hϕ_cd hA2 hm_inv hm_cd hm_bd 3 (by omega) hk
  obtain ⟨Bp, hBp⟩ := (bounded_iteratedDeriv_pTilde hϕ_cd hA2 hm_inv hm_cd hm_bd 3 0
    (by omega) (Nat.zero_le k)).2
  rw [iteratedDeriv_zero] at hBp
  refine ⟨(max Br 0 + max Bp 0) / c₀φ, fun x ↦ ?_⟩
  rw [coeffC2_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have him := (hA4.imPhiXX_bounds hm_inv x).1
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him
  rw [abs_of_pos him_pos]
  have hsig : ‖sigmaIndicator q‖ ≤ 1 := by
    rw [sigmaIndicator_def]; split_ifs <;> norm_num
  have hnum : ‖rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x‖ ≤ max Br 0 + max Bp 0 := by
    refine (norm_sub_le _ _).trans (add_le_add ((hBr x).trans (le_max_left _ _)) ?_)
    rw [norm_mul]
    have hbp : ‖pTilde ϕ m 3 x‖ ≤ max Bp 0 := (hBp x).trans (le_max_left _ _)
    calc ‖sigmaIndicator q‖ * ‖pTilde ϕ m 3 x‖
        ≤ 1 * max Bp 0 := mul_le_mul hsig hbp (norm_nonneg _) zero_le_one
      _ = max Bp 0 := one_mul _
  exact div_le_div₀ (by positivity) hnum hA4.1 him

/-- Uniform bound on `cBar Ak ϕ m q qa ω x` in `ω` and `x`. -/
theorem norm_cBar_le {Ak ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q qa : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ : ℝ}
    (hp : 2 ≤ p)
    (hAk_cd : ContDiff ℝ (p + qa + 2 : ℕ) Ak)
    (hAk_bd : ∀ j ≤ p + qa + 2, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ j Ak z‖ ≤ B)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ B : ℝ, 0 < B ∧ ∀ ω x : ℝ, ‖cBar Ak ϕ m q qa ω x‖ ≤ B := by
  intro m
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  obtain ⟨BA0, hBA0⟩ := hAk_bd 0 (Nat.zero_le _)
  obtain ⟨Bb1, hBb1⟩ := bounded_bTilde hAk_cd hAk_bd hm_cd hm_bd 1 (by omega) (by omega)
  obtain ⟨Ba1, hBa1⟩ := bounded_coeffA1 (m := m) (by omega : qa + 1 ≤ p + qa + 2) hAk_cd hAk_bd
  obtain ⟨Ba2, hBa2⟩ := bounded_coeffA2 (by omega : qa + 2 ≤ p + qa + 2) (by omega : 1 ≤ p + 1)
    hAk_cd hAk_bd hm_cd hm_bd
  obtain ⟨B1, hB1⟩ := bounded_coeffB1 hϕ_cd hA2 hA4 hm_inv
  obtain ⟨B2, hB2⟩ := bounded_coeffB2 (by omega : 1 ≤ p + 1) hϕ_cd hA2 hA4 hm_inv hm_cd hm_bd
  obtain ⟨Bc2, hBc2⟩ := bounded_coeffC2 hp (by omega : 3 ≤ p + 1) hϕ_cd hA2 hA4 hm_inv hm_cd hm_bd
  obtain ⟨Bm1, hBm1⟩ := hm_bd 1 le_rfl (by omega)
  obtain ⟨Bm2, hBm2⟩ := hm_bd 2 (by norm_num) (by omega)
  let MA0 := max BA0 0; let Mb1 := max Bb1 0; let Ma1 := max Ba1 0; let Ma2 := max Ba2 0
  let MB1 := max B1 0; let MB2 := max B2 0; let Mc2 := max Bc2 0
  let Mm1 := max Bm1 0; let Mm2 := max Bm2 0
  let D : ℕ → ℝ := fun k ↦ ((k - 1 : ℕ)‼ : ℝ) * √(2 * π)
  let BE11 := D (qa + 1) * Ma1 * Mm1
  let BE12 := Ma2 * Mm1 * D (qa + 2) + Ma1 * Mm2 * D (qa + 2) + Ma1 * Mc2 * Mm1 * D (qa + 4)
  let BE21 := MA0 * MB1 * D (q + 3) * Mm1
  let BE22 := Mb1 * MB1 * D (q + 4) * Mm1 +
    MA0 * (MB2 * D (q + 4) + (1 / 2) * MB1 ^ 2 * D (2 * q + 6)) * Mm1 +
    MA0 * MB1 * D (q + 6) * Mc2 * Mm1 + MA0 * MB1 * D (q + 4) * Mm2
  let B := max (BE12 + BE22) (BE11 + BE21) + 1
  refine ⟨B, by positivity, fun ω x ↦ ?_⟩
  have hre_phi : (Complex.I * (ω : ℂ) * ϕ (x, m x)).re = 0 := by
    have him0 : (ϕ (x, m x)).im = 0 := by
      have hcr := (hCR (m x)).1
      rwa [hm_inv x] at hcr
    simp [Complex.mul_re, him0]
  have hexp_norm : ‖Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x))‖ = 1 := by
    rw [Complex.norm_exp, hre_phi, Real.exp_zero]
  have ha0 : ‖Ak (x, m x)‖ ≤ MA0 := by
    have h0 : ‖Ak (x, m x)‖ ≤ BA0 := by
      simpa [norm_iteratedFDeriv_zero] using hBA0 (x, m x)
    exact h0.trans (le_max_left _ _)
  have hb1 : ‖bTilde Ak m 1 x‖ ≤ Mb1 := (hBb1 x).trans (le_max_left _ _)
  have ha1 : ‖coeffA1 Ak m qa x‖ ≤ Ma1 := (hBa1 x).trans (le_max_left _ _)
  have ha2 : ‖coeffA2 Ak m qa x‖ ≤ Ma2 := (hBa2 x).trans (le_max_left _ _)
  have hcb1 : ‖coeffB1 ϕ m q x‖ ≤ MB1 := (hB1 x).trans (le_max_left _ _)
  have hcb2 : ‖coeffB2 ϕ m q x‖ ≤ MB2 := (hB2 x).trans (le_max_left _ _)
  have hcc2 : ‖coeffC2 ϕ m q x‖ ≤ Mc2 := (hBc2 x).trans (le_max_left _ _)
  have hm1 : ‖((deriv m x : ℝ) : ℂ)‖ ≤ Mm1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← iteratedDeriv_one]
    exact (hBm1 x).trans (le_max_left _ _)
  have hm2 : ‖((deriv (deriv m) x : ℝ) : ℂ)‖ ≤ Mm2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, show deriv (deriv m) x = iteratedDeriv 2 m x by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hBm2 x).trans (le_max_left _ _)
  have hd : ∀ k : ℕ, ‖gaussianMoment k (coeffC1 ϕ m x)‖ ≤ D k := fun k ↦
    norm_gaussianMoment_le k (coeffC1 ϕ m x)
  have hsig : ‖sigmaIndicator q / 2‖ ≤ 1 / 2 := by
    rw [sigmaIndicator_def, norm_div, Complex.norm_ofNat]
    split_ifs <;> norm_num
  have hE11 : ‖termE11 Ak ϕ m qa x‖ ≤ BE11 := by
    rw [termE11_def, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hd _) ha1 (norm_nonneg _) (by positivity))
      hm1 (norm_nonneg _) (by positivity)
  have hE12 : ‖termE12 Ak ϕ m q qa x‖ ≤ BE12 := by
    rw [termE12_def]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul ha2 hm1 (norm_nonneg _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul ha1 hm2 (norm_nonneg _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul ha1 hcc2 (norm_nonneg _) (by positivity)) hm1
        (norm_nonneg _) (by positivity)) (hd _) (norm_nonneg _) (by positivity)
  have hE21 : ‖termE21 Ak ϕ m q x‖ ≤ BE21 := by
    rw [termE21_def, norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul ha0 hcb1 (norm_nonneg _) (by positivity)) (hd _)
      (norm_nonneg _) (by positivity)) hm1 (norm_nonneg _) (by positivity)
  have hE22 : ‖termE22 Ak ϕ m q x‖ ≤ BE22 := by
    rw [termE22_def]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul hb1 hcb1 (norm_nonneg _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)) hm1 (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul]
      refine mul_le_mul (mul_le_mul ha0 ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _) (by positivity)) hm1 (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        exact mul_le_mul hcb2 (hd _) (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_mul, norm_pow]
        exact mul_le_mul (mul_le_mul hsig (pow_le_pow_left₀ (norm_nonneg _) hcb1 2)
          (pow_nonneg (norm_nonneg _) 2) (by positivity)) (hd _) (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha0 hcb1 (norm_nonneg _)
        (by positivity)) (hd _) (norm_nonneg _) (by positivity)) hcc2 (norm_nonneg _)
        (by positivity)) hm1 (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul ha0 hcb1 (norm_nonneg _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)) hm2 (norm_nonneg _) (by positivity)
  have hBE11 : 0 ≤ BE11 := by positivity
  have hBE12 : 0 ≤ BE12 := by positivity
  have hBE21 : 0 ≤ BE21 := by positivity
  have hBE22 : 0 ≤ BE22 := by positivity
  rw [cBar_def, norm_mul, hexp_norm, one_mul]
  split_ifs
  · exact ((norm_add_le _ _).trans (add_le_add hE12 hE22)).trans
      ((le_max_left (BE12 + BE22) (BE11 + BE21)).trans (by linarith))
  · exact hE12.trans ((le_add_of_nonneg_right hBE22).trans
      ((le_max_left (BE12 + BE22) (BE11 + BE21)).trans (by linarith)))
  · exact ((norm_add_le _ _).trans (add_le_add hE11 hE21)).trans
      ((le_max_right (BE12 + BE22) (BE11 + BE21)).trans (by linarith))
  · exact hE11.trans ((le_add_of_nonneg_right hBE21).trans
      ((le_max_right (BE12 + BE22) (BE11 + BE21)).trans (by linarith)))

/-- Factoring out `exp (i ω φ(x, m(x)))` from `cBar` leaves an `ω`-independent quantity. -/
theorem cBar_div_cexp_omega_indep (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q qa : ℕ)
    (ω₁ ω₂ x : ℝ) :
    Complex.exp (-Complex.I * (ω₁ : ℂ) * ϕ (x, m x)) * cBar Ak ϕ m q qa ω₁ x =
      Complex.exp (-Complex.I * (ω₂ : ℂ) * ϕ (x, m x)) * cBar Ak ϕ m q qa ω₂ x := by
  have cancel : ∀ ω : ℝ,
      Complex.exp (-Complex.I * (ω : ℂ) * ϕ (x, m x)) *
        Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) = 1 := fun ω ↦ by
    rw [← Complex.exp_add]
    have h0 : -Complex.I * (ω : ℂ) * ϕ (x, m x) + Complex.I * (ω : ℂ) * ϕ (x, m x) = 0 := by
      ring
    rw [h0, Complex.exp_zero]
  simp only [cBar_def, ← mul_assoc, cancel, one_mul]

/-- Uniform bound on `cStar A ϕ m q ω x` in `ω > 0` and `x : ℝ`. -/
theorem norm_cStar_le {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ : ℝ}
    (hA1 : AssumpA1 A ϕ X p q)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2).symm
    ∃ B : ℝ, 0 < B ∧ ∀ ω : ℝ, 0 < ω → ∀ x : ℝ, ‖cStar A ϕ m q ω x‖ ≤ B := by
  intro m
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hA1.2.2.2.1 hA3.2
  have hm_inv : ∀ x : ℝ, X (m x) = x := e.apply_symm_apply
  have hk_bd : ∀ k : ℕ, k ≤ q / 2 → ∃ B : ℝ, 0 < B ∧ ∀ ω x : ℝ,
      ‖cBar (A k) ϕ m q (q - 2 * k) ω x‖ ≤ B := fun k hk ↦ by
    have h2k : 2 * k ≤ q := by omega
    have hAk := hA1.2.1 k hk
    have hsub : p + q + 2 - 2 * k = p + (q - 2 * k) + 2 := by omega
    rw [hsub] at hAk
    exact norm_cBar_le hA1.1 hAk.1 hAk.2 hA1.2.2.1 hA1.2.2.2.1 hA1.2.2.2.2
      hA2 hA3 hA4 hCR
  choose Bk hBk using fun k : Fin (q / 2 + 1) ↦ hk_bd k.1 (Nat.lt_succ_iff.1 k.2)
  have hc1_pos : 0 < c₁φ := hA4.1.trans_le ((hA4.imPhiXX_bounds hm_inv 0).1.trans
    (hA4.imPhiXX_bounds hm_inv 0).2)
  let B : ℝ := (∑ k : Fin (q / 2 + 1), c₁φ ^ k.1 * Bk k) + 1
  have hB_pos : 0 < B := by
    have hsum_nonneg : 0 ≤ ∑ k : Fin (q / 2 + 1), c₁φ ^ k.1 * Bk k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hc1_pos.le k.1) (hBk k).1.le
    dsimp only [B]
    linarith
  refine ⟨B, hB_pos, fun ω hω x ↦ ?_⟩
  rw [cStar_def]
  refine (norm_sum_le _ _).trans ?_
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him_bounds.1
  have hmul : (ω : ℂ) * (beamWidth ϕ m ω x : ℂ) ^ 2 = ((imPhiXX ϕ m x : ℝ) : ℂ)⁻¹ := by
    have h1 := mul_beamWidth_sq_mul_imPhiXX hω him_pos
    have h1c : (ω : ℂ) * (beamWidth ϕ m ω x : ℂ) ^ 2 * (imPhiXX ϕ m x : ℂ) = 1 := by
      exact_mod_cast h1
    exact eq_inv_of_mul_eq_one_left h1c
  have hsum_le : ∑ k ∈ Finset.range (q / 2 + 1),
      ‖(Complex.I * (ω : ℂ) * (beamWidth ϕ m ω x : ℂ) ^ 2) ^ (-(k : ℤ)) *
        cBar (A k) ϕ m q (q - 2 * k) ω x‖ ≤
      ∑ k : Fin (q / 2 + 1), c₁φ ^ k.1 * Bk k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, mul_assoc Complex.I (ω : ℂ) _, hmul, Complex.norm_zpow, zpow_neg, zpow_natCast,
      norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos him_pos, inv_pow, inv_inv]
    exact mul_le_mul (pow_le_pow_left₀ him_pos.le him_bounds.2 k.1) ((hBk k).2 ω x)
      (norm_nonneg _) (pow_nonneg hc1_pos.le _)
  exact hsum_le.trans (by dsimp only [B]; linarith)

/-- Factoring out `exp (i ω φ(x, m(x)))` from `cStar` leaves an `ω`-independent quantity
for `ω > 0`. -/
theorem cStar_div_cexp_omega_indep {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {c₀φ c₁φ c₀X c₁X : ℝ}
    (hX : ContDiff ℝ (p + 1 : ℕ) X)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (A : ℕ → ℝ × ℝ → ℂ) (ω₁ ω₂ x : ℝ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX hA3.2).symm
    Complex.exp (-Complex.I * (ω₁ : ℂ) * ϕ (x, m x)) * cStar A ϕ m q ω₁ x =
      Complex.exp (-Complex.I * (ω₂ : ℂ) * ϕ (x, m x)) * cStar A ϕ m q ω₂ x := by
  intro m
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hX hA3.2
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le (hA4.imPhiXX_bounds e.apply_symm_apply x).1
  have hmul : ∀ ω : ℝ, 0 < ω → (ω : ℂ) * (beamWidth ϕ m ω x : ℂ) ^ 2 =
      ((imPhiXX ϕ m x : ℝ) : ℂ)⁻¹ := fun ω hω ↦ by
    have h1 : (ω : ℂ) * (beamWidth ϕ m ω x : ℂ) ^ 2 * (imPhiXX ϕ m x : ℂ) = 1 := by
      exact_mod_cast mul_beamWidth_sq_mul_imPhiXX hω him_pos
    exact eq_inv_of_mul_eq_one_left h1
  simp only [cStar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc Complex.I (ω₁ : ℂ) _, hmul ω₁ hω₁, mul_assoc Complex.I (ω₂ : ℂ) _, hmul ω₂ hω₂]
  have hswap : ∀ ω : ℝ,
      Complex.exp (-Complex.I * (ω : ℂ) * ϕ (x, m x)) *
        ((Complex.I * ((imPhiXX ϕ m x : ℝ) : ℂ)⁻¹) ^ (-(k : ℤ)) *
          cBar (A k) ϕ m q (q - 2 * k) ω x) =
      (Complex.I * ((imPhiXX ϕ m x : ℝ) : ℂ)⁻¹) ^ (-(k : ℤ)) *
        (Complex.exp (-Complex.I * (ω : ℂ) * ϕ (x, m x)) *
          cBar (A k) ϕ m q (q - 2 * k) ω x) := fun ω ↦ by ring
  rw [hswap ω₁, hswap ω₂, cBar_div_cexp_omega_indep]

end Papers.arxiv_0908_3416
