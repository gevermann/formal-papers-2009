module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_0908_3416.Prelims

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Gaussian Beam Superposition Setup and Assumptions

Formalization of Section 2 (Gaussian beam construction, WKBJ Helmholtz residual, ray tracing ODEs,
dynamic ray tracing Popov invariant, plane-wave Gaussian superposition, and central-ray phase
orthogonality) and Section 3.2 (superposition integrals, Taylor approximations, and standing
assumptions `(A1)`–`(A5)`) of Motamed and Runborg (2010), together with an explicit non-degenerate
intended-domain witness satisfying all assumptions simultaneously.

## Main declarations

* `Papers.«arxiv-0908.3416».laplacian2D`, `Papers.«arxiv-0908.3416».laplacian2D_def`,
  `Papers.«arxiv-0908.3416».uGO`, `Papers.«arxiv-0908.3416».uGO_def`,
  `Papers.«arxiv-0908.3416».wkbj_helmholtz_residual`:
  planar Laplacian, WKBJ geometric optics ansatz, and exact $O(\omega^{-(K-1)})$ Helmholtz residual.
* `Papers.«arxiv-0908.3416».rayeqs_hamiltonian_hasDerivAt_zero`,
  `Papers.«arxiv-0908.3416».rayeqs_norm_p_const`,
  `Papers.«arxiv-0908.3416».rayeqs2_implies_rayeqs`,
  `Papers.«arxiv-0908.3416».rayeqs_angle_deriv`:
  ray tracing ODE equivalence and constancy of $c^2 |p|^2 = 1$.
* `Papers.«arxiv-0908.3416».rayRotMatrix`, `Papers.«arxiv-0908.3416».rayRotMatrix_def`,
  `Papers.«arxiv-0908.3416».rayRotMatrix_transpose_mul_self`,
  `Papers.«arxiv-0908.3416».rayRotMatrix_mul_transpose_self`,
  `Papers.«arxiv-0908.3416».rayRotMatrix_det`,
  `Papers.«arxiv-0908.3416».dynamicHessianMatrix`,
  `Papers.«arxiv-0908.3416».dynamicHessianMatrix_def`,
  `Papers.«arxiv-0908.3416».dynamicHessian_orthog_exp_norm`,
  `Papers.«arxiv-0908.3416».popov_invariant`,
  `Papers.«arxiv-0908.3416».popov_invariant_and_nondegenerate`:
  dynamic ray tracing matrices, transverse decay, and Popov's non-degeneracy invariant.
* `Papers.«arxiv-0908.3416».gaussian_superposition_integral_one`,
  `Papers.«arxiv-0908.3416».summable_hill_planewave`,
  `Papers.«arxiv-0908.3416».hill_planewave_error_bound`,
  `Papers.«arxiv-0908.3416».beamWidth_initial_relation`,
  `Papers.«arxiv-0908.3416».phiy0_of_orthog`:
  plane-wave Gaussian superposition bound, initial beam-width scaling, and $\phi_s = 0$.
* `Papers.«arxiv-0908.3416».qStar`, `Papers.«arxiv-0908.3416».qStar_def`,
  `Papers.«arxiv-0908.3416».qStar_eq_ite`, `Papers.«arxiv-0908.3416».ATildeTerm`,
  `Papers.«arxiv-0908.3416».ATildeTerm_def`,
  `Papers.«arxiv-0908.3416».ATildeTerm_eq_taylorWithinEval`,
  `Papers.«arxiv-0908.3416».ATilde`, `Papers.«arxiv-0908.3416».ATilde_def`,
  `Papers.«arxiv-0908.3416».AExact`, `Papers.«arxiv-0908.3416».AExact_def`,
  `Papers.«arxiv-0908.3416».phiTilde`, `Papers.«arxiv-0908.3416».phiTilde_def`,
  `Papers.«arxiv-0908.3416».phiTilde_eq_taylorWithinEval`,
  `Papers.«arxiv-0908.3416».imPhiXX`, `Papers.«arxiv-0908.3416».imPhiXX_def`,
  `Papers.«arxiv-0908.3416».beamWidth`, `Papers.«arxiv-0908.3416».beamWidth_def`,
  `Papers.«arxiv-0908.3416».beamWidth_pos`,
  `Papers.«arxiv-0908.3416».mul_beamWidth_sq_mul_imPhiXX`,
  `Papers.«arxiv-0908.3416».uSup`, `Papers.«arxiv-0908.3416».uSup_def`,
  `Papers.«arxiv-0908.3416».uTildeSup`, `Papers.«arxiv-0908.3416».uTildeSup_def`,
  `Papers.«arxiv-0908.3416».uTildeDisc`, `Papers.«arxiv-0908.3416».uTildeDisc_def`,
  `Papers.«arxiv-0908.3416».taylorError`, `Papers.«arxiv-0908.3416».taylorError_def`,
  `Papers.«arxiv-0908.3416».discError`, `Papers.«arxiv-0908.3416».discError_def`:
  superposition integrals, discrete sums, Taylor approximations, and error decompositions.
* `Papers.«arxiv-0908.3416».AssumpA1`, `Papers.«arxiv-0908.3416».AssumpA1_def`,
  `Papers.«arxiv-0908.3416».AssumpA2`, `Papers.«arxiv-0908.3416».AssumpA2_def`,
  `Papers.«arxiv-0908.3416».AssumpA3`, `Papers.«arxiv-0908.3416».AssumpA3_def`,
  `Papers.«arxiv-0908.3416».AssumpA4`, `Papers.«arxiv-0908.3416».AssumpA4_def`,
  `Papers.«arxiv-0908.3416».AssumpA4.imPhiXX_bounds`,
  `Papers.«arxiv-0908.3416».IsCentralRayPhase`,
  `Papers.«arxiv-0908.3416».IsCentralRayPhase_def`,
  `Papers.«arxiv-0908.3416».AssumpA5`, `Papers.«arxiv-0908.3416».AssumpA5_def`,
  `Papers.«arxiv-0908.3416».smoothRadialCutoff`,
  `Papers.«arxiv-0908.3416».smoothRadialCutoff_def`,
  `Papers.«arxiv-0908.3416».assumpA5_smoothRadialCutoff`,
  `Papers.«arxiv-0908.3416».intendedDomain_witness`:
  standing assumptions `(A1)`–`(A5)`, explicit smooth cutoff, and joint non-vacuity witness.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`):
  * Eq. (2): `uGO`, `wkbj_helmholtz_residual`.
  * Eqs. (4)–(5): `rayeqs_norm_p_const`, `rayeqs2_implies_rayeqs`, `rayeqs_angle_deriv`.
  * Eqs. (8)–(11): `rayRotMatrix`, `dynamicHessianMatrix`, `dynamicHessian_orthog_exp_norm`,
    `popov_invariant_and_nondegenerate`.
  * Eq. (14): `gaussian_superposition_integral_one`, `hill_planewave_error_bound`,
    `beamWidth_initial_relation`.
  * Eq. (15): `phiy0_of_orthog`.
  * Eqs. (16)–(19): `qStar`, `ATildeTerm`, `ATilde`, `AExact`, `phiTilde`, `beamWidth`,
    `uSup`, `uTildeSup`, `uTildeDisc`, `taylorError`, `discError`.
  * Assumptions `(A1)`–`(A5)`: `AssumpA1`, `AssumpA2`, `AssumpA3`, `AssumpA4`,
    `IsCentralRayPhase`, `AssumpA5`, `intendedDomain_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Real Topology Matrix

/-! ### 1. Planar PDE Operators and WKBJ Helmholtz Residual -/

section WKBJHelmholtz

/-- Second-order planar Laplacian `∂_x² u + ∂_y² u` for `u : ℝ × ℝ → ℂ`. -/
def laplacian2D (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialFst (partialFst u) p + partialSnd (partialSnd u) p

/-- Definitional unfolding of `laplacian2D`. -/
theorem laplacian2D_def (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    laplacian2D u p = partialFst (partialFst u) p + partialSnd (partialSnd u) p := rfl

/-- Truncated `K`-term WKBJ geometric optics ansatz
`u_GO(p) = (∑_{k < K} A_k(p) (i ω)^{-k}) * exp(i ω ϕ(p))`. -/
def uGO (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (K : ℕ) (ω : ℝ) (p : ℝ × ℝ) : ℂ :=
  (∑ k ∈ Finset.range K, A k p * (Complex.I * (ω : ℂ)) ^ (-(k : ℤ))) *
    Complex.exp (Complex.I * (ω : ℂ) * ϕ p)

/-- Definitional unfolding of `uGO`. -/
theorem uGO_def (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (K : ℕ) (ω : ℝ) (p : ℝ × ℝ) :
    uGO A ϕ K ω p =
      (∑ k ∈ Finset.range K, A k p * (Complex.I * (ω : ℂ)) ^ (-(k : ℤ))) *
        Complex.exp (Complex.I * (ω : ℂ) * ϕ p) := rfl

private lemma deriv_deriv_mul_cexp {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {u ψ : ℝ → ℂ} (hu : ContDiffOn ℝ 2 u U) (hψ : ContDiffOn ℝ 2 ψ U) (a : ℂ) :
    deriv (deriv (fun t ↦ u t * Complex.exp (a * ψ t))) t₀ =
      (deriv (deriv u) t₀ + a * (2 * deriv u t₀ * deriv ψ t₀ + u t₀ * deriv (deriv ψ) t₀) +
        a ^ 2 * u t₀ * deriv ψ t₀ ^ 2) * Complex.exp (a * ψ t₀) := by
  have hev : deriv (fun s ↦ u s * Complex.exp (a * ψ s)) =ᶠ[𝓝 t₀]
      fun t ↦ (deriv u t + a * u t * deriv ψ t) * Complex.exp (a * ψ t) := by
    filter_upwards [hU.mem_nhds ht₀] with t ht
    have hu1 : DifferentiableAt ℝ u t :=
      (hu.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    have hψ1 : DifferentiableAt ℝ ψ t :=
      (hψ.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    have hE : HasDerivAt (fun s ↦ Complex.exp (a * ψ s))
        (Complex.exp (a * ψ t) * (a * deriv ψ t)) t :=
      (hψ1.hasDerivAt.const_mul a).cexp
    have hmul := hu1.hasDerivAt.fun_mul hE
    rw [hmul.deriv]
    ring
  rw [hev.deriv_eq]
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  have hdu1 : DifferentiableAt ℝ (deriv u) t₀ :=
    ((h2 ▸ hu).deriv_of_isOpen hU le_rfl).contDiffAt (hU.mem_nhds ht₀) |>.differentiableAt
      one_ne_zero
  have hdψ1 : DifferentiableAt ℝ (deriv ψ) t₀ :=
    ((h2 ▸ hψ).deriv_of_isOpen hU le_rfl).contDiffAt (hU.mem_nhds ht₀) |>.differentiableAt
      one_ne_zero
  have hu1 : DifferentiableAt ℝ u t₀ :=
    (hu.contDiffAt (hU.mem_nhds ht₀)).differentiableAt (by norm_num)
  have hψ1 : DifferentiableAt ℝ ψ t₀ :=
    (hψ.contDiffAt (hU.mem_nhds ht₀)).differentiableAt (by norm_num)
  have hpref : HasDerivAt (fun t ↦ deriv u t + a * u t * deriv ψ t)
      (deriv (deriv u) t₀ + a * (deriv u t₀ * deriv ψ t₀ + u t₀ * deriv (deriv ψ) t₀)) t₀ := by
    have h1 : HasDerivAt (fun t ↦ a * (u t * deriv ψ t))
        (a * (deriv u t₀ * deriv ψ t₀ + u t₀ * deriv (deriv ψ) t₀)) t₀ :=
      (hu1.hasDerivAt.fun_mul hdψ1.hasDerivAt).const_mul a
    simpa only [mul_assoc] using hdu1.hasDerivAt.fun_add h1
  have hE : HasDerivAt (fun t ↦ Complex.exp (a * ψ t))
      (Complex.exp (a * ψ t₀) * (a * deriv ψ t₀)) t₀ :=
    (hψ1.hasDerivAt.const_mul a).cexp
  have htot := hpref.fun_mul hE
  rw [htot.deriv]
  ring

private lemma laplacian2D_mul_cexp {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    {f ϕ : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ 2 f Ω) (hϕ : ContDiffOn ℝ 2 ϕ Ω) (a : ℂ) :
    laplacian2D (fun q ↦ f q * Complex.exp (a * ϕ q)) p =
      (laplacian2D f p +
        a * (2 * (partialFst f p * partialFst ϕ p + partialSnd f p * partialSnd ϕ p) +
          f p * laplacian2D ϕ p) +
        a ^ 2 * f p * (partialFst ϕ p ^ 2 + partialSnd ϕ p ^ 2)) *
        Complex.exp (a * ϕ p) := by
  have hfst : partialFst (partialFst (fun q ↦ f q * Complex.exp (a * ϕ q))) p =
      (partialFst (partialFst f) p +
        a * (2 * partialFst f p * partialFst ϕ p + f p * partialFst (partialFst ϕ) p) +
        a ^ 2 * f p * partialFst ϕ p ^ 2) * Complex.exp (a * ϕ p) := by
    simpa only [partialFst_def, Function.comp_def, id_eq] using deriv_deriv_mul_cexp
      (hΩ.preimage (continuous_id.prodMk continuous_const)) hp
      (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ hx)
      (hϕ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ hx) a
  have hsnd : partialSnd (partialSnd (fun q ↦ f q * Complex.exp (a * ϕ q))) p =
      (partialSnd (partialSnd f) p +
        a * (2 * partialSnd f p * partialSnd ϕ p + f p * partialSnd (partialSnd ϕ) p) +
        a ^ 2 * f p * partialSnd ϕ p ^ 2) * Complex.exp (a * ϕ p) := by
    simpa only [partialSnd_def, Function.comp_def, id_eq] using deriv_deriv_mul_cexp
      (hΩ.preimage (continuous_const.prodMk continuous_id)) hp
      (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ hy)
      (hϕ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ hy) a
  rw [laplacian2D_def, hfst, hsnd, laplacian2D_def, laplacian2D_def]
  ring

private lemma laplacian2D_finset_sum {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (s : Finset ℕ) (g : ℕ → ℝ × ℝ → ℂ) (hg : ∀ k ∈ s, ContDiffOn ℝ 2 (g k) Ω) :
    laplacian2D (fun q ↦ ∑ k ∈ s, g k q) p = ∑ k ∈ s, laplacian2D (g k) p := by
  have h1f : ∀ q ∈ Ω, partialFst (fun r ↦ ∑ k ∈ s, g k r) q = ∑ k ∈ s, partialFst (g k) q := by
    intro q hq
    simpa only [partialFst_def] using (HasDerivAt.fun_sum fun k hk ↦
      (differentiableAt_fst_of_contDiffOn (hg k hk) hΩ (by norm_num) hq).hasDerivAt).deriv
  have h1s : ∀ q ∈ Ω, partialSnd (fun r ↦ ∑ k ∈ s, g k r) q = ∑ k ∈ s, partialSnd (g k) q := by
    intro q hq
    simpa only [partialSnd_def] using (HasDerivAt.fun_sum fun k hk ↦
      (differentiableAt_snd_of_contDiffOn (hg k hk) hΩ (by norm_num) hq).hasDerivAt).deriv
  rw [laplacian2D_def, partialFst_congrOn hΩ hp h1f, partialSnd_congrOn hΩ hp h1s]
  have h2f : partialFst (fun q ↦ ∑ k ∈ s, partialFst (g k) q) p =
      ∑ k ∈ s, partialFst (partialFst (g k)) p := by
    simpa only [partialFst_def] using (HasDerivAt.fun_sum fun k hk ↦
      (differentiableAt_fst_of_contDiffOn
        (contDiffOn_partialFst (n := 1) (hg k hk) hΩ) hΩ le_rfl hp).hasDerivAt).deriv
  have h2s : partialSnd (fun q ↦ ∑ k ∈ s, partialSnd (g k) q) p =
      ∑ k ∈ s, partialSnd (partialSnd (g k)) p := by
    simpa only [partialSnd_def] using (HasDerivAt.fun_sum fun k hk ↦
      (differentiableAt_snd_of_contDiffOn
        (contDiffOn_partialSnd (n := 1) (hg k hk) hΩ) hΩ le_rfl hp).hasDerivAt).deriv
  rw [h2f, h2s, ← Finset.sum_add_distrib]
  rfl

private lemma laplacian2D_const_mul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (a : ℂ) {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ 2 f Ω) :
    laplacian2D (fun q ↦ a * f q) p = a * laplacian2D f p := by
  have h1 : ∀ q ∈ Ω, partialFst (fun r ↦ a * f r) q = a * partialFst f q := fun q hq ↦ by
    simpa only [partialFst_def] using
      ((differentiableAt_fst_of_contDiffOn hf hΩ (by norm_num) hq).hasDerivAt.const_mul a).deriv
  have h2 : ∀ q ∈ Ω, partialSnd (fun r ↦ a * f r) q = a * partialSnd f q := fun q hq ↦ by
    simpa only [partialSnd_def] using
      ((differentiableAt_snd_of_contDiffOn hf hΩ (by norm_num) hq).hasDerivAt.const_mul a).deriv
  rw [laplacian2D_def, partialFst_congrOn hΩ hp h1, partialSnd_congrOn hΩ hp h2, laplacian2D_def]
  have hd1 := differentiableAt_fst_of_contDiffOn (contDiffOn_partialFst (n := 1) hf hΩ) hΩ le_rfl hp
  have hd2 := differentiableAt_snd_of_contDiffOn (contDiffOn_partialSnd (n := 1) hf hΩ) hΩ le_rfl hp
  simp only [partialFst_def, partialSnd_def] at hd1 hd2 ⊢
  rw [deriv_const_mul a hd1, deriv_const_mul a hd2]
  ring

/-- **WKBJ Helmholtz residual**: if `ϕ` satisfies the eikonal equation at `p` and
`A 0, ..., A (K-1)` satisfy the transport equations at `p`, then applying `Δ + ω² / c(p)²` to the
`K`-term geometric optics approximation `uGO A ϕ K ω` cancels all terms of orders `ω²` down to
`ω^{-(K-2)}` and leaves exactly `(i ω)^{-(K-1)} Δ A_{K-1}(p) exp(i ω ϕ(p))`. -/
theorem wkbj_helmholtz_residual {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ} {c : ℝ × ℝ → ℝ} {K : ℕ} {ω : ℝ}
    (hK : 1 ≤ K) (hω : ω ≠ 0) (hc : c p ≠ 0)
    (hϕ : ContDiffOn ℝ 2 ϕ Ω) (hA : ∀ k < K, ContDiffOn ℝ 2 (A k) Ω)
    (heik : partialFst ϕ p ^ 2 + partialSnd ϕ p ^ 2 = 1 / (c p : ℂ) ^ 2)
    (htrans0 : 2 * (partialFst (A 0) p * partialFst ϕ p +
        partialSnd (A 0) p * partialSnd ϕ p) + A 0 p * laplacian2D ϕ p = 0)
    (htrans : ∀ k : ℕ, k + 1 < K →
      2 * (partialFst (A (k + 1)) p * partialFst ϕ p +
        partialSnd (A (k + 1)) p * partialSnd ϕ p) +
        A (k + 1) p * laplacian2D ϕ p + laplacian2D (A k) p = 0) :
    laplacian2D (uGO A ϕ K ω) p + ((ω : ℂ) ^ 2 / (c p : ℂ) ^ 2) * uGO A ϕ K ω p =
      (Complex.I * (ω : ℂ)) ^ (-((K - 1 : ℕ) : ℤ)) * laplacian2D (A (K - 1)) p *
        Complex.exp (Complex.I * (ω : ℂ) * ϕ p) := by
  let a : ℂ := Complex.I * (ω : ℂ)
  have ha_ne : a ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hc_c : (c p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hE_cd : ContDiffOn ℝ 2 (fun q ↦ Complex.exp (a * ϕ q)) Ω :=
    Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hϕ)
  have hu_eq : uGO A ϕ K ω =
      fun q ↦ ∑ k ∈ Finset.range K, a ^ (-(k : ℤ)) * (A k q * Complex.exp (a * ϕ q)) := by
    ext q
    simp only [uGO_def, a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hu_eq, laplacian2D_finset_sum hΩ hp (Finset.range K) _ fun k hk ↦
    contDiffOn_const.mul ((hA k (Finset.mem_range.mp hk)).mul hE_cd)]
  have hterm : ∀ k ∈ Finset.range K,
      laplacian2D (fun q ↦ a ^ (-(k : ℤ)) * (A k q * Complex.exp (a * ϕ q))) p =
        a ^ (-(k : ℤ)) *
          (laplacian2D (A k) p +
            a * (2 * (partialFst (A k) p * partialFst ϕ p +
              partialSnd (A k) p * partialSnd ϕ p) + A k p * laplacian2D ϕ p) +
            a ^ 2 * A k p * (1 / (c p : ℂ) ^ 2)) * Complex.exp (a * ϕ p) := by
    intro k hk
    have hAk := hA k (Finset.mem_range.mp hk)
    rw [laplacian2D_const_mul hΩ hp _ (hAk.mul hE_cd),
      laplacian2D_mul_cexp hΩ hp hAk hϕ a, heik]
    ring
  rw [Finset.sum_congr rfl hterm]
  have ha_sq : a ^ 2 = -((ω : ℂ) ^ 2) := by
    dsimp only [a]; rw [mul_pow, Complex.I_sq]; ring
  have hcancel :
      ∑ k ∈ Finset.range K, a ^ (-(k : ℤ)) *
          (laplacian2D (A k) p +
            a * (2 * (partialFst (A k) p * partialFst ϕ p +
              partialSnd (A k) p * partialSnd ϕ p) + A k p * laplacian2D ϕ p) +
            a ^ 2 * A k p * (1 / (c p : ℂ) ^ 2)) * Complex.exp (a * ϕ p) +
        ((ω : ℂ) ^ 2 / (c p : ℂ) ^ 2) *
          (∑ k ∈ Finset.range K, a ^ (-(k : ℤ)) * (A k p * Complex.exp (a * ϕ p))) =
      (∑ k ∈ Finset.range K,
        (a ^ (-(k : ℤ)) * laplacian2D (A k) p +
          a ^ (1 - (k : ℤ)) *
            (2 * (partialFst (A k) p * partialFst ϕ p +
              partialSnd (A k) p * partialSnd ϕ p) + A k p * laplacian2D ϕ p))) *
        Complex.exp (a * ϕ p) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzpow : a ^ (1 - (k : ℤ)) = a ^ (-(k : ℤ)) * a := by
      rw [sub_eq_neg_add, zpow_add₀ ha_ne, zpow_one]
    rw [hzpow, ha_sq]
    field_simp
    ring
  rw [hcancel]
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  rw [Finset.sum_add_distrib,
    Finset.sum_range_succ (fun k ↦ a ^ (-(k : ℤ)) * laplacian2D (A k) p) m,
    Finset.sum_range_succ' (fun k ↦ a ^ (1 - (k : ℤ)) *
      (2 * (partialFst (A k) p * partialFst ϕ p +
        partialSnd (A k) p * partialSnd ϕ p) + A k p * laplacian2D ϕ p)) m]
  simp only [Nat.cast_zero, sub_zero, zpow_one, htrans0, mul_zero, add_zero, Nat.add_sub_cancel]
  have hzero :
      ∑ k ∈ Finset.range m, a ^ (-(k : ℤ)) * laplacian2D (A k) p +
        ∑ k ∈ Finset.range m, a ^ (1 - ((k + 1 : ℕ) : ℤ)) *
          (2 * (partialFst (A (k + 1)) p * partialFst ϕ p +
            partialSnd (A (k + 1)) p * partialSnd ϕ p) + A (k + 1) p * laplacian2D ϕ p) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
    have hexp : (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) := by push_cast; omega
    rw [hexp, ← mul_add, add_comm (laplacian2D (A k) p), htrans k hk1, mul_zero]
  congr 1
  linear_combination hzero

end WKBJHelmholtz

/-! ### 2. Ray Tracing ODEs and Dynamic Ray Tracing (Popov Invariant) -/

section RayTracing

/-- Along any solution of the ray tracing ODEs, `p_x² + p_y² - c(x, y)⁻²` has derivative `0`. -/
theorem rayeqs_hamiltonian_hasDerivAt_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c : ℝ × ℝ → ℝ}
    (hc_cd : ContDiffOn ℝ 1 c Ω) {x y px py : ℝ → ℝ} {t : ℝ}
    (hmem : (x t, y t) ∈ Ω) (hc_ne : c (x t, y t) ≠ 0)
    (hx : HasDerivAt x (c (x t, y t) ^ 2 * px t) t)
    (hy : HasDerivAt y (c (x t, y t) ^ 2 * py t) t)
    (hpx : HasDerivAt px (-partialFst c (x t, y t) / c (x t, y t)) t)
    (hpy : HasDerivAt py (-partialSnd c (x t, y t) / c (x t, y t)) t) :
    HasDerivAt (fun s ↦ px s ^ 2 + py s ^ 2 - (c (x s, y s) ^ 2)⁻¹) 0 t := by
  have hc_comp : HasDerivAt (fun s ↦ c (x s, y s))
      (c (x t, y t) ^ 2 * px t * partialFst c (x t, y t) +
        c (x t, y t) ^ 2 * py t * partialSnd c (x t, y t)) t := by
    simpa only [smul_eq_mul] using hasDerivAt_comp_curve hΩ hc_cd hmem hx hy
  have hc_sq : HasDerivAt (fun s ↦ c (x s, y s) ^ 2)
      (2 * c (x t, y t) * (c (x t, y t) ^ 2 * px t * partialFst c (x t, y t) +
        c (x t, y t) ^ 2 * py t * partialSnd c (x t, y t))) t := by
    simpa [mul_assoc] using hc_comp.fun_pow 2
  have hc_inv : HasDerivAt (fun s ↦ (c (x s, y s) ^ 2)⁻¹)
      (-(2 * c (x t, y t) * (c (x t, y t) ^ 2 * px t * partialFst c (x t, y t) +
          c (x t, y t) ^ 2 * py t * partialSnd c (x t, y t))) / (c (x t, y t) ^ 2) ^ 2) t :=
    hc_sq.inv (pow_ne_zero 2 hc_ne)
  have hp_sq : HasDerivAt (fun s ↦ px s ^ 2 + py s ^ 2)
      (2 * px t * (-partialFst c (x t, y t) / c (x t, y t)) +
        2 * py t * (-partialSnd c (x t, y t) / c (x t, y t))) t := by
    simpa [mul_assoc] using (hpx.fun_pow 2).fun_add (hpy.fun_pow 2)
  convert hp_sq.fun_sub hc_inv using 1
  field_simp
  ring

/-- Along a ray tracing solution with `c > 0` and normalized initial slowness
`p_x(0)² + p_y(0)² = c(x(0), y(0))⁻²`, we have `p_x(t)² + p_y(t)² = c(x(t), y(t))⁻²` and
`c(x(t), y(t))² (p_x(t)² + p_y(t)²) = 1` (with zero derivative) for all `t : ℝ`. -/
theorem rayeqs_norm_p_const {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c : ℝ × ℝ → ℝ}
    (hc_cd : ContDiffOn ℝ 1 c Ω) (hc_pos : ∀ q ∈ Ω, 0 < c q)
    {x y px py : ℝ → ℝ} (hmem : ∀ t : ℝ, (x t, y t) ∈ Ω)
    (hx : ∀ t : ℝ, HasDerivAt x (c (x t, y t) ^ 2 * px t) t)
    (hy : ∀ t : ℝ, HasDerivAt y (c (x t, y t) ^ 2 * py t) t)
    (hpx : ∀ t : ℝ, HasDerivAt px (-partialFst c (x t, y t) / c (x t, y t)) t)
    (hpy : ∀ t : ℝ, HasDerivAt py (-partialSnd c (x t, y t) / c (x t, y t)) t)
    (hinit : px 0 ^ 2 + py 0 ^ 2 = (c (x 0, y 0) ^ 2)⁻¹) :
    (∀ t : ℝ, px t ^ 2 + py t ^ 2 = (c (x t, y t) ^ 2)⁻¹) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ c (x s, y s) ^ 2 * (px s ^ 2 + py s ^ 2)) 0 t) := by
  let H : ℝ → ℝ := fun s ↦ px s ^ 2 + py s ^ 2 - (c (x s, y s) ^ 2)⁻¹
  have hH_deriv : ∀ t : ℝ, HasDerivAt H 0 t := fun t ↦
    rayeqs_hamiltonian_hasDerivAt_zero hΩ hc_cd (hmem t) (hc_pos _ (hmem t)).ne'
      (hx t) (hy t) (hpx t) (hpy t)
  have hH_const : ∀ t : ℝ, H t = H 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hH_deriv s).differentiableAt)
      (fun s ↦ (hH_deriv s).deriv) t 0
  have hnorm : ∀ t : ℝ, px t ^ 2 + py t ^ 2 = (c (x t, y t) ^ 2)⁻¹ := fun t ↦ by
    have ht := hH_const t
    dsimp only [H] at ht
    rw [hinit, sub_self, sub_eq_zero] at ht
    exact ht
  refine ⟨hnorm, fun t ↦ ?_⟩
  have hconst_fun : (fun s ↦ c (x s, y s) ^ 2 * (px s ^ 2 + py s ^ 2)) = fun _ ↦ (1 : ℝ) := by
    ext s; rw [hnorm s, mul_inv_cancel₀ (pow_ne_zero 2 (hc_pos _ (hmem s)).ne')]
  rw [hconst_fun]
  exact hasDerivAt_const t (1 : ℝ)

/-- Solutions of the angle-parameterized ray equations induce solutions of the slowness-vector
ray equations via `p_x = cos θ / c` and `p_y = sin θ / c`. -/
theorem rayeqs2_implies_rayeqs {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c : ℝ × ℝ → ℝ}
    (hc_cd : ContDiffOn ℝ 1 c Ω) {x y θ : ℝ → ℝ} {t : ℝ}
    (hmem : (x t, y t) ∈ Ω) (hc_ne : c (x t, y t) ≠ 0)
    (hx : HasDerivAt x (c (x t, y t) * Real.cos (θ t)) t)
    (hy : HasDerivAt y (c (x t, y t) * Real.sin (θ t)) t)
    (hθ : HasDerivAt θ
      (partialFst c (x t, y t) * Real.sin (θ t) -
        partialSnd c (x t, y t) * Real.cos (θ t)) t) :
    let px : ℝ → ℝ := fun s ↦ Real.cos (θ s) / c (x s, y s)
    let py : ℝ → ℝ := fun s ↦ Real.sin (θ s) / c (x s, y s)
    HasDerivAt x (c (x t, y t) ^ 2 * px t) t ∧
      HasDerivAt y (c (x t, y t) ^ 2 * py t) t ∧
      HasDerivAt px (-partialFst c (x t, y t) / c (x t, y t)) t ∧
      HasDerivAt py (-partialSnd c (x t, y t) / c (x t, y t)) t := by
  intro px py
  have hc_comp : HasDerivAt (fun s ↦ c (x s, y s))
      (c (x t, y t) * Real.cos (θ t) * partialFst c (x t, y t) +
        c (x t, y t) * Real.sin (θ t) * partialSnd c (x t, y t)) t := by
    simpa only [smul_eq_mul] using hasDerivAt_comp_curve hΩ hc_cd hmem hx hy
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s))
      (-Real.sin (θ t) * (partialFst c (x t, y t) * Real.sin (θ t) -
        partialSnd c (x t, y t) * Real.cos (θ t))) t := by
    simpa only [Function.comp_def, mul_comm] using hθ.cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (θ s))
      (Real.cos (θ t) * (partialFst c (x t, y t) * Real.sin (θ t) -
        partialSnd c (x t, y t) * Real.cos (θ t))) t := by
    simpa only [Function.comp_def, mul_comm] using hθ.sin
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hx using 1; dsimp only [px]; field_simp
  · convert hy using 1; dsimp only [py]; field_simp
  · convert hcos.div hc_comp hc_ne using 1
    have htrig := Real.sin_sq_add_cos_sq (θ t)
    field_simp
    linear_combination partialFst c (x t, y t) * htrig
  · convert hsin.div hc_comp hc_ne using 1
    have htrig := Real.sin_sq_add_cos_sq (θ t)
    field_simp
    linear_combination partialSnd c (x t, y t) * htrig

/-- Conversely, if `p_x = cos θ / c` and `p_y = sin θ / c` solve the ray tracing ODEs and `θ` is
differentiable at `t` with derivative `θ'`, then `θ' = c_x sin θ - c_y cos θ`. -/
theorem rayeqs_angle_deriv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c : ℝ × ℝ → ℝ}
    (hc_cd : ContDiffOn ℝ 1 c Ω) {x y θ : ℝ → ℝ} {θ' t : ℝ}
    (hmem : (x t, y t) ∈ Ω) (hc_ne : c (x t, y t) ≠ 0)
    (hx : HasDerivAt x (c (x t, y t) ^ 2 * (Real.cos (θ t) / c (x t, y t))) t)
    (hy : HasDerivAt y (c (x t, y t) ^ 2 * (Real.sin (θ t) / c (x t, y t))) t)
    (hpx : HasDerivAt (fun s ↦ Real.cos (θ s) / c (x s, y s))
      (-partialFst c (x t, y t) / c (x t, y t)) t)
    (hpy : HasDerivAt (fun s ↦ Real.sin (θ s) / c (x s, y s))
      (-partialSnd c (x t, y t) / c (x t, y t)) t)
    (hθ : HasDerivAt θ θ' t) :
    θ' = partialFst c (x t, y t) * Real.sin (θ t) -
      partialSnd c (x t, y t) * Real.cos (θ t) := by
  have hc_comp : HasDerivAt (fun s ↦ c (x s, y s))
      (c (x t, y t) ^ 2 * (Real.cos (θ t) / c (x t, y t)) * partialFst c (x t, y t) +
        c (x t, y t) ^ 2 * (Real.sin (θ t) / c (x t, y t)) * partialSnd c (x t, y t)) t := by
    simpa only [smul_eq_mul] using hasDerivAt_comp_curve hΩ hc_cd hmem hx hy
  have hc_ev : ∀ᶠ s in 𝓝 t, c (x s, y s) ≠ 0 :=
    hc_comp.continuousAt.eventually_ne hc_ne
  have h1 :
      (c (x t, y t) ^ 2 * (Real.cos (θ t) / c (x t, y t)) * partialFst c (x t, y t) +
          c (x t, y t) ^ 2 * (Real.sin (θ t) / c (x t, y t)) * partialSnd c (x t, y t)) *
          (Real.cos (θ t) / c (x t, y t)) +
        c (x t, y t) * (-partialFst c (x t, y t) / c (x t, y t)) =
      -Real.sin (θ t) * θ' := by
    have hev : (fun s ↦ c (x s, y s) * (Real.cos (θ s) / c (x s, y s))) =ᶠ[𝓝 t]
        fun s ↦ Real.cos (θ s) := by
      filter_upwards [hc_ev] with s hs
      exact mul_div_cancel₀ _ hs
    exact ((hc_comp.mul hpx).congr_of_eventuallyEq hev.symm).unique hθ.cos
  have h2 :
      (c (x t, y t) ^ 2 * (Real.cos (θ t) / c (x t, y t)) * partialFst c (x t, y t) +
          c (x t, y t) ^ 2 * (Real.sin (θ t) / c (x t, y t)) * partialSnd c (x t, y t)) *
          (Real.sin (θ t) / c (x t, y t)) +
        c (x t, y t) * (-partialSnd c (x t, y t) / c (x t, y t)) =
      Real.cos (θ t) * θ' := by
    have hev : (fun s ↦ c (x s, y s) * (Real.sin (θ s) / c (x s, y s))) =ᶠ[𝓝 t]
        fun s ↦ Real.sin (θ s) := by
      filter_upwards [hc_ev] with s hs
      exact mul_div_cancel₀ _ hs
    exact ((hc_comp.mul hpy).congr_of_eventuallyEq hev.symm).unique hθ.sin
  field_simp at h1 h2
  have htrig := Real.sin_sq_add_cos_sq (θ t)
  linear_combination Real.sin (θ t) * h1 - Real.cos (θ t) * h2 - θ' * htrig

/-- Orthogonal ray-centered frame rotation matrix `H(θ)` with columns
`(sin θ, -cos θ)ᵀ` and `(cos θ, sin θ)ᵀ`. -/
def rayRotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.sin θ else Real.cos θ)
    else (if j = 0 then -Real.cos θ else Real.sin θ)

/-- Definitional unfolding of `rayRotMatrix`. -/
theorem rayRotMatrix_def (θ : ℝ) :
    rayRotMatrix θ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.sin θ else Real.cos θ)
      else (if j = 0 then -Real.cos θ else Real.sin θ) := rfl

/-- The frame matrix `rayRotMatrix θ` satisfies `Hᵀ * H = 1`. -/
@[simp]
theorem rayRotMatrix_transpose_mul_self (θ : ℝ) :
    (rayRotMatrix θ)ᵀ * rayRotMatrix θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rayRotMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← sq,
      Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq] <;> ring

/-- The frame matrix `rayRotMatrix θ` satisfies `H * Hᵀ = 1`. -/
@[simp]
theorem rayRotMatrix_mul_transpose_self (θ : ℝ) :
    rayRotMatrix θ * (rayRotMatrix θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rayRotMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← sq,
      Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq] <;> ring

/-- The frame matrix `rayRotMatrix θ` has determinant `1`. -/
@[simp]
theorem rayRotMatrix_det (θ : ℝ) : (rayRotMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rayRotMatrix, Matrix.of_apply]
  simpa [sq] using Real.sin_sq_add_cos_sq θ

/-- Dynamic ray tracing Hessian matrix `N` in ray-centered coordinates. -/
def dynamicHessianMatrix (P Q : ℂ) (c c1 c2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then P / Q else -((c1 : ℂ) / (c : ℂ) ^ 2))
    else (if j = 0 then -((c1 : ℂ) / (c : ℂ) ^ 2) else -((c2 : ℂ) / (c : ℂ) ^ 2))

/-- Definitional unfolding of `dynamicHessianMatrix`. -/
theorem dynamicHessianMatrix_def (P Q : ℂ) (c c1 c2 : ℝ) :
    dynamicHessianMatrix P Q c c1 c2 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then P / Q else -((c1 : ℂ) / (c : ℂ) ^ 2))
      else (if j = 0 then -((c1 : ℂ) / (c : ℂ) ^ 2) else -((c2 : ℂ) / (c : ℂ) ^ 2)) := rfl

/-- Transverse Gaussian beam decay identity: for a displacement `v` orthogonal to `(cos θ, sin θ)`,
`‖exp(i ω (vᵀ (H N Hᵀ) v) / 2)‖ = exp(-ω (v₀² + v₁²) Im(P / Q) / 2)`. -/
theorem dynamicHessian_orthog_exp_norm (P Q : ℂ) (ω θ c c1 c2 : ℝ) (v : Fin 2 → ℝ)
    (hv : v 0 * Real.cos θ + v 1 * Real.sin θ = 0) :
    let Hc : Matrix (Fin 2) (Fin 2) ℂ := (rayRotMatrix θ).map ((↑) : ℝ → ℂ)
    let N : Matrix (Fin 2) (Fin 2) ℂ := dynamicHessianMatrix P Q c c1 c2
    ‖Complex.exp (Complex.I * (ω : ℂ) *
        (∑ i : Fin 2, ∑ j : Fin 2, (v i : ℂ) * ((Hc * N * Hcᵀ) i j) * (v j : ℂ)) / 2)‖ =
      Real.exp (-ω * (v 0 ^ 2 + v 1 ^ 2) * (P / Q).im / 2) := by
  intro Hc N
  let w : ℂ := (v 0 : ℂ) * (Real.cos θ : ℂ) + (v 1 : ℂ) * (Real.sin θ : ℂ)
  have hv_c : w = 0 := by dsimp only [w]; exact_mod_cast hv
  have htrig_c : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hquad :
      (∑ i : Fin 2, ∑ j : Fin 2, (v i : ℂ) * ((Hc * N * Hcᵀ) i j) * (v j : ℂ)) =
        ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) * (P / Q) := by
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      rayRotMatrix, dynamicHessianMatrix, Matrix.of_apply, Hc, N,
      Fin.isValue, ↓reduceIte, one_ne_zero, Complex.ofReal_neg]
    linear_combination
      ((P / Q) * ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) * htrig_c) -
      (P / Q * w * hv_c) -
      (2 * ((c1 : ℂ) / (c : ℂ) ^ 2) *
        ((v 0 : ℂ) * (Real.sin θ : ℂ) - (v 1 : ℂ) * (Real.cos θ : ℂ)) * hv_c) -
      (((c2 : ℂ) / (c : ℂ) ^ 2) * w * hv_c)
  rw [hquad, Complex.norm_exp]
  congr 1
  have hreal : ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) = ((v 0 ^ 2 + v 1 ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal]
  have hmul : Complex.I * (ω : ℂ) * ((v 0 ^ 2 + v 1 ^ 2 : ℝ) : ℂ) * (P / Q) / 2 =
      Complex.I * (((ω * (v 0 ^ 2 + v 1 ^ 2) / 2 : ℝ) : ℂ) * (P / Q)) := by
    push_cast; ring
  rw [← mul_assoc, hmul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
    one_mul, Complex.im_ofReal_mul]
  ring

/-- **Popov Wronskian invariance**: along solutions of `Q' = c₂ P` and `P' = -coeff Q` with real
coefficients `c₂, coeff : ℝ → ℝ`, the imaginary part `Im(Q* P)` is constant in `t`. -/
theorem popov_invariant {Q P : ℝ → ℂ} {c2 coeff : ℝ → ℝ}
    (hQ : ∀ t : ℝ, HasDerivAt Q ((c2 t : ℂ) * P t) t)
    (hP : ∀ t : ℝ, HasDerivAt P (-(coeff t : ℂ) * Q t) t) (t : ℝ) :
    (star (Q t) * P t).im = (star (Q 0) * P 0).im := by
  have hre_eq : (fun r : ℝ ↦ (star (Q r) * P r).im) =
      fun r : ℝ ↦ (Q r).re * (P r).im - (Q r).im * (P r).re := funext fun r ↦ by
    simp; ring
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ (star (Q r) * P r).im) 0 s := by
    intro s
    have hQre : HasDerivAt (fun r ↦ (Q r).re) (((c2 s : ℂ) * P s).re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hQ s)
    have hQim : HasDerivAt (fun r ↦ (Q r).im) (((c2 s : ℂ) * P s).im) s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hQ s)
    have hPre : HasDerivAt (fun r ↦ (P r).re) ((-(coeff s : ℂ) * Q s).re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hP s)
    have hPim : HasDerivAt (fun r ↦ (P r).im) ((-(coeff s : ℂ) * Q s).im) s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hP s)
    have hcomb := (hQre.fun_mul hPim).fun_sub (hQim.fun_mul hPre)
    have hzero : (((c2 s : ℂ) * P s).re * (P s).im + (Q s).re * (-(coeff s : ℂ) * Q s).im) -
        (((c2 s : ℂ) * P s).im * (P s).re + (Q s).im * (-(coeff s : ℂ) * Q s).re) = 0 := by
      simp; ring
    rw [hre_eq, ← hzero]
    exact hcomb
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- **Popov's invariance and non-degeneracy theorem**: if `Q, P : ℝ → ℂ` satisfy the dynamic ray
tracing system `Q' = c₂ P`, `P' = -coeff Q` with `Q(0) ≠ 0` and `Im(P(0) / Q(0)) > 0`, then
`Im(Q*(t) P(t))` is constant, `Q(t) ≠ 0`, and `Im(P(t) / Q(t)) > 0` for all `t : ℝ`. -/
theorem popov_invariant_and_nondegenerate {Q P : ℝ → ℂ} {c2 coeff : ℝ → ℝ}
    (hQ : ∀ t : ℝ, HasDerivAt Q ((c2 t : ℂ) * P t) t)
    (hP : ∀ t : ℝ, HasDerivAt P (-(coeff t : ℂ) * Q t) t)
    (hQ0 : Q 0 ≠ 0) (hpos0 : 0 < (P 0 / Q 0).im) :
    (∀ t : ℝ, (star (Q t) * P t).im = (star (Q 0) * P 0).im) ∧
      (∀ t : ℝ, Q t ≠ 0 ∧ 0 < (P t / Q t).im) := by
  have hinv := popov_invariant hQ hP
  have him_div : ∀ w z : ℂ, (z / w).im = (star w * z).im / Complex.normSq w := fun w z ↦ by
    simp only [Complex.div_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hpos_init : 0 < (star (Q 0) * P 0).im := by
    rw [him_div (Q 0) (P 0)] at hpos0
    exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hQ0)).mp hpos0
  refine ⟨hinv, fun t ↦ ?_⟩
  have hpost : 0 < (star (Q t) * P t).im := (hinv t).symm ▸ hpos_init
  have hQt : Q t ≠ 0 := by
    intro h0
    rw [h0, star_zero, zero_mul, Complex.zero_im] at hpost
    exact lt_irrefl 0 hpost
  refine ⟨hQt, ?_⟩
  rw [him_div (Q t) (P t)]
  exact div_pos hpost (Complex.normSq_pos.mpr hQt)

end RayTracing

/-! ### 3. Plane-Wave Initial Data and Central-Ray Orthogonality -/

section PlaneWaveAndCentralRay

/-- Normalized Gaussian superposition integral equals `1`:
`(√π * η₀)⁻¹ * ∫ s, exp(-(x - s)² / η₀²) ds = 1` for `η₀ > 0`. -/
theorem gaussian_superposition_integral_one {η₀ : ℝ} (hη₀ : 0 < η₀) (x : ℝ) :
    (√Real.pi * η₀)⁻¹ * ∫ s : ℝ, Real.exp (-(x - s) ^ 2 / η₀ ^ 2) = 1 := by
  have heq : (fun s : ℝ ↦ Real.exp (-(x - s) ^ 2 / η₀ ^ 2)) =
      fun s : ℝ ↦ Real.exp (-(η₀ ^ 2)⁻¹ * (x - s) ^ 2) := by
    ext s; congr 1; ring
  rw [heq, integral_sub_left_eq_self (fun u : ℝ ↦ Real.exp (-(η₀ ^ 2)⁻¹ * u ^ 2)) volume x,
    integral_gaussian]
  have hsqrt : √(Real.pi / (η₀ ^ 2)⁻¹) = √Real.pi * η₀ := by
    rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hη₀.le]
  rw [hsqrt, inv_mul_cancel₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hη₀).ne']

/-- Summability of the discretized plane-wave Gaussian superposition series. -/
theorem summable_hill_planewave {h η₀ : ℝ} (hh : 0 < h) (hη₀ : 0 < η₀) (x : ℝ) :
    Summable (fun j : ℤ ↦
      (h / (√Real.pi * η₀)) * Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2)) := by
  let q : ℝ := Real.exp (-(h ^ 2 / (2 * η₀ ^ 2)))
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (by positivity)))
  have hint_q : Summable (fun j : ℤ ↦ q ^ j.natAbs) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hgeom, by simpa [Int.natAbs_neg] using hgeom⟩
  refine Summable.of_norm_bounded (hint_q.mul_left ((h / (√Real.pi * η₀)) *
      Real.exp (x ^ 2 / η₀ ^ 2))) fun j ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have hquad : -(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2 ≤
      x ^ 2 / η₀ ^ 2 - (h ^ 2 / (2 * η₀ ^ 2)) * (j.natAbs : ℝ) := by
    have h2 : (j.natAbs : ℝ) ≤ (j : ℝ) ^ 2 := by
      have hnat : (j.natAbs : ℝ) ≤ (j.natAbs : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by norm_num) j.natAbs
      simpa [Int.natAbs_sq] using hnat
    have hdiv : -(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2 ≤
        x ^ 2 / η₀ ^ 2 - (h ^ 2 / (2 * η₀ ^ 2)) * (j : ℝ) ^ 2 := by
      rw [← sub_nonneg]
      have hid : (x ^ 2 / η₀ ^ 2 - h ^ 2 / (2 * η₀ ^ 2) * (j : ℝ) ^ 2) -
          (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2) =
          (2 * x - (j : ℝ) * h) ^ 2 / (2 * η₀ ^ 2) := by field_simp; ring
      rw [hid]; positivity
    have hpos : 0 ≤ h ^ 2 / (2 * η₀ ^ 2) := by positivity
    nlinarith [hpos, h2]
  have hexp_le : Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2) ≤
      Real.exp (x ^ 2 / η₀ ^ 2) * q ^ j.natAbs := by
    calc Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2)
        ≤ Real.exp (x ^ 2 / η₀ ^ 2 - (h ^ 2 / (2 * η₀ ^ 2)) * (j.natAbs : ℝ)) :=
          Real.exp_le_exp.mpr hquad
      _ = Real.exp (x ^ 2 / η₀ ^ 2) * q ^ j.natAbs := by
          dsimp only [q]; rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add]; ring_nf
  calc (h / (√Real.pi * η₀)) * Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2)
      ≤ (h / (√Real.pi * η₀)) * (Real.exp (x ^ 2 / η₀ ^ 2) * q ^ j.natAbs) := by gcongr
    _ = (h / (√Real.pi * η₀)) * Real.exp (x ^ 2 / η₀ ^ 2) * q ^ j.natAbs := by ring

/-- **Plane-wave Gaussian superposition error bound** via Poisson summation: for `0 < h ≤ η₀`,
the trapezoidal sum approximates `1` up to `(2 / (1 - exp(-π²))) * exp(-(η₀ / h)²)`. -/
theorem hill_planewave_error_bound {h η₀ : ℝ} (hh : 0 < h) (hη₀ : h ≤ η₀) (x : ℝ) :
    Summable (fun j : ℤ ↦
      (h / (√Real.pi * η₀)) * Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2)) ∧
      |1 - ∑' j : ℤ, (h / (√Real.pi * η₀)) * Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2)| ≤
        (2 / (1 - Real.exp (-Real.pi ^ 2))) * Real.exp (-(η₀ / h) ^ 2) := by
  have hη₀_pos : 0 < η₀ := hh.trans_le hη₀
  refine ⟨summable_hill_planewave hh hη₀_pos x, ?_⟩
  let a : ℂ := ((Real.pi * η₀ ^ 2 / h ^ 2 : ℝ) : ℂ)
  let b : ℂ := Complex.I * ((x / h : ℝ) : ℂ)
  have ha_re : 0 < a.re := by simp only [a, Complex.ofReal_re]; positivity
  have hpois := Complex.tsum_exp_neg_quadratic ha_re b
  let g : ℤ → ℂ := fun n ↦ Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hη_c : (η₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη₀_pos.ne'
  have hS_eq :
      ((∑' j : ℤ, (h / (√Real.pi * η₀)) * Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2) : ℝ) : ℂ) =
        ∑' n : ℤ, g n := by
    rw [Complex.ofReal_tsum, hpois]
    have ha_sqrt : (1 : ℂ) / a ^ (1 / 2 : ℂ) = ((h / (√Real.pi * η₀) : ℝ) : ℂ) := by
      have ha_pos : 0 < Real.pi * η₀ ^ 2 / h ^ 2 := by positivity
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      have hcp : a ^ (1 / 2 : ℂ) = ((√(Real.pi * η₀ ^ 2 / h ^ 2) : ℝ) : ℂ) := by
        dsimp only [a]; rw [h12, ← Complex.ofReal_cpow ha_pos.le, Real.sqrt_eq_rpow]
      have hsq : √(Real.pi * η₀ ^ 2 / h ^ 2) = √Real.pi * η₀ / h := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
          Real.sqrt_sq hη₀_pos.le, Real.sqrt_sq hh.le]
      rw [hcp, hsq]; push_cast; field_simp
    rw [ha_sqrt, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hexp :
        -Real.pi / a * ((j : ℂ) + Complex.I * b) ^ 2 =
          ((-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2 : ℝ) : ℂ) := by
      dsimp only [a, b]; push_cast
      have hI : Complex.I * (Complex.I * ((x : ℂ) / (h : ℂ))) = -((x : ℂ) / (h : ℂ)) := by
        rw [← mul_assoc, Complex.I_mul_I]; ring
      rw [hI]; field_simp; ring
    rw [hexp, ← Complex.ofReal_exp]
    push_cast
    rfl
  let r : ℝ := η₀ / h
  have hr : 1 ≤ r := (one_le_div hh).mpr hη₀
  let q : ℝ := Real.exp (-Real.pi ^ 2 * r ^ 2)
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.two_le_pi])
  have hgn_norm : ∀ n : ℤ, ‖g n‖ = Real.exp (-Real.pi ^ 2 * r ^ 2 * (n : ℝ) ^ 2) := fun n ↦ by
    dsimp only [g, a, b]
    rw [Complex.norm_exp]
    congr 1
    have h1 : -Real.pi * ((Real.pi * η₀ ^ 2 / h ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * ((x / h : ℝ) : ℂ)) * (n : ℂ) =
        ((-Real.pi ^ 2 * (η₀ / h) ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * Real.pi * (x / h) * (n : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.add_re, Complex.ofReal_re, mul_comm Complex.I, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero]
  have hg_sum : Summable g := by
    have hgeom := summable_geometric_of_lt_one hq_nonneg hq_lt_one
    have hq_int : Summable (fun n : ℤ ↦ q ^ n.natAbs) :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using hgeom, by simpa [Int.natAbs_neg] using hgeom⟩
    refine Summable.of_norm_bounded hq_int fun n ↦ ?_
    rw [hgn_norm n]
    have hle : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by norm_num) n.natAbs
      simpa [Int.natAbs_sq] using hnat
    have hpr : 0 ≤ Real.pi ^ 2 * r ^ 2 := by positivity
    calc Real.exp (-Real.pi ^ 2 * r ^ 2 * (n : ℝ) ^ 2)
        ≤ Real.exp (-Real.pi ^ 2 * r ^ 2 * (n.natAbs : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [hpr, hle])
      _ = q ^ n.natAbs := by dsimp only [q]; rw [← Real.exp_nat_mul]; ring_nf
  have hsplit := tsum_int_eq_zero_add_tsum_pnat hg_sum
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hsplit
  have hdiff_norm :
      |1 - ∑' j : ℤ, (h / (√Real.pi * η₀)) * Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2)| =
        ‖(∑' n : ℕ+, g n) + (∑' n : ℕ+, g (-n))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_one,
      hS_eq, hsplit]
    have : (1 : ℂ) - (1 + ∑' n : ℕ+, g n + ∑' n : ℕ+, g (-n)) =
        -(∑' n : ℕ+, g n + ∑' n : ℕ+, g (-n)) := by ring
    rw [this, norm_neg]
  have hp1 : Summable (fun n : ℕ+ ↦ g n) :=
    summable_pnat_iff_summable_nat.mpr (summable_int_iff_summable_nat_and_neg.mp hg_sum).1
  have hp2 : Summable (fun n : ℕ+ ↦ g (-n)) :=
    summable_pnat_iff_summable_nat.mpr (summable_int_iff_summable_nat_and_neg.mp hg_sum).2
  have htri :
      ‖(∑' n : ℕ+, g n) + (∑' n : ℕ+, g (-n))‖ ≤ 2 * ∑' n : ℕ+, ‖g n‖ := by
    have hadd := (norm_add_le _ _).trans
      (add_le_add (norm_tsum_le_tsum_norm hp1.norm) (norm_tsum_le_tsum_norm hp2.norm))
    have heven : (fun n : ℕ+ ↦ ‖g (-n)‖) = fun n : ℕ+ ↦ ‖g n‖ := by
      ext n; rw [hgn_norm (-n), hgn_norm n]; simp
    rw [heven, ← two_mul] at hadd
    exact hadd
  have htail_nat : (∑' n : ℕ+, ‖g n‖) ≤ ∑' k : ℕ, q ^ (k + 1) := by
    rw [show (fun n : ℕ+ ↦ ‖g n‖) = fun n : ℕ+ ↦ ‖g ((n : ℕ) : ℤ)‖ from rfl,
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ ‖g (k : ℤ)‖)]
    have hs1 : Summable (fun k : ℕ ↦ ‖g (((k + 1 : ℕ) : ℤ))‖) :=
      (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hg_sum.norm).1
    have hs2 : Summable (fun k : ℕ ↦ q ^ (k + 1)) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_right q
    refine hs1.tsum_le_tsum (fun k ↦ ?_) hs2
    rw [hgn_norm (k + 1 : ℕ)]
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by norm_num) (k + 1)
    have hpr : 0 ≤ Real.pi ^ 2 * r ^ 2 := by positivity
    calc Real.exp (-Real.pi ^ 2 * r ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ Real.exp (-Real.pi ^ 2 * r ^ 2 * ((k + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [hpr, hle])
      _ = q ^ (k + 1) := by dsimp only [q]; rw [← Real.exp_nat_mul]; ring_nf
  have hgeom_val : (∑' k : ℕ, q ^ (k + 1)) = q / (1 - q) := by
    simp only [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one]
    ring
  have hq_exp : q ≤ Real.exp (-r ^ 2) := by
    dsimp only [q]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
  have hq_denom : 1 - Real.exp (-Real.pi ^ 2) ≤ 1 - q := by
    have hq_le : q ≤ Real.exp (-Real.pi ^ 2) := by
      dsimp only [q]
      exact Real.exp_le_exp.mpr
        (by nlinarith [sq_nonneg Real.pi, show (1 : ℝ) ≤ r ^ 2 by nlinarith])
    linarith
  have hdenom_pos : 0 < 1 - Real.exp (-Real.pi ^ 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  calc |1 - ∑' j : ℤ, (h / (√Real.pi * η₀)) * Real.exp (-(x - (j : ℝ) * h) ^ 2 / η₀ ^ 2)|
      = ‖(∑' n : ℕ+, g n) + (∑' n : ℕ+, g (-n))‖ := hdiff_norm
    _ ≤ 2 * ∑' n : ℕ+, ‖g n‖ := htri
    _ ≤ 2 * ∑' k : ℕ, q ^ (k + 1) := by gcongr
    _ = 2 * (q / (1 - q)) := by rw [hgeom_val]
    _ ≤ (2 / (1 - Real.exp (-Real.pi ^ 2))) * Real.exp (-r ^ 2) := by
        rw [show (2 / (1 - Real.exp (-Real.pi ^ 2))) * Real.exp (-r ^ 2) =
          2 * (Real.exp (-r ^ 2) / (1 - Real.exp (-Real.pi ^ 2))) by ring]
        gcongr

/-- Plane-wave initial beam-width relation `i / Q₀ = 2 i / (ω η₀²) ↔ η₀ = √(2 Q₀ / ω)` for
`Q₀, ω, η₀ > 0`. -/
theorem beamWidth_initial_relation {Q₀ ω η₀ : ℝ} (hQ₀ : 0 < Q₀) (hω : 0 < ω) (hη₀ : 0 < η₀) :
    (Complex.I / (Q₀ : ℂ) = 2 * Complex.I / ((ω : ℂ) * (η₀ : ℂ) ^ 2)) ↔
      η₀ = √(2 * Q₀ / ω) := by
  have hQ_c : (Q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ₀.ne'
  have hωη_c : (ω : ℂ) * (η₀ : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hη₀.ne'))
  constructor
  · intro heq
    have hmul : Complex.I * ((ω : ℂ) * (η₀ : ℂ) ^ 2) = Complex.I * (2 * (Q₀ : ℂ)) := by
      have h1 := heq; rw [div_eq_div_iff hQ_c hωη_c] at h1; linear_combination h1
    have hc : ((ω * η₀ ^ 2 : ℝ) : ℂ) = ((2 * Q₀ : ℝ) : ℂ) := by
      push_cast; exact mul_left_cancel₀ Complex.I_ne_zero hmul
    have hr : ω * η₀ ^ 2 = 2 * Q₀ := Complex.ofReal_inj.mp hc
    have hsq : η₀ ^ 2 = 2 * Q₀ / ω := (eq_div_iff hω.ne').mpr (by linarith)
    rw [← hsq, Real.sqrt_sq hη₀.le]
  · intro heq
    have hsq : η₀ ^ 2 = 2 * Q₀ / ω := by rw [heq, Real.sq_sqrt (by positivity)]
    have hr : ω * η₀ ^ 2 = 2 * Q₀ := by rw [hsq]; field_simp
    have hc : (ω : ℂ) * (η₀ : ℂ) ^ 2 = 2 * (Q₀ : ℂ) := by exact_mod_cast hr
    rw [hc]; field_simp

/-- **Central-ray phase orthogonality**: if `ϕ(X(t, s), s) = t`, `∂_s X ⊥ ∂_t X`, and
`∇_x ϕ ∥ ∂_t X`, then `∂_s ϕ(X(t, s), s) = 0`. -/
theorem phiy0_of_orthog {Xray : ℝ × ℝ → ℝ × ℝ} {ϕ : (ℝ × ℝ) × ℝ → ℂ} {t s : ℝ}
    (hX : ContDiff ℝ 1 Xray) (hϕ : ContDiff ℝ 1 ϕ)
    (hval : ∀ s' : ℝ, ϕ (Xray (t, s'), s') = (t : ℂ))
    (horth : (partialSnd Xray (t, s)).1 * (partialFst Xray (t, s)).1 +
      (partialSnd Xray (t, s)).2 * (partialFst Xray (t, s)).2 = 0)
    (hpar : ∃ lam : ℂ,
      partialFst (fun x ↦ ϕ (x, s)) (Xray (t, s)) = lam * ((partialFst Xray (t, s)).1 : ℂ) ∧
      partialSnd (fun x ↦ ϕ (x, s)) (Xray (t, s)) = lam * ((partialFst Xray (t, s)).2 : ℂ)) :
    deriv (fun s' ↦ ϕ (Xray (t, s), s')) s = 0 := by
  let x₀ : ℝ × ℝ := Xray (t, s)
  let L : (ℝ × ℝ) × ℝ →L[ℝ] ℂ := fderiv ℝ ϕ (x₀, s)
  have hϕ_fderiv : HasFDerivAt ϕ L (x₀, s) :=
    ((hϕ.differentiable one_ne_zero) (x₀, s)).hasFDerivAt
  have hX_deriv : HasDerivAt (fun s' ↦ Xray (t, s')) (partialSnd Xray (t, s)) s := by
    have hX_fderiv : HasFDerivAt Xray (fderiv ℝ Xray (t, s)) (t, s) :=
      ((hX.differentiable one_ne_zero) (t, s)).hasFDerivAt
    have hpair : HasDerivAt (fun s' : ℝ ↦ (t, s')) (0, 1) s := by
      simpa only [id_eq] using (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    have hcomp := hX_fderiv.comp_hasDerivAt s hpair
    have hL : (fderiv ℝ Xray (t, s)) (0, 1) = partialSnd Xray (t, s) := hcomp.deriv.symm
    simpa only [Function.comp_def, hL] using hcomp
  have hcomp_deriv : HasDerivAt (fun s' ↦ ϕ (Xray (t, s'), s'))
      (L (partialSnd Xray (t, s), 1)) s := by
    have hpair : HasDerivAt (fun s' : ℝ ↦ (Xray (t, s'), s')) (partialSnd Xray (t, s), 1) s := by
      simpa only [id_eq] using hX_deriv.prodMk (hasDerivAt_id s)
    have hcomp : HasDerivAt (ϕ ∘ fun s' ↦ (Xray (t, s'), s')) (L (partialSnd Xray (t, s), 1)) s :=
      hϕ_fderiv.comp_hasDerivAt_of_eq s hpair rfl
    simpa only [Function.comp_def] using hcomp
  have hconst_deriv : HasDerivAt (fun s' ↦ ϕ (Xray (t, s'), s')) 0 s := by
    have hfun : (fun s' ↦ ϕ (Xray (t, s'), s')) = fun _ ↦ (t : ℂ) := funext hval
    rw [hfun]; exact hasDerivAt_const s (t : ℂ)
  have hL_zero : L (partialSnd Xray (t, s), 1) = 0 := hcomp_deriv.unique hconst_deriv
  have hL_fst : L ((1, 0), 0) = partialFst (fun x ↦ ϕ (x, s)) x₀ := by
    have hpair : HasDerivAt (fun u : ℝ ↦ ((u, x₀.2), s)) ((1, 0), 0) x₀.1 := by
      simpa only [id_eq] using
        ((hasDerivAt_id x₀.1).prodMk (hasDerivAt_const x₀.1 x₀.2)).prodMk
          (hasDerivAt_const x₀.1 s)
    exact (hϕ_fderiv.comp_hasDerivAt x₀.1 hpair).deriv.symm
  have hL_snd : L ((0, 1), 0) = partialSnd (fun x ↦ ϕ (x, s)) x₀ := by
    have hpair : HasDerivAt (fun v : ℝ ↦ ((x₀.1, v), s)) ((0, 1), 0) x₀.2 := by
      simpa only [id_eq] using
        ((hasDerivAt_const x₀.2 x₀.1).prodMk (hasDerivAt_id x₀.2)).prodMk
          (hasDerivAt_const x₀.2 s)
    exact (hϕ_fderiv.comp_hasDerivAt x₀.2 hpair).deriv.symm
  have hL_s : L ((0, 0), 1) = deriv (fun s' ↦ ϕ (x₀, s')) s := by
    have hpair : HasDerivAt (fun s' : ℝ ↦ (x₀, s')) (((0 : ℝ × ℝ), (1 : ℝ))) s := by
      simpa only [id_eq] using (hasDerivAt_const s x₀).prodMk (hasDerivAt_id s)
    exact (hϕ_fderiv.comp_hasDerivAt s hpair).deriv.symm
  have hvec : (partialSnd Xray (t, s), (1 : ℝ)) =
      (partialSnd Xray (t, s)).1 • ((1, 0), (0 : ℝ)) +
      (partialSnd Xray (t, s)).2 • ((0, 1), (0 : ℝ)) + ((0, 0), (1 : ℝ)) := by ext <;> simp
  rw [hvec, L.map_add, L.map_add, L.map_smul, L.map_smul, hL_fst, hL_snd, hL_s] at hL_zero
  obtain ⟨lam, hpar1, hpar2⟩ := hpar
  rw [hpar1, hpar2, Complex.real_smul, Complex.real_smul] at hL_zero
  have horth_c : ((partialSnd Xray (t, s)).1 : ℂ) * ((partialFst Xray (t, s)).1 : ℂ) +
      ((partialSnd Xray (t, s)).2 : ℂ) * ((partialFst Xray (t, s)).2 : ℂ) = 0 := by
    exact_mod_cast horth
  linear_combination hL_zero - lam * horth_c

end PlaneWaveAndCentralRay

/-! ### 4. Superposition Definitions and Standing Assumptions `(A1)`–`(A5)` -/

section SuperpositionAndAssumptions

/-- Effective asymptotic order `q* = 2(⌊q/2⌋ + 1)` governing the Gaussian beam error exponent. -/
def qStar (q : ℕ) : ℕ :=
  2 * (q / 2 + 1)

/-- Definitional unfolding of `qStar`. -/
theorem qStar_def (q : ℕ) : qStar q = 2 * (q / 2 + 1) := rfl

/-- Explicit even/odd characterization of `qStar`. -/
theorem qStar_eq_ite (q : ℕ) : qStar q = if Even q then q + 2 else q + 1 := by
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : Even (k + k) := ⟨k, rfl⟩
    simp only [qStar, hk, ↓reduceIte]; omega
  · have hk : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    simp only [qStar, hk, ↓reduceIte]; omega

/-- Spatial Taylor polynomial of `x ↦ A_k(x, s)` of degree `order` expanded around `X(s)`. -/
def ATildeTerm (Ak : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (order : ℕ) (x s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (order + 1),
    iteratedDeriv j (fun u ↦ Ak (u, s)) (X s) * (((x - X s : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ))

/-- Definitional unfolding of `ATildeTerm`. -/
theorem ATildeTerm_def (Ak : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (order : ℕ) (x s : ℝ) :
    ATildeTerm Ak X order x s =
      ∑ j ∈ Finset.range (order + 1),
        iteratedDeriv j (fun u ↦ Ak (u, s)) (X s) *
          (((x - X s : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) := rfl

/-- Exact identification of `ATildeTerm` with `taylorWithinEval`. -/
theorem ATildeTerm_eq_taylorWithinEval (Ak : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (order : ℕ) (x s : ℝ) :
    ATildeTerm Ak X order x s =
      taylorWithinEval (fun u ↦ Ak (u, s)) order Set.univ (X s) x := by
  rw [ATildeTerm_def, taylorWithinEval_univ_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_sub]
  ring

/-- Taylor-expanded `(q + 1)`-th order WKBJ amplitude `Ã_q(x, s)`. -/
def ATilde (A : ℕ → ℝ × ℝ → ℂ) (X : ℝ → ℝ) (q : ℕ) (ω x s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (q / 2 + 1),
    ATildeTerm (A k) X (q - 2 * k) x s * (Complex.I * (ω : ℂ)) ^ (-(k : ℤ))

/-- Definitional unfolding of `ATilde`. -/
theorem ATilde_def (A : ℕ → ℝ × ℝ → ℂ) (X : ℝ → ℝ) (q : ℕ) (ω x s : ℝ) :
    ATilde A X q ω x s =
      ∑ k ∈ Finset.range (q / 2 + 1),
        ATildeTerm (A k) X (q - 2 * k) x s * (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) := rfl

/-- Exact `(q + 1)`-th order WKBJ amplitude sum `A(x, s) = ∑_{k ≤ ⌊q/2⌋} A_k(x, s) (i ω)^{-k}`. -/
def AExact (A : ℕ → ℝ × ℝ → ℂ) (q : ℕ) (ω x s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (q / 2 + 1), A k (x, s) * (Complex.I * (ω : ℂ)) ^ (-(k : ℤ))

/-- Definitional unfolding of `AExact`. -/
theorem AExact_def (A : ℕ → ℝ × ℝ → ℂ) (q : ℕ) (ω x s : ℝ) :
    AExact A q ω x s =
      ∑ k ∈ Finset.range (q / 2 + 1), A k (x, s) * (Complex.I * (ω : ℂ)) ^ (-(k : ℤ)) := rfl

/-- Taylor-expanded phase `φ̃_q(x, s)` of degree `q + 2` expanded around `X(s)`. -/
def phiTilde (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (q : ℕ) (x s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (q + 3),
    iteratedDeriv j (fun u ↦ ϕ (u, s)) (X s) * (((x - X s : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ))

/-- Definitional unfolding of `phiTilde`. -/
theorem phiTilde_def (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (q : ℕ) (x s : ℝ) :
    phiTilde ϕ X q x s =
      ∑ j ∈ Finset.range (q + 3),
        iteratedDeriv j (fun u ↦ ϕ (u, s)) (X s) *
          (((x - X s : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) := rfl

/-- Exact identification of `phiTilde` with `taylorWithinEval` of degree `q + 2`. -/
theorem phiTilde_eq_taylorWithinEval (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (q : ℕ) (x s : ℝ) :
    phiTilde ϕ X q x s =
      taylorWithinEval (fun u ↦ ϕ (u, s)) (q + 2) Set.univ (X s) x := by
  rw [phiTilde_def, taylorWithinEval_univ_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_sub]
  ring

/-- Imaginary part of the second spatial derivative `Im φ_{xx}(x, m(x))` on the central ray. -/
def imPhiXX (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  (iteratedDeriv 2 (fun u ↦ ϕ (u, m x)) x).im

/-- Definitional unfolding of `imPhiXX`. -/
theorem imPhiXX_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (x : ℝ) :
    imPhiXX ϕ m x = (iteratedDeriv 2 (fun u ↦ ϕ (u, m x)) x).im := rfl

/-- Local Gaussian beam width `η(x) = (ω Im φ_{xx}(x, m(x)))^{-1/2}`. -/
def beamWidth (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (ω x : ℝ) : ℝ := (Real.sqrt (ω * imPhiXX ϕ m x))⁻¹

/-- Definitional unfolding of `beamWidth`. -/
theorem beamWidth_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (ω x : ℝ) :
    beamWidth ϕ m ω x = (Real.sqrt (ω * imPhiXX ϕ m x))⁻¹ := rfl

/-- Positivity of `beamWidth` when `ω > 0` and `imPhiXX ϕ m x > 0`. -/
theorem beamWidth_pos {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {ω x : ℝ}
    (hω : 0 < ω) (him : 0 < imPhiXX ϕ m x) : 0 < beamWidth ϕ m ω x := by
  rw [beamWidth_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hω him))

/-- Fundamental identity `ω * η(x)² * Im φ_{xx}(x, m(x)) = 1` when `ω > 0` and `imPhiXX > 0`. -/
theorem mul_beamWidth_sq_mul_imPhiXX {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {ω x : ℝ}
    (hω : 0 < ω) (him : 0 < imPhiXX ϕ m x) : ω * beamWidth ϕ m ω x ^ 2 * imPhiXX ϕ m x = 1 := by
  rw [beamWidth_def, inv_pow, Real.sq_sqrt (mul_pos hω him).le]
  have hne : ω * imPhiXX ϕ m x ≠ 0 := (mul_pos hω him).ne'
  field_simp

/-- Continuous Gaussian beam superposition integral `u_s(x)`. -/
def uSup (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ) (q : ℕ) (ω x : ℝ) : ℂ :=
  (Real.sqrt ω : ℂ) *
    ∫ s : ℝ, (cutoff (X s - x) : ℂ) * AExact A q ω x s *
      Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s))

/-- Definitional unfolding of `uSup`. -/
theorem uSup_def (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ) (q : ℕ) (ω x : ℝ) :
    uSup A ϕ X cutoff q ω x =
      (Real.sqrt ω : ℂ) *
        ∫ s : ℝ, (cutoff (X s - x) : ℂ) * AExact A q ω x s *
          Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s)) := rfl

/-- Continuous Taylor-expanded Gaussian beam superposition integral `ũ_s(x)`. -/
def uTildeSup (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ) (q : ℕ) (ω x : ℝ) : ℂ :=
  (Real.sqrt ω : ℂ) *
    ∫ s : ℝ, (cutoff (X s - x) : ℂ) * ATilde A X q ω x s *
      Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s)

/-- Definitional unfolding of `uTildeSup`. -/
theorem uTildeSup_def (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ)
    (q : ℕ) (ω x : ℝ) :
    uTildeSup A ϕ X cutoff q ω x =
      (Real.sqrt ω : ℂ) *
        ∫ s : ℝ, (cutoff (X s - x) : ℂ) * ATilde A X q ω x s *
          Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s) := rfl

/-- Discretized Taylor-expanded Gaussian beam superposition sum `ũ_s^D(x)`. -/
def uTildeDisc (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ)
    (q : ℕ) (ω h x : ℝ) : ℂ :=
  (Real.sqrt ω : ℂ) * (h : ℂ) *
    ∑' j : ℤ, (cutoff (X ((j : ℝ) * h) - x) : ℂ) * ATilde A X q ω x ((j : ℝ) * h) *
      Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x ((j : ℝ) * h))

/-- Definitional unfolding of `uTildeDisc`. -/
theorem uTildeDisc_def (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ)
    (q : ℕ) (ω h x : ℝ) :
    uTildeDisc A ϕ X cutoff q ω h x =
      (Real.sqrt ω : ℂ) * (h : ℂ) *
        ∑' j : ℤ, (cutoff (X ((j : ℝ) * h) - x) : ℂ) * ATilde A X q ω x ((j : ℝ) * h) *
          Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x ((j : ℝ) * h)) := rfl

/-- Taylor expansion error `E^T(x) = u_s(x) - ũ_s(x)`. -/
def taylorError (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ)
    (q : ℕ) (ω x : ℝ) : ℂ :=
  uSup A ϕ X cutoff q ω x - uTildeSup A ϕ X cutoff q ω x

/-- Definitional unfolding of `taylorError`. -/
theorem taylorError_def (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ)
    (q : ℕ) (ω x : ℝ) :
    taylorError A ϕ X cutoff q ω x =
      uSup A ϕ X cutoff q ω x - uTildeSup A ϕ X cutoff q ω x := rfl

/-- Discretization error `E^D(x) = ũ_s(x) - ũ_s^D(x)`. -/
def discError (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ)
    (q : ℕ) (ω h x : ℝ) : ℂ :=
  uTildeSup A ϕ X cutoff q ω x - uTildeDisc A ϕ X cutoff q ω h x

/-- Definitional unfolding of `discError`. -/
theorem discError_def (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ)
    (q : ℕ) (ω h x : ℝ) :
    discError A ϕ X cutoff q ω h x =
      uTildeSup A ϕ X cutoff q ω x - uTildeDisc A ϕ X cutoff q ω h x := rfl

/-- Assumption `(A1)`: smoothness and boundedness of amplitudes, phase, and ray map. -/
def AssumpA1 (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (p q : ℕ) : Prop :=
  2 ≤ p ∧
    (∀ k ≤ q / 2, ContDiff ℝ (p + q + 2 - 2 * k : ℕ) (A k) ∧
      ∀ j ≤ p + q + 2 - 2 * k, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ j (A k) z‖ ≤ B) ∧
    ContDiff ℝ (p + q + 4 : ℕ) ϕ ∧
    ContDiff ℝ (p + 1 : ℕ) X ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)

/-- Definitional unfolding of `AssumpA1`. -/
theorem AssumpA1_def (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (p q : ℕ) :
    AssumpA1 A ϕ X p q ↔
      2 ≤ p ∧
        (∀ k ≤ q / 2, ContDiff ℝ (p + q + 2 - 2 * k : ℕ) (A k) ∧
          ∀ j ≤ p + q + 2 - 2 * k, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ j (A k) z‖ ≤ B) ∧
        ContDiff ℝ (p + q + 4 : ℕ) ϕ ∧
        ContDiff ℝ (p + 1 : ℕ) X ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B) := Iff.rfl

/-- Assumption `(A2)`: algebraic off-center growth of phase derivatives up to order `p + q + 4`. -/
def AssumpA2 (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (p q : ℕ) (pbar C : ℝ) : Prop :=
  0 ≤ pbar ∧ 0 < C ∧
    ∀ j ≤ p + q + 4, ∀ x s : ℝ, ‖iteratedFDeriv ℝ j ϕ (x, s)‖ ≤ C * (1 + |x - X s| ^ pbar)

/-- Definitional unfolding of `AssumpA2`. -/
theorem AssumpA2_def (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (p q : ℕ) (pbar C : ℝ) :
    AssumpA2 ϕ X p q pbar C ↔
      0 ≤ pbar ∧ 0 < C ∧
        ∀ j ≤ p + q + 4, ∀ x s : ℝ,
          ‖iteratedFDeriv ℝ j ϕ (x, s)‖ ≤ C * (1 + |x - X s| ^ pbar) := Iff.rfl

/-- Assumption `(A3)`: absence of caustics, `0 < c₀ ≤ X'(s) ≤ c₁`. -/
def AssumpA3 (X : ℝ → ℝ) (c₀X c₁X : ℝ) : Prop :=
  0 < c₀X ∧ ∀ s : ℝ, c₀X ≤ deriv X s ∧ deriv X s ≤ c₁X

/-- Definitional unfolding of `AssumpA3`. -/
theorem AssumpA3_def (X : ℝ → ℝ) (c₀X c₁X : ℝ) :
    AssumpA3 X c₀X c₁X ↔ 0 < c₀X ∧ ∀ s : ℝ, c₀X ≤ deriv X s ∧ deriv X s ≤ c₁X := Iff.rfl

/-- Assumption `(A4)` (phase non-degeneracy): `0 < c₀ ≤ Im φ_{xx}(X(s), s) ≤ c₁`. -/
def AssumpA4 (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (c₀φ c₁φ : ℝ) : Prop :=
  0 < c₀φ ∧
    ∀ s : ℝ, c₀φ ≤ (iteratedDeriv 2 (fun u ↦ ϕ (u, s)) (X s)).im ∧
      (iteratedDeriv 2 (fun u ↦ ϕ (u, s)) (X s)).im ≤ c₁φ

/-- Definitional unfolding of `AssumpA4`. -/
theorem AssumpA4_def (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) (c₀φ c₁φ : ℝ) :
    AssumpA4 ϕ X c₀φ c₁φ ↔
      0 < c₀φ ∧
        ∀ s : ℝ, c₀φ ≤ (iteratedDeriv 2 (fun u ↦ ϕ (u, s)) (X s)).im ∧
          (iteratedDeriv 2 (fun u ↦ ϕ (u, s)) (X s)).im ≤ c₁φ := Iff.rfl

/-- Under `AssumpA4`, if `X (m x) = x`, then `c₀φ ≤ imPhiXX ϕ m x ≤ c₁φ`. -/
theorem AssumpA4.imPhiXX_bounds {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {c₀φ c₁φ : ℝ}
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ) (hm : ∀ x : ℝ, X (m x) = x) (x : ℝ) :
    c₀φ ≤ imPhiXX ϕ m x ∧ imPhiXX ϕ m x ≤ c₁φ := by
  have hs := hA4.2 (m x)
  rwa [hm x] at hs

/-- Central-ray phase properties: `Im φ(X(s), s) = 0`, `Im φ_x(X(s), s) = 0`, and
`φ_s(X(s), s) = 0`. -/
def IsCentralRayPhase (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, (ϕ (X s, s)).im = 0 ∧ (partialFst ϕ (X s, s)).im = 0 ∧ partialSnd ϕ (X s, s) = 0

/-- Definitional unfolding of `IsCentralRayPhase`. -/
theorem IsCentralRayPhase_def (ϕ : ℝ × ℝ → ℂ) (X : ℝ → ℝ) :
    IsCentralRayPhase ϕ X ↔
      ∀ s : ℝ, (ϕ (X s, s)).im = 0 ∧ (partialFst ϕ (X s, s)).im = 0 ∧
        partialSnd ϕ (X s, s) = 0 := Iff.rfl

/-- Assumption `(A5)`: `C^∞` cutoff equal to `1` on `|t| ≤ α / 2` and `0` for `|t| > α`. -/
def AssumpA5 (α : ℝ) (cutoff : ℝ → ℝ) : Prop :=
  0 < α ∧ ContDiff ℝ (⊤ : ℕ∞) cutoff ∧ (∀ t : ℝ, |t| ≤ α / 2 → cutoff t = 1) ∧
    (∀ t : ℝ, α < |t| → cutoff t = 0)

/-- Definitional unfolding of `AssumpA5`. -/
theorem AssumpA5_def (α : ℝ) (cutoff : ℝ → ℝ) :
    AssumpA5 α cutoff ↔
      0 < α ∧ ContDiff ℝ (⊤ : ℕ∞) cutoff ∧ (∀ t : ℝ, |t| ≤ α / 2 → cutoff t = 1) ∧
        (∀ t : ℝ, α < |t| → cutoff t = 0) := Iff.rfl

/-- Explicit `C^∞` radial cutoff built from `Real.smoothTransition`. -/
def smoothRadialCutoff (α t : ℝ) : ℝ :=
  Real.smoothTransition ((α ^ 2 - t ^ 2) / (3 * α ^ 2 / 4))

/-- Definitional unfolding of `smoothRadialCutoff`. -/
theorem smoothRadialCutoff_def (α t : ℝ) :
    smoothRadialCutoff α t = Real.smoothTransition ((α ^ 2 - t ^ 2) / (3 * α ^ 2 / 4)) := rfl

/-- For every `α > 0`, `smoothRadialCutoff α` satisfies `AssumpA5 α`. -/
theorem assumpA5_smoothRadialCutoff {α : ℝ} (hα : 0 < α) :
    AssumpA5 α (smoothRadialCutoff α) := by
  refine ⟨hα, Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _), ?_, ?_⟩
  · intro t ht
    rw [smoothRadialCutoff_def]
    apply Real.smoothTransition.one_of_one_le
    have habs : |t| ^ 2 ≤ (α / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at habs
    rw [one_le_div (by positivity)]
    linarith
  · intro t ht
    rw [smoothRadialCutoff_def]
    apply Real.smoothTransition.zero_of_nonpos
    have habs : α ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ ht hα.le (by norm_num)
    rw [sq_abs] at habs
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- **Joint intended-domain non-vacuity witness**: constructs an explicit non-constant
amplitude `A`, non-quadratic complex cubic phase `ϕ`, non-unit ray map `X(s) = 2s`, and smooth
cutoff `cutoff` satisfying `AssumpA1`–`AssumpA5` and `IsCentralRayPhase` simultaneously. -/
theorem intendedDomain_witness :
    ∃ (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ),
      AssumpA1 A ϕ X 2 0 ∧ AssumpA2 ϕ X 2 0 3 2187 ∧ AssumpA3 X 2 2 ∧ AssumpA4 ϕ X 1 1 ∧
        IsCentralRayPhase ϕ X ∧ AssumpA5 1 cutoff ∧
        X 1 ≠ X 0 ∧ A 0 (1, 0) ≠ A 0 (0, 0) ∧ 0 < (ϕ (1, 0)).im ∧
        beamWidth ϕ (fun x ↦ x / 2) 4 0 = 1 / 2 := by
  let A : ℕ → ℝ × ℝ → ℂ := fun k z ↦ if k = 0 then ((Real.sin z.1 + 2 : ℝ) : ℂ) else 0
  let ψ : ℝ → ℂ := fun u ↦
    1 + ((1 + Complex.I) / 2) * (u : ℂ) ^ 2 + (1 / 6 : ℂ) * (u : ℂ) ^ 3
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ - (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let ϕ : ℝ × ℝ → ℂ := fun z ↦ ψ (L z)
  let X : ℝ → ℝ := fun s ↦ 2 * s
  let cutoff : ℝ → ℝ := smoothRadialCutoff 1
  have hL_apply : ∀ x s : ℝ, L (x, s) = x - 2 * s := fun x s ↦ by simp [L, smul_eq_mul]
  have hL_norm : ‖L‖ ≤ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound L (by norm_num) fun p ↦ ?_
    have hp1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
    have hp2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
    calc ‖L p‖ = |p.1 - 2 * p.2| := by simp [L, Real.norm_eq_abs, smul_eq_mul]
      _ ≤ |p.1| + |2 * p.2| := abs_sub _ _
      _ = |p.1| + 2 * |p.2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 3 * ‖p‖ := by linarith
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have hof : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (u : ℂ)) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.add (contDiff_const.mul (hof.pow 2))).add (contDiff_const.mul (hof.pow 3))
  have hϕ_cd : ContDiff ℝ (⊤ : ℕ∞) ϕ := hψ_cd.comp L.contDiff
  have hX_cd : ContDiff ℝ (⊤ : ℕ∞) X := contDiff_const.mul contDiff_id
  have hψ_d1 : deriv ψ = fun u : ℝ ↦ (1 + Complex.I) * (u : ℂ) + (1 / 2 : ℂ) * (u : ℂ) ^ 2 := by
    ext u
    have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hd1 := (hu.fun_pow 2).const_mul ((1 + Complex.I) / 2)
    have hd2 := (hu.fun_pow 3).const_mul (1 / 6 : ℂ)
    convert (((hasDerivAt_const u (1 : ℂ)).fun_add hd1).fun_add hd2).deriv using 1; ring
  have hψ_d2 : iteratedDeriv 2 ψ = fun u : ℝ ↦ (1 + Complex.I) + (u : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hψ_d1]
    ext u
    have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    convert ((hu.const_mul (1 + Complex.I)).fun_add ((hu.fun_pow 2).const_mul (1 / 2 : ℂ))).deriv
      using 1; ring
  have hψ_d3 : iteratedDeriv 3 ψ = fun _ : ℝ ↦ (1 : ℂ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hψ_d2]
    ext u
    have h := (hasDerivAt_const u (1 + Complex.I)).fun_add Complex.ofRealCLM.hasDerivAt
    simpa only [zero_add, Complex.ofRealCLM_apply, Complex.ofReal_one] using h.deriv
  have hψ_d4 : ∀ k : ℕ, 4 ≤ k → iteratedDeriv k ψ = fun _ : ℝ ↦ (0 : ℂ) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    clear hk
    induction m with
    | zero => rw [iteratedDeriv_succ, hψ_d3]; ext u; simp
    | succ m ih =>
      rw [show m + 1 + 4 = (m + 4) + 1 by omega, iteratedDeriv_succ, ih]; ext u; simp
  let g₀ : ℝ → ℂ := fun u ↦ ((Real.sin u + 2 : ℝ) : ℂ)
  have hg₀_cd : ContDiff ℝ (⊤ : ℕ∞) g₀ :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.add contDiff_const)
  have hg₀_deriv : ∀ j (t : ℝ),
      iteratedDeriv j g₀ t = ((iteratedDeriv j (fun u : ℝ ↦ Real.sin u + 2) t : ℝ) : ℂ) := by
    intro j
    induction j with
    | zero => intro t; simp [g₀]
    | succ j ihj =>
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hf_diff : Differentiable ℝ (iteratedDeriv j (fun u : ℝ ↦ Real.sin u + 2)) := by
        cases j with
        | zero => exact Real.differentiable_sin.add_const 2
        | succ j' =>
          have heq : iteratedDeriv (j' + 1) (fun u : ℝ ↦ Real.sin u + 2) =
              iteratedDeriv (j' + 1) Real.sin := by
            ext u; rw [iteratedDeriv_succ', iteratedDeriv_succ']; simp
          rw [heq]; exact Real.differentiable_iteratedDeriv_sin (j' + 1)
      have hfn : iteratedDeriv j g₀ =
          fun s ↦ ((iteratedDeriv j (fun u : ℝ ↦ Real.sin u + 2) s : ℝ) : ℂ) := funext ihj
      rw [hfn]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf_diff t).hasDerivAt).deriv
  have hX_deriv1 : ∀ s : ℝ, deriv X s = 2 := fun s ↦ by
    have : HasDerivAt X 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact this.deriv
  have hA1 : AssumpA1 A ϕ X 2 0 := by
    refine ⟨le_rfl, ?_, hϕ_cd.of_le (WithTop.coe_le_coe.mpr le_top),
      hX_cd.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hA0_eq : A 0 = g₀ ∘ ContinuousLinearMap.fst ℝ ℝ ℝ := by ext z; simp [A, g₀]
      refine ⟨?_, ?_⟩
      · rw [hA0_eq]
        exact (hg₀_cd.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff).of_le
          (WithTop.coe_le_coe.mpr le_top)
      · intro j _
        refine ⟨3, fun z ↦ ?_⟩
        rw [hA0_eq, (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hg₀_cd z
          (WithTop.coe_le_coe.mpr le_top)]
        have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simpa using norm_fst_le p
        have hnorm1 : ‖(iteratedFDeriv ℝ j g₀ z.1).compContinuousLinearMap
            (fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ ‖iteratedDeriv j g₀ z.1‖ := by
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          have hprod : ∏ _ : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
            calc ∏ _ : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ ∏ _ : Fin j, (1 : ℝ) := by gcongr
              _ = 1 := by simp
          exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _)
        refine hnorm1.trans ?_
        rw [hg₀_deriv j z.1, Complex.norm_real, Real.norm_eq_abs]
        cases j with
        | zero =>
          rw [iteratedDeriv_zero]
          calc |Real.sin z.1 + 2| ≤ |Real.sin z.1| + |(2 : ℝ)| := abs_add_le _ _
            _ ≤ 1 + 2 := by gcongr; exacts [Real.abs_sin_le_one _, by norm_num]
            _ = 3 := by norm_num
        | succ j' =>
          have hsin_eq : iteratedDeriv (j' + 1) (fun u : ℝ ↦ Real.sin u + 2) =
              iteratedDeriv (j' + 1) Real.sin := by
            ext u; rw [iteratedDeriv_succ', iteratedDeriv_succ']; simp
          rw [hsin_eq]
          exact (Real.abs_iteratedDeriv_sin_le_one (j' + 1) z.1).trans (by norm_num)
    · intro j hj1 _
      refine ⟨2, fun s ↦ ?_⟩
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => rw [iteratedDeriv_one, hX_deriv1]; norm_num
        | succ j'' =>
          rw [iteratedDeriv_succ', show deriv X = fun _ ↦ (2 : ℝ) from funext hX_deriv1,
            iteratedDeriv_const]; norm_num
  have hA2 : AssumpA2 ϕ X 2 0 3 2187 := by
    refine ⟨by norm_num, by norm_num, fun j hj x s ↦ ?_⟩
    have hcomp := L.iteratedFDeriv_comp_right hψ_cd (x, s) (i := j)
      (WithTop.coe_le_coe.mpr le_top)
    change iteratedFDeriv ℝ j ϕ (x, s) =
      (iteratedFDeriv ℝ j ψ (L (x, s))).compContinuousLinearMap fun _ ↦ L at hcomp
    rw [hcomp, hL_apply]
    have hnorm1 : ‖(iteratedFDeriv ℝ j ψ (x - 2 * s)).compContinuousLinearMap fun _ ↦ L‖ ≤
        ‖iteratedDeriv j ψ (x - 2 * s)‖ * (3 : ℝ) ^ 6 := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hprod : ∏ _ : Fin j, ‖L‖ ≤ (3 : ℝ) ^ 6 := by
        calc ∏ _ : Fin j, ‖L‖ ≤ ∏ _ : Fin j, (3 : ℝ) := by gcongr
          _ = (3 : ℝ) ^ j := by simp
          _ ≤ (3 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    let r : ℝ := |x - 2 * s|
    have hr_nonneg : 0 ≤ r := abs_nonneg _
    have hpow_le : ∀ m : ℕ, m ≤ 3 → r ^ m ≤ 1 + r ^ 3 := fun m hm ↦ by
      rcases le_total r 1 with hr1 | hr1
      · exact (pow_le_pow_left₀ hr_nonneg hr1 m).trans_eq (one_pow m) |>.trans
          (le_add_of_nonneg_right (pow_nonneg hr_nonneg 3))
      · exact (pow_le_pow_right₀ hr1 hm).trans (le_add_of_nonneg_left zero_le_one)
    have hψ_bd : ‖iteratedDeriv j ψ (x - 2 * s)‖ ≤ 3 * (1 + r ^ 3) := by
      have h1I : ‖(1 : ℂ) + Complex.I‖ ≤ 2 :=
        (norm_add_le (1 : ℂ) Complex.I).trans (by norm_num)
      have h1I2 : ‖((1 : ℂ) + Complex.I) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_ofNat]; linarith
      rcases le_or_gt 4 j with hj4 | hj4
      · rw [hψ_d4 j hj4]; simp only [norm_zero]; positivity
      · have h2 := hpow_le 2 (by norm_num); have h3 := hpow_le 3 le_rfl
        have h1 := hpow_le 1 (by norm_num); have hr3_nonneg : 0 ≤ r ^ 3 := pow_nonneg hr_nonneg 3
        interval_cases j
        · rw [iteratedDeriv_zero]; dsimp only [ψ]
          have hn16 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
          have htri := (norm_add_le (1 + ((1 + Complex.I) / 2) * ((x - 2 * s : ℝ) : ℂ) ^ 2)
              ((1 / 6 : ℂ) * ((x - 2 * s : ℝ) : ℂ) ^ 3)).trans
            (add_le_add (norm_add_le (1 : ℂ)
              (((1 + Complex.I) / 2) * ((x - 2 * s : ℝ) : ℂ) ^ 2)) le_rfl)
          simp only [norm_one, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, hn16] at htri
          nlinarith [sq_nonneg r]
        · rw [iteratedDeriv_one, hψ_d1]; dsimp only
          have hn12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          have htri := norm_add_le ((1 + Complex.I) * ((x - 2 * s : ℝ) : ℂ))
            ((1 / 2 : ℂ) * ((x - 2 * s : ℝ) : ℂ) ^ 2)
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hn12] at htri
          nlinarith [hr_nonneg]
        · rw [hψ_d2]
          have htri := norm_add_le (1 + Complex.I) ((x - 2 * s : ℝ) : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs] at htri
          linarith
        · rw [hψ_d3, norm_one]; linarith
    have hrpow : |x - X s| ^ (3 : ℝ) = r ^ 3 := Real.rpow_natCast _ 3
    rw [hrpow]
    calc ‖(iteratedFDeriv ℝ j ψ (x - 2 * s)).compContinuousLinearMap fun _ ↦ L‖
        ≤ ‖iteratedDeriv j ψ (x - 2 * s)‖ * (3 : ℝ) ^ 6 := hnorm1
      _ ≤ (3 * (1 + r ^ 3)) * (3 : ℝ) ^ 6 := by gcongr
      _ = 2187 * (1 + r ^ 3) := by ring
  have hA3 : AssumpA3 X 2 2 := ⟨by norm_num, fun s ↦ by rw [hX_deriv1 s]; exact ⟨le_rfl, le_rfl⟩⟩
  have hslice_eq : ∀ s : ℝ, (fun u : ℝ ↦ ϕ (u, s)) = fun u : ℝ ↦ ψ (u - 2 * s) := fun s ↦ by
    ext u; simp [ϕ, hL_apply]
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
  have hd_sub : ∀ s u : ℝ, HasDerivAt (fun t : ℝ ↦ t - 2 * s) 1 u := fun s u ↦ by
    simpa only [id_eq] using (hasDerivAt_id u).sub_const (2 * s)
  have hslice_deriv : ∀ s : ℝ,
      deriv (fun u : ℝ ↦ ψ (u - 2 * s)) = fun u : ℝ ↦ deriv ψ (u - 2 * s) := fun s ↦
    funext fun u ↦ by
      have hc : HasDerivAt (ψ ∘ fun t : ℝ ↦ t - 2 * s) ((1 : ℝ) • deriv ψ (u - 2 * s)) u :=
        (hψ_diff (u - 2 * s)).hasDerivAt.scomp u (hd_sub s u)
      simpa only [Function.comp_def, one_smul] using hc.deriv
  have hA4 : AssumpA4 ϕ X 1 1 := by
    refine ⟨by norm_num, fun s ↦ ?_⟩
    rw [hslice_eq s]
    have hψd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by
      rw [hψ_d1]
      have hof : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (u : ℂ)) := Complex.ofRealCLM.contDiff
      exact (contDiff_const.mul hof).add (contDiff_const.mul (hof.pow 2))
    have h2' : deriv (fun u : ℝ ↦ deriv ψ (u - 2 * s)) =
        fun u : ℝ ↦ deriv (deriv ψ) (u - 2 * s) := funext fun u ↦ by
      have hd := (hψd_cd.differentiable (by simp)) (u - 2 * s)
      have hc : HasDerivAt (deriv ψ ∘ fun t : ℝ ↦ t - 2 * s)
          ((1 : ℝ) • deriv (deriv ψ) (u - 2 * s)) u :=
        hd.hasDerivAt.scomp u (hd_sub s u)
      simpa only [Function.comp_def, one_smul] using hc.deriv
    have h2eq : iteratedDeriv 2 (fun u : ℝ ↦ ψ (u - 2 * s)) (X s) = 1 + Complex.I := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hslice_deriv s, h2',
        show deriv (deriv ψ) = iteratedDeriv 2 ψ from by rw [iteratedDeriv_succ, iteratedDeriv_one],
        hψ_d2]
      simp [X]
    rw [h2eq]
    simp
  have hCR : IsCentralRayPhase ϕ X := fun s ↦ by
    have hval : ϕ (X s, s) = 1 := by simp [ϕ, ψ, X, hL_apply]
    have hfst : partialFst ϕ (X s, s) = 0 := by
      rw [partialFst_def, hslice_eq s, hslice_deriv s, hψ_d1]
      simp [X]
    have hsnd : partialSnd ϕ (X s, s) = 0 := by
      rw [partialSnd_def]
      dsimp only
      have hd : HasDerivAt (fun t : ℝ ↦ X s - 2 * t) (-2) s := by
        simpa only [id_eq, zero_sub, smul_eq_mul, mul_one] using
          (hasDerivAt_const s (X s)).fun_sub ((hasDerivAt_id s).const_mul (2 : ℝ))
      have heq : (fun t : ℝ ↦ ϕ (X s, t)) = fun t ↦ ψ (X s - 2 * t) := by
        ext t; simp [ϕ, hL_apply]
      have hsnd_d : deriv (fun t : ℝ ↦ ψ (X s - 2 * t)) s = (-2 : ℝ) • deriv ψ (X s - 2 * s) := by
        simpa only [Function.comp_def] using
          ((hψ_diff (X s - 2 * s)).hasDerivAt.scomp s hd).deriv
      rw [heq, hsnd_d, hψ_d1]
      simp [X]
    rw [hval, hfst, hsnd]
    simp
  refine ⟨A, ϕ, X, cutoff, hA1, hA2, hA3, hA4, hCR, assumpA5_smoothRadialCutoff zero_lt_one,
      ?_, ?_, ?_, ?_⟩
  · simp [X]
  · simp only [A, ↓reduceIte]
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re] at hre
    have hsin : Real.sin 1 = Real.sin 0 := by linarith
    rw [Real.sin_zero] at hsin
    have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one
      (lt_of_lt_of_le one_lt_two Real.two_le_pi)
    linarith
  · have him : (ϕ (1, 0)).im = 1 / 2 := by
      simp only [ϕ, ψ, hL_apply, mul_zero, sub_zero, Complex.ofReal_one, one_pow, mul_one]
      norm_num
    linarith
  · have him : imPhiXX ϕ (fun x ↦ x / 2) 0 = 1 := by
      rw [imPhiXX_def]
      have h2 := hA4.2 (0 / 2)
      have hm0 : X (0 / 2) = 0 := by simp [X]
      rw [hm0] at h2
      linarith
    rw [beamWidth_def, him, mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

end SuperpositionAndAssumptions

end Papers.arxiv_0908_3416
