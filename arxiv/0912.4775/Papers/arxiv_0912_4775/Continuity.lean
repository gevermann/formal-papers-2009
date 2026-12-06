module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yong Wu, Er-Min Wang, Yu Zheng, "First
   eigenvalue of the $p$-Laplace operator along the Ricci flow", arXiv:0912.4775,
   https://arxiv.org/abs/0912.4775, DOI: https://doi.org/10.1007/s10455-010-9199-z. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ClosedPLaplace

import PaperLib.Geometry.Riemannian.PLaplaceBochner
import PaperLib.Geometry.RiemannianMetric.DistanceVolume
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Preliminaries and Continuity of the First `p`-Laplace Eigenvalue (`arXiv:0912.4775`, §2)

This module formalizes Section 2 of Jia-Yong Wu, Er-Min Wang, and Yu Zheng,
*First eigenvalue of the `p`-Laplace operator along the Ricci flow* (`arXiv:0912.4775`), together
with the closed-manifold eigenfunction API and a regularity counterexample anchoring
`README.md#formalization-notes`.
All declarations in this module are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`\label{Pre-Cont}`, lines 498–525):
  `firstPLaplaceEigenvalue`, `pLaplaceDirichletEnergy`, `pLaplaceRayleighQuotient`, `metricGrad`,
  `metricPLaplacePair`, `IsFirstPLaplaceEigenfunction`, `exists_isFirstPLaplaceEigenfunction`,
  `IsFirstPLaplaceEigenfunction.integral_metricPLaplacePair_eq`.
* `main.tex` (`\label{conti2}`,
  lines 563–594): `shiftedLpEnergy`, `hasDerivAt_shiftedLpEnergy`,
  `tendsto_shiftedLpEnergy_cocompact`, `strictConvexOn_shiftedLpEnergy`,
  `isMin_shiftedLpEnergy_iff`, `existsUnique_isMinOn_shiftedLpEnergy`,
  `existsUnique_shiftedLpEnergy_zero_signedPower`.
* `main.tex` (`\label{conti}`, lines 548–561,
  598–667): `firstPLaplaceEigenvalue_div_le_of_metric_ratio`,
  `firstPLaplaceEigenvalue_div_ge_of_metric_ratio`, `firstPLaplaceEigenvalue_ratio_bounds`,
  `tendsto_firstPLaplaceEigenvalue_of_metric_ratio`, `continuousOn_firstPLaplaceEigenvalue`.
* Source regularity note (`main.tex` lines 691–711): §3–§4 write as though a
  first `p`-Laplace eigenfunction at a fixed time slice can be taken `C^∞` on `M`, whereas §2
  recalls only `C^{1,α}` Tolksdorf–Lieberman regularity. Theorems
  `not_exists_contMDiff_two_firstPLaplaceEigenfunction_four`,
  `not_exists_contMDiff_infty_firstPLaplaceEigenfunction_four`, and
  `not_exists_contMDiff_infty_firstPLaplaceEigenfunction_circle_four` prove on any closed smooth
  Riemannian manifold of positive dimension that for `p = 4` no normalized first `p`-Laplace
  eigenfunction is even `C²`; `IsFirstPLaplaceEigenfunction.integral_metricPLaplacePair_eq` gives
  the repaired `C¹` weak variational identity.
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

/-! ### 1. Closed-Manifold `p`-Laplace Functionals, Weak Pairing, and Eigenfunctions -/

section EigenvalueWrappers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- First positive `p`-Laplace eigenvalue `\lambda_{1,p}(g)` of `(M, g)`. -/
def firstPLaplaceEigenvalue (p : ℝ) : ℝ := Manifold.metricFirstPLaplaceEigenvalue g p
/-- Unfolding lemma for `firstPLaplaceEigenvalue`. -/
theorem firstPLaplaceEigenvalue_def (p : ℝ) :
    firstPLaplaceEigenvalue g p = Manifold.metricFirstPLaplaceEigenvalue g p := by
  rw [firstPLaplaceEigenvalue]
/-- `firstPLaplaceEigenvalue g p` is nonnegative. -/
theorem firstPLaplaceEigenvalue_nonneg (p : ℝ) : 0 ≤ firstPLaplaceEigenvalue g p := by
  rw [firstPLaplaceEigenvalue_def]; exact Manifold.metricFirstPLaplaceEigenvalue_nonneg g p
/-- Constant metric rescaling `c • g` (`c > 0`) scales `\lambda_{1,p}` by `c ^ (-p / 2)`. -/
theorem firstPLaplaceEigenvalue_rescale_const {c : ℝ} (hc : 0 < c) (p : ℝ) :
    firstPLaplaceEigenvalue (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) p =
      c ^ (-p / 2) * firstPLaplaceEigenvalue g p := by
  rw [firstPLaplaceEigenvalue_def, firstPLaplaceEigenvalue_def]
  exact Manifold.metricFirstPLaplaceEigenvalue_rescale_const g hc p
/-- Diffeomorphism pullback invariance of `firstPLaplaceEigenvalue`. -/
theorem firstPLaplaceEigenvalue_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
    (g' : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hf : ContMDiff I J ((∞ : ℕ∞ω) + 1) Φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J Φ x)) (p : ℝ) :
    firstPLaplaceEigenvalue (g'.pullback Φ hf hinj) p = firstPLaplaceEigenvalue g' p := by
  rw [firstPLaplaceEigenvalue_def, firstPLaplaceEigenvalue_def]
  exact Manifold.metricFirstPLaplaceEigenvalue_pullback g' Φ hf hinj p
end EigenvalueWrappers

section EnergyRayleighAndGradient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- Riemannian gradient `\nabla_g f(x) \in T_x M` of `f` with respect to `g`. -/
def metricGrad (f : M → ℝ) (x : M) : TangentSpace I x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  mgradient I f x
/-- Unfolding lemma for `metricGrad`. -/
theorem metricGrad_def (f : M → ℝ) (x : M) : metricGrad g f x =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
     mgradient I f x) := by rw [metricGrad]
/-- `metricGrad` commutes with negation of `f`. -/
@[simp] theorem metricGrad_neg (f : M → ℝ) (x : M) : metricGrad g (-f) x = -metricGrad g f x := by
  rw [metricGrad_def, metricGrad_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact mgradient_neg
/-- Riesz duality identity `g_x(\nabla_g f(x), v) = df_x(v)` for `metricGrad g f x`. -/
theorem inner_metricGrad (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    g.inner x (metricGrad g f x) v = mfderiv I 𝓘(ℝ) f x v := by
  rw [metricGrad_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact inner_mgradient v
/-- `g_x(\nabla_g f(x), \nabla_g f(x))` equals `metricGradNormSq g f x`. -/
theorem norm_sq_metricGrad (f : M → ℝ) (x : M) :
    g.inner x (metricGrad g f x) (metricGrad g f x) = metricGradNormSq g f x := by
  rw [metricGrad_def, metricGradNormSq_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact real_inner_self_eq_norm_sq (mgradient I f x)

/-- Intrinsic weak `p`-Laplace pairing density `\langle |\nabla_g f|_g^{p - 2} \nabla_g f,
\nabla_g \varphi \rangle_g` at `x`. -/
def metricPLaplacePair (p : ℝ) (f φ : M → ℝ) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I f x)) (mgradient I φ x)
/-- Unfolding lemma for `metricPLaplacePair`. -/
theorem metricPLaplacePair_def (p : ℝ) (f φ : M → ℝ) (x : M) : metricPLaplacePair g p f φ x =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
       ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
     inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I f x)) (mgradient I φ x)) := by
  rw [metricPLaplacePair]
/-- Pairing with the zero test function vanishes identically. -/
@[simp] theorem metricPLaplacePair_zero_right (p : ℝ) (f : M → ℝ) (x : M) :
    metricPLaplacePair g p f 0 x = 0 := by
  rw [metricPLaplacePair_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  dsimp only
  have h0 : mgradient I (0 : M → ℝ) x = 0 := congrFun (mgradient_const (0 : ℝ)) x
  rw [h0, inner_zero_right]
/-- Pointwise factorization of `metricPLaplacePair` into norm power times `g.inner`. -/
theorem metricPLaplacePair_eq_mul_inner (p : ℝ) (f φ : M → ℝ) (x : M) :
    metricPLaplacePair g p f φ x =
      metricGradNorm g f x ^ (p - 2) * g.inner x (metricGrad g f x) (metricGrad g φ x) := by
  rw [metricPLaplacePair_def, metricGrad_def, metricGrad_def, metricGradNorm_def,
    metricGradNormSq_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  dsimp only; rw [TauCeti.PDE.pLaplaceVec_def, real_inner_smul_left]
  exact congrArg (· * _) (congrArg (· ^ (p - 2)) (Real.sqrt_sq (norm_nonneg _)).symm)
/-- Self-pairing `metricPLaplacePair g p f f x` equals `metricGradNorm g f x ^ p` for `1 < p`. -/
theorem metricPLaplacePair_self {p : ℝ} (hp : 1 < p) (f : M → ℝ) (x : M) :
    metricPLaplacePair g p f f x = metricGradNorm g f x ^ p := by
  rw [metricPLaplacePair_def, metricGradNorm_def, metricGradNormSq_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  dsimp only; rw [TauCeti.PDE.inner_pLaplaceVec_self hp]
  exact congrArg (· ^ p) (Real.sqrt_sq (norm_nonneg _)).symm

/-- Continuity of `x ↦ metricPLaplacePair g p f φ x` when `1 < p` and `f, φ` are `C¹`. -/
theorem continuous_metricPLaplacePair {p : ℝ} (hp : 1 < p) {f φ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    Continuous (metricPLaplacePair g p f φ) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hnf := continuous_norm_mgradient hf; have hnφ := continuous_norm_mgradient hφ
  have hinn := continuous_inner_mgradient hf hφ
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  by_cases h0 : ‖mgradient I f x₀‖ = 0
  · have hpair0 : metricPLaplacePair g p f φ x₀ = 0 := by
      rw [metricPLaplacePair_def]; dsimp only
      rw [norm_eq_zero.mp h0, TauCeti.PDE.pLaplaceVec_zero, inner_zero_left]
    rw [ContinuousAt, hpair0]
    have hmaj : Continuous (fun x ↦ ‖mgradient I f x‖ ^ (p - 1) * ‖mgradient I φ x‖) :=
      (hnf.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).mul hnφ
    have hmaj0 : ‖mgradient I f x₀‖ ^ (p - 1) * ‖mgradient I φ x₀‖ = 0 := by
      rw [h0, Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul]
    have htend0 : Tendsto (fun x ↦ ‖mgradient I f x‖ ^ (p - 1) * ‖mgradient I φ x‖)
        (𝓝 x₀) (𝓝 0) := hmaj0 ▸ hmaj.continuousAt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using htend0.neg)
      htend0
      (fun x ↦ neg_le_of_abs_le (by
        rw [metricPLaplacePair_def]; exact TauCeti.PDE.abs_inner_pLaplaceVec_le hp _ _))
      (fun x ↦ le_of_abs_le (by
        rw [metricPLaplacePair_def]; exact TauCeti.PDE.abs_inner_pLaplaceVec_le hp _ _))
  · have h_eq : metricPLaplacePair g p f φ =
        fun x ↦ ‖mgradient I f x‖ ^ (p - 2) * inner ℝ (mgradient I f x) (mgradient I φ x) := by
      ext x; rw [metricPLaplacePair_def]; dsimp only
      rw [TauCeti.PDE.pLaplaceVec_def, real_inner_smul_left]
    rw [h_eq]; exact (hnf.continuousAt.rpow_const (Or.inl h0)).mul hinn.continuousAt

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
/-- `p`-Dirichlet energy `\int_M |\nabla_g f|_g^p \, dV_g` of `f` with respect to `g`. -/
def pLaplaceDirichletEnergy (p : ℝ) (f : M → ℝ) : ℝ := Manifold.metricPLaplaceEnergy g p f
/-- Integral unfolding formula for `pLaplaceDirichletEnergy`. -/
theorem pLaplaceDirichletEnergy_def (p : ℝ) (f : M → ℝ) : pLaplaceDirichletEnergy g p f =
    ∫ x, metricGradNorm g f x ^ p ∂metricRiemannianVolume I M g := by
  rw [pLaplaceDirichletEnergy, Manifold.metricPLaplaceEnergy_def]
/-- Identification of `pLaplaceDirichletEnergy` with `Manifold.metricPLaplaceEnergy`. -/
theorem pLaplaceDirichletEnergy_eq_metricPLaplaceEnergy (p : ℝ) (f : M → ℝ) :
    pLaplaceDirichletEnergy g p f = Manifold.metricPLaplaceEnergy g p f := by
  rw [pLaplaceDirichletEnergy]
/-- `pLaplaceDirichletEnergy` is invariant under negation of `f`. -/
@[simp] theorem pLaplaceDirichletEnergy_neg (p : ℝ) (f : M → ℝ) :
    pLaplaceDirichletEnergy g p (-f) = pLaplaceDirichletEnergy g p f := by
  rw [pLaplaceDirichletEnergy_eq_metricPLaplaceEnergy,
    pLaplaceDirichletEnergy_eq_metricPLaplaceEnergy, Manifold.metricPLaplaceEnergy_neg]
/-- `pLaplaceDirichletEnergy g p f` is nonnegative. -/
theorem pLaplaceDirichletEnergy_nonneg (p : ℝ) (f : M → ℝ) :
    0 ≤ pLaplaceDirichletEnergy g p f := by
  rw [pLaplaceDirichletEnergy_eq_metricPLaplaceEnergy]
  exact Manifold.metricPLaplaceEnergy_nonneg g p f
/-- `p`-Rayleigh quotient `(\int_M |\nabla_g f|_g^p \, dV_g) / (\int_M |f|^p \, dV_g)`. -/
def pLaplaceRayleighQuotient (p : ℝ) (f : M → ℝ) : ℝ := Manifold.metricPLaplaceRayleigh g p f
/-- Integral quotient formula for `pLaplaceRayleighQuotient`. -/
theorem pLaplaceRayleighQuotient_def (p : ℝ) (f : M → ℝ) : pLaplaceRayleighQuotient g p f =
    (∫ x, metricGradNorm g f x ^ p ∂metricRiemannianVolume I M g) /
      (∫ x, |f x| ^ p ∂metricRiemannianVolume I M g) := by
  rw [pLaplaceRayleighQuotient, Manifold.metricPLaplaceRayleigh_def]
/-- Identification of `pLaplaceRayleighQuotient` with `Manifold.metricPLaplaceRayleigh`. -/
theorem pLaplaceRayleighQuotient_eq_metricPLaplaceRayleigh (p : ℝ) (f : M → ℝ) :
    pLaplaceRayleighQuotient g p f = Manifold.metricPLaplaceRayleigh g p f := by
  rw [pLaplaceRayleighQuotient]
/-- `pLaplaceRayleighQuotient` is invariant under negation of `f`. -/
@[simp] theorem pLaplaceRayleighQuotient_neg (p : ℝ) (f : M → ℝ) :
    pLaplaceRayleighQuotient g p (-f) = pLaplaceRayleighQuotient g p f := by
  rw [pLaplaceRayleighQuotient_eq_metricPLaplaceRayleigh,
    pLaplaceRayleighQuotient_eq_metricPLaplaceRayleigh, Manifold.metricPLaplaceRayleigh_neg]
/-- `pLaplaceRayleighQuotient g p f` is nonnegative. -/
theorem pLaplaceRayleighQuotient_nonneg (p : ℝ) (f : M → ℝ) :
    0 ≤ pLaplaceRayleighQuotient g p f := by
  rw [pLaplaceRayleighQuotient_eq_metricPLaplaceRayleigh]
  exact Manifold.metricPLaplaceRayleigh_nonneg g p f
/-- Variational upper bound `\lambda_{1,p}(g) \le pLaplaceRayleighQuotient g p f`. -/
theorem firstPLaplaceEigenvalue_le_pLaplaceRayleighQuotient [CompactSpace M] {p : ℝ} (hp : 1 < p)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hpos : 0 < ∫ x, |f x| ^ p ∂metricRiemannianVolume I M g)
    (hmean : (∫ x, signedPower p (f x) ∂metricRiemannianVolume I M g) = 0) :
    firstPLaplaceEigenvalue g p ≤ pLaplaceRayleighQuotient g p f := by
  rw [firstPLaplaceEigenvalue_def, pLaplaceRayleighQuotient_eq_metricPLaplaceRayleigh]
  exact Manifold.metricFirstPLaplaceEigenvalue_le_metricPLaplaceRayleigh g hp hf hpos hmean
end EnergyRayleighAndGradient

section ClosedManifoldEigenfunctions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Unit-`L^p`-normalized `C¹` weak first `p`-Laplace eigenfunction of `(M, g)`. -/
def IsFirstPLaplaceEigenfunction
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (f : M → ℝ) :
    Prop :=
  ContMDiff I 𝓘(ℝ) 1 f ∧ (∫ x, |f x| ^ p ∂metricRiemannianVolume I M g) = 1 ∧
  (∫ x, signedPower p (f x) ∂metricRiemannianVolume I M g) = 0 ∧
  pLaplaceDirichletEnergy g p f = firstPLaplaceEigenvalue g p ∧
  (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
     ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
   let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
     Bundle.instIsContMDiffRiemannianBundle g
   let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
     Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
   IsWeakNeumannPLaplaceEigenpair I p (firstPLaplaceEigenvalue g p) f (mgradient I f) ∧
   ∀ x : M, mgradient I f x ≠ 0 → ContMDiffAt I 𝓘(ℝ) 2 f x ∧
     pLaplaceBeltrami I p f x = -(firstPLaplaceEigenvalue g p) * signedPower p (f x))

/-- Unfolding equivalence for `IsFirstPLaplaceEigenfunction`. -/
theorem isFirstPLaplaceEigenfunction_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (f : M → ℝ) :
    IsFirstPLaplaceEigenfunction g p f ↔
      ContMDiff I 𝓘(ℝ) 1 f ∧ (∫ x, |f x| ^ p ∂metricRiemannianVolume I M g) = 1 ∧
      (∫ x, signedPower p (f x) ∂metricRiemannianVolume I M g) = 0 ∧
      pLaplaceDirichletEnergy g p f = firstPLaplaceEigenvalue g p ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
         ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContMDiffRiemannianBundle g
       let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       IsWeakNeumannPLaplaceEigenpair I p (firstPLaplaceEigenvalue g p) f (mgradient I f) ∧
       ∀ x : M, mgradient I f x ≠ 0 → ContMDiffAt I 𝓘(ℝ) 2 f x ∧
         pLaplaceBeltrami I p f x = -(firstPLaplaceEigenvalue g p) * signedPower p (f x)) := by
  rw [IsFirstPLaplaceEigenfunction]

section EigenfunctionProjections
variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {p : ℝ} {f : M → ℝ}
/-- A normalized first `p`-Laplace eigenfunction is `C¹` on `M`. -/
theorem IsFirstPLaplaceEigenfunction.contMDiff (hf : IsFirstPLaplaceEigenfunction g p f) :
    ContMDiff I 𝓘(ℝ) 1 f := hf.1
/-- Unit `L^p` normalization `\int_M |f|^p \, dV_g = 1` of a first `p`-Laplace eigenfunction. -/
theorem IsFirstPLaplaceEigenfunction.integral_abs_rpow_eq_one
    (hf : IsFirstPLaplaceEigenfunction g p f) :
    (∫ x, |f x| ^ p ∂metricRiemannianVolume I M g) = 1 := hf.2.1
/-- Zero signed-power mean `\int_M |f|^{p - 2} f \, dV_g = 0` of an eigenfunction. -/
theorem IsFirstPLaplaceEigenfunction.integral_signedPower_eq_zero
    (hf : IsFirstPLaplaceEigenfunction g p f) :
    (∫ x, signedPower p (f x) ∂metricRiemannianVolume I M g) = 0 := hf.2.2.1
/-- `p`-Dirichlet energy of a normalized eigenfunction equals `firstPLaplaceEigenvalue g p`. -/
theorem IsFirstPLaplaceEigenfunction.pLaplaceDirichletEnergy_eq
    (hf : IsFirstPLaplaceEigenfunction g p f) :
    pLaplaceDirichletEnergy g p f = firstPLaplaceEigenvalue g p := hf.2.2.2.1
/-- Weak Euler–Lagrange identity testing `IsFirstPLaplaceEigenfunction` against any `C¹` `φ`. -/
theorem IsFirstPLaplaceEigenfunction.integral_metricPLaplacePair_eq [CompactSpace M] (hp : 1 < p)
    (hf : IsFirstPLaplaceEigenfunction g p f) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    (∫ x, metricPLaplacePair g p f φ x ∂metricRiemannianVolume I M g) =
      firstPLaplaceEigenvalue g p *
        ∫ x, signedPower p (f x) * φ x ∂metricRiemannianVolume I M g := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hφ_w := hasWeakMGradientLp_of_contMDiff (I := I) (M := M) (zero_lt_one.trans hp) hφ
  have heq := (((isWeakNeumannPLaplaceEigenpair_iff I p (firstPLaplaceEigenvalue g p) f
    (mgradient I f)).mp hf.2.2.2.2.1).2 φ (mgradient I φ) hφ_w).2.2
  rw [metricRiemannianVolume_def]; dsimp only
  rwa [show (fun x ↦ metricPLaplacePair g p f φ x) =
      fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I f x)) (mgradient I φ x) from
      funext fun x ↦ metricPLaplacePair_def g p f φ x]
end EigenfunctionProjections

/-- Strict positivity `\lambda_{1,p}(g) > 0` on closed smooth manifolds of positive dimension. -/
theorem firstPLaplaceEigenvalue_pos [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {p : ℝ}
    (hp : 1 < p) (hdim : 1 ≤ Module.finrank ℝ E) : 0 < firstPLaplaceEigenvalue g p := by
  rw [firstPLaplaceEigenvalue_def]; exact Manifold.metricFirstPLaplaceEigenvalue_pos g hp hdim
/-- Existence of a unit-`L^p`-normalized `C¹` first `p`-Laplace eigenfunction on `(M, g)`. -/
theorem exists_isFirstPLaplaceEigenfunction [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {p : ℝ}
    (hp : 1 < p) (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ f : M → ℝ, IsFirstPLaplaceEigenfunction g p f := by
  obtain ⟨u, hu1, hu_norm, hu_mean, hu_en, hu_rest⟩ :=
    Manifold.exists_firstPLaplaceEigenfunction_closed g hp hdim
  refine ⟨u, hu1, hu_norm, hu_mean, ?_, ?_⟩
  · rw [pLaplaceDirichletEnergy_eq_metricPLaplaceEnergy, firstPLaplaceEigenvalue_def]; exact hu_en
  · rw [firstPLaplaceEigenvalue_def]; exact hu_rest
end ClosedManifoldEigenfunctions

/-! ### 2. Shifted `L^p` Energy and Unique Zero-Signed-Power Shift -/

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * signedPower p t) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (((hasDerivAt_neg t).rpow_const (p := p)
        (Or.inl (neg_pos.mpr ht).ne')).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds ht] with s hs; rw [abs_of_neg hs]
    · rw [signedPower_of_neg p ht]; ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto]
    refine (show Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝 0) (𝓝 0) by
      simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).tendsto 0).congr fun s ↦ ?_
    rcases eq_or_ne s 0 with rfl | hs
    · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
    · simp only [sub_zero, abs_zero, Real.zero_rpow hp0.ne', smul_zero, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) p)]
      rw [← Real.rpow_neg_one |s|, ← Real.rpow_add (abs_pos.mpr hs), add_comm, sub_eq_add_neg]
  · refine ((Real.hasDerivAt_rpow_const (x := t) (p := p)
        (Or.inl ht.ne')).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs; rw [abs_of_pos hs]
    · rw [signedPower_of_nonneg hp ht.le]

private lemma strictMono_signedPower {p : ℝ} (hp : 1 < p) : StrictMono (signedPower p) := by
  intro a b hab; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases le_or_gt 0 a with ha | ha
  · rw [signedPower_of_nonneg hp ha, signedPower_of_nonneg hp (ha.trans hab.le)]
    exact Real.rpow_lt_rpow ha hab hp1
  · rcases le_or_gt 0 b with hb | hb
    · rw [signedPower_of_neg p ha, signedPower_of_nonneg hp hb]
      exact lt_of_lt_of_le (neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr ha) _))
        (Real.rpow_nonneg hb _)
    · rw [signedPower_of_neg p ha, signedPower_of_neg p hb, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_pos.mpr hb).le (neg_lt_neg hab) hp1

section ShiftedLpEnergy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- Shifted `L^p` energy functional `F(s) = \int_M |f(x) + s|^p \, dV_g`. -/
def shiftedLpEnergy (p : ℝ) (f : M → ℝ) (s : ℝ) : ℝ :=
  ∫ x, |f x + s| ^ p ∂metricRiemannianVolume I M g
/-- Unfolding lemma for `shiftedLpEnergy`. -/
theorem shiftedLpEnergy_def (p : ℝ) (f : M → ℝ) (s : ℝ) :
    shiftedLpEnergy g p f s = ∫ x, |f x + s| ^ p ∂metricRiemannianVolume I M g := by
  rw [shiftedLpEnergy]
/-- At shift `s = 0`, `shiftedLpEnergy g p f 0` reduces to `\int_M |f(x)|^p \, dV_g`. -/
@[simp] theorem shiftedLpEnergy_zero (p : ℝ) (f : M → ℝ) :
    shiftedLpEnergy g p f 0 = ∫ x, |f x| ^ p ∂metricRiemannianVolume I M g := by
  simp [shiftedLpEnergy_def]
/-- `shiftedLpEnergy g p f s` is nonnegative for all `s : ℝ`. -/
theorem shiftedLpEnergy_nonneg (p : ℝ) (f : M → ℝ) (s : ℝ) : 0 ≤ shiftedLpEnergy g p f s := by
  rw [shiftedLpEnergy_def]; exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p

private lemma integrable_of_continuous_metricVol {φ : M → ℝ} (hφ : Continuous φ) :
    Integrable φ (metricRiemannianVolume I M g) := by
  have _ := isFiniteMeasure_metricRiemannianVolume g
  exact hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

/-- Derivative `F'(s) = p \int_M |f(x) + s|^{p - 2} (f(x) + s) \, dV_g` of `shiftedLpEnergy`. -/
theorem hasDerivAt_shiftedLpEnergy {p : ℝ} (hp : 1 < p) {f : M → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (shiftedLpEnergy g p f)
      (p * ∫ x, signedPower p (f x + s) ∂metricRiemannianVolume I M g) s := by
  set dV := metricRiemannianVolume I M g; have _ := isFiniteMeasure_metricRiemannianVolume g
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace f)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dV)
    (F := fun r x ↦ |f x + r| ^ p) (F' := fun r x ↦ p * signedPower p (f x + r))
    (bound := fun _ ↦ p * (max C 0 + |s| + 1) ^ (p - 1)) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun r ↦
      ((hf.add continuous_const).abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)
    (integrable_of_continuous_metricVol g ((hf.add continuous_const).abs.rpow_const
      fun _ ↦ Or.inr hp0.le))
    (continuous_const.mul ((continuous_signedPower hp).comp
      (hf.add continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun x r hr ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp0, abs_signedPower hp]
      have hfx : |f x| ≤ max C 0 := (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left C 0)
      have hdist : |r - s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hr
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
        (by linarith [abs_sub_abs_le_abs_sub r s, abs_add_le (f x) r])
        (sub_pos.mpr hp).le) hp0.le)
    (integrable_const _) (Eventually.of_forall fun x r _ ↦ by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_abs_rpow hp (f x + r)).comp r ((hasDerivAt_id r).const_add (f x)))).2
  rw [← integral_const_mul]
  exact hres.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ shiftedLpEnergy_def g p f r)

/-- Coercivity `\lim_{|s| \to \infty} F(s) = +\infty` of `shiftedLpEnergy` for `1 < p`. -/
theorem tendsto_shiftedLpEnergy_cocompact [Nonempty M] {p : ℝ} (hp : 1 < p) {f : M → ℝ}
    (hf : Continuous f) : Tendsto (shiftedLpEnergy g p f) (cocompact ℝ) atTop := by
  have _ := isFiniteMeasure_metricRiemannianVolume g; have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace f)
  set B : ℝ := max C 0
  have h1 : Tendsto (fun s : ℝ ↦ |s| - B) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).atTop_add tendsto_const_nhds
  have hlow : Tendsto (fun s : ℝ ↦ metricTotalVolume I M g * (|s| - B) ^ p)
      (cocompact ℝ) atTop := ((tendsto_rpow_atTop hp0).comp h1).const_mul_atTop
    (metricTotalVolume_pos g)
  refine tendsto_atTop_mono' (cocompact ℝ) ?_ hlow
  filter_upwards [(isCompact_closedBall (0 : ℝ) B).compl_mem_cocompact] with s hs
  have hsB0 : B < ‖s‖ := by
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hs
  have hsB : B < |s| := by rwa [Real.norm_eq_abs] at hsB0
  rw [shiftedLpEnergy_def]
  have hle := integral_mono (integrable_const ((|s| - B) ^ p))
    (integrable_of_continuous_metricVol g
      ((hf.add continuous_const).abs.rpow_const fun _ ↦ Or.inr hp0.le)) fun x ↦ by
      change (|s| - B) ^ p ≤ |f x + s| ^ p
      have hfx : |f x| ≤ B := (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left C 0)
      have hsub := abs_sub_abs_le_abs_sub s (-f x)
      rw [abs_neg, sub_neg_eq_add, add_comm s (f x)] at hsub
      exact Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
  rwa [integral_const, smul_eq_mul, ← metricTotalVolume_def] at hle

/-- Strict convexity of `shiftedLpEnergy g p f` on `ℝ` when `M` is nonempty and `1 < p`. -/
theorem strictConvexOn_shiftedLpEnergy [Nonempty M] {p : ℝ} (hp : 1 < p) {f : M → ℝ}
    (hf : Continuous f) : StrictConvexOn ℝ Set.univ (shiftedLpEnergy g p f) := by
  set dV := metricRiemannianVolume I M g; have _ := isFiniteMeasure_metricRiemannianVolume g
  have hderiv := hasDerivAt_shiftedLpEnergy g hp hf
  refine StrictMono.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt) fun s₁ s₂ hs ↦ ?_
  rw [(hderiv s₁).deriv, (hderiv s₂).deriv]
  refine mul_lt_mul_of_pos_left ?_ (zero_lt_one.trans hp)
  have hint : ∀ r, Integrable (fun x ↦ signedPower p (f x + r)) dV := fun r ↦
    integrable_of_continuous_metricVol g
      ((continuous_signedPower hp).comp (hf.add continuous_const))
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (((continuous_signedPower hp).comp (hf.add continuous_const)).sub
      ((continuous_signedPower hp).comp (hf.add continuous_const))).continuousOn
  set m := signedPower p (f x₀ + s₂) - signedPower p (f x₀ + s₁)
  have hm_pos : 0 < m := sub_pos.mpr (strictMono_signedPower hp (by linarith))
  have hle := integral_mono (integrable_const m) ((hint s₂).sub (hint s₁))
    fun x ↦ hx₀ (mem_univ x)
  rw [integral_const, smul_eq_mul, ← metricTotalVolume_def] at hle
  change metricTotalVolume I M g * m ≤
    ∫ x, (signedPower p (f x + s₂) - signedPower p (f x + s₁)) ∂dV at hle
  rw [integral_sub (hint s₂) (hint s₁)] at hle
  linarith [mul_pos (metricTotalVolume_pos g) hm_pos]

/-- First-order optimality: `s₀` minimizes `shiftedLpEnergy` iff `f + s₀` has zero signed-power
mean. -/
theorem isMin_shiftedLpEnergy_iff {p : ℝ} (hp : 1 < p) {f : M → ℝ} (hf : Continuous f) (s₀ : ℝ) :
    (∀ s : ℝ, shiftedLpEnergy g p f s₀ ≤ shiftedLpEnergy g p f s) ↔
      (∫ x, signedPower p (f x + s₀) ∂metricRiemannianVolume I M g) = 0 := by
  set dV := metricRiemannianVolume I M g; have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · intro hmin
    have hloc : IsLocalMin (shiftedLpEnergy g p f) s₀ := Eventually.of_forall hmin
    have h0 := hloc.deriv_eq_zero
    rw [(hasDerivAt_shiftedLpEnergy g hp hf s₀).deriv] at h0
    exact (mul_eq_zero.mp h0).resolve_left hp0.ne'
  · intro hzero s; rw [shiftedLpEnergy_def, shiftedLpEnergy_def]
    have hintp : ∀ r, Integrable (fun x ↦ |f x + r| ^ p / p) dV := fun r ↦
      integrable_of_continuous_metricVol g
        (((hf.add continuous_const).abs.rpow_const fun _ ↦ Or.inr hp0.le).div_const p)
    have hint2 : Integrable (fun x ↦ signedPower p (f x + s₀) * (s - s₀)) dV :=
      integrable_of_continuous_metricVol g
        (((continuous_signedPower hp).comp (hf.add continuous_const)).mul continuous_const)
    have hmono := integral_mono ((hintp s₀).add hint2) (hintp s) fun x ↦ by
      change |f x + s₀| ^ p / p + signedPower p (f x + s₀) * (s - s₀) ≤ |f x + s| ^ p / p
      simpa only [Real.norm_eq_abs, Real.inner_apply, TauCeti.PDE.pLaplaceVec_def, smul_eq_mul,
        ← signedPower_def, add_sub_add_left_eq_sub, mul_comm (s - s₀)] using
        TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le (E := ℝ) hp (f x + s₀) (f x + s)
    change (∫ x, (|f x + s₀| ^ p / p + signedPower p (f x + s₀) * (s - s₀)) ∂dV) ≤ _ at hmono
    rw [integral_add (hintp s₀) hint2, integral_div, integral_div, integral_mul_const, hzero,
      zero_mul, add_zero] at hmono
    exact (div_le_div_iff_of_pos_right hp0).mp hmono

/-- Existence and uniqueness of a global minimizer `s₀ ∈ ℝ` of `shiftedLpEnergy g p f`. -/
theorem existsUnique_isMinOn_shiftedLpEnergy [Nonempty M] {p : ℝ} (hp : 1 < p) {f : M → ℝ}
    (hf : Continuous f) : ∃! s₀ : ℝ, IsMinOn (shiftedLpEnergy g p f) Set.univ s₀ := by
  set dV := metricRiemannianVolume I M g; have _ := isFiniteMeasure_metricRiemannianVolume g
  let φ : ℝ → ℝ := fun s ↦ ∫ x, signedPower p (f x + s) ∂dV
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace f)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦
    MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ (max C 0 + |s| + 1) ^ (p - 1))
      (Eventually.of_forall fun r ↦
        ((continuous_signedPower hp).comp (hf.add continuous_const)).aestronglyMeasurable)
      (by filter_upwards [Metric.ball_mem_nhds s one_pos] with r hr
          refine Eventually.of_forall fun x ↦ ?_; rw [Real.norm_eq_abs, abs_signedPower hp]
          have hfx : |f x| ≤ max C 0 := (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left C 0)
          have hdist : |r - s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hr
          exact Real.rpow_le_rpow (abs_nonneg _)
            (by linarith [abs_sub_abs_le_abs_sub r s, abs_add_le (f x) r]) (sub_pos.mpr hp).le)
      (integrable_const _) (Eventually.of_forall fun x ↦
        ((continuous_signedPower hp).comp (continuous_const.add continuous_id)).continuousAt)
  set R : ℝ := max C 0 + 1
  have hneg : φ (-R) ≤ 0 := integral_nonpos fun x ↦ by
    change signedPower p (f x + -R) ≤ 0
    have hfx : f x ≤ max C 0 := (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hC x).trans (le_max_left C 0))
    have hnn := (signedPower_nonneg_iff p (-(f x + -R))).mpr (by dsimp only [R]; linarith)
    rw [signedPower_neg] at hnn; linarith
  have hpos : 0 ≤ φ R := integral_nonneg fun x ↦ by
    have hab : |f x| ≤ max C 0 := (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left C 0)
    exact (signedPower_nonneg_iff p _).mpr (by dsimp only [R]; linarith [neg_abs_le (f x)])
  obtain ⟨s₀, -, hs₀_zero⟩ := intermediate_value_Icc
    (by dsimp only [R]; linarith [le_max_right C 0]) hφ_cont.continuousOn ⟨hneg, hpos⟩
  have hs₀_min : IsMinOn (shiftedLpEnergy g p f) Set.univ s₀ := fun s _ ↦
    (isMin_shiftedLpEnergy_iff g hp hf s₀).mpr hs₀_zero s
  refine ⟨s₀, hs₀_min, fun s₁ hs₁_min ↦ ?_⟩; by_contra hne
  have hhalf := (strictConvexOn_shiftedLpEnergy g hp hf).2 (mem_univ s₁) (mem_univ s₀) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : shiftedLpEnergy g p f s₁ = shiftedLpEnergy g p f s₀ :=
    le_antisymm (hs₁_min (mem_univ s₀)) (hs₀_min (mem_univ s₁))
  have h2 : shiftedLpEnergy g p f s₀ ≤
      shiftedLpEnergy g p f ((1 / 2 : ℝ) * s₁ + (1 / 2 : ℝ) * s₀) :=
    hs₀_min (mem_univ ((1 / 2 : ℝ) * s₁ + (1 / 2 : ℝ) * s₀))
  simp only [smul_eq_mul] at hhalf; linarith

/-- Existence and uniqueness of `s₀ ∈ ℝ` giving `f + s₀` zero signed-power mean. -/
theorem existsUnique_shiftedLpEnergy_zero_signedPower [Nonempty M] {p : ℝ} (hp : 1 < p)
    {f : M → ℝ} (hf : Continuous f) :
    ∃! s₀ : ℝ, (∫ x, signedPower p (f x + s₀) ∂metricRiemannianVolume I M g) = 0 := by
  have heq : ∀ s₀ : ℝ, ((∫ x, signedPower p (f x + s₀) ∂metricRiemannianVolume I M g) = 0) ↔
      IsMinOn (shiftedLpEnergy g p f) Set.univ s₀ := fun s₀ ↦ by
    rw [← isMin_shiftedLpEnergy_iff g hp hf s₀]; exact ⟨fun h s _ ↦ h s, fun h s ↦ h (mem_univ s)⟩
  simp_rw [heq]; exact existsUnique_isMinOn_shiftedLpEnergy g hp hf
end ShiftedLpEnergy

/-! ### 3. Metric Bi-Lipschitz Comparison and Continuity of `\lambda_{1,p}(g(t))` -/

section MetricComparisonAndContinuity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section RatioBounds
variable {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

private lemma metricGradNorm_le_of_forall_inner_le {a : ℝ} (ha : 0 < a)
    (h : ∀ x v, g₂.inner x v v ≤ a * g₁.inner x v v) (u : M → ℝ) (x : M) :
    metricGradNorm g₁ u x ≤ Real.sqrt a * metricGradNorm g₂ u x := by
  rw [metricGradNorm_def, metricGradNorm_def, ← Real.sqrt_mul ha.le]; refine Real.sqrt_le_sqrt ?_
  let v₁ : TangentSpace I x := metricGrad g₁ u x; let v₂ : TangentSpace I x := metricGrad g₂ u x
  have h1_sq := (norm_sq_metricGrad g₁ u x).symm; have h2_sq := (norm_sq_metricGrad g₂ u x).symm
  have h1_nn : 0 ≤ g₁.inner x v₁ v₁ := h1_sq ▸ metricGradNormSq_nonneg g₁ u x
  have h2_nn : 0 ≤ g₂.inner x v₂ v₂ := h2_sq ▸ metricGradNormSq_nonneg g₂ u x
  have hpair := (inner_metricGrad g₁ u x v₁).trans (inner_metricGrad g₂ u x v₁).symm
  have hcs : g₂.inner x v₂ v₁ ^ 2 ≤ g₂.inner x v₂ v₂ * g₂.inner x v₁ v₁ := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v₂ v₁) 2
    rwa [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq v₂, ← real_inner_self_eq_norm_sq v₁] at hsq
  have hmul := mul_le_mul_of_nonneg_left (h x v₁) h2_nn
  rw [h1_sq, h2_sq]; rcases h1_nn.eq_or_lt with h0 | _
  · rw [← h0]; exact mul_nonneg ha.le h2_nn
  · nlinarith [hpair]

variable [MeasurableSpace M] [BorelSpace M]

private lemma firstPLaplaceEigenvalue_le_mul_of_metric_ratio [I.Boundaryless] [CompactSpace M]
    [ConnectedSpace M] [T2Space M] {ε p : ℝ} (hε : 0 ≤ ε) (hp : 1 < p)
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hlo : ∀ (x : M) (v : TangentSpace I x), (1 + ε)⁻¹ * g₁.inner x v v ≤ g₂.inner x v v)
    (hhi : ∀ (x : M) (v : TangentSpace I x), g₂.inner x v v ≤ (1 + ε) * g₁.inner x v v) :
    firstPLaplaceEigenvalue g₁ p ≤
      (1 + ε) ^ ((Module.finrank ℝ E : ℝ) + p / 2) * firstPLaplaceEigenvalue g₂ p := by
  set a : ℝ := 1 + ε; have ha_pos : 0 < a := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨u, hu⟩ := exists_isFirstPLaplaceEigenfunction g₂ hp hdim; have hu_c1 := hu.contMDiff
  obtain ⟨s₀, hs₀_zero, -⟩ := existsUnique_shiftedLpEnergy_zero_signedPower g₁ hp hu_c1.continuous
  have hmin0 : 1 ≤ ∫ x, |u x + s₀| ^ p ∂metricRiemannianVolume I M g₂ := by
    rw [← hu.integral_abs_rpow_eq_one, ← shiftedLpEnergy_zero g₂ p u, ← shiftedLpEnergy_def]
    exact (isMin_shiftedLpEnergy_iff g₂ hp hu_c1.continuous 0).mpr
      (by simpa only [add_zero] using hu.integral_signedPower_eq_zero) s₀
  have hvol_eq : ∀ gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      metricRiemannianVolume I M gm = gm.volume := fun gm ↦ by
    rw [metricRiemannianVolume_def, gm.volume_eq_riemannianVolume]; rfl
  have hden_le : 1 ≤ a ^ ((Module.finrank ℝ E : ℝ) / 2) *
      ∫ x, |u x + s₀| ^ p ∂metricRiemannianVolume I M g₁ := by
    refine hmin0.trans ?_; rw [hvol_eq g₂, hvol_eq g₁,
      g₁.integral_volume_eq_integral_volumeRatio_smul g₂, ← integral_const_mul]
    have hcu := (hu_c1.continuous.add (continuous_const (y := s₀))).abs.rpow_const
      fun _ ↦ Or.inr hp0.le
    refine integral_mono (hvol_eq g₁ ▸ integrable_of_continuous_metricVol g₁
        ((g₁.continuous_volumeRatio g₂).mul hcu))
      (hvol_eq g₁ ▸ integrable_of_continuous_metricVol g₁ (continuous_const.mul hcu)) fun x ↦ by
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (g₁.volumeRatio_le_rpow_of_forall_inner_le ha_pos hhi x)
          (Real.rpow_nonneg (abs_nonneg _) p)
  have hden_pos : 0 < ∫ x, |u x + s₀| ^ p ∂metricRiemannianVolume I M g₁ := by
    by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_pos_of_pos ha_pos ((Module.finrank ℝ E : ℝ) / 2)).le hle]
  have hgrad_add : ∀ x, metricGradNorm g₁ (fun y ↦ u y + s₀) x = metricGradNorm g₁ u x :=
    fun x ↦ by
      rw [metricGradNorm_def, metricGradNorm_def, metricGradNormSq_def, metricGradNormSq_def]
      dsimp only
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
      rw [show mgradient I (fun y ↦ u y + s₀) x = mgradient I u x by
        rw [show (fun y ↦ u y + s₀) = u + (fun _ ↦ s₀) from rfl,
          mgradient_add (hu_c1.mdifferentiable one_ne_zero) mdifferentiable_const,
          mgradient_const, Pi.add_apply, Pi.zero_apply, add_zero]]
  have hgrad_cont : ∀ gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      Continuous (fun x ↦ metricGradNorm gm u x ^ p) := fun gm ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨gm.toContinuousRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContinuousRiemannianBundle gm.toContinuousRiemannianMetric
    rw [show (fun x ↦ metricGradNorm gm u x ^ p) = fun x ↦ ‖mgradient I u x‖ ^ p from
      funext fun x ↦ by rw [metricGradNorm_def, metricGradNormSq_def]; dsimp only
                        exact congrArg (· ^ p) (Real.sqrt_sq (norm_nonneg _))]
    exact (continuous_norm_mgradient hu_c1).rpow_const fun _ ↦ Or.inr hp0.le
  have hnum_le :
      (∫ x, metricGradNorm g₁ (fun y ↦ u y + s₀) x ^ p ∂metricRiemannianVolume I M g₁) ≤
        a ^ ((Module.finrank ℝ E : ℝ) / 2 + p / 2) * firstPLaplaceEigenvalue g₂ p := by
    simp_rw [hgrad_add]
    rw [← hu.pLaplaceDirichletEnergy_eq, pLaplaceDirichletEnergy_def, hvol_eq g₁, hvol_eq g₂,
      g₂.integral_volume_eq_integral_volumeRatio_smul g₁, ← integral_const_mul]
    refine integral_mono (hvol_eq g₂ ▸ integrable_of_continuous_metricVol g₂
        ((g₂.continuous_volumeRatio g₁).mul (hgrad_cont g₁)))
      (hvol_eq g₂ ▸ integrable_of_continuous_metricVol g₂ (continuous_const.mul (hgrad_cont g₂)))
      fun x ↦ ?_
    rw [smul_eq_mul, Real.rpow_add ha_pos]
    have hgnp : metricGradNorm g₁ u x ^ p ≤ a ^ (p / 2) * metricGradNorm g₂ u x ^ p := by
      have h1 := Real.rpow_le_rpow (metricGradNorm_nonneg g₁ u x)
        (metricGradNorm_le_of_forall_inner_le ha_pos hhi u x) hp0.le
      rwa [Real.mul_rpow (Real.sqrt_nonneg a) (metricGradNorm_nonneg g₂ u x), Real.sqrt_eq_rpow,
        ← Real.rpow_mul ha_pos.le, show (1 / 2 : ℝ) * p = p / 2 by ring] at h1
    have h12 : ∀ (y : M) (v : TangentSpace I y), g₁.inner y v v ≤ a * g₂.inner y v v :=
      fun y v ↦ by
        have h := mul_le_mul_of_nonneg_left (hlo y v) ha_pos.le
        rwa [mul_inv_cancel_left₀ ha_pos.ne'] at h
    have hm := mul_le_mul (g₂.volumeRatio_le_rpow_of_forall_inner_le ha_pos h12 x) hgnp
      (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) p)
      (Real.rpow_pos_of_pos ha_pos ((Module.finrank ℝ E : ℝ) / 2)).le
    linarith
  have hray := firstPLaplaceEigenvalue_le_pLaplaceRayleighQuotient g₁ hp
    (hu_c1.add contMDiff_const) hden_pos hs₀_zero
  rw [pLaplaceRayleighQuotient_def] at hray; refine hray.trans ((div_le_iff₀ hden_pos).mpr ?_)
  calc (∫ x, metricGradNorm g₁ (fun y ↦ u y + s₀) x ^ p ∂metricRiemannianVolume I M g₁)
      ≤ a ^ ((Module.finrank ℝ E : ℝ) / 2 + p / 2) * firstPLaplaceEigenvalue g₂ p * 1 := by
        simpa only [mul_one] using hnum_le
    _ ≤ a ^ ((Module.finrank ℝ E : ℝ) / 2 + p / 2) * firstPLaplaceEigenvalue g₂ p *
          (a ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ∫ x, |u x + s₀| ^ p ∂metricRiemannianVolume I M g₁) :=
        mul_le_mul_of_nonneg_left hden_le (mul_nonneg (Real.rpow_pos_of_pos ha_pos _).le
          (firstPLaplaceEigenvalue_nonneg g₂ p))
    _ = (a ^ ((Module.finrank ℝ E : ℝ) / 2 + p / 2) * a ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          firstPLaplaceEigenvalue g₂ p *
            ∫ x, |u x + s₀| ^ p ∂metricRiemannianVolume I M g₁ := by ring
    _ = a ^ ((Module.finrank ℝ E : ℝ) + p / 2) * firstPLaplaceEigenvalue g₂ p *
          ∫ x, |u x + s₀| ^ p ∂metricRiemannianVolume I M g₁ := by
        rw [← Real.rpow_add ha_pos]; congr 3; ring

/-- Upper ratio bound `(1 + \varepsilon)^{n + p / 2}` for `\lambda_{1,p}(g_1)` over
`\lambda_{1,p}(g_2)`. -/
theorem firstPLaplaceEigenvalue_div_le_of_metric_ratio [I.Boundaryless] [CompactSpace M]
    [ConnectedSpace M] [T2Space M] {ε p : ℝ} (hε : 0 ≤ ε) (hp : 1 < p)
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hlo : ∀ (x : M) (v : TangentSpace I x), (1 + ε)⁻¹ * g₁.inner x v v ≤ g₂.inner x v v)
    (hhi : ∀ (x : M) (v : TangentSpace I x), g₂.inner x v v ≤ (1 + ε) * g₁.inner x v v) :
    firstPLaplaceEigenvalue g₁ p / firstPLaplaceEigenvalue g₂ p ≤
      (1 + ε) ^ ((Module.finrank ℝ E : ℝ) + p / 2) :=
  (div_le_iff₀ (firstPLaplaceEigenvalue_pos g₂ hp hdim)).mpr
    (firstPLaplaceEigenvalue_le_mul_of_metric_ratio hε hp hdim hlo hhi)
/-- Lower ratio bound `(1 + \varepsilon)^{-(n + p / 2)}` for `\lambda_{1,p}(g_1)` over
`\lambda_{1,p}(g_2)`. -/
theorem firstPLaplaceEigenvalue_div_ge_of_metric_ratio [I.Boundaryless] [CompactSpace M]
    [ConnectedSpace M] [T2Space M] {ε p : ℝ} (hε : 0 ≤ ε) (hp : 1 < p)
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hlo : ∀ (x : M) (v : TangentSpace I x), (1 + ε)⁻¹ * g₁.inner x v v ≤ g₂.inner x v v)
    (hhi : ∀ (x : M) (v : TangentSpace I x), g₂.inner x v v ≤ (1 + ε) * g₁.inner x v v) :
    (1 + ε) ^ (-((Module.finrank ℝ E : ℝ) + p / 2)) ≤
      firstPLaplaceEigenvalue g₁ p / firstPLaplaceEigenvalue g₂ p := by
  have ha_pos : 0 < 1 + ε := by linarith
  have hle := firstPLaplaceEigenvalue_div_le_of_metric_ratio hε hp hdim
    (fun x v ↦ by
      have h := mul_le_mul_of_nonneg_left (hhi x v) (inv_nonneg.mpr ha_pos.le)
      rwa [inv_mul_cancel_left₀ ha_pos.ne'] at h)
    (fun x v ↦ by
      have h := mul_le_mul_of_nonneg_left (hlo x v) ha_pos.le
      rwa [mul_inv_cancel_left₀ ha_pos.ne'] at h)
  rw [Real.rpow_neg ha_pos.le]
  have hinv := inv_anti₀ (div_pos (firstPLaplaceEigenvalue_pos g₂ hp hdim)
    (firstPLaplaceEigenvalue_pos g₁ hp hdim)) hle
  rwa [inv_div] at hinv
/-- Combined two-sided bi-Lipschitz comparison inequality for `firstPLaplaceEigenvalue`. -/
theorem firstPLaplaceEigenvalue_ratio_bounds [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] {ε p : ℝ} (hε : 0 ≤ ε) (hp : 1 < p) (hdim : 1 ≤ Module.finrank ℝ E)
    (hlo : ∀ (x : M) (v : TangentSpace I x), (1 + ε)⁻¹ * g₁.inner x v v ≤ g₂.inner x v v)
    (hhi : ∀ (x : M) (v : TangentSpace I x), g₂.inner x v v ≤ (1 + ε) * g₁.inner x v v) :
    (1 + ε) ^ (-((Module.finrank ℝ E : ℝ) + p / 2)) ≤
        firstPLaplaceEigenvalue g₁ p / firstPLaplaceEigenvalue g₂ p ∧
      firstPLaplaceEigenvalue g₁ p / firstPLaplaceEigenvalue g₂ p ≤
        (1 + ε) ^ ((Module.finrank ℝ E : ℝ) + p / 2) :=
  ⟨firstPLaplaceEigenvalue_div_ge_of_metric_ratio hε hp hdim hlo hhi,
    firstPLaplaceEigenvalue_div_le_of_metric_ratio hε hp hdim hlo hhi⟩
end RatioBounds

variable [MeasurableSpace M] [BorelSpace M]

private lemma tendsto_firstPLaplaceEigenvalue_of_metric_ratio_filter [I.Boundaryless]
    [CompactSpace M] [ConnectedSpace M] [T2Space M] {α : Type*} {l : Filter α}
    {g : α → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_inf : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {p : ℝ} (hp : 1 < p)
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hlim : ∀ ε > 0, ∀ᶠ t in l, ∀ (x : M) (v : TangentSpace I x),
      (1 + ε)⁻¹ * g_inf.inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ (1 + ε) * g_inf.inner x v v) :
    Tendsto (fun t ↦ firstPLaplaceEigenvalue (g t) p) l
      (𝓝 (firstPLaplaceEigenvalue g_inf p)) := by
  set lam := firstPLaplaceEigenvalue g_inf p
  have hlam_pos : 0 < lam := firstPLaplaceEigenvalue_pos g_inf hp hdim
  set q : ℝ := (Module.finrank ℝ E : ℝ) + p / 2
  have hcont : ∀ r : ℝ, ContinuousAt (fun ε : ℝ ↦ (1 + ε) ^ r * lam) 0 := fun r ↦
    ((continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))).mul
      continuousAt_const
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hev_lo : {ε : ℝ | lam - δ < (1 + ε) ^ (-q) * lam} ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds <| (hcont (-q)).tendsto.eventually (Ioi_mem_nhds (by
      change lam - δ < (1 + (0 : ℝ)) ^ (-q) * lam
      rw [add_zero, Real.one_rpow, one_mul]; linarith))
  have hev_hi : {ε : ℝ | (1 + ε) ^ q * lam < lam + δ} ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds <| (hcont q).tendsto.eventually (Iio_mem_nhds (by
      change (1 + (0 : ℝ)) ^ q * lam < lam + δ; rw [add_zero, Real.one_rpow, one_mul]; linarith))
  obtain ⟨ε, hε_pos, hε_lo, hε_hi⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem hev_lo hev_hi))
  have hε_lo' : lam - δ < (1 + ε) ^ (-((Module.finrank ℝ E : ℝ) + p / 2)) * lam := hε_lo
  have hε_hi' : (1 + ε) ^ ((Module.finrank ℝ E : ℝ) + p / 2) * lam < lam + δ := hε_hi
  filter_upwards [hlim ε hε_pos] with t ht
  have ha_pos : 0 < 1 + ε := by linarith [show (0 : ℝ) < ε from hε_pos]
  have hlo' : ∀ x v, (1 + ε)⁻¹ * (g t).inner x v v ≤ g_inf.inner x v v := fun x v ↦ by
    have h := mul_le_mul_of_nonneg_left (ht x v).2 (inv_nonneg.mpr ha_pos.le)
    rwa [inv_mul_cancel_left₀ ha_pos.ne'] at h
  have hhi' : ∀ x v, g_inf.inner x v v ≤ (1 + ε) * (g t).inner x v v := fun x v ↦ by
    have h := mul_le_mul_of_nonneg_left (ht x v).1 ha_pos.le
    rwa [mul_inv_cancel_left₀ ha_pos.ne'] at h
  have h1 := (le_div_iff₀ hlam_pos).mp
    (firstPLaplaceEigenvalue_div_ge_of_metric_ratio (le_of_lt hε_pos) hp hdim hlo' hhi')
  have h2 := (div_le_iff₀ hlam_pos).mp
    (firstPLaplaceEigenvalue_div_le_of_metric_ratio (le_of_lt hε_pos) hp hdim hlo' hhi')
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Convergence of `firstPLaplaceEigenvalue (g t) p` as `t → ∞` under uniform metric ratio
convergence to `g_inf`. -/
theorem tendsto_firstPLaplaceEigenvalue_of_metric_ratio [I.Boundaryless] [CompactSpace M]
    [ConnectedSpace M] [T2Space M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_inf : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {p : ℝ} (hp : 1 < p)
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hlim : ∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
      (1 + ε)⁻¹ * g_inf.inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ (1 + ε) * g_inf.inner x v v) :
    Tendsto (fun t ↦ firstPLaplaceEigenvalue (g t) p) atTop
      (𝓝 (firstPLaplaceEigenvalue g_inf p)) :=
  tendsto_firstPLaplaceEigenvalue_of_metric_ratio_filter hp hdim hlim

/-- Continuity of `t ↦ firstPLaplaceEigenvalue (g t) p` on `s ⊆ ℝ` along a continuous family of
smooth Riemannian metrics. -/
theorem continuousOn_firstPLaplaceEigenvalue [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] {s : Set ℝ} {p : ℝ} (hp : 1 < p) (hdim : 1 ≤ Module.finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ)) :
    ContinuousOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) s := by
  intro t₀ ht₀
  refine tendsto_firstPLaplaceEigenvalue_of_metric_ratio_filter hp hdim fun ε hε ↦ ?_
  have hloc : ∀ x₀ : M, ∃ W ∈ 𝓝 x₀, ∃ r > 0, ∀ t ∈ s ∩ Metric.ball t₀ r, ∀ y ∈ W,
      ∀ v : TangentSpace I y, (1 + ε)⁻¹ * (g t₀).inner y v v ≤ (g t).inner y v v ∧
        (g t).inner y v v ≤ (1 + ε) * (g t₀).inner y v v := fun x₀ ↦ by
    let e := trivializationAt E (TangentSpace I) x₀
    let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
    let U : Set M := e.baseSet ∩ eB.baseSet
    have hx₀U : x₀ ∈ U :=
      ⟨mem_baseSet_trivializationAt _ _ x₀, mem_baseSet_trivializationAt _ _ x₀⟩
    have hK_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      exact ⟨‖u‖⁻¹ • u, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
    let G : (ℝ × M) → E →L[ℝ] E →L[ℝ] ℝ := fun q ↦ (eB ⟨q.2, (g q.1).inner q.2⟩).2
    have hG_cont : ContinuousWithinAt G (s ×ˢ U) (t₀, x₀) :=
      ((FiberBundle.continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          q.2 ((g q.1).inner q.2))).mp
        ((hg.mono (prod_mono subset_rfl (subset_univ _))) (t₀, x₀) ⟨ht₀, hx₀U⟩)).2
    have hcoord : ∀ (t : ℝ) {y : M}, y ∈ U → ∀ u : E,
        G (t, y) u u = (g t).inner y (e.symmL ℝ y u) (e.symmL ℝ y u) := fun t {y} hy u ↦ by
      let e₁ := trivializationAt (E →L[ℝ] ℝ) (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x₀
      have hy₁ : y ∈ e₁.baseSet := by simpa [e₁, eB] using hy.2
      change (e₁.continuousLinearMapAt ℝ y ((g t).inner y (e.symmL ℝ y u))) u = _
      rw [e₁.continuousLinearMapAt_apply ℝ, e₁.linearMapAt_apply]; simp only [hy₁, ↓reduceIte]
      change (trivializationAt ℝ (Bundle.Trivial M ℝ) x₀).continuousLinearMapAt ℝ y _ = _
      simp [Bundle.Trivial.eq_trivialization, e]
    obtain ⟨u₀, hu₀K, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hK_ne
      ((G (t₀, x₀)).continuous.clm_apply continuous_id).continuousOn
    set m₀ : ℝ := G (t₀, x₀) u₀ u₀
    have hm₀_pos : 0 < m₀ := by
      rw [show m₀ = G (t₀, x₀) u₀ u₀ from rfl, hcoord t₀ hx₀U u₀]
      refine (g t₀).pos x₀ _ fun h ↦ (show u₀ ≠ 0 from fun h0 ↦ by simp [h0] at hu₀K) ?_
      have h1 : e.symm x₀ u₀ = 0 := by rwa [e.symmL_apply hx₀U.1] at h
      have h2 := congrArg Prod.snd (e.apply_mk_symm hx₀U.1 u₀)
      rw [h1] at h2; exact h2.symm.trans (map_zero (e.linearEquivAt ℝ x₀ hx₀U.1))
    set δ : ℝ := min (m₀ / 4) (m₀ * ε / (4 * (1 + ε)))
    have hnhds := hG_cont.eventually (Metric.ball_mem_nhds (G (t₀, x₀))
      (lt_min (by positivity) (by positivity) : 0 < δ))
    rw [nhdsWithin_prod_eq, Filter.eventually_prod_iff] at hnhds
    obtain ⟨p₁, hp₁, p₂, hp₂, hprod⟩ := hnhds
    obtain ⟨r, hr_pos, hr_spec⟩ := Metric.mem_nhdsWithin_iff.mp hp₁
    obtain ⟨W₀, hW₀_open, hx₀W₀, hW₀_sub⟩ := mem_nhdsWithin.mp hp₂
    refine ⟨W₀ ∩ U, (hW₀_open.inter (e.open_baseSet.inter eB.open_baseSet)).mem_nhds
      ⟨hx₀W₀, hx₀U⟩, r, hr_pos, fun t ⟨hts, htr⟩ y ⟨hyW₀, hyU⟩ v ↦ ?_⟩
    have hty_dist : ‖G (t, y) - G (t₀, x₀)‖ < δ := by
      have h := hprod (hr_spec ⟨htr, hts⟩) (hW₀_sub ⟨hyW₀, hyU⟩); rwa [dist_eq_norm] at h
    have ht0y_dist : ‖G (t₀, y) - G (t₀, x₀)‖ < δ := by
      have h := hprod (hr_spec ⟨Metric.mem_ball_self hr_pos, ht₀⟩) (hW₀_sub ⟨hyW₀, hyU⟩)
      rwa [dist_eq_norm] at h
    have hdiff_dist : ‖G (t, y) - G (t₀, y)‖ < 2 * δ := by
      rw [show G (t, y) - G (t₀, y) = (G (t, y) - G (t₀, x₀)) - (G (t₀, y) - G (t₀, x₀)) by abel]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    let w : E := e.continuousLinearMapAt ℝ y v
    have hw_eq : e.symmL ℝ y w = v := by
      rw [e.symmL_apply hyU.1]; dsimp only [w]
      rw [e.continuousLinearMapAt_apply ℝ, e.linearMapAt_apply]
      simp only [hyU.1, ↓reduceIte]; exact e.symm_apply_apply_mk hyU.1 v
    rcases eq_or_ne w 0 with hw0 | hw0
    · rw [← hw_eq, hw0, map_zero]; simp
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0; let u : E := ‖w‖⁻¹ • w
      have huK : u ∈ Metric.sphere (0 : E) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
      have hu_norm : ‖u‖ = 1 := by simpa using huK
      have hG0y_ge : m₀ / 2 ≤ G (t₀, y) u u := by
        have h1 : |G (t₀, y) u u - G (t₀, x₀) u u| ≤ ‖G (t₀, y) - G (t₀, x₀)‖ := by
          simpa only [Real.norm_eq_abs, sub_apply, hu_norm, mul_one] using
            (G (t₀, y) - G (t₀, x₀)).le_opNorm₂ u u
        have h2 : m₀ ≤ G (t₀, x₀) u u := hu₀_min huK
        linarith [(abs_le.mp h1).1, (min_le_left _ _ : δ ≤ m₀ / 4)]
      have hGdiff_u : |G (t, y) u u - G (t₀, y) u u| ≤ 2 * δ :=
        (by simpa only [Real.norm_eq_abs, sub_apply, hu_norm, mul_one] using
          (G (t, y) - G (t₀, y)).le_opNorm₂ u u : _ ≤ ‖G (t, y) - G (t₀, y)‖).trans hdiff_dist.le
      have h2δ_le : 2 * δ ≤ (ε / (1 + ε)) * G (t₀, y) u u := by
        have h1 : δ ≤ m₀ * ε / (4 * (1 + ε)) := min_le_right _ _
        have h2 : (ε / (1 + ε)) * (m₀ / 2) = 2 * (m₀ * ε / (4 * (1 + ε))) := by
          field_simp [(by linarith : (1 + ε : ℝ) ≠ 0)]; ring
        exact (by linarith : 2 * δ ≤ (ε / (1 + ε)) * (m₀ / 2)).trans
          (mul_le_mul_of_nonneg_left hG0y_ge (by positivity))
      have hu_lo : (1 + ε)⁻¹ * G (t₀, y) u u ≤ G (t, y) u u := by
        have hinv_eq : (1 + ε)⁻¹ = 1 - ε / (1 + ε) := by
          field_simp [(by linarith : (1 + ε : ℝ) ≠ 0)]; ring
        rw [hinv_eq, sub_mul, one_mul]; linarith [(abs_le.mp hGdiff_u).1]
      have hu_hi : G (t, y) u u ≤ (1 + ε) * G (t₀, y) u u := by
        have hdiv : ε / (1 + ε) ≤ ε := div_le_self hε.le (by linarith)
        nlinarith [(abs_le.mp hGdiff_u).2]
      have hscale : ∀ τ : ℝ, (g τ).inner y v v = ‖w‖ ^ 2 * G (τ, y) u u := fun τ ↦ by
        rw [hcoord τ hyU u, show e.symmL ℝ y u = ‖w‖⁻¹ • v by
            rw [show u = ‖w‖⁻¹ • w from rfl, map_smul, hw_eq],
          map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; field_simp [hwn.ne']
      rw [hscale t, hscale t₀]
      exact ⟨by nlinarith [sq_nonneg ‖w‖], by nlinarith [sq_nonneg ‖w‖]⟩
  choose W hW r hr hspec using hloc
  obtain ⟨F, -, hF_cov⟩ := isCompact_univ.elim_nhds_subcover W (fun x _ ↦ hW x)
  filter_upwards [(Filter.biInter_finset_mem F).mpr fun x _ ↦
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ (hr x)))]
    with t ht y v
  obtain ⟨x, hxF, hyW⟩ := mem_iUnion₂.mp (hF_cov (mem_univ y))
  exact hspec x t (mem_iInter₂.mp ht x hxF) y hyW v
end MetricComparisonAndContinuity

/-! ### 4. Sharpness of `C¹` Regularity: Non-Existence of `C²`/`C^∞` Eigenfunctions at `p = 4` -/

section RegularityCounterexample
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- On any closed smooth Riemannian manifold `(M, g)` of dimension at least `1`, no normalized
first `4`-Laplace eigenfunction is `C²` on `M`. -/
theorem not_exists_contMDiff_two_firstPLaplaceEigenfunction_four [I.Boundaryless] [CompactSpace M]
    [ConnectedSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ¬ ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 2 f ∧ IsFirstPLaplaceEigenfunction g 4 f := by
  rintro ⟨f, hf2, heig⟩; have hp4 : (1 : ℝ) < 4 := by norm_num
  have hlam_pos : 0 < firstPLaplaceEigenvalue g 4 := firstPLaplaceEigenvalue_pos g hp4 hdim
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hweak_fn : IsWeakNeumannPLaplaceEigenfunction I 4 (firstPLaplaceEigenvalue g 4) f :=
    (isWeakNeumannPLaplaceEigenfunction_iff I 4 (firstPLaplaceEigenvalue g 4) f).mpr
      ⟨mgradient I f, heig.2.2.2.2.1⟩
  have hne0 : ∃ x : M, f x ≠ 0 := by
    by_contra! hall0; have h1 := heig.integral_abs_rpow_eq_one; simp [hall0] at h1
  obtain ⟨x₁, hx₁_pos⟩ := hweak_fn.exists_pos hp4 hlam_pos.ne' heig.contMDiff.continuous hne0
  obtain ⟨x₀, -, hx₀_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨x₁, mem_univ x₁⟩ heig.contMDiff.continuous.continuousOn
  have hfx₀_pos : 0 < f x₀ := hx₁_pos.trans_le (hx₀_max (mem_univ x₁))
  have hx₀_nbdry : x₀ ∉ I.boundary M := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  have hgrad0 : mgradient I f x₀ = 0 := mgradient_eq_zero_of_isLocalMax_of_not_mem_boundary
    hx₀_nbdry heig.contMDiff.contMDiffAt (hx₀_max.isLocalMax univ_mem)
  let X : (x : M) → TangentSpace I x := mgradient I f
  let σ : M → ℝ := fun x ↦ inner ℝ (X x) (X x); let V : (x : M) → TangentSpace I x := σ • X
  have hf2' : ContMDiff I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) f := by simpa only [one_add_one_eq_two] using hf2
  have hX_c1 : ContMDiff I I.tangent 1 (T% X) :=
    have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
    contMDiff_mgradient (I := I) (n := 1) hf2'
  have hσ_c1 : ContMDiff I 𝓘(ℝ) 1 σ :=
    have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
    contMDiff_inner_mgradient (I := I) (n := 1) hf2' hf2'
  have hV_c1 : ContMDiff I I.tangent 1 (T% V) := hσ_c1.smul_section hX_c1
  have hdiv0 : divergence I V x₀ = 0 := by
    rw [divergence_smul_function I σ X x₀ (hσ_c1.mdifferentiable one_ne_zero x₀)
      (hX_c1.mdifferentiable one_ne_zero x₀), show σ x₀ = 0 by simp [σ, X, hgrad0],
      show X x₀ = 0 from hgrad0, zero_mul, map_zero, add_zero]
  have hdiv_cont : Continuous (divergence I V) := (contMDiff_divergence (I := I) (n := 0)
    (m := ∞) (k := ∞) (by simp) (by simp) hV_c1).continuous
  let w : M → ℝ := fun x ↦ firstPLaplaceEigenvalue g 4 * signedPower 4 (f x) + divergence I V x
  have hw_cont : Continuous w :=
    (continuous_const.mul ((continuous_signedPower hp4).comp heig.contMDiff.continuous)).add
      hdiv_cont
  have hwx₀ : 0 < w x₀ := by
    dsimp only [w]; rw [hdiv0, add_zero, signedPower_of_nonneg hp4 hfx₀_pos.le]
    exact mul_pos hlam_pos (Real.rpow_pos_of_pos hfx₀_pos _)
  obtain ⟨φ, -, hφ_sub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (c := x₀)).mem_iff.mp
    ((isOpen_lt continuous_const hw_cont).mem_nhds hwx₀)
  have hφ_c1 : ContMDiff I 𝓘(ℝ) 1 φ := φ.contMDiff.of_le (by simp)
  have hV_eq_pvec : ∀ x, V x = TauCeti.PDE.pLaplaceVec 4 (mgradient I f x) := fun x ↦ by
    change ⟪mgradient I f x, mgradient I f x⟫_ℝ • mgradient I f x = _
    rw [TauCeti.PDE.pLaplaceVec_def, show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two,
      real_inner_self_eq_norm_sq]
  have hint_zero : (∫ x, φ x * w x ∂riemannianVolume I M) = 0 := by
    have h1 : (fun x ↦ φ x * w x) = fun x ↦
        firstPLaplaceEigenvalue g 4 * (signedPower 4 (f x) * φ x) + φ x * divergence I V x := by
      ext x; dsimp only [w]; ring
    have hintA : Integrable (fun x ↦ firstPLaplaceEigenvalue g 4 * (signedPower 4 (f x) * φ x))
        (riemannianVolume I M) :=
      (continuous_const.mul (((continuous_signedPower hp4).comp heig.contMDiff.continuous).mul
        φ.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hintB : Integrable (fun x ↦ φ x * divergence I V x) (riemannianVolume I M) :=
      (φ.continuous.mul hdiv_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [h1, integral_add hintA hintB, integral_const_mul,
      integral_mul_divergence hφ_c1 (HasCompactSupport.of_compactSpace φ) hV_c1]
    have hpair := heig.integral_metricPLaplacePair_eq hp4 hφ_c1
    rw [metricRiemannianVolume_def] at hpair; dsimp only at hpair; rw [← hpair]
    have heq_int : (∫ x, metricPLaplacePair g 4 f φ x ∂riemannianVolume I M) =
        ∫ x, mvfderiv I φ x (V x) ∂riemannianVolume I M :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        rw [metricPLaplacePair_def]; dsimp only
        rw [← hV_eq_pvec x, real_inner_comm, inner_mgradient])
    linarith
  have hprod_nn : 0 ≤ fun x ↦ φ x * w x := fun x ↦ by
    by_cases hx : φ x = 0
    · simp [hx]
    · exact mul_nonneg φ.nonneg (hφ_sub (subset_tsupport φ hx)).le
  have hint_pos : 0 < ∫ x, φ x * w x ∂riemannianVolume I M :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (φ.continuous.mul hw_cont)
      ((φ.continuous.mul hw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hprod_nn
      (by rw [φ.eq_one, one_mul]; exact hwx₀.ne')
  linarith

/-- On any closed smooth Riemannian manifold `(M, g)` of dimension at least `1`, no normalized
first `4`-Laplace eigenfunction is smooth (`C^∞`) on `M`. -/
theorem not_exists_contMDiff_infty_firstPLaplaceEigenfunction_four [I.Boundaryless]
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ¬ ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ IsFirstPLaplaceEigenfunction g 4 f := by
  rintro ⟨f, hfinf, heig⟩
  exact not_exists_contMDiff_two_firstPLaplaceEigenfunction_four g hdim
    ⟨f, hfinf.of_le (by simp), heig⟩
end RegularityCounterexample

section CircleRegularityCounterexample
/-- Concrete instantiation on `Circle`: with its smooth round metric `gS1`, no normalized first
`4`-Laplace eigenfunction is `C^∞` on `Circle`. -/
theorem not_exists_contMDiff_infty_firstPLaplaceEigenfunction_circle_four :
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : MeasurableSpace Circle := borel Circle; let _ : BorelSpace Circle := ⟨rfl⟩
    let gS1 : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
    ¬ ∃ f : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f ∧ IsFirstPLaplaceEigenfunction gS1 4 f := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  let _ : MeasurableSpace Circle := borel Circle; let _ : BorelSpace Circle := ⟨rfl⟩
  let _ : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  have hsurj : Function.Surjective Circle.exp := fun z ↦ ⟨Complex.arg (z : ℂ), by
    apply Subtype.ext; rw [Circle.coe_exp]
    simpa only [Circle.norm_coe z, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (z : ℂ)⟩
  let _ : ConnectedSpace Circle := connectedSpace_iff_univ.mpr <| by
    rw [← hsurj.range_eq, ← image_univ]
    exact isConnected_univ.image Circle.exp Circle.exp.continuous.continuousOn
  let gS1 : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
  exact not_exists_contMDiff_infty_firstPLaplaceEigenfunction_four (I := 𝓡 1) (M := Circle) gS1
    (by rw [finrank_euclideanSpace_fin])
end CircleRegularityCounterexample

end Papers.arxiv_0912_4775
end
