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

public import PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_0912_4775.Continuity
public import Papers.arxiv_0912_4775.FlowTestFamily
public import Papers.arxiv_0912_4775.GeneralMetricFlow
public import Papers.arxiv_0912_4775.MonotonicityCalculus

import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum
import PaperLib.Geometry.GeometricFlowsMinMax.StrongParabolicMinimum
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Sphere.Connected

/-!
# First `p`-Laplace Eigenvalue Along the Yamabe Flow (`arXiv:0912.4775`, §7.2)

Formalization of Section 7.2 of Jia-Yong Wu, Er-Min Wang, and Yu Zheng, *First eigenvalue of the
`p`-Laplace operator along the Ricci flow* (`arXiv:0912.4775`), proved under standard Lean axioms.

## Source correspondence

* `main.tex` (ll. 1852–1893): `unnormalizedYamabePLaplaceIntegrand`,
  `unnormalizedYamabePLaplaceIntegrand_def`, `unnormalizedYamabePLaplaceIntegrand_eq_generalFlow`,
  `unnormalizedYamabePLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_two`,
  `unnormalizedYamabePLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_of_grad_ne_zero`,
  `exists_canonical_testFamily_yamabeFlow`, `firstPLaplaceEigenvalue_sub_ge_integral_yamabeFlow`.
* Dimension helper (`finrank ℝ E ≤ 1 ⇒ metricScalarCurvature g x = 0`):
  `metricScalarCurvature_eq_zero_of_finrank_le_one`.
* `main.tex` (ll. 1896–1949):
  `firstPLaplaceEigenvalue_yamabeFlow_strictMonoOn_and_ae_differentiable`.
* `main.tex` (ll. 1951–1965, 2021–2026):
  `exists_canonical_testFamily_normalizedYamabeFlow`,
  `hasDerivAt_generalSmoothEigenvalueFun_normalizedYamabeFlow`,
  `hasDerivAt_generalSmoothEigenvalueFun_yamabeFlow`.
* `main.tex` (ll. 1972–2081): `yamabeFlow_scalarCurvature_bounds`,
  `firstPLaplaceEigenvalue_yamabeFlow_monotonic_and_ae_differentiable`.
* Concrete non-vacuity witness on `S³`: `sphere3_yamabeFlow_witness`.
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

section YamabeFlowHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "mkBil" => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
local notation "mkCot" => TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
local notation "mkTan" => TotalSpace.mk' E
local notation "dV" => metricRiemannianVolume I M
local notation "mGrad" => metricGrad
local notation "mNorm" => metricGradNorm
local notation "mNormSq" => metricGradNormSq
local notation "mPair" => metricPLaplacePair
local notation "mScal" => metricScalarCurvature
local notation "mBilin" => Manifold.metricBilinTrace
local notation "IsEig" => IsFirstPLaplaceEigenfunction

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private abbrev rBundle_dummy (g : RMet) : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
  ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩

private lemma metricGradNorm_rpow_eq_mul_sq_y (gm : RMet) {p : ℝ} (hp0 : 0 < p) (φ : M → ℝ)
    (y : M) :
    mNorm gm φ y ^ p = mNorm gm φ y ^ (p - 2) * mNormSq gm φ y := by
  by_cases hn0 : mNorm gm φ y = 0
  · rw [hn0, Real.zero_rpow hp0.ne', ← metricGradNorm_sq, hn0, sq, zero_mul, mul_zero]
  · rw [← metricGradNorm_sq, ← Real.rpow_natCast _ 2,
      ← Real.rpow_add (lt_of_le_of_ne (metricGradNorm_nonneg _ _ _) (Ne.symm hn0))]
    congr 1; ring

private lemma metricGrad_eq_zero_of_metricGradNorm_eq_zero_y (gm : RMet) {φ : M → ℝ} {y : M}
    (h0 : mNorm gm φ y = 0) : mGrad gm φ y = 0 := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨gm.toRiemannianMetric⟩
  rw [metricGrad_def]
  rw [metricGradNorm_def, metricGradNormSq_def] at h0
  dsimp only at h0
  rw [Real.sqrt_sq (norm_nonneg _)] at h0
  exact norm_eq_zero.mp h0

private lemma metricGradNorm_ne_zero_of_metricGrad_ne_zero_y (gm : RMet) {φ : M → ℝ} {y : M}
    (h0 : mGrad gm φ y ≠ 0) : mNorm gm φ y ≠ 0 :=
  fun hn ↦ h0 (metricGrad_eq_zero_of_metricGradNorm_eq_zero_y gm hn)

omit [FiniteDimensional ℝ E] in
private lemma eq_of_forall_inner_eq_y (gm : RMet) (x : M) {u w : TangentSpace I x}
    (h : ∀ v, gm.inner x u v = gm.inner x w v) : u = w := by
  by_contra hne
  have hp := gm.pos x (u - w) (sub_ne_zero.mpr hne)
  rw [map_sub (gm.inner x) u w, sub_apply, sub_eq_zero.mpr (h (u - w))] at hp
  exact lt_irrefl 0 hp

private lemma continuousOn_metricGrad_bundle_y {s : Set ℝ} {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (s ×ˢ univ))
    {φ : ℝ → M → ℝ} (hφ : ContinuousOn (fun q : ℝ × M ↦
      mkCot q.2 (mvfderiv I (φ q.1) q.2)) (s ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ mkTan q.2 (mGrad (g q.1) (φ q.1) q.2)) (s ×ˢ univ) := by
  have hgN : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).toNondegenerateMetric q.2)) (s ×ˢ univ) :=
    hg.congr fun q _ ↦ congrArg (mkBil q.2)
      (by ext u v; exact (g q.1).toNondegenerateMetric_apply q.2 u v)
  have hinv := ContMDiffOn.clm_bundle_inverse (E₁ := TangentSpace I)
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    (ϕ := fun q : ℝ × M ↦ (g q.1).toNondegenerateMetric q.2) hgN
    fun q _ ↦ (g q.1).toNondegenerateMetric.isInvertible q.2
  refine (hinv.continuousOn.clm_bundle_apply hφ).congr fun q _ ↦ congrArg (mkTan q.2) ?_
  refine eq_of_forall_inner_eq_y (g q.1) q.2 fun v ↦ ?_
  have hs := congrArg (fun L : TangentSpace I q.2 →L[ℝ] ℝ ↦ L v)
    (((g q.1).toNondegenerateMetric.isInvertible q.2).self_apply_inverse
      (mvfderiv I (φ q.1) q.2))
  change (g q.1).toNondegenerateMetric q.2 _ v = _ at hs
  rw [(g q.1).toNondegenerateMetric_apply] at hs
  exact (inner_metricGrad (g q.1) (φ q.1) q.2 v).trans hs.symm

private lemma continuousOn_metricInner_grad_family {s : Set ℝ} {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (s ×ˢ univ))
    {φ₁ φ₂ : ℝ → M → ℝ}
    (hφ₁ : ContinuousOn (fun q : ℝ × M ↦ mkCot q.2 (mvfderiv I (φ₁ q.1) q.2)) (s ×ˢ univ))
    (hφ₂ : ContinuousOn (fun q : ℝ × M ↦ mkCot q.2 (mvfderiv I (φ₂ q.1) q.2)) (s ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦
      (g q.1).inner q.2 (mGrad (g q.1) (φ₁ q.1) q.2) (mGrad (g q.1) (φ₂ q.1) q.2))
      (s ×ˢ Set.univ) := fun q hq ↦
  ((FiberBundle.continuousWithinAt_totalSpace ℝ _).mp
    ((hg.continuousOn.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
      (continuousOn_metricGrad_bundle_y hg hφ₁)
      (continuousOn_metricGrad_bundle_y hg hφ₂)) q hq)).2

private lemma continuousOn_metricGradNorm_family_y {s : Set ℝ} {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (s ×ˢ univ))
    {φ : ℝ → M → ℝ}
    (hφ : ContinuousOn (fun q : ℝ × M ↦ mkCot q.2 (mvfderiv I (φ q.1) q.2)) (s ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ mNorm (g q.1) (φ q.1) q.2) (s ×ˢ Set.univ) :=
  (Real.continuous_sqrt.comp_continuousOn
    (continuousOn_metricInner_grad_family hg hφ hφ)).congr fun _ _ ↦ by
    dsimp only [Function.comp_apply]; rw [metricGradNorm_def, norm_sq_metricGrad]

private lemma continuousOn_metricPLaplacePair_family_y {s : Set ℝ} {p : ℝ} (hp : 1 < p)
    {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (s ×ˢ univ))
    {f φ : ℝ → M → ℝ}
    (hf : ContinuousOn (fun q : ℝ × M ↦ mkCot q.2 (mvfderiv I (f q.1) q.2)) (s ×ˢ univ))
    (hφ : ContinuousOn (fun q : ℝ × M ↦ mkCot q.2 (mvfderiv I (φ q.1) q.2)) (s ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ mPair (g q.1) p (f q.1) (φ q.1) q.2) (s ×ˢ Set.univ) := by
  have hnf := continuousOn_metricGradNorm_family_y hg hf
  have hnφ := continuousOn_metricGradNorm_family_y hg hφ
  have hinn := continuousOn_metricInner_grad_family hg hf hφ
  intro q₀ hq₀
  by_cases h0 : mNorm (g q₀.1) (f q₀.1) q₀.2 = 0
  · have hp0 : mPair (g q₀.1) p (f q₀.1) (φ q₀.1) q₀.2 = 0 := by
      rw [metricPLaplacePair_eq_mul_inner, metricGrad_eq_zero_of_metricGradNorm_eq_zero_y _ h0,
        map_zero, zero_apply, mul_zero]
    have ht0 : Tendsto (fun q : ℝ × M ↦ mNorm (g q.1) (f q.1) q.2 ^ (p - 1) *
        mNorm (g q.1) (φ q.1) q.2) (𝓝[s ×ˢ univ] q₀) (𝓝 0) := by
      have ht := (((hnf q₀ hq₀).rpow_const (Or.inr (sub_pos.mpr hp).le)).mul (hnφ q₀ hq₀)).tendsto
      rw [Pi.mul_def] at ht; dsimp only at ht
      rwa [h0, Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul] at ht
    rw [ContinuousWithinAt, hp0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using ht0.neg) ht0
      (fun q ↦ neg_le_of_abs_le ?_) (fun q ↦ le_of_abs_le ?_) <;>
    · let _ := rBundle_dummy (g q.1)
      have hne (ψ : M → ℝ) : mNorm (g q.1) ψ q.2 = ‖mgradient I ψ q.2‖ := by
        rw [metricGradNorm_def, metricGradNormSq_def]; exact Real.sqrt_sq (norm_nonneg _)
      rw [metricPLaplacePair_def, hne (f q.1), hne (φ q.1)]
      exact TauCeti.PDE.abs_inner_pLaplaceVec_le hp _ _
  · rw [show (fun q : ℝ × M ↦ mPair (g q.1) p (f q.1) (φ q.1) q.2) = fun q : ℝ × M ↦
        mNorm (g q.1) (f q.1) q.2 ^ (p - 2) * (g q.1).inner q.2 (mGrad (g q.1) (f q.1) q.2)
        (mGrad (g q.1) (φ q.1) q.2) from funext fun q ↦ metricPLaplacePair_eq_mul_inner ..]
    exact ((hnf q₀ hq₀).rpow_const (Or.inl h0)).mul (hinn q₀ hq₀)

private lemma exists_finrank_ge_one_of_eigenfunction [CompactSpace M]
    [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : RMet} {p : ℝ} (hp : 1 < p) {u : M → ℝ} (hu : IsEig g p u) : 1 ≤ finrank ℝ E := by
  by_contra hlt
  have h0 : finrank ℝ E = 0 := by omega
  have hsubE : Subsingleton E := Module.finrank_zero_iff.mp h0
  have hsubH : Subsingleton H := I.injective.subsingleton
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsrc : (chartAt H x).source = {x} := by
      ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ mem_chart_source H x⟩
      exact (chartAt H x).injOn hy (mem_chart_source H x) (Subsingleton.elim _ _)
    rw [← hsrc]
    exact (chartAt H x).open_source
  have hsubM : Subsingleton M := ⟨fun x y ↦ by
    have hcl : IsClopen ({x} : Set M) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have huniv := hcl.eq_univ ⟨x, rfl⟩
    have hy : y ∈ ({x} : Set M) := huniv.symm ▸ mem_univ y
    exact hy.symm⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hsp : (∫ x, signedPower p (u x) ∂dV g) = 0 := hu.integral_signedPower_eq_zero
  have hcnst : (fun x : M ↦ signedPower p (u x)) = fun _ ↦ signedPower p (u x₀) :=
    funext fun x ↦ by rw [Subsingleton.elim x x₀]
  rw [hcnst, integral_const, smul_eq_mul, ← metricTotalVolume_def] at hsp
  have hux0 : signedPower p (u x₀) = 0 :=
    (mul_eq_zero.mp hsp).resolve_left (metricTotalVolume_pos g).ne'
  have hu0 : u x₀ = 0 := (signedPower_eq_zero_iff p (u x₀)).mp hux0
  have hint1 := hu.integral_abs_rpow_eq_one
  have hzero : (fun x : M ↦ |u x| ^ p) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
    rw [Subsingleton.elim x x₀, hu0, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne']
  rw [hzero, integral_zero] at hint1
  norm_num at hint1

private lemma integrable_vol_y [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (gm : RMet) (φ : M → ℝ) (hφ : Continuous φ) : Integrable φ (dV gm) := by
  have _ := isFiniteMeasure_metricRiemannianVolume gm
  exact hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_slice_y {s : Set ℝ} {F : ℝ × M → ℝ} (hF : ContinuousOn F (s ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ s) : Continuous (fun x ↦ F (t, x)) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

end YamabeFlowHelpers

/-! ### 1. Dimension Helper and Proposition 7.4 (Unnormalized Yamabe Flow) -/

section DimensionAndProp74

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Any Riemannian manifold of real dimension at most `1` has identically zero scalar curvature. -/
theorem metricScalarCurvature_eq_zero_of_finrank_le_one
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hdim : finrank ℝ E ≤ 1) (x : M) :
    metricScalarCurvature g x = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x]
  exact CovariantDerivative.scalarCurvature_eq_zero_of_ricciTensor_eq_zero _ x
    (CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one _ x hdim)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Instantaneous variational `p`-Laplace integrand along unnormalized Yamabe flow
`\partial_t g = -R g`, written via `metricPLaplacePair`. -/
def unnormalizedYamabePLaplaceIntegrand
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f f_t : M → ℝ) : ℝ :=
  ((p - (finrank ℝ E : ℝ)) / 2) *
      (∫ x, metricGradNorm g f x ^ p * metricScalarCurvature g x
        ∂metricRiemannianVolume I M g) +
    p * ∫ x, metricPLaplacePair g p f f_t x ∂metricRiemannianVolume I M g

/-- Unfolding lemma for `unnormalizedYamabePLaplaceIntegrand`. -/
theorem unnormalizedYamabePLaplaceIntegrand_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f f_t : M → ℝ) :
    unnormalizedYamabePLaplaceIntegrand g p f f_t =
      ((p - (finrank ℝ E : ℝ)) / 2) *
          (∫ x, metricGradNorm g f x ^ p * metricScalarCurvature g x
            ∂metricRiemannianVolume I M g) +
        p * ∫ x, metricPLaplacePair g p f f_t x ∂metricRiemannianVolume I M g := by
  rw [unnormalizedYamabePLaplaceIntegrand]

private lemma conformal_grad_integral_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : M → ℝ)
    (hpow : ∀ x : M, metricGradNorm g f x ^ (p - 2) * metricGradNormSq g f x =
      metricGradNorm g f x ^ p) :
    (∫ x, metricGradNorm g f x ^ (p - 2) *
        ((metricScalarCurvature g x / 2) • g.inner x) (metricGrad g f x) (metricGrad g f x)
        ∂metricRiemannianVolume I M g) =
      (1 / 2 : ℝ) * ∫ x, metricGradNorm g f x ^ p * metricScalarCurvature g x
        ∂metricRiemannianVolume I M g := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp only [smul_apply, smul_eq_mul, norm_sq_metricGrad]
  rw [mul_comm (metricScalarCurvature g x / 2), ← mul_assoc, hpow x]
  ring

private lemma conformal_trace_integral_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : M → ℝ) :
    (∫ x, metricGradNorm g f x ^ p * Manifold.metricBilinTrace g
        (fun y ↦ (metricScalarCurvature g y / 2) • g.inner y) x ∂metricRiemannianVolume I M g) =
      ((finrank ℝ E : ℝ) / 2) * ∫ x, metricGradNorm g f x ^ p * metricScalarCurvature g x
        ∂metricRiemannianVolume I M g := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Manifold.metricBilinTrace_smul_inner]
  ring

/-- Identification of `unnormalizedYamabePLaplaceIntegrand` with `generalFlowPLaplaceIntegrand`
for `h = (R / 2) • g` (`0 < p`). -/
theorem unnormalizedYamabePLaplaceIntegrand_eq_generalFlow
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 0 < p) (f f_t : M → ℝ) :
    unnormalizedYamabePLaplaceIntegrand g p f f_t =
      generalFlowPLaplaceIntegrand g
        (fun x ↦ (metricScalarCurvature g x / 2) • g.inner x) p f f_t := by
  rw [unnormalizedYamabePLaplaceIntegrand_def, generalFlowPLaplaceIntegrand_def,
    conformal_grad_integral_eq g p f fun x ↦ (metricGradNorm_rpow_eq_mul_sq_y g hp f x).symm,
    conformal_trace_integral_eq g p f]
  ring

/-- For `p = 2` and `C²` `f`, `unnormalizedYamabePLaplaceIntegrand` matches the strong
divergence-form expression with `-2 \int_M (\Delta_2 f) f_t \, dV_g`. -/
theorem unnormalizedYamabePLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_two
    [I.Boundaryless] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f f_t : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hft : ContMDiff I 𝓘(ℝ) 1 f_t) :
    unnormalizedYamabePLaplaceIntegrand g 2 f f_t =
      (((2 : ℝ) - (finrank ℝ E : ℝ)) / 2) *
          (∫ x, metricGradNorm g f x ^ (2 : ℝ) * metricScalarCurvature g x
            ∂metricRiemannianVolume I M g) -
        2 * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
               ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
             let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
               Bundle.instIsContMDiffRiemannianBundle g
             ∫ x, pLaplaceBeltrami I 2 f x * f_t x ∂metricRiemannianVolume I M g) := by
  rw [unnormalizedYamabePLaplaceIntegrand_eq_generalFlow g two_pos f f_t,
    generalFlowPLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_two g _ hf hft,
    conformal_grad_integral_eq g 2 f fun x ↦ (metricGradNorm_rpow_eq_mul_sq_y g two_pos f x).symm,
    conformal_trace_integral_eq g 2 f]
  ring

/-- For any `p` and `C²` `f` with nonvanishing gradient, `unnormalizedYamabePLaplaceIntegrand`
matches the strong divergence-form expression with `-p \int_M (\Delta_p f) f_t \, dV_g`. -/
theorem unnormalizedYamabePLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_of_grad_ne_zero
    [I.Boundaryless] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) {f f_t : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hft : ContMDiff I 𝓘(ℝ) 1 f_t)
    (hgrad : ∀ x : M, metricGrad g f x ≠ 0) :
    unnormalizedYamabePLaplaceIntegrand g p f f_t =
      ((p - (finrank ℝ E : ℝ)) / 2) *
          (∫ x, metricGradNorm g f x ^ p * metricScalarCurvature g x
            ∂metricRiemannianVolume I M g) -
        p * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
               ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
             let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
               Bundle.instIsContMDiffRiemannianBundle g
             ∫ x, pLaplaceBeltrami I p f x * f_t x ∂metricRiemannianVolume I M g) := by
  have hpow : ∀ x : M,
      metricGradNorm g f x ^ (p - 2) * metricGradNormSq g f x = metricGradNorm g f x ^ p := by
    intro x
    have hne := metricGradNorm_ne_zero_of_metricGrad_ne_zero_y g (hgrad x)
    rw [← metricGradNorm_sq, ← Real.rpow_natCast _ 2,
      ← Real.rpow_add (lt_of_le_of_ne (metricGradNorm_nonneg _ _ _) hne.symm)]
    congr 1; ring
  have heq : unnormalizedYamabePLaplaceIntegrand g p f f_t =
      generalFlowPLaplaceIntegrand g
        (fun x ↦ (metricScalarCurvature g x / 2) • g.inner x) p f f_t := by
    rw [unnormalizedYamabePLaplaceIntegrand_def, generalFlowPLaplaceIntegrand_def,
      conformal_grad_integral_eq g p f hpow, conformal_trace_integral_eq g p f]
    ring
  rw [heq, generalFlowPLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_of_grad_ne_zero g _ p hf hft
    hgrad, conformal_grad_integral_eq g p f hpow, conformal_trace_integral_eq g p f]
  ring

/-- Existence of a canonical normalized `p`-Laplace test family on `interior s` along a smooth
unnormalized Yamabe flow on `s`. -/
theorem exists_canonical_testFamily_yamabeFlow
    [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hg : Manifold.IsSmoothYamabeFlowOn g s) {p : ℝ} (hp : 1 < p)
    {t₀ : ℝ} {f₀ : M → ℝ} (hf₀ : IsFirstPLaplaceEigenfunction (g t₀) p f₀) :
    ∃ f f_t : ℝ → M → ℝ, f t₀ = f₀ ∧ IsNormalizedPLaplaceTestFamily g p (interior s) f f_t :=
  exists_canonical_isNormalizedPLaplaceTestFamily
    ((hg.mono interior_subset).isSmoothMetricFlowOn isOpen_interior) hp hf₀

private lemma continuousOn_unnormalizedYamabePLaplaceIntegrand_Ico [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hT : 0 < T) (hg : Manifold.IsSmoothYamabeFlowOn g (Ico 0 T))
    {f f_t : ℝ → M → ℝ} (hf : IsNormalizedPLaplaceTestFamily g p (Ico 0 T) f f_t) :
    ContinuousOn
      (fun ξ ↦ unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)) (Ico 0 T) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : ContinuousOn (fun ξ ↦ ∫ x, metricGradNorm (g ξ) (f ξ) x ^ p *
      metricScalarCurvature (g ξ) x ∂metricRiemannianVolume I M (g ξ)) (Ico 0 T) :=
    continuousOn_integral_metricFamily hg.smooth
      (((continuousOn_metricGradNorm_family_y hg.smooth hf.continuousOn_mvfderiv).rpow_const
        fun _ _ ↦ Or.inr hp0.le).mul (continuousOn_metricScalarCurvature_Ico hT hg.smooth))
  have h2 : ContinuousOn (fun ξ ↦ ∫ x, metricPLaplacePair (g ξ) p (f ξ) (f_t ξ) x
      ∂metricRiemannianVolume I M (g ξ)) (Ico 0 T) :=
    continuousOn_integral_metricFamily hg.smooth
      (continuousOn_metricPLaplacePair_family_y hp hg.smooth hf.continuousOn_mvfderiv
        hf.continuousOn_mvfderiv_deriv)
  exact ((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).congr fun ξ _ ↦
    (unnormalizedYamabePLaplaceIntegrand_def (g ξ) p (f ξ) (f_t ξ)).symm

/-- Integral monotonicity lower bound for the first `p`-Laplace eigenvalue along a smooth
unnormalized Yamabe flow on `[0, T)`. -/
theorem firstPLaplaceEigenvalue_sub_ge_integral_yamabeFlow
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : Manifold.IsSmoothYamabeFlowOn g (Ico 0 T))
    {f f_t : ℝ → M → ℝ} (hf : IsNormalizedPLaplaceTestFamily g p (Ico 0 T) f f_t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico 0 T) (ht₂ : t₂ ∈ Ico 0 T) (ht₁₂ : t₁ ≤ t₂)
    (heig : IsFirstPLaplaceEigenfunction (g t₂) p (f t₂)) :
    firstPLaplaceEigenvalue (g t₁) p +
        ∫ ξ in t₁..t₂, unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ) ≤
      firstPLaplaceEigenvalue (g t₂) p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · simp only [intervalIntegral.integral_same, add_zero, le_rfl]
  have hTp : 0 < T := ht₁.1.trans_lt (ht₁₂.trans_lt ht₂.2)
  have hg_mf : Manifold.IsSmoothMetricFlowOn g
      (fun t x ↦ (metricScalarCurvature (g t) x / 2) • (g t).inner x) (Ioo 0 T) :=
    (hg.mono Ioo_subset_Ico_self).isSmoothMetricFlowOn isOpen_Ioo
  have hf_int : IsNormalizedPLaplaceTestFamily g p (Ioo 0 T) f f_t := hf.mono Ioo_subset_Ico_self
  have hstep : ∀ s ∈ Ioo 0 t₂, firstPLaplaceEigenvalue (g s) p +
      ∫ ξ in s..t₂, unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ) ≤
      firstPLaplaceEigenvalue (g t₂) p := fun s hs ↦ by
    have hsub : Icc s t₂ ⊆ Ioo 0 T := fun ξ hξ ↦ ⟨hs.1.trans_le hξ.1, hξ.2.trans_lt ht₂.2⟩
    have hge := firstPLaplaceEigenvalue_sub_ge_integral_of_subset hp hg_mf hf_int hs.2.le hsub heig
    have hint : (∫ ξ in s..t₂, generalFlowPLaplaceIntegrand (g ξ)
          (fun x ↦ (metricScalarCurvature (g ξ) x / 2) • (g ξ).inner x) p (f ξ) (f_t ξ)) =
        ∫ ξ in s..t₂, unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ) :=
      intervalIntegral.integral_congr fun ξ _ ↦
        (unnormalizedYamabePLaplaceIntegrand_eq_generalFlow (g ξ) hp0 (f ξ) (f_t ξ)).symm
    linarith
  rcases eq_or_lt_of_le ht₁.1 with h0 | ht₁_pos
  · subst h0
    have hdim : 1 ≤ finrank ℝ E := exists_finrank_ge_one_of_eigenfunction hp heig
    have hlam_cont : ContinuousOn (fun s ↦ firstPLaplaceEigenvalue (g s) p) (Ico 0 T) :=
      continuousOn_firstPLaplaceEigenvalue hp hdim hg.smooth.continuousOn
    have hL_cont : ContinuousOn
        (fun ξ ↦ unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)) (Icc 0 t₂) :=
      (continuousOn_unnormalizedYamabePLaplaceIntegrand_Ico hp hTp hg hf).mono
        (Icc_subset_Ico_right ht₂.2)
    have hL_int : IntegrableOn
        (fun ξ ↦ unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)) (uIcc 0 t₂) volume := by
      rw [uIcc_of_le hlt.le]
      exact hL_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun s ↦ ∫ ξ in (0 : ℝ)..s,
        unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)) (Icc 0 t₂) := by
      simpa only [uIcc_of_le hlt.le] using
        intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := t₂) hL_int
    have hint02 : IntervalIntegrable
        (fun ξ ↦ unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)) volume 0 t₂ :=
      (hL_cont.mono (by rw [uIcc_of_le hlt.le])).intervalIntegrable
    have hJ_cont : ContinuousOn (fun s ↦ ∫ ξ in s..t₂,
        unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)) (Icc 0 t₂) :=
      ((continuousOn_const (c := ∫ ξ in (0 : ℝ)..t₂,
          unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ))).sub hprim).congr
        fun s hs ↦ by
        have hint0s : IntervalIntegrable
            (fun ξ ↦ unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)) volume 0 s :=
          (hL_cont.mono (by
            rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
        exact (intervalIntegral.integral_interval_sub_left hint02 hint0s).symm
    have hlim_lam : Tendsto (fun s ↦ firstPLaplaceEigenvalue (g s) p) (𝓝[>] 0)
        (𝓝 (firstPLaplaceEigenvalue (g 0) p)) :=
      (hlam_cont 0 ⟨le_rfl, hTp⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGT hTp))
    have hlim_J : Tendsto (fun s ↦ ∫ ξ in s..t₂,
          unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)) (𝓝[>] 0)
        (𝓝 (∫ ξ in (0 : ℝ)..t₂, unnormalizedYamabePLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ))) :=
      (hJ_cont 0 ⟨le_rfl, hlt.le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hlt))
    refine le_of_tendsto_of_tendsto (hlim_lam.add hlim_J) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    exact hstep s hs
  · exact hstep t₁ ⟨ht₁_pos, hlt⟩

end DimensionAndProp74

/-! ### 2. Lemma 7.6 (Normalized and Unnormalized Variational Derivative) -/

section VariationalDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Existence of a canonical normalized `p`-Laplace test family on `interior s` along a smooth
normalized Yamabe flow on `s`. -/
theorem exists_canonical_testFamily_normalizedYamabeFlow
    [I.Boundaryless] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hg : Manifold.IsSmoothNormalizedYamabeFlowOn g s) {p : ℝ} (hp : 1 < p)
    {t₀ : ℝ} {f₀ : M → ℝ} (hf₀ : IsFirstPLaplaceEigenfunction (g t₀) p f₀) :
    ∃ f f_t : ℝ → M → ℝ, f t₀ = f₀ ∧ IsNormalizedPLaplaceTestFamily g p (interior s) f f_t :=
  exists_canonical_isNormalizedPLaplaceTestFamily
    ((hg.mono interior_subset).isSmoothMetricFlowOn isOpen_interior) hp hf₀

omit [T2Space M] in
private lemma conformal_integrand_simplify [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 1 < p) {f : M → ℝ}
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (φ : M → ℝ)
    (hh : ∀ x, h x = (φ x / 2) • g.inner x) :
    firstPLaplaceEigenvalue g p *
        (∫ x, |f x| ^ p * Manifold.metricBilinTrace g h x ∂metricRiemannianVolume I M g) +
      ∫ x, metricGradNorm g f x ^ (p - 2) *
          (p * h x (metricGrad g f x) (metricGrad g f x) -
            Manifold.metricBilinTrace g h x * metricGradNormSq g f x)
        ∂metricRiemannianVolume I M g =
      ((p - (finrank ℝ E : ℝ)) / 2) *
          (∫ x, metricGradNorm g f x ^ p * φ x ∂metricRiemannianVolume I M g) +
        ((finrank ℝ E : ℝ) / 2) * firstPLaplaceEigenvalue g p *
          (∫ x, |f x| ^ p * φ x ∂metricRiemannianVolume I M g) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htr (x : M) : Manifold.metricBilinTrace g h x = ((finrank ℝ E : ℝ) / 2) * φ x := by
    have hfun : h = fun y ↦ (φ y / 2) • g.inner y := funext hh
    rw [hfun, Manifold.metricBilinTrace_smul_inner]; ring
  have hI1 : (∫ x, |f x| ^ p * Manifold.metricBilinTrace g h x ∂metricRiemannianVolume I M g) =
      ((finrank ℝ E : ℝ) / 2) * ∫ x, |f x| ^ p * φ x ∂metricRiemannianVolume I M g := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [htr x]; ring
  have hI2 : (∫ x, metricGradNorm g f x ^ (p - 2) *
        (p * h x (metricGrad g f x) (metricGrad g f x) -
          Manifold.metricBilinTrace g h x * metricGradNormSq g f x)
        ∂metricRiemannianVolume I M g) =
      ((p - (finrank ℝ E : ℝ)) / 2) *
        ∫ x, metricGradNorm g f x ^ p * φ x ∂metricRiemannianVolume I M g := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hhx : h x (metricGrad g f x) (metricGrad g f x) =
        (φ x / 2) * metricGradNormSq g f x := by
      rw [hh x]; simp only [smul_apply, smul_eq_mul, norm_sq_metricGrad]
    rw [hhx, htr x]
    have hpow := metricGradNorm_rpow_eq_mul_sq_y g hp0 f x
    calc metricGradNorm g f x ^ (p - 2) *
          (p * ((φ x / 2) * metricGradNormSq g f x) -
            ((finrank ℝ E : ℝ) / 2) * φ x * metricGradNormSq g f x)
        = ((p - (finrank ℝ E : ℝ)) / 2) *
            ((metricGradNorm g f x ^ (p - 2) * metricGradNormSq g f x) * φ x) := by ring
      _ = ((p - (finrank ℝ E : ℝ)) / 2) * (metricGradNorm g f x ^ p * φ x) := by rw [hpow]
  rw [hI1, hI2]; ring

/-- Variational time-derivative of `generalSmoothEigenvalueFun` at an eigenfunction slice along a
smooth normalized Yamabe flow. -/
theorem hasDerivAt_generalSmoothEigenvalueFun_normalizedYamabeFlow
    [I.Boundaryless] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hg : Manifold.IsSmoothNormalizedYamabeFlowOn g s) {p : ℝ} (hp : 1 < p)
    {f f_t : ℝ → M → ℝ} (hf : IsNormalizedPLaplaceTestFamily g p (interior s) f f_t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ interior s) (heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀)) :
    let n : ℝ := (finrank ℝ E : ℝ)
    let r : ℝ := Manifold.metricAverageScalarCurvature I M (g t₀)
    HasDerivAt (generalSmoothEigenvalueFun g p f)
      (((p - n) / 2) *
          (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p * (metricScalarCurvature (g t₀) x - r)
            ∂metricRiemannianVolume I M (g t₀)) +
        (n / 2) * firstPLaplaceEigenvalue (g t₀) p *
          (∫ x, |f t₀ x| ^ p * (metricScalarCurvature (g t₀) x - r)
            ∂metricRiemannianVolume I M (g t₀))) t₀ := by
  intro n r
  have hg_mf := (hg.mono interior_subset).isSmoothMetricFlowOn isOpen_interior
  refine (hasDerivAt_generalSmoothEigenvalueFun_at_eigenfunction hp hg_mf hf
    (by rwa [interior_interior]) heig).congr_deriv ?_
  exact conformal_integrand_simplify (g t₀) hp (f := f t₀) _
    (fun x ↦ metricScalarCurvature (g t₀) x - r) fun _ ↦ rfl

/-- Variational time-derivative of `generalSmoothEigenvalueFun` at an eigenfunction slice along a
smooth unnormalized Yamabe flow. -/
theorem hasDerivAt_generalSmoothEigenvalueFun_yamabeFlow
    [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hg : Manifold.IsSmoothYamabeFlowOn g s) {p : ℝ} (hp : 1 < p)
    {f f_t : ℝ → M → ℝ} (hf : IsNormalizedPLaplaceTestFamily g p (interior s) f f_t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ interior s) (heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀)) :
    let n : ℝ := (finrank ℝ E : ℝ)
    HasDerivAt (generalSmoothEigenvalueFun g p f)
      (((p - n) / 2) *
          (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p * metricScalarCurvature (g t₀) x
            ∂metricRiemannianVolume I M (g t₀)) +
        (n / 2) * firstPLaplaceEigenvalue (g t₀) p *
          (∫ x, |f t₀ x| ^ p * metricScalarCurvature (g t₀) x
            ∂metricRiemannianVolume I M (g t₀))) t₀ := by
  intro n
  have hg_mf := (hg.mono interior_subset).isSmoothMetricFlowOn isOpen_interior
  refine (hasDerivAt_generalSmoothEigenvalueFun_at_eigenfunction hp hg_mf hf
    (by rwa [interior_interior]) heig).congr_deriv ?_
  exact conformal_integrand_simplify (g t₀) hp (f := f t₀) _
    (fun x ↦ metricScalarCurvature (g t₀) x) fun _ ↦ rfl

end VariationalDerivative

/-! ### 3. Theorems 7.5 and 7.7 (Strict Monotonicity and Riccati-Weighted Monotonicity) -/

section YamabeMonotonicityTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Strict monotonicity and almost-everywhere differentiability of `t ↦ firstPLaplaceEigenvalue
(g t) p` on `[0, T)` along an unnormalized Yamabe flow with `p ≥ finrank ℝ E`, `R(0) ≥ 0`, and
`R(0) ≢ 0`. -/
theorem firstPLaplaceEigenvalue_yamabeFlow_strictMonoOn_and_ae_differentiable
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hpn : (finrank ℝ E : ℝ) ≤ p)
    (hg : Manifold.IsSmoothYamabeFlowOn g (Ico 0 T))
    (hR0 : ∀ x : M, 0 ≤ metricScalarCurvature (g 0) x)
    (hRne : ∃ x₀ : M, 0 < metricScalarCurvature (g 0) x₀) :
    StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) ∧
      ∀ᵐ t ∂(volume.restrict (Ico 0 T)),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  by_cases hT : T ≤ 0
  · have hemp : Ico 0 T = ∅ := Ico_eq_empty (not_lt.mpr hT)
    exact ⟨fun _ hx ↦ absurd hx (by rw [hemp]; simp), by rw [hemp, Measure.restrict_empty]; simp⟩
  have hTp : 0 < T := lt_of_not_ge hT
  obtain ⟨x₀, hx₀⟩ := hRne
  have hdim2 : 2 ≤ finrank ℝ E := by
    by_contra hlt
    have hle : finrank ℝ E ≤ 1 := by omega
    linarith [metricScalarCurvature_eq_zero_of_finrank_le_one (g 0) hle x₀]
  have hdim1 : 1 ≤ finrank ℝ E := by omega
  have hstrict : StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) := by
    refine strictMonoOn_of_continuousOn_of_forall_left_lt
      (continuousOn_firstPLaplaceEigenvalue hp hdim1 hg.smooth.continuousOn) fun t₀ ht₀ ↦ ?_
    have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
    have ht₀i : t₀ ∈ interior (Ico 0 T) := by rw [interior_Ico]; exact ht₀
    obtain ⟨f₀, hf₀⟩ := exists_isFirstPLaplaceEigenfunction (g t₀) hp hdim1
    obtain ⟨f, f_t, hft₀, hfam⟩ := exists_canonical_testFamily_yamabeFlow hg hp hf₀
    have heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀) := hft₀.symm ▸ hf₀
    have hg_mf : Manifold.IsSmoothMetricFlowOn g
        (fun t x ↦ (metricScalarCurvature (g t) x / 2) • (g t).inner x) (Ioo 0 T) :=
      (hg.mono Ioo_subset_Ico_self).isSmoothMetricFlowOn isOpen_Ioo
    have hfam_int : IsNormalizedPLaplaceTestFamily g p (Ioo 0 T) f f_t := by
      rwa [interior_Ico] at hfam
    have hRpos : ∀ x : M, 0 < metricScalarCurvature (g t₀) x := fun x ↦ by
      have hpos_all := hg.scalarCurvature_pos_of_nonneg_and_ne hdim2 ht₀.1 ht₀.2 hR0 ⟨x₀, hx₀⟩
      exact hpos_all t₀ ⟨ht₀.1, le_rfl⟩ x
    have hRc : Continuous (fun x ↦ metricScalarCurvature (g t₀) x) :=
      (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
    obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn univ_nonempty hRc.continuousOn
    have hm_pos : 0 < metricScalarCurvature (g t₀) ym := hRpos ym
    have hlam_pos : 0 < firstPLaplaceEigenvalue (g t₀) p :=
      firstPLaplaceEigenvalue_pos (g t₀) hp hdim1
    have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hLat : 0 < generalFlowPLaplaceIntegrand (g t₀)
        (fun x ↦ (metricScalarCurvature (g t₀) x / 2) • (g t₀).inner x) p (f t₀) (f_t t₀) := by
      rw [generalFlowPLaplaceIntegrand_at_eigenfunction hp hg_mf hfam_int
        (by rw [interior_Ioo]; exact ht₀) heig,
        conformal_integrand_simplify (g t₀) hp (f := f t₀) _
          (fun x ↦ metricScalarCurvature (g t₀) x) fun _ ↦ rfl]
      have hterm1 : 0 ≤ ((p - (finrank ℝ E : ℝ)) / 2) *
          (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p * metricScalarCurvature (g t₀) x
            ∂metricRiemannianVolume I M (g t₀)) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hpn) two_pos.le)
          (integral_nonneg fun x ↦ mul_nonneg
            (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) p) (hRpos x).le)
      have hfc : Continuous (fun x ↦ |f t₀ x| ^ p) :=
        heig.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le
      have hI2 : metricScalarCurvature (g t₀) ym ≤
          ∫ x, |f t₀ x| ^ p * metricScalarCurvature (g t₀) x
            ∂metricRiemannianVolume I M (g t₀) := by
        rw [← mul_one (metricScalarCurvature (g t₀) ym), ← heig.integral_abs_rpow_eq_one,
          mul_comm, ← integral_mul_const]
        exact integral_mono (integrable_vol_y (g t₀) _ (hfc.mul continuous_const))
          (integrable_vol_y (g t₀) _ (hfc.mul hRc)) fun x ↦
          mul_le_mul_of_nonneg_left (hym (mem_univ x)) (Real.rpow_nonneg (abs_nonneg _) p)
      have hterm2 : 0 < ((finrank ℝ E : ℝ) / 2) * firstPLaplaceEigenvalue (g t₀) p *
          (∫ x, |f t₀ x| ^ p * metricScalarCurvature (g t₀) x
            ∂metricRiemannianVolume I M (g t₀)) :=
        mul_pos (mul_pos (div_pos hn_pos two_pos) hlam_pos) (hm_pos.trans_le hI2)
      linarith
    obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.mp
      ((continuousOn_generalFlowPLaplaceIntegrand hp hg_mf hfam_int t₀ ht₀).eventually
        (isOpen_Ioi.mem_nhds hLat))
    refine ⟨min δ t₀, lt_min hδ ht₀.1, fun t₁ ht₁ ↦ ?_⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_lt (le_max_left 0 _) ht₁.1
    have hsub : Icc t₁ t₀ ⊆ Ioo 0 T := fun ξ hξ ↦ ⟨ht₁_pos.trans_le hξ.1, hξ.2.trans_lt ht₀.2⟩
    have hip := intervalIntegral.intervalIntegral_pos_of_pos_on
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht₁.2.le
        ((continuousOn_generalFlowPLaplaceIntegrand hp hg_mf hfam_int).mono hsub))
      (fun ξ hξ ↦ hδb ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right 0 _).trans_lt ht₁.1, min_le_left δ t₀, hξ.1],
          by linarith [hξ.2]⟩, hsub ⟨hξ.1.le, hξ.2.le⟩⟩) ht₁.2
    have hpr := firstPLaplaceEigenvalue_sub_ge_integral_of_subset hp hg_mf hfam_int ht₁.2.le hsub
      heig
    linarith
  exact ⟨hstrict, ae_differentiableAt_of_monotoneOn_Ico hstrict.monotoneOn⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Riccati lower and upper bounds on scalar curvature along a smooth unnormalized Yamabe flow with
strictly positive initial scalar curvature. -/
theorem yamabeFlow_scalarCurvature_bounds [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T : ℝ} (hg : Manifold.IsSmoothYamabeFlowOn g (Ico 0 T))
    (hR0 : ∀ x : M, 0 < metricScalarCurvature (g 0) x) :
    let ρ₀ : ℝ := ⨅ x : M, metricScalarCurvature (g 0) x
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let T' : ℝ := min ρ₀⁻¹ T
    let T'' : ℝ := min σ₀⁻¹ T
    (0 < ρ₀ ∧ ρ₀ ≤ σ₀) ∧
    (∀ t ∈ Ico 0 T', ∀ x : M, ρ₀ / yamabeFactor ρ₀ t ≤ metricScalarCurvature (g t) x) ∧
    (∀ t ∈ Ico 0 T'', ∀ x : M, metricScalarCurvature (g t) x ≤ σ₀ / yamabeFactor σ₀ t) := by
  intro ρ₀ σ₀ T' T''
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hdim2 : 2 ≤ finrank ℝ E := by
    by_contra hlt
    have hle : finrank ℝ E ≤ 1 := by omega
    linarith [metricScalarCurvature_eq_zero_of_finrank_le_one (g 0) hle x₀, hR0 x₀]
  have hdim1 : 1 ≤ finrank ℝ E := by omega
  have hR0_cont : Continuous (fun x ↦ metricScalarCurvature (g 0) x) :=
    (contMDiff_metricScalarCurvature_slice (g 0)).continuous
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hR0_cont.continuousOn
  obtain ⟨xmax, _, hxmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hR0_cont.continuousOn
  have hbddL : BddBelow (Set.range fun x : M ↦ metricScalarCurvature (g 0) x) :=
    ⟨metricScalarCurvature (g 0) xmin, fun _ ⟨y, hy⟩ ↦ hy ▸ hxmin (mem_univ y)⟩
  have hbddU : BddAbove (Set.range fun x : M ↦ metricScalarCurvature (g 0) x) :=
    ⟨metricScalarCurvature (g 0) xmax, fun _ ⟨y, hy⟩ ↦ hy ▸ hxmax (mem_univ y)⟩
  have hρ_eq : ρ₀ = metricScalarCurvature (g 0) xmin :=
    le_antisymm (ciInf_le hbddL xmin) (le_ciInf fun y ↦ hxmin (mem_univ y))
  have hσ_eq : σ₀ = metricScalarCurvature (g 0) xmax :=
    le_antisymm (ciSup_le fun y ↦ hxmax (mem_univ y)) (le_ciSup hbddU xmax)
  have hρ_pos : 0 < ρ₀ := hρ_eq ▸ hR0 xmin
  have hρσ : ρ₀ ≤ σ₀ := by rw [hρ_eq, hσ_eq]; exact hxmax (mem_univ xmin)
  refine ⟨⟨hρ_pos, hρσ⟩, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have ht_lt : t < ρ₀⁻¹ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_T : t < T := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hden_pos : 0 < 1 - ρ₀ * (t - 0) := by
      simpa only [sub_zero, ← yamabeFactor_def] using yamabeFactor_pos hρ_pos ht_lt
    have hlow := hg.scalarCurvature_ge_riccati_on_Ico hdim1 ht.1 ht_T
      (fun y ↦ ciInf_le hbddL y) hden_pos t ⟨ht.1, le_rfl⟩ x
    simpa only [sub_zero, ← yamabeFactor_def] using hlow
  · have hσ_pos : 0 < σ₀ := lt_of_lt_of_le hρ_pos hρσ
    have ht_lt : t < σ₀⁻¹ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_T : t < T := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hn1 : 0 ≤ (finrank ℝ E : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := Nat.one_le_cast.mpr hdim1; linarith
    have hden_pos : ∀ τ ∈ Icc 0 t, 0 < yamabeFactor σ₀ τ := fun _ hτ ↦
      yamabeFactor_pos hσ_pos (hτ.2.trans_lt ht_lt)
    let φ : ℝ → ℝ := fun τ ↦ σ₀ / yamabeFactor σ₀ τ
    have hφ_deriv : ∀ τ ∈ Ioc 0 t, HasDerivAt φ (φ τ ^ 2) τ := fun τ hτ ↦ by
      have hdp := hden_pos τ ⟨hτ.1.le, hτ.2⟩
      refine ((hasDerivAt_const τ σ₀).div (hasDerivAt_yamabeFactor σ₀ τ) hdp.ne').congr_deriv ?_
      dsimp only [φ]; rw [yamabeFactor_def]; field_simp [hdp.ne']; ring
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      continuousOn_const.div (continuous_yamabeFactor σ₀).continuousOn
        fun τ hτ ↦ (hden_pos τ hτ).ne'
    have hu_cont : ContinuousOn (fun p : ℝ × M ↦ metricScalarCurvature (g p.1) p.2)
        (Icc 0 t ×ˢ Set.univ) := continuousOn_metricScalarCurvature_Icc ht.1 ht_T hg.smooth
    have hcomp : IsCompact (Icc (0 : ℝ) t ×ˢ (Set.univ : Set M)) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn ⟨(0, x), ⟨⟨le_rfl, ht.1⟩, mem_univ x⟩⟩ hu_cont
    obtain ⟨τ₀, _, hτ₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht.1⟩ hφ_cont
    let C : ℝ := max (metricScalarCurvature (g p₀.1) p₀.2 + φ τ₀) 0
    have hup := parabolic_upper_bound_of_le_mul_laplaceBeltrami (g := g) ht.1
      (α := fun _ _ ↦ (finrank ℝ E : ℝ) - 1) (u := fun τ y ↦ metricScalarCurvature (g τ) y)
      (u_t := fun τ y ↦
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
        ((finrank ℝ E : ℝ) - 1) * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature y +
          (leviCivitaConnection I M).scalarCurvature y ^ 2)
      (X := fun _ _ ↦ 0) (φ := φ) (φ' := fun τ ↦ φ τ ^ 2) (F := fun _ s ↦ s ^ 2)
      (fun _ _ _ ↦ hn1) hu_cont (fun τ _ ↦ contMDiff_metricScalarCurvature_slice (g τ))
      (fun τ hτ y ↦ by
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
        exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
          ⟨hτ.1, lt_of_le_of_lt hτ.2 ht_T⟩ (fun _ _ _ ↦ rfl) y).hasDerivWithinAt)
      hφ_cont (fun τ hτ ↦ (hφ_deriv τ hτ).hasDerivWithinAt)
      (fun y ↦ by simpa only [φ, yamabeFactor_zero, div_one] using le_ciSup hbddU y)
      (fun _ _ ↦ le_rfl)
      (fun τ _ y ↦ by
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
        dsimp only
        rw [show (fun z ↦ metricScalarCurvature (g τ) z) =
              (leviCivitaConnection I M).scalarCurvature from
            funext fun z ↦ metricScalarCurvature_eq_scalarCurvature (g τ) (fun _ _ _ ↦ rfl) z,
          metricScalarCurvature_eq_scalarCurvature (g τ) (fun _ _ _ ↦ rfl) y,
          inner_zero_left, add_zero])
      ⟨C, fun τ hτ y hgt ↦ by
        have hmy := hp₀ (show (τ, y) ∈ Icc (0 : ℝ) t ×ˢ Set.univ from
          ⟨⟨hτ.1.le, hτ.2⟩, mem_univ y⟩)
        have htau := hτ₀ ⟨hτ.1.le, hτ.2⟩
        dsimp only at hmy htau
        have hsum_le : metricScalarCurvature (g τ) y + φ τ ≤ C :=
          (add_le_add hmy htau).trans (le_max_left _ _)
        nlinarith [sub_pos.mpr hgt]⟩
    exact hup t ⟨ht.1, le_rfl⟩ x

private lemma continuous_eigenfunction_curv_terms [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 1 < p) {f₀ : M → ℝ} (heig : IsFirstPLaplaceEigenfunction g p f₀) :
    Continuous (fun x ↦ metricScalarCurvature g x) ∧
    Continuous (fun x ↦ metricGradNorm g f₀ x ^ p) ∧
    Continuous (fun x ↦ |f₀ x| ^ p) :=
  ⟨(contMDiff_metricScalarCurvature_slice g).continuous,
    (continuous_metricPLaplacePair g hp heig.contMDiff heig.contMDiff).congr fun x ↦
      metricPLaplacePair_self g hp f₀ x,
    heig.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp).le⟩

private lemma yamabeFlow_eigenvalue_monotonic_branches [I.Boundaryless] [CompactSpace M]
    [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : Manifold.IsSmoothYamabeFlowOn g (Ico 0 T))
    (hR0 : ∀ x : M, 0 < metricScalarCurvature (g 0) x) :
    let n : ℝ := (finrank ℝ E : ℝ)
    let ρ₀ : ℝ := ⨅ x : M, metricScalarCurvature (g 0) x
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let T' : ℝ := min ρ₀⁻¹ T
    let T'' : ℝ := min σ₀⁻¹ T
    (p < n → MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor ρ₀ t ^ (n / 2) * yamabeFactor σ₀ t ^ ((p - n) / 2)) (Ico 0 T'')) ∧
    (n ≤ p → MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor ρ₀ t ^ (p / 2)) (Ico 0 T')) ∧
    (p < n → AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor ρ₀ t ^ ((p - n) / 2) * yamabeFactor σ₀ t ^ (n / 2)) (Ico 0 T'')) ∧
    (n ≤ p → AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor σ₀ t ^ (p / 2)) (Ico 0 T'')) := by
  intro n ρ₀ σ₀ T' T''
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hdim2 : 2 ≤ finrank ℝ E := by
    by_contra hlt
    have hle : finrank ℝ E ≤ 1 := by omega
    linarith [metricScalarCurvature_eq_zero_of_finrank_le_one (g 0) hle x₀, hR0 x₀]
  have hdim1 : 1 ≤ finrank ℝ E := by omega
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨⟨hρ_pos, hρσ⟩, hRlo, hRhi⟩ := yamabeFlow_scalarCurvature_bounds hg hR0
  have hσ_pos : 0 < σ₀ := lt_of_lt_of_le hρ_pos hρσ
  have hT'_le : T' ≤ T := min_le_right _ _
  have hT''_le : T'' ≤ T := min_le_right _ _
  have hT''_le_T' : T'' ≤ T' :=
    min_le_min ((inv_le_inv₀ hσ_pos hρ_pos).mpr hρσ) le_rfl
  have hlam_cont : ∀ b ≤ T, ContinuousOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 b) :=
    fun b hb ↦ (continuousOn_firstPLaplaceEigenvalue hp hdim1 hg.smooth.continuousOn).mono
      (Ico_subset_Ico_right hb)
  have hlam_pos : ∀ t : ℝ, 0 < firstPLaplaceEigenvalue (g t) p := fun t ↦
    firstPLaplaceEigenvalue_pos (g t) hp hdim1
  have hfac_ρ : ∀ t ∈ Ico 0 T', 0 < yamabeFactor ρ₀ t := fun t ht ↦
    yamabeFactor_pos hρ_pos (ht.2.trans_le (min_le_left _ _))
  have hfac_σ : ∀ t ∈ Ico 0 T'', 0 < yamabeFactor σ₀ t := fun t ht ↦
    yamabeFactor_pos hσ_pos (ht.2.trans_le (min_le_left _ _))
  have hbar_setup : ∀ t₀ ∈ Ioo 0 T, ∃ f f_t : ℝ → M → ℝ,
      IsFirstPLaplaceEigenfunction (g t₀) p (f t₀) ∧
      IsNormalizedPLaplaceTestFamily g p (Ioo 0 T) f f_t ∧
      (∀ t ∈ Ioo 0 T, firstPLaplaceEigenvalue (g t) p ≤ generalSmoothEigenvalueFun g p f t) ∧
      generalSmoothEigenvalueFun g p f t₀ = firstPLaplaceEigenvalue (g t₀) p ∧
      HasDerivAt (generalSmoothEigenvalueFun g p f)
        (((p - n) / 2) * (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p *
            metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) +
          (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (∫ x, |f t₀ x| ^ p *
            metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀))) t₀ := by
    intro t₀ ht₀
    obtain ⟨f₀, hf₀⟩ := exists_isFirstPLaplaceEigenfunction (g t₀) hp hdim1
    obtain ⟨f, f_t, hft₀, hfam⟩ := exists_canonical_testFamily_yamabeFlow hg hp hf₀
    have hfam_int : IsNormalizedPLaplaceTestFamily g p (Ioo 0 T) f f_t := by
      rwa [interior_Ico] at hfam
    have heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀) := hft₀.symm ▸ hf₀
    refine ⟨f, f_t, heig, hfam_int, fun t ht ↦ ?_,
      generalSmoothEigenvalueFun_eq_of_eigenfunction g heig,
      hasDerivAt_generalSmoothEigenvalueFun_yamabeFlow hg hp hfam
        (by rw [interior_Ico]; exact ht₀) heig⟩
    exact generalSmoothEigenvalueFun_ge_firstPLaplaceEigenvalue g hp (hfam_int.spatial_c1 t ht)
      (hfam_int.norm_lp_eq_one t ht) (hfam_int.signedPower_mean_zero t ht)
  have hbar_int_ge : ∀ (t₀ : ℝ) (f₀ : M → ℝ) (heig : IsFirstPLaplaceEigenfunction (g t₀) p f₀)
      (c : ℝ), (∀ x : M, c ≤ metricScalarCurvature (g t₀) x) →
      c * firstPLaplaceEigenvalue (g t₀) p ≤
        ∫ x, metricGradNorm (g t₀) f₀ x ^ p * metricScalarCurvature (g t₀) x
          ∂metricRiemannianVolume I M (g t₀) ∧
      c ≤ ∫ x, |f₀ x| ^ p * metricScalarCurvature (g t₀) x
        ∂metricRiemannianVolume I M (g t₀) := by
    intro t₀ f₀ heig c hc
    obtain ⟨hRc, hgc, hfc⟩ := continuous_eigenfunction_curv_terms (g t₀) hp heig
    refine ⟨?_, ?_⟩
    · rw [← heig.pLaplaceDirichletEnergy_eq, pLaplaceDirichletEnergy_def, mul_comm c,
        ← integral_mul_const]
      exact integral_mono (integrable_vol_y (g t₀) _ (hgc.mul continuous_const))
        (integrable_vol_y (g t₀) _ (hgc.mul hRc)) fun x ↦
        mul_le_mul_of_nonneg_left (hc x) (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) p)
    · rw [← mul_one c, ← heig.integral_abs_rpow_eq_one, mul_comm c, ← integral_mul_const]
      exact integral_mono (integrable_vol_y (g t₀) _ (hfc.mul continuous_const))
        (integrable_vol_y (g t₀) _ (hfc.mul hRc)) fun x ↦
        mul_le_mul_of_nonneg_left (hc x) (Real.rpow_nonneg (abs_nonneg _) p)
  have hbar_int_le : ∀ (t₀ : ℝ) (f₀ : M → ℝ) (heig : IsFirstPLaplaceEigenfunction (g t₀) p f₀)
      (C : ℝ), (∀ x : M, metricScalarCurvature (g t₀) x ≤ C) →
      (∫ x, metricGradNorm (g t₀) f₀ x ^ p * metricScalarCurvature (g t₀) x
        ∂metricRiemannianVolume I M (g t₀)) ≤ C * firstPLaplaceEigenvalue (g t₀) p ∧
      (∫ x, |f₀ x| ^ p * metricScalarCurvature (g t₀) x
        ∂metricRiemannianVolume I M (g t₀)) ≤ C := by
    intro t₀ f₀ heig C hC
    obtain ⟨hRc, hgc, hfc⟩ := continuous_eigenfunction_curv_terms (g t₀) hp heig
    refine ⟨?_, ?_⟩
    · rw [← heig.pLaplaceDirichletEnergy_eq, pLaplaceDirichletEnergy_def, mul_comm C,
        ← integral_mul_const]
      exact integral_mono (integrable_vol_y (g t₀) _ (hgc.mul hRc))
        (integrable_vol_y (g t₀) _ (hgc.mul continuous_const)) fun x ↦
        mul_le_mul_of_nonneg_left (hC x) (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) p)
    · rw [← mul_one C, ← heig.integral_abs_rpow_eq_one, mul_comm C, ← integral_mul_const]
      exact integral_mono (integrable_vol_y (g t₀) _ (hfc.mul hRc))
        (integrable_vol_y (g t₀) _ (hfc.mul continuous_const)) fun x ↦
        mul_le_mul_of_nonneg_left (hC x) (Real.rpow_nonneg (abs_nonneg _) p)
  refine ⟨fun hpn ↦ ?_, fun hnp ↦ ?_, fun hpn ↦ ?_, fun hnp ↦ ?_⟩
  · have hm := monotoneOn_mul_of_locally_dominated_deriv_ge (hlam_cont T'' hT''_le)
      (fun t _ ↦ hlam_pos t)
      (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos (hfac_ρ t ⟨ht.1, ht.2.trans_le hT''_le_T'⟩) _)
        (Real.rpow_pos_of_pos (hfac_σ t ht) _))
      (fun t ht ↦ hasDerivAt_yamabeFactor_rpow_mul (hfac_ρ t ⟨ht.1, ht.2.trans_le hT''_le_T'⟩)
        (hfac_σ t ht))
      fun t₀ ht₀ ↦ by
        have ht₀T : t₀ ∈ Ioo 0 T := ⟨ht₀.1, ht₀.2.trans_le hT''_le⟩
        have ht₀'' : t₀ ∈ Ico 0 T'' := Ioo_subset_Ico_self ht₀
        have ht₀' : t₀ ∈ Ico 0 T' := ⟨ht₀''.1, ht₀''.2.trans_le hT''_le_T'⟩
        obtain ⟨f, _, heig, _, hge, heq, hderiv⟩ := hbar_setup t₀ ht₀T
        have ⟨_, hI2_lo⟩ := hbar_int_ge t₀ (f t₀) heig (ρ₀ / yamabeFactor ρ₀ t₀) (hRlo t₀ ht₀')
        have ⟨hI1_hi, _⟩ := hbar_int_le t₀ (f t₀) heig (σ₀ / yamabeFactor σ₀ t₀) (hRhi t₀ ht₀'')
        have h1 : ((p - n) / 2) * (σ₀ / yamabeFactor σ₀ t₀ * firstPLaplaceEigenvalue (g t₀) p) ≤
            ((p - n) / 2) * (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p *
              metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) :=
          mul_le_mul_of_nonpos_left hI1_hi (by linarith)
        have h2 : (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (ρ₀ / yamabeFactor ρ₀ t₀) ≤
            (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (∫ x, |f t₀ x| ^ p *
              metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) :=
          mul_le_mul_of_nonneg_left hI2_lo (mul_nonneg (div_nonneg hn_pos.le two_pos.le)
            (hlam_pos t₀).le)
        refine ⟨generalSmoothEigenvalueFun g p f, _, min t₀ (T - t₀), lt_min ht₀.1 (sub_pos.mpr
          ht₀T.2), hderiv, heq, fun t ht ↦ hge t ⟨by linarith [ht.2.1, min_le_left t₀ (T - t₀)],
            by linarith [ht.2.2, min_le_right t₀ (T - t₀)]⟩, ?_⟩
        have hfr1 := hfac_ρ t₀ ht₀'
        have hfr2 := hfac_σ t₀ ht₀''
        have hdiv : -((-(n / 2 * ρ₀ / yamabeFactor ρ₀ t₀) -
              (p - n) / 2 * σ₀ / yamabeFactor σ₀ t₀) *
            (yamabeFactor ρ₀ t₀ ^ (n / 2) * yamabeFactor σ₀ t₀ ^ ((p - n) / 2)) /
            (yamabeFactor ρ₀ t₀ ^ (n / 2) * yamabeFactor σ₀ t₀ ^ ((p - n) / 2))) =
            n / 2 * (ρ₀ / yamabeFactor ρ₀ t₀) + (p - n) / 2 * (σ₀ / yamabeFactor σ₀ t₀) := by
          have hne : yamabeFactor ρ₀ t₀ ^ (n / 2) * yamabeFactor σ₀ t₀ ^ ((p - n) / 2) ≠ 0 :=
            (mul_pos (Real.rpow_pos_of_pos hfr1 _) (Real.rpow_pos_of_pos hfr2 _)).ne'
          field_simp [hne]; ring
        rw [hdiv, heq]; linarith
    exact hm.congr fun t _ ↦ (mul_assoc _ _ _).symm
  · refine monotoneOn_mul_of_locally_dominated_deriv_ge
      (w' := fun t ↦ -(p / 2 * ρ₀ / yamabeFactor ρ₀ t) * yamabeFactor ρ₀ t ^ (p / 2))
      (hlam_cont T' hT'_le) (fun t _ ↦ hlam_pos t)
      (fun t ht ↦ Real.rpow_pos_of_pos (hfac_ρ t ht) _)
      (fun t ht ↦ (hasDerivAt_yamabeFactor_rpow (hfac_ρ t ht)).congr_deriv (by
        rw [Real.rpow_sub (hfac_ρ t ht), Real.rpow_one]
        field_simp [(hfac_ρ t ht).ne']))
      fun t₀ ht₀ ↦ by
        have ht₀T : t₀ ∈ Ioo 0 T := ⟨ht₀.1, ht₀.2.trans_le hT'_le⟩
        have ht₀' : t₀ ∈ Ico 0 T' := Ioo_subset_Ico_self ht₀
        obtain ⟨f, _, heig, _, hge, heq, hderiv⟩ := hbar_setup t₀ ht₀T
        have ⟨hI1_lo, hI2_lo⟩ := hbar_int_ge t₀ (f t₀) heig (ρ₀ / yamabeFactor ρ₀ t₀)
          (hRlo t₀ ht₀')
        have h1 : ((p - n) / 2) * (ρ₀ / yamabeFactor ρ₀ t₀ * firstPLaplaceEigenvalue (g t₀) p) ≤
            ((p - n) / 2) * (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p *
              metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) :=
          mul_le_mul_of_nonneg_left hI1_lo (by linarith)
        have h2 : (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (ρ₀ / yamabeFactor ρ₀ t₀) ≤
            (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (∫ x, |f t₀ x| ^ p *
              metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) :=
          mul_le_mul_of_nonneg_left hI2_lo (mul_nonneg (div_nonneg hn_pos.le two_pos.le)
            (hlam_pos t₀).le)
        refine ⟨generalSmoothEigenvalueFun g p f, _, min t₀ (T - t₀), lt_min ht₀.1 (sub_pos.mpr
          ht₀T.2), hderiv, heq, fun t ht ↦ hge t ⟨by linarith [ht.2.1, min_le_left t₀ (T - t₀)],
            by linarith [ht.2.2, min_le_right t₀ (T - t₀)]⟩, ?_⟩
        have hfr1 := hfac_ρ t₀ ht₀'
        have hdiv : -((-(p / 2 * ρ₀ / yamabeFactor ρ₀ t₀) * yamabeFactor ρ₀ t₀ ^ (p / 2)) /
            yamabeFactor ρ₀ t₀ ^ (p / 2)) = (p / 2) * (ρ₀ / yamabeFactor ρ₀ t₀) := by
          have hne : yamabeFactor ρ₀ t₀ ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hfr1 _).ne'
          field_simp [hne]
        rw [hdiv, heq]; linarith
  · have ha := antitoneOn_mul_of_locally_dominated_deriv_le (hlam_cont T'' hT''_le)
      (fun t _ ↦ hlam_pos t)
      (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos (hfac_ρ t ⟨ht.1, ht.2.trans_le hT''_le_T'⟩) _)
        (Real.rpow_pos_of_pos (hfac_σ t ht) _))
      (fun t ht ↦ hasDerivAt_yamabeFactor_rpow_mul (hfac_ρ t ⟨ht.1, ht.2.trans_le hT''_le_T'⟩)
        (hfac_σ t ht))
      fun t₀ ht₀ ↦ by
        have ht₀T : t₀ ∈ Ioo 0 T := ⟨ht₀.1, ht₀.2.trans_le hT''_le⟩
        have ht₀'' : t₀ ∈ Ico 0 T'' := Ioo_subset_Ico_self ht₀
        have ht₀' : t₀ ∈ Ico 0 T' := ⟨ht₀''.1, ht₀''.2.trans_le hT''_le_T'⟩
        obtain ⟨f, _, heig, _, hge, heq, hderiv⟩ := hbar_setup t₀ ht₀T
        have ⟨hI1_lo, _⟩ := hbar_int_ge t₀ (f t₀) heig (ρ₀ / yamabeFactor ρ₀ t₀) (hRlo t₀ ht₀')
        have ⟨_, hI2_hi⟩ := hbar_int_le t₀ (f t₀) heig (σ₀ / yamabeFactor σ₀ t₀) (hRhi t₀ ht₀'')
        have h1 : ((p - n) / 2) * (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p *
              metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) ≤
            ((p - n) / 2) * (ρ₀ / yamabeFactor ρ₀ t₀ * firstPLaplaceEigenvalue (g t₀) p) :=
          mul_le_mul_of_nonpos_left hI1_lo (by linarith)
        have h2 : (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (∫ x, |f t₀ x| ^ p *
              metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) ≤
            (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (σ₀ / yamabeFactor σ₀ t₀) :=
          mul_le_mul_of_nonneg_left hI2_hi (mul_nonneg (div_nonneg hn_pos.le two_pos.le)
            (hlam_pos t₀).le)
        refine ⟨generalSmoothEigenvalueFun g p f, _, min t₀ (T - t₀), lt_min ht₀.1 (sub_pos.mpr
          ht₀T.2), hderiv, heq, fun t ht ↦ hge t ⟨by linarith [ht.2.1, min_le_left t₀ (T - t₀)],
            by linarith [ht.2.2, min_le_right t₀ (T - t₀)]⟩, ?_⟩
        have hfr1 := hfac_ρ t₀ ht₀'
        have hfr2 := hfac_σ t₀ ht₀''
        have hdiv : -((-((p - n) / 2 * ρ₀ / yamabeFactor ρ₀ t₀) -
              n / 2 * σ₀ / yamabeFactor σ₀ t₀) *
            (yamabeFactor ρ₀ t₀ ^ ((p - n) / 2) * yamabeFactor σ₀ t₀ ^ (n / 2)) /
            (yamabeFactor ρ₀ t₀ ^ ((p - n) / 2) * yamabeFactor σ₀ t₀ ^ (n / 2))) =
            (p - n) / 2 * (ρ₀ / yamabeFactor ρ₀ t₀) + n / 2 * (σ₀ / yamabeFactor σ₀ t₀) := by
          have hne : yamabeFactor ρ₀ t₀ ^ ((p - n) / 2) * yamabeFactor σ₀ t₀ ^ (n / 2) ≠ 0 :=
            (mul_pos (Real.rpow_pos_of_pos hfr1 _) (Real.rpow_pos_of_pos hfr2 _)).ne'
          field_simp [hne]; ring
        rw [hdiv, heq]; linarith
    exact ha.congr fun t _ ↦ (mul_assoc _ _ _).symm
  · refine antitoneOn_mul_of_locally_dominated_deriv_le
      (w' := fun t ↦ -(p / 2 * σ₀ / yamabeFactor σ₀ t) * yamabeFactor σ₀ t ^ (p / 2))
      (hlam_cont T'' hT''_le) (fun t _ ↦ hlam_pos t)
      (fun t ht ↦ Real.rpow_pos_of_pos (hfac_σ t ht) _)
      (fun t ht ↦ (hasDerivAt_yamabeFactor_rpow (hfac_σ t ht)).congr_deriv (by
        rw [Real.rpow_sub (hfac_σ t ht), Real.rpow_one]
        field_simp [(hfac_σ t ht).ne']))
      fun t₀ ht₀ ↦ by
        have ht₀T : t₀ ∈ Ioo 0 T := ⟨ht₀.1, ht₀.2.trans_le hT''_le⟩
        have ht₀'' : t₀ ∈ Ico 0 T'' := Ioo_subset_Ico_self ht₀
        obtain ⟨f, _, heig, _, hge, heq, hderiv⟩ := hbar_setup t₀ ht₀T
        have ⟨hI1_hi, hI2_hi⟩ := hbar_int_le t₀ (f t₀) heig (σ₀ / yamabeFactor σ₀ t₀)
          (hRhi t₀ ht₀'')
        have h1 : ((p - n) / 2) * (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p *
              metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) ≤
            ((p - n) / 2) * (σ₀ / yamabeFactor σ₀ t₀ * firstPLaplaceEigenvalue (g t₀) p) :=
          mul_le_mul_of_nonneg_left hI1_hi (by linarith)
        have h2 : (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (∫ x, |f t₀ x| ^ p *
              metricScalarCurvature (g t₀) x ∂metricRiemannianVolume I M (g t₀)) ≤
            (n / 2) * firstPLaplaceEigenvalue (g t₀) p * (σ₀ / yamabeFactor σ₀ t₀) :=
          mul_le_mul_of_nonneg_left hI2_hi (mul_nonneg (div_nonneg hn_pos.le two_pos.le)
            (hlam_pos t₀).le)
        refine ⟨generalSmoothEigenvalueFun g p f, _, min t₀ (T - t₀), lt_min ht₀.1 (sub_pos.mpr
          ht₀T.2), hderiv, heq, fun t ht ↦ hge t ⟨by linarith [ht.2.1, min_le_left t₀ (T - t₀)],
            by linarith [ht.2.2, min_le_right t₀ (T - t₀)]⟩, ?_⟩
        have hfr2 := hfac_σ t₀ ht₀''
        have hdiv : -((-(p / 2 * σ₀ / yamabeFactor σ₀ t₀) * yamabeFactor σ₀ t₀ ^ (p / 2)) /
            yamabeFactor σ₀ t₀ ^ (p / 2)) = (p / 2) * (σ₀ / yamabeFactor σ₀ t₀) := by
          have hne : yamabeFactor σ₀ t₀ ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hfr2 _).ne'
          field_simp [hne]
        rw [hdiv, heq]; linarith

/-- Riccati-weighted monotonicity/antitonicity and global almost-everywhere differentiability of
`t ↦ firstPLaplaceEigenvalue (g t) p` along a smooth unnormalized Yamabe flow with `R(0) > 0`. -/
theorem firstPLaplaceEigenvalue_yamabeFlow_monotonic_and_ae_differentiable
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : Manifold.IsSmoothYamabeFlowOn g (Ico 0 T))
    (hR0 : ∀ x : M, 0 < metricScalarCurvature (g 0) x) :
    let n : ℝ := (finrank ℝ E : ℝ)
    let ρ₀ : ℝ := ⨅ x : M, metricScalarCurvature (g 0) x
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let T' : ℝ := min ρ₀⁻¹ T
    let T'' : ℝ := min σ₀⁻¹ T
    (0 < ρ₀ ∧ ρ₀ ≤ σ₀) ∧
    (∀ t ∈ Ico 0 T', ∀ x : M, ρ₀ / yamabeFactor ρ₀ t ≤ metricScalarCurvature (g t) x) ∧
    (∀ t ∈ Ico 0 T'', ∀ x : M, metricScalarCurvature (g t) x ≤ σ₀ / yamabeFactor σ₀ t) ∧
    (p < n → MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor ρ₀ t ^ (n / 2) * yamabeFactor σ₀ t ^ ((p - n) / 2)) (Ico 0 T'')) ∧
    (n ≤ p → MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor ρ₀ t ^ (p / 2)) (Ico 0 T')) ∧
    (p < n → AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor ρ₀ t ^ ((p - n) / 2) * yamabeFactor σ₀ t ^ (n / 2)) (Ico 0 T'')) ∧
    (n ≤ p → AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor σ₀ t ^ (p / 2)) (Ico 0 T'')) ∧
    (∀ᵐ t ∂(volume.restrict (Ico 0 T)),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t) := by
  intro n ρ₀ σ₀ T' T''
  have hb := yamabeFlow_scalarCurvature_bounds hg hR0
  have hm := yamabeFlow_eigenvalue_monotonic_branches hp hg hR0
  refine ⟨hb.1, hb.2.1, hb.2.2, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, ?_⟩
  by_cases hT : T ≤ 0
  · rw [Ico_eq_empty (not_lt.mpr hT), Measure.restrict_empty]; simp
  have hTp : 0 < T := lt_of_not_ge hT
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hdim1 : 1 ≤ finrank ℝ E := by
    by_contra hlt
    have hle : finrank ℝ E ≤ 1 := by omega
    linarith [metricScalarCurvature_eq_zero_of_finrank_le_one (g 0) hle x₀, hR0 x₀]
  refine ae_differentiableAt_Ico_of_locally_Ioo fun t₀ ht₀ ↦ ?_
  have hR_cont : ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2)
      (Icc 0 ((t₀ + T) / 2) ×ˢ Set.univ) :=
    continuousOn_metricScalarCurvature_Icc (by linarith [ht₀.1]) (by linarith [ht₀.2]) hg.smooth
  have hcomp_R : IsCompact (Icc (0 : ℝ) ((t₀ + T) / 2) ×ˢ (Set.univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨qmax, _, hqmax⟩ := hcomp_R.exists_isMaxOn
    ⟨(0, x₀), ⟨⟨le_rfl, by linarith [ht₀.1, ht₀.2]⟩, mem_univ x₀⟩⟩ hR_cont
  let M_R : ℝ := max (metricScalarCurvature (g qmax.1) qmax.2) 1
  have hM_pos : 0 < M_R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (t₀ / 2) (min ((T - t₀) / 2) (M_R⁻¹ / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos ht₀.1)
    (lt_min (half_pos (sub_pos.mpr ht₀.2)) (half_pos (inv_pos.mpr hM_pos)))
  let c : ℝ := t₀ - δ
  have hc_pos : 0 < c := by dsimp [c]; linarith [min_le_left (t₀ / 2) (min ((T - t₀) / 2)
    (M_R⁻¹ / 2)), ht₀.1]
  have hc_lt : c < t₀ := by dsimp [c]; linarith
  have hc_T : c < T := hc_lt.trans ht₀.2
  let g_c : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    fun τ ↦ g (c + τ)
  have hshift_maps : MapsTo (fun q : ℝ × M ↦ (c + q.1, q.2))
      (Ico 0 (T - c) ×ˢ Set.univ) (Ico 0 T ×ˢ Set.univ) := fun q hq ↦
    ⟨⟨by linarith [hq.1.1, hc_pos], by linarith [hq.1.2]⟩, mem_univ q.2⟩
  have hshift_sm : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      (fun q : ℝ × M ↦ (c + q.1, q.2)) :=
    ((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hg_c : Manifold.IsSmoothYamabeFlowOn g_c (Ico 0 (T - c)) :=
    { smooth := hg.smooth.comp hshift_sm.contMDiffOn hshift_maps
      flow := fun τ hτ x v w ↦ by
        have hfl := hg.flow (c + τ) ⟨by linarith [hτ.1, hc_pos], by linarith [hτ.2]⟩ x v w
        exact hfl.comp τ ((hasDerivAt_id τ).const_add c) |>.congr_deriv (by ring) }
  have hRc_pos : ∀ x : M, 0 < metricScalarCurvature (g_c 0) x := fun x ↦ by
    dsimp only [g_c]; rw [add_zero]
    exact hg.scalarCurvature_pos_on_Ico hdim1 hc_pos.le hc_T hR0 c ⟨hc_pos.le, le_rfl⟩ x
  have hRc_cont : Continuous (fun x ↦ metricScalarCurvature (g_c 0) x) :=
    (contMDiff_metricScalarCurvature_slice (g_c 0)).continuous
  let ρ_c : ℝ := ⨅ x : M, metricScalarCurvature (g_c 0) x
  let σ_c : ℝ := ⨆ x : M, metricScalarCurvature (g_c 0) x
  let T_c'' : ℝ := min σ_c⁻¹ (T - c)
  have hσc_le : σ_c ≤ M_R := ciSup_le fun y ↦ by
    dsimp only [g_c]; rw [add_zero]
    have hqm := hqmax (show (c, y) ∈ Icc (0 : ℝ) ((t₀ + T) / 2) ×ˢ Set.univ from
      ⟨⟨hc_pos.le, by linarith [hc_lt, ht₀.2]⟩, mem_univ y⟩)
    dsimp only at hqm
    exact hqm.trans (le_max_left _ _)
  obtain ⟨⟨hρc_pos, hρσ_c⟩, _, _⟩ := yamabeFlow_scalarCurvature_bounds hg_c hRc_pos
  have hσc_pos : 0 < σ_c := lt_of_lt_of_le hρc_pos hρσ_c
  have hT_c_gt : δ < T_c'' := by
    have h1 : δ < σ_c⁻¹ := by
      have hmin : δ ≤ M_R⁻¹ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hinv : M_R⁻¹ ≤ σ_c⁻¹ := (inv_le_inv₀ hM_pos hσc_pos).mpr hσc_le
      linarith [inv_pos.mpr hM_pos]
    have h2 : δ < T - c := by
      have hmin : δ ≤ (T - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp [c]; linarith [sub_pos.mpr ht₀.2]
    exact lt_min h1 h2
  have hb_sub : c + T_c'' ≤ T := by linarith [min_le_right σ_c⁻¹ (T - c)]
  have hm_c := yamabeFlow_eigenvalue_monotonic_branches hp hg_c hRc_pos
  have hfac_ρc : ∀ τ ∈ Ioo 0 T_c'', 0 < yamabeFactor ρ_c τ := fun τ hτ ↦
    yamabeFactor_pos hρc_pos (hτ.2.trans_le ((min_le_min ((inv_le_inv₀ hσc_pos hρc_pos).mpr
      hρσ_c) le_rfl).trans (min_le_left _ _)))
  have hfac_σc : ∀ τ ∈ Ioo 0 T_c'', 0 < yamabeFactor σ_c τ := fun τ hτ ↦
    yamabeFactor_pos hσc_pos (hτ.2.trans_le (min_le_left _ _))
  have hae_shifted : ∀ᵐ τ ∂(volume.restrict (Ico 0 T_c'')),
      DifferentiableAt ℝ (fun u ↦ firstPLaplaceEigenvalue (g_c u) p) τ := by
    by_cases hlt : p < n
    · refine ae_differentiableAt_of_monotoneOn_mul_pos
        ((hm_c.1 hlt).congr fun τ _ ↦ mul_assoc _ _ _)
        (fun τ hτ ↦ (hasDerivAt_yamabeFactor_rpow_mul (hfac_ρc τ hτ)
          (hfac_σc τ hτ)).differentiableAt)
        (fun τ hτ ↦ (mul_pos (Real.rpow_pos_of_pos (hfac_ρc τ hτ) _)
          (Real.rpow_pos_of_pos (hfac_σc τ hτ) _)).ne')
    · refine ae_differentiableAt_of_antitoneOn_mul_pos (hm_c.2.2.2 (not_lt.mp hlt))
        (fun τ hτ ↦ (hasDerivAt_yamabeFactor_rpow (hfac_σc τ hτ)).differentiableAt)
        (fun τ hτ ↦ (Real.rpow_pos_of_pos (hfac_σc τ hτ) _).ne')
  let φ : ℝ → ℝ := fun t ↦ t - c
  have himg : φ '' Ioo c (c + T_c'') = Ioo 0 T_c'' := by
    ext τ; refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hτ; exact ⟨c + τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by dsimp [φ]; ring⟩
  have hae_comp : ∀ᵐ t ∂(volume.restrict (Ico c (c + T_c''))),
      DifferentiableAt ℝ ((fun u ↦ firstPLaplaceEigenvalue (g_c u) p) ∘ φ) t :=
    ae_differentiableAt_comp_of_strictMono_deriv_pos_Ico
      (fun t _ ↦ (hasDerivAt_id t).sub_const c) continuousOn_const (fun _ _ ↦ zero_lt_one)
      (by rw [himg]
          exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hae_shifted)
  refine ⟨c, c + T_c'', ⟨hc_lt, by dsimp [c]; linarith⟩,
    fun t ht ↦ ⟨hc_pos.trans ht.1, ht.2.trans_le hb_sub⟩, ?_⟩
  refine (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hae_comp).mono fun t ht ↦ ?_
  exact (show ((fun u ↦ firstPLaplaceEigenvalue (g_c u) p) ∘ φ) =
    fun τ ↦ firstPLaplaceEigenvalue (g τ) p from funext fun τ ↦ by
      dsimp only [Function.comp_apply, g_c, φ]; rw [add_sub_cancel]) ▸ ht

end YamabeMonotonicityTheorems

/-! ### 4. Concrete Non-Vacuity Witness on the Unit 3-Sphere `S³` -/

section Sphere3Witness

private lemma connectedSpace_sphere_three :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  TauCeti.connectedSpace_euclideanSphere (by norm_num : 1 < 4)

private lemma contMDiffOn_metric_const_time_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ φ s)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg_eq : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
      (g t).inner x v w = φ t * g₀.inner x v w) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ) := by
  have hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M ↦ φ q.1) (s ×ˢ Set.univ) :=
    hφ.comp contMDiff_fst.contMDiffOn (fun _ hq ↦ hq.1)
  have hg₀ : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (g₀.inner q.2)) (s ×ˢ Set.univ) :=
    (g₀.contMDiff.comp contMDiff_snd).contMDiffOn
  rintro ⟨t₁, x₁⟩ hq₁
  let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₁
  have hx₁ : x₁ ∈ eB.baseSet := mem_baseSet_trivializationAt _ _ x₁
  rw [contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  have h2 := (contMDiffWithinAt_totalSpace_iff.mp (hg₀ (t₁, x₁) hq₁)).2
  refine ((hf (t₁, x₁) hq₁).smul h2).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds (eB.open_baseSet.mem_nhds hx₁))]
      with q hqs hqx
    have hinner : (g q.1).inner q.2 = φ q.1 • g₀.inner q.2 := by
      ext v w
      rw [hg_eq q.1 hqs.1 q.2 v w]
      simp only [smul_apply, smul_eq_mul]
    change (eB.linearEquivAt ℝ q.2 hqx) ((g q.1).inner q.2) = _
    rw [hinner, map_smul]; rfl
  · have hinner : (g t₁).inner x₁ = φ t₁ • g₀.inner x₁ := by
      ext v w
      rw [hg_eq t₁ hq₁.1 x₁ v w]
      simp only [smul_apply, smul_eq_mul]
    change (eB.linearEquivAt ℝ x₁ hx₁) ((g t₁).inner x₁) = _
    rw [hinner, map_smul]; rfl

/-- Non-vacuity witness on `S³`: the shrinking round metric `g(t) = (1 - 6 t) g_{S³}` on
`[0, 1/6)` solves the unnormalized Yamabe flow with `metricScalarCurvature (g 0) x = 6`,
satisfying strict monotonicity and a.e. differentiability for `p ≥ 3` and the Riccati-weighted
monotonicity bounds for both `1 < p < 3` and `3 ≤ p`. -/
theorem sphere3_yamabeFlow_witness :
    let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := borel _
    let _ : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨rfl⟩
    let gS3 : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
      (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE le_top
    let c : ℝ → ℝ := fun t ↦ if t < 1 / 6 then 1 - 6 * t else 1
    let g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
      fun t ↦ gS3.rescale (fun _ ↦ c t) contMDiff_const fun _ ↦ by
        dsimp only [c]; split_ifs with h <;> linarith
    Manifold.IsSmoothYamabeFlowOn g (Ico 0 (1 / 6)) ∧
    (∀ x, metricScalarCurvature (g 0) x = 6) ∧
    (∀ p : ℝ, 3 ≤ p →
      StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 (1 / 6)) ∧
      ∀ᵐ t ∂(volume.restrict (Ico 0 (1 / 6))),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t) ∧
    (∀ p : ℝ, 1 < p → p < 3 →
      MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor 6 t ^ ((3 : ℝ) / 2) * yamabeFactor 6 t ^ ((p - 3) / 2)) (Ico 0 (1 / 6)) ∧
      AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor 6 t ^ ((p - 3) / 2) * yamabeFactor 6 t ^ ((3 : ℝ) / 2)) (Ico 0 (1 / 6))) ∧
    (∀ p : ℝ, 3 ≤ p →
      MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor 6 t ^ (p / 2)) (Ico 0 (1 / 6)) ∧
      AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        yamabeFactor 6 t ^ (p / 2)) (Ico 0 (1 / 6))) := by
  intro instFact instMeas instBorel gS3 c g
  let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_sphere_three
  have hc_pos : ∀ t, 0 < c t := fun t ↦ by dsimp only [c]; split_ifs with h <;> linarith
  have hRgS3 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, metricScalarCurvature gS3 x = 6 :=
    fun x ↦ by
    let _ : RiemannianBundle (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        TangentSpace (𝓡 3) y) := ⟨gS3.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) y) :=
      Bundle.instIsContMDiffRiemannianBundle gS3
    rw [metricScalarCurvature_eq_scalarCurvature gS3 (fun _ _ _ ↦ rfl) x,
      ← gS3.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x,
      TauCeti.scalarCurvature_sphereRoundMetric_ofLE]
    norm_num
  have hRg : ∀ t ∈ Ico (0 : ℝ) (1 / 6), ∀ x, metricScalarCurvature (g t) x = 6 / (1 - 6 * t) := by
    intro t ht x
    have hct : c t = 1 - 6 * t := by
      dsimp only [c]; split_ifs with h
      · rfl
      · exact absurd ht.2 h
    dsimp only [g]
    rw [Manifold.metricScalarCurvature_rescale_const gS3 (hc_pos t) x, hRgS3 x, hct, div_eq_inv_mul]
  have hflow : Manifold.IsSmoothYamabeFlowOn g (Ico 0 (1 / 6)) := by
    refine ⟨?_, ?_⟩
    · refine contMDiffOn_metric_const_time_mul gS3 (φ := fun t ↦ 1 - 6 * t)
        (contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn
        fun t ht x v w ↦ ?_
      have hct : c t = 1 - 6 * t := by
        dsimp only [c]; split_ifs with h
        · rfl
        · exact absurd ht.2 h
      dsimp only [g]
      rw [ContMDiffRiemannianMetric.rescale_inner, hct]
    · intro t ht x v w
      have hct : c t = 1 - 6 * t := by
        dsimp only [c]; split_ifs with h
        · rfl
        · exact absurd ht.2 h
      have hct_pos : 0 < 1 - 6 * t := by linarith [ht.2]
      have hd : HasDerivAt (fun τ ↦ (1 - 6 * τ) * gS3.inner x v w) (-6 * gS3.inner x v w) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - 6 * τ) (-6) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 6)
          change HasDerivAt (fun τ : ℝ ↦ 1 - 6 * τ) (0 - 6 * 1) t at h
          simpa only [mul_one, zero_sub] using h
        simpa only [mul_one] using h1.mul_const (gS3.inner x v w)
      have hev : (fun τ ↦ (g τ).inner x v w) =ᶠ[𝓝 t] fun τ ↦ (1 - 6 * τ) * gS3.inner x v w := by
        filter_upwards [isOpen_Iio.mem_nhds ht.2] with τ hτ
        dsimp only [g]
        rw [ContMDiffRiemannianMetric.rescale_inner, show c τ = 1 - 6 * τ from by
          dsimp only [c]; split_ifs with h
          · rfl
          · exact absurd hτ h]
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hRg t ht x]
      dsimp only [g]
      rw [ContMDiffRiemannianMetric.rescale_inner, hct]
      field_simp [hct_pos.ne']
  have hR0 : ∀ x, metricScalarCurvature (g 0) x = 6 := fun x ↦ by
    have h0 := hRg 0 ⟨le_rfl, by norm_num⟩ x
    simpa using h0
  have hR0_pos : ∀ x, 0 < metricScalarCurvature (g 0) x := fun x ↦ by rw [hR0 x]; norm_num
  have hR0_nn : ∀ x, 0 ≤ metricScalarCurvature (g 0) x := fun x ↦ (hR0_pos x).le
  have hρ_eq : (⨅ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (g 0) x) = 6 := by
    rw [show (fun x ↦ metricScalarCurvature (g 0) x) = fun _ ↦ (6 : ℝ) from funext hR0, ciInf_const]
  have hσ_eq : (⨆ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (g 0) x) = 6 := by
    rw [show (fun x ↦ metricScalarCurvature (g 0) x) = fun _ ↦ (6 : ℝ) from funext hR0, ciSup_const]
  have hT_eq : min (6 : ℝ)⁻¹ (1 / 6) = 1 / 6 := by norm_num
  refine ⟨hflow, hR0, ?_, ?_, ?_⟩
  · intro p hp3
    have hp1 : 1 < p := by linarith
    have hpn : (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) ≤ p := by
      rw [finrank_euclideanSpace_fin]; norm_num; exact hp3
    obtain ⟨x₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
    exact firstPLaplaceEigenvalue_yamabeFlow_strictMonoOn_and_ae_differentiable hp1 hpn hflow hR0_nn
      ⟨x₀, hR0_pos x₀⟩
  · intro p hp1 hp3
    have hyam :=
      firstPLaplaceEigenvalue_yamabeFlow_monotonic_and_ae_differentiable hp1 hflow hR0_pos
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, hρ_eq, hσ_eq, hT_eq] at hyam
    exact ⟨hyam.2.2.2.1 hp3, hyam.2.2.2.2.2.1 hp3⟩
  · intro p hp3
    have hp1 : 1 < p := by linarith
    have hyam :=
      firstPLaplaceEigenvalue_yamabeFlow_monotonic_and_ae_differentiable hp1 hflow hR0_pos
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, hρ_eq, hσ_eq, hT_eq] at hyam
    exact ⟨hyam.2.2.2.2.1 hp3, hyam.2.2.2.2.2.2.1 hp3⟩

end Sphere3Witness

end Papers.arxiv_0912_4775
end
