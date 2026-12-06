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
public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_0912_4775.Continuity
public import Papers.arxiv_0912_4775.FlowTestFamily
public import Papers.arxiv_0912_4775.GeneralMetricFlow
public import Papers.arxiv_0912_4775.MonotonicityCalculus

import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureVariation
import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum
import PaperLib.Geometry.GeometricFlowsMinMax.StrongParabolicMinimum
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Sphere.Connected

/-!
# First `p`-Laplace Eigenvalue Along Unnormalized Ricci Flow (`arXiv:0912.4775`, §§1, 3, 4)

Formalization of Sections 1, 3, and 4 of Jia-Yong Wu, Er-Min Wang, and Yu Zheng, *First eigenvalue
of the `p`-Laplace operator along the Ricci flow* (`arXiv:0912.4775`), proved under standard Lean
axioms on closed smooth Riemannian manifolds `(M, g(t))`.

## Source correspondence

* `main.tex` (ll. 675–769): `unnormalizedRicciPLaplaceIntegrand`,
  `exists_canonical_testFamily_ricciFlow`, `firstPLaplaceEigenvalue_sub_ge_integral_ricciFlow_Ioo`,
  `firstPLaplaceEigenvalue_sub_ge_integral_ricciFlow`.
* `main.tex` (ll. 238–275, 774–850, Remark 1.2(3), sharp `(\ref{remain})` repair):
  `ricciFlow_scalarCurvature_gt_of_ge_and_ne_Ioo`,
  `firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_and_ae_differentiable`,
  `firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_of_strict_pinch`.
* `main.tex` (ll. 982–1103, Remark):
  `ricciFlow_scalarCurvature_ge_riccati_of_pinch`,
  `firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_riccatiPowerWeight`,
  `T10b_ae_differentiable_Ico`, `firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_Ico_of_pinch`.
* Concrete `S³` non-vacuity witnesses: `shrinkingSphereThreeRicciFlow` and witness theorems for
  `\label{T101a}` and `\label{T10b}`.
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

section UnnormalizedRicciSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "mkBil" => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
local notation "mkTan" => TotalSpace.mk' E
local notation "dV" => metricRiemannianVolume I M
local notation "mGrad" => metricGrad
local notation "mNorm" => metricGradNorm
local notation "mNormSq" => metricGradNormSq
local notation "mPair" => metricPLaplacePair
local notation "mRic" => metricRicciCLM
local notation "mScal" => metricScalarCurvature
local notation "pLap" => pLaplaceBeltrami

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private abbrev rBundle (gm : RMet) : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
  ⟨gm.toContinuousRiemannianMetric.toRiemannianMetric⟩

omit [T2Space M] [IsManifold I ∞ M] in
private lemma subsingleton_tangentSpace_of_finrank_zero (h0 : finrank ℝ E = 0) (x : M) :
    Subsingleton (TangentSpace I x) :=
  (finrank_zero_iff (R := ℝ) (M := E)).mp h0

omit [T2Space M] in
private lemma metricGrad_eq_zero_of_finrank_zero (h0 : finrank ℝ E = 0) (gm : RMet)
    (φ : M → ℝ) (x : M) : mGrad gm φ x = 0 := by
  have _ := subsingleton_tangentSpace_of_finrank_zero (I := I) h0 x
  exact Subsingleton.elim _ 0

omit [T2Space M] in
private lemma metricGradNorm_eq_zero_of_finrank_zero (h0 : finrank ℝ E = 0) (gm : RMet)
    (φ : M → ℝ) (x : M) : mNorm gm φ x = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
  have _ := subsingleton_tangentSpace_of_finrank_zero (I := I) h0 x
  rw [metricGradNorm_def, metricGradNormSq_def]
  dsimp only
  rw [Subsingleton.elim (α := TangentSpace I x) (mgradient I φ x) 0]
  simp

private lemma metricScalarCurvature_eq_zero_of_finrank_zero (h0 : finrank ℝ E = 0)
    (gm : RMet) (x : M) : mScal gm x = 0 := by
  let b0 := (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E)
    (mem_baseSet_trivializationAt _ _ x)
  rw [← Manifold.metricBilinTrace_ricciCLM, Manifold.metricBilinTrace_def,
    LinearMap.trace_eq_matrix_trace ℝ b0]
  let _ : IsEmpty (Fin (finrank ℝ E)) := by rw [h0]; infer_instance
  exact Matrix.trace_eq_zero_of_isEmpty _

private lemma finrank_pos_of_scalarCurvature_ne_zero (gm : RMet) {x : M}
    (hx : mScal gm x ≠ 0) : 1 ≤ finrank ℝ E := by
  by_contra h0
  exact hx (metricScalarCurvature_eq_zero_of_finrank_zero (by omega) gm x)

omit [T2Space M] in
private lemma integral_pos_of_continuous_nonneg_of_pos [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (gm : RMet) {φ : M → ℝ} (hcont : Continuous φ)
    (hnn : ∀ x : M, 0 ≤ φ x) {x₀ : M} (hx₀ : 0 < φ x₀) :
    0 < ∫ x, φ x ∂dV gm := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨gm.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle gm.toContinuousRiemannianMetric
  have _ := isFiniteMeasure_metricRiemannianVolume gm
  rw [metricRiemannianVolume_def]
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace φ) hnn hx₀.ne'


private lemma ricciFlow_shift_isSmoothRicciFlowOn
    {g : ℝ → RMet} {T a : ℝ} (_ha0 : 0 < a) (hg : IsSmoothRicciFlowOn g (Ico 0 T)) :
    IsSmoothRicciFlowOn (fun τ ↦ g (a + τ)) (Ioo (-a) (T - a)) := by
  have hmap : MapsTo (fun q : ℝ × M ↦ (a + q.1, q.2)) (Ioo (-a) (T - a) ×ˢ univ)
      (Ico 0 T ×ˢ univ) := fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
  refine ⟨hg.smooth.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    hmap, fun τ hτ x v w ↦ ?_⟩
  have hmem : a + τ ∈ Ico 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  exact ((hg.flow (a + τ) hmem x v w).comp τ ((hasDerivAt_id τ).const_add a)).congr_deriv
    (mul_one _)

private lemma ricciFlow_shift_isSmoothMetricFlowOn
    {g : ℝ → RMet} {T a : ℝ} (ha0 : 0 < a) (hg : IsSmoothRicciFlowOn g (Ico 0 T)) :
    Manifold.IsSmoothMetricFlowOn (fun τ ↦ g (a + τ)) (fun τ ↦ mRic (g (a + τ)))
      (Ico 0 (T - a)) :=
  (ricciFlow_isSmoothMetricFlowOn isOpen_Ioo (ricciFlow_shift_isSmoothRicciFlowOn ha0 hg)).mono
    fun _ hτ ↦ ⟨by linarith [hτ.1], hτ.2⟩

/-! ### 1. Proposition 3.1: Variational Inequality Along Unnormalized Ricci Flow -/

section Proposition31

variable [MeasurableSpace M] [BorelSpace M]

/-- Instantaneous `p`-Laplace variational integrand `\mathcal{G}(g, f, f_t)` along the
unnormalized Ricci flow `\partial_t g = -2 \mathrm{Ric}_g`. -/
def unnormalizedRicciPLaplaceIntegrand [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f f_t : M → ℝ) : ℝ :=
  generalFlowPLaplaceIntegrand g (metricRicciCLM g) p f f_t

/-- Equivalence of `unnormalizedRicciPLaplaceIntegrand` with `generalFlowPLaplaceIntegrand`. -/
theorem unnormalizedRicciPLaplaceIntegrand_eq_generalFlow [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f f_t : M → ℝ) :
    unnormalizedRicciPLaplaceIntegrand g p f f_t =
      generalFlowPLaplaceIntegrand g (metricRicciCLM g) p f f_t := by
  rfl

/-- Unfolding formula for `unnormalizedRicciPLaplaceIntegrand` (`(\ref{fracww})`). -/
theorem unnormalizedRicciPLaplaceIntegrand_def [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f f_t : M → ℝ) :
    unnormalizedRicciPLaplaceIntegrand g p f f_t =
      p * (∫ x, metricGradNorm g f x ^ (p - 2) *
            metricRicciCLM g x (metricGrad g f x) (metricGrad g f x)
            ∂metricRiemannianVolume I M g) +
        p * (∫ x, metricPLaplacePair g p f f_t x ∂metricRiemannianVolume I M g) -
        ∫ x, metricGradNorm g f x ^ p * metricScalarCurvature g x
          ∂metricRiemannianVolume I M g := by
  rw [unnormalizedRicciPLaplaceIntegrand_eq_generalFlow, generalFlowPLaplaceIntegrand_def]
  simp_rw [Manifold.metricBilinTrace_ricciCLM]

/-- For `p = 2` and `C²` `f`, `unnormalizedRicciPLaplaceIntegrand` matches the strong
divergence-form expression with `- 2 \int_M (\Delta_2 f) f_t \, dV_g`. -/
theorem unnormalizedRicciPLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_two
    [I.Boundaryless] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f f_t : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hft : ContMDiff I 𝓘(ℝ) 1 f_t) :
    unnormalizedRicciPLaplaceIntegrand g 2 f f_t =
      2 * (∫ x, metricGradNorm g f x ^ ((2 : ℝ) - 2) *
            metricRicciCLM g x (metricGrad g f x) (metricGrad g f x)
            ∂metricRiemannianVolume I M g) -
        2 * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
               ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
             let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
               Bundle.instIsContMDiffRiemannianBundle g
             ∫ x, pLaplaceBeltrami I 2 f x * f_t x ∂metricRiemannianVolume I M g) -
        ∫ x, metricGradNorm g f x ^ (2 : ℝ) * metricScalarCurvature g x
          ∂metricRiemannianVolume I M g := by
  rw [unnormalizedRicciPLaplaceIntegrand_eq_generalFlow,
    generalFlowPLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_two g (mRic g) hf hft]
  simp_rw [Manifold.metricBilinTrace_ricciCLM]

/-- For `C²` `f` with nonvanishing gradient, `unnormalizedRicciPLaplaceIntegrand` matches the
strong divergence-form expression (`(\ref{fracww})`). -/
theorem unnormalizedRicciPLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_of_grad_ne_zero
    [I.Boundaryless] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) {f f_t : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hft : ContMDiff I 𝓘(ℝ) 1 f_t)
    (hgrad : ∀ x : M, metricGrad g f x ≠ 0) :
    unnormalizedRicciPLaplaceIntegrand g p f f_t =
      p * (∫ x, metricGradNorm g f x ^ (p - 2) *
            metricRicciCLM g x (metricGrad g f x) (metricGrad g f x)
            ∂metricRiemannianVolume I M g) -
        p * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
               ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
             let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
               Bundle.instIsContMDiffRiemannianBundle g
             ∫ x, pLaplaceBeltrami I p f x * f_t x ∂metricRiemannianVolume I M g) -
        ∫ x, metricGradNorm g f x ^ p * metricScalarCurvature g x
          ∂metricRiemannianVolume I M g := by
  rw [unnormalizedRicciPLaplaceIntegrand_eq_generalFlow,
    generalFlowPLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_of_grad_ne_zero g (mRic g) p hf hft
      hgrad]
  simp_rw [Manifold.metricBilinTrace_ricciCLM]

/-- Existence of a canonical normalized `p`-Laplace test family along a smooth Ricci flow on
`(0, T)` anchored at an eigenfunction slice `t₀ ∈ (0, T)`. -/
theorem exists_canonical_testFamily_ricciFlow [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T p t₀ : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (_ht₀ : t₀ ∈ Ioo 0 T) {f₀ : M → ℝ}
    (hf₀ : IsFirstPLaplaceEigenfunction (g t₀) p f₀) :
    ∃ f f_t : ℝ → M → ℝ,
      f t₀ = f₀ ∧ IsNormalizedPLaplaceTestFamily g p (Ioo 0 T) f f_t :=
  exists_canonical_isNormalizedPLaplaceTestFamily
    (ricciFlow_isSmoothMetricFlowOn isOpen_Ioo (hg.mono Ioo_subset_Ico_self)) hp hf₀

/-- **Proposition 3.1** on open-interior subintervals `[t₁, t₂] ⊂ (0, T)`. -/
theorem firstPLaplaceEigenvalue_sub_ge_integral_ricciFlow_Ioo
    [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ioo 0 T))
    {f f_t : ℝ → M → ℝ} (hf : IsNormalizedPLaplaceTestFamily g p (Ioo 0 T) f f_t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T) (ht₂ : t₂ ∈ Ioo 0 T) (ht₁₂ : t₁ ≤ t₂)
    (heig : IsFirstPLaplaceEigenfunction (g t₂) p (f t₂)) :
    firstPLaplaceEigenvalue (g t₁) p +
        ∫ ξ in t₁..t₂, unnormalizedRicciPLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ) ≤
      firstPLaplaceEigenvalue (g t₂) p :=
  firstPLaplaceEigenvalue_sub_ge_integral_of_subset hp
    (ricciFlow_isSmoothMetricFlowOn isOpen_Ioo hg) hf ht₁₂
    (fun _ hx ↦ ⟨ht₁.1.trans_le hx.1, hx.2.trans_lt ht₂.2⟩) heig

section BoundaryContinuityHelpers

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuousOn_metricGrad_bundle' {s : Set ℝ} {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (s ×ˢ univ))
    {φ : ℝ → M → ℝ} (hφ : ContinuousOn (fun q : ℝ × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (mvfderiv I (φ q.1) q.2)) (s ×ˢ univ)) :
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
  let _ := rBundle (g q.1)
  refine ext_inner_right ℝ fun v ↦ ?_
  have hs := congrArg (fun L : TangentSpace I q.2 →L[ℝ] ℝ ↦ L v)
    (((g q.1).toNondegenerateMetric.isInvertible q.2).self_apply_inverse
      (mvfderiv I (φ q.1) q.2))
  change (g q.1).toNondegenerateMetric q.2 _ v = _ at hs
  rw [(g q.1).toNondegenerateMetric_apply] at hs
  exact (inner_metricGrad (g q.1) (φ q.1) q.2 v).trans hs.symm

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuousOn_bilin_metricGrad' {s : Set ℝ} {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (s ×ˢ univ))
    (B : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : ContinuousOn (fun q : ℝ × M ↦ mkBil q.2 (B q.1 q.2)) (s ×ˢ univ))
    {φ₁ φ₂ : ℝ → M → ℝ}
    (hφ₁ : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (φ₁ q.1) q.2)) (s ×ˢ univ))
    (hφ₂ : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (φ₂ q.1) q.2)) (s ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ B q.1 q.2 (mGrad (g q.1) (φ₁ q.1) q.2)
      (mGrad (g q.1) (φ₂ q.1) q.2)) (s ×ˢ univ) := fun q hq ↦
  ((FiberBundle.continuousWithinAt_totalSpace ℝ _).mp ((hB.clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (continuousOn_metricGrad_bundle' hg hφ₁)
    (continuousOn_metricGrad_bundle' hg hφ₂)) q hq)).2

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuousOn_metricGradNorm_family' {s : Set ℝ} {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (s ×ˢ univ))
    {φ : ℝ → M → ℝ}
    (hφ : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (φ q.1) q.2)) (s ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ mNorm (g q.1) (φ q.1) q.2) (s ×ˢ univ) :=
  (Real.continuous_sqrt.comp_continuousOn (continuousOn_bilin_metricGrad' hg
    (fun r y ↦ (g r).inner y) hg.continuousOn hφ hφ)).congr fun _ _ ↦ by
    dsimp only [Function.comp_apply]; rw [metricGradNorm_def, norm_sq_metricGrad]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private lemma metricGrad_eq_zero_of_norm_zero (gm : RMet) {φ : M → ℝ} {y : M}
    (h0 : mNorm gm φ y = 0) : mGrad gm φ y = 0 := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨gm.toRiemannianMetric⟩
  rw [metricGrad_def]
  rw [metricGradNorm_def, metricGradNormSq_def] at h0
  dsimp only at h0 ⊢
  rw [Real.sqrt_sq (norm_nonneg _)] at h0
  exact norm_eq_zero.mp h0

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private lemma abs_metricPLaplacePair_le {p : ℝ} (hp : 1 < p) (gm : RMet) (f φ : M → ℝ) (y : M) :
    |mPair gm p f φ y| ≤ mNorm gm f y ^ (p - 1) * mNorm gm φ y := by
  by_cases h0 : mNorm gm f y = 0
  · rw [metricPLaplacePair_eq_mul_inner, metricGrad_eq_zero_of_norm_zero gm h0, map_zero,
      zero_apply, mul_zero, abs_zero, h0, Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul]
  · have hpos : 0 < mNorm gm f y :=
      lt_of_le_of_ne (metricGradNorm_nonneg _ _ _) (Ne.symm h0)
    let _ := rBundle gm
    have hnf : ‖mGrad gm f y‖ = mNorm gm f y := by
      rw [metricGradNorm_def, metricGradNormSq_def, metricGrad_def]
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    have hnφ : ‖mGrad gm φ y‖ = mNorm gm φ y := by
      rw [metricGradNorm_def, metricGradNormSq_def, metricGrad_def]
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [metricPLaplacePair_eq_mul_inner, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    have hcs : |gm.inner y (mGrad gm f y) (mGrad gm φ y)| ≤ mNorm gm f y * mNorm gm φ y := by
      rw [← hnf, ← hnφ]; exact abs_real_inner_le_norm (mGrad gm f y) (mGrad gm φ y)
    refine (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hpos.le _)).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add_one hpos.ne']; congr 2; ring

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuousOn_metricPLaplacePair_family' {s : Set ℝ} {p : ℝ} (hp : 1 < p)
    {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (s ×ˢ univ))
    {f φ : ℝ → M → ℝ}
    (hf : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (f q.1) q.2)) (s ×ˢ univ))
    (hφ : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (φ q.1) q.2)) (s ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ mPair (g q.1) p (f q.1) (φ q.1) q.2) (s ×ˢ univ) := by
  have hnf := continuousOn_metricGradNorm_family' hg hf
  have hnφ := continuousOn_metricGradNorm_family' hg hφ
  have hinn := continuousOn_bilin_metricGrad' hg (fun r y ↦ (g r).inner y) hg.continuousOn hf hφ
  intro q₀ hq₀
  by_cases h0 : mNorm (g q₀.1) (f q₀.1) q₀.2 = 0
  · have hp0 : mPair (g q₀.1) p (f q₀.1) (φ q₀.1) q₀.2 = 0 := by
      rw [metricPLaplacePair_eq_mul_inner, metricGrad_eq_zero_of_norm_zero _ h0, map_zero,
        zero_apply, mul_zero]
    have ht0 : Tendsto (fun q : ℝ × M ↦ mNorm (g q.1) (f q.1) q.2 ^ (p - 1) *
        mNorm (g q.1) (φ q.1) q.2) (𝓝[s ×ˢ univ] q₀) (𝓝 0) := by
      have ht := (((hnf q₀ hq₀).rpow_const (Or.inr (sub_pos.mpr hp).le)).mul (hnφ q₀ hq₀)).tendsto
      rw [Pi.mul_def] at ht; dsimp only at ht
      rwa [h0, Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul] at ht
    rw [ContinuousWithinAt, hp0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using ht0.neg) ht0
      (fun q ↦ neg_le_of_abs_le (abs_metricPLaplacePair_le hp ..))
      (fun q ↦ le_of_abs_le (abs_metricPLaplacePair_le hp ..))
  · rw [show (fun q : ℝ × M ↦ mPair (g q.1) p (f q.1) (φ q.1) q.2) = fun q : ℝ × M ↦
        mNorm (g q.1) (f q.1) q.2 ^ (p - 2) * (g q.1).inner q.2 (mGrad (g q.1) (f q.1) q.2)
          (mGrad (g q.1) (φ q.1) q.2) from funext fun q ↦ metricPLaplacePair_eq_mul_inner ..]
    exact ((hnf q₀ hq₀).rpow_const (Or.inl h0)).mul (hinn q₀ hq₀)

omit [MeasurableSpace M] [BorelSpace M] in
private lemma continuousOn_rpow_ricci_metricGrad_Ico {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hdim : 1 ≤ finrank ℝ E) {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (Ico 0 T ×ˢ univ))
    {f : ℝ → M → ℝ}
    (hf : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (f q.1) q.2))
      (Ico 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ mNorm (g q.1) (f q.1) q.2 ^ (p - 2) *
      mRic (g q.1) q.2 (mGrad (g q.1) (f q.1) q.2) (mGrad (g q.1) (f q.1) q.2))
      (Ico 0 T ×ˢ univ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnf := continuousOn_metricGradNorm_family' hg hf
  have hRic := continuousOn_metricRicciCLM_Ico hT hg
  have hhh := continuousOn_bilin_metricGrad' hg (fun r ↦ mRic (g r)) hRic hf hf
  intro ⟨t₀, x₀⟩ hq₀
  by_cases h0 : mNorm (g t₀) (f t₀) x₀ = 0
  · let e := trivializationAt E (TangentSpace I) x₀
    let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
    let U : Set M := e.baseSet ∩ eB.baseSet
    have hx₀U : x₀ ∈ U :=
      ⟨mem_baseSet_trivializationAt _ _ x₀, mem_baseSet_trivializationAt _ _ x₀⟩
    have hK_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      exact ⟨‖u‖⁻¹ • u, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
    let G : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun q ↦ (eB ⟨q.2, (g q.1).inner q.2⟩).2
    let B : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun q ↦ (eB ⟨q.2, mRic (g q.1) q.2⟩).2
    have hG_cont : ContinuousWithinAt G (Ico 0 T ×ˢ U) (t₀, x₀) :=
      ((FiberBundle.continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2))).mp
        ((hg.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))) (t₀, x₀) ⟨hq₀.1, hx₀U⟩)).2
    have hB_cont : ContinuousWithinAt B (Ico 0 T ×ˢ U) (t₀, x₀) :=
      ((FiberBundle.continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun q : ℝ × M ↦ mkBil q.2 (mRic (g q.1) q.2))).mp
        ((hRic.mono (prod_mono Subset.rfl (subset_univ _))) (t₀, x₀) ⟨hq₀.1, hx₀U⟩)).2
    have hcoord (T_b : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        {y : M} (hy : y ∈ U) (u : E) :
        (eB ⟨y, T_b y⟩).2 u u = T_b y (e.symmL ℝ y u) (e.symmL ℝ y u) := by
      let e₁ := trivializationAt (E →L[ℝ] ℝ) (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x₀
      have hy₁ : y ∈ e₁.baseSet := by
        have hsrc : mkBil y (T_b y) ∈ eB.source := eB.mem_source.mpr hy.2
        exact (eB.mem_source.mp hsrc).2
      change (e₁.continuousLinearMapAt ℝ y (T_b y (e.symmL ℝ y u))) u = _
      rw [e₁.continuousLinearMapAt_apply ℝ, e₁.linearMapAt_apply]
      simp only [hy₁, ↓reduceIte]
      change (trivializationAt ℝ (Bundle.Trivial M ℝ) x₀).continuousLinearMapAt ℝ y _ = _
      simp [Bundle.Trivial.eq_trivialization, e]
    obtain ⟨u₀, hu₀K, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hK_ne
      ((G (t₀, x₀)).continuous.clm_apply continuous_id).continuousOn
    set m₀ : ℝ := G (t₀, x₀) u₀ u₀
    have hm₀_pos : 0 < m₀ := by
      rw [show m₀ = G (t₀, x₀) u₀ u₀ from rfl, hcoord (g t₀).inner hx₀U u₀]
      refine (g t₀).pos x₀ _ fun h ↦ (show u₀ ≠ 0 from fun h0 ↦ by simp [h0] at hu₀K) ?_
      have h1 : e.symm x₀ u₀ = 0 := by rwa [e.symmL_apply hx₀U.1] at h
      have h2 := congrArg Prod.snd (e.apply_mk_symm hx₀U.1 u₀)
      rw [h1] at h2; exact h2.symm.trans (map_zero (e.linearEquivAt ℝ x₀ hx₀U.1))
    let C : ℝ := (‖B (t₀, x₀)‖ + 1) / (m₀ / 2)
    have hC_nn : 0 ≤ C := by positivity
    have hnh_G :=
      hG_cont.eventually (Metric.ball_mem_nhds (G (t₀, x₀)) (by positivity : 0 < m₀ / 2))
    have hnh_B := hB_cont.eventually (Metric.ball_mem_nhds (B (t₀, x₀)) one_pos)
    have hU_open : IsOpen U := e.open_baseSet.inter eB.open_baseSet
    have hnh_sub : 𝓝[Ico 0 T ×ˢ univ] (t₀, x₀) ≤ 𝓝[Ico 0 T ×ˢ U] (t₀, x₀) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq,
        nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hx₀U)]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    have hdom : ∀ᶠ q in 𝓝[Ico 0 T ×ˢ univ] (t₀, x₀),
        |mNorm (g q.1) (f q.1) q.2 ^ (p - 2) *
          mRic (g q.1) q.2 (mGrad (g q.1) (f q.1) q.2) (mGrad (g q.1) (f q.1) q.2)| ≤
        C * mNorm (g q.1) (f q.1) q.2 ^ p := by
      filter_upwards [hnh_sub (hnh_G.and hnh_B), hnh_sub (eventually_mem_nhdsWithin)] with q hGB hqU
      have hGdist : ‖G q - G (t₀, x₀)‖ < m₀ / 2 :=
        (dist_eq_norm (G q) (G (t₀, x₀))).symm ▸ hGB.1
      have hBdist : ‖B q - B (t₀, x₀)‖ < 1 :=
        (dist_eq_norm (B q) (B (t₀, x₀))).symm ▸ hGB.2
      by_cases hnq : mNorm (g q.1) (f q.1) q.2 = 0
      · rw [metricGrad_eq_zero_of_norm_zero _ hnq, map_zero]
        change |mNorm (g q.1) (f q.1) q.2 ^ (p - 2) * (0 : TangentSpace I q.2 →L[ℝ] ℝ) 0| ≤ _
        rw [zero_apply, mul_zero, abs_zero]
        exact mul_nonneg hC_nn (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) _)
      · have hnqp : 0 < mNorm (g q.1) (f q.1) q.2 :=
          lt_of_le_of_ne (metricGradNorm_nonneg _ _ _) (Ne.symm hnq)
        let v := mGrad (g q.1) (f q.1) q.2
        let w : E := e.continuousLinearMapAt ℝ q.2 v
        have hw_eq : e.symmL ℝ q.2 w = v := by
          rw [e.symmL_apply hqU.2.1]; dsimp only [w]
          rw [e.continuousLinearMapAt_apply ℝ, e.linearMapAt_apply]
          simp only [hqU.2.1, ↓reduceIte]; exact e.symm_apply_apply_mk hqU.2.1 v
        have hric_le : |mRic (g q.1) q.2 v v| ≤ C * mNorm (g q.1) (f q.1) q.2 ^ 2 := by
          rw [metricGradNorm_sq (g q.1) (f q.1) q.2, ← norm_sq_metricGrad]
          change |mRic (g q.1) q.2 v v| ≤ C * (g q.1).inner q.2 v v
          rcases eq_or_ne w 0 with hw0 | hw0
          · have hv0 : v = 0 := by rw [← hw_eq, hw0, map_zero]
            rw [hv0, map_zero]; simp
          · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            let u : E := ‖w‖⁻¹ • w
            have huK : u ∈ Metric.sphere (0 : E) 1 := by
              simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
            have hu_norm : ‖u‖ = 1 := by simpa using huK
            have hvu : v = ‖w‖ • e.symmL ℝ q.2 u := by
              rw [← hw_eq]; simp [u, map_smul, smul_smul, mul_inv_cancel₀ hwn.ne']
            have hG_ge : m₀ / 2 ≤ G q u u := by
              have h1 : |G q u u - G (t₀, x₀) u u| ≤ ‖G q - G (t₀, x₀)‖ := by
                simpa only [Real.norm_eq_abs, sub_apply, hu_norm, mul_one] using
                  (G q - G (t₀, x₀)).le_opNorm₂ u u
              have h2 : m₀ ≤ G (t₀, x₀) u u := hu₀_min huK
              linarith [(abs_le.mp h1).1]
            have hB_le : |B q u u| ≤ ‖B (t₀, x₀)‖ + 1 := by
              have h1 : |B q u u| ≤ ‖B q‖ := by
                simpa only [Real.norm_eq_abs, hu_norm, mul_one] using (B q).le_opNorm₂ u u
              have h2 : ‖B q‖ ≤ ‖B (t₀, x₀)‖ + ‖B q - B (t₀, x₀)‖ := by
                linarith [norm_sub_norm_le (B q) (B (t₀, x₀))]
              linarith
            have hRic_u : mRic (g q.1) q.2 v v = ‖w‖ ^ 2 * B q u u := by
              conv_lhs => rw [hvu]
              simp only [map_smul, smul_apply, smul_eq_mul]
              dsimp only [B]; rw [← hcoord (mRic (g q.1)) hqU.2 u]; ring
            have hg_u : (g q.1).inner q.2 v v = ‖w‖ ^ 2 * G q u u := by
              conv_lhs => rw [hvu]
              simp only [map_smul, smul_apply, smul_eq_mul]
              dsimp only [G]; rw [← hcoord (g q.1).inner hqU.2 u]; ring
            rw [hRic_u, hg_u, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hdiv : ‖w‖ ^ 2 * |B q u u| ≤ ‖w‖ ^ 2 * (C * G q u u) := by
              refine mul_le_mul_of_nonneg_left (hB_le.trans ?_) (sq_nonneg _)
              dsimp only [C]
              rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hm₀_pos)]
              exact mul_le_mul_of_nonneg_left hG_ge (by positivity)
            linarith
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnqp _)]
        refine (mul_le_mul_of_nonneg_left hric_le (Real.rpow_nonneg hnqp.le _)).trans_eq ?_
        rw [mul_left_comm, ← Real.rpow_natCast _ 2, ← Real.rpow_add hnqp]; congr 2; ring
    have ht0 : Tendsto (fun q : ℝ × M ↦ C * mNorm (g q.1) (f q.1) q.2 ^ p)
        (𝓝[Ico 0 T ×ˢ univ] (t₀, x₀)) (𝓝 0) := by
      have hlim := ((continuousWithinAt_const (b := C) (s := Ico 0 T ×ˢ univ)
        (x := (t₀, x₀))).mul ((hnf (t₀, x₀) hq₀).rpow_const (Or.inr hp0.le))).tendsto
      rw [Pi.mul_def] at hlim; dsimp only at hlim
      rwa [h0, Real.zero_rpow hp0.ne', mul_zero] at hlim
    rw [ContinuousWithinAt, metricGrad_eq_zero_of_norm_zero _ h0, map_zero]
    change Tendsto _ _ (𝓝 (mNorm (g t₀) (f t₀) x₀ ^ (p - 2) *
      (0 : TangentSpace I x₀ →L[ℝ] ℝ) 0))
    simp only [zero_apply, mul_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using ht0.neg) ht0
      (hdom.mono fun q hq ↦ neg_le_of_abs_le hq) (hdom.mono fun q hq ↦ le_of_abs_le hq)
  · exact ((hnf (t₀, x₀) hq₀).rpow_const (Or.inl h0)).mul (hhh (t₀, x₀) hq₀)

end BoundaryContinuityHelpers

/-- **Proposition 3.1** on `[0, T)`:
for any normalized `C¹` test family `(f, f_t)` on `[0, T)` such that `f(t₂)` is an eigenfunction
for `\lambda_{1,p}(g(t₂))`, `\lambda_{1,p}(t₁) + \int_{t₁}^{t₂} \mathcal{G} \le`
`\lambda_{1,p}(t₂)`. -/
theorem firstPLaplaceEigenvalue_sub_ge_integral_ricciFlow
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    {f f_t : ℝ → M → ℝ} (hf : IsNormalizedPLaplaceTestFamily g p (Ico 0 T) f f_t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico 0 T) (ht₂ : t₂ ∈ Ico 0 T) (ht₁₂ : t₁ ≤ t₂)
    (heig : IsFirstPLaplaceEigenfunction (g t₂) p (f t₂)) :
    firstPLaplaceEigenvalue (g t₁) p +
        ∫ ξ in t₁..t₂, unnormalizedRicciPLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ) ≤
      firstPLaplaceEigenvalue (g t₂) p := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hdim_pos
  · have hz_en (t : ℝ) : pLaplaceDirichletEnergy (g t) p (f t) = 0 := by
      rw [pLaplaceDirichletEnergy_def]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [metricGradNorm_eq_zero_of_finrank_zero h0, Real.zero_rpow (zero_lt_one.trans hp).ne']
        rfl)
    have hz_int (ξ : ℝ) : unnormalizedRicciPLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ) = 0 := by
      rw [unnormalizedRicciPLaplaceIntegrand_def]
      have h1 : (∫ x, mNorm (g ξ) (f ξ) x ^ (p - 2) *
          mRic (g ξ) x (mGrad (g ξ) (f ξ) x) (mGrad (g ξ) (f ξ) x) ∂dV (g ξ)) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [metricGrad_eq_zero_of_finrank_zero h0, map_zero]
          change _ * (0 : TangentSpace I x →L[ℝ] ℝ) 0 = 0; simp)
      have h2 : (∫ x, mPair (g ξ) p (f ξ) (f_t ξ) x ∂dV (g ξ)) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
          rw [metricPLaplacePair_eq_mul_inner, metricGrad_eq_zero_of_finrank_zero h0, map_zero]
          change _ * (0 : TangentSpace I x →L[ℝ] ℝ) 0 = 0; simp)
      have h3 : (∫ x, mNorm (g ξ) (f ξ) x ^ p * mScal (g ξ) x ∂dV (g ξ)) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [metricGradNorm_eq_zero_of_finrank_zero h0,
            Real.zero_rpow (zero_lt_one.trans hp).ne', zero_mul]; rfl)
      rw [h1, h2, h3]; ring
    have hle1 : firstPLaplaceEigenvalue (g t₁) p ≤ 0 := by
      have hge := generalSmoothEigenvalueFun_ge_firstPLaplaceEigenvalue g hp (hf.spatial_c1 t₁ ht₁)
        (hf.norm_lp_eq_one t₁ ht₁) (hf.signedPower_mean_zero t₁ ht₁)
      rwa [generalSmoothEigenvalueFun_def, hz_en t₁] at hge
    have heq2 : firstPLaplaceEigenvalue (g t₂) p = 0 := by
      rw [← heig.pLaplaceDirichletEnergy_eq, hz_en t₂]
    simp [hz_int, hle1, heq2]
  have hdim : 1 ≤ finrank ℝ E := hdim_pos
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
  · simp
  rcases lt_or_eq_of_le ht₁.1 with ht₁_pos | rfl
  · exact firstPLaplaceEigenvalue_sub_ge_integral_ricciFlow_Ioo hp (hg.mono Ioo_subset_Ico_self)
      (hf.mono Ioo_subset_Ico_self) ⟨ht₁_pos, ht₁.2⟩ ⟨ht₁_pos.trans ht₁₂_lt, ht₂.2⟩
      ht₁₂_lt.le heig
  · have hT : 0 < T := ht₁.2
    let φ : ℝ → ℝ := fun ξ ↦ unnormalizedRicciPLaplaceIntegrand (g ξ) p (f ξ) (f_t ξ)
    have hφ_cont : ContinuousOn φ (Ico 0 T) := by
      rw [show φ = fun ξ ↦
          p * (∫ x, mNorm (g ξ) (f ξ) x ^ (p - 2) *
                mRic (g ξ) x (mGrad (g ξ) (f ξ) x) (mGrad (g ξ) (f ξ) x) ∂dV (g ξ)) +
            p * (∫ x, mPair (g ξ) p (f ξ) (f_t ξ) x ∂dV (g ξ)) -
            ∫ x, mNorm (g ξ) (f ξ) x ^ p * mScal (g ξ) x ∂dV (g ξ) from
        funext fun ξ ↦ unnormalizedRicciPLaplaceIntegrand_def (g ξ) p (f ξ) (f_t ξ)]
      have hc1 := continuousOn_rpow_ricci_metricGrad_Ico hT hp hdim hg.smooth
        hf.continuousOn_mvfderiv
      have hc2 := continuousOn_metricPLaplacePair_family' hp hg.smooth
        hf.continuousOn_mvfderiv hf.continuousOn_mvfderiv_deriv
      have hc3 := ((continuousOn_metricGradNorm_family' hg.smooth
        hf.continuousOn_mvfderiv).rpow_const fun _ _ ↦
          Or.inr (zero_lt_one.trans hp).le).mul
        (continuousOn_metricScalarCurvature_Ico hT hg.smooth)
      exact ((continuousOn_const.mul (continuousOn_integral_metricFamily hg.smooth hc1)).add
        (continuousOn_const.mul (continuousOn_integral_metricFamily hg.smooth hc2))).sub
        (continuousOn_integral_metricFamily hg.smooth hc3)
    have hφ_icc : ContinuousOn φ (Icc 0 t₂) :=
      hφ_cont.mono (Icc_subset_Ico_right ht₂.2)
    have hφ_int : IntervalIntegrable φ volume 0 t₂ :=
      ContinuousOn.intervalIntegrable_of_Icc ht₁₂_lt.le hφ_icc
    obtain ⟨C, hC⟩ := (isCompact_Icc.exists_bound_of_continuousOn hφ_icc)
    have hlim_lam : Tendsto (fun s ↦ firstPLaplaceEigenvalue (g s) p) (𝓝[Ioo 0 t₂] 0)
        (𝓝 (firstPLaplaceEigenvalue (g 0) p)) :=
      ((continuousOn_firstPLaplaceEigenvalue hp hdim hg.smooth.continuousOn) 0 ht₁).mono_left
        (nhdsWithin_mono 0 fun _ hs ↦ ⟨hs.1.le, hs.2.trans ht₂.2⟩)
    have hlim_int : Tendsto (fun s ↦ ∫ ξ in s..t₂, φ ξ) (𝓝[Ioo 0 t₂] 0)
        (𝓝 (∫ ξ in 0..t₂, φ ξ)) := by
      have hbound : Tendsto (fun s : ℝ ↦ C * s) (𝓝[Ioo 0 t₂] 0) (𝓝 0) := by
        have ht : Tendsto (fun s : ℝ ↦ C * s) (𝓝 0) (𝓝 (C * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hst : s ≤ t₂ := hs.2.le
      have h1 : IntervalIntegrable φ volume 0 s :=
        hφ_int.mono_set (by
          rw [Set.uIcc_of_le ht₁₂_lt.le, Set.uIcc_of_le hs0]
          exact Icc_subset_Icc_right hst)
      have h2 : IntervalIntegrable φ volume s t₂ :=
        hφ_int.mono_set (by
          rw [Set.uIcc_of_le ht₁₂_lt.le, Set.uIcc_of_le hst]
          exact Icc_subset_Icc_left hs0)
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      rw [norm_sub_rev, ← hadj, add_sub_cancel_right]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := φ) (a := (0 : ℝ)) (b := s) (C := C) fun ξ hξ ↦ by
          rw [Set.uIoc_of_le hs0] at hξ
          exact hC ξ ⟨hξ.1.le, hξ.2.trans hst⟩
      rwa [sub_zero, abs_of_nonneg hs0] at hnorm
    have hle_ev : ∀ᶠ s in 𝓝[Ioo 0 t₂] 0,
        firstPLaplaceEigenvalue (g s) p + ∫ ξ in s..t₂, φ ξ ≤
          firstPLaplaceEigenvalue (g t₂) p := by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact firstPLaplaceEigenvalue_sub_ge_integral_ricciFlow_Ioo hp
        (hg.mono Ioo_subset_Ico_self) (hf.mono Ioo_subset_Ico_self)
        ⟨hs.1, hs.2.trans ht₂.2⟩ ⟨ht₁₂_lt, ht₂.2⟩ hs.2.le heig
    have _ : (𝓝[Ioo 0 t₂] 0).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht₁₂_lt]
      infer_instance
    exact le_of_tendsto (hlim_lam.add hlim_int) hle_ev

end Proposition31

/-! ### 2. Theorem 1.1, Sharp `(\ref{remain})` Repair, and Remark 1.2(3) -/

section Theorem101aAndRemark

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Sharp repair of `(\ref{remain})` (`main.tex:826`): if `R(0) ≥ p ε ≥ 0` and `R(0) ≢ p ε`
on a closed connected manifold (`n ≥ 1`), then `R(t, x) > p ε` on the open interval `(0, T)`. -/
theorem ricciFlow_scalarCurvature_gt_of_ge_and_ne_Ioo
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T p ε : ℝ} (hp : 0 ≤ p) (hε : 0 ≤ ε) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hR0 : ∀ x : M, p * ε ≤ metricScalarCurvature (g 0) x)
    (hRne : ∃ x₀ : M, p * ε < metricScalarCurvature (g 0) x₀) :
    ∀ t ∈ Ioo 0 T, ∀ x : M, p * ε < metricScalarCurvature (g t) x :=
  fun t ht x ↦ ricciFlow_scalarCurvature_gt_of_ge_and_ne hn ht.1 ht.2 hg (mul_nonneg hp hε)
    hR0 hRne t ⟨ht.1, le_rfl⟩ x

/-- **Theorem 1.1** — strict monotonicity and a.e. differentiability of
`t ↦ \lambda_{1,p}(g(t))` along unnormalized Ricci flow on `[0, T)`. -/
theorem firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_and_ae_differentiable
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T ε : ℝ} (hp : 1 < p) (hε : 0 ≤ ε) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x),
      -ε * (g t).inner x v v ≤
        metricRicciCLM (g t) x v v - (metricScalarCurvature (g t) x / p) * (g t).inner x v v)
    (hR0 : ∀ x : M, p * ε ≤ metricScalarCurvature (g 0) x)
    (hRne : ∃ x₀ : M, p * ε < metricScalarCurvature (g 0) x₀) :
    StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ico 0 T),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  by_cases hT : T ≤ 0
  · have hemp : Ico 0 T = ∅ := Ico_eq_empty (not_lt.mpr hT)
    exact ⟨fun _ hx ↦ absurd hx (by rw [hemp]; simp), by rw [hemp, Measure.restrict_empty]; simp⟩
  have hTp : 0 < T := lt_of_not_ge hT
  have hdim : 1 ≤ finrank ℝ E := by
    obtain ⟨x₀, hx₀⟩ := hRne
    refine finrank_pos_of_scalarCurvature_ne_zero (g 0) (x := x₀) ?_
    have hnn : 0 ≤ p * ε := mul_nonneg (zero_lt_one.trans hp).le hε
    linarith
  have hR_Ioo := ricciFlow_scalarCurvature_gt_of_ge_and_ne_Ioo hdim
    (zero_lt_one.trans hp).le hε hg hR0 hRne
  have hstrict_Ico_a : ∀ a ∈ Ioo 0 T,
      StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico a T) := fun a ha ↦ by
    have hshift := strictMonoOn_and_ae_differentiable_generalFlow hp hε
      (ricciFlow_shift_isSmoothMetricFlowOn ha.1 hg)
      (fun τ hτ x v ↦ by
        rw [Manifold.metricBilinTrace_ricciCLM]
        exact hpinch (a + τ) ⟨by linarith [ha.1, hτ.1], by linarith [hτ.2]⟩ x v)
      (fun τ hτ x ↦ by
        rw [Manifold.metricBilinTrace_ricciCLM]
        exact hR_Ioo (a + τ) ⟨by linarith [ha.1, hτ.1], by linarith [hτ.2]⟩ x)
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have ht1' : t₁ - a ∈ Ico 0 (T - a) := ⟨sub_nonneg.mpr ht₁.1, sub_lt_sub_right ht₁.2 a⟩
    have ht2' : t₂ - a ∈ Ico 0 (T - a) := ⟨sub_nonneg.mpr ht₂.1, sub_lt_sub_right ht₂.2 a⟩
    simpa only [add_sub_cancel] using hshift.1 ht1' ht2' (sub_lt_sub_right ht₁₂ a)
  have hstrict : StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    rcases lt_or_eq_of_le ht₁.1 with ht₁_pos | rfl
    · exact hstrict_Ico_a t₁ ⟨ht₁_pos, ht₁.2⟩ ⟨le_rfl, ht₁.2⟩ ⟨ht₁₂.le, ht₂.2⟩ ht₁₂
    · let m := t₂ / 2
      have hm_Ioo : m ∈ Ioo 0 T := ⟨half_pos ht₁₂, by dsimp [m]; linarith [ht₂.2]⟩
      have hcont : ContinuousOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) :=
        continuousOn_firstPLaplaceEigenvalue hp hdim hg.smooth.continuousOn
      have hlim : Tendsto (fun s ↦ firstPLaplaceEigenvalue (g s) p) (𝓝[Ioo 0 m] 0)
          (𝓝 (firstPLaplaceEigenvalue (g 0) p)) :=
        (hcont 0 ht₁).mono_left (nhdsWithin_mono 0 fun _ hs ↦ ⟨hs.1.le, hs.2.trans hm_Ioo.2⟩)
      have hle_ev : ∀ᶠ s in 𝓝[Ioo 0 m] 0,
          firstPLaplaceEigenvalue (g s) p ≤ firstPLaplaceEigenvalue (g m) p := by
        filter_upwards [eventually_mem_nhdsWithin] with s hs
        exact (hstrict_Ico_a s ⟨hs.1, hs.2.trans hm_Ioo.2⟩ ⟨le_rfl, hs.2.trans hm_Ioo.2⟩
          ⟨hs.2.le, hm_Ioo.2⟩ hs.2).le
      have _ : (𝓝[Ioo 0 m] 0).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hm_Ioo.1]
        infer_instance
      have h0m : firstPLaplaceEigenvalue (g 0) p ≤ firstPLaplaceEigenvalue (g m) p :=
        le_of_tendsto hlim hle_ev
      have hmt2 : firstPLaplaceEigenvalue (g m) p < firstPLaplaceEigenvalue (g t₂) p :=
        hstrict_Ico_a m hm_Ioo ⟨le_rfl, hm_Ioo.2⟩ ⟨by dsimp [m]; linarith, ht₂.2⟩
          (by dsimp [m]; linarith)
      exact h0m.trans_lt hmt2
  exact ⟨hstrict, ae_differentiableAt_of_monotoneOn_Ico hstrict.monotoneOn⟩

/-- **Remark 1.2(3)** (`main.tex:272–275`): strict monotonicity and a.e. differentiability on
`[0, T)` from strict pinching `Ric - (R / p) g > -ε g` and `R(0) ≥ p ε`. -/
theorem firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_of_strict_pinch
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T ε : ℝ} (hp : 1 < p) (hε : 0 ≤ ε) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      -ε * (g t).inner x v v <
        metricRicciCLM (g t) x v v - (metricScalarCurvature (g t) x / p) * (g t).inner x v v)
    (hR0 : ∀ x : M, p * ε ≤ metricScalarCurvature (g 0) x) :
    StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ico 0 T),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  by_cases hT : T ≤ 0
  · have hemp : Ico 0 T = ∅ := Ico_eq_empty (not_lt.mpr hT)
    exact ⟨fun _ hx ↦ absurd hx (by rw [hemp]; simp), by rw [hemp, Measure.restrict_empty]; simp⟩
  have hTp : 0 < T := lt_of_not_ge hT
  have hpinch_le : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x),
      -ε * (g t).inner x v v ≤
        metricRicciCLM (g t) x v v - (metricScalarCurvature (g t) x / p) * (g t).inner x v v := by
    intro t ht x v
    by_cases hv : v = 0
    · subst hv; simp
    · exact (hpinch t ht x v hv).le
  by_cases hRne : ∃ x₀ : M, p * ε < metricScalarCurvature (g 0) x₀
  · exact firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_and_ae_differentiable hp hε hg
      hpinch_le hR0 hRne
  have hReq : ∀ x : M, mScal (g 0) x = p * ε := fun x ↦
    le_antisymm (not_lt.mp fun hlt ↦ hRne ⟨x, hlt⟩) (hR0 x)
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · exfalso
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace I x₀)
    have hsum_pos : 0 < ∑ i : Fin (finrank ℝ (TangentSpace I x₀)),
        mRic (g 0) x₀ (b i) (b i) := by
      have : Nonempty (Fin (finrank ℝ (TangentSpace I x₀))) :=
        Fin.pos_iff_nonempty.mp (by rw [finrank_tangentSpace]; omega)
      refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
      have hbi := hpinch 0 ⟨le_rfl, hTp⟩ x₀ (b i) (b.orthonormal.ne_zero i)
      have hb_in : (g 0).inner x₀ (b i) (b i) = 1 := by
        change inner ℝ (b i) (b i) = 1
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      rw [hReq x₀, mul_zero, zero_div, zero_mul, sub_zero] at hbi
      simpa using hbi
    have hsum_eq : ∑ i, mRic (g 0) x₀ (b i) (b i) = mScal (g 0) x₀ := by
      rw [metricScalarCurvature_eq_scalarCurvature (g 0) (fun _ _ _ ↦ rfl) x₀,
        (leviCivitaConnection I M).scalarCurvature_eq_sum x₀ b]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [metricRicciCLM_eq_ricciTensorCLM (g 0) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
    linarith [hReq x₀]
  · have hpe_pos : 0 < p * ε := mul_pos (zero_lt_one.trans hp) hε_pos
    have hR_Ioo : ∀ t ∈ Ioo 0 T, ∀ x : M, p * ε < mScal (g t) x := fun t ht x ↦ by
      let n : ℝ := (finrank ℝ E : ℝ)
      have hn_pos : 0 < n := Nat.cast_pos.mpr hn
      let b' := min (t / 2) (n / (4 * (p * ε)))
      have hb'0 : 0 ≤ b' := le_min (by linarith [ht.1]) (by positivity)
      have hb'_pos : 0 < b' := lt_min (half_pos ht.1) (by positivity)
      have hb'_lt : b' < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
      have hden : 0 < 1 - (2 / n) * (p * ε) * (b' - 0) := by
        have h1 : b' ≤ n / (4 * (p * ε)) := min_le_right _ _
        have h2 : (2 / n) * (p * ε) * (n / (4 * (p * ε))) = 1 / 2 := by
          field_simp [hn_pos.ne', hpe_pos.ne']; ring
        have h3 : (2 / n) * (p * ε) * (b' - 0) ≤ (2 / n) * (p * ε) * (n / (4 * (p * ε))) := by
          gcongr; linarith
        linarith
      have hric := hg.scalarCurvature_ge_riccati_on_Ico hn hb'0 (hb'_lt.trans ht.2) hR0 hden
      have hden_b' : 1 - (2 / n) * (p * ε) * (b' - 0) < 1 := by
        have : 0 < (2 / n) * (p * ε) * (b' - 0) := by
          rw [sub_zero]; positivity
        linarith
      have hlt_b' : ∀ y : M, p * ε < mScal (g b') y := fun y ↦ by
        have h1 := hric b' ⟨hb'0, le_rfl⟩ y
        have h2 : p * ε < (p * ε) / (1 - (2 / n) * (p * ε) * (b' - 0)) :=
          (lt_div_iff₀ hden).mpr (by nlinarith)
        exact h2.trans_le h1
      have hcont_b : Continuous (fun y : M ↦ mScal (g b') y) :=
        contMDiff_metricScalarCurvature_slice (g b') |>.continuous
      obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont_b.continuousOn
      have hm_gt : p * ε < mScal (g b') ym := hlt_b' ym
      exact hm_gt.trans_le ((hg.mono Ioo_subset_Ico_self).scalarCurvature_ge_of_lower_bound
        isOpen_Ioo hb'_lt.le (fun _ hs ↦ ⟨hb'_pos.trans_le hs.1, hs.2.trans_lt ht.2⟩)
        (fun y ↦ hym (mem_univ y)) t ⟨hb'_lt.le, le_rfl⟩ x)
    have hstrict_Ico_a : ∀ a ∈ Ioo 0 T,
        StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico a T) := fun a ha ↦ by
      have hshift := strictMonoOn_and_ae_differentiable_generalFlow hp hε
        (ricciFlow_shift_isSmoothMetricFlowOn ha.1 hg)
        (fun τ hτ x v ↦ by
          rw [Manifold.metricBilinTrace_ricciCLM]
          exact hpinch_le (a + τ) ⟨by linarith [ha.1, hτ.1], by linarith [hτ.2]⟩ x v)
        (fun τ hτ x ↦ by
          rw [Manifold.metricBilinTrace_ricciCLM]
          exact hR_Ioo (a + τ) ⟨by linarith [ha.1, hτ.1], by linarith [hτ.2]⟩ x)
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      simpa only [add_sub_cancel] using hshift.1
        ⟨sub_nonneg.mpr ht₁.1, sub_lt_sub_right ht₁.2 a⟩
        ⟨sub_nonneg.mpr ht₂.1, sub_lt_sub_right ht₂.2 a⟩ (sub_lt_sub_right ht₁₂ a)
    have hstrict : StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      rcases lt_or_eq_of_le ht₁.1 with ht₁_pos | rfl
      · exact hstrict_Ico_a t₁ ⟨ht₁_pos, ht₁.2⟩ ⟨le_rfl, ht₁.2⟩ ⟨ht₁₂.le, ht₂.2⟩ ht₁₂
      · let m := t₂ / 2
        have hm_Ioo : m ∈ Ioo 0 T := ⟨half_pos ht₁₂, by dsimp [m]; linarith [ht₂.2]⟩
        have hlim : Tendsto (fun s ↦ firstPLaplaceEigenvalue (g s) p) (𝓝[Ioo 0 m] 0)
            (𝓝 (firstPLaplaceEigenvalue (g 0) p)) :=
          ((continuousOn_firstPLaplaceEigenvalue hp hn hg.smooth.continuousOn) 0 ht₁).mono_left
            (nhdsWithin_mono 0 fun _ hs ↦ ⟨hs.1.le, hs.2.trans hm_Ioo.2⟩)
        have hle_ev : ∀ᶠ s in 𝓝[Ioo 0 m] 0,
            firstPLaplaceEigenvalue (g s) p ≤ firstPLaplaceEigenvalue (g m) p := by
          filter_upwards [eventually_mem_nhdsWithin] with s hs
          exact (hstrict_Ico_a s ⟨hs.1, hs.2.trans hm_Ioo.2⟩ ⟨le_rfl, hs.2.trans hm_Ioo.2⟩
            ⟨hs.2.le, hm_Ioo.2⟩ hs.2).le
        have _ : (𝓝[Ioo 0 m] 0).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsGT hm_Ioo.1]
          infer_instance
        exact (le_of_tendsto hlim hle_ev).trans_lt (hstrict_Ico_a m hm_Ioo ⟨le_rfl, hm_Ioo.2⟩
          ⟨by dsimp [m]; linarith, ht₂.2⟩ (by dsimp [m]; linarith))
    exact ⟨hstrict, ae_differentiableAt_of_monotoneOn_Ico hstrict.monotoneOn⟩

end Theorem101aAndRemark

/-! ### 3. Theorem 4.2: Increasing Quantity Under Lower Ricci Pinching -/

section Theorem42

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
private lemma dim_pos_of_inf_scalarCurvature_pos
    (g0 : RMet) (hρ₀ : 0 < ⨅ x : M, mScal g0 x) : 1 ≤ finrank ℝ E := by
  by_contra h0
  have hzero : ∀ x : M, mScal g0 x = 0 := fun x ↦
    metricScalarCurvature_eq_zero_of_finrank_zero (by omega) g0 x
  simp [hzero] at hρ₀

omit [MeasurableSpace M] [BorelSpace M] in
private lemma ricci_strict_pinch_implies_n_lt_p
    (hn : 1 ≤ finrank ℝ E) {g0 : RMet} {p : ℝ} (hp : 0 < p)
    (hpinch0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < mRic g0 x v v - (mScal g0 x / p) * g0.inner x v v)
    (hR0 : ∃ x₀ : M, 0 < mScal g0 x₀) : (finrank ℝ E : ℝ) < p := by
  obtain ⟨x₀, hx₀⟩ := hR0
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g0.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x₀)
  have hsum_pos : 0 < ∑ i : Fin (finrank ℝ (TangentSpace I x₀)),
      (mRic g0 x₀ (b i) (b i) - (mScal g0 x₀ / p) * g0.inner x₀ (b i) (b i)) := by
    have : Nonempty (Fin (finrank ℝ (TangentSpace I x₀))) :=
      Fin.pos_iff_nonempty.mp (by rw [finrank_tangentSpace]; omega)
    exact Finset.sum_pos (fun i _ ↦ hpinch0 x₀ (b i) (b.orthonormal.ne_zero i))
      Finset.univ_nonempty
  have hsum_eq : ∑ i : Fin (finrank ℝ (TangentSpace I x₀)),
      (mRic g0 x₀ (b i) (b i) - (mScal g0 x₀ / p) * g0.inner x₀ (b i) (b i)) =
      mScal g0 x₀ * (1 - (finrank ℝ E : ℝ) / p) := by
    simp only [Finset.sum_sub_distrib]
    have h1 : ∑ i, mRic g0 x₀ (b i) (b i) = mScal g0 x₀ := by
      rw [metricScalarCurvature_eq_scalarCurvature g0 (fun _ _ _ ↦ rfl) x₀,
        (leviCivitaConnection I M).scalarCurvature_eq_sum x₀ b]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [metricRicciCLM_eq_ricciTensorCLM g0 (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
    have h2 : ∑ i : Fin (finrank ℝ (TangentSpace I x₀)), g0.inner x₀ (b i) (b i) =
        (finrank ℝ E : ℝ) := by
      have hb (i) : g0.inner x₀ (b i) (b i) = 1 := by
        change inner ℝ (b i) (b i) = 1
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      simp [hb, finrank_tangentSpace]
    rw [h1, ← Finset.mul_sum, h2]; ring
  rw [hsum_eq] at hsum_pos
  have h1 : 0 < 1 - (finrank ℝ E : ℝ) / p := (mul_pos_iff_of_pos_left hx₀).mp hsum_pos
  exact (div_lt_one hp).mp (by linarith)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Riccati blow-up lower bound `R(t, x) ≥ (ρ₀⁻¹ - 2 a t)⁻¹` under `Ric > (R / p) g` on
`[0, T')`. -/
theorem ricciFlow_scalarCurvature_ge_riccati_of_pinch
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hTp : 0 < T) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hρ₀ : 0 < ⨅ x : M, metricScalarCurvature (g 0) x)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < metricRicciCLM (g t) x v v -
        (metricScalarCurvature (g t) x / p) * (g t).inner x v v) :
    let ρ₀ : ℝ := ⨅ x : M, metricScalarCurvature (g 0) x
    let n : ℝ := (finrank ℝ E : ℝ)
    let a : ℝ := max (1 / n) (n / p ^ 2)
    let T' : ℝ := min (1 / (2 * a * ρ₀)) T
    1 ≤ finrank ℝ E ∧ a = 1 / n ∧ 0 < a ∧
      ∀ t ∈ Ico 0 T', ∀ x : M, (ρ₀⁻¹ - 2 * a * t)⁻¹ ≤ metricScalarCurvature (g t) x := by
  intro ρ₀ n a T'
  have hdim : 1 ≤ finrank ℝ E := dim_pos_of_inf_scalarCurvature_pos (g 0) hρ₀
  have hn_pos : 0 < n := Nat.cast_pos.mpr hdim
  have hcont0 : Continuous (fun x : M ↦ mScal (g 0) x) :=
    continuousOn_univ.mp ((continuousOn_metricScalarCurvature_Ico hTp hg.smooth).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨⟨le_rfl, hTp⟩, mem_univ x⟩)
  have hbdd : BddBelow (Set.range fun x : M ↦ mScal (g 0) x) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image hcont0).bddBelow
  have hR0_le : ∀ x : M, ρ₀ ≤ mScal (g 0) x := fun x ↦ ciInf_le hbdd x
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hnp : n < p := ricci_strict_pinch_implies_n_lt_p hdim (zero_lt_one.trans hp)
    (hpinch 0 ⟨le_rfl, hTp⟩) ⟨x₀, hρ₀.trans_le (hR0_le x₀)⟩
  have hle_max : n / p ^ 2 ≤ 1 / n := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans hp)) hn_pos, one_mul, ← sq]
    exact (sq_lt_sq' (by linarith) hnp).le
  have ha_eq : a = 1 / n := max_eq_left hle_max
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  refine ⟨hdim, ha_eq, ha_pos, fun t ht x ↦ ?_⟩
  have ht_ric : t < 1 / (2 * a * ρ₀) := ht.2.trans_le (min_le_left _ _)
  have ht_T : t < T := ht.2.trans_le (min_le_right _ _)
  have hden : 0 < 1 - (2 / n) * ρ₀ * (t - 0) := by
    have hmul : 2 * a * ρ₀ * t < 1 := (lt_div_iff₀' (by positivity)).mp ht_ric
    have heq : (2 / n) * ρ₀ * (t - 0) = 2 * a * ρ₀ * t := by
      rw [ha_eq, sub_zero]; ring
    linarith
  have hric := hg.scalarCurvature_ge_riccati_on_Ico hdim ht.1 ht_T hR0_le hden t
    ⟨ht.1, le_rfl⟩ x
  have hden' : 0 < ρ₀⁻¹ - 2 * a * t := riccatiPowerWeight_base_pos hρ₀ ha_pos ht_ric
  have hmul : (ρ₀ / (1 - (2 / n) * ρ₀ * (t - 0))) * (ρ₀⁻¹ - 2 * a * t) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hden.ne', ha_eq, sub_zero, mul_sub,
      mul_inv_cancel₀ hρ₀.ne']
    ring
  have hden_eq : ρ₀ / (1 - (2 / n) * ρ₀ * (t - 0)) = (ρ₀⁻¹ - 2 * a * t)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rwa [hden_eq] at hric

private lemma T10b_pinch_integral_pos [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    (gm : RMet) {p : ℝ} (hp : 1 < p) (hdim : 1 ≤ finrank ℝ E) {f₀ : M → ℝ}
    (heig : IsFirstPLaplaceEigenfunction gm p f₀)
    (hcont_rpow : Continuous fun x : M ↦
      mNorm gm f₀ x ^ (p - 2) * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x))
    (hcont_gnorm : Continuous fun x : M ↦ mNorm gm f₀ x)
    (hcont_scal : Continuous fun x : M ↦ mScal gm x)
    (hpinch_at : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < mRic gm x v v - (mScal gm x / p) * gm.inner x v v) :
    0 < ∫ x, mNorm gm f₀ x ^ (p - 2) *
      (p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) -
        Manifold.metricBilinTrace gm (mRic gm) x * mNormSq gm f₀ x) ∂dV gm := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simp_rw [Manifold.metricBilinTrace_ricciCLM]
  have hpow_sq (x : M) : mNorm gm f₀ x ^ p = mNorm gm f₀ x ^ (p - 2) * mNormSq gm f₀ x := by
    by_cases hn0 : mNorm gm f₀ x = 0
    · rw [hn0, Real.zero_rpow hp0.ne', ← metricGradNorm_sq, hn0, sq, zero_mul, mul_zero]
    · rw [← metricGradNorm_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_add (lt_of_le_of_ne
        (metricGradNorm_nonneg _ _ _) (Ne.symm hn0))]; congr 1; ring
  have heq_sub : (fun x : M ↦ mNorm gm f₀ x ^ (p - 2) *
      (p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) - mScal gm x * mNormSq gm f₀ x)) =
      fun x : M ↦ p * (mNorm gm f₀ x ^ (p - 2) * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x)) -
        mNorm gm f₀ x ^ p * mScal gm x := funext fun x ↦ by rw [hpow_sq x]; ring
  have hcont_phi : Continuous fun x : M ↦ mNorm gm f₀ x ^ (p - 2) *
      (p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) - mScal gm x * mNormSq gm f₀ x) := by
    rw [heq_sub]
    exact (continuous_const.mul hcont_rpow).sub
      ((hcont_gnorm.rpow_const fun _ ↦ Or.inr hp0.le).mul hcont_scal)
  have hdiff_pos (x : M) (hgx : mGrad gm f₀ x ≠ 0) : 0 < p * mRic gm x (mGrad gm f₀ x)
      (mGrad gm f₀ x) - mScal gm x * mNormSq gm f₀ x := by
    rw [← norm_sq_metricGrad]
    have hm := mul_pos hp0 (hpinch_at x (mGrad gm f₀ x) hgx)
    have hdiv : p * (mScal gm x / p * gm.inner x (mGrad gm f₀ x) (mGrad gm f₀ x)) =
        mScal gm x * gm.inner x (mGrad gm f₀ x) (mGrad gm f₀ x) := by field_simp [hp0.ne']
    linarith
  have hnn_phi (x : M) : 0 ≤ mNorm gm f₀ x ^ (p - 2) *
      (p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) - mScal gm x * mNormSq gm f₀ x) := by
    by_cases hgrad0 : mGrad gm f₀ x = 0
    · rw [hgrad0, ← norm_sq_metricGrad, hgrad0, map_zero]; simp
    · exact mul_nonneg (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) _) (hdiff_pos x hgrad0).le
  have hlam_pos : 0 < firstPLaplaceEigenvalue gm p := firstPLaplaceEigenvalue_pos gm hp hdim
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : M, mGrad gm f₀ y₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hnz (x : M) : mNorm gm f₀ x = 0 := sq_eq_zero_iff.mp (by
      rw [metricGradNorm_sq, ← norm_sq_metricGrad, hall x, map_zero])
    have hze : pLaplaceDirichletEnergy gm p f₀ = 0 := by
      rw [pLaplaceDirichletEnergy_def]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hnz x, Real.zero_rpow hp0.ne']; rfl)
    linarith [heig.pLaplaceDirichletEnergy_eq]
  have hy₀_norm : 0 < mNorm gm f₀ y₀ := lt_of_le_of_ne
    (metricGradNorm_nonneg _ _ _) fun h0 ↦ hy₀ (metricGrad_eq_zero_of_norm_zero gm h0.symm)
  exact integral_pos_of_continuous_nonneg_of_pos gm hcont_phi hnn_phi
    (mul_pos (Real.rpow_pos_of_pos hy₀_norm _) (hdiff_pos y₀ hy₀))

private lemma T10b_local_deriv_gt [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → RMet} {p T ρ₀ a T' : ℝ} (hp : 1 < p) (hTp : 0 < T) (hdim : 1 ≤ finrank ℝ E)
    (hρ₀ : 0 < ρ₀) (ha_pos : 0 < a) (hT'_ric : T' ≤ 1 / (2 * a * ρ₀)) (hT'_T : T' ≤ T)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < mRic (g t) x v v - (mScal (g t) x / p) * (g t).inner x v v)
    (hR_ge : ∀ t ∈ Ico 0 T', ∀ x : M, (ρ₀⁻¹ - 2 * a * t)⁻¹ ≤ mScal (g t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T') :
    ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = firstPLaplaceEigenvalue (g t₀) p ∧
      (∀ t ∈ Ico 0 T' ∩ Ioo (t₀ - η) (t₀ + η), firstPLaplaceEigenvalue (g t) p ≤ G t) ∧
      -((-riccatiPowerWeight ρ₀ a t₀ / (ρ₀⁻¹ - 2 * a * t₀)) / riccatiPowerWeight ρ₀ a t₀) *
        G t₀ < G'₀ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ht₀_ric : t₀ < 1 / (2 * a * ρ₀) := ht₀.2.trans_le hT'_ric
  have ht₀T : t₀ ∈ Ioo 0 T := ⟨ht₀.1, ht₀.2.trans_le hT'_T⟩
  obtain ⟨f₀, hf₀⟩ := exists_isFirstPLaplaceEigenfunction (g t₀) hp hdim
  obtain ⟨f, f_t, hft₀, hfam⟩ := exists_canonical_testFamily_ricciFlow hp hg ht₀T hf₀
  have heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀) := hft₀.symm ▸ hf₀
  have hmf := ricciFlow_isSmoothMetricFlowOn isOpen_Ioo (hg.mono Ioo_subset_Ico_self)
  have hGd := hasDerivAt_generalSmoothEigenvalueFun_at_eigenfunction hp hmf hfam
    (by rw [interior_Ioo]; exact ht₀T) heig
  let η : ℝ := min t₀ (T' - t₀)
  have hη : 0 < η := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
  have hGdom : ∀ t ∈ Ico 0 T' ∩ Ioo (t₀ - η) (t₀ + η),
      firstPLaplaceEigenvalue (g t) p ≤ generalSmoothEigenvalueFun g p f t := fun t ht ↦
    generalSmoothEigenvalueFun_ge_firstPLaplaceEigenvalue g hp
      (hfam.spatial_c1 t ⟨by linarith [ht.2.1, min_le_left t₀ (T' - t₀)], ht.1.2.trans_le hT'_T⟩)
      (hfam.norm_lp_eq_one t ⟨by linarith [ht.2.1, min_le_left t₀ (T' - t₀)],
        ht.1.2.trans_le hT'_T⟩)
      (hfam.signedPower_mean_zero t ⟨by linarith [ht.2.1, min_le_left t₀ (T' - t₀)],
        ht.1.2.trans_le hT'_T⟩)
  let G'₀ : ℝ := firstPLaplaceEigenvalue (g t₀) p *
      (∫ x, |f t₀ x| ^ p * Manifold.metricBilinTrace (g t₀) (mRic (g t₀)) x ∂dV (g t₀)) +
    ∫ x, mNorm (g t₀) (f t₀) x ^ (p - 2) *
      (p * mRic (g t₀) x (mGrad (g t₀) (f t₀) x) (mGrad (g t₀) (f t₀) x) -
        Manifold.metricBilinTrace (g t₀) (mRic (g t₀)) x * mNormSq (g t₀) (f t₀) x) ∂dV (g t₀)
  refine ⟨generalSmoothEigenvalueFun g p f, G'₀, η, hη, hGd,
    generalSmoothEigenvalueFun_eq_of_eigenfunction g heig, hGdom, ?_⟩
  rw [riccatiPowerWeight_deriv_div hρ₀ ha_pos ht₀_ric,
    generalSmoothEigenvalueFun_eq_of_eigenfunction g heig]
  have hf_slice : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I ((fun _ : ℝ ↦ f t₀) q.1) q.2))
      (Ico 0 T ×ˢ univ) :=
    (hfam.continuousOn_mvfderiv.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨ht₀T, mem_univ y⟩).continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _
  have hcont_rpow : Continuous fun x : M ↦ mNorm (g t₀) (f t₀) x ^ (p - 2) *
      mRic (g t₀) x (mGrad (g t₀) (f t₀) x) (mGrad (g t₀) (f t₀) x) :=
    continuousOn_univ.mp ((continuousOn_rpow_ricci_metricGrad_Ico hTp hp hdim hg.smooth
      (f := fun _ ↦ f t₀) hf_slice).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨Ioo_subset_Ico_self ht₀T, mem_univ _⟩)
  have hcont_gnorm : Continuous fun x : M ↦ mNorm (g t₀) (f t₀) x := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g t₀).toContinuousRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContinuousRiemannianBundle (g t₀).toContinuousRiemannianMetric
    rw [show (fun x : M ↦ mNorm (g t₀) (f t₀) x) = fun x : M ↦ ‖mgradient I (f t₀) x‖ from
      funext fun x ↦ by
        rw [metricGradNorm_def, metricGradNormSq_def]
        exact Real.sqrt_sq (norm_nonneg _)]
    exact continuous_norm_mgradient heig.contMDiff
  have hcont_scal : Continuous fun x : M ↦ mScal (g t₀) x :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t₀).toRiemannianMetric⟩
    (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hcont_ft : Continuous (fun x : M ↦ |f t₀ x| ^ p) :=
    heig.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hI1 : (ρ₀⁻¹ - 2 * a * t₀)⁻¹ ≤
      ∫ x, |f t₀ x| ^ p * Manifold.metricBilinTrace (g t₀) (mRic (g t₀)) x ∂dV (g t₀) := by
    simp_rw [Manifold.metricBilinTrace_ricciCLM]
    have _ := isFiniteMeasure_metricRiemannianVolume (g t₀)
    have hhi1 : Integrable (fun x ↦ |f t₀ x| ^ p * (ρ₀⁻¹ - 2 * a * t₀)⁻¹) (dV (g t₀)) :=
      (hcont_ft.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hhi2 : Integrable (fun x ↦ |f t₀ x| ^ p * mScal (g t₀) x) (dV (g t₀)) :=
      (hcont_ft.mul hcont_scal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono hhi1 hhi2 fun x ↦ mul_le_mul_of_nonneg_left
      (hR_ge t₀ (Ioo_subset_Ico_self ht₀) x) (Real.rpow_nonneg (abs_nonneg _) p)
    rwa [integral_mul_const, heig.integral_abs_rpow_eq_one, one_mul] at hmono
  have hI2 := T10b_pinch_integral_pos (g t₀) hp hdim heig hcont_rpow hcont_gnorm hcont_scal
    (hpinch t₀ (Ioo_subset_Ico_self ht₀T))
  have hmul_le : firstPLaplaceEigenvalue (g t₀) p * (ρ₀⁻¹ - 2 * a * t₀)⁻¹ ≤
      firstPLaplaceEigenvalue (g t₀) p *
        ∫ x, |f t₀ x| ^ p * Manifold.metricBilinTrace (g t₀) (mRic (g t₀)) x ∂dV (g t₀) :=
    mul_le_mul_of_nonneg_left hI1 (firstPLaplaceEigenvalue_pos (g t₀) hp hdim).le
  have hneg_eq : -(-1 / (ρ₀⁻¹ - 2 * a * t₀)) * firstPLaplaceEigenvalue (g t₀) p =
      firstPLaplaceEigenvalue (g t₀) p * (ρ₀⁻¹ - 2 * a * t₀)⁻¹ := by ring
  dsimp only [G'₀]; rw [hneg_eq]; exact lt_add_of_le_of_pos hmul_le hI2

/-- **Theorem 4.2 (`\label{T10b}`, `main.tex:982–1096`)**: under `0 < \inf_M R(0)` and strict
lower pinching `Ric - (R / p) g > 0` on `[0, T)`, the Riccati-weighted first `p`-Laplace
eigenvalue `t ↦ \lambda_{1,p}(g(t)) * (\rho₀⁻¹ - 2 a t)^{1 / (2 a)}` is strictly increasing on
`[0, T')`, where `a := max (1 / n) (n / p²)` and `T' := min (1 / (2 a \rho₀)) T`. -/
theorem firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_riccatiPowerWeight
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hρ₀ : 0 < ⨅ x : M, metricScalarCurvature (g 0) x)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < metricRicciCLM (g t) x v v -
        (metricScalarCurvature (g t) x / p) * (g t).inner x v v) :
    let ρ₀ : ℝ := ⨅ x : M, metricScalarCurvature (g 0) x
    let n : ℝ := (finrank ℝ E : ℝ)
    let a : ℝ := max (1 / n) (n / p ^ 2)
    let T' : ℝ := min (1 / (2 * a * ρ₀)) T
    StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * riccatiPowerWeight ρ₀ a t)
      (Ico 0 T') := by
  intro ρ₀ n a T'
  by_cases hT : T ≤ 0
  · have hemp : Ico 0 T' = ∅ := Ico_eq_empty (not_lt.mpr ((min_le_right _ _).trans hT))
    exact fun _ hx ↦ absurd hx (by rw [hemp]; simp)
  have hTp : 0 < T := lt_of_not_ge hT
  obtain ⟨hdim, _, ha_pos, hR_ge⟩ :=
    ricciFlow_scalarCurvature_ge_riccati_of_pinch hp hTp hg hρ₀ hpinch
  have hg_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (Ico 0 T' ×ˢ univ) :=
    hg.smooth.mono (prod_mono (Ico_subset_Ico_right (min_le_right _ _)) Subset.rfl)
  exact strictMonoOn_mul_of_locally_dominated_deriv_gt
    (continuousOn_firstPLaplaceEigenvalue hp hdim hg_sm.continuousOn)
    (fun t ht ↦ riccatiPowerWeight_pos hρ₀ ha_pos (ht.2.trans_le (min_le_left _ _)))
    (fun t ht ↦ hasDerivAt_riccatiPowerWeight hρ₀ ha_pos (ht.2.trans_le (min_le_left _ _)))
    fun t₀ ht₀ ↦ T10b_local_deriv_gt hp hTp hdim hρ₀ ha_pos (min_le_left _ _) (min_le_right _ _)
      hg hpinch hR_ge ht₀

/-- Almost-everywhere differentiability in **Theorem 4.2** on `[0, T')`. -/
theorem T10b_ae_differentiable_Ico
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hρ₀ : 0 < ⨅ x : M, metricScalarCurvature (g 0) x)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < metricRicciCLM (g t) x v v -
        (metricScalarCurvature (g t) x / p) * (g t).inner x v v) :
    let ρ₀ : ℝ := ⨅ x : M, metricScalarCurvature (g 0) x
    let n : ℝ := (finrank ℝ E : ℝ)
    let a : ℝ := max (1 / n) (n / p ^ 2)
    let T' : ℝ := min (1 / (2 * a * ρ₀)) T
    ∀ᵐ t ∂volume.restrict (Ico 0 T'),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  intro ρ₀ n a T'
  by_cases hT : T ≤ 0
  · have hemp : Ico 0 T' = ∅ := Ico_eq_empty (not_lt.mpr ((min_le_right _ _).trans hT))
    rw [hemp, Measure.restrict_empty]; simp
  have hTp : 0 < T := lt_of_not_ge hT
  obtain ⟨_, _, ha_pos, _⟩ := ricciFlow_scalarCurvature_ge_riccati_of_pinch hp hTp hg hρ₀ hpinch
  have hstrict := firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_riccatiPowerWeight hp hg hρ₀ hpinch
  exact ae_differentiableAt_of_monotoneOn_mul_pos hstrict.monotoneOn
    (fun t ht ↦ (hasDerivAt_riccatiPowerWeight hρ₀ ha_pos
      (ht.2.trans_le (min_le_left _ _))).differentiableAt)
    (fun t ht ↦ (riccatiPowerWeight_pos hρ₀ ha_pos (ht.2.trans_le (min_le_left _ _))).ne')

/-- **Remark (`main.tex:1098–1103`)**: under the hypotheses of Theorem 4.2,
the unweighted first `p`-Laplace eigenvalue `t ↦ \lambda_{1,p}(g(t))` is strictly increasing on
`[0, T')`. -/
theorem firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_Ico_of_pinch
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hρ₀ : 0 < ⨅ x : M, metricScalarCurvature (g 0) x)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < metricRicciCLM (g t) x v v -
        (metricScalarCurvature (g t) x / p) * (g t).inner x v v) :
    let ρ₀ : ℝ := ⨅ x : M, metricScalarCurvature (g 0) x
    let n : ℝ := (finrank ℝ E : ℝ)
    let a : ℝ := max (1 / n) (n / p ^ 2)
    let T' : ℝ := min (1 / (2 * a * ρ₀)) T
    StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T') := by
  intro ρ₀ n a T'
  by_cases hT : T ≤ 0
  · have hemp : Ico 0 T' = ∅ := Ico_eq_empty (not_lt.mpr ((min_le_right _ _).trans hT))
    exact fun _ hx ↦ absurd hx (by rw [hemp]; simp)
  have hTp : 0 < T := lt_of_not_ge hT
  obtain ⟨_, _, ha_pos, _⟩ := ricciFlow_scalarCurvature_ge_riccati_of_pinch hp hTp hg hρ₀ hpinch
  have hstrict := firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_riccatiPowerWeight hp hg hρ₀ hpinch
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hw₂_pos := riccatiPowerWeight_pos hρ₀ ha_pos (ht₂.2.trans_le (min_le_left _ _))
  have hw_lt := strictAntiOn_riccatiPowerWeight hρ₀ ha_pos (ht₁.2.trans_le (min_le_left _ _))
    (ht₂.2.trans_le (min_le_left _ _)) ht₁₂
  have hle := mul_le_mul_of_nonneg_left hw_lt.le (firstPLaplaceEigenvalue_nonneg (g t₁) p)
  exact lt_of_mul_lt_mul_right (hle.trans_lt (hstrict ht₁ ht₂ ht₁₂)) hw₂_pos.le

end Theorem42

end UnnormalizedRicciSetup

/-! ### 4. Concrete Non-Vacuity Witnesses on the Unit 3-Sphere `S³` -/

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

local instance instFactFinrankSphereThree :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private def sphereThreeRoundMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
  (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE le_top

private lemma sphereThreeRoundMetric_inner (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v w : TangentSpace (𝓡 3) x) :
    sphereThreeRoundMetric.inner x v w =
      (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner x v w := by
  rw [sphereThreeRoundMetric, ContMDiffRiemannianMetric.ofLE_inner]

/-- Concrete shrinking round 3-sphere unnormalized Ricci flow `g(t) = (1 - 4 t) g_{S³}` on
`[0, 1/4)`. -/
def shrinkingSphereThreeRicciFlow (t : ℝ) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
  sphereThreeRoundMetric.rescale
    (fun _ ↦ if t < 1 / 4 then 1 - 4 * t else 1) contMDiff_const fun _ ↦ by
    split_ifs with h <;> linarith

/-- On `[0, 1/4)` (indeed for `t < 1/4`), `shrinkingSphereThreeRicciFlow t` scales the round unit
3-sphere metric by `1 - 4 * t`. -/
theorem shrinkingSphereThreeRicciFlow_inner
    {t : ℝ} (ht : t < 1 / 4) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v w : TangentSpace (𝓡 3) x) :
    (shrinkingSphereThreeRicciFlow t).inner x v w =
      (1 - 4 * t) *
        (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner x v w := by
  rw [shrinkingSphereThreeRicciFlow, ContMDiffRiemannianMetric.rescale_inner,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht h), sphereThreeRoundMetric_inner]

private lemma shrinkingSphereThreeRicciFlow_rescale_eq {t : ℝ} (ht : t < 1 / 4)
    (hct : 0 < 1 - 4 * t) :
    shrinkingSphereThreeRicciFlow t =
      sphereThreeRoundMetric.rescale (fun _ ↦ 1 - 4 * t) contMDiff_const fun _ ↦ hct := by
  ext y u w
  rw [shrinkingSphereThreeRicciFlow_inner ht y u w, ContMDiffRiemannianMetric.rescale_inner,
    sphereThreeRoundMetric_inner]

/-- Scalar curvature of `shrinkingSphereThreeRicciFlow t` for `t ∈ [0, 1/4)` is `6 / (1 - 4 t)`. -/
theorem shrinkingSphereThreeRicciFlow_scalarCurvature
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 4)) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    metricScalarCurvature (shrinkingSphereThreeRicciFlow t) x = 6 / (1 - 4 * t) := by
  have hct_pos : 0 < 1 - 4 * t := by linarith [ht.2]
  have hRgS3 : metricScalarCurvature sphereThreeRoundMetric x = 6 := by
    let _ : RiemannianBundle (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        TangentSpace (𝓡 3) y) := ⟨sphereThreeRoundMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) y) :=
      Bundle.instIsContMDiffRiemannianBundle sphereThreeRoundMetric
    rw [metricScalarCurvature_eq_scalarCurvature sphereThreeRoundMetric (fun _ _ _ ↦ rfl) x,
      ← sphereThreeRoundMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x,
      sphereThreeRoundMetric, TauCeti.scalarCurvature_sphereRoundMetric_ofLE]
    norm_num
  rw [shrinkingSphereThreeRicciFlow_rescale_eq ht.2 hct_pos,
    Manifold.metricScalarCurvature_rescale_const sphereThreeRoundMetric hct_pos x,
    hRgS3, div_eq_inv_mul]

/-- Ricci tensor of `shrinkingSphereThreeRicciFlow t` for `t ∈ [0, 1/4)` satisfies
`Ric(g(t)) = (2 / (1 - 4 t)) g(t)`. -/
theorem shrinkingSphereThreeRicciFlow_ricci
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 4)) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v w : TangentSpace (𝓡 3) x) :
    metricRicciCLM (shrinkingSphereThreeRicciFlow t) x v w =
      (2 / (1 - 4 * t)) * (shrinkingSphereThreeRicciFlow t).inner x v w := by
  have hct_pos : 0 < 1 - 4 * t := by linarith [ht.2]
  have hRic_gS3 : metricRicciCLM sphereThreeRoundMetric x v w =
      2 * sphereThreeRoundMetric.inner x v w := by
    have hgS3_eq : ∀ (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (u₁ u₂ : TangentSpace (𝓡 3) y),
        sphereThreeRoundMetric.inner y u₁ u₂ = inner ℝ u₁ u₂ := fun y u₁ u₂ ↦ by
      rw [sphereThreeRoundMetric_inner, TauCeti.sphereRoundMetric_inner,
        TauCeti.inner_tangentSpace_sphere]
    rw [metricRicciCLM_eq_ricciTensorCLM sphereThreeRoundMetric hgS3_eq x, ricciTensorCLM_apply,
      TauCeti.ricciTensor_sphere, hgS3_eq]
    norm_num
  rw [shrinkingSphereThreeRicciFlow_rescale_eq ht.2 hct_pos,
    Manifold.metricRicciCLM_rescale_const sphereThreeRoundMetric hct_pos x, hRic_gS3,
    ContMDiffRiemannianMetric.rescale_inner]
  field_simp [hct_pos.ne']

/-- `shrinkingSphereThreeRicciFlow` solves the smooth unnormalized Ricci flow
`\partial_t g = -2 Ric_g` on `[0, 1/4)`. -/
theorem shrinkingSphereThreeRicciFlow_isSmoothRicciFlowOn :
    Manifold.IsSmoothRicciFlowOn shrinkingSphereThreeRicciFlow (Ico 0 (1 / 4)) := by
  refine ⟨contMDiffOn_metric_const_time_mul sphereThreeRoundMetric (φ := fun t ↦ 1 - 4 * t)
      (contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn
      fun t ht x v w ↦ by
        rw [shrinkingSphereThreeRicciFlow_inner ht.2 x v w, sphereThreeRoundMetric_inner],
    fun t ht x v w ↦ ?_⟩
  have hct_pos : 0 < 1 - 4 * t := by linarith [ht.2]
  have hd : HasDerivAt (fun τ ↦ (1 - 4 * τ) * sphereThreeRoundMetric.inner x v w)
      (-4 * sphereThreeRoundMetric.inner x v w) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - 4 * τ) (-4) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 4)
      change HasDerivAt (fun τ : ℝ ↦ 1 - 4 * τ) (0 - 4 * 1) t at h
      simpa only [mul_one, zero_sub] using h
    simpa only [mul_one] using h1.mul_const (sphereThreeRoundMetric.inner x v w)
  have hev : (fun τ ↦ (shrinkingSphereThreeRicciFlow τ).inner x v w) =ᶠ[𝓝 t]
      fun τ ↦ (1 - 4 * τ) * sphereThreeRoundMetric.inner x v w := by
    filter_upwards [isOpen_Iio.mem_nhds ht.2] with τ hτ
    rw [shrinkingSphereThreeRicciFlow_inner hτ x v w, sphereThreeRoundMetric_inner]
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_withMetric,
    ← TauCeti.Manifold.metricRicciCLM_eq_toNondegenerateMetric,
    shrinkingSphereThreeRicciFlow_ricci ht x v w,
    shrinkingSphereThreeRicciFlow_inner ht.2 x v w, ← sphereThreeRoundMetric_inner]
  field_simp [hct_pos.ne']
  ring

/-- Non-vacuity witness on `S³` for **Theorem 1.1**: along the shrinking round
Ricci flow `g(t) = (1 - 4 t) g_{S³}` on `[0, 1/4)`, `\lambda_{1,p}(g(t))` is strictly increasing
and differentiable almost everywhere for every `p ≥ 3`. -/
theorem shrinkingSphereThreeRicciFlow_T101a_witness :
    let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := borel _
    let _ : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨rfl⟩
    Manifold.IsSmoothRicciFlowOn shrinkingSphereThreeRicciFlow (Ico 0 (1 / 4)) ∧
      (∀ x, metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x = 6) ∧
      (∀ p : ℝ, 3 ≤ p →
        StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (shrinkingSphereThreeRicciFlow t) p)
          (Ico 0 (1 / 4)) ∧
        ∀ᵐ t ∂volume.restrict (Ico 0 (1 / 4)),
          DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (shrinkingSphereThreeRicciFlow τ) p)
            t) := by
  intro instMeas instBorel
  let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_sphere_three
  have hflow := shrinkingSphereThreeRicciFlow_isSmoothRicciFlowOn
  have hR0 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x = 6 := fun x ↦ by
    simpa using shrinkingSphereThreeRicciFlow_scalarCurvature ⟨le_rfl, by norm_num⟩ x
  refine ⟨hflow, hR0, fun p hp3 ↦ ?_⟩
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpinch : ∀ t ∈ Ico (0 : ℝ) (1 / 4),
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x),
        -(0 : ℝ) * (shrinkingSphereThreeRicciFlow t).inner x v v ≤
          metricRicciCLM (shrinkingSphereThreeRicciFlow t) x v v -
            (metricScalarCurvature (shrinkingSphereThreeRicciFlow t) x / p) *
              (shrinkingSphereThreeRicciFlow t).inner x v v := by
    intro t ht x v
    rw [shrinkingSphereThreeRicciFlow_ricci ht x v v,
      shrinkingSphereThreeRicciFlow_scalarCurvature ht x]
    have hct_pos : 0 < 1 - 4 * t := by linarith [ht.2]
    have hgin_nn : 0 ≤ (shrinkingSphereThreeRicciFlow t).inner x v v := by
      rw [shrinkingSphereThreeRicciFlow_inner ht.2 x v v, TauCeti.sphereRoundMetric_inner]
      exact mul_nonneg hct_pos.le real_inner_self_nonneg
    have hcoeff : 0 ≤ 2 / (1 - 4 * t) - (6 / (1 - 4 * t)) / p := by
      have h6p : 6 / p ≤ 2 := (div_le_iff₀ hp0).mpr (by linarith)
      rw [show 2 / (1 - 4 * t) - (6 / (1 - 4 * t)) / p = (2 - 6 / p) / (1 - 4 * t) by ring]
      exact div_nonneg (sub_nonneg.mpr h6p) hct_pos.le
    rw [neg_zero, zero_mul, ← sub_mul]
    exact mul_nonneg hcoeff hgin_nn
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  exact firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_and_ae_differentiable hp1 le_rfl hflow
    hpinch (fun x ↦ by rw [mul_zero, hR0 x]; norm_num) ⟨x₀, by rw [mul_zero, hR0 x₀]; norm_num⟩

/-- Non-vacuity witness on `S³` for **Theorem 4.2**: for every `p > 3`, along
`g(t) = (1 - 4 t) g_{S³}` on `[0, 1/4)`, `t ↦ \lambda_{1,p}(g(t)) * (6⁻¹ - (2/3) t)^{3/2}` is
strictly increasing and `\lambda_{1,p}(g(t))` is differentiable almost everywhere. -/
theorem shrinkingSphereThreeRicciFlow_T10b_witness :
    let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := borel _
    let _ : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨rfl⟩
    ∀ p : ℝ, 3 < p →
      StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (shrinkingSphereThreeRicciFlow t) p *
          riccatiPowerWeight 6 (1 / 3) t) (Ico 0 (1 / 4)) ∧
        ∀ᵐ t ∂volume.restrict (Ico 0 (1 / 4)),
          DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (shrinkingSphereThreeRicciFlow τ) p)
            t := by
  intro instMeas instBorel p hp3
  let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_sphere_three
  have hflow := shrinkingSphereThreeRicciFlow_isSmoothRicciFlowOn
  have hR0 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x = 6 := fun x ↦ by
    simpa using shrinkingSphereThreeRicciFlow_scalarCurvature ⟨le_rfl, by norm_num⟩ x
  have hρ_eq : (⨅ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x) = 6 := by
    rw [show (fun x ↦ metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x) =
      fun _ ↦ (6 : ℝ) from funext hR0, ciInf_const]
  have hρ₀ : 0 < ⨅ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x := hρ_eq.symm ▸ by norm_num
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpinch : ∀ t ∈ Ico (0 : ℝ) (1 / 4),
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x), v ≠ 0 →
        0 < metricRicciCLM (shrinkingSphereThreeRicciFlow t) x v v -
          (metricScalarCurvature (shrinkingSphereThreeRicciFlow t) x / p) *
            (shrinkingSphereThreeRicciFlow t).inner x v v := by
    intro t ht x v hv
    rw [shrinkingSphereThreeRicciFlow_ricci ht x v v,
      shrinkingSphereThreeRicciFlow_scalarCurvature ht x]
    have hct_pos : 0 < 1 - 4 * t := by linarith [ht.2]
    have hcoeff : 0 < 2 / (1 - 4 * t) - (6 / (1 - 4 * t)) / p := by
      have h6p : 6 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
      rw [show 2 / (1 - 4 * t) - (6 / (1 - 4 * t)) / p = (2 - 6 / p) / (1 - 4 * t) by ring]
      exact div_pos (sub_pos.mpr h6p) hct_pos
    rw [← sub_mul]
    exact mul_pos hcoeff ((shrinkingSphereThreeRicciFlow t).pos x v hv)
  have ha_eq : max (1 / (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))
      ((finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / p ^ 2) = 1 / 3 := by
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, max_eq_left]
    rw [div_le_div_iff₀ (sq_pos_of_pos hp0) (by norm_num : (0 : ℝ) < 3), one_mul]; nlinarith
  have hT_eq : min (1 / (2 * (1 / 3 : ℝ) * 6)) (1 / 4) = 1 / 4 := by norm_num
  have hmono :=
    firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_riccatiPowerWeight hp1 hflow hρ₀ hpinch
  have hae := T10b_ae_differentiable_Ico hp1 hflow hρ₀ hpinch
  dsimp only at hmono hae; rw [hρ_eq, ha_eq, hT_eq] at hmono hae; exact ⟨hmono, hae⟩

end Sphere3Witness

end Papers.arxiv_0912_4775
end
