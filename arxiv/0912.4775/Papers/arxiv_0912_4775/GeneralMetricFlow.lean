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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_0912_4775.Continuity
public import Papers.arxiv_0912_4775.FlowTestFamily

import PaperLib.Geometry.GeometricFlow.SurfaceRicciFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_0912_4775.MonotonicityCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Topology.VectorBundle.Section

/-!
# General Metric Flows, Variational Differentiation, and Normalized Ricci Flow Lemma

Variational evolution engine for `\lambda_{1,p}` along smooth metric flows (`\partial_t g = -2h`),
Section 7.1, and Lemma 4.1 of Jia-Yong Wu, Er-Min Wang, and Yu Zheng, *First eigenvalue of the
`p`-Laplace operator along the Ricci flow* (`arXiv:0912.4775`), under standard Lean axioms.

## Source correspondence

* `main.tex` (ll. 730–798, 1765–1843; `\label{genpropo1}`):
  `generalFlowPLaplaceIntegrand` (`_eq_smooth_pLaplaceBeltrami_two`, `_of_grad_ne_zero`,
  `_at_eigenfunction`), `integral_signedPower_mul_timeDeriv_eq`,
  `hasDerivAt_generalSmoothEigenvalueFun` (`_at_eigenfunction`),
  `firstPLaplaceEigenvalue_sub_ge_integral_generalFlow`,
  `strictMonoOn_and_ae_differentiable_generalFlow`.
* `main.tex` (ll. 912–934; `\label{genlemma}`):
  `exists_canonical_testFamily_normalizedRicciFlow`,
  `hasDerivAt_generalSmoothEigenvalueFun_normalizedRicciFlow` (`_surface`).
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

private lemma hasDerivAt_abs_rpow_comp {p : ℝ} (hp : 1 < p) {φ : ℝ → ℝ} {φ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun τ ↦ |φ τ| ^ p) (p * signedPower p (φ t) * φ') t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * signedPower p (φ t)) (φ t) := by
    rcases lt_trichotomy (φ t) 0 with hlt | heq | hgt
    · refine (((hasDerivAt_neg (φ t)).rpow_const (p := p)
          (Or.inl (neg_pos.mpr hlt).ne')).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
          show |s| ^ p = (-s) ^ p by rw [abs_of_neg hs])).congr_deriv ?_
      rw [signedPower_of_neg p hlt]; ring
    · rw [heq, signedPower_zero, mul_zero, hasDerivAt_iff_tendsto]
      refine (show Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝 0) (𝓝 0) by
        simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] using
          (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).tendsto 0).congr
        fun s ↦ ?_
      rcases eq_or_ne s 0 with rfl | hs
      · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
      · simp only [sub_zero, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', smul_zero,
          Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) p)]
        rw [← Real.rpow_neg_one |s|, ← Real.rpow_add (abs_pos.mpr hs), add_comm, sub_eq_add_neg]
    · refine ((Real.hasDerivAt_rpow_const (x := φ t) (p := p)
          (Or.inl hgt.ne')).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
          show |s| ^ p = s ^ p by rw [abs_of_pos hs])).congr_deriv ?_
      rw [signedPower_of_nonneg hp hgt.le]
  exact (h1.comp t hφ).congr_deriv (by ring)

section FlowParamAbbrevs
private abbrev SmBil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (B : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (s : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (B q.1 q.2))
    (s ×ˢ Set.univ)

private abbrev CntCot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (φ : ℝ → M → ℝ) (s : Set ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (φ q.1) q.2)) (s ×ˢ Set.univ)
end FlowParamAbbrevs

section FlowEngine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "mkBil" => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
local notation "mkTan" => TotalSpace.mk' E
local notation "cFrame" => Riemannian.Tensor.chartLocalFrame (I := I)
local notation "dV" => metricRiemannianVolume I M
local notation "mBilin" => Manifold.metricBilinTrace
local notation "mGrad" => metricGrad
local notation "mNorm" => metricGradNorm
local notation "mNormSq" => metricGradNormSq
local notation "mPair" => metricPLaplacePair
local notation "IsFlow" => Manifold.IsSmoothMetricFlowOn
local notation "IsEig" => IsFirstPLaplaceEigenfunction
local notation "mRic" => metricRicciCLM
local notation "mScal" => metricScalarCurvature
local notation "pLap" => pLaplaceBeltrami
local notation "pVec" => TauCeti.PDE.pLaplaceVec

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private abbrev rBundle (gm : RMet) : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
  ⟨gm.toContinuousRiemannianMetric.toRiemannianMetric⟩

section LocalIntegrabilityHelpers
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
private lemma integrable_vol (gm : RMet) (φ : M → ℝ) (hφ : Continuous φ) : Integrable φ (dV gm) :=
  by have _ := isFiniteMeasure_metricRiemannianVolume gm
     exact hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private lemma continuous_slice {s : Set ℝ} {F : ℝ × M → ℝ} (hF : ContinuousOn F (s ×ˢ univ))
    {t : ℝ} (ht : t ∈ s) : Continuous (fun x ↦ F (t, x)) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private lemma cont_mul {f₁ f₂ : M → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous fun x ↦ f₁ x * f₂ x := by simpa only [Pi.mul_def] using h₁.mul h₂
private lemma integrable_mul (gm : RMet) {f₁ f₂ : M → ℝ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) : Integrable (fun x ↦ f₁ x * f₂ x) (dV gm) :=
  integrable_vol gm _ (cont_mul h₁ h₂)
end LocalIntegrabilityHelpers

/-! ### 1. Variational Evolution Engine Along General Smooth Metric Flows (§7.1) -/

section GeneralFlowVariationalCalculus
private lemma metricGrad_eq_chart_sum (g : RMet) (φ : M → ℝ) (α : M) {y : M}
    (hy : y ∈ (chartAt H α).source) : mGrad g φ y = ∑ i,
      (∑ j, (flowChartGram (I := I) g α y)⁻¹ i j * mvfderiv I φ y (cFrame α j y)) •
        cFrame α i y := by
  let by_ := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)
  let G := flowChartGram (I := I) g α y; let _ := rBundle g; refine ext_inner_right ℝ fun w ↦ ?_
  have hby (i) : by_ i = cFrame α i y :=
    (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hy i).symm
  rw [← by_.sum_repr w]; simp only [inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg ((by_.repr w k) * ·) ?_
  rw [hby k, show inner ℝ (mGrad g φ y) (cFrame α k y) = mvfderiv I φ y (cFrame α k y) from
    inner_metricGrad g φ y _, sum_inner]
  have hsum : ∑ i, (∑ j, G⁻¹ i j * mvfderiv I φ y (cFrame α j y)) * G k i =
      mvfderiv I φ y (cFrame α k y) := by
    rw [show (∑ i, (∑ j, G⁻¹ i j * mvfderiv I φ y (cFrame α j y)) * G k i) =
        ∑ j, (G * G⁻¹) k j * mvfderiv I φ y (cFrame α j y) from (by
        simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring),
      Matrix.mul_nonsing_inv _ (flowChartGram_det_pos g α hy).ne'.isUnit,
      Finset.sum_eq_single k (fun j _ hj ↦ by rw [Matrix.one_apply_ne hj.symm, zero_mul])
        (fun hk ↦ absurd (Finset.mem_univ k) hk), Matrix.one_apply_eq, one_mul]
  exact hsum.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_smul_left]; congr 1
    exact (flowChartGram_apply g α y k i).trans (g.symm y _ _))

private lemma continuousOn_metricGrad_bundle {s : Set ℝ} {g : ℝ → RMet}
    (hg : SmBil I (fun r y ↦ (g r).inner y) s) {φ : ℝ → M → ℝ} (hφ : CntCot I φ s) :
    ContinuousOn (fun q : ℝ × M ↦ mkTan q.2 (mGrad (g q.1) (φ q.1) q.2)) (s ×ˢ univ) := by
  have hgN : SmBil I (fun r y ↦ (g r).toNondegenerateMetric y) s :=
    hg.congr fun q _ ↦ congrArg (mkBil q.2)
      (by ext u v; exact (g q.1).toNondegenerateMetric_apply q.2 u v)
  have hinv := ContMDiffOn.clm_bundle_inverse (E₁ := TangentSpace I)
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    (ϕ := fun q : ℝ × M ↦ (g q.1).toNondegenerateMetric q.2) hgN
    fun q _ ↦ (g q.1).toNondegenerateMetric.isInvertible q.2
  refine (hinv.continuousOn.clm_bundle_apply hφ).congr fun q _ ↦ congrArg (mkTan q.2) ?_
  let _ := rBundle (g q.1); refine ext_inner_right ℝ fun v ↦ ?_
  have hs := congrArg (fun L : TangentSpace I q.2 →L[ℝ] ℝ ↦ L v)
    (((g q.1).toNondegenerateMetric.isInvertible q.2).self_apply_inverse (mvfderiv I (φ q.1) q.2))
  change (g q.1).toNondegenerateMetric q.2 _ v = _ at hs
  rw [(g q.1).toNondegenerateMetric_apply] at hs
  exact (inner_metricGrad (g q.1) (φ q.1) q.2 v).trans hs.symm

private lemma continuousOn_bilin_metricGrad {s : Set ℝ} {g : ℝ → RMet}
    (hg : SmBil I (fun r y ↦ (g r).inner y) s)
    (B : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (hB : SmBil I B s)
    {φ₁ φ₂ : ℝ → M → ℝ} (hφ₁ : CntCot I φ₁ s) (hφ₂ : CntCot I φ₂ s) :
    ContinuousOn (fun q : ℝ × M ↦ B q.1 q.2 (mGrad (g q.1) (φ₁ q.1) q.2)
      (mGrad (g q.1) (φ₂ q.1) q.2)) (s ×ˢ univ) := fun q hq ↦
  ((FiberBundle.continuousWithinAt_totalSpace ℝ _).mp ((hB.continuousOn.clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (continuousOn_metricGrad_bundle hg hφ₁)
    (continuousOn_metricGrad_bundle hg hφ₂)) q hq)).2

private lemma continuousOn_metricGradNorm_family {s : Set ℝ} {g : ℝ → RMet}
    (hg : SmBil I (fun r y ↦ (g r).inner y) s) {φ : ℝ → M → ℝ} (hφ : CntCot I φ s) :
    ContinuousOn (fun q : ℝ × M ↦ mNorm (g q.1) (φ q.1) q.2) (s ×ˢ univ) :=
  (Real.continuous_sqrt.comp_continuousOn (continuousOn_bilin_metricGrad hg (fun r y ↦
    (g r).inner y) hg hφ hφ)).congr fun _ _ ↦ by
    dsimp only [Function.comp_apply]; rw [metricGradNorm_def, norm_sq_metricGrad]

private lemma metricGrad_eq_zero_of_metricGradNorm_eq_zero (gm : RMet) {φ : M → ℝ} {y : M}
    (h0 : mNorm gm φ y = 0) : mGrad gm φ y = 0 := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨gm.toRiemannianMetric⟩
  rw [metricGrad_def]
  rw [metricGradNorm_def, metricGradNormSq_def] at h0
  dsimp only at h0
  rw [Real.sqrt_sq (norm_nonneg _)] at h0
  exact norm_eq_zero.mp h0

private lemma metricGradNorm_rpow_eq_mul_sq (gm : RMet) {p : ℝ} (hp0 : 0 < p) (φ : M → ℝ) (y : M) :
    mNorm gm φ y ^ p = mNorm gm φ y ^ (p - 2) * mNormSq gm φ y := by
  by_cases hn0 : mNorm gm φ y = 0
  · rw [hn0, Real.zero_rpow hp0.ne', ← metricGradNorm_sq, hn0, sq, zero_mul, mul_zero]
  · rw [← metricGradNorm_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_add (lt_of_le_of_ne
      (metricGradNorm_nonneg _ _ _) (Ne.symm hn0))]; congr 1; ring

private lemma metricGradNorm_rpow_mul_bilin_eq_zero (gm : RMet) {y : M}
    (B : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) {p : ℝ} {φ : M → ℝ}
    (hn0 : mNorm gm φ y = 0) : mNorm gm φ y ^ (p - 2) * B (mGrad gm φ y) (mGrad gm φ y) = 0 := by
  rw [metricGrad_eq_zero_of_metricGradNorm_eq_zero gm hn0, map_zero]
  change _ * (0 : TangentSpace I y →L[ℝ] ℝ) 0 = 0; simp only [zero_apply, mul_zero]

private lemma continuousOn_metricPLaplacePair_family {s : Set ℝ} {p : ℝ} (hp : 1 < p)
    {g : ℝ → RMet} (hg : SmBil I (fun r y ↦ (g r).inner y) s) {f φ : ℝ → M → ℝ}
    (hf : CntCot I f s) (hφ : CntCot I φ s) :
    ContinuousOn (fun q : ℝ × M ↦ mPair (g q.1) p (f q.1) (φ q.1) q.2) (s ×ˢ univ) := by
  have hnf := continuousOn_metricGradNorm_family hg hf
  have hnφ := continuousOn_metricGradNorm_family hg hφ
  have hinn := continuousOn_bilin_metricGrad hg (fun r y ↦ (g r).inner y) hg hf hφ; intro q₀ hq₀
  by_cases h0 : mNorm (g q₀.1) (f q₀.1) q₀.2 = 0
  · have hp0 : mPair (g q₀.1) p (f q₀.1) (φ q₀.1) q₀.2 = 0 := by
      rw [metricPLaplacePair_eq_mul_inner, metricGrad_eq_zero_of_metricGradNorm_eq_zero _ h0,
        map_zero, zero_apply, mul_zero]
    have ht0 : Tendsto (fun q : ℝ × M ↦ mNorm (g q.1) (f q.1) q.2 ^ (p - 1) *
        mNorm (g q.1) (φ q.1) q.2) (𝓝[s ×ˢ univ] q₀) (𝓝 0) := by
      have ht := (((hnf q₀ hq₀).rpow_const (Or.inr (sub_pos.mpr hp).le)).mul (hnφ q₀ hq₀)).tendsto
      rw [Pi.mul_def] at ht; dsimp only at ht
      rwa [h0, Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul] at ht
    rw [ContinuousWithinAt, hp0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using ht0.neg) ht0
      (fun q ↦ neg_le_of_abs_le ?_) (fun q ↦ le_of_abs_le ?_) <;>
    · let _ := rBundle (g q.1)
      have hne (ψ : M → ℝ) : mNorm (g q.1) ψ q.2 = ‖mgradient I ψ q.2‖ := by
        rw [metricGradNorm_def, metricGradNormSq_def]; exact Real.sqrt_sq (norm_nonneg _)
      rw [metricPLaplacePair_def, hne (f q.1), hne (φ q.1)]
      exact TauCeti.PDE.abs_inner_pLaplaceVec_le hp _ _
  · rw [show (fun q : ℝ × M ↦ mPair (g q.1) p (f q.1) (φ q.1) q.2) = fun q : ℝ × M ↦
        mNorm (g q.1) (f q.1) q.2 ^ (p - 2) * (g q.1).inner q.2 (mGrad (g q.1) (f q.1) q.2)
        (mGrad (g q.1) (φ q.1) q.2) from funext fun q ↦ metricPLaplacePair_eq_mul_inner ..]
    exact ((hnf q₀ hq₀).rpow_const (Or.inl h0)).mul (hinn q₀ hq₀)

private lemma continuousOn_rpow_bilin_metricGrad {s : Set ℝ} {p : ℝ} (hp : 1 < p) {g : ℝ → RMet}
    (hg_sm : SmBil I (fun r y ↦ (g r).inner y) s)
    (B : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (hB : SmBil I B s)
    {f : ℝ → M → ℝ} (hf : CntCot I f s) :
    ContinuousOn (fun q : ℝ × M ↦ mNorm (g q.1) (f q.1) q.2 ^ (p - 2) *
      B q.1 q.2 (mGrad (g q.1) (f q.1) q.2) (mGrad (g q.1) (f q.1) q.2)) (s ×ˢ univ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hnf := continuousOn_metricGradNorm_family hg_sm hf
  have hhh := continuousOn_bilin_metricGrad hg_sm B hB hf hf; intro ⟨t₀, α⟩ hq₀
  by_cases h0 : mNorm (g t₀) (f t₀) α = 0
  · let W := s ×ˢ (chartAt H α).source; let G (q : ℝ × M) := flowChartGram (I := I) (g q.1) α q.2
    let ng (q : ℝ × M) := mNorm (g q.1) (f q.1) q.2
    have hG (i j) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M ↦ G q i j) W :=
      (contMDiffOn_bilin_chartEntry (fun r y ↦ (g r).inner y) hg_sm α i j).congr fun q _ ↦
        flowChartGram_apply (g q.1) α q.2 i j
    have hinv := fun i j ↦ (contMDiffOn_inv_entry_of_entries hG
      (fun q hq ↦ (flowChartGram_det_pos (g q.1) α hq.2).ne') i j).continuousOn
    let C_i i q := ∑ j, |(G q)⁻¹ i j| * Real.sqrt (G q j j)
    let C_fn q := ∑ i, ∑ k, C_i i q * C_i k q * |B q.1 q.2 (cFrame α i q.2) (cFrame α k q.2)|
    have hCi (i) : ContinuousOn (C_i i) W := continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuous_abs.comp_continuousOn (hinv i j)).mul
        (Real.continuous_sqrt.comp_continuousOn (hG j j).continuousOn)
    have hmaj : ContinuousOn (fun q ↦ C_fn q * ng q ^ p) W := (continuousOn_finsetSum Finset.univ
      fun i _ ↦ continuousOn_finsetSum Finset.univ fun k _ ↦ ((hCi i).mul (hCi k)).mul
      (continuous_abs.comp_continuousOn (contMDiffOn_bilin_chartEntry B hB α i k).continuousOn)
      ).mul ((hnf.mono (prod_mono Subset.rfl (subset_univ _))).rpow_const fun _ _ ↦ Or.inr hp0.le)
    have hdom : ∀ q ∈ W, |ng q ^ (p - 2) * B q.1 q.2 (mGrad (g q.1) (f q.1) q.2)
        (mGrad (g q.1) (f q.1) q.2)| ≤ C_fn q * ng q ^ p := fun q hq ↦ by
      by_cases hnq : ng q = 0
      · rw [metricGradNorm_rpow_mul_bilin_eq_zero (g q.1) (B q.1 q.2) hnq, abs_zero, hnq,
          Real.zero_rpow hp0.ne', mul_zero]
      · have hnqp := lt_of_le_of_ne (metricGradNorm_nonneg _ _ _) (Ne.symm hnq)
        have hη (j) : |mvfderiv I (f q.1) q.2 (cFrame α j q.2)| ≤ ng q * Real.sqrt (G q j j) := by
          let _ := rBundle (g q.1); rw [show mvfderiv I (f q.1) q.2 (cFrame α j q.2) =
            inner ℝ (mGrad (g q.1) (f q.1) q.2) (cFrame α j q.2) from (inner_metricGrad ..).symm]
          have hcs := abs_real_inner_le_norm (mGrad (g q.1) (f q.1) q.2) (cFrame α j q.2)
          have hng : ‖mGrad (g q.1) (f q.1) q.2‖ = ng q := by
            dsimp only [ng]; rw [metricGradNorm_def, metricGradNormSq_def, metricGrad_def]
            exact (Real.sqrt_sq (norm_nonneg _)).symm
          have hfr : ‖cFrame α j q.2‖ = Real.sqrt (G q j j) := by
            rw [norm_eq_sqrt_real_inner]; dsimp only [G]; rw [flowChartGram_apply]; rfl
          rwa [hng, hfr] at hcs
        let coeff i := ∑ j, (G q)⁻¹ i j * mvfderiv I (f q.1) q.2 (cFrame α j q.2)
        have hcf (i) : |coeff i| ≤ ng q * C_i i q := (Finset.abs_sum_le_sum_abs _ _).trans (by
          dsimp only [C_i]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hη j) (abs_nonneg _))
        have hh_le : |B q.1 q.2 (mGrad (g q.1) (f q.1) q.2) (mGrad (g q.1) (f q.1) q.2)| ≤
            C_fn q * ng q ^ 2 := by
          rw [metricGrad_eq_chart_sum (g q.1) (f q.1) α hq.2]
          change |B q.1 q.2 (∑ i, coeff i • cFrame α i q.2) (∑ k, coeff k • cFrame α k q.2)| ≤ _
          simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; dsimp only [C_fn]; rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_mul, mul_left_comm, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul (hcf i) (hcf k) (abs_nonneg _)
            ((abs_nonneg _).trans (hcf i))) (abs_nonneg _)).trans_eq (by ring)
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnqp _)]
        refine (mul_le_mul_of_nonneg_left hh_le (Real.rpow_nonneg hnqp.le _)).trans_eq ?_
        rw [mul_left_comm, ← Real.rpow_natCast _ 2, ← Real.rpow_add hnqp]; congr 2; norm_num
    have hWc : ContinuousWithinAt (fun q : ℝ × M ↦ ng q ^ (p - 2) * B q.1 q.2
        (mGrad (g q.1) (f q.1) q.2) (mGrad (g q.1) (f q.1) q.2)) W (t₀, α) := by
      have ht0 := (show C_fn (t₀, α) * ng (t₀, α) ^ p = 0 by dsimp only [ng]; rw [h0,
        Real.zero_rpow hp0.ne', mul_zero]) ▸ (hmaj (t₀, α) ⟨hq₀.1, mem_chart_source H α⟩).tendsto
      rw [ContinuousWithinAt, metricGradNorm_rpow_mul_bilin_eq_zero (g t₀) (B t₀ α) h0]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using ht0.neg) ht0
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun q hq ↦
          neg_le_of_abs_le (hdom q hq))) (eventually_nhdsWithin_iff.mpr (Eventually.of_forall
          fun q hq ↦ le_of_abs_le (hdom q hq)))
    exact hWc.mono_of_mem_nhdsWithin (Filter.mem_of_superset (inter_mem_nhdsWithin _
      ((isOpen_univ.prod (chartAt H α).open_source).mem_nhds
        ⟨mem_univ t₀, mem_chart_source H α⟩))
      fun q hq ↦ ⟨hq.1.1, hq.2.2⟩)
  · exact ((hnf (t₀, α) hq₀).rpow_const (Or.inl h0)).mul (hhh (t₀, α) hq₀)

omit [FiniteDimensional ℝ E] in
private lemma eq_of_forall_inner_eq (gm : RMet) (x : M) {u w : TangentSpace I x}
    (h : ∀ v, gm.inner x u v = gm.inner x w v) : u = w := by
  by_contra hne; have hp := gm.pos x (u - w) (sub_ne_zero.mpr hne)
  rw [map_sub (gm.inner x) u w, sub_apply, sub_eq_zero.mpr (h (u - w))] at hp; exact lt_irrefl 0 hp

variable [MeasurableSpace M] [BorelSpace M]

/-- Instantaneous variational `p`-Laplace integrand `\mathcal{L}(g, h, f, f_t)` along
`\partial_t g = -2 h`, written via `metricPLaplacePair`. -/
def generalFlowPLaplaceIntegrand [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p : ℝ) (f f_t : M → ℝ) : ℝ :=
  p * (∫ x, metricGradNorm g f x ^ (p - 2) * h x (metricGrad g f x) (metricGrad g f x)
        ∂metricRiemannianVolume I M g) +
    p * (∫ x, metricPLaplacePair g p f f_t x ∂metricRiemannianVolume I M g) -
    ∫ x, metricGradNorm g f x ^ p * Manifold.metricBilinTrace g h x ∂metricRiemannianVolume I M g

/-- Unfolding lemma for `generalFlowPLaplaceIntegrand`. -/
theorem generalFlowPLaplaceIntegrand_def [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p : ℝ) (f f_t : M → ℝ) :
    generalFlowPLaplaceIntegrand g h p f f_t =
      p * (∫ x, metricGradNorm g f x ^ (p - 2) * h x (metricGrad g f x) (metricGrad g f x)
            ∂metricRiemannianVolume I M g) +
        p * (∫ x, metricPLaplacePair g p f f_t x ∂metricRiemannianVolume I M g) -
        ∫ x, metricGradNorm g f x ^ p * Manifold.metricBilinTrace g h x
          ∂metricRiemannianVolume I M g := by rw [generalFlowPLaplaceIntegrand]

/-- For `p = 2` and `C²` `f`, `generalFlowPLaplaceIntegrand` matches the strong divergence-form
expression with `- 2 \int_M (\Delta_2 f) f_t \, dV_g`. -/
theorem generalFlowPLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_two
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {f f_t : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hft : ContMDiff I 𝓘(ℝ) 1 f_t) :
    generalFlowPLaplaceIntegrand g h 2 f f_t =
      2 * (∫ x, metricGradNorm g f x ^ ((2 : ℝ) - 2) * h x (metricGrad g f x) (metricGrad g f x)
            ∂metricRiemannianVolume I M g) -
        2 * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
               ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
             let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
               Bundle.instIsContMDiffRiemannianBundle g
             ∫ x, pLaplaceBeltrami I 2 f x * f_t x ∂metricRiemannianVolume I M g) -
        ∫ x, metricGradNorm g f x ^ (2 : ℝ) * Manifold.metricBilinTrace g h x
          ∂metricRiemannianVolume I M g := by
  let _ := rBundle g
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hibp := TauCeti.Manifold.integral_mul_laplaceBeltrami hft
    (HasCompactSupport.of_compactSpace f_t) hf
  rw [generalFlowPLaplaceIntegrand_def, show (∫ x, mPair g 2 f f_t x ∂dV g) =
      -∫ x, pLap I 2 f x * f_t x ∂dV g from (by
      rw [metricRiemannianVolume_def]; dsimp only
      rw [show (fun x ↦ pLap I 2 f x * f_t x) = fun x ↦ f_t x * laplaceBeltrami I f x from
          funext fun x ↦ by rw [pLaplaceBeltrami_two, mul_comm],
        show (fun x ↦ mPair g 2 f f_t x) = fun x ↦ inner ℝ (mgradient I f_t x) (mgradient I f x)
          from funext fun x ↦ (by
            rw [metricPLaplacePair_def]
            change inner ℝ (pVec 2 (mgradient I f x)) _ = _
            rw [TauCeti.PDE.pLaplaceVec_two, real_inner_comm]),
        hibp, neg_neg])]; ring

/-- For any `p` and `C²` `f` with nonvanishing gradient, `generalFlowPLaplaceIntegrand` matches
the strong divergence-form expression with `- p \int_M (\Delta_p f) f_t \, dV_g`. -/
theorem generalFlowPLaplaceIntegrand_eq_smooth_pLaplaceBeltrami_of_grad_ne_zero
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p : ℝ) {f f_t : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hft : ContMDiff I 𝓘(ℝ) 1 f_t)
    (hgrad : ∀ x : M, metricGrad g f x ≠ 0) :
    generalFlowPLaplaceIntegrand g h p f f_t =
      p * (∫ x, metricGradNorm g f x ^ (p - 2) * h x (metricGrad g f x) (metricGrad g f x)
            ∂metricRiemannianVolume I M g) -
        p * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
               ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
             let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
               Bundle.instIsContMDiffRiemannianBundle g
             ∫ x, pLaplaceBeltrami I p f x * f_t x ∂metricRiemannianVolume I M g) -
        ∫ x, metricGradNorm g f x ^ p * Manifold.metricBilinTrace g h x
          ∂metricRiemannianVolume I M g := by
  let _ := rBundle g
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let gr := mgradient I f; let sq_n (z : M) := inner ℝ (gr z) (gr z)
  let wt (z : M) := sq_n z ^ ((p - 2) / 2)
  have hgr_ne (z) : gr z ≠ 0 := by have hz := hgrad z; rwa [metricGrad_def] at hz
  have hgr_cd : ContMDiff I I.tangent 1 (T% gr) := contMDiff_mgradient (n := 1)
    (by rwa [one_add_one_eq_two])
  have hsq_pos (z) : 0 < sq_n z := by
    change 0 < inner ℝ (gr z) (gr z); rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hgr_ne z))
  have hsq_cd : ContMDiff I 𝓘(ℝ) 1 sq_n := ContMDiff.inner_bundle (IB := I) (n := 1) (F := E)
    (E := fun z : M ↦ TangentSpace I z) hgr_cd hgr_cd
  have hwt_cd : ContMDiff I 𝓘(ℝ) 1 wt := fun z ↦
    ((Real.contDiffAt_rpow_const_of_ne (n := 1) (hsq_pos z).ne').contMDiffAt).comp z (hsq_cd z)
  have hX_eq : (fun z ↦ pVec p (gr z)) = wt • gr := funext fun z ↦ by
    change pVec p (gr z) = wt z • gr z; dsimp only [wt, sq_n]; rw [TauCeti.PDE.pLaplaceVec_def,
      real_inner_self_eq_norm_sq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; congr 2; ring
  have hX_cd : ContMDiff I I.tangent 1 (T% fun z ↦ pVec p (gr z)) :=
    (show (T% fun z ↦ pVec p (gr z)) = T% (wt • gr) from funext fun z ↦ congrArg (mkTan z)
      (congrFun hX_eq z)) ▸ hwt_cd.smul_section hgr_cd
  have hdiv_pt (x : M) : divergence I (fun z ↦ pVec p (gr z)) x = pLap I p f x := by
    have hgd := (hgr_cd x).mdifferentiableAt one_ne_zero
    rw [hX_eq, divergence_smul_function I wt gr x ((hwt_cd x).mdifferentiableAt one_ne_zero) hgd]
    have hmc := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
      (M := M)).isMetricCompatible.mvfderiv_inner_eq (extend E (gr x)) hgd hgd
    simp only [extend_apply_self] at hmc
    have hds : mvfderiv I sq_n x (gr x) = 2 * hessian I f x (gr x) (gr x) := by
      change mvfderiv I (fun z ↦ inner ℝ (gr z) (gr z)) x (gr x) = _
      rw [hmc, real_inner_comm (gr x), ← two_mul, hessian_def, real_inner_comm]
    have hpd := Real.hasDerivAt_rpow_const (x := sq_n x) (p := (p - 2) / 2)
      (Or.inl (hsq_pos x).ne')
    have hc := mvfderiv_comp_apply_of_differentiableAt hpd.differentiableAt
      ((hsq_cd x).mdifferentiableAt one_ne_zero) (gr x)
    rw [hpd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm] at hc; have hnp := norm_pos_iff.mpr (hgr_ne x)
    have hsx : sq_n x = ‖gr x‖ ^ (2 : ℝ) := by
      change inner ℝ (gr x) (gr x) = _; rw [real_inner_self_eq_norm_sq, Real.rpow_two]
    have hwt_x : wt x = ‖gr x‖ ^ (p - 2) := by
      dsimp only [wt]; rw [hsx, ← Real.rpow_mul hnp.le]; congr 1; ring
    have hpow_x : sq_n x ^ ((p - 2) / 2 - 1) = ‖gr x‖ ^ (p - 2) / ‖gr x‖ ^ 2 := by
      rw [hsx, ← Real.rpow_mul hnp.le, ← Real.rpow_natCast ‖gr x‖ 2, ← Real.rpow_sub hnp]
      congr 1; ring
    rw [show mvfderiv I wt x (gr x) = _ from hc, hds, ← laplaceBeltrami_def, pLaplaceBeltrami_def,
      hwt_x, hpow_x]
    dsimp only [gr]; ring
  have hibp := TauCeti.Manifold.integral_mul_divergence hft
    (HasCompactSupport.of_compactSpace f_t) hX_cd
  rw [generalFlowPLaplaceIntegrand_def, show (∫ x, mPair g p f f_t x ∂dV g) = -∫ x, pLap I p f x *
      f_t x ∂dV g from (by
      rw [metricRiemannianVolume_def]; dsimp only
      rw [show (fun x ↦ pLap I p f x * f_t x) = fun x ↦ f_t x * divergence I (fun z ↦ pVec p
          (gr z)) x from funext fun x ↦ by rw [hdiv_pt x, mul_comm],
        show (fun x ↦ mPair g p f f_t x) = fun x ↦ mvfderiv I f_t x (pVec p (gr x)) from
          funext fun x ↦ by rw [metricPLaplacePair_def]; dsimp only [gr]; rw [← inner_mgradient,
            real_inner_comm], hibp, neg_neg])]; ring

section ParametricGradientContinuityAndVariation
variable [CompactSpace M]

/-- Continuity of `t ↦ generalSmoothEigenvalueFun g p f t` on `s`. -/
theorem continuousOn_generalSmoothEigenvalueFun
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p : ℝ} (hp : 1 < p) {s : Set ℝ} {f f_t : ℝ → M → ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ))
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) :
    ContinuousOn (generalSmoothEigenvalueFun g p f) s := by
  rw [show generalSmoothEigenvalueFun g p f = fun t ↦ ∫ x, mNorm (g t) (f t) x ^ p ∂dV (g t) from
    funext fun t ↦ by rw [generalSmoothEigenvalueFun_def, pLaplaceDirichletEnergy_def]]
  exact continuousOn_integral_metricFamily hg ((continuousOn_metricGradNorm_family
    hg hf.continuousOn_mvfderiv).rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le)

/-- Continuity of `t ↦ generalFlowPLaplaceIntegrand (g t) (h t) p (f t) (f_t t)` on `s`. -/
theorem continuousOn_generalFlowPLaplaceIntegrand
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {p : ℝ} (hp : 1 < p) {s : Set ℝ} {f f_t : ℝ → M → ℝ}
    (hg : Manifold.IsSmoothMetricFlowOn g h s) (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) :
    ContinuousOn (fun t ↦ generalFlowPLaplaceIntegrand (g t) (h t) p (f t) (f_t t)) s := by
  rw [show (fun t ↦ generalFlowPLaplaceIntegrand (g t) (h t) p (f t) (f_t t)) = fun t ↦
      p * (∫ x, mNorm (g t) (f t) x ^ (p - 2) * h t x (mGrad (g t) (f t) x) (mGrad (g t) (f t) x)
        ∂dV (g t)) + p * (∫ x, mPair (g t) p (f t) (f_t t) x ∂dV (g t)) -
        ∫ x, mNorm (g t) (f t) x ^ p * mBilin (g t) (h t) x ∂dV (g t)
    from funext fun t ↦ generalFlowPLaplaceIntegrand_def (g t) (h t) p (f t) (f_t t)]
  exact ((continuousOn_const.mul (continuousOn_integral_metricFamily hg.smooth_g
    (continuousOn_rpow_bilin_metricGrad hp hg.smooth_g h hg.smooth_h hf.continuousOn_mvfderiv))
    ).add (continuousOn_const.mul (continuousOn_integral_metricFamily hg.smooth_g
    (continuousOn_metricPLaplacePair_family hp hg.smooth_g hf.continuousOn_mvfderiv
      hf.continuousOn_mvfderiv_deriv)))).sub (continuousOn_integral_metricFamily
    hg.smooth_g (((continuousOn_metricGradNorm_family hg.smooth_g hf.continuousOn_mvfderiv
    ).rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le).mul
    (contMDiffOn_metricBilinTrace_family hg).continuousOn))

/-- Variational normalization identity (`(\ref{xianz})`, `(\ref{frac7})`, `(\ref{xianzYam})`):
`p \int_M |f|^{p-2} f \partial_t f \, dV_g = \int_M |f|^p \mathrm{tr}_g(h) \, dV_g`. -/
theorem integral_signedPower_mul_timeDeriv_eq
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p : ℝ} (hp : 1 < p)
    {s : Set ℝ} {f f_t : ℝ → M → ℝ} (hg : Manifold.IsSmoothMetricFlowOn g h s)
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) {t : ℝ} (ht : t ∈ interior s) :
    p * (∫ x, signedPower p (f t x) * f_t t x ∂metricRiemannianVolume I M (g t)) =
      ∫ x, |f t x| ^ p * Manifold.metricBilinTrace (g t) (h t) x
        ∂metricRiemannianVolume I M (g t) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have ht' := interior_subset ht
  have hd := hasDerivAt_integral_metricFlow hg (Φ := fun r x ↦ |f r x| ^ p)
    (Φ' := fun r x ↦ p * signedPower p (f r x) * f_t r x) ((hf.continuousOn_val.mono (prod_mono
    interior_subset Subset.rfl)).abs.rpow_const fun _ _ ↦ Or.inr hp0.le) ((continuousOn_const.mul
    ((TauCeti.Manifold.continuous_signedPower hp).comp_continuousOn (hf.continuousOn_val.mono
    (prod_mono interior_subset Subset.rfl)))).mul (hf.continuousOn_deriv.mono (prod_mono
    interior_subset Subset.rfl))) (fun r hr x ↦ hasDerivAt_abs_rpow_comp hp (hf.time_deriv r hr x))
    ht
  have hz := hd.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
    (isOpen_interior.mem_nhds ht) fun τ hτ ↦ hf.norm_lp_eq_one τ (interior_subset hτ)))
  have hi1 := integrable_mul (g t) (((TauCeti.Manifold.continuous_signedPower hp).comp
    (continuous_slice hf.continuousOn_val ht')).const_mul p)
    (continuous_slice hf.continuousOn_deriv ht')
  have hi2 := integrable_mul (g t) ((continuous_slice hf.continuousOn_val ht').abs.rpow_const
    fun _ ↦ Or.inr hp0.le) (continuous_slice (contMDiffOn_metricBilinTrace_family hg).continuousOn
    ht')
  simp only [Function.comp_def, uncurry_apply_pair] at hi1 hi2; rw [integral_sub hi1 hi2] at hz
  have hl : (∫ x, p * signedPower p (f t x) * f_t t x ∂dV (g t)) =
      p * ∫ x, signedPower p (f t x) * f_t t x ∂dV (g t) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  linarith

private lemma hasDerivAt_metricGradNorm_rpow {g : ℝ → RMet}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p : ℝ} (hp : 1 < p)
    {s : Set ℝ} {f f_t : ℝ → M → ℝ} (hg : IsFlow g h s)
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) {t : ℝ} (ht : t ∈ interior s) (x : M) :
    HasDerivAt (fun τ ↦ mNorm (g τ) (f τ) x ^ p)
      (p * mNorm (g t) (f t) x ^ (p - 2) *
        h t x (mGrad (g t) (f t) x) (mGrad (g t) (f t) x) +
        p * mPair (g t) p (f t) (f_t t) x) t := by
  let G (r : ℝ) : E →L[ℝ] E →L[ℝ] ℝ := (g r).toNondegenerateMetric x
  let α (r : ℝ) : E →L[ℝ] ℝ := mvfderiv I (f r) x; let α' : E →L[ℝ] ℝ := mvfderiv I (f_t t) x
  let u (r : ℝ) : E := (G r).inverse (α r); let Q r := mNormSq (g r) (f r) x
  let htx : E →L[ℝ] E →L[ℝ] ℝ := h t x
  have hG : HasDerivAt G ((-2 : ℝ) • htx) t := hasDerivAt_clm_apply₂.mpr fun v w ↦
    (hg.flow t (interior_subset ht) x v w).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (g r).toNondegenerateMetric_apply x v w)
  have hα : HasDerivAt α α' t := hasDerivAt_clm_apply.mpr fun v ↦ hf.mvfderiv_time_deriv t ht x v
  have hud := hG.clm_inverse_apply_of_completeSpace ((g t).toNondegenerateMetric.isInvertible x) hα
  have hueq (r) : (u r : TangentSpace I x) = mGrad (g r) (f r) x := eq_of_forall_inner_eq (g r) x
    fun v ↦ ((g r).toNondegenerateMetric_apply x (u r) v).symm.trans ((congrArg (fun L :
    TangentSpace I x →L[ℝ] ℝ ↦ L v) (((g r).toNondegenerateMetric.isInvertible x
    ).self_apply_inverse (α r))).trans (inner_metricGrad (g r) (f r) x v).symm)
  have hQe (r) : Q r = α r (u r) := metricGradNormSq_eq_inverse (g r) (f r) x
  simp_rw [fun r ↦ show mNorm (g r) (f r) x ^ p = Q r ^ (p / 2) by
    rw [metricGradNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (metricGradNormSq_nonneg _ _ _)]
    congr 1; ring]
  by_cases h0 : u t = 0
  · have hα0 : α t = 0 := by
      have hi := ((g t).toNondegenerateMetric.isInvertible x).self_apply_inverse (α t)
      change (g t).toNondegenerateMetric x (u t : TangentSpace I x) = α t at hi
      have hut : (u t : TangentSpace I x) = (0 : TangentSpace I x) := h0
      rw [hut, map_zero] at hi; exact (show (0 : E →L[ℝ] ℝ) = α t from hi).symm
    have hut0 : mGrad (g t) (f t) x = 0 := (hueq t).symm.trans h0
    have hp0 : mPair (g t) p (f t) (f_t t) x = 0 := by
      rw [metricPLaplacePair_eq_mul_inner, hut0, map_zero, zero_apply, mul_zero]
    rw [show p * mNorm (g t) (f t) x ^ (p - 2) *
          h t x (mGrad (g t) (f t) x) (mGrad (g t) (f t) x) +
        p * mPair (g t) p (f t) (f_t t) x = 0 by
      rw [hut0, hp0, map_zero]; change p * _ * (0 : TangentSpace I x →L[ℝ] ℝ) 0 + p * 0 = 0; simp]
    have hαO : α =O[𝓝 t] fun r ↦ r - t := by simpa only [hα0, sub_zero] using hα.isBigO_sub
    have huO : u =O[𝓝 t] fun r ↦ r - t := by
      change (fun r ↦ (G r).inverse (α r)) =O[𝓝 t] fun r ↦ r - t
      simpa only [show (G t).inverse (α t) = 0 from h0, sub_zero] using hud.isBigO_sub
    have hQαu : Q =O[𝓝 t] fun r ↦ ‖α r‖ * ‖u r‖ :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun r ↦ by
        have hQn : 0 ≤ Q r := metricGradNormSq_nonneg (g r) (f r) x
        rw [one_mul, Real.norm_of_nonneg hQn,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg (α r)) (norm_nonneg (u r)))]
        change Q r ≤ ‖α r‖ * ‖u r‖
        rw [hQe]
        exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ (α r).le_opNorm (u r)))
    have hQO : Q =O[𝓝 t] fun r ↦ ‖r - t‖ ^ 2 :=
      hQαu.trans ((hαO.norm_left.mul huO.norm_left).congr_right fun r ↦ by
        rw [← sq, Real.norm_eq_abs, sq_abs])
    obtain ⟨C, hC⟩ := hQO.bound
    have hQrO : (fun r ↦ Q r ^ (p / 2)) =O[𝓝 t] fun r ↦ ‖r - t‖ ^ p := Asymptotics.IsBigO.of_bound
      (|C| ^ (p / 2)) (by
        filter_upwards [hC] with r hr
        have hQn := metricGradNormSq_nonneg (g r) (f r) x
        rw [Real.norm_of_nonneg hQn, Real.norm_of_nonneg (sq_nonneg _)] at hr
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hQn _), Real.norm_of_nonneg (Real.rpow_nonneg
          (norm_nonneg _) _)]
        refine (Real.rpow_le_rpow hQn (hr.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (sq_nonneg _))) (by positivity : 0 ≤ p / 2)).trans_eq ?_
        rw [Real.mul_rpow (abs_nonneg C) (sq_nonneg _), ← Real.rpow_natCast ‖r - t‖ 2,
          ← Real.rpow_mul (norm_nonneg _)]; congr 3; ring)
    have hlitt : (fun r ↦ ‖r - t‖ ^ p) =o[𝓝 t] fun r ↦ r - t := by
      have hd0 := hasDerivAt_iff_isLittleO.mp ((hasDerivAt_abs_rpow_comp hp ((hasDerivAt_id
        t).sub_const t)).congr_deriv (show p * signedPower p (id t - t) * 1 = 0 by
        simp [signedPower_def]))
      simpa [Real.zero_rpow (zero_lt_one.trans hp).ne', Real.norm_eq_abs] using hd0
    rw [hasDerivAt_iff_isLittleO]; simpa only [show Q t = 0 by rw [hQe, h0, map_zero],
      Real.zero_rpow (by positivity : p / 2 ≠ 0), sub_zero, smul_zero] using
      hQrO.trans_isLittleO hlitt
  · have hQt : 0 < Q t := by
      dsimp only [Q]; rw [← norm_sq_metricGrad, ← hueq t]; exact (g t).pos x _ h0
    refine ((Real.hasDerivAt_rpow_const (x := Q t) (p := p / 2) (Or.inl hQt.ne')).comp t
      ((hα.clm_apply hud).congr_of_eventuallyEq (Eventually.of_forall hQe))).congr_deriv ?_
    have hαi (L : E →L[ℝ] ℝ) : α t ((G t).inverse L) = L (u t) := (hueq t ▸ (inner_metricGrad
      (g t) (f t) x _).symm).trans (((g t).symm x _ _).trans (((g t).toNondegenerateMetric_apply x
      _ _).symm.trans (congrArg (fun K : TangentSpace I x →L[ℝ] ℝ ↦ K (u t))
      (((g t).toNondegenerateMetric.isInvertible x).self_apply_inverse L))))
    have hdeq : α' (u t) + α t ((G t).inverse α' - (G t).inverse (((-2 : ℝ) • htx) (u t))) =
        2 * htx (u t) (u t) + 2 * α' (u t) := by
      rw [map_sub, smul_apply, map_smul, map_smul, hαi α', hαi (htx (u t)), smul_eq_mul]
      change α' (u t) + (α' (u t) - (-2 : ℝ) * htx (u t) (u t)) = _
      ring
    have hα'eq : α' (u t) = (g t).inner x (mGrad (g t) (f t) x) (mGrad (g t) (f_t t) x) :=
      ((congrArg α' (hueq t)).trans (inner_metricGrad (g t) (f_t t) x _).symm).trans
        ((g t).symm x _ _)
    have hgnp : 0 < mNorm (g t) (f t) x := by rw [metricGradNorm_def]; exact Real.sqrt_pos.mpr hQt
    have hpeq : Q t ^ (p / 2 - 1) = mNorm (g t) (f t) x ^ (p - 2) := by
      rw [show Q t = mNorm (g t) (f t) x ^ 2 from (metricGradNorm_sq (g t) (f t) x).symm,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hgnp.le]; congr 1; ring
    have hheq : htx (u t) (u t) = h t x (mGrad (g t) (f t) x) (mGrad (g t) (f t) x) :=
      congr_arg₂ (fun a b ↦ h t x a b) (hueq t) (hueq t)
    rw [hdeq, hpeq, hα'eq, hheq, metricPLaplacePair_eq_mul_inner (g t) p]; ring

/-- Variational time-derivative of `generalSmoothEigenvalueFun` along `\partial_t g = -2h`. -/
theorem hasDerivAt_generalSmoothEigenvalueFun
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p : ℝ} (hp : 1 < p)
    {s : Set ℝ} {f f_t : ℝ → M → ℝ} (hg : Manifold.IsSmoothMetricFlowOn g h s)
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) {t : ℝ} (ht : t ∈ interior s) :
    HasDerivAt (generalSmoothEigenvalueFun g p f)
      (generalFlowPLaplaceIntegrand (g t) (h t) p (f t) (f_t t)) t := by
  have hg_int := hg.mono interior_subset; have hf_int := hf.toInterior
  have hΦc : ContinuousOn (uncurry fun τ x ↦ mNorm (g τ) (f τ) x ^ p) (interior s ×ˢ univ) :=
    (continuousOn_metricGradNorm_family hg_int.smooth_g hf_int.continuousOn_mvfderiv).rpow_const
      fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le
  have h1c := continuousOn_rpow_bilin_metricGrad hp hg_int.smooth_g h hg_int.smooth_h
    hf_int.continuousOn_mvfderiv
  have h2c := continuousOn_metricPLaplacePair_family hp hg_int.smooth_g
    hf_int.continuousOn_mvfderiv hf_int.continuousOn_mvfderiv_deriv
  have hd := hasDerivAt_integral_metricFlow hg (Φ := fun τ x ↦ mNorm (g τ) (f τ) x ^ p)
    (Φ' := fun τ x ↦ p * mNorm (g τ) (f τ) x ^ (p - 2) * h τ x (mGrad (g τ) (f τ) x)
      (mGrad (g τ) (f τ) x) + p * mPair (g τ) p (f τ) (f_t τ) x) hΦc (((h1c.const_mul p).add
      (h2c.const_mul p)).congr fun q _ ↦ by dsimp only [uncurry, Pi.add_apply]; ring)
    (fun r hr x ↦ hasDerivAt_metricGradNorm_rpow hp hg hf hr x) ht
  rw [show generalSmoothEigenvalueFun g p f = fun τ ↦ ∫ x, mNorm (g τ) (f τ) x ^ p ∂dV (g τ) from
    funext fun τ ↦ by rw [generalSmoothEigenvalueFun_def, pLaplaceDirichletEnergy_def]]
  refine hd.congr_deriv ?_
  have hi1 : Integrable (fun x ↦ p * mNorm (g t) (f t) x ^ (p - 2) * h t x (mGrad (g t) (f t) x)
      (mGrad (g t) (f t) x)) (dV (g t)) := integrable_vol (g t) _ (by
    simpa only [mul_assoc] using (continuous_slice h1c ht).const_mul p)
  have hi2 := integrable_vol (g t) _ ((continuous_slice h2c ht).const_mul p)
  have hi3 := integrable_mul (g t) (continuous_slice hΦc ht)
    (continuous_slice (contMDiffOn_metricBilinTrace_family hg_int).continuousOn ht)
  simp only [uncurry_apply_pair] at hi2 hi3; have hsub := integral_sub (hi1.add hi2) hi3
  have hadd := integral_add hi1 hi2; simp only [Pi.add_def] at hsub hadd
  rw [generalFlowPLaplaceIntegrand_def, hsub, hadd, integral_const_mul, show (∫ x, p * mNorm
      (g t) (f t) x ^ (p - 2) * h t x (mGrad (g t) (f t) x) (mGrad (g t) (f t) x) ∂dV (g t)) =
      p * ∫ x, mNorm (g t) (f t) x ^ (p - 2) * h t x (mGrad (g t) (f t) x) (mGrad (g t) (f t) x)
      ∂dV (g t) from (by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))]

/-- **Proposition 7.1** on `[t₁, t₂] ⊆ s`. -/
theorem firstPLaplaceEigenvalue_sub_ge_integral_of_subset
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p : ℝ} (hp : 1 < p)
    {s : Set ℝ} (hg : Manifold.IsSmoothMetricFlowOn g h s) {f f_t : ℝ → M → ℝ}
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hsub : Icc t₁ t₂ ⊆ s) (heig : IsFirstPLaplaceEigenfunction (g t₂) p (f t₂)) :
    firstPLaplaceEigenvalue (g t₁) p +
        ∫ ξ in t₁..t₂, generalFlowPLaplaceIntegrand (g ξ) (h ξ) p (f ξ) (f_t ξ) ≤
      firstPLaplaceEigenvalue (g t₂) p := by
  have hint : Ioo t₁ t₂ ⊆ interior s := by rw [← interior_Icc]; exact interior_mono hsub
  have hint_fn := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht₁₂
    ((continuousOn_generalFlowPLaplaceIntegrand hp hg hf).mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂
    ((continuousOn_generalSmoothEigenvalueFun hp hg.smooth_g hf).mono hsub)
    (fun ξ hξ ↦ hasDerivAt_generalSmoothEigenvalueFun hp hg hf (hint hξ)) hint_fn
  have hge := generalSmoothEigenvalueFun_ge_firstPLaplaceEigenvalue g hp (hf.spatial_c1 t₁
    (hsub ⟨le_rfl, ht₁₂⟩)) (hf.norm_lp_eq_one t₁ (hsub ⟨le_rfl, ht₁₂⟩))
    (hf.signedPower_mean_zero t₁ (hsub ⟨le_rfl, ht₁₂⟩))
  have heq₂ := generalSmoothEigenvalueFun_eq_of_eigenfunction g heig; linarith

/-- **Proposition 7.1** on `[0, T)`. -/
theorem firstPLaplaceEigenvalue_sub_ge_integral_generalFlow
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p T : ℝ} (hp : 1 < p)
    (hg : Manifold.IsSmoothMetricFlowOn g h (Ico 0 T)) {f f_t : ℝ → M → ℝ}
    (hf : IsNormalizedPLaplaceTestFamily g p (Ico 0 T) f f_t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ico 0 T) (ht₂ : t₂ ∈ Ico 0 T) (ht₁₂ : t₁ ≤ t₂)
    (heig : IsFirstPLaplaceEigenfunction (g t₂) p (f t₂)) :
    firstPLaplaceEigenvalue (g t₁) p +
        ∫ ξ in t₁..t₂, generalFlowPLaplaceIntegrand (g ξ) (h ξ) p (f ξ) (f_t ξ) ≤
      firstPLaplaceEigenvalue (g t₂) p :=
  firstPLaplaceEigenvalue_sub_ge_integral_of_subset hp hg hf ht₁₂
    (fun _ hx ↦ ⟨ht₁.1.trans hx.1, hx.2.trans_lt ht₂.2⟩) heig

/-- Pointwise evaluation of `\mathcal{L}` at an eigenfunction slice. -/
theorem generalFlowPLaplaceIntegrand_at_eigenfunction
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p : ℝ} (hp : 1 < p)
    {s : Set ℝ} {f f_t : ℝ → M → ℝ} (hg : Manifold.IsSmoothMetricFlowOn g h s)
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) {t₀ : ℝ} (ht₀ : t₀ ∈ interior s)
    (heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀)) :
    generalFlowPLaplaceIntegrand (g t₀) (h t₀) p (f t₀) (f_t t₀) =
      firstPLaplaceEigenvalue (g t₀) p *
          (∫ x, |f t₀ x| ^ p * Manifold.metricBilinTrace (g t₀) (h t₀) x
            ∂metricRiemannianVolume I M (g t₀)) +
        ∫ x, metricGradNorm (g t₀) (f t₀) x ^ (p - 2) *
            (p * h t₀ x (metricGrad (g t₀) (f t₀) x) (metricGrad (g t₀) (f t₀) x) -
              Manifold.metricBilinTrace (g t₀) (h t₀) x *
                metricGradNormSq (g t₀) (f t₀) x)
          ∂metricRiemannianVolume I M (g t₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have ht₀' := interior_subset ht₀
  have hmid : p * (∫ x, mPair (g t₀) p (f t₀) (f_t t₀) x ∂dV (g t₀)) = firstPLaplaceEigenvalue
      (g t₀) p * ∫ x, |f t₀ x| ^ p * mBilin (g t₀) (h t₀) x ∂dV (g t₀) := by
    rw [heig.integral_metricPLaplacePair_eq hp (hf.spatial_c1_deriv t₀ ht₀'), mul_left_comm,
      integral_signedPower_mul_timeDeriv_eq hp hg hf ht₀]
  have hi1 := integrable_vol (g t₀) _ ((continuous_slice (continuousOn_rpow_bilin_metricGrad hp
    hg.smooth_g h hg.smooth_h hf.continuousOn_mvfderiv) ht₀').const_mul p)
  have hi2 := integrable_mul (g t₀) ((continuous_slice (continuousOn_metricGradNorm_family
    hg.smooth_g hf.continuousOn_mvfderiv) ht₀').rpow_const fun _ ↦ Or.inr hp0.le)
    (continuous_slice (contMDiffOn_metricBilinTrace_family hg).continuousOn ht₀')
  have hdiff := integral_sub hi1 hi2
  rw [generalFlowPLaplaceIntegrand_def, hmid, ← integral_const_mul]
  have hsub : (∫ x, p * (mNorm (g t₀) (f t₀) x ^ (p - 2) * h t₀ x (mGrad (g t₀) (f t₀) x)
        (mGrad (g t₀) (f t₀) x)) ∂dV (g t₀)) - ∫ x, mNorm (g t₀) (f t₀) x ^ p *
        mBilin (g t₀) (h t₀) x ∂dV (g t₀) = ∫ x, mNorm (g t₀) (f t₀) x ^ (p - 2) * (p * h t₀ x
        (mGrad (g t₀) (f t₀) x) (mGrad (g t₀) (f t₀) x) - mBilin (g t₀) (h t₀) x *
        mNormSq (g t₀) (f t₀) x) ∂dV (g t₀) := by
    rw [← hdiff]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [metricGradNorm_rpow_eq_mul_sq (g t₀) hp0 (f t₀) x]; ring)
  linarith

/-- **Lemma 7.3 (`\label{genlemma2}`, eq. `(\ref{dd5mn})`)**: time derivative at an eigenfunction
slice `t₀ \in interior s`. -/
theorem hasDerivAt_generalSmoothEigenvalueFun_at_eigenfunction
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p : ℝ} (hp : 1 < p)
    {s : Set ℝ} {f f_t : ℝ → M → ℝ} (hg : Manifold.IsSmoothMetricFlowOn g h s)
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) {t₀ : ℝ} (ht₀ : t₀ ∈ interior s)
    (heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀)) :
    HasDerivAt (generalSmoothEigenvalueFun g p f)
      (firstPLaplaceEigenvalue (g t₀) p *
          (∫ x, |f t₀ x| ^ p * Manifold.metricBilinTrace (g t₀) (h t₀) x
            ∂metricRiemannianVolume I M (g t₀)) +
        ∫ x, metricGradNorm (g t₀) (f t₀) x ^ (p - 2) *
            (p * h t₀ x (metricGrad (g t₀) (f t₀) x) (metricGrad (g t₀) (f t₀) x) -
              Manifold.metricBilinTrace (g t₀) (h t₀) x *
                metricGradNormSq (g t₀) (f t₀) x)
          ∂metricRiemannianVolume I M (g t₀)) t₀ :=
  (hasDerivAt_generalSmoothEigenvalueFun hp hg hf ht₀).congr_deriv
    (generalFlowPLaplaceIntegrand_at_eigenfunction hp hg hf ht₀ heig)

/-- **Theorem 7.2** — strict monotonicity and a.e. differentiability of
`t \mapsto \lambda_{1,p}(g(t))` on `[0, T)` under `h - (H/p) g \ge -\epsilon g` and
`H > p \epsilon` (`\epsilon \ge 0`). -/
theorem strictMonoOn_and_ae_differentiable_generalFlow
    [I.Boundaryless] [T2Space M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {p T ε : ℝ}
    (hp : 1 < p) (hε : 0 ≤ ε) (hg : Manifold.IsSmoothMetricFlowOn g h (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x),
      -ε * (g t).inner x v v ≤
        h t x v v - (Manifold.metricBilinTrace (g t) (h t) x / p) * (g t).inner x v v)
    (htrace : ∀ t ∈ Ico 0 T, ∀ x : M, p * ε < Manifold.metricBilinTrace (g t) (h t) x) :
    StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ico 0 T),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  by_cases hT : T ≤ 0
  · have hemp : Ico 0 T = ∅ := Ico_eq_empty (not_lt.mpr hT)
    exact ⟨fun _ hx ↦ absurd hx (by rw [hemp]; simp), by rw [hemp, Measure.restrict_empty]; simp⟩
  have hTp : 0 < T := lt_of_not_ge hT; obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hdim : 1 ≤ finrank ℝ E := by
    by_contra h0; have htr0 : mBilin (g 0) (h 0) x₀ = 0 := by
      let b0 := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E)
        (mem_baseSet_trivializationAt _ _ x₀)
      rw [Manifold.metricBilinTrace_def, LinearMap.trace_eq_matrix_trace ℝ b0]
      let _ : IsEmpty (Fin (finrank ℝ E)) := by rw [show finrank ℝ E = 0 by omega]; infer_instance
      exact Matrix.trace_eq_zero_of_isEmpty _
    linarith [htrace 0 ⟨le_rfl, hTp⟩ x₀, mul_nonneg (zero_lt_one.trans hp).le hε]
  have hstrict : StrictMonoOn (fun t ↦ firstPLaplaceEigenvalue (g t) p) (Ico 0 T) := by
    refine strictMonoOn_of_continuousOn_of_forall_left_lt (continuousOn_firstPLaplaceEigenvalue hp
      hdim hg.smooth_g.continuousOn) fun t₀ ht₀ ↦ ?_
    have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
    have ht₀i : t₀ ∈ interior (Ico 0 T) := by rw [interior_Ico]; exact ht₀
    obtain ⟨f₀, hf₀⟩ := exists_isFirstPLaplaceEigenfunction (g t₀) hp hdim
    obtain ⟨f, f_t, hft₀, hfam⟩ := exists_canonical_isNormalizedPLaplaceTestFamily hg hp hf₀
    have heig : IsEig (g t₀) p (f t₀) := hft₀.symm ▸ hf₀
    have hLat : 0 < generalFlowPLaplaceIntegrand (g t₀) (h t₀) p (f t₀) (f_t t₀) := by
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hlp := firstPLaplaceEigenvalue_pos (g t₀) hp hdim
      have hHc := continuous_slice (contMDiffOn_metricBilinTrace_family hg).continuousOn ht₀m
      obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn univ_nonempty hHc.continuousOn
      set m := mBilin (g t₀) (h t₀) ym - p * ε; have hmp : 0 < m := sub_pos.mpr (htrace t₀ ht₀m ym)
      have hfc : Continuous (fun y ↦ |f t₀ y| ^ p) :=
        heig.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le
      have hI1 : p * ε + m ≤ ∫ y, |f t₀ y| ^ p * mBilin (g t₀) (h t₀) y ∂dV (g t₀) := by
        rw [← mul_one (p * ε + m), ← heig.integral_abs_rpow_eq_one, mul_comm, ← integral_mul_const]
        exact integral_mono (integrable_vol (g t₀) _ (hfc.mul continuous_const)) (integrable_mul
          (g t₀) hfc hHc) fun y ↦ mul_le_mul_of_nonneg_left (by
            have hmy : mBilin (g t₀) (h t₀) ym ≤ mBilin (g t₀) (h t₀) y := hym (mem_univ y)
            dsimp only [m] at *; linarith) (Real.rpow_nonneg (abs_nonneg _) p)
      have hgnc := continuous_slice (continuousOn_metricGradNorm_family hg.smooth_g
        hfam.continuousOn_mvfderiv) ht₀m
      have h1c := continuous_slice (continuousOn_rpow_bilin_metricGrad hp hg.smooth_g h hg.smooth_h
        hfam.continuousOn_mvfderiv) ht₀m
      have hI2 : -(p * ε) * firstPLaplaceEigenvalue (g t₀) p ≤ ∫ y, mNorm (g t₀) (f t₀) y ^
          (p - 2) * (p * h t₀ y (mGrad (g t₀) (f t₀) y) (mGrad (g t₀) (f t₀) y) - mBilin (g t₀)
          (h t₀) y * mNormSq (g t₀) (f t₀) y) ∂dV (g t₀) := by
        rw [← heig.pLaplaceDirichletEnergy_eq, pLaplaceDirichletEnergy_def, ← integral_const_mul]
        have hcont_rhs : Continuous (fun y : M ↦ mNorm (g t₀) (f t₀) y ^ (p - 2) *
            (p * h t₀ y (mGrad (g t₀) (f t₀) y) (mGrad (g t₀) (f t₀) y) -
              mBilin (g t₀) (h t₀) y * mNormSq (g t₀) (f t₀) y)) := by
          rw [show (fun y : M ↦ mNorm (g t₀) (f t₀) y ^ (p - 2) *
              (p * h t₀ y (mGrad (g t₀) (f t₀) y) (mGrad (g t₀) (f t₀) y) -
                mBilin (g t₀) (h t₀) y * mNormSq (g t₀) (f t₀) y)) = fun y ↦
              p * (mNorm (g t₀) (f t₀) y ^ (p - 2) *
                h t₀ y (mGrad (g t₀) (f t₀) y) (mGrad (g t₀) (f t₀) y)) -
              mNorm (g t₀) (f t₀) y ^ p * mBilin (g t₀) (h t₀) y from funext fun y ↦ by
            rw [metricGradNorm_rpow_eq_mul_sq (g t₀) hp0 (f t₀) y]
            ring]
          exact (h1c.const_mul p).sub (cont_mul (hgnc.rpow_const fun _ ↦ Or.inr hp0.le) hHc)
        refine integral_mono (integrable_vol (g t₀) _ ((hgnc.rpow_const fun _ ↦ Or.inr
          hp0.le).const_mul _)) (integrable_vol (g t₀) _ hcont_rhs) fun y ↦ ?_
        have hpp := hpinch t₀ ht₀m y (mGrad (g t₀) (f t₀) y); rw [norm_sq_metricGrad] at hpp
        have hmul : -(p * ε) * mNormSq (g t₀) (f t₀) y ≤ p * h t₀ y (mGrad (g t₀) (f t₀) y)
            (mGrad (g t₀) (f t₀) y) - mBilin (g t₀) (h t₀) y * mNormSq (g t₀) (f t₀) y := by
          have hm := mul_le_mul_of_nonneg_left hpp hp0.le; have hdiv : p * (mBilin (g t₀) (h t₀) y
            / p * mNormSq (g t₀) (f t₀) y) = mBilin (g t₀) (h t₀) y * mNormSq (g t₀) (f t₀) y :=
            (by field_simp [hp0.ne']); linarith
        by_cases hn0 : mNorm (g t₀) (f t₀) y = 0
        · rw [hn0, Real.zero_rpow hp0.ne', mul_zero, metricGrad_eq_zero_of_metricGradNorm_eq_zero
            (g t₀) hn0, show mNormSq (g t₀) (f t₀) y = 0 from
              (by rw [← metricGradNorm_sq, hn0, zero_pow two_ne_zero]), map_zero]
          change 0 ≤ 0 ^ (p - 2) * (p * (0 : TangentSpace I y →L[ℝ] ℝ) 0 - _ * 0)
          simp only [zero_apply, mul_zero, sub_zero, le_refl]
        · rw [metricGradNorm_rpow_eq_mul_sq (g t₀) hp0 (f t₀) y, mul_left_comm (-(p * ε))]
          exact mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) _)
      rw [generalFlowPLaplaceIntegrand_at_eigenfunction hp hg hfam ht₀i heig]; nlinarith
    obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.mp
      ((continuousOn_generalFlowPLaplaceIntegrand hp hg hfam t₀ ht₀m).eventually
        (isOpen_Ioi.mem_nhds hLat))
    refine ⟨min δ (t₀ - 0), lt_min hδ (sub_pos.mpr ht₀.1), fun t₁ ht₁ ↦ ?_⟩
    have ht₁m : t₁ ∈ Ico 0 T := ⟨((le_max_left 0 _).trans_lt ht₁.1).le, ht₁.2.trans ht₀.2⟩
    have hip := intervalIntegral.intervalIntegral_pos_of_pos_on
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht₁.2.le
        ((continuousOn_generalFlowPLaplaceIntegrand hp hg hfam).mono
          (Icc_subset_Ico ht₁m.1 ht₀.2))) (fun ξ hξ ↦ hδb ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right 0 _).trans_lt ht₁.1, min_le_left δ (t₀ - 0), hξ.1],
          by linarith [hξ.2]⟩, ⟨ht₁m.1.trans hξ.1.le, hξ.2.trans ht₀.2⟩⟩) ht₁.2
    have hpr := firstPLaplaceEigenvalue_sub_ge_integral_generalFlow hp hg hfam ht₁m ht₀m ht₁.2.le
      heig; linarith
  exact ⟨hstrict, ae_differentiableAt_of_monotoneOn_Ico hstrict.monotoneOn⟩

/-- **Lemma 4.1** — existence of a normalized test family along normalized
Ricci flow. -/
theorem exists_canonical_testFamily_normalizedRicciFlow
    [I.Boundaryless] [T2Space M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hg : Manifold.IsSmoothNormalizedRicciFlowOn g s) {p : ℝ} (hp : 1 < p)
    {t₀ : ℝ} {f₀ : M → ℝ} (hf₀ : IsFirstPLaplaceEigenfunction (g t₀) p f₀) :
    ∃ f f_t : ℝ → M → ℝ, f t₀ = f₀ ∧ IsNormalizedPLaplaceTestFamily g p (interior s) f f_t :=
  exists_canonical_isNormalizedPLaplaceTestFamily
    ((hg.mono interior_subset).isSmoothMetricFlowOn isOpen_interior) hp hf₀

/-- **Lemma 4.1 (`\label{genlemma}`, eq. `(\ref{dd5})`)** — variational derivative along
normalized Ricci flow. -/
theorem hasDerivAt_generalSmoothEigenvalueFun_normalizedRicciFlow
    [I.Boundaryless] [T2Space M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hg : Manifold.IsSmoothNormalizedRicciFlowOn g s) {p : ℝ} (hp : 1 < p)
    {f f_t : ℝ → M → ℝ} (hf : IsNormalizedPLaplaceTestFamily g p (interior s) f f_t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ interior s) (heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀)) :
    let n : ℝ := (finrank ℝ E : ℝ)
    let r : ℝ := Manifold.metricAverageScalarCurvature I M (g t₀)
    HasDerivAt (generalSmoothEigenvalueFun g p f)
      (firstPLaplaceEigenvalue (g t₀) p *
          (∫ x, |f t₀ x| ^ p * metricScalarCurvature (g t₀) x
            ∂metricRiemannianVolume I M (g t₀)) +
        p * (∫ x, metricGradNorm (g t₀) (f t₀) x ^ (p - 2) *
            metricRicciCLM (g t₀) x (metricGrad (g t₀) (f t₀) x) (metricGrad (g t₀) (f t₀) x)
            ∂metricRiemannianVolume I M (g t₀)) -
        ∫ x, metricGradNorm (g t₀) (f t₀) x ^ p * metricScalarCurvature (g t₀) x
          ∂metricRiemannianVolume I M (g t₀) -
        (p / n) * r * firstPLaplaceEigenvalue (g t₀) p) t₀ := by
  intro n r; have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let h t x := mRic (g t) x - (Manifold.metricAverageScalarCurvature I M (g t) / n) • (g t).inner x
  have hg_mf := (hg.mono interior_subset).isSmoothMetricFlowOn isOpen_interior
  refine (hasDerivAt_generalSmoothEigenvalueFun_at_eigenfunction hp hg_mf hf
    (by rwa [interior_interior]) heig).congr_deriv ?_
  have htr (x) : mBilin (g t₀) (h t₀) x = mScal (g t₀) x - r := by
    change mBilin (g t₀) (mRic (g t₀) - fun y ↦ (r / n) • (g t₀).inner y) x = _
    rw [Manifold.metricBilinTrace_sub, Manifold.metricBilinTrace_ricciCLM,
      Manifold.metricBilinTrace_smul_inner, mul_div_cancel₀ _ hn_ne]
  have hfc : Continuous (fun x ↦ |f t₀ x| ^ p) :=
    heig.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hRc : Continuous (fun x ↦ mScal (g t₀) x) := continuous_slice
    (contMDiffOn_metricScalarCurvature_family isOpen_interior
      (hg.mono interior_subset).smooth).continuousOn ht₀
  have hterm1 : (∫ x, |f t₀ x| ^ p * mBilin (g t₀) (h t₀) x ∂dV (g t₀)) =
      (∫ x, |f t₀ x| ^ p * mScal (g t₀) x ∂dV (g t₀)) - r := by
    have hs1 := integral_sub (integrable_mul (g t₀) hfc hRc) (integrable_vol (g t₀) _
      (hfc.mul_const r))
    rw [show (fun x ↦ |f t₀ x| ^ p * mBilin (g t₀) (h t₀) x) = fun x ↦ |f t₀ x| ^ p *
        mScal (g t₀) x - |f t₀ x| ^ p * r from funext fun x ↦ by rw [htr x]; ring,
      hs1, integral_mul_const, heig.integral_abs_rpow_eq_one, one_mul]
  have hgnp : Continuous (fun x ↦ mNorm (g t₀) (f t₀) x ^ p) := (continuous_slice
    (continuousOn_metricGradNorm_family hg_mf.smooth_g hf.continuousOn_mvfderiv) ht₀).rpow_const
    fun _ ↦ Or.inr hp0.le
  have hric := integrable_vol (g t₀) _ ((continuous_slice (continuousOn_rpow_bilin_metricGrad hp
    hg_mf.smooth_g (fun t ↦ mRic (g t)) (contMDiffOn_metricRicciCLM_family isOpen_interior
    (hg.mono interior_subset).smooth) hf.continuousOn_mvfderiv) ht₀).const_mul p)
  have hscal := integrable_mul (g t₀) hgnp hRc
  have hrem := integrable_vol (g t₀) _ (hgnp.const_mul ((1 - p / n) * r))
  have hadd := integral_add (hric.sub hscal) hrem; have hsub := integral_sub hric hscal
  simp only [Pi.sub_def] at hadd
  have hterm2 : (∫ x, mNorm (g t₀) (f t₀) x ^ (p - 2) * (p * h t₀ x (mGrad (g t₀) (f t₀) x)
        (mGrad (g t₀) (f t₀) x) - mBilin (g t₀) (h t₀) x * mNormSq (g t₀) (f t₀) x) ∂dV (g t₀)) =
      p * (∫ x, mNorm (g t₀) (f t₀) x ^ (p - 2) * mRic (g t₀) x (mGrad (g t₀) (f t₀) x)
        (mGrad (g t₀) (f t₀) x) ∂dV (g t₀)) - (∫ x, mNorm (g t₀) (f t₀) x ^ p *
        mScal (g t₀) x ∂dV (g t₀)) + (1 - p / n) * r * firstPLaplaceEigenvalue (g t₀) p := by
    rw [show (fun x ↦ mNorm (g t₀) (f t₀) x ^ (p - 2) * (p * h t₀ x (mGrad (g t₀) (f t₀) x)
          (mGrad (g t₀) (f t₀) x) - mBilin (g t₀) (h t₀) x * mNormSq (g t₀) (f t₀) x)) =
        fun x ↦ (p * (mNorm (g t₀) (f t₀) x ^ (p - 2) * mRic (g t₀) x (mGrad (g t₀) (f t₀) x)
          (mGrad (g t₀) (f t₀) x)) - mNorm (g t₀) (f t₀) x ^ p * mScal (g t₀) x) +
          (1 - p / n) * r * mNorm (g t₀) (f t₀) x ^ p from funext fun x ↦ by
        have hh : h t₀ x (mGrad (g t₀) (f t₀) x) (mGrad (g t₀) (f t₀) x) = mRic (g t₀) x
            (mGrad (g t₀) (f t₀) x) (mGrad (g t₀) (f t₀) x) - (r / n) * mNormSq (g t₀) (f t₀) x :=
          by dsimp only [h, r]; simp only [sub_apply, smul_apply, smul_eq_mul, norm_sq_metricGrad]
        rw [hh, htr x, metricGradNorm_rpow_eq_mul_sq (g t₀) hp0 (f t₀) x]; ring, hadd, hsub,
      integral_const_mul, integral_const_mul, ← pLaplaceDirichletEnergy_def,
      heig.pLaplaceDirichletEnergy_eq]
  rw [hterm1, hterm2]; ring

/-- **Lemma 4.1 (`\label{genlemma}`, eq. `(\ref{kkdd5})`)** — closed `2`-surface
specialization. -/
theorem hasDerivAt_generalSmoothEigenvalueFun_normalizedRicciFlow_surface
    [I.Boundaryless] [T2Space M] (hdim : finrank ℝ E = 2)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hg : Manifold.IsSmoothNormalizedRicciFlowOn g s) {p : ℝ} (hp : 1 < p)
    {f f_t : ℝ → M → ℝ} (hf : IsNormalizedPLaplaceTestFamily g p (interior s) f f_t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ interior s) (heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀)) :
    let r : ℝ := Manifold.metricAverageScalarCurvature I M (g t₀)
    HasDerivAt (generalSmoothEigenvalueFun g p f)
      (firstPLaplaceEigenvalue (g t₀) p *
          (∫ x, |f t₀ x| ^ p * metricScalarCurvature (g t₀) x
            ∂metricRiemannianVolume I M (g t₀)) +
        (p / 2 - 1) *
          (∫ x, metricGradNorm (g t₀) (f t₀) x ^ p * metricScalarCurvature (g t₀) x
            ∂metricRiemannianVolume I M (g t₀)) -
        (p / 2) * r * firstPLaplaceEigenvalue (g t₀) p) t₀ := by
  intro r; have hp0 : 0 < p := zero_lt_one.trans hp
  refine (hasDerivAt_generalSmoothEigenvalueFun_normalizedRicciFlow
    (by omega : 1 ≤ finrank ℝ E) hg hp hf ht₀ heig).congr_deriv ?_
  simp_rw [show ∀ x : M, mNorm (g t₀) (f t₀) x ^ (p - 2) * mRic (g t₀) x (mGrad (g t₀) (f t₀) x)
      (mGrad (g t₀) (f t₀) x) = (1 / 2 : ℝ) * (mNorm (g t₀) (f t₀) x ^ p * mScal (g t₀) x) from
    fun x ↦ by
      rw [PaperLib.Manifold.metricRicciCLM_eq_half_scalarCurvature_mul_inner_of_finrank_two hdim
        (g t₀) x, norm_sq_metricGrad, metricGradNorm_rpow_eq_mul_sq (g t₀) hp0 (f t₀) x]; ring,
    integral_const_mul, show (finrank ℝ E : ℝ) = 2 by rw [hdim]; norm_num]; ring

end ParametricGradientContinuityAndVariation
end GeneralFlowVariationalCalculus
end FlowEngine
end Papers.arxiv_0912_4775
end
