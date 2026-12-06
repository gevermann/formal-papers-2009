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
public import Papers.arxiv_0912_4775.Continuity
public import Papers.arxiv_0912_4775.MonotonicityCalculus
public import Papers.arxiv_0912_4775.NormalizedRicciSurface
public import Papers.arxiv_0912_4775.UnnormalizedRicciFlow
public import Papers.arxiv_0912_4775.UnnormalizedRicciPinching
public import TauCeti.Geometry.Sphere.Connected

import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum
import PaperLib.Geometry.GeometricFlow.SurfaceRicciFlow
import PaperLib.Geometry.GeometricFlowsMinMax.TensorMaximum
import PaperLib.Geometry.Riemannian.EikonalDescent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Normalized–Unnormalized Ricci Flow Transfer (`arXiv:0912.4775`, §5.1 & §5.3)

Formalization of the normalized–unnormalized reparametrization theorems of Section 5.1 and
Corollary 5.5 of Jia-Yong Wu, Er-Min Wang, and Yu Zheng, *First eigenvalue of the `p`-Laplace
operator along the Ricci flow* (`arXiv:0912.4775`):

* **Full-interval `[0, T)` differentiability upgrades** (`T10b_ae_differentiable_full_Ico`,
  `norma1_ae_differentiable_full_Ico`, `T103aa_ae_differentiable_full_Ico`): re-anchoring Riccati
  weights at arbitrary interior times extends almost-everywhere differentiability in Theorems 4.2,
  4.3, and Corollary 4.4 from `[0, T')` to the full existence interval `[0, T)`.
* **Theorem 5.1 (`\label{T100b}`, `main.tex:1229–1279`)**: almost-everywhere differentiability of
  `τ ↦ firstPLaplaceEigenvalue (g₀ τ) p` on `[0, ∞)` along normalized Ricci flow on closed
  manifolds in all four curvature regimes (`T100b_ae_differentiable_of_T101a`,
  `T100b_ae_differentiable_of_T101a_zero`, `T100b_ae_differentiable_of_T10b`,
  `T100b_ae_differentiable_of_norma1`, `T100b_ae_differentiable_of_T103aa`), proved under standard
  Lean axioms.
* **Corollary 5.5 (`\label{T103ab}`, `main.tex:1620–1630`)**: unconditional almost-everywhere
  differentiability of `t ↦ firstPLaplaceEigenvalue (g t) p` on `[0, T)` along any unnormalized
  Ricci flow on a closed connected `2`-surface (`finrank ℝ E = 2`, `1 < p`).
* **Concrete non-vacuity witnesses** on `S³`
  (`stationarySphereThreeNormalizedRicciFlow_T100b_witness`) and `S²`
  (`shrinkingSphereTwoRicciFlow_T103ab_witness`).
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold
  MeasureTheory Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Interval Manifold RealInnerProductSpace

/-! ### 1. Full-Interval `[0, T)` Differentiability & Theorem 5.1 -/

section NormalizedTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "mkBil" => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
local notation "mRic" => metricRicciCLM
local notation "mScal" => metricScalarCurvature

private lemma finrank_pos_of_scalarCurvature_ne_zero (gm : RMet) {x₀ : M}
    (hne : mScal gm x₀ ≠ 0) : 1 ≤ finrank ℝ E := by
  by_contra hlt
  have h0 : finrank ℝ (TangentSpace I x₀) = 0 := by rw [finrank_tangentSpace]; omega
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x₀)
  have _ : IsEmpty (Fin (finrank ℝ (TangentSpace I x₀))) := by rw [h0]; infer_instance
  have hzero : mScal gm x₀ = 0 := by
    rw [metricScalarCurvature_eq_scalarCurvature gm (fun _ _ _ ↦ rfl) x₀,
      (leviCivitaConnection I M).scalarCurvature_eq_sum x₀ b]
    simp
  exact hne hzero

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma contMDiffOn_shift_open {g : ℝ → RMet} {U : Set ℝ} {a b : ℝ}
    (hsub : Ico a b ⊆ U)
    (hsm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g (a + q.1)).inner q.2)) (Ico 0 (b - a) ×ˢ Set.univ) :=
  hsm.comp (((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd).contMDiffOn fun q hq ↦ by
      rcases hq.1 with ⟨hq1, hq2⟩
      dsimp only [Function.comp_apply, id_eq]
      exact ⟨hsub ⟨by linarith, by linarith⟩, mem_univ q.2⟩

private lemma isSmoothRicciFlowOn_shift_open {g : ℝ → RMet} {U : Set ℝ} {a b : ℝ}
    (hsub : Ico a b ⊆ U) (hg : IsSmoothRicciFlowOn g U) :
    IsSmoothRicciFlowOn (fun τ ↦ g (a + τ)) (Ico 0 (b - a)) where
  smooth := contMDiffOn_shift_open hsub hg.smooth
  flow τ hτ x v w := by
    rcases hτ with ⟨hτ1, hτ2⟩
    have hfl := hg.flow (a + τ) (hsub ⟨by linarith, by linarith⟩) x v w
    exact (hfl.comp τ ((hasDerivAt_id τ).const_add a)).congr_deriv (by ring)

private lemma isSmoothRicciFlowOn_shift {g : ℝ → RMet} {c T : ℝ} (hc : 0 ≤ c)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T)) :
    IsSmoothRicciFlowOn (fun τ ↦ g (c + τ)) (Ico 0 (T - c)) :=
  isSmoothRicciFlowOn_shift_open (U := Ico 0 T) (a := c) (b := T)
    (fun _ ht ↦ by rcases ht with ⟨ht1, ht2⟩; exact ⟨by linarith, by linarith⟩) hg

private lemma isSmoothNormalizedRicciFlowOn_shift_open [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] {g : ℝ → RMet} {U : Set ℝ} {a b : ℝ} (hsub : Ico a b ⊆ U)
    (hg : IsSmoothNormalizedRicciFlowOn g U) :
    IsSmoothNormalizedRicciFlowOn (fun τ ↦ g (a + τ)) (Ico 0 (b - a)) where
  smooth := contMDiffOn_shift_open hsub hg.smooth
  flow τ hτ x v w := by
    rcases hτ with ⟨hτ1, hτ2⟩
    have hfl := hg.flow (a + τ) (hsub ⟨by linarith, by linarith⟩) x v w
    exact (hfl.comp τ ((hasDerivAt_id τ).const_add a)).congr_deriv (by ring)

private lemma ae_differentiableAt_shift_pullback {f : ℝ → ℝ} {c d : ℝ}
    (hae : ∀ᵐ τ ∂(volume.restrict (Ico 0 d)), DifferentiableAt ℝ (fun u ↦ f (c + u)) τ) :
    ∀ᵐ t ∂(volume.restrict (Ioo c (c + d))), DifferentiableAt ℝ f t := by
  let φ : ℝ → ℝ := fun t ↦ t - c
  have himg : φ '' Ioo c (c + d) = Ioo 0 d := by
    ext τ; refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hτ; exact ⟨c + τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by dsimp [φ]; ring⟩
  have hcomp := ae_differentiableAt_comp_of_strictMono_deriv_pos_Ico
    (f := fun u ↦ f (c + u)) (φ := φ) (φ' := fun _ ↦ 1) (a := c) (b := c + d)
    (fun t _ ↦ (hasDerivAt_id t).sub_const c) continuousOn_const (fun _ _ ↦ zero_lt_one)
    (by rw [himg]; exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hae)
  refine (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hcomp).mono fun t ht ↦ ?_
  exact (show ((fun u ↦ f (c + u)) ∘ φ) = f from funext fun u ↦ by
    dsimp only [Function.comp_apply, φ]; rw [add_sub_cancel]) ▸ ht

private lemma ae_differentiableAt_of_open_image {f t : ℝ → ℝ} {T₀ : ℝ}
    (hJ_open : IsOpen (t '' Ioo 0 T₀))
    (hJ_bdd : BddAbove (t '' Ico 0 T₀) → t '' Ioo 0 T₀ = Ioo 0 (sSup (t '' Ico 0 T₀)))
    (hJ_unbdd : ¬ BddAbove (t '' Ico 0 T₀) → t '' Ioo 0 T₀ = Ioi 0)
    (hloc : ∀ a b : ℝ, a < b → Ico a b ⊆ t '' Ioo 0 T₀ →
      ∀ᵐ u ∂(volume.restrict (Ico 0 (b - a))), DifferentiableAt ℝ (fun w ↦ f (a + w)) u) :
    ∀ᵐ s ∂(volume.restrict (t '' Ioo 0 T₀)), DifferentiableAt ℝ f s := by
  have hball : ∀ s₀ ∈ t '' Ioo 0 T₀, ∃ a b : ℝ, s₀ ∈ Ioo a b ∧ Ioo a b ⊆ t '' Ioo 0 T₀ ∧
      ∀ᵐ s ∂(volume.restrict (Ioo a b)), DifferentiableAt ℝ f s := fun s₀ hs₀ ↦ by
    obtain ⟨r, hr, hsub_ball⟩ := Metric.isOpen_iff.mp hJ_open s₀ hs₀
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hsub_cc : Ico (s₀ - δ) (s₀ + δ) ⊆ t '' Ioo 0 T₀ := fun u hu ↦ hsub_ball <| by
      rcases hu with ⟨hu1, hu2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [δ] at hu1 hu2
      constructor <;> linarith
    have hae := ae_differentiableAt_shift_pullback (c := s₀ - δ) (d := 2 * δ)
      (by simpa [show s₀ + δ - (s₀ - δ) = 2 * δ by ring] using
        hloc (s₀ - δ) (s₀ + δ) (by linarith) hsub_cc)
    refine ⟨s₀ - δ, s₀ + δ, ⟨by linarith, by linarith⟩, Ioo_subset_Ico_self.trans hsub_cc, ?_⟩
    simpa [show s₀ - δ + 2 * δ = s₀ + δ by ring] using hae
  by_cases hbdd : BddAbove (t '' Ico 0 T₀)
  · rw [hJ_bdd hbdd] at hball ⊢
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self
      (ae_differentiableAt_Ico_of_locally_Ioo hball)
  · rw [hJ_unbdd hbdd] at hball ⊢
    refine ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
      (ae_differentiableAt_Ici_of_forall_Ico fun K _ ↦
        ae_differentiableAt_Ico_of_locally_Ioo fun s₀ hs₀ ↦ ?_)
    obtain ⟨a, b, hs₀_ab, _, hae_ab⟩ := hball s₀ hs₀.1
    exact ⟨max a 0, min b K, ⟨max_lt hs₀_ab.1 hs₀.1, lt_min hs₀_ab.2 hs₀.2⟩,
      fun u hu ↦ ⟨(le_max_right a 0).trans_lt hu.1, hu.2.trans_le (min_le_right b K)⟩,
      ae_restrict_of_ae_restrict_of_subset (s := Ioo (max a 0) (min b K)) (t := Ioo a b)
        (fun u hu ↦ ⟨(le_max_left a 0).trans_lt hu.1, hu.2.trans_le (min_le_left b K)⟩) hae_ab⟩

private lemma hasDerivAt_integral_scale [I.Boundaryless] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] {T₀ κ : ℝ} (hT₀ : 0 < T₀) {g : ℝ → RMet}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2)) (Ico 0 T₀ ×ˢ Set.univ)) :
    let c : ℝ → ℝ := fun τ ↦
      Real.exp (κ * ∫ s in (0 : ℝ)..τ, metricAverageScalarCurvature I M (g s))
    let t : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, c s
    ContinuousOn c (Ico 0 T₀) ∧
      (∀ τ ∈ Ioo 0 T₀, DifferentiableAt ℝ c τ ∧ HasDerivAt t (c τ) τ) := by
  intro c t
  have hr_cont : ContinuousOn (fun s ↦ metricAverageScalarCurvature I M (g s)) (Ico 0 T₀) :=
    continuousOn_metricAverageScalarCurvature_Ico hT₀ hg
  have hr_int : ∀ b ∈ Ico 0 T₀,
      IntervalIntegrable (fun s ↦ metricAverageScalarCurvature I M (g s)) volume 0 b :=
    fun b hb ↦ (hr_cont.mono (by rw [Set.uIcc_of_le hb.1]; exact Icc_subset_Ico_right hb.2)
      ).intervalIntegrable
  have hI_deriv : ∀ τ ∈ Ioo 0 T₀,
      HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, metricAverageScalarCurvature I M (g s))
        (metricAverageScalarCurvature I M (g τ)) τ := fun τ hτ ↦
    intervalIntegral.integral_hasDerivAt_right (hr_int τ (Ioo_subset_Ico_self hτ))
      ⟨Ioo 0 T₀, isOpen_Ioo.mem_nhds hτ,
        (hr_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hr_cont.continuousWithinAt (Ioo_subset_Ico_self hτ)).continuousAt
        (Ico_mem_nhds hτ.1 hτ.2))
  have hI_cont : ContinuousOn
      (fun u ↦ ∫ s in (0 : ℝ)..u, metricAverageScalarCurvature I M (g s)) (Ico 0 T₀) :=
    fun τ hτ ↦ by
      rcases eq_or_lt_of_le hτ.1 with rfl | hpos
      · have hsub : Icc (0 : ℝ) (T₀ / 2) ⊆ Ico 0 T₀ := Icc_subset_Ico_right (half_lt_self hT₀)
        have hci := intervalIntegral.continuousOn_primitive_interval
          (μ := volume) (a := (0 : ℝ)) (b := T₀ / 2) (by
            rw [Set.uIcc_of_le (half_pos hT₀).le]; exact (hr_cont.mono hsub).integrableOn_Icc)
        have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) (T₀ / 2) := by
          rw [Set.uIcc_of_le (half_pos hT₀).le]; exact left_mem_Icc.mpr (half_pos hT₀).le
        have hnh : Set.uIcc (0 : ℝ) (T₀ / 2) ∈ 𝓝[Ico 0 T₀] 0 :=
          mem_nhdsWithin.mpr ⟨Iio (T₀ / 2), isOpen_Iio, half_pos hT₀, fun x hx ↦ by
            rw [Set.uIcc_of_le (half_pos hT₀).le]; exact ⟨hx.2.1, hx.1.le⟩⟩
        exact (hci 0 h0).mono_of_mem_nhdsWithin hnh
      · exact (hI_deriv τ ⟨hpos, hτ.2⟩).continuousAt.continuousWithinAt
  have hc_cont : ContinuousOn c (Ico 0 T₀) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont)
  have hc_int : ∀ b ∈ Ico 0 T₀, IntervalIntegrable c volume 0 b := fun b hb ↦
    (hc_cont.mono (by rw [Set.uIcc_of_le hb.1]; exact Icc_subset_Ico_right hb.2)).intervalIntegrable
  refine ⟨hc_cont, fun τ hτ ↦ ⟨(((hI_deriv τ hτ).const_mul κ).exp).differentiableAt, ?_⟩⟩
  exact intervalIntegral.integral_hasDerivAt_right (hc_int τ (Ioo_subset_Ico_self hτ))
    ⟨Ioo 0 T₀, isOpen_Ioo.mem_nhds hτ,
      (hc_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo⟩
    ((hc_cont.continuousWithinAt (Ioo_subset_Ico_self hτ)).continuousAt
      (Ico_mem_nhds hτ.1 hτ.2))

private lemma ae_Ico_of_ae_Ioo {P : ℝ → Prop} {a b : ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Ioo a b)), P t) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), P t := by
  rw [ae_iff] at h ⊢
  have hsub : {t | ¬ P t} ∩ Ico a b ⊆ ({a} : Set ℝ) ∪ ({t | ¬ P t} ∩ Ioo a b) := fun t ht ↦
    (eq_or_lt_of_le ht.2.1).imp (fun h0 ↦ h0.symm) fun hlt ↦ ⟨ht.1, hlt, ht.2.2⟩
  rw [Measure.restrict_apply' measurableSet_Ico]
  rw [Measure.restrict_apply' measurableSet_Ioo] at h
  exact measure_mono_null hsub (measure_union_null (measure_singleton a) h)

private lemma rescale_pinch_diff (gm : RMet) {c : ℝ} (hc : 0 < c) (p : ℝ) (x : M)
    (v : TangentSpace I x) :
    mRic (gm.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x v v -
      (mScal (gm.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x / p) *
        (gm.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).inner x v v =
      mRic gm x v v - (mScal gm x / p) * gm.inner x v v := by
  rw [metricRicciCLM_rescale_const gm hc x, metricScalarCurvature_rescale_const gm hc x,
    ContMDiffRiemannianMetric.rescale_inner]
  have hcancel : (c⁻¹ * mScal gm x / p) * (c * gm.inner x v v) =
      (c⁻¹ * c) * ((mScal gm x / p) * gm.inner x v v) := by ring
  rw [hcancel, inv_mul_cancel₀ hc.ne', one_mul]

/-- Full-interval upgrade of **Theorem 4.2**: `t ↦ firstPLaplaceEigenvalue (g t) p`
is differentiable almost everywhere on the entire existence interval `[0, T)`. -/
theorem T10b_ae_differentiable_full_Ico
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → RMet} {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hρ₀ : 0 < ⨅ x : M, mScal (g 0) x)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < mRic (g t) x v v - (mScal (g t) x / p) * (g t).inner x v v) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 T)),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  by_cases hT : T ≤ 0
  · rw [Ico_eq_empty (not_lt.mpr hT), Measure.restrict_empty]; simp
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hbdd0 : BddBelow (Set.range fun x : M ↦ mScal (g 0) x) :=
    (isCompact_range (contMDiff_metricScalarCurvature_slice (g 0)).continuous).bddBelow
  have hR0_pos : ∀ x : M, 0 < mScal (g 0) x := fun x ↦ lt_of_lt_of_le hρ₀ (ciInf_le hbdd0 x)
  have hdim : 1 ≤ finrank ℝ E := finrank_pos_of_scalarCurvature_ne_zero (g 0) (hR0_pos x₀).ne'
  let n : ℝ := (finrank ℝ E : ℝ)
  let a : ℝ := max (1 / n) (n / p ^ 2)
  have ha_pos : 0 < a := lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hdim)) (le_max_left _ _)
  refine ae_differentiableAt_Ico_of_locally_Ioo fun t₀ ht₀ ↦ ?_
  have hR_cont : ContinuousOn (fun q : ℝ × M ↦ mScal (g q.1) q.2)
      (Icc 0 ((t₀ + T) / 2) ×ˢ Set.univ) :=
    continuousOn_metricScalarCurvature_Icc (by linarith [ht₀.1]) (by linarith [ht₀.2]) hg.smooth
  obtain ⟨qmax, _, hqmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(0, x₀), ⟨⟨le_rfl, by linarith [ht₀.1, ht₀.2]⟩, mem_univ x₀⟩⟩ hR_cont
  let M_R : ℝ := max (mScal (g qmax.1) qmax.2) 1
  have hM_pos : 0 < M_R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L : ℝ := 1 / (2 * a * M_R)
  have hL_pos : 0 < L := div_pos zero_lt_one (by positivity)
  let δ : ℝ := min (t₀ / 2) (min ((T - t₀) / 2) (L / 2))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos ht₀.1) (lt_min (half_pos (sub_pos.mpr ht₀.2)) (half_pos hL_pos))
  let c : ℝ := t₀ - δ
  have hc_pos : 0 < c := by
    dsimp [c]; linarith [min_le_left (t₀ / 2) (min ((T - t₀) / 2) (L / 2)), ht₀.1]
  have hc_lt : c < t₀ := by dsimp [c]; linarith
  have hc_T : c < T := hc_lt.trans ht₀.2
  let g_c : ℝ → RMet := fun τ ↦ g (c + τ)
  have hg_c : IsSmoothRicciFlowOn g_c (Ico 0 (T - c)) := isSmoothRicciFlowOn_shift hc_pos.le hg
  have hRc_pos : ∀ x : M, 0 < mScal (g_c 0) x := fun x ↦ by
    dsimp only [g_c]; rw [add_zero]
    exact lt_of_lt_of_le hρ₀
      (hg.scalarCurvature_ge_of_lower_bound_on_Ico hc_pos.le hc_T
        (fun y ↦ ciInf_le hbdd0 y) c ⟨hc_pos.le, le_rfl⟩ x)
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn ⟨x₀, mem_univ x₀⟩
    (contMDiff_metricScalarCurvature_slice (g_c 0)).continuous.continuousOn
  have hρc_pos : 0 < ⨅ x : M, mScal (g_c 0) x :=
    lt_of_lt_of_le (hRc_pos xmin) (le_ciInf fun x ↦ hxmin (mem_univ x))
  let ρ_c : ℝ := ⨅ x : M, mScal (g_c 0) x
  have hρc_le : ρ_c ≤ M_R := le_trans (ciInf_le
      (isCompact_range (contMDiff_metricScalarCurvature_slice (g_c 0)).continuous).bddBelow x₀) (by
    dsimp only [g_c]; rw [add_zero]
    exact (hqmax (show (c, x₀) ∈ Icc 0 ((t₀ + T) / 2) ×ˢ Set.univ from
      ⟨⟨hc_pos.le, by linarith [hc_lt, ht₀.2]⟩, mem_univ x₀⟩)).trans (le_max_left _ _))
  let T_c' : ℝ := min (1 / (2 * a * ρ_c)) (T - c)
  have hδ_lt : δ < T_c' := by
    refine lt_min ?_ ?_
    · have hle1 : δ ≤ L / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hle2 : L ≤ 1 / (2 * a * ρ_c) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hρc_le (by positivity))
      linarith
    · have hle1 : δ ≤ (T - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp [c]; linarith [sub_pos.mpr ht₀.2]
  have hae_c := T10b_ae_differentiable_Ico hp hg_c hρc_pos fun τ hτ x v hv ↦ by
    rcases hτ with ⟨hτ1, hτ2⟩
    exact hpinch (c + τ) ⟨by linarith [hc_pos], by linarith⟩ x v hv
  exact ⟨c, c + T_c', ⟨hc_lt, by dsimp [c]; linarith⟩,
    fun t ht ↦ ⟨hc_pos.trans ht.1,
      ht.2.trans_le (by linarith [min_le_right (1 / (2 * a * ρ_c)) (T - c)])⟩,
    ae_differentiableAt_shift_pullback hae_c⟩

/-- Full-interval upgrade of **Theorem 4.3**: on a closed connected manifold of
dimension `n ≥ 1`, `t ↦ firstPLaplaceEigenvalue (g t) p` is differentiable almost everywhere on the
entire existence interval `[0, T)`. -/
theorem norma1_ae_differentiable_full_Ico
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hn : 1 ≤ finrank ℝ E) {g : ℝ → RMet} {p T : ℝ} (hp : 1 < p)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic (g t) x v v ∧ mRic (g t) x v v < (mScal (g t) x / p) * (g t).inner x v v) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 T)),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  by_cases hT : T ≤ 0
  · rw [Ico_eq_empty (not_lt.mpr hT), Measure.restrict_empty]; simp
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hp0 : 0 < p := zero_lt_one.trans hp
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  refine ae_differentiableAt_Ico_of_locally_Ioo fun t₀ ht₀ ↦ ?_
  have hR_cont : ContinuousOn (fun q : ℝ × M ↦ mScal (g q.1) q.2)
      (Icc 0 ((t₀ + T) / 2) ×ˢ Set.univ) :=
    continuousOn_metricScalarCurvature_Icc (by linarith [ht₀.1]) (by linarith [ht₀.2]) hg.smooth
  obtain ⟨qmax, _, hqmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(0, x₀), ⟨⟨le_rfl, by linarith [ht₀.1, ht₀.2]⟩, mem_univ x₀⟩⟩ hR_cont
  let M_R : ℝ := max (mScal (g qmax.1) qmax.2) 1
  have hM_pos : 0 < M_R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L : ℝ := p ^ 2 / (2 * n * M_R)
  have hL_pos : 0 < L := div_pos (sq_pos_of_pos hp0) (by positivity)
  let δ : ℝ := min (t₀ / 2) (min ((T - t₀) / 2) (L / 2))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos ht₀.1) (lt_min (half_pos (sub_pos.mpr ht₀.2)) (half_pos hL_pos))
  let c : ℝ := t₀ - δ
  have hc_pos : 0 < c := by
    dsimp [c]; linarith [min_le_left (t₀ / 2) (min ((T - t₀) / 2) (L / 2)), ht₀.1]
  have hc_lt : c < t₀ := by dsimp [c]; linarith
  have hc_T : c < T := hc_lt.trans ht₀.2
  let g_c : ℝ → RMet := fun τ ↦ g (c + τ)
  have hg_c : IsSmoothRicciFlowOn g_c (Ico 0 (T - c)) := isSmoothRicciFlowOn_shift hc_pos.le hg
  have hRc_pos : 0 < mScal (g_c 0) x₀ := by
    dsimp only [g_c]; rw [add_zero]
    exact (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hn (g c) hp0
      (hpinch c ⟨hc_pos.le, hc_T⟩ x₀)).1
  let σ_c : ℝ := ⨆ x : M, mScal (g_c 0) x
  have hσc_pos : 0 < σ_c := lt_of_lt_of_le hRc_pos (le_ciSup
    (isCompact_range (contMDiff_metricScalarCurvature_slice (g_c 0)).continuous).bddAbove x₀)
  have hσc_le : σ_c ≤ M_R := ciSup_le fun y ↦ by
    dsimp only [g_c]; rw [add_zero]
    exact (hqmax (show (c, y) ∈ Icc 0 ((t₀ + T) / 2) ×ˢ Set.univ from
      ⟨⟨hc_pos.le, by linarith [hc_lt, ht₀.2]⟩, mem_univ y⟩)).trans (le_max_left _ _)
  let T_c' : ℝ := min (p ^ 2 / (2 * n * σ_c)) (T - c)
  have hδ_lt : δ < T_c' := by
    refine lt_min ?_ ?_
    · have hle1 : δ ≤ L / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hle2 : L ≤ p ^ 2 / (2 * n * σ_c) :=
        div_le_div_of_nonneg_left (sq_nonneg p) (by positivity)
          (mul_le_mul_of_nonneg_left hσc_le (by positivity))
      linarith
    · have hle1 : δ ≤ (T - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp [c]; linarith [sub_pos.mpr ht₀.2]
  have hae_c := norma1_ae_differentiable_Ico hp hg_c fun τ hτ x v hv ↦ by
    rcases hτ with ⟨hτ1, hτ2⟩
    exact hpinch (c + τ) ⟨by linarith [hc_pos], by linarith⟩ x v hv
  exact ⟨c, c + T_c', ⟨hc_lt, by dsimp [c]; linarith⟩,
    fun t ht ↦ ⟨hc_pos.trans ht.1,
      ht.2.trans_le (by linarith [min_le_right (p ^ 2 / (2 * n * σ_c)) (T - c)])⟩,
    ae_differentiableAt_shift_pullback hae_c⟩

/-- Full-interval upgrade of **Corollary 4.4**: on a closed connected
`3`-manifold (`1 < p < 3`), initial strict pinching `0 ≤ Ric(0) < (R(0) / p) g(0)` implies
almost-everywhere differentiability of `t ↦ firstPLaplaceEigenvalue (g t) p` on all of `[0, T)`. -/
theorem T103aa_ae_differentiable_full_Ico
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : finrank ℝ E = 3) {g : ℝ → RMet} {p T : ℝ} (hp : 1 < p) (hp3 : p < 3)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic (g 0) x v v ∧ mRic (g 0) x v v < (mScal (g 0) x / p) * (g 0).inner x v v) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 T)),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t :=
  norma1_ae_differentiable_full_Ico (by omega) hp hg
    (ricciFlow_pinch_preserved_dim_three hdim hp hp3 hg hpinch0)

private lemma ae_differentiableAt_normalizedRicci_of_reparam_Ico
    [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hn : 1 ≤ finrank ℝ E) {g₀ : ℝ → RMet} {p T₀ : ℝ} (hT₀ : 0 < T₀)
    (hg₀ : IsSmoothNormalizedRicciFlowOn g₀ (Ico 0 T₀))
    (hloc :
      let c₀ := reparamNormalizedScale I M g₀
      let t := reparamNormalizedTime I M g₀
      let J := t '' Ioo 0 T₀
      let τ_inv := Function.invFunOn t (Ico 0 T₀)
      let g : ℝ → RMet := fun s ↦ (g₀ (τ_inv s)).rescale (fun _ ↦ c₀ (τ_inv s)) contMDiff_const
        (fun _ ↦ reparamNormalizedScale_pos g₀ _)
      ∀ a b : ℝ, a < b → Ico a b ⊆ J →
        ∀ᵐ u ∂(volume.restrict (Ico 0 (b - a))),
          DifferentiableAt ℝ (fun w ↦ firstPLaplaceEigenvalue (g (a + w)) p) u) :
    ∀ᵐ τ ∂(volume.restrict (Ico 0 T₀)),
      DifferentiableAt ℝ (fun u ↦ firstPLaplaceEigenvalue (g₀ u) p) τ := by
  obtain ⟨hJ_open, hJ_bdd, hJ_unbdd, _, _, _, _, _, _, _, _, _, hg_rescale, _⟩ :=
    hg₀.exists_ricciFlow_reparam_on_Ico hn hT₀
  obtain ⟨hc₀_cont, hc₀_deriv⟩ :=
    hasDerivAt_integral_scale hT₀ (κ := -(2 / (finrank ℝ E : ℝ))) hg₀.smooth
  let c₀ := reparamNormalizedScale I M g₀
  let t := reparamNormalizedTime I M g₀
  let τ_inv := Function.invFunOn t (Ico 0 T₀)
  let g : ℝ → RMet := fun s ↦ (g₀ (τ_inv s)).rescale (fun _ ↦ c₀ (τ_inv s)) contMDiff_const
    (fun _ ↦ reparamNormalizedScale_pos g₀ _)
  have hc₀_eq : ∀ u, c₀ u =
      Real.exp (-(2 / (finrank ℝ E : ℝ)) * ∫ s in (0 : ℝ)..u,
        metricAverageScalarCurvature I M (g₀ s)) := fun u ↦ reparamNormalizedScale_def g₀ u
  have ht_eq : ∀ u, t u = ∫ s in (0 : ℝ)..u, c₀ s := fun u ↦ reparamNormalizedTime_def g₀ u
  have hae_J : ∀ᵐ s ∂(volume.restrict (t '' Ioo 0 T₀)),
      DifferentiableAt ℝ (fun w ↦ firstPLaplaceEigenvalue (g w) p) s :=
    ae_differentiableAt_of_open_image hJ_open hJ_bdd hJ_unbdd hloc
  have hae_comp : ∀ᵐ τ ∂(volume.restrict (Ico 0 T₀)),
      DifferentiableAt ℝ ((fun w ↦ firstPLaplaceEigenvalue (g w) p) ∘ t) τ :=
    ae_differentiableAt_comp_of_strictMono_deriv_pos_Ico
      (fun τ hτ ↦ by simpa only [← hc₀_eq, ← ht_eq] using (hc₀_deriv τ hτ).2)
      (by simpa only [← hc₀_eq] using hc₀_cont.mono Ioo_subset_Ico_self)
      (fun τ _ ↦ reparamNormalizedScale_pos g₀ τ) hae_J
  refine ae_Ico_of_ae_Ioo ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
    Ioo_subset_Ico_self hae_comp)] with τ hτ_imp hτ
  have hc_diff : DifferentiableAt ℝ c₀ τ := by simpa only [← hc₀_eq] using (hc₀_deriv τ hτ).1
  have hc_pos : 0 < c₀ τ := reparamNormalizedScale_pos g₀ τ
  have hw_diff : DifferentiableAt ℝ (fun u ↦ ((c₀ u)⁻¹) ^ (-p / 2)) τ :=
    (hc_diff.inv hc_pos.ne').rpow_const (Or.inl (inv_ne_zero hc_pos.ne'))
  have hprod := hw_diff.mul (hτ_imp hτ)
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu
  change firstPLaplaceEigenvalue (g₀ u) p =
    ((c₀ u)⁻¹) ^ (-p / 2) * firstPLaplaceEigenvalue (g (t u)) p
  rw [hg_rescale u (Ioo_subset_Ico_self hu),
    firstPLaplaceEigenvalue_rescale_const (g (t u)) (inv_pos.mpr (reparamNormalizedScale_pos g₀ u))]

omit [T2Space M] in
private lemma exists_small_time_gt_lower_bound [CompactSpace M]
    {F : ℝ → M → ℝ} {τ m : ℝ} (hτ : 0 < τ)
    (hF_cont : ContinuousOn (uncurry F) (Icc 0 τ ×ˢ Set.univ))
    (h0 : ∀ y : M, m < F 0 y) :
    ∃ τ₁ ∈ Ioo 0 τ, ∀ y : M, m < F τ₁ y := by
  let Z : Set (ℝ × M) := (Icc 0 τ ×ˢ Set.univ) ∩ {q | F q.1 q.2 ≤ m}
  by_cases hZ : Z.Nonempty
  · let S : Set (ℝ × M) := Icc 0 τ ×ˢ Set.univ
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
    have hZ_eq : Z = Subtype.val '' {q : S | F q.1.1 q.1.2 ≤ m} := by
      ext q; simp [Z, S, and_comm]
    have hZ_comp : IsCompact Z := by
      rw [hZ_eq]
      exact (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hF_cont)
        continuous_const).isCompact.image continuous_subtype_val
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (hZ_comp.image continuous_fst).exists_isMinOn (hZ.image _) continuousOn_id
    obtain ⟨⟨u₀', y₀⟩, ⟨⟨hu₀_cc, _⟩, hFu₀⟩, rfl⟩ := hu₀_mem
    have hu₀_pos : 0 < u₀' := lt_of_le_of_ne hu₀_cc.1 fun h0_eq ↦
      not_lt_of_ge hFu₀ (h0_eq ▸ h0 y₀)
    refine ⟨u₀' / 2, ⟨half_pos hu₀_pos, by linarith [hu₀_cc.2]⟩, fun y ↦ ?_⟩
    by_contra hle; push Not at hle
    have hmin := hu₀_min ⟨(u₀' / 2, y), ⟨⟨⟨(half_pos hu₀_pos).le, by linarith [hu₀_cc.2]⟩,
      mem_univ y⟩, hle⟩, rfl⟩
    change u₀' ≤ u₀' / 2 at hmin; linarith
  · refine ⟨τ / 2, ⟨half_pos hτ, half_lt_self hτ⟩, fun y ↦ ?_⟩
    by_contra hle; push Not at hle
    exact hZ ⟨(τ / 2, y), ⟨⟨(half_pos hτ).le, (half_lt_self hτ).le⟩, mem_univ y⟩, hle⟩

private lemma continuousOn_reparamNormalizedScale_Ico
    [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g₀ : ℝ → RMet} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hg₀_Ico : IsSmoothNormalizedRicciFlowOn g₀ (Ico 0 T₀)) :
    ContinuousOn (reparamNormalizedScale I M g₀) (Ico 0 T₀) := by
  obtain ⟨hc₀_cont, _⟩ :=
    hasDerivAt_integral_scale hT₀ (κ := -(2 / (finrank ℝ E : ℝ))) hg₀_Ico.smooth
  simpa only [← fun u ↦ reparamNormalizedScale_def g₀ u] using hc₀_cont

private lemma reparamRicci_scalarCurvature_ge_on_image
    [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hn : 1 ≤ finrank ℝ E) {g₀ : ℝ → RMet} {T₀ m : ℝ} (hT₀ : 0 < T₀)
    (hg₀_Ico : IsSmoothNormalizedRicciFlowOn g₀ (Ico 0 T₀))
    (hm0 : ∀ y : M, m ≤ mScal (g₀ 0) y) :
    let c₀ := reparamNormalizedScale I M g₀
    let t := reparamNormalizedTime I M g₀
    let τ_inv := Function.invFunOn t (Ico 0 T₀)
    let g : ℝ → RMet := fun s ↦ (g₀ (τ_inv s)).rescale (fun _ ↦ c₀ (τ_inv s)) contMDiff_const
      (fun _ ↦ reparamNormalizedScale_pos g₀ _)
    ∀ s ∈ t '' Ioo 0 T₀, ∀ x : M, m ≤ mScal (g s) x := by
  intro c₀ t τ_inv g
  obtain ⟨hJ_open, _, _, ht_mono, ht_cont, _, _, _, _, hleft, _, _, _, hg_flow⟩ :=
    hg₀_Ico.exists_ricciFlow_reparam_on_Ico hn hT₀
  have hc₀_cont' := continuousOn_reparamNormalizedScale_Ico hT₀ hg₀_Ico
  rintro _ ⟨τ, hτ, rfl⟩ x
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hc_fst : ContinuousOn (fun q : ℝ × M ↦ c₀ q.1) (Icc 0 τ ×ˢ Set.univ) :=
    hc₀_cont'.comp continuousOn_fst fun q hq ↦ ⟨hq.1.1, lt_of_le_of_lt hq.1.2 hτ.2⟩
  have hF_cont : ContinuousOn (uncurry fun u y ↦ (c₀ u)⁻¹ * mScal (g₀ u) y)
      (Icc 0 τ ×ˢ Set.univ) :=
    (hc_fst.inv₀ fun q _ ↦ (reparamNormalizedScale_pos g₀ q.1).ne').mul
      (continuousOn_metricScalarCurvature_Icc hτ.1.le hτ.2 hg₀_Ico.smooth)
  obtain ⟨τ₁, hτ₁, hgt₁⟩ := exists_small_time_gt_lower_bound (m := m - δ) hτ.1 hF_cont fun y ↦ by
    rw [show c₀ 0 = 1 from reparamNormalizedScale_zero g₀, inv_one, one_mul]
    linarith [hm0 y]
  have ht_le : t τ₁ ≤ t τ := (ht_mono (Ioo_subset_Ico_self ⟨hτ₁.1, hτ₁.2.trans hτ.2⟩)
    (Ioo_subset_Ico_self hτ) hτ₁.2).le
  have hsub_J : Icc (t τ₁) (t τ) ⊆ t '' Ioo 0 T₀ := fun s hs ↦ by
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hτ₁.2.le
      (ht_cont.mono fun u hu ↦ ⟨(lt_of_lt_of_le hτ₁.1 hu.1).le, lt_of_le_of_lt hu.2 hτ.2⟩) hs
    exact ⟨u, ⟨lt_of_lt_of_le hτ₁.1 hu.1, lt_of_le_of_lt hu.2 hτ.2⟩, rfl⟩
  have hinit₁ : ∀ y : M, m - δ ≤ mScal (g (t τ₁)) y := fun y ↦ by
    change m - δ ≤ mScal ((g₀ (τ_inv (t τ₁))).rescale _ _ _) y
    have hτ₁_eq : τ_inv (t τ₁) = τ₁ :=
      hleft τ₁ (Ioo_subset_Ico_self ⟨hτ₁.1, hτ₁.2.trans hτ.2⟩)
    rw [hτ₁_eq, metricScalarCurvature_rescale_const (g₀ τ₁) (reparamNormalizedScale_pos g₀ τ₁) y]
    exact (hgt₁ y).le
  have hge := hg_flow.scalarCurvature_ge_of_lower_bound hJ_open ht_le hsub_J hinit₁
    (t τ) (right_mem_Icc.mpr ht_le) x
  linarith

/-- **Theorem 5.1(a) (`\label{T100b}`, `main.tex:1229–1279`, curvature regime of Theorem 1.1
`\label{T101a}`)**: along a global normalized Ricci flow `g₀` on `[0, ∞)` on a closed connected
manifold, if the curvature assumptions of Theorem 1.1 hold on the corresponding unnormalized Ricci
flow (`-ε c₀(τ) g₀(τ) ≤ Ric(g₀ τ) - (R(g₀ τ) / p) g₀(τ)`, `R(g₀ 0) ≥ p ε`, `R(g₀ 0) ≢ p ε`),
then `τ ↦ firstPLaplaceEigenvalue (g₀ τ) p` is differentiable almost everywhere on `[0, ∞)`. -/
theorem T100b_ae_differentiable_of_T101a
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g₀ : ℝ → RMet} {p ε : ℝ} (hp : 1 < p) (hε : 0 ≤ ε)
    (hg₀ : IsSmoothNormalizedRicciFlowOn g₀ (Ici 0))
    (hpinch : ∀ τ ∈ Ici (0 : ℝ), ∀ (x : M) (v : TangentSpace I x),
      -ε * reparamNormalizedScale I M g₀ τ * (g₀ τ).inner x v v ≤
        mRic (g₀ τ) x v v - (mScal (g₀ τ) x / p) * (g₀ τ).inner x v v)
    (hR0 : ∀ x : M, p * ε ≤ mScal (g₀ 0) x)
    (hRne : ∃ x₀ : M, p * ε < mScal (g₀ 0) x₀) :
    ∀ᵐ τ ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (fun u ↦ firstPLaplaceEigenvalue (g₀ u) p) τ := by
  have hp_nn : 0 ≤ p := (zero_lt_one.trans hp).le
  have hn : 1 ≤ finrank ℝ E := by
    obtain ⟨x₀, hx₀⟩ := hRne
    exact finrank_pos_of_scalarCurvature_ne_zero (g₀ 0) (by linarith [mul_nonneg hp_nn hε])
  refine ae_differentiableAt_Ici_of_forall_Ico fun T₀ hT₀ ↦ ?_
  have hg₀_Ico : IsSmoothNormalizedRicciFlowOn g₀ (Ico 0 T₀) := hg₀.mono Ico_subset_Ici_self
  obtain ⟨_, _, _, ht_mono, ht_cont, _, _, _, _, hleft, _, _, _, hg_flow⟩ :=
    hg₀_Ico.exists_ricciFlow_reparam_on_Ico hn hT₀
  have hc₀_cont' := continuousOn_reparamNormalizedScale_Ico hT₀ hg₀_Ico
  let c₀ := reparamNormalizedScale I M g₀
  let t := reparamNormalizedTime I M g₀
  let J := t '' Ioo 0 T₀
  let τ_inv := Function.invFunOn t (Ico 0 T₀)
  let g : ℝ → RMet := fun s ↦ (g₀ (τ_inv s)).rescale (fun _ ↦ c₀ (τ_inv s)) contMDiff_const
    (fun _ ↦ reparamNormalizedScale_pos g₀ _)
  have hR_ge_J : ∀ s ∈ J, ∀ x : M, p * ε ≤ mScal (g s) x :=
    reparamRicci_scalarCurvature_ge_on_image hn hT₀ hg₀_Ico hR0
  have hR_gt_J : ∀ s ∈ J, ∀ x : M, p * ε < mScal (g s) x := by
    rintro _ ⟨τ, hτ, rfl⟩ x
    obtain ⟨x₀, hx₀⟩ := hRne
    let fx₀ : ℝ → ℝ := fun u ↦ (c₀ u)⁻¹ * mScal (g₀ u) x₀
    have hcont_x₀ : ContinuousWithinAt fx₀ (Icc 0 τ) 0 :=
      ((((hc₀_cont'.mono (Icc_subset_Ico_right hτ.2)).inv₀ fun u _ ↦
          (reparamNormalizedScale_pos g₀ u).ne').mul
        ((continuousOn_metricScalarCurvature_Icc hτ.1.le hτ.2 hg₀_Ico.smooth).comp
          (continuous_id.prodMk continuous_const).continuousOn fun u hu ↦ ⟨hu, mem_univ x₀⟩))
        0 (left_mem_Icc.mpr hτ.1.le))
    have hfx₀_0 : fx₀ 0 = mScal (g₀ 0) x₀ := by
      dsimp only [fx₀]
      rw [show c₀ 0 = 1 from reparamNormalizedScale_zero g₀, inv_one, one_mul]
    let δ₀ : ℝ := (mScal (g₀ 0) x₀ - p * ε) / 2
    have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_x₀ δ₀ hδ₀
    let τ₁ : ℝ := min (r / 2) (τ / 2)
    have hτ₁ : τ₁ ∈ Ioo 0 τ := ⟨lt_min (half_pos hr_pos) (half_pos hτ.1),
      (min_le_right _ _).trans_lt (half_lt_self hτ.1)⟩
    have hx₀_gt : p * ε < mScal (g (t τ₁)) x₀ := by
      have hdist := hr_ball (x := τ₁) ⟨hτ₁.1.le, hτ₁.2.le⟩ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ₁.1]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
      rw [Real.dist_eq, hfx₀_0, abs_lt] at hdist
      have hτ₁_eq : τ_inv (t τ₁) = τ₁ :=
        hleft τ₁ (Ioo_subset_Ico_self ⟨hτ₁.1, hτ₁.2.trans hτ.2⟩)
      change p * ε < mScal ((g₀ (τ_inv (t τ₁))).rescale _ _ _) x₀
      rw [hτ₁_eq, metricScalarCurvature_rescale_const (g₀ τ₁) (reparamNormalizedScale_pos g₀ τ₁) x₀]
      change p * ε < fx₀ τ₁
      dsimp [δ₀] at hdist; linarith [hdist.1]
    let τ₂ : ℝ := (τ + T₀) / 2
    have hτ₂ : τ₂ ∈ Ioo 0 T₀ := ⟨by dsimp [τ₂]; linarith [hτ.1, hτ.2],
      by dsimp [τ₂]; linarith [hτ.2]⟩
    have ht₁_lt : t τ₁ < t τ :=
      ht_mono (Ioo_subset_Ico_self ⟨hτ₁.1, hτ₁.2.trans hτ.2⟩) (Ioo_subset_Ico_self hτ) hτ₁.2
    have ht_lt₂ : t τ < t τ₂ :=
      ht_mono (Ioo_subset_Ico_self hτ) (Ioo_subset_Ico_self hτ₂) (by dsimp [τ₂]; linarith [hτ.2])
    have hτ₁₂ : τ₁ ≤ τ₂ := (hτ₁.2.trans (by dsimp [τ₂]; linarith [hτ.2])).le
    have hsub_co : Ico (t τ₁) (t τ₂) ⊆ J := fun s hs ↦ by
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hτ₁₂
        (ht_cont.mono fun u hu ↦ ⟨(lt_of_lt_of_le hτ₁.1 hu.1).le, lt_of_le_of_lt hu.2 hτ₂.2⟩)
        ⟨hs.1, hs.2.le⟩
      exact ⟨u, ⟨lt_of_lt_of_le hτ₁.1 hu.1, lt_of_le_of_lt hu.2 hτ₂.2⟩, rfl⟩
    have hge₁ : ∀ y : M, p * ε ≤ mScal (g (t τ₁ + 0)) y := fun y ↦ by
      rw [add_zero]
      exact hR_ge_J (t τ₁) ⟨τ₁, ⟨hτ₁.1, hτ₁.2.trans hτ.2⟩, rfl⟩ y
    have hpos := ricciFlow_scalarCurvature_gt_of_ge_and_ne_Ioo hn hp_nn hε
      (isSmoothRicciFlowOn_shift_open (a := t τ₁) (b := t τ₂) hsub_co hg_flow) hge₁
      ⟨x₀, by rw [add_zero]; exact hx₀_gt⟩
      (t τ - t τ₁) ⟨sub_pos.mpr ht₁_lt, sub_lt_sub_right ht_lt₂ _⟩ x
    simpa only [add_sub_cancel] using hpos
  have hpinch_J : ∀ s ∈ J, ∀ (x : M) (v : TangentSpace I x),
      -ε * (g s).inner x v v ≤ mRic (g s) x v v - (mScal (g s) x / p) * (g s).inner x v v := by
    intro s hs x v
    have hτ_mem : τ_inv s ∈ Ici (0 : ℝ) := by
      rcases hs with ⟨u, hu, rfl⟩
      have hu_eq : τ_inv (t u) = u := hleft u (Ioo_subset_Ico_self hu)
      rw [hu_eq]; exact hu.1.le
    dsimp only [g]
    rw [rescale_pinch_diff (g₀ (τ_inv s)) (reparamNormalizedScale_pos g₀ _) p x v,
      ContMDiffRiemannianMetric.rescale_inner]
    simpa only [mul_assoc] using hpinch (τ_inv s) hτ_mem x v
  refine ae_differentiableAt_normalizedRicci_of_reparam_Ico hn hT₀ hg₀_Ico
    fun a b hab hsub ↦ ?_
  obtain ⟨x₀, _⟩ := hRne
  refine (firstPLaplaceEigenvalue_ricciFlow_strictMonoOn_and_ae_differentiable hp hε
    (isSmoothRicciFlowOn_shift_open (a := a) (b := b) hsub hg_flow)
    (fun w hw x v ↦ ?_)
    (fun y ↦ by rw [add_zero]; exact (hR_gt_J a (hsub ⟨le_rfl, hab⟩) y).le)
    ⟨x₀, by rw [add_zero]; exact hR_gt_J a (hsub ⟨le_rfl, hab⟩) x₀⟩).2
  rcases hw with ⟨hw1, hw2⟩
  exact hpinch_J (a + w) (hsub ⟨by linarith, by linarith⟩) x v

/-- Scale-invariant `ε = 0` specialization of **Theorem 5.1(a)**: if
`0 ≤ Ric(g₀ τ) - (R(g₀ τ) / p) g₀(τ)` on `[0, ∞)` with `R(g₀ 0) ≥ 0` and `R(g₀ 0) ≢ 0`, then
`τ ↦ firstPLaplaceEigenvalue (g₀ τ) p` is differentiable almost everywhere on `[0, ∞)`. -/
theorem T100b_ae_differentiable_of_T101a_zero
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g₀ : ℝ → RMet} {p : ℝ} (hp : 1 < p) (hg₀ : IsSmoothNormalizedRicciFlowOn g₀ (Ici 0))
    (hpinch : ∀ τ ∈ Ici (0 : ℝ), ∀ (x : M) (v : TangentSpace I x),
      0 ≤ mRic (g₀ τ) x v v - (mScal (g₀ τ) x / p) * (g₀ τ).inner x v v)
    (hR0 : ∀ x : M, 0 ≤ mScal (g₀ 0) x) (hRne : ∃ x₀ : M, 0 < mScal (g₀ 0) x₀) :
    ∀ᵐ τ ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (fun u ↦ firstPLaplaceEigenvalue (g₀ u) p) τ :=
  T100b_ae_differentiable_of_T101a (ε := 0) hp le_rfl hg₀
    (fun τ hτ x v ↦ by simpa using hpinch τ hτ x v)
    (fun x ↦ by simpa using hR0 x) (let ⟨x₀, hx₀⟩ := hRne; ⟨x₀, by simpa using hx₀⟩)

/-- **Theorem 5.1(b) (`\label{T100b}`, `main.tex:1229–1279`, curvature regime of Theorem 4.2
`\label{T10b}`)**: along a global normalized Ricci flow `g₀` on `[0, ∞)` on a closed connected
manifold, if `0 < ⨅ x, R(g₀ 0, x)` and `0 < Ric(g₀ τ) - (R(g₀ τ) / p) g₀(τ)` on `[0, ∞)`, then
`τ ↦ firstPLaplaceEigenvalue (g₀ τ) p` is differentiable almost everywhere on `[0, ∞)`. -/
theorem T100b_ae_differentiable_of_T10b
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g₀ : ℝ → RMet} {p : ℝ} (hp : 1 < p) (hg₀ : IsSmoothNormalizedRicciFlowOn g₀ (Ici 0))
    (hρ₀ : 0 < ⨅ x : M, mScal (g₀ 0) x)
    (hpinch : ∀ τ ∈ Ici (0 : ℝ), ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < mRic (g₀ τ) x v v - (mScal (g₀ τ) x / p) * (g₀ τ).inner x v v) :
    ∀ᵐ τ ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (fun u ↦ firstPLaplaceEigenvalue (g₀ u) p) τ := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hbdd0 : BddBelow (Set.range fun x : M ↦ mScal (g₀ 0) x) :=
    (isCompact_range (contMDiff_metricScalarCurvature_slice (g₀ 0)).continuous).bddBelow
  have hn : 1 ≤ finrank ℝ E :=
    finrank_pos_of_scalarCurvature_ne_zero (g₀ 0)
      (lt_of_lt_of_le hρ₀ (ciInf_le hbdd0 x₀)).ne'
  refine ae_differentiableAt_Ici_of_forall_Ico fun T₀ hT₀ ↦ ?_
  have hg₀_Ico : IsSmoothNormalizedRicciFlowOn g₀ (Ico 0 T₀) := hg₀.mono Ico_subset_Ici_self
  have hreparam := hg₀_Ico.exists_ricciFlow_reparam_on_Ico hn hT₀
  have hleft := hreparam.2.2.2.2.2.2.2.2.2.1
  have hg_flow := hreparam.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR_ge_J := reparamRicci_scalarCurvature_ge_on_image hn hT₀ hg₀_Ico fun y ↦ ciInf_le hbdd0 y
  refine ae_differentiableAt_normalizedRicci_of_reparam_Ico hn hT₀ hg₀_Ico fun a b hab hsub ↦ ?_
  refine T10b_ae_differentiable_full_Ico hp
    (isSmoothRicciFlowOn_shift_open (a := a) (b := b) hsub hg_flow)
    (by
      rw [add_zero]
      exact lt_of_lt_of_le hρ₀ (le_ciInf (hR_ge_J a (hsub ⟨le_rfl, hab⟩))))
    fun w hw x v hv ↦ ?_
  rcases hw with ⟨hw1, hw2⟩
  obtain ⟨u, hu, hEq⟩ := @hsub (a + w) ⟨by linarith, by linarith⟩
  change 0 < mRic ((g₀ (invFunOn _ _ (a + w))).rescale _ _ _) x v v - _
  rw [← hEq, rescale_pinch_diff _ (reparamNormalizedScale_pos g₀ _) p x v,
    hleft u (Ioo_subset_Ico_self hu)]
  exact hpinch u hu.1.le x v hv

/-- **Theorem 5.1(c) (`\label{T100b}`, `main.tex:1229–1279`, curvature regime of Theorem 4.3
`\label{norma1}`)**: along a global normalized Ricci flow `g₀` on `[0, ∞)` on a closed connected
manifold of dimension `n ≥ 1`, if `0 ≤ Ric(g₀ τ) < (R(g₀ τ) / p) g₀(τ)` on `[0, ∞)`, then
`τ ↦ firstPLaplaceEigenvalue (g₀ τ) p` is differentiable almost everywhere on `[0, ∞)`. -/
theorem T100b_ae_differentiable_of_norma1
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hn : 1 ≤ finrank ℝ E) {g₀ : ℝ → RMet} {p : ℝ} (hp : 1 < p)
    (hg₀ : IsSmoothNormalizedRicciFlowOn g₀ (Ici 0))
    (hpinch : ∀ τ ∈ Ici (0 : ℝ), ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic (g₀ τ) x v v ∧ mRic (g₀ τ) x v v < (mScal (g₀ τ) x / p) * (g₀ τ).inner x v v) :
    ∀ᵐ τ ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (fun u ↦ firstPLaplaceEigenvalue (g₀ u) p) τ := by
  refine ae_differentiableAt_Ici_of_forall_Ico fun T₀ hT₀ ↦ ?_
  have hg₀_Ico : IsSmoothNormalizedRicciFlowOn g₀ (Ico 0 T₀) := hg₀.mono Ico_subset_Ici_self
  obtain ⟨_, _, _, _, _, _, _, _, _, hleft, _, _, _, hg_flow⟩ :=
    hg₀_Ico.exists_ricciFlow_reparam_on_Ico hn hT₀
  refine ae_differentiableAt_normalizedRicci_of_reparam_Ico hn hT₀ hg₀_Ico fun a b _ hsub ↦ ?_
  refine norma1_ae_differentiable_full_Ico hn hp
    (isSmoothRicciFlowOn_shift_open (a := a) (b := b) hsub hg_flow)
    fun w hw x v hv ↦ ?_
  rcases hw with ⟨hw1, hw2⟩
  obtain ⟨u, hu, hEq⟩ := @hsub (a + w) ⟨by linarith, by linarith⟩
  have h_u := hpinch u hu.1.le x v hv
  have hu_inv : invFunOn (reparamNormalizedTime I M g₀) (Ico 0 T₀) (a + w) = u := by
    rw [← hEq]; exact hleft u (Ioo_subset_Ico_self hu)
  let gm := (g₀ (invFunOn (reparamNormalizedTime I M g₀) (Ico 0 T₀) (a + w))).rescale
    (fun _ ↦ reparamNormalizedScale I M g₀
      (invFunOn (reparamNormalizedTime I M g₀) (Ico 0 T₀) (a + w)))
    contMDiff_const (fun _ ↦ reparamNormalizedScale_pos g₀ _)
  change 0 ≤ mRic gm x v v ∧ mRic gm x v v < (mScal gm x / p) * gm.inner x v v
  have hRic_eq : mRic gm x = mRic (g₀ u) x := by
    dsimp only [gm]; rw [hu_inv]
    exact metricRicciCLM_rescale_const (g₀ u) (reparamNormalizedScale_pos g₀ u) x
  have hdiff : mRic gm x v v - (mScal gm x / p) * gm.inner x v v =
      mRic (g₀ u) x v v - (mScal (g₀ u) x / p) * (g₀ u).inner x v v := by
    dsimp only [gm]; rw [hu_inv]
    exact rescale_pinch_diff (g₀ u) (reparamNormalizedScale_pos g₀ u) p x v
  rw [hRic_eq] at hdiff ⊢
  exact ⟨h_u.1, by linarith [h_u.2, hdiff]⟩

private lemma exists_uniform_pinch_constant_three [CompactSpace M] [ConnectedSpace M]
    (hdim : finrank ℝ E = 3) (g0 : RMet) {p : ℝ} (hp : 1 < p) (hp3 : p < 3)
    (hpinch0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic g0 x v v ∧ mRic g0 x v v < (mScal g0 x / p) * g0.inner x v v) :
    ∃ γ : ℝ, 1 / 3 ≤ γ ∧ γ < 1 / p ∧
      ∀ (x : M) (v : TangentSpace I x), mRic g0 x v v ≤ γ * mScal g0 x * g0.inner x v v := by
  have hn : 1 ≤ finrank ℝ E := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hR0_pos : ∀ x : M, 0 < mScal g0 x := fun x ↦
    (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hn g0 hp0 (hpinch0 x)).1
  let S : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun _ x ↦ (mScal g0 x / p) • g0.inner x - mRic g0 x
  have hS_cont : ContinuousOn (fun q : ℝ × M ↦ mkBil q.2 (S q.1 q.2)) ({0} ×ˢ Set.univ) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g0.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g0
    have hR_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ mScal g0 y / p) :=
      ((leviCivitaConnection I M).contMDiff_scalarCurvature.congr fun y ↦
        metricScalarCurvature_eq_scalarCurvature g0 (fun _ _ _ ↦ rfl) y).div_const p
    have hRic_sm : CMDiff ∞ (bilinTensorSection I M (mRic g0)) :=
      (contMDiff_ricciTensorCLM I M).congr fun y ↦
        congrArg (mkBil y) (metricRicciCLM_eq_ricciTensorCLM g0 (fun _ _ _ ↦ rfl) y)
    have hS0_eq : S 0 = (fun y ↦ (mScal g0 y / p) • g0.inner y) + (-1 : ℝ) • mRic g0 := by
      funext y; ext u w; simp [S, sub_eq_add_neg]
    have hsec : CMDiff ∞ (bilinTensorSection I M (S 0)) := by
      rw [hS0_eq]
      exact (hR_sm.smul_section g0.contMDiff).add_section (contMDiff_const.smul_section hRic_sm)
    exact (hsec.continuous.comp continuous_snd).continuousOn
  have hray_cont : Continuous (fun x : M ↦ minRayleigh g0 (S 0) x) := by
    have hc := continuousOn_minRayleigh hn (g := fun _ ↦ g0) (S := S)
      (g0.contMDiff.continuous.comp continuous_snd).continuousOn hS_cont
    exact hc.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨rfl, mem_univ x⟩
  have hquot_cont : Continuous (fun x : M ↦ minRayleigh g0 (S 0) x / mScal g0 x) :=
    hray_cont.div (contMDiff_metricScalarCurvature_slice g0).continuous fun x ↦ (hR0_pos x).ne'
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn ⟨x₀, mem_univ x₀⟩ hquot_cont.continuousOn
  let δ₀ : ℝ := minRayleigh g0 (S 0) xmin / mScal g0 xmin
  have hδ₀_pos : 0 < δ₀ := by
    obtain ⟨v, hv_unit, hv_eq⟩ := exists_unit_apply_eq_minRayleigh hn g0 (S 0) xmin
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_unit
    have hpos : 0 < minRayleigh g0 (S 0) xmin := by
      have h2 := (hpinch0 xmin v hv_ne).2
      rw [hv_unit] at h2
      rw [← hv_eq]; dsimp only [S]
      simp only [sub_apply, smul_apply, smul_eq_mul, hv_unit]
      linarith
    exact div_pos hpos (hR0_pos xmin)
  let γ : ℝ := max (1 / 3) (1 / p - δ₀)
  refine ⟨γ, le_max_left _ _, max_lt (one_div_lt_one_div_of_lt hp0 hp3) (by linarith), fun x v ↦ ?_⟩
  have hle_ray : minRayleigh g0 (S 0) x * g0.inner x v v ≤
      (mScal g0 x / p) * g0.inner x v v - mRic g0 x v v := by
    simpa only [S, sub_apply, smul_apply, smul_eq_mul] using
      minRayleigh_mul_inner_le hn g0 (S 0) x v
  have hδ_le : δ₀ * mScal g0 x ≤ minRayleigh g0 (S 0) x :=
    (le_div_iff₀ (hR0_pos x)).mp (hxmin (mem_univ x))
  have hgv_nn : 0 ≤ g0.inner x v v := by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (g0.pos x v hv).le
  have h1 : mRic g0 x v v ≤ (1 / p - δ₀) * mScal g0 x * g0.inner x v v := by
    have hmul_δ := mul_le_mul_of_nonneg_right hδ_le hgv_nn
    have hring : (mScal g0 x / p) * g0.inner x v v - (δ₀ * mScal g0 x) * g0.inner x v v =
        (1 / p - δ₀) * mScal g0 x * g0.inner x v v := by ring
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hR0_pos x).le) hgv_nn)

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma continuousOn_bilin_smul_local {s : Set ℝ} {f : ℝ × M → ℝ}
    (S₀ : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hS₀ : ContinuousOn (fun q : ℝ × M ↦ mkBil q.2 (S₀ q.1 q.2)) (s ×ˢ Set.univ))
    (hf : ContinuousOn f (s ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ mkBil q.2 (f q • S₀ q.1 q.2)) (s ×ˢ Set.univ) := by
  rintro ⟨t₁, x₁⟩ hq₁
  let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₁
  have hx₁ : x₁ ∈ eB.baseSet := mem_baseSet_trivializationAt _ _ x₁
  rw [continuousWithinAt_totalSpace]
  have h1 := ((continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
    (fun q : ℝ × M ↦ mkBil q.2 (S₀ q.1 q.2))).mp (hS₀ (t₁, x₁) hq₁)).2
  refine ⟨continuousWithinAt_snd, ((hf (t₁, x₁) hq₁).smul h1).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod eB.open_baseSet).mem_nhds
      ⟨mem_univ t₁, hx₁⟩)] with q hq
    change (eB.linearEquivAt ℝ q.2 hq.2) (f q • S₀ q.1 q.2) = _
    rw [map_smul]; rfl
  · change (eB.linearEquivAt ℝ x₁ hx₁) (f (t₁, x₁) • S₀ t₁ x₁) = _
    rw [map_smul]; rfl

/-- **Theorem 5.1(d) (`\label{T100b}`, `main.tex:1229–1279`, curvature regime of Corollary 4.4
`\label{T103aa}`)**: along a global normalized Ricci flow `g₀` on `[0, ∞)` on a closed connected
`3`-manifold (`1 < p < 3`), initial strict pinching `0 ≤ Ric(g₀ 0) < (R(g₀ 0) / p) g₀(0)` implies
that `τ ↦ firstPLaplaceEigenvalue (g₀ τ) p` is differentiable almost everywhere on `[0, ∞)`. -/
theorem T100b_ae_differentiable_of_T103aa
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : finrank ℝ E = 3) {g₀ : ℝ → RMet} {p : ℝ} (hp : 1 < p) (hp3 : p < 3)
    (hg₀ : IsSmoothNormalizedRicciFlowOn g₀ (Ici 0))
    (hpinch0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic (g₀ 0) x v v ∧ mRic (g₀ 0) x v v < (mScal (g₀ 0) x / p) * (g₀ 0).inner x v v) :
    ∀ᵐ τ ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (fun u ↦ firstPLaplaceEigenvalue (g₀ u) p) τ := by
  have hn : 1 ≤ finrank ℝ E := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨γ, hγ3, hγp, hbound0⟩ := exists_uniform_pinch_constant_three hdim (g₀ 0) hp hp3 hpinch0
  have hRic0 : ∀ x (v : TangentSpace I x), 0 ≤ mRic (g₀ 0) x v v := fun x v ↦ by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (hpinch0 x v hv).1
  have hR0_pos : ∀ x : M, 0 < mScal (g₀ 0) x := fun x ↦
    (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hn (g₀ 0) hp0 (hpinch0 x)).1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn ⟨x₀, mem_univ x₀⟩
    (contMDiff_metricScalarCurvature_slice (g₀ 0)).continuous.continuousOn
  have hm0_pos : 0 < mScal (g₀ 0) xmin := hR0_pos xmin
  refine ae_differentiableAt_Ici_of_forall_Ico fun T₀ hT₀ ↦ ?_
  have hg₀_Ico : IsSmoothNormalizedRicciFlowOn g₀ (Ico 0 T₀) := hg₀.mono Ico_subset_Ici_self
  have hrep := hg₀_Ico.exists_ricciFlow_reparam_on_Ico hn hT₀
  have hc₀_cont' := continuousOn_reparamNormalizedScale_Ico hT₀ hg₀_Ico
  have hR_ge_J := reparamRicci_scalarCurvature_ge_on_image hn hT₀ hg₀_Ico fun y ↦ hxmin (mem_univ y)
  let c₀ := reparamNormalizedScale I M g₀
  let t := reparamNormalizedTime I M g₀
  let J := t '' Ioo 0 T₀
  let τ_inv := Function.invFunOn t (Ico 0 T₀)
  let g : ℝ → RMet := fun s ↦ (g₀ (τ_inv s)).rescale (fun _ ↦ c₀ (τ_inv s)) contMDiff_const
    (fun _ ↦ reparamNormalizedScale_pos g₀ _)
  have ht_mono := hrep.2.2.2.1
  have ht_cont := hrep.2.2.2.2.1
  have hτ_cont := hrep.2.2.2.2.2.2.1
  have hleft := hrep.2.2.2.2.2.2.2.2.2.1
  have hg0_eq : g 0 = g₀ 0 := hrep.2.2.2.2.2.2.2.2.2.2.2.1
  have hg_flow := hrep.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpinch_J : ∀ s ∈ J, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic (g s) x v v ∧ mRic (g s) x v v < (mScal (g s) x / p) * (g s).inner x v v := by
    rintro _ ⟨τ, hτ, rfl⟩ x v hv
    let τ' : ℝ := (τ + T₀) / 2
    have hτ' : τ' ∈ Ioo 0 T₀ := ⟨by dsimp [τ']; linarith [hτ.1, hτ.2],
      by dsimp [τ']; linarith [hτ.2]⟩
    have ht_pos : 0 < t τ := by
      simpa only [reparamNormalizedTime_zero g₀] using
        ht_mono (left_mem_Ico.mpr hT₀) (Ioo_subset_Ico_self hτ) hτ.1
    have ht_lt' : t τ < t τ' :=
      ht_mono (Ioo_subset_Ico_self hτ) (Ioo_subset_Ico_self hτ') (by dsimp [τ']; linarith [hτ.2])
    have hIoo_sub : Ioo 0 (t τ') ⊆ J := fun s hs ↦ by
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hτ'.1.le
        (ht_cont.mono (Icc_subset_Ico_right hτ'.2))
        ⟨by rw [reparamNormalizedTime_zero g₀]; exact hs.1.le, hs.2.le⟩
      have hu_pos : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦ by
        rw [← h0, reparamNormalizedTime_zero g₀] at hs; exact lt_irrefl 0 hs.1
      exact ⟨u, ⟨hu_pos, lt_of_le_of_lt hu.2 hτ'.2⟩, rfl⟩
    have hIcc_sub : Icc 0 (t τ) ⊆ t '' Ico 0 T₀ := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · exact ⟨0, left_mem_Ico.mpr hT₀, reparamNormalizedTime_zero g₀⟩
      · exact image_mono Ioo_subset_Ico_self (hIoo_sub ⟨hs_pos, hs.2.trans_lt ht_lt'⟩)
    have hτ_maps : MapsTo τ_inv (Icc 0 (t τ)) (Ico 0 T₀) := fun s hs ↦ by
      rcases hIcc_sub hs with ⟨u, hu, rfl⟩
      have hu_eq : τ_inv (t u) = u := hleft u hu
      rwa [hu_eq]
    have hτ_fst : ContinuousOn (fun q : ℝ × M ↦ τ_inv q.1) (Icc 0 (t τ) ×ˢ Set.univ) :=
      hτ_cont.comp continuousOn_fst fun q hq ↦ hIcc_sub hq.1
    have hpair_cont : ContinuousOn (fun q : ℝ × M ↦ (τ_inv q.1, q.2))
        (Icc 0 (t τ) ×ˢ Set.univ) :=
      hτ_fst.prodMk continuousOn_snd
    have hpair_maps : MapsTo (fun q : ℝ × M ↦ (τ_inv q.1, q.2))
        (Icc 0 (t τ) ×ˢ Set.univ) (Ico 0 T₀ ×ˢ Set.univ) :=
      fun q hq ↦ ⟨hτ_maps hq.1, mem_univ q.2⟩
    have hc_comp : ContinuousOn (fun q : ℝ × M ↦ c₀ (τ_inv q.1)) (Icc 0 (t τ) ×ˢ Set.univ) :=
      hc₀_cont'.comp hτ_fst fun q hq ↦ hτ_maps hq.1
    have hg_cont : ContinuousOn (fun q : ℝ × M ↦ mkBil q.2 ((g q.1).inner q.2))
        (Icc 0 (t τ) ×ˢ Set.univ) :=
      (continuousOn_bilin_smul_local (fun q1 q2 ↦ (g₀ (τ_inv q1)).inner q2)
        (hg₀_Ico.smooth.continuousOn.comp hpair_cont hpair_maps) hc_comp).congr
        fun q _ ↦ congrArg (mkBil q.2) (by
          ext u₁ u₂; dsimp only [g]
          rw [ContMDiffRiemannianMetric.rescale_inner]; rfl)
    have hRic_cont : ContinuousOn (fun q : ℝ × M ↦ mkBil q.2 (mRic (g q.1) q.2))
        (Icc 0 (t τ) ×ˢ Set.univ) :=
      ((continuousOn_metricRicciCLM_Ico hT₀ hg₀_Ico.smooth).comp hpair_cont hpair_maps).congr
        fun q _ ↦ congrArg (mkBil q.2)
          (metricRicciCLM_rescale_const (g₀ (τ_inv q.1)) (reparamNormalizedScale_pos g₀ _) q.2)
    have hR_cont : ContinuousOn (fun q : ℝ × M ↦ mScal (g q.1) q.2) (Icc 0 (t τ) ×ˢ Set.univ) :=
      ((hc_comp.inv₀ fun q _ ↦ (reparamNormalizedScale_pos g₀ _).ne').mul
        ((continuousOn_metricScalarCurvature_Ico hT₀ hg₀_Ico.smooth).comp
          hpair_cont hpair_maps)).congr fun q _ ↦
        metricScalarCurvature_rescale_const (g₀ (τ_inv q.1)) (reparamNormalizedScale_pos g₀ _) q.2
    have hRic0_g : ∀ y (w : TangentSpace I y), 0 ≤ mRic (g 0) y w w := by
      rw [hg0_eq]; exact hRic0
    have hbound0_g : ∀ y (w : TangentSpace I y),
        mRic (g 0) y w w ≤ γ * mScal (g 0) y * (g 0).inner y w w := by
      rw [hg0_eq]; exact hbound0
    have hRic_nn := Manifold.ricciFlow_ricci_nonneg_preserved_dim_three_of_continuousOn hdim
      ht_pos.le ht_lt' (hg_flow.mono hIoo_sub) hg_cont hRic_cont hR_cont
      hRic0_g (t τ) (right_mem_Icc.mpr ht_pos.le) x v
    have hRic_le := Manifold.ricciFlow_ricci_le_div_scalar_preserved_dim_three_of_continuousOn hdim
      ht_pos.le ht_lt' (hg_flow.mono hIoo_sub) hg_cont hRic_cont hR_cont hγ3
      hRic0_g hbound0_g (t τ) (right_mem_Icc.mpr ht_pos.le) x v
    have hRt_pos : 0 < mScal (g (t τ)) x :=
      lt_of_lt_of_le hm0_pos (hR_ge_J (t τ) ⟨τ, hτ, rfl⟩ x)
    refine ⟨hRic_nn, hRic_le.trans_lt ?_⟩
    rw [show (mScal (g (t τ)) x / p) * (g (t τ)).inner x v v =
      (1 / p) * mScal (g (t τ)) x * (g (t τ)).inner x v v by ring]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hγp hRt_pos) ((g (t τ)).pos x v hv)
  refine ae_differentiableAt_normalizedRicci_of_reparam_Ico hn hT₀ hg₀_Ico fun a b _ hsub ↦ ?_
  refine norma1_ae_differentiable_full_Ico hn hp
    (isSmoothRicciFlowOn_shift_open (a := a) (b := b) hsub hg_flow)
    fun w hw x v hv ↦ ?_
  rcases hw with ⟨hw1, hw2⟩
  exact hpinch_J (a + w) (hsub ⟨by linarith, by linarith⟩) x v hv

/-! ### 2. Corollary 5.5: Unconditional Surface Unnormalized Ricci Flow -/

/-- **Corollary 5.5 (`\label{T103ab}`, `main.tex:1620–1630`)**: along any smooth unnormalized
Ricci flow `g(t)` on `[0, T)` on a closed connected `2`-surface (`finrank ℝ E = 2`, `1 < p`), the
first `p`-Laplace eigenvalue `t ↦ firstPLaplaceEigenvalue (g t) p` is differentiable almost
everywhere on `[0, T)` without any curvature assumption. -/
theorem ae_differentiableAt_firstPLaplaceEigenvalue_ricciFlow_surface_Ico
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T : ℝ} (hp : 1 < p)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T)) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 T)),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  by_cases hT : T ≤ 0
  · rw [Ico_eq_empty (not_lt.mpr hT), Measure.restrict_empty]; simp
  have hTp : 0 < T := lt_of_not_ge hT
  have hn : 1 ≤ finrank ℝ E := by omega
  obtain ⟨hJ₀_open, hJ₀_bdd, hJ₀_unbdd, _, _, _, _, _, _, _, _, _, hg_rescale, hg₀_flow⟩ :=
    ricciFlow_exists_normalizedRicciFlow_reparam_on_Ico hn hTp hg
  obtain ⟨hc_cont, hc_deriv⟩ :=
    hasDerivAt_integral_scale hTp (κ := 2 / (finrank ℝ E : ℝ)) hg.smooth
  let c := reparamRicciScale I M g
  let t₀ := reparamRicciTime I M g
  let t_inv := Function.invFunOn t₀ (Ico 0 T)
  let g₀ : ℝ → RMet := fun τ ↦ (g (t_inv τ)).rescale (fun _ ↦ c (t_inv τ)) contMDiff_const
    (fun _ ↦ reparamRicciScale_pos g _)
  have hc_eq : ∀ u, c u =
      Real.exp ((2 / (finrank ℝ E : ℝ)) * ∫ s in (0 : ℝ)..u,
        metricAverageScalarCurvature I M (g s)) := fun u ↦ reparamRicciScale_def g u
  have ht₀_eq : ∀ u, t₀ u = ∫ s in (0 : ℝ)..u, c s := fun u ↦ reparamRicciTime_def g u
  have hae_J₀ : ∀ᵐ τ ∂(volume.restrict (t₀ '' Ioo 0 T)),
      DifferentiableAt ℝ (fun w ↦ firstPLaplaceEigenvalue (g₀ w) p) τ :=
    ae_differentiableAt_of_open_image hJ₀_open hJ₀_bdd hJ₀_unbdd fun a b _ hsub ↦
      ae_differentiableAt_firstPLaplaceEigenvalue_normalizedRicci_surface_Ico hdim hp
        (isSmoothNormalizedRicciFlowOn_shift_open hsub hg₀_flow)
  have hae_comp : ∀ᵐ t ∂(volume.restrict (Ico 0 T)),
      DifferentiableAt ℝ ((fun w ↦ firstPLaplaceEigenvalue (g₀ w) p) ∘ t₀) t :=
    ae_differentiableAt_comp_of_strictMono_deriv_pos_Ico
      (fun t ht ↦ by simpa only [← hc_eq, ← ht₀_eq] using (hc_deriv t ht).2)
      (by simpa only [← hc_eq] using hc_cont.mono Ioo_subset_Ico_self)
      (fun t _ ↦ reparamRicciScale_pos g t) hae_J₀
  refine ae_Ico_of_ae_Ioo ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
    Ioo_subset_Ico_self hae_comp)] with t ht_imp ht
  have hc_diff : DifferentiableAt ℝ c t := by simpa only [← hc_eq] using (hc_deriv t ht).1
  have hc_pos : 0 < c t := reparamRicciScale_pos g t
  have hw_diff : DifferentiableAt ℝ (fun u ↦ ((c u)⁻¹) ^ (-p / 2)) t :=
    (hc_diff.inv hc_pos.ne').rpow_const (Or.inl (inv_ne_zero hc_pos.ne'))
  refine (hw_diff.mul (ht_imp ht)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  change firstPLaplaceEigenvalue (g u) p =
    ((c u)⁻¹) ^ (-p / 2) * firstPLaplaceEigenvalue (g₀ (t₀ u)) p
  rw [hg_rescale u (Ioo_subset_Ico_self hu),
    firstPLaplaceEigenvalue_rescale_const (g₀ (t₀ u)) (inv_pos.mpr (reparamRicciScale_pos g u))]

end NormalizedTransfer

/-! ### 3. Concrete Non-Vacuity Witnesses on `S³` and `S²` -/

section ConcreteWitnesses

local instance instFactFinrankSphereThreeNT :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

local instance instFactFinrankSphereTwoNT :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

/-- Non-vacuity witness on `S³` for all four regimes of **Theorem 5.1**:
the stationary round unit `3`-sphere metric solves normalized Ricci flow on `[0, ∞)` and satisfies
`T101a` (`ε = 0`, `p ≥ 3`), `T10b` (`p > 3`), `norma1` (`1 < p < 3`), and `T103aa` (`1 < p < 3`). -/
theorem stationarySphereThreeNormalizedRicciFlow_T100b_witness :
    let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := borel _
    let _ : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨rfl⟩
    let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      TauCeti.connectedSpace_euclideanSphere (by norm_num : 1 < 4)
    let gS3 : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
      shrinkingSphereThreeRicciFlow 0
    IsSmoothNormalizedRicciFlowOn (fun _ : ℝ ↦ gS3) (Ici 0) ∧
      (∀ p : ℝ, 1 < p →
        ∀ᵐ τ ∂(volume.restrict (Ici (0 : ℝ))),
          DifferentiableAt ℝ (fun u : ℝ ↦ firstPLaplaceEigenvalue ((fun _ : ℝ ↦ gS3) u) p) τ) := by
  intro _ _ _ _ gS3
  have hR : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, metricScalarCurvature gS3 x = 6 :=
    fun x ↦ by
      simpa [gS3] using shrinkingSphereThreeRicciFlow_scalarCurvature ⟨le_rfl, by norm_num⟩ x
  have hRic : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v w : TangentSpace (𝓡 3) x),
      metricRicciCLM gS3 x v w = 2 * gS3.inner x v w := fun x v w ↦ by
    simpa [gS3] using shrinkingSphereThreeRicciFlow_ricci ⟨le_rfl, by norm_num⟩ x v w
  have hr : metricAverageScalarCurvature (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) gS3 = 6 :=
    PaperLib.Manifold.metricAverageScalarCurvature_eq_of_const gS3 hR
  have hflow : IsSmoothNormalizedRicciFlowOn (fun _ : ℝ ↦ gS3) (Ici 0) :=
    { smooth := (gS3.contMDiff.comp contMDiff_snd).contMDiffOn
      flow := fun _ _ x v w ↦ by
        rw [hRic x v w, hr, finrank_euclideanSpace_fin]
        push_cast
        have h0 : -2 * (2 * gS3.inner x v w) + 2 / 3 * 6 * gS3.inner x v w = 0 := by ring
        rw [h0]; exact hasDerivAt_const _ _ }
  refine ⟨hflow, fun p hp1 ↦ ?_⟩
  rcases lt_trichotomy p 3 with hp_lt | rfl | hp_gt
  · exact T100b_ae_differentiable_of_T103aa finrank_euclideanSpace_fin hp1 hp_lt hflow
      fun x v hv ↦ by
        rw [hRic x v v, hR x]
        have hpos := gS3.pos x v hv
        have hp0 : 0 < p := zero_lt_one.trans hp1
        have hlt : (2 : ℝ) < 6 / p := (lt_div_iff₀ hp0).mpr (by linarith)
        exact ⟨mul_nonneg (by norm_num) hpos.le, mul_lt_mul_of_pos_right hlt hpos⟩
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    exact T100b_ae_differentiable_of_T101a_zero hp1 hflow
      (fun _ _ x v ↦ by rw [hRic x v v, hR x]; linarith)
      (fun x ↦ by rw [hR x]; norm_num) ⟨x₀, by rw [hR x₀]; norm_num⟩
  · have hρ₀ : 0 < ⨅ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, metricScalarCurvature gS3 x := by
      rw [show (fun x ↦ metricScalarCurvature gS3 x) = fun _ ↦ (6 : ℝ) from funext hR, ciInf_const]
      norm_num
    exact T100b_ae_differentiable_of_T10b hp1 hflow hρ₀ fun _ _ x v hv ↦ by
      rw [hRic x v v, hR x, ← sub_mul]
      have hp0 : 0 < p := zero_lt_one.trans hp1
      have h6p : 6 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
      exact mul_pos (sub_pos.mpr h6p) (gS3.pos x v hv)

/-- Non-vacuity witness on `S²` for **Corollary 5.5**: along the shrinking round
unit `2`-sphere unnormalized Ricci flow `g(t) = (1 - 2 t) g_{S²}` on `[0, 1/2)`,
`t ↦ firstPLaplaceEigenvalue (g t) p` is differentiable almost everywhere on `[0, 1/2)`. -/
theorem shrinkingSphereTwoRicciFlow_T103ab_witness :
    let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := borel _
    let _ : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨rfl⟩
    let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.connectedSpace_euclideanSphere (by norm_num : 1 < 3)
    let gS2 : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
      (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE le_top
    let g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
      fun t ↦ gS2.rescale (fun _ ↦ if t < 1 / 2 then 1 - 2 * t else 1) contMDiff_const
        (fun _ ↦ by split_ifs with h <;> linarith)
    IsSmoothRicciFlowOn g (Ico 0 (1 / 2)) ∧
      ∀ p : ℝ, 1 < p →
        ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) (1 / 2))),
          DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  intro _ _ _ _ gS2 g
  have hinner : ∀ {t : ℝ}, t < 1 / 2 →
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v w : TangentSpace (𝓡 2) x),
        (g t).inner x v w = (1 - 2 * t) * gS2.inner x v w := fun ht x v w ↦ by
    dsimp only [g]; rw [ContMDiffRiemannianMetric.rescale_inner,
      ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
  have hsm : ContMDiffOn (𝓘(ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ)
          q.2 ((g q.1).inner q.2)) (Ico 0 (1 / 2) ×ˢ Set.univ) := by
    have hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 1 - 2 * q.1)
        (Ico 0 (1 / 2) ×ˢ Set.univ) :=
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp
        contMDiff_fst).contMDiffOn
    have hg0 : ContMDiffOn (𝓘(ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
            (E := fun y ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ)
            q.2 (gS2.inner q.2)) (Ico 0 (1 / 2) ×ˢ Set.univ) :=
      (gS2.contMDiff.comp
        (contMDiff_snd : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ Prod.snd)).contMDiffOn
    rintro ⟨t₁, x₁⟩ hq₁
    let eB := trivializationAt (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ) x₁
    have hx₁ : x₁ ∈ eB.baseSet := mem_baseSet_trivializationAt _ _ x₁
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_snd, ((hf (t₁, x₁) hq₁).smul
      (contMDiffWithinAt_totalSpace_iff.mp (hg0 (t₁, x₁) hq₁)).2).congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds (eB.open_baseSet.mem_nhds hx₁))]
        with q hqs hqx
      have hi : (g q.1).inner q.2 = (1 - 2 * q.1) • gS2.inner q.2 := by
        ext v w; rw [hinner hqs.1.2 q.2 v w]; simp
      change (eB.linearEquivAt ℝ q.2 hqx) ((g q.1).inner q.2) = _; rw [hi, map_smul]; rfl
    · have hi : (g t₁).inner x₁ = (1 - 2 * t₁) • gS2.inner x₁ := by
        ext v w; rw [hinner hq₁.1.2 x₁ v w]; simp
      change (eB.linearEquivAt ℝ x₁ hx₁) ((g t₁).inner x₁) = _; rw [hi, map_smul]; rfl
  have hflow : IsSmoothRicciFlowOn g (Ico 0 (1 / 2)) :=
    { smooth := hsm
      flow := fun t ht x v w ↦ by
        have hct_pos : 0 < 1 - 2 * t := by linarith [ht.2]
        have hg_eq : g t = gS2.rescale (fun _ ↦ 1 - 2 * t) contMDiff_const fun _ ↦ hct_pos := by
          ext y u₁ u₂; rw [hinner ht.2 y u₁ u₂, ContMDiffRiemannianMetric.rescale_inner]
        have hRic_gS2 : metricRicciCLM gS2 x v w = gS2.inner x v w := by
          have hgS2_in : ∀ (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
              (u₁ u₂ : TangentSpace (𝓡 2) y), gS2.inner y u₁ u₂ = inner ℝ u₁ u₂ := fun y u₁ u₂ ↦ by
            rw [ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
              TauCeti.inner_tangentSpace_sphere]
          rw [metricRicciCLM_eq_ricciTensorCLM gS2 hgS2_in x, ricciTensorCLM_apply,
            TauCeti.ricciTensor_sphere, hgS2_in]; norm_num
        have hd : HasDerivAt (fun τ ↦ (1 - 2 * τ) * gS2.inner x v w) (-2 * gS2.inner x v w) t := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - 2 * τ) (-2) t := by
            have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
            change HasDerivAt (fun τ : ℝ ↦ 1 - 2 * τ) (0 - 2 * 1) t at h
            simpa only [mul_one, zero_sub] using h
          simpa only [mul_one] using h1.mul_const (gS2.inner x v w)
        have hev : (fun τ ↦ (g τ).inner x v w) =ᶠ[𝓝 t] fun τ ↦ (1 - 2 * τ) * gS2.inner x v w := by
          filter_upwards [isOpen_Iio.mem_nhds ht.2] with τ hτ; exact hinner hτ x v w
        dsimp only
        rw [← ricciTensor_toNondegenerateMetric_eq_withMetric,
          ← metricRicciCLM_eq_toNondegenerateMetric, hg_eq,
          metricRicciCLM_rescale_const gS2 hct_pos x, hRic_gS2]
        exact hd.congr_of_eventuallyEq hev }
  exact ⟨hflow, fun p hp1 ↦ ae_differentiableAt_firstPLaplaceEigenvalue_ricciFlow_surface_Ico
    finrank_euclideanSpace_fin hp1 hflow⟩

end ConcreteWitnesses

end Papers.arxiv_0912_4775
end
