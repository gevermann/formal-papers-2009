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

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
public import PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows
public import Papers.arxiv_0912_4775.Continuity
public import Papers.arxiv_0912_4775.MonotonicityCalculus
public import Papers.arxiv_0912_4775.UnnormalizedRicciFlow
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Sphere.Connected

import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum
import PaperLib.Geometry.GeometricFlowsMinMax.TensorMaximum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Papers.arxiv_0912_4775.FlowTestFamily
import Papers.arxiv_0912_4775.GeneralMetricFlow
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Schouten
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

/-!
# Upper Ricci Pinching Along Unnormalized Ricci Flow (`arXiv:0912.4775`, §4)

Formalization of the remaining Section 4 results of Jia-Yong Wu, Er-Min Wang, and Yu Zheng,
*First eigenvalue of the `p`-Laplace operator along the Ricci flow* (`arXiv:0912.4775`), proved
under standard Lean axioms on closed smooth Riemannian manifolds `(M, g(t))`.

## Source correspondence

* `main.tex` (ll. 1109–1186):
  `ricci_upper_pinch_pos_scalarCurvature_and_lt_dim`,
  `metricRicciNormSq_lt_mul_scalarCurvature_sq_of_pinch`,
  `ricciFlow_scalarCurvature_le_riccati_of_pinch`,
  `firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_riccatiPowerWeight`,
  `firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_norma1`, `norma1_ae_differentiable_Ico`.
* `main.tex` (ll. 1191–1212):
  `ricciFlow_pinch_preserved_dim_three`,
  `firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_dim_three`, `T103aa_ae_differentiable_Ico`.
* `main.tex` (ll. 1201–1204, §4 Remark, `p = 2` on closed `3`-manifolds):
  `ricci_pinch_two_iff_sectionalCurvature_pos`,
  `metric_ricci_pinch_two_iff_sectionalCurvature_pos`,
  `metric_forall_ricci_pinch_two_iff_sectionalCurvature_pos`.
* Concrete `S³` non-vacuity witnesses: `shrinkingSphereThreeRicciFlow_norma1_witness`,
  `shrinkingSphereThreeRicciFlow_T103aa_witness`, and
  `shrinkingSphereThreeRicciFlow_p_two_sectionalCurvature_witness`.
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle CovariantDerivative FiberBundle Filter Function LinearMap.BilinForm Manifold
  MeasureTheory Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

/-! ### 1. Theorem 4.3: Decreasing Quantity Under Upper Ricci Pinching -/

section Theorem43

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "mGrad" => metricGrad
local notation "mNorm" => metricGradNorm
local notation "mNormSq" => metricGradNormSq
local notation "mRic" => metricRicciCLM
local notation "mScal" => metricScalarCurvature

omit [T2Space M] in
private lemma metricGrad_eq_zero_of_norm_zero' (gm : RMet) {φ : M → ℝ} {y : M}
    (h0 : mNorm gm φ y = 0) : mGrad gm φ y = 0 := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨gm.toRiemannianMetric⟩
  rw [metricGrad_def]
  rw [metricGradNorm_def, metricGradNormSq_def] at h0
  dsimp only at h0 ⊢
  rw [Real.sqrt_sq (norm_nonneg _)] at h0
  exact norm_eq_zero.mp h0

omit [T2Space M] in
private lemma integral_pos_of_continuous_nonneg_of_pos' [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (gm : RMet) {φ : M → ℝ} (hcont : Continuous φ)
    (hnn : ∀ x : M, 0 ≤ φ x) {x₀ : M} (hx₀ : 0 < φ x₀) :
    0 < ∫ x, φ x ∂metricRiemannianVolume I M gm := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨gm.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle gm.toContinuousRiemannianMetric
  have _ := isFiniteMeasure_metricRiemannianVolume gm
  rw [metricRiemannianVolume_def]
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace φ) hnn hx₀.ne'

private lemma scalarCurvature_eq_sum_stdONB (gm : RMet) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    mScal gm x = ∑ i, mRic gm x (b i) (b i) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
  rw [metricScalarCurvature_eq_scalarCurvature gm (fun _ _ _ ↦ rfl) x,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x (stdOrthonormalBasis ℝ _)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [metricRicciCLM_eq_ricciTensorCLM gm (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]

/-- At any point where `0 ≤ Ric < (R / p) g` with `p > 0` and `n = dim M ≥ 1`, the scalar
curvature is strictly positive and `p < n`. -/
theorem ricci_upper_pinch_pos_scalarCurvature_and_lt_dim
    (hn : 1 ≤ finrank ℝ E) (gm : RMet) {p : ℝ} (hp : 0 < p) {x : M}
    (hpinch : ∀ v : TangentSpace I x, v ≠ 0 →
      0 ≤ metricRicciCLM gm x v v ∧
        metricRicciCLM gm x v v < (metricScalarCurvature gm x / p) * gm.inner x v v) :
    0 < metricScalarCurvature gm x ∧ p < (finrank ℝ E : ℝ) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hne : (Finset.univ : Finset (Fin (finrank ℝ (TangentSpace I x)))).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fin.pos_iff_nonempty, finrank_tangentSpace]; omega
  have hb_in (i) : gm.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hlt (i) : mRic gm x (b i) (b i) < mScal gm x / p := by
    simpa only [hb_in i, mul_one] using (hpinch (b i) (b.orthonormal.ne_zero i)).2
  have hnn (i) : 0 ≤ mRic gm x (b i) (b i) := (hpinch (b i) (b.orthonormal.ne_zero i)).1
  have hR_eq : mScal gm x = ∑ i, mRic gm x (b i) (b i) := scalarCurvature_eq_sum_stdONB gm x
  have hR_nn : 0 ≤ mScal gm x := hR_eq ▸ Finset.sum_nonneg fun i _ ↦ hnn i
  have hsum_lt : mScal gm x < (finrank ℝ E : ℝ) * (mScal gm x / p) := by
    conv_lhs => rw [hR_eq]
    refine (Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hlt i).trans_eq ?_
    simp [Finset.sum_const, finrank_tangentSpace]
  have hR_pos : 0 < mScal gm x := lt_of_le_of_ne hR_nn fun h0 ↦ by
    rw [← h0, zero_div, mul_zero] at hsum_lt; exact lt_irrefl 0 hsum_lt
  have hpn : p < (finrank ℝ E : ℝ) := by
    have hmul : mScal gm x * 1 < mScal gm x * ((finrank ℝ E : ℝ) / p) := by
      rw [mul_one, mul_div_left_comm]; exact hsum_lt
    have hdiv : 1 < (finrank ℝ E : ℝ) / p := lt_of_mul_lt_mul_left hmul hR_pos.le
    exact (one_lt_div hp).mp hdiv
  exact ⟨hR_pos, hpn⟩

/-- Pointwise quadratic Ricci pinching bound: `0 ≤ Ric < (R / p) g` with `p > 0` and
`dim M ≥ 1` implies `|Ric|² < (n / p²) R²`. -/
theorem metricRicciNormSq_lt_mul_scalarCurvature_sq_of_pinch
    (hn : 1 ≤ finrank ℝ E)
    (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 0 < p) {x : M}
    (hpinch : ∀ v : TangentSpace I x, v ≠ 0 →
      0 ≤ metricRicciCLM gm x v v ∧
        metricRicciCLM gm x v v < (metricScalarCurvature gm x / p) * gm.inner x v v) :
    metricRicciNormSq gm x < ((finrank ℝ E : ℝ) / p ^ 2) * metricScalarCurvature gm x ^ 2 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  have hR_pos : 0 < mScal gm x :=
    (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hn gm hp hpinch).1
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (ricciTensorCLM I M x u)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hA_in (u v : TangentSpace I x) :
      inner ℝ (A u) v = (leviCivitaConnection I M).ricciTensor x u v := by
    change inner ℝ ((InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ricciTensorCLM I M x u)) v = _
    rw [InnerProductSpace.toDual_symm_apply, ricciTensorCLM_apply]
  have hA_sym : A.IsSymmetric := fun u v ↦ by
    rw [hA_in, real_inner_comm, hA_in]
    exact IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x u v
  let e := hA_sym.eigenvectorBasis rfl
  let lam := hA_sym.eigenvalues rfl
  have heig (i j : _) :
      mRic gm x (e i) (e j) = if i = j then lam i else 0 := by
    rw [metricRicciCLM_eq_ricciTensorCLM gm (fun _ _ _ ↦ rfl), ricciTensorCLM_apply, ← hA_in,
      hA_sym.apply_eigenvectorBasis rfl i, real_inner_smul_left,
      orthonormal_iff_ite.mp e.orthonormal i j]
    split_ifs <;> simp [lam]
  have hlam_bounds (i : _) : 0 ≤ lam i ∧ lam i < mScal gm x / p := by
    have hbi := hpinch (e i) (e.orthonormal.ne_zero i)
    have hein : gm.inner x (e i) (e i) = 1 := by
      change inner ℝ (e i) (e i) = 1
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
    simpa [heig i i, hein] using hbi
  have hS2_eq : metricRicciNormSq gm x = ∑ i, lam i ^ 2 := by
    rw [metricRicciNormSq_eq_bilinTensorNormSq gm (fun _ _ _ ↦ rfl), bilinTensorNormSq_def,
      bilinTensorInner_eq_sum I M e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd (j : _) : ricciTensorCLM I M x (e i) (e j) * ricciTensorCLM I M x (e i) (e j) =
        if i = j then lam i ^ 2 else 0 := by
      rw [← metricRicciCLM_eq_ricciTensorCLM gm (fun _ _ _ ↦ rfl) x, heig i j]
      split_ifs <;> ring
    simp only [hd, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hne : (Finset.univ : Finset (Fin (finrank ℝ (TangentSpace I x)))).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fin.pos_iff_nonempty, finrank_tangentSpace]; omega
  have hlt_sq (i) : lam i ^ 2 < (mScal gm x / p) ^ 2 := by
    have hli := hlam_bounds i
    nlinarith [div_pos hR_pos hp]
  rw [hS2_eq]
  refine (Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hlt_sq i).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_tangentSpace,
    nsmul_eq_mul]
  ring

/-- **Parabolic Riccati upper bound** on `[0, T')`: under `0 ≤ Ric < (R/p) g`
on `[0, T)` (`p > 1`), `0 < R(t, x) ≤ (σ₀⁻¹ - (2 n / p²) t)⁻¹` on `[0, T')` where
`σ₀ := \sup_M R(0)` and `T' := \min (p² / (2 n σ₀)) T`. -/
theorem ricciFlow_scalarCurvature_le_riccati_of_pinch
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM (g t) x v v ∧
        metricRicciCLM (g t) x v v < (metricScalarCurvature (g t) x / p) * (g t).inner x v v) :
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let n : ℝ := (finrank ℝ E : ℝ)
    let T' : ℝ := min (p ^ 2 / (2 * n * σ₀)) T
    (0 < T' → 1 ≤ finrank ℝ E ∧ 0 < σ₀ ∧ p < n) ∧
      ∀ t ∈ Ico 0 T', ∀ x : M, 0 < metricScalarCurvature (g t) x ∧
        metricScalarCurvature (g t) x ≤ (σ₀⁻¹ - (2 * n / p ^ 2) * t)⁻¹ := by
  intro σ₀ n T'
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hT' : T' ≤ 0
  · have hemp : Ico 0 T' = ∅ := Ico_eq_empty (not_lt.mpr hT')
    exact ⟨fun hlt ↦ absurd hlt hT'.not_gt, fun _ hx ↦ absurd hx (by rw [hemp]; simp)⟩
  have hT'_pos : 0 < T' := lt_of_not_ge hT'
  have hT_pos : 0 < T := hT'_pos.trans_le (min_le_right _ _)
  have hfrac_pos : 0 < p ^ 2 / (2 * n * σ₀) := hT'_pos.trans_le (min_le_left _ _)
  have hden_pos : 0 < 2 * n * σ₀ := (div_pos_iff_of_pos_left (sq_pos_of_pos hp0)).mp hfrac_pos
  have hn_ne : finrank ℝ E ≠ 0 := fun h0 ↦ by
    have hn0 : n = 0 := by simp [n, h0]
    rw [hn0, mul_zero, zero_mul] at hden_pos; exact lt_irrefl 0 hden_pos
  have hdim : 1 ≤ finrank ℝ E := Nat.pos_of_ne_zero hn_ne
  have hn_pos : 0 < n := Nat.cast_pos.mpr hdim
  have hσ₀_pos : 0 < σ₀ := by nlinarith
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hpn : p < n :=
    (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hdim (g 0) hp0
      (hpinch 0 ⟨le_rfl, hT_pos⟩ x₀)).2
  refine ⟨fun _ ↦ ⟨hdim, hσ₀_pos, hpn⟩, fun b hb x ↦ ?_⟩
  have hb_T : b < T := hb.2.trans_le (min_le_right _ _)
  have hb_ric : b < p ^ 2 / (2 * n * σ₀) := hb.2.trans_le (min_le_left _ _)
  have hR_pos_b : 0 < mScal (g b) x :=
    (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hdim (g b) hp0
      (hpinch b ⟨hb.1, hb_T⟩ x)).1
  refine ⟨hR_pos_b, ?_⟩
  have hcont0 : Continuous (fun y : M ↦ mScal (g 0) y) :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
    (contMDiff_metricScalarCurvature_slice (g 0)).continuous
  have hbdd0 : BddAbove (Set.range fun y : M ↦ mScal (g 0) y) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image hcont0).bddAbove
  have hinit : ∀ y : M, mScal (g 0) y ≤ σ₀ := fun y ↦ le_ciSup hbdd0 y
  let c : ℝ := 2 * n / p ^ 2
  have hc_pos : 0 < c := by positivity
  let φ : ℝ → ℝ := fun τ ↦ (σ₀⁻¹ - c * τ)⁻¹
  let φ' : ℝ → ℝ := fun τ ↦ c * φ τ ^ 2
  have hbase_pos : ∀ τ ∈ Icc 0 b, 0 < σ₀⁻¹ - c * τ := fun τ hτ ↦ by
    have hmul : b * (2 * n * σ₀) < p ^ 2 := (lt_div_iff₀ hden_pos).mp hb_ric
    have hc_mul : c * b < σ₀⁻¹ := by
      rw [← one_div, lt_div_iff₀ hσ₀_pos]
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos hp0)]
      nlinarith
    have hτ_le : c * τ ≤ c * b := mul_le_mul_of_nonneg_left hτ.2 hc_pos.le
    linarith
  have hφ_deriv : ∀ τ ∈ Icc 0 b, HasDerivAt φ (φ' τ) τ := fun τ hτ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ σ₀⁻¹ - c * s) (-c) τ := by
      have h := (hasDerivAt_const τ σ₀⁻¹).sub ((hasDerivAt_id τ).const_mul c)
      change HasDerivAt (fun s : ℝ ↦ σ₀⁻¹ - c * s) (0 - c * 1) τ at h
      simpa only [mul_one, zero_sub] using h
    refine (hlin.inv (hbase_pos τ hτ).ne').congr_deriv ?_
    dsimp only [φ', φ]
    field_simp [(hbase_pos τ hτ).ne']
  have hφ_cont : ContinuousOn φ (Icc 0 b) := fun τ hτ ↦
    (hφ_deriv τ hτ).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn (fun q : ℝ × M ↦ mScal (g q.1) q.2) (Icc 0 b ×ˢ univ) :=
    continuousOn_metricScalarCurvature_Icc hb.1 hb_T hg.smooth
  obtain ⟨qm, _, hqm⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod
    isCompact_univ).exists_isMaxOn
    ⟨(0, x₀), ⟨⟨(le_rfl : (0 : ℝ) ≤ 0), hb.1⟩, mem_univ x₀⟩⟩ hu_cont
  let M_u : ℝ := max 0 (mScal (g qm.1) qm.2)
  let C : ℝ := c * (M_u + φ b)
  have hφ_mono : ∀ τ ∈ Ioc 0 b, φ τ ≤ φ b := fun τ hτ ↦
    inv_anti₀ (hbase_pos b ⟨hb.1, le_rfl⟩)
      (by linarith [mul_le_mul_of_nonneg_left hτ.2 hc_pos.le])
  have hupper := parabolic_upper_bound_of_le_mul_laplaceBeltrami hb.1
    (u := fun τ y ↦ mScal (g τ) y)
    (u_t := fun τ y ↦
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature y +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M y))
    (α := fun _ _ ↦ 1) (X := fun _ _ ↦ 0) (φ := φ) (φ' := φ') (F := fun _ s ↦ c * s ^ 2)
    (fun _ _ _ ↦ zero_le_one) hu_cont
    (fun τ _ ↦ by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
      exact contMDiff_metricScalarCurvature_slice (g τ))
    (fun τ hτ y ↦ by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
      exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
        ⟨hτ.1, lt_of_le_of_lt hτ.2 hb_T⟩ (fun _ _ _ ↦ rfl) y).hasDerivWithinAt)
    hφ_cont (fun τ hτ ↦ (hφ_deriv τ ⟨hτ.1.le, hτ.2⟩).hasDerivWithinAt)
    (fun y ↦ by simpa [φ] using hinit y)
    (fun _ _ ↦ le_rfl)
    (fun τ hτ y ↦ by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
        Bundle.instIsContMDiffRiemannianBundle (g τ)
      have hfun : (fun z : M ↦ mScal (g τ) z) = (leviCivitaConnection I M).scalarCurvature :=
        funext fun z ↦ metricScalarCurvature_eq_scalarCurvature (g τ) (fun _ _ _ ↦ rfl) z
      have hnorm : bilinTensorNormSq I M (ricciTensorCLM I M y) = metricRicciNormSq (g τ) y :=
        (metricRicciNormSq_eq_bilinTensorNormSq (g τ) (fun _ _ _ ↦ rfl) y).symm
      have hlt := metricRicciNormSq_lt_mul_scalarCurvature_sq_of_pinch hdim (g τ) hp0
        (hpinch τ ⟨hτ.1.le, lt_of_le_of_lt hτ.2 hb_T⟩ y)
      dsimp only
      rw [hfun, one_mul, inner_zero_left, add_zero, hnorm]
      have hlt' : metricRicciNormSq (g τ) y < (n / p ^ 2) * mScal (g τ) y ^ 2 := hlt
      have h2 : 2 * metricRicciNormSq (g τ) y ≤ c * mScal (g τ) y ^ 2 := calc
        2 * metricRicciNormSq (g τ) y
            ≤ 2 * ((n / p ^ 2) * mScal (g τ) y ^ 2) :=
          mul_le_mul_of_nonneg_left hlt'.le zero_le_two
        _ = c * mScal (g τ) y ^ 2 := by dsimp only [c]; ring
      exact add_le_add le_rfl h2)
    ⟨C, fun τ hτ y hlt ↦ by
      have hle_u : mScal (g τ) y ≤ M_u :=
        le_trans (hqm (show (τ, y) ∈ Icc 0 b ×ˢ univ from ⟨⟨hτ.1.le, hτ.2⟩, mem_univ y⟩))
          (show mScal (g qm.1) qm.2 ≤ M_u from le_max_right _ _)
      have hsum_le : mScal (g τ) y + φ τ ≤ M_u + φ b := add_le_add hle_u (hφ_mono τ hτ)
      have hdiff_nn : 0 ≤ mScal (g τ) y - φ τ := sub_nonneg.mpr hlt.le
      dsimp only [C]
      calc c * mScal (g τ) y ^ 2 - c * φ τ ^ 2
          = c * (mScal (g τ) y + φ τ) * (mScal (g τ) y - φ τ) := by ring
        _ ≤ c * (M_u + φ b) * (mScal (g τ) y - φ τ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hc_pos.le) hdiff_nn⟩
  exact hupper b ⟨hb.1, le_rfl⟩ x

private lemma norma1_pinch_integral_neg [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (gm : RMet) {p : ℝ} (hp : 1 < p) (hdim : 1 ≤ finrank ℝ E) {f₀ : M → ℝ}
    (heig : IsFirstPLaplaceEigenfunction gm p f₀)
    (hpinch_at : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic gm x v v ∧ mRic gm x v v < (mScal gm x / p) * gm.inner x v v) :
    ∫ x, mNorm gm f₀ x ^ (p - 2) *
      (p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) -
        Manifold.metricBilinTrace gm (mRic gm) x * mNormSq gm f₀ x) ∂metricRiemannianVolume I M gm <
      0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simp_rw [Manifold.metricBilinTrace_ricciCLM]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨gm.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  have hcont_gnorm : Continuous fun x : M ↦ mNorm gm f₀ x := by
    rw [show (fun x : M ↦ mNorm gm f₀ x) = fun x : M ↦ ‖mgradient I f₀ x‖ from
      funext fun x ↦ by
        rw [metricGradNorm_def, metricGradNormSq_def]
        exact Real.sqrt_sq (norm_nonneg _)]
    exact continuous_norm_mgradient heig.contMDiff
  have hcont_scal : Continuous fun x : M ↦ mScal gm x :=
    (contMDiff_metricScalarCurvature_slice gm).continuous
  have hcont_grad_sec : Continuous fun x : M ↦ (⟨x, mgradient I f₀ x⟩ : TangentBundle I M) := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
      simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
    let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hf₀1 : ContMDiff I 𝓘(ℝ) ((0 : ℕ∞ω) + 1) f₀ := by
      simpa only [zero_add] using heig.contMDiff
    exact (contMDiff_mgradient (n := 0) hf₀1).continuous
  have hcont_Ric_sec : Continuous (bilinTensorSection I M (ricciTensorCLM I M)) :=
    (contMDiff_ricciTensorCLM I M).continuous
  have hcont_Ric_grad : Continuous fun x : M ↦
      mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) := by
    have heval : Continuous fun x : M ↦
        (⟨x, ricciTensorCLM I M x (mgradient I f₀ x) (mgradient I f₀ x)⟩ :
          Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ)) :=
      hcont_Ric_sec.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
        hcont_grad_sec hcont_grad_sec
    have hcomp : Continuous fun x : M ↦
        ricciTensorCLM I M x (mgradient I f₀ x) (mgradient I f₀ x) :=
      continuous_iff_continuousAt.mpr fun x ↦
        ((FiberBundle.continuousAt_totalSpace ℝ _).mp heval.continuousAt).2
    refine hcomp.congr fun x ↦ ?_
    rw [metricGrad_def, metricRicciCLM_eq_ricciTensorCLM gm (fun _ _ _ ↦ rfl) x]; rfl
  have hcont_rpow : Continuous fun x : M ↦
      mNorm gm f₀ x ^ (p - 2) * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    by_cases h0 : mNorm gm f₀ x₀ = 0
    · have hg0 : mGrad gm f₀ x₀ = 0 := metricGrad_eq_zero_of_norm_zero' gm h0
      rw [ContinuousAt, hg0, map_zero]
      change Tendsto _ _ (𝓝 (mNorm gm f₀ x₀ ^ (p - 2) * (0 : TangentSpace I x₀ →L[ℝ] ℝ) 0))
      rw [_root_.zero_apply, mul_zero]
      have hmaj_cont : Continuous fun x : M ↦ (mScal gm x / p) * mNorm gm f₀ x ^ p :=
        (hcont_scal.div_const p).mul (hcont_gnorm.rpow_const fun _ ↦ Or.inr hp0.le)
      have hmaj0 : (mScal gm x₀ / p) * mNorm gm f₀ x₀ ^ p = 0 := by
        rw [h0, Real.zero_rpow hp0.ne', mul_zero]
      have ht0 : Tendsto (fun x : M ↦ (mScal gm x / p) * mNorm gm f₀ x ^ p) (𝓝 x₀) (𝓝 0) :=
        hmaj0 ▸ hmaj_cont.continuousAt
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 ?_ ?_
      · intro x
        by_cases hgx : mGrad gm f₀ x = 0
        · dsimp only
          rw [hgx, map_zero]
          change 0 ≤ mNorm gm f₀ x ^ (p - 2) * (0 : TangentSpace I x →L[ℝ] ℝ) 0
          rw [_root_.zero_apply, mul_zero]
        · exact mul_nonneg (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) _)
            (hpinch_at x (mGrad gm f₀ x) hgx).1
      · intro x
        by_cases hgx : mGrad gm f₀ x = 0
        · dsimp only
          rw [hgx, map_zero]
          change mNorm gm f₀ x ^ (p - 2) * (0 : TangentSpace I x →L[ℝ] ℝ) 0 ≤ _
          rw [_root_.zero_apply, mul_zero]
          exact mul_nonneg (div_nonneg (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hdim gm
            hp0 (hpinch_at x)).1.le hp0.le) (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) _)
        · have hle := (hpinch_at x (mGrad gm f₀ x) hgx).2.le
          rw [norm_sq_metricGrad, ← metricGradNorm_sq] at hle
          have hmul := mul_le_mul_of_nonneg_left hle
            (Real.rpow_nonneg (metricGradNorm_nonneg gm f₀ x) (p - 2))
          refine hmul.trans_eq ?_
          by_cases hn0 : mNorm gm f₀ x = 0
          · dsimp only
            rw [hn0, Real.zero_rpow hp0.ne', sq, zero_mul, mul_zero, mul_zero]
          · have hnpos : 0 < mNorm gm f₀ x :=
              lt_of_le_of_ne (metricGradNorm_nonneg _ _ _) (Ne.symm hn0)
            rw [← Real.rpow_natCast _ 2]
            calc mNorm gm f₀ x ^ (p - 2) * (mScal gm x / p * mNorm gm f₀ x ^ (2 : ℝ))
                = (mScal gm x / p) * (mNorm gm f₀ x ^ (p - 2) * mNorm gm f₀ x ^ (2 : ℝ)) := by
                  ring
              _ = (mScal gm x / p) * mNorm gm f₀ x ^ p := by
                  rw [← Real.rpow_add hnpos]; congr 2; ring
    · exact (hcont_gnorm.continuousAt.rpow_const (Or.inl h0)).mul hcont_Ric_grad.continuousAt
  have hpow_sq (x : M) : mNorm gm f₀ x ^ p = mNorm gm f₀ x ^ (p - 2) * mNormSq gm f₀ x := by
    by_cases hn0 : mNorm gm f₀ x = 0
    · rw [hn0, Real.zero_rpow hp0.ne', ← metricGradNorm_sq, hn0, sq, zero_mul, mul_zero]
    · rw [← metricGradNorm_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_add (lt_of_le_of_ne
        (metricGradNorm_nonneg _ _ _) (Ne.symm hn0))]; congr 1; ring
  have hneg_eq : (fun x : M ↦ -(mNorm gm f₀ x ^ (p - 2) *
      (p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) - mScal gm x * mNormSq gm f₀ x))) =
      fun x : M ↦ mNorm gm f₀ x ^ p * mScal gm x -
        p * (mNorm gm f₀ x ^ (p - 2) * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x)) :=
    funext fun x ↦ by rw [hpow_sq x]; ring
  have hcont_neg : Continuous fun x : M ↦ -(mNorm gm f₀ x ^ (p - 2) *
      (p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) - mScal gm x * mNormSq gm f₀ x)) := by
    rw [hneg_eq]
    exact ((hcont_gnorm.rpow_const fun _ ↦ Or.inr hp0.le).mul hcont_scal).sub
      (continuous_const.mul hcont_rpow)
  have hdiff_pos (x : M) (hgx : mGrad gm f₀ x ≠ 0) :
      0 < mScal gm x * mNormSq gm f₀ x - p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) := by
    rw [← norm_sq_metricGrad]
    have hlt := mul_lt_mul_of_pos_left (hpinch_at x (mGrad gm f₀ x) hgx).2 hp0
    have hdiv : p * (mScal gm x / p * gm.inner x (mGrad gm f₀ x) (mGrad gm f₀ x)) =
        mScal gm x * gm.inner x (mGrad gm f₀ x) (mGrad gm f₀ x) := by field_simp [hp0.ne']
    linarith
  have hnn_neg (x : M) : 0 ≤ -(mNorm gm f₀ x ^ (p - 2) *
      (p * mRic gm x (mGrad gm f₀ x) (mGrad gm f₀ x) - mScal gm x * mNormSq gm f₀ x)) := by
    by_cases hgrad0 : mGrad gm f₀ x = 0
    · rw [hgrad0, ← norm_sq_metricGrad, hgrad0, map_zero]; simp
    · rw [← mul_neg, neg_sub]
      exact mul_nonneg (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) _) (hdiff_pos x hgrad0).le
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
    (metricGradNorm_nonneg _ _ _) fun h0 ↦ hy₀ (metricGrad_eq_zero_of_norm_zero' gm h0.symm)
  have hpos := integral_pos_of_continuous_nonneg_of_pos' gm hcont_neg hnn_neg (by
    rw [← mul_neg, neg_sub]
    exact mul_pos (Real.rpow_pos_of_pos hy₀_norm _) (hdiff_pos y₀ hy₀))
  rwa [integral_neg, neg_pos] at hpos

private lemma norma1_local_deriv_lt [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → RMet} {p T σ₀ T' : ℝ} (hp : 1 < p) (_hT : 0 < T) (hdim : 1 ≤ finrank ℝ E)
    (hσ₀ : 0 < σ₀) (hT'_ric : T' ≤ p ^ 2 / (2 * (finrank ℝ E : ℝ) * σ₀)) (hT'_T : T' ≤ T)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic (g t) x v v ∧ mRic (g t) x v v < (mScal (g t) x / p) * (g t).inner x v v)
    (hR_le : ∀ t ∈ Ico 0 T', ∀ x : M,
      mScal (g t) x ≤ (σ₀⁻¹ - (2 * (finrank ℝ E : ℝ) / p ^ 2) * t)⁻¹)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T') :
    let n : ℝ := (finrank ℝ E : ℝ)
    let a : ℝ := n / p ^ 2
    ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = firstPLaplaceEigenvalue (g t₀) p ∧
      (∀ t ∈ Ico 0 T' ∩ Ioo (t₀ - η) (t₀ + η), firstPLaplaceEigenvalue (g t) p ≤ G t) ∧
      G'₀ < -((-riccatiPowerWeight σ₀ a t₀ / (σ₀⁻¹ - 2 * a * t₀)) /
        riccatiPowerWeight σ₀ a t₀) * G t₀ := by
  intro n a
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_pos : 0 < n := Nat.cast_pos.mpr hdim
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ht₀_ric : t₀ < 1 / (2 * a * σ₀) := by
    have heq : 1 / (2 * a * σ₀) = p ^ 2 / (2 * n * σ₀) := by
      dsimp only [a]; field_simp [hn_pos.ne', hp0.ne', hσ₀.ne']
    exact heq.symm ▸ ht₀.2.trans_le hT'_ric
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
      (∫ x, |f t₀ x| ^ p * Manifold.metricBilinTrace (g t₀) (mRic (g t₀)) x
        ∂metricRiemannianVolume I M (g t₀)) +
    ∫ x, mNorm (g t₀) (f t₀) x ^ (p - 2) *
      (p * mRic (g t₀) x (mGrad (g t₀) (f t₀) x) (mGrad (g t₀) (f t₀) x) -
        Manifold.metricBilinTrace (g t₀) (mRic (g t₀)) x * mNormSq (g t₀) (f t₀) x)
      ∂metricRiemannianVolume I M (g t₀)
  refine ⟨generalSmoothEigenvalueFun g p f, G'₀, η, hη, hGd,
    generalSmoothEigenvalueFun_eq_of_eigenfunction g heig, hGdom, ?_⟩
  rw [riccatiPowerWeight_deriv_div hσ₀ ha_pos ht₀_ric,
    generalSmoothEigenvalueFun_eq_of_eigenfunction g heig]
  have hcont_scal : Continuous fun x : M ↦ mScal (g t₀) x :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t₀).toRiemannianMetric⟩
    (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hcont_ft : Continuous (fun x : M ↦ |f t₀ x| ^ p) :=
    heig.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hI1 : ∫ x, |f t₀ x| ^ p * Manifold.metricBilinTrace (g t₀) (mRic (g t₀)) x
        ∂metricRiemannianVolume I M (g t₀) ≤
      (σ₀⁻¹ - 2 * a * t₀)⁻¹ := by
    simp_rw [Manifold.metricBilinTrace_ricciCLM]
    have _ := isFiniteMeasure_metricRiemannianVolume (g t₀)
    have hhi1 : Integrable (fun x ↦ |f t₀ x| ^ p * mScal (g t₀) x)
        (metricRiemannianVolume I M (g t₀)) :=
      (hcont_ft.mul hcont_scal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hhi2 : Integrable (fun x ↦ |f t₀ x| ^ p * (σ₀⁻¹ - 2 * a * t₀)⁻¹)
        (metricRiemannianVolume I M (g t₀)) :=
      (hcont_ft.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hR_le' (x : M) : mScal (g t₀) x ≤ (σ₀⁻¹ - 2 * a * t₀)⁻¹ := by
      have h1 := hR_le t₀ (Ioo_subset_Ico_self ht₀) x
      rwa [show 2 * a = 2 * n / p ^ 2 from by dsimp only [a]; ring]
    have hmono := integral_mono hhi1 hhi2 fun x ↦
      mul_le_mul_of_nonneg_left (hR_le' x) (Real.rpow_nonneg (abs_nonneg _) p)
    rwa [integral_mul_const, heig.integral_abs_rpow_eq_one, one_mul] at hmono
  have hI2 := norma1_pinch_integral_neg (g t₀) hp hdim heig (hpinch t₀ (Ioo_subset_Ico_self ht₀T))
  have hmul_le : firstPLaplaceEigenvalue (g t₀) p *
        (∫ x, |f t₀ x| ^ p * Manifold.metricBilinTrace (g t₀) (mRic (g t₀)) x
          ∂metricRiemannianVolume I M (g t₀)) ≤
      firstPLaplaceEigenvalue (g t₀) p * (σ₀⁻¹ - 2 * a * t₀)⁻¹ :=
    mul_le_mul_of_nonneg_left hI1 (firstPLaplaceEigenvalue_pos (g t₀) hp hdim).le
  have hneg_eq : -(-1 / (σ₀⁻¹ - 2 * a * t₀)) * firstPLaplaceEigenvalue (g t₀) p =
      firstPLaplaceEigenvalue (g t₀) p * (σ₀⁻¹ - 2 * a * t₀)⁻¹ := by ring
  dsimp only [G'₀]; rw [hneg_eq]; linarith

/-- **Theorem 4.3 (`\label{norma1}`, `main.tex:1109–1186`)**: under `0 ≤ Ric < (R / p) g` on
`[0, T)` (`p > 1`), the Riccati-weighted first `p`-Laplace eigenvalue
`t ↦ \lambda_{1,p}(g(t)) * riccatiPowerWeight σ₀ (n / p²) t` is strictly decreasing on `[0, T')`,
where `σ₀ := \sup_M R(0)` and `T' := \min (p² / (2 n σ₀)) T`. -/
theorem firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_riccatiPowerWeight
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM (g t) x v v ∧
        metricRicciCLM (g t) x v v < (metricScalarCurvature (g t) x / p) * (g t).inner x v v) :
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let n : ℝ := (finrank ℝ E : ℝ)
    let T' : ℝ := min (p ^ 2 / (2 * n * σ₀)) T
    StrictAntiOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * riccatiPowerWeight σ₀ (n / p ^ 2) t)
      (Ico 0 T') := by
  intro σ₀ n T'
  by_cases hT' : T' ≤ 0
  · have hemp : Ico 0 T' = ∅ := Ico_eq_empty (not_lt.mpr hT')
    exact fun _ hx ↦ absurd hx (by rw [hemp]; simp)
  have hT'_pos : 0 < T' := lt_of_not_ge hT'
  have hTp : 0 < T := hT'_pos.trans_le (min_le_right _ _)
  have hle := ricciFlow_scalarCurvature_le_riccati_of_pinch hp hg hpinch
  obtain ⟨hdim, hσ₀_pos, _⟩ := hle.1 hT'_pos
  have hR_le' : ∀ t ∈ Ico 0 T', ∀ x : M, mScal (g t) x ≤ (σ₀⁻¹ - (2 * n / p ^ 2) * t)⁻¹ :=
    fun t ht x ↦ (hle.2 t ht x).2
  have ha_pos : 0 < n / p ^ 2 :=
    div_pos (Nat.cast_pos.mpr hdim) (sq_pos_of_pos (zero_lt_one.trans hp))
  have hric_eq : 1 / (2 * (n / p ^ 2) * σ₀) = p ^ 2 / (2 * n * σ₀) := by
    field_simp [(Nat.cast_pos.mpr hdim).ne', (zero_lt_one.trans hp).ne', hσ₀_pos.ne']
  have hg_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico 0 T' ×ˢ univ) :=
    hg.smooth.mono (prod_mono (Ico_subset_Ico_right (min_le_right _ _)) Subset.rfl)
  exact strictAntiOn_mul_of_locally_dominated_deriv_lt
    (continuousOn_firstPLaplaceEigenvalue hp hdim hg_sm.continuousOn)
    (fun t ht ↦ riccatiPowerWeight_pos hσ₀_pos ha_pos
      (hric_eq ▸ ht.2.trans_le (min_le_left _ _)))
    (fun t ht ↦ hasDerivAt_riccatiPowerWeight hσ₀_pos ha_pos
      (hric_eq ▸ ht.2.trans_le (min_le_left _ _)))
    fun t₀ ht₀ ↦ norma1_local_deriv_lt hp hTp hdim hσ₀_pos (min_le_left _ _) (min_le_right _ _)
      hg hpinch hR_le' ht₀

/-- Literal `main.tex:1118–1120` power-weight form of **Theorem 4.3**:
`t ↦ \lambda_{1,p}(g(t)) * (σ₀⁻¹ - (2 n / p²) t)^{p² / (2 n)}` is strictly decreasing on
`[0, T')`. -/
theorem firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_norma1
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM (g t) x v v ∧
        metricRicciCLM (g t) x v v < (metricScalarCurvature (g t) x / p) * (g t).inner x v v) :
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let n : ℝ := (finrank ℝ E : ℝ)
    let T' : ℝ := min (p ^ 2 / (2 * n * σ₀)) T
    StrictAntiOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        (σ₀⁻¹ - (2 * n / p ^ 2) * t) ^ (p ^ 2 / (2 * n))) (Ico 0 T') := by
  intro σ₀ n T'
  by_cases hT' : T' ≤ 0
  · have hemp : Ico 0 T' = ∅ := Ico_eq_empty (not_lt.mpr hT')
    exact fun _ hx ↦ absurd hx (by rw [hemp]; simp)
  have ⟨hdim, _, _⟩ := (ricciFlow_scalarCurvature_le_riccati_of_pinch hp hg hpinch).1
    (lt_of_not_ge hT')
  have heq : (fun t : ℝ ↦ firstPLaplaceEigenvalue (g t) p *
        (σ₀⁻¹ - (2 * n / p ^ 2) * t) ^ (p ^ 2 / (2 * n))) =
      fun t ↦ firstPLaplaceEigenvalue (g t) p * riccatiPowerWeight σ₀ (n / p ^ 2) t := by
    funext t; congr 1
    rw [riccatiPowerWeight_def]
    congr 1
    · ring
    · field_simp [(Nat.cast_pos.mpr hdim).ne', (zero_lt_one.trans hp).ne']
  rw [heq]
  exact firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_riccatiPowerWeight hp hg hpinch

/-- Almost-everywhere differentiability in **Theorem 4.3** on `[0, T')`. -/
theorem norma1_ae_differentiable_Ico
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM (g t) x v v ∧
        metricRicciCLM (g t) x v v < (metricScalarCurvature (g t) x / p) * (g t).inner x v v) :
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let n : ℝ := (finrank ℝ E : ℝ)
    let T' : ℝ := min (p ^ 2 / (2 * n * σ₀)) T
    ∀ᵐ t ∂volume.restrict (Ico 0 T'),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  intro σ₀ n T'
  by_cases hT' : T' ≤ 0
  · have hemp : Ico 0 T' = ∅ := Ico_eq_empty (not_lt.mpr hT')
    rw [hemp, Measure.restrict_empty]; simp
  have hT'_pos : 0 < T' := lt_of_not_ge hT'
  have ⟨hdim, hσ₀_pos, _⟩ := (ricciFlow_scalarCurvature_le_riccati_of_pinch hp hg hpinch).1 hT'_pos
  have ha_pos : 0 < n / p ^ 2 :=
    div_pos (Nat.cast_pos.mpr hdim) (sq_pos_of_pos (zero_lt_one.trans hp))
  have hric_eq : 1 / (2 * (n / p ^ 2) * σ₀) = p ^ 2 / (2 * n * σ₀) := by
    field_simp [(Nat.cast_pos.mpr hdim).ne', (zero_lt_one.trans hp).ne', hσ₀_pos.ne']
  have hanti := firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_riccatiPowerWeight hp hg hpinch
  exact ae_differentiableAt_of_antitoneOn_mul_pos hanti.antitoneOn
    (fun t ht ↦ (hasDerivAt_riccatiPowerWeight hσ₀_pos ha_pos
      (hric_eq ▸ ht.2.trans_le (min_le_left _ _))).differentiableAt)
    (fun t ht ↦ (riccatiPowerWeight_pos hσ₀_pos ha_pos
      (hric_eq ▸ ht.2.trans_le (min_le_left _ _))).ne')

end Theorem43

/-! ### 2. Corollary 4.4: Three-Dimensional Initial Pinching Preservation -/

section Corollary44

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "mkBil" => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
local notation "mRic" => metricRicciCLM
local notation "mScal" => metricScalarCurvature

private lemma exists_uniform_pinch_constant_of_strict_initial
    [CompactSpace M] [ConnectedSpace M] (hdim : finrank ℝ E = 3)
    (g0 : RMet) {p : ℝ} (hp : 1 < p) (hp3 : p < 3)
    (hpinch0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ mRic g0 x v v ∧ mRic g0 x v v < (mScal g0 x / p) * g0.inner x v v) :
    ∃ γ : ℝ, 1 / 3 ≤ γ ∧ γ < 1 / p ∧
      ∀ (x : M) (v : TangentSpace I x), mRic g0 x v v ≤ γ * mScal g0 x * g0.inner x v v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h13_lt : (1 / 3 : ℝ) < 1 / p := one_div_lt_one_div_of_lt hp0 hp3
  have hn : 1 ≤ finrank ℝ E := by omega
  have hR0_pos : ∀ x : M, 0 < mScal g0 x := fun x ↦
    (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hn g0 hp0 (hpinch0 x)).1
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g0.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g0
  have hK_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    exact ⟨‖u‖⁻¹ • u, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
  have hlocal : ∀ x₀ : M, ∃ W : Set M, ∃ γ_x : ℝ,
      W ∈ 𝓝 x₀ ∧ γ_x < 1 / p ∧
        ∀ y ∈ W, ∀ v : TangentSpace I y, mRic g0 y v v ≤ γ_x * mScal g0 y * g0.inner y v v := by
    intro x₀
    let e := trivializationAt E (TangentSpace I) x₀
    let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
    let U : Set M := e.baseSet ∩ eB.baseSet
    have hU_open : IsOpen U := e.open_baseSet.inter eB.open_baseSet
    have hx₀U : x₀ ∈ U :=
      ⟨mem_baseSet_trivializationAt _ _ x₀, mem_baseSet_trivializationAt _ _ x₀⟩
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
    let G : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦ (eB ⟨y, g0.inner y⟩).2
    let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦ (eB ⟨y, mRic g0 y⟩).2
    have hG_cont : ContinuousAt G x₀ :=
      ((FiberBundle.continuousAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ mkBil z (g0.inner z))).mp g0.contMDiff.continuous.continuousAt).2
    have hRic_tot : Continuous fun z : M ↦ mkBil z (mRic g0 z) :=
      (contMDiff_ricciTensorCLM I M).continuous.congr fun z ↦
        congrArg (mkBil z) (metricRicciCLM_eq_ricciTensorCLM g0 (fun _ _ _ ↦ rfl) z).symm
    have hB_cont : ContinuousAt B x₀ :=
      ((FiberBundle.continuousAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ mkBil z (mRic g0 z))).mp hRic_tot.continuousAt).2
    have hR_cont : ContinuousAt (fun y : M ↦ mScal g0 y) x₀ :=
      (contMDiff_metricScalarCurvature_slice g0).continuous.continuousAt
    have hG0_cont : ContinuousOn (fun u : E ↦ G x₀ u u) (Metric.sphere (0 : E) 1) :=
      ((G x₀).continuous.clm_apply continuous_id).continuousOn
    have hB0_cont : ContinuousOn (fun u : E ↦ B x₀ u u) (Metric.sphere (0 : E) 1) :=
      ((B x₀).continuous.clm_apply continuous_id).continuousOn
    have hG0_pos : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < G x₀ u u := fun u hu ↦ by
      dsimp only [G]
      rw [hcoord g0.inner hx₀U u]
      refine g0.pos x₀ _ fun h ↦ (show u ≠ 0 from fun h0 ↦ by simp [h0] at hu) ?_
      have h1 : e.symm x₀ u = 0 := by rwa [e.symmL_apply hx₀U.1] at h
      have h2 := congrArg Prod.snd (e.apply_mk_symm hx₀U.1 u)
      rw [h1] at h2; exact h2.symm.trans (map_zero (e.linearEquivAt ℝ x₀ hx₀U.1))
    obtain ⟨u_m, hu_mS, hm₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hK_ne hG0_cont
    set m₀ : ℝ := G x₀ u_m u_m
    have hm₀_pos : 0 < m₀ := hG0_pos u_m hu_mS
    let φ₀ : E → ℝ := fun u ↦ B x₀ u u / (mScal g0 x₀ * G x₀ u u)
    have hφ₀_cont : ContinuousOn φ₀ (Metric.sphere (0 : E) 1) :=
      hB0_cont.div (continuousOn_const.mul hG0_cont) fun u hu ↦
        (mul_pos (hR0_pos x₀) (hG0_pos u hu)).ne'
    obtain ⟨u₀, hu₀S, hγ₀_max⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMaxOn hK_ne hφ₀_cont
    set γ₀ : ℝ := φ₀ u₀
    have hγ₀_lt : γ₀ < 1 / p := by
      have hden0 : 0 < mScal g0 x₀ * G x₀ u₀ u₀ := mul_pos (hR0_pos x₀) (hG0_pos u₀ hu₀S)
      dsimp only [γ₀, φ₀, B, G]
      rw [div_lt_iff₀ hden0, hcoord (mRic g0) hx₀U u₀, hcoord g0.inner hx₀U u₀]
      have hne0 : e.symmL ℝ x₀ u₀ ≠ 0 := fun h ↦ by
        have h1 : e.symm x₀ u₀ = 0 := by rwa [e.symmL_apply hx₀U.1] at h
        have h2 := congrArg Prod.snd (e.apply_mk_symm hx₀U.1 u₀)
        rw [h1] at h2
        have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀S
        exact hu₀_ne (h2.symm.trans (map_zero (e.linearEquivAt ℝ x₀ hx₀U.1)))
      have hlt := (hpinch0 x₀ (e.symmL ℝ x₀ u₀) hne0).2
      exact hlt.trans_eq (by ring)
    let γ₁ : ℝ := (γ₀ + 1 / p) / 2
    have hγ₀₁ : γ₀ < γ₁ := by dsimp only [γ₁]; linarith
    have hγ₁p : γ₁ < 1 / p := by dsimp only [γ₁]; linarith
    set η₀ : ℝ := (γ₁ - γ₀) * (mScal g0 x₀ * m₀)
    have hη₀_pos : 0 < η₀ := mul_pos (sub_pos.mpr hγ₀₁) (mul_pos (hR0_pos x₀) hm₀_pos)
    let err : M → ℝ := fun y ↦
      ‖B y - B x₀‖ + |γ₁| * (|mScal g0 x₀ - mScal g0 y| * ‖G x₀‖ + |mScal g0 y| * ‖G x₀ - G y‖)
    have herr_cont : ContinuousAt err x₀ := by
      have h1 : ContinuousAt (fun y : M ↦ ‖B y - B x₀‖) x₀ :=
        (hB_cont.sub continuousAt_const).norm
      have h2 : ContinuousAt (fun y : M ↦ |mScal g0 x₀ - mScal g0 y| * ‖G x₀‖) x₀ :=
        ((continuousAt_const.sub hR_cont).abs).mul continuousAt_const
      have h3 : ContinuousAt (fun y : M ↦ |mScal g0 y| * ‖G x₀ - G y‖) x₀ :=
        hR_cont.abs.mul (continuousAt_const.sub hG_cont).norm
      exact h1.add (continuousAt_const.mul (h2.add h3))
    have herr0 : err x₀ = 0 := by simp [err]
    have hW_mem : U ∩ err ⁻¹' Iio η₀ ∈ 𝓝 x₀ :=
      inter_mem (hU_open.mem_nhds hx₀U)
        (herr_cont.preimage_mem_nhds (by simpa only [herr0] using Iio_mem_nhds hη₀_pos))
    refine ⟨U ∩ err ⁻¹' Iio η₀, γ₁, hW_mem, hγ₁p, fun y ⟨hyU, hy_err⟩ v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · let w : E := e.continuousLinearMapAt ℝ y v
      have hw_eq : e.symmL ℝ y w = v := by
        rw [e.symmL_apply hyU.1]; dsimp only [w]
        rw [e.continuousLinearMapAt_apply ℝ, e.linearMapAt_apply]
        simp only [hyU.1, ↓reduceIte]; exact e.symm_apply_apply_mk hyU.1 v
      have hw0 : w ≠ 0 := fun h ↦ hv (by rw [← hw_eq, h, map_zero])
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : E := ‖w‖⁻¹ • w
      have huS : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
      have hu_norm : ‖u‖ = 1 := by simpa using huS
      have hvu : v = ‖w‖ • e.symmL ℝ y u := by
        rw [← hw_eq]; simp [u, map_smul, smul_smul, mul_inv_cancel₀ hwn.ne']
      have hRic_u : mRic g0 y v v = ‖w‖ ^ 2 * B y u u := by
        conv_lhs => rw [hvu]
        simp only [map_smul, smul_apply, smul_eq_mul]
        dsimp only [B]; rw [← hcoord (mRic g0) hyU u]; ring
      have hg_u : g0.inner y v v = ‖w‖ ^ 2 * G y u u := by
        conv_lhs => rw [hvu]
        simp only [map_smul, smul_apply, smul_eq_mul]
        dsimp only [G]; rw [← hcoord g0.inner hyU u]; ring
      have hBdiff : B y u u - B x₀ u u ≤ ‖B y - B x₀‖ := by
        have hbd : |(B y - B x₀) u u| ≤ ‖B y - B x₀‖ := by
          simpa only [Real.norm_eq_abs, hu_norm, mul_one] using (B y - B x₀).le_opNorm₂ u u
        have hsub : (B y - B x₀) u u = B y u u - B x₀ u u := by
          simp only [_root_.sub_apply]
        rw [← hsub]
        exact le_abs_self _ |>.trans hbd
      have hG0_bd : |G x₀ u u| ≤ ‖G x₀‖ := by
        simpa only [Real.norm_eq_abs, hu_norm, mul_one] using (G x₀).le_opNorm₂ u u
      have hGdiff_bd : |(G x₀ - G y) u u| ≤ ‖G x₀ - G y‖ := by
        simpa only [Real.norm_eq_abs, hu_norm, mul_one] using (G x₀ - G y).le_opNorm₂ u u
      have hRG_diff : |mScal g0 x₀ * G x₀ u u - mScal g0 y * G y u u| ≤
          |mScal g0 x₀ - mScal g0 y| * ‖G x₀‖ + |mScal g0 y| * ‖G x₀ - G y‖ := by
        have hsplit : mScal g0 x₀ * G x₀ u u - mScal g0 y * G y u u =
            (mScal g0 x₀ - mScal g0 y) * G x₀ u u + mScal g0 y * (G x₀ - G y) u u := by
          simp only [_root_.sub_apply]; ring
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hG0_bd (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hGdiff_bd (abs_nonneg _))
      have h_mul_rg : γ₁ * (mScal g0 x₀ * G x₀ u u - mScal g0 y * G y u u) ≤
          |γ₁| * (|mScal g0 x₀ - mScal g0 y| * ‖G x₀‖ + |mScal g0 y| * ‖G x₀ - G y‖) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hRG_diff (abs_nonneg _))
      have h0_bound : B x₀ u u - γ₁ * (mScal g0 x₀ * G x₀ u u) ≤ -η₀ := by
        have hden : 0 < mScal g0 x₀ * G x₀ u u := mul_pos (hR0_pos x₀) (hG0_pos u huS)
        have h1 : B x₀ u u ≤ γ₀ * (mScal g0 x₀ * G x₀ u u) :=
          (div_le_iff₀ hden).mp
            (show B x₀ u u / (mScal g0 x₀ * G x₀ u u) ≤ γ₀ from hγ₀_max huS)
        have h2 : m₀ ≤ G x₀ u u := hm₀_min huS
        have h3 : η₀ ≤ (γ₁ - γ₀) * (mScal g0 x₀ * G x₀ u u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hR0_pos x₀).le)
            (sub_pos.mpr hγ₀₁).le
        linarith
      have hy_bound : B y u u ≤ γ₁ * (mScal g0 y * G y u u) := by
        have herr_lt : err y < η₀ := hy_err
        dsimp only [err] at herr_lt
        linarith
      rw [hRic_u, hg_u]
      nlinarith [sq_nonneg ‖w‖]
  choose W γ_x hW_nhds hγ_lt hbound using hlocal
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover W fun x _ ↦ hW_nhds x
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₁, hx₁, _⟩ := Set.mem_iUnion₂.mp (hs (mem_univ x₀))
    exact ⟨x₁, hx₁⟩
  let γ := max (1 / 3) (s.sup' hs_ne γ_x)
  refine ⟨γ, le_max_left _ _, max_lt h13_lt ?_, fun x v ↦ ?_⟩
  · rw [Finset.sup'_lt_iff]; exact fun x₁ _ ↦ hγ_lt x₁
  · obtain ⟨x₁, hx₁, hxW⟩ := Set.mem_iUnion₂.mp (hs (mem_univ x))
    have h1 := hbound x₁ x hxW v
    have hγ_ge : γ_x x₁ ≤ γ := (Finset.le_sup' γ_x hx₁).trans (le_max_right _ _)
    have hgin_nn : 0 ≤ g0.inner x v v := by
      by_cases hv : v = 0
      · subst hv; simp
      · exact (g0.pos x v hv).le
    have hm_nn : 0 ≤ mScal g0 x * g0.inner x v v := mul_nonneg (hR0_pos x).le hgin_nn
    calc mRic g0 x v v ≤ γ_x x₁ * mScal g0 x * g0.inner x v v := h1
      _ = γ_x x₁ * (mScal g0 x * g0.inner x v v) := by ring
      _ ≤ γ * (mScal g0 x * g0.inner x v v) := mul_le_mul_of_nonneg_right hγ_ge hm_nn
      _ = γ * mScal g0 x * g0.inner x v v := by ring

/-- **Three-dimensional strict upper pinching preservation**: if `dim M = 3`, `1 < p < 3`, and
`0 ≤ Ric(0) < (R(0) / p) g(0)` on closed connected `M`, then `0 ≤ Ric(t) < (R(t) / p) g(t)`
persists for all `t ∈ [0, T)`. -/
theorem ricciFlow_pinch_preserved_dim_three
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hp3 : p < 3) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM (g 0) x v v ∧
        metricRicciCLM (g 0) x v v < (metricScalarCurvature (g 0) x / p) * (g 0).inner x v v) :
    ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM (g t) x v v ∧
        metricRicciCLM (g t) x v v < (metricScalarCurvature (g t) x / p) * (g t).inner x v v := by
  intro t ht x v hv
  have hn : 1 ≤ finrank ℝ E := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hR0_pos : ∀ y : M, 0 < mScal (g 0) y := fun y ↦
    (ricci_upper_pinch_pos_scalarCurvature_and_lt_dim hn (g 0) hp0 (hpinch0 y)).1
  have hRic0 : ∀ y (w : TangentSpace I y), 0 ≤ mRic (g 0) y w w := fun y w ↦ by
    by_cases hw : w = 0
    · subst hw; simp
    · exact (hpinch0 y w hw).1
  obtain ⟨γ, hγ3, hγp, hbound0⟩ :=
    exists_uniform_pinch_constant_of_strict_initial hdim (g 0) hp hp3 hpinch0
  have hRic_nn := Manifold.ricciFlow_ricci_nonneg_preserved_dim_three_on_Ico hdim ht.1 ht.2 hg hRic0
    t ⟨ht.1, le_rfl⟩ x v
  have hRic_le := Manifold.ricciFlow_ricci_le_div_scalar_preserved_dim_three_on_Ico
    hdim ht.1 ht.2 hg hγ3 hRic0 hbound0 t ⟨ht.1, le_rfl⟩ x v
  have hRt_pos : 0 < mScal (g t) x :=
    hg.scalarCurvature_pos_on_Ico ht.1 ht.2 hR0_pos t ⟨ht.1, le_rfl⟩ x
  have hg_pos : 0 < (g t).inner x v v := (g t).pos x v hv
  refine ⟨hRic_nn, hRic_le.trans_lt ?_⟩
  rw [show mScal (g t) x / p * (g t).inner x v v = (1 / p) * mScal (g t) x * (g t).inner x v v by
    ring]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hγp hRt_pos) hg_pos

/-- **Corollary 4.4 (`\label{T103aa}`, `main.tex:1191–1212`)**: on a closed connected
`3`-manifold (`1 < p < 3`), initial strict pinching `0 ≤ Ric(0) < (R(0) / p) g(0)` implies
that `t ↦ \lambda_{1,p}(g(t)) * (σ₀⁻¹ - (6 / p²) t)^{p² / 6}` is strictly decreasing on
`[0, T')`, where `σ₀ := \sup_M R(0)` and `T' := \min (p² / (6 σ₀)) T`. -/
theorem firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_dim_three
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hp3 : p < 3) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM (g 0) x v v ∧
        metricRicciCLM (g 0) x v v < (metricScalarCurvature (g 0) x / p) * (g 0).inner x v v) :
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let T' : ℝ := min (p ^ 2 / (6 * σ₀)) T
    StrictAntiOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
        (σ₀⁻¹ - (6 / p ^ 2) * t) ^ (p ^ 2 / 6)) (Ico 0 T') := by
  intro σ₀ T'
  have hpinch := ricciFlow_pinch_preserved_dim_three hdim hp hp3 hg hpinch0
  have hnorma := firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_norma1 hp hg hpinch
  dsimp only at hnorma
  have hcast : (finrank ℝ E : ℝ) = 3 := by rw [hdim]; norm_num
  have h1 : 2 * (finrank ℝ E : ℝ) / p ^ 2 = 6 / p ^ 2 := by rw [hcast]; ring
  have h2 : p ^ 2 / (2 * (finrank ℝ E : ℝ)) = p ^ 2 / 6 := by rw [hcast]; ring
  have h3 : 2 * (finrank ℝ E : ℝ) * σ₀ = 6 * σ₀ := by rw [hcast]; ring
  rwa [h1, h2, h3] at hnorma

/-- Almost-everywhere differentiability in **Corollary 4.4** on `[0, T')`. -/
theorem T103aa_ae_differentiable_Ico
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p T : ℝ} (hp : 1 < p) (hp3 : p < 3) (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hpinch0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM (g 0) x v v ∧
        metricRicciCLM (g 0) x v v < (metricScalarCurvature (g 0) x / p) * (g 0).inner x v v) :
    let σ₀ : ℝ := ⨆ x : M, metricScalarCurvature (g 0) x
    let T' : ℝ := min (p ^ 2 / (6 * σ₀)) T
    ∀ᵐ t ∂volume.restrict (Ico 0 T'),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  intro σ₀ T'
  have hpinch := ricciFlow_pinch_preserved_dim_three hdim hp hp3 hg hpinch0
  have hae := norma1_ae_differentiable_Ico hp hg hpinch
  dsimp only at hae
  have hcast : (finrank ℝ E : ℝ) = 3 := by rw [hdim]; norm_num
  have h3 : 2 * (finrank ℝ E : ℝ) * σ₀ = 6 * σ₀ := by rw [hcast]; ring
  rwa [h3] at hae

end Corollary44

/-! ### 3. Section 4 Remark (`main.tex:1201–1204`): `p = 2` vs. Positive Sectional Curvature -/

section SectionalCurvatureEquiv3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma sectionalCurvature_three_onb_eq
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) (x : M) (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x)) :
    (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x
        (b 0) (b 1) =
      (leviCivitaConnection I M).scalarCurvature x / 2 -
        (leviCivitaConnection I M).ricciTensor x (b 2) (b 2) := by
  have hdim_x : finrank ℝ (TangentSpace I x) = 3 := by rwa [finrank_tangentSpace]
  have hor01 : Orthonormal ℝ ![b 0, b 1] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [orthonormal_iff_ite.mp b.orthonormal]
  rw [CovariantDerivative.sectionalCurvature_eq_of_orthonormal (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) x (b 0) (b 1) hor01,
    ← CovariantDerivative.riemannCurvatureTensor_apply (leviCivitaConnection I M)
      x (b 0) (b 1) (b 1) (b 0),
    IsMetricCompatible.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three
      (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) x hdim_x]
  rw [kulkarniNomizu_apply]
  have hb00 : innerₗ (TangentSpace I x) (b 0) (b 0) = 1 := by
    simp [innerₗ_apply_apply, b.orthonormal.1 0]
  have hb11 : innerₗ (TangentSpace I x) (b 1) (b 1) = 1 := by
    simp [innerₗ_apply_apply, b.orthonormal.1 1]
  have hb01 : innerₗ (TangentSpace I x) (b 0) (b 1) = 0 := by
    simp [innerₗ_apply_apply, orthonormal_iff_ite.mp b.orthonormal (0 : Fin 3) 1]
  have hb10 : innerₗ (TangentSpace I x) (b 1) (b 0) = 0 := by
    simp [innerₗ_apply_apply, orthonormal_iff_ite.mp b.orthonormal (1 : Fin 3) 0]
  rw [hb00, hb11, hb01, hb10]
  simp only [mul_one, mul_zero, sub_zero, CovariantDerivative.schoutenTensor_apply, hdim_x]
  have hR_sum : (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).ricciTensor x (b 0) (b 0) +
        (leviCivitaConnection I M).ricciTensor x (b 1) (b 1) +
        (leviCivitaConnection I M).ricciTensor x (b 2) (b 2) := by
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b, Fin.sum_univ_three]
  simp only [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]
  rw [hR_sum]
  norm_num
  ring

omit [T2Space M] [IsManifold I ∞ M] in
private def mk_onb_three {x : M}
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) {e₁ e₂ e₃ : TangentSpace I x}
    (hn1 : ‖e₁‖ = 1) (hn2 : ‖e₂‖ = 1) (hn3 : ‖e₃‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h13 : inner ℝ e₁ e₃ = 0) (h23 : inner ℝ e₂ e₃ = 0) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
  let hor : Orthonormal ℝ ![e₁, e₂, e₃] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hn1, hn2, hn3, h12, h13, h23, real_inner_comm]
  let hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![e₁, e₂, e₃]) := by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hor.linearIndependent, Fintype.card_fin, finrank_tangentSpace, hdim]
  OrthonormalBasis.mk hor hspan

omit [T2Space M] [IsManifold I ∞ M] in
private lemma mk_onb_three_zero {x : M}
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) {e₁ e₂ e₃ : TangentSpace I x}
    (hn1 : ‖e₁‖ = 1) (hn2 : ‖e₂‖ = 1) (hn3 : ‖e₃‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h13 : inner ℝ e₁ e₃ = 0) (h23 : inner ℝ e₂ e₃ = 0) :
    mk_onb_three hdim hn1 hn2 hn3 h12 h13 h23 0 = e₁ := by
  dsimp only [mk_onb_three]
  rw [OrthonormalBasis.coe_mk]
  rfl

omit [T2Space M] [IsManifold I ∞ M] in
private lemma mk_onb_three_one {x : M}
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) {e₁ e₂ e₃ : TangentSpace I x}
    (hn1 : ‖e₁‖ = 1) (hn2 : ‖e₂‖ = 1) (hn3 : ‖e₃‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h13 : inner ℝ e₁ e₃ = 0) (h23 : inner ℝ e₂ e₃ = 0) :
    mk_onb_three hdim hn1 hn2 hn3 h12 h13 h23 1 = e₂ := by
  dsimp only [mk_onb_three]
  rw [OrthonormalBasis.coe_mk]
  rfl

omit [T2Space M] [IsManifold I ∞ M] in
private lemma mk_onb_three_two {x : M}
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) {e₁ e₂ e₃ : TangentSpace I x}
    (hn1 : ‖e₁‖ = 1) (hn2 : ‖e₂‖ = 1) (hn3 : ‖e₃‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h13 : inner ℝ e₁ e₃ = 0) (h23 : inner ℝ e₂ e₃ = 0) :
    mk_onb_three hdim hn1 hn2 hn3 h12 h13 h23 2 = e₃ := by
  dsimp only [mk_onb_three]
  rw [OrthonormalBasis.coe_mk]
  rfl

/-- **Section 4 Remark (`main.tex:1201–1204`, `RiemannianBundle` form)**: at a point `x` of a
smooth Riemannian `3`-manifold, `0 ≤ Ric_x < (R_x / 2) g_x` holds iff every tangent `2`-plane at
`x` has strictly positive sectional curvature. -/
theorem ricci_pinch_two_iff_sectionalCurvature_pos
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) (x : M) :
    (∀ v : TangentSpace I x, v ≠ 0 →
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v ∧
        (leviCivitaConnection I M).ricciTensor x v v <
          ((leviCivitaConnection I M).scalarCurvature x / 2) * inner ℝ v v) ↔
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        0 < (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v := by
  have hdim_x : finrank ℝ (TangentSpace I x) = 3 := by rwa [finrank_tangentSpace]
  constructor
  · intro hpinch u v huv
    have hu0 : u ≠ 0 := huv.ne_zero (0 : Fin 2)
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let e₁ : TangentSpace I x := ‖u‖⁻¹ • u
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hun.ne']
    let w : TangentSpace I x := v - inner ℝ v e₁ • e₁
    have hw0 : w ≠ 0 := by
      intro hwz
      have hv_eq : v = (inner ℝ v e₁ * ‖u‖⁻¹) • u := by
        have h1 : v = inner ℝ v e₁ • e₁ := sub_eq_zero.mp hwz
        conv_lhs => rw [h1]; dsimp only [e₁]; rw [smul_smul]
      have hdep := huv.eq_zero_of_pair (s := -(inner ℝ v e₁ * ‖u‖⁻¹)) (t := 1) (by
        rw [neg_smul, one_smul, neg_add_eq_zero]; exact hv_eq.symm)
      exact one_ne_zero hdep.2
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let e₂ : TangentSpace I x := ‖w‖⁻¹ • w
    have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ hwn.ne']
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by
      rw [real_inner_comm]
      dsimp only [e₂, w]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one, sub_self, mul_zero]
    let S : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ {e₁, e₂}
    have hor12 : Orthonormal ℝ ![e₁, e₂] := by
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;> simp [he₁_norm, he₂_norm, he₁₂, real_inner_comm]
    have hS_dim : finrank ℝ S = 2 := by
      have hrange : ({e₁, e₂} : Set (TangentSpace I x)) = Set.range ![e₁, e₂] := by
        ext z; simp; tauto
      rw [show S = Submodule.span ℝ (Set.range ![e₁, e₂]) from by rw [← hrange],
        finrank_span_eq_card hor12.linearIndependent, Fintype.card_fin]
    have hW_dim : finrank ℝ (Sᗮ) = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal S
      omega
    have hW_nt : Nontrivial (Sᗮ) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨z, hz0⟩ := exists_ne (0 : Sᗮ)
    have hzn : 0 < ‖(z : TangentSpace I x)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hz0)
    let e₃ : TangentSpace I x := ‖(z : TangentSpace I x)‖⁻¹ • (z : TangentSpace I x)
    have he₃_mem : e₃ ∈ Sᗮ := Sᗮ.smul_mem _ z.2
    have he₃_norm : ‖e₃‖ = 1 := by simp [e₃, norm_smul, inv_mul_cancel₀ hzn.ne']
    have he₁₃ : inner ℝ e₁ e₃ = 0 :=
      he₃_mem e₁ (Submodule.subset_span (by simp))
    have he₂₃ : inner ℝ e₂ e₃ = 0 :=
      he₃_mem e₂ (Submodule.subset_span (by simp))
    let b := mk_onb_three hdim he₁_norm he₂_norm he₃_norm he₁₂ he₁₃ he₂₃
    have hb0 : b 0 = e₁ := mk_onb_three_zero hdim he₁_norm he₂_norm he₃_norm he₁₂ he₁₃ he₂₃
    have hb1 : b 1 = e₂ := mk_onb_three_one hdim he₁_norm he₂_norm he₃_norm he₁₂ he₁₃ he₂₃
    have hb2 : b 2 = e₃ := mk_onb_three_two hdim he₁_norm he₂_norm he₃_norm he₁₂ he₁₃ he₂₃
    have hK_eq : (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v =
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x (b 0) (b 1) := by
      rw [hb0, hb1]
      have h1 : (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v =
          (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) x e₁ v := by
        dsimp only [e₁]
        conv_rhs =>
          rw [← one_smul ℝ v, CovariantDerivative.sectionalCurvature_smul_smul
            (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
            x u v ‖u‖⁻¹ 1 (inv_ne_zero hun.ne') one_ne_zero]
      have h2 : (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x e₁ v =
          (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) x e₁ w := by
        dsimp only [w]
        rw [sub_eq_add_neg, ← neg_smul, CovariantDerivative.sectionalCurvature_add_smul_right]
      have h3 : (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x e₁ w =
          (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) x e₁ e₂ := by
        dsimp only [e₂]
        conv_rhs =>
          rw [← one_smul ℝ e₁, CovariantDerivative.sectionalCurvature_smul_smul
            (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
            x e₁ w 1 ‖w‖⁻¹ one_ne_zero (inv_ne_zero hwn.ne')]
      rw [h1, h2, h3]
    rw [hK_eq, sectionalCurvature_three_onb_eq hdim x b, hb2]
    have he₃_ne : e₃ ≠ 0 := fun h ↦ by simp [h] at he₃_norm
    have hlt := (hpinch e₃ he₃_ne).2
    rw [real_inner_self_eq_norm_sq, he₃_norm, one_pow, mul_one] at hlt
    linarith
  · intro hK v hv
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e₁ : TangentSpace I x := ‖v‖⁻¹ • v
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hvn.ne']
    let S : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ {e₁}
    have hS_dim : finrank ℝ S = 1 := by
      have he₁0 : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁_norm
      exact finrank_span_singleton he₁0
    have hW_dim : finrank ℝ (Sᗮ) = 2 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal S
      omega
    let bW := (stdOrthonormalBasis ℝ (Sᗮ)).reindex (finCongr hW_dim)
    let e₂ : TangentSpace I x := (bW 0 : Sᗮ)
    let e₃ : TangentSpace I x := (bW 1 : Sᗮ)
    have he₂_norm : ‖e₂‖ = 1 := by
      change ‖bW 0‖ = 1; exact bW.orthonormal.1 0
    have he₃_norm : ‖e₃‖ = 1 := by
      change ‖bW 1‖ = 1; exact bW.orthonormal.1 1
    have he₂₃ : inner ℝ e₂ e₃ = 0 := by
      change inner ℝ (bW 0) (bW 1) = 0
      exact orthonormal_iff_ite.mp bW.orthonormal (0 : Fin 2) 1
    have he₁₂ : inner ℝ e₁ e₂ = 0 :=
      (bW 0).2 e₁ (Submodule.subset_span rfl)
    have he₁₃ : inner ℝ e₁ e₃ = 0 :=
      (bW 1).2 e₁ (Submodule.subset_span rfl)
    let b12 := mk_onb_three hdim he₁_norm he₂_norm he₃_norm he₁₂ he₁₃ he₂₃
    let b13 := mk_onb_three hdim he₁_norm he₃_norm he₂_norm he₁₃ he₁₂
      (by rw [real_inner_comm, he₂₃])
    let b23 := mk_onb_three hdim he₂_norm he₃_norm he₁_norm he₂₃
      (by rw [real_inner_comm, he₁₂]) (by rw [real_inner_comm, he₁₃])
    have hK12 : 0 < (leviCivitaConnection I M).scalarCurvature x / 2 -
        (leviCivitaConnection I M).ricciTensor x e₃ e₃ := by
      have h := sectionalCurvature_three_onb_eq hdim x b12
      dsimp only [b12] at h
      rw [mk_onb_three_zero, mk_onb_three_one, mk_onb_three_two] at h
      have hor12 : Orthonormal ℝ ![e₁, e₂] := by
        rw [orthonormal_iff_ite]; intro i j
        fin_cases i <;> fin_cases j <;> simp [he₁_norm, he₂_norm, he₁₂, real_inner_comm]
      linarith [hK e₁ e₂ hor12.linearIndependent]
    have hK13 : 0 < (leviCivitaConnection I M).scalarCurvature x / 2 -
        (leviCivitaConnection I M).ricciTensor x e₂ e₂ := by
      have h := sectionalCurvature_three_onb_eq hdim x b13
      dsimp only [b13] at h
      rw [mk_onb_three_zero, mk_onb_three_one, mk_onb_three_two] at h
      have hor13 : Orthonormal ℝ ![e₁, e₃] := by
        rw [orthonormal_iff_ite]; intro i j
        fin_cases i <;> fin_cases j <;> simp [he₁_norm, he₃_norm, he₁₃, real_inner_comm]
      linarith [hK e₁ e₃ hor13.linearIndependent]
    have hK23 : 0 < (leviCivitaConnection I M).scalarCurvature x / 2 -
        (leviCivitaConnection I M).ricciTensor x e₁ e₁ := by
      have h := sectionalCurvature_three_onb_eq hdim x b23
      dsimp only [b23] at h
      rw [mk_onb_three_zero, mk_onb_three_one, mk_onb_three_two] at h
      have hor23 : Orthonormal ℝ ![e₂, e₃] := by
        rw [orthonormal_iff_ite]; intro i j
        fin_cases i <;> fin_cases j <;> simp [he₂_norm, he₃_norm, he₂₃, real_inner_comm]
      linarith [hK e₂ e₃ hor23.linearIndependent]
    have hR_sum : (leviCivitaConnection I M).scalarCurvature x =
        (leviCivitaConnection I M).ricciTensor x e₁ e₁ +
          (leviCivitaConnection I M).ricciTensor x e₂ e₂ +
          (leviCivitaConnection I M).ricciTensor x e₃ e₃ := by
      rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b12, Fin.sum_univ_three]
      dsimp only [b12]
      rw [mk_onb_three_zero, mk_onb_three_one, mk_onb_three_two]
    have hRic1_pos : 0 < (leviCivitaConnection I M).ricciTensor x e₁ e₁ := by linarith
    have hRic1_lt : (leviCivitaConnection I M).ricciTensor x e₁ e₁ <
        (leviCivitaConnection I M).scalarCurvature x / 2 := by linarith
    have hv_eq : v = ‖v‖ • e₁ := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    have hRic_v : (leviCivitaConnection I M).ricciTensor x v v =
        ‖v‖ ^ 2 * (leviCivitaConnection I M).ricciTensor x e₁ e₁ := by
      conv_lhs => rw [hv_eq]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hRic_v, real_inner_self_eq_norm_sq]
    exact ⟨mul_nonneg (sq_nonneg _) hRic1_pos.le, by
      rw [mul_comm (_ / 2) (‖v‖ ^ 2)]; exact mul_lt_mul_of_pos_left hRic1_lt (sq_pos_of_pos hvn)⟩

/-- **Section 4 Remark (`main.tex:1201–1204`, `ContMDiffRiemannianMetric` form)**: at a point
`x` of a smooth Riemannian `3`-manifold `(M, g)`, `0 ≤ Ric_g(x) < (R_g(x) / 2) g_x` holds iff
every tangent `2`-plane at `x` has strictly positive sectional curvature with respect to `g`. -/
theorem metric_ricci_pinch_two_iff_sectionalCurvature_pos
    (hdim : finrank ℝ E = 3)
    (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    (∀ v : TangentSpace I x, v ≠ 0 →
      0 ≤ metricRicciCLM gm x v v ∧
        metricRicciCLM gm x v v < (metricScalarCurvature gm x / 2) * gm.inner x v v) ↔
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle gm
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        0 < (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  have hiff := ricci_pinch_two_iff_sectionalCurvature_pos (I := I) hdim x
  refine (iff_congr ?_ Iff.rfl).mp hiff
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [metricRicciCLM_eq_ricciTensorCLM gm (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply,
    metricScalarCurvature_eq_scalarCurvature gm (fun _ _ _ ↦ rfl) x]
  rfl

/-- Global `p = 2` equivalence on closed `3`-manifolds (`main.tex:1201–1204`): `0 ≤ Ric_g <
(R_g / 2) g` everywhere on `M` iff all sectional curvatures of `(M, g)` are strictly positive. -/
theorem metric_forall_ricci_pinch_two_iff_sectionalCurvature_pos
    (hdim : finrank ℝ E = 3)
    (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    (∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 ≤ metricRicciCLM gm x v v ∧
        metricRicciCLM gm x v v < (metricScalarCurvature gm x / 2) * gm.inner x v v) ↔
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle gm
      ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
        0 < (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v :=
  forall_congr' fun x ↦ metric_ricci_pinch_two_iff_sectionalCurvature_pos hdim gm x

end SectionalCurvatureEquiv3D

/-! ### 4. Concrete Non-Vacuity Witnesses on the Unit 3-Sphere `S³` -/

section Sphere3PinchingWitness

private lemma connectedSpace_sphere_three' :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  TauCeti.connectedSpace_euclideanSphere (by norm_num : 1 < 4)

local instance instFactFinrankSphereThree' :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private lemma shrinkingSphereThreeRicciFlow_pinch
    {p : ℝ} (hp1 : 1 < p) (hp3 : p < 3) :
    ∀ t ∈ Ico (0 : ℝ) (1 / 4),
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x), v ≠ 0 →
        0 ≤ metricRicciCLM (shrinkingSphereThreeRicciFlow t) x v v ∧
          metricRicciCLM (shrinkingSphereThreeRicciFlow t) x v v <
            (metricScalarCurvature (shrinkingSphereThreeRicciFlow t) x / p) *
              (shrinkingSphereThreeRicciFlow t).inner x v v := by
  intro t ht x v hv
  have hct_pos : 0 < 1 - 4 * t := by linarith [ht.2]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hgin_pos : 0 < (shrinkingSphereThreeRicciFlow t).inner x v v :=
    (shrinkingSphereThreeRicciFlow t).pos x v hv
  rw [shrinkingSphereThreeRicciFlow_ricci ht x v v,
    shrinkingSphereThreeRicciFlow_scalarCurvature ht x]
  refine ⟨mul_nonneg (div_nonneg (by norm_num) hct_pos.le) hgin_pos.le, ?_⟩
  refine mul_lt_mul_of_pos_right ?_ hgin_pos
  have h2_lt : (2 : ℝ) < 6 / p := (lt_div_iff₀ hp0).mpr (by linarith)
  rw [div_div, mul_comm (1 - 4 * t) p, ← div_div]
  exact div_lt_div_of_pos_right h2_lt hct_pos

/-- Non-vacuity witness on `S³` for **Theorem 4.3**: for every `1 < p < 3`,
along `shrinkingSphereThreeRicciFlow` on `[0, p² / 36)`, `t ↦ \lambda_{1,p}(g(t)) *
(6⁻¹ - (6 / p²) t)^{p² / 6}` is strictly decreasing and `\lambda_{1,p}(g(t))` is differentiable
almost everywhere. -/
theorem shrinkingSphereThreeRicciFlow_norma1_witness :
    let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := borel _
    let _ : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨rfl⟩
    ∀ p : ℝ, 1 < p → p < 3 →
      StrictAntiOn (fun t ↦ firstPLaplaceEigenvalue (shrinkingSphereThreeRicciFlow t) p *
          (6⁻¹ - (6 / p ^ 2) * t) ^ (p ^ 2 / 6)) (Ico 0 (p ^ 2 / 36)) ∧
        ∀ᵐ t ∂volume.restrict (Ico 0 (p ^ 2 / 36)),
          DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (shrinkingSphereThreeRicciFlow τ) p)
            t := by
  intro instMeas instBorel p hp1 hp3
  let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_sphere_three'
  have hflow := shrinkingSphereThreeRicciFlow_isSmoothRicciFlowOn
  have hR0 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x = 6 := fun x ↦ by
    simpa using shrinkingSphereThreeRicciFlow_scalarCurvature ⟨le_rfl, by norm_num⟩ x
  have hσ_eq : (⨆ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x) = 6 := by
    rw [show (fun x ↦ metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x) =
      fun _ ↦ (6 : ℝ) from funext hR0, ciSup_const]
  have hdim_cast : (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hT_eq : min (p ^ 2 / (2 * 3 * 6)) (1 / 4 : ℝ) = p ^ 2 / 36 := by
    rw [show (2 * 3 * 6 : ℝ) = 36 by norm_num, min_eq_left]
    nlinarith
  have hpinch := shrinkingSphereThreeRicciFlow_pinch hp1 hp3
  have hanti := firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_norma1 hp1 hflow hpinch
  have hae := norma1_ae_differentiable_Ico hp1 hflow hpinch
  dsimp only at hanti hae
  rw [hσ_eq, hdim_cast] at hanti hae
  have h1 : 2 * (3 : ℝ) / p ^ 2 = 6 / p ^ 2 := by ring
  have h2 : p ^ 2 / (2 * (3 : ℝ)) = p ^ 2 / 6 := by ring
  rw [h1, h2, hT_eq] at hanti
  rw [hT_eq] at hae
  exact ⟨hanti, hae⟩

/-- Non-vacuity witness on `S³` for **Corollary 4.4**: for every `1 < p < 3`,
initial pinching `0 ≤ Ric(0) < (R(0) / p) g(0)` yields strict antitonicity of
`t ↦ \lambda_{1,p}(g(t)) * (6⁻¹ - (6 / p²) t)^{p² / 6}` and a.e. differentiability on
`[0, p² / 36)`. -/
theorem shrinkingSphereThreeRicciFlow_T103aa_witness :
    let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := borel _
    let _ : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨rfl⟩
    ∀ p : ℝ, 1 < p → p < 3 →
      StrictAntiOn (fun t ↦ firstPLaplaceEigenvalue (shrinkingSphereThreeRicciFlow t) p *
          (6⁻¹ - (6 / p ^ 2) * t) ^ (p ^ 2 / 6)) (Ico 0 (p ^ 2 / 36)) ∧
        ∀ᵐ t ∂volume.restrict (Ico 0 (p ^ 2 / 36)),
          DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (shrinkingSphereThreeRicciFlow τ) p)
            t := by
  intro instMeas instBorel p hp1 hp3
  let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_sphere_three'
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hflow := shrinkingSphereThreeRicciFlow_isSmoothRicciFlowOn
  have hR0 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x = 6 := fun x ↦ by
    simpa using shrinkingSphereThreeRicciFlow_scalarCurvature ⟨le_rfl, by norm_num⟩ x
  have hσ_eq : (⨆ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x) = 6 := by
    rw [show (fun x ↦ metricScalarCurvature (shrinkingSphereThreeRicciFlow 0) x) =
      fun _ ↦ (6 : ℝ) from funext hR0, ciSup_const]
  have hT_eq : min (p ^ 2 / (6 * 6)) (1 / 4 : ℝ) = p ^ 2 / 36 := by
    rw [show (6 * 6 : ℝ) = 36 by norm_num, min_eq_left]; nlinarith
  have hpinch0 := shrinkingSphereThreeRicciFlow_pinch hp1 hp3 0 ⟨le_rfl, by norm_num⟩
  have hanti := firstPLaplaceEigenvalue_ricciFlow_strictAntiOn_dim_three hdim hp1 hp3 hflow hpinch0
  have hae := T103aa_ae_differentiable_Ico hdim hp1 hp3 hflow hpinch0
  dsimp only at hanti hae
  rw [hσ_eq, hT_eq] at hanti hae
  exact ⟨hanti, hae⟩

/-- Non-vacuity witness on `S³` for the **`p = 2` Remark (`main.tex:1201–1204`)**: on the round
`S³`, sectional curvature is constant `1 > 0` (`TauCeti.hasConstantSectionalCurvature_sphere`)
and every `g(t) = (1 - 4 t) g_{S³}` (`t ∈ [0, 1/4)`) satisfies both `0 ≤ Ric < (R / 2) g` and
strictly positive sectional curvature. -/
theorem shrinkingSphereThreeRicciFlow_p_two_sectionalCurvature_witness :
    let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      TauCeti.connectedSpace_euclideanSphere (by norm_num : 1 < 4)
    (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (u v : TangentSpace (𝓡 3) x),
        LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 3)) x u v = 1) ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 4),
        (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x), v ≠ 0 →
          0 ≤ metricRicciCLM (shrinkingSphereThreeRicciFlow t) x v v ∧
            metricRicciCLM (shrinkingSphereThreeRicciFlow t) x v v <
              (metricScalarCurvature (shrinkingSphereThreeRicciFlow t) x / 2) *
                (shrinkingSphereThreeRicciFlow t).inner x v v) ∧
        let _ : RiemannianBundle (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
            TangentSpace (𝓡 3) y) :=
          ⟨(shrinkingSphereThreeRicciFlow t).toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) y) :=
          Bundle.instIsContMDiffRiemannianBundle (shrinkingSphereThreeRicciFlow t)
        ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (u v : TangentSpace (𝓡 3) x),
          LinearIndependent ℝ ![u, v] →
          0 < (leviCivitaConnection (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection (𝓡 3)) x u v) := by
  intro _ _
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine ⟨fun x u v huv ↦ ?_, fun t ht ↦ ?_⟩
  · exact ((TauCeti.hasConstantSectionalCurvature_sphere
      (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).hasSectionalCurvatureAt x).sectionalCurvature_eq
      u v huv
  · have hpinch := shrinkingSphereThreeRicciFlow_pinch (p := 2) (by norm_num) (by norm_num) t ht
    exact ⟨hpinch,
      (metric_forall_ricci_pinch_two_iff_sectionalCurvature_pos hdim
        (shrinkingSphereThreeRicciFlow t)).mp hpinch⟩

end Sphere3PinchingWitness

end Papers.arxiv_0912_4775
end
