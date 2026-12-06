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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum
import PaperLib.Geometry.GeometricFlow.SurfaceRicciFlow
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Surface `p`-Eigenvalue Comparison Theory (`arXiv:0912.4775`, §1.7 & §6)

Formalization of Section 1.7 and Section 6 of Jia-Yong Wu, Er-Min Wang, and Yu Zheng, *First
eigenvalue of the `p`-Laplace operator along the Ricci flow* (`arXiv:0912.4775`):

* **Surface Gauss curvature** (`surfaceGaussCurvature`, `minSurfaceGaussCurvature`): intrinsic
  definition `K_g(x) = R_g(x) / 2`, agreement with sectional curvature on any `g_x`-orthonormal
  tangent frame (`surfaceGaussCurvature_eq_sectionalCurvature`), attainment on compact manifolds,
  and the identity `2 * κ_g = inf R_g` (`two_mul_minSurfaceGaussCurvature_eq`).
* **Theorem E (`main.tex:423–429`)** (`theoremE_hamilton_chow_surface_normalizedRicciFlow`):
  Hamilton–Chow global existence and uniform metric-ratio convergence of normalized Ricci flow on
  closed connected `2`-surfaces to a constant-Gauss-curvature limit metric.
* **Theorem 1.7 (`\label{T201}`, `main.tex:438–449, 1655–1714`)**: `p`-eigenvalue comparison
  `(κ_bar / κ_{g₀}) ^ (p / 2) ≤ λ_{1,p}(g_bar) / λ_{1,p}(g₀)` (`p ≥ 2`, `χ(M²) < 0`) with
  Gauss–Bonnet limit curvature `κ_bar = 2 π χ(M²) / Area_{g₀}(M²) < 0`, proved both under standard
  Lean axioms for any converging normalized Ricci flow
  (`firstPLaplaceEigenvalue_comparison_of_normalizedRicciFlow`) and unconditionally via
  Hamilton–Chow (`firstPLaplaceEigenvalue_surface_comparison`).
* **Remark 6.1(1) (`main.tex:1716–1735`)**: the three rough `p`-eigenvalue comparison inequalities
  for `1 < p < 2` and `p ≥ 2`, proved both in explicit-bound standard-Lean-axioms form
  (`firstPLaplaceEigenvalue_surface_rough_comparison_of_bound`) and unconditionally
  (`firstPLaplaceEigenvalue_surface_rough_comparison`).
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold
  MeasureTheory Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Interval Manifold RealInnerProductSpace

section SurfaceEigenvalueComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)

/-- Intrinsic Gauss curvature `K_g(x) = R_g(x) / 2` of a smooth Riemannian metric `g` on a
`2`-manifold (`main.tex:433–435, 1685`). -/
def surfaceGaussCurvature (g : RMet) (x : M) : ℝ := metricScalarCurvature g x / 2

/-- Unfolding lemma for `surfaceGaussCurvature`. -/
theorem surfaceGaussCurvature_def (g : RMet) (x : M) :
    surfaceGaussCurvature g x = metricScalarCurvature g x / 2 := by rfl

/-- On any `2`-dimensional smooth Riemannian manifold (`finrank ℝ E = 2`), `surfaceGaussCurvature`
coincides with the Riemannian sectional curvature of any `g_x`-orthonormal tangent frame. -/
theorem surfaceGaussCurvature_eq_sectionalCurvature (hdim : finrank ℝ E = 2) (g : RMet) (x : M)
    (e₁ e₂ : TangentSpace I x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g
    Orthonormal ℝ ![e₁, e₂] →
      surfaceGaussCurvature g x =
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          x e₁ e₂ := by
  intro _ _ hor
  rw [surfaceGaussCurvature_def, metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x]
  exact (((leviCivitaConnection I M).hasSectionalCurvatureAt_scalarCurvature_div_two
    (isMetricCompatible_leviCivitaConnection I) (x := x)
    (by rw [finrank_tangentSpace]; exact hdim)).sectionalCurvature_eq
      e₁ e₂ hor.linearIndependent).symm

/-- Minimum Gauss curvature `\kappa_g := \inf_{x \in M} K_g(x)` (`main.tex:433–435, 1647–1649`). -/
def minSurfaceGaussCurvature (g : RMet) : ℝ := sInf (Set.range (surfaceGaussCurvature g))

/-- Unfolding lemma for `minSurfaceGaussCurvature`. -/
theorem minSurfaceGaussCurvature_def (g : RMet) :
    minSurfaceGaussCurvature g = sInf (Set.range (surfaceGaussCurvature g)) := by rfl

/-- Pointwise lower bound `minSurfaceGaussCurvature g ≤ surfaceGaussCurvature g x` on compact
`M`. -/
theorem minSurfaceGaussCurvature_le [CompactSpace M] (g : RMet) (x : M) :
    minSurfaceGaussCurvature g ≤ surfaceGaussCurvature g x := by
  have hcont : Continuous (surfaceGaussCurvature g) :=
    (contMDiff_metricScalarCurvature_slice g).continuous.div_const 2
  exact csInf_le (isCompact_range hcont).bddBelow ⟨x, rfl⟩

/-- On a compact nonempty manifold, `minSurfaceGaussCurvature g` is attained at some point `x₀`. -/
theorem exists_eq_minSurfaceGaussCurvature [CompactSpace M] [Nonempty M] (g : RMet) :
    ∃ x₀ : M, surfaceGaussCurvature g x₀ = minSurfaceGaussCurvature g := by
  have hcont : Continuous (surfaceGaussCurvature g) :=
    (contMDiff_metricScalarCurvature_slice g).continuous.div_const 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn ⟨x₀, mem_univ x₀⟩ hcont.continuousOn
  refine ⟨xmin, le_antisymm ?_ (minSurfaceGaussCurvature_le g xmin)⟩
  exact le_csInf ⟨surfaceGaussCurvature g x₀, x₀, rfl⟩
    (by rintro _ ⟨y, rfl⟩; exact hxmin (mem_univ y))

/-- Identity `2 * \kappa_g = \inf_{x \in M} R_g(x)` (`main.tex:1686–1688, 1707`). -/
theorem two_mul_minSurfaceGaussCurvature_eq [CompactSpace M] [Nonempty M] (g : RMet) :
    2 * minSurfaceGaussCurvature g = sInf (Set.range (metricScalarCurvature g)) := by
  obtain ⟨xmin, hxmin⟩ := exists_eq_minSurfaceGaussCurvature g
  have hR_cont : Continuous (metricScalarCurvature g) :=
    (contMDiff_metricScalarCurvature_slice g).continuous
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨metricScalarCurvature g xmin, xmin, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    have hle := minSurfaceGaussCurvature_le g y
    rw [surfaceGaussCurvature_def] at hle; linarith
  · have hle : sInf (Set.range (metricScalarCurvature g)) ≤ metricScalarCurvature g xmin :=
      csInf_le (isCompact_range hR_cont).bddBelow ⟨xmin, rfl⟩
    rw [← hxmin, surfaceGaussCurvature_def]; linarith

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

/-- **Theorem E (`main.tex:423–429`)** (Hamilton 1988; Chow 1991): on any closed connected smooth
`2`-surface `(M, g₀)`, the normalized Ricci flow starting at `g₀` exists for all time `t ∈ [0, ∞)`
and converges uniformly in metric ratio as `t → ∞` to a smooth metric `g_bar` of constant Gauss
curvature `metricAverageScalarCurvature I M g₀ / 2`. -/
theorem theoremE_hamilton_chow_surface_normalizedRicciFlow (hdim : finrank ℝ E = 2) (g₀ : RMet) :
    ∃ (g : ℝ → RMet) (g_bar : RMet),
      g 0 = g₀ ∧
      IsSmoothNormalizedRicciFlowOn g (Ici 0) ∧
      (∀ x : M, surfaceGaussCurvature g_bar x = metricAverageScalarCurvature I M g₀ / 2) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
        (1 + ε)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ (1 + ε) * g_bar.inner x v v) := by
  obtain ⟨g, g_bar, hg0, hg_flow, hR_bar, hratio⟩ :=
    PaperLib.Manifold.hamilton_chow_surface_normalizedRicciFlow hdim g₀
  exact ⟨g, g_bar, hg0, hg_flow, fun x ↦ by rw [surfaceGaussCurvature_def, hR_bar x], hratio⟩

/-- **Theorem 1.7 (`\label{T201}`, `main.tex:438–449, 1655–1714`, standard-Lean-axioms flow-limit
form)**: if `(M², o, g₀)` is a closed connected oriented smooth `2`-surface with
`deRhamEulerChar I M < 0`, and `g` is any global smooth normalized Ricci flow with `g 0 = g₀`
converging uniformly in metric ratio as `t → ∞` to a smooth metric `g_bar` of constant Gauss
curvature `κ_bar`, then `κ_bar = 2 π χ(M²) / Area_{g₀}(M²) < 0`, `κ_{g₀} ≤ κ_bar < 0`, and for
every `p ≥ 2`, `(κ_bar / κ_{g₀}) ^ (p / 2) ≤ λ_{1,p}(g_bar) / λ_{1,p}(g₀)`. -/
theorem firstPLaplaceEigenvalue_comparison_of_normalizedRicciFlow
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) {g₀ g_bar : RMet}
    {g : ℝ → RMet} {κ_bar : ℝ} (hχ : TauCeti.deRhamEulerChar I M < 0)
    (hg0 : g 0 = g₀) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hK_bar : ∀ x : M, surfaceGaussCurvature g_bar x = κ_bar)
    (hratio : ∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
      (1 + ε)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ (1 + ε) * g_bar.inner x v v) :
    κ_bar = 2 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀ ∧
      minSurfaceGaussCurvature g₀ ≤ κ_bar ∧
      κ_bar < 0 ∧
      ∀ {p : ℝ}, 2 ≤ p →
        (κ_bar / minSurfaceGaussCurvature g₀) ^ (p / 2) ≤
          firstPLaplaceEigenvalue g_bar p / firstPLaplaceEigenvalue g₀ p := by
  have hvol_ev : ∀ᶠ t in atTop, metricTotalVolume I M (g t) = metricTotalVolume I M g₀ :=
    eventually_atTop.mpr ⟨0, fun t ht ↦ by
      rw [hg.metricTotalVolume_eq_const_on_Ici (by omega) ht, hg0]⟩
  have hvol_eq : metricTotalVolume I M g_bar = metricTotalVolume I M g₀ :=
    PaperLib.Manifold.metricTotalVolume_eq_of_metric_ratio_atTop hratio hvol_ev
  have hR_bar : ∀ x : M, metricScalarCurvature g_bar x = 2 * κ_bar := fun x ↦ by
    have hx := hK_bar x; rw [surfaceGaussCurvature_def] at hx; linarith
  have hr_bar_const := PaperLib.Manifold.metricAverageScalarCurvature_eq_of_const g_bar hR_bar
  have hr_bar_gb := metricAverageScalarCurvature_surface_eq hdim o g_bar
  have hκ_eq : κ_bar =
      2 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀ := by
    rw [hvol_eq] at hr_bar_gb
    have h2 : 2 * κ_bar =
        4 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀ :=
      hr_bar_const.symm.trans hr_bar_gb
    linarith [show 4 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀ =
      2 * (2 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀) by ring]
  let r : ℝ := metricAverageScalarCurvature I M (g 0)
  have hr_eq : r = 2 * κ_bar := by
    dsimp only [r]
    rw [hg0, metricAverageScalarCurvature_surface_eq hdim o g₀, hκ_eq]; ring
  have hr_neg : r < 0 :=
    (metricAverageScalarCurvature_surface_lt_zero_iff hdim o (g 0)).mpr hχ
  have hκ_neg : κ_bar < 0 := by linarith
  let κ₀ : ℝ := minSurfaceGaussCurvature g₀
  let ρ₀ : ℝ := sInf (Set.range (metricScalarCurvature (g 0)))
  have hρ_eq : ρ₀ = 2 * κ₀ := by
    dsimp only [ρ₀, κ₀]; rw [hg0, ← two_mul_minSurfaceGaussCurvature_eq g₀]
  have hinit : ∀ x : M, ρ₀ ≤ metricScalarCurvature (g 0) x := fun x ↦
    csInf_le (isCompact_range (contMDiff_metricScalarCurvature_slice (g 0)).continuous).bddBelow
      ⟨x, rfl⟩
  have hρ_le_r : ρ₀ ≤ r := by
    have hvol_pos : 0 < metricTotalVolume I M (g 0) := metricTotalVolume_pos (g 0)
    have hint_ge : ρ₀ * metricTotalVolume I M (g 0) ≤
        ∫ x, metricScalarCurvature (g 0) x ∂metricRiemannianVolume I M (g 0) := by
      have _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) (g 0)
      have hconst : ∫ _ : M, ρ₀ ∂metricRiemannianVolume I M (g 0) =
          ρ₀ * metricTotalVolume I M (g 0) := by
        rw [integral_const, smul_eq_mul, metricTotalVolume_def, mul_comm]
      rw [← hconst]
      exact integral_mono (integrable_const ρ₀)
        ((contMDiff_metricScalarCurvature_slice (g 0)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) hinit
    rw [show r = _ from metricAverageScalarCurvature_def (g 0), le_div_iff₀ hvol_pos]
    exact hint_ge
  have hκ₀_le : κ₀ ≤ κ_bar := by linarith
  have hκ₀_neg : κ₀ < 0 := hκ₀_le.trans_lt hκ_neg
  refine ⟨hκ_eq, hκ₀_le, hκ_neg, fun {p} hp2 ↦ ?_⟩
  have hp1 : 1 < p := by linarith
  have hdim1 : 1 ≤ finrank ℝ E := by omega
  have hmono := coro17_neg_ge_two hdim hp2 hg hr_neg hinit
  have h0_le : ∀ t ∈ Ici (0 : ℝ), firstPLaplaceEigenvalue g₀ p ≤
      firstPLaplaceEigenvalue (g t) p * surfaceNegWeight r ρ₀ t ^ (p / 2) := fun t ht ↦ by
    have h := hmono self_mem_Ici ht ht
    dsimp only at h
    rw [surfaceNegWeight_zero, Real.one_rpow, mul_one] at h
    rw [← hg0]
    exact h
  have hlim_lam := tendsto_firstPLaplaceEigenvalue_of_metric_ratio hp1 hdim1 hratio
  have hrat_pos : 0 < ρ₀ / r := div_pos_of_neg_of_neg (by linarith) hr_neg
  have hlim_w : Tendsto (fun t ↦ surfaceNegWeight r ρ₀ t ^ (p / 2)) atTop
      (𝓝 ((ρ₀ / r) ^ (p / 2))) :=
    (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hrat_pos.ne')).tendsto.comp
      (tendsto_surfaceNegWeight_atTop hr_neg)
  have hlim_le : firstPLaplaceEigenvalue g₀ p ≤
      firstPLaplaceEigenvalue g_bar p * (ρ₀ / r) ^ (p / 2) :=
    ge_of_tendsto (hlim_lam.mul hlim_w) (eventually_atTop.mpr ⟨0, fun t ht ↦ h0_le t ht⟩)
  have hrat_eq : ρ₀ / r = κ₀ / κ_bar := by
    rw [hρ_eq, hr_eq, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [hrat_eq] at hlim_le
  have hlam0_pos : 0 < firstPLaplaceEigenvalue g₀ p := firstPLaplaceEigenvalue_pos g₀ hp1 hdim1
  have hq1_pos : 0 < κ₀ / κ_bar := div_pos_of_neg_of_neg hκ₀_neg hκ_neg
  have hq2_pos : 0 < κ_bar / κ₀ := div_pos_of_neg_of_neg hκ_neg hκ₀_neg
  have hmul_one : (κ₀ / κ_bar) ^ (p / 2) * (κ_bar / κ₀) ^ (p / 2) = 1 := by
    rw [← Real.mul_rpow hq1_pos.le hq2_pos.le,
      div_mul_div_cancel₀ hκ_neg.ne, div_self hκ₀_neg.ne, Real.one_rpow]
  rw [le_div_iff₀ hlam0_pos]
  have hmul := mul_le_mul_of_nonneg_right hlim_le (Real.rpow_nonneg hq2_pos.le (p / 2))
  rw [mul_assoc, hmul_one, mul_one, mul_comm] at hmul
  exact hmul

/-- **Theorem 1.7 (`\label{T201}`, `main.tex:438–449, 1655–1714`, `$p$-eigenvalue comparison-type
theorem`)**: on any closed connected oriented smooth `2`-surface `(M², o, g₀)` with negative Euler
characteristic `deRhamEulerChar I M < 0`, the Hamilton–Chow normalized Ricci flow starting at `g₀`
converges uniformly in metric ratio to a smooth metric `g_bar` of constant Gauss curvature
`κ_bar = 2 π χ(M²) / Area_{g₀}(M²) < 0`, and for every `p ≥ 2`,
`(κ_bar / κ_{g₀}) ^ (p / 2) ≤ λ_{1,p}(g_bar) / λ_{1,p}(g₀)`. -/
theorem firstPLaplaceEigenvalue_surface_comparison
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) (g₀ : RMet)
    (hχ : TauCeti.deRhamEulerChar I M < 0) :
    let κ_bar := 2 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀
    ∃ (g : ℝ → RMet) (g_bar : RMet),
      g 0 = g₀ ∧
      IsSmoothNormalizedRicciFlowOn g (Ici 0) ∧
      metricTotalVolume I M g_bar = metricTotalVolume I M g₀ ∧
      (∀ x : M, surfaceGaussCurvature g_bar x = κ_bar) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
        (1 + ε)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ (1 + ε) * g_bar.inner x v v) ∧
      minSurfaceGaussCurvature g₀ ≤ κ_bar ∧
      κ_bar < 0 ∧
      ∀ p : ℝ, 2 ≤ p →
        (κ_bar / minSurfaceGaussCurvature g₀) ^ (p / 2) ≤
          firstPLaplaceEigenvalue g_bar p / firstPLaplaceEigenvalue g₀ p := by
  intro κ_bar
  obtain ⟨g, g_bar, hg0, hg_flow, hvol_eq, hR_bar, hratio⟩ :=
    PaperLib.Manifold.hamilton_chow_surface_normalizedRicciFlow_oriented hdim o g₀
  have hK_bar : ∀ x : M, surfaceGaussCurvature g_bar x = κ_bar := fun x ↦ by
    rw [surfaceGaussCurvature_def, hR_bar x]; dsimp only [κ_bar]; ring
  obtain ⟨_, hκ₀_le, hκ_neg, hcomp⟩ :=
    firstPLaplaceEigenvalue_comparison_of_normalizedRicciFlow hdim o hχ hg0 hg_flow hK_bar hratio
  exact ⟨g, g_bar, hg0, hg_flow, hvol_eq, hK_bar, hratio, hκ₀_le, hκ_neg, fun p hp2 ↦ hcomp hp2⟩

private lemma tendsto_exp_const_mul_exp {a r : ℝ} (hexp : Tendsto (fun t : ℝ ↦ Real.exp (r * t))
    atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ Real.exp (a * Real.exp (r * t))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ a * Real.exp (r * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp
  have hc := ((Real.continuous_exp.tendsto 0).comp h0).congr fun _ ↦ rfl
  rwa [Real.exp_zero] at hc

/-- **Remark 6.1(1) (`main.tex:1716–1735`, explicit-bound standard-Lean-axioms form)**: rough lower
and upper `p`-eigenvalue comparison inequalities along normalized Ricci flow on a closed oriented
surface of negative Euler characteristic with upper scalar curvature decay
`R(t, x) ≤ r + C exp(r t)` (`r = 2 κ_bar < 0`). -/
theorem firstPLaplaceEigenvalue_surface_rough_comparison_of_bound
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) {g₀ g_bar : RMet}
    {g : ℝ → RMet} {C : ℝ} (hχ : TauCeti.deRhamEulerChar I M < 0) (hg0 : g 0 = g₀)
    (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hK_bar : ∀ x : M, surfaceGaussCurvature g_bar x =
      2 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀)
    (hratio : ∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
      (1 + ε)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ (1 + ε) * g_bar.inner x v v)
    (hup : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      metricScalarCurvature (g t) x ≤ metricAverageScalarCurvature I M g₀ +
        C * Real.exp (metricAverageScalarCurvature I M g₀ * t)) :
    let κ_bar := 2 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀
    let κ₀ := minSurfaceGaussCurvature g₀
    let r := 2 * κ_bar
    (∀ {p : ℝ}, 1 < p → p < 2 →
      Real.exp ((1 - p / 2) * (C / r)) * (κ_bar / κ₀) ≤
        firstPLaplaceEigenvalue g_bar p / firstPLaplaceEigenvalue g₀ p ∧
      firstPLaplaceEigenvalue g_bar p / firstPLaplaceEigenvalue g₀ p ≤
        Real.exp (-(C / r)) * (κ_bar / κ₀) ^ (p / 2 - 1)) ∧
    (∀ {p : ℝ}, 2 ≤ p →
      firstPLaplaceEigenvalue g_bar p / firstPLaplaceEigenvalue g₀ p ≤
        Real.exp (-(p / 2) * (C / r))) := by
  intro κ_bar κ₀ r
  have hdim1 : 1 ≤ finrank ℝ E := by omega
  obtain ⟨_, hκ₀_le, hκ_neg, _⟩ :=
    firstPLaplaceEigenvalue_comparison_of_normalizedRicciFlow hdim o hχ hg0 hg hK_bar hratio
  have hκ₀_neg : κ₀ < 0 := hκ₀_le.trans_lt hκ_neg
  have hr_eq : metricAverageScalarCurvature I M (g 0) = r := by
    rw [hg0, metricAverageScalarCurvature_surface_eq hdim o g₀]; dsimp only [r, κ_bar]; ring
  have hr_neg : metricAverageScalarCurvature I M (g 0) < 0 := by rw [hr_eq]; dsimp [r]; linarith
  let ρ₀ : ℝ := sInf (Set.range (metricScalarCurvature (g 0)))
  have hρ_eq : ρ₀ = 2 * κ₀ := by
    dsimp only [ρ₀, κ₀]; rw [hg0, ← two_mul_minSurfaceGaussCurvature_eq g₀]
  have hinit : ∀ x : M, ρ₀ ≤ metricScalarCurvature (g 0) x := fun x ↦
    csInf_le (isCompact_range (contMDiff_metricScalarCurvature_slice (g 0)).continuous).bddBelow
      ⟨x, rfl⟩
  have hup' : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      metricScalarCurvature (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
        C * Real.exp (metricAverageScalarCurvature I M (g 0) * t) := by
    simpa only [hg0] using hup
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by dsimp [r]; linarith))
  have hrat_eq : ρ₀ / r = κ₀ / κ_bar := by
    rw [hρ_eq]; dsimp only [r]; exact mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)
  have hq1_pos : 0 < κ₀ / κ_bar := div_pos_of_neg_of_neg hκ₀_neg hκ_neg
  have hq2_pos : 0 < κ_bar / κ₀ := div_pos_of_neg_of_neg hκ_neg hκ₀_neg
  refine ⟨fun {p} hp1 hp2 ↦ ?_, fun {p} hp2 ↦ ?_⟩
  · have hlam0_pos : 0 < firstPLaplaceEigenvalue g₀ p := firstPLaplaceEigenvalue_pos g₀ hp1 hdim1
    have hlim_lam := tendsto_firstPLaplaceEigenvalue_of_metric_ratio hp1 hdim1 hratio
    have hlim_w := tendsto_surfaceNegWeight_atTop (ρ₀ := ρ₀) (by dsimp [r]; linarith : r < 0)
    constructor
    · have hmono := coro17_neg_lt_two_of_bound hdim hp1 hp2 hg hr_neg hinit hup'
      dsimp only at hmono; rw [hr_eq] at hmono
      have h0_le : ∀ t ∈ Ici (0 : ℝ),
          firstPLaplaceEigenvalue g₀ p * Real.exp ((1 - p / 2) * (C / r)) ≤
            firstPLaplaceEigenvalue (g t) p *
              (surfaceNegWeight r ρ₀ t * Real.exp ((1 - p / 2) * (C / r) * Real.exp (r * t))) :=
        fun t ht ↦ by
          have h := hmono self_mem_Ici ht ht
          simpa only [hg0, surfaceNegWeight_zero, mul_zero, Real.exp_zero, mul_one, one_mul] using h
      have hlim_exp := tendsto_exp_const_mul_exp (a := (1 - p / 2) * (C / r)) hexp_lim
      have hle := ge_of_tendsto (hlim_lam.mul (hlim_w.mul hlim_exp))
        (eventually_atTop.mpr ⟨0, fun t ht ↦ h0_le t ht⟩)
      rw [mul_one, hrat_eq] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hq2_pos.le
      have hrhs : firstPLaplaceEigenvalue g_bar p * (κ₀ / κ_bar) * (κ_bar / κ₀) =
          firstPLaplaceEigenvalue g_bar p := by
        rw [mul_assoc, div_mul_div_cancel₀ hκ_neg.ne, div_self hκ₀_neg.ne, mul_one]
      rw [le_div_iff₀ hlam0_pos]
      have hcomm : Real.exp ((1 - p / 2) * (C / r)) * (κ_bar / κ₀) * firstPLaplaceEigenvalue g₀ p =
          firstPLaplaceEigenvalue g₀ p * Real.exp ((1 - p / 2) * (C / r)) * (κ_bar / κ₀) := by ring
      linarith [hmul, hrhs, hcomm]
    · have hanti := thm19_neg_lt_two_of_bound hdim hp1 hp2 hg hr_neg hinit hup'
      dsimp only at hanti; rw [hr_eq] at hanti
      have hle_0 : ∀ t ∈ Ici (0 : ℝ),
          firstPLaplaceEigenvalue (g t) p *
            (surfaceNegWeight r ρ₀ t ^ (p / 2 - 1) * Real.exp (-(C / r) * Real.exp (r * t))) ≤
            firstPLaplaceEigenvalue g₀ p * Real.exp (-(C / r)) := fun t ht ↦ by
        have h := hanti self_mem_Ici ht ht
        simpa only [hg0, surfaceNegWeight_zero, Real.one_rpow, mul_zero, Real.exp_zero, mul_one,
          one_mul] using h
      have hlim_rpow : Tendsto (fun t ↦ surfaceNegWeight r ρ₀ t ^ (p / 2 - 1)) atTop
          (𝓝 ((ρ₀ / r) ^ (p / 2 - 1))) :=
        (ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (hrat_eq ▸ hq1_pos.ne'))).tendsto.comp hlim_w
      have hlim_exp := tendsto_exp_const_mul_exp (a := -(C / r)) hexp_lim
      have hle := le_of_tendsto (hlim_lam.mul (hlim_rpow.mul hlim_exp))
        (eventually_atTop.mpr ⟨0, fun t ht ↦ hle_0 t ht⟩)
      rw [mul_one, hrat_eq] at hle
      have hmul_one : (κ₀ / κ_bar) ^ (p / 2 - 1) * (κ_bar / κ₀) ^ (p / 2 - 1) = 1 := by
        rw [← Real.mul_rpow hq1_pos.le hq2_pos.le,
          div_mul_div_cancel₀ hκ_neg.ne, div_self hκ₀_neg.ne, Real.one_rpow]
      have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hq2_pos.le (p / 2 - 1))
      have hlhs : firstPLaplaceEigenvalue g_bar p * (κ₀ / κ_bar) ^ (p / 2 - 1) *
          (κ_bar / κ₀) ^ (p / 2 - 1) = firstPLaplaceEigenvalue g_bar p := by
        rw [mul_assoc, hmul_one, mul_one]
      have hrhs : firstPLaplaceEigenvalue g₀ p * Real.exp (-(C / r)) * (κ_bar / κ₀) ^ (p / 2 - 1) =
          Real.exp (-(C / r)) * (κ_bar / κ₀) ^ (p / 2 - 1) * firstPLaplaceEigenvalue g₀ p := by ring
      rw [div_le_iff₀ hlam0_pos]
      linarith [hmul, hlhs, hrhs]
  · have hp1 : 1 < p := by linarith
    have hlam0_pos : 0 < firstPLaplaceEigenvalue g₀ p := firstPLaplaceEigenvalue_pos g₀ hp1 hdim1
    have hlam_bar_pos : 0 < firstPLaplaceEigenvalue g_bar p :=
      firstPLaplaceEigenvalue_pos g_bar hp1 hdim1
    have hanti := thm19_ne_zero_ge_two_of_bound hdim hp2 hg hr_neg.ne hup'
    dsimp only at hanti; rw [hr_eq] at hanti
    have hle_0 : ∀ t ∈ Ici (0 : ℝ),
        Real.log (firstPLaplaceEigenvalue (g t) p) - (p / 2) * (C / r) * Real.exp (r * t) ≤
          Real.log (firstPLaplaceEigenvalue g₀ p) - (p / 2) * (C / r) := fun t ht ↦ by
      have h := hanti self_mem_Ici ht ht
      simpa only [hg0, mul_zero, Real.exp_zero, mul_one] using h
    have hlim_log : Tendsto (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p)) atTop
        (𝓝 (Real.log (firstPLaplaceEigenvalue g_bar p))) :=
      (Real.continuousAt_log hlam_bar_pos.ne').tendsto.comp
        (tendsto_firstPLaplaceEigenvalue_of_metric_ratio hp1 hdim1 hratio)
    have hle_log := le_of_tendsto (hlim_log.sub (tendsto_const_nhds.mul hexp_lim))
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hle_0 t ht⟩)
    rw [mul_zero, sub_zero] at hle_log
    have hexp_le := Real.exp_le_exp.mpr hle_log
    rw [Real.exp_log hlam_bar_pos, sub_eq_add_neg, Real.exp_add, Real.exp_log hlam0_pos,
      ← neg_mul] at hexp_le
    rw [div_le_iff₀ hlam0_pos]; linarith

/-- **Remark 6.1(1) (`main.tex:1716–1735`, unconditional closed oriented surface form)**: on any
closed connected oriented smooth `2`-surface `(M², o, g₀)` with `deRhamEulerChar I M < 0`, there
exist a constant `C > 0` depending only on `(M², g₀)` (controlling the scalar curvature upper
decay `R(t, x) ≤ r + C exp(r t)`) and the Hamilton–Chow limit metric `g_bar` (preserving area and
attracting `g(t)` uniformly in metric ratio) such that all three rough comparison inequalities hold
with `r = 2 κ_bar < 0`. -/
theorem firstPLaplaceEigenvalue_surface_rough_comparison
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) (g₀ : RMet)
    (hχ : TauCeti.deRhamEulerChar I M < 0) :
    let κ_bar := 2 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀
    let κ₀ := minSurfaceGaussCurvature g₀
    let r := 2 * κ_bar
    ∃ (C : ℝ) (g : ℝ → RMet) (g_bar : RMet),
      0 < C ∧ g 0 = g₀ ∧ IsSmoothNormalizedRicciFlowOn g (Ici 0) ∧
      metricTotalVolume I M g_bar = metricTotalVolume I M g₀ ∧
      (∀ x : M, surfaceGaussCurvature g_bar x = κ_bar) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
        (1 + ε)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ (1 + ε) * g_bar.inner x v v) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x : M,
        metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t)) ∧
      (∀ p : ℝ, 1 < p → p < 2 →
        Real.exp ((1 - p / 2) * (C / r)) * (κ_bar / κ₀) ≤
          firstPLaplaceEigenvalue g_bar p / firstPLaplaceEigenvalue g₀ p ∧
        firstPLaplaceEigenvalue g_bar p / firstPLaplaceEigenvalue g₀ p ≤
          Real.exp (-(C / r)) * (κ_bar / κ₀) ^ (p / 2 - 1)) ∧
      (∀ p : ℝ, 2 ≤ p →
        firstPLaplaceEigenvalue g_bar p / firstPLaplaceEigenvalue g₀ p ≤
          Real.exp (-(p / 2) * (C / r))) := by
  intro κ_bar κ₀ r
  obtain ⟨g, g_bar, hg0, hg_flow, hvol_eq, hK_bar, hratio, _, _, _⟩ :=
    firstPLaplaceEigenvalue_surface_comparison hdim o g₀ hχ
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ici
      hdim hg_flow
  have hr_eq : metricAverageScalarCurvature I M (g 0) = r := by
    rw [hg0, metricAverageScalarCurvature_surface_eq hdim o g₀]; dsimp only [r, κ_bar]; ring
  have hr_neg : metricAverageScalarCurvature I M (g 0) < 0 :=
    (metricAverageScalarCurvature_surface_lt_zero_iff hdim o (g 0)).mpr hχ
  have hup : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t) := fun t ht x ↦ by
    simpa only [hr_eq] using ((hC t ht x).1 hr_neg).2
  have hrough := firstPLaplaceEigenvalue_surface_rough_comparison_of_bound (C := C) hdim o hχ
    hg0 hg_flow hK_bar hratio fun t ht x ↦ by
      simpa only [hg0] using ((hC t ht x).1 hr_neg).2
  exact ⟨C, g, g_bar, hC_pos, hg0, hg_flow, hvol_eq, hK_bar, hratio, hup,
    fun p hp1 hp2 ↦ hrough.1 hp1 hp2, fun p hp2 ↦ hrough.2 hp2⟩

end SurfaceEigenvalueComparison

end Papers.arxiv_0912_4775
end
