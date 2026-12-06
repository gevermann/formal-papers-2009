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

import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureVariation
import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum
import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume
import PaperLib.Geometry.GeometricFlow.SurfaceRicciFlow
import Papers.arxiv_0912_4775.FlowTestFamily
import Papers.arxiv_0912_4775.GeneralMetricFlow
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

/-!
# First `p`-Laplace Eigenvalue Along Normalized Ricci Flow on Closed Surfaces (`arXiv:0912.4775`)

Formalization of Sections 1.5, 1.6, and 5.1 of Jia-Yong Wu, Er-Min Wang, and Yu Zheng, *First
eigenvalue of the `p`-Laplace operator along the Ricci flow* (`arXiv:0912.4775`) on closed smooth
`2`-surfaces:

* Unoriented constancy of `r(t) = metricAverageScalarCurvature I M (g t)` along normalized Ricci
  flow on closed `2`-surfaces (`hasDerivAt_metricAverageScalarCurvature_surface` and
  `metricAverageScalarCurvature_surface_eq_const_on_{Ioo,Ico,Ici}`), together with the oriented
  Gauss–Bonnet link (`r = 4 π χ_dR(M) / Vol(M, g₀)`).
* Equation `(\ref{RRRk})` (`normalizedRicci_surface_scalarCurvature_ge_barrier_on_{Ico,Ici}`),
  proved under standard Lean axioms via the scaled parabolic weak minimum principle.
* All six monotonicity branches and a.e. differentiability of Theorem 1.4, both in explicit-bound
  form under standard Lean axioms and using the Chow–Knopf curvature bounds (`\label{procurest}`,
  `PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ici`).
* All six antitonicity branches and a.e. differentiability of Theorem 1.5.

## Source correspondence

* `main.tex` (`\label{evolutionsur}`, ll. 1295–1385):
  `hasDerivAt_metricAverageScalarCurvature_surface`,
  `normalizedRicci_surface_scalarCurvature_ge_barrier_on_{Ico,Ici}`,
  `prop_5_3_scalarCurvature_bounds_Ici`.
* `main.tex` (Theorem 1.4 `\label{coro17}`,
  ll. 317–355, 1315–1516): `coro17`, `coro17_oriented`, and all 6 branch theorems.
* `main.tex` (Theorem 1.5 `\label{thm19}`, ll. 359–392,
  1521–1613): `thm19`, `thm19_oriented`, and all 5 branch theorems (covering all 6 cases).
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Module Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold

section SurfaceNormalizedRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "dV" => metricRiemannianVolume I M
local notation "mGrad" => metricGrad
local notation "mNorm" => metricGradNorm
local notation "mScal" => metricScalarCurvature

/-! ### 1. Unoriented Constancy of Average Scalar Curvature on Closed Surfaces -/

section AverageScalarCurvatureConstancy

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Along a smooth normalized Ricci flow on an open interval `U` on a closed smooth `2`-surface
(without any orientation hypothesis), the average scalar curvature has time derivative `0`. -/
theorem hasDerivAt_metricAverageScalarCurvature_surface
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {U : Set ℝ} (hU : IsOpen U)
    (hg : IsSmoothNormalizedRicciFlowOn g U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ metricAverageScalarCurvature I M (g τ)) 0 t := by
  by_cases hM : Nonempty M
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (g t)
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContinuousRiemannianBundle (g t).toContinuousRiemannianMetric
    let r : ℝ := metricAverageScalarCurvature I M (g t)
    let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
      (-2 : ℝ) • metricRicciCLM (g t) y + r • (g t).inner y
    have hn1 : 1 ≤ finrank ℝ E := by omega
    have hn_eq : (finrank ℝ E : ℝ) = 2 := by rw [hdim]; norm_num
    have hderiv_g : ∀ y (v w : TangentSpace I y),
        HasDerivAt (fun τ ↦ (g τ).inner y v w) (h y v w) t := fun y v w ↦
      (hg.flow t ht y v w).congr_deriv (by
        simp only [h, r, add_apply, smul_apply, smul_eq_mul, hn_eq]; ring)
    have hR_sm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (uncurry fun τ x ↦ mScal (g τ) x) (U ×ˢ Set.univ) :=
      contMDiffOn_metricScalarCurvature_family hU hg.smooth
    have hderiv_R : ∀ y : M,
        HasDerivAt (fun τ ↦ mScal (g τ) y)
          (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature y +
            (leviCivitaConnection I M).scalarCurvature y *
              ((leviCivitaConnection I M).scalarCurvature y - r)) t :=
      hg.hasDerivAt_scalarCurvature_surface hdim hU ht (fun _ _ _ ↦ rfl)
    have hI := hasDerivAt_integral_metricFamily hU hg.smooth ht hderiv_g hR_sm hderiv_R
    have htr (y : M) :
        LinearMap.trace ℝ (TangentSpace I y)
          (((g t).toNondegenerateMetric y).inverse.comp (h y)).toLinearMap =
          -2 * mScal (g t) y + 2 * r := by
      rw [← metricBilinTrace_def]
      rw [show h = (-2 : ℝ) • metricRicciCLM (g t) + fun y ↦ r • (g t).inner y from rfl,
        metricBilinTrace_add,
        show (-2 : ℝ) • metricRicciCLM (g t) = fun y ↦ (-2 : ℝ) • metricRicciCLM (g t) y from rfl,
        metricBilinTrace_smul, metricBilinTrace_ricciCLM, metricBilinTrace_smul_inner, hn_eq]
    have hR_eq : mScal (g t) = (leviCivitaConnection I M).scalarCurvature :=
      funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y
    have hval : ∫ x : M, (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
          (leviCivitaConnection I M).scalarCurvature x *
            ((leviCivitaConnection I M).scalarCurvature x - r) +
          (1 / 2 : ℝ) * mScal (g t) x *
            LinearMap.trace ℝ (TangentSpace I x)
              (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap) ∂dV (g t) = 0 := by
      simp_rw [htr, hR_eq]
      rw [show (fun x : M ↦
            laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
              (leviCivitaConnection I M).scalarCurvature x *
                ((leviCivitaConnection I M).scalarCurvature x - r) +
              (1 / 2 : ℝ) * (leviCivitaConnection I M).scalarCurvature x *
                (-2 * (leviCivitaConnection I M).scalarCurvature x + 2 * r)) =
          fun x : M ↦ laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x from
        funext fun x ↦ by ring]
      rw [metricRiemannianVolume_eq_riemannianVolume (g t) (fun _ _ _ ↦ rfl)]
      exact TauCeti.Manifold.integral_laplaceBeltrami_eq_zero
        ((leviCivitaConnection I M).contMDiff_scalarCurvature.of_le (by simp))
        (HasCompactSupport.of_compactSpace _)
    rw [hval] at hI
    have hV := hg.hasDerivAt_metricTotalVolume hn1 hU ht
    have hdiv := hI.div hV (metricTotalVolume_pos (g t)).ne'
    have hzero_d : (0 * metricTotalVolume I M (g t) -
        (∫ x : M, mScal (g t) x ∂dV (g t)) * 0) /
        metricTotalVolume I M (g t) ^ 2 = 0 := by ring
    rw [hzero_d] at hdiv
    exact hdiv.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ metricAverageScalarCurvature_def (g τ))
  · rw [not_nonempty_iff] at hM
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      dsimp only
      rw [metricAverageScalarCurvature_def, integral_of_isEmpty, zero_div])

/-- Unoriented constancy of average scalar curvature along normalized Ricci flow on `Ico a b`. -/
theorem metricAverageScalarCurvature_surface_eq_const_on_Ico
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {a b : ℝ}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    metricAverageScalarCurvature I M (g t) = metricAverageScalarCurvature I M (g a) := by
  have hcont : ContinuousOn (fun τ ↦ metricAverageScalarCurvature I M (g τ)) (Icc a t) :=
    (continuousOn_metricAverageScalarCurvature_Ico (lt_of_le_of_lt ht.1 ht.2) hg.smooth).mono
      (Icc_subset_Ico_right ht.2)
  have hderiv : ∀ τ ∈ interior (Icc a t),
      HasDerivWithinAt (fun s ↦ metricAverageScalarCurvature I M (g s)) 0
        (interior (Icc a t)) τ := fun τ hτ ↦ by
    rw [interior_Icc] at hτ
    exact (hasDerivAt_metricAverageScalarCurvature_surface hdim isOpen_Ioo
      (hg.mono Ioo_subset_Ico_self) ⟨hτ.1, lt_trans hτ.2 ht.2⟩).hasDerivWithinAt
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t) hcont hderiv (fun _ _ ↦ le_rfl)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hcont hderiv (fun _ _ ↦ le_rfl)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)

/-- Unoriented constancy of average scalar curvature along normalized Ricci flow on `Ioo a b`. -/
theorem metricAverageScalarCurvature_surface_eq_const_on_Ioo
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {a b : ℝ}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ioo a b)) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    metricAverageScalarCurvature I M (g s) = metricAverageScalarCurvature I M (g t) := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  exact (metricAverageScalarCurvature_surface_eq_const_on_Ico hdim
    (hg.mono fun _ hx ↦ ⟨hs.1.trans_le hx.1, hx.2⟩) ⟨hst, ht.2⟩).symm

/-- Unoriented constancy of average scalar curvature along normalized Ricci flow on `Ici a`. -/
theorem metricAverageScalarCurvature_surface_eq_const_on_Ici
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {a : ℝ}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ici a)) {t : ℝ} (ht : a ≤ t) :
    metricAverageScalarCurvature I M (g t) = metricAverageScalarCurvature I M (g a) :=
  metricAverageScalarCurvature_surface_eq_const_on_Ico hdim (hg.mono Ico_subset_Ici_self)
    ⟨ht, lt_add_one t⟩

/-- Oriented Gauss–Bonnet link: `r_g = 4 π χ_dR(M) / Vol(M, g)`. -/
theorem metricAverageScalarCurvature_surface_eq_of_orientation
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) (g : RMet) :
    metricAverageScalarCurvature I M g =
      4 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g :=
  metricAverageScalarCurvature_surface_eq hdim o g

/-- On a closed oriented nonempty `2`-surface, `r_g < 0 ↔ χ_dR(M) < 0`. -/
theorem metricAverageScalarCurvature_surface_lt_zero_iff [Nonempty M]
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) (g : RMet) :
    metricAverageScalarCurvature I M g < 0 ↔ TauCeti.deRhamEulerChar I M < 0 := by
  rw [metricAverageScalarCurvature_surface_eq hdim o g,
    div_lt_iff₀ (metricTotalVolume_pos g), zero_mul]
  have h4pi : (0 : ℝ) < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · intro h; exact_mod_cast (by nlinarith : (TauCeti.deRhamEulerChar I M : ℝ) < 0)
  · intro h; exact mul_neg_of_pos_of_neg h4pi (by exact_mod_cast h)

/-- On a closed oriented nonempty `2`-surface, `r_g = 0 ↔ χ_dR(M) = 0`. -/
theorem metricAverageScalarCurvature_surface_eq_zero_iff [Nonempty M]
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) (g : RMet) :
    metricAverageScalarCurvature I M g = 0 ↔ TauCeti.deRhamEulerChar I M = 0 := by
  rw [metricAverageScalarCurvature_surface_eq hdim o g,
    div_eq_zero_iff, or_iff_left (metricTotalVolume_pos g).ne']
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  rw [mul_eq_zero, or_iff_right h4pi]
  exact Int.cast_eq_zero

/-- On a closed oriented nonempty `2`-surface, `0 < r_g ↔ 0 < χ_dR(M)`. -/
theorem metricAverageScalarCurvature_surface_pos_iff [Nonempty M]
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2)) (g : RMet) :
    0 < metricAverageScalarCurvature I M g ↔ 0 < TauCeti.deRhamEulerChar I M := by
  rw [metricAverageScalarCurvature_surface_eq hdim o g,
    div_pos_iff_of_pos_right (metricTotalVolume_pos g)]
  have h4pi : (0 : ℝ) < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · intro h; exact Int.cast_pos.mp (by nlinarith : (0 : ℝ) < (TauCeti.deRhamEulerChar I M : ℝ))
  · intro h; exact mul_pos h4pi (Int.cast_pos.mpr h)

end AverageScalarCurvatureConstancy

/-! ### 2. Sharp Curvature Lower Barrier `(\ref{RRRk})` and Bounds `\label{procurest}` -/

section SurfaceCurvatureBarrier

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [I.Boundaryless] in
private lemma nonempty_of_averageScalarCurvature_ne_zero (g : RMet)
    (hr : metricAverageScalarCurvature I M g ≠ 0) : Nonempty M := by
  by_contra hM
  rw [not_nonempty_iff] at hM
  exact hr (by rw [metricAverageScalarCurvature_def, integral_of_isEmpty, zero_div])

omit [I.Boundaryless] in
private lemma lowerBound_le_averageScalarCurvature (g : RMet) [Nonempty M] {ρ₀ : ℝ}
    (hρ₀ : ∀ x : M, ρ₀ ≤ mScal g x) : ρ₀ ≤ metricAverageScalarCurvature I M g := by
  rw [metricAverageScalarCurvature_def, le_div_iff₀ (metricTotalVolume_pos g)]
  let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) g
  have hR_cont : Continuous (mScal g) := (contMDiff_metricScalarCurvature_slice g).continuous
  have hR_int : Integrable (mScal g) (dV g) :=
    hR_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    ρ₀ * metricTotalVolume I M g = ∫ _ : M, ρ₀ ∂dV g := by
      rw [integral_const, smul_eq_mul, ← metricTotalVolume_def, mul_comm]
    _ ≤ ∫ x : M, mScal g x ∂dV g := integral_mono (integrable_const ρ₀) hR_int hρ₀

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
private lemma inf_scalarCurvature_le (g : RMet) (x : M) :
    sInf (Set.range (mScal g)) ≤ mScal g x := by
  have hcont : Continuous (mScal g) := (contMDiff_metricScalarCurvature_slice g).continuous
  have hbdd : BddBelow (Set.range (mScal g)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hcont).bddBelow
  exact csInf_le hbdd (mem_range_self x)

/-- **Equation `(\ref{RRRk})` on `[0, T)` (`main.tex:1344`)**:
along a smooth normalized Ricci flow on a closed `2`-surface with `r = r(g(0)) < 0`, any initial
lower bound `∀ x, ρ₀ ≤ R(0, x)` yields the sharp Riccati lower bound
`r / (1 - (1 - r / ρ₀) exp(r t)) ≤ R(t, x)` for all `t ∈ [0, T)` and `x ∈ M`, proved under
standard Lean axioms. -/
theorem normalizedRicci_surface_scalarCurvature_ge_barrier_on_Ico
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {T ρ₀ : ℝ}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) < 0)
    (hinit : ∀ x : M, ρ₀ ≤ mScal (g 0) x) :
    let r := metricAverageScalarCurvature I M (g 0)
    ∀ t ∈ Ico 0 T, ∀ x : M, surfaceNegCurvBarrier r ρ₀ t ≤ mScal (g t) x := by
  intro r t ht x
  have _ : Nonempty M := nonempty_of_averageScalarCurvature_ne_zero (g 0) hr.ne
  have hρ_le : ρ₀ ≤ r := lowerBound_le_averageScalarCurvature (g 0) hinit
  have hρ_neg : ρ₀ < 0 := hρ_le.trans_lt hr
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [surfaceNegCurvBarrier_zero hr.ne hρ_neg.ne]; exact hinit x
  let b : ℝ := t; let c : ℝ := (t + T) / 2
  have hb0 : (0 : ℝ) ≤ b := ht.1
  have hbc : b < c := by dsimp only [b, c]; linarith [ht.2]
  have hcT : c ≤ T := by dsimp only [c]; linarith [ht.2]
  have hsub : Ico 0 c ⊆ Ico 0 T := Ico_subset_Ico_right hcT
  have hge := parabolic_lower_bound_of_ge_mul_laplaceBeltrami (g := g) hb0
    (α := fun _ _ ↦ (1 : ℝ)) (u := fun τ y ↦ mScal (g τ) y)
    (u_t := fun τ y ↦
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature y +
        (leviCivitaConnection I M).scalarCurvature y *
          ((leviCivitaConnection I M).scalarCurvature y - metricAverageScalarCurvature I M (g τ)))
    (X := fun _ _ ↦ 0) (φ := surfaceNegCurvBarrier r ρ₀)
    (φ' := fun τ ↦ surfaceNegCurvBarrier r ρ₀ τ * (surfaceNegCurvBarrier r ρ₀ τ - r))
    (F := fun _ s ↦ s * (s - r))
    (fun _ _ _ ↦ zero_le_one)
    (continuousOn_metricScalarCurvature_Icc hb0 hbc (hg.mono hsub).smooth)
    (fun τ _ ↦ contMDiff_metricScalarCurvature_slice (g τ))
    (fun τ hτ y ↦ by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
      exact (((hg.mono hsub).mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature_surface hdim
        isOpen_Ioo ⟨hτ.1, lt_of_le_of_lt hτ.2 hbc⟩ (fun _ _ _ ↦ rfl) y).hasDerivWithinAt)
    ((continuousOn_surfaceNegCurvBarrier hr hρ_le).mono fun τ hτ ↦ hτ.1)
    (fun τ hτ ↦ (hasDerivAt_surfaceNegCurvBarrier hr hρ_le hτ.1.le).hasDerivWithinAt)
    (fun y ↦ by rw [surfaceNegCurvBarrier_zero hr.ne hρ_neg.ne]; exact hinit y)
    (fun _ _ ↦ le_rfl)
    (fun τ hτ y ↦ by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
      dsimp only
      have hr_const : metricAverageScalarCurvature I M (g τ) = r :=
        metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg
          ⟨hτ.1.le, hτ.2.trans_lt ht.2⟩
      rw [hr_const, show (fun z ↦ mScal (g τ) z) = (leviCivitaConnection I M).scalarCurvature from
          funext fun z ↦ metricScalarCurvature_eq_scalarCurvature (g τ) (fun _ _ _ ↦ rfl) z,
        metricScalarCurvature_eq_scalarCurvature (g τ) (fun _ _ _ ↦ rfl) y,
        one_mul, inner_zero_left, add_zero])
    ⟨-r, fun τ hτ y hlt ↦ by
      have hφ_neg : surfaceNegCurvBarrier r ρ₀ τ < 0 :=
        surfaceNegCurvBarrier_neg hr hρ_le hτ.1.le
      have hdiff : surfaceNegCurvBarrier r ρ₀ τ * (surfaceNegCurvBarrier r ρ₀ τ - r) -
          mScal (g τ) y * (mScal (g τ) y - r) =
          (surfaceNegCurvBarrier r ρ₀ τ + mScal (g τ) y - r) *
            (surfaceNegCurvBarrier r ρ₀ τ - mScal (g τ) y) := by ring
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hlt.le)⟩
  exact hge t (right_mem_Icc.mpr hb0) x

/-- **Equation `(\ref{RRRk})` on `[0, ∞)` (`main.tex:1344`)**, proved under standard Lean
axioms. -/
theorem normalizedRicci_surface_scalarCurvature_ge_barrier_on_Ici
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {ρ₀ : ℝ}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) < 0)
    (hinit : ∀ x : M, ρ₀ ≤ mScal (g 0) x) :
    let r := metricAverageScalarCurvature I M (g 0)
    ∀ t ∈ Ici (0 : ℝ), ∀ x : M, surfaceNegCurvBarrier r ρ₀ t ≤ mScal (g t) x :=
  fun t ht x ↦ normalizedRicci_surface_scalarCurvature_ge_barrier_on_Ico hdim
    (hg.mono Ico_subset_Ici_self) hr hinit t ⟨ht, lt_add_one t⟩ x

/-- **Proposition 5.3 (`\label{procurest}`, `main.tex:1299–1310`, `(\ref{RRRk})`)** on `[0, ∞)`:
existence of a constant `C > 0` depending only on `g(0)` giving all three Chow–Knopf two-sided
scalar curvature estimates together with the sharp `(\ref{RRRk})` barrier for `r < 0`. -/
theorem prop_5_3_scalarCurvature_bounds_Ici [ConnectedSpace M]
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0)) :
    let r := metricAverageScalarCurvature I M (g 0)
    let ρ₀ := sInf (Set.range (mScal (g 0)))
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
        (r < 0 →
          surfaceNegCurvBarrier r ρ₀ t ≤ mScal (g t) x ∧
          r - C * Real.exp (r * t) ≤ mScal (g t) x ∧
            mScal (g t) x ≤ r + C * Real.exp (r * t)) ∧
        (r = 0 →
          -C / (1 + C * t) ≤ mScal (g t) x ∧ mScal (g t) x ≤ C) ∧
        (0 < r →
          -C * Real.exp (r * t) ≤ mScal (g t) x ∧
            mScal (g t) x ≤ r + C * Real.exp (r * t)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ici
      hdim hg
  refine ⟨C, hC_pos, fun t ht x ↦ ⟨fun hr ↦ ?_, (hC t ht x).2.1, (hC t ht x).2.2⟩⟩
  exact ⟨normalizedRicci_surface_scalarCurvature_ge_barrier_on_Ici hdim hg hr
      (inf_scalarCurvature_le (g 0)) t ht x, (hC t ht x).1 hr⟩

end SurfaceCurvatureBarrier

/-! ### 3. Surface `p`-Laplace Derivative Bounds and Local-Domination Helpers -/

section SurfaceDerivativeHelpers

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

omit [T2Space M] [I.Boundaryless] [ConnectedSpace M] in
private lemma testFamily_ge_eigenvalue_Ioi {g : ℝ → RMet} {p : ℝ} (hp : 1 < p)
    {s : Set ℝ} {f f_t : ℝ → M → ℝ}
    (hf : IsNormalizedPLaplaceTestFamily g p (interior s) f f_t)
    {t : ℝ} (ht : t ∈ interior s) :
    firstPLaplaceEigenvalue (g t) p ≤ generalSmoothEigenvalueFun g p f t :=
  generalSmoothEigenvalueFun_ge_firstPLaplaceEigenvalue g hp (hf.spatial_c1 t ht)
    (hf.norm_lp_eq_one t ht) (hf.signedPower_mean_zero t ht)

omit [T2Space M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] in
private lemma continuous_metricGradNorm_rpow {g₀ : RMet} {p : ℝ} (hp0 : 0 ≤ p)
    {f₀ : M → ℝ} (hf₀ : ContMDiff I 𝓘(ℝ) 1 f₀) :
    Continuous (fun x : M ↦ mNorm g₀ f₀ x ^ p) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g₀.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle g₀.toContinuousRiemannianMetric
  rw [show (fun x ↦ mNorm g₀ f₀ x ^ p) = fun x ↦ ‖mgradient I f₀ x‖ ^ p from
    funext fun x ↦ by
      rw [metricGradNorm_def, metricGradNormSq_def]
      dsimp only
      exact congrArg (· ^ p) (Real.sqrt_sq (norm_nonneg _))]
  exact (continuous_norm_mgradient hf₀).rpow_const fun _ ↦ Or.inr hp0

omit [I.Boundaryless] [ConnectedSpace M] in
private lemma integral_abs_rpow_mul_ge {g₀ : RMet} {p L : ℝ} (hp0 : 0 < p) {f₀ : M → ℝ}
    (heig : IsFirstPLaplaceEigenfunction g₀ p f₀) (hL : ∀ x : M, L ≤ mScal g₀ x)
    (hRc : Continuous (mScal g₀)) :
    L ≤ ∫ x : M, |f₀ x| ^ p * mScal g₀ x ∂dV g₀ := by
  let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) g₀
  have hfc : Continuous (fun x : M ↦ |f₀ x| ^ p) :=
    heig.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le
  rw [← one_mul L, ← heig.integral_abs_rpow_eq_one, ← integral_mul_const]
  exact integral_mono
    ((hfc.mul_const L).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hfc.mul hRc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun x ↦ mul_le_mul_of_nonneg_left (hL x) (Real.rpow_nonneg (abs_nonneg _) _)

omit [I.Boundaryless] [ConnectedSpace M] in
private lemma integral_abs_rpow_mul_le {g₀ : RMet} {p U : ℝ} (hp0 : 0 < p) {f₀ : M → ℝ}
    (heig : IsFirstPLaplaceEigenfunction g₀ p f₀) (hU : ∀ x : M, mScal g₀ x ≤ U)
    (hRc : Continuous (mScal g₀)) :
    ∫ x : M, |f₀ x| ^ p * mScal g₀ x ∂dV g₀ ≤ U := by
  let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) g₀
  have hfc : Continuous (fun x : M ↦ |f₀ x| ^ p) :=
    heig.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le
  rw [← one_mul U, ← heig.integral_abs_rpow_eq_one, ← integral_mul_const]
  exact integral_mono
    ((hfc.mul hRc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hfc.mul_const U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun x ↦ mul_le_mul_of_nonneg_left (hU x) (Real.rpow_nonneg (abs_nonneg _) _)

omit [I.Boundaryless] [ConnectedSpace M] in
private lemma integral_gradNorm_rpow_mul_ge {g₀ : RMet} {p L : ℝ} (hp0 : 0 < p) {f₀ : M → ℝ}
    (heig : IsFirstPLaplaceEigenfunction g₀ p f₀) (hL : ∀ x : M, L ≤ mScal g₀ x)
    (hRc : Continuous (mScal g₀)) :
    firstPLaplaceEigenvalue g₀ p * L ≤ ∫ x : M, mNorm g₀ f₀ x ^ p * mScal g₀ x ∂dV g₀ := by
  let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) g₀
  have hgnc := continuous_metricGradNorm_rpow (g₀ := g₀) hp0.le heig.contMDiff
  rw [← heig.pLaplaceDirichletEnergy_eq, pLaplaceDirichletEnergy_def, ← integral_mul_const]
  exact integral_mono
    ((hgnc.mul_const L).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hgnc.mul hRc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun x ↦ mul_le_mul_of_nonneg_left (hL x) (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) _)

omit [I.Boundaryless] [ConnectedSpace M] in
private lemma integral_gradNorm_rpow_mul_le {g₀ : RMet} {p U : ℝ} (hp0 : 0 < p) {f₀ : M → ℝ}
    (heig : IsFirstPLaplaceEigenfunction g₀ p f₀) (hU : ∀ x : M, mScal g₀ x ≤ U)
    (hRc : Continuous (mScal g₀)) :
    ∫ x : M, mNorm g₀ f₀ x ^ p * mScal g₀ x ∂dV g₀ ≤ firstPLaplaceEigenvalue g₀ p * U := by
  let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) g₀
  have hgnc := continuous_metricGradNorm_rpow (g₀ := g₀) hp0.le heig.contMDiff
  rw [← heig.pLaplaceDirichletEnergy_eq, pLaplaceDirichletEnergy_def, ← integral_mul_const]
  exact integral_mono
    ((hgnc.mul hRc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hgnc.mul_const U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun x ↦ mul_le_mul_of_nonneg_left (hU x) (Real.rpow_nonneg (metricGradNorm_nonneg _ _ _) _)

private abbrev surfaceDerivExpr (g₀ : RMet) (p : ℝ) (f₀ : M → ℝ) : ℝ :=
  firstPLaplaceEigenvalue g₀ p * (∫ x, |f₀ x| ^ p * mScal g₀ x ∂dV g₀) +
    (p / 2 - 1) * (∫ x, mNorm g₀ f₀ x ^ p * mScal g₀ x ∂dV g₀) -
    (p / 2) * metricAverageScalarCurvature I M g₀ * firstPLaplaceEigenvalue g₀ p

omit [I.Boundaryless] [ConnectedSpace M] in
private lemma deriv_surface_ge_of_ge_two {g₀ : RMet} {p L r₀ : ℝ} (hp : 1 < p) (hp2 : 2 ≤ p)
    {f₀ : M → ℝ} (heig : IsFirstPLaplaceEigenfunction g₀ p f₀)
    (hr_eq : metricAverageScalarCurvature I M g₀ = r₀)
    (hL : ∀ x : M, L ≤ mScal g₀ x) (hRc : Continuous (mScal g₀)) :
    (p / 2) * (L - r₀) * firstPLaplaceEigenvalue g₀ p ≤ surfaceDerivExpr g₀ p f₀ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 := mul_le_mul_of_nonneg_left (integral_abs_rpow_mul_ge hp0 heig hL hRc)
    (firstPLaplaceEigenvalue_nonneg g₀ p)
  have h2 := mul_le_mul_of_nonneg_left (integral_gradNorm_rpow_mul_ge hp0 heig hL hRc)
    (by linarith : 0 ≤ p / 2 - 1)
  dsimp only [surfaceDerivExpr]; rw [hr_eq]; linarith

omit [I.Boundaryless] [ConnectedSpace M] in
private lemma deriv_surface_le_of_ge_two {g₀ : RMet} {p U r₀ : ℝ} (hp : 1 < p) (hp2 : 2 ≤ p)
    {f₀ : M → ℝ} (heig : IsFirstPLaplaceEigenfunction g₀ p f₀)
    (hr_eq : metricAverageScalarCurvature I M g₀ = r₀)
    (hU : ∀ x : M, mScal g₀ x ≤ U) (hRc : Continuous (mScal g₀)) :
    surfaceDerivExpr g₀ p f₀ ≤ (p / 2) * (U - r₀) * firstPLaplaceEigenvalue g₀ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 := mul_le_mul_of_nonneg_left (integral_abs_rpow_mul_le hp0 heig hU hRc)
    (firstPLaplaceEigenvalue_nonneg g₀ p)
  have h2 := mul_le_mul_of_nonneg_left (integral_gradNorm_rpow_mul_le hp0 heig hU hRc)
    (by linarith : 0 ≤ p / 2 - 1)
  dsimp only [surfaceDerivExpr]; rw [hr_eq]; linarith

omit [I.Boundaryless] [ConnectedSpace M] in
private lemma deriv_surface_ge_of_lt_two {g₀ : RMet} {p L U r₀ : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f₀ : M → ℝ} (heig : IsFirstPLaplaceEigenfunction g₀ p f₀)
    (hr_eq : metricAverageScalarCurvature I M g₀ = r₀)
    (hL : ∀ x : M, L ≤ mScal g₀ x) (hU : ∀ x : M, mScal g₀ x ≤ U)
    (hRc : Continuous (mScal g₀)) :
    (L + (p / 2 - 1) * U - (p / 2) * r₀) * firstPLaplaceEigenvalue g₀ p ≤
      surfaceDerivExpr g₀ p f₀ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 := mul_le_mul_of_nonneg_left (integral_abs_rpow_mul_ge hp0 heig hL hRc)
    (firstPLaplaceEigenvalue_nonneg g₀ p)
  have h2 := mul_le_mul_of_nonpos_left (integral_gradNorm_rpow_mul_le hp0 heig hU hRc)
    (by linarith : p / 2 - 1 ≤ 0)
  dsimp only [surfaceDerivExpr]; rw [hr_eq]; linarith

omit [I.Boundaryless] [ConnectedSpace M] in
private lemma deriv_surface_le_of_lt_two {g₀ : RMet} {p L U r₀ : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f₀ : M → ℝ} (heig : IsFirstPLaplaceEigenfunction g₀ p f₀)
    (hr_eq : metricAverageScalarCurvature I M g₀ = r₀)
    (hL : ∀ x : M, L ≤ mScal g₀ x) (hU : ∀ x : M, mScal g₀ x ≤ U)
    (hRc : Continuous (mScal g₀)) :
    surfaceDerivExpr g₀ p f₀ ≤
      (U + (p / 2 - 1) * L - (p / 2) * r₀) * firstPLaplaceEigenvalue g₀ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 := mul_le_mul_of_nonneg_left (integral_abs_rpow_mul_le hp0 heig hU hRc)
    (firstPLaplaceEigenvalue_nonneg g₀ p)
  have h2 := mul_le_mul_of_nonpos_left (integral_gradNorm_rpow_mul_ge hp0 heig hL hRc)
    (by linarith : p / 2 - 1 ≤ 0)
  dsimp only [surfaceDerivExpr]; rw [hr_eq]; linarith

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] in
private lemma hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun τ ↦ c * τ) c t := by
  simpa only [mul_one] using (show HasDerivAt (fun τ ↦ c * τ) (c * 1) t from
    (hasDerivAt_id t).const_mul c)

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] in
private lemma hasDerivAt_one_add_mul_rpow {C α t : ℝ} (ht_pos : 0 < 1 + C * t) :
    HasDerivAt (fun τ ↦ (1 + C * τ) ^ α) (α * C * (1 + C * t) ^ (α - 1)) t := by
  have hlin : HasDerivAt (fun τ ↦ 1 + C * τ) C t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_const_mul_id C t)
    change HasDerivAt (fun τ ↦ 1 + C * τ) (0 + C) t at h
    simpa only [zero_add] using h
  exact (hlin.rpow_const (Or.inl ht_pos.ne')).congr_deriv (by ring)

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] in
private lemma hasDerivAt_exp_const_mul {c t : ℝ} :
    HasDerivAt (fun τ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  simpa only [mul_comm] using (hasDerivAt_const_mul_id c t).exp

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] in
private lemma hasDerivAt_exp_coeff_exp {a r t : ℝ} :
    HasDerivAt (fun τ ↦ Real.exp (a * Real.exp (r * τ)))
      (a * r * Real.exp (r * t) * Real.exp (a * Real.exp (r * t))) t :=
  ((hasDerivAt_exp_const_mul (c := r) (t := t)).const_mul a).exp.congr_deriv (by ring)

private lemma normalizedRicci_surface_localBar_Ico
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T : ℝ}
    (hp : 1 < p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    {R : ℝ → ℝ → ℝ → Prop}
    (hdom : ∀ t₀ ∈ Ioo 0 T, ∀ f₀ : M → ℝ, IsFirstPLaplaceEigenfunction (g t₀) p f₀ →
      R t₀ (surfaceDerivExpr (g t₀) p f₀) (firstPLaplaceEigenvalue (g t₀) p))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = firstPLaplaceEigenvalue (g t₀) p ∧
      (∀ t ∈ Ico 0 T ∩ Ioo (t₀ - η) (t₀ + η), firstPLaplaceEigenvalue (g t) p ≤ G t) ∧
      R t₀ G'₀ (G t₀) := by
  have hdim1 : 1 ≤ finrank ℝ E := by omega
  have ht₀i : t₀ ∈ interior (Ico 0 T) := by rwa [interior_Ico]
  obtain ⟨f₀, hf₀⟩ := exists_isFirstPLaplaceEigenfunction (g t₀) hp hdim1
  obtain ⟨f, f_t, hft₀, hfam⟩ := exists_canonical_testFamily_normalizedRicciFlow hg hp hf₀
  have heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀) := hft₀.symm ▸ hf₀
  refine ⟨generalSmoothEigenvalueFun g p f, _, min t₀ (T - t₀), lt_min ht₀.1 (sub_pos.mpr ht₀.2),
    hasDerivAt_generalSmoothEigenvalueFun_normalizedRicciFlow_surface hdim hg hp hfam ht₀i heig,
    generalSmoothEigenvalueFun_eq_of_eigenfunction g heig, fun t ht ↦ ?_, ?_⟩
  · have hti : t ∈ interior (Ico 0 T) := by
      rw [interior_Ico]
      exact ⟨by linarith [ht.2.1, min_le_left t₀ (T - t₀)],
        by linarith [ht.2.2, min_le_right t₀ (T - t₀)]⟩
    exact testFamily_ge_eigenvalue_Ioi hp hfam hti
  · rw [generalSmoothEigenvalueFun_eq_of_eigenfunction g heig]
    exact hdom t₀ ht₀ (f t₀) heig

private lemma normalizedRicci_surface_mul_monotoneOn_Ico
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T : ℝ} {w w' : ℝ → ℝ}
    (hp : 1 < p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hw_pos : ∀ t ∈ Ico 0 T, 0 < w t) (hw_deriv : ∀ t ∈ Ico 0 T, HasDerivAt w (w' t) t)
    (hdom : ∀ t₀ ∈ Ioo 0 T, ∀ f₀ : M → ℝ, IsFirstPLaplaceEigenfunction (g t₀) p f₀ →
      -(w' t₀ / w t₀) * firstPLaplaceEigenvalue (g t₀) p ≤ surfaceDerivExpr (g t₀) p f₀) :
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * w t) (Ico 0 T) :=
  monotoneOn_mul_of_locally_dominated_deriv_ge
    (continuousOn_firstPLaplaceEigenvalue hp (by omega) hg.smooth.continuousOn)
    (fun t _ ↦ firstPLaplaceEigenvalue_pos (g t) hp (by omega)) hw_pos hw_deriv fun _ ht₀ ↦
      normalizedRicci_surface_localBar_Ico hdim hp hg
        (R := fun t g'₀ g₀ ↦ -(w' t / w t) * g₀ ≤ g'₀) hdom ht₀

private lemma normalizedRicci_surface_log_add_monotoneOn_Ico
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T : ℝ} {ψ ψ' : ℝ → ℝ}
    (hp : 1 < p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t)
    (hdom : ∀ t₀ ∈ Ioo 0 T, ∀ f₀ : M → ℝ, IsFirstPLaplaceEigenfunction (g t₀) p f₀ →
      -ψ' t₀ * firstPLaplaceEigenvalue (g t₀) p ≤ surfaceDerivExpr (g t₀) p f₀) :
    MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) + ψ t) (Ico 0 T) :=
  monotoneOn_log_add_of_locally_dominated_deriv_ge
    (continuousOn_firstPLaplaceEigenvalue hp (by omega) hg.smooth.continuousOn)
    (fun t _ ↦ firstPLaplaceEigenvalue_pos (g t) hp (by omega)) hψ_deriv fun _ ht₀ ↦
      normalizedRicci_surface_localBar_Ico hdim hp hg
        (R := fun t g'₀ g₀ ↦ -ψ' t * g₀ ≤ g'₀) hdom ht₀

private lemma normalizedRicci_surface_mul_antitoneOn_Ico
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T : ℝ} {w w' : ℝ → ℝ}
    (hp : 1 < p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hw_pos : ∀ t ∈ Ico 0 T, 0 < w t) (hw_deriv : ∀ t ∈ Ico 0 T, HasDerivAt w (w' t) t)
    (hdom : ∀ t₀ ∈ Ioo 0 T, ∀ f₀ : M → ℝ, IsFirstPLaplaceEigenfunction (g t₀) p f₀ →
      surfaceDerivExpr (g t₀) p f₀ ≤ -(w' t₀ / w t₀) * firstPLaplaceEigenvalue (g t₀) p) :
    AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * w t) (Ico 0 T) :=
  antitoneOn_mul_of_locally_dominated_deriv_le
    (continuousOn_firstPLaplaceEigenvalue hp (by omega) hg.smooth.continuousOn)
    (fun t _ ↦ firstPLaplaceEigenvalue_pos (g t) hp (by omega)) hw_pos hw_deriv fun _ ht₀ ↦
      normalizedRicci_surface_localBar_Ico hdim hp hg
        (R := fun t g'₀ g₀ ↦ g'₀ ≤ -(w' t / w t) * g₀) hdom ht₀

private lemma normalizedRicci_surface_log_add_antitoneOn_Ico
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T : ℝ} {ψ ψ' : ℝ → ℝ}
    (hp : 1 < p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t)
    (hdom : ∀ t₀ ∈ Ioo 0 T, ∀ f₀ : M → ℝ, IsFirstPLaplaceEigenfunction (g t₀) p f₀ →
      surfaceDerivExpr (g t₀) p f₀ ≤ -ψ' t₀ * firstPLaplaceEigenvalue (g t₀) p) :
    AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) + ψ t) (Ico 0 T) :=
  antitoneOn_log_add_of_locally_dominated_deriv_le
    (continuousOn_firstPLaplaceEigenvalue hp (by omega) hg.smooth.continuousOn)
    (fun t _ ↦ firstPLaplaceEigenvalue_pos (g t) hp (by omega)) hψ_deriv fun _ ht₀ ↦
      normalizedRicci_surface_localBar_Ico hdim hp hg
        (R := fun t g'₀ g₀ ↦ g'₀ ≤ -ψ' t * g₀) hdom ht₀


omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] in
private lemma monotoneOn_Ici_of_forall_Ico {F : ℝ → ℝ}
    (h : ∀ T : ℝ, 0 < T → MonotoneOn F (Ico 0 T)) : MonotoneOn F (Ici 0) :=
  fun _ ht₁ t₂ ht₂ hle ↦ h (t₂ + 1) (by linarith [ht₂.out]) ⟨ht₁, by linarith⟩
    ⟨ht₂, by linarith⟩ hle

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] in
private lemma antitoneOn_Ici_of_forall_Ico {F : ℝ → ℝ}
    (h : ∀ T : ℝ, 0 < T → AntitoneOn F (Ico 0 T)) : AntitoneOn F (Ici 0) :=
  fun _ ht₁ t₂ ht₂ hle ↦ h (t₂ + 1) (by linarith [ht₂.out]) ⟨ht₁, by linarith⟩
    ⟨ht₂, by linarith⟩ hle

end SurfaceDerivativeHelpers

/-! ### 4. Theorem 1.5 / Corollary 5.4: Increasing Quantities -/

section Theorem15Coro17

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

private lemma coro17_neg_ge_two_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T ρ₀ : ℝ}
    (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) < 0) (hinit : ∀ x : M, ρ₀ ≤ mScal (g 0) x) :
    let r := metricAverageScalarCurvature I M (g 0)
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * surfaceNegWeight r ρ₀ t ^ (p / 2))
      (Ico 0 T) := by
  intro r
  have hp : 1 < p := by linarith
  have hρ_le : ρ₀ ≤ r := lowerBound_le_averageScalarCurvature (g 0) hinit
  have hbar := normalizedRicci_surface_scalarCurvature_ge_barrier_on_Ico hdim hg hr hinit
  have hw_pos : ∀ t ∈ Ico 0 T, 0 < surfaceNegWeight r ρ₀ t ^ (p / 2) := fun t ht ↦
    Real.rpow_pos_of_pos (surfaceNegWeight_pos hr hρ_le ht.1) _
  let w' : ℝ → ℝ := fun t ↦
    (p / 2) * (r - surfaceNegCurvBarrier r ρ₀ t) * surfaceNegWeight r ρ₀ t ^ (p / 2)
  refine normalizedRicci_surface_mul_monotoneOn_Ico hdim hp hg hw_pos
    (fun t ht ↦ hasDerivAt_surfaceNegWeight_rpow hr hρ_le ht.1) fun t₀ ht₀ f₀ heig ↦ ?_
  have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hRc : Continuous (mScal (g t₀)) := (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hr_eq : metricAverageScalarCurvature I M (g t₀) = r :=
    metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m
  have hw_div : -(w' t₀ / surfaceNegWeight r ρ₀ t₀ ^ (p / 2)) =
      (p / 2) * (surfaceNegCurvBarrier r ρ₀ t₀ - r) := by
    dsimp only [w']; field_simp [(hw_pos t₀ ht₀m).ne']; ring
  rw [hw_div]
  exact deriv_surface_ge_of_ge_two hp hp2 heig hr_eq (hbar t₀ ht₀m) hRc

/-- **Theorem 1.5 / Corollary 5.4 (`\label{coro17}`, case `r < 0`, `p ≥ 2`)**, proved under
standard Lean axioms: `t ↦ λ_{1,p}(g(t)) * surfaceNegWeight r ρ₀ t ^ (p / 2)` is monotone
increasing on `[0, ∞)`. -/
theorem coro17_neg_ge_two (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p ρ₀ : ℝ}
    (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) < 0)
    (hinit : ∀ x : M, ρ₀ ≤ mScal (g 0) x) :
    let r := metricAverageScalarCurvature I M (g 0)
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * surfaceNegWeight r ρ₀ t ^ (p / 2))
      (Ici 0) :=
  monotoneOn_Ici_of_forall_Ico fun _ _ ↦
    coro17_neg_ge_two_Ico hdim hp2 (hg.mono Ico_subset_Ici_self) hr hinit

private lemma coro17_neg_lt_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet}
    {p T ρ₀ C : ℝ} (hp : 1 < p) (hp2 : p < 2) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) < 0) (hinit : ∀ x : M, ρ₀ ≤ mScal (g 0) x)
    (hup : ∀ t ∈ Ico 0 T, ∀ x : M,
      mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
        C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
      (surfaceNegWeight r ρ₀ t * Real.exp ((1 - p / 2) * (C / r) * Real.exp (r * t))))
      (Ico 0 T) := by
  intro r
  have hρ_le : ρ₀ ≤ r := lowerBound_le_averageScalarCurvature (g 0) hinit
  have hbar := normalizedRicci_surface_scalarCurvature_ge_barrier_on_Ico hdim hg hr hinit
  let a : ℝ := (1 - p / 2) * (C / r)
  let w : ℝ → ℝ := fun t ↦ surfaceNegWeight r ρ₀ t * Real.exp (a * Real.exp (r * t))
  let w' : ℝ → ℝ := fun t ↦
    ((r - surfaceNegCurvBarrier r ρ₀ t) + (1 - p / 2) * C * Real.exp (r * t)) * w t
  have hw_pos : ∀ t ∈ Ico 0 T, 0 < w t := fun t ht ↦
    mul_pos (surfaceNegWeight_pos hr hρ_le ht.1) (Real.exp_pos _)
  have hw_deriv : ∀ t ∈ Ico 0 T, HasDerivAt w (w' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_surfaceNegWeight_rpow (r := r) (ρ₀ := ρ₀) (α := 1) hr hρ_le ht.1
    simp only [Real.rpow_one, one_mul] at h1
    refine (h1.mul (hasDerivAt_exp_coeff_exp (a := a) (r := r) (t := t))).congr_deriv ?_
    have hr_ne : r ≠ 0 := hr.ne
    dsimp only [w', w, a]; field_simp [hr_ne]
  refine normalizedRicci_surface_mul_monotoneOn_Ico hdim hp hg hw_pos hw_deriv
    fun t₀ ht₀ f₀ heig ↦ ?_
  have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hRc : Continuous (mScal (g t₀)) := (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hr_eq : metricAverageScalarCurvature I M (g t₀) = r :=
    metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m
  have hw_div : -(w' t₀ / w t₀) =
      surfaceNegCurvBarrier r ρ₀ t₀ + (p / 2 - 1) * (r + C * Real.exp (r * t₀)) - (p / 2) * r := by
    dsimp only [w']; rw [mul_div_cancel_right₀ _ (hw_pos t₀ ht₀m).ne']; ring
  rw [hw_div]
  exact deriv_surface_ge_of_lt_two hp hp2 heig hr_eq (hbar t₀ ht₀m) (hup t₀ ht₀m) hRc

/-- **Theorem 1.5 / Corollary 5.4 (`\label{coro17}`, case `r < 0`, `1 < p < 2`)**, explicit-bound
under standard Lean axioms version. -/
theorem coro17_neg_lt_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p ρ₀ C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) < 0)
    (hinit : ∀ x : M, ρ₀ ≤ mScal (g 0) x)
    (hup : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
        C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
      (surfaceNegWeight r ρ₀ t * Real.exp ((1 - p / 2) * (C / r) * Real.exp (r * t)))) (Ici 0) :=
  monotoneOn_Ici_of_forall_Ico fun _ _ ↦ coro17_neg_lt_two_of_bound_Ico hdim hp hp2
    (hg.mono Ico_subset_Ici_self) hr hinit fun t ht ↦ hup t ht.1

private lemma coro17_zero_ge_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T C : ℝ}
    (hp2 : 2 ≤ p) (hC : 0 < C) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) = 0)
    (hlo : ∀ t ∈ Ico 0 T, ∀ x : M, -C / (1 + C * t) ≤ mScal (g t) x) :
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * (1 + C * t) ^ (p / 2)) (Ico 0 T) := by
  have hp : 1 < p := by linarith
  have hb_pos : ∀ t ∈ Ico 0 T, 0 < 1 + C * t := fun t ht ↦ by have : 0 ≤ t := ht.1; positivity
  let w : ℝ → ℝ := fun t ↦ (1 + C * t) ^ (p / 2)
  let w' : ℝ → ℝ := fun t ↦ (p / 2) * C * (1 + C * t) ^ (p / 2 - 1)
  have hw_pos : ∀ t ∈ Ico 0 T, 0 < w t := fun t ht ↦ Real.rpow_pos_of_pos (hb_pos t ht) _
  refine normalizedRicci_surface_mul_monotoneOn_Ico hdim hp hg hw_pos
    (fun t ht ↦ hasDerivAt_one_add_mul_rpow (hb_pos t ht)) fun t₀ ht₀ f₀ heig ↦ ?_
  have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hRc : Continuous (mScal (g t₀)) := (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hr_eq : metricAverageScalarCurvature I M (g t₀) = 0 :=
    (metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m).trans hr
  have hw_div : -(w' t₀ / w t₀) = (p / 2) * (-C / (1 + C * t₀) - 0) := by
    dsimp only [w', w]; have hb0 := hb_pos t₀ ht₀m
    rw [Real.rpow_sub hb0, Real.rpow_one]
    field_simp [hb0.ne', (Real.rpow_pos_of_pos hb0 (p / 2)).ne']; ring
  rw [hw_div]
  exact deriv_surface_ge_of_ge_two hp hp2 heig hr_eq (hlo t₀ ht₀m) hRc

/-- **Theorem 1.5 / Corollary 5.4 (`\label{coro17}`, case `r = 0`, `p ≥ 2`)**, explicit-bound
under standard Lean axioms version. -/
theorem coro17_zero_ge_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p C : ℝ}
    (hp2 : 2 ≤ p) (hC : 0 < C) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) = 0)
    (hlo : ∀ t ∈ Ici (0 : ℝ), ∀ x : M, -C / (1 + C * t) ≤ mScal (g t) x) :
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * (1 + C * t) ^ (p / 2)) (Ici 0) :=
  monotoneOn_Ici_of_forall_Ico fun _ _ ↦ coro17_zero_ge_two_of_bound_Ico hdim hp2 hC
    (hg.mono Ico_subset_Ici_self) hr fun t ht ↦ hlo t ht.1

private lemma coro17_zero_lt_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hC : 0 < C) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) = 0)
    (hbd : ∀ t ∈ Ico 0 T, ∀ x : M, -C / (1 + C * t) ≤ mScal (g t) x ∧ mScal (g t) x ≤ C) :
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
      ((1 + C * t) * Real.exp ((1 - p / 2) * C * t))) (Ico 0 T) := by
  have hb_pos : ∀ t ∈ Ico 0 T, 0 < 1 + C * t := fun t ht ↦ by have : 0 ≤ t := ht.1; positivity
  let k : ℝ := (1 - p / 2) * C
  let w : ℝ → ℝ := fun t ↦ (1 + C * t) * Real.exp (k * t)
  let w' : ℝ → ℝ := fun t ↦ (C / (1 + C * t) + k) * w t
  have hw_pos : ∀ t ∈ Ico 0 T, 0 < w t := fun t ht ↦ mul_pos (hb_pos t ht) (Real.exp_pos _)
  have hw_deriv : ∀ t ∈ Ico 0 T, HasDerivAt w (w' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_one_add_mul_rpow (C := C) (α := 1) (hb_pos t ht)
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, one_mul] at h1
    refine (h1.mul (hasDerivAt_exp_const_mul (c := k) (t := t))).congr_deriv ?_
    dsimp only [w', w]; field_simp [(hb_pos t ht).ne']
  refine normalizedRicci_surface_mul_monotoneOn_Ico hdim hp hg hw_pos hw_deriv
    fun t₀ ht₀ f₀ heig ↦ ?_
  have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hRc : Continuous (mScal (g t₀)) := (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hr_eq : metricAverageScalarCurvature I M (g t₀) = 0 :=
    (metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m).trans hr
  have hw_div : -(w' t₀ / w t₀) = -C / (1 + C * t₀) + (p / 2 - 1) * C - (p / 2) * 0 := by
    dsimp only [w', k]; rw [mul_div_cancel_right₀ _ (hw_pos t₀ ht₀m).ne']; ring
  rw [hw_div]
  exact deriv_surface_ge_of_lt_two hp hp2 heig hr_eq
    (fun x ↦ (hbd t₀ ht₀m x).1) (fun x ↦ (hbd t₀ ht₀m x).2) hRc

/-- **Theorem 1.5 / Corollary 5.4 (`\label{coro17}`, case `r = 0`, `1 < p < 2`)**, explicit-bound
under standard Lean axioms version. -/
theorem coro17_zero_lt_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hC : 0 < C) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) = 0)
    (hbd : ∀ t ∈ Ici (0 : ℝ), ∀ x : M, -C / (1 + C * t) ≤ mScal (g t) x ∧ mScal (g t) x ≤ C) :
    MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
      ((1 + C * t) * Real.exp ((1 - p / 2) * C * t))) (Ici 0) :=
  monotoneOn_Ici_of_forall_Ico fun _ _ ↦ coro17_zero_lt_two_of_bound_Ico hdim hp hp2 hC
    (hg.mono Ico_subset_Ici_self) hr fun t ht ↦ hbd t ht.1

private lemma coro17_pos_ge_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T C : ℝ}
    (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : 0 < metricAverageScalarCurvature I M (g 0))
    (hlo : ∀ t ∈ Ico 0 T, ∀ x : M,
      -C * Real.exp (metricAverageScalarCurvature I M (g 0) * t) ≤ mScal (g t) x) :
    let r := metricAverageScalarCurvature I M (g 0)
    MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) +
      (p / 2) * ((C / r) * Real.exp (r * t) + r * t)) (Ico 0 T) := by
  intro r
  have hp : 1 < p := by linarith
  let ψ : ℝ → ℝ := fun t ↦ (p / 2) * ((C / r) * Real.exp (r * t) + r * t)
  let ψ' : ℝ → ℝ := fun t ↦ (p / 2) * (C * Real.exp (r * t) + r)
  have hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_exp_const_mul (c := r) (t := t)).const_mul (C / r)).add
      (hasDerivAt_const_mul_id r t)
    refine (h1.const_mul (p / 2)).congr_deriv ?_
    have hr_ne : r ≠ 0 := hr.ne'
    dsimp only [ψ']; field_simp [hr_ne]
  refine normalizedRicci_surface_log_add_monotoneOn_Ico hdim hp hg hψ_deriv fun t₀ ht₀ f₀ heig ↦ ?_
  have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hRc : Continuous (mScal (g t₀)) := (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hr_eq : metricAverageScalarCurvature I M (g t₀) = r :=
    metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m
  have hneg : -ψ' t₀ = (p / 2) * (-C * Real.exp (r * t₀) - r) := by dsimp only [ψ']; ring
  rw [hneg]
  exact deriv_surface_ge_of_ge_two hp hp2 heig hr_eq (hlo t₀ ht₀m) hRc

/-- **Theorem 1.5 / Corollary 5.4 (`\label{coro17}`, case `r > 0`, `p ≥ 2`)**, explicit-bound
under standard Lean axioms version. -/
theorem coro17_pos_ge_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p C : ℝ}
    (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : 0 < metricAverageScalarCurvature I M (g 0))
    (hlo : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      -C * Real.exp (metricAverageScalarCurvature I M (g 0) * t) ≤ mScal (g t) x) :
    let r := metricAverageScalarCurvature I M (g 0)
    MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) +
      (p / 2) * ((C / r) * Real.exp (r * t) + r * t)) (Ici 0) :=
  monotoneOn_Ici_of_forall_Ico fun _ _ ↦ coro17_pos_ge_two_of_bound_Ico hdim hp2
    (hg.mono Ico_subset_Ici_self) hr fun t ht ↦ hlo t ht.1

private lemma coro17_pos_lt_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : 0 < metricAverageScalarCurvature I M (g 0))
    (hbd : ∀ t ∈ Ico 0 T, ∀ x : M,
      -C * Real.exp (metricAverageScalarCurvature I M (g 0) * t) ≤ mScal (g t) x ∧
        mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
          C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) +
      ((2 - p / 2) * (C / r) * Real.exp (r * t) + r * t)) (Ico 0 T) := by
  intro r
  let ψ : ℝ → ℝ := fun t ↦ (2 - p / 2) * (C / r) * Real.exp (r * t) + r * t
  let ψ' : ℝ → ℝ := fun t ↦ (2 - p / 2) * C * Real.exp (r * t) + r
  have hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_exp_const_mul (c := r) (t := t)).const_mul
        ((2 - p / 2) * (C / r))).add (hasDerivAt_const_mul_id r t)
    refine h1.congr_deriv ?_
    have hr_ne : r ≠ 0 := hr.ne'
    dsimp only [ψ']; field_simp [hr_ne]
  refine normalizedRicci_surface_log_add_monotoneOn_Ico hdim hp hg hψ_deriv fun t₀ ht₀ f₀ heig ↦ ?_
  have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hRc : Continuous (mScal (g t₀)) := (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hr_eq : metricAverageScalarCurvature I M (g t₀) = r :=
    metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m
  have hneg : -ψ' t₀ =
      -C * Real.exp (r * t₀) + (p / 2 - 1) * (r + C * Real.exp (r * t₀)) - (p / 2) * r := by
    dsimp only [ψ']; ring
  rw [hneg]
  exact deriv_surface_ge_of_lt_two hp hp2 heig hr_eq
    (fun x ↦ (hbd t₀ ht₀m x).1) (fun x ↦ (hbd t₀ ht₀m x).2) hRc

/-- **Theorem 1.5 / Corollary 5.4 (`\label{coro17}`, case `r > 0`, `1 < p < 2`)**, explicit-bound
under standard Lean axioms version. -/
theorem coro17_pos_lt_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : 0 < metricAverageScalarCurvature I M (g 0))
    (hbd : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      -C * Real.exp (metricAverageScalarCurvature I M (g 0) * t) ≤ mScal (g t) x ∧
        mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
          C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) +
      ((2 - p / 2) * (C / r) * Real.exp (r * t) + r * t)) (Ici 0) :=
  monotoneOn_Ici_of_forall_Ico fun _ _ ↦ coro17_pos_lt_two_of_bound_Ico hdim hp hp2
    (hg.mono Ico_subset_Ici_self) hr fun t ht ↦ hbd t ht.1

/-- Almost-everywhere differentiability of `t ↦ λ_{1,p}(g(t))` along any normalized Ricci flow
on `[0, T)` on a closed `2`-surface, proved without curvature assumptions via Chow–Knopf bounds and
`(\ref{RRRk})`. -/
theorem ae_differentiableAt_firstPLaplaceEigenvalue_normalizedRicci_surface_Ico
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T : ℝ} (hp : 1 < p)
    (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T)) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 T)),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  by_cases hT : T ≤ 0
  · rw [Ico_eq_empty (not_lt.mpr hT), Measure.restrict_empty]; simp
  have hdim1 : 1 ≤ finrank ℝ E := by omega
  let r : ℝ := metricAverageScalarCurvature I M (g 0)
  let ρ₀ : ℝ := sInf (Set.range (mScal (g 0)))
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ico
      hdim hg
  rcases lt_trichotomy r 0 with hr_neg | hr_zero | hr_pos
  · have hρ_le : ρ₀ ≤ r :=
      lowerBound_le_averageScalarCurvature (g 0) (inf_scalarCurvature_le (g 0))
    rcases le_or_gt 2 p with hp2 | hp2
    · exact ae_differentiableAt_of_monotoneOn_mul_pos
        (coro17_neg_ge_two_Ico hdim hp2 hg hr_neg (inf_scalarCurvature_le (g 0)))
        (fun t ht ↦ (hasDerivAt_surfaceNegWeight_rpow hr_neg hρ_le ht.1.le).differentiableAt)
        (fun t ht ↦ (Real.rpow_pos_of_pos (surfaceNegWeight_pos hr_neg hρ_le ht.1.le) _).ne')
    · let a : ℝ := (1 - p / 2) * (C / r)
      refine ae_differentiableAt_of_monotoneOn_mul_pos
        (coro17_neg_lt_two_of_bound_Ico hdim hp hp2 hg hr_neg (inf_scalarCurvature_le (g 0))
          fun t ht x ↦ ((hC t ht x).1 hr_neg).2) ?_ ?_
      · intro t _
        have h1 := (hasDerivAt_surfaceNegWeight r ρ₀ t).differentiableAt
        have h2 := ((hasDerivAt_exp_coeff_exp (a := a) (r := r) (t := t))).differentiableAt
        exact h1.mul h2
      · intro t ht
        exact (mul_pos (surfaceNegWeight_pos hr_neg hρ_le ht.1.le) (Real.exp_pos _)).ne'
  · have hb_pos : ∀ t ∈ Ioo 0 T, 0 < 1 + C * t := fun t ht ↦ by have : 0 ≤ t := ht.1.le; positivity
    rcases le_or_gt 2 p with hp2 | hp2
    · exact ae_differentiableAt_of_monotoneOn_mul_pos
        (coro17_zero_ge_two_of_bound_Ico hdim hp2 hC_pos hg hr_zero
          fun t ht x ↦ ((hC t ht x).2.1 hr_zero).1)
        (fun t ht ↦ (hasDerivAt_one_add_mul_rpow (hb_pos t ht)).differentiableAt)
        (fun t ht ↦ (Real.rpow_pos_of_pos (hb_pos t ht) _).ne')
    · refine ae_differentiableAt_of_monotoneOn_mul_pos
        (coro17_zero_lt_two_of_bound_Ico hdim hp hp2 hC_pos hg hr_zero
          fun t ht x ↦ (hC t ht x).2.1 hr_zero) ?_ ?_
      · intro t _
        exact (differentiableAt_const (1 : ℝ) |>.add
          (differentiableAt_id.const_mul C)).mul
          ((hasDerivAt_exp_const_mul (c := (1 - p / 2) * C) (t := t)).differentiableAt)
      · intro t ht; exact (mul_pos (hb_pos t ht) (Real.exp_pos _)).ne'
  · rcases le_or_gt 2 p with hp2 | hp2
    · refine ae_differentiableAt_of_monotoneOn_log_add
        (fun t _ ↦ firstPLaplaceEigenvalue_pos (g t) hp hdim1) (fun t _ ↦ ?_)
        (coro17_pos_ge_two_of_bound_Ico hdim hp2 hg hr_pos
          fun t ht x ↦ ((hC t ht x).2.2 hr_pos).1)
      exact (((hasDerivAt_exp_const_mul (c := r) (t := t)).differentiableAt.const_mul
        (C / r)).add (differentiableAt_id.const_mul r)).const_mul (p / 2)
    · refine ae_differentiableAt_of_monotoneOn_log_add
        (fun t _ ↦ firstPLaplaceEigenvalue_pos (g t) hp hdim1) (fun t _ ↦ ?_)
        (coro17_pos_lt_two_of_bound_Ico hdim hp hp2 hg hr_pos
          fun t ht x ↦ (hC t ht x).2.2 hr_pos)
      exact ((hasDerivAt_exp_const_mul (c := r) (t := t)).differentiableAt.const_mul
        ((2 - p / 2) * (C / r))).add (differentiableAt_id.const_mul r)

/-- Almost-everywhere differentiability of `t ↦ λ_{1,p}(g(t))` along a global normalized Ricci flow
on `[0, ∞)` on a closed `2`-surface, proved without curvature assumptions. -/
theorem ae_differentiableAt_firstPLaplaceEigenvalue_normalizedRicci_surface_Ici
    (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p : ℝ} (hp : 1 < p)
    (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0)) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t :=
  ae_differentiableAt_Ici_of_forall_Ico fun _ _ ↦
    ae_differentiableAt_firstPLaplaceEigenvalue_normalizedRicci_surface_Ico hdim hp
      (hg.mono Ico_subset_Ici_self)

/-- **Theorem 1.4 (`\label{coro17}`, `main.tex:317–355, 1315–1516`)**:
all six monotonic increasing quantities and almost-everywhere differentiability of `λ_{1,p}(g(t))`
along a global normalized Ricci flow on `[0, ∞)` on a closed `2`-surface, with a constant `C > 0`
depending only on the initial metric `g(0)` (independent of `p`), stated with `r = r(g(0))`
and `ρ₀ = sInf (Set.range (metricScalarCurvature (g 0)))`. -/
theorem coro17 (hdim : finrank ℝ E = 2) {g : ℝ → RMet}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0)) :
    let r := metricAverageScalarCurvature I M (g 0)
    let ρ₀ := sInf (Set.range (mScal (g 0)))
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, 1 < p →
      (r < 0 → 2 ≤ p →
        MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          surfaceNegWeight r ρ₀ t ^ (p / 2)) (Ici 0)) ∧
      (r < 0 → p < 2 →
        MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          (surfaceNegWeight r ρ₀ t * Real.exp ((1 - p / 2) * (C / r) * Real.exp (r * t))))
          (Ici 0)) ∧
      (r = 0 → 2 ≤ p →
        MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * (1 + C * t) ^ (p / 2)) (Ici 0)) ∧
      (r = 0 → p < 2 →
        MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          ((1 + C * t) * Real.exp ((1 - p / 2) * C * t))) (Ici 0)) ∧
      (0 < r → 2 ≤ p →
        MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) +
          (p / 2) * ((C / r) * Real.exp (r * t) + r * t)) (Ici 0)) ∧
      (0 < r → p < 2 →
        MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) +
          ((2 - p / 2) * (C / r) * Real.exp (r * t) + r * t)) (Ici 0)) ∧
      ∀ᵐ t ∂(volume.restrict (Ici 0)),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ici
      hdim hg
  refine ⟨C, hC_pos, fun {p} hp ↦ ⟨
    fun hr hp2 ↦ coro17_neg_ge_two hdim hp2 hg hr (inf_scalarCurvature_le (g 0)),
    fun hr hp2 ↦ coro17_neg_lt_two_of_bound hdim hp hp2 hg hr (inf_scalarCurvature_le (g 0))
      fun t ht x ↦ ((hC t ht x).1 hr).2,
    fun hr hp2 ↦ coro17_zero_ge_two_of_bound hdim hp2 hC_pos hg hr
      fun t ht x ↦ ((hC t ht x).2.1 hr).1,
    fun hr hp2 ↦ coro17_zero_lt_two_of_bound hdim hp hp2 hC_pos hg hr
      fun t ht x ↦ (hC t ht x).2.1 hr,
    fun hr hp2 ↦ coro17_pos_ge_two_of_bound hdim hp2 hg hr
      fun t ht x ↦ ((hC t ht x).2.2 hr).1,
    fun hr hp2 ↦ coro17_pos_lt_two_of_bound hdim hp hp2 hg hr
      fun t ht x ↦ (hC t ht x).2.2 hr,
    ae_differentiableAt_firstPLaplaceEigenvalue_normalizedRicci_surface_Ici hdim hp hg⟩⟩

/-- Oriented formulation of **Theorem 1.4 (`\label{coro17}`)** branched on the sign
of `deRhamEulerChar I M`, with `C > 0` independent of `p`. -/
theorem coro17_oriented (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2))
    {g : ℝ → RMet} (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0)) :
    let r := metricAverageScalarCurvature I M (g 0)
    let ρ₀ := sInf (Set.range (mScal (g 0)))
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, 1 < p →
      (TauCeti.deRhamEulerChar I M < 0 → 2 ≤ p →
        MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          surfaceNegWeight r ρ₀ t ^ (p / 2)) (Ici 0)) ∧
      (TauCeti.deRhamEulerChar I M < 0 → p < 2 →
        MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          (surfaceNegWeight r ρ₀ t * Real.exp ((1 - p / 2) * (C / r) * Real.exp (r * t))))
          (Ici 0)) ∧
      (TauCeti.deRhamEulerChar I M = 0 → 2 ≤ p →
        MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p * (1 + C * t) ^ (p / 2)) (Ici 0)) ∧
      (TauCeti.deRhamEulerChar I M = 0 → p < 2 →
        MonotoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          ((1 + C * t) * Real.exp ((1 - p / 2) * C * t))) (Ici 0)) ∧
      (0 < TauCeti.deRhamEulerChar I M → 2 ≤ p →
        MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) +
          (p / 2) * ((C / r) * Real.exp (r * t) + r * t)) (Ici 0)) ∧
      (0 < TauCeti.deRhamEulerChar I M → p < 2 →
        MonotoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) +
          ((2 - p / 2) * (C / r) * Real.exp (r * t) + r * t)) (Ici 0)) ∧
      ∀ᵐ t ∂(volume.restrict (Ici 0)),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  obtain ⟨C, hC_pos, h⟩ := coro17 hdim hg
  refine ⟨C, hC_pos, fun {p} hp ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, hae⟩ := h hp
  exact ⟨
    fun hχ ↦ h1 ((metricAverageScalarCurvature_surface_lt_zero_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h2 ((metricAverageScalarCurvature_surface_lt_zero_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h3 ((metricAverageScalarCurvature_surface_eq_zero_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h4 ((metricAverageScalarCurvature_surface_eq_zero_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h5 ((metricAverageScalarCurvature_surface_pos_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h6 ((metricAverageScalarCurvature_surface_pos_iff hdim o (g 0)).mpr hχ), hae⟩

end Theorem15Coro17

/-! ### 5. Theorem 1.6: Decreasing Quantities -/

section Theorem16Thm19

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

private lemma thm19_log_add_ge_two_antitoneOn_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet}
    {p T : ℝ} (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    {ψ ψ' B : ℝ → ℝ} (hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ_eq : ∀ t₀ ∈ Ioo 0 T,
      -ψ' t₀ = (p / 2) * (B t₀ - metricAverageScalarCurvature I M (g 0)))
    (hup : ∀ t₀ ∈ Ico 0 T, ∀ x : M, mScal (g t₀) x ≤ B t₀) :
    AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) + ψ t) (Ico 0 T) :=
  normalizedRicci_surface_log_add_antitoneOn_Ico hdim (by linarith) hg hψ_deriv
    fun t₀ ht₀ _ heig ↦ by
      have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
      have hRc : Continuous (mScal (g t₀)) :=
        (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
      have hr_eq := metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m
      rw [hψ_eq t₀ ht₀]
      exact deriv_surface_le_of_ge_two (by linarith) hp2 heig hr_eq (hup t₀ ht₀m) hRc

private lemma thm19_ne_zero_ge_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet}
    {p T C : ℝ} (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) ≠ 0)
    (hup : ∀ t ∈ Ico 0 T, ∀ x : M,
      mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
        C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
      (p / 2) * (C / r) * Real.exp (r * t)) (Ico 0 T) := by
  intro r
  let ψ : ℝ → ℝ := fun t ↦ -(p / 2) * (C / r) * Real.exp (r * t)
  let ψ' : ℝ → ℝ := fun t ↦ -(p / 2) * C * Real.exp (r * t)
  have hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    refine ((hasDerivAt_exp_const_mul (c := r) (t := t)).const_mul
      (-(p / 2) * (C / r))).congr_deriv ?_
    have hr_ne : r ≠ 0 := hr
    dsimp only [ψ']; field_simp [hr_ne]
  have hanti := thm19_log_add_ge_two_antitoneOn_Ico hdim hp2 hg hψ_deriv
    (B := fun t ↦ r + C * Real.exp (r * t)) (fun t₀ _ ↦ by dsimp only [ψ']; ring) hup
  simpa only [ψ, sub_eq_add_neg, neg_mul] using hanti

/-- **Theorem 1.6 (`\label{thm19}`, cases `r < 0` and `r > 0`, `p ≥ 2`)**, explicit-bound
under standard Lean axioms version: `t ↦ log (λ_{1,p}(g(t))) - (p / 2) * (C / r) * exp(r * t)` is
antitone
decreasing on `[0, ∞)` whenever `r ≠ 0` and `R(t, x) ≤ r + C exp(r t)`. -/
theorem thm19_ne_zero_ge_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p C : ℝ}
    (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) ≠ 0)
    (hup : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
        C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
      (p / 2) * (C / r) * Real.exp (r * t)) (Ici 0) :=
  antitoneOn_Ici_of_forall_Ico fun _ _ ↦ thm19_ne_zero_ge_two_of_bound_Ico hdim hp2
    (hg.mono Ico_subset_Ici_self) hr fun t ht ↦ hup t ht.1

private lemma thm19_neg_lt_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet}
    {p T ρ₀ C : ℝ} (hp : 1 < p) (hp2 : p < 2) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) < 0) (hinit : ∀ x : M, ρ₀ ≤ mScal (g 0) x)
    (hup : ∀ t ∈ Ico 0 T, ∀ x : M,
      mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
        C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
      (surfaceNegWeight r ρ₀ t ^ (p / 2 - 1) * Real.exp (-(C / r) * Real.exp (r * t))))
      (Ico 0 T) := by
  intro r
  have hρ_le : ρ₀ ≤ r := lowerBound_le_averageScalarCurvature (g 0) hinit
  have hbar := normalizedRicci_surface_scalarCurvature_ge_barrier_on_Ico hdim hg hr hinit
  let a : ℝ := -(C / r)
  let w : ℝ → ℝ := fun t ↦
    surfaceNegWeight r ρ₀ t ^ (p / 2 - 1) * Real.exp (a * Real.exp (r * t))
  let w' : ℝ → ℝ := fun t ↦
    ((p / 2 - 1) * (r - surfaceNegCurvBarrier r ρ₀ t) - C * Real.exp (r * t)) * w t
  have hw_pos : ∀ t ∈ Ico 0 T, 0 < w t := fun t ht ↦
    mul_pos (Real.rpow_pos_of_pos (surfaceNegWeight_pos hr hρ_le ht.1) _) (Real.exp_pos _)
  have hw_deriv : ∀ t ∈ Ico 0 T, HasDerivAt w (w' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_surfaceNegWeight_rpow (r := r) (ρ₀ := ρ₀) (α := p / 2 - 1) hr hρ_le ht.1
    refine (h1.mul (hasDerivAt_exp_coeff_exp (a := a) (r := r) (t := t))).congr_deriv ?_
    have hr_ne : r ≠ 0 := hr.ne
    dsimp only [w', w, a]; field_simp [hr_ne]; ring
  refine normalizedRicci_surface_mul_antitoneOn_Ico hdim hp hg hw_pos hw_deriv
    fun t₀ ht₀ f₀ heig ↦ ?_
  have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hRc : Continuous (mScal (g t₀)) := (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hr_eq : metricAverageScalarCurvature I M (g t₀) = r :=
    metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m
  have hw_div : -(w' t₀ / w t₀) =
      r + C * Real.exp (r * t₀) + (p / 2 - 1) * surfaceNegCurvBarrier r ρ₀ t₀ - (p / 2) * r := by
    dsimp only [w']; rw [mul_div_cancel_right₀ _ (hw_pos t₀ ht₀m).ne']; ring
  rw [hw_div]
  exact deriv_surface_le_of_lt_two hp hp2 heig hr_eq (hbar t₀ ht₀m) (hup t₀ ht₀m) hRc

/-- **Theorem 1.6 (`\label{thm19}`, case `r < 0`, `1 < p < 2`)**, explicit-bound under standard Lean
  axioms
version. -/
theorem thm19_neg_lt_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p ρ₀ C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) < 0)
    (hinit : ∀ x : M, ρ₀ ≤ mScal (g 0) x)
    (hup : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
        C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
      (surfaceNegWeight r ρ₀ t ^ (p / 2 - 1) * Real.exp (-(C / r) * Real.exp (r * t))))
      (Ici 0) :=
  antitoneOn_Ici_of_forall_Ico fun _ _ ↦ thm19_neg_lt_two_of_bound_Ico hdim hp hp2
    (hg.mono Ico_subset_Ici_self) hr hinit fun t ht ↦ hup t ht.1

private lemma thm19_zero_ge_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T C : ℝ}
    (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) = 0)
    (hup : ∀ t ∈ Ico 0 T, ∀ x : M, mScal (g t) x ≤ C) :
    AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) - (p / 2) * C * t)
      (Ico 0 T) := by
  let ψ : ℝ → ℝ := fun t ↦ -(p / 2) * C * t
  have hanti := thm19_log_add_ge_two_antitoneOn_Ico hdim hp2 hg
    (fun t _ ↦ hasDerivAt_const_mul_id (-(p / 2) * C) t) (B := fun _ ↦ C)
    (fun _ _ ↦ by rw [hr]; ring) hup
  simpa only [ψ, sub_eq_add_neg, neg_mul] using hanti

/-- **Theorem 1.6 (`\label{thm19}`, case `r = 0`, `p ≥ 2`)**, explicit-bound under standard Lean
  axioms
version. -/
theorem thm19_zero_ge_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p C : ℝ}
    (hp2 : 2 ≤ p) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) = 0)
    (hup : ∀ t ∈ Ici (0 : ℝ), ∀ x : M, mScal (g t) x ≤ C) :
    AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) - (p / 2) * C * t) (Ici 0) :=
  antitoneOn_Ici_of_forall_Ico fun _ _ ↦ thm19_zero_ge_two_of_bound_Ico hdim hp2
    (hg.mono Ico_subset_Ici_self) hr fun t ht ↦ hup t ht.1

private lemma thm19_zero_lt_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hC : 0 < C) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : metricAverageScalarCurvature I M (g 0) = 0)
    (hbd : ∀ t ∈ Ico 0 T, ∀ x : M, -C / (1 + C * t) ≤ mScal (g t) x ∧ mScal (g t) x ≤ C) :
    AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
      ((1 + C * t) ^ (p / 2 - 1) * Real.exp (-C * t))) (Ico 0 T) := by
  have hb_pos : ∀ t ∈ Ico 0 T, 0 < 1 + C * t := fun t ht ↦ by have : 0 ≤ t := ht.1; positivity
  let w : ℝ → ℝ := fun t ↦ (1 + C * t) ^ (p / 2 - 1) * Real.exp (-C * t)
  let w' : ℝ → ℝ := fun t ↦ ((p / 2 - 1) * C / (1 + C * t) - C) * w t
  have hw_pos : ∀ t ∈ Ico 0 T, 0 < w t := fun t ht ↦
    mul_pos (Real.rpow_pos_of_pos (hb_pos t ht) _) (Real.exp_pos _)
  have hw_deriv : ∀ t ∈ Ico 0 T, HasDerivAt w (w' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_one_add_mul_rpow (C := C) (α := p / 2 - 1) (hb_pos t ht)
    refine (h1.mul (hasDerivAt_exp_const_mul (c := -C) (t := t))).congr_deriv ?_
    dsimp only [w', w]; have hb0 := hb_pos t ht
    rw [Real.rpow_sub hb0, Real.rpow_one]; field_simp [hb0.ne']; ring
  refine normalizedRicci_surface_mul_antitoneOn_Ico hdim hp hg hw_pos hw_deriv
    fun t₀ ht₀ f₀ heig ↦ ?_
  have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hRc : Continuous (mScal (g t₀)) := (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
  have hr_eq : metricAverageScalarCurvature I M (g t₀) = 0 :=
    (metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m).trans hr
  have hw_div : -(w' t₀ / w t₀) = C + (p / 2 - 1) * (-C / (1 + C * t₀)) - (p / 2) * 0 := by
    dsimp only [w']; rw [mul_div_cancel_right₀ _ (hw_pos t₀ ht₀m).ne']; ring
  rw [hw_div]
  exact deriv_surface_le_of_lt_two hp hp2 heig hr_eq
    (fun x ↦ (hbd t₀ ht₀m x).1) (fun x ↦ (hbd t₀ ht₀m x).2) hRc

/-- **Theorem 1.6 (`\label{thm19}`, case `r = 0`, `1 < p < 2`)**, explicit-bound under standard Lean
  axioms
version. -/
theorem thm19_zero_lt_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hC : 0 < C) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : metricAverageScalarCurvature I M (g 0) = 0)
    (hbd : ∀ t ∈ Ici (0 : ℝ), ∀ x : M, -C / (1 + C * t) ≤ mScal (g t) x ∧ mScal (g t) x ≤ C) :
    AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
      ((1 + C * t) ^ (p / 2 - 1) * Real.exp (-C * t))) (Ici 0) :=
  antitoneOn_Ici_of_forall_Ico fun _ _ ↦ thm19_zero_lt_two_of_bound_Ico hdim hp hp2 hC
    (hg.mono Ico_subset_Ici_self) hr fun t ht ↦ hbd t ht.1

private lemma thm19_pos_lt_two_of_bound_Ico (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p T C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T))
    (hr : 0 < metricAverageScalarCurvature I M (g 0))
    (hbd : ∀ t ∈ Ico 0 T, ∀ x : M,
      -C * Real.exp (metricAverageScalarCurvature I M (g 0) * t) ≤ mScal (g t) x ∧
        mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
          C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
      (2 - p / 2) * (C / r) * Real.exp (r * t) - (1 - p / 2) * r * t) (Ico 0 T) := by
  intro r
  let ψ : ℝ → ℝ := fun t ↦ -(2 - p / 2) * (C / r) * Real.exp (r * t) - (1 - p / 2) * r * t
  let ψ' : ℝ → ℝ := fun t ↦ -(2 - p / 2) * C * Real.exp (r * t) - (1 - p / 2) * r
  have hψ_deriv : ∀ t ∈ Ico 0 T, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_exp_const_mul (c := r) (t := t)).const_mul
        (-(2 - p / 2) * (C / r))).sub (hasDerivAt_const_mul_id ((1 - p / 2) * r) t)
    refine h1.congr_deriv ?_
    have hr_ne : r ≠ 0 := hr.ne'
    dsimp only [ψ']; field_simp [hr_ne]
  have hanti := normalizedRicci_surface_log_add_antitoneOn_Ico hdim hp hg hψ_deriv
    fun t₀ ht₀ f₀ heig ↦ by
      have ht₀m : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
      have hRc : Continuous (mScal (g t₀)) :=
        (contMDiff_metricScalarCurvature_slice (g t₀)).continuous
      have hr_eq : metricAverageScalarCurvature I M (g t₀) = r :=
        metricAverageScalarCurvature_surface_eq_const_on_Ico hdim hg ht₀m
      have hneg : -ψ' t₀ =
          r + C * Real.exp (r * t₀) + (p / 2 - 1) * (-C * Real.exp (r * t₀)) - (p / 2) * r := by
        dsimp only [ψ']; ring
      rw [hneg]
      exact deriv_surface_le_of_lt_two hp hp2 heig hr_eq
        (fun x ↦ (hbd t₀ ht₀m x).1) (fun x ↦ (hbd t₀ ht₀m x).2) hRc
  have heq : (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
      (2 - p / 2) * (C / r) * Real.exp (r * t) - (1 - p / 2) * r * t) =
      fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) + ψ t := by
    ext t; dsimp only [ψ]; ring
  rwa [heq]

/-- **Theorem 1.6 (`\label{thm19}`, case `r > 0`, `1 < p < 2`)**, explicit-bound under standard Lean
  axioms
version. -/
theorem thm19_pos_lt_two_of_bound (hdim : finrank ℝ E = 2) {g : ℝ → RMet} {p C : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    (hr : 0 < metricAverageScalarCurvature I M (g 0))
    (hbd : ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
      -C * Real.exp (metricAverageScalarCurvature I M (g 0) * t) ≤ mScal (g t) x ∧
        mScal (g t) x ≤ metricAverageScalarCurvature I M (g 0) +
          C * Real.exp (metricAverageScalarCurvature I M (g 0) * t)) :
    let r := metricAverageScalarCurvature I M (g 0)
    AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
      (2 - p / 2) * (C / r) * Real.exp (r * t) - (1 - p / 2) * r * t) (Ici 0) :=
  antitoneOn_Ici_of_forall_Ico fun _ _ ↦ thm19_pos_lt_two_of_bound_Ico hdim hp hp2
    (hg.mono Ico_subset_Ici_self) hr fun t ht ↦ hbd t ht.1

/-- **Theorem 1.5 (`\label{thm19}`, `main.tex:359–392, 1521–1613`)**:
all six monotonic decreasing quantities and almost-everywhere differentiability of `λ_{1,p}(g(t))`
along a global normalized Ricci flow on `[0, ∞)` on a closed `2`-surface, with a constant `C > 0`
depending only on the initial metric `g(0)` (independent of `p`), stated with `r = r(g(0))`
and `ρ₀ = sInf (Set.range (metricScalarCurvature (g 0)))`. -/
theorem thm19 (hdim : finrank ℝ E = 2) {g : ℝ → RMet}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0)) :
    let r := metricAverageScalarCurvature I M (g 0)
    let ρ₀ := sInf (Set.range (mScal (g 0)))
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, 1 < p →
      (r < 0 → 2 ≤ p →
        AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
          (p / 2) * (C / r) * Real.exp (r * t)) (Ici 0)) ∧
      (r < 0 → p < 2 →
        AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          (surfaceNegWeight r ρ₀ t ^ (p / 2 - 1) * Real.exp (-(C / r) * Real.exp (r * t))))
          (Ici 0)) ∧
      (r = 0 → 2 ≤ p →
        AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
          (p / 2) * C * t) (Ici 0)) ∧
      (r = 0 → p < 2 →
        AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          ((1 + C * t) ^ (p / 2 - 1) * Real.exp (-C * t))) (Ici 0)) ∧
      (0 < r → 2 ≤ p →
        AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
          (p / 2) * (C / r) * Real.exp (r * t)) (Ici 0)) ∧
      (0 < r → p < 2 →
        AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
          (2 - p / 2) * (C / r) * Real.exp (r * t) - (1 - p / 2) * r * t) (Ici 0)) ∧
      ∀ᵐ t ∂(volume.restrict (Ici 0)),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ici
      hdim hg
  refine ⟨C, hC_pos, fun {p} hp ↦ ⟨
    fun hr hp2 ↦ thm19_ne_zero_ge_two_of_bound hdim hp2 hg hr.ne
      fun t ht x ↦ ((hC t ht x).1 hr).2,
    fun hr hp2 ↦ thm19_neg_lt_two_of_bound hdim hp hp2 hg hr (inf_scalarCurvature_le (g 0))
      fun t ht x ↦ ((hC t ht x).1 hr).2,
    fun hr hp2 ↦ thm19_zero_ge_two_of_bound hdim hp2 hg hr
      fun t ht x ↦ ((hC t ht x).2.1 hr).2,
    fun hr hp2 ↦ thm19_zero_lt_two_of_bound hdim hp hp2 hC_pos hg hr
      fun t ht x ↦ (hC t ht x).2.1 hr,
    fun hr hp2 ↦ thm19_ne_zero_ge_two_of_bound hdim hp2 hg hr.ne'
      fun t ht x ↦ ((hC t ht x).2.2 hr).2,
    fun hr hp2 ↦ thm19_pos_lt_two_of_bound hdim hp hp2 hg hr
      fun t ht x ↦ (hC t ht x).2.2 hr,
    ae_differentiableAt_firstPLaplaceEigenvalue_normalizedRicci_surface_Ici hdim hp hg⟩⟩

/-- Oriented formulation of **Theorem 1.5 (`\label{thm19}`)** branched on the sign of
`deRhamEulerChar I M`, with `C > 0` independent of `p`. -/
theorem thm19_oriented (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2))
    {g : ℝ → RMet} (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0)) :
    let r := metricAverageScalarCurvature I M (g 0)
    let ρ₀ := sInf (Set.range (mScal (g 0)))
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, 1 < p →
      (TauCeti.deRhamEulerChar I M < 0 → 2 ≤ p →
        AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
          (p / 2) * (C / r) * Real.exp (r * t)) (Ici 0)) ∧
      (TauCeti.deRhamEulerChar I M < 0 → p < 2 →
        AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          (surfaceNegWeight r ρ₀ t ^ (p / 2 - 1) * Real.exp (-(C / r) * Real.exp (r * t))))
          (Ici 0)) ∧
      (TauCeti.deRhamEulerChar I M = 0 → 2 ≤ p →
        AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
          (p / 2) * C * t) (Ici 0)) ∧
      (TauCeti.deRhamEulerChar I M = 0 → p < 2 →
        AntitoneOn (fun t ↦ firstPLaplaceEigenvalue (g t) p *
          ((1 + C * t) ^ (p / 2 - 1) * Real.exp (-C * t))) (Ici 0)) ∧
      (0 < TauCeti.deRhamEulerChar I M → 2 ≤ p →
        AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
          (p / 2) * (C / r) * Real.exp (r * t)) (Ici 0)) ∧
      (0 < TauCeti.deRhamEulerChar I M → p < 2 →
        AntitoneOn (fun t ↦ Real.log (firstPLaplaceEigenvalue (g t) p) -
          (2 - p / 2) * (C / r) * Real.exp (r * t) - (1 - p / 2) * r * t) (Ici 0)) ∧
      ∀ᵐ t ∂(volume.restrict (Ici 0)),
        DifferentiableAt ℝ (fun τ ↦ firstPLaplaceEigenvalue (g τ) p) t := by
  obtain ⟨C, hC_pos, h⟩ := thm19 hdim hg
  refine ⟨C, hC_pos, fun {p} hp ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, hae⟩ := h hp
  exact ⟨
    fun hχ ↦ h1 ((metricAverageScalarCurvature_surface_lt_zero_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h2 ((metricAverageScalarCurvature_surface_lt_zero_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h3 ((metricAverageScalarCurvature_surface_eq_zero_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h4 ((metricAverageScalarCurvature_surface_eq_zero_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h5 ((metricAverageScalarCurvature_surface_pos_iff hdim o (g 0)).mpr hχ),
    fun hχ ↦ h6 ((metricAverageScalarCurvature_surface_pos_iff hdim o (g 0)).mpr hχ), hae⟩

end Theorem16Thm19

end SurfaceNormalizedRicci

end Papers.arxiv_0912_4775
end
