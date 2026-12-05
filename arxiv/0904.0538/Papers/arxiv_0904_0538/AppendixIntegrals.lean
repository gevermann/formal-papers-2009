module

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_0904_0538.AppendixKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix Continuous Integrals and Five-Regime Volume Upper Bound

Formalization of the continuous Appendix integrals (`\label{app}`, eqs. `(A.1)`, `(A.2)`, and
`(A.4)`) of Allan Gut and Ulrich Stadtmüller, *Cesàro summation for random fields*
(`arXiv:0904.0538v1`), together with the global upper bound on the continuous hyperbolic region
volume `continuousQuadVolume` in terms of `completeTailWeight` for all `0 < α ≤ β ≤ 1`:

* **Continuous appendix integrals (`(A.1)` `\label{dreia}`, `(A.2)` `\label{dreia1}`)**:
  `continuousQuadRegion`, `continuousQuadVolume`, `continuousQuadVolume_eq_of_lt_one`,
  `continuousQuadVolume_eq_of_beta_eq_one`, and `continuousQuadVolume_eq_unitFactor_integral`.
* **Change of variables and exact inner `y`-integrals (`(A.4)` `\label{dreic}`)**:
  `integral_Icc_div_eq_integral_Icc_Icc`, `integral_dreic_lt_half_lt`, `integral_dreic_lt_half_eq`,
  `log_mul_log_div_eq_half_sq_sub`, `integral_dreic_half_half`, `integral_dreic_lt_half_eq_half`,
  `integral_dreic_lt_half_gt_half`, `integral_dreic_half_gt`, and `integral_dreic_gt_half`.
* **Continuous volume upper bound (`0 < α ≤ β ≤ 1`)**:
  `continuousQuadVolume_le_completeTailWeight` (matching lower bounds and discrete lattice-count
  equivalences are proved in `AppendixLattice.lean`).

## Main declarations

* `Papers.«arxiv-0904.0538».continuousQuadRegion`,
  `Papers.«arxiv-0904.0538».continuousQuadVolume`,
  `Papers.«arxiv-0904.0538».continuousQuadVolume_eq_of_lt_one`,
  `Papers.«arxiv-0904.0538».continuousQuadVolume_eq_of_beta_eq_one`,
  `Papers.«arxiv-0904.0538».continuousQuadVolume_eq_unitFactor_integral`.
* `Papers.«arxiv-0904.0538».integral_Icc_div_eq_integral_Icc_Icc`,
  `Papers.«arxiv-0904.0538».integral_dreic_lt_half_lt`,
  `Papers.«arxiv-0904.0538».integral_dreic_lt_half_eq`,
  `Papers.«arxiv-0904.0538».log_mul_log_div_eq_half_sq_sub`,
  `Papers.«arxiv-0904.0538».integral_dreic_half_half`,
  `Papers.«arxiv-0904.0538».integral_dreic_lt_half_eq_half`,
  `Papers.«arxiv-0904.0538».integral_dreic_lt_half_gt_half`,
  `Papers.«arxiv-0904.0538».integral_dreic_half_gt`,
  `Papers.«arxiv-0904.0538».integral_dreic_gt_half`.
* `Papers.«arxiv-0904.0538».continuousQuadVolume_le_completeTailWeight`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Appendix `\label{app}`):
* Equation `(A.1)` (`\label{dreia}`): `continuousQuadVolume_eq_of_lt_one`.
* Equation `(A.2)` (`\label{dreia1}`): `continuousQuadVolume_eq_of_beta_eq_one`.
* Equation `(A.4)` (`\label{dreic}`): `integral_Icc_div_eq_integral_Icc_Icc` and all seven inner
  `y`-integral identities `integral_dreic_*`.

## Formalization notes

* **Typographical errors in `\label{dreic}` (`(A.4)`, `arXiv:0904.0538v1`, Appendix)**:
  1. The outer weight on the left-hand side of `(A.4)` prints `x^{\beta/(1-\beta)}` instead of
     `w^{\beta/(1-\beta)}`.
  2. For `\alpha < \beta = 1/2` and `\alpha < 1/2 < \beta \le 1`, `(A.4)` prints
     `x y^{1/\alpha - 2}` instead of `x y^{1/\alpha - 3}` (omitting the Jacobian factor `1 / y`
     from `dz dw = y^{-1} dy dx` under `x = z w, y = z`), while its simplified right-hand side
     has the correct exponent `x^{1/\alpha - 1}`.
  3. For `1/2 < \alpha \le \beta \le 1`, `(A.4)` prints `\frac{1}{2} \int_1^\infty x \log x` for
     `\int_1^\infty \int_1^x x y^{-1} dy dx`, whereas `\int_1^x x y^{-1} dy = x \log x`.
  4. For `\alpha = \beta = 1/2`, the inner differential prints `dx dy` instead of `dy dx`.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Continuous integration regions and iterated-integral identities `(A.1)`–`(A.2)` -/

/-- Continuous four-dimensional integration region
`{(u, v, x, y) : 1 ≤ u ≤ x, 1 ≤ v ≤ y, u^{1 - α} v^{1 - β} x^α y^β < T}`. -/
def continuousQuadRegion (α β T : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 1 ≤ q.1 ∧ q.1 ≤ q.2.2.1 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.2 ∧
    q.1 ^ (1 - α) * q.2.1 ^ (1 - β) * q.2.2.1 ^ α * q.2.2.2 ^ β < T}

/-- Definitional unfolding of `continuousQuadRegion`. -/
theorem continuousQuadRegion_def (α β T : ℝ) :
    continuousQuadRegion α β T =
      {q | 1 ≤ q.1 ∧ q.1 ≤ q.2.2.1 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.2 ∧
        q.1 ^ (1 - α) * q.2.1 ^ (1 - β) * q.2.2.1 ^ α * q.2.2.2 ^ β < T} := by
  rfl

/-- Four-dimensional Lebesgue volume of `continuousQuadRegion α β T`. -/
noncomputable def continuousQuadVolume (α β T : ℝ) : ℝ :=
  volume.real (continuousQuadRegion α β T)

/-- Definitional unfolding of `continuousQuadVolume`. -/
theorem continuousQuadVolume_def (α β T : ℝ) :
    continuousQuadVolume α β T = volume.real (continuousQuadRegion α β T) := by
  rfl

private lemma measurableSet_continuousQuadRegion (α β T : ℝ) :
    MeasurableSet (continuousQuadRegion α β T) := by
  rw [continuousQuadRegion_def]
  simp only [Set.ofPred_and]
  have hm : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦
      q.1 ^ (1 - α) * q.2.1 ^ (1 - β) * q.2.2.1 ^ α * q.2.2.2 ^ β :=
    (((measurable_fst.pow_const (1 - α)).mul
      ((measurable_fst.comp measurable_snd).pow_const (1 - β))).mul
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).pow_const α)).mul
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).pow_const β)
  exact (measurableSet_le (f := fun _ : ℝ × ℝ × ℝ × ℝ ↦ (1 : ℝ))
      measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
      ((measurableSet_le (f := fun _ : ℝ × ℝ × ℝ × ℝ ↦ (1 : ℝ))
          measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le (measurable_fst.comp measurable_snd)
          (measurable_snd.comp (measurable_snd.comp measurable_snd))).inter
          (measurableSet_lt hm (measurable_const : Measurable fun _ : ℝ × ℝ × ℝ × ℝ ↦ T)))))

private lemma continuousQuadRegion_subset_box {α β T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    continuousQuadRegion α β T ⊆
      Set.Icc 1 ((max T 0) ^ (1 / α)) ×ˢ (Set.Icc 1 ((max T 0) ^ (1 / β)) ×ˢ
        (Set.Icc 1 ((max T 0) ^ (1 / α)) ×ˢ Set.Icc 1 ((max T 0) ^ (1 / β)))) := by
  intro q ⟨hu1, hux, hv1, hvy, hlt⟩
  obtain ⟨_, hx_le, hy_le⟩ := rpow_quad_bounds hα0 hα1 hβ0 hβ1 hu1 hux hv1 hvy
  have hxM := rpow_le_rpow_inv_of_lt hα0 (by linarith)
    (lt_of_le_of_lt hx_le (lt_of_lt_of_le hlt (le_max_left T 0)))
  have hyN := rpow_le_rpow_inv_of_lt hβ0 (by linarith)
    (lt_of_le_of_lt hy_le (lt_of_lt_of_le hlt (le_max_left T 0)))
  exact ⟨⟨hu1, hux.trans hxM⟩, ⟨hv1, hvy.trans hyN⟩, ⟨hu1.trans hux, hxM⟩, ⟨hv1.trans hvy, hyN⟩⟩

private lemma volume_continuousQuadRegion_ne_top {α β T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    volume (continuousQuadRegion α β T) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (continuousQuadRegion_subset_box hα0 hα1 hβ0 hβ1))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

/-- `continuousQuadVolume α β T` is nonnegative. -/
theorem continuousQuadVolume_nonneg (α β T : ℝ) : 0 ≤ continuousQuadVolume α β T :=
  ENNReal.toReal_nonneg

/-- For `T ≤ 1`, `continuousQuadVolume α β T = 0`. -/
theorem continuousQuadVolume_eq_zero_of_le_one {α β T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : T ≤ 1) :
    continuousQuadVolume α β T = 0 := by
  rw [continuousQuadVolume_def]
  have hempty : continuousQuadRegion α β T = ∅ := by
    ext q
    simp only [continuousQuadRegion_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, not_lt]
    intro hu1 hux hv1 hvy
    linarith [(rpow_quad_bounds hα0 hα1 hβ0 hβ1 hu1 hux hv1 hvy).1]
  rw [hempty, measureReal_empty]

/-- Monotonicity of `continuousQuadVolume` in `T`. -/
theorem continuousQuadVolume_mono {α β T₁ T₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : T₁ ≤ T₂) :
    continuousQuadVolume α β T₁ ≤ continuousQuadVolume α β T₂ := by
  rw [continuousQuadVolume_def, continuousQuadVolume_def]
  exact ENNReal.toReal_mono (volume_continuousQuadRegion_ne_top hα0 hα1 hβ0 hβ1)
    (measure_mono fun q hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.trans_le hT⟩)

private def quadPairRegion (γ S : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ (1 - γ) * p.2 ^ γ < S}

private lemma measurableSet_quadPairRegion (γ S : ℝ) : MeasurableSet (quadPairRegion γ S) := by
  dsimp only [quadPairRegion]
  simp only [Set.ofPred_and]
  have hm : Measurable fun p : ℝ × ℝ ↦ p.1 ^ (1 - γ) * p.2 ^ γ :=
    (measurable_fst.pow_const (1 - γ)).mul (measurable_snd.pow_const γ)
  exact (measurableSet_le (f := fun _ : ℝ × ℝ ↦ (1 : ℝ)) measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt hm (measurable_const : Measurable fun _ : ℝ × ℝ ↦ S)))

private lemma quadPairRegion_subset_box {γ S : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    quadPairRegion γ S ⊆ Set.Icc 1 ((max S 0) ^ (1 / γ)) ×ˢ Set.Icc 1 ((max S 0) ^ (1 / γ)) := by
  intro p hp
  rcases hp with ⟨hu1, hux, hlt⟩
  have hx1 : 1 ≤ p.2 := hu1.trans hux
  have hx_lt : p.2 ^ γ < max S 0 := by
    have h1 : p.2 ^ γ ≤ p.1 ^ (1 - γ) * p.2 ^ γ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hu1 (sub_nonneg.mpr hγ1))
    linarith [lt_of_lt_of_le hlt (le_max_left S 0)]
  have hx_le : p.2 ≤ (max S 0) ^ (1 / γ) := by
    have hr := Real.rpow_le_rpow (by positivity) hx_lt.le (one_div_nonneg.mpr hγ0.le)
    rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hγ0.ne', Real.rpow_one] at hr
  exact ⟨⟨hu1, hux.trans hx_le⟩, ⟨hx1, hx_le⟩⟩

private lemma volume_quadPairRegion_ne_top {γ S : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    volume (quadPairRegion γ S) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (quadPairRegion_subset_box hγ0 hγ1))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma integrableOn_indicator_Ioo_prod {a₁ b₁ a₂ b₂ C : ℝ} (hC : 0 ≤ C)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∀ p ∈ (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) ∩ s, |f p| ≤ C) :
    IntegrableOn (s.indicator f) (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) (volume.prod volume) := by
  refine IntegrableOn.of_bound ?_ (hf.indicator hs).aestronglyMeasurable C ?_
  · rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [Real.norm_eq_abs]
    by_cases hps : p ∈ s
    · rw [Set.indicator_of_mem hps]; exact hbdd p ⟨hp, hps⟩
    · rw [Set.indicator_of_notMem hps, abs_zero]; exact hC

private lemma setIntegral_Ioo_prod_swap {a₁ b₁ a₂ b₂ C : ℝ} (hC : 0 ≤ C)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∀ p ∈ (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) ∩ s, |f p| ≤ C) :
    (∫ x in Set.Ioo a₁ b₁, ∫ y in Set.Ioo a₂ b₂, s.indicator f (x, y)) =
      ∫ y in Set.Ioo a₂ b₂, ∫ x in Set.Ioo a₁ b₁, s.indicator f (x, y) := by
  let s' : Set (ℝ × ℝ) := Prod.swap ⁻¹' s
  have hs' : MeasurableSet s' := hs.preimage measurable_swap
  have hint1 : IntegrableOn (s.indicator f) (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂)
      (volume.prod volume) :=
    integrableOn_indicator_Ioo_prod hC hs hf hbdd
  have hint2 : IntegrableOn (s'.indicator fun q : ℝ × ℝ ↦ f q.swap)
      (Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₁ b₁) (volume.prod volume) := by
    refine integrableOn_indicator_Ioo_prod hC hs' (hf.comp measurable_swap) ?_
    rintro ⟨y, x⟩ ⟨⟨hy, hx⟩, hq⟩
    exact hbdd (x, y) ⟨⟨hx, hy⟩, hq⟩
  rw [← setIntegral_prod _ hint1]
  have hswap : (∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, s.indicator f p ∂(volume.prod volume)) =
      ∫ q in Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₁ b₁, s'.indicator (fun q : ℝ × ℝ ↦ f q.swap) q
        ∂(volume.prod volume) := by
    rw [← setIntegral_prod_swap]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q _ ↦ ?_
    by_cases hq : q ∈ s'
    · have hqs : q.swap ∈ s := hq
      simp [Set.indicator_of_mem hq, Set.indicator_of_mem hqs]
    · have hqs : q.swap ∉ s := hq
      simp [Set.indicator_of_notMem hq, Set.indicator_of_notMem hqs]
  rw [hswap, setIntegral_prod _ hint2]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦
    setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  by_cases hxy : (x, y) ∈ s
  · have hyx : (y, x) ∈ s' := hxy
    simp [Set.indicator_of_mem hxy, Set.indicator_of_mem hyx]
  · have hyx : (y, x) ∉ s' := hxy
    simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hyx]

private lemma Icc_prod_Icc_ae_eq_Ioo (M : ℝ) :
    (Set.Icc 1 M ×ˢ Set.Icc 1 M : Set (ℝ × ℝ)) =ᵐ[volume] Set.Ioo 1 M ×ˢ Set.Ioo 1 M := by
  rw [ae_eq_set]
  let B : Set (ℝ × ℝ) := ({(1 : ℝ)} ×ˢ Set.Icc 1 M) ∪ ({M} ×ˢ Set.Icc 1 M) ∪
    (Set.Icc 1 M ×ˢ {(1 : ℝ)}) ∪ (Set.Icc 1 M ×ˢ {M})
  refine ⟨measure_mono_null (t := B) ?_ ?_, by
    rw [Set.sdiff_eq_empty.mpr (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self),
      measure_empty]⟩
  · rintro ⟨x, y⟩ ⟨⟨⟨hx1, hxM⟩, ⟨hy1, hyM⟩⟩, hnot⟩
    simp only [Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hnot
    simp only [B, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc]
    rcases hnot with (hx1' | hxM') | (hy1' | hyM')
    · exact Or.inl (Or.inl (Or.inl ⟨le_antisymm hx1' hx1, ⟨hy1, hyM⟩⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨le_antisymm hxM hxM', ⟨hy1, hyM⟩⟩))
    · exact Or.inl (Or.inr ⟨⟨hx1, hxM⟩, le_antisymm hy1' hy1⟩)
    · exact Or.inr ⟨⟨hx1, hxM⟩, le_antisymm hyM hyM'⟩
  · rw [Measure.volume_eq_prod]
    have h1 : (volume.prod volume) ({(1 : ℝ)} ×ˢ Set.Icc 1 M) = 0 := by
      rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
    have h2 : (volume.prod volume) ({M} ×ˢ Set.Icc 1 M) = 0 := by
      rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
    have h3 : (volume.prod volume) (Set.Icc 1 M ×ˢ {(1 : ℝ)}) = 0 := by
      rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    have h4 : (volume.prod volume) (Set.Icc 1 M ×ˢ {M}) = 0 := by
      rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact measure_union_null (measure_union_null (measure_union_null h1 h2) h3) h4

private lemma setIntegral_quadPairRegion_eq_Ioo {γ S : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hS : 1 ≤ S) {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hg_bdd : ∀ z ∈ Set.Ioo 1 S, |g z| ≤ C) :
    ∫ p in quadPairRegion γ S, g (p.1 ^ (1 - γ) * p.2 ^ γ) =
      ∫ x in Set.Ioo 1 (S ^ (1 / γ)),
        ∫ u in Set.Ioo 1 (min x ((S / x ^ γ) ^ (1 / (1 - γ)))),
          g (u ^ (1 - γ) * x ^ γ) := by
  let M : ℝ := S ^ (1 / γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsub : quadPairRegion γ S ⊆ Set.Icc 1 M ×ˢ Set.Icc 1 M := by
    have hb := quadPairRegion_subset_box (S := S) hγ0 hγ1.le
    rwa [max_eq_left (zero_le_one.trans hS)] at hb
  have hae : quadPairRegion γ S =ᵐ[volume]
      (Set.Ioo 1 M ×ˢ Set.Ioo 1 M) ∩ quadPairRegion γ S := by
    filter_upwards [Icc_prod_Icc_ae_eq_Ioo M] with p hp
    simp only [Set.mem_inter_iff]
    exact ⟨fun hqp ↦ ⟨hp.mp (hsub hqp), hqp⟩, fun h ↦ h.2⟩
  rw [setIntegral_congr_set hae, Measure.volume_eq_prod]
  let E : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ p.1 ^ (1 - γ) * p.2 ^ γ < S}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt ((measurable_fst.pow_const (1 - γ)).mul (measurable_snd.pow_const γ))
        measurable_const)
  have hset : (Set.Ioo 1 M ×ˢ Set.Ioo 1 M) ∩ quadPairRegion γ S =
      (Set.Ioo 1 M ×ˢ Set.Ioo 1 M) ∩ E := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, quadPairRegion, E,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, _, hux, hlt⟩ ↦ ⟨h, hux, hlt⟩, fun ⟨h, hux, hlt⟩ ↦ ⟨h, h.1.1.le, hux, hlt⟩⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ g (p.1 ^ (1 - γ) * p.2 ^ γ)
  have hf : Measurable f :=
    hg_meas.comp ((measurable_fst.pow_const (1 - γ)).mul (measurable_snd.pow_const γ))
  have hbdd : ∀ p ∈ (Set.Ioo 1 M ×ˢ Set.Ioo 1 M) ∩ E, |f p| ≤ C := by
    rintro p ⟨⟨⟨hu1, _⟩, ⟨hx1, _⟩⟩, _, hlt⟩
    refine hg_bdd _ ⟨?_, hlt⟩
    have h1 : 1 < p.2 ^ γ := Real.one_lt_rpow hx1 hγ0
    have h2 : 1 ≤ p.1 ^ (1 - γ) := Real.one_le_rpow hu1.le h1γ.le
    nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < p.2) γ]
  rw [hset, ← setIntegral_indicator hE_meas,
    setIntegral_prod _ (integrableOn_indicator_Ioo_prod hC hE_meas hf hbdd),
    setIntegral_Ioo_prod_swap hC hE_meas hf hbdd]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hs : MeasurableSet {u | (u, x) ∈ E} :=
    hE_meas.preimage (measurable_id.prodMk measurable_const)
  have hx0 : 0 < x := by linarith [hx.1]
  have hae_u : Set.Ioo 1 (min x ((S / x ^ γ) ^ (1 / (1 - γ)))) =ᵐ[volume]
      Set.Ioo 1 M ∩ {u | (u, x) ∈ E} := by
    rw [ae_eq_set]
    refine ⟨?_, measure_mono_null (t := ({x} : Set ℝ)) ?_ Real.volume_singleton⟩
    · have hemp : Set.Ioo 1 (min x ((S / x ^ γ) ^ (1 / (1 - γ)))) \
          (Set.Ioo 1 M ∩ {u | (u, x) ∈ E}) = ∅ := by
        ext u; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioo, E, Set.mem_ofPred_eq,
          lt_min_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hu1, hux, hu_bound⟩ hnot
        refine hnot ⟨hu1, hux.trans hx.2⟩ hux.le ?_
        have hr := Real.rpow_lt_rpow (by linarith) hu_bound h1γ
        rw [← Real.rpow_mul (div_nonneg (by linarith) (by positivity)),
          one_div_mul_cancel h1γ.ne', Real.rpow_one] at hr
        exact (lt_div_iff₀ (by positivity)).mp hr
      rw [hemp, measure_empty]
    · rintro u ⟨⟨⟨hu1, _⟩, hux, hlt⟩, hnot⟩
      simp only [Set.mem_Ioo, lt_min_iff, not_and, not_lt] at hnot
      have hu_lt : u ^ (1 - γ) < S / x ^ γ := (lt_div_iff₀ (by positivity)).mpr hlt
      have hr := Real.rpow_lt_rpow (by positivity) hu_lt (one_div_pos.mpr h1γ)
      rw [← Real.rpow_mul (by linarith), mul_one_div_cancel h1γ.ne', Real.rpow_one] at hr
      by_contra hne
      have hltx : u < x := lt_of_le_of_ne hux (Set.mem_singleton_iff.not.mp hne)
      exact not_le_of_gt hr (hnot hu1 hltx)
  rw [setIntegral_congr_set hae_u, ← setIntegral_indicator hs]
  rfl

private lemma inner_rpow_subst {γ S x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hS : 1 ≤ S)
    (hx : x ∈ Set.Ioo 1 (S ^ (1 / γ))) (g : ℝ → ℝ) :
    (∫ u in Set.Ioo 1 (min x ((S / x ^ γ) ^ (1 / (1 - γ)))), g (u ^ (1 - γ) * x ^ γ)) =
      ∫ z in Set.Ioo (x ^ γ) (min x S),
        g z * ((1 / (1 - γ)) * z ^ (γ / (1 - γ)) * x ^ (-(γ / (1 - γ)))) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 1 < x := hx.1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  let s : Set ℝ := Set.Ioo (x ^ γ) (min x S)
  let φ : ℝ → ℝ := fun z ↦ (z / x ^ γ) ^ (1 / (1 - γ))
  let φ' : ℝ → ℝ := fun z ↦ (1 / (1 - γ)) * z ^ (γ / (1 - γ)) * x ^ (-(γ / (1 - γ)))
  have hφ_pow : ∀ z : ℝ, 0 < z → φ z ^ (1 - γ) * x ^ γ = z := by
    intro z hz; dsimp [φ]
    rw [← Real.rpow_mul (div_nonneg hz.le (by positivity)), one_div_mul_cancel h1γ.ne',
      Real.rpow_one, div_mul_cancel₀ _ (by positivity)]
  have himg : φ '' s = Set.Ioo 1 (min x ((S / x ^ γ) ^ (1 / (1 - γ)))) := by
    ext u; simp only [Set.mem_image, s, Set.mem_Ioo]
    constructor
    · rintro ⟨z, ⟨hz_lo, hz_hi⟩, rfl⟩
      have hz0 : 0 < z := lt_trans (by positivity) hz_lo
      refine ⟨Real.one_lt_rpow ((one_lt_div (by positivity)).mpr hz_lo) (one_div_pos.mpr h1γ),
        lt_min ?_ ?_⟩
      · have h1 : z / x ^ γ < x ^ (1 - γ) := by
          rw [div_lt_iff₀ (by positivity), ← Real.rpow_add hx0, show 1 - γ + γ = 1 by ring,
            Real.rpow_one]
          exact lt_of_lt_of_le hz_hi (min_le_left _ _)
        have hr := Real.rpow_lt_rpow (div_nonneg hz0.le (by positivity)) h1 (one_div_pos.mpr h1γ)
        rwa [← Real.rpow_mul hx0.le, mul_one_div_cancel h1γ.ne', Real.rpow_one] at hr
      · exact Real.rpow_lt_rpow (div_nonneg hz0.le (by positivity))
          ((div_lt_div_iff_of_pos_right (by positivity)).mpr
            (lt_of_lt_of_le hz_hi (min_le_right _ _))) (one_div_pos.mpr h1γ)
    · rintro ⟨hu1, humin⟩
      have hu0 : 0 < u := by linarith
      refine ⟨u ^ (1 - γ) * x ^ γ,
        ⟨lt_mul_of_one_lt_left (by positivity) (Real.one_lt_rpow hu1 h1γ), lt_min ?_ ?_⟩, ?_⟩
      · calc
          u ^ (1 - γ) * x ^ γ < x ^ (1 - γ) * x ^ γ :=
            mul_lt_mul_of_pos_right
              (Real.rpow_lt_rpow hu0.le (lt_of_lt_of_le humin (min_le_left _ _)) h1γ)
              (by positivity)
          _ = x := by rw [← Real.rpow_add hx0, show 1 - γ + γ = 1 by ring, Real.rpow_one]
      · have hr := Real.rpow_lt_rpow hu0.le (lt_of_lt_of_le humin (min_le_right _ _)) h1γ
        rw [← Real.rpow_mul (div_nonneg hS_pos.le (by positivity)),
          one_div_mul_cancel h1γ.ne', Real.rpow_one] at hr
        exact (lt_div_iff₀ (by positivity)).mp hr
      · dsimp [φ]
        rw [mul_div_cancel_right₀ _ (by positivity), ← Real.rpow_mul hu0.le,
          mul_one_div_cancel h1γ.ne', Real.rpow_one]
  have hderiv : ∀ z ∈ s, HasDerivWithinAt φ (φ' z) s z := by
    intro z hz
    have hz0 : 0 < z := lt_trans (by positivity) hz.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ t / x ^ γ) (x ^ (-γ)) z := by
      rw [Real.rpow_neg hx0.le, ← one_div]
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ((x ^ γ)⁻¹)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t / x ^ γ) ^ (1 / (1 - γ)))
        ((1 / (1 - γ)) * (z / x ^ γ) ^ (1 / (1 - γ) - 1) * x ^ (-γ)) z := by
      simpa only [mul_comm (x ^ (-γ)), mul_assoc] using
        hd1.rpow_const (p := 1 / (1 - γ)) (Or.inl (div_ne_zero hz0.ne' (by positivity)))
    refine hd2.hasDerivWithinAt.congr_deriv ?_
    dsimp [φ']
    rw [Real.div_rpow hz0.le (by positivity), ← Real.rpow_mul hx0.le,
      show 1 / (1 - γ) - 1 = γ / (1 - γ) by field_simp; ring]
    have hx_exp : x ^ (-(γ * (γ / (1 - γ)))) * x ^ (-γ) = x ^ (-(γ / (1 - γ))) := by
      rw [← Real.rpow_add hx0]; congr 1; field_simp; ring
    calc
      1 / (1 - γ) * (z ^ (γ / (1 - γ)) / x ^ (γ * (γ / (1 - γ)))) * x ^ (-γ)
        = (1 / (1 - γ)) * z ^ (γ / (1 - γ)) * (x ^ (-(γ * (γ / (1 - γ)))) * x ^ (-γ)) := by
          rw [div_eq_mul_inv (z ^ _), ← Real.rpow_neg hx0.le]; ring
      _ = (1 / (1 - γ)) * z ^ (γ / (1 - γ)) * x ^ (-(γ / (1 - γ))) := by rw [hx_exp]
  have hinj : Set.InjOn φ s := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [← hφ_pow z₁ (lt_trans (by positivity) hz₁.1),
      ← hφ_pow z₂ (lt_trans (by positivity) hz₂.1), heq]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hz0 : 0 < z := lt_trans (by positivity) hz.1
  have hφ'_pos : 0 ≤ φ' z :=
    mul_nonneg (mul_nonneg (one_div_nonneg.mpr h1γ.le) (Real.rpow_nonneg hz0.le _))
      (Real.rpow_nonneg hx0.le _)
  rw [smul_eq_mul, abs_of_nonneg hφ'_pos, hφ_pow z hz0, mul_comm]

private lemma setIntegral_quadPairRegion_eq_kernel {γ S : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hS : 1 ≤ S) {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hg_bdd : ∀ z ∈ Set.Ioo 1 S, |g z| ≤ C) :
    ∫ p in quadPairRegion γ S, g (p.1 ^ (1 - γ) * p.2 ^ γ) =
      (1 / (1 - γ)) * ∫ z in (1 : ℝ)..S,
        g z * z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z := by
  let M : ℝ := S ^ (1 / γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [setIntegral_quadPairRegion_eq_Ioo hγ0 hγ1 hS hg_meas hC hg_bdd,
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ inner_rpow_subst hγ0 hγ1 hS hx g]
  let P : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Ioo 1 M ∧ q.2 ∈ Set.Ioo (q.1 ^ γ) (min q.1 S)}
  have hP_meas : MeasurableSet P := by
    have heq : P = {q : ℝ × ℝ | q.1 ∈ Set.Ioo 1 M} ∩
        ({q : ℝ × ℝ | q.1 ^ γ < q.2} ∩ ({q : ℝ × ℝ | q.2 < q.1} ∩ {q : ℝ × ℝ | q.2 < S})) := by
      ext ⟨x, z⟩; simp [P, Set.mem_Ioo, lt_min_iff, and_assoc]
    rw [heq]
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_lt (measurable_fst.pow_const γ) measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_fst).inter
          (measurableSet_lt measurable_snd measurable_const)))
  let F : ℝ × ℝ → ℝ := fun q ↦
    g q.2 * ((1 / (1 - γ)) * q.2 ^ (γ / (1 - γ)) * q.1 ^ (-(γ / (1 - γ))))
  have hF_meas : Measurable F :=
    (hg_meas.comp measurable_snd).mul
      ((measurable_const.mul (measurable_snd.pow_const _)).mul (measurable_fst.pow_const _))
  have hF_bdd : ∀ q ∈ (Set.Ioo 1 M ×ˢ Set.Ioo 1 S) ∩ P, |F q| ≤
      C * ((1 / (1 - γ)) * S ^ (γ / (1 - γ)) * 1) := by
    rintro q ⟨⟨⟨hx1, _⟩, ⟨hz1, hzS⟩⟩, _⟩
    have hz0 : 0 < q.2 := by linarith
    have hx0 : 0 < q.1 := by linarith
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr h1γ),
      abs_of_pos (Real.rpow_pos_of_pos hz0 _), abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hz_le : q.2 ^ (γ / (1 - γ)) ≤ S ^ (γ / (1 - γ)) :=
      Real.rpow_le_rpow hz0.le hzS.le (div_nonneg hγ0.le h1γ.le)
    have hx_le : q.1 ^ (-(γ / (1 - γ))) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hx1.le
        (neg_nonpos.mpr (div_nonneg hγ0.le h1γ.le))
    exact mul_le_mul (hg_bdd q.2 ⟨hz1, hzS⟩)
      (mul_le_mul (mul_le_mul_of_nonneg_left hz_le (one_div_nonneg.mpr h1γ.le)) hx_le
        (Real.rpow_nonneg hx0.le _) (by positivity))
      (by positivity) hC
  have h1 : (∫ x in Set.Ioo 1 M, ∫ z in Set.Ioo (x ^ γ) (min x S), F (x, z)) =
      ∫ x in Set.Ioo 1 M, ∫ z in Set.Ioo 1 S, P.indicator F (x, z) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hs : MeasurableSet {z | (x, z) ∈ P} :=
      hP_meas.preimage (measurable_const.prodMk measurable_id)
    have heq : Set.Ioo (x ^ γ) (min x S) = Set.Ioo 1 S ∩ {z | (x, z) ∈ P} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, P, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨⟨lt_trans (Real.one_lt_rpow hx.1 hγ0) hz1,
        lt_of_lt_of_le hz2 (min_le_right _ _)⟩, hx, hz1, hz2⟩, fun ⟨_, _, h⟩ ↦ h⟩
    rw [heq, ← setIntegral_indicator hs]; rfl
  have h2 : (∫ z in Set.Ioo 1 S, ∫ x in Set.Ioo 1 M, P.indicator F (x, z)) =
      ∫ z in Set.Ioo 1 S, ∫ x in Set.Ioo z (z ^ (1 / γ)), F (x, z) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    have hs : MeasurableSet {x | (x, z) ∈ P} :=
      hP_meas.preimage (measurable_id.prodMk measurable_const)
    have heq : Set.Ioo z (z ^ (1 / γ)) = Set.Ioo 1 M ∩ {x | (x, z) ∈ P} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, P, Set.mem_ofPred_eq, lt_min_iff]
      have hz0 : 0 < z := by linarith [hz.1]
      constructor
      · rintro ⟨hzx, hx_hi⟩
        have hx1 : 1 < x := hz.1.trans hzx
        have hx0 : 0 < x := by linarith
        have hxM : x < M := lt_of_lt_of_le hx_hi
          (Real.rpow_le_rpow hz0.le hz.2.le (one_div_nonneg.mpr hγ0.le))
        have hxz : x ^ γ < z := by
          have hr := Real.rpow_lt_rpow hx0.le hx_hi hγ0
          rwa [← Real.rpow_mul hz0.le, one_div_mul_cancel hγ0.ne', Real.rpow_one] at hr
        exact ⟨⟨hx1, hxM⟩, ⟨hx1, hxM⟩, hxz, hzx, hz.2⟩
      · rintro ⟨_, ⟨hx1, _⟩, hxz, hzx, _⟩
        have hx0 : 0 < x := by linarith
        refine ⟨hzx, ?_⟩
        have hr := Real.rpow_lt_rpow (by positivity) hxz (one_div_pos.mpr hγ0)
        rwa [← Real.rpow_mul hx0.le, mul_one_div_cancel hγ0.ne', Real.rpow_one] at hr
    rw [heq, ← setIntegral_indicator hs]; rfl
  rw [h1, setIntegral_Ioo_prod_swap (by positivity) hP_meas hF_meas hF_bdd, h2,
    intervalIntegral.integral_of_le hS, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hz_le : z ≤ z ^ (1 / γ) := by
    conv_lhs => rw [← Real.rpow_one z]
    exact Real.rpow_le_rpow_of_exponent_le hz.1.le (one_le_one_div hγ0 hγ1.le)
  dsimp only [F]; simp_rw [← mul_assoc]
  rw [integral_const_mul, cesaroWeightKernel_apply, intervalIntegral.integral_of_le hz_le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  ring

private lemma setIntegral_quadPairRegion_one {S : ℝ} (hS : 1 ≤ S) {g : ℝ → ℝ}
    (hg_meas : Measurable g) {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ z ∈ Set.Ioo 1 S, |g z| ≤ C) :
    ∫ p in quadPairRegion 1 S, g (p.1 ^ (1 - (1 : ℝ)) * p.2 ^ (1 : ℝ)) =
      ∫ w in (1 : ℝ)..S, g w * (w - 1) := by
  have hsub : quadPairRegion 1 S ⊆ Set.Icc 1 S ×ˢ Set.Icc 1 S := by
    have hb := quadPairRegion_subset_box (S := S) zero_lt_one le_rfl
    simpa [max_eq_left (zero_le_one.trans hS)] using hb
  have hae : quadPairRegion 1 S =ᵐ[volume]
      (Set.Ioo 1 S ×ˢ Set.Ioo 1 S) ∩ quadPairRegion 1 S := by
    filter_upwards [Icc_prod_Icc_ae_eq_Ioo S] with p hp
    simp only [Set.mem_inter_iff]
    exact ⟨fun hqp ↦ ⟨hp.mp (hsub hqp), hqp⟩, fun h ↦ h.2⟩
  let E : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_fst measurable_snd
  have hset : (Set.Ioo 1 S ×ˢ Set.Ioo 1 S) ∩ quadPairRegion 1 S =
      (Set.Ioo 1 S ×ˢ Set.Ioo 1 S) ∩ E := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, quadPairRegion, E,
      Set.mem_ofPred_eq, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    exact ⟨fun ⟨h, _, huw, _⟩ ↦ ⟨h, huw⟩, fun ⟨h, huw⟩ ↦ ⟨h, h.1.1.le, huw, h.2.2⟩⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ g (p.1 ^ (1 - (1 : ℝ)) * p.2 ^ (1 : ℝ))
  have hf : Measurable f :=
    hg_meas.comp ((measurable_fst.pow_const _).mul (measurable_snd.pow_const _))
  have hbdd : ∀ p ∈ (Set.Ioo 1 S ×ˢ Set.Ioo 1 S) ∩ E, |f p| ≤ C := by
    rintro p ⟨⟨_, hw⟩, _⟩; dsimp only [f]
    simpa using hg_bdd p.2 hw
  rw [setIntegral_congr_set hae, Measure.volume_eq_prod, hset, ← setIntegral_indicator hE_meas,
    setIntegral_prod _ (integrableOn_indicator_Ioo_prod hC hE_meas hf hbdd),
    setIntegral_Ioo_prod_swap hC hE_meas hf hbdd,
    intervalIntegral.integral_of_le hS, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have hs : MeasurableSet {u | (u, w) ∈ E} :=
    hE_meas.preimage (measurable_id.prodMk measurable_const)
  have heq : Set.Ioc 1 w = Set.Ioo 1 S ∩ {u | (u, w) ∈ E} := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hu1, huw⟩ ↦ ⟨⟨hu1, huw.trans_lt hw.2⟩, huw⟩, fun ⟨⟨hu1, _⟩, huw⟩ ↦ ⟨hu1, huw⟩⟩
  have hind_eq : ∀ u : ℝ, E.indicator f (u, w) =
      {u | (u, w) ∈ E}.indicator (fun u ↦ f (u, w)) u := by
    intro u; by_cases hu : (u, w) ∈ E <;> simp [Set.indicator, hu]
  simp_rw [hind_eq]
  rw [integral_indicator hs, Measure.restrict_restrict hs, Set.inter_comm, ← heq,
    ← intervalIntegral.integral_of_le hw.1.le]
  dsimp only [f]; simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
  simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private noncomputable def quadPairVolume (γ S : ℝ) : ℝ :=
  volume.real (quadPairRegion γ S)

private lemma quadPairVolume_nonneg (γ S : ℝ) : 0 ≤ quadPairVolume γ S :=
  ENNReal.toReal_nonneg

private lemma quadPairVolume_eq_of_lt_one {γ S : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hS : 1 ≤ S) :
    quadPairVolume γ S =
      (1 / (1 - γ)) * ∫ z in (1 : ℝ)..S, z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z := by
  dsimp only [quadPairVolume]
  have hset : ∫ p in quadPairRegion γ S, (1 : ℝ) = (volume (quadPairRegion γ S)).toReal := by
    simp [Measure.real]
  have h1 := setIntegral_quadPairRegion_eq_kernel (g := fun _ : ℝ ↦ (1 : ℝ)) (C := 1)
    hγ0 hγ1 hS measurable_const zero_le_one (fun _ _ ↦ by norm_num)
  simp only [one_mul] at h1
  rw [Measure.real, ← hset, h1]

private lemma quadPairVolume_one_eq {S : ℝ} (hS : 1 ≤ S) :
    quadPairVolume 1 S = ∫ w in (1 : ℝ)..S, (w - 1) := by
  dsimp only [quadPairVolume]
  have hset : ∫ p in quadPairRegion 1 S, (1 : ℝ) = (volume (quadPairRegion 1 S)).toReal := by
    simp [Measure.real]
  have h1 := setIntegral_quadPairRegion_one (g := fun _ : ℝ ↦ (1 : ℝ)) (C := 1)
    hS measurable_const zero_le_one (fun _ _ ↦ by norm_num)
  simp only [one_mul] at h1
  rw [Measure.real, ← hset, h1]

private lemma quadPairVolume_mono {γ S₁ S₂ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hS : S₁ ≤ S₂) :
    quadPairVolume γ S₁ ≤ quadPairVolume γ S₂ := by
  dsimp only [quadPairVolume]
  exact ENNReal.toReal_mono (volume_quadPairRegion_ne_top hγ0 hγ1)
    (measure_mono fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans_le hS⟩)

private lemma continuousQuadVolume_eq_integral_quadPairVolume {α β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    continuousQuadVolume α β T =
      ∫ p in quadPairRegion α T, quadPairVolume β (T / (p.1 ^ (1 - α) * p.2 ^ α)) := by
  have hmeas_q := measurableSet_continuousQuadRegion α β T
  let ind : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := (continuousQuadRegion α β T).indicator 1
  have hind : Measurable ind := measurable_const.indicator hmeas_q
  have hprod : volume (continuousQuadRegion α β T) =
      ∫⁻ p in quadPairRegion α T, volume (quadPairRegion β (T / (p.1 ^ (1 - α) * p.2 ^ α))) := by
    rw [← lintegral_indicator_one hmeas_q, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × ℝ × ℝ × ℝ ↦ ind p) hind.aemeasurable]
    have h1 : (∫⁻ u, ∫⁻ q : ℝ × ℝ × ℝ, ind (u, q)) =
        ∫⁻ u, ∫⁻ v, ∫⁻ x, ∫⁻ y, ind (u, v, x, y) := by
      refine lintegral_congr fun u ↦ ?_
      rw [Measure.volume_eq_prod, lintegral_prod (fun q : ℝ × ℝ × ℝ ↦ ind (u, q))
        (hind.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      refine lintegral_congr fun v ↦ ?_
      rw [Measure.volume_eq_prod, lintegral_prod (fun q : ℝ × ℝ ↦ ind (u, v, q))
        (hind.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable]
    have h2 : (∫⁻ u, ∫⁻ v, ∫⁻ x, ∫⁻ y, ind (u, v, x, y)) =
        ∫⁻ u, ∫⁻ x, ∫⁻ v, ∫⁻ y, ind (u, v, x, y) := by
      refine lintegral_congr fun u ↦
        lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (f := fun v x ↦ ∫⁻ y, ind (u, v, x, y)) ?_
      exact ((hind.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).lintegral_prod_right'
        (ν := (volume : Measure ℝ))).aemeasurable
    have h3 : (∫⁻ u, ∫⁻ x, ∫⁻ v, ∫⁻ y, ind (u, v, x, y)) =
        ∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, ind (p.1, q.1, p.2, q.2) := by
      have hm : Measurable fun p : ℝ × ℝ ↦ ∫⁻ q : ℝ × ℝ, ind (p.1, q.1, p.2, q.2) := by
        rw [Measure.volume_eq_prod]
        exact (hind.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd))))).lintegral_prod_right'
      simp_rw [Measure.volume_eq_prod] at hm ⊢
      have h3' : (∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, ind (p.1, q.1, p.2, q.2)
          ∂(volume.prod volume) ∂(volume.prod volume)) =
          ∫⁻ u, ∫⁻ x, ∫⁻ v, ∫⁻ y, ind (u, v, x, y) := by
        rw [lintegral_prod _ hm.aemeasurable]
        refine lintegral_congr fun u ↦ lintegral_congr fun x ↦ ?_
        rw [lintegral_prod (fun q : ℝ × ℝ ↦ ind (u, q.1, x, q.2))
          (hind.comp (measurable_const.prodMk (measurable_fst.prodMk
            (measurable_const.prodMk measurable_snd)))).aemeasurable]
      exact h3'.symm
    rw [h1, h2, h3, ← lintegral_indicator (measurableSet_quadPairRegion α T)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ quadPairRegion α T
    · rw [Set.indicator_of_mem hp]
      have hz_pos : 0 < p.1 ^ (1 - α) * p.2 ^ α := by
        have hu1 := hp.1; have hx1 := hp.1.trans hp.2.1; positivity
      have hslice : (fun q : ℝ × ℝ ↦ ind (p.1, q.1, p.2, q.2)) =
          (quadPairRegion β (T / (p.1 ^ (1 - α) * p.2 ^ α))).indicator 1 := by
        ext q; dsimp only [ind]
        by_cases hq : q ∈ quadPairRegion β (T / (p.1 ^ (1 - α) * p.2 ^ α))
        · have hmem : (p.1, q.1, p.2, q.2) ∈ continuousQuadRegion α β T := by
            refine ⟨hp.1, hp.2.1, hq.1, hq.2.1, ?_⟩
            have hlt := (lt_div_iff₀ hz_pos).mp hq.2.2
            linarith [show p.1 ^ (1 - α) * q.1 ^ (1 - β) * p.2 ^ α * q.2 ^ β =
              (q.1 ^ (1 - β) * q.2 ^ β) * (p.1 ^ (1 - α) * p.2 ^ α) by ring]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hq]; rfl
        · have hnmem : (p.1, q.1, p.2, q.2) ∉ continuousQuadRegion α β T := by
            intro hmem; apply hq
            refine ⟨hmem.2.2.1, hmem.2.2.2.1, (lt_div_iff₀ hz_pos).mpr ?_⟩
            linarith [hmem.2.2.2.2, show p.1 ^ (1 - α) * q.1 ^ (1 - β) * p.2 ^ α * q.2 ^ β =
              (q.1 ^ (1 - β) * q.2 ^ β) * (p.1 ^ (1 - α) * p.2 ^ α) by ring]
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hq]
      rw [hslice, lintegral_indicator_one (measurableSet_quadPairRegion β _)]
    · have hzero : ∀ q : ℝ × ℝ, ind (p.1, q.1, p.2, q.2) = 0 := by
        intro q; dsimp only [ind]
        refine Set.indicator_of_notMem
          (fun (hmem : (p.1, q.1, p.2, q.2) ∈ continuousQuadRegion α β T) ↦
            hp ⟨hmem.1, hmem.2.1, ?_⟩) 1
        have hp1 : 0 < p.1 := by linarith [hmem.1]
        have hp2 : 0 < p.2 := by linarith [hmem.1, hmem.2.1]
        have hv1 : 1 ≤ q.1 ^ (1 - β) := Real.one_le_rpow hmem.2.2.1 (sub_nonneg.mpr hβ1)
        have hy1 : 1 ≤ q.2 ^ β := Real.one_le_rpow (hmem.2.2.1.trans hmem.2.2.2.1) hβ0.le
        have h1 : p.1 ^ (1 - α) * p.2 ^ α ≤
            p.1 ^ (1 - α) * q.1 ^ (1 - β) * p.2 ^ α * q.2 ^ β := by
          have ha : p.1 ^ (1 - α) * p.2 ^ α ≤
              (p.1 ^ (1 - α) * p.2 ^ α) * (q.1 ^ (1 - β) * q.2 ^ β) :=
            le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hv1 hy1)
          linarith [show (p.1 ^ (1 - α) * p.2 ^ α) * (q.1 ^ (1 - β) * q.2 ^ β) =
            p.1 ^ (1 - α) * q.1 ^ (1 - β) * p.2 ^ α * q.2 ^ β by ring]
        linarith [hmem.2.2.2.2]
      simp_rw [hzero]
      rw [lintegral_zero, Set.indicator_of_notMem hp]
  rw [continuousQuadVolume_def, Measure.real, hprod]
  have hmeas_v : Measurable fun p : ℝ × ℝ ↦
      quadPairVolume β (T / (p.1 ^ (1 - α) * p.2 ^ α)) :=
    (show Monotone (quadPairVolume β) from
      fun _ _ hab ↦ quadPairVolume_mono hβ0 hβ1 hab).measurable.comp
      (measurable_const.div ((measurable_fst.pow_const (1 - α)).mul (measurable_snd.pow_const α)))
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ quadPairVolume_nonneg _ _) hmeas_v.aestronglyMeasurable]
  congr 1
  rw [← lintegral_indicator (measurableSet_quadPairRegion α T)
    (fun p ↦ ENNReal.ofReal (quadPairVolume β (T / (p.1 ^ (1 - α) * p.2 ^ α)))),
    ← lintegral_indicator (measurableSet_quadPairRegion α T)
    (fun p ↦ volume (quadPairRegion β (T / (p.1 ^ (1 - α) * p.2 ^ α))))]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ quadPairRegion α T
  · simp only [Set.indicator_of_mem hp]
    exact (ENNReal.ofReal_toReal (volume_quadPairRegion_ne_top hβ0 hβ1)).symm
  · simp [Set.indicator_of_notMem hp]

private lemma continuousQuadVolume_eq_iterated {α β T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : 1 ≤ T) :
    continuousQuadVolume α β T =
      (1 / (1 - α)) * ∫ z in (1 : ℝ)..T,
        quadPairVolume β (T / z) * z ^ (α / (1 - α)) * cesaroWeightKernel α z := by
  rw [continuousQuadVolume_eq_integral_quadPairVolume hβ0 hβ1]
  let g : ℝ → ℝ := fun z ↦ quadPairVolume β (T / z)
  have hg_meas : Measurable g :=
    (show Monotone (quadPairVolume β) from
      fun _ _ hab ↦ quadPairVolume_mono hβ0 hβ1 hab).measurable.comp
      (measurable_const.div measurable_id)
  have hg_bdd : ∀ z ∈ Set.Ioo 1 T, |g z| ≤ quadPairVolume β T := by
    intro z hz
    dsimp only [g]
    rw [abs_of_nonneg (quadPairVolume_nonneg _ _)]
    exact quadPairVolume_mono hβ0 hβ1 (div_le_self (by linarith) hz.1.le)
  exact setIntegral_quadPairRegion_eq_kernel hα0 hα1 hT hg_meas (quadPairVolume_nonneg _ _) hg_bdd

/-- Iterated Cesàro-kernel integral representation of `continuousQuadVolume α β T` for
`0 < α ≤ β < 1` and `1 ≤ T`. -/
theorem continuousQuadVolume_eq_of_lt_one {α β T : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    (hβ1 : β < 1) (hT : 1 ≤ T) :
    continuousQuadVolume α β T =
      (1 / ((1 - α) * (1 - β))) * ∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z),
        z ^ (α / (1 - α)) * w ^ (β / (1 - β)) *
          cesaroWeightKernel α z * cesaroWeightKernel β w := by
  have hα1 : α < 1 := lt_of_le_of_lt hαβ hβ1
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  have hdiv : 1 / ((1 - α) * (1 - β)) = (1 / (1 - α)) * (1 / (1 - β)) := by
    rw [div_mul_div_comm, mul_one]
  have hae : (Set.Ioo (1 : ℝ) T : Set ℝ) =ᵐ[volume] Set.Ioc 1 T := Ioo_ae_eq_Ioc
  rw [continuousQuadVolume_eq_iterated hα0 hα1 hβ0 hβ1.le hT, hdiv, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT, ← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hTz : 1 ≤ T / z := (one_le_div (by linarith [hz.1])).mpr hz.2.le
  rw [quadPairVolume_eq_of_lt_one hβ0 hβ1 hTz]
  have hcomm : (1 / (1 - β) * ∫ w in (1 : ℝ)..(T / z),
        w ^ (β / (1 - β)) * cesaroWeightKernel β w) * z ^ (α / (1 - α)) * cesaroWeightKernel α z =
      (1 / (1 - β) * z ^ (α / (1 - α)) * cesaroWeightKernel α z) *
        ∫ w in (1 : ℝ)..(T / z), w ^ (β / (1 - β)) * cesaroWeightKernel β w := by ring
  rw [hcomm, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun w _ ↦ by ring

/-- Reduced iterated Cesàro-kernel integral representation of `continuousQuadVolume α 1 T` for
`0 < α < 1` and `1 ≤ T`. -/
theorem continuousQuadVolume_eq_of_beta_eq_one {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 1 ≤ T) :
    continuousQuadVolume α 1 T =
      (1 / (1 - α)) * ∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z),
        z ^ (α / (1 - α)) * cesaroWeightKernel α z * (w - 1) := by
  have hae : (Set.Ioo (1 : ℝ) T : Set ℝ) =ᵐ[volume] Set.Ioc 1 T := Ioo_ae_eq_Ioc
  rw [continuousQuadVolume_eq_iterated hα0 hα1 zero_lt_one le_rfl hT]
  congr 1
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hTz : 1 ≤ T / z := (one_le_div (by linarith [hz.1])).mpr hz.2.le
  rw [quadPairVolume_one_eq hTz]
  have hcomm : (∫ w in (1 : ℝ)..(T / z), (w - 1)) * z ^ (α / (1 - α)) * cesaroWeightKernel α z =
      (z ^ (α / (1 - α)) * cesaroWeightKernel α z) * ∫ w in (1 : ℝ)..(T / z), (w - 1) := by ring
  rw [hcomm, ← intervalIntegral.integral_const_mul]

/-- Unified iterated `cesaroUnitFactor` integral representation of `continuousQuadVolume α β T`
across all `0 < α ≤ β ≤ 1` and `1 ≤ T`. -/
theorem continuousQuadVolume_eq_unitFactor_integral {α β T : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    (hβ1 : β ≤ 1) (hT : 1 ≤ T) :
    continuousQuadVolume α β T =
      ∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z),
        cesaroUnitFactor α z * cesaroUnitFactor β w := by
  rcases hβ1.lt_or_eq with hβ_lt | rfl
  · have hα_lt : α < 1 := lt_of_le_of_lt hαβ hβ_lt
    rw [continuousQuadVolume_eq_of_lt_one hα0 hαβ hβ_lt hT, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    rw [cesaroUnitFactor_def, cesaroUnitFactor_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h, ite_eq_left_iff.mpr fun h ↦ absurd hβ_lt h,
      one_div, mul_inv, one_div, one_div]
    ring
  · rcases hαβ.lt_or_eq with hα_lt | rfl
    · rw [continuousQuadVolume_eq_of_beta_eq_one hα0 hα_lt hT,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [cesaroUnitFactor_def, cesaroUnitFactor_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
      ring
    · rw [continuousQuadVolume_eq_integral_quadPairVolume zero_lt_one le_rfl]
      let g : ℝ → ℝ := fun z ↦ quadPairVolume 1 (T / z)
      have hg_meas : Measurable g :=
        (show Monotone (quadPairVolume 1) from
          fun _ _ hab ↦ quadPairVolume_mono zero_lt_one le_rfl hab).measurable.comp
          (measurable_const.div measurable_id)
      have hg_bdd : ∀ z ∈ Set.Ioo 1 T, |g z| ≤ quadPairVolume 1 T := fun z hz ↦ by
        dsimp only [g]; rw [abs_of_nonneg (quadPairVolume_nonneg _ _)]
        exact quadPairVolume_mono zero_lt_one le_rfl (div_le_self (by linarith) hz.1.le)
      have hae : (Set.Ioo (1 : ℝ) T : Set ℝ) =ᵐ[volume] Set.Ioc 1 T := Ioo_ae_eq_Ioc
      rw [setIntegral_quadPairRegion_one hT hg_meas (quadPairVolume_nonneg _ _) hg_bdd,
        intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      have hTz : 1 ≤ T / z := (one_le_div (by linarith [hz.1])).mpr hz.2.le
      dsimp only [g]
      rw [quadPairVolume_one_eq hTz, mul_comm, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [cesaroUnitFactor_def, cesaroUnitFactor_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]

/-! ### 2. Change of variables and exact inner `y`-integrals `(A.4)` -/

/-- Change of variables `(z, w) ↦ (x, y) = (z * w, z)` on `{1 ≤ z ≤ T, 1 ≤ w ≤ T / z}`:
`∫ z in 1..T, ∫ w in 1..(T / z), F z w = ∫ x in 1..T, ∫ y in 1..x, F y (x / y) * y⁻¹`. -/
theorem integral_Icc_div_eq_integral_Icc_Icc {T : ℝ} (hT : 1 ≤ T) {F : ℝ → ℝ → ℝ}
    (hF : Measurable F.uncurry) {C : ℝ} (hC : 0 ≤ C)
    (hFbdd : ∀ z w, 1 < z → 1 < w → z * w < T → |F z w| ≤ C) :
    (∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z), F z w) =
      ∫ x in (1 : ℝ)..T, ∫ y in (1 : ℝ)..x, F y (x / y) * y⁻¹ := by
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < T}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  let G : ℝ × ℝ → ℝ := fun p ↦ F p.1 (p.2 / p.1) * p.1⁻¹
  have hG_meas : Measurable G :=
    (hF.comp (measurable_fst.prodMk (measurable_snd.div measurable_fst))).mul measurable_fst.inv
  have hG_bdd : ∀ p ∈ (Set.Ioo 1 T ×ˢ Set.Ioo 1 T) ∩ S, |G p| ≤ C := by
    rintro ⟨z, x⟩ ⟨⟨⟨hz1, _⟩, ⟨_, _⟩⟩, hzx, hxT⟩
    have hz0 : 0 < z := by linarith
    dsimp only [G]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hz0)]
    have h1w : 1 < x / z := (one_lt_div hz0).mpr hzx
    have hxw : z * (x / z) < T := by rwa [mul_div_cancel₀ _ hz0.ne']
    have hle : |F z (x / z)| * z⁻¹ ≤ C * 1 :=
      mul_le_mul (hFbdd z (x / z) hz1 h1w hxw) (inv_le_one_of_one_le₀ hz1.le) (by positivity) hC
    linarith
  have h1 : (∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z), F z w) =
      ∫ z in Set.Ioo 1 T, ∫ x in Set.Ioo 1 T, S.indicator G (z, x) := by
    rw [intervalIntegral.integral_of_le hT, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    have hz0 : 0 < z := by linarith [hz.1]
    have hs : MeasurableSet {x | (z, x) ∈ S} :=
      hS_meas.preimage (measurable_const.prodMk measurable_id)
    have heq : Set.Ioo z T = Set.Ioo 1 T ∩ {x | (z, x) ∈ S} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, S, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨⟨hz.1.trans hx1, hx2⟩, hx1, hx2⟩, fun ⟨_, hx⟩ ↦ hx⟩
    have hcomp := intervalIntegral.integral_comp_div (f := fun w ↦ F z w) hz0.ne' (a := z) (b := T)
    rw [div_self hz0.ne', smul_eq_mul] at hcomp
    have hcomp' : (∫ w in (1 : ℝ)..(T / z), F z w) = z⁻¹ * ∫ x in z..T, F z (x / z) := by
      rw [hcomp]; field_simp
    rw [hcomp', intervalIntegral.integral_of_le hz.2.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      heq, ← setIntegral_indicator hs, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    by_cases hxs : (z, x) ∈ S
    · have hxs' : x ∈ {x | (z, x) ∈ S} := hxs
      rw [Set.indicator_of_mem hxs', Set.indicator_of_mem hxs]
      dsimp only [G]; ring
    · have hxs' : x ∉ {x | (z, x) ∈ S} := hxs
      rw [Set.indicator_of_notMem hxs', Set.indicator_of_notMem hxs, mul_zero]
  rw [h1, setIntegral_Ioo_prod_swap hC hS_meas hG_meas hG_bdd,
    intervalIntegral.integral_of_le hT, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hs : MeasurableSet {y | (y, x) ∈ S} :=
    hS_meas.preimage (measurable_id.prodMk measurable_const)
  have heq : Set.Ioo 1 x = Set.Ioo 1 T ∩ {y | (y, x) ∈ S} := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hy1, hyx⟩ ↦ ⟨⟨hy1, hyx.trans hx.2⟩, hyx, hx.2⟩, fun ⟨⟨hy1, _⟩, hyx, _⟩ ↦ ⟨hy1, hyx⟩⟩
  rw [intervalIntegral.integral_of_le hx.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    heq, ← setIntegral_indicator hs]
  rfl

/-- Exact inner `y`-integral for the regime `0 < α < β < 1 / 2` (`1 ≤ x`). -/
theorem integral_dreic_lt_half_lt {α β x : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hx : 1 ≤ x) :
    (∫ y in (1 : ℝ)..x, x ^ ((1 - β) / β) * y ^ (1 / α - 1 / β - 1)) =
      (α * β / (β - α)) * (x ^ (1 / α - 1) - x ^ ((1 - β) / β)) := by
  have hx0 : 0 < x := by linarith
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hr : -1 < 1 / α - 1 / β - 1 := by
    have : 1 / β < 1 / α := one_div_lt_one_div_of_lt hα0 hαβ
    linarith
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr), Real.one_rpow]
  have hexp : 1 / α - 1 / β - 1 + 1 = (β - α) / (α * β) := by field_simp; ring
  rw [hexp, mul_div_assoc', mul_sub, mul_one, ← Real.rpow_add hx0]
  have hexp2 : (1 - β) / β + (β - α) / (α * β) = 1 / α - 1 := by field_simp; ring
  rw [hexp2]
  field_simp

/-- Exact inner `y`-integral for the regime `0 < α = β < 1 / 2` (`1 ≤ x`). -/
theorem integral_dreic_lt_half_eq {α x : ℝ} (hx : 1 ≤ x) :
    (∫ y in (1 : ℝ)..x, x ^ ((1 - α) / α) * y⁻¹) = x ^ ((1 - α) / α) * Real.log x := by
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith), div_one]

/-- Algebraic logarithm product identity used for the critical regime `α = β = 1 / 2`. -/
theorem log_mul_log_div_eq_half_sq_sub {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    Real.log z * Real.log (x / z) =
      (Real.log x ^ 2 - Real.log z ^ 2 - Real.log (x / z) ^ 2) / 2 := by
  rw [Real.log_div hx.ne' hz.ne']; ring

/-- Exact inner `y`-integral for the critical regime `α = β = 1 / 2` (`1 ≤ x`). -/
theorem integral_dreic_half_half {x : ℝ} (hx : 1 ≤ x) :
    (∫ y in (1 : ℝ)..x, ((1 / 2 : ℝ) * x * Real.log x ^ 2 * y⁻¹ - x * Real.log y ^ 2 * y⁻¹)) =
      (1 / 6 : ℝ) * x * Real.log x ^ 3 := by
  have h1 : ∀ y ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * x * Real.log x ^ 2 * Real.log t -
        (1 / 3 : ℝ) * x * Real.log t ^ 3)
        ((1 / 2 : ℝ) * x * Real.log x ^ 2 * y⁻¹ - x * Real.log y ^ 2 * y⁻¹) y := by
    intro y hy
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le zero_lt_one hy.1).ne'
    have hd1 := ((Real.hasDerivAt_log hy0).const_mul ((1 / 2 : ℝ) * x * Real.log x ^ 2))
    have hd2 := (((Real.hasDerivAt_log hy0).pow 3).const_mul ((1 / 3 : ℝ) * x))
    convert hd1.sub hd2 using 1
    ring
  have hcont : ContinuousOn
      (fun y : ℝ ↦ (1 / 2 : ℝ) * x * Real.log x ^ 2 * y⁻¹ - x * Real.log y ^ 2 * y⁻¹)
      (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ by
        rw [Set.mem_Icc] at hy; exact (lt_of_lt_of_le zero_lt_one hy.1).ne')
    · refine (continuousOn_const.mul ((Real.continuousOn_log.mono fun y hy ↦ by
        rw [Set.mem_Icc] at hy; exact (lt_of_lt_of_le zero_lt_one hy.1).ne').pow 2)).mul
        (continuousOn_inv₀.mono fun y hy ↦ by
          rw [Set.mem_Icc] at hy; exact (lt_of_lt_of_le zero_lt_one hy.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hcont.intervalIntegrable]
  simp only [Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_self, sub_zero]
  ring

/-- Exact inner `y`-integral for the regime `0 < α < β = 1 / 2` (`1 ≤ x`). -/
theorem integral_dreic_lt_half_eq_half {α x : ℝ} (hα0 : 0 < α) (hαh : α < 1 / 2) (hx : 1 ≤ x) :
    (∫ y in (1 : ℝ)..x, x * y ^ (1 / α - 3) * (Real.log x - Real.log y)) =
      (α ^ 2 / (1 - 2 * α) ^ 2) * (x ^ (1 / α - 1) - x) -
        (α / (1 - 2 * α)) * (x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  let p : ℝ := (1 - 2 * α) / α
  have hp_ne : p ≠ 0 := div_ne_zero h12α hα0.ne'
  let F : ℝ → ℝ := fun y ↦ x * (y ^ p / p * (Real.log x - Real.log y) + y ^ p / p ^ 2)
  have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt F (x * y ^ (1 / α - 3) * (Real.log x - Real.log y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    have hpow_d : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * y ^ (p - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
    have hlog_d : HasDerivAt (fun t : ℝ ↦ Real.log x - Real.log t) (-y⁻¹) y := by
      convert (hasDerivAt_const y (Real.log x)).sub (Real.hasDerivAt_log hy0.ne') using 1
      ring
    refine (((hpow_d.div_const p).mul hlog_d).add (hpow_d.div_const (p ^ 2))).const_mul x
      |>.congr_deriv ?_
    have hexp : p - 1 = 1 / α - 3 := by dsimp only [p]; field_simp; ring
    have hy_inv : y ^ p * y⁻¹ = y ^ (1 / α - 3) := by
      conv_rhs => rw [← hexp]
      rw [Real.rpow_sub hy0, Real.rpow_one, div_eq_mul_inv]
    rw [hexp]
    calc
      x * (((p * y ^ (1 / α - 3)) / p) * (Real.log x - Real.log y) +
          (y ^ p / p) * -y⁻¹ + (p * y ^ (1 / α - 3)) / p ^ 2)
        = x * (y ^ (1 / α - 3) * (Real.log x - Real.log y) -
            (y ^ p * y⁻¹) / p + y ^ (1 / α - 3) / p) := by
          rw [mul_div_cancel_left₀ _ hp_ne, sq p, mul_div_mul_left _ _ hp_ne]; ring
      _ = x * y ^ (1 / α - 3) * (Real.log x - Real.log y) := by rw [hy_inv]; ring
  have hcont : ContinuousOn (fun y : ℝ ↦ x * y ^ (1 / α - 3) * (Real.log x - Real.log y))
      (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]
    exact (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ by
      rw [Set.mem_Icc] at hy; exact Or.inl (lt_of_lt_of_le zero_lt_one hy.1).ne')).mul
      (continuousOn_const.sub (Real.continuousOn_log.mono fun y hy ↦ by
        rw [Set.mem_Icc] at hy; exact (lt_of_lt_of_le zero_lt_one hy.1).ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  simp only [sub_self, mul_zero, Real.log_one, sub_zero, Real.one_rpow, zero_add]
  have hx_mul : x * x ^ p = x ^ (1 / α - 1) := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]; congr 1; dsimp only [p]; field_simp; ring
  have hc1 : 1 / p = α / (1 - 2 * α) := by dsimp only [p]; field_simp
  have hc2 : 1 / p ^ 2 = α ^ 2 / (1 - 2 * α) ^ 2 := by dsimp only [p]; field_simp
  calc
    x * (x ^ p / p ^ 2) - x * (1 / p * Real.log x + 1 / p ^ 2)
      = (1 / p ^ 2) * (x * x ^ p - x) - (1 / p) * (x * Real.log x) := by ring
    _ = (α ^ 2 / (1 - 2 * α) ^ 2) * (x ^ (1 / α - 1) - x) -
          (α / (1 - 2 * α)) * (x * Real.log x) := by rw [hx_mul, hc1, hc2]

/-- Exact inner `y`-integral for the regime `0 < α < 1 / 2 < β ≤ 1` (`1 ≤ x`). -/
theorem integral_dreic_lt_half_gt_half {α x : ℝ} (hα0 : 0 < α) (hαh : α < 1 / 2) (hx : 1 ≤ x) :
    (∫ y in (1 : ℝ)..x, x * y ^ (1 / α - 3)) =
      (α / (1 - 2 * α)) * (x ^ (1 / α - 1) - x) := by
  have hx0 : 0 < x := by linarith
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have hr : -1 < 1 / α - 3 := by
    have : 2 < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
    linarith
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr), Real.one_rpow]
  have hexp : 1 / α - 3 + 1 = (1 - 2 * α) / α := by field_simp; ring
  rw [hexp, mul_div_assoc', mul_sub, mul_one]
  nth_rw 1 [← Real.rpow_one x]
  rw [← Real.rpow_add hx0]
  have hexp2 : 1 + (1 - 2 * α) / α = 1 / α - 1 := by field_simp; ring
  rw [hexp2]
  field_simp

/-- Exact inner `y`-integral for the regime `α = 1 / 2 < β ≤ 1` (`1 ≤ x`). -/
theorem integral_dreic_half_gt {x : ℝ} (hx : 1 ≤ x) :
    (∫ y in (1 : ℝ)..x, x * (Real.log y * y⁻¹)) = (1 / 2 : ℝ) * x * Real.log x ^ 2 := by
  rw [intervalIntegral.integral_const_mul]
  have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t ^ 2) (Real.log y * y⁻¹) y := by
    intro y hy
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le zero_lt_one hy.1).ne'
    convert ((Real.hasDerivAt_log hy0).pow 2).const_mul (1 / 2 : ℝ) using 1
    ring
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.log y * y⁻¹) (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]
    exact (Real.continuousOn_log.mono fun y hy ↦ by
        rw [Set.mem_Icc] at hy; exact (lt_of_lt_of_le zero_lt_one hy.1).ne').mul
      (continuousOn_inv₀.mono fun y hy ↦ by
        rw [Set.mem_Icc] at hy; exact (lt_of_lt_of_le zero_lt_one hy.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero]
  ring

/-- Exact inner `y`-integral for the regime `1 / 2 < α ≤ β ≤ 1` (`1 ≤ x`). -/
theorem integral_dreic_gt_half {x : ℝ} (hx : 1 ≤ x) :
    (∫ y in (1 : ℝ)..x, x * y⁻¹) = x * Real.log x := by
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith), div_one]

/-! ### 3. Global continuous volume upper bound for `0 < α ≤ β ≤ 1` -/

private lemma inner_kernelBasis_eq_and_le {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      (∫ y in (1 : ℝ)..x, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹) ≤
        C * (completeTailWeight α β x / x) := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  rcases lt_trichotomy α (1 / 2) with hα_lt | rfl | hα_gt
  · rcases hαβ.lt_or_eq with hlt | rfl
    · have hexp_lt : (1 / α - 1) > 1 := by
        have : 2 < 1 / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
      rcases lt_trichotomy β (1 / 2) with hβ_lt | rfl | hβ_gt
      · refine ⟨α * β / (β - α), div_pos (mul_pos hα0 hβ0) (sub_pos.mpr hlt), fun x hx ↦ ?_⟩
        have hx0 : 0 < x := by linarith
        have heq : (∫ y in (1 : ℝ)..x, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹) =
            ∫ y in (1 : ℝ)..x, x ^ ((1 - β) / β) * y ^ (1 / α - 1 / β - 1) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
          have hy0 : 0 < y := by linarith [hy.1]
          rw [cesaroKernelBasis_def, cesaroKernelBasis_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h, ite_eq_left_iff.mpr fun h ↦ absurd hβ_lt h,
            Real.div_rpow hx0.le hy0.le, show 1 / β - 1 = (1 - β) / β by field_simp [hβ0.ne']]
          have hy_comb : y ^ (1 / α - 1) * (y ^ ((1 - β) / β))⁻¹ * y⁻¹ =
              y ^ (1 / α - 1 / β - 1) := by
            rw [← Real.rpow_neg hy0.le, ← Real.rpow_neg_one y, ← Real.rpow_add hy0,
              ← Real.rpow_add hy0]
            congr 1; field_simp [hα0.ne', hβ0.ne']; ring
          calc y ^ (1 / α - 1) * (x ^ ((1 - β) / β) / y ^ ((1 - β) / β)) * y⁻¹
              = x ^ ((1 - β) / β) * (y ^ (1 / α - 1) * (y ^ ((1 - β) / β))⁻¹ * y⁻¹) := by
                rw [div_eq_mul_inv]; ring
            _ = x ^ ((1 - β) / β) * y ^ (1 / α - 1 / β - 1) := by rw [hy_comb]
        rw [heq, integral_dreic_lt_half_lt hα0 hlt hx, completeTailWeight_lt_half_of_lt hα_lt hlt,
          max_eq_left hx0.le, Real.rpow_sub hx0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hx0.le _))
          (div_nonneg (mul_nonneg hα0.le hβ0.le) (sub_nonneg.mpr hlt.le))
      · refine ⟨α ^ 2 / (1 - 2 * α) ^ 2, div_pos (sq_pos_of_pos hα0)
          (sq_pos_of_pos (by linarith)), fun x hx ↦ ?_⟩
        have hx0 : 0 < x := by linarith
        have heq : (∫ y in (1 : ℝ)..x, cesaroKernelBasis α y *
              cesaroKernelBasis (1 / 2) (x / y) * y⁻¹) =
            ∫ y in (1 : ℝ)..x, x * y ^ (1 / α - 3) * (Real.log x - Real.log y) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
          have hy0 : 0 < y := by linarith [hy.1]
          rw [cesaroKernelBasis_def, cesaroKernelBasis_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Real.log_div hx0.ne' hy0.ne']
          have hy_comb : y ^ (1 / α - 1) * y⁻¹ * y⁻¹ = y ^ (1 / α - 3) := by
            rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; ring
          calc y ^ (1 / α - 1) * (x / y * (Real.log x - Real.log y)) * y⁻¹
              = x * (y ^ (1 / α - 1) * y⁻¹ * y⁻¹) * (Real.log x - Real.log y) := by
                rw [div_eq_mul_inv]; ring
            _ = x * y ^ (1 / α - 3) * (Real.log x - Real.log y) := by rw [hy_comb]
        rw [heq, integral_dreic_lt_half_eq_half hα0 hα_lt hx,
          completeTailWeight_lt_half_of_lt hα_lt hlt, max_eq_left hx0.le,
          Real.rpow_sub hx0, Real.rpow_one]
        have hsub1 : (α / (1 - 2 * α)) * (x * Real.log x) ≥ 0 :=
          mul_nonneg (div_nonneg hα0.le (by linarith)) (mul_nonneg hx0.le (Real.log_nonneg hx))
        have hsub2 : α ^ 2 / (1 - 2 * α) ^ 2 * (x ^ (1 / α) / x - x) ≤
            α ^ 2 / (1 - 2 * α) ^ 2 * (x ^ (1 / α) / x) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ hx0.le) (by positivity)
        linarith
      · refine ⟨α / (1 - 2 * α), div_pos hα0 (by linarith), fun x hx ↦ ?_⟩
        have hx0 : 0 < x := by linarith
        have heq : (∫ y in (1 : ℝ)..x, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹) =
            ∫ y in (1 : ℝ)..x, x * y ^ (1 / α - 3) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
          have hy0 : 0 < y := by linarith [hy.1]
          rw [cesaroKernelBasis_def, cesaroKernelBasis_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ_gt.le),
            ite_eq_right_iff.mpr fun h ↦ absurd h hβ_gt.ne']
          have hy_comb : y ^ (1 / α - 1) * y⁻¹ * y⁻¹ = y ^ (1 / α - 3) := by
            rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; ring
          calc y ^ (1 / α - 1) * (x / y) * y⁻¹
              = x * (y ^ (1 / α - 1) * y⁻¹ * y⁻¹) := by rw [div_eq_mul_inv]; ring
            _ = x * y ^ (1 / α - 3) := by rw [hy_comb]
        rw [heq, integral_dreic_lt_half_gt_half hα0 hα_lt hx,
          completeTailWeight_lt_half_of_lt hα_lt hlt, max_eq_left hx0.le,
          Real.rpow_sub hx0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hx0.le) (div_nonneg hα0.le (by linarith))
    · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := by linarith
      have heq : (∫ y in (1 : ℝ)..x, cesaroKernelBasis α y * cesaroKernelBasis α (x / y) * y⁻¹) =
          ∫ y in (1 : ℝ)..x, x ^ ((1 - α) / α) * y⁻¹ := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
        have hy0 : 0 < y := by linarith [hy.1]
        rw [cesaroKernelBasis_def, cesaroKernelBasis_def,
          ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h,
          ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h,
          Real.div_rpow hx0.le hy0.le, show 1 / α - 1 = (1 - α) / α by field_simp [hα0.ne'],
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy0 _).ne']
      rw [heq, integral_dreic_lt_half_eq hx, completeTailWeight_lt_half_of_eq hα_lt,
        max_eq_left hx0.le, one_mul, show (1 - α) / α = 1 / α - 1 by field_simp [hα0.ne'],
        Real.rpow_sub hx0, Real.rpow_one, mul_div_right_comm, cesaroLogPlus_def]
      exact mul_le_mul_of_nonneg_left (le_max_left (Real.log x) 1) (by positivity)
  · rcases hαβ.eq_or_lt with rfl | hβ_gt
    · refine ⟨1 / 6, by norm_num, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := by linarith
      have heq : (∫ y in (1 : ℝ)..x, cesaroKernelBasis (1 / 2) y *
            cesaroKernelBasis (1 / 2) (x / y) * y⁻¹) =
          ∫ y in (1 : ℝ)..x,
            ((1 / 2 : ℝ) * x * Real.log x ^ 2 * y⁻¹ - x * Real.log y ^ 2 * y⁻¹) := by
        have hstep1 : (∫ y in (1 : ℝ)..x, cesaroKernelBasis (1 / 2) y *
              cesaroKernelBasis (1 / 2) (x / y) * y⁻¹) =
            ∫ y in (1 : ℝ)..x, ((1 / 2 : ℝ) * x * Real.log x ^ 2 * y⁻¹ -
              (1 / 2 : ℝ) * x * Real.log y ^ 2 * y⁻¹ -
              (1 / 2 : ℝ) * x * Real.log (x / y) ^ 2 * y⁻¹) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
          have hy0 : 0 < y := by linarith [hy.1]
          rw [cesaroKernelBasis_def, cesaroKernelBasis_def]
          simp only [lt_irrefl, ↓reduceIte]
          have hid := log_mul_log_div_eq_half_sq_sub hx0 hy0
          calc y * Real.log y * (x / y * Real.log (x / y)) * y⁻¹
              = x * (Real.log y * Real.log (x / y)) * y⁻¹ := by field_simp [hy0.ne']
            _ = x * ((Real.log x ^ 2 - Real.log y ^ 2 - Real.log (x / y) ^ 2) / 2) * y⁻¹ := by
                rw [hid]
            _ = (1 / 2 : ℝ) * x * Real.log x ^ 2 * y⁻¹ -
                (1 / 2 : ℝ) * x * Real.log y ^ 2 * y⁻¹ -
                (1 / 2 : ℝ) * x * Real.log (x / y) ^ 2 * y⁻¹ := by ring
        have hsym : (∫ y in (1 : ℝ)..x, Real.log (x / y) ^ 2 * y⁻¹) =
            ∫ y in (1 : ℝ)..x, Real.log y ^ 2 * y⁻¹ := by
          have hd1 : ∀ y ∈ Set.uIcc (1 : ℝ) x,
              HasDerivAt (fun t : ℝ ↦ -((1 / 3 : ℝ) * Real.log (x / t) ^ 3))
                (Real.log (x / y) ^ 2 * y⁻¹) y := by
            intro y hy; rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
            have hy0 : y ≠ 0 := (by linarith [hy.1] : 0 < y).ne'
            have hlog_eq : (fun t : ℝ ↦ Real.log (x / t)) =ᶠ[𝓝 y] fun t ↦ Real.log x - Real.log t :=
              Filter.eventually_of_mem (isOpen_ne.mem_nhds hy0) fun t ht ↦ Real.log_div hx0.ne' ht
            have hlog_d : HasDerivAt (fun t : ℝ ↦ Real.log (x / t)) (-y⁻¹) y := by
              refine ((hasDerivAt_const y (Real.log x)).sub
                (Real.hasDerivAt_log hy0)).congr_of_eventuallyEq hlog_eq |>.congr_deriv (by ring)
            convert ((hlog_d.pow 3).const_mul (1 / 3 : ℝ)).neg using 1; ring
          have hd2 : ∀ y ∈ Set.uIcc (1 : ℝ) x,
              HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * Real.log t ^ 3)
                (Real.log y ^ 2 * y⁻¹) y := by
            intro y hy; rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
            have hy0 : y ≠ 0 := (by linarith [hy.1] : 0 < y).ne'
            convert ((Real.hasDerivAt_log hy0).pow 3).const_mul (1 / 3 : ℝ) using 1; ring
          have hc1 : ContinuousOn (fun y : ℝ ↦ Real.log (x / y) ^ 2 * y⁻¹) (Set.uIcc 1 x) := by
            rw [Set.uIcc_of_le hx]
            refine ((Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id fun y hy ↦
              (by linarith [hy.1] : 0 < y).ne') fun y hy ↦
                div_ne_zero hx0.ne' (by linarith [hy.1] : 0 < y).ne').pow 2).mul
              (continuousOn_inv₀.mono fun y hy ↦ (by linarith [hy.1] : 0 < y).ne')
          have hc2 : ContinuousOn (fun y : ℝ ↦ Real.log y ^ 2 * y⁻¹) (Set.uIcc 1 x) := by
            rw [Set.uIcc_of_le hx]
            refine ((Real.continuousOn_log.mono fun y hy ↦ (by linarith [hy.1] : 0 < y).ne').pow
              2).mul (continuousOn_inv₀.mono fun y hy ↦ (by linarith [hy.1] : 0 < y).ne')
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hc2.intervalIntegrable,
            div_self hx0.ne', div_one, Real.log_one]
          ring
        have hca : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℝ) * x * Real.log x ^ 2 * y⁻¹)
            volume 1 x := by
          refine (ContinuousOn.intervalIntegrable ?_)
          rw [Set.uIcc_of_le hx]
          exact continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦
            (by linarith [hy.1] : 0 < y).ne')
        have hcb : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℝ) * x * Real.log y ^ 2 * y⁻¹)
            volume 1 x := by
          refine (ContinuousOn.intervalIntegrable ?_)
          rw [Set.uIcc_of_le hx]
          exact (continuousOn_const.mul ((Real.continuousOn_log.mono fun y hy ↦
            (by linarith [hy.1] : 0 < y).ne').pow 2)).mul
            (continuousOn_inv₀.mono fun y hy ↦ (by linarith [hy.1] : 0 < y).ne')
        have hcc : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℝ) * x * Real.log (x / y) ^ 2 * y⁻¹)
            volume 1 x := by
          refine (ContinuousOn.intervalIntegrable ?_)
          rw [Set.uIcc_of_le hx]
          exact (continuousOn_const.mul ((Real.continuousOn_log.comp
            (continuousOn_const.div continuousOn_id fun y hy ↦
              (by linarith [hy.1] : 0 < y).ne') fun y hy ↦
                div_ne_zero hx0.ne' (by linarith [hy.1] : 0 < y).ne').pow 2)).mul
            (continuousOn_inv₀.mono fun y hy ↦ (by linarith [hy.1] : 0 < y).ne')
        have hcd : IntervalIntegrable (fun y : ℝ ↦ x * Real.log y ^ 2 * y⁻¹) volume 1 x := by
          simpa only [mul_assoc] using hcb.const_mul 2 |> fun h ↦ h.congr fun y _ ↦ by ring
        rw [hstep1, intervalIntegral.integral_sub (hca.sub hcb) hcc,
          intervalIntegral.integral_sub hca hcb, intervalIntegral.integral_sub hca hcd]
        have he1 : (∫ y in (1 : ℝ)..x, (1 / 2 : ℝ) * x * Real.log (x / y) ^ 2 * y⁻¹) =
            ((1 / 2 : ℝ) * x) * ∫ y in (1 : ℝ)..x, Real.log (x / y) ^ 2 * y⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        have he2 : (∫ y in (1 : ℝ)..x, (1 / 2 : ℝ) * x * Real.log y ^ 2 * y⁻¹) =
            ((1 / 2 : ℝ) * x) * ∫ y in (1 : ℝ)..x, Real.log y ^ 2 * y⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        have he3 : (∫ y in (1 : ℝ)..x, x * Real.log y ^ 2 * y⁻¹) =
            x * ∫ y in (1 : ℝ)..x, Real.log y ^ 2 * y⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [he1, hsym, he2, he3]; ring
      rw [heq, integral_dreic_half_half hx, completeTailWeight_half_half, max_eq_left hx0.le,
        sq x, mul_div_right_comm, mul_div_cancel_left₀ _ hx0.ne']
      have hlog3 : Real.log x ^ 3 ≤ cesaroLogPlus x ^ 3 :=
        pow_le_pow_left₀ (Real.log_nonneg hx) (by rw [cesaroLogPlus_def]; exact le_max_left _ _) 3
      calc (1 / 6 : ℝ) * x * Real.log x ^ 3
          = (1 / 6 : ℝ) * (x * Real.log x ^ 3) := by ring
        _ ≤ (1 / 6 : ℝ) * (x * cesaroLogPlus x ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog3 hx0.le) (by norm_num)
    · refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := by linarith
      have heq : (∫ y in (1 : ℝ)..x, cesaroKernelBasis (1 / 2) y *
            cesaroKernelBasis β (x / y) * y⁻¹) =
          ∫ y in (1 : ℝ)..x, x * (Real.log y * y⁻¹) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
        have hy0 : 0 < y := by linarith [hy.1]
        rw [cesaroKernelBasis_def, cesaroKernelBasis_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ_gt.le),
          ite_eq_right_iff.mpr fun h ↦ absurd h hβ_gt.ne']
        field_simp [hy0.ne']
      rw [heq, integral_dreic_half_gt hx, completeTailWeight_half_gt hβ_gt, max_eq_left hx0.le,
        sq x, mul_div_right_comm, mul_div_cancel_left₀ _ hx0.ne']
      have hlog2 : Real.log x ^ 2 ≤ cesaroLogPlus x ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg hx) (by rw [cesaroLogPlus_def]; exact le_max_left _ _) 2
      calc (1 / 2 : ℝ) * x * Real.log x ^ 2
          = (1 / 2 : ℝ) * (x * Real.log x ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * (x * cesaroLogPlus x ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 hx0.le) (by norm_num)
  · have hβ_gt : 1 / 2 < β := lt_of_lt_of_le hα_gt hαβ
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    have heq : (∫ y in (1 : ℝ)..x, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹) =
        ∫ y in (1 : ℝ)..x, x * y⁻¹ := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
      have hy0 : 0 < y := by linarith [hy.1]
      rw [cesaroKernelBasis_def, cesaroKernelBasis_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα_gt.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h hα_gt.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ_gt.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h hβ_gt.ne']
      field_simp [hy0.ne']
    rw [heq, integral_dreic_gt_half hx, completeTailWeight_gt_half hα_gt, max_eq_left hx0.le,
      sq x, mul_div_right_comm, mul_div_cancel_left₀ _ hx0.ne', one_mul, cesaroLogPlus_def]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hx0.le

/-- Global upper bound for `continuousQuadVolume α β T` in terms of `completeTailWeight α β T`
across all `0 < α ≤ β ≤ 1` and all `T ≥ 0`. -/
theorem continuousQuadVolume_le_completeTailWeight {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ T : ℝ, 0 ≤ T →
      continuousQuadVolume α β T ≤ C * completeTailWeight α β T := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  obtain ⟨_, c₂α, hc₁α, hcα12, hup_α, _⟩ := exists_pos_cesaroUnitFactor_bounds hα0 (hαβ.trans hβ1)
  obtain ⟨_, c₂β, hc₁β, hcβ12, hup_β, _⟩ := exists_pos_cesaroUnitFactor_bounds hβ0 hβ1
  have hc₂α : 0 < c₂α := lt_of_lt_of_le hc₁α hcα12
  have hc₂β : 0 < c₂β := lt_of_lt_of_le hc₁β hcβ12
  obtain ⟨C₀, hC₀, hinner⟩ := inner_kernelBasis_eq_and_le hα0 hαβ hβ1
  refine ⟨c₂α * c₂β * C₀, by positivity, fun T hT ↦ ?_⟩
  rcases le_or_gt T 1 with hT1 | hT1
  · rw [continuousQuadVolume_eq_zero_of_le_one hα0 (hαβ.trans hβ1) hβ0 hβ1 hT1]
    exact mul_nonneg (by positivity) (completeTailWeight_nonneg α β T)
  · rw [continuousQuadVolume_eq_unitFactor_integral hα0 hαβ hβ1 hT1.le]
    let B : ℝ → ℝ → ℝ := fun z w ↦ cesaroKernelBasis α (max z 1) * cesaroKernelBasis β (max w 1)
    have hB_cont : Continuous B.uncurry :=
      ((continuous_cesaroKernelBasis_max α).comp continuous_fst).mul
        ((continuous_cesaroKernelBasis_max β).comp continuous_snd)
    have hU_cont : Continuous (fun p : ℝ × ℝ ↦
        cesaroUnitFactor α (max p.1 1) * cesaroUnitFactor β (max p.2 1)) :=
      ((continuous_cesaroUnitFactor_max hα0).comp continuous_fst).mul
        ((continuous_cesaroUnitFactor_max hβ0).comp continuous_snd)
    have hstep1 : (∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z),
        cesaroUnitFactor α z * cesaroUnitFactor β w) ≤
        c₂α * c₂β * ∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z), B z w := by
      rw [← intervalIntegral.integral_const_mul]
      have hint_lhs : IntervalIntegrable (fun z ↦ ∫ w in (1 : ℝ)..(T / z),
          cesaroUnitFactor α z * cesaroUnitFactor β w) volume 1 T := by
        refine (ContinuousOn.intervalIntegrable ?_)
        have hcont_z : ContinuousOn (fun z : ℝ ↦ ∫ w in (1 : ℝ)..(T / z),
            cesaroUnitFactor α (max z 1) * cesaroUnitFactor β (max w 1)) (Set.uIcc 1 T) := by
          rw [Set.uIcc_of_le hT1.le]
          have hmul_eq : ∀ z : ℝ, (∫ w in (1 : ℝ)..(T / z),
              cesaroUnitFactor α (max z 1) * cesaroUnitFactor β (max w 1)) =
              cesaroUnitFactor α (max z 1) *
                ∫ w in (1 : ℝ)..(T / z), cesaroUnitFactor β (max w 1) := fun z ↦
            intervalIntegral.integral_const_mul _ _
          simp_rw [hmul_eq]
          refine (continuous_cesaroUnitFactor_max hα0).continuousOn.mul ?_
          have hprim := intervalIntegral.continuous_primitive (μ := volume)
            (fun a b ↦ (continuous_cesaroUnitFactor_max hβ0).intervalIntegrable a b) 1
          exact hprim.continuousOn.comp (continuousOn_const.div continuousOn_id fun z hz ↦
            (by linarith [hz.1] : 0 < z).ne') fun _ _ ↦ Set.mem_univ _
        refine hcont_z.congr fun z hz ↦ ?_
        rw [Set.uIcc_of_le hT1.le, Set.mem_Icc] at hz
        have hTz : 1 ≤ T / z := (one_le_div (by linarith [hz.1])).mpr hz.2
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [Set.uIcc_of_le hTz, Set.mem_Icc] at hw
        rw [max_eq_left hz.1, max_eq_left hw.1]
      have hint_rhs : IntervalIntegrable (fun z ↦ c₂α * c₂β *
          ∫ w in (1 : ℝ)..(T / z), B z w) volume 1 T := by
        refine IntervalIntegrable.const_mul (ContinuousOn.intervalIntegrable ?_) _
        rw [Set.uIcc_of_le hT1.le]
        have hmul_eq : ∀ z : ℝ, (∫ w in (1 : ℝ)..(T / z), B z w) =
            cesaroKernelBasis α (max z 1) *
              ∫ w in (1 : ℝ)..(T / z), cesaroKernelBasis β (max w 1) := fun z ↦
          intervalIntegral.integral_const_mul _ _
        simp_rw [hmul_eq]
        refine (continuous_cesaroKernelBasis_max α).continuousOn.mul ?_
        have hprim := intervalIntegral.continuous_primitive (μ := volume)
          (fun a b ↦ (continuous_cesaroKernelBasis_max β).intervalIntegrable a b) 1
        exact hprim.continuousOn.comp (continuousOn_const.div continuousOn_id fun z hz ↦
          (by linarith [hz.1] : 0 < z).ne') fun _ _ ↦ Set.mem_univ _
      refine intervalIntegral.integral_mono_on hT1.le hint_lhs hint_rhs fun z hz ↦ ?_
      have hTz : 1 ≤ T / z := (one_le_div (by linarith [hz.1])).mpr hz.2
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hTz ?_ ?_ fun w hw ↦ ?_
      · exact ((continuous_const.mul (continuous_cesaroUnitFactor_max hβ0)).intervalIntegrable
          1 (T / z)).congr fun w hw ↦ by
            rw [Set.uIoc_of_le hTz] at hw; dsimp; rw [max_eq_left hw.1.le]
      · exact (continuous_const.mul ((continuous_const.mul
          (continuous_cesaroKernelBasis_max β)))).intervalIntegrable 1 (T / z)
      · dsimp only [B]; rw [max_eq_left hz.1, max_eq_left hw.1]
        exact (mul_le_mul (hup_α z hz.1) (hup_β w hw.1) (cesaroUnitFactor_nonneg hβ0 hw.1)
          (mul_nonneg hc₂α.le (cesaroKernelBasis_nonneg α hz.1))).trans_eq (by ring)
    have hB_bdd : ∀ z w, 1 < z → 1 < w → z * w < T →
        |B z w| ≤ cesaroKernelBasis α T * cesaroKernelBasis β T := fun z w hz1 hw1 hzw ↦ by
      have hzT : z ≤ T := by nlinarith
      have hwT : w ≤ T := by nlinarith
      dsimp only [B]; rw [max_eq_left hz1.le, max_eq_left hw1.le,
        abs_of_nonneg (mul_nonneg (cesaroKernelBasis_nonneg α hz1.le)
          (cesaroKernelBasis_nonneg β hw1.le))]
      exact mul_le_mul (cesaroKernelBasis_mono hα0 hz1.le hT1.le hzT)
        (cesaroKernelBasis_mono hβ0 hw1.le hT1.le hwT)
        (cesaroKernelBasis_nonneg β hw1.le) (cesaroKernelBasis_nonneg α hT1.le)
    have hcov := integral_Icc_div_eq_integral_Icc_Icc hT1.le hB_cont.measurable
      (mul_nonneg (cesaroKernelBasis_nonneg α hT1.le) (cesaroKernelBasis_nonneg β hT1.le)) hB_bdd
    have hstep2 : (∫ x in (1 : ℝ)..T, ∫ y in (1 : ℝ)..x, B y (x / y) * y⁻¹) ≤
        C₀ * completeTailWeight α β T := by
      let g₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Ioc 1 x, B y (x / y) * y⁻¹
      have hg_eq : ∀ x : ℝ, 1 ≤ x → (∫ y in (1 : ℝ)..x, B y (x / y) * y⁻¹) =
          ∫ y in (1 : ℝ)..x, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹ :=
        fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hx, Set.mem_Icc] at hy
          dsimp only [B]; rw [max_eq_left hy.1, max_eq_left ((one_le_div (by linarith)).mpr hy.2)]
      have hg_nn : ∀ x : ℝ, 1 ≤ x → 0 ≤ ∫ y in (1 : ℝ)..x, B y (x / y) * y⁻¹ := fun x hx ↦
        intervalIntegral.integral_nonneg hx fun y hy ↦
          mul_nonneg (mul_nonneg (cesaroKernelBasis_nonneg α (le_max_right _ _))
            (cesaroKernelBasis_nonneg β (le_max_right _ _))) (inv_nonneg.mpr (by linarith [hy.1]))
      have hint_lhs : IntervalIntegrable
          (fun x : ℝ ↦ ∫ y in (1 : ℝ)..x, B y (x / y) * y⁻¹) volume 1 T := by
        refine MeasureTheory.IntegrableOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hT1.le]
        let H : ℝ × ℝ → ℝ :=
          ({q : ℝ × ℝ | 1 < q.2 ∧ q.2 ≤ q.1}).indicator fun q ↦ B q.2 (q.1 / q.2) * q.2⁻¹
        have hH_meas : Measurable H :=
          (((hB_cont.measurable.comp (measurable_snd.prodMk
            (measurable_fst.div measurable_snd))).mul measurable_snd.inv).indicator
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst)))
        have hH_eq : g₀ = fun x : ℝ ↦ ∫ y, H (x, y) := funext fun x ↦ by
          dsimp only [g₀]; rw [← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only [H]
          by_cases hy : y ∈ Set.Ioc 1 x
          · rw [Set.indicator_of_mem hy,
              Set.indicator_of_mem (show (x, y) ∈ {q : ℝ × ℝ | 1 < q.2 ∧ q.2 ≤ q.1} from hy)]
          · rw [Set.indicator_of_notMem hy,
              Set.indicator_of_notMem (show (x, y) ∉ {q : ℝ × ℝ | 1 < q.2 ∧ q.2 ≤ q.1} from hy)]
        have hinner_m : Measurable g₀ := by
          rw [hH_eq]; exact hH_meas.stronglyMeasurable.integral_prod_right'.measurable
        refine (IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          hinner_m.aestronglyMeasurable (C₀ * completeTailWeight α β T) ?_).congr_fun
          (fun x hx ↦ (intervalIntegral.integral_of_le hx.1).symm) measurableSet_Icc
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have hg₀_x : g₀ x = ∫ y in (1 : ℝ)..x, B y (x / y) * y⁻¹ :=
          (intervalIntegral.integral_of_le hx.1).symm
        rw [Real.norm_of_nonneg (hg₀_x ▸ hg_nn x hx.1), hg₀_x, hg_eq x hx.1]
        exact (hinner x hx.1).trans (mul_le_mul_of_nonneg_left
          ((div_le_self (completeTailWeight_nonneg α β x) hx.1).trans
            (completeTailWeight_mono hα0 β (by linarith [hx.1] : (0 : ℝ) ≤ x) hT hx.2)) hC₀.le)
      let p : ℝ := if α < 1 / 2 then 1 / α else 2
      let q : ℕ := if α < 1 / 2 then (if α < β then 0 else 1)
        else if α = 1 / 2 then (if β = 1 / 2 then 3 else 2) else 1
      have hp2 : 2 ≤ p := by
        dsimp only [p]; split_ifs with hlt
        · exact (le_div_iff₀ hα0).mpr (by linarith)
        · exact le_rfl
      have hw_eq : ∀ u : ℝ, 0 ≤ u → completeTailWeight α β u = u ^ p * cesaroLogPlus u ^ q :=
        fun u hu ↦ by
          rw [completeTailWeight_apply, max_eq_left hu]; dsimp only [p, q]; split_ifs <;> simp
      have hint_rhs : IntervalIntegrable
          (fun x : ℝ ↦ (C₀ * cesaroLogPlus T ^ q) * x ^ (p - 1)) volume 1 T :=
        (continuousOn_const.mul (continuousOn_id.rpow_const
          fun _ _ ↦ Or.inr (by linarith))).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on hT1.le hint_lhs hint_rhs fun x hx ↦ by
        have hx0 : 0 < x := by linarith [hx.1]
        have hxp : x ^ p / x = x ^ (p - 1) := by rw [Real.rpow_sub hx0, Real.rpow_one]
        rw [hg_eq x hx.1]; refine (hinner x hx.1).trans ?_
        rw [hw_eq x hx0.le, mul_div_right_comm, hxp]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (cesaroLogPlus_nonneg x)
            (cesaroLogPlus_le_cesaroLogPlus hx0.le hx.2) q) (Real.rpow_nonneg hx0.le _))
          hC₀.le).trans_eq (by ring)
      refine hmono.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        show p - 1 + 1 = p by ring, Real.one_rpow, hw_eq T hT]
      have hdiv_le : (T ^ p - 1) / p ≤ T ^ p :=
        (div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.rpow_nonneg hT p])
      exact (mul_le_mul_of_nonneg_left hdiv_le
        (mul_nonneg hC₀.le (pow_nonneg (cesaroLogPlus_nonneg T) q))).trans_eq (by ring)
    calc (∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z), cesaroUnitFactor α z * cesaroUnitFactor β w)
        ≤ c₂α * c₂β * ∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z), B z w := hstep1
      _ = c₂α * c₂β * ∫ x in (1 : ℝ)..T, ∫ y in (1 : ℝ)..x, B y (x / y) * y⁻¹ := by rw [hcov]
      _ ≤ c₂α * c₂β * (C₀ * completeTailWeight α β T) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = c₂α * c₂β * C₀ * completeTailWeight α β T := by ring

end Papers.arxiv_0904_0538
