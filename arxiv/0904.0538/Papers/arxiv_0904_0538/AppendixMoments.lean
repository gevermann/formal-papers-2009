module

public import Papers.arxiv_0904_0538.AppendixLattice
public import Papers.arxiv_0904_0538.CesaroMeans
public import Papers.arxiv_0904_0538.Symmetrization

import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_0904_0538.OneDimMoments

/-!
# Two-Dimensional Complete-Convergence Moment Conditions and Tail Series Equivalences

Piecewise five-regime two-dimensional complete-convergence moment predicate `HasCompleteMoment2D`,
centering and symmetrization invariance, the Appendix lattice tail-series characterization `(A.6)`
(`\label{dreid}`), the Cesàro-to-power tail equivalence `(2.3)` (`\label{equiv}`), and two-parameter
Rosenthal squared-weight and truncated-$L^p$ series estimates for Allan Gut and Ulrich Stadtmüller,
*Cesàro summation for random fields* (`arXiv:0904.0538v1`, Sections 2, 4, and Appendix):

* **Five-regime 2D moment condition (`\label{thmc}`, `\label{dreid}`)**:
  `HasCompleteMoment2D`, `hasCompleteMoment2D_iff_integrable_completeTailWeight`,
  `integrable_sq_of_hasCompleteMoment2D`, `integrable_of_hasCompleteMoment2D`,
  `hasCompleteMoment2D_sub_const`, `hasCompleteMoment2D_of_symmDiff`.
* **Power-weighted 2D tail series equivalence (`(A.6)`, `\label{dreid}`)**:
  `summable_rpow_tail_2D_iff_hasCompleteMoment2D`.
* **Cesàro 2D tail series equivalence (`(2.3)`, `\label{equiv}`)**:
  `summable_cesaro_tail_2D_iff_rpow`, `summable_cesaro_tail_2D_iff_hasCompleteMoment2D`,
  `summable_cesaro_field_tail_2D_iff_hasCompleteMoment2D`.
* **2D Rosenthal series bounds for Theorem 4.1 sufficiency**:
  `cesaro_l2_weight_sum_2D_summable`, `rpow_trunc_lp_2D_bound`, `cesaro_trunc_lp_2D_bound`.

## Main declarations

* `Papers.«arxiv-0904.0538».HasCompleteMoment2D`,
  `Papers.«arxiv-0904.0538».hasCompleteMoment2D_iff_integrable_completeTailWeight`,
  `Papers.«arxiv-0904.0538».integrable_sq_of_hasCompleteMoment2D`,
  `Papers.«arxiv-0904.0538».integrable_of_hasCompleteMoment2D`,
  `Papers.«arxiv-0904.0538».hasCompleteMoment2D_sub_const`,
  `Papers.«arxiv-0904.0538».hasCompleteMoment2D_of_symmDiff`.
* `Papers.«arxiv-0904.0538».summable_rpow_tail_2D_iff_hasCompleteMoment2D`,
  `Papers.«arxiv-0904.0538».summable_cesaro_tail_2D_iff_rpow`,
  `Papers.«arxiv-0904.0538».summable_cesaro_tail_2D_iff_hasCompleteMoment2D`.
* `Papers.«arxiv-0904.0538».cesaro_l2_weight_sum_2D_summable`,
  `Papers.«arxiv-0904.0538».rpow_trunc_lp_2D_bound`,
  `Papers.«arxiv-0904.0538».cesaro_trunc_lp_2D_bound`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`):
* Section 2, eq. `(2.3)` (`\label{equiv}`): equivalence of Cesàro and power-weighted 2D tail sums.
* Section 4, Theorem 4.1 (`\label{thmc}`): five-regime moment conditions and Rosenthal series
  bounds (`cesaro_l2_weight_sum_2D_summable`, `cesaro_trunc_lp_2D_bound`,
  `cesaro_trunc_lp_2D_le_one_add_bound`).
* Appendix (`\label{app}`), eq. `(A.6)` (`\label{dreid}`): lattice tail-sum moment equivalence.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Five-regime 2D moment condition `HasCompleteMoment2D` and stability properties -/

/-- Piecewise five-regime 2D complete-convergence moment condition for `0 < α ≤ β ≤ 1`
(Theorem 4.1, `\label{thmc}`, and Appendix eq. `(A.6)`, `\label{dreid}`):
* `0 < α < 1 / 2`, `α < β ≤ 1`: `E[|X₀| ^ (1 / α)] < ∞`,
* `0 < α = β < 1 / 2`: `E[|X₀| ^ (1 / α) * log⁺ |X₀|] < ∞`,
* `α = β = 1 / 2`: `E[|X₀| ^ 2 * (log⁺ |X₀|) ^ 3] < ∞`,
* `α = 1 / 2 < β ≤ 1`: `E[|X₀| ^ 2 * (log⁺ |X₀|) ^ 2] < ∞`,
* `1 / 2 < α ≤ β ≤ 1`: `E[|X₀| ^ 2 * log⁺ |X₀|] < ∞`. -/
def HasCompleteMoment2D (α β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) : Prop :=
  if α < 1 / 2 then
    if α < β then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
    else Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P
  else if α = 1 / 2 then
    if β = 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 3) P
    else Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 2) P
  else Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P

/-- Definitional unfolding of `HasCompleteMoment2D`. -/
theorem hasCompleteMoment2D_def (α β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    HasCompleteMoment2D α β P X₀ =
      (if α < 1 / 2 then
        if α < β then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
        else Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P
      else if α = 1 / 2 then
        if β = 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 3) P
        else Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 2) P
      else Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P) := by
  rfl

/-- Biconditional unfolding of `HasCompleteMoment2D`. -/
@[simp, grind =]
theorem hasCompleteMoment2D_iff (α β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    HasCompleteMoment2D α β P X₀ ↔
      (if α < 1 / 2 then
        if α < β then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
        else Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P
      else if α = 1 / 2 then
        if β = 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 3) P
        else Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 2) P
      else Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P) :=
  Iff.rfl

/-- Regime 1 (`α < 1 / 2` and `α < β`): `Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P`. -/
theorem hasCompleteMoment2D_lt_half_of_lt {α β : ℝ} (hα : α < 1 / 2) (hαβ : α < β)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasCompleteMoment2D α β P X₀ ↔ Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P := by
  rw [hasCompleteMoment2D_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_left_iff.mpr fun h ↦ absurd hαβ h]

/-- Regime 2 (`α = β < 1 / 2`): `Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P`. -/
theorem hasCompleteMoment2D_lt_half_of_eq {α : ℝ} (hα : α < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasCompleteMoment2D α α P X₀ ↔
      Integrable (fun ω ↦ |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|) P := by
  rw [hasCompleteMoment2D_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]

/-- Regime 3 (`α = β = 1 / 2`): `Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 3) P`. -/
theorem hasCompleteMoment2D_half_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    HasCompleteMoment2D (1 / 2) (1 / 2) P X₀ ↔
      Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 3) P := by
  norm_num [hasCompleteMoment2D_def]

/-- Regime 4 (`α = 1 / 2 < β`): `Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 2) P`. -/
theorem hasCompleteMoment2D_half_gt {β : ℝ} (hβ : 1 / 2 < β)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasCompleteMoment2D (1 / 2) β P X₀ ↔
      Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 2) P := by
  rw [hasCompleteMoment2D_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hβ.ne']

/-- Regime 5 (`1 / 2 < α`): `Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P`. -/
theorem hasCompleteMoment2D_gt_half {α : ℝ} (hα : 1 / 2 < α) (β : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasCompleteMoment2D α β P X₀ ↔
      Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P := by
  rw [hasCompleteMoment2D_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne']

/-- Almost-everywhere congruence invariance of `HasCompleteMoment2D`. -/
theorem hasCompleteMoment2D_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} {X₀ X₀' : Ω → ℝ} (h : X₀ =ᵐ[P] X₀') :
    HasCompleteMoment2D α β P X₀ ↔ HasCompleteMoment2D α β P X₀' := by
  rw [hasCompleteMoment2D_def, hasCompleteMoment2D_def]
  split_ifs <;> exact integrable_congr (h.mono fun _ hx ↦ by simp [hx])

/-- Equivalence between `HasCompleteMoment2D α β P X₀` and integrability of
`ω ↦ completeTailWeight α β |X₀ ω|`. -/
theorem hasCompleteMoment2D_iff_integrable_completeTailWeight (α β : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasCompleteMoment2D α β P X₀ ↔
      Integrable (fun ω ↦ completeTailWeight α β |X₀ ω|) P := by
  have heq : ∀ ω, completeTailWeight α β |X₀ ω| =
      if α < 1 / 2 then
        if α < β then |X₀ ω| ^ (1 / α)
        else |X₀ ω| ^ (1 / α) * cesaroLogPlus |X₀ ω|
      else if α = 1 / 2 then
        if β = 1 / 2 then |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 3
        else |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| ^ 2
      else |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω| := fun ω ↦ by
    rw [completeTailWeight_apply, max_eq_left (abs_nonneg _)]
  simp_rw [heq, hasCompleteMoment2D_def]
  split_ifs <;> rfl

private lemma measurable_completeTailWeight_abs (α β : ℝ) :
    Measurable (fun x : ℝ ↦ completeTailWeight α β |x|) :=
  (measurable_completeTailWeight α β).comp continuous_abs.measurable

/-- Invariance of `HasCompleteMoment2D` under identical distribution. -/
theorem hasCompleteMoment2D_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {α β : ℝ} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (h : IdentDistrib X Y P Q) :
    HasCompleteMoment2D α β P X ↔ HasCompleteMoment2D α β Q Y := by
  rw [hasCompleteMoment2D_iff_integrable_completeTailWeight,
    hasCompleteMoment2D_iff_integrable_completeTailWeight]
  exact (h.comp (measurable_completeTailWeight_abs α β)).integrable_iff

private lemma completeTailWeight_abs_add_le {α : ℝ} (hα0 : 0 < α) (β x y : ℝ) :
    completeTailWeight α β |x + y| ≤
      max ((2 : ℝ) ^ (1 / α)) ((2 : ℝ) ^ 2) * (cesaroLogPlus 2 + 1) ^ 3 *
        (completeTailWeight α β |x| + completeTailWeight α β |y|) := by
  let m : ℝ := max |x| |y|
  have hm0 : 0 ≤ m := (abs_nonneg x).trans (le_max_left |x| |y|)
  have hle : |x + y| ≤ 2 * m := by
    linarith [abs_add_le x y, le_max_left |x| |y|, le_max_right |x| |y|]
  have h1 : completeTailWeight α β |x + y| ≤ completeTailWeight α β (2 * m) :=
    completeTailWeight_mono hα0 β (Set.mem_Ici.mpr (abs_nonneg _))
      (Set.mem_Ici.mpr (by positivity)) hle
  have h2 := completeTailWeight_mul_le α β (c := 2) (T := m) (by norm_num) hm0
  have h3 : completeTailWeight α β m ≤
      completeTailWeight α β |x| + completeTailWeight α β |y| := by
    rcases le_total |x| |y| with hxy | hxy
    · rw [show m = |y| from max_eq_right hxy]
      exact le_add_of_nonneg_left (completeTailWeight_nonneg α β |x|)
    · rw [show m = |x| from max_eq_left hxy]
      exact le_add_of_nonneg_right (completeTailWeight_nonneg α β |y|)
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3
    (mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
      (pow_nonneg (by linarith [cesaroLogPlus_nonneg 2]) 3)))

private lemma completeTailWeight_abs_mul_le {α : ℝ} (hα0 : 0 < α) (β c x : ℝ) :
    completeTailWeight α β |c * x| ≤
      max (max |c| 1 ^ (1 / α)) (max |c| 1 ^ 2) * (cesaroLogPlus (max |c| 1) + 1) ^ 3 *
        completeTailWeight α β |x| := by
  rw [abs_mul]
  let c' : ℝ := max |c| 1
  have hc'1 : 1 ≤ c' := le_max_right _ _
  have hle : |c| * |x| ≤ c' * |x| :=
    mul_le_mul_of_nonneg_right (le_max_left |c| 1) (abs_nonneg x)
  exact (completeTailWeight_mono hα0 β (Set.mem_Ici.mpr (by positivity))
    (Set.mem_Ici.mpr (by positivity)) hle).trans
    (completeTailWeight_mul_le α β hc'1 (abs_nonneg x))

/-- Stability of `HasCompleteMoment2D` under scalar multiplication (`0 < α`). -/
theorem hasCompleteMoment2D_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} (hα0 : 0 < α) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : HasCompleteMoment2D α β P X₀) (c : ℝ) :
    HasCompleteMoment2D α β P (fun ω ↦ c * X₀ ω) := by
  rw [hasCompleteMoment2D_iff_integrable_completeTailWeight] at hmom ⊢
  let K : ℝ := max (max |c| 1 ^ (1 / α)) (max |c| 1 ^ 2) * (cesaroLogPlus (max |c| 1) + 1) ^ 3
  refine (hmom.const_mul K).mono'
    ((measurable_completeTailWeight_abs α β).comp_aemeasurable
      (hX₀.const_mul c)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (completeTailWeight_nonneg α β _)]
  exact completeTailWeight_abs_mul_le hα0 β c (X₀ ω)

/-- Equivalence of `HasCompleteMoment2D` under nonzero scalar rescaling (`0 < α`, `c ≠ 0`). -/
theorem hasCompleteMoment2D_const_mul_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β c : ℝ} (hα0 : 0 < α) (hc : c ≠ 0) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P) :
    HasCompleteMoment2D α β P (fun ω ↦ c * X₀ ω) ↔ HasCompleteMoment2D α β P X₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasCompleteMoment2D_const_mul hα0 hX₀ h c⟩
  have hinv := hasCompleteMoment2D_const_mul hα0 (hX₀.const_mul c) h c⁻¹
  exact (hasCompleteMoment2D_congr_ae (.of_forall fun ω ↦ inv_mul_cancel_left₀ hc (X₀ ω))).mp hinv

private lemma sq_le_one_add_completeTailWeight {α : ℝ} (hα0 : 0 < α) (β t : ℝ) (ht : 0 ≤ t) :
    t ^ 2 ≤ 1 + completeTailWeight α β t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hsq : t ^ 2 ≤ 1 := by nlinarith
    linarith [completeTailWeight_nonneg α β t]
  · have hr : t ^ 2 ≤ t ^ (1 / α) ∨ 1 / 2 ≤ α := by
      rcases lt_or_ge α (1 / 2) with hlt | hge
      · left
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le ht1.le ((le_div_iff₀ hα0).mpr (by linarith))
      · exact Or.inr hge
    have hl : 1 ≤ cesaroLogPlus t := one_le_cesaroLogPlus t
    have hlo : t ^ 2 ≤ completeTailWeight α β t := by
      rw [completeTailWeight_apply, max_eq_left ht]
      split_ifs with hlt
      · rcases hr with hr2 | hge
        · exact hr2
        · linarith
      · rcases hr with hr2 | hge
        · exact hr2.trans (le_mul_of_one_le_right (by positivity) hl)
        · linarith
      · exact le_mul_of_one_le_right (sq_nonneg t) (one_le_pow₀ hl)
      · exact le_mul_of_one_le_right (sq_nonneg t) (one_le_pow₀ hl)
      · exact le_mul_of_one_le_right (sq_nonneg t) hl
    linarith

/-- On a finite measure space, `HasCompleteMoment2D α β P X₀` (`0 < α`) implies `L^2`
integrability `Integrable (fun ω ↦ |X₀ ω| ^ 2) P`. -/
theorem integrable_sq_of_hasCompleteMoment2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α β : ℝ} (hα0 : 0 < α) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : HasCompleteMoment2D α β P X₀) :
    Integrable (fun ω ↦ |X₀ ω| ^ 2) P := by
  rw [hasCompleteMoment2D_iff_integrable_completeTailWeight] at hmom
  refine ((integrable_const (1 : ℝ)).add hmom).mono'
    (((continuous_abs.pow 2).measurable.comp_aemeasurable hX₀).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  exact sq_le_one_add_completeTailWeight hα0 β |X₀ ω| (abs_nonneg _)

/-- On a finite measure space, `HasCompleteMoment2D α β P X₀` (`0 < α`) implies `L^1`
integrability `Integrable X₀ P`. -/
theorem integrable_of_hasCompleteMoment2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α β : ℝ} (hα0 : 0 < α) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : HasCompleteMoment2D α β P X₀) :
    Integrable X₀ P := by
  have hsq := integrable_sq_of_hasCompleteMoment2D hα0 hX₀ hmom
  exact integrable_of_integrable_abs_rpow (p := 2) (by norm_num) hX₀
    (by simpa only [Real.rpow_two] using hsq)

/-- Stability of `HasCompleteMoment2D` (`0 < α`) under centering by a constant on a finite measure
space. -/
theorem hasCompleteMoment2D_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α β : ℝ} (hα0 : 0 < α) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : HasCompleteMoment2D α β P X₀) (μ : ℝ) :
    HasCompleteMoment2D α β P (fun ω ↦ X₀ ω - μ) := by
  rw [hasCompleteMoment2D_iff_integrable_completeTailWeight] at hmom ⊢
  let K : ℝ := max ((2 : ℝ) ^ (1 / α)) ((2 : ℝ) ^ 2) * (cesaroLogPlus 2 + 1) ^ 3
  refine ((hmom.add (integrable_const (completeTailWeight α β |μ|))).const_mul K).mono'
    ((measurable_completeTailWeight_abs α β).comp_aemeasurable
      (hX₀.sub_const μ)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (completeTailWeight_nonneg α β _), Pi.add_apply]
  simpa only [sub_eq_add_neg, abs_neg] using completeTailWeight_abs_add_le hα0 β (X₀ ω) (-μ)

/-- Preservation of `HasCompleteMoment2D` (`0 < α`) under independent-copy symmetrization
`symmDiff X i₀` on `(Ω × Ω, P.prod P)`. -/
theorem hasCompleteMoment2D_symmDiff {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α β : ℝ} (hα0 : 0 < α) {X : ι → Ω → ℝ} {i₀ : ι}
    (hX₀ : AEMeasurable (X i₀) P) (hmom : HasCompleteMoment2D α β P (X i₀)) :
    HasCompleteMoment2D α β (P.prod P) (symmDiff X i₀) := by
  rw [hasCompleteMoment2D_iff_integrable_completeTailWeight] at hmom ⊢
  let K : ℝ := max ((2 : ℝ) ^ (1 / α)) ((2 : ℝ) ^ 2) * (cesaroLogPlus 2 + 1) ^ 3
  refine (((hmom.comp_fst P).add (hmom.comp_snd P)).const_mul K).mono'
    ((measurable_completeTailWeight_abs α β).comp_aemeasurable
      (aemeasurable_symmDiff hX₀)).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (completeTailWeight_nonneg α β _), Pi.add_apply, symmDiff_apply]
  simpa only [sub_eq_add_neg, abs_neg] using completeTailWeight_abs_add_le hα0 β (X i₀ q.1)
    (-X i₀ q.2)

/-- Fubini moment transfer from symmetrized differences: if `symmDiff X i₀` satisfies
`HasCompleteMoment2D α β (P.prod P) (symmDiff X i₀)` on a finite measure space (`0 < α`), then
`X i₀` satisfies `HasCompleteMoment2D α β P (X i₀)`. -/
theorem hasCompleteMoment2D_of_symmDiff {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α β : ℝ} (hα0 : 0 < α) {X : ι → Ω → ℝ} {i₀ : ι}
    (hX₀ : AEMeasurable (X i₀) P) (hmom : HasCompleteMoment2D α β (P.prod P) (symmDiff X i₀)) :
    HasCompleteMoment2D α β P (X i₀) := by
  rw [hasCompleteMoment2D_iff_integrable_completeTailWeight] at hmom ⊢
  exact integrable_of_integrable_symmDiff (f := fun x ↦ completeTailWeight α β |x|)
    (fun x ↦ completeTailWeight_nonneg α β |x|)
    (measurable_completeTailWeight_abs α β)
    (fun x y ↦ completeTailWeight_abs_add_le hα0 β x y)
    hX₀ (by simpa only [symmDiff_apply] using hmom)

/-- Fubini moment transfer from `symmDiff X i₀` to a reference variable `X₀` identically
distributed with `X i₀`. -/
theorem hasCompleteMoment2D_of_symmDiff_identDistrib {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α β : ℝ} (hα0 : 0 < α) {X : ι → Ω → ℝ} {X₀ : Ω → ℝ}
    (i₀ : ι) (hid : IdentDistrib (X i₀) X₀ P P)
    (hmom : HasCompleteMoment2D α β (P.prod P) (symmDiff X i₀)) :
    HasCompleteMoment2D α β P X₀ :=
  (hasCompleteMoment2D_identDistrib hid).mp
    (hasCompleteMoment2D_of_symmDiff hα0 hid.aemeasurable_fst hmom)

/-! ### 2. Power-weighted 2D tail series equivalence `(A.6)` (`\label{dreid}`) -/

private lemma summable_iff_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Summable f ↔ (∑' i, ENNReal.ofReal (f i)) ≠ ⊤ := by
  refine ⟨fun h ↦ h.tsum_ofReal_ne_top, fun hne ↦ ?_⟩
  have h := ENNReal.summable_toReal hne
  simpa only [ENNReal.toReal_ofReal (hf _)] using h

private lemma rpow_tail_lt_iff {α β : ℝ} {m n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (t : ℝ) :
    (m : ℝ) ^ α * (n : ℝ) ^ β < (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * t ↔
      (m : ℝ) ^ α * (n : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β) < t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk_mul : (k : ℝ) ^ (α - 1) * (k : ℝ) ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hk_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
  have hl_mul : (l : ℝ) ^ (β - 1) * (l : ℝ) ^ (1 - β) = 1 := by
    rw [← Real.rpow_add hl_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
  have hpos : 0 < (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β) := by positivity
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hpos
    calc
      (m : ℝ) ^ α * (n : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β)
        = ((m : ℝ) ^ α * (n : ℝ) ^ β) * ((k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β)) := by ring
      _ < ((k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * t) *
            ((k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β)) := hm
      _ = ((k : ℝ) ^ (α - 1) * (k : ℝ) ^ (1 - α)) *
            ((l : ℝ) ^ (β - 1) * (l : ℝ) ^ (1 - β)) * t := by ring
      _ = t := by rw [hk_mul, hl_mul]; ring
  · intro h
    have hpos' : 0 < (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) := by positivity
    have hm := mul_lt_mul_of_pos_left h hpos'
    calc
      (m : ℝ) ^ α * (n : ℝ) ^ β
        = ((k : ℝ) ^ (α - 1) * (k : ℝ) ^ (1 - α)) *
            ((l : ℝ) ^ (β - 1) * (l : ℝ) ^ (1 - β)) * ((m : ℝ) ^ α * (n : ℝ) ^ β) := by
          rw [hk_mul, hl_mul]; ring
      _ = ((k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1)) *
            ((m : ℝ) ^ α * (n : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β)) := by ring
      _ < (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * t := by simpa only [mul_assoc] using hm

private lemma lintegral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Tonelli identity equating the `ℝ≥0∞` power-weighted 2D tail series of a measurable random
variable `X₁` with `∫⁻ ω, (hyperbolicQuadCount α β |X₁ ω| : ℝ≥0∞) ∂P`. -/
theorem tsum_rpow_tail_2D_eq_lintegral_hyperbolicQuadCount {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {X₁ : Ω → ℝ} (hX₁ : Measurable X₁) :
    (∑' p : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
      P {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
        (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₁ ω|}) =
      ∫⁻ ω, (hyperbolicQuadCount α β |X₁ ω| : ℝ≥0∞) ∂P := by
  let E : ℕ × ℕ → ℕ → ℕ → Set Ω := fun p k l ↦
    {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β) < |X₁ ω|}
  have hE_meas : ∀ p k l, MeasurableSet (E p k l) := fun p k l ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX₁)
  let g_p : ℕ × ℕ → Ω → ℝ≥0∞ := fun p ω ↦
    ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2, (E p k l).indicator (1 : Ω → ℝ≥0∞) ω
  have hterm : ∀ p : ℕ × ℕ,
      (∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
        P {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
          (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₁ ω|}) = ∫⁻ ω, g_p p ω ∂P := fun p ↦ by
    have hcongr : (∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
        P {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
          (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₁ ω|}) =
        ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
          ∫⁻ ω, (E p k l).indicator (1 : Ω → ℝ≥0∞) ω ∂P :=
      Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ by
        have hset : {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
            (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₁ ω|} = E p k l := by
          ext ω; exact rpow_tail_lt_iff (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hl).1 |X₁ ω|
        rw [hset, lintegral_indicator_one (hE_meas p k l)]
    rw [hcongr]
    let f₂ : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
      ∑ l ∈ Finset.Icc 1 p.2, (E p k l).indicator (1 : Ω → ℝ≥0∞) ω
    have hsum1 : ∀ k ∈ Finset.Icc 1 p.1,
        (∑ l ∈ Finset.Icc 1 p.2, ∫⁻ ω, (E p k l).indicator (1 : Ω → ℝ≥0∞) ω ∂P) =
          ∫⁻ ω, f₂ k ω ∂P :=
      fun k _ ↦ (lintegral_sum_finset P (Finset.Icc 1 p.2) fun l _ ↦
        measurable_const.indicator (hE_meas p k l)).symm
    rw [Finset.sum_congr rfl hsum1]
    exact (lintegral_sum_finset P (Finset.Icc 1 p.1) fun k _ ↦
      Finset.measurable_sum _ fun l _ ↦ measurable_const.indicator (hE_meas p k l)).symm
  simp_rw [hterm]
  rw [(lintegral_tsum (f := g_p) fun p ↦ (Finset.measurable_sum _ fun k _ ↦
    Finset.measurable_sum _ fun l _ ↦
      measurable_const.indicator (hE_meas p k l)).aemeasurable).symm]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only [g_p]
  rw [← tsum_Icc_lt_eq_hyperbolicQuadCount hα0 hα1 hβ0 hβ1 |X₁ ω|]
  refine tsum_congr fun p ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β) < |X₁ ω|
  · rw [Set.indicator_of_mem h, Pi.one_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun hn ↦ absurd hn h]

/-- **Appendix equation `(A.6)` (`\label{dreid}`)**: for `0 < α ≤ β ≤ 1` and an a.e. measurable
random variable `X₀` on a probability space `(Ω, P)`, the power-weighted 2D tail series converges
if and only if `HasCompleteMoment2D α β P X₀` holds. -/
theorem summable_rpow_tail_2D_iff_hasCompleteMoment2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P) :
    Summable (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
      P.real {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
        (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₀ ω|}) ↔
      HasCompleteMoment2D α β P X₀ := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  have hα1 : α ≤ 1 := hαβ.trans hβ1
  let X₁ : Ω → ℝ := hX₀.mk X₀
  have hX₁_meas : Measurable X₁ := hX₀.measurable_mk
  have hX₁_ae : X₀ =ᵐ[P] X₁ := hX₀.ae_eq_mk
  have hprob_eq : (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
      P.real {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
        (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₀ ω|}) =
      fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
        P.real {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
          (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₁ ω|} := funext fun p ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      measureReal_congr (hX₁_ae.mono fun ω hω ↦ by simp [hω])
  rw [hprob_eq, hasCompleteMoment2D_congr_ae hX₁_ae,
    hasCompleteMoment2D_iff_integrable_completeTailWeight,
    summable_iff_tsum_ofReal_ne_top (fun p ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)]
  have htsum : (∑' p : ℕ × ℕ, ENNReal.ofReal
      (∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
        P.real {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
          (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₁ ω|})) =
      ∫⁻ ω, (hyperbolicQuadCount α β |X₁ ω| : ℝ≥0∞) ∂P := by
    rw [← tsum_rpow_tail_2D_eq_lintegral_hyperbolicQuadCount P hα0 hα1 hβ0 hβ1 hX₁_meas]
    refine tsum_congr fun p ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    exact Finset.sum_congr rfl fun l _ ↦ ENNReal.ofReal_toReal (measure_ne_top P _)
  rw [htsum]
  constructor
  · intro hfin
    obtain ⟨c, hc, T₀, hT₀, hlo⟩ := exists_pos_completeTailWeight_le_hyperbolicQuadCount hα0 hαβ hβ1
    have hmeas_w : Measurable (fun ω ↦ completeTailWeight α β |X₁ ω|) :=
      (measurable_completeTailWeight_abs α β).comp hX₁_meas
    refine ⟨hmeas_w.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ completeTailWeight_nonneg α β _)]
    have hpt : ∀ ω : Ω, ENNReal.ofReal (completeTailWeight α β |X₁ ω|) ≤
        ENNReal.ofReal (completeTailWeight α β T₀) +
          ENNReal.ofReal (1 / c) * (hyperbolicQuadCount α β |X₁ ω| : ℝ≥0∞) := fun ω ↦ by
      rcases lt_or_ge |X₁ ω| T₀ with hlt | hge
      · refine (ENNReal.ofReal_le_ofReal
          (completeTailWeight_mono hα0 β (Set.mem_Ici.mpr (abs_nonneg _))
            (Set.mem_Ici.mpr (by linarith)) hlt.le)).trans
          (le_add_of_nonneg_right bot_le)
      · have h1 : completeTailWeight α β |X₁ ω| ≤
            (1 / c) * (hyperbolicQuadCount α β |X₁ ω| : ℝ) := by
          have := mul_le_mul_of_nonneg_left (hlo |X₁ ω| hge) (one_div_nonneg.mpr hc.le)
          rwa [← mul_assoc, one_div_mul_cancel hc.ne', one_mul] at this
        calc
          ENNReal.ofReal (completeTailWeight α β |X₁ ω|)
            ≤ ENNReal.ofReal ((1 / c) * (hyperbolicQuadCount α β |X₁ ω| : ℝ)) :=
              ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal (1 / c) * (hyperbolicQuadCount α β |X₁ ω| : ℝ≥0∞) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          _ ≤ _ := le_add_of_nonneg_left bot_le
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top⟩
  · intro hint
    obtain ⟨C, hC, hup⟩ := hyperbolicQuadCount_le_completeTailWeight hα0 hαβ hβ1
    have hpt : ∀ ω : Ω, (hyperbolicQuadCount α β |X₁ ω| : ℝ≥0∞) ≤
        ENNReal.ofReal (C * completeTailWeight α β |X₁ ω|) := fun ω ↦ by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hup |X₁ ω| (abs_nonneg _))
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    have hintC : Integrable (fun ω ↦ C * completeTailWeight α β |X₁ ω|) P := hint.const_mul C
    exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦
      mul_nonneg hC.le (completeTailWeight_nonneg α β _))).mp hintC.hasFiniteIntegral).ne

/-! ### 3. Cesàro-to-power 2D tail series equivalence `(2.3)` (`\label{equiv}`) -/

private lemma exists_pos_cesaroCoeff_all_nat_bounds {γ : ℝ} (hγ0 : 0 < γ) :
    ∃ B₁ B₂ D₁ D₂ : ℝ, 0 < B₁ ∧ B₁ ≤ B₂ ∧ 0 < D₁ ∧ D₁ ≤ D₂ ∧
      (∀ m : ℕ, B₁ * ((max m 1 : ℕ) : ℝ) ^ γ ≤ cesaroCoeff γ m ∧
        cesaroCoeff γ m ≤ B₂ * ((max m 1 : ℕ) : ℝ) ^ γ) ∧
      (∀ k : ℕ, D₁ * ((max k 1 : ℕ) : ℝ) ^ (γ - 1) ≤ cesaroCoeff (γ - 1) k ∧
        cesaroCoeff (γ - 1) k ≤ D₂ * ((max k 1 : ℕ) : ℝ) ^ (γ - 1)) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hc⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < γ)
  obtain ⟨a₁, a₂, ha₁, ha₁₂, ha⟩ := exists_pos_cesaroCoeff_sub_one_bounds hγ0
  refine ⟨min c₁ 1, max c₂ 1, min a₁ 1, max a₂ 1, lt_min hc₁ zero_lt_one,
    (min_le_left _ _).trans (hc₁₂.trans (le_max_left _ _)), lt_min ha₁ zero_lt_one,
    (min_le_left _ _).trans (ha₁₂.trans (le_max_left _ _)), fun m ↦ ?_, fun k ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [cesaroCoeff_zero]
    · rw [max_eq_left (Nat.succ_le_of_lt hm)]
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hc m hm).1,
        (hc m hm).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [cesaroCoeff_zero]
    · rw [max_eq_left (Nat.succ_le_of_lt hk)]
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (ha k hk).1,
        (ha k hk).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

private lemma sum_range_max_one_le_two_mul_sum_Icc_real {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), g (max k 1)) ≤ 2 * ∑ k ∈ Finset.Icc 1 (max m 1), g k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [two_mul, hg 1]
  · rw [max_eq_left (Nat.succ_le_of_lt hm), Finset.sum_range_succ', max_eq_right zero_le_one]
    have hrew : (∑ k ∈ Finset.range m, g (max (k + 1) 1)) = ∑ k ∈ Finset.Icc 1 m, g k := by
      rw [sum_Icc_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [max_eq_left (Nat.succ_le_of_lt (Nat.succ_pos k))]
    have h1 : g 1 ≤ ∑ k ∈ Finset.Icc 1 m, g k :=
      Finset.single_le_sum (fun k _ ↦ hg k) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    rw [hrew]; linarith

private lemma sum_range_max_one_le_two_mul_sum_Icc_ennreal (g : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), g (max k 1)) ≤ 2 * ∑ k ∈ Finset.Icc 1 (max m 1), g k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [two_mul]
  · rw [max_eq_left (Nat.succ_le_of_lt hm), Finset.sum_range_succ', max_eq_right zero_le_one]
    have hrew : (∑ k ∈ Finset.range m, g (max (k + 1) 1)) = ∑ k ∈ Finset.Icc 1 m, g k := by
      rw [sum_Icc_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [max_eq_left (Nat.succ_le_of_lt (Nat.succ_pos k))]
    have h1 : g 1 ≤ ∑ k ∈ Finset.Icc 1 m, g k :=
      Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    rw [hrew, two_mul, add_comm]
    exact add_le_add_left h1 _

private lemma prod_max_one_le_four_swaps_real {F : ℕ × ℕ → ℝ} (hF : ∀ p, 0 ≤ F p) (p : ℕ × ℕ) :
    F (max p.1 1, max p.2 1) ≤
      F p + F (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl ℕ) p) +
        F (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap 0 1) p) +
        F (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.swap 0 1) p) := by
  rcases p with ⟨m, n⟩
  have hnn1 := hF (m, n)
  have hnn2 := hF (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl ℕ) (m, n))
  have hnn3 := hF (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap 0 1) (m, n))
  have hnn4 := hF (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.swap 0 1) (m, n))
  rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : F (max 0 1, max 0 1) =
        F (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.swap 0 1) (0, 0)) := by simp
    linarith
  · have heq : F (max 0 1, max n 1) =
        F (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl ℕ) (0, n)) := by
      simp [max_eq_left (Nat.succ_le_of_lt hn)]
    linarith
  · have heq : F (max m 1, max 0 1) =
        F (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap 0 1) (m, 0)) := by
      simp [max_eq_left (Nat.succ_le_of_lt hm)]
    linarith
  · have heq : F (max m 1, max n 1) = F (m, n) := by
      simp [max_eq_left (Nat.succ_le_of_lt hm), max_eq_left (Nat.succ_le_of_lt hn)]
    linarith

private lemma summable_prod_max_one_of_summable {F : ℕ × ℕ → ℝ} (hF_nn : ∀ p, 0 ≤ F p)
    (hF : Summable F) : Summable (fun p : ℕ × ℕ ↦ F (max p.1 1, max p.2 1)) := by
  let e₁ := Equiv.prodCongr (Equiv.swap (0 : ℕ) 1) (Equiv.refl ℕ)
  let e₂ := Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap (0 : ℕ) 1)
  let e₁₂ := Equiv.prodCongr (Equiv.swap (0 : ℕ) 1) (Equiv.swap (0 : ℕ) 1)
  have hdom : Summable (fun p : ℕ × ℕ ↦ F p + F (e₁ p) + F (e₂ p) + F (e₁₂ p)) :=
    (((hF.add (e₁.summable_iff.mpr hF)).add (e₂.summable_iff.mpr hF)).add
      (e₁₂.summable_iff.mpr hF))
  exact Summable.of_nonneg_of_le (fun p ↦ hF_nn _) (prod_max_one_le_four_swaps_real hF_nn) hdom

private lemma ennreal_add_four (x : ℝ≥0∞) : x + x + x + x = 4 * x := by ring

private lemma tsum_prod_max_one_le_four_mul_ennreal (F : ℕ × ℕ → ℝ≥0∞) :
    (∑' p : ℕ × ℕ, F (max p.1 1, max p.2 1)) ≤ 4 * ∑' p : ℕ × ℕ, F p := by
  let e₁ := Equiv.prodCongr (Equiv.swap (0 : ℕ) 1) (Equiv.refl ℕ)
  let e₂ := Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap (0 : ℕ) 1)
  let e₁₂ := Equiv.prodCongr (Equiv.swap (0 : ℕ) 1) (Equiv.swap (0 : ℕ) 1)
  have hpt : ∀ p : ℕ × ℕ, F (max p.1 1, max p.2 1) ≤ F p + F (e₁ p) + F (e₂ p) + F (e₁₂ p) := by
    rintro ⟨m, n⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : F (max 0 1, max 0 1) = F (e₁₂ (0, 0)) := by simp [e₁₂]
      rw [this]; exact le_add_of_nonneg_left bot_le
    · have : F (max 0 1, max n 1) = F (e₁ (0, n)) := by
        simp [e₁, max_eq_left (Nat.succ_le_of_lt hn)]
      rw [this]
      exact (le_add_of_nonneg_left bot_le).trans
        ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
    · have : F (max m 1, max 0 1) = F (e₂ (m, 0)) := by
        simp [e₂, max_eq_left (Nat.succ_le_of_lt hm)]
      rw [this]
      exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
    · have : F (max m 1, max n 1) = F (m, n) := by
        simp [max_eq_left (Nat.succ_le_of_lt hm), max_eq_left (Nat.succ_le_of_lt hn)]
      rw [this]
      exact (((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)).trans
        (le_add_of_nonneg_right bot_le))
  calc
    (∑' p : ℕ × ℕ, F (max p.1 1, max p.2 1))
      ≤ ∑' p : ℕ × ℕ, (F p + F (e₁ p) + F (e₂ p) + F (e₁₂ p)) := tsum_le_tsum hpt
    _ = (∑' p, F p) + (∑' p, F (e₁ p)) + (∑' p, F (e₂ p)) + ∑' p, F (e₁₂ p) := by
        rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
          CompleteLattice.summable.tsum_add CompleteLattice.summable,
          CompleteLattice.summable.tsum_add CompleteLattice.summable]
    _ = 4 * ∑' p : ℕ × ℕ, F p := by
        rw [e₁.tsum_eq F, e₂.tsum_eq F, e₁₂.tsum_eq F]
        exact ennreal_add_four _

private lemma real_two_mul_two_mul (x : ℝ) : 2 * (2 * x) = 4 * x := by ring

/-- **Cesàro 2D tail series moment characterization (`(2.3)` + `(A.6)`)**: for any `ε > 0`,
`0 < α ≤ β ≤ 1`, and a.e. measurable `X₀` on a probability space `(Ω, P)`, the 2D Cesàro tail
series over `0 ≤ k ≤ m, 0 ≤ l ≤ n` converges if and only if `HasCompleteMoment2D α β P X₀` holds. -/
theorem summable_cesaro_tail_2D_iff_hasCompleteMoment2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β ε : ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P) :
    Summable (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
      P.real {ω | cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε <
        cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω|}) ↔
      HasCompleteMoment2D α β P X₀ := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  obtain ⟨B₁α, B₂α, D₁α, D₂α, hB₁α, hB₁₂α, hD₁α, hD₁₂α, hBα, hDα⟩ :=
    exists_pos_cesaroCoeff_all_nat_bounds hα0
  obtain ⟨B₁β, B₂β, D₁β, D₂β, hB₁β, hB₁₂β, hD₁β, hD₁₂β, hBβ, hDβ⟩ :=
    exists_pos_cesaroCoeff_all_nat_bounds hβ0
  have hB₂α : 0 < B₂α := lt_of_lt_of_le hB₁α hB₁₂α
  have hB₂β : 0 < B₂β := lt_of_lt_of_le hB₁β hB₁₂β
  have hD₂α : 0 < D₂α := lt_of_lt_of_le hD₁α hD₁₂α
  have hD₂β : 0 < D₂β := lt_of_lt_of_le hD₁β hD₁₂β
  constructor
  · intro hsum
    let c_lo : ℝ := D₁α * D₁β / (B₂α * B₂β * ε)
    have hc_lo : 0 < c_lo := by positivity
    let Y : Ω → ℝ := fun ω ↦ c_lo * X₀ ω
    have hle : ∀ p : ℕ × ℕ,
        (∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
          P.real {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
            (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |Y ω|}) ≤
        ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
          P.real {ω | cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε <
            cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω|} := fun p ↦ by
      rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
      · rw [hp1]; simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      · rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
        · rw [hp2]
          simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
            Finset.sum_const_zero]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        · have hsub1 : Finset.Icc 1 p.1 ⊆ Finset.range (p.1 + 1) := fun k hk ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
          have hsub2 : Finset.Icc 1 p.2 ⊆ Finset.range (p.2 + 1) := fun l hl ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
          refine (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ ?_).trans
            ((Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub2
              fun _ _ _ ↦ measureReal_nonneg).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))
          refine measureReal_mono fun ω hω ↦ ?_
          simp only [Set.mem_ofPred_eq, Y, abs_mul, abs_of_pos hc_lo] at hω ⊢
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          have hm_up : cesaroCoeff α p.1 ≤ B₂α * (p.1 : ℝ) ^ α := by
            have h := (hBα p.1).2
            rwa [max_eq_left (Nat.succ_le_of_lt hp1)] at h
          have hn_up : cesaroCoeff β p.2 ≤ B₂β * (p.2 : ℝ) ^ β := by
            have h := (hBβ p.2).2
            rwa [max_eq_left (Nat.succ_le_of_lt hp2)] at h
          have hk_lo : D₁α * (k : ℝ) ^ (α - 1) ≤ cesaroCoeff (α - 1) k := by
            have h := (hDα k).1
            rwa [max_eq_left hk1] at h
          have hl_lo : D₁β * (l : ℝ) ^ (β - 1) ≤ cesaroCoeff (β - 1) l := by
            have h := (hDβ l).1
            rwa [max_eq_left hl1] at h
          have hden_pos : 0 < B₂α * B₂β * ε := by positivity
          have hmul1 := mul_lt_mul_of_pos_left hω hden_pos
          have heq_rhs : B₂α * B₂β * ε *
              ((k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * (c_lo * |X₀ ω|)) =
              (D₁α * (k : ℝ) ^ (α - 1)) * (D₁β * (l : ℝ) ^ (β - 1)) * |X₀ ω| := by
            dsimp [c_lo]; field_simp [hB₂α.ne', hB₂β.ne', hε.ne']
          have hkl_le : (D₁α * (k : ℝ) ^ (α - 1)) * (D₁β * (l : ℝ) ^ (β - 1)) * |X₀ ω| ≤
              cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hk_lo hl_lo (by positivity)
                (cesaroCoeff_nonneg (by linarith) k)) (abs_nonneg _)
          have hmn_le : cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε ≤
              B₂α * B₂β * ε * ((p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β) := by
            have := mul_le_mul hm_up hn_up (cesaroCoeff_nonneg (by linarith) p.2)
              (by positivity)
            calc
              cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε
                ≤ (B₂α * (p.1 : ℝ) ^ α) * (B₂β * (p.2 : ℝ) ^ β) * ε :=
                  mul_le_mul_of_nonneg_right this hε.le
              _ = B₂α * B₂β * ε * ((p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β) := by ring
          linarith
    have hsumY : Summable (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
        P.real {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
          (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |Y ω|}) :=
      Summable.of_nonneg_of_le
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        hle hsum
    have hmomY := (summable_rpow_tail_2D_iff_hasCompleteMoment2D hα0 hαβ hβ1
      (hX₀.const_mul c_lo)).mp hsumY
    exact (hasCompleteMoment2D_const_mul_iff hα0 hc_lo.ne' hX₀).mp hmomY
  · intro hmom
    let c_up : ℝ := D₂α * D₂β / (B₁α * B₁β * ε)
    have hc_up : 0 < c_up := by positivity
    let Y : Ω → ℝ := fun ω ↦ c_up * X₀ ω
    have hmomY : HasCompleteMoment2D α β P Y :=
      hasCompleteMoment2D_const_mul hα0 hX₀ hmom c_up
    let F : ℕ × ℕ → ℝ := fun q ↦ ∑ k ∈ Finset.Icc 1 q.1, ∑ l ∈ Finset.Icc 1 q.2,
      P.real {ω | (q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β <
        (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |Y ω|}
    have hF_nn : ∀ q, 0 ≤ F q := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hF_sum : Summable F :=
      (summable_rpow_tail_2D_iff_hasCompleteMoment2D hα0 hαβ hβ1
        (hX₀.const_mul c_up)).mpr hmomY
    have hdom : Summable (fun p : ℕ × ℕ ↦ 4 * F (max p.1 1, max p.2 1)) :=
      (summable_prod_max_one_of_summable hF_nn hF_sum).mul_left 4
    refine Summable.of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (fun p ↦ ?_) hdom
    let g : ℕ → ℕ → ℝ := fun k l ↦
      P.real {ω | ((max p.1 1 : ℕ) : ℝ) ^ α * ((max p.2 1 : ℕ) : ℝ) ^ β <
        (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |Y ω|}
    have hpt : ∀ k l : ℕ,
        P.real {ω | cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε <
          cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω|} ≤
          g (max k 1) (max l 1) := fun k l ↦ by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, Y, abs_mul, abs_of_pos hc_up] at hω ⊢
      have hm_lo := (hBα p.1).1
      have hn_lo := (hBβ p.2).1
      have hk_up := (hDα k).2
      have hl_up := (hDβ l).2
      have hmn : B₁α * B₁β * ε * (((max p.1 1 : ℕ) : ℝ) ^ α * ((max p.2 1 : ℕ) : ℝ) ^ β) ≤
          cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε := by
        have := mul_le_mul hm_lo hn_lo (by positivity)
          (cesaroCoeff_nonneg (by linarith) p.1)
        calc
          B₁α * B₁β * ε * (((max p.1 1 : ℕ) : ℝ) ^ α * ((max p.2 1 : ℕ) : ℝ) ^ β)
            = (B₁α * ((max p.1 1 : ℕ) : ℝ) ^ α) * (B₁β * ((max p.2 1 : ℕ) : ℝ) ^ β) * ε := by ring
          _ ≤ cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε := mul_le_mul_of_nonneg_right this hε.le
      have hkl : cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω| ≤
          B₁α * B₁β * ε *
            (((max k 1 : ℕ) : ℝ) ^ (α - 1) * ((max l 1 : ℕ) : ℝ) ^ (β - 1) * (c_up * |X₀ ω|)) := by
        have := mul_le_mul hk_up hl_up (cesaroCoeff_nonneg (by linarith) l) (by positivity)
        calc
          cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω|
            ≤ (D₂α * ((max k 1 : ℕ) : ℝ) ^ (α - 1)) *
                (D₂β * ((max l 1 : ℕ) : ℝ) ^ (β - 1)) * |X₀ ω| :=
              mul_le_mul_of_nonneg_right this (abs_nonneg _)
          _ = B₁α * B₁β * ε *
                (((max k 1 : ℕ) : ℝ) ^ (α - 1) * ((max l 1 : ℕ) : ℝ) ^ (β - 1) *
                  (c_up * |X₀ ω|)) := by
              dsimp [c_up]; field_simp [hB₁α.ne', hB₁β.ne', hε.ne']
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hmn (lt_of_lt_of_le hω hkl)) (by positivity)
    calc
      (∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
        P.real {ω | cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε <
          cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω|})
        ≤ ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1), g (max k 1) (max l 1) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpt k l
      _ ≤ ∑ k ∈ Finset.range (p.1 + 1), 2 * ∑ l ∈ Finset.Icc 1 (max p.2 1), g (max k 1) l :=
          Finset.sum_le_sum fun k _ ↦
            sum_range_max_one_le_two_mul_sum_Icc_real (g := fun l ↦ g (max k 1) l)
              (fun _ ↦ measureReal_nonneg) p.2
      _ = 2 * ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.Icc 1 (max p.2 1), g (max k 1) l :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 * ∑ k ∈ Finset.Icc 1 (max p.1 1), ∑ l ∈ Finset.Icc 1 (max p.2 1), g k l) :=
          mul_le_mul_of_nonneg_left
            (sum_range_max_one_le_two_mul_sum_Icc_real
              (g := fun k ↦ ∑ l ∈ Finset.Icc 1 (max p.2 1), g k l)
              (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) p.1) zero_le_two
      _ = 4 * F (max p.1 1, max p.2 1) := real_two_mul_two_mul (F (max p.1 1, max p.2 1))

/-- **Equation `(2.3)` (`\label{equiv}`)**: for any `ε > 0`, `0 < α ≤ β ≤ 1`, and a.e. measurable
`X₀` on a probability space `(Ω, P)`, the 2D Cesàro tail series converges if and only if the
power-weighted 2D tail series converges. -/
theorem summable_cesaro_tail_2D_iff_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β ε : ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P) :
    Summable (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
      P.real {ω | cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε <
        cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω|}) ↔
      Summable (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
        P.real {ω | (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β <
          (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) * |X₀ ω|}) :=
  (summable_cesaro_tail_2D_iff_hasCompleteMoment2D hα0 hαβ hβ1 hε hX₀).trans
    (summable_rpow_tail_2D_iff_hasCompleteMoment2D hα0 hαβ hβ1 hX₀).symm

/-- Random-field version of `(2.3)` (`\label{equiv}`): for an identically distributed 2D random
field `X : ℕ × ℕ → Ω → ℝ` (`∀ q, IdentDistrib (X q) X₀ P P`), `0 < α ≤ β ≤ 1`, and `ε > 0`, the
un-reindexed Cesàro tail series converges if and only if `HasCompleteMoment2D α β P X₀` holds. -/
theorem summable_cesaro_field_tail_2D_iff_hasCompleteMoment2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β ε : ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ q, IdentDistrib (X q) X₀ P P) :
    Summable (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
      P.real {ω | cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε <
        cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * |X (k, l) ω|}) ↔
      HasCompleteMoment2D α β P X₀ := by
  have heq : (fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
      P.real {ω | cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε <
        cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * |X (k, l) ω|}) =
      fun p : ℕ × ℕ ↦ ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
        P.real {ω | cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε <
          cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω|} := funext fun p ↦
    sum_measureReal_cesaro_backward_eq hident α β (cesaroCoeff α p.1 * cesaroCoeff β p.2 * ε)
      p.1 p.2
  rw [heq]
  exact summable_cesaro_tail_2D_iff_hasCompleteMoment2D hα0 hαβ hβ1 hε
    (hident (0, 0)).aemeasurable_snd

/-! ### 4. 2D Rosenthal squared-weight and truncated-$L^p$ series estimates -/

private lemma summable_rpow_ge_of_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {q₀ q : ℝ} (hq₀ : 0 < q₀) (hqq : q₀ ≤ q) (hsum : Summable (fun n ↦ a n ^ q₀)) :
    Summable (fun n ↦ a n ^ q) := by
  have htend : Tendsto (fun n ↦ a n ^ q₀) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ n in atTop, ‖a n ^ q‖ ≤ a n ^ q₀ := by
    filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha n) q)]
    have han1 : a n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : (1 : ℝ) < a n ^ q₀ := Real.one_lt_rpow hgt hq₀
      linarith
    rcases (ha n).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (lt_of_lt_of_le hq₀ hqq).ne', Real.zero_rpow hq₀.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos han1 hqq
  exact Summable.of_norm_bounded_eventually_nat hsum hev

/-- Summability of the `(p / 2)`-th powers of 2D squared Cesàro weight sums across `ℕ × ℕ` for
all `0 < α ≤ β ≤ 1` and `p ≥ max (1 / α) 2 + 1` (Rosenthal variance term in Theorem 4.1). -/
theorem cesaro_l2_weight_sum_2D_summable {α β p : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    (hβ1 : β ≤ 1) (hp : max (1 / α) 2 + 1 ≤ p) :
    Summable fun q : ℕ × ℕ ↦
      (∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
        (cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l) /
          (cesaroCoeff α q.1 * cesaroCoeff β q.2)) ^ 2) ^ (p / 2) := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  have hα1 : α ≤ 1 := hαβ.trans hβ1
  let S : ℝ → ℕ → ℝ := fun γ m ↦
    ∑ k ∈ Finset.range (m + 1), (cesaroCoeff (γ - 1) (m - k) / cesaroCoeff γ m) ^ 2
  have hS_nn : ∀ γ m, 0 ≤ S γ m := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSα : Summable (fun m : ℕ ↦ (S α m) ^ (p / 2)) :=
    summable_rpow_ge_of_summable (hS_nn α) (q₀ := (max (1 / α) 2 + 1) / 2)
      (by positivity) (by linarith) (cesaro_l2_weight_sum_summable hα0 hα1)
  have hp_β : max (1 / β) 2 + 1 ≤ p := by
    have h1β : 1 / β ≤ 1 / α := one_div_le_one_div_of_le hα0 hαβ
    have : max (1 / β) 2 ≤ max (1 / α) 2 := max_le (h1β.trans (le_max_left _ _)) (le_max_right _ _)
    linarith
  have hSβ : Summable (fun n : ℕ ↦ (S β n) ^ (p / 2)) :=
    summable_rpow_ge_of_summable (hS_nn β) (q₀ := (max (1 / β) 2 + 1) / 2)
      (by positivity) (by linarith) (cesaro_l2_weight_sum_summable hβ0 hβ1)
  have hprod : Summable (fun q : ℕ × ℕ ↦ (S α q.1) ^ (p / 2) * (S β q.2) ^ (p / 2)) :=
    Summable.mul_of_nonneg hSα hSβ (fun _ ↦ Real.rpow_nonneg (hS_nn α _) _)
      (fun _ ↦ Real.rpow_nonneg (hS_nn β _) _)
  refine hprod.congr fun q ↦ ?_
  dsimp only [S]
  rw [← Real.mul_rpow (hS_nn α q.1) (hS_nn β q.2)]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma tsum_half_pow_mul_add_three_cubed :
    Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3) ∧
      0 < ∑' r : ℕ, (1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3 := by
  have hbase : ∀ r : ℕ, (r : ℝ) + 3 ≤ 9 * (10 / 9 : ℝ) ^ r := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      have h1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      push_cast
      calc
        (r : ℝ) + 1 + 3 = ((r : ℝ) + 3) + 1 := by ring
        _ ≤ 9 * (10 / 9 : ℝ) ^ r + (10 / 9 : ℝ) ^ r := add_le_add ih h1
        _ = 9 * (10 / 9 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
  have hbound : ∀ r : ℕ, (1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3 ≤ 729 * (500 / 729 : ℝ) ^ r :=
    fun r ↦ by
      have hc := pow_le_pow_left₀ (by positivity) (hbase r) 3
      calc
        (1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3
          ≤ (1 / 2 : ℝ) ^ r * (9 * (10 / 9 : ℝ) ^ r) ^ 3 :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 729 * ((1 / 2 : ℝ) * (10 / 9 : ℝ) ^ 3) ^ r := by
            rw [mul_pow, ← pow_mul, mul_comm r 3, pow_mul]
            ring_nf
            rw [← mul_pow]; ring
        _ = 729 * (500 / 729 : ℝ) ^ r := by norm_num
  have hsum : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 729)
  have hzero_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (0 : ℕ) * (((0 : ℕ) : ℝ) + 3) ^ 3 := by norm_num
  refine ⟨hsum, lt_of_lt_of_le hzero_pos (hsum.le_tsum 0 fun _ _ ↦ by positivity)⟩

private lemma div_max_one_rpow_mul_completeTailWeight_le {α β p t : ℝ} (hα0 : 0 < α)
    (hp : max (1 / α) 2 ≤ p) (ht : 0 < t) :
    (t / max t 1) ^ p * completeTailWeight α β (max t 1) ≤ completeTailWeight α β t := by
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [max_eq_left ht1, div_self ht.ne', Real.one_rpow, one_mul]
  · rw [max_eq_right ht1.le, div_one]
    have hw1 : completeTailWeight α β 1 = 1 := by
      rw [completeTailWeight_apply, max_eq_left zero_le_one, cesaroLogPlus_one]
      split_ifs <;> simp
    rw [hw1, mul_one]
    have htp : t ^ p ≤ t ^ max (1 / α) 2 :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1.le hp
    refine htp.trans ?_
    have hl : 1 ≤ cesaroLogPlus t := one_le_cesaroLogPlus t
    rw [completeTailWeight_apply, max_eq_left ht.le]
    rcases lt_or_ge α (1 / 2) with hlt | hge
    · have hmax : max (1 / α) 2 = 1 / α :=
        max_eq_left ((le_div_iff₀ hα0).mpr (by linarith))
      rw [hmax, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      split_ifs
      · exact le_rfl
      · exact le_mul_of_one_le_right (by positivity) hl
    · have hmax : max (1 / α) 2 = 2 :=
        max_eq_right ((div_le_iff₀ hα0).mpr (by linarith))
      rw [hmax, Real.rpow_two, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge)]
      split_ifs
      · exact le_mul_of_one_le_right (sq_nonneg t) (one_le_pow₀ hl)
      · exact le_mul_of_one_le_right (sq_nonneg t) (one_le_pow₀ hl)
      · exact le_mul_of_one_le_right (sq_nonneg t) hl

/-- Truncated `$L^p$` pointwise series bound for the 2D power-weighted hyperbolic array
(`0 < α ≤ β ≤ 1`, `p ≥ max (1 / α) 2 + 1`, `0 ≤ t`): the sum over `1 ≤ k ≤ m, 1 ≤ l ≤ n` of
`((k ^ (α - 1) * l ^ (β - 1) / (m ^ α * n ^ β)) * t) ^ p` on `{w * t ≤ 1}` is bounded by
`ENNReal.ofReal (C * completeTailWeight α β t)`. -/
theorem rpow_trunc_lp_2D_bound {α β p : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hp : max (1 / α) 2 + 1 ≤ p) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (∑' q : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 q.1, ∑ l ∈ Finset.Icc 1 q.2,
        if (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) / ((q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β) * t ≤ 1 then
          ENNReal.ofReal (((k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) /
            ((q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β) * t) ^ p)
        else 0) ≤ ENNReal.ofReal (C * completeTailWeight α β t) := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  have hα1 : α ≤ 1 := hαβ.trans hβ1
  let p₀ : ℝ := max (1 / α) 2
  have hp_p₀ : p₀ + 1 ≤ p := hp
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hp_pos : 0 < p := by linarith
  obtain ⟨C_q, hC_q, hquad⟩ := hyperbolicQuadCount_le_completeTailWeight hα0 hαβ hβ1
  obtain ⟨hser_sum, hser_pos⟩ := tsum_half_pow_mul_add_three_cubed
  let S₀ : ℝ := ∑' r : ℕ, (1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3
  let C : ℝ := C_q * (2 : ℝ) ^ p₀ * S₀
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht0
  · simp [Real.zero_rpow hp_pos.ne']
  let u : ℝ := max t 1
  have hu1 : 1 ≤ u := le_max_right t 1
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  let Q : ℕ → ℕ → ℕ → ℕ → ℝ := fun k l m n ↦
    (m : ℝ) ^ α * (n : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β)
  let a : ℕ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((t / u) ^ p * ((2 : ℝ) ^ (-p)) ^ r)
  have hterm : ∀ (q : ℕ × ℕ), ∀ k ∈ Finset.Icc 1 q.1, ∀ l ∈ Finset.Icc 1 q.2,
      (if (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) / ((q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β) * t ≤ 1 then
        ENNReal.ofReal (((k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) /
          ((q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β) * t) ^ p)
      else 0) ≤
        ∑' r : ℕ, a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then 1 else 0) := by
    intro q k hk l hl
    have hk1 := (Finset.mem_Icc.mp hk).1; have hkm := (Finset.mem_Icc.mp hk).2
    have hl1 := (Finset.mem_Icc.mp hl).1; have hln := (Finset.mem_Icc.mp hl).2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
    have hm_pos : (0 : ℝ) < q.1 := Nat.cast_pos.mpr (hk1.trans hkm)
    have hn_pos : (0 : ℝ) < q.2 := Nat.cast_pos.mpr (hl1.trans hln)
    obtain ⟨hQ1_perm, _, _⟩ := rpow_quad_bounds hα0 hα1 hβ0 hβ1
      (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) (by exact_mod_cast hkm : (k : ℝ) ≤ q.1)
      (by exact_mod_cast hl1 : (1 : ℝ) ≤ l) (by exact_mod_cast hln : (l : ℝ) ≤ q.2)
    have hQ1 : 1 ≤ Q k l q.1 q.2 := by
      dsimp only [Q]; linarith [show (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β) *
        (q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β =
        (q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β) by ring]
    have hw_eq : (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) / ((q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β) * t =
        t / Q k l q.1 q.2 := by
      dsimp only [Q]
      have hk_inv : (k : ℝ) ^ (α - 1) = ((k : ℝ) ^ (1 - α))⁻¹ := by
        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hk_pos.le]
      have hl_inv : (l : ℝ) ^ (β - 1) = ((l : ℝ) ^ (1 - β))⁻¹ := by
        rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hl_pos.le]
      rw [hk_inv, hl_inv]
      field_simp [hm_pos.ne', hn_pos.ne', hk_pos.ne', hl_pos.ne']
    rw [hw_eq]
    split_ifs with hle1
    · have htQ : t ≤ Q k l q.1 q.2 := (div_le_one (lt_of_lt_of_le zero_lt_one hQ1)).mp hle1
      have huQ : u ≤ Q k l q.1 q.2 := max_le htQ hQ1
      have hdiv1 : 1 ≤ Q k l q.1 q.2 / u := (one_le_div hu0).mpr huQ
      let N : ℕ := ⌊Q k l q.1 q.2 / u⌋₊
      have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hdiv1)
      let r₀ : ℕ := Nat.log 2 N
      have hlo_r : (2 : ℝ) ^ r₀ * u ≤ Q k l q.1 q.2 := by
        have hpow_le : (2 ^ r₀ : ℕ) ≤ N := Nat.pow_log_le_self 2 (by omega)
        have h1 : ((2 : ℝ) ^ r₀) ≤ (N : ℝ) := by exact_mod_cast hpow_le
        have h2 : (N : ℝ) ≤ Q k l q.1 q.2 / u := Nat.floor_le (by positivity)
        exact (le_div_iff₀ hu0).mp (h1.trans h2)
      have hhi_r : Q k l q.1 q.2 < (2 : ℝ) ^ (r₀ + 1) * u := by
        have hpow_gt : N + 1 ≤ 2 ^ (r₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
        have h1 : Q k l q.1 q.2 / u < (N : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (r₀ + 1) := by exact_mod_cast hpow_gt
        exact (div_lt_iff₀ hu0).mp (lt_of_lt_of_le h1 h2)
      have hval_le : (t / Q k l q.1 q.2) ^ p ≤ (t / u) ^ p * ((2 : ℝ) ^ (-p)) ^ r₀ := by
        have hbase_le : t / Q k l q.1 q.2 ≤ (t / u) * ((2 : ℝ)⁻¹) ^ r₀ := by
          have h1 : t / Q k l q.1 q.2 ≤ t / ((2 : ℝ) ^ r₀ * u) :=
            div_le_div_of_nonneg_left ht0.le (by positivity) hlo_r
          refine h1.trans_eq ?_
          rw [inv_pow]; field_simp [hu0.ne']
        calc
          (t / Q k l q.1 q.2) ^ p ≤ ((t / u) * ((2 : ℝ)⁻¹) ^ r₀) ^ p :=
            Real.rpow_le_rpow (by positivity) hbase_le hp_pos.le
          _ = (t / u) ^ p * (((2 : ℝ)⁻¹ ^ r₀) ^ p) :=
            Real.mul_rpow (by positivity) (by positivity)
          _ = (t / u) ^ p * ((2 : ℝ) ^ (-p)) ^ r₀ := by
            congr 1
            rw [← Real.rpow_natCast (2 : ℝ)⁻¹ r₀, ← Real.rpow_mul (by norm_num),
              mul_comm (r₀ : ℝ) p, Real.rpow_mul (by norm_num), Real.rpow_natCast,
              Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
      calc
        ENNReal.ofReal ((t / Q k l q.1 q.2) ^ p)
          ≤ a r₀ * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r₀ + 1) * u then 1 else 0) := by
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd hhi_r hn, mul_one]
            exact ENNReal.ofReal_le_ofReal hval_le
        _ ≤ ∑' r : ℕ, a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then 1 else 0) :=
            (CompleteLattice.summable (f := fun r : ℕ ↦
              a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then 1 else 0))).le_tsum r₀
              fun _ _ ↦ bot_le
    · exact bot_le
  have hstep1 : (∑' q : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 q.1, ∑ l ∈ Finset.Icc 1 q.2,
      if (k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) / ((q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β) * t ≤ 1 then
        ENNReal.ofReal (((k : ℝ) ^ (α - 1) * (l : ℝ) ^ (β - 1) /
          ((q.1 : ℝ) ^ α * (q.2 : ℝ) ^ β) * t) ^ p)
      else 0) ≤
      ∑' r : ℕ, a r * (hyperbolicQuadCount α β ((2 : ℝ) ^ (r + 1) * u) : ℝ≥0∞) := by
    calc
      _ ≤ ∑' q : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 q.1, ∑ l ∈ Finset.Icc 1 q.2,
            ∑' r : ℕ, a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then 1 else 0) :=
          Summable.tsum_le_tsum
            (fun q ↦ Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hterm q k hk l hl)
            CompleteLattice.summable CompleteLattice.summable
      _ = ∑' q : ℕ × ℕ, ∑' r : ℕ, ∑ k ∈ Finset.Icc 1 q.1, ∑ l ∈ Finset.Icc 1 q.2,
            a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then 1 else 0) := by
          refine tsum_congr fun q ↦ ?_
          have h1 : ∀ k ∈ Finset.Icc 1 q.1,
              (∑ l ∈ Finset.Icc 1 q.2, ∑' r : ℕ,
                a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then 1 else 0)) =
              ∑' r : ℕ, ∑ l ∈ Finset.Icc 1 q.2,
                a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then 1 else 0) :=
            fun k _ ↦ (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
          rw [Finset.sum_congr rfl h1]
          exact (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
      _ = ∑' r : ℕ, ∑' q : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 q.1, ∑ l ∈ Finset.Icc 1 q.2,
            a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then 1 else 0) :=
          tsum_comm
      _ = ∑' r : ℕ, a r * (hyperbolicQuadCount α β ((2 : ℝ) ^ (r + 1) * u) : ℝ≥0∞) := by
          refine tsum_congr fun r ↦ ?_
          have hpull : (∑' q : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 q.1, ∑ l ∈ Finset.Icc 1 q.2,
              a r * (if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then (1 : ℝ≥0∞) else 0)) =
              a r * ∑' q : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 q.1, ∑ l ∈ Finset.Icc 1 q.2,
                if Q k l q.1 q.2 < (2 : ℝ) ^ (r + 1) * u then (1 : ℝ≥0∞) else 0 := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun q ↦ by simp_rw [Finset.mul_sum]
          rw [hpull, tsum_Icc_lt_eq_hyperbolicQuadCount hα0 hα1 hβ0 hβ1]
  refine hstep1.trans ?_
  have hr_le : ∀ r : ℕ, a r * (hyperbolicQuadCount α β ((2 : ℝ) ^ (r + 1) * u) : ℝ≥0∞) ≤
      ENNReal.ofReal (C_q * (2 : ℝ) ^ p₀ * completeTailWeight α β t *
        ((1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3)) := fun r ↦ by
    have hq_le := (hquad ((2 : ℝ) ^ (r + 1) * u) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (completeTailWeight_two_pow_mul_le α β (r + 1) hu0.le) hC_q.le)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_le : ((2 : ℝ) ^ (-p)) ^ r * ((2 : ℝ) ^ p₀) ^ (r + 1) ≤
        (2 : ℝ) ^ p₀ * (1 / 2 : ℝ) ^ r := by
      have hrew : ((2 : ℝ) ^ (-p)) ^ r * ((2 : ℝ) ^ p₀) ^ (r + 1) =
          (2 : ℝ) ^ p₀ * (((2 : ℝ) ^ (-p) * (2 : ℝ) ^ p₀) ^ r) := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm]
      rw [hrew, ← Real.rpow_add two_pos]
      have hbase : (2 : ℝ) ^ (-p + p₀) ≤ 1 / 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : -p + p₀ ≤ -1)
        norm_num at this; exact this
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hbase r) (by positivity)
    have htu := div_max_one_rpow_mul_completeTailWeight_le (α := α) (β := β) (p := p) (t := t)
      hα0 (by linarith) ht0
    have hr3 : ((r + 1 : ℕ) : ℝ) + 2 = (r : ℝ) + 3 := by push_cast; ring
    rw [hr3] at hq_le
    calc
      (t / u) ^ p * ((2 : ℝ) ^ (-p)) ^ r * (hyperbolicQuadCount α β ((2 : ℝ) ^ (r + 1) * u) : ℝ)
        ≤ (t / u) ^ p * ((2 : ℝ) ^ (-p)) ^ r *
            (C_q * (((2 : ℝ) ^ p₀) ^ (r + 1) * ((r : ℝ) + 3) ^ 3 * completeTailWeight α β u)) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = C_q * ((r : ℝ) + 3) ^ 3 * (((2 : ℝ) ^ (-p)) ^ r * ((2 : ℝ) ^ p₀) ^ (r + 1)) *
            ((t / u) ^ p * completeTailWeight α β u) := by ring
      _ ≤ C_q * ((r : ℝ) + 3) ^ 3 * ((2 : ℝ) ^ p₀ * (1 / 2 : ℝ) ^ r) *
            completeTailWeight α β t :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            htu (mul_nonneg (by positivity) (completeTailWeight_nonneg α β u)) (by positivity)
      _ = C_q * (2 : ℝ) ^ p₀ * completeTailWeight α β t *
            ((1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3) := by ring
  calc
    (∑' r : ℕ, a r * (hyperbolicQuadCount α β ((2 : ℝ) ^ (r + 1) * u) : ℝ≥0∞))
      ≤ ∑' r : ℕ, ENNReal.ofReal (C_q * (2 : ℝ) ^ p₀ * completeTailWeight α β t *
          ((1 / 2 : ℝ) ^ r * ((r : ℝ) + 3) ^ 3)) :=
        Summable.tsum_le_tsum hr_le CompleteLattice.summable CompleteLattice.summable
    _ = ENNReal.ofReal (C * completeTailWeight α β t) := by
        have hsum_mul := hser_sum.mul_left (C_q * (2 : ℝ) ^ p₀ * completeTailWeight α β t)
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ mul_nonneg (mul_nonneg (by positivity) (completeTailWeight_nonneg α β t))
            (by positivity)) hsum_mul, tsum_mul_left]
        congr 1; dsimp [C, S₀]; ring

private lemma ennreal_mul_two_two (x y : ℝ≥0∞) : x * (2 * (2 * y)) = 4 * x * y := by ring

/-- Truncated `$L^p$` pointwise series bound for the 2D Cesàro weight array across all
`0 < α ≤ β ≤ 1` and `p ≥ max (1 / α) 2 + 1` (including `p = max (1 / α) 2 + 3` and all boundary
slices `m = 0, n = 0, k = m, l = n` in Theorem 4.1 sufficiency). -/
theorem cesaro_trunc_lp_2D_bound {α β p : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hp : max (1 / α) 2 + 1 ≤ p) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (∑' q : ℕ × ℕ, ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
        let w : ℝ := cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l) /
          (cesaroCoeff α q.1 * cesaroCoeff β q.2)
        if w * t ≤ 1 then ENNReal.ofReal ((w * t) ^ p) else 0) ≤
        ENNReal.ofReal (C * completeTailWeight α β t) := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  obtain ⟨B₁α, B₂α, D₁α, D₂α, hB₁α, hB₁₂α, hD₁α, hD₁₂α, hBα, hDα⟩ :=
    exists_pos_cesaroCoeff_all_nat_bounds hα0
  obtain ⟨B₁β, B₂β, D₁β, D₂β, hB₁β, hB₁₂β, hD₁β, hD₁₂β, hBβ, hDβ⟩ :=
    exists_pos_cesaroCoeff_all_nat_bounds hβ0
  have hB₂α : 0 < B₂α := lt_of_lt_of_le hB₁α hB₁₂α
  have hB₂β : 0 < B₂β := lt_of_lt_of_le hB₁β hB₁₂β
  have hD₂α : 0 < D₂α := lt_of_lt_of_le hD₁α hD₁₂α
  have hD₂β : 0 < D₂β := lt_of_lt_of_le hD₁β hD₁₂β
  obtain ⟨C_r, hC_r, hrpow⟩ := rpow_trunc_lp_2D_bound hα0 hαβ hβ1 hp
  let c_lo : ℝ := D₁α * D₁β / (B₂α * B₂β)
  let c_up : ℝ := D₂α * D₂β / (B₁α * B₁β)
  have hc_lo : 0 < c_lo := by positivity
  have hc_up : 0 < c_up := by positivity
  let c' : ℝ := max |c_lo| 1
  let K_scale : ℝ := max (c' ^ (1 / α)) (c' ^ 2) * (cesaroLogPlus c' + 1) ^ 3
  have hK_scale : 0 < K_scale := mul_pos
    (lt_of_lt_of_le (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) 2) (le_max_right _ _))
    (pow_pos (by linarith [one_le_cesaroLogPlus c']) 3)
  let C : ℝ := 16 * (c_up / c_lo) ^ p * C_r * K_scale
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  let t' : ℝ := c_lo * t
  have ht' : 0 ≤ t' := by positivity
  let rpowTerm : ℕ × ℕ → ℕ → ℕ → ℝ≥0∞ := fun q' k' l' ↦
    let v : ℝ := (k' : ℝ) ^ (α - 1) * (l' : ℝ) ^ (β - 1) / ((q'.1 : ℝ) ^ α * (q'.2 : ℝ) ^ β)
    if v * t' ≤ 1 then ENNReal.ofReal ((v * t') ^ p) else 0
  let F : ℕ × ℕ → ℝ≥0∞ := fun q' ↦
    ∑ k' ∈ Finset.Icc 1 q'.1, ∑ l' ∈ Finset.Icc 1 q'.2, rpowTerm q' k' l'
  have hq_le : ∀ q : ℕ × ℕ,
      (∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
        let w : ℝ := cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l) /
          (cesaroCoeff α q.1 * cesaroCoeff β q.2)
        if w * t ≤ 1 then ENNReal.ofReal ((w * t) ^ p) else 0) ≤
        ENNReal.ofReal (4 * (c_up / c_lo) ^ p) * F (max q.1 1, max q.2 1) := fun q ↦ by
    let ψ : ℝ → ℝ := fun u ↦
      let w : ℝ := u / (cesaroCoeff α q.1 * cesaroCoeff β q.2)
      if w * t ≤ 1 then (w * t) ^ p else 0
    have hψ_nn : ∀ u, 0 ≤ u → 0 ≤ ψ u := fun u hu ↦ by
      dsimp only [ψ]
      have hw_nn : 0 ≤ u / (cesaroCoeff α q.1 * cesaroCoeff β q.2) :=
        div_nonneg hu (mul_nonneg (cesaroCoeff_nonneg (by linarith) _)
          (cesaroCoeff_nonneg (by linarith) _))
      split_ifs
      · exact Real.rpow_nonneg (mul_nonneg hw_nn ht) p
      · exact le_rfl
    have hback : (∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
        let w : ℝ := cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l) /
          (cesaroCoeff α q.1 * cesaroCoeff β q.2)
        if w * t ≤ 1 then ENNReal.ofReal ((w * t) ^ p) else 0) =
        ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
          let w : ℝ := cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l /
            (cesaroCoeff α q.1 * cesaroCoeff β q.2)
          if w * t ≤ 1 then ENNReal.ofReal ((w * t) ^ p) else 0 := by
      have hreal := sum_cesaro_backward_eq α β (fun u _ ↦ ψ u) q.1 q.2
      have hconv : ∀ f : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ f k l) →
          ENNReal.ofReal (∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1), f k l) =
            ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1), ENNReal.ofReal (f k l) :=
        fun f hf ↦ by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hf k l]
          exact Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hf k l
      have h1 := congrArg ENNReal.ofReal hreal
      rw [hconv _ (fun _ _ ↦ hψ_nn _ (mul_nonneg (cesaroCoeff_nonneg (by linarith) _)
          (cesaroCoeff_nonneg (by linarith) _))),
        hconv _ (fun _ _ ↦ hψ_nn _ (mul_nonneg (cesaroCoeff_nonneg (by linarith) _)
          (cesaroCoeff_nonneg (by linarith) _)))] at h1
      refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_).trans
        (h1.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_))
      · dsimp only [ψ]; split_ifs <;> simp
      · dsimp only [ψ]; split_ifs <;> simp
    rw [hback]
    have hpt : ∀ k l : ℕ,
        (let w : ℝ := cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l /
          (cesaroCoeff α q.1 * cesaroCoeff β q.2)
        if w * t ≤ 1 then ENNReal.ofReal ((w * t) ^ p) else 0) ≤
        ENNReal.ofReal ((c_up / c_lo) ^ p) *
          rpowTerm (max q.1 1, max q.2 1) (max k 1) (max l 1) := fun k l ↦ by
      dsimp only [rpowTerm]
      let w : ℝ := cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l /
        (cesaroCoeff α q.1 * cesaroCoeff β q.2)
      let v : ℝ := ((max k 1 : ℕ) : ℝ) ^ (α - 1) * ((max l 1 : ℕ) : ℝ) ^ (β - 1) /
        (((max q.1 1 : ℕ) : ℝ) ^ α * ((max q.2 1 : ℕ) : ℝ) ^ β)
      have hv_pos : 0 < v := by dsimp [v]; positivity
      have hw_lo : c_lo * v ≤ w := by
        dsimp only [w, v, c_lo]
        have hnum := mul_le_mul (hDα k).1 (hDβ l).1 (by positivity)
          (cesaroCoeff_nonneg (by linarith) k)
        have hden := mul_le_mul (hBα q.1).2 (hBβ q.2).2
          (cesaroCoeff_nonneg (by linarith) q.2) (by positivity)
        have hden_pos : 0 < cesaroCoeff α q.1 * cesaroCoeff β q.2 :=
          mul_pos (cesaroCoeff_pos (by linarith) q.1) (cesaroCoeff_pos (by linarith) q.2)
        calc
          D₁α * D₁β / (B₂α * B₂β) *
              (((max k 1 : ℕ) : ℝ) ^ (α - 1) * ((max l 1 : ℕ) : ℝ) ^ (β - 1) /
                (((max q.1 1 : ℕ) : ℝ) ^ α * ((max q.2 1 : ℕ) : ℝ) ^ β))
            = (D₁α * ((max k 1 : ℕ) : ℝ) ^ (α - 1)) * (D₁β * ((max l 1 : ℕ) : ℝ) ^ (β - 1)) /
                ((B₂α * ((max q.1 1 : ℕ) : ℝ) ^ α) * (B₂β * ((max q.2 1 : ℕ) : ℝ) ^ β)) := by ring
          _ ≤ cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l /
                ((B₂α * ((max q.1 1 : ℕ) : ℝ) ^ α) * (B₂β * ((max q.2 1 : ℕ) : ℝ) ^ β)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l /
                (cesaroCoeff α q.1 * cesaroCoeff β q.2) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (cesaroCoeff_nonneg (by linarith) _)
                  (cesaroCoeff_nonneg (by linarith) _)) hden_pos hden
      have hw_up : w ≤ c_up * v := by
        dsimp only [w, v, c_up]
        have hnum := mul_le_mul (hDα k).2 (hDβ l).2
          (cesaroCoeff_nonneg (by linarith) l) (by positivity)
        have hden := mul_le_mul (hBα q.1).1 (hBβ q.2).1 (by positivity)
          (cesaroCoeff_nonneg (by linarith) q.1)
        calc
          cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l /
              (cesaroCoeff α q.1 * cesaroCoeff β q.2)
            ≤ (D₂α * ((max k 1 : ℕ) : ℝ) ^ (α - 1)) * (D₂β * ((max l 1 : ℕ) : ℝ) ^ (β - 1)) /
                (cesaroCoeff α q.1 * cesaroCoeff β q.2) :=
              div_le_div_of_nonneg_right hnum (by
                exact mul_nonneg (cesaroCoeff_nonneg (by linarith) _)
                  (cesaroCoeff_nonneg (by linarith) _))
          _ ≤ (D₂α * ((max k 1 : ℕ) : ℝ) ^ (α - 1)) * (D₂β * ((max l 1 : ℕ) : ℝ) ^ (β - 1)) /
                ((B₁α * ((max q.1 1 : ℕ) : ℝ) ^ α) * (B₁β * ((max q.2 1 : ℕ) : ℝ) ^ β)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = D₂α * D₂β / (B₁α * B₁β) *
                (((max k 1 : ℕ) : ℝ) ^ (α - 1) * ((max l 1 : ℕ) : ℝ) ^ (β - 1) /
                  (((max q.1 1 : ℕ) : ℝ) ^ α * ((max q.2 1 : ℕ) : ℝ) ^ β)) := by ring
      change (if w * t ≤ 1 then ENNReal.ofReal ((w * t) ^ p) else 0) ≤
        ENNReal.ofReal ((c_up / c_lo) ^ p) *
          (if v * t' ≤ 1 then ENNReal.ofReal ((v * t') ^ p) else 0)
      by_cases hwt : w * t ≤ 1
      · have hvt : v * t' ≤ 1 := by
          dsimp [t']
          linarith [mul_le_mul_of_nonneg_right hw_lo ht]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hwt h,
          ite_eq_left_iff.mpr fun h ↦ absurd hvt h, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hwt_le : w * t ≤ (c_up / c_lo) * (v * t') := by
          dsimp [t']
          have := mul_le_mul_of_nonneg_right hw_up ht
          calc
            w * t ≤ c_up * v * t := this
            _ = (c_up / c_lo) * (v * (c_lo * t)) := by field_simp [hc_lo.ne']
        have hw_nn : 0 ≤ w * t := mul_nonneg (le_trans (by positivity) hw_lo) ht
        exact (Real.rpow_le_rpow hw_nn hwt_le hp_pos.le).trans_eq
          (Real.mul_rpow (by positivity) (by positivity))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwt]
        exact bot_le
    calc
      _ ≤ ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
            ENNReal.ofReal ((c_up / c_lo) ^ p) *
              rpowTerm (max q.1 1, max q.2 1) (max k 1) (max l 1) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpt k l
      _ = ENNReal.ofReal ((c_up / c_lo) ^ p) *
            ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
              rpowTerm (max q.1 1, max q.2 1) (max k 1) (max l 1) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((c_up / c_lo) ^ p) *
            (2 * ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.Icc 1 (max q.2 1),
              rpowTerm (max q.1 1, max q.2 1) (max k 1) l) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦ sum_range_max_one_le_two_mul_sum_Icc_ennreal
            (fun l ↦ rpowTerm (max q.1 1, max q.2 1) (max k 1) l) q.2
      _ ≤ ENNReal.ofReal ((c_up / c_lo) ^ p) *
            (2 * (2 * F (max q.1 1, max q.2 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_range_max_one_le_two_mul_sum_Icc_ennreal
              (fun k ↦ ∑ l ∈ Finset.Icc 1 (max q.2 1), rpowTerm (max q.1 1, max q.2 1) k l) q.1)
            bot_le) bot_le
      _ = ENNReal.ofReal (4 * (c_up / c_lo) ^ p) * F (max q.1 1, max q.2 1) := by
          have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
          rw [ennreal_mul_two_two, h4, ← ENNReal.ofReal_mul (by norm_num)]
  have hscale_w : completeTailWeight α β t' ≤ K_scale * completeTailWeight α β t := by
    have := completeTailWeight_abs_mul_le hα0 β c_lo t
    rwa [abs_of_nonneg ht, show |c_lo * t| = t' from abs_of_nonneg ht'] at this
  calc
    _ ≤ ∑' q : ℕ × ℕ, ENNReal.ofReal (4 * (c_up / c_lo) ^ p) * F (max q.1 1, max q.2 1) :=
        Summable.tsum_le_tsum hq_le CompleteLattice.summable CompleteLattice.summable
    _ = ENNReal.ofReal (4 * (c_up / c_lo) ^ p) * ∑' q : ℕ × ℕ, F (max q.1 1, max q.2 1) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (4 * (c_up / c_lo) ^ p) * (4 * ∑' q : ℕ × ℕ, F q) :=
        mul_le_mul_of_nonneg_left (tsum_prod_max_one_le_four_mul_ennreal F) bot_le
    _ ≤ ENNReal.ofReal (4 * (c_up / c_lo) ^ p) *
          (4 * ENNReal.ofReal (C_r * completeTailWeight α β t')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrpow t' ht') bot_le) bot_le
    _ = ENNReal.ofReal (16 * (c_up / c_lo) ^ p * C_r * completeTailWeight α β t') := by
        have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
        rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * completeTailWeight α β t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          16 * (c_up / c_lo) ^ p * C_r * completeTailWeight α β t'
            ≤ 16 * (c_up / c_lo) ^ p * C_r * (K_scale * completeTailWeight α β t) :=
              mul_le_mul_of_nonneg_left hscale_w (by positivity)
          _ = C * completeTailWeight α β t := by dsimp [C]; ring

/-- Convenience form of `cesaro_trunc_lp_2D_bound` with right-hand side
`ENNReal.ofReal (C * (1 + completeTailWeight α β t))`. -/
theorem cesaro_trunc_lp_2D_le_one_add_bound {α β p : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    (hβ1 : β ≤ 1) (hp : max (1 / α) 2 + 1 ≤ p) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (∑' q : ℕ × ℕ, ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
        let w : ℝ := cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l) /
          (cesaroCoeff α q.1 * cesaroCoeff β q.2)
        if w * t ≤ 1 then ENNReal.ofReal ((w * t) ^ p) else 0) ≤
        ENNReal.ofReal (C * (1 + completeTailWeight α β t)) := by
  obtain ⟨C, hC, hbound⟩ := cesaro_trunc_lp_2D_bound hα0 hαβ hβ1 hp
  refine ⟨C, hC, fun t ht ↦ (hbound t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

end Papers.arxiv_0904_0538
