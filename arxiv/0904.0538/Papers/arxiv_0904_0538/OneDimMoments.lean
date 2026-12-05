module

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_0904_0538.CesaroMeans

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional Cesàro Moment Conditions and Series Estimates

Piecewise complete-convergence moment predicate `HasCompleteMoment1D`, auxiliary moment kernel
`momentKernel`, integrability and centering transfers, and elementary harmonic, power-series, and
pair-counting bounds supporting Theorem 1.1 (`\label{asconv}`, lines 292–299) and Theorem 1.2
(Gut 1993 Theorem 2.1, lines 313–324) of Allan Gut and Ulrich Stadtmüller, *Cesàro summation for
random fields* (`arXiv:0904.0538v1`, Section 1).

## Main declarations

* `Papers.«arxiv-0904.0538».HasCompleteMoment1D`, `hasCompleteMoment1D_def`,
  `hasCompleteMoment1D_lt_half`, `hasCompleteMoment1D_half`, `hasCompleteMoment1D_gt_half`.
* `Papers.«arxiv-0904.0538».integrable_of_integrable_abs_rpow`,
  `integrable_of_hasCompleteMoment1D`, `hasCompleteMoment1D_sub_const`.
* `Papers.«arxiv-0904.0538».tail_count_bound`, `trunc_part0_bound`, `trunc_part1_bound`,
  `cesaro_l2_weight_sum_summable`, `tail_count_lower_bound`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 1):
* Theorem 1.2 moment conditions (lines 319–322): `HasCompleteMoment1D`,
  `integrable_of_hasCompleteMoment1D`, `momentKernel`.
* Series and pair-counting estimates for Theorems 1.1 and 1.2 (lines 292–324): `tail_count_bound`,
  `trunc_part0_bound`, `trunc_part1_bound`, `cesaro_l2_weight_sum_summable`,
  `tail_count_lower_bound`.

## Formalization notes

None in this file; see `Papers/arxiv-0904.0538/README.md` for the normalization factor in
Theorem 1.2 (`main.tex` line 316, `arXiv:0904.0538v1`).
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Complete-Convergence Moment Predicate and Integrability Helpers -/

/-- Piecewise one-dimensional complete-convergence moment condition for $\alpha > 0$:
$\mathbb{E}|X_0|^{1/\alpha} < \infty$ ($0 < \alpha < 1/2$),
$\mathbb{E}[|X_0|^2 \log^+ |X_0|] < \infty$ ($\alpha = 1/2$), and
$\mathbb{E}|X_0|^2 < \infty$ ($1/2 < \alpha$). -/
def HasCompleteMoment1D (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) : Prop :=
  if α < 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
  else if α = 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P
  else Integrable (fun ω ↦ |X₀ ω| ^ 2) P

/-- Definitional unfolding of `HasCompleteMoment1D`. -/
theorem hasCompleteMoment1D_def (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) : HasCompleteMoment1D α P X₀ =
      (if α < 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
      else if α = 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P
      else Integrable (fun ω ↦ |X₀ ω| ^ 2) P) := by rfl

/-- Biconditional unfolding of `HasCompleteMoment1D`. -/
@[simp, grind =]
theorem hasCompleteMoment1D_iff (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) : HasCompleteMoment1D α P X₀ ↔
      (if α < 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P
      else if α = 1 / 2 then Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P
      else Integrable (fun ω ↦ |X₀ ω| ^ 2) P) := Iff.rfl

/-- Characterization of `HasCompleteMoment1D` for $\alpha < 1 / 2$. -/
@[grind =]
theorem hasCompleteMoment1D_lt_half {α : ℝ} (hα : α < 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasCompleteMoment1D α P X₀ ↔ Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P := by
  rw [hasCompleteMoment1D_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- Characterization of `HasCompleteMoment1D` at $\alpha = 1 / 2$. -/
@[grind =]
theorem hasCompleteMoment1D_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasCompleteMoment1D (1 / 2) P X₀ ↔
      Integrable (fun ω ↦ |X₀ ω| ^ 2 * cesaroLogPlus |X₀ ω|) P := by
  rw [hasCompleteMoment1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Characterization of `HasCompleteMoment1D` for $1 / 2 < \alpha$. -/
@[grind =]
theorem hasCompleteMoment1D_gt_half {α : ℝ} (hα : 1 / 2 < α) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → ℝ) :
    HasCompleteMoment1D α P X₀ ↔ Integrable (fun ω ↦ |X₀ ω| ^ 2) P := by
  rw [hasCompleteMoment1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne']

private lemma rpow_le_one_add_rpow {x p q : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) :
    x ^ p ≤ 1 + x ^ q := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hp).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx q))
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hpq).trans (le_add_of_nonneg_left zero_le_one)

private lemma rpow_cancel_inv {x a : ℝ} (hx : 0 ≤ x) (ha : a ≠ 0) : (x ^ a) ^ (1 / a) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel ha, Real.rpow_one]

private lemma rpow_inv_cancel {x a : ℝ} (hx : 0 ≤ x) (ha : a ≠ 0) : (x ^ (1 / a)) ^ a = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel ha, Real.rpow_one]

private lemma rpow_div_rpow_sub_eq {t c p q : ℝ} (ht : 0 < t) (hc : 0 < c) :
    t ^ p * (t / c) ^ (q - p) = c ^ (p - q) * t ^ q := by
  rw [Real.div_rpow ht.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, neg_sub]
  calc t ^ p * (t ^ (q - p) * c ^ (p - q)) = c ^ (p - q) * (t ^ p * t ^ (q - p)) := by ring
    _ = c ^ (p - q) * t ^ q := by rw [← Real.rpow_add ht, add_sub_cancel]

/-- Quasi-triangle bound $|a + b|^p \le 2^p (|a|^p + |b|^p)$ for $p \ge 0$. -/
lemma abs_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  calc |a + b| ^ p ≤ (|a| + |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp
    _ ≤ (2 * max |a| |b|) ^ p := Real.rpow_le_rpow (by positivity)
        (by linarith [le_max_left |a| |b|, le_max_right |a| |b|]) hp
    _ = (2 : ℝ) ^ p * (max |a| |b|) ^ p := Real.mul_rpow zero_le_two (by positivity)
    _ ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := mul_le_mul_of_nonneg_left (by
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
      (by positivity)

/-- Subadditivity up to a constant for $x \mapsto |x|^2 \log^+|x|$. -/
lemma sq_cesaroLogPlus_add_le (a b : ℝ) :
    |a + b| ^ 2 * cesaroLogPlus |a + b| ≤
      4 * (cesaroLogPlus 2 + 1) * (|a| ^ 2 * cesaroLogPlus |a| + |b| ^ 2 * cesaroLogPlus |b|) := by
  let m : ℝ := max |a| |b|
  have hle : |a + b| ≤ 2 * m := by
    linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|]
  have hm0 : 0 ≤ m := (abs_nonneg a).trans (le_max_left |a| |b|)
  have h1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hle 2)
    (cesaroLogPlus_le_cesaroLogPlus (abs_nonneg _) hle) (cesaroLogPlus_nonneg _) (by positivity)
  have h2 : (2 * m) ^ 2 * cesaroLogPlus (2 * m) ≤
      4 * (cesaroLogPlus 2 + 1) * (m ^ 2 * cesaroLogPlus m) := by
    rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left (cesaroLogPlus_const_mul_le zero_le_two hm0)
      (by positivity)).trans_eq (by ring)
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (by linarith [cesaroLogPlus_nonneg 2]))))
  rcases le_total |a| |b| with h | h
  · rw [show m = |b| from max_eq_right h]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (cesaroLogPlus_nonneg _))
  · rw [show m = |a| from max_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (cesaroLogPlus_nonneg _))

/-- On a finite measure space, `L^p` integrability (`1 ≤ p`) implies `Integrable`. -/
theorem integrable_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℝ} (hp : 1 ≤ p) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : Integrable (fun ω ↦ |X₀ ω| ^ p) P) : Integrable X₀ P := by
  refine ((integrable_const (1 : ℝ)).add hmom).mono' hX₀.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  simpa using rpow_le_one_add_rpow (abs_nonneg (X₀ ω)) zero_le_one hp

/-- On a finite measure space, `HasCompleteMoment1D α P X₀` ($\alpha > 0$) implies `Integrable`. -/
theorem integrable_of_hasCompleteMoment1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α : ℝ} (hα0 : 0 < α) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : HasCompleteMoment1D α P X₀) : Integrable X₀ P := by
  rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
  · rw [hasCompleteMoment1D_lt_half hlt] at hmom
    exact integrable_of_integrable_abs_rpow ((one_le_div hα0).mpr (hlt.le.trans (by norm_num)))
      hX₀ hmom
  · rw [hasCompleteMoment1D_half] at hmom
    refine ((integrable_const (1 : ℝ)).add hmom).mono' hX₀.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have h1 := rpow_le_one_add_rpow (abs_nonneg (X₀ ω)) zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
    have h2 := le_mul_of_one_le_right (sq_nonneg |X₀ ω|) (one_le_cesaroLogPlus |X₀ ω|)
    rw [Real.rpow_one, Real.rpow_two] at h1; linarith
  · rw [hasCompleteMoment1D_gt_half hgt] at hmom
    exact integrable_of_integrable_abs_rpow (by norm_num : (1 : ℝ) ≤ 2) hX₀
      (by simpa only [Real.rpow_two] using hmom)

/-- Almost-everywhere congruence invariance of `HasCompleteMoment1D`. -/
lemma hasCompleteMoment1D_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {X₀ X₀' : Ω → ℝ} (h : X₀ =ᵐ[P] X₀') :
    HasCompleteMoment1D α P X₀ ↔ HasCompleteMoment1D α P X₀' := by
  rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
  · simp only [hasCompleteMoment1D_lt_half hlt]
    exact integrable_congr (h.mono fun _ hx ↦ by simp [hx])
  · simp only [hasCompleteMoment1D_half]; exact integrable_congr (h.mono fun _ hx ↦ by simp [hx])
  · simp only [hasCompleteMoment1D_gt_half hgt]
    exact integrable_congr (h.mono fun _ hx ↦ by simp [hx])

/-- `HasCompleteMoment1D α P X₀` ($\alpha > 0$) on a finite measure space implies `L^2`
integrability. -/
lemma integrable_sq_of_hasCompleteMoment1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α : ℝ} (hα0 : 0 < α) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : HasCompleteMoment1D α P X₀) : Integrable (fun ω ↦ |X₀ ω| ^ 2) P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ |X₀ ω| ^ 2) P :=
    ((continuous_abs.pow 2).measurable.comp_aemeasurable hX₀).aestronglyMeasurable
  rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
  · rw [hasCompleteMoment1D_lt_half hlt] at hmom
    refine ((integrable_const (1 : ℝ)).add hmom).mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    simpa only [Real.rpow_two] using rpow_le_one_add_rpow (abs_nonneg (X₀ ω)) (by norm_num)
      ((le_div_iff₀ hα0).mpr (by linarith : (2 : ℝ) * α ≤ 1))
  · rw [hasCompleteMoment1D_half] at hmom
    refine hmom.mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_cesaroLogPlus _)
  · rwa [hasCompleteMoment1D_gt_half hgt] at hmom

/-- Stability of $p$-th absolute moment integrability ($p > 0$) under centering on a finite measure
space. -/
lemma integrable_abs_sub_const_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℝ} (hp : 0 < p) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : Integrable (fun ω ↦ |X₀ ω| ^ p) P) (μ : ℝ) :
    Integrable (fun ω ↦ |X₀ ω - μ| ^ p) P := by
  refine ((hmom.add (integrable_const (|μ| ^ p))).const_mul ((2 : ℝ) ^ p)).mono'
    ((((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hp.le).measurable.comp_aemeasurable hX₀).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Pi.add_apply]
  simpa [sub_eq_add_neg, abs_neg] using abs_add_rpow_le hp.le (X₀ ω) (-μ)

/-- Stability of $p$-th absolute moment integrability ($p > 0$) under independent-copy
symmetrization on `Ω × Ω`. -/
lemma integrable_abs_symmDiff_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℝ} (hp : 0 < p) {Y₀ : Ω → ℝ} (hY₀ : AEMeasurable Y₀ P)
    (hmom : Integrable (fun ω ↦ |Y₀ ω| ^ p) P) :
    Integrable (fun q : Ω × Ω ↦ |Y₀ q.1 - Y₀ q.2| ^ p) (P.prod P) := by
  refine (((hmom.comp_fst P).add (hmom.comp_snd P)).const_mul ((2 : ℝ) ^ p)).mono'
    (((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).measurable.comp_aemeasurable
      ((hY₀.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hY₀.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).aestronglyMeasurable)
    (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Pi.add_apply]
  simpa [sub_eq_add_neg, abs_neg] using abs_add_rpow_le hp.le (Y₀ q.1) (-Y₀ q.2)

/-- Stability of `HasCompleteMoment1D` ($\alpha > 0$) under centering on a finite measure space. -/
lemma hasCompleteMoment1D_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {α : ℝ} (hα0 : 0 < α) {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hmom : HasCompleteMoment1D α P X₀) (μ : ℝ) :
    HasCompleteMoment1D α P (fun ω ↦ X₀ ω - μ) := by
  rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
  · rw [hasCompleteMoment1D_lt_half hlt] at hmom ⊢
    exact integrable_abs_sub_const_rpow (by positivity) hX₀ hmom μ
  · rw [hasCompleteMoment1D_half] at hmom ⊢
    refine ((hmom.add (integrable_const (|μ| ^ 2 * cesaroLogPlus |μ|))).const_mul
        (4 * (cesaroLogPlus 2 + 1))).mono'
      ((((continuous_abs.pow 2).mul (continuous_cesaroLogPlus.comp continuous_abs)).comp
        (continuous_id.sub continuous_const)).measurable.comp_aemeasurable
        hX₀).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cesaroLogPlus_nonneg _)), Pi.add_apply]
    simpa [sub_eq_add_neg, abs_neg] using sq_cesaroLogPlus_add_le (X₀ ω) (-μ)
  · rw [hasCompleteMoment1D_gt_half hgt] at hmom ⊢
    simpa only [Real.rpow_two] using
      integrable_abs_sub_const_rpow zero_lt_two hX₀ (by simpa only [Real.rpow_two] using hmom) μ

/-- Nonnegative dominating moment kernel associated with `HasCompleteMoment1D`:
$1 + t^{1/\alpha}$ ($\alpha < 1/2$), $1 + t^2 \log^+ t$ ($\alpha = 1/2$), and $1 + t^2$
($1/2 < \alpha$). -/
noncomputable def momentKernel (α t : ℝ) : ℝ :=
  if α < 1 / 2 then 1 + t ^ (1 / α)
  else if α = 1 / 2 then 1 + t ^ 2 * cesaroLogPlus t else 1 + t ^ 2

/-- Definitional unfolding of `momentKernel`. -/
theorem momentKernel_def (α : ℝ) : momentKernel α = fun t ↦
    if α < 1 / 2 then 1 + t ^ (1 / α)
    else if α = 1 / 2 then 1 + t ^ 2 * cesaroLogPlus t else 1 + t ^ 2 := by rfl

/-- Pointwise evaluation of `momentKernel`. -/
@[simp, grind =]
theorem momentKernel_apply (α t : ℝ) : momentKernel α t =
    (if α < 1 / 2 then 1 + t ^ (1 / α)
    else if α = 1 / 2 then 1 + t ^ 2 * cesaroLogPlus t else 1 + t ^ 2) := by rfl

/-- Evaluation of `momentKernel` for $\alpha < 1 / 2$. -/
@[grind =]
theorem momentKernel_lt_half {α : ℝ} (hα : α < 1 / 2) (t : ℝ) :
    momentKernel α t = 1 + t ^ (1 / α) := by
  rw [momentKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- Evaluation of `momentKernel` at $\alpha = 1 / 2$. -/
@[grind =]
theorem momentKernel_half (t : ℝ) : momentKernel (1 / 2) t = 1 + t ^ 2 * cesaroLogPlus t := by
  rw [momentKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Evaluation of `momentKernel` for $1 / 2 < \alpha$. -/
@[grind =]
theorem momentKernel_gt_half {α : ℝ} (hα : 1 / 2 < α) (t : ℝ) : momentKernel α t = 1 + t ^ 2 := by
  rw [momentKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne']

/-- Lower bound `1 ≤ momentKernel α t` for `0 ≤ t`. -/
lemma momentKernel_pos {α t : ℝ} (ht : 0 ≤ t) : 1 ≤ momentKernel α t := by
  rw [momentKernel_apply]; split_ifs
  · linarith [Real.rpow_nonneg ht (1 / α)]
  · linarith [mul_nonneg (sq_nonneg t) (cesaroLogPlus_nonneg t)]
  · linarith [sq_nonneg t]

/-- Monotonicity of `momentKernel α` on `[0, ∞)` for $\alpha > 0$. -/
lemma momentKernel_mono {α s t : ℝ} (hα0 : 0 < α) (hs : 0 ≤ s) (hst : s ≤ t) :
    momentKernel α s ≤ momentKernel α t := by
  rw [momentKernel_apply, momentKernel_apply]; split_ifs
  · gcongr
  · nlinarith [cesaroLogPlus_le_cesaroLogPlus hs hst, pow_le_pow_left₀ hs hst 2, sq_nonneg s,
      cesaroLogPlus_nonneg s, cesaroLogPlus_nonneg t]
  · gcongr

/-- Measurability of `x ↦ momentKernel α (c * |x|)` for $\alpha > 0$. -/
lemma measurable_momentKernel_const_mul_abs {α : ℝ} (hα0 : 0 < α) (c : ℝ) :
    Measurable (fun x : ℝ ↦ momentKernel α (c * |x|)) := by
  simp_rw [momentKernel_apply]; split_ifs
  · exact measurable_const.add ((continuous_const.mul continuous_abs).rpow_const fun _ ↦
      Or.inr (by positivity)).measurable
  · exact measurable_const.add (((continuous_const.mul continuous_abs).pow 2).mul
      (continuous_cesaroLogPlus.comp (continuous_const.mul continuous_abs))).measurable
  · exact measurable_const.add ((continuous_const.mul continuous_abs).pow 2).measurable

/-- Pointwise bound $1 + t^{1/\alpha} \le 2 \cdot \mathrm{momentKernel}(\alpha, t)$ for
$\alpha > 0$ and $t \ge 0$. -/
lemma one_add_rpow_le_momentKernel {α t : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t) :
    1 + t ^ (1 / α) ≤ 2 * momentKernel α t := by
  rw [momentKernel_apply]; split_ifs with h1 h2
  · linarith [Real.rpow_nonneg ht (1 / α)]
  · subst h2; rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
    nlinarith [sq_nonneg t, one_le_cesaroLogPlus t]
  · have hle2 : 1 / α ≤ 2 :=
      (div_le_iff₀ hα0).mpr (by linarith [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)])
    have hr := rpow_le_one_add_rpow ht (by positivity) hle2
    rw [Real.rpow_two] at hr; linarith [sq_nonneg t]

private lemma one_add_sq_le_momentKernel {α t : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t) :
    1 + t ^ 2 ≤ 2 * momentKernel α t := by
  rw [momentKernel_apply]; split_ifs with h1 h2
  · have hr := rpow_le_one_add_rpow ht (by norm_num)
      ((le_div_iff₀ hα0).mpr (by linarith : (2 : ℝ) * α ≤ 1))
    rw [Real.rpow_two] at hr; linarith [Real.rpow_nonneg ht (1 / α)]
  · nlinarith [sq_nonneg t, one_le_cesaroLogPlus t]
  · linarith [sq_nonneg t]

/-- Integrability of `momentKernel α (|X₀ ω| / c)` under `HasCompleteMoment1D α P X₀`. -/
lemma integrable_momentKernel_of_hasCompleteMoment1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α : ℝ} (hα0 : 0 < α) {X₀ : Ω → ℝ}
    (hX₀ : AEMeasurable X₀ P) (hmom : HasCompleteMoment1D α P X₀) (c : ℝ) (hc : 0 < c) :
    Integrable (fun ω ↦ momentKernel α (|X₀ ω| / c)) P := by
  have hc1 : HasCompleteMoment1D α P (fun ω ↦ X₀ ω / c) := by
    rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
    · rw [hasCompleteMoment1D_lt_half hlt] at hmom ⊢
      have heq : (fun ω ↦ |X₀ ω / c| ^ (1 / α)) = fun ω ↦ c ^ (-(1 / α)) * |X₀ ω| ^ (1 / α) :=
        funext fun ω ↦ by rw [abs_div, abs_of_pos hc, Real.div_rpow (abs_nonneg _) hc.le,
          div_eq_mul_inv, ← Real.rpow_neg hc.le, mul_comm]
      rw [heq]; exact hmom.const_mul _
    · rw [hasCompleteMoment1D_half] at hmom ⊢
      refine (hmom.const_mul (c ^ (-2 : ℝ) * (cesaroLogPlus c⁻¹ + 1))).mono'
        (((((continuous_abs.pow 2).mul (continuous_cesaroLogPlus.comp continuous_abs)).comp
          (continuous_id.div_const c)).measurable.comp_aemeasurable hX₀).aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cesaroLogPlus_nonneg _)), abs_div,
        abs_of_pos hc, div_pow, div_eq_mul_inv, ← Real.rpow_natCast c 2, Nat.cast_ofNat,
        ← Real.rpow_neg hc.le]
      have hlog := cesaroLogPlus_const_mul_le (inv_nonneg.mpr hc.le) (abs_nonneg (X₀ ω))
      rw [← div_eq_inv_mul] at hlog
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)
    · rw [hasCompleteMoment1D_gt_half hgt] at hmom ⊢
      have heq : (fun ω ↦ |X₀ ω / c| ^ 2) = fun ω ↦ (c ^ 2)⁻¹ * |X₀ ω| ^ 2 := funext fun ω ↦ by
        rw [abs_div, abs_of_pos hc, div_pow, div_eq_inv_mul]
      rw [heq]; exact hmom.const_mul _
  simp_rw [fun ω ↦ (by rw [abs_div, abs_of_pos hc] : |X₀ ω| / c = |X₀ ω / c|), momentKernel_apply]
  split_ifs with h1 h2
  · exact (integrable_const 1).add ((hasCompleteMoment1D_lt_half h1 P _).mp hc1)
  · subst h2; exact (integrable_const 1).add ((hasCompleteMoment1D_half P _).mp hc1)
  · exact (integrable_const 1).add ((hasCompleteMoment1D_gt_half
      (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)) P _).mp hc1)

/-- First Borel–Cantelli lemma in `Filter.Frequently` form for `Measure.real`. -/
lemma ae_not_frequently_of_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E : ℕ → Set Ω} (hsum : Summable (fun n ↦ P.real (E n))) :
    ∀ᵐ ω ∂P, ¬ ∃ᶠ n in atTop, ω ∈ E n := by
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
    rw [ae_iff]; simpa [Classical.not_not] using measure_limsup_eq_zero_of_summable_measureReal hsum
  filter_upwards [hae] with ω hω hfreq
  refine hω ?_; rw [limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
  intro i; obtain ⟨b, hab, hb⟩ := Filter.frequently_atTop.mp hfreq i; exact ⟨b, hab, hb⟩

/-- Uniqueness of deterministic limits in probability on a probability space. -/
lemma prob_eq_prob_of_tendsto_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {μ ν : ℝ}
    (hμ : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |Z n ω - μ|}) atTop (𝓝 0))
    (hν : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |Z n ω - ν|}) atTop (𝓝 0)) : μ = ν := by
  by_contra hne
  let ε : ℝ := |μ - ν| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have h1 : ∀ n, 1 ≤ P.real {ω | ε < |Z n ω - μ|} + P.real {ω | ε < |Z n ω - ν|} := fun n ↦ by
    have hcov : (univ : Set Ω) ⊆ {ω | ε < |Z n ω - μ|} ∪ {ω | ε < |Z n ω - ν|} := fun ω _ ↦ by
      by_contra hnot; simp only [mem_union, mem_ofPred_eq] at hnot; push Not at hnot
      have htri := abs_add_le (μ - Z n ω) (Z n ω - ν)
      rw [show (μ - Z n ω) + (Z n ω - ν) = μ - ν by ring, abs_sub_comm μ (Z n ω)] at htri
      linarith [show ε = |μ - ν| / 3 from rfl]
    exact probReal_univ.symm.trans_le ((measureReal_mono hcov).trans (measureReal_union_le _ _))
  exact absurd (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (hμ ε hε).add (hν ε hε)) h1) (by norm_num)

/-- Reindexing `∑ j ∈ Finset.Icc 1 n, f j` as `∑ k ∈ Finset.range n, f (k + 1)`. -/
lemma sum_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  have hset : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨a, ha, haj⟩ ↦ by omega⟩
  rw [hset, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Bounding an `ℝ≥0∞` series by separating `n = 0` and dominating `n ≥ 1`. -/
lemma ennreal_tsum_le_zero_add_pos (f g : ℕ → ℝ≥0∞) (hg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) :
    (∑' n : ℕ, f n) ≤ f 0 + ∑' n : ℕ, g n := by
  refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
  cases M with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', add_comm, ← sum_Icc_eq_sum_range f m]
    exact add_le_add le_rfl ((Finset.sum_le_sum fun n hn ↦ hg n (Finset.mem_Icc.mp hn).1).trans
      (sum_le_tsum (Finset.Icc 1 m)))

private lemma tsum_finset_Icc_comm (f : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑ j ∈ Finset.Icc 1 n, f n j) =
      ∑' j : ℕ, if 1 ≤ j then ∑' n : ℕ, (if j ≤ n then f n j else 0) else 0 := by
  have h1 : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, f n j) =
      fun n : ℕ ↦ ∑' j : ℕ, (if 1 ≤ j ∧ j ≤ n then f n j else 0) := funext fun n ↦ by
    rw [tsum_eq_sum (s := Finset.Icc 1 n)]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        simp [(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2]
    · intro j hj; simp only [Finset.mem_Icc, not_and, not_le] at hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr (hj h.1))
  rw [h1, tsum_comm]; exact tsum_congr fun j ↦ by by_cases hj : 1 ≤ j <;> simp [hj]

/-- Pointwise Cesàro weight decay $A_{n-k}^{\alpha-1} / A_n^\alpha \to 0$ as $n \to \infty$ for
fixed $k$ when $0 < \alpha \le 1$. -/
lemma tendsto_cesaroWeight_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_; simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ)))
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (cesaroCoeff_tendsto_atTop hα0))
    (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  have hpos : 0 < cesaroCoeff α n := cesaroCoeff_pos (by linarith) n
  rw [abs_of_nonneg (div_nonneg (cesaroCoeff_nonneg (by linarith) (n - k)) hpos.le)]
  exact div_le_div_of_nonneg_right (cesaroCoeff_sub_one_le_one hα0.le hα1 _) hpos.le

/-! ### 2. Elementary Series, Harmonic, and Pair-Counting Bounds -/

private lemma Icc_one_eq_Ico (M : ℕ) : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

private lemma rpow_neg_step_le_of_pos {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
      ((k + 1 : ℕ) : ℝ) ^ (-q) ≤ c ^ (-q) ∧
      ((k + 1 : ℕ) : ℝ) ^ (1 - q) - (k : ℝ) ^ (1 - q) = (1 - q) * c ^ (-q) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - q))
    (fun t ↦ (1 - q) * t ^ (1 - q - 1)) (lt_add_one (k : ℝ))
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hk0.trans_le ht.1).ne')
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hk0.trans ht.1).ne')
  rw [show 1 - q - 1 = -q by ring, add_sub_cancel_left, div_one] at hslope
  push_cast at hslope ⊢
  exact ⟨c, hc, Real.rpow_le_rpow_of_nonpos (hk0.trans hc.1) hc.2.le (by linarith), hslope.symm⟩

private lemma sum_Ico_rpow_neg_le {q : ℝ} (hq : 1 < q) {N M : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico N M, (n : ℝ) ^ (-q) ≤ (1 + 1 / (q - 1)) * (N : ℝ) ^ (1 - q) := by
  rcases le_or_gt M N with hMN | _
  · rw [Finset.Ico_eq_empty_of_le hMN, Finset.sum_empty]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · have hsplit : Finset.Ico N M = insert N (Finset.Ico (N + 1) (M - 1 + 1)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp),
      ← Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) ^ (-q)) N (M - 1) 1]
    have hstep : ∀ k ∈ Finset.Ico N (M - 1),
        ((k + 1 : ℕ) : ℝ) ^ (-q) ≤
          (-((k + 1 : ℕ) : ℝ) ^ (1 - q) - -((k : ℝ) ^ (1 - q))) / (q - 1) := fun k hk ↦ by
      obtain ⟨_, _, _, hslope⟩ := rpow_neg_step_le_of_pos (q := q) (by linarith)
        (hN.trans (Finset.mem_Ico.mp hk).1)
      exact (le_div_iff₀ (sub_pos.mpr hq)).mpr (by nlinarith)
    have htele : ∑ k ∈ Finset.Ico N (M - 1), ((k + 1 : ℕ) : ℝ) ^ (-q) ≤
        (1 / (q - 1)) * (N : ℝ) ^ (1 - q) := by
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [← Finset.sum_div,
        Finset.sum_Ico_sub (fun k : ℕ ↦ -((k : ℝ) ^ (1 - q))) (by omega : N ≤ M - 1),
        neg_sub_neg, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sub_pos.mpr hq).le
    have hNle : (N : ℝ) ^ (-q) ≤ (N : ℝ) ^ (1 - q) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
    linarith

private lemma tsum_rpow_neg_ite_le {q : ℝ} (hq : 1 < q) (A : ℝ) :
    ∑' n : ℕ, (if 1 ≤ n ∧ A ≤ (n : ℝ) then ENNReal.ofReal ((n : ℝ) ^ (-q)) else 0) ≤
      ENNReal.ofReal ((1 + 1 / (q - 1)) * (2 : ℝ) ^ (q - 1) * (max A 1) ^ (1 - q)) := by
  let B : ℝ := max A 1
  have hB1 : 1 ≤ B := le_max_right A 1
  let N : ℕ := ⌊B⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hB1)
  have hBN : B ≤ 2 * (N : ℝ) := by
    have h1 := Nat.lt_floor_add_one B; have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hpowN : (N : ℝ) ^ (1 - q) ≤ (2 : ℝ) ^ (q - 1) * B ^ (1 - q) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (show B / 2 ≤ (N : ℝ) by linarith)
      (by linarith)).trans_eq ?_
    rw [Real.div_rpow (zero_lt_one.trans_le hB1).le zero_le_two, div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, neg_sub, mul_comm]
  refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset (t := Finset.Ico N M) fun n hn ↦ ?_).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact Finset.mem_Ico.mpr
      ⟨(Nat.floor_mono (max_le hn.2.2 (Nat.one_le_cast.mpr hn.2.1))).trans_eq
        (Nat.floor_natCast n), hn.1⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _]
    exact ENNReal.ofReal_le_ofReal ((sum_Ico_rpow_neg_le hq hN1).trans
      ((mul_le_mul_of_nonneg_left hpowN (by positivity)).trans_eq (by ring)))

/-- Upper bound on partial power sums $\sum_{k=1}^M k^{-r}$ for $0 \le r < 1$. -/
lemma sum_Icc_rpow_neg_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-r) ≤ (1 + 1 / (1 - r)) * (M : ℝ) ^ (1 - r) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Real.zero_rpow (by linarith : 1 - r ≠ 0)]
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ico (1 + 1) (M + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow,
      ← Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) ^ (-r)) 1 M 1]
    have htele : ∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ) ^ (-r) ≤
        (1 / (1 - r)) * (M : ℝ) ^ (1 - r) := by
      rcases hr0.eq_or_lt with rfl | hr_pos
      · simp
      · have hstep : ∀ k ∈ Finset.Ico 1 M,
            ((k + 1 : ℕ) : ℝ) ^ (-r) ≤
              (((k + 1 : ℕ) : ℝ) ^ (1 - r) - (k : ℝ) ^ (1 - r)) / (1 - r) := fun k hk ↦ by
          obtain ⟨_, _, _, hslope⟩ := rpow_neg_step_le_of_pos hr_pos (Finset.mem_Ico.mp hk).1
          exact (le_div_iff₀ (sub_pos.mpr hr1)).mpr (by nlinarith)
        refine (Finset.sum_le_sum hstep).trans ?_
        rw [← Finset.sum_div, Finset.sum_Ico_sub (fun j : ℕ ↦ (j : ℝ) ^ (1 - r)) hM,
          Nat.cast_one, Real.one_rpow, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hr1).le
    have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 - r) :=
      Real.one_le_rpow (by exact_mod_cast hM) (by linarith)
    linarith [add_le_add hM1 htele]

/-- Harmonic sum bound $\sum_{k=1}^M k^{-1} \le 2 \log^+ M$. -/
lemma sum_Icc_inv_le_cesaroLogPlus (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ ≤ 2 * cesaroLogPlus (M : ℝ) := by
  rcases Nat.lt_trichotomy M 1 with hM0 | rfl | _
  · rw [show M = 0 by omega]; simp
  · simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ico (1 + 1) (M + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, inv_one,
      ← Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ)⁻¹) 1 M 1]
    have hstep : ∀ k ∈ Finset.Ico 1 M,
        ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := fun k hk ↦ by
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 (by positivity : (0 : ℝ) < k + 1))
      rw [Real.log_div hk0.ne' (by positivity : ((k : ℝ) + 1) ≠ 0)] at hlog
      have hrew : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k : ℝ) + 1)⁻¹ := by field_simp; ring
      push_cast; linarith
    have htele : ∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (M : ℝ) :=
      (Finset.sum_le_sum hstep).trans_eq (by
        rw [Finset.sum_Ico_sub (fun j : ℕ ↦ Real.log (j : ℝ)) (by omega : 1 ≤ M)]; simp)
    rw [cesaroLogPlus_def]
    linarith [le_max_left (Real.log (M : ℝ)) 1, le_max_right (Real.log (M : ℝ)) 1]

private lemma log_add_one_le_sum_Icc_inv (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos M with rfl | _
  · simp
  · rw [Icc_one_eq_Ico]
    have hstep : ∀ k ∈ Finset.Ico 1 (M + 1),
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := fun k hk ↦ by
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < k + 1) hk0)
      rw [Real.log_div (by positivity : ((k : ℝ) + 1) ≠ 0) hk0.ne'] at hlog
      have hrew : ((k : ℝ) + 1) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by field_simp [hk0.ne']; ring
      push_cast; linarith
    have hsum_eq : ∑ k ∈ Finset.Ico 1 (M + 1),
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log ((M : ℝ) + 1) := by
      rw [Finset.sum_Ico_sub (fun j : ℕ ↦ Real.log (j : ℝ)) (by omega : 1 ≤ M + 1)]
      push_cast; simp
    exact hsum_eq ▸ Finset.sum_le_sum hstep

/-- Subpolynomial bound $\log^+ t \le 4 t^{1/4}$ for $t \ge 1$. -/
lemma cesaroLogPlus_le_four_rpow {t : ℝ} (ht : 1 ≤ t) :
    cesaroLogPlus t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (1 / 4 : ℝ))
  rw [Real.log_rpow ht0] at hlog; rw [cesaroLogPlus_def]
  exact max_le (by linarith) (by linarith [Real.one_le_rpow ht (by norm_num : (0 : ℝ) ≤ 1 / 4)])

private lemma mul_sum_Icc_rpow_one_sub_inv_le {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      t ^ (1 / α) * ∑ k ∈ Finset.Icc 1 ⌊t / c⌋₊, (k : ℝ) ^ (1 - 1 / α) ≤
        C * momentKernel α t := by
  rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
  · have hq : 1 < 1 / α - 1 := by
      have := (lt_div_iff₀ hα0).mpr (by linarith : 2 * α < 1); linarith
    have h2sub : 0 < 1 / α - 2 := by linarith
    have hC0 : 0 < 1 + 1 / (1 / α - 2) := by positivity
    refine ⟨1 + 1 / (1 / α - 2), hC0, fun t ht ↦ ?_⟩
    let M : ℕ := ⌊t / c⌋₊
    have hsum_le : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α) ≤ 1 + 1 / (1 / α - 2) := by
      rcases Nat.eq_zero_or_pos M with hM0 | _
      · rw [hM0, Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact hC0.le
      · rw [Icc_one_eq_Ico]
        refine (Finset.sum_congr rfl fun k _ ↦ by
          congr 1; ring : ∑ k ∈ Finset.Ico 1 (M + 1), (k : ℝ) ^ (1 - 1 / α) =
          ∑ k ∈ Finset.Ico 1 (M + 1), (k : ℝ) ^ (-(1 / α - 1))).trans_le ?_
        have h1 := sum_Ico_rpow_neg_le (q := 1 / α - 1) hq (N := 1) (M := M + 1) le_rfl
        simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
        exact h1.trans_eq (by congr 2; ring)
    rw [momentKernel_lt_half hlt]
    exact (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg ht _)).trans
      ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC0.le))
  · refine ⟨2 * (cesaroLogPlus c⁻¹ + 1), by linarith [cesaroLogPlus_nonneg c⁻¹], fun t ht ↦ ?_⟩
    let M : ℕ := ⌊t / c⌋₊
    have hsum_le : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) ≤
        2 * (cesaroLogPlus c⁻¹ + 1) * cesaroLogPlus t := by
      rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [show (1 : ℝ) - 1 / (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]]
      have hcl := (cesaroLogPlus_le_cesaroLogPlus (Nat.cast_nonneg M)
        (Nat.floor_le (div_nonneg ht hc.le))).trans
        (by simpa only [div_eq_inv_mul] using cesaroLogPlus_const_mul_le (inv_nonneg.mpr hc.le) ht)
      linarith [sum_Icc_inv_le_cesaroLogPlus M, mul_le_mul_of_nonneg_left hcl zero_le_two]
    rw [momentKernel_half, show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
    calc t ^ 2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - (2 : ℝ))
        ≤ t ^ 2 * (2 * (cesaroLogPlus c⁻¹ + 1) * cesaroLogPlus t) := by
          simpa only [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num] using
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg t)
      _ ≤ 2 * (cesaroLogPlus c⁻¹ + 1) * (1 + t ^ 2 * cesaroLogPlus t) := by
          nlinarith [cesaroLogPlus_nonneg c⁻¹]
  · have hr0 : 0 ≤ 1 / α - 1 := sub_nonneg.mpr ((one_le_div hα0).mpr hα1)
    have hr1 : 1 / α - 1 < 1 := by
      have := (div_lt_iff₀ hα0).mpr (by linarith : 1 < 2 * α); linarith
    have h2sub : 0 < 2 - 1 / α := by linarith
    let K : ℝ := (1 + 1 / (2 - 1 / α)) * c ^ (1 / α - 2)
    have hK0 : 0 < K := by dsimp only [K]; positivity
    refine ⟨K, hK0, fun t ht ↦ ?_⟩
    rcases ht.eq_or_lt with rfl | ht0
    · rw [Real.zero_rpow (one_div_ne_zero hα0.ne'), zero_mul]
      exact mul_nonneg hK0.le (zero_le_one.trans (momentKernel_pos le_rfl))
    · let M : ℕ := ⌊t / c⌋₊
      have hsum_le : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α) ≤
          (1 + 1 / (2 - 1 / α)) * (t / c) ^ (2 - 1 / α) := by
        have hsum_eq : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α) =
            ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(1 / α - 1)) :=
          Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
        rw [hsum_eq]
        have h1 := sum_Icc_rpow_neg_le hr0 hr1 M
        rw [show 1 - (1 / α - 1) = 2 - 1 / α by ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg M)
          (Nat.floor_le (div_nonneg ht0.le hc.le)) h2sub.le) (by positivity))
      rw [momentKernel_gt_half hgt]
      calc t ^ (1 / α) * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α)
          ≤ (1 + 1 / (2 - 1 / α)) * (t ^ (1 / α) * (t / c) ^ (2 - 1 / α)) :=
            (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg ht0.le _)).trans_eq (by ring)
        _ = K * t ^ 2 := by
            rw [rpow_div_rpow_sub_eq ht0 hc, Real.rpow_two]; dsimp only [K]; ring
        _ ≤ K * (1 + t ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK0.le

/-- Upper bound on the number of index pairs $(n, k)$ with $1 \le k \le n$ and
$n^\alpha k^{1-\alpha} < t$ in terms of `momentKernel α t`. -/
lemma tail_count_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 n,
          (if (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (C * momentKernel α t) := by
  obtain ⟨C, hC, hbound⟩ := mul_sum_Icc_rpow_one_sub_inv_le hα0 hα1 zero_lt_one
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  let M : ℕ := ⌊t⌋₊
  have hswap : (∑' n : ℕ, ∑ k ∈ Finset.Icc 1 n,
        (if (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0)) =
      ∑ k ∈ Finset.Icc 1 M, ∑' n : ℕ,
        (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) := by
    rw [tsum_finset_Icc_comm, tsum_eq_sum (s := Finset.Icc 1 M)]
    · refine Finset.sum_congr rfl fun k hk ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).1 h).trans
          (tsum_congr fun n ↦ by by_cases hkn : k ≤ n <;> simp [hkn])
    · intro k hk; refine ite_eq_right_iff.mpr fun hk1 ↦ tsum_eq_zero_iff.mpr fun n ↦
        ite_eq_right_iff.mpr fun hkn ↦ ite_eq_right_iff.mpr fun hlt ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hge_k : (k : ℝ) ≤ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) := by
        calc (k : ℝ) = (k : ℝ) ^ α * (k : ℝ) ^ (1 - α) := by
              rw [← Real.rpow_add hk_pos, add_sub_cancel, Real.rpow_one]
          _ ≤ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hkn) hα0.le)
                (Real.rpow_nonneg hk_pos.le _)
      exact False.elim (hk (Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor (hge_k.trans hlt.le)⟩))
  have hinner : ∀ k ∈ Finset.Icc 1 M,
      (∑' n : ℕ, (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0)) ≤
        ENNReal.ofReal (t ^ (1 / α) * (k : ℝ) ^ (1 - 1 / α)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    let U : ℝ := t ^ (1 / α) * (k : ℝ) ^ (1 - 1 / α)
    have hvanish : ∀ n ∉ Finset.Icc 1 ⌊U⌋₊,
        (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) = 0 := by
      intro n hn
      refine ite_eq_right_iff.mpr fun ⟨hkn, hlt⟩ ↦ ?_
      have hn_lt : (n : ℝ) ^ α < t / (k : ℝ) ^ (1 - α) :=
        (lt_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mpr hlt
      have hn_rpow : (n : ℝ) < U := by
        calc (n : ℝ) = ((n : ℝ) ^ α) ^ (1 / α) :=
              (rpow_cancel_inv (Nat.cast_nonneg n) hα0.ne').symm
          _ < (t / (k : ℝ) ^ (1 - α)) ^ (1 / α) :=
              Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hn_lt (by positivity)
          _ = U := by
              rw [Real.div_rpow ht (Real.rpow_nonneg hk_pos.le _), div_eq_mul_inv,
                ← Real.rpow_neg (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le]
              congr 2; field_simp [hα0.ne']; ring
      exact False.elim (hn (Finset.mem_Icc.mpr ⟨hk1.trans hkn, Nat.le_floor hn_rpow.le⟩))
    rw [tsum_eq_sum hvanish]
    calc ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
          (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0)
        ≤ ∑ _n ∈ Finset.Icc 1 ⌊U⌋₊, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
      _ = ENNReal.ofReal (⌊U⌋₊ : ℝ) := by simp [Nat.card_Icc, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal U := ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
  rw [hswap]
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (by simpa only [div_one] using hbound t ht)

private lemma rpow_div_mul_le_iff {α c t : ℝ} (hα0 : 0 < α) (hc : 0 < c) (ht : 0 ≤ t) {n : ℕ} :
    (t / c) ^ (1 / α) ≤ (n : ℝ) ↔ t ≤ c * (n : ℝ) ^ α := by
  rw [← div_le_iff₀' hc]
  refine ⟨fun h ↦ ?_, fun h ↦ (Real.rpow_le_rpow (div_nonneg ht hc.le) h (by positivity)).trans_eq
      (rpow_cancel_inv (Nat.cast_nonneg n) hα0.ne')⟩
  calc t / c = ((t / c) ^ (1 / α)) ^ α :=
        (rpow_inv_cancel (x := t / c) (div_nonneg ht hc.le) hα0.ne').symm
    _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h hα0.le

/-- Truncated $p$-th moment series bound for the diagonal term $j = 0$ ($k = n$). -/
lemma trunc_part0_bound {α p c₁ c₂ : ℝ} (hα0 : 0 < α)
    (hp : p = max (1 / α) 2 + 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (t ^ p) *
        ∑' n : ℕ, (if 1 ≤ n ∧ t ≤ c₂ * (n : ℝ) ^ α then
          ENNReal.ofReal ((1 / (c₁ * (n : ℝ) ^ α)) ^ p) else 0) ≤
        ENNReal.ofReal (C * momentKernel α t) := by
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hαp : 1 < α * p := by
    have h1 : 1 / α + 1 ≤ p := by rw [hp]; linarith [le_max_left (1 / α) 2]
    have h2 : α * (1 / α + 1) = 1 + α := by rw [mul_add, mul_one_div_cancel hα0.ne', mul_one]
    nlinarith [mul_le_mul_of_nonneg_left h1 hα0.le]
  let K₁ : ℝ := (1 + 1 / (α * p - 1)) * (2 : ℝ) ^ (α * p - 1)
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  let C₀ : ℝ := max (c₂ ^ p) (c₂ ^ (p - 1 / α))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨2 * (C₀ / c₁ ^ p) * K₁, by positivity, fun t ht ↦ ?_⟩
  have hstep : ∑' n : ℕ, (if 1 ≤ n ∧ t ≤ c₂ * (n : ℝ) ^ α then
        ENNReal.ofReal ((1 / (c₁ * (n : ℝ) ^ α)) ^ p) else 0) =
      ENNReal.ofReal (c₁ ^ (-p)) *
        ∑' n : ℕ, (if 1 ≤ n ∧ (t / c₂) ^ (1 / α) ≤ (n : ℝ) then
          ENNReal.ofReal ((n : ℝ) ^ (-(α * p))) else 0) := by
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hcond : (1 ≤ n ∧ t ≤ c₂ * (n : ℝ) ^ α) ↔ (1 ≤ n ∧ (t / c₂) ^ (1 / α) ≤ (n : ℝ)) :=
      and_congr_right fun _ ↦ (rpow_div_mul_le_iff (n := n) hα0 hc₂ ht).symm
    by_cases h : 1 ≤ n ∧ t ≤ c₂ * (n : ℝ) ^ α
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (hcond.mp h) hn, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [one_div, Real.inv_rpow (by positivity),
        Real.mul_rpow hc₁.le (Real.rpow_nonneg hn_nn _), mul_inv, ← Real.rpow_neg hc₁.le,
        ← Real.rpow_mul hn_nn, ← Real.rpow_neg (by positivity)]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h,
        ite_eq_right_iff.mpr fun hn ↦ absurd (hcond.mpr hn) h, mul_zero]
  rw [hstep, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht _)]
  refine (mul_le_mul_of_nonneg_left
    (tsum_rpow_neg_ite_le hαp ((t / c₂) ^ (1 / α))) bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
  have hmain : t ^ p * (max ((t / c₂) ^ (1 / α)) 1) ^ (1 - α * p) ≤ C₀ * (1 + t ^ (1 / α)) := by
    rcases le_or_gt ((t / c₂) ^ (1 / α)) 1 with hle1 | hgt1
    · rw [max_eq_right hle1, Real.one_rpow, mul_one]
      have htc₂ : t / c₂ ≤ 1 := by
        calc t / c₂ = ((t / c₂) ^ (1 / α)) ^ α :=
              (rpow_inv_cancel (x := t / c₂) (div_nonneg ht hc₂.le) hα0.ne').symm
          _ ≤ 1 ^ α := Real.rpow_le_rpow (by positivity) hle1 hα0.le
          _ = 1 := Real.one_rpow _
      calc t ^ p ≤ c₂ ^ p := Real.rpow_le_rpow ht ((div_le_one hc₂).mp htc₂) hp_pos.le
        _ = c₂ ^ p * 1 := (mul_one _).symm
        _ ≤ C₀ * (1 + t ^ (1 / α)) :=
            mul_le_mul (le_max_left _ _) (by linarith [Real.rpow_nonneg ht (1 / α)])
              zero_le_one hC₀.le
    · rw [max_eq_left hgt1.le]
      have htc₂ : 1 < t / c₂ := by
        by_contra hle; push Not at hle
        linarith [Real.rpow_le_one (by positivity) hle (by positivity : 0 ≤ 1 / α)]
      have ht0 : 0 < t := lt_of_lt_of_le hc₂ (by nlinarith [(one_lt_div hc₂).mp htc₂])
      rw [← Real.rpow_mul (by positivity),
        show (1 / α) * (1 - α * p) = 1 / α - p by field_simp [hα0.ne'],
        rpow_div_rpow_sub_eq ht0 hc₂]
      exact mul_le_mul (le_max_right _ _) (by linarith [Real.rpow_nonneg ht (1 / α)])
        (Real.rpow_nonneg ht _) hC₀.le
  calc t ^ p * c₁ ^ (-p) * (K₁ * (max ((t / c₂) ^ (1 / α)) 1) ^ (1 - α * p))
      = (c₁ ^ (-p) * K₁) * (t ^ p * (max ((t / c₂) ^ (1 / α)) 1) ^ (1 - α * p)) := by ring
    _ ≤ (c₁ ^ (-p) * K₁) * (C₀ * (2 * momentKernel α t)) :=
        mul_le_mul_of_nonneg_left (hmain.trans (mul_le_mul_of_nonneg_left
          (one_add_rpow_le_momentKernel hα0 ht) hC₀.le)) (by positivity)
    _ = 2 * (C₀ / c₁ ^ p) * K₁ * momentKernel α t := by rw [Real.rpow_neg hc₁.le, ← one_div]; ring

/-- Truncated $p$-th moment double-series bound for off-diagonal terms $1 \le j \le n$. -/
lemma trunc_part1_bound {α p d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hp : p = max (1 / α) 2 + 1) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (t ^ p) *
        ∑' n : ℕ, ∑ j ∈ Finset.Icc 1 n,
          (if 1 ≤ n ∧ t ≤ d₂ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) then
            ENNReal.ofReal ((1 / (d₁ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α))) ^ p) else 0) ≤
        ENNReal.ofReal (C * momentKernel α t) := by
  have hp3 : 3 ≤ p := by rw [hp]; linarith [le_max_right (1 / α) 2]
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p - 1 := by linarith
  have hαp : 1 < α * p := by
    have h1 : 1 / α + 1 ≤ p := by rw [hp]; linarith [le_max_left (1 / α) 2]
    have h2 : α * (1 / α + 1) = 1 + α := by rw [mul_add, mul_one_div_cancel hα0.ne', mul_one]
    nlinarith [mul_le_mul_of_nonneg_left h1 hα0.le]
  let K₁ : ℝ := (1 + 1 / (α * p - 1)) * (2 : ℝ) ^ (α * p - 1)
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  have hp2_sub : 0 < p - 2 := by linarith
  let K₂ : ℝ := (1 + 1 / (p - 2)) * (2 : ℝ) ^ (p - 2)
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; positivity
  obtain ⟨C₁, hC₁, hsum1⟩ := mul_sum_Icc_rpow_one_sub_inv_le hα0 hα1 hd₂
  let D₀ : ℝ := max (d₂ ^ p) (2 * d₂ ^ (p - 2))
  have hD₀ : 0 < D₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C : ℝ := K₁ * d₁ ^ (-p) * (d₂ ^ (p - 1 / α) * C₁ + K₂ * D₀)
  refine ⟨C, by dsimp only [C]; positivity, fun t ht ↦ ?_⟩
  let F : ℕ → ℕ → ℝ≥0∞ := fun n j ↦
    if 1 ≤ n ∧ t ≤ d₂ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) then
      ENNReal.ofReal ((1 / (d₁ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α))) ^ p) else 0
  have hinner : ∀ j : ℕ, 1 ≤ j →
      (∑' n : ℕ, (if j ≤ n then F n j else 0)) ≤
        ENNReal.ofReal (K₁ * d₁ ^ (-p)) * ENNReal.ofReal ((j : ℝ) ^ (-(1 - α) * p) *
          (max (j : ℝ) ((t / (d₂ * (j : ℝ) ^ (1 - α))) ^ (1 / α))) ^ (1 - α * p)) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    let c_j : ℝ := d₂ * (j : ℝ) ^ (1 - α)
    have hcj : 0 < c_j := mul_pos hd₂ (Real.rpow_pos_of_pos hj_pos _)
    let A : ℝ := max (j : ℝ) ((t / c_j) ^ (1 / α))
    have hrew : (∑' n : ℕ, (if j ≤ n then F n j else 0)) =
        ENNReal.ofReal (d₁ ^ (-p) * (j : ℝ) ^ (-(1 - α) * p)) *
          ∑' n : ℕ, (if 1 ≤ n ∧ A ≤ (n : ℝ) then
            ENNReal.ofReal ((n : ℝ) ^ (-(α * p))) else 0) := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      have hcond : (j ≤ n ∧ 1 ≤ n ∧ t ≤ d₂ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α)) ↔
          (1 ≤ n ∧ A ≤ (n : ℝ)) := by
        have hpow := rpow_div_mul_le_iff (n := n) hα0 hcj ht
        have hmul : d₂ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) = c_j * (n : ℝ) ^ α := by
          dsimp only [c_j]; ring
        simp only [A, max_le_iff, Nat.cast_le, hpow, hmul]; tauto
      by_cases h : j ≤ n ∧ 1 ≤ n ∧ t ≤ d₂ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α)
      · have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hval : (1 / (d₁ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α))) ^ p =
            d₁ ^ (-p) * (j : ℝ) ^ (-(1 - α) * p) * (n : ℝ) ^ (-(α * p)) := by
          rw [one_div, Real.inv_rpow (by positivity),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hj_pos.le _),
            Real.mul_rpow hd₁.le (Real.rpow_nonneg hn_nn _),
            mul_inv, mul_inv, ← Real.rpow_neg hd₁.le, ← Real.rpow_neg (Real.rpow_nonneg hn_nn _),
            ← Real.rpow_neg (Real.rpow_nonneg hj_pos.le _), ← Real.rpow_mul hn_nn,
            ← Real.rpow_mul hj_pos.le]; ring_nf
        dsimp only [F]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd h.1 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h.2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd (hcond.mp h) hn,
          ← ENNReal.ofReal_mul (by positivity), hval]
      · dsimp only [F]; rw [ite_eq_right_iff.mpr fun hn ↦ absurd (hcond.mpr hn) h, mul_zero]
        by_cases hjn : j ≤ n
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hjn hn,
            ite_eq_right_iff.mpr fun hn ↦ absurd ⟨hjn, hn⟩ h]
        · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hjn]
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left (tsum_rpow_neg_ite_le hαp A) bot_le).trans ?_
    rw [max_eq_left (le_trans (by exact_mod_cast hj) (le_max_left _ _)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [K₁, c_j]; ring_nf; exact le_rfl)
  let G : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (t ^ p * (j : ℝ) ^ (-(1 - α) * p) *
    (max (j : ℝ) ((t / (d₂ * (j : ℝ) ^ (1 - α))) ^ (1 / α))) ^ (1 - α * p))
  let G₁ : ℕ → ℝ≥0∞ := fun j ↦ if j ∈ Finset.Icc 1 ⌊t / d₂⌋₊ then
    ENNReal.ofReal (d₂ ^ (p - 1 / α) * (t ^ (1 / α) * (j : ℝ) ^ (1 - 1 / α))) else 0
  let G₂ : ℕ → ℝ≥0∞ := fun j ↦ if 1 ≤ j ∧ t / d₂ ≤ (j : ℝ) then
    ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((j : ℝ) ^ (-(p - 1))) else 0
  have hsplit_j : ∀ j : ℕ, (if 1 ≤ j then G j else 0) ≤ G₁ j + G₂ j := fun j ↦ by
    by_cases hj : 1 ≤ j
    · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hj hn]
      by_cases hjm : j ≤ ⌊t / d₂⌋₊
      · refine le_trans ?_ (le_add_right le_rfl)
        rw [show G₁ j = ENNReal.ofReal (d₂ ^ (p - 1 / α) * (t ^ (1 / α) * (j : ℝ) ^ (1 - 1 / α)))
          from ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨hj, hjm⟩) hn]
        have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ((le_div_iff₀ hd₂).mp
          ((by exact_mod_cast hj : (1 : ℝ) ≤ j).trans ((Nat.le_floor_iff (by positivity)).mp hjm)))
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_le := Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right (j : ℝ)
          ((t / (d₂ * (j : ℝ) ^ (1 - α))) ^ (1 / α))) (by linarith : 1 - α * p ≤ 0)
        calc t ^ p * (j : ℝ) ^ (-(1 - α) * p) *
              (max (j : ℝ) ((t / (d₂ * (j : ℝ) ^ (1 - α))) ^ (1 / α))) ^ (1 - α * p)
            ≤ (j : ℝ) ^ (-(1 - α) * p) *
                (t ^ p * ((t / (d₂ * (j : ℝ) ^ (1 - α))) ^ (1 / α)) ^ (1 - α * p)) := by
              linarith [mul_le_mul_of_nonneg_left hpow_le
                (by positivity : 0 ≤ t ^ p * (j : ℝ) ^ (-(1 - α) * p))]
          _ = d₂ ^ (p - 1 / α) * (t ^ (1 / α) * (j : ℝ) ^ (1 - 1 / α)) := by
              rw [← Real.rpow_mul (by positivity),
                show 1 / α * (1 - α * p) = 1 / α - p by field_simp [hα0.ne'],
                rpow_div_rpow_sub_eq ht0 (by positivity),
                Real.mul_rpow hd₂.le (Real.rpow_nonneg hj_pos.le _), ← Real.rpow_mul hj_pos.le]
              calc (j : ℝ) ^ (-(1 - α) * p) *
                    (d₂ ^ (p - 1 / α) * (j : ℝ) ^ ((1 - α) * (p - 1 / α)) * t ^ (1 / α))
                  = d₂ ^ (p - 1 / α) * (t ^ (1 / α) *
                      ((j : ℝ) ^ (-(1 - α) * p) *
                        (j : ℝ) ^ ((1 - α) * (p - 1 / α)))) := by ring
                _ = d₂ ^ (p - 1 / α) * (t ^ (1 / α) * (j : ℝ) ^ (1 - 1 / α)) := by
                    rw [← Real.rpow_add hj_pos,
                      show -(1 - α) * p + (1 - α) * (p - 1 / α) = 1 - 1 / α by
                        field_simp [hα0.ne']; ring]
      · refine le_trans ?_ (le_add_left le_rfl)
        have hjt : t / d₂ ≤ (j : ℝ) := by
          have h1 := Nat.lt_floor_add_one (t / d₂)
          have h2 : (⌊t / d₂⌋₊ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast not_le.mp hjm
          linarith
        rw [show G₂ j = ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((j : ℝ) ^ (-(p - 1))) from
          ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hj, hjt⟩ hn,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht _)]
        have hpow_le := Real.rpow_le_rpow_of_nonpos hj_pos (le_max_left (j : ℝ)
          ((t / (d₂ * (j : ℝ) ^ (1 - α))) ^ (1 / α))) (by linarith : 1 - α * p ≤ 0)
        refine ENNReal.ofReal_le_ofReal ?_
        calc t ^ p * (j : ℝ) ^ (-(1 - α) * p) *
              (max (j : ℝ) ((t / (d₂ * (j : ℝ) ^ (1 - α))) ^ (1 / α))) ^ (1 - α * p)
            ≤ t ^ p * (j : ℝ) ^ (-(1 - α) * p) * (j : ℝ) ^ (1 - α * p) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = t ^ p * (j : ℝ) ^ (-(p - 1)) := by
              rw [mul_assoc, ← Real.rpow_add hj_pos]; congr 2; ring
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hj]; exact bot_le
  have hpart1 : ∑' j : ℕ, G₁ j ≤ ENNReal.ofReal (d₂ ^ (p - 1 / α) * C₁ * momentKernel α t) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊t / d₂⌋₊) fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine (Finset.sum_congr rfl fun j hj ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hj h).trans_le ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hsum1 t ht) (by positivity)).trans_eq (by ring))
  have hpart2 : ∑' j : ℕ, G₂ j ≤ ENNReal.ofReal (K₂ * D₀ * momentKernel α t) := by
    have hG2_eq : (∑' j : ℕ, G₂ j) = ENNReal.ofReal (t ^ p) *
        ∑' j : ℕ, (if 1 ≤ j ∧ t / d₂ ≤ (j : ℝ) then
          ENNReal.ofReal ((j : ℝ) ^ (-(p - 1))) else 0) := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun j ↦ ?_
      dsimp only [G₂]; split_ifs <;> simp
    rw [hG2_eq]
    refine (mul_le_mul_of_nonneg_left (tsum_rpow_neg_ite_le hp1 (t / d₂)) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht _)]; refine ENNReal.ofReal_le_ofReal ?_
    have hD : t ^ p * (max (t / d₂) 1) ^ (2 - p) ≤ D₀ * momentKernel α t := by
      rcases le_or_gt (t / d₂) 1 with hle1 | hgt1
      · rw [max_eq_right hle1, Real.one_rpow, mul_one]
        calc t ^ p ≤ d₂ ^ p := Real.rpow_le_rpow ht ((div_le_one hd₂).mp hle1) hp_pos.le
          _ = d₂ ^ p * 1 := (mul_one _).symm
          _ ≤ D₀ * momentKernel α t :=
              mul_le_mul (le_max_left _ _) (momentKernel_pos ht) zero_le_one hD₀.le
      · rw [max_eq_left hgt1.le]
        have ht0 : 0 < t := lt_of_lt_of_le hd₂ (by nlinarith [(one_lt_div hd₂).mp hgt1])
        rw [rpow_div_rpow_sub_eq ht0 hd₂, Real.rpow_two]
        have hmk := (le_add_of_nonneg_left zero_le_one).trans (one_add_sq_le_momentKernel hα0 ht)
        exact ((mul_le_mul_of_nonneg_left hmk (by positivity)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (momentKernel_pos ht)))
    calc t ^ p *
          ((1 + 1 / (p - 1 - 1)) * (2 : ℝ) ^ (p - 1 - 1) * (max (t / d₂) 1) ^ (1 - (p - 1)))
        = K₂ * (t ^ p * (max (t / d₂) 1) ^ (2 - p)) := by
          dsimp only [K₂]
          rw [show p - 1 - 1 = p - 2 by ring, show 1 - (p - 1) = 2 - p by ring]; ring
      _ ≤ K₂ * D₀ * momentKernel α t := (mul_le_mul_of_nonneg_left hD hK₂.le).trans_eq (by ring)
  have hmk0 : 0 ≤ momentKernel α t := zero_le_one.trans (momentKernel_pos ht)
  rw [tsum_finset_Icc_comm]
  calc ENNReal.ofReal (t ^ p) *
        ∑' j : ℕ, (if 1 ≤ j then ∑' n : ℕ, (if j ≤ n then F n j else 0) else 0)
      ≤ ENNReal.ofReal (K₁ * d₁ ^ (-p)) * ∑' j : ℕ, (if 1 ≤ j then G j else 0) := by
        have hle_j : (fun j : ℕ ↦ if 1 ≤ j then ∑' n : ℕ, (if j ≤ n then F n j else 0) else 0) ≤
            fun j : ℕ ↦ if 1 ≤ j then
              ENNReal.ofReal (K₁ * d₁ ^ (-p)) *
                ENNReal.ofReal ((j : ℝ) ^ (-(1 - α) * p) *
                  (max (j : ℝ) ((t / (d₂ * (j : ℝ) ^ (1 - α))) ^ (1 / α))) ^ (1 - α * p))
            else 0 := fun j ↦ by
          dsimp only; split_ifs with hj
          · exact hinner j hj
          · exact le_rfl
        refine (mul_le_mul_of_nonneg_left (tsum_le_tsum hle_j) bot_le).trans_eq ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        by_cases hj : 1 ≤ j
        · simp only [hj, ↓reduceIte, G]
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (t ^ p)), mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg ht _), ← mul_assoc]
        · simp [hj]
    _ ≤ ENNReal.ofReal (K₁ * d₁ ^ (-p)) * ∑' j : ℕ, (G₁ j + G₂ j) :=
        mul_le_mul_of_nonneg_left (tsum_le_tsum hsplit_j) bot_le
    _ = ENNReal.ofReal (K₁ * d₁ ^ (-p)) * ((∑' j : ℕ, G₁ j) + ∑' j : ℕ, G₂ j) := by
        rw [CompleteLattice.summable.tsum_add CompleteLattice.summable]
    _ ≤ ENNReal.ofReal (K₁ * d₁ ^ (-p)) *
          (ENNReal.ofReal (d₂ ^ (p - 1 / α) * C₁ * momentKernel α t) +
           ENNReal.ofReal (K₂ * D₀ * momentKernel α t)) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) bot_le
    _ = ENNReal.ofReal (C * momentKernel α t) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C]; ring

private lemma sum_cesaroWeight_rpow_le {α q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hq : 0 < q) :
    ∃ C r : ℝ, 0 < C ∧
      (1 < q * (1 - α) → r = q * α) ∧
      (q * (1 - α) = 1 → r = q - 5 / 4) ∧
      (q * (1 - α) < 1 → r = q - 1) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (n + 1),
          (cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) ^ q ≤ C * (n : ℝ) ^ (-r) := by
  obtain ⟨c₁, _, hc₁, _, hc⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < α)
  obtain ⟨_, a₂, ha₁_tmp, ha₁₂, ha⟩ := exists_pos_cesaroCoeff_sub_one_bounds hα0
  have ha₂_pos : 0 < a₂ := ha₁_tmp.trans_le ha₁₂
  have hrew : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) ^ q =
      (1 + ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ q) / (cesaroCoeff α n) ^ q :=
    fun n ↦ by
    have hnn1 : ∀ m, 0 ≤ cesaroCoeff (α - 1) m := fun m ↦ cesaroCoeff_nonneg (by linarith) m
    have hnn2 : 0 ≤ cesaroCoeff α n := cesaroCoeff_nonneg (by linarith) n
    rw [← Finset.sum_range_reflect
      (fun k ↦ (cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) ^ q) (n + 1)]
    have hcongr : ∑ k ∈ Finset.range (n + 1),
        (cesaroCoeff (α - 1) (n - (n + 1 - 1 - k)) / cesaroCoeff α n) ^ q =
        ∑ k ∈ Finset.range (n + 1), (cesaroCoeff (α - 1) k / cesaroCoeff α n) ^ q :=
      Finset.sum_congr rfl fun k hk ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show n - (n + 1 - 1 - k) = k by omega]
    rw [hcongr, Finset.sum_range_succ', cesaroCoeff_zero]
    simp_rw [Real.div_rpow (hnn1 _) hnn2, Real.div_rpow zero_le_one hnn2, ← Finset.sum_div,
      Real.one_rpow]
    rw [sum_Icc_eq_sum_range]; ring
  have hden : ∀ n : ℕ, 1 ≤ n → c₁ ^ q * (n : ℝ) ^ (q * α) ≤ (cesaroCoeff α n) ^ q :=
    fun n hn ↦ by
    have h1 := Real.rpow_le_rpow (by positivity) (hc n hn).1 hq.le
    rwa [Real.mul_rpow hc₁.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm α q] at h1
  have hterm : ∀ j : ℕ, 1 ≤ j →
      (cesaroCoeff (α - 1) j) ^ q ≤ a₂ ^ q * (j : ℝ) ^ (-(q * (1 - α))) := fun j hj ↦ by
    have h1 := Real.rpow_le_rpow (cesaroCoeff_nonneg (by linarith) j) (ha j hj).2 hq.le
    rw [Real.mul_rpow ha₂_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    refine h1.trans_eq ?_; congr 2; ring
  have hfrom : ∀ {A r : ℝ}, 0 < A →
      (1 < q * (1 - α) → r = q * α) → (q * (1 - α) = 1 → r = q - 5 / 4) →
      (q * (1 - α) < 1 → r = q - 1) →
      (∀ n : ℕ, 1 ≤ n → 1 + ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ q ≤
        A * (n : ℝ) ^ (q * α - r)) →
      ∃ C r' : ℝ, 0 < C ∧ (1 < q * (1 - α) → r' = q * α) ∧
        (q * (1 - α) = 1 → r' = q - 5 / 4) ∧ (q * (1 - α) < 1 → r' = q - 1) ∧
        ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n + 1),
          (cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) ^ q ≤ C * (n : ℝ) ^ (-r') := by
    intro A r hA h1 h2 h3 hA_bound
    refine ⟨A / c₁ ^ q, r, by positivity, h1, h2, h3, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hrew n, div_le_iff₀ (Real.rpow_pos_of_pos (cesaroCoeff_pos (by linarith) n) _)]
    calc 1 + ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ q
        ≤ A * (n : ℝ) ^ (q * α - r) := hA_bound n hn
      _ = (A / c₁ ^ q * (n : ℝ) ^ (-r)) * (c₁ ^ q * (n : ℝ) ^ (q * α)) := by
          have heq : (n : ℝ) ^ (-r) * (n : ℝ) ^ (q * α) = (n : ℝ) ^ (q * α - r) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          rw [← heq]; field_simp [hc₁.ne']
      _ ≤ (A / c₁ ^ q * (n : ℝ) ^ (-r)) * (cesaroCoeff α n) ^ q :=
          mul_le_mul_of_nonneg_left (hden n hn) (by positivity)
  rcases lt_trichotomy (q * (1 - α)) 1 with hlt | heq | hgt
  · have hsub : 0 < 1 - q * (1 - α) := by linarith
    refine hfrom (A := 1 + a₂ ^ q * (1 + 1 / (1 - q * (1 - α)))) (r := q - 1) (by positivity)
      (fun h ↦ by linarith) (fun h ↦ by linarith) (fun _ ↦ rfl) fun n hn ↦ ?_
    have hexp : q * α - (q - 1) = 1 - q * (1 - α) := by ring
    have hn_pow : (1 : ℝ) ≤ (n : ℝ) ^ (1 - q * (1 - α)) :=
      Real.one_le_rpow (by exact_mod_cast hn) hsub.le
    have hsum_j : ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ q ≤
        a₂ ^ q * (1 + 1 / (1 - q * (1 - α))) * (n : ℝ) ^ (1 - q * (1 - α)) := by
      refine (Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_Icc.mp hj).1).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left
        (sum_Icc_rpow_neg_le (mul_nonneg hq.le (sub_nonneg.mpr hα1)) hlt n)
        (by positivity)).trans_eq (by ring)
    rw [hexp]; linarith
  · refine hfrom (A := 1 + 8 * a₂ ^ q) (r := q - 5 / 4) (by positivity)
      (fun h ↦ by linarith) (fun _ ↦ rfl) (fun h ↦ by linarith) fun n hn ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hsum_j : ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ q ≤
        8 * a₂ ^ q * (n : ℝ) ^ (1 / 4 : ℝ) := by
      refine (Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_Icc.mp hj).1).trans ?_
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ by
        rw [heq, Real.rpow_neg_one]]
      have hle := (sum_Icc_inv_le_cesaroLogPlus n).trans
        (mul_le_mul_of_nonneg_left (cesaroLogPlus_le_four_rpow hn1) zero_le_two)
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
    have hexp : q * α - (q - 5 / 4) = 1 / 4 := by linarith
    rw [hexp]; linarith
  · have hsub : 0 < q * (1 - α) - 1 := by linarith
    refine hfrom (A := 1 + a₂ ^ q * (1 + 1 / (q * (1 - α) - 1))) (r := q * α) (by positivity)
      (fun _ ↦ rfl) (fun h ↦ by linarith) (fun h ↦ by linarith) fun n _ ↦ ?_
    have hsum_j : ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ q ≤
        a₂ ^ q * (1 + 1 / (q * (1 - α) - 1)) := by
      refine (Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_Icc.mp hj).1).trans ?_
      rw [← Finset.mul_sum, Icc_one_eq_Ico]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := sum_Ico_rpow_neg_le hgt (N := 1) (M := n + 1) le_rfl
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
      exact h1
    rw [sub_self, Real.rpow_zero, mul_one]; linarith

/-- Summability of the $(p / 2)$-th powers of squared Cesàro weight sums for
$p = \max(1/\alpha, 2) + 1$ and $0 < \alpha \le 1$. -/
lemma cesaro_l2_weight_sum_summable {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) ^ 2) ^ ((max (1 / α) 2 + 1) / 2) := by
  let p : ℝ := max (1 / α) 2 + 1
  obtain ⟨C, r, hC, h1, h2, h3, hle⟩ := sum_cesaroWeight_rpow_le hα0 hα1 zero_lt_two
  have hrp : 1 < r * (p / 2) := by
    rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
    · rw [h1 (by linarith), show p = 1 / α + 1 by
        dsimp [p]; rw [max_eq_left (by rw [le_div_iff₀ hα0]; linarith)]]
      have hcalc : 2 * α * ((1 / α + 1) / 2) = 1 + α := by field_simp [hα0.ne']
      linarith
    · rw [h2 (by norm_num), show p = 3 by dsimp [p]; norm_num]; norm_num
    · rw [h3 (by linarith), show p = 3 by
        dsimp [p]
        rw [max_eq_right ((div_le_iff₀ hα0).mpr (by linarith : (1 : ℝ) ≤ 2 * α))]; norm_num]
      norm_num
  have hp2_nn : 0 ≤ p / 2 := by dsimp [p]; positivity
  have hsum_rpow : Summable fun n : ℕ ↦ C ^ (p / 2) * (n : ℝ) ^ (-(r * (p / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left (C ^ (p / 2))
  rw [← summable_nat_add_iff 1] at hsum_rpow ⊢
  refine Summable.of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    (fun n ↦ ?_) hsum_rpow
  have hle_n : ∑ k ∈ Finset.range (n + 1 + 1),
      (cesaroCoeff (α - 1) (n + 1 - k) / cesaroCoeff α (n + 1)) ^ 2 ≤
      C * ((n + 1 : ℕ) : ℝ) ^ (-r) := by
    simpa only [Real.rpow_two] using hle (n + 1) (Nat.le_add_left 1 n)
  calc (∑ k ∈ Finset.range (n + 1 + 1),
          (cesaroCoeff (α - 1) (n + 1 - k) / cesaroCoeff α (n + 1)) ^ 2) ^ (p / 2)
      ≤ (C * ((n + 1 : ℕ) : ℝ) ^ (-r)) ^ (p / 2) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle_n hp2_nn
    _ = C ^ (p / 2) * ((n + 1 : ℕ) : ℝ) ^ (-(r * (p / 2))) := by
        rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul]

/-- Lower bound on the number of index pairs $(n, k)$ with $1 \le k \le n$ and
$n^\alpha k^{1-\alpha} < t$ in terms of `momentKernel α t` for $t \ge 8$. -/
lemma tail_count_lower_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ t : ℝ, 8 ≤ t →
      ENNReal.ofReal ((1 / 16 : ℝ) * momentKernel α t) ≤
        ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 n,
          (if (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) := by
  intro t ht
  have ht0 : 0 < t := by linarith
  let M : ℕ := ⌊t / 2⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by linarith)
  have htM : t / 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one (t / 2)
  have hdrop : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 M,
        (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) ≤
      ∑ k ∈ Finset.Icc 1 n,
        (if (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) := fun n ↦ by
    have heq : ∑ k ∈ Finset.Icc 1 M,
          (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) =
        ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ n),
          (if (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ≤ n <;> simp [hk]
    rw [heq]; exact Finset.sum_le_sum_of_subset fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; exact ⟨hk.1.1, hk.2⟩
  have hinner : ∀ k ∈ Finset.Icc 1 M,
      ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (1 / α) * (k : ℝ) ^ (1 - 1 / α)) ≤
        ∑' n : ℕ, (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    let U : ℝ := t ^ (1 / α) * (k : ℝ) ^ (1 - 1 / α)
    have h2k_U : 2 * (k : ℝ) ≤ U := by
      have hMt : (M : ℝ) ≤ t / 2 := Nat.floor_le (by linarith)
      have h2t : (2 : ℝ) ≤ t / (k : ℝ) := (le_div_iff₀ hk_pos).mpr
        (by linarith [(by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ M)])
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ (1 / α) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          ((one_le_div hα0).mpr hα1)
      have hU_eq : (k : ℝ) * (t / (k : ℝ)) ^ (1 / α) = U := by
        rw [Real.div_rpow ht0.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
          mul_left_comm]
        conv_lhs => rhs; lhs; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
      nlinarith [h2p.trans (Real.rpow_le_rpow zero_le_two h2t (by positivity)), hU_eq]
    have hsub : Finset.Ico k ⌈U⌉₊ ⊆
        (Finset.Ico k ⌈U⌉₊).filter fun n ↦ k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t :=
      fun n hn ↦ by
        rw [Finset.mem_filter]; refine ⟨hn, (Finset.mem_Ico.mp hn).1, ?_⟩
        have hn_pow := Real.rpow_lt_rpow (Nat.cast_nonneg n)
          (Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2) hα0
        have hUα : U ^ α = t / (k : ℝ) ^ (1 - α) := by
          rw [Real.mul_rpow (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hk_pos.le _),
            rpow_inv_cancel ht0.le hα0.ne', ← Real.rpow_mul hk_pos.le,
            show (1 - 1 / α) * α = -(1 - α) by field_simp [hα0.ne']; ring,
            Real.rpow_neg hk_pos.le, div_eq_mul_inv]
        exact (lt_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mp (hUα ▸ hn_pow)
    have hk_ceil : k ≤ ⌈U⌉₊ := (Nat.cast_le (α := ℝ)).mp
      ((by linarith [(by exact_mod_cast hk1 : (1 : ℝ) ≤ k)] : (k : ℝ) ≤ U).trans (Nat.le_ceil U))
    calc ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (1 / α) * (k : ℝ) ^ (1 - 1 / α))
        = ENNReal.ofReal ((1 / 2 : ℝ) * U) := by dsimp only [U]; ring_nf
      _ ≤ ENNReal.ofReal ((⌈U⌉₊ - k : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal (by
          rw [Nat.cast_sub hk_ceil]; linarith [Nat.le_ceil U])
      _ = ∑ _n ∈ Finset.Ico k ⌈U⌉₊, (1 : ℝ≥0∞) := by simp [Nat.card_Ico, ENNReal.ofReal_natCast]
      _ = ∑ n ∈ Finset.Ico k ⌈U⌉₊,
            if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0 :=
          Finset.sum_congr rfl fun n hn ↦
            (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp (hsub hn)).2 h).symm
      _ ≤ ∑' n : ℕ, (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) :=
          sum_le_tsum (Finset.Ico k ⌈U⌉₊)
  have hsum_lower : ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (1 / α) *
        ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α)) ≤
      ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 n,
        (if (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) := by
    calc ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (1 / α) * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α))
        = ∑ k ∈ Finset.Icc 1 M,
            ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (1 / α) * (k : ℝ) ^ (1 - 1 / α)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑' n : ℕ,
            (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) :=
          Finset.sum_le_sum hinner
      _ = ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 M,
            (if k ≤ n ∧ (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) :=
          (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
      _ ≤ ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 n,
            (if (n : ℝ) ^ α * (k : ℝ) ^ (1 - α) < t then (1 : ℝ≥0∞) else 0) :=
          tsum_le_tsum hdrop
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsum_lower
  rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
  · have ht_ge : 1 ≤ t ^ (1 / α) := Real.one_le_rpow (by linarith) (by positivity)
    have h1_le : 1 ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α) := by
      simpa using Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ (1 - 1 / α))
        (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩)
    rw [momentKernel_lt_half hlt]
    nlinarith [mul_le_mul_of_nonneg_left h1_le (by positivity : (0 : ℝ) ≤ (1 / 2) * t ^ (1 / α))]
  · have hexp_le : Real.exp 1 ≤ t := by
      have hhalf := Real.add_one_le_exp (-1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at hhalf
      have hexp2 : Real.exp (1 / 2) ≤ 2 := by
        have hpos := Real.exp_pos (1 / 2)
        have hmul := mul_le_mul_of_nonneg_left hhalf hpos.le
        rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith
      have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr hexp_le
    have hmk : momentKernel (1 / 2) t = 1 + t ^ 2 * Real.log t := by
      rw [momentKernel_half, cesaroLogPlus_def, max_eq_left hlog1]
    have hlog_half : (1 / 2 : ℝ) * Real.log t ≤ Real.log (t / 2) := by
      have h1 := Real.log_le_log ht0 (by nlinarith : t ≤ (t / 2) ^ 2)
      rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
    have hinv_sum : (1 / 2 : ℝ) * Real.log t ≤
        ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) := by
      rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [show (1 : ℝ) - 1 / (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]]
      exact hlog_half.trans
        ((Real.log_le_log (by linarith) htM.le).trans (log_add_one_le_sum_Icc_inv M))
    rw [hmk, show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
    calc (1 / 16 : ℝ) * (1 + t ^ 2 * Real.log t)
        ≤ (1 / 2 : ℝ) * t ^ 2 * ((1 / 2 : ℝ) * Real.log t) := by nlinarith [sq_nonneg t, hlog1]
      _ ≤ (1 / 2 : ℝ) * t ^ 2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - (2 : ℝ)) := by
          simpa only [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num] using
            mul_le_mul_of_nonneg_left hinv_sum (by positivity)
  · have hsum_k : (M : ℝ) ^ (2 - 1 / α) ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α) := by
      calc (M : ℝ) ^ (2 - 1 / α) = (M : ℝ) * (M : ℝ) ^ (1 - 1 / α) := by
            conv_lhs => rw [show 2 - 1 / α = 1 + (1 - 1 / α) by ring]
            rw [Real.rpow_add (Nat.cast_pos.mpr hM1), Real.rpow_one]
        _ = ∑ _k ∈ Finset.Icc 1 M, (M : ℝ) ^ (1 - 1 / α) := by simp [Nat.card_Icc]
        _ ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α) := Finset.sum_le_sum fun k hk ↦
            Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hk).2)
              (sub_nonpos.mpr ((one_le_div hα0).mpr hα1))
    have hM_pow : t ^ (2 - 1 / α) / 4 ≤ (M : ℝ) ^ (2 - 1 / α) := by
      have hexp_pos : 0 < 2 - 1 / α := by
        have := (div_lt_iff₀ hα0).mpr (by linarith : 1 < 2 * α); linarith
      have hexp_le : 2 - 1 / α ≤ 1 := by have := (one_le_div hα0).mpr hα1; linarith
      have h1 := Real.rpow_le_rpow (by linarith) (by linarith : t / 4 ≤ (M : ℝ)) hexp_pos.le
      rw [Real.div_rpow ht0.le (by norm_num)] at h1
      have h4 : (4 : ℝ) ^ (2 - 1 / α) ≤ 4 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp_le
      exact (div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le _) (by positivity) h4).trans h1
    rw [momentKernel_gt_half hgt]
    calc (1 / 16 : ℝ) * (1 + t ^ 2)
        ≤ (1 / 2 : ℝ) * (t ^ (1 / α) * (t ^ (2 - 1 / α) / 4)) := by
          rw [← mul_div_assoc, ← Real.rpow_add ht0, add_sub_cancel, Real.rpow_two]; nlinarith
      _ ≤ (1 / 2 : ℝ) * t ^ (1 / α) * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (1 - 1 / α) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM_pow.trans hsum_k)
            (Real.rpow_nonneg ht0.le _)) (by norm_num)

end Papers.arxiv_0904_0538
