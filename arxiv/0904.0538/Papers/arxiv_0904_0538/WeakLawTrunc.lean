module

public import Papers.arxiv_0904_0538.CesaroMeans

import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Weighted Truncated Cesàro Means and Feller Moment Estimates

One- and two-dimensional weighted truncated Cesàro means (`cesaroTruncMean1D`,
`cesaroTruncMean2D`), tail decay upgrades, and uniform Feller truncated second-moment and mean
estimates supporting Section 3 of `arXiv:0904.0538`.

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroTruncMean1D`, `Papers.«arxiv-0904.0538».cesaroTruncMean1D_def`,
  `Papers.«arxiv-0904.0538».cesaroTruncMean1D_apply`,
  `Papers.«arxiv-0904.0538».cesaroTruncMean1D_eq_zero_of_symm`,
  `Papers.«arxiv-0904.0538».cesaroTruncMean1D_tendsto_zero_of_integrable`.
* `Papers.«arxiv-0904.0538».cesaroTruncMean2D`, `Papers.«arxiv-0904.0538».cesaroTruncMean2D_def`,
  `Papers.«arxiv-0904.0538».cesaroTruncMean2D_apply`,
  `Papers.«arxiv-0904.0538».cesaroTruncMean2D_eq_zero_of_symm`,
  `Papers.«arxiv-0904.0538».cesaroTruncMean2D_tendsto_zero_of_integrable`.
* `Papers.«arxiv-0904.0538».tendsto_real_mul_tail_zero_of_nat`,
  `Papers.«arxiv-0904.0538».tendsto_nat_mul_tail_zero_of_integrable`,
  `Papers.«arxiv-0904.0538».tendsto_feller_trunc_second_moment`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 3):
* Weight-adjusted truncated mean `cesaroTruncMean2D` from eq. `(3.5)` (`\label{trunc}`), plus
  symmetry and integrable convergence helpers for `\label{mean}` and `\label{symm}`.

## Formalization notes

* Uses the weight-adjusted truncation threshold from eq. `(3.5)` in the proof of Theorem 3.1 rather
  than the unweighted threshold written before eq. `(3.1)`; see `WeakLaw.lean` and `README.md`.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Weighted Truncated Cesàro Means -/

/-- One-dimensional weighted truncated Cesàro mean of order $\alpha$ for a random variable $X_0$
under $P$ at index $n$:
$$\frac{1}{A_n^\alpha} \sum_{k=0}^n A_{n - k}^{\alpha - 1}
  \mathbb{E}\bigl[X_0 \mathbf{1}_{\{A_{n - k}^{\alpha - 1} |X_0| \le A_n^\alpha\}}\bigr].$$ -/
noncomputable def cesaroTruncMean1D {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) *
    ∫ ω, (if cesaroCoeff (α - 1) (n - k) * |X₀ ω| ≤ cesaroCoeff α n then X₀ ω else 0) ∂P) /
    cesaroCoeff α n

/-- Definitional unfolding of `cesaroTruncMean1D` as a sequence. -/
theorem cesaroTruncMean1D_def {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    cesaroTruncMean1D α P X₀ = fun n ↦
      (∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) *
        ∫ ω, (if cesaroCoeff (α - 1) (n - k) * |X₀ ω| ≤ cesaroCoeff α n then X₀ ω else 0) ∂P) /
        cesaroCoeff α n := by rfl

/-- Pointwise evaluation formula for `cesaroTruncMean1D`. -/
theorem cesaroTruncMean1D_apply {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) (n : ℕ) :
    cesaroTruncMean1D α P X₀ n =
      (∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) *
        ∫ ω, (if cesaroCoeff (α - 1) (n - k) * |X₀ ω| ≤ cesaroCoeff α n then X₀ ω else 0) ∂P) /
        cesaroCoeff α n := by rfl

/-- Two-dimensional weighted truncated Cesàro mean of order $(\alpha, \beta)$ for a random
variable $X_0$ under $P$ at indices $(m, n)$:
$$\frac{1}{A_m^\alpha A_n^\beta} \sum_{k=0}^m \sum_{l=0}^n
  A_{m - k}^{\alpha - 1} A_{n - l}^{\beta - 1}
  \mathbb{E}\bigl[X_0 \mathbf{1}_{\{A_{m - k}^{\alpha - 1} A_{n - l}^{\beta - 1} |X_0| \le
    A_m^\alpha A_n^\beta\}}\bigr].$$ -/
noncomputable def cesaroTruncMean2D {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) (m n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
    cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) *
      ∫ ω, (if cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) * |X₀ ω| ≤
          cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P) /
    (cesaroCoeff α m * cesaroCoeff β n)

/-- Definitional unfolding of `cesaroTruncMean2D` as an array. -/
theorem cesaroTruncMean2D_def {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    cesaroTruncMean2D α β P X₀ = fun m n ↦
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) *
          ∫ ω, (if cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) * |X₀ ω| ≤
              cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P) /
        (cesaroCoeff α m * cesaroCoeff β n) := by rfl

/-- Pointwise evaluation formula for `cesaroTruncMean2D`. -/
theorem cesaroTruncMean2D_apply {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) (m n : ℕ) :
    cesaroTruncMean2D α β P X₀ m n =
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) *
          ∫ ω, (if cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) * |X₀ ω| ≤
              cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P) /
        (cesaroCoeff α m * cesaroCoeff β n) := by rfl

@[simp, grind =]
theorem cesaroTruncMean1D_zero_fun {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P : Measure Ω)
    (n : ℕ) : cesaroTruncMean1D α P 0 n = 0 := by
  simp [cesaroTruncMean1D_apply]

@[simp, grind =]
theorem cesaroTruncMean2D_zero_fun {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ) (P : Measure Ω)
    (m n : ℕ) : cesaroTruncMean2D α β P 0 m n = 0 := by
  simp [cesaroTruncMean2D_apply]

@[simp, grind =]
theorem cesaroTruncMean1D_zero_index {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    cesaroTruncMean1D α P X₀ 0 = ∫ ω, (if |X₀ ω| ≤ 1 then X₀ ω else 0) ∂P := by
  simp [cesaroTruncMean1D_apply]

@[simp, grind =]
theorem cesaroTruncMean2D_zero_zero {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) :
    cesaroTruncMean2D α β P X₀ 0 0 = ∫ ω, (if |X₀ ω| ≤ 1 then X₀ ω else 0) ∂P := by
  simp [cesaroTruncMean2D_apply]

@[simp, grind =]
theorem cesaroTruncMean1D_zero_param {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) (n : ℕ) :
    cesaroTruncMean1D 0 P X₀ n = ∫ ω, (if |X₀ ω| ≤ 1 then X₀ ω else 0) ∂P := by
  rw [cesaroTruncMean1D_apply, cesaroCoeff_zero_param, div_one, zero_sub, Finset.sum_range_succ,
    Nat.sub_self, cesaroCoeff_zero]
  simp only [one_mul]
  have hzero : (∑ k ∈ Finset.range n, cesaroCoeff (-1) (n - k) *
      ∫ ω, (if cesaroCoeff (-1) (n - k) * |X₀ ω| ≤ 1 then X₀ ω else 0) ∂P) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk
      rw [show n - k = (n - 1 - k) + 1 by omega, cesaroCoeff_neg_one_succ, zero_mul]
  rw [hzero, zero_add]

@[simp, grind =]
theorem cesaroTruncMean2D_zero_param_right {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (P : Measure Ω) (X₀ : Ω → ℝ) (m n : ℕ) :
    cesaroTruncMean2D α 0 P X₀ m n = cesaroTruncMean1D α P X₀ m := by
  rw [cesaroTruncMean2D_apply, cesaroTruncMean1D_apply, cesaroCoeff_zero_param, mul_one, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_range_succ, Nat.sub_self, cesaroCoeff_zero]
  simp only [mul_one]
  have hzero : (∑ l ∈ Finset.range n,
      cesaroCoeff (α - 1) (m - k) * cesaroCoeff (-1) (n - l) *
        ∫ ω, (if cesaroCoeff (α - 1) (m - k) * cesaroCoeff (-1) (n - l) * |X₀ ω| ≤
          cesaroCoeff α m then X₀ ω else 0) ∂P) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hln : l < n := Finset.mem_range.mp hl
      rw [show n - l = (n - 1 - l) + 1 by omega, cesaroCoeff_neg_one_succ, mul_zero, zero_mul]
  rw [hzero, zero_add]

@[simp, grind =]
theorem cesaroTruncMean2D_zero_param_left {Ω : Type*} [MeasurableSpace Ω] (β : ℝ)
    (P : Measure Ω) (X₀ : Ω → ℝ) (m n : ℕ) :
    cesaroTruncMean2D 0 β P X₀ m n = cesaroTruncMean1D β P X₀ n := by
  rw [cesaroTruncMean2D_apply, cesaroTruncMean1D_apply, cesaroCoeff_zero_param, one_mul, zero_sub]
  congr 1
  rw [Finset.sum_range_succ, Nat.sub_self, cesaroCoeff_zero]
  simp only [one_mul]
  have hzero : (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range (n + 1),
      cesaroCoeff (-1) (m - k) * cesaroCoeff (β - 1) (n - l) *
        ∫ ω, (if cesaroCoeff (-1) (m - k) * cesaroCoeff (β - 1) (n - l) * |X₀ ω| ≤
          cesaroCoeff β n then X₀ ω else 0) ∂P) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      rw [show m - k = (m - 1 - k) + 1 by omega, cesaroCoeff_neg_one_succ, zero_mul, zero_mul]
  rw [hzero, zero_add]

private lemma integral_trunc_ite_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → ℝ) (w M : ℝ) :
    ∫ ω, (if w * |(-X₀) ω| ≤ M then (-X₀) ω else 0) ∂P =
      -∫ ω, (if w * |X₀ ω| ≤ M then X₀ ω else 0) ∂P := by
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [Pi.neg_apply, abs_neg]
  split_ifs <;> ring

/-- Negation equivariance of `cesaroTruncMean1D`. -/
@[simp, grind =]
theorem cesaroTruncMean1D_neg {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) (n : ℕ) :
    cesaroTruncMean1D α P (-X₀) n = -cesaroTruncMean1D α P X₀ n := by
  rw [cesaroTruncMean1D_apply, cesaroTruncMean1D_apply, ← neg_div]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_trunc_ite_neg, mul_neg]

/-- Negation equivariance of `cesaroTruncMean2D`. -/
@[simp, grind =]
theorem cesaroTruncMean2D_neg {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) (m n : ℕ) :
    cesaroTruncMean2D α β P (-X₀) m n = -cesaroTruncMean2D α β P X₀ m n := by
  rw [cesaroTruncMean2D_apply, cesaroTruncMean2D_apply, ← neg_div]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_trunc_ite_neg, mul_neg]

/-- Backward reindexing representation of `cesaroTruncMean1D`. -/
theorem cesaroTruncMean1D_eq_backward {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) (n : ℕ) :
    cesaroTruncMean1D α P X₀ n =
      (∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) k *
        ∫ ω, (if cesaroCoeff (α - 1) k * |X₀ ω| ≤ cesaroCoeff α n then X₀ ω else 0) ∂P) /
        cesaroCoeff α n := by
  rw [cesaroTruncMean1D_apply]
  congr 1
  rw [← Finset.sum_range_reflect (fun k ↦ cesaroCoeff (α - 1) k *
    ∫ ω, (if cesaroCoeff (α - 1) k * |X₀ ω| ≤ cesaroCoeff α n then X₀ ω else 0) ∂P) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega]

/-- Backward reindexing representation of `cesaroTruncMean2D`. -/
theorem cesaroTruncMean2D_eq_backward {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ) (P : Measure Ω)
    (X₀ : Ω → ℝ) (m n : ℕ) :
    cesaroTruncMean2D α β P X₀ m n =
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l *
          ∫ ω, (if cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω| ≤
              cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P) /
        (cesaroCoeff α m * cesaroCoeff β n) := by
  rw [cesaroTruncMean2D_apply, sum_cesaro_backward_eq α β (fun w _ ↦
    w * ∫ ω, (if w * |X₀ ω| ≤ cesaroCoeff α m * cesaroCoeff β n then X₀ ω else 0) ∂P) m n]

/-- Distributional invariance of the weighted truncated expectation. -/
theorem integral_trunc_ite_congr_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {X₀ : Ω → ℝ} {Y₀ : Ω' → ℝ}
    (h : IdentDistrib X₀ Y₀ P P') (w M : ℝ) :
    ∫ ω, (if w * |X₀ ω| ≤ M then X₀ ω else 0) ∂P =
      ∫ ω', (if w * |Y₀ ω'| ≤ M then Y₀ ω' else 0) ∂P' := by
  let g : ℝ → ℝ := fun x ↦ if w * |x| ≤ M then x else 0
  have hg : Measurable g :=
    Measurable.ite (measurableSet_le (measurable_const.mul continuous_abs.measurable)
      measurable_const) measurable_id measurable_const
  exact (h.comp hg).integral_eq

/-- Distributional invariance of `cesaroTruncMean1D`. -/
theorem cesaroTruncMean1D_congr_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {X₀ : Ω → ℝ} {Y₀ : Ω' → ℝ}
    (h : IdentDistrib X₀ Y₀ P P') (α : ℝ) (n : ℕ) :
    cesaroTruncMean1D α P X₀ n = cesaroTruncMean1D α P' Y₀ n := by
  simp only [cesaroTruncMean1D_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_trunc_ite_congr_identDistrib h]

/-- Distributional invariance of `cesaroTruncMean2D`. -/
theorem cesaroTruncMean2D_congr_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {X₀ : Ω → ℝ} {Y₀ : Ω' → ℝ}
    (h : IdentDistrib X₀ Y₀ P P') (α β : ℝ) (m n : ℕ) :
    cesaroTruncMean2D α β P X₀ m n = cesaroTruncMean2D α β P' Y₀ m n := by
  simp only [cesaroTruncMean2D_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_trunc_ite_congr_identDistrib h]

/-- For a symmetrically distributed `P`-a.e. measurable random variable $X_0$, every 1D
weighted truncated Cesàro mean vanishes identically. -/
theorem cesaroTruncMean1D_eq_zero_of_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P) (hsymm : P.map X₀ = P.map (-X₀)) (α : ℝ) (n : ℕ) :
    cesaroTruncMean1D α P X₀ n = 0 := by
  have hid : IdentDistrib X₀ (-X₀) P P := ⟨hX₀, hX₀.neg, hsymm⟩
  have h1 := cesaroTruncMean1D_congr_identDistrib hid α n
  rw [cesaroTruncMean1D_neg] at h1
  linarith

/-- For a symmetrically distributed `P`-a.e. measurable random variable $X_0$, every 2D
weighted truncated Cesàro mean vanishes identically. -/
theorem cesaroTruncMean2D_eq_zero_of_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P) (hsymm : P.map X₀ = P.map (-X₀)) (α β : ℝ)
    (m n : ℕ) :
    cesaroTruncMean2D α β P X₀ m n = 0 := by
  have hid : IdentDistrib X₀ (-X₀) P P := ⟨hX₀, hX₀.neg, hsymm⟩
  have h1 := cesaroTruncMean2D_congr_identDistrib hid α β m n
  rw [cesaroTruncMean2D_neg] at h1
  linarith

/-! ### 2. Tail Decay and Integrability Helpers -/

/-- Upgrade from integer-threshold tail decay $n \, P(|X_0| > n) \to 0$ to continuous-threshold
tail decay $t \, P(|X_0| > t) \to 0$ on a finite measure space. -/
theorem tendsto_real_mul_tail_zero_of_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X₀ : Ω → ℝ}
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ t * P.real {ω | t < |X₀ ω|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ 2 * ((⌊t⌋₊ : ℝ) * P.real {ω | (⌊t⌋₊ : ℝ) < |X₀ ω|}))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (htail.comp tendsto_nat_floor_atTop).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht measureReal_nonneg
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hfl_ge1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
    have hfl_pos : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl_ge1
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht_le_two : t ≤ 2 * (⌊t⌋₊ : ℝ) := by linarith
    have hmeas : P.real {ω | t < |X₀ ω|} ≤ P.real {ω | (⌊t⌋₊ : ℝ) < |X₀ ω|} :=
      measureReal_mono fun ω hω ↦ hfl_le.trans_lt hω
    calc t * P.real {ω | t < |X₀ ω|}
        ≤ t * P.real {ω | (⌊t⌋₊ : ℝ) < |X₀ ω|} := mul_le_mul_of_nonneg_left hmeas ht0
      _ ≤ (2 * (⌊t⌋₊ : ℝ)) * P.real {ω | (⌊t⌋₊ : ℝ) < |X₀ ω|} :=
          mul_le_mul_of_nonneg_right ht_le_two measureReal_nonneg
      _ = 2 * ((⌊t⌋₊ : ℝ) * P.real {ω | (⌊t⌋₊ : ℝ) < |X₀ ω|}) := by ring

/-- An integrable random variable satisfies $n \, P(|X_0| > n) \to 0$ as $n \to \infty$. -/
theorem tendsto_nat_mul_tail_zero_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0) := by
  let Y : Ω → ℝ := hX₀.aestronglyMeasurable.mk X₀
  have hY_sm : StronglyMeasurable Y := hX₀.aestronglyMeasurable.stronglyMeasurable_mk
  have hY_meas : Measurable Y := hY_sm.measurable
  have hY_ae : X₀ =ᵐ[P] Y := hX₀.aestronglyMeasurable.ae_eq_mk
  have hY_int : Integrable Y P := hX₀.congr hY_ae
  let s : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) < |Y ω|}
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hY_meas)
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ ω, (s n).indicator (fun ω ↦ |Y ω|) ω ∂P)
      atTop (𝓝 0) := by
    have h0 : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := integral_zero _ ℝ
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |Y ω|)
      (Eventually.of_forall fun n ↦
        (continuous_abs.measurable.comp hY_meas |>.indicator (hs_meas n)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ .of_forall fun ω ↦ ?_) hY_int.abs (.of_forall fun ω ↦ ?_)
    · by_cases hω : ω ∈ s n <;> simp [hω]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop (⌊|Y ω|⌋₊ + 1)] with n hn
      have hn_gt : |Y ω| < (n : ℝ) := by
        have h1 : |Y ω| < (⌊|Y ω|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |Y ω|
        have h2 : (⌊|Y ω|⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        exact h1.trans_le h2
      have hnot : ω ∉ s n := fun h ↦ h.not_ge hn_gt.le
      rw [Set.indicator_of_notMem hnot]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_int
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcongr : P.real {ω | (n : ℝ) < |X₀ ω|} = P.real (s n) := by
    refine measureReal_congr ?_
    filter_upwards [hY_ae] with ω hω
    simp only [Set.mem_ofPred_eq, s, hω]
  have hset_eq : s n = {ω | (n : ℝ) ≤ (s n).indicator (fun ω ↦ |Y ω|) ω} := by
    ext ω
    by_cases hω : ω ∈ s n
    · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hω]
      exact ⟨fun _ ↦ hω.le, fun _ ↦ hω⟩
    · simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem hω]
      exact ⟨fun h ↦ (hω h).elim, fun h ↦ (hn_pos.not_ge h).elim⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω)
    (hY_int.abs.indicator (hs_meas n)) (n : ℝ)
  have hint_eq : ∫ ω, (s n).indicator (fun ω ↦ |Y ω|) ω ∂P =
      ∫ ω, {ω' | (n : ℝ) ≤ (s n).indicator (fun ω'' ↦ |Y ω''|) ω'}.indicator
        (fun ω' ↦ |Y ω'|) ω ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    rw [← hset_eq]
  rw [hcongr, hset_eq]
  exact hmarkov.trans_eq hint_eq

/-! ### 3. Uniform Feller Truncated Second-Moment and Mean Estimates -/

/-- Divergence of $A_m^\alpha A_n^\beta \to \infty$ for $\alpha, \beta > 0$. -/
theorem cesaroCoeff_prod_tendsto_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun p : ℕ × ℕ ↦ cesaroCoeff α p.1 * cesaroCoeff β p.2) atTop atTop := by
  rw [← Filter.prod_atTop_atTop_eq]
  exact ((cesaroCoeff_tendsto_atTop hα).comp tendsto_fst).atTop_mul_atTop₀
    ((cesaroCoeff_tendsto_atTop hβ).comp tendsto_snd)

/-- Uniform Toeplitz convergence to zero for bounded product-weight arrays. -/
theorem weighted_uniform_tendsto_zero {ι : Type*} {κ : ι → Type*} {l : Filter ι}
    {s : ∀ i, Finset (κ i)} {w : ∀ i, κ i → ℝ} {M : ι → ℝ} {g : ℝ → ℝ}
    (hM_pos : ∀ i, 0 < M i)
    (hw_pos : ∀ i, ∀ k ∈ s i, 0 < w i k)
    (hw_le : ∀ i, ∀ k ∈ s i, w i k ≤ 1)
    (hw_sum : ∀ i, ∑ k ∈ s i, w i k = M i)
    (hg_nn : ∀ t, 0 < t → 0 ≤ g t)
    (hg_lim : Tendsto g atTop (𝓝 0))
    (hM_lim : Tendsto M l atTop) :
    Tendsto (fun i ↦ ∑ k ∈ s i, (w i k / M i) * g (M i / w i k)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hg_lim.eventually (Metric.ball_mem_nhds 0 hε))
  filter_upwards [hM_lim.eventually_ge_atTop (max T₀ 1)] with i hi
  have hT₀_le : T₀ ≤ M i := (le_max_left _ _).trans hi
  have hsum_nn : 0 ≤ ∑ k ∈ s i, (w i k / M i) * g (M i / w i k) :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (div_nonneg (hw_pos i k hk).le (hM_pos i).le)
      (hg_nn _ (div_pos (hM_pos i) (hw_pos i k hk)))
  have hsum_lt : ∑ k ∈ s i, (w i k / M i) * g (M i / w i k) < ε := by
    have hbound : ∃ δ < ε, ∀ k ∈ s i, g (M i / w i k) ≤ δ := by
      rcases (s i).eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, hε, fun k hk ↦ by simp [hemp] at hk⟩
      · have hmem : ∀ k ∈ s i, T₀ ≤ M i / w i k := fun k hk ↦ by
          have hwk : 0 < w i k := hw_pos i k hk
          have hwk1 : w i k ≤ 1 := hw_le i k hk
          exact hT₀_le.trans ((le_div_iff₀ hwk).mpr (by nlinarith [hM_pos i]))
        let Mmax := (s i).sup' hne (fun k ↦ g (M i / w i k))
        refine ⟨Mmax, ?_, fun k hk ↦ Finset.le_sup' (fun j ↦ g (M i / w i j)) hk⟩
        obtain ⟨k₀, hk₀, hmax_eq⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ g (M i / w i k))
        have hlt_k₀ : g (M i / w i k₀) < ε := by
          have hg_ball : |g (M i / w i k₀)| < ε := by
            simpa [Real.dist_eq] using hT₀ _ (hmem k₀ hk₀)
          exact (le_abs_self _).trans_lt hg_ball
        dsimp [Mmax]; rw [hmax_eq]; exact hlt_k₀
    obtain ⟨δ, hδ_lt, hδ⟩ := hbound
    have hsum_weights : ∑ k ∈ s i, (w i k / M i) = 1 := by
      rw [← Finset.sum_div, hw_sum i, div_self (hM_pos i).ne']
    calc ∑ k ∈ s i, (w i k / M i) * g (M i / w i k)
        ≤ ∑ k ∈ s i, (w i k / M i) * δ := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (hδ k hk) (div_nonneg (hw_pos i k hk).le (hM_pos i).le)
      _ = (∑ k ∈ s i, (w i k / M i)) * δ := by rw [← Finset.sum_mul]
      _ = δ := by rw [hsum_weights, one_mul]
      _ < ε := hδ_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
  exact hsum_lt

private lemma integral_sq_trunc_div_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P) {K T δ : ℝ}
    (hK : 0 < K) (hKT : K ≤ T) (hδ : 0 ≤ δ)
    (hδ_tail : ∀ t, K ≤ t → t * P.real {ω | t < |X₀ ω|} ≤ δ) :
    (1 / T) * ∫ ω, (if |X₀ ω| ≤ T then (X₀ ω) ^ 2 else 0) ∂P ≤ K ^ 2 / T + 2 * δ := by
  have hT_pos : 0 < T := hK.trans_le hKT
  let f : Ω → ℝ := fun ω ↦ if |X₀ ω| ≤ T then |X₀ ω| else 0
  have hf_nn : 0 ≤ᵐ[P] f := .of_forall fun ω ↦ by
    dsimp [f]; split_ifs <;> positivity
  have hf_aem : AEMeasurable f P := by
    let g : ℝ → ℝ := fun x ↦ if |x| ≤ T then |x| else 0
    have hg : Measurable g :=
      Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        continuous_abs.measurable measurable_const
    exact hg.comp_aemeasurable hX₀
  have hsq_eq : (fun ω ↦ if |X₀ ω| ≤ T then (X₀ ω) ^ 2 else 0) = fun ω ↦ (f ω) ^ 2 := by
    ext ω; dsimp [f]; split_ifs <;> simp
  have hf_int_sq : Integrable (fun ω ↦ (f ω) ^ 2) P := by
    refine Integrable.of_bound (hf_aem.pow_const 2).aestronglyMeasurable (T ^ 2)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [f]; split_ifs with hle
    · exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    · simpa using sq_nonneg T
  have hofReal_eq : ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂P) =
      ∫⁻ t in Set.Ioi 0, P {ω | t < f ω} * ENNReal.ofReal (2 * t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int_sq (.of_forall fun _ ↦ sq_nonneg _)]
    have hpow : (fun ω ↦ ENNReal.ofReal ((f ω) ^ 2)) =
        fun ω ↦ ENNReal.ofReal (∫ t in (0 : ℝ)..f ω, 2 * t) := by
      ext ω
      have hderiv : ∀ t ∈ Set.uIcc 0 (f ω), HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
        fun t _ ↦ by simpa using hasDerivAt_pow 2 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      norm_num
    rw [hpow]
    exact lintegral_comp_eq_lintegral_meas_lt_mul P hf_nn hf_aem
      (fun _ _ ↦ (continuous_const.mul continuous_id).intervalIntegrable _ _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg zero_le_two ht.le)
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), P {ω | t < f ω} * ENNReal.ofReal (2 * t) ≤
      (Set.Ioc 0 K).indicator (fun t ↦ ENNReal.ofReal (2 * t)) t +
        (Set.Ioc K T).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) t := by
    intro t ht
    have ht_pos : 0 < t := ht
    by_cases htK : t ≤ K
    · have hmem : t ∈ Set.Ioc 0 K := ⟨ht_pos, htK⟩
      rw [Set.indicator_of_mem hmem]
      calc P {ω | t < f ω} * ENNReal.ofReal (2 * t)
          ≤ 1 * ENNReal.ofReal (2 * t) :=
            mul_le_mul_of_nonneg_right prob_le_one bot_le
        _ = ENNReal.ofReal (2 * t) := one_mul _
        _ ≤ ENNReal.ofReal (2 * t) + _ := le_self_add
    · push Not at htK
      by_cases htT : t ≤ T
      · have hmem : t ∈ Set.Ioc K T := ⟨htK, htT⟩
        have hsub : {ω | t < f ω} ⊆ {ω | t < |X₀ ω|} := fun ω hω ↦ by
          dsimp [f] at hω
          split_ifs at hω with hle
          · exact hω
          · exact (ht_pos.not_ge hω.le).elim
        have hmeas_le : P {ω | t < f ω} ≤ ENNReal.ofReal (P.real {ω | t < |X₀ ω|}) := by
          rw [ofReal_measureReal]
          exact measure_mono hsub
        have hprod_le : ENNReal.ofReal (P.real {ω | t < |X₀ ω|}) * ENNReal.ofReal (2 * t) ≤
            ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_mul measureReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          have htail_t := hδ_tail t htK.le
          linarith
        rw [Set.indicator_of_mem hmem]
        exact (mul_le_mul_of_nonneg_right hmeas_le bot_le).trans
          (hprod_le.trans le_add_self)
      · push Not at htT
        have hle : ∀ ω, f ω ≤ T := fun ω ↦ by
          dsimp [f]; split_ifs with h
          · exact h
          · exact hT_pos.le
        have hemp : {ω | t < f ω} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
          (lt_of_le_of_lt (hle ω) htT).not_ge hω.le
        rw [hemp, measure_empty, zero_mul]
        exact bot_le
  have hmeas1 :
      Measurable (fun t : ℝ ↦ (Set.Ioc 0 K).indicator (fun t ↦ ENNReal.ofReal (2 * t)) t) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)).indicator
      measurableSet_Ioc
  have hIoc1 : ∫⁻ t in Set.Ioi 0, (Set.Ioc 0 K).indicator (fun t ↦ ENNReal.ofReal (2 * t)) t ≤
      ENNReal.ofReal (K ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ioi, Set.indicator_indicator,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, lintegral_indicator measurableSet_Ioc]
    have hint_2 : IntegrableOn (fun t : ℝ ↦ 2 * t) (Set.Ioc 0 K) volume :=
      (continuous_const.mul continuous_id).integrableOn_Ioc
    have hint_eq : ∫⁻ t in Set.Ioc 0 K, ENNReal.ofReal (2 * t) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..K, 2 * t) := by
      rw [intervalIntegral.integral_of_le hK.le, ofReal_integral_eq_lintegral_ofReal hint_2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ mul_nonneg zero_le_two ht.1.le)]
    have hval : ∫ t in (0 : ℝ)..K, 2 * t = K ^ 2 := by
      have hderiv : ∀ t ∈ Set.uIcc 0 K, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
        fun t _ ↦ by simpa using hasDerivAt_pow 2 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      norm_num
    rw [hint_eq, hval]
  have hIoc2 : ∫⁻ t in Set.Ioi 0, (Set.Ioc K T).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) t ≤
      ENNReal.ofReal (2 * δ * T) := by
    rw [← lintegral_indicator measurableSet_Ioi, Set.indicator_indicator,
      Set.inter_eq_right.mpr ((Set.Ioc_subset_Ioc_left hK.le).trans Set.Ioc_subset_Ioi_self),
      lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [show 0 ≤ 2 * δ by positivity]
  have hbound_enn : ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂P) ≤
      ENNReal.ofReal (K ^ 2 + 2 * δ * T) := by
    rw [hofReal_eq]
    calc ∫⁻ t in Set.Ioi 0, P {ω | t < f ω} * ENNReal.ofReal (2 * t)
        ≤ ∫⁻ t in Set.Ioi 0,
            ((Set.Ioc 0 K).indicator (fun t ↦ ENNReal.ofReal (2 * t)) t +
              (Set.Ioc K T).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) t) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = (∫⁻ t in Set.Ioi 0, (Set.Ioc 0 K).indicator (fun t ↦ ENNReal.ofReal (2 * t)) t) +
            ∫⁻ t in Set.Ioi 0, (Set.Ioc K T).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) t :=
          lintegral_add_left hmeas1 _
      _ ≤ ENNReal.ofReal (K ^ 2) + ENNReal.ofReal (2 * δ * T) := add_le_add hIoc1 hIoc2
      _ = ENNReal.ofReal (K ^ 2 + 2 * δ * T) :=
          (ENNReal.ofReal_add (sq_nonneg K) (by positivity)).symm
  have hbound_real : ∫ ω, (f ω) ^ 2 ∂P ≤ K ^ 2 + 2 * δ * T := by
    have hnn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_enn
  rw [hsq_eq]
  calc (1 / T) * ∫ ω, (f ω) ^ 2 ∂P
      ≤ (1 / T) * (K ^ 2 + 2 * δ * T) := mul_le_mul_of_nonneg_left hbound_real (by positivity)
    _ = K ^ 2 / T + 2 * δ := by field_simp [hT_pos.ne']

/-- Feller truncated second-moment decay
$\frac{1}{T} \mathbb{E}[X_0^2 \mathbf{1}_{|X_0| \le T}] \to 0$. -/
theorem tendsto_feller_trunc_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (htail : Tendsto (fun t : ℝ ↦ t * P.real {ω | t < |X₀ ω|}) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ (1 / T) * ∫ ω, (if |X₀ ω| ≤ T then (X₀ ω) ^ 2 else 0) ∂P)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (htail.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))
  let K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  have htail_bound : ∀ t, K ≤ t → t * P.real {ω | t < |X₀ ω|} ≤ ε / 4 := fun t ht ↦ by
    have ht0 : K₀ ≤ t := (le_max_left K₀ 1).trans ht
    have hball : |t * P.real {ω | t < |X₀ ω|}| < ε / 4 := by
      simpa [Real.dist_eq] using hK₀ t ht0
    exact (le_abs_self _).trans hball.le
  filter_upwards [Ioi_mem_atTop (max K (2 * K ^ 2 / ε))] with T hT
  have hKT : K ≤ T := (le_max_left _ _).trans hT.le
  have hT_pos : 0 < T := hK_pos.trans_le hKT
  have hK2_lt : K ^ 2 / T < ε / 2 := by
    have hgt : 2 * K ^ 2 / ε < T := lt_of_le_of_lt (le_max_right _ _) hT
    rw [div_lt_iff₀ hT_pos]
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  have hle := integral_sq_trunc_div_le hX₀ hK_pos hKT (by positivity : 0 ≤ ε / 4) htail_bound
  have hnn : 0 ≤ (1 / T) * ∫ ω, (if |X₀ ω| ≤ T then (X₀ ω) ^ 2 else 0) ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦ by split_ifs <;> positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma tendsto_setIntegral_abs_tail_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) :
    Tendsto (fun T : ℝ ↦ ∫ ω in {ω | T < |X₀ ω|}, |X₀ ω| ∂P) atTop (𝓝 0) := by
  let Y : Ω → ℝ := hX₀.aestronglyMeasurable.mk X₀
  have hY_sm : StronglyMeasurable Y := hX₀.aestronglyMeasurable.stronglyMeasurable_mk
  have hY_meas : Measurable Y := hY_sm.measurable
  have hY_ae : X₀ =ᵐ[P] Y := hX₀.aestronglyMeasurable.ae_eq_mk
  have hY_int : Integrable Y P := hX₀.congr hY_ae
  have heq : (fun T : ℝ ↦ ∫ ω in {ω | T < |X₀ ω|}, |X₀ ω| ∂P) =
      fun T : ℝ ↦ ∫ ω, ({ω | T < |Y ω|}).indicator (fun ω ↦ |Y ω|) ω ∂P := by
    ext T
    have hs_meas : MeasurableSet {ω | T < |Y ω|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hY_meas)
    rw [integral_indicator hs_meas]
    refine setIntegral_congr_set ?_ |>.trans (setIntegral_congr_ae hs_meas ?_)
    · filter_upwards [hY_ae] with ω hω
      simp only [hω]
    · filter_upwards [hY_ae] with ω hω _
      simp [hω]
  rw [heq, ← integral_zero Ω ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |Y ω|)
    (Eventually.of_forall fun T ↦
      ((continuous_abs.measurable.comp hY_meas).indicator
        (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp hY_meas))).aestronglyMeasurable)
    (Eventually.of_forall fun T ↦ .of_forall fun ω ↦ ?_) hY_int.abs (.of_forall fun ω ↦ ?_)
  · by_cases hω : ω ∈ {ω' | T < |Y ω'|} <;> simp [hω]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop |Y ω|] with T (hT : |Y ω| < T)
    have hnot : ω ∉ {ω' | T < |Y ω'|} := fun (h : T < |Y ω|) ↦ hT.not_ge h.le
    rw [Set.indicator_of_notMem hnot]

private lemma abs_integral_trunc_le_setIntegral_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) (hmean : ∫ ω, X₀ ω ∂P = 0)
    {w M : ℝ} (hw : 0 < w) :
    |∫ ω, (if w * |X₀ ω| ≤ M then X₀ ω else 0) ∂P| ≤
      ∫ ω in {ω | M / w < |X₀ ω|}, |X₀ ω| ∂P := by
  let f₁ : Ω → ℝ := fun ω ↦ if w * |X₀ ω| ≤ M then X₀ ω else 0
  let f₂ : Ω → ℝ := fun ω ↦ if M < w * |X₀ ω| then X₀ ω else 0
  have hf₁_int : Integrable f₁ P := by
    let g : ℝ → ℝ := fun x ↦ if w * |x| ≤ M then x else 0
    have hg : Measurable g :=
      Measurable.ite (measurableSet_le (measurable_const.mul continuous_abs.measurable)
        measurable_const) measurable_id measurable_const
    refine hX₀.abs.mono' (hg.comp_aemeasurable hX₀.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    dsimp [f₁]; split_ifs <;> simp
  have hf₂_int : Integrable f₂ P := by
    let g : ℝ → ℝ := fun x ↦ if M < w * |x| then x else 0
    have hg : Measurable g :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul
        continuous_abs.measurable)) measurable_id measurable_const
    refine hX₀.abs.mono' (hg.comp_aemeasurable hX₀.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    dsimp [f₂]; split_ifs <;> simp
  have hsum : (fun ω ↦ f₁ ω + f₂ ω) = X₀ := by
    ext ω; dsimp [f₁, f₂]; split_ifs with h₁ h₂ <;> linarith
  have hadd : ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P = 0 := by
    rw [← integral_add hf₁_int hf₂_int, hsum, hmean]
  have hneg : ∫ ω, f₁ ω ∂P = -∫ ω, f₂ ω ∂P := eq_neg_of_add_eq_zero_left hadd
  let u : Set Ω := {ω | M / w < |X₀ ω|}
  have hu_nm : NullMeasurableSet u P :=
    nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
      hX₀.aemeasurable)
  have hf₂_eq : (fun ω ↦ |f₂ ω|) = u.indicator (fun ω ↦ |X₀ ω|) := by
    ext ω
    by_cases hω : ω ∈ u
    · have hlt : M < w * |X₀ ω| := by
        change M / w < |X₀ ω| at hω; rwa [div_lt_iff₀ hw, mul_comm] at hω
      simp [f₂, u, hω, hlt]
    · have hle : w * |X₀ ω| ≤ M := by
        change ¬ M / w < |X₀ ω| at hω; rw [div_lt_iff₀ hw, mul_comm] at hω; exact not_lt.mp hω
      simp [f₂, u, hω, not_lt.mpr hle]
  calc |∫ ω, f₁ ω ∂P|
      = |∫ ω, f₂ ω ∂P| := by rw [hneg, abs_neg]
    _ ≤ ∫ ω, |f₂ ω| ∂P := abs_integral_le_integral_abs
    _ = ∫ ω in u, |X₀ ω| ∂P := by rw [hf₂_eq, integral_indicator₀ hu_nm]

/-- Zero-mean convergence of `cesaroTruncMean1D` for an integrable random variable with mean `0`. -/
theorem cesaroTruncMean1D_tendsto_zero_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X₀ : Ω → ℝ}
    (hX₀ : Integrable X₀ P) (hmean : ∫ ω, X₀ ω ∂P = 0) :
    Tendsto (cesaroTruncMean1D α P X₀) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun T ↦ ∫ ω in {ω | T < |X₀ ω|}, |X₀ ω| ∂P
  have h_unif : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) *
        g (cesaroCoeff α n / cesaroCoeff (α - 1) (n - k))) atTop (𝓝 0) :=
    weighted_uniform_tendsto_zero
      (fun n ↦ cesaroCoeff_pos (by linarith) n)
      (fun n k _ ↦ cesaroCoeff_pos (by linarith) (n - k))
      (fun n k _ ↦ cesaroCoeff_sub_one_le_one hα0.le hα1 (n - k))
      (fun n ↦ sum_range_add_one_cesaroCoeff_sub_one α n)
      (fun _ _ ↦ setIntegral_nonneg_of_ae (.of_forall fun _ ↦ abs_nonneg _))
      (tendsto_setIntegral_abs_tail_zero hX₀)
      (cesaroCoeff_tendsto_atTop hα0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) h_unif (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
  rw [cesaroTruncMean1D_apply]
  have hM_pos : 0 < cesaroCoeff α n := cesaroCoeff_pos (by linarith) n
  rw [abs_div, abs_of_pos hM_pos, div_eq_mul_inv,
    ← abs_of_pos (inv_pos.mpr hM_pos), ← abs_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hw_pos : 0 < cesaroCoeff (α - 1) (n - k) := cesaroCoeff_pos (by linarith) (n - k)
  rw [abs_mul, abs_mul, abs_of_pos hw_pos, abs_of_pos (inv_pos.mpr hM_pos)]
  calc cesaroCoeff (α - 1) (n - k) *
        |∫ ω, (if cesaroCoeff (α - 1) (n - k) * |X₀ ω| ≤ cesaroCoeff α n then X₀ ω else 0) ∂P| *
        (cesaroCoeff α n)⁻¹
      = (cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) *
          |∫ ω, (if cesaroCoeff (α - 1) (n - k) * |X₀ ω| ≤ cesaroCoeff α n
            then X₀ ω else 0) ∂P| := by ring
    _ ≤ (cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n) *
          g (cesaroCoeff α n / cesaroCoeff (α - 1) (n - k)) :=
        mul_le_mul_of_nonneg_left
          (abs_integral_trunc_le_setIntegral_tail hX₀ hmean hw_pos)
          (div_nonneg hw_pos.le hM_pos.le)

/-- Zero-mean convergence of `cesaroTruncMean2D` for an integrable random variable with mean `0`. -/
theorem cesaroTruncMean2D_tendsto_zero_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) (hmean : ∫ ω, X₀ ω ∂P = 0) :
    Tendsto (fun p : ℕ × ℕ ↦ cesaroTruncMean2D α β P X₀ p.1 p.2) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun T ↦ ∫ ω in {ω | T < |X₀ ω|}, |X₀ ω| ∂P
  let s : ℕ × ℕ → Finset (ℕ × ℕ) := fun p ↦
    Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)
  let w : ℕ × ℕ → ℕ × ℕ → ℝ := fun p q ↦
    cesaroCoeff (α - 1) (p.1 - q.1) * cesaroCoeff (β - 1) (p.2 - q.2)
  let M : ℕ × ℕ → ℝ := fun p ↦ cesaroCoeff α p.1 * cesaroCoeff β p.2
  have hM_pos : ∀ p, 0 < M p := fun p ↦
    mul_pos (cesaroCoeff_pos (by linarith) p.1) (cesaroCoeff_pos (by linarith) p.2)
  have hw_pos : ∀ p, ∀ q ∈ s p, 0 < w p q := fun p q _ ↦
    mul_pos (cesaroCoeff_pos (by linarith) (p.1 - q.1))
      (cesaroCoeff_pos (by linarith) (p.2 - q.2))
  have hw_le : ∀ p, ∀ q ∈ s p, w p q ≤ 1 := fun p q _ ↦
    (mul_le_mul_of_nonneg_right (cesaroCoeff_sub_one_le_one hα0.le hα1 (p.1 - q.1))
      (cesaroCoeff_pos (by linarith) (p.2 - q.2)).le).trans
      (by simpa using cesaroCoeff_sub_one_le_one hβ0.le hβ1 (p.2 - q.2))
  have hw_sum : ∀ p, ∑ q ∈ s p, w p q = M p := fun p ↦ by
    dsimp [s, w, M]
    rw [Finset.sum_product]
    have hfac : ∀ k ∈ Finset.range (p.1 + 1),
        (∑ l ∈ Finset.range (p.2 + 1),
          cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l)) =
        cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff β p.2 := fun k _ ↦ by
      rw [← Finset.mul_sum, sum_range_add_one_cesaroCoeff_sub_one β p.2]
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, sum_range_add_one_cesaroCoeff_sub_one α p.1]
  have h_unif : Tendsto (fun p : ℕ × ℕ ↦ ∑ q ∈ s p, (w p q / M p) * g (M p / w p q))
      atTop (𝓝 0) :=
    weighted_uniform_tendsto_zero hM_pos hw_pos hw_le hw_sum
      (fun _ _ ↦ setIntegral_nonneg_of_ae (.of_forall fun _ ↦ abs_nonneg _))
      (tendsto_setIntegral_abs_tail_zero hX₀)
      (cesaroCoeff_prod_tendsto_atTop hα0 hβ0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) h_unif (fun p ↦ abs_nonneg _) (fun p ↦ ?_)
  rw [cesaroTruncMean2D_apply]
  have hMp : 0 < M p := hM_pos p
  rw [abs_div, abs_of_pos hMp, div_eq_mul_inv,
    ← abs_of_pos (inv_pos.mpr hMp), ← abs_mul]
  have hrew : (∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
      cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) *
        ∫ ω, (if cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * |X₀ ω| ≤
            cesaroCoeff α p.1 * cesaroCoeff β p.2 then X₀ ω else 0) ∂P) * (M p)⁻¹ =
      ∑ q ∈ s p, (w p q / M p) *
        ∫ ω, (if w p q * |X₀ ω| ≤ M p then X₀ ω else 0) ∂P := by
    dsimp [s, w, M]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
  rw [abs_mul, abs_of_nonneg (div_nonneg (hw_pos p q hq).le hMp.le)]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_trunc_le_setIntegral_tail hX₀ hmean (hw_pos p q hq))
    (div_nonneg (hw_pos p q hq).le hMp.le)


end Papers.arxiv_0904_0538
