module

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_0904_0538.CesaroWeights

/-!
# One- and Two-Dimensional Cesàro Means and Toeplitz Preliminaries

Formalization of 1D and 2D Cesàro means (`cesaroMean1D`, `IsCesaroSummable1D`, `cesaroMean2D`,
`IsCesaroSummable2D`), backward reindexing, i.i.d. probability sum invariance, and 1D/2D Toeplitz
weighted mean convergence preliminaries (`arXiv:0904.0538`, Sections 1 and 2).

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroMean1D`, `Papers.«arxiv-0904.0538».IsCesaroSummable1D`,
  `Papers.«arxiv-0904.0538».cesaroMean2D`, `Papers.«arxiv-0904.0538».IsCesaroSummable2D`.
* `Papers.«arxiv-0904.0538».sum_cesaro_backward_eq`,
  `Papers.«arxiv-0904.0538».sum_measureReal_cesaro_backward_eq`.
* `Papers.«arxiv-0904.0538».tendsto_arith_mean_Icc_zero`,
  `Papers.«arxiv-0904.0538».tendsto_weighted_sum_div_zero`,
  `Papers.«arxiv-0904.0538».tendsto_weighted_doubleSum_div_zero`,
  `Papers.«arxiv-0904.0538».tendsto_weighted_doubleSum_array_div_zero`,
  `Papers.«arxiv-0904.0538».tendsto_sum_Icc_rpow_sub_one_atTop`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538`, Sections 1 and 2):
* `\label{ceskonv}` (eq. 1.2), Definition 1.1 (`\label{ceskonv2}`, eq. 1.3), and `\label{ces2}`
  (eq. 1.4): `cesaroMean1D`, `IsCesaroSummable1D`, `cesaroMean2D`, `IsCesaroSummable2D`.
* `\label{potens}` (eq. 2.1), `\label{mv}` (eq. 2.4), and `\label{wmv}` (eq. 2.5):
  `sum_cesaro_backward_eq`, `sum_measureReal_cesaro_backward_eq`,
  `tendsto_arith_mean_Icc_zero`, `tendsto_weighted_sum_div_zero`,
  `tendsto_weighted_doubleSum_div_zero`, `tendsto_weighted_doubleSum_array_div_zero`.

## Formalization notes

* **Typographical macros in Definition 1.1 (`\label{ceskonv2}`, line 336, `arXiv:0904.0538`)**:
  Equation `(1.3)` writes `\sumsumnull \ankame \anlbme x_{k,l}`, expanding to
  $\sum_{m,n} \sum_{k,l=0}^{m,n} A_{n-k}^{\alpha-1} A_{n-l}^{\beta-1} x_{k,l}$ (outer sum macro
  `\sumsumnull` instead of `\ssumnull` and first weight $A_{n-k}^{\alpha-1}$ instead of
  $A_{m-k}^{\alpha-1}$). Equation `(1.4)` (`\label{ces2}`, line 364) and later sections use
  $\frac{1}{A_m^\alpha A_n^\beta} \sum_{k,l=0}^{m,n} A_{m-k}^{\alpha-1} A_{n-l}^{\beta-1} x_{k,l}$,
  formalized in `cesaroMean2D` and `IsCesaroSummable2D`.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Topology Nat

/-! ### 4. One- and two-dimensional Cesàro means and summability -/

/-- The 1D Cesàro mean of order $\alpha$ of $x : \mathbb{N} \to \mathbb{R}$ at $n$:
$\frac{1}{A_n^\alpha} \sum_{k=0}^n A_{n - k}^{\alpha - 1} x_k$. -/
noncomputable def cesaroMean1D (α : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) * x k) / cesaroCoeff α n

/-- Definitional unfolding of `cesaroMean1D`. -/
theorem cesaroMean1D_def (α : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    cesaroMean1D α x n =
      (∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) * x k) / cesaroCoeff α n := by
  rfl

/-- $x : \mathbb{N} \to \mathbb{R}$ is $(C, \alpha)$-summable to $\mu$ if its order-$\alpha$
Cesàro means converge to $\mu$. -/
def IsCesaroSummable1D (α : ℝ) (x : ℕ → ℝ) (μ : ℝ) : Prop :=
  Tendsto (cesaroMean1D α x) atTop (𝓝 μ)

/-- Definitional unfolding of `IsCesaroSummable1D`. -/
theorem isCesaroSummable1D_def (α : ℝ) (x : ℕ → ℝ) (μ : ℝ) :
    IsCesaroSummable1D α x μ = Tendsto (cesaroMean1D α x) atTop (𝓝 μ) := by rfl

@[simp, grind =] theorem isCesaroSummable1D_iff (α : ℝ) (x : ℕ → ℝ) (μ : ℝ) :
    IsCesaroSummable1D α x μ ↔ Tendsto (cesaroMean1D α x) atTop (𝓝 μ) := by rfl

/-- $(C, 0)$ Cesàro means coincide with the original sequence. -/
@[simp, grind =] theorem cesaroMean1D_zero_eq (x : ℕ → ℝ) (n : ℕ) : cesaroMean1D 0 x n = x n := by
  rw [cesaroMean1D_def, cesaroCoeff_zero_param, div_one, zero_sub, Finset.sum_range_succ,
    Nat.sub_self, cesaroCoeff_zero, one_mul]
  have hzero : (∑ k ∈ Finset.range n, cesaroCoeff (-1) (n - k) * x k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk
      rw [show n - k = (n - 1 - k) + 1 by omega, cesaroCoeff_neg_one_succ, zero_mul]
  rw [hzero, zero_add]

/-- $(C, 0)$-summability is ordinary convergence as $n \to \infty$. -/
theorem isCesaroSummable1D_zero_iff (x : ℕ → ℝ) (μ : ℝ) :
    IsCesaroSummable1D 0 x μ ↔ Tendsto x atTop (𝓝 μ) := by
  rw [isCesaroSummable1D_iff, show cesaroMean1D 0 x = x from funext (cesaroMean1D_zero_eq x)]

/-- $(C, 1)$ Cesàro means coincide with the arithmetic means over $\{0, \dots, n\}$. -/
theorem cesaroMean1D_one_eq (x : ℕ → ℝ) (n : ℕ) :
    cesaroMean1D 1 x n = (∑ k ∈ Finset.range (n + 1), x k) / ((n : ℝ) + 1) := by
  simp [cesaroMean1D_def]

/-- For $\alpha > -1$, the 1D Cesàro mean of a constant sequence equals that constant. -/
theorem cesaroMean1D_const {α : ℝ} (hα : -1 < α) (c : ℝ) (n : ℕ) :
    cesaroMean1D α (fun _ ↦ c) n = c := by
  rw [cesaroMean1D_def, ← Finset.sum_mul, sum_range_add_one_cesaroCoeff_sub_one,
    mul_div_cancel_left₀ c (cesaroCoeff_ne_zero hα n)]

/-- Additivity of `cesaroMean1D` in the sequence argument. -/
theorem cesaroMean1D_add (α : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    cesaroMean1D α (fun k ↦ x k + y k) n = cesaroMean1D α x n + cesaroMean1D α y n := by
  simp only [cesaroMean1D_def, mul_add, Finset.sum_add_distrib, add_div]

/-- Subtraction linearity of `cesaroMean1D` in the sequence argument. -/
theorem cesaroMean1D_sub (α : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    cesaroMean1D α (fun k ↦ x k - y k) n = cesaroMean1D α x n - cesaroMean1D α y n := by
  simp only [cesaroMean1D_def, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Scalar homogeneity of `cesaroMean1D` in the sequence argument. -/
theorem cesaroMean1D_smul (α c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    cesaroMean1D α (fun k ↦ c * x k) n = c * cesaroMean1D α x n := by
  rw [cesaroMean1D_def, cesaroMean1D_def, mul_div_assoc', Finset.mul_sum]
  exact congrArg (· / cesaroCoeff α n) (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- The 2D Cesàro mean of order $(\alpha, \beta)$ of an array $x : \mathbb{N} \times \mathbb{N} \to
\mathbb{R}$ at indices $(m, n)$. -/
noncomputable def cesaroMean2D (α β : ℝ) (x : ℕ × ℕ → ℝ) (m n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
    cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) * x (k, l)) /
    (cesaroCoeff α m * cesaroCoeff β n)

/-- Definitional unfolding of `cesaroMean2D`. -/
theorem cesaroMean2D_def (α β : ℝ) (x : ℕ × ℕ → ℝ) (m n : ℕ) :
    cesaroMean2D α β x m n =
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) * x (k, l)) /
        (cesaroCoeff α m * cesaroCoeff β n) := by rfl

/-- A two-parameter array $x : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ is
$(C, \alpha, \beta)$-summable to $\mu \in \mathbb{R}$ if its order-$(\alpha, \beta)$ Cesàro means
converge to $\mu$ along $\mathrm{atTop}$ on $\mathbb{N} \times \mathbb{N}$. -/
def IsCesaroSummable2D (α β : ℝ) (x : ℕ × ℕ → ℝ) (μ : ℝ) : Prop :=
  Tendsto (fun p : ℕ × ℕ ↦ cesaroMean2D α β x p.1 p.2) atTop (𝓝 μ)

/-- Definitional unfolding of `IsCesaroSummable2D`. -/
theorem isCesaroSummable2D_def (α β : ℝ) (x : ℕ × ℕ → ℝ) (μ : ℝ) :
    IsCesaroSummable2D α β x μ =
      Tendsto (fun p : ℕ × ℕ ↦ cesaroMean2D α β x p.1 p.2) atTop (𝓝 μ) := by rfl

@[simp, grind =] theorem isCesaroSummable2D_iff (α β : ℝ) (x : ℕ × ℕ → ℝ) (μ : ℝ) :
    IsCesaroSummable2D α β x μ ↔
      Tendsto (fun p : ℕ × ℕ ↦ cesaroMean2D α β x p.1 p.2) atTop (𝓝 μ) := by rfl

@[simp, grind =] theorem cesaroMean2D_zero_zero (α β : ℝ) (x : ℕ × ℕ → ℝ) :
    cesaroMean2D α β x 0 0 = x (0, 0) := by simp [cesaroMean2D_def]

/-- Factorization of `cesaroMean2D` as iterated 1D Cesàro means. -/
theorem cesaroMean2D_eq_iterated_cesaroMean1D (α β : ℝ) (x : ℕ × ℕ → ℝ) (m n : ℕ) :
    cesaroMean2D α β x m n =
      cesaroMean1D α (fun k ↦ cesaroMean1D β (fun l ↦ x (k, l)) n) m := by
  rw [cesaroMean2D_def, cesaroMean1D_def, div_mul_eq_div_div, div_right_comm]
  refine congrArg (· / cesaroCoeff α m) ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cesaroMean1D_def, mul_div_assoc', Finset.mul_sum]
  exact congrArg (· / cesaroCoeff β n) (Finset.sum_congr rfl fun l _ ↦ by ring)

/-- $(C, 0, 0)$ Cesàro means coincide with the array entries $x_{m, n}$. -/
@[simp, grind =]
theorem cesaroMean2D_zero_param (x : ℕ × ℕ → ℝ) (m n : ℕ) :
    cesaroMean2D 0 0 x m n = x (m, n) := by
  simp [cesaroMean2D_eq_iterated_cesaroMean1D]

/-- $(C, 1, 1)$ Cesàro means coincide with the two-dimensional rectangular arithmetic means over
$\{0, \dots, m\} \times \{0, \dots, n\}$. -/
theorem cesaroMean2D_one_param (x : ℕ × ℕ → ℝ) (m n : ℕ) :
    cesaroMean2D 1 1 x m n =
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1), x (k, l)) /
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by simp [cesaroMean2D_def]

/-- For $\alpha, \beta > -1$, the 2D Cesàro mean of a constant array equals that constant. -/
theorem cesaroMean2D_const {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (c : ℝ) (m n : ℕ) :
    cesaroMean2D α β (fun _ ↦ c) m n = c := by
  simp_rw [cesaroMean2D_eq_iterated_cesaroMean1D, cesaroMean1D_const hβ, cesaroMean1D_const hα]

/-- Additivity of `cesaroMean2D` in the array argument. -/
theorem cesaroMean2D_add (α β : ℝ) (x y : ℕ × ℕ → ℝ) (m n : ℕ) :
    cesaroMean2D α β (fun p ↦ x p + y p) m n = cesaroMean2D α β x m n + cesaroMean2D α β y m n := by
  simp only [cesaroMean2D_def, mul_add, Finset.sum_add_distrib, add_div]

/-- Subtraction linearity of `cesaroMean2D` in the array argument. -/
theorem cesaroMean2D_sub (α β : ℝ) (x y : ℕ × ℕ → ℝ) (m n : ℕ) :
    cesaroMean2D α β (fun p ↦ x p - y p) m n = cesaroMean2D α β x m n - cesaroMean2D α β y m n := by
  simp only [cesaroMean2D_def, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Centering identity for `cesaroMean2D` when $\alpha, \beta > -1$. -/
theorem cesaroMean2D_sub_const {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (x : ℕ × ℕ → ℝ) (c : ℝ)
    (m n : ℕ) : cesaroMean2D α β (fun p ↦ x p - c) m n = cesaroMean2D α β x m n - c := by
  rw [cesaroMean2D_sub, cesaroMean2D_const hα hβ]

/-- Scalar homogeneity of `cesaroMean2D` in the array argument. -/
theorem cesaroMean2D_smul (α β c : ℝ) (x : ℕ × ℕ → ℝ) (m n : ℕ) :
    cesaroMean2D α β (fun p ↦ c * x p) m n = c * cesaroMean2D α β x m n := by
  simp_rw [cesaroMean2D_eq_iterated_cesaroMean1D, cesaroMean1D_smul]

/-- Measurability of the random 2D Cesàro mean for a measurable random field $X$. -/
@[fun_prop] theorem measurable_cesaroMean2D {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ)
    {X : ℕ × ℕ → Ω → ℝ} (hX : ∀ p, Measurable (X p)) (m n : ℕ) :
    Measurable (fun ω ↦ cesaroMean2D α β (fun p ↦ X p ω) m n) := by
  simp only [cesaroMean2D_def]
  exact (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
    (hX (k, l)).const_mul _).div_const _

/-! ### 5. Backward reindexing and Toeplitz weighted mean preliminaries -/

/-- Backward reindexing $(k, l) \mapsto (m - k, n - l)$ on $\{0, \dots, m\} \times \{0, \dots, n\}$
for functionals of the Cesàro product weight and lattice coordinate. -/
theorem sum_cesaro_backward_eq (α β : ℝ) (Φ : ℝ → ℕ × ℕ → ℝ) (m n : ℕ) :
    (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
      Φ (cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l)) (k, l)) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        Φ (cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l) (m - k, n - l) := by
  rw [← Finset.sum_range_reflect (fun k ↦ ∑ l ∈ Finset.range (n + 1),
    Φ (cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l) (m - k, n - l)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_range_reflect (fun l ↦
    Φ (cesaroCoeff (α - 1) (m + 1 - 1 - k) * cesaroCoeff (β - 1) l)
      (m - (m + 1 - 1 - k), n - l)) (n + 1)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [show m + 1 - 1 - k = m - k by omega, show n + 1 - 1 - l = n - l by omega,
    show m - (m - k) = k by omega, show n - (n - l) = l by omega]

/-- Backward reindexing representation of `cesaroMean2D`. -/
theorem cesaroMean2D_eq_backward (α β : ℝ) (x : ℕ × ℕ → ℝ) (m n : ℕ) :
    cesaroMean2D α β x m n =
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * x (m - k, n - l)) /
        (cesaroCoeff α m * cesaroCoeff β n) := by
  rw [cesaroMean2D_def, sum_cesaro_backward_eq α β (fun w p ↦ w * x p) m n]

/-- For a random field $X$ on a finite measure space whose entries are identically distributed with
$X_0$, the Cesàro-weighted tail probability sum over $\{0, \dots, m\} \times \{0, \dots, n\}$
coincides with the backward-reindexed sum for $X_0$. -/
theorem sum_measureReal_cesaro_backward_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ p, IdentDistrib (X p) X₀ μ μ) (α β t : ℝ) (m n : ℕ) :
    (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
      μ.real {ω | t < cesaroCoeff (α - 1) (m - k) * cesaroCoeff (β - 1) (n - l) * |X (k, l) ω|}) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        μ.real {ω | t < cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |X₀ ω|} := by
  have hid : ∀ (w : ℝ) (p : ℕ × ℕ),
      μ.real {ω | t < w * |X p ω|} = μ.real {ω | t < w * |X₀ ω|} := fun w p ↦
    congrArg ENNReal.toReal <| (hX p).measure_mem_eq
      (isOpen_lt continuous_const (continuous_const.mul continuous_abs)).measurableSet
  simp_rw [hid]; exact sum_cesaro_backward_eq α β (fun w _ ↦ μ.real {ω | t < w * |X₀ ω|}) m n

private lemma sum_Icc_ite_lt_le {w : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k) (K m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, if k < K then w k else 0) ≤ ∑ k ∈ Finset.Icc 1 K, w k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
    (fun k hk _ ↦ hw k (Finset.mem_Icc.mp hk).1)
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega

/-- 1D Toeplitz weighted mean convergence to zero: if $w_k \ge 0$ for $k \ge 1$,
$B_n = \sum_{k=1}^n w_k \to \infty$, and $a_n \to 0$, then
$\frac{1}{B_n} \sum_{k=1}^n w_k a_k \to 0$ as $n \to \infty$. -/
theorem tendsto_weighted_sum_div_zero {w a : ℕ → ℝ} (hw : ∀ k ≥ 1, 0 ≤ w k)
    (hB : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, w k) atTop atTop)
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.Icc 1 n, w k * a k) / ∑ k ∈ Finset.Icc 1 n, w k)
      atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, w k
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ha.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  let S : Finset ℝ := insert 1 ((Finset.Icc 1 K).image (fun k ↦ |a k|))
  let C : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le zero_lt_one (Finset.le_max' S 1 (Finset.mem_insert_self _ _))
  have ha_pt : ∀ k ≥ 1, |a k| ≤ ε / 2 + if k < K then C else 0 := fun k hk ↦ by
    split_ifs with hlt
    · have hle : |a k| ≤ C := Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk, hlt.le⟩)))
      linarith
    · linarith [show |a k| < ε / 2 by simpa [Real.dist_eq] using hK k (not_lt.mp hlt)]
  filter_upwards [hB.eventually_ge_atTop (max 1 (2 * C * B K / ε + 1))] with n hnB
  have hBn_pos : 0 < B n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hnB)
  have htail : C * B K / B n < ε / 2 := by
    have hgt : 2 * C * B K / ε < B n :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hnB)
    have hmul := (div_lt_iff₀ hε).mp hgt
    rw [div_lt_iff₀ hBn_pos]; linarith
  have hsum_le : |∑ k ∈ Finset.Icc 1 n, w k * a k| ≤ ε / 2 * B n + C * B K := by
    calc |∑ k ∈ Finset.Icc 1 n, w k * a k|
        ≤ ∑ k ∈ Finset.Icc 1 n, w k * |a k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k hk ↦ by
            rw [abs_mul, abs_of_nonneg (hw k (Finset.mem_Icc.mp hk).1)])
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (w k * (ε / 2) + C * if k < K then w k else 0) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have h1 := mul_le_mul_of_nonneg_left (ha_pt k hk1) (hw k hk1)
          split_ifs at h1 ⊢ <;> linarith
      _ ≤ ε / 2 * B n + C * B K := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm (B n), ← Finset.mul_sum]
          gcongr; exact sum_Icc_ite_lt_le hw K n
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hBn_pos]
  calc |∑ k ∈ Finset.Icc 1 n, w k * a k| / B n
      ≤ (ε / 2 * B n + C * B K) / B n := div_le_div_of_nonneg_right hsum_le hBn_pos.le
    _ = ε / 2 + C * B K / B n := by rw [add_div, mul_div_cancel_right₀ _ hBn_pos.ne']
    _ < ε := by linarith

/-- 1D arithmetic mean convergence to zero: if $a_n \to 0$, then
$\frac{1}{n} \sum_{k=1}^n a_k \to 0$ as $n \to \infty$. -/
theorem tendsto_arith_mean_Icc_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, a k) / (n : ℝ)) atTop (𝓝 0) := by
  refine (tendsto_weighted_sum_div_zero (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (tendsto_natCast_atTop_atTop.congr fun n ↦ by simp) ha).congr fun n ↦ by simp

/-- 2D triangular-array Toeplitz product-weight convergence to zero: if $w_{1,k}, w_{2,l} \ge 0$,
$B_{1,m} = \sum_{k=1}^m w_{1,k} \to \infty$, $B_{2,n} = \sum_{l=1}^n w_{2,l} \to \infty$,
$a_{m,n,k,l}$ is eventually uniformly bounded on $\{1, \dots, m\} \times \{1, \dots, n\}$, and
for every $\varepsilon > 0$ there exists $K$ such that eventually $|a_{m,n,k,l}| \le \varepsilon$
for $K \le k \le m$ and $K \le l \le n$, then
$\frac{1}{B_{1,m} B_{2,n}} \sum_{k=1}^m \sum_{l=1}^n w_{1,k} w_{2,l} a_{m,n,k,l} \to 0$. -/
theorem tendsto_weighted_doubleSum_array_div_zero {w₁ w₂ : ℕ → ℝ} {a : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hw₁ : ∀ k ≥ 1, 0 ≤ w₁ k) (hw₂ : ∀ l ≥ 1, 0 ≤ w₂ l)
    (hB₁ : Tendsto (fun m ↦ ∑ k ∈ Finset.Icc 1 m, w₁ k) atTop atTop)
    (hB₂ : Tendsto (fun n ↦ ∑ l ∈ Finset.Icc 1 n, w₂ l) atTop atTop)
    (hbdd : ∃ C, ∀ᶠ p : ℕ × ℕ in atTop,
      ∀ k ∈ Finset.Icc 1 p.1, ∀ l ∈ Finset.Icc 1 p.2, |a p.1 p.2 k l| ≤ C)
    (ha : ∀ ε > 0, ∃ K, ∀ᶠ p : ℕ × ℕ in atTop,
      ∀ k ∈ Finset.Icc K p.1, ∀ l ∈ Finset.Icc K p.2, |a p.1 p.2 k l| ≤ ε) :
    Tendsto (fun p : ℕ × ℕ ↦
      (∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2, w₁ k * w₂ l * a p.1 p.2 k l) /
        ((∑ k ∈ Finset.Icc 1 p.1, w₁ k) * ∑ l ∈ Finset.Icc 1 p.2, w₂ l)) atTop (𝓝 0) := by
  let B₁ : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, w₁ k
  let B₂ : ℕ → ℝ := fun n ↦ ∑ l ∈ Finset.Icc 1 n, w₂ l
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := ha (ε / 3) (by positivity)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hB₁.eventually_ge_atTop (max 1 (3 * C * B₁ K / ε + 1)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hB₂.eventually_ge_atTop (max 1 (3 * C * B₂ K / ε + 1)))
  have hB₁_ev : ∀ᶠ p : ℕ × ℕ in atTop, max 1 (3 * C * B₁ K / ε + 1) ≤ B₁ p.1 :=
    eventually_atTop.mpr ⟨(M₁, 0), fun p hp ↦ hM₁ p.1 hp.1⟩
  have hB₂_ev : ∀ᶠ p : ℕ × ℕ in atTop, max 1 (3 * C * B₂ K / ε + 1) ≤ B₂ p.2 :=
    eventually_atTop.mpr ⟨(0, N₁), fun p hp ↦ hN₁ p.2 hp.2⟩
  filter_upwards [hC₀, hK, hB₁_ev, hB₂_ev] with ⟨m, n⟩ hp_bdd hp_small hpB₁ hpB₂
  have hBm_pos : 0 < B₁ m := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hpB₁)
  have hBn_pos : 0 < B₂ n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hpB₂)
  have htail₁ : C * B₁ K / B₁ m < ε / 3 := by
    have hmul := (div_lt_iff₀ hε).mp (lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hpB₁))
    rw [div_lt_iff₀ hBm_pos]; linarith
  have htail₂ : C * B₂ K / B₂ n < ε / 3 := by
    have hmul := (div_lt_iff₀ hε).mp (lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hpB₂))
    rw [div_lt_iff₀ hBn_pos]; linarith
  have hpt : ∀ k ∈ Finset.Icc 1 m, ∀ l ∈ Finset.Icc 1 n,
      |a m n k l| ≤ ε / 3 + (if k < K then C else 0) + (if l < K then C else 0) := by
    intro k hk l hl
    have hb : |a m n k l| ≤ C := (hp_bdd k hk l hl).trans (le_max_left C₀ 1)
    by_cases hkK : k < K
    · split_ifs <;> linarith
    · by_cases hlK : l < K
      · simp only [hkK, ↓reduceIte, hlK]; linarith
      · have hs := hp_small k (Finset.mem_Icc.mpr ⟨not_lt.mp hkK, (Finset.mem_Icc.mp hk).2⟩) l
          (Finset.mem_Icc.mpr ⟨not_lt.mp hlK, (Finset.mem_Icc.mp hl).2⟩)
        simp only [hkK, ↓reduceIte, hlK]; linarith
  have hsum_le : |∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 n, w₁ k * w₂ l * a m n k l| ≤
      ε / 3 * (B₁ m * B₂ n) + C * B₁ K * B₂ n + C * B₁ m * B₂ K := by
    calc |∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 n, w₁ k * w₂ l * a m n k l|
        ≤ ∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 n, w₁ k * w₂ l * |a m n k l| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l hl ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (hw₁ k (Finset.mem_Icc.mp hk).1),
            abs_of_nonneg (hw₂ l (Finset.mem_Icc.mp hl).1)]
      _ ≤ ∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 n,
            (ε / 3 * (w₁ k * w₂ l) + C * ((if k < K then w₁ k else 0) * w₂ l) +
              C * (w₁ k * if l < K then w₂ l else 0)) := by
          refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ ?_
          have hw_nn := mul_nonneg (hw₁ k (Finset.mem_Icc.mp hk).1) (hw₂ l (Finset.mem_Icc.mp hl).1)
          have h1 := mul_le_mul_of_nonneg_left (hpt k hk l hl) hw_nn; split_ifs at h1 ⊢ <;> linarith
      _ = ε / 3 * (B₁ m * B₂ n) +
            C * (∑ k ∈ Finset.Icc 1 m, if k < K then w₁ k else 0) * B₂ n +
            C * B₁ m * (∑ l ∈ Finset.Icc 1 n, if l < K then w₂ l else 0) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; dsimp [B₁, B₂]
          ring
      _ ≤ ε / 3 * (B₁ m * B₂ n) + C * B₁ K * B₂ n + C * B₁ m * B₂ K := by
          have ht₁ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_Icc_ite_lt_le hw₁ K m) hC_pos.le) hBn_pos.le
          have ht₂ := mul_le_mul_of_nonneg_left (sum_Icc_ite_lt_le hw₂ K n)
            (mul_nonneg hC_pos.le hBm_pos.le)
          linarith
  have hBprod_pos : 0 < B₁ m * B₂ n := mul_pos hBm_pos hBn_pos
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hBprod_pos]
  calc |∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 n, w₁ k * w₂ l * a m n k l| / (B₁ m * B₂ n)
      ≤ (ε / 3 * (B₁ m * B₂ n) + C * B₁ K * B₂ n + C * B₁ m * B₂ K) / (B₁ m * B₂ n) :=
        div_le_div_of_nonneg_right hsum_le hBprod_pos.le
    _ = ε / 3 + C * B₁ K / B₁ m + C * B₂ K / B₂ n := by
        have h1 : B₁ m ≠ 0 := hBm_pos.ne'; have h2 : B₂ n ≠ 0 := hBn_pos.ne'; field_simp
    _ < ε := by linarith

/-- 2D product-weight Toeplitz weighted mean convergence to zero for a bounded two-parameter
array $a_{k,l} \to 0$. -/
theorem tendsto_weighted_doubleSum_div_zero {w₁ w₂ : ℕ → ℝ} {a : ℕ × ℕ → ℝ}
    (hw₁ : ∀ k ≥ 1, 0 ≤ w₁ k) (hw₂ : ∀ l ≥ 1, 0 ≤ w₂ l)
    (hB₁ : Tendsto (fun m ↦ ∑ k ∈ Finset.Icc 1 m, w₁ k) atTop atTop)
    (hB₂ : Tendsto (fun n ↦ ∑ l ∈ Finset.Icc 1 n, w₂ l) atTop atTop)
    (hbdd : ∃ C, ∀ k ≥ 1, ∀ l ≥ 1, |a (k, l)| ≤ C) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ ↦
      (∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2, w₁ k * w₂ l * a (k, l)) /
        ((∑ k ∈ Finset.Icc 1 p.1, w₁ k) * ∑ l ∈ Finset.Icc 1 p.2, w₂ l)) atTop (𝓝 0) := by
  refine tendsto_weighted_doubleSum_array_div_zero (a := fun _ _ k l ↦ a (k, l))
    hw₁ hw₂ hB₁ hB₂ ?_ ?_
  · obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, Eventually.of_forall fun _ k hk l hl ↦
      hC k (Finset.mem_Icc.mp hk).1 l (Finset.mem_Icc.mp hl).1⟩
  · intro ε hε
    obtain ⟨⟨K₁, K₂⟩, hK⟩ := eventually_atTop.mp (ha.eventually (Metric.ball_mem_nhds 0 hε))
    refine ⟨max K₁ K₂, Eventually.of_forall fun _ k hk l hl ↦ ?_⟩
    have hlt : |a (k, l)| < ε := by
      simpa [Real.dist_eq] using hK (k, l) ⟨(le_max_left K₁ K₂).trans (Finset.mem_Icc.mp hk).1,
        (le_max_right K₁ K₂).trans (Finset.mem_Icc.mp hl).1⟩
    exact hlt.le

/-- For $\alpha > 0$, the partial sums $\sum_{k=1}^n k^{\alpha - 1}$ diverge to $+\infty$ as
$n \to \infty$. -/
theorem tendsto_sum_Icc_rpow_sub_one_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (α - 1)) atTop atTop := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := exists_pos_sum_Icc_rpow_sub_one_bounds hα
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁)
  filter_upwards [Ici_mem_atTop 1] with n hn; exact (hb n hn).1


end Papers.arxiv_0904_0538
