module

public import Papers.arxiv_0904_0538.WeakLawTrunc

import Papers.arxiv_0904_0538.BoxMaximal

/-!
# Weak Law of Large Numbers for Two-Parameter Cesàro Means

Formalization of Section 3 ("Convergence in probability") of Allan Gut and Ulrich Stadtmüller,
*Cesàro summation for random fields* (`arXiv:0904.0538v1`), together with the corresponding
one-parameter Cesàro weak law:

- **Theorem 3.1 (`\label{thmprob}`, Eqs. (3.1)–(3.4), proof truncation in Eq. (3.5))**:
  `Papers.«arxiv-0904.0538».cesaroMean2D_sub_truncMean_tendsto_prob_zero` and
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_prob_zero_of_truncMean` for $0 < \alpha,
  \beta \le 1$ via `Papers.«arxiv-0904.0538».tendsto_prob_sum_sub_trunc_mean_zero` and the uniform
  Feller tail and truncated second-moment estimates.
- **Corollary 3.1 (`\label{mean}`)**:
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_prob_zero_of_integral_eq_zero` and
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_prob_of_integrable`.
- **Corollary 3.2 (`\label{symm}`)**:
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_prob_zero_of_symm`.
- **1D Weak Law analogues**:
  `Papers.«arxiv-0904.0538».cesaroMean1D_sub_truncMean_tendsto_prob_zero`,
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_prob_zero_of_truncMean`,
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_prob_zero_of_integral_eq_zero`,
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_prob_of_integrable`, and
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_prob_zero_of_symm`.

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroMean2D_sub_truncMean_tendsto_prob_zero`,
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_prob_zero_of_truncMean`,
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_prob_zero_of_integral_eq_zero`,
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_prob_of_integrable`,
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_prob_zero_of_symm`.
* `Papers.«arxiv-0904.0538».cesaroMean1D_sub_truncMean_tendsto_prob_zero`,
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_prob_zero_of_truncMean`,
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_prob_zero_of_integral_eq_zero`,
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_prob_of_integrable`,
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_prob_zero_of_symm`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 3):
* Theorem 3.1 (`\label{thmprob}`, Eqs. (3.1)–(3.4), proof truncation in Eq. (3.5)):
  `cesaroMean2D_sub_truncMean_tendsto_prob_zero`,
  `cesaroMean2D_tendsto_prob_zero_of_truncMean`.
* Corollary 3.1 (`\label{mean}`):
  `cesaroMean2D_tendsto_prob_zero_of_integral_eq_zero`, `cesaroMean2D_tendsto_prob_of_integrable`.
* Corollary 3.2 (`\label{symm}`):
  `cesaroMean2D_tendsto_prob_zero_of_symm`.

## Formalization notes

* **Statement discrepancy in Theorem 3.1 (`\label{thmprob}`, `arXiv:0904.0538v1`, Section 3)**:
  The statement of Theorem 3.1 defines the truncated summand $Y_{k,l}^{m,n}$ (before Eq. (3.1),
  line 437) using the unweighted indicator $I\{|X_{k,l}| \le A_m^\alpha A_n^\beta\}$, whereas the
  proof (Eq. (3.5), lines 481–483, and the variance estimate in Eq. (3.8)) uses the
  weight-adjusted indicator
  $I\{A_{m - k}^{\alpha - 1} A_{n - l}^{\beta - 1} |X_{k,l}| \le A_m^\alpha A_n^\beta\}$.
  When $\alpha < 1$, the unweighted truncation threshold can diverge from the weighted mean even
  under $n P(|X| > n) \to 0$ (see `ErrataCounterexamples.lean` and `README.md`). Accordingly,
  `cesaroTruncMean2D` uses the weight-adjusted indicator from Eq. (3.5). In addition, Theorem 3.1
  is stated for $0 < \alpha \le \beta \le 1$, whereas the proof applies symmetrically for all
  $0 < \alpha \le 1$ and $0 < \beta \le 1$.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 4. General Weighted Triangular-Array Weak Law Reduction -/

private lemma tendsto_prob_weighted_array_sub_truncMean_zero
    {ι κ Ω : Type*} {N : ι → ℕ} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω}
    {X : κ → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0))
    (idx : ∀ i, Fin (N i) → κ) (hidx : ∀ i, Function.Injective (idx i))
    (w : ∀ i, Fin (N i) → ℝ) (M : ι → ℝ)
    (hM_pos : ∀ i, 0 < M i)
    (hw_pos : ∀ i j, 0 < w i j)
    (hw_le : ∀ i j, w i j ≤ 1)
    (hw_sum : ∀ i, ∑ j : Fin (N i), w i j = M i)
    (hM_lim : Tendsto M l atTop) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P.real {ω | ε <
        |((∑ j : Fin (N i), w i j * X (idx i j) ω) / M i) -
          ((∑ j : Fin (N i), w i j *
            ∫ ω', (if w i j * |X₀ ω'| ≤ M i then X₀ ω' else 0) ∂P) / M i)|})
        l (𝓝 0) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hreal_tail : Tendsto (fun t : ℝ ↦ t * P.real {ω | t < |X₀ ω|}) atTop (𝓝 0) :=
    tendsto_real_mul_tail_zero_of_nat htail
  have hvar_lim : Tendsto (fun T : ℝ ↦ (1 / T) * ∫ ω, (if |X₀ ω| ≤ T then (X₀ ω) ^ 2 else 0) ∂P)
      atTop (𝓝 0) :=
    tendsto_feller_trunc_second_moment hX₀ hreal_tail
  let Z : ∀ i, Fin (N i) → Ω → ℝ := fun i j ω ↦ w i j * X (idx i j) ω / M i
  have hZ_meas : ∀ i j, AEMeasurable (Z i j) P := fun i j ↦
    (((hident (idx i j)).aemeasurable_fst).const_mul (w i j)).div_const (M i)
  have hZ_indep : ∀ i, iIndepFun (Z i) P := fun i ↦
    (hind.precomp (hidx i)).comp (fun j x ↦ w i j * x / M i)
      fun j ↦ (measurable_const.mul measurable_id).div_const _
  have hZ_trunc_eq : ∀ i j ω,
      truncZ Z i j ω =
        (w i j / M i) * (if |X (idx i j) ω| ≤ M i / w i j then X (idx i j) ω else 0) := by
    intro i j ω
    rw [truncZ_apply]
    dsimp [Z]
    have hwij : 0 < w i j := hw_pos i j
    have hMi : 0 < M i := hM_pos i
    have hcond : (|w i j * X (idx i j) ω / M i| ≤ 1) ↔
        (|X (idx i j) ω| ≤ M i / w i j) := by
      rw [abs_div, abs_mul, abs_of_pos hwij, abs_of_pos hMi, div_le_one hMi,
        le_div_iff₀ hwij, mul_comm]
    by_cases h : |X (idx i j) ω| ≤ M i / w i j
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hcond.mpr h)).elim), ite_eq_left_iff.mpr
        (fun hn ↦ (hn h).elim)]
      ring
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hcond.mp hp)).elim), ite_eq_right_iff.mpr
        (fun hp ↦ (h hp).elim), mul_zero]
  have hZ_sum : ∀ i ω, (∑ j : Fin (N i), Z i j ω) =
      (∑ j : Fin (N i), w i j * X (idx i j) ω) / M i := fun i ω ↦ by
    rw [Finset.sum_div]
  have hZ_trunc_mean : ∀ i, (∑ j : Fin (N i), ∫ ω', truncZ Z i j ω' ∂P) =
      (∑ j : Fin (N i), w i j *
        ∫ ω', (if w i j * |X₀ ω'| ≤ M i then X₀ ω' else 0) ∂P) / M i := by
    intro i
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwij : 0 < w i j := hw_pos i j
    have heq_if : (fun ω' ↦ if |X (idx i j) ω'| ≤ M i / w i j then X (idx i j) ω' else 0) =
        fun ω' ↦ if w i j * |X (idx i j) ω'| ≤ M i then X (idx i j) ω' else 0 := by
      ext ω'; simp only [le_div_iff₀ hwij, mul_comm]
    simp_rw [hZ_trunc_eq, integral_const_mul, heq_if]
    rw [integral_trunc_ite_congr_identDistrib (hident (idx i j)) (w i j) (M i)]
    ring
  have htail_Z : Tendsto (fun i ↦ ∑ j : Fin (N i), P.real {ω | 1 < |Z i j ω|}) l (𝓝 0) := by
    let g_tail : ℝ → ℝ := fun t ↦ t * P.real {ω | t < |X₀ ω|}
    have hg_unif := weighted_uniform_tendsto_zero (s := fun i ↦ (Finset.univ : Finset (Fin (N i))))
      (w := fun i j ↦ w i j) hM_pos (fun i j _ ↦ hw_pos i j) (fun i j _ ↦ hw_le i j) hw_sum
      (fun t ht ↦ mul_nonneg ht.le measureReal_nonneg) hreal_tail hM_lim
    refine hg_unif.congr fun i ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hwij : 0 < w i j := hw_pos i j
    have hMi : 0 < M i := hM_pos i
    have hset : {ω | 1 < |Z i j ω|} = {ω | M i / w i j < |X (idx i j) ω|} := by
      ext ω
      dsimp [Z]
      simp only [abs_div, abs_mul, abs_of_pos hwij, abs_of_pos hMi,
        one_lt_div hMi, div_lt_iff₀ hwij, mul_comm]
    have hid_meas : P.real {ω | M i / w i j < |X (idx i j) ω|} =
        P.real {ω | M i / w i j < |X₀ ω|} := by
      simpa [measureReal_def] using congrArg ENNReal.toReal <| (hident (idx i j)).measure_mem_eq
        (measurableSet_lt measurable_const continuous_abs.measurable)
    rw [hset, hid_meas]
    change w i j / M i * (M i / w i j * P.real {ω | M i / w i j < |X₀ ω|}) = _
    field_simp [hwij.ne', hMi.ne']
  have hvar_Z : Tendsto (fun i ↦ ∑ j : Fin (N i),
      ∫ ω, (truncZ Z i j ω - ∫ ω', truncZ Z i j ω' ∂P) ^ 2 ∂P) l (𝓝 0) := by
    let g_var : ℝ → ℝ := fun T ↦ (1 / T) * ∫ ω, (if |X₀ ω| ≤ T then (X₀ ω) ^ 2 else 0) ∂P
    have hg_unif := weighted_uniform_tendsto_zero (s := fun i ↦ (Finset.univ : Finset (Fin (N i))))
      (w := fun i j ↦ w i j) hM_pos (fun i j _ ↦ hw_pos i j) (fun i j _ ↦ hw_le i j) hw_sum
      (fun T _ ↦ mul_nonneg (by positivity) (integral_nonneg fun ω ↦ by split_ifs <;> positivity))
      hvar_lim hM_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0 : ℝ))) hg_unif
      (fun i ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun i ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    have hwij : 0 < w i j := hw_pos i j
    have hMi : 0 < M i := hM_pos i
    have htrunc_aem : AEMeasurable (truncZ Z i j) P := by
      let g : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then x else 0
      have hg : Measurable g :=
        Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
          measurable_id measurable_const
      have heq : truncZ Z i j = g ∘ Z i j := by
        ext ω; simp [truncZ_apply, g]
      rw [heq]
      exact hg.comp_aemeasurable (hZ_meas i j)
    have hvar_le : ∫ ω, (truncZ Z i j ω - ∫ ω', truncZ Z i j ω' ∂P) ^ 2 ∂P ≤
        ∫ ω, (truncZ Z i j ω) ^ 2 ∂P := by
      rw [← variance_eq_integral htrunc_aem]
      exact variance_le_expectation_sq htrunc_aem.aestronglyMeasurable
    have hsq_eq : (fun ω ↦ (truncZ Z i j ω) ^ 2) =
        fun ω ↦ (w i j / M i) ^ 2 * (if |X (idx i j) ω| ≤ M i / w i j
          then (X (idx i j) ω) ^ 2 else 0) := by
      ext ω
      rw [hZ_trunc_eq]
      split_ifs <;> ring
    have hid_sq : ∫ ω, (if |X (idx i j) ω| ≤ M i / w i j then (X (idx i j) ω) ^ 2 else 0) ∂P =
        ∫ ω, (if |X₀ ω| ≤ M i / w i j then (X₀ ω) ^ 2 else 0) ∂P := by
      let g : ℝ → ℝ := fun x ↦ if |x| ≤ M i / w i j then x ^ 2 else 0
      have hg : Measurable g :=
        Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
          (continuous_pow 2).measurable measurable_const
      exact ((hident (idx i j)).comp hg).integral_eq
    refine hvar_le.trans_eq ?_
    rw [hsq_eq, integral_const_mul, hid_sq]
    change (w i j / M i) ^ 2 * ∫ ω, (if |X₀ ω| ≤ M i / w i j then X₀ ω ^ 2 else 0) ∂P =
      w i j / M i * (1 / (M i / w i j) * ∫ ω, (if |X₀ ω| ≤ M i / w i j then X₀ ω ^ 2 else 0) ∂P)
    field_simp [hwij.ne', hMi.ne']
  intro ε hε
  simpa only [hZ_sum, hZ_trunc_mean] using
    tendsto_prob_sum_sub_trunc_mean_zero hZ_meas hZ_indep htail_Z hvar_Z ε hε

private lemma tendsto_prob_zero_of_sub_tendsto_prob_zero
    {ι Ω : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : ι → Ω → ℝ} {B : ι → ℝ}
    (hsub : ∀ ε > 0, Tendsto (fun i ↦ P.real {ω | ε < |A i ω - B i|}) l (𝓝 0))
    (hB : Tendsto B l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun i ↦ P.real {ω | ε < |A i ω|}) l (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsub (ε / 2) (half_pos hε))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hB.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with i hi
  have hBi : |B i| < ε / 2 := by simpa [Real.dist_eq] using hi
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htri : |A i ω| ≤ |A i ω - B i| + |B i| := by
    simpa [sub_add_cancel] using abs_add_le (A i ω - B i) (B i)
  linarith

/-! ### 5. Two-Dimensional Cesàro Weak Law of Large Numbers -/

/-- For $0 < \alpha, \beta \le 1$ and an i.i.d. random field $\{X_{k,l},\, k, l \ge 0\}$
distributed as $X_0$, if $n \, P(|X_0| > n) \to 0$ as $n \to \infty$, then the $(C, \alpha, \beta)$
Cesàro means centered at the weighted truncated means `cesaroTruncMean2D` converge to $0$ in
probability as $m, n \to \infty$. -/
theorem cesaroMean2D_sub_truncMean_tendsto_prob_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ p, IdentDistrib (X p) X₀ P P) (hind : iIndepFun X P)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P.real {ω | ε <
        |cesaroMean2D α β (fun q ↦ X q ω) p.1 p.2 - cesaroTruncMean2D α β P X₀ p.1 p.2|})
        atTop (𝓝 0) := by
  have hX₀ : AEMeasurable X₀ P := (hident (0, 0)).aemeasurable_snd
  let N : ℕ × ℕ → ℕ := fun p ↦ (p.1 + 1) * (p.2 + 1)
  let idx : ∀ p : ℕ × ℕ, Fin (N p) → ℕ × ℕ := fun p j ↦
    let kl := finProdFinEquiv.symm j
    (kl.1.1, kl.2.1)
  have hidx : ∀ p, Function.Injective (idx p) := fun p j₁ j₂ h ↦ by
    dsimp [idx] at h
    exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h)))
  let w : ∀ p : ℕ × ℕ, Fin (N p) → ℝ := fun p j ↦
    cesaroCoeff (α - 1) (p.1 - (idx p j).1) * cesaroCoeff (β - 1) (p.2 - (idx p j).2)
  let M : ℕ × ℕ → ℝ := fun p ↦ cesaroCoeff α p.1 * cesaroCoeff β p.2
  have hw_sum : ∀ p, ∑ j : Fin (N p), w p j = M p := fun p ↦ by
    dsimp only [N]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := p.1 + 1) (n := p.2 + 1)), Fintype.sum_prod_type]
    have hinner : ∀ k : Fin (p.1 + 1),
        (∑ l : Fin (p.2 + 1), w p (finProdFinEquiv (k, l))) =
          ∑ l ∈ Finset.range (p.2 + 1),
            cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l) := fun k ↦ by
      have hterm : ∀ l : Fin (p.2 + 1), w p (finProdFinEquiv (k, l)) =
          cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l.1) := fun l ↦ by
        dsimp [w, idx]; simp
      simp_rw [hterm]
      exact (Finset.sum_range fun l ↦
        cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l)).symm
    simp_rw [hinner]
    rw [← Finset.sum_range (fun k ↦ ∑ l ∈ Finset.range (p.2 + 1),
      cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l))]
    have hfac : ∀ k ∈ Finset.range (p.1 + 1),
        (∑ l ∈ Finset.range (p.2 + 1),
          cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l)) =
        cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff β p.2 := fun k _ ↦ by
      rw [← Finset.mul_sum, sum_range_add_one_cesaroCoeff_sub_one β p.2]
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, sum_range_add_one_cesaroCoeff_sub_one α p.1]
  have hgen := tendsto_prob_weighted_array_sub_truncMean_zero hX₀ hident hind htail idx hidx w M
    (fun p ↦ mul_pos (cesaroCoeff_pos (by linarith) p.1) (cesaroCoeff_pos (by linarith) p.2))
    (fun p j ↦ mul_pos (cesaroCoeff_pos (by linarith) (p.1 - (idx p j).1))
      (cesaroCoeff_pos (by linarith) (p.2 - (idx p j).2)))
    (fun p j ↦ (mul_le_mul_of_nonneg_right (cesaroCoeff_sub_one_le_one hα0.le hα1 _)
      (cesaroCoeff_pos (by linarith) _).le).trans
      (by simpa using cesaroCoeff_sub_one_le_one hβ0.le hβ1 _))
    hw_sum (cesaroCoeff_prod_tendsto_atTop hα0 hβ0)
  intro ε hε
  refine (hgen ε hε).congr fun p ↦ ?_
  have h1 : ∀ ω, ((∑ j : Fin (N p), w p j * X (idx p j) ω) / M p) =
      cesaroMean2D α β (fun q ↦ X q ω) p.1 p.2 := fun ω ↦ by
    dsimp only [N]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := p.1 + 1) (n := p.2 + 1)), Fintype.sum_prod_type]
    have hinner : ∀ k : Fin (p.1 + 1),
        (∑ l : Fin (p.2 + 1), w p (finProdFinEquiv (k, l)) * X (idx p (finProdFinEquiv (k, l))) ω) =
          ∑ l ∈ Finset.range (p.2 + 1),
            cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l) * X (k.1, l) ω :=
      fun k ↦ by
        have hterm : ∀ l : Fin (p.2 + 1),
            w p (finProdFinEquiv (k, l)) * X (idx p (finProdFinEquiv (k, l))) ω =
              cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l.1) *
                X (k.1, l.1) ω := fun l ↦ by dsimp [w, idx]; simp
        simp_rw [hterm]
        exact (Finset.sum_range fun l ↦
          cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l) * X (k.1, l) ω).symm
    simp_rw [hinner]
    rw [← Finset.sum_range (fun k ↦ ∑ l ∈ Finset.range (p.2 + 1),
      cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * X (k, l) ω),
      cesaroMean2D_def]
  have h2 : ((∑ j : Fin (N p), w p j *
      ∫ ω', (if w p j * |X₀ ω'| ≤ M p then X₀ ω' else 0) ∂P) / M p) =
      cesaroTruncMean2D α β P X₀ p.1 p.2 := by
    dsimp only [N]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := p.1 + 1) (n := p.2 + 1)), Fintype.sum_prod_type]
    have hinner : ∀ k : Fin (p.1 + 1),
        (∑ l : Fin (p.2 + 1), w p (finProdFinEquiv (k, l)) *
          ∫ ω', (if w p (finProdFinEquiv (k, l)) * |X₀ ω'| ≤ M p then X₀ ω' else 0) ∂P) =
          ∑ l ∈ Finset.range (p.2 + 1),
            cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l) *
              ∫ ω', (if cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l) *
                  |X₀ ω'| ≤ M p then X₀ ω' else 0) ∂P :=
      fun k ↦ by
        have hterm : ∀ l : Fin (p.2 + 1),
            w p (finProdFinEquiv (k, l)) *
              ∫ ω', (if w p (finProdFinEquiv (k, l)) * |X₀ ω'| ≤ M p then X₀ ω' else 0) ∂P =
              cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l.1) *
                ∫ ω', (if cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l.1) *
                    |X₀ ω'| ≤ M p then X₀ ω' else 0) ∂P := fun l ↦ by
          dsimp [w, idx]; simp
        simp_rw [hterm]
        exact (Finset.sum_range fun l ↦
          cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l) *
            ∫ ω', (if cesaroCoeff (α - 1) (p.1 - k.1) * cesaroCoeff (β - 1) (p.2 - l) *
                |X₀ ω'| ≤ M p then X₀ ω' else 0) ∂P).symm
    simp_rw [hinner]
    rw [← Finset.sum_range (fun k ↦ ∑ l ∈ Finset.range (p.2 + 1),
      cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) *
        ∫ ω', (if cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * |X₀ ω'| ≤
            M p then X₀ ω' else 0) ∂P), cesaroTruncMean2D_apply]
  simp_rw [h1, h2]

/-- For $0 < \alpha, \beta \le 1$ and an i.i.d. random field $\{X_{k,l},\, k, l \ge 0\}$
distributed as $X_0$, if $n \, P(|X_0| > n) \to 0$ as $n \to \infty$ and the weighted truncated
means `cesaroTruncMean2D α β P X₀ m n` converge to $0$ as $m, n \to \infty$, then the
$(C, \alpha, \beta)$ Cesàro means converge to $0$ in probability. -/
theorem cesaroMean2D_tendsto_prob_zero_of_truncMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ p, IdentDistrib (X p) X₀ P P) (hind : iIndepFun X P)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0))
    (htrunc : Tendsto (fun p : ℕ × ℕ ↦ cesaroTruncMean2D α β P X₀ p.1 p.2) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P.real {ω | ε < |cesaroMean2D α β (fun q ↦ X q ω) p.1 p.2|})
        atTop (𝓝 0) :=
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  tendsto_prob_zero_of_sub_tendsto_prob_zero
    (cesaroMean2D_sub_truncMean_tendsto_prob_zero hα0 hα1 hβ0 hβ1 hident hind htail) htrunc

/-- For $0 < \alpha, \beta \le 1$ and an i.i.d. integrable random field $\{X_{k,l},\, k, l \ge 0\}$
distributed as $X_0$ with $\mathbb{E}[X_0] = 0$, the $(C, \alpha, \beta)$ Cesàro means converge to
$0$ in probability as $m, n \to \infty$. -/
theorem cesaroMean2D_tendsto_prob_zero_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    (hmean : ∫ ω, X₀ ω ∂P = 0)
    (hident : ∀ p, IdentDistrib (X p) X₀ P P) (hind : iIndepFun X P) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P.real {ω | ε < |cesaroMean2D α β (fun q ↦ X q ω) p.1 p.2|})
        atTop (𝓝 0) :=
  cesaroMean2D_tendsto_prob_zero_of_truncMean hα0 hα1 hβ0 hβ1 hident hind
    (tendsto_nat_mul_tail_zero_of_integrable hX₀)
    (cesaroTruncMean2D_tendsto_zero_of_integrable hα0 hα1 hβ0 hβ1 hX₀ hmean)

/-- For $0 < \alpha, \beta \le 1$ and an i.i.d. integrable random field $\{X_{k,l},\, k, l \ge 0\}$
distributed as $X_0$, the $(C, \alpha, \beta)$ Cesàro means converge in probability to
$\mathbb{E}[X_0]$ as $m, n \to \infty$. -/
theorem cesaroMean2D_tendsto_prob_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    (hident : ∀ p, IdentDistrib (X p) X₀ P P) (hind : iIndepFun X P) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P.real {ω | ε <
        |cesaroMean2D α β (fun q ↦ X q ω) p.1 p.2 - ∫ ω', X₀ ω' ∂P|})
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let μ : ℝ := ∫ ω', X₀ ω' ∂P
  let Y : ℕ × ℕ → Ω → ℝ := fun p ω ↦ X p ω - μ
  let Y₀ : Ω → ℝ := fun ω ↦ X₀ ω - μ
  have hY₀_int : Integrable Y₀ P := hX₀.sub (integrable_const μ)
  have hY₀_mean : ∫ ω, Y₀ ω ∂P = 0 := by
    rw [integral_sub hX₀ (integrable_const μ), integral_const, smul_eq_mul, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hY_ident : ∀ p, IdentDistrib (Y p) Y₀ P P := fun p ↦
    (hident p).comp (measurable_id.sub measurable_const)
  have hY_indep : iIndepFun Y P :=
    hind.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub measurable_const
  have hres := cesaroMean2D_tendsto_prob_zero_of_integral_eq_zero hα0 hα1 hβ0 hβ1 hY₀_int
    hY₀_mean hY_ident hY_indep
  intro ε hε
  refine (hres ε hε).congr fun p ↦ ?_
  have hsub : ∀ ω, cesaroMean2D α β (fun q ↦ Y q ω) p.1 p.2 =
      cesaroMean2D α β (fun q ↦ X q ω) p.1 p.2 - μ :=
    fun ω ↦ cesaroMean2D_sub_const (by linarith) (by linarith) (fun q ↦ X q ω) μ p.1 p.2
  simp_rw [hsub]
  rfl

/-- For $0 < \alpha, \beta \le 1$ and an i.i.d. symmetric random field $\{X_{k,l},\, k, l \ge 0\}$
distributed as $X_0$ and satisfying $n \, P(|X_0| > n) \to 0$ as $n \to \infty$, the
$(C, \alpha, \beta)$ Cesàro means converge to $0$ in probability as $m, n \to \infty$. -/
theorem cesaroMean2D_tendsto_prob_zero_of_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ p, IdentDistrib (X p) X₀ P P) (hind : iIndepFun X P)
    (hsymm : P.map X₀ = P.map (-X₀))
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P.real {ω | ε < |cesaroMean2D α β (fun q ↦ X q ω) p.1 p.2|})
        atTop (𝓝 0) := by
  have hX₀ : AEMeasurable X₀ P := (hident (0, 0)).aemeasurable_snd
  have htrunc : Tendsto (fun p : ℕ × ℕ ↦ cesaroTruncMean2D α β P X₀ p.1 p.2) atTop (𝓝 0) := by
    simp_rw [cesaroTruncMean2D_eq_zero_of_symm hX₀ hsymm]
    exact tendsto_const_nhds
  exact cesaroMean2D_tendsto_prob_zero_of_truncMean hα0 hα1 hβ0 hβ1 hident hind htail htrunc

/-! ### 6. One-Dimensional Cesàro Weak Law Analogues -/

/-- For $0 < \alpha \le 1$ and an i.i.d. sequence $\{X_k,\, k \ge 0\}$ distributed as $X_0$ with
$n \, P(|X_0| > n) \to 0$ as $n \to \infty$, the $(C, \alpha)$ Cesàro means centered at
`cesaroTruncMean1D` converge to $0$ in probability as $n \to \infty$. -/
theorem cesaroMean1D_sub_truncMean_tendsto_prob_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε <
        |cesaroMean1D α (fun k ↦ X k ω) n - cesaroTruncMean1D α P X₀ n|})
        atTop (𝓝 0) := by
  have hX₀ : AEMeasurable X₀ P := (hident 0).aemeasurable_snd
  let N : ℕ → ℕ := fun n ↦ n + 1
  let idx : ∀ n : ℕ, Fin (N n) → ℕ := fun _ j ↦ j.1
  let w : ∀ n : ℕ, Fin (N n) → ℝ := fun n j ↦ cesaroCoeff (α - 1) (n - j.1)
  have hw_sum : ∀ n, ∑ j : Fin (N n), w n j = cesaroCoeff α n := fun n ↦ by
    rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ cesaroCoeff (α - 1) (n - k))]
    exact sum_range_add_one_cesaroCoeff_sub_one α n
  have hgen := tendsto_prob_weighted_array_sub_truncMean_zero hX₀ hident hind htail idx
    (fun _ _ _ h ↦ Fin.ext h) w (cesaroCoeff α)
    (fun n ↦ cesaroCoeff_pos (by linarith) n)
    (fun n j ↦ cesaroCoeff_pos (by linarith) (n - j.1))
    (fun n j ↦ cesaroCoeff_sub_one_le_one hα0.le hα1 (n - j.1))
    hw_sum (cesaroCoeff_tendsto_atTop hα0)
  intro ε hε
  refine (hgen ε hε).congr fun n ↦ ?_
  have h1 : ∀ ω, ((∑ j : Fin (N n), w n j * X (idx n j) ω) / cesaroCoeff α n) =
      cesaroMean1D α (fun k ↦ X k ω) n := fun ω ↦ by
    rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ cesaroCoeff (α - 1) (n - k) * X k ω),
      cesaroMean1D_def]
  have h2 : ((∑ j : Fin (N n), w n j *
      ∫ ω', (if w n j * |X₀ ω'| ≤ cesaroCoeff α n then X₀ ω' else 0) ∂P) /
      cesaroCoeff α n) = cesaroTruncMean1D α P X₀ n := by
    rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ cesaroCoeff (α - 1) (n - k) *
      ∫ ω', (if cesaroCoeff (α - 1) (n - k) * |X₀ ω'| ≤ cesaroCoeff α n then X₀ ω' else 0) ∂P),
      cesaroTruncMean1D_apply]
  simp_rw [h1, h2]

/-- For $0 < \alpha \le 1$ and an i.i.d. sequence $\{X_k,\, k \ge 0\}$ distributed as $X_0$, if
$n \, P(|X_0| > n) \to 0$ and `cesaroTruncMean1D α P X₀ n` converges to $0$ as $n \to \infty$, then
the $(C, \alpha)$ Cesàro means converge to $0$ in probability. -/
theorem cesaroMean1D_tendsto_prob_zero_of_truncMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0))
    (htrunc : Tendsto (cesaroTruncMean1D α P X₀) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n|})
        atTop (𝓝 0) :=
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  tendsto_prob_zero_of_sub_tendsto_prob_zero
    (cesaroMean1D_sub_truncMean_tendsto_prob_zero hα0 hα1 hident hind htail) htrunc

/-- For $0 < \alpha \le 1$ and an i.i.d. integrable sequence $\{X_k,\, k \ge 0\}$ distributed as
$X_0$ with $\mathbb{E}[X_0] = 0$, the $(C, \alpha)$ Cesàro means converge to $0$ in probability as
$n \to \infty$. -/
theorem cesaroMean1D_tendsto_prob_zero_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    (hmean : ∫ ω, X₀ ω ∂P = 0)
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n|})
        atTop (𝓝 0) :=
  cesaroMean1D_tendsto_prob_zero_of_truncMean hα0 hα1 hident hind
    (tendsto_nat_mul_tail_zero_of_integrable hX₀)
    (cesaroTruncMean1D_tendsto_zero_of_integrable hα0 hα1 hX₀ hmean)

/-- For $0 < \alpha \le 1$ and an i.i.d. integrable sequence $\{X_k,\, k \ge 0\}$ distributed as
$X_0$, the $(C, \alpha)$ Cesàro means converge in probability to $\mathbb{E}[X_0]$ as
$n \to \infty$. -/
theorem cesaroMean1D_tendsto_prob_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε <
        |cesaroMean1D α (fun k ↦ X k ω) n - ∫ ω', X₀ ω' ∂P|})
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let μ : ℝ := ∫ ω', X₀ ω' ∂P
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - μ
  let Y₀ : Ω → ℝ := fun ω ↦ X₀ ω - μ
  have hY₀_int : Integrable Y₀ P := hX₀.sub (integrable_const μ)
  have hY₀_mean : ∫ ω, Y₀ ω ∂P = 0 := by
    rw [integral_sub hX₀ (integrable_const μ), integral_const, smul_eq_mul, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hY_ident : ∀ k, IdentDistrib (Y k) Y₀ P P := fun k ↦
    (hident k).comp (measurable_id.sub measurable_const)
  have hY_indep : iIndepFun Y P :=
    hind.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub measurable_const
  have hres := cesaroMean1D_tendsto_prob_zero_of_integral_eq_zero hα0 hα1 hY₀_int hY₀_mean
    hY_ident hY_indep
  intro ε hε
  refine (hres ε hε).congr fun n ↦ ?_
  have hsub : ∀ ω, cesaroMean1D α (fun k ↦ Y k ω) n = cesaroMean1D α (fun k ↦ X k ω) n - μ :=
    fun ω ↦ by
      dsimp [Y]
      rw [cesaroMean1D_sub, cesaroMean1D_const (by linarith)]
  simp_rw [hsub]
  rfl

/-- For $0 < \alpha \le 1$ and an i.i.d. symmetric sequence $\{X_k,\, k \ge 0\}$ distributed as
$X_0$ and satisfying $n \, P(|X_0| > n) \to 0$ as $n \to \infty$, the $(C, \alpha)$ Cesàro means
converge to $0$ in probability as $n \to \infty$. -/
theorem cesaroMean1D_tendsto_prob_zero_of_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P)
    (hsymm : P.map X₀ = P.map (-X₀))
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X₀ ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n|})
        atTop (𝓝 0) := by
  have hX₀ : AEMeasurable X₀ P := (hident 0).aemeasurable_snd
  have htrunc : Tendsto (cesaroTruncMean1D α P X₀) atTop (𝓝 0) := by
    have hfun : cesaroTruncMean1D α P X₀ = fun _ ↦ 0 :=
      funext fun n ↦ cesaroTruncMean1D_eq_zero_of_symm hX₀ hsymm α n
    rw [hfun]
    exact tendsto_const_nhds
  exact cesaroMean1D_tendsto_prob_zero_of_truncMean hα0 hα1 hident hind htail htrunc

end Papers.arxiv_0904_0538
