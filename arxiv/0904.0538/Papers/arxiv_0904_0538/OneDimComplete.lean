module

public import Papers.arxiv_0904_0538.OneDimMoments
public import Papers.arxiv_0904_0538.Symmetrization

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.HoffmannJorgensen
import PaperLib.Probability.Moments.Rosenthal
import Papers.arxiv_0904_0538.WeakLaw

/-!
# One-Dimensional Cesàro Complete Convergence

Complete convergence of one-parameter $(C, \alpha)$ Cesàro means ($0 < \alpha \le 1$) for i.i.d.
real random variables (Theorem 1.2, citing Gut 1993 Theorem 2.1, `main.tex` lines 313–324) from
Allan Gut and Ulrich Stadtmüller, *Cesàro summation for random fields* (`arXiv:0904.0538v1`,
Section 1), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroMean1D_complete_convergence_of_moment`: sufficiency of
  `HasCompleteMoment1D α P X₀` and `∫ ω, X₀ ω ∂P = μ` for complete convergence of
  `cesaroMean1D α (fun k ↦ X k ω)` to `μ`.
* `Papers.«arxiv-0904.0538».hasCompleteMoment1D_and_integral_of_cesaroMean1D_complete_convergence`:
  necessity of `HasCompleteMoment1D α P X₀` and `∫ ω, X₀ ω ∂P = μ` via product-space
  symmetrization, Lévy's maximal inequality, Hoffmann–Jørgensen reverse tail bounds, and the
  one-dimensional Cesàro weak law.
* `Papers.«arxiv-0904.0538».cesaroMean1D_complete_convergence_iff`: complete convergence
  equivalence for $0 < \alpha \le 1$.
* `Papers.«arxiv-0904.0538».ae_isCesaroSummable1D_of_complete_convergence`: Borel–Cantelli
  upgrade from complete convergence to almost-sure $(C, \alpha)$-summability.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 1):
* Theorem 1.2 (Gut 1993 Theorem 2.1, lines 313–324):
  `cesaroMean1D_complete_convergence_of_moment`,
  `hasCompleteMoment1D_and_integral_of_cesaroMean1D_complete_convergence`,
  `cesaroMean1D_complete_convergence_iff`, `ae_isCesaroSummable1D_of_complete_convergence`.

## Formalization notes

* **Missing normalization factor on $\mu$ in Theorem 1.2 (`main.tex` line 316,
  `arXiv:0904.0538v1`)**: Line 316 writes
  $P(|\sum_{k=0}^n A_{n-k}^{\alpha-1} X_k - \mu| > A_n^\alpha \varepsilon)$, omitting $A_n^\alpha$
  multiplying $\mu$; the normalized Cesàro deviation $|cesaroMean1D\,\alpha\,X\,n - \mu| >
  \varepsilon$ is formalized here (see `Papers/arxiv-0904.0538/README.md`).
* **Index origin in Theorem 1.2 (`main.tex` lines 288, 314, 316)**: The prose writes
  $\{X_k,\, k \ge 1\}$ while the sums start at $k = 0$; `X` is indexed by `ℕ` starting at `0`.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Centered $L^q$ Norm and Symmetrized Copy Helpers -/

/-- Product-space symmetrization `symmDiff X i` of an family identically distributed with `X₀`
is identically distributed with `fun p ↦ X₀ p.1 - X₀ p.2` on `(Ω × Ω, P.prod P)`. -/
lemma identDistrib_symmDiff_copy {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hident : ∀ i, IdentDistrib (X i) X₀ P P) (i : ι) :
    IdentDistrib (symmDiff X i) (fun p : Ω × Ω ↦ X₀ p.1 - X₀ p.2) (P.prod P) (P.prod P) := by
  let Z : Option ι → Ω → ℝ := fun o ↦ Option.casesOn o X₀ X
  have h1 : symmDiff Z (some i) = symmDiff X i := funext fun _ ↦ by simp [Z]
  have h2 : symmDiff Z none = fun p : Ω × Ω ↦ X₀ p.1 - X₀ p.2 := funext fun _ ↦ by simp [Z]
  rw [← h1, ← h2]
  exact identDistrib_symmDiff (P := P) (X := Z) (i₀ := none)
    (fun o ↦ Option.casesOn o (IdentDistrib.refl hX₀) hident) (some i)

private lemma eLpNorm_centered_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ≥0∞} (hq1 : 1 ≤ q) {f : Ω → ℝ} (hf : MemLp f q P) :
    eLpNorm (fun ω ↦ f ω - ∫ ω', f ω' ∂P) q P ≤ 2 * eLpNorm f q P := by
  let μ := ∫ ω', f ω' ∂P
  have hconst : eLpNorm (fun _ : Ω ↦ μ) q P ≤ eLpNorm f q P := by
    rw [eLpNorm_const μ (zero_lt_one.trans_le hq1).ne' (NeZero.ne P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |∫ ω', f ω' ∂P|
        ≤ ENNReal.ofReal (∫ ω', |f ω'| ∂P) := ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
      _ = ∫⁻ ω', ‖f ω'‖ₑ ∂P := by
          rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable hq1).abs
            (.of_forall fun _ ↦ abs_nonneg _)]
          exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal_abs _).symm
      _ = eLpNorm f 1 P := (eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable).symm
      _ ≤ eLpNorm f q P := eLpNorm_le_eLpNorm_of_exponent_le hq1
  exact (eLpNorm_sub_le hq1).trans ((add_le_add_right hconst _).trans_eq (two_mul _).symm)

/-! ### 2. Sufficiency of Moment Conditions for Complete Convergence -/

private lemma cesaroMean1D_complete_convergence_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) (hmom : HasCompleteMoment1D α P X₀)
    (hmean : ∫ ω, X₀ ω ∂P = 0) :
    ∀ ε : ℝ, 0 < ε →
      Summable (fun n : ℕ ↦ P.real {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n|}) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident 0).aemeasurable_snd
  have hX₀_int : Integrable X₀ P := integrable_of_hasCompleteMoment1D hα0 hX₀_aem hmom
  have hX₀_sq : Integrable (fun ω ↦ |X₀ ω| ^ 2) P :=
    integrable_sq_of_hasCompleteMoment1D hα0 hX₀_aem hmom
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hc⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < α)
  obtain ⟨a₁, a₂, ha₁, ha₁₂, ha⟩ := exists_pos_cesaroCoeff_sub_one_bounds hα0
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
  have ha₂_pos : 0 < a₂ := ha₁.trans_le ha₁₂
  let d₁ : ℝ := c₁ / a₂
  let d₂ : ℝ := c₂ / a₁
  have hd₁ : 0 < d₁ := div_pos hc₁ ha₂_pos
  have hd₂ : 0 < d₂ := div_pos hc₂_pos ha₁
  let p : ℝ := max (1 / α) 2 + 1
  have hp2 : 2 ≤ p := by dsimp [p]; linarith [le_max_right (1 / α) 2]
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  let w : ℕ → ℕ → ℝ := fun n k ↦ cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n
  have hw_pos : ∀ n k, 0 < w n k := fun n k ↦
    div_pos (cesaroCoeff_pos (by linarith) (n - k)) (cesaroCoeff_pos (by linarith) n)
  have hwn_le : ∀ n ≥ 1, w n n ≤ 1 / (c₁ * (n : ℝ) ^ α) := fun n hn ↦ by
    rw [show w n n = 1 / cesaroCoeff α n by dsimp [w]; simp]
    exact one_div_le_one_div_of_le (by positivity) (hc n hn).1
  have hwn_le_t : ∀ n ≥ 1, ∀ t, w n n * t ≤ 1 → t ≤ c₂ * (n : ℝ) ^ α := fun n hn t h ↦ by
    rw [show w n n = 1 / cesaroCoeff α n by dsimp [w]; simp, one_div_mul_eq_div,
      div_le_one (cesaroCoeff_pos (by linarith) n)] at h
    exact h.trans (hc n hn).2
  have hwn_gt_t : ∀ n ≥ 1, ∀ t, 1 < w n n * t → (n : ℝ) ^ α < t / c₁ := fun n hn t h ↦ by
    rw [show w n n = 1 / cesaroCoeff α n by dsimp [w]; simp, one_div_mul_eq_div,
      one_lt_div (cesaroCoeff_pos (by linarith) n)] at h
    exact (lt_div_iff₀' hc₁).mpr ((hc n hn).1.trans_lt h)
  have hwnj_le : ∀ n j, 1 ≤ n → 1 ≤ j → j ≤ n →
      w n (n - j) ≤ 1 / (d₁ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α)) := fun n j hn hj1 hjn ↦ by
    have hpow : (j : ℝ) ^ (1 - α) = ((j : ℝ) ^ (α - 1))⁻¹ := by
      rw [← Real.rpow_neg (Nat.cast_nonneg j)]; congr 1; ring
    calc w n (n - j) = cesaroCoeff (α - 1) j / cesaroCoeff α n := by
          dsimp [w]; rw [show n - (n - j) = j by omega]
      _ ≤ (a₂ * (j : ℝ) ^ (α - 1)) / (c₁ * (n : ℝ) ^ α) :=
          div_le_div₀ (by positivity) (ha j hj1).2 (by positivity) (hc n hn).1
      _ = 1 / (d₁ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α)) := by
          dsimp [d₁]; rw [hpow]; field_simp [hc₁.ne', ha₂_pos.ne']
  have hwnj_le_t : ∀ n j, 1 ≤ n → 1 ≤ j → j ≤ n → ∀ t, 0 ≤ t →
      w n (n - j) * t ≤ 1 → t ≤ d₂ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) :=
    fun n j hn hj1 hjn t ht h ↦ by
    have hpow : (j : ℝ) ^ (1 - α) = ((j : ℝ) ^ (α - 1))⁻¹ := by
      rw [← Real.rpow_neg (Nat.cast_nonneg j)]; congr 1; ring
    rw [show w n (n - j) = cesaroCoeff (α - 1) j / cesaroCoeff α n by
      dsimp [w]; rw [show n - (n - j) = j by omega], div_mul_eq_mul_div,
      div_le_one (cesaroCoeff_pos (by linarith) n)] at h
    have h2 := (mul_le_mul_of_nonneg_right (ha j hj1).1 ht).trans (h.trans (hc n hn).2)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    rw [show d₂ = c₂ / a₁ from rfl, hpow]; field_simp [ha₁.ne']; nlinarith
  have hwnj_gt_t : ∀ n j, 1 ≤ n → 1 ≤ j → j ≤ n → ∀ t, 0 ≤ t →
      1 < w n (n - j) * t → (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < t / d₁ :=
    fun n j hn hj1 hjn t ht h ↦ by
    have hpow : (j : ℝ) ^ (1 - α) = ((j : ℝ) ^ (α - 1))⁻¹ := by
      rw [← Real.rpow_neg (Nat.cast_nonneg j)]; congr 1; ring
    rw [show w n (n - j) = cesaroCoeff (α - 1) j / cesaroCoeff α n by
      dsimp [w]; rw [show n - (n - j) = j by omega], div_mul_eq_mul_div,
      one_lt_div (cesaroCoeff_pos (by linarith) n)] at h
    have h3 : c₁ * (n : ℝ) ^ α < a₂ * (j : ℝ) ^ (α - 1) * t :=
      (hc n hn).1.trans_lt (h.trans_le (mul_le_mul_of_nonneg_right (ha j hj1).2 ht))
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    rw [lt_div_iff₀' hd₁, hpow]; dsimp [d₁]; field_simp [hc₁.ne', ha₂_pos.ne']; nlinarith
  let T : ∀ n : ℕ, Fin (n + 1) → Ω → ℝ := fun n k ω ↦
    if w n k.1 * |X k.1 ω| ≤ 1 then w n k.1 * X k.1 ω else 0
  let U : ∀ n : ℕ, Fin (n + 1) → Ω → ℝ := fun n k ω ↦ T n k ω - ∫ ω', T n k ω' ∂P
  have hT_meas : ∀ n k, AEMeasurable (T n k) P := fun n k ↦
    (Measurable.ite (measurableSet_le (measurable_const.mul continuous_abs.measurable)
      measurable_const) (measurable_const.mul measurable_id) measurable_const).comp_aemeasurable
      (hident k.1).aemeasurable_fst
  have hT_MemLp : ∀ n k, MemLp (T n k) (ENNReal.ofReal p) P := fun n k ↦
    MemLp.of_bound (hT_meas n k).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [T]; split_ifs with h
      · rwa [abs_mul, abs_of_pos (hw_pos n k.1)]
      · simp)
  have hU_MemLp : ∀ n k, MemLp (U n k) (ENNReal.ofReal p) P := fun n k ↦
    (hT_MemLp n k).sub (memLp_const _)
  have hU_indep : ∀ n, iIndepFun (U n) P := fun n ↦
    ((hind.precomp (Fin.val_injective (n := n + 1))).comp
      (fun k x ↦ (if w n k.1 * |x| ≤ 1 then w n k.1 * x else 0) - ∫ ω', T n k ω' ∂P)
      fun k ↦ (Measurable.ite (measurableSet_le (measurable_const.mul continuous_abs.measurable)
        measurable_const) (measurable_const.mul measurable_id) measurable_const).sub
        measurable_const)
  have hU_mean : ∀ n, ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), ∫ ω, U n k ω ∂P = 0 :=
    fun n k _ ↦ by
      simp only [U, integral_sub ((hT_MemLp n k).integrable hp_ge1) (integrable_const _),
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
        sub_self]
  have hsum_T_mean : ∀ n, (∑ k : Fin (n + 1), ∫ ω', T n k ω' ∂P) =
      cesaroTruncMean1D α P X₀ n := fun n ↦ by
    rw [Fin.sum_univ_eq_sum_range (f := fun k ↦
        ∫ ω', (if w n k * |X k ω'| ≤ 1 then w n k * X k ω' else 0) ∂P),
      cesaroTruncMean1D_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcond : ∀ x : ℝ, (w n k * |x| ≤ 1) ↔
        cesaroCoeff (α - 1) (n - k) * |x| ≤ cesaroCoeff α n := fun x ↦ by
      dsimp [w]; rw [div_mul_eq_mul_div, div_le_one (cesaroCoeff_pos (by linarith) n)]
    have h1 : (fun ω' ↦ if w n k * |X k ω'| ≤ 1 then w n k * X k ω' else 0) =
        fun ω' ↦ w n k * (if cesaroCoeff (α - 1) (n - k) * |X k ω'| ≤ cesaroCoeff α n
          then X k ω' else 0) := funext fun ω' ↦ by
      by_cases h : w n k * |X k ω'| ≤ 1
      · simp [h, (hcond _).mp h]
      · simp [h, not_le.mpr (lt_of_not_ge fun h' ↦ h ((hcond _).mpr h'))]
    rw [h1, integral_const_mul,
      integral_trunc_ite_congr_identDistrib (hident k) (cesaroCoeff (α - 1) (n - k))
        (cesaroCoeff α n)]
    dsimp [w]; ring
  have hL2_sum : ∑' n : ℕ, (eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) 2 P) ^ p < ⊤ := by
    let M₂ : ℝ := ∫ ω, |X₀ ω| ^ 2 ∂P
    have h_l2_le : ∀ n : ℕ, (eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) 2 P) ^ (2 : ℝ) ≤
        ENNReal.ofReal (4 * M₂ * ∑ k ∈ Finset.range (n + 1), (w n k) ^ 2) := fun n ↦ by
      rw [(hU_indep n).eLpNorm_sum_two_eq (hU_mean n)
        (fun k _ ↦ (hU_MemLp n k).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2)),
        ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      have hterm_le : ∀ k : Fin (n + 1), (eLpNorm (U n k) 2 P) ^ (2 : ℝ) ≤
          ENNReal.ofReal (4 * M₂ * (w n k.1) ^ 2) := fun k ↦ by
        have hT2 : MemLp (T n k) 2 P :=
          (hT_MemLp n k).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2)
        have h1 := ENNReal.rpow_le_rpow
          (eLpNorm_centered_le_two_mul (by norm_num : (1 : ℝ≥0∞) ≤ 2) hT2)
          (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          show (2 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 4 by norm_num,
          eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hT2.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
        have hX_id : IdentDistrib (fun ω ↦ |X k.1 ω| ^ 2) (fun ω ↦ |X₀ ω| ^ 2) P P :=
          (hident k.1).comp (continuous_abs.pow 2).measurable
        have h2 : ∫⁻ ω, ‖T n k ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (M₂ * (w n k.1) ^ 2) := by
          calc ∫⁻ ω, ‖T n k ω‖ₑ ^ (2 : ℝ) ∂P
              ≤ ∫⁻ ω, ENNReal.ofReal ((w n k.1) ^ 2 * |X k.1 ω| ^ 2) ∂P :=
                lintegral_mono fun ω ↦ by
                  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
                    (by norm_num)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  norm_cast; dsimp [T]; split_ifs
                  · rw [abs_mul, abs_of_pos (hw_pos n k.1), mul_pow]
                  · rw [abs_zero, sq, mul_zero]; positivity
            _ = ENNReal.ofReal (M₂ * (w n k.1) ^ 2) := by
                rw [← ofReal_integral_eq_lintegral_ofReal
                  ((hX_id.integrable_iff.mpr hX₀_sq).const_mul _)
                  (.of_forall fun _ ↦ by positivity),
                  integral_const_mul, hX_id.integral_eq, mul_comm]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 bot_le).trans_eq (by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring))
      refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq ?_
      rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ ENNReal.ofReal (4 * M₂ * (w n k) ^ 2)),
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum]
    have hpow_le : ∀ n : ℕ, (eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) 2 P) ^ p ≤
        ENNReal.ofReal ((4 * M₂) ^ (p / 2)) *
          ENNReal.ofReal ((∑ k ∈ Finset.range (n + 1), (w n k) ^ 2) ^ (p / 2)) := fun n ↦ by
      rw [show (eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) 2 P) ^ p =
        ((eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) 2 P) ^ (2 : ℝ)) ^ (p / 2) by
        rw [← ENNReal.rpow_mul]; congr 1; ring]
      refine (ENNReal.rpow_le_rpow (h_l2_le n) (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)]
    refine lt_of_le_of_lt (tsum_le_tsum hpow_le) ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (cesaro_l2_weight_sum_summable hα0 hα1).tsum_ofReal_ne_top.lt_top
  have hLp_sum : ∑' n : ℕ, ∑ k : Fin (n + 1), (eLpNorm (U n k) (ENNReal.ofReal p) P) ^ p < ⊤ := by
    have hterm_U : ∀ n k, (eLpNorm (U n k) (ENNReal.ofReal p) P) ^ p ≤
        (2 : ℝ≥0∞) ^ p * ∫⁻ ω, (if w n k.1 * |X₀ ω| ≤ 1 then
          ENNReal.ofReal ((w n k.1 * |X₀ ω|) ^ p) else 0) ∂P :=
      fun n k ↦ by
      have h1 := ENNReal.rpow_le_rpow (eLpNorm_centered_le_two_mul hp_ge1 (hT_MemLp n k)) hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, eLpNorm_eq_eLpNorm' (by simp [hp_pos])
        ENNReal.ofReal_ne_top (hT_meas n k).aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h1
      refine h1.trans_eq ?_; congr 1
      let g : ℝ → ℝ≥0∞ := fun x ↦
        if w n k.1 * |x| ≤ 1 then ENNReal.ofReal ((w n k.1 * |x|) ^ p) else 0
      have hg : Measurable g := Measurable.ite
        (measurableSet_le (measurable_const.mul continuous_abs.measurable) measurable_const)
        (ENNReal.measurable_ofReal.comp
          ((measurable_const.mul continuous_abs.measurable).pow_const p))
        measurable_const
      have hg_id : IdentDistrib (fun ω ↦ g (X k.1 ω)) (fun ω ↦ g (X₀ ω)) P P :=
        (hident k.1).comp hg
      rw [← hg_id.lintegral_eq]
      refine lintegral_congr fun ω ↦ ?_; dsimp [g, T]; split_ifs
      · rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (hw_pos n k.1),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hw_pos n k.1).le (abs_nonneg _)) hp_pos.le]
      · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
    have hae_k : ∀ n k, AEMeasurable (fun ω ↦
        if w n k * |X₀ ω| ≤ 1 then ENNReal.ofReal ((w n k * |X₀ ω|) ^ p) else 0) P := fun n k ↦
      (Measurable.ite (measurableSet_le (measurable_const.mul continuous_abs.measurable)
        measurable_const) (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul continuous_abs.measurable).pow_const p))
        measurable_const).comp_aemeasurable hX₀_aem
    obtain ⟨C₀, hC₀, hB0⟩ := trunc_part0_bound hα0 (p := p) rfl hc₁ hc₂_pos
    obtain ⟨C₁, hC₁, hB1⟩ := trunc_part1_bound hα0 hα1 (p := p) rfl hd₁ hd₂
    have hint_mk : ∫⁻ ω, ENNReal.ofReal (momentKernel α |X₀ ω|) ∂P < ⊤ :=
      (integrable_momentKernel_of_hasCompleteMoment1D hα0 hX₀_aem hmom 1 one_pos).congr
        (.of_forall fun ω ↦ by simp) |>.lintegral_lt_top
    have hpt : ∀ ω, (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          (if w n k * |X₀ ω| ≤ 1 then ENNReal.ofReal ((w n k * |X₀ ω|) ^ p) else 0)) ≤
        ENNReal.ofReal (1 + C₀ + C₁) * ENNReal.ofReal (momentKernel α |X₀ ω|) := fun ω ↦ by
      let t : ℝ := |X₀ ω|
      have ht : 0 ≤ t := abs_nonneg _
      have hmk_pos : 0 < momentKernel α t := zero_lt_one.trans_le (momentKernel_pos ht)
      have htsum_le := ennreal_tsum_le_zero_add_pos
        (fun n ↦ ∑ k ∈ Finset.range (n + 1),
          if w n k * t ≤ 1 then ENNReal.ofReal ((w n k * t) ^ p) else 0)
        (fun n ↦ (ENNReal.ofReal (t ^ p) * if 1 ≤ n ∧ t ≤ c₂ * (n : ℝ) ^ α then
            ENNReal.ofReal ((1 / (c₁ * (n : ℝ) ^ α)) ^ p) else 0) +
          ENNReal.ofReal (t ^ p) * ∑ j ∈ Finset.Icc 1 n,
            if 1 ≤ n ∧ t ≤ d₂ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) then
              ENNReal.ofReal ((1 / (d₁ * (n : ℝ) ^ α * (j : ℝ) ^ (1 - α))) ^ p) else 0)
        fun n hn ↦ by
          rw [Finset.sum_range_succ, add_comm, Finset.mul_sum]
          refine add_le_add ?_ ?_
          · by_cases h : w n n * t ≤ 1
            · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h hm,
                ite_eq_left_iff.mpr fun hm ↦ absurd ⟨hn, hwn_le_t n hn t h⟩ hm,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg ht _)]
              refine ENNReal.ofReal_le_ofReal ?_; rw [Real.mul_rpow (hw_pos n n).le ht]
              exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hw_pos n n).le (hwn_le n hn)
                hp_pos.le) (Real.rpow_nonneg ht _)).trans_eq (mul_comm _ _)
            · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h]; exact bot_le
          · rw [← Finset.sum_range_reflect (fun k ↦ if w n k * t ≤ 1 then
              ENNReal.ofReal ((w n k * t) ^ p) else 0) n, sum_Icc_eq_sum_range]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            have hj1 : 1 ≤ k + 1 := Nat.succ_pos k
            have hjn : k + 1 ≤ n := by omega
            rw [show n - 1 - k = n - (k + 1) by omega]
            by_cases h : w n (n - (k + 1)) * t ≤ 1
            · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h hm,
                ite_eq_left_iff.mpr fun hm ↦ absurd ⟨hn, hwnj_le_t n (k + 1) hn hj1 hjn t ht h⟩ hm,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg ht _)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Real.mul_rpow (hw_pos n (n - (k + 1))).le ht]
              exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hw_pos n (n - (k + 1))).le
                (hwnj_le n (k + 1) hn hj1 hjn) hp_pos.le) (Real.rpow_nonneg ht _)).trans_eq
                (mul_comm _ _)
            · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h]; exact bot_le
      rw [Finset.sum_range_one, CompleteLattice.summable.tsum_add CompleteLattice.summable,
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at htsum_le
      have h0_le : (if w 0 0 * t ≤ 1 then ENNReal.ofReal ((w 0 0 * t) ^ p) else 0) ≤
          ENNReal.ofReal (momentKernel α t) := by
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal (momentKernel_pos ht))
        split_ifs with h
        · exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_one (mul_nonneg (hw_pos 0 0).le ht) h hp_pos.le)
        · exact bot_le
      refine htsum_le.trans (le_trans (add_le_add h0_le (add_le_add (hB0 t ht) (hB1 t ht))) ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add hmk_pos.le (by positivity)]
      dsimp only [t]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ Finset.sum_le_sum fun k _ ↦ hterm_U n k) ?_
    simp_rw [← Finset.mul_sum, ENNReal.tsum_mul_left, fun n ↦ Fin.sum_univ_eq_sum_range
      (fun k ↦ ∫⁻ ω, (if w n k * |X₀ ω| ≤ 1 then ENNReal.ofReal ((w n k * |X₀ ω|) ^ p) else 0) ∂P)
      (n + 1)]
    have hswap_l : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          ∫⁻ ω, (if w n k * |X₀ ω| ≤ 1 then ENNReal.ofReal ((w n k * |X₀ ω|) ^ p) else 0) ∂P) =
        ∫⁻ ω, ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          (if w n k * |X₀ ω| ≤ 1 then ENNReal.ofReal ((w n k * |X₀ ω|) ^ p) else 0) ∂P := by
      simp_rw [fun n ↦ (lintegral_finsetSum' (Finset.range (n + 1)) fun k _ ↦ hae_k n k).symm]
      exact (lintegral_tsum fun n ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hae_k n k).symm
    rw [hswap_l]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top)
      (lt_of_le_of_lt
        ((lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_mk))
  have hros_sum : ∑' n : ℕ, (eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω)
      (ENNReal.ofReal p) P) ^ p < ⊤ := by
    let C_R : ℝ := rosenthalExplicitConst * rosenthalOrderScale p
    have hC_R : 0 < C_R := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hp2)
    have hros : ∀ n : ℕ, (eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω)
        (ENNReal.ofReal p) P) ^ p ≤ ENNReal.ofReal (C_R ^ p) *
          ((eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) 2 P) ^ p +
            ∑ k : Fin (n + 1), (eLpNorm (U n k) (ENNReal.ofReal p) P) ^ p) := fun n ↦ by
      have h1 := ENNReal.rpow_le_rpow (eLpNorm_sum_le_explicit_rosenthal hp2 (hU_indep n)
        (hU_mean n) fun k _ ↦ hU_MemLp n k) hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at h1
      change _ ≤ ENNReal.ofReal C_R ^ p * _ at h1
      rw [← ENNReal.ofReal_rpow_of_nonneg hC_R.le hp_pos.le]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
      let A := eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) 2 P
      let B := (∑ k : Fin (n + 1), (eLpNorm (U n k) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)
      have hB : B ^ p = ∑ k : Fin (n + 1), (eLpNorm (U n k) (ENNReal.ofReal p) P) ^ p := by
        dsimp [B]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      rcases le_total A B with h | h
      · rw [max_eq_right h, hB]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add
    refine lt_of_le_of_lt (tsum_le_tsum hros) ?_
    rw [ENNReal.tsum_mul_left, CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hL2_sum, hLp_sum⟩)
  have htail_sum : ∑' n : ℕ, ∑ k : Fin (n + 1), P {ω | 1 < w n k.1 * |X k.1 ω|} < ⊤ := by
    let X₀' : Ω → ℝ := hX₀_aem.mk X₀
    have hX₀'_meas : Measurable X₀' := hX₀_aem.measurable_mk
    have hX₀'_ae : X₀ =ᵐ[P] X₀' := hX₀_aem.ae_eq_mk
    have hX₀'_mom : HasCompleteMoment1D α P X₀' :=
      (hasCompleteMoment1D_congr_ae hX₀'_ae).mp hmom
    have hid_eq : ∀ n (k : Fin (n + 1)), P {ω | 1 < w n k.1 * |X k.1 ω|} =
        ∫⁻ ω, (if 1 < w n k.1 * |X₀' ω| then (1 : ℝ≥0∞) else 0) ∂P := fun n k ↦ by
      have hm_set : MeasurableSet {x : ℝ | 1 < w n k.1 * |x|} :=
        measurableSet_lt measurable_const (measurable_const.mul continuous_abs.measurable)
      have hmeas' : MeasurableSet {ω | 1 < w n k.1 * |X₀' ω|} :=
        measurableSet_lt measurable_const
          (measurable_const.mul (continuous_abs.measurable.comp hX₀'_meas))
      change P (X k.1 ⁻¹' {x : ℝ | 1 < w n k.1 * |x|}) = _
      rw [(hident k.1).measure_mem_eq hm_set,
        measure_congr (t := {ω | 1 < w n k.1 * |X₀' ω|})
          (hX₀'_ae.mono fun ω hω ↦ by simp [hω]),
        ← setLIntegral_one, ← lintegral_indicator hmeas']
      exact lintegral_congr fun ω ↦ by simp [Set.indicator_apply]
    have hae_k : ∀ n k, AEMeasurable (fun ω ↦
        if 1 < w n k * |X₀' ω| then (1 : ℝ≥0∞) else 0) P := fun n k ↦
      (Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul
        (continuous_abs.measurable.comp hX₀'_meas)))
        measurable_const measurable_const).aemeasurable
    have hswap : ∑' n : ℕ, ∑ k : Fin (n + 1), P {ω | 1 < w n k.1 * |X k.1 ω|} =
        ∫⁻ ω, ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          (if 1 < w n k * |X₀' ω| then (1 : ℝ≥0∞) else 0) ∂P := by
      simp_rw [hid_eq, fun n ↦ Fin.sum_univ_eq_sum_range
        (fun k ↦ ∫⁻ ω, if 1 < w n k * |X₀' ω| then (1 : ℝ≥0∞) else 0 ∂P),
        fun n ↦ (lintegral_finsetSum' (Finset.range (n + 1)) fun k _ ↦ hae_k n k).symm]
      exact (lintegral_tsum fun n ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hae_k n k).symm
    obtain ⟨C_tc, hC_tc, hB_tc⟩ := tail_count_bound hα0 hα1
    have hpt : ∀ ω, (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          (if 1 < w n k * |X₀' ω| then (1 : ℝ≥0∞) else 0)) ≤
        ENNReal.ofReal (momentKernel α |X₀' ω|) +
          (ENNReal.ofReal (2 * momentKernel α (|X₀' ω| / c₁)) +
            ENNReal.ofReal (C_tc * momentKernel α (|X₀' ω| / d₁))) := fun ω ↦ by
      let t : ℝ := |X₀' ω|
      have ht : 0 ≤ t := abs_nonneg _
      have h0_le : (if 1 < w 0 0 * t then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (momentKernel α t) := by
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal (momentKernel_pos ht))
        split_ifs <;> simp
      have htsum_le := ennreal_tsum_le_zero_add_pos
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), if 1 < w n k * t then (1 : ℝ≥0∞) else 0)
        (fun n ↦ (if 1 ≤ n ∧ (n : ℝ) ^ α < t / c₁ then (1 : ℝ≥0∞) else 0) +
          ∑ j ∈ Finset.Icc 1 n,
            if (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < t / d₁ then (1 : ℝ≥0∞) else 0)
        fun n hn ↦ by
          rw [Finset.sum_range_succ, add_comm]
          refine add_le_add ?_ ?_
          · split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 ⟨hn, hwn_gt_t n hn t h1⟩)
            · exact bot_le
            · exact bot_le
          · rw [← Finset.sum_range_reflect
                (fun k ↦ if 1 < w n k * t then (1 : ℝ≥0∞) else 0) n,
              sum_Icc_eq_sum_range]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            have hj1 : 1 ≤ k + 1 := Nat.succ_pos k
            have hjn : k + 1 ≤ n := by omega
            rw [show n - 1 - k = n - (k + 1) by omega]
            split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 (hwnj_gt_t n (k + 1) hn hj1 hjn t ht h1))
            · exact bot_le
            · exact bot_le
      rw [Finset.sum_range_one,
        CompleteLattice.summable.tsum_add CompleteLattice.summable] at htsum_le
      have hpart0 : (∑' n : ℕ, if 1 ≤ n ∧ (n : ℝ) ^ α < t / c₁ then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (2 * momentKernel α (t / c₁)) := by
        let M : ℕ := ⌊(t / c₁) ^ (1 / α)⌋₊
        have hvanish : ∀ n ∉ Finset.Icc 1 M,
            (if 1 ≤ n ∧ (n : ℝ) ^ α < t / c₁ then (1 : ℝ≥0∞) else 0) = 0 :=
          fun n hn ↦ ite_eq_right_iff.mpr fun ⟨hn1, hlt⟩ ↦ by
            have hpow : (n : ℝ) < (t / c₁) ^ (1 / α) := by
              calc (n : ℝ) = ((n : ℝ) ^ α) ^ (1 / α) := by
                    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hα0.ne',
                      Real.rpow_one]
                _ < (t / c₁) ^ (1 / α) :=
                    Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlt (by positivity)
            exact False.elim (hn (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor hpow.le⟩))
        rw [tsum_eq_sum hvanish]
        calc ∑ n ∈ Finset.Icc 1 M,
              (if 1 ≤ n ∧ (n : ℝ) ^ α < t / c₁ then (1 : ℝ≥0∞) else 0)
            ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
          _ = ENNReal.ofReal (M : ℝ) := by simp [Nat.card_Icc, ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (1 + (t / c₁) ^ (1 / α)) :=
              ENNReal.ofReal_le_ofReal
                (by linarith [Nat.floor_le (show 0 ≤ (t / c₁) ^ (1 / α) by positivity)])
          _ ≤ ENNReal.ofReal (2 * momentKernel α (t / c₁)) :=
              ENNReal.ofReal_le_ofReal (one_add_rpow_le_momentKernel hα0 (div_nonneg ht hc₁.le))
      exact htsum_le.trans
        (add_le_add h0_le (add_le_add hpart0 (hB_tc (t / d₁) (div_nonneg ht hd₁.le))))
    have hint_c : ∀ c : ℝ, 0 < c →
        ∫⁻ ω, ENNReal.ofReal (momentKernel α (|X₀' ω| / c)) ∂P < ⊤ :=
      fun c hc_pos ↦ by
        have hfin := (integrable_momentKernel_of_hasCompleteMoment1D hα0 hX₀'_meas.aemeasurable
          hX₀'_mom c hc_pos).2
        have heq : (fun ω ↦ ENNReal.ofReal (momentKernel α (|X₀' ω| / c))) =
            fun ω ↦ ‖momentKernel α (|X₀' ω| / c)‖ₑ := funext fun ω ↦
          (Real.eNorm_eq_ofReal (zero_le_one.trans (momentKernel_pos (div_nonneg (abs_nonneg _)
            hc_pos.le)))).symm
        rw [heq]; exact hfin
    have hint_all : ∫⁻ ω, (ENNReal.ofReal (momentKernel α |X₀' ω|) +
          (ENNReal.ofReal (2 * momentKernel α (|X₀' ω| / c₁)) +
            ENNReal.ofReal (C_tc * momentKernel α (|X₀' ω| / d₁)))) ∂P < ⊤ := by
      have hm0 : AEMeasurable (fun ω ↦ ENNReal.ofReal (momentKernel α |X₀' ω|)) P := by
        simpa only [div_one] using
          (integrable_momentKernel_of_hasCompleteMoment1D hα0 hX₀'_meas.aemeasurable
            hX₀'_mom 1 one_pos).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have hm1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (2 * momentKernel α (|X₀' ω| / c₁))) P :=
        ((integrable_momentKernel_of_hasCompleteMoment1D hα0 hX₀'_meas.aemeasurable hX₀'_mom c₁
          hc₁).const_mul 2).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      rw [lintegral_add_left' hm0, lintegral_add_left' hm1]
      refine ENNReal.add_lt_top.mpr ⟨by simpa only [div_one] using hint_c 1 one_pos,
        ENNReal.add_lt_top.mpr ⟨?_, ?_⟩⟩
      · simp_rw [ENNReal.ofReal_mul zero_le_two]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hint_c c₁ hc₁)
      · simp_rw [ENNReal.ofReal_mul hC_tc.le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hint_c d₁ hd₁)
    rw [hswap]; exact lt_of_le_of_lt (lintegral_mono hpt) hint_all
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((cesaroTruncMean1D_tendsto_zero_of_integrable
    hα0 hα1 hX₀_int hmean).eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  rw [← tsum_measure_ne_top_iff_summable_measureReal]
  refine ne_of_lt ?_
  have hsplit : ∀ n : ℕ, P {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n|} ≤
      (if n < N₀ then 1 else 0) + ((∑ k : Fin (n + 1), P {ω | 1 < w n k.1 * |X k.1 ω|}) +
        ENNReal.ofReal ((ε / 2) ^ (-p)) *
          (eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) (ENNReal.ofReal p) P) ^ p) := fun n ↦ by
    by_cases hn : n < N₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]; exact prob_le_one.trans le_self_add
    · push Not at hn
      have htrunc : |cesaroTruncMean1D α P X₀ n| ≤ ε / 2 := by
        simpa [Real.dist_eq] using (hN₀ n hn).le
      have hcov : {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n|} ⊆
          (⋃ k : Fin (n + 1), {ω | 1 < w n k.1 * |X k.1 ω|}) ∪
            {ω | ENNReal.ofReal (ε / 2) ≤ ‖∑ k : Fin (n + 1), U n k ω‖ₑ} := fun ω hω ↦ by
        by_cases hex : ∃ k : Fin (n + 1), 1 < w n k.1 * |X k.1 ω|
        · exact Or.inl (mem_iUnion.mpr hex)
        · refine Or.inr ?_; push Not at hex
          have hcm : cesaroMean1D α (fun k ↦ X k ω) n = ∑ k : Fin (n + 1), T n k ω := by
            rw [cesaroMean1D_def, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [T, w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hex k) h]; ring
          have hge : ε / 2 ≤ |∑ k : Fin (n + 1), U n k ω| := by
            have hdiff : (∑ k : Fin (n + 1), U n k ω) =
                cesaroMean1D α (fun k ↦ X k ω) n - cesaroTruncMean1D α P X₀ n := by
              simp only [U, Finset.sum_sub_distrib, hsum_T_mean, hcm]
            rw [hdiff]
            have htri := abs_add_le (cesaroMean1D α (fun k ↦ X k ω) n - cesaroTruncMean1D α P X₀ n)
              (cesaroTruncMean1D α P X₀ n)
            rw [sub_add_cancel] at htri; linarith [mem_ofPred.mp hω]
          simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] using hge
      have hmarkov : P {ω | ENNReal.ofReal (ε / 2) ≤ ‖∑ k : Fin (n + 1), U n k ω‖ₑ} ≤
          ENNReal.ofReal ((ε / 2) ^ (-p)) *
            (eLpNorm (fun ω ↦ ∑ k : Fin (n + 1), U n k ω) (ENNReal.ofReal p) P) ^ p := by
        have hm := mul_meas_ge_le_pow_eLpNorm' (p := ENNReal.ofReal p) P
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
          (f := fun ω ↦ ∑ k : Fin (n + 1), U n k ω) (ENNReal.ofReal (ε / 2))
        rw [ENNReal.toReal_ofReal hp_pos.le] at hm
        calc P {ω | ENNReal.ofReal (ε / 2) ≤ ‖∑ k : Fin (n + 1), U n k ω‖ₑ}
            = ENNReal.ofReal ((ε / 2) ^ (-p)) * (ENNReal.ofReal ((ε / 2) ^ p) *
                P {ω | ENNReal.ofReal (ε / 2) ≤ ‖∑ k : Fin (n + 1), U n k ω‖ₑ}) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                Real.rpow_neg (half_pos hε).le,
                inv_mul_cancel₀ (Real.rpow_pos_of_pos (half_pos hε) p).ne',
                ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal ((ε / 2) ^ (-p)) * (ENNReal.ofReal (ε / 2) ^ p *
                P {ω | ENNReal.ofReal (ε / 2) ≤ ‖∑ k : Fin (n + 1), U n k ω‖ₑ}) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (half_pos hε).le hp_pos.le]
          _ ≤ _ := mul_le_mul_of_nonneg_left hm bot_le
      have hiu : P (⋃ k : Fin (n + 1), {ω | 1 < w n k.1 * |X k.1 ω|}) ≤
          ∑ k : Fin (n + 1), P {ω | 1 < w n k.1 * |X k.1 ω|} :=
        (measure_iUnion_le _).trans_eq (tsum_fintype _)
      exact ((measure_mono hcov).trans (measure_union_le _ _)).trans
        ((add_le_add hiu hmarkov).trans le_add_self)
  refine lt_of_le_of_lt (tsum_le_tsum hsplit) ?_
  rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
    CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_left]
  have hN₀_lt : (∑' n : ℕ, if n < N₀ then (1 : ℝ≥0∞) else 0) < ⊤ := by
    rw [tsum_eq_sum (s := Finset.range N₀) (fun n hn ↦ by simp [Finset.mem_range.not.mp hn])]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by split_ifs <;> simp
  exact ENNReal.add_lt_top.mpr ⟨hN₀_lt, ENNReal.add_lt_top.mpr
    ⟨htail_sum, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hros_sum⟩⟩

/-- For $0 < \alpha \le 1$, if $\{X_k,\, k \ge 0\}$ are mutually independent copies of $X_0$
satisfying `HasCompleteMoment1D α P X₀` and $\mathbb{E}[X_0] = \mu$, then the $(C, \alpha)$
Cesàro means converge completely to $\mu$. -/
theorem cesaroMean1D_complete_convergence_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) (hmom : HasCompleteMoment1D α P X₀)
    {μ : ℝ} (hmean : ∫ ω, X₀ ω ∂P = μ) :
    ∀ ε : ℝ, 0 < ε →
      Summable (fun n : ℕ ↦ P.real {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n - μ|}) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident 0).aemeasurable_snd
  have hX₀_int : Integrable X₀ P := integrable_of_hasCompleteMoment1D hα0 hX₀_aem hmom
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - μ
  let Y₀ : Ω → ℝ := fun ω ↦ X₀ ω - μ
  have hY_ident : ∀ k, IdentDistrib (Y k) Y₀ P P := fun k ↦
    (hident k).comp (measurable_id.sub measurable_const)
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub measurable_const
  have hres := cesaroMean1D_complete_convergence_zero hα0 hα1 hY_ident hY_ind
    (hasCompleteMoment1D_sub_const hα0 hX₀_aem hmom μ) (by
      dsimp only [Y₀]
      rw [integral_sub hX₀_int (integrable_const μ), hmean, integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_self])
  intro ε hε
  refine (hres ε hε).congr fun n ↦ congrArg (fun S ↦ P.real S) (by
    ext ω; simp only [mem_ofPred_eq, Y]
    rw [cesaroMean1D_sub α (fun k ↦ X k ω) (fun _ ↦ μ) n, cesaroMean1D_const (by linarith)])

/-! ### 3. Necessity of Moment Conditions and Equivalence -/

/-- For $0 < \alpha \le 1$, complete convergence of the $(C, \alpha)$ Cesàro means of an i.i.d.
sequence $\{X_k\}$ to $\mu$ implies `HasCompleteMoment1D α P X₀` and $\mathbb{E}[X_0] = \mu$. -/
theorem hasCompleteMoment1D_and_integral_of_cesaroMean1D_complete_convergence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) {μ : ℝ}
    (hconv : ∀ ε : ℝ, 0 < ε →
      Summable (fun n : ℕ ↦ P.real {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n - μ|})) :
    HasCompleteMoment1D α P X₀ ∧ ∫ ω, X₀ ω ∂P = μ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident 0).aemeasurable_snd
  have hX_aem : ∀ k, AEMeasurable (X k) P := fun k ↦ (hident k).aemeasurable_fst
  let Y : ℕ → Ω × Ω → ℝ := symmDiff X
  let Y₀ : Ω × Ω → ℝ := fun p ↦ X₀ p.1 - X₀ p.2
  have hY₀_aem : AEMeasurable Y₀ (P.prod P) :=
    (hX₀_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hX₀_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hY_ident : ∀ k, IdentDistrib (Y k) Y₀ (P.prod P) (P.prod P) :=
    identDistrib_symmDiff_copy hX₀_aem hident
  have hY_indep : iIndepFun Y (P.prod P) := iIndepFun_symmDiff hX_aem hind
  have hY_symm : ∀ k, (P.prod P).map (Y k) = (P.prod P).map (-Y k) := map_neg_symmDiff hX_aem
  have hY_conv : Summable (fun n : ℕ ↦
      (P.prod P).real {p : Ω × Ω | 1 < |cesaroMean1D α (fun k ↦ Y k p) n|}) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((hconv (1 / 2) (by norm_num)).mul_left 2)
    let A : Set Ω := {ω | 1 / 2 < |cesaroMean1D α (fun k ↦ X k ω) n - μ|}
    have hcov : {p : Ω × Ω | 1 < |cesaroMean1D α (fun k ↦ Y k p) n|} ⊆
        (A ×ˢ univ) ∪ (univ ×ˢ A) := fun ⟨ω₁, ω₂⟩ hp ↦ by
      by_contra hnot
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, A, mem_ofPred_eq] at hnot
      push Not at hnot
      have heq : cesaroMean1D α (fun k ↦ Y k (ω₁, ω₂)) n =
          (cesaroMean1D α (fun k ↦ X k ω₁) n - μ) -
            (cesaroMean1D α (fun k ↦ X k ω₂) n - μ) := by
        dsimp [Y]; simp only [symmDiff_apply]; rw [cesaroMean1D_sub]; ring
      have htri := abs_sub (cesaroMean1D α (fun k ↦ X k ω₁) n - μ)
        (cesaroMean1D α (fun k ↦ X k ω₂) n - μ)
      rw [← heq] at htri; linarith [mem_ofPred.mp hp]
    calc (P.prod P).real {p | 1 < |cesaroMean1D α (fun k ↦ Y k p) n|}
        ≤ (P.prod P).real ((A ×ˢ univ) ∪ (univ ×ˢ A)) := measureReal_mono hcov
      _ ≤ (P.prod P).real (A ×ˢ univ) + (P.prod P).real (univ ×ˢ A) := measureReal_union_le _ _
      _ = 2 * P.real A := by
          simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one, one_mul, two_mul]
  let w : ℕ → ℕ → ℝ := fun n k ↦ cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n
  have hsum_w : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (P.prod P).real {p : Ω × Ω | 1 < w n k * |Y₀ p|}) := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hY_conv.tendsto_atTop_zero.eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)))
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (fun m ↦ ?_) (((summable_nat_add_iff N₀).mpr hY_conv).mul_left 4)
    let n : ℕ := m + N₀
    let Z : Fin (n + 1) → Ω × Ω → ℝ := fun k p ↦ w n k.1 * Y k.1 p
    have hZ_meas : ∀ k, AEMeasurable (Z k) (P.prod P) := fun k ↦
      (aemeasurable_symmDiff (hX_aem k.1)).const_mul _
    have hZ_indep : iIndepFun Z (P.prod P) :=
      (hY_indep.precomp (Fin.val_injective (n := n + 1))).comp (fun k x ↦ w n k.1 * x)
        fun k ↦ measurable_const.mul measurable_id
    have hZ_symm : ∀ k, (P.prod P).map (Z k) = (P.prod P).map (-Z k) := fun k ↦ by
      have hm_mul : Measurable (fun x : ℝ ↦ w n k.1 * x) := measurable_const.mul measurable_id
      have hneg : (fun p ↦ -(Z k p)) = (fun x ↦ w n k.1 * x) ∘ (-Y k.1) :=
        funext fun p ↦ by simp [Z]
      rw [show Z k = (fun x ↦ w n k.1 * x) ∘ Y k.1 from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hm_mul.aemeasurable (hY_ident k.1).aemeasurable_fst,
        hY_symm k.1, AEMeasurable.map_map_of_aemeasurable hm_mul.aemeasurable
          (hY_ident k.1).aemeasurable_fst.neg, ← hneg]
      rfl
    have hlevy := measureReal_maxSingleNorm_gt_le_two_mul hZ_meas hZ_indep hZ_symm 1
    have hlow := half_min_sum_le_measureReal_maxSingleNorm_gt hZ_meas hZ_indep 1
    have hsum_Z : ∀ p, ∑ k : Fin (n + 1), Z k p = cesaroMean1D α (fun k ↦ Y k p) n := fun p ↦ by
      simp only [Z, w]; rw [cesaroMean1D_def, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hnorm_eq : ∀ k : Fin (n + 1), (P.prod P).real {p | 1 < ‖Z k p‖} =
        (P.prod P).real {p | 1 < w n k.1 * |Y₀ p|} := fun k ↦ by
      have hw_nn : 0 ≤ w n k.1 := div_nonneg (cesaroCoeff_nonneg (by linarith) _)
        (cesaroCoeff_nonneg (by linarith) _)
      have hm_set : MeasurableSet {x : ℝ | 1 < w n k.1 * |x|} :=
        measurableSet_lt measurable_const (measurable_const.mul continuous_abs.measurable)
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, Z, measureReal_def] using
        congrArg ENNReal.toReal ((hY_ident k.1).measure_mem_eq hm_set)
    simp only [Real.norm_eq_abs, hsum_Z] at hlevy
    simp_rw [hnorm_eq] at hlow
    have hball : (P.prod P).real {p | 1 < |cesaroMean1D α (fun k ↦ Y k p) n|} < 1 / 4 := by
      simpa [Real.dist_eq, abs_of_nonneg (measureReal_nonneg (μ := P.prod P))] using
        hN₀ n (Nat.le_add_left N₀ m)
    rw [min_eq_left (lt_of_not_ge fun h ↦ by linarith [le_min h le_rfl]).le,
      Fin.sum_univ_eq_sum_range
        (fun k ↦ (P.prod P).real {p | 1 < w n k * |Y₀ p|}) (n + 1)] at hlow
    linarith [hlow.trans hlevy]
  obtain ⟨_, c₂, hc₁_tmp, hc₁₂, hc⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < α)
  obtain ⟨a₁, _, ha₁, _, ha⟩ := exists_pos_cesaroCoeff_sub_one_bounds hα0
  have hc₂_pos : 0 < c₂ := hc₁_tmp.trans_le hc₁₂
  let c : ℝ := a₁ / c₂
  have hc_pos : 0 < c := div_pos ha₁ hc₂_pos
  let Y₀' : Ω × Ω → ℝ := hY₀_aem.mk Y₀
  have hY₀'_meas : Measurable Y₀' := hY₀_aem.measurable_mk
  have hY₀'_ae : Y₀ =ᵐ[P.prod P] Y₀' := hY₀_aem.ae_eq_mk
  have hsum_w_enn : ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (P.prod P) {p | 1 < w n k * |Y₀' p|} < ⊤ := by
    have hcongr : ∀ n k, (P.prod P) {p | 1 < w n k * |Y₀' p|} =
        ENNReal.ofReal ((P.prod P).real {p | 1 < w n k * |Y₀ p|}) := fun n k ↦ by
      rw [ofReal_measureReal]
      exact measure_congr (t := {p | 1 < w n k * |Y₀ p|})
        (hY₀'_ae.symm.mono fun p hp ↦ by simp [hp])
    simp_rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    exact hsum_w.tsum_ofReal_ne_top.lt_top
  have htail_pairs : ∑' n : ℕ, ∑ j ∈ Finset.Icc 1 n,
      (P.prod P) {p | (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p|} < ⊤ := by
    refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_) hsum_w_enn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [sum_Icc_eq_sum_range]
      calc ∑ k ∈ Finset.range n,
            (P.prod P) {p | (n : ℝ) ^ α * ((k + 1 : ℕ) : ℝ) ^ (1 - α) < c * |Y₀' p|}
          ≤ ∑ k ∈ Finset.range n, (P.prod P) {p | 1 < w n (n - (k + 1)) * |Y₀' p|} :=
            Finset.sum_le_sum fun k hk ↦ measure_mono fun p hp ↦ by
              have hj1 : 1 ≤ k + 1 := Nat.succ_pos k
              have hlt : (n : ℝ) ^ α * ((k + 1 : ℕ) : ℝ) ^ (1 - α) < c * |Y₀' p| := hp
              have hpos_j : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hj1
              have hpow : ((k + 1 : ℕ) : ℝ) ^ (1 - α) = (((k + 1 : ℕ) : ℝ) ^ (α - 1))⁻¹ := by
                rw [← Real.rpow_neg hpos_j.le]; congr 1; ring
              have h1 : cesaroCoeff α n < cesaroCoeff (α - 1) (k + 1) * |Y₀' p| := by
                have h2 : c₂ * (n : ℝ) ^ α < a₁ * ((k + 1 : ℕ) : ℝ) ^ (α - 1) * |Y₀' p| := by
                  rw [show c = a₁ / c₂ from rfl, hpow] at hlt
                  field_simp [hc₂_pos.ne', hpos_j.ne'] at hlt ⊢; linarith
                exact (hc n hn).2.trans_lt (h2.trans_le
                  (mul_le_mul_of_nonneg_right (ha (k + 1) hj1).1 (abs_nonneg _)))
              have hwn : w n (n - (k + 1)) = cesaroCoeff (α - 1) (k + 1) / cesaroCoeff α n := by
                dsimp [w]; have hk' : k < n := Finset.mem_range.mp hk
                rw [show n - (n - (k + 1)) = k + 1 by omega]
              change 1 < w n (n - (k + 1)) * |Y₀' p|
              rw [hwn, div_mul_eq_mul_div, one_lt_div (cesaroCoeff_pos (by linarith) n)]
              exact h1
        _ = ∑ m ∈ (Finset.range n).image (fun k ↦ n - (k + 1)),
              (P.prod P) {p | 1 < w n m * |Y₀' p|} := by
            rw [Finset.sum_image fun a ha b hb h ↦ by
              have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega]
        _ ≤ ∑ m ∈ Finset.range (n + 1), (P.prod P) {p | 1 < w n m * |Y₀' p|} :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun k hk ↦
              Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
  have hswap_pairs : ∑' n : ℕ, ∑ j ∈ Finset.Icc 1 n,
        (P.prod P) {p | (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p|} =
      ∫⁻ p, ∑' n : ℕ, ∑ j ∈ Finset.Icc 1 n,
        (if (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p| then (1 : ℝ≥0∞) else 0)
          ∂(P.prod P) := by
    have hmeas_ind : ∀ n j : ℕ, Measurable (fun p : Ω × Ω ↦
        if (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p| then (1 : ℝ≥0∞) else 0) := fun n j ↦
      Measurable.ite (measurableSet_lt measurable_const
        (measurable_const.mul (continuous_abs.measurable.comp hY₀'_meas)))
        measurable_const measurable_const
    have hterm : ∀ n j : ℕ, (P.prod P) {p | (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p|} =
        ∫⁻ p, (if (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p| then (1 : ℝ≥0∞) else 0)
          ∂(P.prod P) :=
      fun n j ↦ by
      have hm : MeasurableSet {p : Ω × Ω | (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p|} :=
        measurableSet_lt measurable_const
          (measurable_const.mul (continuous_abs.measurable.comp hY₀'_meas))
      rw [← setLIntegral_one, ← lintegral_indicator hm]
      exact lintegral_congr fun p ↦ by
        by_cases hp : (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p| <;> simp [hp]
    simp_rw [hterm, fun n ↦ (lintegral_finsetSum' (Finset.Icc 1 n) fun j _ ↦
      (hmeas_ind n j).aemeasurable (μ := P.prod P)).symm]
    exact (lintegral_tsum fun n ↦
      Finset.aemeasurable_fun_sum _ fun j _ ↦ (hmeas_ind n j).aemeasurable).symm
  have hmk_lint : ∫⁻ p, ENNReal.ofReal (momentKernel α (c * |Y₀' p|)) ∂(P.prod P) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun p ↦ ENNReal.ofReal (momentKernel α 8) +
        ENNReal.ofReal 16 * ∑' n : ℕ, ∑ j ∈ Finset.Icc 1 n,
          (if (n : ℝ) ^ α * (j : ℝ) ^ (1 - α) < c * |Y₀' p| then (1 : ℝ≥0∞) else 0)) fun p ↦ ?_)
      ?_
    · by_cases h8 : 8 ≤ c * |Y₀' p|
      · refine le_trans ?_ le_add_self
        have hmul := mul_le_mul_of_nonneg_left (tail_count_lower_bound hα0 hα1 (c * |Y₀' p|) h8)
          (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal 16)
        rwa [← ENNReal.ofReal_mul (by norm_num),
          show (16 : ℝ) * (1 / 16 * momentKernel α (c * |Y₀' p|)) =
            momentKernel α (c * |Y₀' p|) by ring] at hmul
      · push Not at h8
        exact (ENNReal.ofReal_le_ofReal (momentKernel_mono hα0 (by positivity) h8.le)).trans
          le_self_add
    · rw [lintegral_add_left measurable_const.ennreal_ofReal,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.add_lt_top.mpr ⟨by simp [lintegral_const],
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hswap_pairs ▸ htail_pairs)⟩
  have hmk_int : Integrable (fun p ↦ momentKernel α (c * |Y₀ p|)) (P.prod P) := by
    have hint' : Integrable (fun p ↦ momentKernel α (c * |Y₀' p|)) (P.prod P) :=
      ⟨((measurable_momentKernel_const_mul_abs hα0 c).comp hY₀'_meas).aestronglyMeasurable,
        (lintegral_congr fun p ↦ Real.eNorm_eq_ofReal
          (zero_le_one.trans (momentKernel_pos (by positivity)))).trans_lt hmk_lint⟩
    exact hint'.congr (hY₀'_ae.symm.mono fun p hp ↦ by simp [hp])
  have hmom : HasCompleteMoment1D α P X₀ := by
    rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
    · rw [hasCompleteMoment1D_lt_half hlt]
      refine integrable_of_integrable_symmDiff (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable
        (abs_add_rpow_le (by positivity)) hX₀_aem
        ((hmk_int.const_mul (c ^ (-(1 / α)))).mono'
          ((continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable.comp_aemeasurable
            hY₀_aem).aestronglyMeasurable (.of_forall fun p ↦ ?_))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        momentKernel_lt_half hlt (c * |Y₀ p|),
        Real.mul_rpow hc_pos.le (abs_nonneg _), mul_add, ← mul_assoc, ← Real.rpow_add hc_pos,
        neg_add_cancel, Real.rpow_zero, one_mul]
      exact le_add_of_nonneg_left (by positivity)
    · rw [hasCompleteMoment1D_half]
      let K := c ^ (-2 : ℝ) * (cesaroLogPlus c⁻¹ + 1)
      have hK_nn : 0 ≤ K :=
        mul_nonneg (by positivity) (by linarith [cesaroLogPlus_nonneg c⁻¹])
      refine integrable_of_integrable_symmDiff
        (fun _ ↦ mul_nonneg (sq_nonneg _) (cesaroLogPlus_nonneg _))
        ((continuous_abs.pow 2).mul (continuous_cesaroLogPlus.comp continuous_abs)).measurable
        sq_cesaroLogPlus_add_le hX₀_aem
        ((hmk_int.const_mul K).mono' ((((continuous_abs.pow 2).mul
          (continuous_cesaroLogPlus.comp continuous_abs)).measurable.comp_aemeasurable
          hY₀_aem).aestronglyMeasurable) (.of_forall fun p ↦ ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cesaroLogPlus_nonneg _)),
        momentKernel_half (c * |Y₀ p|)]
      have hlog := cesaroLogPlus_const_mul_le (inv_nonneg.mpr hc_pos.le)
        (by positivity : 0 ≤ c * |Y₀ p|)
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hlog
      have hsq : |Y₀ p| ^ 2 = c ^ (-2 : ℝ) * (c * |Y₀ p|) ^ 2 := by
        rw [Real.rpow_neg hc_pos.le, Real.rpow_two]; field_simp [hc_pos.ne']
      calc |Y₀ p| ^ 2 * cesaroLogPlus |Y₀ p|
          ≤ (c ^ (-2 : ℝ) * (c * |Y₀ p|) ^ 2) *
              ((cesaroLogPlus c⁻¹ + 1) * cesaroLogPlus (c * |Y₀ p|)) := by
            rw [hsq]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = K * ((c * |Y₀ p|) ^ 2 * cesaroLogPlus (c * |Y₀ p|)) := by dsimp [K]; ring
        _ ≤ K * (1 + (c * |Y₀ p|) ^ 2 * cesaroLogPlus (c * |Y₀ p|)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK_nn
    · rw [hasCompleteMoment1D_gt_half hgt]
      refine integrable_of_integrable_symmDiff
        (fun _ ↦ sq_nonneg _) (continuous_abs.pow 2).measurable
        (fun x y ↦ by simpa only [Real.rpow_two] using abs_add_rpow_le zero_le_two x y) hX₀_aem
        ((hmk_int.const_mul (c ^ (-2 : ℝ))).mono'
          (((continuous_abs.pow 2).measurable.comp_aemeasurable hY₀_aem).aestronglyMeasurable)
          (.of_forall fun p ↦ ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), momentKernel_gt_half hgt (c * |Y₀ p|),
        Real.rpow_neg hc_pos.le, Real.rpow_two]
      have h1 : |Y₀ p| ^ 2 = (c ^ 2)⁻¹ * (c * |Y₀ p|) ^ 2 := by field_simp [hc_pos.ne']
      rw [h1]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine ⟨hmom, prob_eq_prob_of_tendsto_prob
    (cesaroMean1D_tendsto_prob_of_integrable hα0 hα1
      (integrable_of_hasCompleteMoment1D hα0 hX₀_aem hmom) hident hind)
    fun ε hε ↦ (hconv ε hε).tendsto_atTop_zero⟩

/-- Complete convergence equivalence for one-dimensional $(C, \alpha)$ Cesàro means
($0 < \alpha \le 1$): an i.i.d. sequence $\{X_k,\, k \ge 0\}$ distributed as $X_0$ converges
completely in $(C, \alpha)$ mean to $\mu$ if and only if `HasCompleteMoment1D α P X₀` holds and
$\mathbb{E}[X_0] = \mu$. -/
theorem cesaroMean1D_complete_convergence_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) (μ : ℝ) :
    (∀ ε : ℝ, 0 < ε →
      Summable (fun n : ℕ ↦ P.real {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n - μ|})) ↔
      HasCompleteMoment1D α P X₀ ∧ ∫ ω, X₀ ω ∂P = μ :=
  ⟨hasCompleteMoment1D_and_integral_of_cesaroMean1D_complete_convergence hα0 hα1 hident hind,
   fun ⟨hmom, hmean⟩ ↦ cesaroMean1D_complete_convergence_of_moment hα0 hα1 hident hind hmom hmean⟩

/-! ### 4. Borel–Cantelli Upgrade to Almost-Sure Cesàro Summability -/

private lemma ae_tendsto_of_summable_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ} {μ : ℝ}
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun n : ℕ ↦ P.real {ω | ε < |Z n ω - μ|})) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 μ) := by
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ¬ ∃ᶠ n in atTop, 1 / ((m : ℝ) + 1) < |Z n ω - μ| :=
    ae_all_iff.mpr fun m ↦ ae_not_frequently_of_summable (hsum (1 / ((m : ℝ) + 1)) (by positivity))
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hfreq := hω m; simp only [Filter.frequently_atTop, not_exists, not_forall, not_and] at hfreq
  obtain ⟨N, hN⟩ := hfreq
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    nlinarith
  exact (not_lt.mp (hN n hn)).trans_lt h1

/-- Complete convergence of the $(C, \alpha)$ Cesàro means to $\mu$ on a finite measure space
implies almost sure $(C, \alpha)$-summability to $\mu$ via the first Borel–Cantelli lemma. -/
theorem ae_isCesaroSummable1D_of_complete_convergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α : ℝ} {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hsum : ∀ ε : ℝ, 0 < ε →
      Summable (fun n : ℕ ↦ P.real {ω | ε < |cesaroMean1D α (fun k ↦ X k ω) n - μ|})) :
    ∀ᵐ ω ∂P, IsCesaroSummable1D α (fun k ↦ X k ω) μ := by
  simp_rw [isCesaroSummable1D_iff]
  exact ae_tendsto_of_summable_tail hsum

end Papers.arxiv_0904_0538
