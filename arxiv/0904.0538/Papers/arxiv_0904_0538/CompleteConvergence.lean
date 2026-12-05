module

public import Papers.arxiv_0904_0538.AppendixMoments
public import Papers.arxiv_0904_0538.CesaroMeans
public import Papers.arxiv_0904_0538.WeakLawTrunc

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.HoffmannJorgensen
import PaperLib.Probability.Moments.Rosenthal
import Papers.arxiv_0904_0538.BoxMaximal
import Papers.arxiv_0904_0538.OneDimComplete
import Papers.arxiv_0904_0538.WeakLaw

/-!
# Complete Convergence for Two-Parameter Cesàro Means

Formalization of Section 4 ("Complete convergence", Theorem 4.1, `\label{thmc}`, `main.tex`
lines 563–613) of Allan Gut and Ulrich Stadtmüller, *Cesàro summation for random fields*
(`arXiv:0904.0538v1`), proved under standard Lean axioms:

- **Cofinite truncated mean convergence (`cesaroTruncMean2D_tendsto_cofinite_zero_of_integrable`)**:
  for $0 < \alpha, \beta \le 1$, $\mathbb{E}|X_0| < \infty$, and $\mathbb{E}[X_0] = 0$, the
  weight-adjusted truncated Cesàro means converge to $0$ along `Filter.cofinite` on
  $\mathbb{N} \times \mathbb{N}$.
- **Sufficiency (`cesaroMean2D_complete_convergence_of_moment`)**: for $0 < \alpha \le \beta \le 1$,
  if $\{X_{k,l}\}$ is an i.i.d. random field distributed as $X_0$ satisfying
  `HasCompleteMoment2D α β P X₀` and $\mathbb{E}[X_0] = \mu$, then the $(C, \alpha, \beta)$
  Cesàro means converge completely to $\mu$ along $\mathbb{N} \times \mathbb{N}$.
- **Necessity and equivalence
  (`hasCompleteMoment2D_and_integral_of_cesaroMean2D_complete_convergence`,
  `cesaroMean2D_complete_convergence_iff`)**: conversely, complete convergence of the
  $(C, \alpha, \beta)$ Cesàro means to $\mu$ implies `HasCompleteMoment2D α β P X₀` and
  $\mathbb{E}[X_0] = \mu$ via product-space symmetrization, the two-dimensional Lévy maximal
  inequality, Hoffmann–Jørgensen reverse tail bounds, the Appendix tail-series equivalence
  `(A.6)` (`\label{dreid}`), and the two-parameter Cesàro weak law (`\label{thmprob}`).
- **Borel–Cantelli upgrade (`ae_isCesaroSummable2D_of_complete_convergence`)**: complete
  convergence of $(C, \alpha, \beta)$ Cesàro means on a finite measure space implies almost-sure
  $(C, \alpha, \beta)$-summability.

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroTruncMean2D_tendsto_cofinite_zero_of_integrable`.
* `Papers.«arxiv-0904.0538».cesaroMean2D_complete_convergence_of_moment`,
  `Papers.«arxiv-0904.0538».hasCompleteMoment2D_and_integral_of_cesaroMean2D_complete_convergence`,
  `Papers.«arxiv-0904.0538».cesaroMean2D_complete_convergence_iff`.
* `Papers.«arxiv-0904.0538».ae_isCesaroSummable2D_of_complete_convergence`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 4):
* Theorem 4.1 (`\label{thmc}`, lines 563–613): `cesaroMean2D_complete_convergence_of_moment`,
  `hasCompleteMoment2D_and_integral_of_cesaroMean2D_complete_convergence`,
  `cesaroMean2D_complete_convergence_iff`, `ae_isCesaroSummable2D_of_complete_convergence`.

## Formalization notes

* **Missing normalization factor on $\mu$ in Theorem 4.1 (`\label{thmc}`, line 566,
  `arXiv:0904.0538v1`)**: Line 566 writes
  $\sum_{m\,n} P(|\sum_{k,l=0}^{m,n} A_{m-k}^{\alpha-1} A_{n-l}^{\beta-1} X_{k,l} - \mu| >
  A_m^\alpha A_n^\beta \varepsilon)$, omitting the factor $A_m^\alpha A_n^\beta$ multiplying $\mu$;
  dividing through by $A_m^\alpha A_n^\beta$ gives the normalized Cesàro deviation
  $|cesaroMean2D\,\alpha\,\beta\,X\,m\,n - \mu| > \varepsilon$ formalized here (see
  `Papers/arxiv-0904.0538/ErrataCounterexamples.lean` and
  `Papers/arxiv-0904.0538/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Cofinite Convergence of Truncated 2D Means and Rectangular Indexing Helpers -/

section CofiniteTruncAndHelpers

private lemma tendsto_setIntegral_abs_tail_zero_2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) :
    Tendsto (fun T : ℝ ↦ ∫ ω in {ω | T < |X₀ ω|}, |X₀ ω| ∂P) atTop (𝓝 0) := by
  let Y : Ω → ℝ := hX₀.aestronglyMeasurable.mk X₀
  have hY_meas : Measurable Y := hX₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hY_ae : X₀ =ᵐ[P] Y := hX₀.aestronglyMeasurable.ae_eq_mk
  have hY_int : Integrable Y P := hX₀.congr hY_ae
  have heq : (fun T : ℝ ↦ ∫ ω in {ω | T < |X₀ ω|}, |X₀ ω| ∂P) =
      fun T : ℝ ↦ ∫ ω, ({ω | T < |Y ω|}).indicator (fun ω ↦ |Y ω|) ω ∂P := by
    ext T
    have hs_meas : MeasurableSet {ω | T < |Y ω|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hY_meas)
    rw [integral_indicator hs_meas]
    refine (setIntegral_congr_set (hY_ae.mono fun ω hω ↦ by simp [hω])).trans
      (setIntegral_congr_ae hs_meas ?_)
    filter_upwards [hY_ae] with ω hω _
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

private lemma abs_integral_trunc_le_tail_2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) (hmean : ∫ ω, X₀ ω ∂P = 0) {w M : ℝ} (hw : 0 < w) :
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
  have hneg : ∫ ω, f₁ ω ∂P = -∫ ω, f₂ ω ∂P :=
    eq_neg_of_add_eq_zero_left ((integral_add hf₁_int hf₂_int).symm.trans (by rw [hsum, hmean]))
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

private lemma one_le_cesaroCoeff_of_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    1 ≤ cesaroCoeff α n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cesaroCoeff_succ, le_div_iff₀ (by positivity)]
    have h1 : (n : ℝ) + 1 ≤ α + (n : ℝ) + 1 := by linarith
    nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]

private lemma tendsto_cesaroCoeff_prod_cofinite {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun p : ℕ × ℕ ↦ cesaroCoeff α p.1 * cesaroCoeff β p.2) Filter.cofinite atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (tendsto_atTop.mp (cesaroCoeff_tendsto_atTop hα) (max B 1))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (tendsto_atTop.mp (cesaroCoeff_tendsto_atTop hβ) (max B 1))
  rw [eventually_cofinite]
  refine ((Finset.range N₁ ×ˢ Finset.range N₂).finite_toSet).subset fun p hp ↦ ?_
  simp only [mem_ofPred_eq, not_le, Finset.coe_product, Finset.coe_range, mem_prod,
    Set.mem_Iio] at hp ⊢
  by_contra hnot
  rcases not_and_or.mp hnot with h1 | h2
  · have hge := (le_max_left B 1).trans (hN₁ p.1 (not_lt.mp h1))
    have h1_le := one_le_cesaroCoeff_of_nonneg hβ.le p.2
    have hB_pos : 0 < B := lt_of_le_of_lt
      (mul_nonneg (cesaroCoeff_nonneg (by linarith) p.1) (cesaroCoeff_nonneg (by linarith) p.2)) hp
    have hmul := mul_le_mul hge h1_le zero_le_one (cesaroCoeff_nonneg (by linarith) p.1)
    linarith
  · have hge := (le_max_left B 1).trans (hN₂ p.2 (not_lt.mp h2))
    have h1_le := one_le_cesaroCoeff_of_nonneg hα.le p.1
    have hB_pos : 0 < B := lt_of_le_of_lt
      (mul_nonneg (cesaroCoeff_nonneg (by linarith) p.1) (cesaroCoeff_nonneg (by linarith) p.2)) hp
    have hmul := mul_le_mul h1_le hge (le_of_lt hB_pos) (cesaroCoeff_nonneg (by linarith) p.1)
    linarith

/-- For $0 < \alpha, \beta \le 1$ and an integrable random variable $X_0$ with mean $0$, the
weight-adjusted two-dimensional truncated Cesàro means converge to $0$ along `Filter.cofinite`
on $\mathbb{N} \times \mathbb{N}$. -/
theorem cesaroTruncMean2D_tendsto_cofinite_zero_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) (hmean : ∫ ω, X₀ ω ∂P = 0) :
    Tendsto (fun p : ℕ × ℕ ↦ cesaroTruncMean2D α β P X₀ p.1 p.2) Filter.cofinite (𝓝 0) := by
  let g : ℝ → ℝ := fun T ↦ ∫ ω in {ω | T < |X₀ ω|}, |X₀ ω| ∂P
  have hg_comp : Tendsto (fun p : ℕ × ℕ ↦ g (cesaroCoeff α p.1 * cesaroCoeff β p.2))
      Filter.cofinite (𝓝 0) :=
    (tendsto_setIntegral_abs_tail_zero_2D hX₀).comp (tendsto_cesaroCoeff_prod_cofinite hα0 hβ0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_comp
    (fun _ ↦ abs_nonneg _) fun p ↦ ?_
  let M : ℝ := cesaroCoeff α p.1 * cesaroCoeff β p.2
  have hMp : 0 < M :=
    mul_pos (cesaroCoeff_pos (by linarith) p.1) (cesaroCoeff_pos (by linarith) p.2)
  rw [cesaroTruncMean2D_apply, abs_div, abs_of_pos hMp, div_le_iff₀ hMp]
  calc |∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
        cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) *
          ∫ ω, (if cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * |X₀ ω| ≤ M
            then X₀ ω else 0) ∂P|
      ≤ ∑ k ∈ Finset.range (p.1 + 1), |∑ l ∈ Finset.range (p.2 + 1),
          cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) *
            ∫ ω, (if cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * |X₀ ω| ≤ M
              then X₀ ω else 0) ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
          |cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) *
            ∫ ω, (if cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * |X₀ ω| ≤ M
              then X₀ ω else 0) ∂P| :=
        Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
          (cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l)) * g M := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        let w : ℝ := cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l)
        have hw_pos : 0 < w := mul_pos (cesaroCoeff_pos (by linarith) (p.1 - k))
          (cesaroCoeff_pos (by linarith) (p.2 - l))
        have hw_le1 : w ≤ 1 :=
          (mul_le_mul_of_nonneg_right (cesaroCoeff_sub_one_le_one hα0.le hα1 (p.1 - k))
            (cesaroCoeff_pos (by linarith) (p.2 - l)).le).trans
            (by simpa using cesaroCoeff_sub_one_le_one hβ0.le hβ1 (p.2 - l))
        rw [abs_mul, abs_of_pos hw_pos]
        refine mul_le_mul_of_nonneg_left
          ((abs_integral_trunc_le_tail_2D hX₀ hmean hw_pos).trans ?_) hw_pos.le
        refine setIntegral_mono_set hX₀.abs.integrableOn
          (.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun ω hω ↦ ?_)
        have hM_le : M ≤ M / w := (le_div_iff₀ hw_pos).mpr (mul_le_of_le_one_right hMp.le hw_le1)
        exact hM_le.trans_lt hω
    _ = g M * M := by
        have hsum1 : (∑ k ∈ Finset.range (p.1 + 1), ∑ l ∈ Finset.range (p.2 + 1),
              cesaroCoeff (α - 1) (p.1 - k) * cesaroCoeff (β - 1) (p.2 - l) * g M) =
            (∑ k ∈ Finset.range (p.1 + 1), cesaroCoeff (α - 1) (p.1 - k)) *
              (∑ l ∈ Finset.range (p.2 + 1), cesaroCoeff (β - 1) (p.2 - l)) * g M := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hsum1, sum_range_add_one_cesaroCoeff_sub_one α p.1,
          sum_range_add_one_cesaroCoeff_sub_one β p.2]
        dsimp [M]; ring

private def rectIdx2D (m n : ℕ) (j : Fin ((m + 1) * (n + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm j).1.1, (finProdFinEquiv.symm j).2.1)

private lemma rectIdx2D_injective (m n : ℕ) : Function.Injective (rectIdx2D m n) := fun _ _ h ↦
  finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (congrArg Prod.fst h))
    (Fin.ext (congrArg Prod.snd h)))

private lemma sum_rectIdx2D {M : Type*} [AddCommMonoid M] (m n : ℕ) (g : ℕ × ℕ → M) :
    (∑ j : Fin ((m + 1) * (n + 1)), g (rectIdx2D m n j)) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1), g (k, l) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m + 1) (n := n + 1)), Fintype.sum_prod_type]
  have hinner : ∀ k : Fin (m + 1),
      (∑ l : Fin (n + 1), g (rectIdx2D m n (finProdFinEquiv (k, l)))) =
        ∑ l ∈ Finset.range (n + 1), g (k.1, l) := fun k ↦ by
    simp only [rectIdx2D, Equiv.symm_apply_apply]
    exact (Finset.sum_range fun l ↦ g (k.1, l)).symm
  simp_rw [hinner]
  exact (Finset.sum_range fun k ↦ ∑ l ∈ Finset.range (n + 1), g (k, l)).symm

private lemma eLpNorm_centered_2D_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

end CofiniteTruncAndHelpers

/-! ### 2. Sufficiency of `HasCompleteMoment2D` for Complete Convergence (`\label{thmc}`) -/

section Sufficiency2D

private lemma cesaroMean2D_complete_convergence_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ q, IdentDistrib (X q) X₀ P P)
    (hind : iIndepFun X P) (hmom : HasCompleteMoment2D α β P X₀)
    (hmean : ∫ ω, X₀ ω ∂P = 0) :
    ∀ ε : ℝ, 0 < ε →
      Summable (fun q : ℕ × ℕ ↦
        P.real {ω | ε < |cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2|}) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hα1 : α ≤ 1 := hαβ.trans hβ1
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hX₀_aem : AEMeasurable X₀ P := (hident (0, 0)).aemeasurable_snd
  have hX₀_int : Integrable X₀ P := integrable_of_hasCompleteMoment2D hα0 hX₀_aem hmom
  have hX₀_sq : Integrable (fun ω ↦ |X₀ ω| ^ 2) P :=
    integrable_sq_of_hasCompleteMoment2D hα0 hX₀_aem hmom
  let p : ℝ := max (1 / α) 2 + 1
  have hp2 : 2 ≤ p := by dsimp [p]; linarith [le_max_right (1 / α) 2]
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  let w : ℕ × ℕ → ℕ × ℕ → ℝ := fun q r ↦
    cesaroCoeff (α - 1) (q.1 - r.1) * cesaroCoeff (β - 1) (q.2 - r.2) /
      (cesaroCoeff α q.1 * cesaroCoeff β q.2)
  have hw_pos : ∀ q r, 0 < w q r := fun q r ↦
    div_pos (mul_pos (cesaroCoeff_pos (by linarith) (q.1 - r.1))
      (cesaroCoeff_pos (by linarith) (q.2 - r.2)))
      (mul_pos (cesaroCoeff_pos (by linarith) q.1) (cesaroCoeff_pos (by linarith) q.2))
  let T : ∀ q : ℕ × ℕ, Fin ((q.1 + 1) * (q.2 + 1)) → Ω → ℝ := fun q j ω ↦
    let r := rectIdx2D q.1 q.2 j
    if w q r * |X r ω| ≤ 1 then w q r * X r ω else 0
  let U : ∀ q : ℕ × ℕ, Fin ((q.1 + 1) * (q.2 + 1)) → Ω → ℝ := fun q j ω ↦
    T q j ω - ∫ ω', T q j ω' ∂P
  have hT_meas : ∀ q j, AEMeasurable (T q j) P := fun q j ↦
    (Measurable.ite (measurableSet_le (measurable_const.mul continuous_abs.measurable)
      measurable_const) (measurable_const.mul measurable_id) measurable_const).comp_aemeasurable
      (hident (rectIdx2D q.1 q.2 j)).aemeasurable_fst
  have hT_MemLp : ∀ q j, MemLp (T q j) (ENNReal.ofReal p) P := fun q j ↦
    MemLp.of_bound (hT_meas q j).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [T]; split_ifs with h
      · rwa [abs_mul, abs_of_pos (hw_pos q (rectIdx2D q.1 q.2 j))]
      · simp)
  have hU_MemLp : ∀ q j, MemLp (U q j) (ENNReal.ofReal p) P := fun q j ↦
    (hT_MemLp q j).sub (memLp_const _)
  have hU_indep : ∀ q, iIndepFun (U q) P := fun q ↦
    ((hind.precomp (rectIdx2D_injective q.1 q.2)).comp
      (fun j x ↦
        (if w q (rectIdx2D q.1 q.2 j) * |x| ≤ 1 then w q (rectIdx2D q.1 q.2 j) * x else 0) -
          ∫ ω', T q j ω' ∂P)
      fun j ↦ (Measurable.ite (measurableSet_le (measurable_const.mul continuous_abs.measurable)
        measurable_const) (measurable_const.mul measurable_id) measurable_const).sub
        measurable_const)
  have hU_mean : ∀ q (j : Fin ((q.1 + 1) * (q.2 + 1))), ∫ ω, U q j ω ∂P = 0 := fun q j ↦ by
    simp only [U, integral_sub ((hT_MemLp q j).integrable hp_ge1) (integrable_const _),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      sub_self]
  have hsum_T_mean : ∀ q : ℕ × ℕ, (∑ j : Fin ((q.1 + 1) * (q.2 + 1)), ∫ ω', T q j ω' ∂P) =
      cesaroTruncMean2D α β P X₀ q.1 q.2 := fun q ↦ by
    rw [sum_rectIdx2D q.1 q.2 (fun r ↦
        ∫ ω', (if w q r * |X r ω'| ≤ 1 then w q r * X r ω' else 0) ∂P),
      cesaroTruncMean2D_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hM_pos : 0 < cesaroCoeff α q.1 * cesaroCoeff β q.2 :=
      mul_pos (cesaroCoeff_pos (by linarith) q.1) (cesaroCoeff_pos (by linarith) q.2)
    have hcond : ∀ x : ℝ, (w q (k, l) * |x| ≤ 1) ↔
        cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l) * |x| ≤
          cesaroCoeff α q.1 * cesaroCoeff β q.2 := fun x ↦ by
      dsimp [w]; rw [div_mul_eq_mul_div, div_le_one hM_pos]
    have h1 : (fun ω' ↦ if w q (k, l) * |X (k, l) ω'| ≤ 1 then w q (k, l) * X (k, l) ω' else 0) =
        fun ω' ↦ w q (k, l) *
          (if cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l) * |X (k, l) ω'| ≤
            cesaroCoeff α q.1 * cesaroCoeff β q.2 then X (k, l) ω' else 0) := funext fun ω' ↦ by
      by_cases h : w q (k, l) * |X (k, l) ω'| ≤ 1
      · simp [h, (hcond _).mp h]
      · simp [h, not_le.mpr (lt_of_not_ge fun h' ↦ h ((hcond _).mpr h'))]
    rw [h1, integral_const_mul,
      integral_trunc_ite_congr_identDistrib (hident (k, l))
        (cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l))
        (cesaroCoeff α q.1 * cesaroCoeff β q.2)]
    dsimp [w]; ring
  have hL2_sum : ∑' q : ℕ × ℕ,
      (eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) 2 P) ^ p < ⊤ := by
    let M₂ : ℝ := ∫ ω, |X₀ ω| ^ 2 ∂P
    have h_l2_le : ∀ q : ℕ × ℕ,
        (eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) 2 P) ^ (2 : ℝ) ≤
          ENNReal.ofReal (4 * M₂ * ∑ k ∈ Finset.range (q.1 + 1),
            ∑ l ∈ Finset.range (q.2 + 1), (w q (k, l)) ^ 2) := fun q ↦ by
      rw [(hU_indep q).eLpNorm_sum_two_eq (fun j _ ↦ hU_mean q j)
        (fun j _ ↦ (hU_MemLp q j).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2)),
        ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      have hterm_le : ∀ j : Fin ((q.1 + 1) * (q.2 + 1)), (eLpNorm (U q j) 2 P) ^ (2 : ℝ) ≤
          ENNReal.ofReal (4 * M₂ * (w q (rectIdx2D q.1 q.2 j)) ^ 2) := fun j ↦ by
        have hT2 : MemLp (T q j) 2 P :=
          (hT_MemLp q j).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2)
        have h1 := ENNReal.rpow_le_rpow
          (eLpNorm_centered_2D_le_two_mul (by norm_num : (1 : ℝ≥0∞) ≤ 2) hT2)
          (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          show (2 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 4 by norm_num,
          eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hT2.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
        have hX_id : IdentDistrib (fun ω ↦ |X (rectIdx2D q.1 q.2 j) ω| ^ 2)
            (fun ω ↦ |X₀ ω| ^ 2) P P :=
          (hident (rectIdx2D q.1 q.2 j)).comp (continuous_abs.pow 2).measurable
        have h2 : ∫⁻ ω, ‖T q j ω‖ₑ ^ (2 : ℝ) ∂P ≤
            ENNReal.ofReal (M₂ * (w q (rectIdx2D q.1 q.2 j)) ^ 2) := by
          calc ∫⁻ ω, ‖T q j ω‖ₑ ^ (2 : ℝ) ∂P
              ≤ ∫⁻ ω, ENNReal.ofReal
                  ((w q (rectIdx2D q.1 q.2 j)) ^ 2 * |X (rectIdx2D q.1 q.2 j) ω| ^ 2) ∂P :=
                lintegral_mono fun ω ↦ by
                  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
                    (by norm_num)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  norm_cast; dsimp [T]; split_ifs
                  · rw [abs_mul, abs_of_pos (hw_pos q (rectIdx2D q.1 q.2 j)), mul_pow]
                  · rw [abs_zero, sq, mul_zero]; positivity
            _ = ENNReal.ofReal (M₂ * (w q (rectIdx2D q.1 q.2 j)) ^ 2) := by
                rw [← ofReal_integral_eq_lintegral_ofReal
                  ((hX_id.integrable_iff.mpr hX₀_sq).const_mul _)
                  (.of_forall fun _ ↦ by positivity),
                  integral_const_mul, hX_id.integral_eq, mul_comm]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 bot_le).trans_eq (by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring))
      refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq ?_
      rw [sum_rectIdx2D q.1 q.2 (fun r ↦ ENNReal.ofReal (4 * M₂ * (w q r) ^ 2)),
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
        ENNReal.ofReal_mul (show 0 ≤ 4 * M₂ by positivity), ← Finset.mul_sum]
    have hpow_le : ∀ q : ℕ × ℕ,
        (eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) 2 P) ^ p ≤
          ENNReal.ofReal ((4 * M₂) ^ (p / 2)) *
            ENNReal.ofReal ((∑ k ∈ Finset.range (q.1 + 1),
              ∑ l ∈ Finset.range (q.2 + 1), (w q (k, l)) ^ 2) ^ (p / 2)) := fun q ↦ by
      rw [show (eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) 2 P) ^ p =
        ((eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) 2 P) ^ (2 : ℝ)) ^ (p / 2) by
        rw [← ENNReal.rpow_mul]; congr 1; ring]
      refine (ENNReal.rpow_le_rpow (h_l2_le q) (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)]
    refine lt_of_le_of_lt (tsum_le_tsum hpow_le) ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (cesaro_l2_weight_sum_2D_summable hα0 hαβ hβ1 le_rfl).tsum_ofReal_ne_top.lt_top
  have hLp_sum : ∑' q : ℕ × ℕ, ∑ j : Fin ((q.1 + 1) * (q.2 + 1)),
      (eLpNorm (U q j) (ENNReal.ofReal p) P) ^ p < ⊤ := by
    have hterm_U : ∀ q j, (eLpNorm (U q j) (ENNReal.ofReal p) P) ^ p ≤
        (2 : ℝ≥0∞) ^ p * ∫⁻ ω, (if w q (rectIdx2D q.1 q.2 j) * |X₀ ω| ≤ 1 then
          ENNReal.ofReal ((w q (rectIdx2D q.1 q.2 j) * |X₀ ω|) ^ p) else 0) ∂P := fun q j ↦ by
      have h1 :=
        ENNReal.rpow_le_rpow (eLpNorm_centered_2D_le_two_mul hp_ge1 (hT_MemLp q j)) hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, eLpNorm_eq_eLpNorm' (by simp [hp_pos])
        ENNReal.ofReal_ne_top (hT_meas q j).aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h1
      refine h1.trans_eq ?_; congr 1
      let g : ℝ → ℝ≥0∞ := fun x ↦
        if w q (rectIdx2D q.1 q.2 j) * |x| ≤ 1 then
          ENNReal.ofReal ((w q (rectIdx2D q.1 q.2 j) * |x|) ^ p)
        else 0
      have hg : Measurable g := Measurable.ite
        (measurableSet_le (measurable_const.mul continuous_abs.measurable) measurable_const)
        (ENNReal.measurable_ofReal.comp
          ((measurable_const.mul continuous_abs.measurable).pow_const p))
        measurable_const
      have hg_id : IdentDistrib (fun ω ↦ g (X (rectIdx2D q.1 q.2 j) ω))
          (fun ω ↦ g (X₀ ω)) P P :=
        (hident (rectIdx2D q.1 q.2 j)).comp hg
      rw [← hg_id.lintegral_eq]
      refine lintegral_congr fun ω ↦ ?_; dsimp [g, T]; split_ifs
      · rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (hw_pos q (rectIdx2D q.1 q.2 j)),
          ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (hw_pos q (rectIdx2D q.1 q.2 j)).le (abs_nonneg _)) hp_pos.le]
      · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
    have hae_kl : ∀ q : ℕ × ℕ, ∀ k l, AEMeasurable (fun ω ↦
        if w q (k, l) * |X₀ ω| ≤ 1 then ENNReal.ofReal ((w q (k, l) * |X₀ ω|) ^ p) else 0) P :=
      fun q k l ↦
      (Measurable.ite (measurableSet_le (measurable_const.mul continuous_abs.measurable)
        measurable_const) (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul continuous_abs.measurable).pow_const p))
        measurable_const).comp_aemeasurable hX₀_aem
    obtain ⟨C_lp, hClp_pos, hB_lp⟩ := cesaro_trunc_lp_2D_le_one_add_bound hα0 hαβ hβ1 le_rfl
    have hint_ctw : ∫⁻ ω, ENNReal.ofReal (1 + completeTailWeight α β |X₀ ω|) ∂P < ⊤ :=
      ((integrable_const (1 : ℝ)).add
        ((hasCompleteMoment2D_iff_integrable_completeTailWeight α β P X₀).mp hmom)).lintegral_lt_top
    refine lt_of_le_of_lt (tsum_le_tsum fun q ↦ Finset.sum_le_sum fun j _ ↦ hterm_U q j) ?_
    simp_rw [← Finset.mul_sum, ENNReal.tsum_mul_left, fun q ↦ sum_rectIdx2D q.1 q.2
      (fun r ↦ ∫⁻ ω, (if w q r * |X₀ ω| ≤ 1 then
        ENNReal.ofReal ((w q r * |X₀ ω|) ^ p) else 0) ∂P)]
    have hswap_l : (∑' q : ℕ × ℕ, ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
          ∫⁻ ω, (if w q (k, l) * |X₀ ω| ≤ 1 then
            ENNReal.ofReal ((w q (k, l) * |X₀ ω|) ^ p) else 0) ∂P) =
        ∫⁻ ω, ∑' q : ℕ × ℕ, ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
          (if w q (k, l) * |X₀ ω| ≤ 1 then
            ENNReal.ofReal ((w q (k, l) * |X₀ ω|) ^ p) else 0) ∂P := by
      have h_in : ∀ q k, (∑ l ∈ Finset.range (q.2 + 1),
            ∫⁻ ω, (if w q (k, l) * |X₀ ω| ≤ 1 then
              ENNReal.ofReal ((w q (k, l) * |X₀ ω|) ^ p) else 0) ∂P) =
          ∫⁻ ω, ∑ l ∈ Finset.range (q.2 + 1),
            (if w q (k, l) * |X₀ ω| ≤ 1 then
              ENNReal.ofReal ((w q (k, l) * |X₀ ω|) ^ p) else 0) ∂P := fun q k ↦
        (lintegral_finsetSum' (Finset.range (q.2 + 1)) fun l _ ↦ hae_kl q k l).symm
      simp_rw [h_in]
      have h_out : ∀ q, (∑ k ∈ Finset.range (q.1 + 1),
            ∫⁻ ω, ∑ l ∈ Finset.range (q.2 + 1),
              (if w q (k, l) * |X₀ ω| ≤ 1 then
                ENNReal.ofReal ((w q (k, l) * |X₀ ω|) ^ p) else 0) ∂P) =
          ∫⁻ ω, ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
            (if w q (k, l) * |X₀ ω| ≤ 1 then
              ENNReal.ofReal ((w q (k, l) * |X₀ ω|) ^ p) else 0) ∂P := fun q ↦
        (lintegral_finsetSum' (Finset.range (q.1 + 1)) fun k _ ↦
          Finset.aemeasurable_fun_sum _ fun l _ ↦ hae_kl q k l).symm
      simp_rw [h_out]
      exact (lintegral_tsum fun q ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦
        Finset.aemeasurable_fun_sum _ fun l _ ↦ hae_kl q k l).symm
    rw [hswap_l]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top)
      (lt_of_le_of_lt ((lintegral_mono fun ω ↦ hB_lp |X₀ ω| (abs_nonneg _)).trans_eq (by
        simp_rw [ENNReal.ofReal_mul hClp_pos.le]
        exact lintegral_const_mul' (ENNReal.ofReal C_lp)
          (fun ω ↦ ENNReal.ofReal (1 + completeTailWeight α β |X₀ ω|)) ENNReal.ofReal_ne_top))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_ctw))
  have hros_sum : ∑' q : ℕ × ℕ,
      (eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω)
        (ENNReal.ofReal p) P) ^ p < ⊤ := by
    let C_R : ℝ := rosenthalExplicitConst * rosenthalOrderScale p
    have hC_R : 0 < C_R := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hp2)
    have hros : ∀ q : ℕ × ℕ,
        (eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω)
          (ENNReal.ofReal p) P) ^ p ≤ ENNReal.ofReal (C_R ^ p) *
          ((eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) 2 P) ^ p +
            ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), (eLpNorm (U q j) (ENNReal.ofReal p) P) ^ p) :=
      fun q ↦ by
      let A := eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) 2 P
      let B := (∑ j : Fin ((q.1 + 1) * (q.2 + 1)),
        (eLpNorm (U q j) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)
      have hB : B ^ p = ∑ j : Fin ((q.1 + 1) * (q.2 + 1)),
          (eLpNorm (U q j) (ENNReal.ofReal p) P) ^ p := by
        dsimp [B]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      have hros_raw : eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal C_R * max A B :=
        eLpNorm_sum_le_explicit_rosenthal hp2 (hU_indep q)
          (fun j _ ↦ hU_mean q j) fun j _ ↦ hU_MemLp q j
      have h1 := ENNReal.rpow_le_rpow hros_raw hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hC_R.le hp_pos.le] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
      rcases le_total A B with h | h
      · rw [max_eq_right h, hB]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add
    refine lt_of_le_of_lt (tsum_le_tsum hros) ?_
    rw [ENNReal.tsum_mul_left, CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hL2_sum, hLp_sum⟩)
  have htail_sum : ∑' q : ℕ × ℕ,
      ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), P {ω | 1 < w q (rectIdx2D q.1 q.2 j) *
        |X (rectIdx2D q.1 q.2 j) ω|} < ⊤ := by
    have hsum_real := (summable_cesaro_field_tail_2D_iff_hasCompleteMoment2D
      hα0 hαβ hβ1 zero_lt_one hident).mpr hmom
    have heq_q : ∀ q : ℕ × ℕ,
        (∑ j : Fin ((q.1 + 1) * (q.2 + 1)),
          P {ω | 1 < w q (rectIdx2D q.1 q.2 j) * |X (rectIdx2D q.1 q.2 j) ω|}) =
        ENNReal.ofReal (∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
          P.real {ω | cesaroCoeff α q.1 * cesaroCoeff β q.2 * 1 <
            cesaroCoeff (α - 1) (q.1 - k) * cesaroCoeff (β - 1) (q.2 - l) * |X (k, l) ω|}) :=
      fun q ↦ by
      rw [sum_rectIdx2D q.1 q.2 (fun r ↦ P {ω | 1 < w q r * |X r ω|})]
      simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        measureReal_nonneg]
      simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ofReal_measureReal]
      refine measure_congr (.of_forall fun ω ↦ ?_)
      have hM_pos : 0 < cesaroCoeff α q.1 * cesaroCoeff β q.2 :=
        mul_pos (cesaroCoeff_pos (by linarith) q.1) (cesaroCoeff_pos (by linarith) q.2)
      simp only [mem_ofPred_eq, w]; rw [mul_one, div_mul_eq_mul_div, one_lt_div hM_pos]
    simp_rw [heq_q]
    exact hsum_real.tsum_ofReal_ne_top.lt_top
  intro ε hε
  have hfin_trunc : {q : ℕ × ℕ |
      ¬ |cesaroTruncMean2D α β P X₀ q.1 q.2| ≤ ε / 2}.Finite := by
    have hev := (cesaroTruncMean2D_tendsto_cofinite_zero_of_integrable
      hα0 hα1 hβ0 hβ1 hX₀_int hmean).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
    rw [eventually_cofinite] at hev
    refine hev.subset fun q hq ↦ ?_
    simp only [mem_ofPred_eq] at hq
    simp only [mem_ofPred_eq, Real.dist_eq, sub_zero]
    exact not_lt.mpr (not_le.mp hq).le
  rw [← tsum_measure_ne_top_iff_summable_measureReal]
  refine ne_of_lt ?_
  have hsplit : ∀ q : ℕ × ℕ, P {ω | ε < |cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2|} ≤
      (if q ∈ hfin_trunc.toFinset then 1 else 0) +
        ((∑ j : Fin ((q.1 + 1) * (q.2 + 1)),
            P {ω | 1 < w q (rectIdx2D q.1 q.2 j) * |X (rectIdx2D q.1 q.2 j) ω|}) +
          ENNReal.ofReal ((ε / 2) ^ (-p)) *
            (eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω)
              (ENNReal.ofReal p) P) ^ p) := fun q ↦ by
    by_cases hq : q ∈ hfin_trunc.toFinset
    · simp only [hq, ↓reduceIte]; exact prob_le_one.trans le_self_add
    · have htrunc : |cesaroTruncMean2D α β P X₀ q.1 q.2| ≤ ε / 2 := by
        by_contra hnot
        exact hq (hfin_trunc.mem_toFinset.mpr hnot)
      have hcov : {ω | ε < |cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2|} ⊆
          (⋃ j : Fin ((q.1 + 1) * (q.2 + 1)),
            {ω | 1 < w q (rectIdx2D q.1 q.2 j) * |X (rectIdx2D q.1 q.2 j) ω|}) ∪
            {ω | ENNReal.ofReal (ε / 2) ≤
              ‖∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω‖ₑ} := fun ω hω ↦ by
        by_cases hex : ∃ j : Fin ((q.1 + 1) * (q.2 + 1)),
            1 < w q (rectIdx2D q.1 q.2 j) * |X (rectIdx2D q.1 q.2 j) ω|
        · exact Or.inl (mem_iUnion.mpr hex)
        · refine Or.inr ?_; push Not at hex
          have hcm : cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2 =
              ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), T q j ω := by
            rw [cesaroMean2D_def, Finset.sum_div,
              sum_rectIdx2D q.1 q.2 (fun r ↦ if w q r * |X r ω| ≤ 1 then w q r * X r ω else 0)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hk_lt : k < q.1 + 1 := Finset.mem_range.mp ‹_›
            have hl_lt : l < q.2 + 1 := Finset.mem_range.mp ‹_›
            have hex_kl := hex (finProdFinEquiv (⟨k, hk_lt⟩, ⟨l, hl_lt⟩))
            simp only [rectIdx2D, Equiv.symm_apply_apply] at hex_kl
            simp only [hex_kl, ↓reduceIte]
            dsimp [w]; ring
          have hge : ε / 2 ≤ |∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω| := by
            have hdiff : (∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) =
                cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2 -
                  cesaroTruncMean2D α β P X₀ q.1 q.2 := by
              simp only [U, Finset.sum_sub_distrib, hsum_T_mean, hcm]
            rw [hdiff]
            have htri := abs_add_le
              (cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2 - cesaroTruncMean2D α β P X₀ q.1 q.2)
              (cesaroTruncMean2D α β P X₀ q.1 q.2)
            rw [sub_add_cancel] at htri; linarith [mem_ofPred.mp hω]
          simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] using hge
      have hmarkov : P {ω | ENNReal.ofReal (ε / 2) ≤
            ‖∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω‖ₑ} ≤
          ENNReal.ofReal ((ε / 2) ^ (-p)) *
            (eLpNorm (fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω)
              (ENNReal.ofReal p) P) ^ p := by
        have hm := mul_meas_ge_le_pow_eLpNorm' (p := ENNReal.ofReal p) P
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
          (f := fun ω ↦ ∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω) (ENNReal.ofReal (ε / 2))
        rw [ENNReal.toReal_ofReal hp_pos.le] at hm
        calc P {ω | ENNReal.ofReal (ε / 2) ≤ ‖∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω‖ₑ}
            = ENNReal.ofReal ((ε / 2) ^ (-p)) * (ENNReal.ofReal ((ε / 2) ^ p) *
                P {ω | ENNReal.ofReal (ε / 2) ≤
                  ‖∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω‖ₑ}) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                Real.rpow_neg (half_pos hε).le,
                inv_mul_cancel₀ (Real.rpow_pos_of_pos (half_pos hε) p).ne',
                ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal ((ε / 2) ^ (-p)) * (ENNReal.ofReal (ε / 2) ^ p *
                P {ω | ENNReal.ofReal (ε / 2) ≤
                  ‖∑ j : Fin ((q.1 + 1) * (q.2 + 1)), U q j ω‖ₑ}) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (half_pos hε).le hp_pos.le]
          _ ≤ _ := mul_le_mul_of_nonneg_left hm bot_le
      have hiu : P (⋃ j : Fin ((q.1 + 1) * (q.2 + 1)),
            {ω | 1 < w q (rectIdx2D q.1 q.2 j) * |X (rectIdx2D q.1 q.2 j) ω|}) ≤
          ∑ j : Fin ((q.1 + 1) * (q.2 + 1)),
            P {ω | 1 < w q (rectIdx2D q.1 q.2 j) * |X (rectIdx2D q.1 q.2 j) ω|} :=
        (measure_iUnion_le _).trans_eq (tsum_fintype _)
      exact ((measure_mono hcov).trans (measure_union_le _ _)).trans
        ((add_le_add hiu hmarkov).trans le_add_self)
  refine lt_of_le_of_lt (tsum_le_tsum hsplit) ?_
  rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
    CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_left]
  have hF_lt : (∑' q : ℕ × ℕ, if q ∈ hfin_trunc.toFinset then (1 : ℝ≥0∞) else 0) < ⊤ := by
    rw [tsum_eq_sum (s := hfin_trunc.toFinset) (fun q hq ↦ ite_eq_right fun h ↦ absurd h hq)]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by split_ifs; simp
  exact ENNReal.add_lt_top.mpr ⟨hF_lt, ENNReal.add_lt_top.mpr
    ⟨htail_sum, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hros_sum⟩⟩

/-- **Theorem 4.1 (`\label{thmc}`, sufficiency)**: for $0 < \alpha \le \beta \le 1$, if
$\{X_{k,l},\, k, l \ge 0\}$ are mutually independent copies of $X_0$ satisfying
`HasCompleteMoment2D α β P X₀` and $\mathbb{E}[X_0] = \mu$, then the $(C, \alpha, \beta)$
Cesàro means converge completely to $\mu$ along $\mathbb{N} \times \mathbb{N}$. -/
theorem cesaroMean2D_complete_convergence_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ q, IdentDistrib (X q) X₀ P P)
    (hind : iIndepFun X P) (hmom : HasCompleteMoment2D α β P X₀)
    {μ : ℝ} (hmean : ∫ ω, X₀ ω ∂P = μ) :
    ∀ ε : ℝ, 0 < ε →
      Summable (fun q : ℕ × ℕ ↦
        P.real {ω | ε < |cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2 - μ|}) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident (0, 0)).aemeasurable_snd
  have hX₀_int : Integrable X₀ P := integrable_of_hasCompleteMoment2D hα0 hX₀_aem hmom
  let Y : ℕ × ℕ → Ω → ℝ := fun q ω ↦ X q ω - μ
  let Y₀ : Ω → ℝ := fun ω ↦ X₀ ω - μ
  have hY_ident : ∀ q, IdentDistrib (Y q) Y₀ P P := fun q ↦
    (hident q).comp (measurable_id.sub measurable_const)
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub measurable_const
  have hres := cesaroMean2D_complete_convergence_zero hα0 hαβ hβ1 hY_ident hY_ind
    (hasCompleteMoment2D_sub_const hα0 hX₀_aem hmom μ) (by
      dsimp only [Y₀]
      rw [integral_sub hX₀_int (integrable_const μ), hmean, integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_self])
  intro ε hε
  refine (hres ε hε).congr fun q ↦ congrArg (fun S ↦ P.real S) (by
    ext ω; simp only [mem_ofPred_eq, Y]
    rw [cesaroMean2D_sub α β (fun r ↦ X r ω) (fun _ ↦ μ) q.1 q.2,
      cesaroMean2D_const (by linarith) (by linarith)])

end Sufficiency2D

/-! ### 3. Necessity of `HasCompleteMoment2D` and Full Equivalence (`\label{thmc}`) -/

section Necessity2D

private lemma box_entry_abs_le_four_mul_sup_boxPartialSum {m n : ℕ}
    (z : Fin (m + 1) → Fin (n + 1) → ℝ) (k₀ : Fin (m + 1)) (l₀ : Fin (n + 1)) :
    |z k₀ l₀| ≤ 4 * (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).sup'
      Finset.univ_nonempty fun μν ↦
        |∑ k : Fin (m + 1) with k.1 ≤ μν.1.1, ∑ l : Fin (n + 1) with l.1 ≤ μν.2.1, z k l| := by
  let S : Fin (m + 1) → Fin (n + 1) → ℝ := fun μ ν ↦
    ∑ k : Fin (m + 1) with k.1 ≤ μ.1, ∑ l : Fin (n + 1) with l.1 ≤ ν.1, z k l
  let M : ℝ := (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).sup'
    Finset.univ_nonempty fun μν ↦ |S μν.1 μν.2|
  change |z k₀ l₀| ≤ 4 * M
  have hS_le : ∀ μ ν, |S μ ν| ≤ M := fun μ ν ↦
    Finset.le_sup' (fun μν : Fin (m + 1) × Fin (n + 1) ↦ |S μν.1 μν.2|) (Finset.mem_univ (μ, ν))
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hS_le k₀ l₀)
  have h1D_row : ∀ μ : Fin (m + 1),
      (∑ l : Fin (n + 1) with l.1 ≤ l₀.1, z μ l) -
        (∑ l : Fin (n + 1) with l.1 < l₀.1, z μ l) = z μ l₀ := fun μ ↦ by
    have hsplit : (Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 ≤ l₀.1) =
        insert l₀ (Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 < l₀.1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_sub_cancel_right]
  have hcol_diff : S k₀ l₀ - (∑ k : Fin (m + 1) with k.1 ≤ k₀.1,
      ∑ l : Fin (n + 1) with l.1 < l₀.1, z k l) =
      ∑ k : Fin (m + 1) with k.1 ≤ k₀.1, z k l₀ := by
    dsimp [S]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ h1D_row k
  have hrow_diff : (∑ k : Fin (m + 1) with k.1 ≤ k₀.1, z k l₀) -
      (∑ k : Fin (m + 1) with k.1 < k₀.1, z k l₀) = z k₀ l₀ := by
    have hsplit : (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ k₀.1) =
        insert k₀ (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 < k₀.1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_sub_cancel_right]
  rcases Nat.eq_zero_or_pos k₀.1 with hk0 | hkpos <;>
    rcases Nat.eq_zero_or_pos l₀.1 with hl0 | hlpos
  · have hlt_k : (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 < k₀.1) = ∅ := by
      ext k; simp [hk0]
    have hlt_l : (Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 < l₀.1) = ∅ := by
      ext l; simp [hl0]
    have hz : z k₀ l₀ = S k₀ l₀ := by
      rw [← hrow_diff, hlt_k, Finset.sum_empty, sub_zero, ← hcol_diff, hlt_l]
      simp
    rw [hz]; linarith [hS_le k₀ l₀]
  · let l' : Fin (n + 1) := ⟨l₀.1 - 1, by omega⟩
    have hlt_k : (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 < k₀.1) = ∅ := by
      ext k; simp [hk0]
    have hlt_l : (Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 < l₀.1) =
        Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 ≤ l'.1 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, l']; omega
    have hz : z k₀ l₀ = S k₀ l₀ - S k₀ l' := by
      rw [← hrow_diff, hlt_k, Finset.sum_empty, sub_zero, ← hcol_diff, hlt_l]
    have h2 := abs_sub_le (S k₀ l₀) 0 (S k₀ l')
    simp only [sub_zero, zero_sub, abs_neg] at h2
    rw [hz]; linarith [hS_le k₀ l₀, hS_le k₀ l']
  · let k' : Fin (m + 1) := ⟨k₀.1 - 1, by omega⟩
    have hlt_l : (Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 < l₀.1) = ∅ := by
      ext l; simp [hl0]
    have hlt_k : (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 < k₀.1) =
        Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ k'.1 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k']; omega
    have hle_l : (Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 ≤ l₀.1) = {l₀} := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hz : z k₀ l₀ = S k₀ l₀ - S k' l₀ := by
      rw [← hrow_diff, ← hcol_diff, hlt_l]
      simp only [Finset.sum_empty, Finset.sum_const_zero, sub_zero, hlt_k, S, hle_l,
        Finset.sum_singleton]
    have h2 := abs_sub_le (S k₀ l₀) 0 (S k' l₀)
    simp only [sub_zero, zero_sub, abs_neg] at h2
    rw [hz]; linarith [hS_le k₀ l₀, hS_le k' l₀]
  · let k' : Fin (m + 1) := ⟨k₀.1 - 1, by omega⟩
    let l' : Fin (n + 1) := ⟨l₀.1 - 1, by omega⟩
    have hlt_k : (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 < k₀.1) =
        Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ k'.1 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k']; omega
    have hlt_l : (Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 < l₀.1) =
        Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 ≤ l'.1 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, l']; omega
    have hz : z k₀ l₀ = (S k₀ l₀ - S k₀ l') - (S k' l₀ - S k' l') := by
      rw [← hrow_diff, ← hcol_diff, hlt_l, hlt_k]
      congr 1; dsimp [S]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← hlt_l, h1D_row k]
    rw [hz]
    have h1 := abs_sub_le (S k₀ l₀ - S k₀ l') 0 (S k' l₀ - S k' l')
    have h2 := abs_sub_le (S k₀ l₀) 0 (S k₀ l')
    have h3 := abs_sub_le (S k' l₀) 0 (S k' l')
    simp only [sub_zero, zero_sub, abs_neg] at h1 h2 h3
    linarith [hS_le k₀ l₀, hS_le k₀ l', hS_le k' l₀, hS_le k' l']

/-- **Theorem 4.1 (`\label{thmc}`, necessity)**: for $0 < \alpha \le \beta \le 1$, complete
convergence of the $(C, \alpha, \beta)$ Cesàro means of an i.i.d. random field $\{X_{k,l}\}$
to $\mu$ implies `HasCompleteMoment2D α β P X₀` and $\mathbb{E}[X_0] = \mu$. -/
theorem hasCompleteMoment2D_and_integral_of_cesaroMean2D_complete_convergence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    (hβ1 : β ≤ 1) {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ q, IdentDistrib (X q) X₀ P P) (hind : iIndepFun X P) {μ : ℝ}
    (hconv : ∀ ε : ℝ, 0 < ε →
      Summable (fun q : ℕ × ℕ ↦
        P.real {ω | ε < |cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2 - μ|})) :
    HasCompleteMoment2D α β P X₀ ∧ ∫ ω, X₀ ω ∂P = μ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hα1 : α ≤ 1 := hαβ.trans hβ1
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hX₀_aem : AEMeasurable X₀ P := (hident (0, 0)).aemeasurable_snd
  have hX_aem : ∀ q, AEMeasurable (X q) P := fun q ↦ (hident q).aemeasurable_fst
  let Y : ℕ × ℕ → Ω × Ω → ℝ := symmDiff X
  let Y₀ : Ω × Ω → ℝ := fun p ↦ X₀ p.1 - X₀ p.2
  have hY₀_aem : AEMeasurable Y₀ (P.prod P) :=
    (hX₀_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hX₀_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hY_ident : ∀ q, IdentDistrib (Y q) Y₀ (P.prod P) (P.prod P) :=
    identDistrib_symmDiff_copy hX₀_aem hident
  have hY_indep : iIndepFun Y (P.prod P) := iIndepFun_symmDiff hX_aem hind
  have hY_symm : ∀ q, (P.prod P).map (Y q) = (P.prod P).map (-Y q) := map_neg_symmDiff hX_aem
  have hY_conv : Summable (fun q : ℕ × ℕ ↦
      (P.prod P).real {p : Ω × Ω | 1 < |cesaroMean2D α β (fun r ↦ Y r p) q.1 q.2|}) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun q ↦ ?_)
      ((hconv (1 / 2) (by norm_num)).mul_left 2)
    let A : Set Ω := {ω | 1 / 2 < |cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2 - μ|}
    have hcov : {p : Ω × Ω | 1 < |cesaroMean2D α β (fun r ↦ Y r p) q.1 q.2|} ⊆
        (A ×ˢ univ) ∪ (univ ×ˢ A) := fun ⟨ω₁, ω₂⟩ hp ↦ by
      by_contra hnot
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, A, mem_ofPred_eq] at hnot
      push Not at hnot
      have heq : cesaroMean2D α β (fun r ↦ Y r (ω₁, ω₂)) q.1 q.2 =
          (cesaroMean2D α β (fun r ↦ X r ω₁) q.1 q.2 - μ) -
            (cesaroMean2D α β (fun r ↦ X r ω₂) q.1 q.2 - μ) := by
        dsimp [Y]; simp only [symmDiff_apply]; rw [cesaroMean2D_sub]; ring
      have htri := abs_sub (cesaroMean2D α β (fun r ↦ X r ω₁) q.1 q.2 - μ)
        (cesaroMean2D α β (fun r ↦ X r ω₂) q.1 q.2 - μ)
      rw [← heq] at htri; linarith [mem_ofPred.mp hp]
    calc (P.prod P).real {p | 1 < |cesaroMean2D α β (fun r ↦ Y r p) q.1 q.2|}
        ≤ (P.prod P).real ((A ×ˢ univ) ∪ (univ ×ˢ A)) := measureReal_mono hcov
      _ ≤ (P.prod P).real (A ×ˢ univ) + (P.prod P).real (univ ×ˢ A) := measureReal_union_le _ _
      _ = 2 * P.real A := by
          simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one, one_mul, two_mul]
  let w : ℕ × ℕ → ℕ × ℕ → ℝ := fun q r ↦
    cesaroCoeff (α - 1) (q.1 - r.1) * cesaroCoeff (β - 1) (q.2 - r.2) /
      (cesaroCoeff α q.1 * cesaroCoeff β q.2)
  have hfin_large : {q : ℕ × ℕ |
      ¬ (P.prod P).real {p | 1 < |cesaroMean2D α β (fun r ↦ Y r p) q.1 q.2|} < 1 / 8}.Finite := by
    have hev := hY_conv.tendsto_cofinite_zero.eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8))
    rw [eventually_cofinite] at hev
    refine hev.subset fun q hq ↦ ?_
    simp only [mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg measureReal_nonneg] at hq ⊢
    exact hq
  have hsum_w : Summable (fun q : ℕ × ℕ ↦
      ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
        (P.prod P).real {p : Ω × Ω | 4 < w q (k, l) * |Y₀ p|}) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (fun q ↦ ?_) ((hY_conv.mul_left 8).add
        (summable_of_ne_finset_zero (s := hfin_large.toFinset)
          (f := fun q ↦ if q ∈ hfin_large.toFinset then
            ((q.1 + 1 : ℝ) * (q.2 + 1 : ℝ)) else 0)
          fun q hq ↦ ite_eq_right fun h ↦ absurd h hq))
    by_cases hq : q ∈ hfin_large.toFinset
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      simp only [hq, ↓reduceIte]
      calc (∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
            (P.prod P).real {p | 4 < w q (k, l) * |Y₀ p|})
          ≤ ∑ _k ∈ Finset.range (q.1 + 1), ∑ _l ∈ Finset.range (q.2 + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
        _ = (q.1 + 1 : ℝ) * (q.2 + 1 : ℝ) := by simp; ring
    · refine le_add_of_le_of_nonneg ?_ (by split_ifs; positivity)
      have hsmall : (P.prod P).real
          {p | 1 < |cesaroMean2D α β (fun r ↦ Y r p) q.1 q.2|} < 1 / 8 := by
        by_contra hnot
        exact hq (hfin_large.mem_toFinset.mpr hnot)
      let Z : Fin (q.1 + 1) → Fin (q.2 + 1) → Ω × Ω → ℝ :=
        fun k l p ↦ w q (k.1, l.1) * Y (k.1, l.1) p
      have hZ_meas : ∀ k l, AEMeasurable (Z k l) (P.prod P) := fun k l ↦
        (aemeasurable_symmDiff (hX_aem (k.1, l.1))).const_mul _
      have hZ_indep : iIndepFun (Function.uncurry Z) (P.prod P) :=
        (hY_indep.precomp (g := fun kl : Fin (q.1 + 1) × Fin (q.2 + 1) ↦ (kl.1.1, kl.2.1))
          (fun a b h ↦ Prod.ext (Fin.ext (congrArg Prod.fst h))
            (Fin.ext (congrArg Prod.snd h)))).comp
          (fun kl x ↦ w q (kl.1.1, kl.2.1) * x) fun _ ↦ measurable_const.mul measurable_id
      have hZ_symm : ∀ k l, (P.prod P).map (Z k l) = (P.prod P).map (-Z k l) := fun k l ↦ by
        have hm_mul : Measurable (fun x : ℝ ↦ w q (k.1, l.1) * x) :=
          measurable_const.mul measurable_id
        have hneg : (fun p ↦ -(Z k l p)) = (fun x ↦ w q (k.1, l.1) * x) ∘ (-Y (k.1, l.1)) :=
          funext fun p ↦ by simp [Z]
        rw [show Z k l = (fun x ↦ w q (k.1, l.1) * x) ∘ Y (k.1, l.1) from rfl,
          ← AEMeasurable.map_map_of_aemeasurable hm_mul.aemeasurable
            (hY_ident (k.1, l.1)).aemeasurable_fst,
          hY_symm (k.1, l.1), AEMeasurable.map_map_of_aemeasurable hm_mul.aemeasurable
            (hY_ident (k.1, l.1)).aemeasurable_fst.neg, ← hneg]
        rfl
      have hlevy := measureReal_maxBoxPartialSum_gt_le_four_mul hZ_meas hZ_indep hZ_symm 1
      let Z_fin : Fin ((q.1 + 1) * (q.2 + 1)) → Ω × Ω → ℝ :=
        fun j p ↦ Z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 p
      have hZ_fin_meas : ∀ j, AEMeasurable (Z_fin j) (P.prod P) := fun j ↦
        hZ_meas (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
      have hZ_fin_indep : iIndepFun Z_fin (P.prod P) :=
        hZ_indep.precomp finProdFinEquiv.symm.injective
      have hlow := half_min_sum_le_measureReal_maxSingleNorm_gt hZ_fin_meas hZ_fin_indep 4
      have hsum_Z : ∀ p, (∑ k : Fin (q.1 + 1), ∑ l : Fin (q.2 + 1), Z k l p) =
          cesaroMean2D α β (fun r ↦ Y r p) q.1 q.2 := fun p ↦ by
        simp only [Z, w]; rw [cesaroMean2D_def, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hmax_le : (P.prod P).real {p | 4 < maxSingleNorm Z_fin p} ≤
          (P.prod P).real {p | 1 < (Finset.univ :
            Finset (Fin (q.1 + 1) × Fin (q.2 + 1))).sup' Finset.univ_nonempty fun μν ↦
              |∑ k : Fin (q.1 + 1) with k.1 ≤ μν.1.1,
                ∑ l : Fin (q.2 + 1) with l.1 ≤ μν.2.1, Z k l p|} := by
        refine measureReal_mono fun p hp ↦ ?_
        simp only [mem_ofPred_eq, lt_maxSingleNorm_iff (by norm_num : (0 : ℝ) ≤ 4),
          Real.norm_eq_abs, Z_fin] at hp ⊢
        obtain ⟨j, hj⟩ := hp
        let k₀ := (finProdFinEquiv.symm j).1
        let l₀ := (finProdFinEquiv.symm j).2
        have hbox := box_entry_abs_le_four_mul_sup_boxPartialSum (fun k l ↦ Z k l p) k₀ l₀
        have hlt1 : 1 < (Finset.univ : Finset (Fin (q.1 + 1) × Fin (q.2 + 1))).sup'
            Finset.univ_nonempty fun μν ↦
              |∑ k : Fin (q.1 + 1) with k.1 ≤ μν.1.1,
                ∑ l : Fin (q.2 + 1) with l.1 ≤ μν.2.1, Z k l p| := by
          have hj' : 4 < |Z k₀ l₀ p| := hj
          linarith
        simpa [Finset.lt_sup'_iff] using hlt1
      have hnorm_eq : ∀ kl : Fin (q.1 + 1) × Fin (q.2 + 1),
          (P.prod P).real {p | 4 < ‖Z kl.1 kl.2 p‖} =
            (P.prod P).real {p | 4 < w q (kl.1.1, kl.2.1) * |Y₀ p|} := fun kl ↦ by
        have hw_nn : 0 ≤ w q (kl.1.1, kl.2.1) := div_nonneg
          (mul_nonneg (cesaroCoeff_nonneg (by linarith) _) (cesaroCoeff_nonneg (by linarith) _))
          (mul_nonneg (cesaroCoeff_nonneg (by linarith) _) (cesaroCoeff_nonneg (by linarith) _))
        have hm_set : MeasurableSet {x : ℝ | 4 < w q (kl.1.1, kl.2.1) * |x|} :=
          measurableSet_lt measurable_const (measurable_const.mul continuous_abs.measurable)
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, Z, measureReal_def] using
          congrArg ENNReal.toReal ((hY_ident (kl.1.1, kl.2.1)).measure_mem_eq hm_set)
      simp only [hsum_Z] at hlevy
      have hsum_eq : (∑ j : Fin ((q.1 + 1) * (q.2 + 1)),
            (P.prod P).real {p | 4 < ‖Z_fin j p‖}) =
          ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
            (P.prod P).real {p | 4 < w q (k, l) * |Y₀ p|} := by
        rw [← Equiv.sum_comp (finProdFinEquiv (m := q.1 + 1) (n := q.2 + 1)),
          Fintype.sum_prod_type]
        simp_rw [Z_fin, Equiv.symm_apply_apply]
        have hpair : ∀ (x : Fin (q.1 + 1)) (y : Fin (q.2 + 1)),
            (P.prod P).real {p | 4 < ‖Z x y p‖} =
              (P.prod P).real {p | 4 < w q (x.1, y.1) * |Y₀ p|} := fun x y ↦ hnorm_eq (x, y)
        simp_rw [hpair]
        rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ ∑ x_1 : Fin (q.2 + 1),
          (P.prod P).real {p | 4 < w q (k, x_1.1) * |Y₀ p|})]
        exact Finset.sum_congr rfl fun k _ ↦ Fin.sum_univ_eq_sum_range
          (f := fun l ↦ (P.prod P).real {p | 4 < w q (k, l) * |Y₀ p|}) (q.2 + 1)
      rw [hsum_eq] at hlow
      have htot := hlow.trans (hmax_le.trans hlevy)
      have hS_lt : ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
          (P.prod P).real {p | 4 < w q (k, l) * |Y₀ p|} < 1 := by
        by_contra hge
        rw [min_eq_right (not_lt.mp hge)] at htot
        have hP_val : (P.prod P).real
            {ω | 1 < |cesaroMean2D α β (fun r ↦ Y r ω) q.1 q.2|} < 1 / 8 := hsmall
        linarith
      rw [min_eq_left hS_lt.le] at htot
      linarith
  have htail_ces : Summable (fun q : ℕ × ℕ ↦
      ∑ k ∈ Finset.range (q.1 + 1), ∑ l ∈ Finset.range (q.2 + 1),
        (P.prod P).real {p : Ω × Ω | cesaroCoeff α q.1 * cesaroCoeff β q.2 * 4 <
          cesaroCoeff (α - 1) k * cesaroCoeff (β - 1) l * |Y₀ p|}) := by
    refine hsum_w.congr fun q ↦ ?_
    have hback := sum_measureReal_cesaro_backward_eq
      (fun _ : ℕ × ℕ ↦ IdentDistrib.refl hY₀_aem) α β
      (cesaroCoeff α q.1 * cesaroCoeff β q.2 * 4) q.1 q.2
    rw [← hback]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    refine measureReal_congr (.of_forall fun p ↦ ?_)
    have hM_pos : 0 < cesaroCoeff α q.1 * cesaroCoeff β q.2 :=
      mul_pos (cesaroCoeff_pos (by linarith) q.1) (cesaroCoeff_pos (by linarith) q.2)
    simp only [mem_ofPred_eq, w]; rw [div_mul_eq_mul_div, lt_div_iff₀ hM_pos, mul_comm 4]
  have hY₀_mom : HasCompleteMoment2D α β (P.prod P) Y₀ :=
    (summable_cesaro_tail_2D_iff_hasCompleteMoment2D hα0 hαβ hβ1
      (by norm_num : (0 : ℝ) < 4) hY₀_aem).mp htail_ces
  have hX₀_mom : HasCompleteMoment2D α β P X₀ :=
    hasCompleteMoment2D_of_symmDiff hα0 (X := fun _ : Unit ↦ X₀) (i₀ := ()) hX₀_aem
      (by simpa [Y₀, symmDiff_apply] using hY₀_mom)
  refine ⟨hX₀_mom, prob_eq_prob_of_tendsto_prob
    (fun ε hε ↦ (cesaroMean2D_tendsto_prob_of_integrable hα0 hα1 hβ0 hβ1
      (integrable_of_hasCompleteMoment2D hα0 hX₀_aem hX₀_mom) hident hind ε hε).comp
      ((tendsto_id.prodMk tendsto_id).mono_right (by rw [Filter.prod_atTop_atTop_eq])))
    fun ε hε ↦ ((hconv ε hε).comp_injective fun _ _ h ↦ (Prod.mk.inj h).1).tendsto_atTop_zero⟩

/-- **Theorem 4.1 (`\label{thmc}`, full equivalence)**: for $0 < \alpha \le \beta \le 1$, an i.i.d.
random field $\{X_{k,l},\, k, l \ge 0\}$ distributed as $X_0$ converges completely in
$(C, \alpha, \beta)$ mean to $\mu$ if and only if `HasCompleteMoment2D α β P X₀` holds and
$\mathbb{E}[X_0] = \mu$. -/
theorem cesaroMean2D_complete_convergence_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ q, IdentDistrib (X q) X₀ P P)
    (hind : iIndepFun X P) (μ : ℝ) :
    (∀ ε : ℝ, 0 < ε →
      Summable (fun q : ℕ × ℕ ↦
        P.real {ω | ε < |cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2 - μ|})) ↔
      HasCompleteMoment2D α β P X₀ ∧ ∫ ω, X₀ ω ∂P = μ :=
  ⟨hasCompleteMoment2D_and_integral_of_cesaroMean2D_complete_convergence hα0 hαβ hβ1 hident hind,
   fun ⟨hmom, hmean⟩ ↦
     cesaroMean2D_complete_convergence_of_moment hα0 hαβ hβ1 hident hind hmom hmean⟩

end Necessity2D

/-! ### 4. Borel–Cantelli Upgrade to Almost-Sure 2D Cesàro Summability -/

section BorelCantelli2D

private lemma ae_tendsto_2D_of_summable_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : ℕ × ℕ → Ω → ℝ} {μ : ℝ}
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun q : ℕ × ℕ ↦ P.real {ω | ε < |Z q ω - μ|})) :
    ∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦ Z q ω) atTop (𝓝 μ) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ℕ × ℕ)
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ¬ ∃ᶠ n in atTop,
      1 / ((m : ℝ) + 1) < |Z (e n) ω - μ| :=
    ae_all_iff.mpr fun m ↦ ae_not_frequently_of_summable
      (e.summable_iff.mpr (hsum (1 / ((m : ℝ) + 1)) (by positivity)))
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have h1 : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    nlinarith
  have hfreq := hω m; simp only [Filter.frequently_atTop, not_exists, not_forall, not_and] at hfreq
  obtain ⟨N, hN⟩ := hfreq
  let M : ℕ := (Finset.range N).sup (fun n ↦ max (e n).1 (e n).2) + 1
  refine eventually_atTop.mpr ⟨(M, M), fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  have hge_N : N ≤ e.symm q := by
    by_contra hlt
    have hmem : e.symm q ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hlt)
    have hle := Finset.le_sup (f := fun n ↦ max (e n).1 (e n).2) hmem
    rw [e.apply_symm_apply] at hle
    have : q.1 < M := lt_of_le_of_lt ((le_max_left _ _).trans hle) (Nat.lt_succ_self _)
    exact not_lt_of_ge hq.1 this
  have hle := not_lt.mp (hN (e.symm q) hge_N)
  rw [e.apply_symm_apply] at hle
  exact hle.trans_lt h1

/-- Complete convergence of the two-parameter $(C, \alpha, \beta)$ Cesàro means to $\mu$ on a
finite measure space implies almost-sure $(C, \alpha, \beta)$-summability to $\mu$ via the first
Borel–Cantelli lemma. -/
theorem ae_isCesaroSummable2D_of_complete_convergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α β : ℝ} {X : ℕ × ℕ → Ω → ℝ} {μ : ℝ}
    (hsum : ∀ ε : ℝ, 0 < ε →
      Summable (fun q : ℕ × ℕ ↦
        P.real {ω | ε < |cesaroMean2D α β (fun r ↦ X r ω) q.1 q.2 - μ|})) :
    ∀ᵐ ω ∂P, IsCesaroSummable2D α β (fun r ↦ X r ω) μ := by
  simp_rw [isCesaroSummable2D_iff]
  exact ae_tendsto_2D_of_summable_tail hsum

end BorelCantelli2D

end Papers.arxiv_0904_0538
