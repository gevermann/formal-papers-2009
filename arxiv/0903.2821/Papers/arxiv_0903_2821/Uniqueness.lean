module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "Balls are Maximizers of
   the Riesz-Type Functionals with Supermodular Integrands", arXiv:0903.2821 (v1),
   https://arxiv.org/abs/0903.2821. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_2821.MainResultPart1
public import Papers.arxiv_0903_2821.RieszSupermodularEquality

import Papers.arxiv_0903_2821.Polarization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniqueness of Maximizers up to Common Translation and Non-Vacuity

Formalizes the uniqueness statement of the Main Result and Section 3 (equations `(3.1)`–`(3.3)`,
`main.tex`, lines 66–73 and 254–259, `arXiv:0903.2821v1`), together
with Remark 1 and an explicit non-vacuity verification on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.«arxiv-0903.2821».rieszFunctional_eq_centeredBalls_iff`: under strict supermodularity
  `IsStrictSupermodular Ψ`, strict subhomogeneity `StrictSubhomogeneousFirstDiff Ψ` and
  `StrictSubhomogeneousSecondDiff Ψ`, strict kernel monotonicity `IsStrictRieszKernel j`, joint
  continuity of `Ψ` on `[0, ∞) × [0, ∞)`, and finiteness of the ball functional, equality
  `J(f₁, f₂) = J(k₁ 1_{B₁}, k₂ 1_{B₂})` holds if and only if there exists `x₀ : E` such that
  `f₁(x) = k₁ 1_{B₁}(x - x₀)` and `f₂(y) = k₂ 1_{B₂}(y - x₀)` almost everywhere.
* `Papers.«arxiv-0903.2821».rieszFunctional_eq_centeredBalls_iff_of_continuous_luzinN`: Remark 1
  formulation assuming separate continuity and Luzin's condition `(N)` in each variable.
* `Papers.«arxiv-0903.2821».nonvacuity_witness_euclidean2`: explicit verification that all
  hypotheses of the main maximization and uniqueness theorems are jointly inhabited on
  `EuclideanSpace ℝ (Fin 2)` with `Ψ(s₁, s₂) = s₁^2 * s₂^2` and `j(r) = exp(-r)`.

## Source correspondence

* Section 1, Main Result (`main.tex`, lines 66–73).
* Section 3, Part 1, uniqueness (`main.tex`, lines 254–259) and
  Remark 1 (lines 260–263).

## Formalization notes

The source prose in Section 1 states that `(P1)` is attained by "exactly two couples
`(k₁ 1_{B₁}, k₂ 1_{B₂})` and `(h₁, h₂)` where `h₁` and `h₂` are translates by the same vector",
meaning uniqueness up to common translation `x₀ ∈ E`, as stated in the Abstract and Section 3
(line 258). Strict subhomogeneity `(Ψ3)` is required on `0 < x` / `0 < y` (since `(Ψ1)` forces
vanishing at `0`), and `IsStrictRieszKernel` records `0 ≤ j`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0903_2821

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

section UniquenessProofs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
private lemma exists_pos_level_of_not_ae_zero {u : E → ℝ} (_hu_m : Measurable u)
    (hu_nn : ∀ x : E, 0 ≤ u x) (hu_ne : ¬ (u =ᵐ[volume] 0)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ 0 < volume {z : E | s₀ < u z} := by
  by_contra! hall
  have hnull : volume {z : E | 0 < u z} = 0 := by
    have hunion : {z : E | 0 < u z} = ⋃ n : ℕ, {z : E | ((n + 1 : ℝ))⁻¹ < u z} := by
      ext z; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hz ↦ by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz
          exact ⟨n, by simpa only [one_div] using hn⟩,
        fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
    rw [hunion]
    exact measure_iUnion_null fun n ↦ le_antisymm (hall _ (by positivity)) zero_le
  refine hu_ne (Filter.EventuallyEq.symm ?_)
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hnull
  simp only [Pi.zero_apply, mem_ofPred_eq] at hz ⊢
  exact lt_of_le_of_ne (hu_nn z) hz

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] in
private lemma measurable_comp_nonneg_of_isBorel {Ψ : ℝ → ℝ → ℝ} (hborel : IsBorelOnNonneg Ψ)
    {f g : E → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y) :
    Measurable fun p : E × E ↦ Ψ (f p.1) (g p.2) := by
  let s_nonneg : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)
  exact hborel.comp
    (((hf_m.comp measurable_fst).prodMk (hg_m.comp measurable_snd)).codRestrict
      (s := s_nonneg) fun p ↦ ⟨hf_nn p.1, hg_nn p.2⟩)

omit [Nontrivial E] in
private lemma measurable_kernel_pair {j : ℝ → ℝ} (hj : IsRieszKernel j) :
    Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
  have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hjeq : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
    funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
  rw [hjeq]
  exact hj_anti.measurable.comp (measurable_fst.sub measurable_snd).norm

private lemma rieszFunctional_centeredBalls_pos {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ} (hvan : VanishesAtHyperplanes Ψ) (hstrict_sup : IsStrictSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsStrictRieszKernel j) :
    0 < rieszFunctional Ψ j
      ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
      ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) := by
  let B₁ := centeredBall E (l₁ / k₁)
  let B₂ := centeredBall E (l₂ / k₂)
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₂_meas : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
  have hB₁_pos : 0 < volume B₁ := by
    rw [volume_centeredBall (div_pos hl₁ hk₁).le]
    exact ENNReal.ofReal_pos.mpr (div_pos hl₁ hk₁)
  have hB₂_pos : 0 < volume B₂ := by
    rw [volume_centeredBall (div_pos hl₂ hk₂).le]
    exact ENNReal.ofReal_pos.mpr (div_pos hl₂ hk₂)
  have hΨ_pos : 0 < Ψ k₁ k₂ := by
    have h := hstrict_sup le_rfl hk₁ le_rfl hk₂
    rw [hvan.1 k₁ hk₁.le, hvan.2 k₂ hk₂.le, hvan.1 0 le_rfl] at h
    linarith
  have hb₂_nn : ∀ y : E, 0 ≤ B₂.indicator (fun _ ↦ k₂) y := fun y ↦ by
    by_cases hy : y ∈ B₂ <;> simp [hy, hk₂.le]
  have h_eq : rieszFunctional Ψ j (B₁.indicator (fun _ ↦ k₁)) (B₂.indicator (fun _ ↦ k₂)) =
      ∫⁻ x in B₁, ∫⁻ y in B₂, ENNReal.ofReal (Ψ k₁ k₂ * j ‖x - y‖) := by
    simp only [rieszFunctional_def]
    rw [← lintegral_indicator hB₁_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B₁
    · simp only [hx, indicator_of_mem]
      rw [← lintegral_indicator hB₂_meas]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B₂
      · simp [hy]
      · simp [hy, hvan.1 k₁ hk₁.le]
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      simp [hvan.2 _ (hb₂_nn _)]
  rw [h_eq]
  have hinner_pos : ∀ x : E,
      0 < ∫⁻ y in B₂, ENNReal.ofReal (Ψ k₁ k₂ * j ‖x - y‖) := fun x ↦ by
    have hm : Measurable fun y : E ↦ ENNReal.ofReal (Ψ k₁ k₂ * j ‖x - y‖) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_kernel_pair hj.isRieszKernel).comp
          (measurable_const.prodMk measurable_id)))
    rw [lintegral_pos_iff_support hm,
      Measure.restrict_apply (measurableSet_support hm)]
    refine lt_of_lt_of_le hB₂_pos (measure_mono fun y hy ↦ ⟨?_, hy⟩)
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos hΨ_pos (hj.pos (norm_nonneg _))
  have hm_out : Measurable fun x : E ↦ ∫⁻ y in B₂, ENNReal.ofReal (Ψ k₁ k₂ * j ‖x - y‖) := by
    have hm2 : Measurable fun p : E × E ↦ ENNReal.ofReal (Ψ k₁ k₂ * j ‖p.1 - p.2‖) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_kernel_pair hj.isRieszKernel))
    exact hm2.lintegral_prod_right'
  rw [lintegral_pos_iff_support hm_out,
    Measure.restrict_apply (measurableSet_support hm_out)]
  exact lt_of_lt_of_le hB₁_pos (measure_mono fun x hx ↦ ⟨(hinner_pos x).ne', hx⟩)

omit [Nontrivial E] in
private lemma rieszFunctional_eq_zero_of_ae_zero_left {Ψ : ℝ → ℝ → ℝ}
    (hvan : VanishesAtHyperplanes Ψ) {j : ℝ → ℝ} {f g : E → ℝ}
    (hf : f =ᵐ[volume] 0) (hg_nn : ∀ y : E, 0 ≤ g y) :
    rieszFunctional Ψ j f g = 0 := by
  simp only [rieszFunctional_def]
  have hae : (fun x : E ↦ ∫⁻ y : E, ENNReal.ofReal (Ψ (f x) (g y) * j ‖x - y‖)) =ᵐ[volume] 0 := by
    filter_upwards [hf] with x hx
    simp [hx, hvan.2 _ (hg_nn _)]
  rw [lintegral_congr_ae hae]
  simp only [Pi.zero_apply, lintegral_zero]

/-- One-sided replacement inequality `J(f₁*, f₂*) ≤ J(k₁ 1_{B₁}, f₂*)` when the right-hand side is
finite, proved from `(Ψ3)(i)` and radial monotonicity of `x ↦ ∫ Ψ(k₁, f₂*(y)) j(‖x - y‖) dy`. -/
private lemma rieszFunctional_le_centeredBall_left_of_fin {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂)
    {Ψ : ℝ → ℝ → ℝ} (hborel : IsBorelOnNonneg Ψ)
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₁ : SubhomogeneousFirstDiff Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂)
    (hfin : rieszFunctional Ψ j
      ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) < ⊤) :
    rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) ≤
      rieszFunctional Ψ j ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) := by
  have hc_star := hc.schwarzSymm hk₁.le hk₂.le
  let u₁ : E → ℝ := schwarzSymm f₁
  let u₂ : E → ℝ := schwarzSymm f₂
  let B₁ : Set E := centeredBall E (l₁ / k₁)
  let r₁ : ℝ := centeredBallRadius E (l₁ / k₁)
  let b₁ : E → ℝ := B₁.indicator (fun _ ↦ k₁)
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hr₁_pos : 0 < r₁ := centeredBallRadius_pos (div_pos hl₁ hk₁)
  have hB₁_vol : volume B₁ = ENNReal.ofReal (l₁ / k₁) := volume_centeredBall (div_pos hl₁ hk₁).le
  let I_u : E → ℝ≥0∞ := fun x ↦ ∫⁻ y : E, ENNReal.ofReal (Ψ (u₁ x) (u₂ y) * j ‖x - y‖)
  let I_k : E → ℝ≥0∞ := fun x ↦ ∫⁻ y : E, ENNReal.ofReal (Ψ k₁ (u₂ y) * j ‖x - y‖)
  have hΨk_prod_m : Measurable fun p : E × E ↦ Ψ k₁ (u₂ p.2) :=
    measurable_comp_nonneg_of_isBorel hborel measurable_const hc_star.2.1
      (fun _ ↦ hk₁.le) (fun y ↦ (hc_star.2.2.2.1 y).1)
  have hI_k_meas : Measurable I_k :=
    (ENNReal.measurable_ofReal.comp
      (hΨk_prod_m.mul (measurable_kernel_pair hj))).lintegral_prod_right'
  have hJ_ball_eq : rieszFunctional Ψ j b₁ u₂ = ∫⁻ x in B₁, I_k x := by
    simp only [rieszFunctional_def, I_k]
    rw [← lintegral_indicator hB₁_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B₁
    · simp [b₁, hx]
    · simp only [b₁, hx, not_false_eq_true, indicator_of_notMem]
      refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
      rw [hvan.2 (u₂ y) (hc_star.2.2.2.1 y).1, zero_mul, ENNReal.ofReal_zero]
  have hI_k_anti : ∀ ⦃x₁ x₂ : E⦄, ‖x₁‖ ≤ ‖x₂‖ → I_k x₂ ≤ I_k x₁ := fun x₁ x₂ hx ↦ by
    have hh_m : Measurable fun y : E ↦ Ψ k₁ (u₂ y) :=
      hΨk_prod_m.comp ((measurable_const (a := (0 : E))).prodMk measurable_id)
    have hh_nn : ∀ y : E, 0 ≤ Ψ k₁ (u₂ y) := fun y ↦
      hsup.nonneg hvan hk₁.le (hc_star.2.2.2.1 y).1
    have hh_anti : ∀ ⦃y₁ y₂ : E⦄, ‖y₁‖ ≤ ‖y₂‖ → Ψ k₁ (u₂ y₂) ≤ Ψ k₁ (u₂ y₁) := fun y₁ y₂ hy ↦ by
      have hfin_y₁ :
          TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (f₂ z)) y₁ ≠ ⊤ :=
        ((schwarzRearrangement_ofReal_le_of_le_const
          (fun z ↦ (hc.2.2.2.1 z).2) y₁).trans_lt ENNReal.ofReal_lt_top).ne
      exact hsup.mono_right hvan hk₁.le (hc_star.2.2.2.1 y₂).1
        (schwarzSymm_le_of_norm_le f₂ hy hfin_y₁)
    have hrew : ∀ x : E, I_k x = ∫⁻ y : E, ENNReal.ofReal (j ‖x - y‖ * Ψ k₁ (u₂ y)) := fun x ↦ by
      dsimp only [I_k]; refine lintegral_congr fun y ↦ ?_; rw [mul_comm]
    rw [hrew x₁, hrew x₂]
    exact lintegral_kernel_radial_antitone hj hh_m hh_nn hh_anti hx
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hnorm_re : ‖r₁ • e‖ = r₁ := by
    rw [norm_smul, Real.norm_of_nonneg hr₁_pos.le, he, mul_one]
  let c_r : ℝ≥0∞ := I_k (r₁ • e)
  have hc_r_fin : c_r ≠ ⊤ := by
    let δ : ℝ := r₁ / 2
    have hδ_pos : 0 < δ := half_pos hr₁_pos
    have hsub_B₁ : Metric.ball (0 : E) δ ⊆ B₁ :=
      Metric.ball_subset_ball (by dsimp only [δ]; linarith)
    have hball_pos : 0 < volume (Metric.ball (0 : E) δ) :=
      Metric.measure_ball_pos volume 0 hδ_pos
    have hfin_δ : (∫⁻ z in Metric.ball (0 : E) δ, I_k z) < ⊤ :=
      (lintegral_mono_set hsub_B₁).trans_lt (hJ_ball_eq ▸ hfin)
    intro htop
    have h_eq_top : (∫⁻ z in Metric.ball (0 : E) δ, I_k z) = ⊤ := by
      have hconst : (∫⁻ z in Metric.ball (0 : E) δ, I_k z) =
          ∫⁻ z in Metric.ball (0 : E) δ, (⊤ : ℝ≥0∞) :=
        setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz ↦ by
          rw [Metric.mem_ball, dist_zero_right] at hz
          have hle_r : ‖z‖ ≤ ‖r₁ • e‖ := by
            rw [hnorm_re]; dsimp only [δ] at hz; linarith
          exact top_unique (htop ▸ hI_k_anti hle_r)
      rw [hconst, setLIntegral_const, ENNReal.top_mul hball_pos.ne']
    exact hfin_δ.ne h_eq_top
  let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (u₁ x / k₁) * I_k x
  have hw_meas : Measurable w :=
    (ENNReal.measurable_ofReal.comp (hc_star.1.div_const k₁)).mul hI_k_meas
  have h_pt_le : ∀ x : E, I_u x ≤ w x := fun x ↦ by
    dsimp only [w, I_u, I_k]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (hc_star.2.2.1 x).1 hk₁.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht0 : 0 ≤ u₁ x / k₁ := div_nonneg (hc_star.2.2.1 x).1 hk₁.le
    have ht1 : u₁ x / k₁ ≤ 1 := (div_le_one hk₁).mpr (hc_star.2.2.1 x).2
    have hsub := hsub₁.le_zero hvan hk₁.le le_rfl (hc_star.2.2.2.1 y).1 ht0 ht1
    rw [div_mul_cancel₀ _ hk₁.ne', hvan.1 (u₁ x) (hc_star.2.2.1 x).1, hvan.1 k₁ hk₁.le] at hsub
    have h1 : Ψ (u₁ x) (u₂ y) ≤ (u₁ x / k₁) * Ψ k₁ (u₂ y) := by linarith
    calc Ψ (u₁ x) (u₂ y) * j ‖x - y‖
        ≤ ((u₁ x / k₁) * Ψ k₁ (u₂ y)) * j ‖x - y‖ :=
          mul_le_mul_of_nonneg_right h1 (hj.1 _ (norm_nonneg _))
      _ = (u₁ x / k₁) * (Ψ k₁ (u₂ y) * j ‖x - y‖) := by ring
  have h_on_B₁ : (∫⁻ x in B₁, w x) + c_r * (volume B₁ - ∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁)) ≤
      ∫⁻ x in B₁, I_k x := by
    have h_diff_eq : c_r * (volume B₁ - ∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁)) =
        ∫⁻ x in B₁, c_r * ENNReal.ofReal (1 - u₁ x / k₁) := by
      have hg_m : Measurable fun x : E ↦ ENNReal.ofReal (u₁ x / k₁) :=
        ENNReal.measurable_ofReal.comp (hc_star.1.div_const k₁)
      have hpt_1 : ∀ x : E, ENNReal.ofReal (1 - u₁ x / k₁) = 1 - ENNReal.ofReal (u₁ x / k₁) := by
        intro x
        rw [ENNReal.ofReal_sub _ (div_nonneg (hc_star.2.2.1 x).1 hk₁.le), ENNReal.ofReal_one]
      simp_rw [hpt_1]
      rw [lintegral_const_mul' c_r _ hc_r_fin,
        lintegral_sub hg_m
          (by
            refine ((lintegral_mono (g := fun _ : E ↦ (1 : ℝ≥0∞)) fun x ↦ ?_).trans_lt ?_).ne
            · rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal ((div_le_one hk₁).mpr (hc_star.2.2.1 x).2)
            · rw [setLIntegral_const, one_mul, hB₁_vol]; exact ENNReal.ofReal_lt_top)
          (.of_forall fun x ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal ((div_le_one hk₁).mpr (hc_star.2.2.1 x).2)),
        setLIntegral_const, one_mul]
    rw [h_diff_eq, ← lintegral_add_left hw_meas]
    refine setLIntegral_mono hI_k_meas fun x hx ↦ ?_
    dsimp only [B₁] at hx
    rw [centeredBall_def, Metric.mem_ball, dist_zero_right] at hx
    have hIk_ge : c_r ≤ I_k x := hI_k_anti (hx.le.trans hnorm_re.symm.le)
    calc w x + c_r * ENNReal.ofReal (1 - u₁ x / k₁)
        ≤ ENNReal.ofReal (u₁ x / k₁) * I_k x + I_k x * ENNReal.ofReal (1 - u₁ x / k₁) :=
          add_le_add_right (mul_le_mul_left hIk_ge _) _
      _ = (ENNReal.ofReal (u₁ x / k₁) + ENNReal.ofReal (1 - u₁ x / k₁)) * I_k x := by ring
      _ = I_k x := by
          rw [← ENNReal.ofReal_add (div_nonneg (hc_star.2.2.1 x).1 hk₁.le)
            (sub_nonneg.mpr ((div_le_one hk₁).mpr (hc_star.2.2.1 x).2)),
            add_sub_cancel, ENNReal.ofReal_one, one_mul]
  have h_off_B₁ : (∫⁻ x in B₁ᶜ, w x) ≤ c_r * ∫⁻ x in B₁ᶜ, ENNReal.ofReal (u₁ x / k₁) := by
    rw [← lintegral_const_mul' c_r _ hc_r_fin]
    refine setLIntegral_mono
      (measurable_const.mul (ENNReal.measurable_ofReal.comp (hc_star.1.div_const k₁)))
      fun x hx ↦ ?_
    dsimp only [B₁] at hx
    rw [centeredBall_def, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hIk_le : I_k x ≤ c_r := hI_k_anti (hnorm_re.le.trans hx)
    calc w x = ENNReal.ofReal (u₁ x / k₁) * I_k x := rfl
      _ ≤ ENNReal.ofReal (u₁ x / k₁) * c_r := mul_le_mul_right hIk_le _
      _ = c_r * ENNReal.ofReal (u₁ x / k₁) := mul_comm _ _
  have h_tot_le : (∫⁻ x in B₁ᶜ, ENNReal.ofReal (u₁ x / k₁)) ≤
      volume B₁ - ∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁) := by
    have hsum : (∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁)) +
        (∫⁻ x in B₁ᶜ, ENNReal.ofReal (u₁ x / k₁)) ≤ volume B₁ := by
      rw [lintegral_add_compl _ hB₁_meas, hB₁_vol]
      calc (∫⁻ x : E, ENNReal.ofReal (u₁ x / k₁))
          = ∫⁻ x : E, ENNReal.ofReal (k₁⁻¹) * ENNReal.ofReal (u₁ x) := by
            refine lintegral_congr fun x ↦ ?_
            rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hk₁.le)]
        _ = ENNReal.ofReal (k₁⁻¹) * ∫⁻ x : E, ENNReal.ofReal (u₁ x) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hc_star.1)
        _ ≤ ENNReal.ofReal (k₁⁻¹) * ENNReal.ofReal l₁ :=
            mul_le_mul_right hc_star.2.2.2.2.1 _
        _ = ENNReal.ofReal (l₁ / k₁) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk₁.le), inv_mul_eq_div]
    exact ENNReal.le_sub_of_add_le_left
      (lt_of_le_of_lt (le_add_right le_rfl) (hsum.trans_lt (hB₁_vol ▸ ENNReal.ofReal_lt_top))).ne
      hsum
  calc rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂)
      = ∫⁻ x : E, I_u x := rfl
    _ ≤ ∫⁻ x : E, w x := lintegral_mono h_pt_le
    _ = (∫⁻ x in B₁, w x) + ∫⁻ x in B₁ᶜ, w x := (lintegral_add_compl w hB₁_meas).symm
    _ ≤ (∫⁻ x in B₁, w x) + c_r * (volume B₁ - ∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁)) :=
        add_le_add_right (h_off_B₁.trans (mul_le_mul_right h_tot_le _)) _
    _ ≤ ∫⁻ x in B₁, I_k x := h_on_B₁
    _ = rieszFunctional Ψ j b₁ u₂ := hJ_ball_eq.symm

/-- **One-sided strict ball-replacement uniqueness**: if `J(f₁*, f₂*) = J(k₁ 1_{B₁}, f₂*) < ∞`
in the strict regime (`IsStrictSupermodular Ψ`, `StrictSubhomogeneousFirstDiff Ψ`,
`IsStrictRieszKernel j`) with `f₂` not a.e. zero, then `f₁* = k₁ 1_{B₁}` almost everywhere. -/
private lemma rieszFunctional_eq_centeredBall_left_imp_ae_eq {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂)
    {Ψ : ℝ → ℝ → ℝ} (hborel : IsBorelOnNonneg Ψ)
    (hvan : VanishesAtHyperplanes Ψ) (hstrict_sup : IsStrictSupermodular Ψ)
    (hstrict_sub₁ : StrictSubhomogeneousFirstDiff Ψ)
    {j : ℝ → ℝ} (hj : IsStrictRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) (hf₂_ne : ¬ (f₂ =ᵐ[volume] 0))
    (hfin : rieszFunctional Ψ j
      ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) < ⊤)
    (heq : rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) =
      rieszFunctional Ψ j ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂)) :
    schwarzSymm f₁ =ᵐ[volume] ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) := by
  have hsup : IsSupermodular Ψ := hstrict_sup.isSupermodular
  have hsub₁ : SubhomogeneousFirstDiff Ψ := hstrict_sub₁.subhomogeneousFirstDiff hvan
  have hj_r : IsRieszKernel j := hj.isRieszKernel
  have hc_star := hc.schwarzSymm hk₁.le hk₂.le
  let u₁ : E → ℝ := schwarzSymm f₁
  let u₂ : E → ℝ := schwarzSymm f₂
  let B₁ : Set E := centeredBall E (l₁ / k₁)
  let r₁ : ℝ := centeredBallRadius E (l₁ / k₁)
  let b₁ : E → ℝ := B₁.indicator (fun _ ↦ k₁)
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hr₁_pos : 0 < r₁ := centeredBallRadius_pos (div_pos hl₁ hk₁)
  have hB₁_vol : volume B₁ = ENNReal.ofReal (l₁ / k₁) := volume_centeredBall (div_pos hl₁ hk₁).le
  obtain ⟨s₀, hs₀_pos, hs₀_vol⟩ := exists_pos_level_of_not_ae_zero hc.2.1
    (fun z ↦ (hc.2.2.2.1 z).1) hf₂_ne
  let S₂ : Set E := {y : E | s₀ < u₂ y}
  have hS₂_meas : MeasurableSet S₂ := measurableSet_lt measurable_const hc_star.2.1
  have hS₂_vol : 0 < volume S₂ := by
    have hset : S₂ = symmetrizedBall volume {y : E | s₀ < f₂ y} :=
      setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd
        (fun z ↦ (hc.2.2.2.1 z).1) (fun z ↦ (hc.2.2.2.1 z).2) hs₀_pos.le
    rw [hset, MeasureTheory.measure_symmetrizedBall]
    exact hs₀_vol
  let I_u : E → ℝ≥0∞ := fun x ↦ ∫⁻ y : E, ENNReal.ofReal (Ψ (u₁ x) (u₂ y) * j ‖x - y‖)
  let I_k : E → ℝ≥0∞ := fun x ↦ ∫⁻ y : E, ENNReal.ofReal (Ψ k₁ (u₂ y) * j ‖x - y‖)
  have hΨ_prod_m : Measurable fun p : E × E ↦ Ψ (u₁ p.1) (u₂ p.2) :=
    measurable_comp_nonneg_of_isBorel hborel hc_star.1 hc_star.2.1
      (fun x ↦ (hc_star.2.2.1 x).1) (fun y ↦ (hc_star.2.2.2.1 y).1)
  have hΨk_prod_m : Measurable fun p : E × E ↦ Ψ k₁ (u₂ p.2) :=
    measurable_comp_nonneg_of_isBorel hborel measurable_const hc_star.2.1
      (fun _ ↦ hk₁.le) (fun y ↦ (hc_star.2.2.2.1 y).1)
  have hI_u_meas : Measurable I_u :=
    (ENNReal.measurable_ofReal.comp
      (hΨ_prod_m.mul (measurable_kernel_pair hj_r))).lintegral_prod_right'
  have hI_k_meas : Measurable I_k :=
    (ENNReal.measurable_ofReal.comp
      (hΨk_prod_m.mul (measurable_kernel_pair hj_r))).lintegral_prod_right'
  have hJ_ball_eq : rieszFunctional Ψ j b₁ u₂ = ∫⁻ x in B₁, I_k x := by
    simp only [rieszFunctional_def, I_k]
    rw [← lintegral_indicator hB₁_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B₁
    · simp [b₁, hx]
    · simp only [b₁, hx, not_false_eq_true, indicator_of_notMem]
      refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
      rw [hvan.2 (u₂ y) (hc_star.2.2.2.1 y).1, zero_mul, ENNReal.ofReal_zero]
  have hI_k_anti : ∀ ⦃x₁ x₂ : E⦄, ‖x₁‖ ≤ ‖x₂‖ → I_k x₂ ≤ I_k x₁ := fun x₁ x₂ hx ↦ by
    have hh_m : Measurable fun y : E ↦ Ψ k₁ (u₂ y) :=
      hΨk_prod_m.comp ((measurable_const (a := (0 : E))).prodMk measurable_id)
    have hh_nn : ∀ y : E, 0 ≤ Ψ k₁ (u₂ y) := fun y ↦
      hsup.nonneg hvan hk₁.le (hc_star.2.2.2.1 y).1
    have hh_anti : ∀ ⦃y₁ y₂ : E⦄, ‖y₁‖ ≤ ‖y₂‖ → Ψ k₁ (u₂ y₂) ≤ Ψ k₁ (u₂ y₁) := fun y₁ y₂ hy ↦ by
      have hfin_y₁ :
          TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (f₂ z)) y₁ ≠ ⊤ :=
        ((schwarzRearrangement_ofReal_le_of_le_const
          (fun z ↦ (hc.2.2.2.1 z).2) y₁).trans_lt ENNReal.ofReal_lt_top).ne
      exact hsup.mono_right hvan hk₁.le (hc_star.2.2.2.1 y₂).1
        (schwarzSymm_le_of_norm_le f₂ hy hfin_y₁)
    have hrew : ∀ x : E, I_k x = ∫⁻ y : E, ENNReal.ofReal (j ‖x - y‖ * Ψ k₁ (u₂ y)) := fun x ↦ by
      dsimp only [I_k]; refine lintegral_congr fun y ↦ ?_; rw [mul_comm]
    rw [hrew x₁, hrew x₂]
    exact lintegral_kernel_radial_antitone hj_r hh_m hh_nn hh_anti hx
  have hI_k_fin_ne_zero : ∀ {x : E}, x ≠ 0 → I_k x < ⊤ := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let δ : ℝ := min (‖x‖ / 2) r₁
    have hδ_pos : 0 < δ := lt_min (half_pos hx_pos) hr₁_pos
    have hsub_B₁ : Metric.ball (0 : E) δ ⊆ B₁ :=
      Metric.ball_subset_ball (min_le_right _ _)
    have hball_pos : 0 < volume (Metric.ball (0 : E) δ) :=
      Metric.measure_ball_pos volume 0 hδ_pos
    have hfin_δ : (∫⁻ z in Metric.ball (0 : E) δ, I_k z) < ⊤ :=
      (lintegral_mono_set hsub_B₁).trans_lt (hJ_ball_eq ▸ hfin)
    by_contra! htop
    have h_eq_top : (∫⁻ z in Metric.ball (0 : E) δ, I_k z) = ⊤ := by
      have hconst : (∫⁻ z in Metric.ball (0 : E) δ, I_k z) =
          ∫⁻ z in Metric.ball (0 : E) δ, (⊤ : ℝ≥0∞) :=
        setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz ↦ by
          rw [Metric.mem_ball, dist_zero_right] at hz
          exact top_unique (htop.trans (hI_k_anti (hz.le.trans ((min_le_left _ _).trans
            (half_le_self hx_pos.le)))))
      rw [hconst, setLIntegral_const, ENNReal.top_mul hball_pos.ne']
    exact hfin_δ.ne h_eq_top
  let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (u₁ x / k₁) * I_k x
  have hw_meas : Measurable w :=
    (ENNReal.measurable_ofReal.comp (hc_star.1.div_const k₁)).mul hI_k_meas
  have h_pt_le : ∀ x : E, I_u x ≤ w x := fun x ↦ by
    dsimp only [w, I_u, I_k]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (hc_star.2.2.1 x).1 hk₁.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht0 : 0 ≤ u₁ x / k₁ := div_nonneg (hc_star.2.2.1 x).1 hk₁.le
    have ht1 : u₁ x / k₁ ≤ 1 := (div_le_one hk₁).mpr (hc_star.2.2.1 x).2
    have hsub := hsub₁.le_zero hvan hk₁.le le_rfl (hc_star.2.2.2.1 y).1 ht0 ht1
    rw [div_mul_cancel₀ _ hk₁.ne', hvan.1 (u₁ x) (hc_star.2.2.1 x).1, hvan.1 k₁ hk₁.le] at hsub
    have h1 : Ψ (u₁ x) (u₂ y) ≤ (u₁ x / k₁) * Ψ k₁ (u₂ y) := by linarith
    calc Ψ (u₁ x) (u₂ y) * j ‖x - y‖
        ≤ ((u₁ x / k₁) * Ψ k₁ (u₂ y)) * j ‖x - y‖ :=
          mul_le_mul_of_nonneg_right h1 (hj_r.1 _ (norm_nonneg _))
      _ = (u₁ x / k₁) * (Ψ k₁ (u₂ y) * j ‖x - y‖) := by ring
  have h_pt_strict : ∀ {x : E}, 0 < u₁ x → u₁ x < k₁ → I_k x < ⊤ → I_u x < w x := by
    intro x hux0 huxk hIkx
    let g_lo : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Ψ (u₁ x) (u₂ y) * j ‖x - y‖)
    let g_hi : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((u₁ x / k₁) * (Ψ k₁ (u₂ y) * j ‖x - y‖))
    have hg_lo_m : Measurable g_lo := ENNReal.measurable_ofReal.comp
      (((hΨ_prod_m.comp ((measurable_const (a := x)).prodMk measurable_id)).mul
        ((measurable_kernel_pair hj_r).comp ((measurable_const (a := x)).prodMk measurable_id))))
    have hg_hi_m : Measurable g_hi := ENNReal.measurable_ofReal.comp
      (measurable_const.mul
        ((hΨk_prod_m.comp ((measurable_const (a := x)).prodMk measurable_id)).mul
          ((measurable_kernel_pair hj_r).comp ((measurable_const (a := x)).prodMk measurable_id))))
    have hw_eq : w x = ∫⁻ y : E, g_hi y := by
      dsimp only [w, I_k, g_hi]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (div_nonneg hux0.le hk₁.le)]
    have h_le_all : ∀ y : E, g_lo y ≤ g_hi y := fun y ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 ≤ u₁ x / k₁ := div_nonneg hux0.le hk₁.le
      have ht1 : u₁ x / k₁ ≤ 1 := (div_le_one hk₁).mpr huxk.le
      have hsub := hsub₁.le_zero hvan hk₁.le le_rfl (hc_star.2.2.2.1 y).1 ht0 ht1
      rw [div_mul_cancel₀ _ hk₁.ne', hvan.1 (u₁ x) hux0.le, hvan.1 k₁ hk₁.le] at hsub
      have h1 : Ψ (u₁ x) (u₂ y) ≤ (u₁ x / k₁) * Ψ k₁ (u₂ y) := by linarith
      calc Ψ (u₁ x) (u₂ y) * j ‖x - y‖
          ≤ ((u₁ x / k₁) * Ψ k₁ (u₂ y)) * j ‖x - y‖ :=
            mul_le_mul_of_nonneg_right h1 (hj_r.1 _ (norm_nonneg _))
        _ = (u₁ x / k₁) * (Ψ k₁ (u₂ y) * j ‖x - y‖) := by ring
    have h_lt_S₂ : ∀ y ∈ S₂, g_lo y < g_hi y := fun y hy ↦ by
      have hy_pos : 0 < u₂ y := hs₀_pos.trans hy
      have ht0 : 0 < u₁ x / k₁ := div_pos hux0 hk₁
      have ht1 : u₁ x / k₁ < 1 := (div_lt_one hk₁).mpr huxk
      have hsub := hstrict_sub₁ hk₁ le_rfl hy_pos ht0 ht1
      rw [div_mul_cancel₀ _ hk₁.ne', hvan.1 (u₁ x) hux0.le, hvan.1 k₁ hk₁.le] at hsub
      have h1 : Ψ (u₁ x) (u₂ y) < (u₁ x / k₁) * Ψ k₁ (u₂ y) := by linarith
      have hj_pos : 0 < j ‖x - y‖ := hj.pos (norm_nonneg _)
      have hprod : 0 < (u₁ x / k₁) * (Ψ k₁ (u₂ y) * j ‖x - y‖) := by
        have hΨ_pos : 0 < Ψ k₁ (u₂ y) := by
          have hs := hstrict_sup le_rfl hk₁ le_rfl hy_pos
          rw [hvan.1 k₁ hk₁.le, hvan.2 (u₂ y) hy_pos.le, hvan.1 0 le_rfl] at hs
          linarith
        exact mul_pos ht0 (mul_pos hΨ_pos hj_pos)
      rw [ENNReal.ofReal_lt_ofReal_iff hprod]
      calc Ψ (u₁ x) (u₂ y) * j ‖x - y‖
          < ((u₁ x / k₁) * Ψ k₁ (u₂ y)) * j ‖x - y‖ :=
            mul_lt_mul_of_pos_right h1 hj_pos
        _ = (u₁ x / k₁) * (Ψ k₁ (u₂ y) * j ‖x - y‖) := by ring
    have hS₂_hi_fin : (∫⁻ y in S₂, g_hi y) ≠ ⊤ := by
      refine ((setLIntegral_le_lintegral S₂ g_hi).trans_lt ?_).ne
      rw [← hw_eq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIkx
    have hS₂_lo_fin : (∫⁻ y in S₂, g_lo y) ≠ ⊤ :=
      ((setLIntegral_mono hg_hi_m fun y _ ↦ h_le_all y).trans_lt
        (lt_top_iff_ne_top.mpr hS₂_hi_fin)).ne
    have hS₂_lt : (∫⁻ y in S₂, g_lo y) < ∫⁻ y in S₂, g_hi y := by
      refine lt_of_le_of_ne (setLIntegral_mono hg_hi_m fun y _ ↦ h_le_all y) fun heq_S₂ ↦ ?_
      have hsub0 : (∫⁻ y in S₂, (g_hi - g_lo) y) = 0 := by
        change (∫⁻ y in S₂, g_hi y - g_lo y) = 0
        rw [lintegral_sub hg_lo_m hS₂_lo_fin (.of_forall h_le_all), heq_S₂, tsub_self]
      rw [lintegral_eq_zero_iff (hg_hi_m.sub hg_lo_m)] at hsub0
      have hnull_S₂ : volume S₂ = 0 := by
        have h_ae_S₂ : ∀ᵐ y ∂volume, y ∈ S₂ → g_hi y ≤ g_lo y := by
          rw [Filter.EventuallyEq, ae_restrict_iff' hS₂_meas] at hsub0
          filter_upwards [hsub0] with y hy hyS₂
          simp only [Pi.zero_apply, Pi.sub_apply, tsub_eq_zero_iff_le] at hy
          exact hy hyS₂
        refine measure_mono_null (fun y hyS₂ ↦ ?_) h_ae_S₂
        simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le]
        exact ⟨hyS₂, h_lt_S₂ y hyS₂⟩
      exact hS₂_vol.ne' hnull_S₂
    have hS₂c_le : (∫⁻ y in S₂ᶜ, g_lo y) ≤ ∫⁻ y in S₂ᶜ, g_hi y :=
      setLIntegral_mono hg_hi_m fun y _ ↦ h_le_all y
    have hS₂c_fin : (∫⁻ y in S₂ᶜ, g_hi y) ≠ ⊤ := by
      refine ((setLIntegral_le_lintegral S₂ᶜ g_hi).trans_lt ?_).ne
      rw [← hw_eq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIkx
    have hS₂c_lo_fin : (∫⁻ y in S₂ᶜ, g_lo y) ≠ ⊤ :=
      ((setLIntegral_mono hg_hi_m fun y _ ↦ h_le_all y).trans_lt
        (lt_top_iff_ne_top.mpr hS₂c_fin)).ne
    change (∫⁻ y : E, g_lo y) < w x
    rw [hw_eq, ← lintegral_add_compl g_lo hS₂_meas, ← lintegral_add_compl g_hi hS₂_meas]
    exact ENNReal.add_lt_add_of_lt_of_le hS₂c_lo_fin hS₂_lt hS₂c_le
  -- Deduce `∫⁻ x, w x ≤ J(b₁, u₂)` and hence `I_u =ᵐ w`
  have h_int_w_le : (∫⁻ x : E, w x) ≤ rieszFunctional Ψ j b₁ u₂ := by
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have hnorm_re : ‖r₁ • e‖ = r₁ := by
      rw [norm_smul, Real.norm_of_nonneg hr₁_pos.le, he, mul_one]
    let c_r : ℝ≥0∞ := I_k (r₁ • e)
    have hre_ne : r₁ • e ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [hnorm_re, norm_zero] at hn; exact hr₁_pos.ne' hn
    have hc_r_fin : c_r ≠ ⊤ := (hI_k_fin_ne_zero hre_ne).ne
    rw [hJ_ball_eq, ← lintegral_add_compl w hB₁_meas]
    have h_on_B₁ : (∫⁻ x in B₁, w x) + c_r * (volume B₁ - ∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁)) ≤
        ∫⁻ x in B₁, I_k x := by
      have h_diff_eq : c_r * (volume B₁ - ∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁)) =
          ∫⁻ x in B₁, c_r * ENNReal.ofReal (1 - u₁ x / k₁) := by
        have hg_m : Measurable fun x : E ↦ ENNReal.ofReal (u₁ x / k₁) :=
          ENNReal.measurable_ofReal.comp (hc_star.1.div_const k₁)
        have hpt_1 : ∀ x : E, ENNReal.ofReal (1 - u₁ x / k₁) = 1 - ENNReal.ofReal (u₁ x / k₁) := by
          intro x
          rw [ENNReal.ofReal_sub _ (div_nonneg (hc_star.2.2.1 x).1 hk₁.le), ENNReal.ofReal_one]
        simp_rw [hpt_1]
        rw [lintegral_const_mul' c_r _ hc_r_fin,
          lintegral_sub hg_m
            (by
              refine ((lintegral_mono (g := fun _ : E ↦ (1 : ℝ≥0∞)) fun x ↦ ?_).trans_lt ?_).ne
              · rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal ((div_le_one hk₁).mpr (hc_star.2.2.1 x).2)
              · rw [setLIntegral_const, one_mul, hB₁_vol]; exact ENNReal.ofReal_lt_top)
            (.of_forall fun x ↦ by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal ((div_le_one hk₁).mpr (hc_star.2.2.1 x).2)),
          setLIntegral_const, one_mul]
      rw [h_diff_eq, ← lintegral_add_left hw_meas]
      refine setLIntegral_mono hI_k_meas fun x hx ↦ ?_
      dsimp only [B₁] at hx
      rw [centeredBall_def, Metric.mem_ball, dist_zero_right] at hx
      have hIk_ge : c_r ≤ I_k x := hI_k_anti (hx.le.trans hnorm_re.symm.le)
      calc w x + c_r * ENNReal.ofReal (1 - u₁ x / k₁)
          ≤ ENNReal.ofReal (u₁ x / k₁) * I_k x + I_k x * ENNReal.ofReal (1 - u₁ x / k₁) :=
            add_le_add_right (mul_le_mul_left hIk_ge _) _
        _ = (ENNReal.ofReal (u₁ x / k₁) + ENNReal.ofReal (1 - u₁ x / k₁)) * I_k x := by ring
        _ = I_k x := by
            rw [← ENNReal.ofReal_add (div_nonneg (hc_star.2.2.1 x).1 hk₁.le)
              (sub_nonneg.mpr ((div_le_one hk₁).mpr (hc_star.2.2.1 x).2)),
              add_sub_cancel, ENNReal.ofReal_one, one_mul]
    have h_off_B₁ : (∫⁻ x in B₁ᶜ, w x) ≤ c_r * ∫⁻ x in B₁ᶜ, ENNReal.ofReal (u₁ x / k₁) := by
      rw [← lintegral_const_mul' c_r _ hc_r_fin]
      refine setLIntegral_mono
        (measurable_const.mul (ENNReal.measurable_ofReal.comp (hc_star.1.div_const k₁)))
        fun x hx ↦ ?_
      dsimp only [B₁] at hx
      rw [centeredBall_def, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      have hIk_le : I_k x ≤ c_r := hI_k_anti (hnorm_re.le.trans hx)
      calc w x = ENNReal.ofReal (u₁ x / k₁) * I_k x := rfl
        _ ≤ ENNReal.ofReal (u₁ x / k₁) * c_r := mul_le_mul_right hIk_le _
        _ = c_r * ENNReal.ofReal (u₁ x / k₁) := mul_comm _ _
    have h_tot_le : (∫⁻ x in B₁ᶜ, ENNReal.ofReal (u₁ x / k₁)) ≤
        volume B₁ - ∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁) := by
      have hsum : (∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁)) +
          (∫⁻ x in B₁ᶜ, ENNReal.ofReal (u₁ x / k₁)) ≤ volume B₁ := by
        rw [lintegral_add_compl _ hB₁_meas, hB₁_vol]
        calc (∫⁻ x : E, ENNReal.ofReal (u₁ x / k₁))
            = ∫⁻ x : E, ENNReal.ofReal (k₁⁻¹) * ENNReal.ofReal (u₁ x) := by
              refine lintegral_congr fun x ↦ ?_
              rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hk₁.le)]
          _ = ENNReal.ofReal (k₁⁻¹) * ∫⁻ x : E, ENNReal.ofReal (u₁ x) :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hc_star.1)
          _ ≤ ENNReal.ofReal (k₁⁻¹) * ENNReal.ofReal l₁ :=
              mul_le_mul_right hc_star.2.2.2.2.1 _
          _ = ENNReal.ofReal (l₁ / k₁) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk₁.le), inv_mul_eq_div]
      exact ENNReal.le_sub_of_add_le_left
        (lt_of_le_of_lt (le_add_right le_rfl) (hsum.trans_lt (hB₁_vol ▸ ENNReal.ofReal_lt_top))).ne
        hsum
    calc (∫⁻ x in B₁, w x) + ∫⁻ x in B₁ᶜ, w x
        ≤ (∫⁻ x in B₁, w x) + c_r * (volume B₁ - ∫⁻ x in B₁, ENNReal.ofReal (u₁ x / k₁)) :=
          add_le_add_right (h_off_B₁.trans (mul_le_mul_right h_tot_le _)) _
      _ ≤ ∫⁻ x in B₁, I_k x := h_on_B₁
  have h_int_eq : (∫⁻ x : E, I_u x) = ∫⁻ x : E, w x :=
    le_antisymm (lintegral_mono h_pt_le) (h_int_w_le.trans heq.symm.le)
  have hw_fin : (∫⁻ x : E, w x) ≠ ⊤ := by
    rw [← h_int_eq]; exact (heq.trans_lt hfin).ne
  have hae_Iw : I_u =ᵐ[volume] w := by
    have hIu_fin : (∫⁻ x : E, I_u x) ≠ ⊤ := h_int_eq ▸ hw_fin
    have hsub0 : (∫⁻ x : E, (w - I_u) x) = 0 := by
      change (∫⁻ x : E, w x - I_u x) = 0
      rw [lintegral_sub hI_u_meas hIu_fin (.of_forall h_pt_le), h_int_eq, tsub_self]
    rw [lintegral_eq_zero_iff (hw_meas.sub hI_u_meas)] at hsub0
    filter_upwards [hsub0] with x hx
    simp only [Pi.zero_apply, Pi.sub_apply, tsub_eq_zero_iff_le] at hx
    exact le_antisymm (h_pt_le x) hx
  have hae_two_val : ∀ᵐ x ∂volume, u₁ x = 0 ∨ u₁ x = k₁ := by
    have hzero_null : ({0} : Set E)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    filter_upwards [hae_Iw, hzero_null] with x hx_eq hx_ne
    by_contra hnot
    push Not at hnot
    have hlt0 : 0 < u₁ x := lt_of_le_of_ne (hc_star.2.2.1 x).1 (Ne.symm hnot.1)
    have hltk : u₁ x < k₁ := lt_of_le_of_ne (hc_star.2.2.1 x).2 hnot.2
    exact (h_pt_strict hlt0 hltk (hI_k_fin_ne_zero hx_ne)).ne hx_eq
  -- Identify `A = {x | k₁ / 2 < u₁ x}` with `B₁`
  let A : Set E := {x : E | k₁ / 2 < u₁ x}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hc_star.1
  have hA_symm : A = symmetrizedBall volume {z : E | k₁ / 2 < f₁ z} :=
    setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd
      (fun z ↦ (hc.2.2.1 z).1) (fun z ↦ (hc.2.2.1 z).2) (half_pos hk₁).le
  have hA_fin : volume {z : E | k₁ / 2 < f₁ z} ≠ ⊤ := by
    have hsub : {z : E | k₁ / 2 < f₁ z} ⊆
        {z : E | ENNReal.ofReal (k₁ / 2) ≤ ENNReal.ofReal (f₁ z)} := fun z hz ↦
      ENNReal.ofReal_le_ofReal (le_of_lt hz)
    have hmarkov := mul_meas_ge_le_lintegral (μ := volume)
      (ENNReal.measurable_ofReal.comp hc.1) (ENNReal.ofReal (k₁ / 2))
    have hpos : ENNReal.ofReal (k₁ / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hk₁)).ne'
    have hlt : ENNReal.ofReal (k₁ / 2) * volume {z : E | k₁ / 2 < f₁ z} < ⊤ :=
      ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov).trans_lt
        (hc.2.2.2.2.1.trans_lt ENNReal.ofReal_lt_top)
    exact (ENNReal.lt_top_of_mul_ne_top_right hlt.ne hpos).ne
  let v₁ : ℝ := (volume {z : E | k₁ / 2 < f₁ z}).toReal
  have hA_ball : A = Metric.ball (0 : E) (centeredBallRadius E v₁) := by
    rw [hA_symm]
    exact MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume
      ((volume_centeredBall ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hA_fin))
  have hu₁_ae_ind : u₁ =ᵐ[volume] A.indicator (fun _ ↦ k₁) := by
    filter_upwards [hae_two_val] with x hx
    rcases hx with h0 | hk
    · have hnotA : x ∉ A := by simp only [A, mem_ofPred_eq, h0, not_lt]; linarith
      simp [h0, hnotA]
    · have hmemA : x ∈ A := by simp only [A, mem_ofPred_eq, hk]; linarith
      simp [hk, hmemA]
  have hv₁_le : v₁ ≤ l₁ / k₁ := by
    have hvol_le : ENNReal.ofReal k₁ * volume A ≤ ENNReal.ofReal l₁ := by
      calc ENNReal.ofReal k₁ * volume A
          = ∫⁻ x : E, ENNReal.ofReal (A.indicator (fun _ ↦ k₁) x) := by
            have hpt : (fun x : E ↦ ENNReal.ofReal (A.indicator (fun _ ↦ k₁) x)) =
                A.indicator (fun _ ↦ ENNReal.ofReal k₁) := by
              ext x; by_cases hx : x ∈ A <;> simp [hx]
            rw [hpt, lintegral_indicator hA_meas, setLIntegral_const]
        _ = ∫⁻ x : E, ENNReal.ofReal (u₁ x) :=
            lintegral_congr_ae (hu₁_ae_ind.symm.fun_comp ENNReal.ofReal)
        _ ≤ ENNReal.ofReal l₁ := hc_star.2.2.2.2.1
    have hvolA : volume A = ENNReal.ofReal v₁ := by
      rw [hA_symm, MeasureTheory.measure_symmetrizedBall]
      exact (ENNReal.ofReal_toReal hA_fin).symm
    rw [hvolA, ← ENNReal.ofReal_mul hk₁.le, ENNReal.ofReal_le_ofReal_iff hl₁.le] at hvol_le
    exact (le_div_iff₀' hk₁).mpr hvol_le
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hA_sub_B₁ : A ⊆ B₁ := by
    rw [hA_ball]
    refine Metric.ball_subset_ball ?_
    by_contra! hr_gt
    have hvol_lt : volume B₁ < volume (Metric.ball (0 : E) (centeredBallRadius E v₁)) := by
      have hpos : 0 < volume (Metric.ball (0 : E) (centeredBallRadius E v₁) \
          Metric.closedBall (0 : E) r₁) := by
        let m := (r₁ + centeredBallRadius E v₁) / 2
        have hm_pos : 0 < m := by dsimp only [m]; linarith
        have hm_norm : ‖m • e‖ = m := by
          rw [norm_smul, Real.norm_of_nonneg hm_pos.le, he, mul_one]
        refine (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume
          ⟨m • e, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, hm_norm]; dsimp only [m]; linarith
        · rw [Metric.mem_closedBall, dist_zero_right, hm_norm, not_le]; dsimp only [m]; linarith
      have hdiff_le : volume (Metric.ball (0 : E) (centeredBallRadius E v₁) \
          Metric.closedBall (0 : E) r₁) ≤
          volume (Metric.ball (0 : E) (centeredBallRadius E v₁)) - volume B₁ := by
        calc volume (Metric.ball (0 : E) (centeredBallRadius E v₁) \
              Metric.closedBall (0 : E) r₁)
            ≤ volume (Metric.ball (0 : E) (centeredBallRadius E v₁) \ B₁) :=
              measure_mono (sdiff_subset_sdiff_right Metric.ball_subset_closedBall)
          _ = volume (Metric.ball (0 : E) (centeredBallRadius E v₁)) - volume B₁ :=
              measure_sdiff (Metric.ball_subset_ball hr_gt.le) hB₁_meas.nullMeasurableSet
                (hB₁_vol ▸ ENNReal.ofReal_ne_top)
      exact tsub_pos_iff_lt.mp (hpos.trans_le hdiff_le)
    rw [← hA_ball, hA_symm, MeasureTheory.measure_symmetrizedBall,
      ← ENNReal.ofReal_toReal hA_fin, hB₁_vol,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_pos hl₁ hk₁).le] at hvol_lt
    exact not_lt.mpr hv₁_le hvol_lt
  have hIk_pos : ∀ x : E, 0 < I_k x := fun x ↦ by
    have hm : Measurable fun y : E ↦ ENNReal.ofReal (Ψ k₁ (u₂ y) * j ‖x - y‖) :=
      ENNReal.measurable_ofReal.comp
        ((hΨk_prod_m.comp ((measurable_const (a := x)).prodMk measurable_id)).mul
          ((measurable_kernel_pair hj_r).comp ((measurable_const (a := x)).prodMk measurable_id)))
    refine lt_of_lt_of_le ?_
      (setLIntegral_le_lintegral S₂ fun y ↦ ENNReal.ofReal (Ψ k₁ (u₂ y) * j ‖x - y‖))
    rw [lintegral_pos_iff_support hm,
      Measure.restrict_apply (measurableSet_support hm)]
    refine lt_of_lt_of_le hS₂_vol (measure_mono fun y hy ↦ ⟨?_, hy⟩)
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have hy_pos : 0 < u₂ y := hs₀_pos.trans hy
    have hΨ_pos : 0 < Ψ k₁ (u₂ y) := by
      have hs := hstrict_sup le_rfl hk₁ le_rfl hy_pos
      rw [hvan.1 k₁ hk₁.le, hvan.2 (u₂ y) hy_pos.le, hvan.1 0 le_rfl] at hs
      linarith
    exact mul_pos hΨ_pos (hj.pos (norm_nonneg _))
  have h_sdiff_null : volume (B₁ \ A) = 0 := by
    have hJu_eq_A : rieszFunctional Ψ j u₁ u₂ = ∫⁻ x in A, I_k x := by
      rw [rieszFunctional_congr_ae hu₁_ae_ind Filter.EventuallyEq.rfl]
      simp only [rieszFunctional_def, I_k]
      rw [← lintegral_indicator hA_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A
      · simp [hx]
      · simp only [hx, not_false_eq_true, indicator_of_notMem]
        refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
        rw [hvan.2 (u₂ y) (hc_star.2.2.2.1 y).1, zero_mul, ENNReal.ofReal_zero]
    have hB₁_split : (∫⁻ x in B₁, I_k x) =
        (∫⁻ x in A, I_k x) + ∫⁻ x in B₁ \ A, I_k x := by
      have hunion : B₁ = A ∪ (B₁ \ A) := (union_sdiff_cancel hA_sub_B₁).symm
      conv_lhs => rw [hunion]
      exact lintegral_union (hB₁_meas.diff hA_meas) disjoint_sdiff_self_right
    have h_zero : (∫⁻ x in B₁ \ A, I_k x) = 0 := by
      have h1 : (∫⁻ x in A, I_k x) + (∫⁻ x in B₁ \ A, I_k x) = (∫⁻ x in A, I_k x) + 0 := by
        rw [add_zero, ← hB₁_split, ← hJ_ball_eq, ← heq, hJu_eq_A]
      have hA_fin' : (∫⁻ x in A, I_k x) ≠ ⊤ := by
        rw [← hJu_eq_A, heq]; exact hfin.ne
      exact (ENNReal.add_right_inj hA_fin').mp h1
    rw [lintegral_eq_zero_iff hI_k_meas] at h_zero
    rw [← Measure.restrict_apply_univ (B₁ \ A)]
    refine measure_mono_null (fun x _ ↦ ?_) h_zero
    simp only [Pi.zero_apply]
    exact (hIk_pos x).ne'
  have hA_ae_B₁ : ∀ᵐ x ∂volume, x ∈ A ↔ x ∈ B₁ := by
    have hsymm : symmDiff A B₁ = B₁ \ A := by
      rw [symmDiff_def, sdiff_eq_bot_iff.mpr hA_sub_B₁, bot_sup_eq]
    have hset : {a : E | ¬ a ∉ symmDiff A B₁} = symmDiff A B₁ := by ext a; simp
    have hae : ∀ᵐ x ∂volume, x ∉ symmDiff A B₁ := by
      rw [ae_iff, hset, hsymm]; exact h_sdiff_null
    filter_upwards [hae] with x hx
    rw [Set.mem_symmDiff] at hx
    tauto
  refine hu₁_ae_ind.trans ?_
  filter_upwards [hA_ae_B₁] with x hx
  by_cases hxA : x ∈ A
  · have hxB : x ∈ centeredBall E (l₁ / k₁) := hx.mp hxA
    simp [hxA, hxB]
  · have hxB : x ∉ centeredBall E (l₁ / k₁) := fun h ↦ hxA (hx.mpr h)
    simp [hxA, hxB]

/-- **Main Result (uniqueness up to common translation, `arXiv:0903.2821` Section 1 & Section 3)**:
for a jointly continuous integrand `Ψ` on `[0, ∞) × [0, ∞)` vanishing at hyperplanes and satisfying
strict supermodularity (`IsStrictSupermodular Ψ`) and strict subhomogeneity
(`StrictSubhomogeneousFirstDiff Ψ`, `StrictSubhomogeneousSecondDiff Ψ`), a strict Riesz kernel
`j` (`IsStrictRieszKernel j`), `k₁, l₁, k₂, l₂ > 0`, and `(f₁, f₂) ∈ InConstraintSet k₁ l₁ k₂ l₂`
with `J(k₁ 1_{B₁}, k₂ 1_{B₂}) < ∞`, equality
$$J(f_1, f_2) = J(k_1 \mathbf{1}_{B_1}, k_2 \mathbf{1}_{B_2})$$
holds if and only if there exists a common translation vector `x₀ ∈ E` such that
`f₁(x) = k₁ 1_{B₁}(x - x₀)` and `f₂(y) = k₂ 1_{B₂}(y - x₀)` almost everywhere. -/
theorem rieszFunctional_eq_centeredBalls_iff {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hvan : VanishesAtHyperplanes Ψ) (hstrict_sup : IsStrictSupermodular Ψ)
    (hstrict_sub₁ : StrictSubhomogeneousFirstDiff Ψ)
    (hstrict_sub₂ : StrictSubhomogeneousSecondDiff Ψ)
    {j : ℝ → ℝ} (hj : IsStrictRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂)
    (hfin : rieszFunctional Ψ j
      ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
      ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) < ⊤) :
    rieszFunctional Ψ j f₁ f₂ =
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
        ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) ↔
      ∃ x₀ : E,
        f₁ =ᵐ[volume]
          (fun x : E ↦ ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (x - x₀)) ∧
        f₂ =ᵐ[volume]
          (fun y : E ↦ ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) (y - x₀)) := by
  let b₁ : E → ℝ := (centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)
  let b₂ : E → ℝ := (centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)
  constructor
  · intro heq
    have hsup : IsSupermodular Ψ := hstrict_sup.isSupermodular
    have hsub₁ : SubhomogeneousFirstDiff Ψ := hstrict_sub₁.subhomogeneousFirstDiff hvan
    have hsub₂ : SubhomogeneousSecondDiff Ψ := hstrict_sub₂.subhomogeneousSecondDiff hvan
    have hj_r : IsRieszKernel j := hj.isRieszKernel
    let s_nonneg : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)
    have hborel : IsBorelOnNonneg Ψ :=
      (hcont.comp_continuous continuous_subtype_val fun p ↦ p.2).measurable
    have hpos_rhs : 0 < rieszFunctional Ψ j b₁ b₂ :=
      rieszFunctional_centeredBalls_pos hk₁ hl₁ hk₂ hl₂ hvan hstrict_sup hj
    have hpos_lhs : 0 < rieszFunctional Ψ j f₁ f₂ := heq ▸ hpos_rhs
    have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
      hj_r.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
    have hΨ_meas : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) :=
      hborel.comp
        (((measurable_id.max measurable_const).comp measurable_fst |>.prodMk
          ((measurable_id.max measurable_const).comp measurable_snd)).codRestrict
            (s := s_nonneg) fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩)
    have hf₁_ne : ¬ (f₁ =ᵐ[volume] 0) := fun hf₁_0 ↦
      hpos_lhs.ne' (rieszFunctional_eq_zero_of_ae_zero_left hvan hf₁_0
        fun y ↦ (hc.2.2.2.1 y).1)
    have hf₂_ne : ¬ (f₂ =ᵐ[volume] 0) := fun hf₂_0 ↦ by
      have h0 : rieszFunctional Ψ j f₁ f₂ = 0 := by
        rw [rieszFunctional_swap Ψ j f₁ f₂ hc.1 hc.2.1
          (fun x ↦ (hc.2.2.1 x).1) (fun y ↦ (hc.2.2.2.1 y).1) hΨ_meas hj_anti.measurable]
        exact rieszFunctional_eq_zero_of_ae_zero_left ⟨hvan.2, hvan.1⟩ hf₂_0
          fun x ↦ (hc.2.2.1 x).1
      exact hpos_lhs.ne' h0
    -- Setup swapped data `(f₂, b₁)` to deduce `J(b₁, f₂*) ≤ J(b₁, b₂)`
    have hcb := centeredBall_indicators_mem_constraintSet (E := E) hk₁ hl₁ hk₂ hl₂
    have hc_swap : InConstraintSet k₂ l₂ k₁ l₁ f₂ b₁ :=
      ⟨hc.2.1, hcb.1, hc.2.2.2.1, hcb.2.2.1, hc.2.2.2.2.2, hcb.2.2.2.2.1⟩
    have hborel_swap : IsBorelOnNonneg (fun a b ↦ Ψ b a) :=
      hborel.comp
        (((measurable_snd.comp measurable_subtype_coe).prodMk
          (measurable_fst.comp measurable_subtype_coe)).codRestrict
            (s := s_nonneg) fun p ↦ ⟨p.2.2, p.2.1⟩)
    have hvan_swap : VanishesAtHyperplanes (fun a b ↦ Ψ b a) := ⟨hvan.2, hvan.1⟩
    have hsup_swap : IsSupermodular (fun a b ↦ Ψ b a) := fun a b c d ha hab hc' hcd ↦ by
      have h := hsup hc' hcd ha hab; linarith
    have hsub_swap : SubhomogeneousFirstDiff (fun a b ↦ Ψ b a) := fun x a₁ a₂ t hx ha₁ ha₂ ht₀ ht₁ ↦
      hsub₂ hx ha₁ ha₂ ht₀ ht₁
    have hswap_mid : rieszFunctional Ψ j b₁ (schwarzSymm f₂) =
        rieszFunctional (fun a b ↦ Ψ b a) j (schwarzSymm f₂) (schwarzSymm b₁) := by
      rw [schwarzSymm_centeredBall_indicator hk₁ hl₁]
      exact rieszFunctional_swap Ψ j b₁ (schwarzSymm f₂) hcb.1 (measurable_schwarzSymm f₂)
        (fun x ↦ (hcb.2.2.1 x).1) (schwarzSymm_nonneg f₂) hΨ_meas hj_anti.measurable
    have hswap_rhs : rieszFunctional Ψ j b₁ b₂ =
        rieszFunctional (fun a b ↦ Ψ b a) j b₂ (schwarzSymm b₁) := by
      rw [schwarzSymm_centeredBall_indicator hk₁ hl₁]
      exact rieszFunctional_swap Ψ j b₁ b₂ hcb.1 hcb.2.1
        (fun x ↦ (hcb.2.2.1 x).1) (fun y ↦ (hcb.2.2.2.1 y).1) hΨ_meas hj_anti.measurable
    have hfin_swap : rieszFunctional (fun a b ↦ Ψ b a) j b₂ (schwarzSymm b₁) < ⊤ :=
      hswap_rhs ▸ hfin
    have h_step3 : rieszFunctional Ψ j b₁ (schwarzSymm f₂) ≤ rieszFunctional Ψ j b₁ b₂ := by
      rw [hswap_mid, hswap_rhs]
      exact rieszFunctional_le_centeredBall_left_of_fin hk₂ hl₂ hk₁ hborel_swap
        hvan_swap hsup_swap hsub_swap hj_r hc_swap hfin_swap
    have hfin_mid : rieszFunctional Ψ j b₁ (schwarzSymm f₂) < ⊤ := h_step3.trans_lt hfin
    have h_step2 : rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) ≤
        rieszFunctional Ψ j b₁ (schwarzSymm f₂) :=
      rieszFunctional_le_centeredBall_left_of_fin hk₁ hl₁ hk₂ hborel hvan hsup hsub₁
        hj_r hc hfin_mid
    have h_step1 : rieszFunctional Ψ j f₁ f₂ ≤
        rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) :=
      rieszFunctional_le_schwarzRearrangement hcont hvan hsup hj_r
        hc.vanishesAtInfinity_left hc.vanishesAtInfinity_right
    have heq_1 : rieszFunctional Ψ j f₁ f₂ =
        rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) :=
      le_antisymm h_step1 ((h_step2.trans h_step3).trans heq.symm.le)
    have heq_2 : rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) =
        rieszFunctional Ψ j b₁ (schwarzSymm f₂) :=
      le_antisymm h_step2 (h_step3.trans (heq.symm.trans heq_1).le)
    have heq_3 : rieszFunctional Ψ j b₁ (schwarzSymm f₂) = rieszFunctional Ψ j b₁ b₂ :=
      le_antisymm h_step3 ((heq.symm.trans heq_1).trans heq_2).le
    have h_symm₁ : schwarzSymm f₁ =ᵐ[volume] b₁ :=
      rieszFunctional_eq_centeredBall_left_imp_ae_eq hk₁ hl₁ hk₂ hborel hvan hstrict_sup
        hstrict_sub₁ hj hc hf₂_ne hfin_mid heq_2
    have hb₁_ne : ¬ (b₁ =ᵐ[volume] 0) := by
      intro hb₁_0
      have hvol0 : volume (centeredBall E (l₁ / k₁)) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hb₁_0
        simp only [mem_compl_iff, mem_ofPred_eq, Pi.zero_apply, b₁, indicator_of_mem hx]
        exact hk₁.ne'
      rw [volume_centeredBall (div_pos hl₁ hk₁).le] at hvol0
      exact (ENNReal.ofReal_pos.mpr (div_pos hl₁ hk₁)).ne' hvol0
    have hstrict_sup_swap : IsStrictSupermodular (fun a b ↦ Ψ b a) :=
      fun a b c d ha hab hc' hcd ↦ by
        have h := hstrict_sup hc' hcd ha hab; linarith
    have hstrict_sub_swap : StrictSubhomogeneousFirstDiff (fun a b ↦ Ψ b a) :=
      fun x a₁ a₂ t hx ha₁ ha₂ ht₀ ht₁ ↦ hstrict_sub₂ hx ha₁ ha₂ ht₀ ht₁
    have h_symm₂ : schwarzSymm f₂ =ᵐ[volume] b₂ :=
      rieszFunctional_eq_centeredBall_left_imp_ae_eq hk₂ hl₂ hk₁ hborel_swap hvan_swap
        hstrict_sup_swap hstrict_sub_swap hj hc_swap hb₁_ne hfin_swap
        (hswap_mid.symm.trans (heq_3.trans hswap_rhs))
    obtain ⟨x₀, hf₁_trans, hf₂_trans⟩ :=
      (rieszFunctional_eq_schwarzRearrangement_iff hcont hvan hstrict_sup hj
        hc.vanishesAtInfinity_left hf₁_ne hc.vanishesAtInfinity_right hf₂_ne
        (heq_2.trans_lt hfin_mid)).mp heq_1
    have hqmp := (measurePreserving_sub_right (volume : Measure E) x₀).quasiMeasurePreserving
    refine ⟨x₀, hf₁_trans.trans ?_, hf₂_trans.trans ?_⟩
    · exact hqmp.ae_eq_comp h_symm₁
    · exact hqmp.ae_eq_comp h_symm₂
  · rintro ⟨x₀, hf₁_eq, hf₂_eq⟩
    rw [rieszFunctional_congr_ae hf₁_eq hf₂_eq, rieszFunctional_translate]

private lemma continuousOn_Ici_of_forall_uIcc' {f : ℝ → ℝ}
    (hf : ∀ a : ℝ, 0 ≤ a → ContinuousOn f (uIcc 0 a)) : ContinuousOn f (Ici 0) := by
  intro y hy
  have hy0 : 0 ≤ y := hy
  have hy1 : 0 ≤ y + 1 := by linarith
  have hsub : Ici (0 : ℝ) ∩ Iio (y + 1) ⊆ uIcc 0 (y + 1) := by
    rw [uIcc_of_le hy1]
    exact fun z hz ↦ ⟨hz.1, hz.2.le⟩
  exact (((hf (y + 1) hy1).mono hsub) y ⟨hy, lt_add_one y⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one y)))

/-- **Main Result (uniqueness under Remark 1 hypotheses)**: equality characterization when `Ψ`
is separately continuous and satisfies Luzin's condition `(N)` in each variable. -/
theorem rieszFunctional_eq_centeredBalls_iff_of_continuous_luzinN {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ}
    (hvan : VanishesAtHyperplanes Ψ) (hstrict_sup : IsStrictSupermodular Ψ)
    (hstrict_sub₁ : StrictSubhomogeneousFirstDiff Ψ)
    (hstrict_sub₂ : StrictSubhomogeneousSecondDiff Ψ)
    (hcont₁ : ∀ s₂ : ℝ, 0 ≤ s₂ → ∀ a : ℝ, 0 ≤ a →
      ContinuousOn (fun u : ℝ ↦ Ψ u s₂) (uIcc 0 a))
    (hluz₁ : ∀ s₂ : ℝ, 0 ≤ s₂ → ∀ a : ℝ, 0 ≤ a →
      HasLuzinNPropertyOn (fun u : ℝ ↦ Ψ u s₂) (uIcc 0 a))
    (hcont₂ : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      ContinuousOn (fun u : ℝ ↦ Ψ s₁ u) (uIcc 0 b))
    (hluz₂ : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      HasLuzinNPropertyOn (fun u : ℝ ↦ Ψ s₁ u) (uIcc 0 b))
    {j : ℝ → ℝ} (hj : IsStrictRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂)
    (hfin : rieszFunctional Ψ j
      ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
      ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) < ⊤) :
    rieszFunctional Ψ j f₁ f₂ =
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
        ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) ↔
      ∃ x₀ : E,
        f₁ =ᵐ[volume]
          (fun x : E ↦ ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (x - x₀)) ∧
        f₂ =ᵐ[volume]
          (fun y : E ↦ ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) (y - x₀)) := by
  let _ := hluz₁
  let _ := hluz₂
  have hcont := continuousOn_of_isSupermodular_separate hvan hstrict_sup.isSupermodular
    (fun y hy ↦ continuousOn_Ici_of_forall_uIcc' fun a ha ↦ hcont₁ y hy a ha)
    (fun x hx ↦ continuousOn_Ici_of_forall_uIcc' fun b hb ↦ hcont₂ x hx b hb)
  exact rieszFunctional_eq_centeredBalls_iff hk₁ hl₁ hk₂ hl₂ hcont hvan hstrict_sup
    hstrict_sub₁ hstrict_sub₂ hj hc hfin

end UniquenessProofs

section NonVacuity

/-- **Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: verifies that the
canonical integrand `Ψ(s₁, s₂) = s₁^2 * s₂^2`, exponential Riesz kernel `j(r) = exp(-r)`, and
centered unit-volume ball indicators on `ℝ²` satisfy every hypothesis of both the general
maximization theorem (`rieszFunctional_le_centeredBalls`) and the strict uniqueness theorem
(`rieszFunctional_eq_centeredBalls_iff`), with finite strictly positive functional value. -/
theorem nonvacuity_witness_euclidean2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ψ : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ s₁ ^ 2 * s₂ ^ 2
    let j : ℝ → ℝ := fun r ↦ Real.exp (-r)
    let b : E → ℝ := (centeredBall E 1).indicator (fun _ ↦ 1)
    ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
    VanishesAtHyperplanes Ψ ∧
    IsStrictSupermodular Ψ ∧
    StrictSubhomogeneousFirstDiff Ψ ∧
    StrictSubhomogeneousSecondDiff Ψ ∧
    IsStrictRieszKernel j ∧
    InConstraintSet 1 1 1 1 b b ∧
    0 < rieszFunctional Ψ j b b ∧
    rieszFunctional Ψ j b b < ⊤ := by
  intro E Ψ j b
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    ((continuous_fst.pow 2).mul (continuous_snd.pow 2)).continuousOn
  have hvan : VanishesAtHyperplanes Ψ := ⟨fun s₁ _ ↦ by simp [Ψ], fun s₂ _ ↦ by simp [Ψ]⟩
  have hstrict_sup : IsStrictSupermodular Ψ := by
    intro a b' c d ha hab hc hcd
    have h1 : 0 < b' ^ 2 - a ^ 2 := by nlinarith
    have h2 : 0 < d ^ 2 - c ^ 2 := by nlinarith
    have hfac : Ψ b' d - Ψ b' c - Ψ a d + Ψ a c = (b' ^ 2 - a ^ 2) * (d ^ 2 - c ^ 2) := by
      dsimp only [Ψ]; ring
    rw [hfac]
    exact mul_pos h1 h2
  have hstrict_sub₁ : StrictSubhomogeneousFirstDiff Ψ := by
    intro x b₁ b₂ t hx hb₁ hb₂ ht₀ ht₁
    have h1 : 0 < b₂ ^ 2 - b₁ ^ 2 := by nlinarith
    have hfac : Ψ (t * x) b₂ - t * Ψ x b₂ - Ψ (t * x) b₁ + t * Ψ x b₁ =
        t * (t - 1) * x ^ 2 * (b₂ ^ 2 - b₁ ^ 2) := by
      dsimp only [Ψ]; ring
    rw [hfac]
    have hxsq : 0 < x ^ 2 := sq_pos_of_pos hx
    have hneg : t * (t - 1) < 0 := mul_neg_of_pos_of_neg ht₀ (sub_neg.mpr ht₁)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hxsq) h1
  have hstrict_sub₂ : StrictSubhomogeneousSecondDiff Ψ := by
    intro y a₁ a₂ t hy ha₁ ha₂ ht₀ ht₁
    have h1 : 0 < a₂ ^ 2 - a₁ ^ 2 := by nlinarith
    have hfac : Ψ a₂ (t * y) - t * Ψ a₂ y - Ψ a₁ (t * y) + t * Ψ a₁ y =
        t * (t - 1) * y ^ 2 * (a₂ ^ 2 - a₁ ^ 2) := by
      dsimp only [Ψ]; ring
    rw [hfac]
    have hysq : 0 < y ^ 2 := sq_pos_of_pos hy
    have hneg : t * (t - 1) < 0 := mul_neg_of_pos_of_neg ht₀ (sub_neg.mpr ht₁)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hysq) h1
  have hj : IsStrictRieszKernel j :=
    ⟨fun r _ ↦ (Real.exp_pos _).le, fun r₁ _ r₂ _ hlt ↦ Real.exp_lt_exp.mpr (neg_lt_neg hlt)⟩
  have hc : InConstraintSet 1 1 1 1 b b := by
    simpa only [b, div_one] using
      centeredBall_indicators_mem_constraintSet (E := E)
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  have hpos : 0 < rieszFunctional Ψ j b b := by
    simpa only [b, div_one] using
      rieszFunctional_centeredBalls_pos (E := E)
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one hvan hstrict_sup hj
  have hfin : rieszFunctional Ψ j b b < ⊤ := by
    let B : Set E := centeredBall E 1
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hB_vol : volume B = 1 := by
      rw [volume_centeredBall zero_le_one, ENNReal.ofReal_one]
    have hle : rieszFunctional Ψ j b b ≤ ∫⁻ _x in B, ∫⁻ _y in B, (1 : ℝ≥0∞) := by
      simp only [rieszFunctional_def]
      rw [← lintegral_indicator hB_meas]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ B
      · simp only [hx, indicator_of_mem]
        rw [← lintegral_indicator hB_meas]
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ B
        · simp only [b, B, Ψ, j, hx, hy, indicator_of_mem, one_pow, mul_one, one_mul]
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
        · simp [b, B, Ψ, hx, hy]
      · simp [b, B, Ψ, hx]
    refine hle.trans_lt ?_
    simp only [setLIntegral_const, hB_vol, one_mul]
    exact ENNReal.one_lt_top
  exact ⟨hcont, hvan, hstrict_sup, hstrict_sub₁, hstrict_sub₂, hj, hc, hpos, hfin⟩

end NonVacuity

end Papers.arxiv_0903_2821
