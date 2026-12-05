module

public import Papers.arxiv_0904_0538.AppendixIntegrals

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Appendix Continuous Volume Lower Bound and Hyperbolic Lattice-to-Weight Equivalence

Matching asymptotic lower bounds for the continuous hyperbolic volume `continuousQuadVolume` and
global two-sided comparisons between the discrete hyperbolic quadruple count `hyperbolicQuadCount`
and the five-regime tail weight `completeTailWeight` across all `0 < α ≤ β ≤ 1` for the Appendix
(`\label{app}`, eqs. `(A.1)`–`(A.6)`) of Allan Gut and Ulrich Stadtmüller, *Cesàro summation for
random fields* (`arXiv:0904.0538v1`):

* **Continuous volume lower bound (`0 < α ≤ β ≤ 1`)**:
  `exists_pos_completeTailWeight_le_continuousQuadVolume`.
* **Discrete-to-continuous unit-box comparisons (`0 < α ≤ β ≤ 1`)**:
  `continuousQuadVolume_le_hyperbolicQuadCount` and
  `hyperbolicQuadCount_le_sixteen_mul_continuousQuadVolume`.
* **Two-sided discrete quadruple-count bounds (`(A.6)`, `\label{dreid}`, `0 < α ≤ β ≤ 1`)**:
  `hyperbolicQuadCount_le_completeTailWeight` and
  `exists_pos_completeTailWeight_le_hyperbolicQuadCount`.

## Main declarations

* `Papers.«arxiv-0904.0538».exists_pos_completeTailWeight_le_continuousQuadVolume`,
  `Papers.«arxiv-0904.0538».continuousQuadVolume_le_hyperbolicQuadCount`,
  `Papers.«arxiv-0904.0538».hyperbolicQuadCount_le_sixteen_mul_continuousQuadVolume`,
  `Papers.«arxiv-0904.0538».hyperbolicQuadCount_le_completeTailWeight`,
  `Papers.«arxiv-0904.0538».exists_pos_completeTailWeight_le_hyperbolicQuadCount`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Appendix `\label{app}`):
* Equations `(A.1)`–`(A.6)` (`\label{dreia}`–`\label{dreid}`): integral-test comparison between
  discrete quadruple counts and continuous hyperbolic integrals across all five `(α, β)` regimes.

## Formalization notes

None in this module (see `AppendixIntegrals.lean` for `(A.4)`).
-/

public section

namespace Papers.arxiv_0904_0538

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Matching lower bound for `continuousQuadVolume` -/

private lemma exp_one_le_sixteen : Real.exp 1 ≤ 16 := by
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹) hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma cesaroLogPlus_eq_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    cesaroLogPlus x = Real.log x := by
  rw [cesaroLogPlus_def, max_eq_left]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (exp_one_le_sixteen.trans hx)

private lemma rpow_quarter_bounds {x : ℝ} (hx : 16 ≤ x) :
    2 ≤ x ^ (1 / 4 : ℝ) ∧ x ^ (1 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) ∧ x ^ (3 / 4 : ℝ) ≤ x := by
  have hx1 : 1 ≤ x := by linarith
  have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
  refine ⟨h16.trans_le (Real.rpow_le_rpow (by norm_num) hx (by norm_num)),
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num), ?_⟩
  conv_rhs => rw [← Real.rpow_one x]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

private lemma rpow_quarter_le_div {x y : ℝ} (hx : 16 ≤ x)
    (hy : y ∈ Set.Icc (x ^ (1 / 4 : ℝ)) (x ^ (3 / 4 : ℝ))) :
    2 ≤ y ∧ 2 ≤ x / y ∧ x ^ (1 / 4 : ℝ) ≤ x / y := by
  obtain ⟨h2q, _, _⟩ := rpow_quarter_bounds hx
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le two_pos (h2q.trans hy.1)
  have hdiv : x ^ (1 / 4 : ℝ) ≤ x / y := by
    have h1 : x ^ (1 / 4 : ℝ) * y ≤ x := by
      calc
        x ^ (1 / 4 : ℝ) * y ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hy.2 (by positivity)
        _ = x := by
          rw [← Real.rpow_add hx0, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    exact (le_div_iff₀ hy0).mpr h1
  exact ⟨h2q.trans hy.1, h2q.trans hdiv, hdiv⟩

private lemma integral_inv_quarter_three_quarters {x : ℝ} (hx : 16 ≤ x) :
    (∫ y in (x ^ (1 / 4 : ℝ))..(x ^ (3 / 4 : ℝ)), y⁻¹) = (1 / 2 : ℝ) * Real.log x := by
  have hx0 : 0 < x := by linarith
  rw [integral_inv_of_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hx0 _),
    ← Real.rpow_sub hx0, show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num, Real.log_rpow hx0]

private lemma intervalIntegral_mono_subinterval {f : ℝ → ℝ} {a₁ a₂ b₂ b₁ : ℝ}
    (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₂) (hb : b₂ ≤ b₁)
    (hf : IntervalIntegrable f volume a₁ b₁) (hnn : ∀ t ∈ Set.Icc a₁ b₁, 0 ≤ f t) :
    (∫ t in a₂..b₂, f t) ≤ ∫ t in a₁..b₁, f t := by
  have hsub1 : Set.uIcc a₁ a₂ ⊆ Set.uIcc a₁ b₁ := by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc_right (hab.trans hb)
  have hsub2 : Set.uIcc a₂ b₂ ⊆ Set.uIcc a₁ b₁ := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc ha hb
  have hsub3 : Set.uIcc b₂ b₁ ⊆ Set.uIcc a₁ b₁ := by
    rw [Set.uIcc_of_le hb, Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc_left (ha.trans hab)
  have hsub12 : Set.uIcc a₁ b₂ ⊆ Set.uIcc a₁ b₁ := by
    rw [Set.uIcc_of_le (ha.trans hab), Set.uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc_right hb
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set hsub12) (hf.mono_set hsub3)
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set hsub1) (hf.mono_set hsub2)
  have hnn1 : 0 ≤ ∫ t in a₁..a₂, f t := intervalIntegral.integral_nonneg ha fun t ht ↦
    hnn t ⟨ht.1, ht.2.trans (hab.trans hb)⟩
  have hnn3 : 0 ≤ ∫ t in b₂..b₁, f t := intervalIntegral.integral_nonneg hb fun t ht ↦
    hnn t ⟨(ha.trans hab).trans ht.1, ht.2⟩
  linarith

private lemma continuousOn_uncurry_div_mul_inv {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (x : ℝ) {a b : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ ↦ G y (x / y) * y⁻¹) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have hne : ∀ y ∈ Set.Icc a b, y ≠ 0 := fun y hy ↦
    (lt_of_lt_of_le zero_lt_one (ha1.trans hy.1)).ne'
  have hdiv : ContinuousOn (fun y : ℝ ↦ x / y) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id hne
  have hinv : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Set.Icc a b) := continuousOn_id.inv₀ hne
  exact (hG.comp_continuousOn (continuousOn_id.prodMk hdiv)).mul hinv

private lemma kernelBasis_prod_inv_integral_lower {α β x a b K : ℝ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbx : b ≤ x)
    (hlo : ∀ y ∈ Set.Icc a b, K ≤ cesaroKernelBasis α y * cesaroKernelBasis β (x / y)) :
    K * (∫ y in a..b, y⁻¹) ≤
      ∫ y in a..b, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹ := by
  have hint_lhs : IntervalIntegrable (fun y : ℝ ↦ K * y⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun y hy ↦
      (lt_of_lt_of_le zero_lt_one (ha1.trans hy.1)).ne')
  let B : ℝ → ℝ → ℝ := fun z w ↦ cesaroKernelBasis α (max z 1) * cesaroKernelBasis β (max w 1)
  have hB_cont : Continuous B.uncurry :=
    ((continuous_cesaroKernelBasis_max α).comp continuous_fst).mul
      ((continuous_cesaroKernelBasis_max β).comp continuous_snd)
  have hint_rhs : IntervalIntegrable
      (fun y : ℝ ↦ cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹) volume a b := by
    refine (continuousOn_uncurry_div_mul_inv hB_cont x ha1 hab).intervalIntegrable.congr
      fun y hy ↦ ?_
    rw [Set.uIoc_of_le hab] at hy
    have hy1 : 1 ≤ y := ha1.trans hy.1.le
    have hxy1 : 1 ≤ x / y := (one_le_div (by linarith)).mpr (hy.2.trans hbx)
    dsimp only [B]; rw [max_eq_left hy1, max_eq_left hxy1]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab hint_lhs hint_rhs fun y hy ↦
    mul_le_mul_of_nonneg_right (hlo y hy) (inv_nonneg.mpr (by linarith [hy.1]))

private lemma inner_kernelBasis_lower {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) :
    ∃ c > 0, ∀ x : ℝ, 16 ≤ x →
      ∃ a b : ℝ, 1 ≤ a ∧ a ≤ b ∧ b ≤ x ∧
        (∀ y ∈ Set.Icc a b, 2 ≤ y ∧ 2 ≤ x / y) ∧
        c * (completeTailWeight α β x / x) ≤
          ∫ y in a..b, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹ := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  rcases lt_trichotomy α (1 / 2) with hα_lt | rfl | hα_gt
  · rcases hαβ.lt_or_eq with hαβ_lt | rfl
    · -- Regime 1: α < 1/2 and α < β, integrate over [x/4, x/2]
      let c : ℝ := (4 : ℝ) ^ (1 - 1 / α) * cesaroKernelBasis β 2 * Real.log 2
      have hc : 0 < c := mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (cesaroKernelBasis_pos β le_rfl)) (Real.log_pos (by norm_num))
      refine ⟨c, hc, fun x hx ↦ ⟨x / 4, x / 2, by linarith, by linarith, by linarith,
        fun y hy ↦ ⟨by linarith [hy.1], ?_⟩, ?_⟩⟩
      · exact (le_div_iff₀ (by linarith [hy.1])).mpr (by linarith [hy.2])
      · have hx0 : 0 < x := by linarith
        have hinv : (∫ y in (x / 4)..(x / 2), y⁻¹) = Real.log 2 := by
          rw [integral_inv_of_pos (by linarith) (by linarith),
            show (x / 2) / (x / 4) = 2 by field_simp [hx0.ne']; ring]
        let K : ℝ := (4 : ℝ) ^ (1 - 1 / α) * cesaroKernelBasis β 2 * (x ^ (1 / α - 1))
        have hstep := kernelBasis_prod_inv_integral_lower (α := α) (β := β) (x := x)
          (a := x / 4) (b := x / 2) (K := K) (by linarith) (by linarith) (by linarith) ?_
        · rw [hinv] at hstep
          rw [completeTailWeight_lt_half_of_lt hα_lt hαβ_lt, max_eq_left hx0.le]
          exact hstep.trans_eq' (by dsimp [c, K]; rw [Real.rpow_sub hx0, Real.rpow_one]; ring)
        · intro y hy
          have hexp : 0 ≤ 1 / α - 1 := by
            have : 2 < 1 / α := (lt_div_iff₀ hα0).mpr (by linarith)
            linarith
          have hy_α : (4 : ℝ) ^ (1 - 1 / α) * x ^ (1 / α - 1) ≤ cesaroKernelBasis α y := by
            rw [cesaroKernelBasis_def, ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h]
            have h1 : (x / 4) ^ (1 / α - 1) ≤ y ^ (1 / α - 1) :=
              Real.rpow_le_rpow (by linarith) hy.1 hexp
            have h2 : (x / 4) ^ (1 / α - 1) = (4 : ℝ) ^ (1 - 1 / α) * x ^ (1 / α - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hx0.le (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              ring_nf
            exact h2 ▸ h1
          have hxy2 : 2 ≤ x / y := (le_div_iff₀ (by linarith [hy.1])).mpr (by linarith [hy.2])
          have hy_β : cesaroKernelBasis β 2 ≤ cesaroKernelBasis β (x / y) :=
            cesaroKernelBasis_mono hβ0 (by norm_num : (1 : ℝ) ≤ 2)
              (by linarith : (1 : ℝ) ≤ x / y) hxy2
          exact (mul_le_mul hy_α hy_β (cesaroKernelBasis_nonneg β (by norm_num))
            (cesaroKernelBasis_nonneg α (by linarith [hy.1]))).trans_eq' (by dsimp [K]; ring)
    · -- Regime 2: α = β < 1/2, integrate over [x^(1/4), x^(3/4)]
      refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
      obtain ⟨h2q, hqq, hqx⟩ := rpow_quarter_bounds hx
      have hx0 : 0 < x := by linarith
      refine ⟨x ^ (1 / 4 : ℝ), x ^ (3 / 4 : ℝ), by linarith, hqq, hqx,
        fun y hy ↦ ⟨(rpow_quarter_le_div hx hy).1, (rpow_quarter_le_div hx hy).2.1⟩, ?_⟩
      have hstep := kernelBasis_prod_inv_integral_lower (α := α) (β := α) (x := x)
        (a := x ^ (1 / 4 : ℝ)) (b := x ^ (3 / 4 : ℝ)) (K := x ^ (1 / α - 1))
        (by linarith) hqq hqx fun y hy ↦ by
          have hy0 : 0 < y := lt_of_lt_of_le two_pos (h2q.trans hy.1)
          rw [cesaroKernelBasis_def, cesaroKernelBasis_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h,
            ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h,
            ← Real.mul_rpow hy0.le (div_nonneg hx0.le hy0.le), mul_div_cancel₀ _ hy0.ne']
      rw [integral_inv_quarter_three_quarters hx] at hstep
      rw [completeTailWeight_lt_half_of_eq hα_lt, max_eq_left hx0.le,
        cesaroLogPlus_eq_log_of_sixteen_le hx]
      refine hstep.trans_eq' ?_
      rw [Real.rpow_sub hx0, Real.rpow_one]
      ring
  · rcases hαβ.eq_or_lt with hβ_eq | hβ_gt
    · -- Regime 3: α = β = 1/2, integrate over [x^(1/4), x^(3/4)]
      subst hβ_eq
      refine ⟨1 / 32, by norm_num, fun x hx ↦ ?_⟩
      obtain ⟨h2q, hqq, hqx⟩ := rpow_quarter_bounds hx
      have hx0 : 0 < x := by linarith
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      refine ⟨x ^ (1 / 4 : ℝ), x ^ (3 / 4 : ℝ), by linarith, hqq, hqx,
        fun y hy ↦ ⟨(rpow_quarter_le_div hx hy).1, (rpow_quarter_le_div hx hy).2.1⟩, ?_⟩
      have hstep := kernelBasis_prod_inv_integral_lower (α := 1 / 2) (β := 1 / 2) (x := x)
        (a := x ^ (1 / 4 : ℝ)) (b := x ^ (3 / 4 : ℝ)) (K := (1 / 16 : ℝ) * x * Real.log x ^ 2)
        (by linarith) hqq hqx fun y hy ↦ by
          obtain ⟨hy2, _, hxy_q⟩ := rpow_quarter_le_div hx hy
          have hy0 : 0 < y := by linarith
          have hly : (1 / 4 : ℝ) * Real.log x ≤ Real.log y := by
            rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hy.1
          have hlxy : (1 / 4 : ℝ) * Real.log x ≤ Real.log (x / y) := by
            rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxy_q
          have h12 : cesaroKernelBasis (1 / 2) y = y * Real.log y := by
            norm_num [cesaroKernelBasis_def]
          have h12' : cesaroKernelBasis (1 / 2) (x / y) = (x / y) * Real.log (x / y) := by
            norm_num [cesaroKernelBasis_def]
          rw [h12, h12']
          calc
            (1 / 16 : ℝ) * x * Real.log x ^ 2
              = x * (((1 / 4 : ℝ) * Real.log x) * ((1 / 4 : ℝ) * Real.log x)) := by ring
            _ ≤ x * (Real.log y * Real.log (x / y)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hly hlxy (by positivity) (Real.log_nonneg (by linarith))) hx0.le
            _ = y * Real.log y * (x / y * Real.log (x / y)) := by
                have hmul : y * (x / y) = x := mul_div_cancel₀ x hy0.ne'
                calc
                  x * (Real.log y * Real.log (x / y))
                    = (y * (x / y)) * (Real.log y * Real.log (x / y)) := by rw [hmul]
                  _ = y * Real.log y * (x / y * Real.log (x / y)) := by ring
      rw [integral_inv_quarter_three_quarters hx] at hstep
      rw [completeTailWeight_half_half, max_eq_left hx0.le,
        cesaroLogPlus_eq_log_of_sixteen_le hx]
      refine hstep.trans_eq' ?_
      field_simp [hx0.ne']; ring
    · -- Regime 4: α = 1/2 < β, integrate over [x^(1/4), x^(3/4)]
      refine ⟨1 / 8, by norm_num, fun x hx ↦ ?_⟩
      obtain ⟨h2q, hqq, hqx⟩ := rpow_quarter_bounds hx
      have hx0 : 0 < x := by linarith
      refine ⟨x ^ (1 / 4 : ℝ), x ^ (3 / 4 : ℝ), by linarith, hqq, hqx,
        fun y hy ↦ ⟨(rpow_quarter_le_div hx hy).1, (rpow_quarter_le_div hx hy).2.1⟩, ?_⟩
      have hstep := kernelBasis_prod_inv_integral_lower (α := 1 / 2) (β := β) (x := x)
        (a := x ^ (1 / 4 : ℝ)) (b := x ^ (3 / 4 : ℝ)) (K := (1 / 4 : ℝ) * x * Real.log x)
        (by linarith) hqq hqx fun y hy ↦ by
          obtain ⟨hy2, _, _⟩ := rpow_quarter_le_div hx hy
          have hy0 : 0 < y := by linarith
          have hly : (1 / 4 : ℝ) * Real.log x ≤ Real.log y := by
            rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hy.1
          have h12 : cesaroKernelBasis (1 / 2) y = y * Real.log y := by
            norm_num [cesaroKernelBasis_def]
          have hb_eq : cesaroKernelBasis β (x / y) = x / y := by
            rw [cesaroKernelBasis_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ_gt.le),
              ite_eq_right_iff.mpr fun h ↦ absurd h hβ_gt.ne']
          rw [h12, hb_eq]
          calc
            (1 / 4 : ℝ) * x * Real.log x = x * ((1 / 4 : ℝ) * Real.log x) := by ring
            _ ≤ x * Real.log y := mul_le_mul_of_nonneg_left hly hx0.le
            _ = y * Real.log y * (x / y) := by
                have hmul : y * (x / y) = x := mul_div_cancel₀ x hy0.ne'
                calc
                  x * Real.log y = (y * (x / y)) * Real.log y := by rw [hmul]
                  _ = y * Real.log y * (x / y) := by ring
      rw [integral_inv_quarter_three_quarters hx] at hstep
      rw [completeTailWeight_half_gt hβ_gt, max_eq_left hx0.le,
        cesaroLogPlus_eq_log_of_sixteen_le hx]
      refine hstep.trans_eq' ?_
      field_simp [hx0.ne']; ring
  · -- Regime 5: 1/2 < α ≤ β, integrate over [x^(1/4), x^(3/4)]
    have hβ_gt : 1 / 2 < β := lt_of_lt_of_le hα_gt hαβ
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    obtain ⟨h2q, hqq, hqx⟩ := rpow_quarter_bounds hx
    have hx0 : 0 < x := by linarith
    refine ⟨x ^ (1 / 4 : ℝ), x ^ (3 / 4 : ℝ), by linarith, hqq, hqx,
      fun y hy ↦ ⟨(rpow_quarter_le_div hx hy).1, (rpow_quarter_le_div hx hy).2.1⟩, ?_⟩
    have hstep := kernelBasis_prod_inv_integral_lower (α := α) (β := β) (x := x)
      (a := x ^ (1 / 4 : ℝ)) (b := x ^ (3 / 4 : ℝ)) (K := x)
      (by linarith) hqq hqx fun y hy ↦ by
        have hy0 : 0 < y := lt_of_lt_of_le two_pos (h2q.trans hy.1)
        have ha_eq : cesaroKernelBasis α y = y := by
          rw [cesaroKernelBasis_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα_gt.le),
            ite_eq_right_iff.mpr fun h ↦ absurd h hα_gt.ne']
        have hb_eq : cesaroKernelBasis β (x / y) = x / y := by
          rw [cesaroKernelBasis_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ_gt.le),
            ite_eq_right_iff.mpr fun h ↦ absurd h hβ_gt.ne']
        rw [ha_eq, hb_eq, mul_div_cancel₀ _ hy0.ne']
    rw [integral_inv_quarter_three_quarters hx] at hstep
    rw [completeTailWeight_gt_half hα_gt, max_eq_left hx0.le,
      cesaroLogPlus_eq_log_of_sixteen_le hx]
    refine hstep.trans_eq' ?_
    field_simp [hx0.ne']

/-- Matching asymptotic lower bound for the continuous hyperbolic volume `continuousQuadVolume`
across all `0 < α ≤ β ≤ 1` (`(A.1)`–`(A.6)`, `\label{dreid}`). -/
theorem exists_pos_completeTailWeight_le_continuousQuadVolume {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    ∃ c > 0, ∃ T₀ ≥ (1 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * completeTailWeight α β T ≤ continuousQuadVolume α β T := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  obtain ⟨c₁α, c₂α, hc₁α, hc₁₂α, hup_α, hlo_α⟩ :=
    exists_pos_cesaroUnitFactor_bounds hα0 (hαβ.trans hβ1)
  obtain ⟨c₁β, c₂β, hc₁β, hc₁₂β, hup_β, hlo_β⟩ := exists_pos_cesaroUnitFactor_bounds hβ0 hβ1
  have hc₂α : 0 < c₂α := lt_of_lt_of_le hc₁α hc₁₂α
  have hc₂β : 0 < c₂β := lt_of_lt_of_le hc₁β hc₁₂β
  obtain ⟨c₀, hc₀, hinner⟩ := inner_kernelBasis_lower hα0 hαβ
  let U : ℝ → ℝ → ℝ := fun z w ↦ cesaroUnitFactor α (max z 1) * cesaroUnitFactor β (max w 1)
  have hU_cont : Continuous U.uncurry :=
    ((continuous_cesaroUnitFactor_max hα0).comp continuous_fst).mul
      ((continuous_cesaroUnitFactor_max hβ0).comp continuous_snd)
  let B : ℝ → ℝ → ℝ := fun z w ↦ cesaroKernelBasis α (max z 1) * cesaroKernelBasis β (max w 1)
  have hB_cont : Continuous B.uncurry :=
    ((continuous_cesaroKernelBasis_max α).comp continuous_fst).mul
      ((continuous_cesaroKernelBasis_max β).comp continuous_snd)
  let K₂ : ℝ := max ((2 : ℝ) ^ (1 / α)) ((2 : ℝ) ^ 2) * (cesaroLogPlus 2 + 1) ^ 3
  have hK₂ : 0 < K₂ := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (pow_pos (by linarith [one_le_cesaroLogPlus (2 : ℝ)]) 3)
  let c : ℝ := c₁α * c₁β * c₀ / (2 * K₂)
  refine ⟨c, by positivity, 32, by norm_num, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := by linarith
  let M : ℝ := c₂α * c₂β * (cesaroKernelBasis α T * cesaroKernelBasis β T)
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
    (mul_nonneg (cesaroKernelBasis_nonneg α hT1) (cesaroKernelBasis_nonneg β hT1))
  have hU_bdd : ∀ z w, 1 ≤ z → z ≤ T → 1 ≤ w → w ≤ T →
      cesaroUnitFactor α z * cesaroUnitFactor β w ≤ M := fun z w hz1 hzT hw1 hwT ↦ by
    have h1 := mul_le_mul (hup_α z hz1) (hup_β w hw1) (cesaroUnitFactor_nonneg hβ0 hw1)
      (mul_nonneg hc₂α.le (cesaroKernelBasis_nonneg α hz1))
    have h2 := mul_le_mul (cesaroKernelBasis_mono hα0 hz1 hT1 hzT)
      (cesaroKernelBasis_mono hβ0 hw1 hT1 hwT)
      (cesaroKernelBasis_nonneg β hw1) (cesaroKernelBasis_nonneg α hT1)
    calc
      cesaroUnitFactor α z * cesaroUnitFactor β w
        ≤ c₂α * cesaroKernelBasis α z * (c₂β * cesaroKernelBasis β w) := h1
      _ = c₂α * c₂β * (cesaroKernelBasis α z * cesaroKernelBasis β w) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hvol : continuousQuadVolume α β T =
      ∫ x in (1 : ℝ)..T, ∫ y in (1 : ℝ)..x, U y (x / y) * y⁻¹ := by
    rw [continuousQuadVolume_eq_unitFactor_integral hα0 hαβ hβ1 hT1]
    have heq : (∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z),
        cesaroUnitFactor α z * cesaroUnitFactor β w) =
        ∫ z in (1 : ℝ)..T, ∫ w in (1 : ℝ)..(T / z), U z w := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hT1] at hz
      have hTz : 1 ≤ T / z := (one_le_div (by linarith [hz.1])).mpr hz.2
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [Set.uIcc_of_le hTz] at hw
      dsimp only [U]; rw [max_eq_left hz.1, max_eq_left hw.1]
    rw [heq]
    refine integral_Icc_div_eq_integral_Icc_Icc hT1 hU_cont.measurable hM_nn
      fun z w hz1 hw1 hzw ↦ ?_
    dsimp only [U]; rw [max_eq_left hz1.le, max_eq_left hw1.le,
      abs_of_nonneg (mul_nonneg (cesaroUnitFactor_nonneg hα0 hz1.le)
        (cesaroUnitFactor_nonneg hβ0 hw1.le))]
    exact hU_bdd z w hz1.le (by nlinarith) hw1.le (by nlinarith)
  let gU : ℝ → ℝ := fun x ↦ ∫ y in (1 : ℝ)..x, U y (x / y) * y⁻¹
  have hgU_nn : ∀ x ∈ Set.Icc 1 T, 0 ≤ gU x := fun x hx ↦
    intervalIntegral.integral_nonneg hx.1 fun y hy ↦
      mul_nonneg (mul_nonneg (cesaroUnitFactor_nonneg hα0 (le_max_right _ _))
        (cesaroUnitFactor_nonneg hβ0 (le_max_right _ _))) (inv_nonneg.mpr (by linarith [hy.1]))
  have hgU_int : IntervalIntegrable gU volume 1 T := by
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hT1]
    let g₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Ioc 1 x, U y (x / y) * y⁻¹
    let H : ℝ × ℝ → ℝ :=
      ({q : ℝ × ℝ | 1 < q.2 ∧ q.2 ≤ q.1}).indicator fun q ↦ U q.2 (q.1 / q.2) * q.2⁻¹
    have hH_meas : Measurable H :=
      (((hU_cont.measurable.comp (measurable_snd.prodMk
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
    have hg₀_meas : Measurable g₀ := by
      rw [hH_eq]; exact hH_meas.stronglyMeasurable.integral_prod_right'.measurable
    refine (IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      hg₀_meas.aestronglyMeasurable (M * T) ?_).congr_fun
      (fun x hx ↦ (intervalIntegral.integral_of_le hx.1).symm) measurableSet_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hg₀_x : g₀ x = gU x := (intervalIntegral.integral_of_le hx.1).symm
    rw [Real.norm_of_nonneg (hg₀_x ▸ hgU_nn x hx), hg₀_x]
    have hcont_y := continuousOn_uncurry_div_mul_inv hU_cont x le_rfl hx.1
    have hle_M : gU x ≤ ∫ _y in (1 : ℝ)..x, M :=
      intervalIntegral.integral_mono_on hx.1 hcont_y.intervalIntegrable
        intervalIntegrable_const fun y hy ↦ by
          have hxy1 : 1 ≤ x / y := (one_le_div (by linarith [hy.1])).mpr hy.2
          have hxyT : x / y ≤ T := (div_le_self (by linarith [hx.1]) hy.1).trans hx.2
          dsimp only [U]; rw [max_eq_left hy.1, max_eq_left hxy1]
          exact (mul_le_mul (hU_bdd y (x / y) hy.1 (hy.2.trans hx.2) hxy1 hxyT)
            (inv_le_one_of_one_le₀ hy.1) (inv_nonneg.mpr (by linarith [hy.1])) hM_nn).trans_eq
            (mul_one M)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_M
    nlinarith [hx.1, hx.2]
  have hsub_outer : (∫ x in (T / 2)..T, gU x) ≤ continuousQuadVolume α β T := by
    rw [hvol]
    exact intervalIntegral_mono_subinterval (by linarith) (by linarith) le_rfl hgU_int hgU_nn
  let C_mid : ℝ := c₁α * c₁β * c₀ * (completeTailWeight α β (T / 2) / T)
  have hpt : ∀ x ∈ Set.Icc (T / 2) T, C_mid ≤ gU x := fun x hx ↦ by
    have hx16 : 16 ≤ x := by linarith [hx.1]
    obtain ⟨a, b, ha1, hab, hbx, h2, hlo_in⟩ := hinner x hx16
    have hcont_y := continuousOn_uncurry_div_mul_inv hU_cont x le_rfl (by linarith : (1 : ℝ) ≤ x)
    have hsub_in : (∫ y in a..b, U y (x / y) * y⁻¹) ≤ gU x :=
      intervalIntegral_mono_subinterval ha1 hab hbx hcont_y.intervalIntegrable fun y hy ↦
        mul_nonneg (mul_nonneg (cesaroUnitFactor_nonneg hα0 (le_max_right _ _))
          (cesaroUnitFactor_nonneg hβ0 (le_max_right _ _))) (inv_nonneg.mpr (by linarith [hy.1]))
    have hint_kb : IntervalIntegrable
        (fun y : ℝ ↦ cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹) volume a b := by
      refine (continuousOn_uncurry_div_mul_inv hB_cont x ha1 hab).intervalIntegrable.congr
        fun y hy ↦ ?_
      rw [Set.uIoc_of_le hab] at hy
      have hy1 : 1 ≤ y := ha1.trans hy.1.le
      have hxy1 : 1 ≤ x / y := (one_le_div (by linarith)).mpr (hy.2.trans hbx)
      dsimp only [B]; rw [max_eq_left hy1, max_eq_left hxy1]
    have hlo_U : c₁α * c₁β *
        (∫ y in a..b, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹) ≤
        ∫ y in a..b, U y (x / y) * y⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab (hint_kb.const_mul _)
        (hcont_y.intervalIntegrable.mono_set (by
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc ha1 hbx))
        fun y hy ↦ ?_
      obtain ⟨hy2, hxy2⟩ := h2 y hy
      dsimp only [U]; rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      have hmul := mul_le_mul (hlo_α y hy2) (hlo_β (x / y) hxy2)
        (mul_nonneg hc₁β.le (cesaroKernelBasis_nonneg β (by linarith)))
        (cesaroUnitFactor_nonneg hα0 (by linarith))
      exact (mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (by linarith))).trans_eq' (by ring)
    have hmono_w : completeTailWeight α β (T / 2) / T ≤ completeTailWeight α β x / x := by
      have hw : completeTailWeight α β (T / 2) ≤ completeTailWeight α β x :=
        completeTailWeight_mono hα0 β (by linarith : (0 : ℝ) ≤ T / 2)
          (by linarith : (0 : ℝ) ≤ x) hx.1
      calc
        completeTailWeight α β (T / 2) / T ≤ completeTailWeight α β x / T :=
          div_le_div_of_nonneg_right hw (by linarith)
        _ ≤ completeTailWeight α β x / x :=
          div_le_div_of_nonneg_left (completeTailWeight_nonneg α β x) (by linarith) hx.2
    calc
      C_mid ≤ c₁α * c₁β * (c₀ * (completeTailWeight α β x / x)) := by
        dsimp [C_mid]
        have := mul_le_mul_of_nonneg_left hmono_w (show 0 ≤ c₁α * c₁β * c₀ by positivity)
        linarith
      _ ≤ c₁α * c₁β * ∫ y in a..b, cesaroKernelBasis α y * cesaroKernelBasis β (x / y) * y⁻¹ :=
        mul_le_mul_of_nonneg_left hlo_in (by positivity)
      _ ≤ ∫ y in a..b, U y (x / y) * y⁻¹ := hlo_U
      _ ≤ gU x := hsub_in
  have hint_sub : IntervalIntegrable gU volume (T / 2) T :=
    hgU_int.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hT1]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  have hconst_int : (T - T / 2) * C_mid ≤ ∫ x in (T / 2)..T, gU x := by
    have := intervalIntegral.integral_mono_on (by linarith : T / 2 ≤ T)
      intervalIntegrable_const hint_sub hpt
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have hmid_eq : (T - T / 2) * C_mid = (c₁α * c₁β * c₀ / 2) * completeTailWeight α β (T / 2) := by
    dsimp [C_mid]; field_simp [show T ≠ 0 by linarith]; ring
  have hscale : completeTailWeight α β T ≤ K₂ * completeTailWeight α β (T / 2) := by
    have h2T : 2 * (T / 2) = T := by ring
    simpa only [h2T] using completeTailWeight_mul_le α β (c := 2) (T := T / 2)
      (by norm_num) (by linarith)
  have hc_le : c * completeTailWeight α β T ≤
      (c₁α * c₁β * c₀ / 2) * completeTailWeight α β (T / 2) := by
    calc
      c * completeTailWeight α β T ≤ c * (K₂ * completeTailWeight α β (T / 2)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (c₁α * c₁β * c₀ / 2) * completeTailWeight α β (T / 2) := by
        dsimp [c]; field_simp [hK₂.ne']
  linarith

/-! ### 2. Discrete-to-continuous unit-box comparisons and `(A.6)` quadruple bounds -/

private def unitQuadBox (p : ℕ × ℕ × ℕ × ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Set.Ico (p.1 : ℝ) (p.1 + 1) ×ˢ
    (Set.Ico (p.2.1 : ℝ) (p.2.1 + 1) ×ˢ
      (Set.Ico (p.2.2.1 : ℝ) (p.2.2.1 + 1) ×ˢ Set.Ico (p.2.2.2 : ℝ) (p.2.2.2 + 1)))

private lemma volume_unitQuadBox (p : ℕ × ℕ × ℕ × ℕ) : volume (unitQuadBox p) = 1 := by
  dsimp only [unitQuadBox]
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.ofReal_one, mul_one]

private noncomputable def halfQuadBox (p : ℕ × ℕ × ℕ × ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Set.Ico (p.1 : ℝ) (p.1 + 1 / 2) ×ˢ
    (Set.Ico (p.2.1 : ℝ) (p.2.1 + 1 / 2) ×ˢ
      (Set.Ico ((p.2.2.1 : ℝ) + 1 / 2) (p.2.2.1 + 1) ×ˢ
        Set.Ico ((p.2.2.2 : ℝ) + 1 / 2) (p.2.2.2 + 1)))

private lemma measurableSet_halfQuadBox (p : ℕ × ℕ × ℕ × ℕ) :
    MeasurableSet (halfQuadBox p) :=
  measurableSet_Ico.prod (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico))

private lemma volume_halfQuadBox (p : ℕ × ℕ × ℕ × ℕ) :
    volume (halfQuadBox p) = ENNReal.ofReal (1 / 16) := by
  dsimp only [halfQuadBox]
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  have h1 : ∀ a : ℝ, a + 1 / 2 - a = 1 / 2 := fun a ↦ by ring
  have h2 : ∀ a : ℝ, a + 1 - (a + 1 / 2) = 1 / 2 := fun a ↦ by ring
  rw [h1, h1, h2, h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma volume_continuousQuadRegion_ne_top {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (T : ℝ) :
    volume (continuousQuadRegion α β T) ≠ ⊤ := by
  let A : ℝ := (max T 0) ^ (1 / α)
  let B : ℝ := (max T 0) ^ (1 / β)
  let box : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc 1 A ×ˢ (Set.Icc 1 B ×ˢ (Set.Icc 1 A ×ˢ Set.Icc 1 B))
  have hsub : continuousQuadRegion α β T ⊆ box := by
    rw [continuousQuadRegion_def]
    rintro ⟨u, v, x, y⟩ ⟨hu1, hux, hv1, hvy, hlt⟩
    obtain ⟨_, hx_le, hy_le⟩ := rpow_quad_bounds hα0 hα1 hβ0 hβ1 hu1 hux hv1 hvy
    have hxA : x ≤ A := rpow_le_rpow_inv_of_lt hα0 (by linarith)
      (lt_of_le_of_lt hx_le (lt_of_lt_of_le hlt (le_max_left T 0)))
    have hyB : y ≤ B := rpow_le_rpow_inv_of_lt hβ0 (by linarith)
      (lt_of_le_of_lt hy_le (lt_of_lt_of_le hlt (le_max_left T 0)))
    exact ⟨⟨hu1, hux.trans hxA⟩, ⟨hv1, hvy.trans hyB⟩, ⟨hu1.trans hux, hxA⟩,
      ⟨hv1.trans hvy, hyB⟩⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  dsimp only [box]
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

/-- Continuous-to-discrete lower comparison: `continuousQuadVolume α β T` never exceeds the
discrete lattice quadruple count `hyperbolicQuadCount α β T`. -/
theorem continuousQuadVolume_le_hyperbolicQuadCount {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (T : ℝ) :
    continuousQuadVolume α β T ≤ (hyperbolicQuadCount α β T : ℝ) := by
  have hsub : continuousQuadRegion α β T ⊆
      ⋃ p ∈ hyperbolicQuadFinset α β T, unitQuadBox p := by
    rw [continuousQuadRegion_def]
    rintro ⟨u, v, x, y⟩ ⟨hu1, hux, hv1, hvy, hlt⟩
    dsimp only at hu1 hux hv1 hvy hlt
    let p : ℕ × ℕ × ℕ × ℕ := (⌊u⌋₊, ⌊v⌋₊, ⌊x⌋₊, ⌊y⌋₊)
    refine Set.mem_biUnion ?_ ?_ (x := p)
    · rw [Finset.mem_coe, mem_hyperbolicQuadFinset_iff hα0 hα1 hβ0 hβ1]
      have hk1 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu1)
      have hl1 : 1 ≤ ⌊v⌋₊ := Nat.le_floor (by exact_mod_cast hv1)
      have hkm : ⌊u⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hux
      have hln : ⌊v⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hvy
      refine ⟨hk1, hkm, hl1, hln, ?_⟩
      have hu0 : 0 ≤ u := by linarith
      have hv0 : 0 ≤ v := by linarith
      have hx0 : 0 ≤ x := by linarith
      have hy0 : 0 ≤ y := by linarith
      have hu_ge : (⌊u⌋₊ : ℝ) ^ (1 - α) ≤ u ^ (1 - α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hu0) (sub_nonneg.mpr hα1)
      have hv_ge : (⌊v⌋₊ : ℝ) ^ (1 - β) ≤ v ^ (1 - β) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hv0) (sub_nonneg.mpr hβ1)
      have hx_ge : (⌊x⌋₊ : ℝ) ^ α ≤ x ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx0) hα0.le
      have hy_ge : (⌊y⌋₊ : ℝ) ^ β ≤ y ^ β :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hy0) hβ0.le
      have hprod : (⌊x⌋₊ : ℝ) ^ α * (⌊y⌋₊ : ℝ) ^ β * (⌊u⌋₊ : ℝ) ^ (1 - α) *
          (⌊v⌋₊ : ℝ) ^ (1 - β) ≤ u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β := by
        calc
          (⌊x⌋₊ : ℝ) ^ α * (⌊y⌋₊ : ℝ) ^ β * (⌊u⌋₊ : ℝ) ^ (1 - α) * (⌊v⌋₊ : ℝ) ^ (1 - β)
            = ((⌊u⌋₊ : ℝ) ^ (1 - α) * (⌊v⌋₊ : ℝ) ^ (1 - β)) *
                ((⌊x⌋₊ : ℝ) ^ α * (⌊y⌋₊ : ℝ) ^ β) := by ring
          _ ≤ (u ^ (1 - α) * v ^ (1 - β)) * (x ^ α * y ^ β) :=
              mul_le_mul (mul_le_mul hu_ge hv_ge (by positivity) (by positivity))
                (mul_le_mul hx_ge hy_ge (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β := by ring
      exact lt_of_le_of_lt hprod hlt
    · exact ⟨⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one u⟩,
        ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one v⟩,
        ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one x⟩,
        ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one y⟩⟩
  have hvol : volume (continuousQuadRegion α β T) ≤ (hyperbolicQuadCount α β T : ℝ≥0∞) := by
    calc
      volume (continuousQuadRegion α β T)
        ≤ volume (⋃ p ∈ hyperbolicQuadFinset α β T, unitQuadBox p) := measure_mono hsub
      _ ≤ ∑ p ∈ hyperbolicQuadFinset α β T, volume (unitQuadBox p) :=
          measure_biUnion_finset_le _ _
      _ = (hyperbolicQuadCount α β T : ℝ≥0∞) := by
          simp_rw [volume_unitQuadBox, Finset.sum_const, nsmul_eq_mul, mul_one,
            hyperbolicQuadCount_def]
  rw [continuousQuadVolume_def, Measure.real]
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hvol

/-- Discrete-to-continuous upper comparison via disjoint half-unit boxes: for all `0 < α ≤ 1`,
`0 < β ≤ 1`, and `T : ℝ`,
`(hyperbolicQuadCount α β T : ℝ) ≤ 16 * continuousQuadVolume α β (4 * T)`. -/
theorem hyperbolicQuadCount_le_sixteen_mul_continuousQuadVolume {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (T : ℝ) :
    (hyperbolicQuadCount α β T : ℝ) ≤ 16 * continuousQuadVolume α β (4 * T) := by
  have hdisj : Set.PairwiseDisjoint (↑(hyperbolicQuadFinset α β T) : Set (ℕ × ℕ × ℕ × ℕ))
      halfQuadBox := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro q hq1 hq2
    apply hne
    have hk : p₁.1 = p₂.1 := by
      have h1 : (p₁.1 : ℝ) < (p₂.1 : ℝ) + 1 := by linarith [hq1.1.1, hq2.1.2]
      have h2 : (p₂.1 : ℝ) < (p₁.1 : ℝ) + 1 := by linarith [hq2.1.1, hq1.1.2]
      have hn1 : p₁.1 < p₂.1 + 1 := by exact_mod_cast h1
      have hn2 : p₂.1 < p₁.1 + 1 := by exact_mod_cast h2
      omega
    have hl : p₁.2.1 = p₂.2.1 := by
      have h1 : (p₁.2.1 : ℝ) < (p₂.2.1 : ℝ) + 1 := by linarith [hq1.2.1.1, hq2.2.1.2]
      have h2 : (p₂.2.1 : ℝ) < (p₁.2.1 : ℝ) + 1 := by linarith [hq2.2.1.1, hq1.2.1.2]
      have hn1 : p₁.2.1 < p₂.2.1 + 1 := by exact_mod_cast h1
      have hn2 : p₂.2.1 < p₁.2.1 + 1 := by exact_mod_cast h2
      omega
    have hm : p₁.2.2.1 = p₂.2.2.1 := by
      have h1 : (p₁.2.2.1 : ℝ) < (p₂.2.2.1 : ℝ) + 1 := by linarith [hq1.2.2.1.1, hq2.2.2.1.2]
      have h2 : (p₂.2.2.1 : ℝ) < (p₁.2.2.1 : ℝ) + 1 := by linarith [hq2.2.2.1.1, hq1.2.2.1.2]
      have hn1 : p₁.2.2.1 < p₂.2.2.1 + 1 := by exact_mod_cast h1
      have hn2 : p₂.2.2.1 < p₁.2.2.1 + 1 := by exact_mod_cast h2
      omega
    have hn : p₁.2.2.2 = p₂.2.2.2 := by
      have h1 : (p₁.2.2.2 : ℝ) < (p₂.2.2.2 : ℝ) + 1 := by linarith [hq1.2.2.2.1, hq2.2.2.2.2]
      have h2 : (p₂.2.2.2 : ℝ) < (p₁.2.2.2 : ℝ) + 1 := by linarith [hq2.2.2.2.1, hq1.2.2.2.2]
      have hn1 : p₁.2.2.2 < p₂.2.2.2 + 1 := by exact_mod_cast h1
      have hn2 : p₂.2.2.2 < p₁.2.2.2 + 1 := by exact_mod_cast h2
      omega
    rcases p₁ with ⟨k₁, l₁, m₁, n₁⟩; rcases p₂ with ⟨k₂, l₂, m₂, n₂⟩
    simp only [Prod.mk.injEq] at hk hl hm hn ⊢
    exact ⟨hk, hl, hm, hn⟩
  have hsub : (⋃ p ∈ hyperbolicQuadFinset α β T, halfQuadBox p) ⊆
      continuousQuadRegion α β (4 * T) := by
    rw [continuousQuadRegion_def]
    intro q hq
    rcases Set.mem_iUnion₂.mp hq with ⟨⟨k, l, m, n⟩, hp, hbox⟩
    rcases q with ⟨u, v, x, y⟩
    rw [mem_hyperbolicQuadFinset_iff hα0 hα1 hβ0 hβ1] at hp
    rcases hp with ⟨hk1, hkm, hl1, hln, hlt⟩
    dsimp only at hk1 hkm hl1 hln hlt
    have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hl_r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hkm_r : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hln_r : (l : ℝ) ≤ n := by exact_mod_cast hln
    have hm_r : (1 : ℝ) ≤ m := hk_r.trans hkm_r
    have hn_r : (1 : ℝ) ≤ n := hl_r.trans hln_r
    have hu0 : 0 ≤ u := by linarith [hbox.1.1]
    have hv0 : 0 ≤ v := by linarith [hbox.2.1.1]
    have hx0 : 0 ≤ x := by linarith [hbox.2.2.1.1]
    have hy0 : 0 ≤ y := by linarith [hbox.2.2.2.1]
    refine ⟨hk_r.trans hbox.1.1, by linarith [hbox.1.2, hbox.2.2.1.1],
      hl_r.trans hbox.2.1.1, by linarith [hbox.2.1.2, hbox.2.2.2.1], ?_⟩
    have hu_le : u ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) * (k : ℝ) ^ (1 - α) := by
      rw [← Real.mul_rpow two_pos.le (by linarith)]
      exact Real.rpow_le_rpow hu0 (by linarith [hbox.1.2]) (sub_nonneg.mpr hα1)
    have hv_le : v ^ (1 - β) ≤ (2 : ℝ) ^ (1 - β) * (l : ℝ) ^ (1 - β) := by
      rw [← Real.mul_rpow two_pos.le (by linarith)]
      exact Real.rpow_le_rpow hv0 (by linarith [hbox.2.1.2]) (sub_nonneg.mpr hβ1)
    have hx_le : x ^ α ≤ (2 : ℝ) ^ α * (m : ℝ) ^ α := by
      rw [← Real.mul_rpow two_pos.le (by linarith)]
      exact Real.rpow_le_rpow hx0 (by linarith [hbox.2.2.1.2]) hα0.le
    have hy_le : y ^ β ≤ (2 : ℝ) ^ β * (n : ℝ) ^ β := by
      rw [← Real.mul_rpow two_pos.le (by linarith)]
      exact Real.rpow_le_rpow hy0 (by linarith [hbox.2.2.2.2]) hβ0.le
    have h2α : (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ α = 2 := by
      rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
    have h2β : (2 : ℝ) ^ (1 - β) * (2 : ℝ) ^ β = 2 := by
      rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
    have hprod : u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β ≤
        4 * ((m : ℝ) ^ α * (n : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β)) := by
      calc
        u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β
          = (u ^ (1 - α) * v ^ (1 - β)) * (x ^ α * y ^ β) := by ring
        _ ≤ (((2 : ℝ) ^ (1 - α) * (k : ℝ) ^ (1 - α)) *
              ((2 : ℝ) ^ (1 - β) * (l : ℝ) ^ (1 - β))) *
            (((2 : ℝ) ^ α * (m : ℝ) ^ α) * ((2 : ℝ) ^ β * (n : ℝ) ^ β)) :=
            mul_le_mul (mul_le_mul hu_le hv_le (by positivity) (by positivity))
              (mul_le_mul hx_le hy_le (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ α) * ((2 : ℝ) ^ (1 - β) * (2 : ℝ) ^ β) *
            ((m : ℝ) ^ α * (n : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β)) := by ring
        _ = 4 * ((m : ℝ) ^ α * (n : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β)) := by
            rw [h2α, h2β]; ring
    linarith
  have hvol : (hyperbolicQuadCount α β T : ℝ≥0∞) * ENNReal.ofReal (1 / 16) ≤
      volume (continuousQuadRegion α β (4 * T)) := by
    calc
      (hyperbolicQuadCount α β T : ℝ≥0∞) * ENNReal.ofReal (1 / 16)
        = ∑ p ∈ hyperbolicQuadFinset α β T, volume (halfQuadBox p) := by
            simp_rw [volume_halfQuadBox, Finset.sum_const, nsmul_eq_mul, hyperbolicQuadCount_def]
      _ = volume (⋃ p ∈ hyperbolicQuadFinset α β T, halfQuadBox p) :=
            (measure_biUnion_finset hdisj fun p _ ↦ measurableSet_halfQuadBox p).symm
      _ ≤ volume (continuousQuadRegion α β (4 * T)) := measure_mono hsub
  have htoReal := ENNReal.toReal_mono
    (volume_continuousQuadRegion_ne_top hα0 hα1 hβ0 hβ1 (4 * T)) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)] at htoReal
  rw [continuousQuadVolume_def, Measure.real]
  linarith

/-- Global upper bound for the discrete hyperbolic quadruple count `hyperbolicQuadCount` in terms
of `completeTailWeight` across all `0 < α ≤ β ≤ 1` (`(A.6)`, `\label{dreid}`). -/
theorem hyperbolicQuadCount_le_completeTailWeight {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ T : ℝ, 0 ≤ T → (hyperbolicQuadCount α β T : ℝ) ≤ C * completeTailWeight α β T := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  have hα1 : α ≤ 1 := hαβ.trans hβ1
  obtain ⟨C₁, hC₁, hvol⟩ := continuousQuadVolume_le_completeTailWeight hα0 hαβ hβ1
  let K₄ : ℝ := max ((4 : ℝ) ^ (1 / α)) ((4 : ℝ) ^ 2) * (cesaroLogPlus 4 + 1) ^ 3
  have hK₄ : 0 < K₄ := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (pow_pos (by linarith [one_le_cesaroLogPlus (4 : ℝ)]) 3)
  refine ⟨16 * C₁ * K₄, by positivity, fun T hT ↦ ?_⟩
  have h1 := hyperbolicQuadCount_le_sixteen_mul_continuousQuadVolume hα0 hα1 hβ0 hβ1 T
  have h2 := hvol (4 * T) (by linarith)
  have h3 := completeTailWeight_mul_le α β (c := 4) (T := T) (by norm_num) hT
  calc
    (hyperbolicQuadCount α β T : ℝ) ≤ 16 * continuousQuadVolume α β (4 * T) := h1
    _ ≤ 16 * (C₁ * completeTailWeight α β (4 * T)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 16 * (C₁ * (K₄ * completeTailWeight α β T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₁.le) (by norm_num)
    _ = 16 * C₁ * K₄ * completeTailWeight α β T := by ring

/-- Matching asymptotic lower bound for the discrete hyperbolic quadruple count
`hyperbolicQuadCount` in terms of `completeTailWeight` across all `0 < α ≤ β ≤ 1`
(`(A.6)`, `\label{dreid}`). -/
theorem exists_pos_completeTailWeight_le_hyperbolicQuadCount {α β : ℝ} (hα0 : 0 < α)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    ∃ c > 0, ∃ T₀ ≥ (1 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * completeTailWeight α β T ≤ (hyperbolicQuadCount α β T : ℝ) := by
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  obtain ⟨c, hc, T₀, hT₀, hvol⟩ := exists_pos_completeTailWeight_le_continuousQuadVolume hα0 hαβ hβ1
  exact ⟨c, hc, T₀, hT₀, fun T hT ↦
    (hvol T hT).trans (continuousQuadVolume_le_hyperbolicQuadCount hα0 (hαβ.trans hβ1) hβ0 hβ1 T)⟩

end Papers.arxiv_0904_0538
