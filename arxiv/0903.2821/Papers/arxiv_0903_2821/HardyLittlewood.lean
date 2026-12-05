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

public import Papers.arxiv_0903_2821.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Subhomogeneous Hardy–Littlewood Rearrangement Bound on Centered Balls

Formalizes Lemma 2.6 (`\label{lem23}`) from Section 2 of Hichem Hajaiej, *"Balls are maximizers
of the Riesz-type functionals with supermodular integrands"* (`arXiv:0903.2821v1`):

For `l, k > 0`, a nonnegative measurable function `Γ : ℝ → ℝ` with `Γ(0) = 0` and
`Γ(t x) ≤ t Γ(x)` (`0 < t < 1`), a nonnegative radially nonincreasing function `u : E → ℝ`,
and a measurable function `ν : E → ℝ` satisfying `0 ≤ ν ≤ k` and `∫ ν ≤ l`,
$$\int u(x) \Gamma(\nu(x))\,dx \le \int u(x) \Gamma(k \mathbf{1}_B(x))\,dx,$$
where `B = centeredBall E (l / k)` is the centered open ball of volume `l / k`. Moreover,
when `Γ` is strictly subhomogeneous (`Γ(t x) < t Γ(x)` for `x > 0`, `0 < t < 1`, `Γ(k) > 0`)
and `u` is strictly radially decreasing, equality holds if and only if `ν = k \mathbf{1}_B`
almost everywhere.

## Main declarations

* `Papers.«arxiv-0903.2821».lintegral_mul_comp_le_centeredBall`: extended-real `ℝ≥0∞` form of
  Lemma 2.6.
* `Papers.«arxiv-0903.2821».integral_mul_comp_le_centeredBall`: real Bochner integral form of
  Lemma 2.6.
* `Papers.«arxiv-0903.2821».integral_mul_comp_eq_centeredBall_iff`: equality characterization in
  Lemma 2.6.

## Source correspondence

* Section 2, Lemma 2.6 (`\label{lem23}`) (`main.tex`,
  lines 166–195).

## Formalization notes

Nonnegativity of `Γ` on `[0, ∞)`, strict subhomogeneity restricted to `0 < x`, and the
characterization `ν =ᵐ[volume] k 1_B` in the strict inequality clause are recorded explicitly
in the formal statements.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0903_2821

open MeasureTheory Metric Set
open scoped ENNReal

section Lemma26

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

private lemma subhomogeneous_le_mul_div {Γ : ℝ → ℝ} (hΓ0 : Γ 0 = 0)
    (hΓ_sub : ∀ ⦃x t : ℝ⦄, 0 ≤ x → 0 < t → t < 1 → Γ (t * x) ≤ t * Γ x)
    {k y : ℝ} (hk : 0 < k) (hy0 : 0 ≤ y) (hyk : y ≤ k) :
    Γ y ≤ Γ k * (y / k) := by
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [hΓ0]
  · rcases eq_or_lt_of_le hyk with rfl | hy_lt
    · simp [div_self hk.ne']
    · have ht0 : 0 < y / k := div_pos hy_pos hk
      have ht1 : y / k < 1 := (div_lt_one hk).mpr hy_lt
      have h := hΓ_sub hk.le ht0 ht1
      rw [div_mul_cancel₀ _ hk.ne'] at h
      linarith

/-- **Lemma 2.6 (non-strict inequality, extended-real form)**: for `l, k > 0`, `Γ(0) = 0`,
`Γ ≥ 0`, `Γ(tx) ≤ t Γ(x)` (`0 < t < 1`), radially nonincreasing `u ≥ 0`, and `0 ≤ ν ≤ k` with
`∫⁻ ν ≤ ofReal l`,
`∫⁻ x, ofReal (u x * Γ (ν x)) ≤`
`  ∫⁻ x, ofReal (u x * Γ ((centeredBall E (l / k)).indicator (fun _ ↦ k) x))`. -/
theorem lintegral_mul_comp_le_centeredBall {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    {Γ : ℝ → ℝ} (hΓ0 : Γ 0 = 0) (hΓ_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ Γ x)
    (hΓ_sub : ∀ ⦃x t : ℝ⦄, 0 ≤ x → 0 < t → t < 1 → Γ (t * x) ≤ t * Γ x)
    {u : E → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → u y ≤ u x)
    {ν : E → ℝ} (hν_meas : Measurable ν) (hν_bounds : ∀ x : E, 0 ≤ ν x ∧ ν x ≤ k)
    (hν_int : (∫⁻ x : E, ENNReal.ofReal (ν x)) ≤ ENNReal.ofReal l) :
    (∫⁻ x : E, ENNReal.ofReal (u x * Γ (ν x))) ≤
      ∫⁻ x : E, ENNReal.ofReal
        (u x * Γ ((centeredBall E (l / k)).indicator (fun _ ↦ k) x)) := by
  let B : Set E := centeredBall E (l / k)
  let r : ℝ := centeredBallRadius E (l / k)
  have hr_pos : 0 < r := centeredBallRadius_pos (div_pos hl hk)
  have hB_vol : volume B = ENNReal.ofReal (l / k) := volume_centeredBall (div_pos hl hk).le
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let u_r : ℝ := u (r • e)
  have hu_r_nn : 0 ≤ u_r := hu_nn (r • e)
  have hnorm_re : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one]
  have hu_ge_on_B : ∀ x ∈ B, u_r ≤ u x := fun x hx ↦ by
    dsimp only [B] at hx
    rw [centeredBall_def, Metric.mem_ball, dist_zero_right] at hx
    exact hu_anti (hx.le.trans hnorm_re.symm.le)
  have hu_le_off_B : ∀ x ∉ B, u x ≤ u_r := fun x hx ↦ by
    dsimp only [B] at hx
    rw [centeredBall_def, Metric.mem_ball, dist_zero_right, not_lt] at hx
    exact hu_anti (hnorm_re.le.trans hx)
  -- Step 1: pointwise bound `u(x) Γ(ν(x)) ≤ (Γ(k) / k) * u(x) * ν(x)`
  have hstep1 : (∫⁻ x : E, ENNReal.ofReal (u x * Γ (ν x))) ≤
      ENNReal.ofReal (Γ k / k) * ∫⁻ x : E, ENNReal.ofReal (u x * ν x) := by
    have hmul0 := lintegral_const_mul (μ := volume) (ENNReal.ofReal (Γ k / k))
      (ENNReal.measurable_ofReal.comp (hu_meas.mul hν_meas))
      (f := fun x : E ↦ ENNReal.ofReal (u x * ν x))
    rw [← hmul0]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (hΓ_nn k hk.le) hk.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hΓ_le := subhomogeneous_le_mul_div hΓ0 hΓ_sub hk (hν_bounds x).1 (hν_bounds x).2
    calc u x * Γ (ν x) ≤ u x * (Γ k * (ν x / k)) :=
          mul_le_mul_of_nonneg_left hΓ_le (hu_nn x)
      _ = Γ k / k * (u x * ν x) := by ring
  -- Step 2: bathtub comparison `∫⁻ u(x) ν(x) ≤ k * ∫⁻_{B} u(x)`
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hν_B_le : (∫⁻ x in B, ENNReal.ofReal (ν x)) ≤ ENNReal.ofReal l :=
    (setLIntegral_le_lintegral _ _).trans hν_int
  have h_compl_le_diff : (∫⁻ x in Bᶜ, ENNReal.ofReal (ν x)) ≤
      ∫⁻ x in B, ENNReal.ofReal (k - ν x) := by
    have hsum_k : (∫⁻ x in B, ENNReal.ofReal (k - ν x)) +
        (∫⁻ x in B, ENNReal.ofReal (ν x)) = ENNReal.ofReal l := by
      have hadd := (lintegral_add_left (μ := volume.restrict B)
        (f := fun x : E ↦ ENNReal.ofReal (k - ν x))
        (ENNReal.measurable_ofReal.comp ((measurable_const (a := k)).sub hν_meas))
        (fun x : E ↦ ENNReal.ofReal (ν x))).symm
      rw [hadd]
      have hpt : ∀ x : E,
          ENNReal.ofReal (k - ν x) + ENNReal.ofReal (ν x) = ENNReal.ofReal k := fun x ↦ by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hν_bounds x).2) (hν_bounds x).1,
          sub_add_cancel]
      simp_rw [hpt, setLIntegral_const, hB_vol, ← ENNReal.ofReal_mul hk.le,
        mul_div_cancel₀ _ hk.ne']
    have hsum_ν : (∫⁻ x in B, ENNReal.ofReal (ν x)) +
        (∫⁻ x in Bᶜ, ENNReal.ofReal (ν x)) ≤ ENNReal.ofReal l := by
      rw [← lintegral_union hB_meas.compl disjoint_compl_right, union_compl_self, setLIntegral_univ]
      exact hν_int
    have hfin_B : (∫⁻ x in B, ENNReal.ofReal (ν x)) ≠ ⊤ :=
      (hν_B_le.trans_lt ENNReal.ofReal_lt_top).ne
    refine ENNReal.le_of_add_le_add_left hfin_B ?_
    rw [add_comm _ (∫⁻ x in B, ENNReal.ofReal (k - ν x)), hsum_k]
    exact hsum_ν
  have h_on_B : (∫⁻ x in B, ENNReal.ofReal (u x * ν x)) +
      ENNReal.ofReal u_r * ∫⁻ x in B, ENNReal.ofReal (k - ν x) ≤
      ENNReal.ofReal k * ∫⁻ x in B, ENNReal.ofReal (u x) := by
    have hmul1 : ENNReal.ofReal u_r * ∫⁻ x in B, ENNReal.ofReal (k - ν x) =
        ∫⁻ x in B, ENNReal.ofReal (u_r * (k - ν x)) := by
      simp_rw [ENNReal.ofReal_mul hu_r_nn]
      exact (lintegral_const_mul _
        (ENNReal.measurable_ofReal.comp (measurable_const.sub hν_meas))).symm
    have hmul2 : ENNReal.ofReal k * ∫⁻ x in B, ENNReal.ofReal (u x) =
        ∫⁻ x in B, ENNReal.ofReal (k * u x) := by
      simp_rw [ENNReal.ofReal_mul hk.le]
      exact (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hu_meas)).symm
    have hadd0 := (lintegral_add_left (μ := volume.restrict B)
      (ENNReal.measurable_ofReal.comp (hu_meas.mul hν_meas))
      (f := fun x : E ↦ ENNReal.ofReal (u x * ν x))
      (fun x : E ↦ ENNReal.ofReal (u_r * (k - ν x)))).symm
    rw [hmul1, hmul2, hadd0]
    refine setLIntegral_mono' hB_meas fun x hx ↦ ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (hu_nn x) (hν_bounds x).1)
      (mul_nonneg hu_r_nn (sub_nonneg.mpr (hν_bounds x).2))]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [hu_ge_on_B x hx, (hν_bounds x).2]
  have h_off_B : (∫⁻ x in Bᶜ, ENNReal.ofReal (u x * ν x)) ≤
      ENNReal.ofReal u_r * ∫⁻ x in B, ENNReal.ofReal (k - ν x) := by
    calc (∫⁻ x in Bᶜ, ENNReal.ofReal (u x * ν x))
        ≤ ∫⁻ x in Bᶜ, ENNReal.ofReal (u_r * ν x) := by
          refine setLIntegral_mono' hB_meas.compl fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right (hu_le_off_B x hx) (hν_bounds x).1
      _ = ENNReal.ofReal u_r * ∫⁻ x in Bᶜ, ENNReal.ofReal (ν x) := by
          simp_rw [ENNReal.ofReal_mul hu_r_nn]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hν_meas)
      _ ≤ ENNReal.ofReal u_r * ∫⁻ x in B, ENNReal.ofReal (k - ν x) :=
          mul_le_mul_right h_compl_le_diff _
  have hstep2 : (∫⁻ x : E, ENNReal.ofReal (u x * ν x)) ≤
      ENNReal.ofReal k * ∫⁻ x in B, ENNReal.ofReal (u x) := by
    rw [← setLIntegral_univ, ← union_compl_self B,
      lintegral_union hB_meas.compl disjoint_compl_right]
    exact (add_le_add_right h_off_B _).trans h_on_B
  -- Step 3: combine with RHS = ofReal (Γ k) * ∫⁻_{B} ofReal (u x)
  have hrhs : (∫⁻ x : E, ENNReal.ofReal (u x * Γ (B.indicator (fun _ ↦ k) x))) =
      ENNReal.ofReal (Γ k) * ∫⁻ x in B, ENNReal.ofReal (u x) := by
    have hmul : ENNReal.ofReal (Γ k) * ∫⁻ x in B, ENNReal.ofReal (u x) =
        ∫⁻ x in B, ENNReal.ofReal (Γ k * u x) := by
      simp_rw [ENNReal.ofReal_mul (hΓ_nn k hk.le)]
      exact (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hu_meas)).symm
    rw [hmul, ← lintegral_indicator hB_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · simp only [hx, indicator_of_mem]
      rw [mul_comm]
    · simp [hx, hΓ0]
  rw [hrhs]
  calc (∫⁻ x : E, ENNReal.ofReal (u x * Γ (ν x)))
      ≤ ENNReal.ofReal (Γ k / k) * ∫⁻ x : E, ENNReal.ofReal (u x * ν x) := hstep1
    _ ≤ ENNReal.ofReal (Γ k / k) * (ENNReal.ofReal k * ∫⁻ x in B, ENNReal.ofReal (u x)) :=
          mul_le_mul_right hstep2 _
    _ = ENNReal.ofReal (Γ k) * ∫⁻ x in B, ENNReal.ofReal (u x) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (hΓ_nn k hk.le) hk.le),
            div_mul_cancel₀ _ hk.ne']

/-- **Lemma 2.6 (Bochner integral form)**: real-valued Hardy–Littlewood bound on centered balls. -/
theorem integral_mul_comp_le_centeredBall {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    {Γ : ℝ → ℝ} (hΓ_meas : Measurable Γ) (hΓ0 : Γ 0 = 0) (hΓ_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ Γ x)
    (hΓ_sub : ∀ ⦃x t : ℝ⦄, 0 ≤ x → 0 < t → t < 1 → Γ (t * x) ≤ t * Γ x)
    {u : E → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → u y ≤ u x)
    {ν : E → ℝ} (hν_meas : Measurable ν) (hν_bounds : ∀ x : E, 0 ≤ ν x ∧ ν x ≤ k)
    (hν_int : (∫⁻ x : E, ENNReal.ofReal (ν x)) ≤ ENNReal.ofReal l)
    (hint_rhs : Integrable
      (fun x : E ↦ u x * Γ ((centeredBall E (l / k)).indicator (fun _ ↦ k) x)) volume) :
    (∫ x : E, u x * Γ (ν x)) ≤
      ∫ x : E, u x * Γ ((centeredBall E (l / k)).indicator (fun _ ↦ k) x) := by
  let B : Set E := centeredBall E (l / k)
  have h1_nn : ∀ x : E, 0 ≤ u x * Γ (ν x) := fun x ↦
    mul_nonneg (hu_nn x) (hΓ_nn _ (hν_bounds x).1)
  have h2_nn : ∀ x : E, 0 ≤ u x * Γ (B.indicator (fun _ ↦ k) x) := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [hx, indicator_of_mem]
      exact mul_nonneg (hu_nn x) (hΓ_nn k hk.le)
    · simp [hx, hΓ0]
  have h2_fin : (∫⁻ x : E, ENNReal.ofReal (u x * Γ (B.indicator (fun _ ↦ k) x))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall h2_nn)).mp hint_rhs.hasFiniteIntegral
  have h1_fin : (∫⁻ x : E, ENNReal.ofReal (u x * Γ (ν x))) < ⊤ :=
    (lintegral_mul_comp_le_centeredBall hl hk hΓ0 hΓ_nn hΓ_sub hu_meas hu_nn hu_anti
      hν_meas hν_bounds hν_int).trans_lt h2_fin
  have h1_int : Integrable (fun x : E ↦ u x * Γ (ν x)) volume :=
    ⟨(hu_meas.mul (hΓ_meas.comp hν_meas)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall h1_nn)).mpr h1_fin⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h1_nn) h1_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall h2_nn) hint_rhs.aestronglyMeasurable]
  exact ENNReal.toReal_mono h2_fin.ne
    (lintegral_mul_comp_le_centeredBall hl hk hΓ0 hΓ_nn hΓ_sub hu_meas hu_nn hu_anti
      hν_meas hν_bounds hν_int)

/-- **Lemma 2.6 (equality characterization)**: when `Γ` is strictly subhomogeneous (`Γ k > 0`)
and `u` is strictly radially decreasing, equality holds if and only if `ν =ᵐ[volume] k 1_B`. -/
theorem integral_mul_comp_eq_centeredBall_iff {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    {Γ : ℝ → ℝ} (hΓ_meas : Measurable Γ) (hΓ0 : Γ 0 = 0) (hΓk_pos : 0 < Γ k)
    (hΓ_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ Γ x)
    (hΓ_strict : ∀ ⦃x t : ℝ⦄, 0 < x → 0 < t → t < 1 → Γ (t * x) < t * Γ x)
    {u : E → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_strict : ∀ ⦃x y : E⦄, ‖x‖ < ‖y‖ → u y < u x)
    {ν : E → ℝ} (hν_meas : Measurable ν) (hν_bounds : ∀ x : E, 0 ≤ ν x ∧ ν x ≤ k)
    (hν_int : (∫⁻ x : E, ENNReal.ofReal (ν x)) ≤ ENNReal.ofReal l)
    (hint_rhs : Integrable
      (fun x : E ↦ u x * Γ ((centeredBall E (l / k)).indicator (fun _ ↦ k) x)) volume) :
    (∫ x : E, u x * Γ (ν x)) =
      (∫ x : E, u x * Γ ((centeredBall E (l / k)).indicator (fun _ ↦ k) x)) ↔
    ν =ᵐ[volume] (centeredBall E (l / k)).indicator (fun _ ↦ k) := by
  let B : Set E := centeredBall E (l / k)
  let r : ℝ := centeredBallRadius E (l / k)
  have hr_pos : 0 < r := centeredBallRadius_pos (div_pos hl hk)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_vol : volume B = ENNReal.ofReal (l / k) := volume_centeredBall (div_pos hl hk).le
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hBc_ne : (u '' Bᶜ).Nonempty := by
    refine ⟨u ((r + 1) • e), (r + 1) • e, ?_, rfl⟩
    dsimp only [B]
    rw [centeredBall_def, mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by linarith), he, mul_one]
    linarith
  have hBc_bdd : BddAbove (u '' Bᶜ) := by
    refine ⟨u 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only [B] at hy
    rw [centeredBall_def, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
    exact (hu_strict (by rw [norm_zero]; exact hr_pos.trans_le hy)).le
  let u_r : ℝ := sSup (u '' Bᶜ)
  have hu_r_nn : 0 ≤ u_r := by
    refine (hu_nn ((r + 1) • e)).trans (le_csSup hBc_bdd ⟨(r + 1) • e, ?_, rfl⟩)
    dsimp only [B]
    rw [centeredBall_def, mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by linarith), he, mul_one]
    linarith
  have hu_gt_on_B : ∀ x ∈ B, u_r < u x := fun x hx ↦ by
    dsimp only [B] at hx
    rw [centeredBall_def, Metric.mem_ball, dist_zero_right] at hx
    change ‖x‖ < r at hx
    let m : ℝ := (‖x‖ + r) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith [norm_nonneg x]
    have hm_norm : ‖m • e‖ = m := by
      rw [norm_smul, Real.norm_of_nonneg hm_pos.le, he, mul_one]
    have hur_le : u_r ≤ u (m • e) := by
      refine csSup_le hBc_ne ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only [B] at hy
      rw [centeredBall_def, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
      change r ≤ ‖y‖ at hy
      exact (hu_strict (by rw [hm_norm]; dsimp only [m]; linarith)).le
    exact hur_le.trans_lt (hu_strict (by rw [hm_norm]; dsimp only [m]; linarith))
  have hu_le_off_B : ∀ y ∈ Bᶜ, u y ≤ u_r := fun y hy ↦ le_csSup hBc_bdd ⟨y, hy, rfl⟩
  have h1_nn : ∀ x : E, 0 ≤ u x * Γ (ν x) := fun x ↦
    mul_nonneg (hu_nn x) (hΓ_nn _ (hν_bounds x).1)
  have hΓ_sub : ∀ ⦃x t : ℝ⦄, 0 ≤ x → 0 < t → t < 1 → Γ (t * x) ≤ t * Γ x :=
    fun x t hx ht0 ht1 ↦ by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp [hΓ0]
      · exact (hΓ_strict hxpos ht0 ht1).le
  have hΓ_le_pt : ∀ x : E, u x * Γ (ν x) ≤ (Γ k / k) * (u x * ν x) := fun x ↦ by
    have h1 := subhomogeneous_le_mul_div hΓ0 hΓ_sub hk (hν_bounds x).1 (hν_bounds x).2
    calc u x * Γ (ν x) ≤ u x * (Γ k * (ν x / k)) := mul_le_mul_of_nonneg_left h1 (hu_nn x)
      _ = (Γ k / k) * (u x * ν x) := by ring
  have hu_int_B : IntegrableOn u B volume := by
    have h_ind : ∀ x : E,
        B.indicator u x = (Γ k)⁻¹ * (u x * Γ (B.indicator (fun _ ↦ k) x)) := fun x ↦ by
      by_cases hx : x ∈ B
      · simp only [hx, indicator_of_mem]
        field_simp [hΓk_pos.ne']
      · simp [hx, hΓ0]
    rw [← integrable_indicator_iff hB_meas, funext h_ind]
    exact hint_rhs.const_mul (Γ k)⁻¹
  have hν_int_E : Integrable ν volume :=
    ⟨hν_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ (hν_bounds x).1)).mpr
        (hν_int.trans_lt ENNReal.ofReal_lt_top)⟩
  have huν_int : Integrable (fun x : E ↦ u x * ν x) volume := by
    rw [← integrableOn_univ, ← union_compl_self B]
    refine integrableOn_union.mpr ⟨?_, ?_⟩
    · refine (hu_int_B.const_mul k).mono'
        (hu_meas.mul hν_meas).aestronglyMeasurable.restrict ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (hu_nn x) (hν_bounds x).1)]
      nlinarith [(hν_bounds x).2, hu_nn x]
    · refine (hν_int_E.integrableOn.const_mul u_r).mono'
        (hu_meas.mul hν_meas).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas.compl] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (hu_nn x) (hν_bounds x).1)]
      exact mul_le_mul_of_nonneg_right (hu_le_off_B x hx) (hν_bounds x).1
  have h1_int : Integrable (fun x : E ↦ u x * Γ (ν x)) volume :=
    (huν_int.const_mul (Γ k / k)).mono'
      (hu_meas.mul (hΓ_meas.comp hν_meas)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (h1_nn x)]
        exact hΓ_le_pt x)
  constructor
  · intro heq
    have h_stepA_le : (∫ x : E, u x * Γ (ν x)) ≤ (Γ k / k) * ∫ x : E, u x * ν x := by
      rw [← integral_const_mul]
      exact integral_mono h1_int (huν_int.const_mul (Γ k / k)) hΓ_le_pt
    have hint_kν : IntegrableOn (fun x : E ↦ u_r * (k - ν x)) B volume :=
      ((integrableOn_const (hB_vol.trans_lt ENNReal.ofReal_lt_top).ne).sub
        hν_int_E.integrableOn).const_mul u_r
    have h_int_ν_le : (∫ x : E, ν x) ≤ l := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (hν_bounds x).1)
        hν_int_E.aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hν_int).trans_eq
        (ENNReal.toReal_ofReal hl.le)
    have h_compl_le : (∫ x in Bᶜ, ν x) ≤ ∫ x in B, (k - ν x) := by
      rw [integral_sub (integrableOn_const (hB_vol.trans_lt ENNReal.ofReal_lt_top).ne)
        hν_int_E.integrableOn, setIntegral_const, smul_eq_mul, Measure.real, hB_vol,
        ENNReal.toReal_ofReal (div_nonneg hl.le hk.le), mul_comm _ k,
        mul_div_cancel₀ _ hk.ne']
      have hsplit := integral_add_compl hB_meas hν_int_E
      linarith
    have h_off_B : (∫ x in Bᶜ, u x * ν x) ≤ u_r * ∫ x in Bᶜ, ν x := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on huν_int.integrableOn (hν_int_E.integrableOn.const_mul u_r)
        hB_meas.compl fun x hx ↦ mul_le_mul_of_nonneg_right (hu_le_off_B x hx) (hν_bounds x).1
    have h_on_B_bound : (∫ x in B, u x * ν x) + u_r * ∫ x in B, (k - ν x) ≤
        k * ∫ x in B, u x := by
      have hsum_eq : (∫ x in B, u x * ν x) + u_r * ∫ x in B, (k - ν x) =
          ∫ x in B, (u x * ν x + u_r * (k - ν x)) := by
        rw [← integral_const_mul, ← integral_add huν_int.integrableOn hint_kν]
      rw [hsum_eq, ← integral_const_mul]
      refine setIntegral_mono_on (huν_int.integrableOn.add hint_kν)
        (hu_int_B.const_mul k) hB_meas fun x hx ↦ ?_
      nlinarith [(hu_gt_on_B x hx).le, (hν_bounds x).2]
    have hsplit_uν := integral_add_compl hB_meas huν_int
    have h_stepB_le : (∫ x : E, u x * ν x) ≤ k * ∫ x in B, u x := by
      nlinarith
    have hrhs_eq : (∫ x : E, u x * Γ (B.indicator (fun _ ↦ k) x)) = Γ k * ∫ x in B, u x := by
      have hpt : ∀ x : E, u x * Γ (B.indicator (fun _ ↦ k) x) =
          B.indicator (fun y ↦ Γ k * u y) x := fun x ↦ by
        by_cases hx : x ∈ B
        · simp [hx]; ring
        · simp [hx, hΓ0]
      simp_rw [hpt, integral_indicator hB_meas, integral_const_mul]
    have hpos_div : 0 < Γ k / k := div_pos hΓk_pos hk
    have hmul : (Γ k / k) * (k * ∫ x in B, u x) = Γ k * ∫ x in B, u x := by
      rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
    have h_stepA_eq : (∫ x : E, u x * Γ (ν x)) = (Γ k / k) * ∫ x : E, u x * ν x := by nlinarith
    have h_stepB_eq : (∫ x : E, u x * ν x) = k * ∫ x in B, u x := by nlinarith
    -- From `h_stepB_eq`, `ν x = k` a.e. on `B` and `ν x = 0` a.e. on `Bᶜ`
    have h_on_B_eq : ∀ᵐ x ∂volume, x ∈ B → ν x = k := by
      have h_B_tight : (∫ x in B, (u x - u_r) * (k - ν x)) = 0 := by
        have h_nonneg : ∀ x ∈ B, 0 ≤ (u x - u_r) * (k - ν x) := fun x hx ↦
          mul_nonneg (sub_nonneg.mpr (hu_gt_on_B x hx).le) (sub_nonneg.mpr (hν_bounds x).2)
        have h_id : (∫ x in B, (u x - u_r) * (k - ν x)) =
            k * (∫ x in B, u x) - ((∫ x in B, u x * ν x) + u_r * ∫ x in B, (k - ν x)) := by
          have hsub0 :
              (∫ a in B, ((fun x ↦ k * u x) - (fun x ↦ u x * ν x + u_r * (k - ν x))) a) =
                (∫ a in B, k * u a) -
                  ∫ a in B, ((fun x ↦ u x * ν x) + fun x ↦ u_r * (k - ν x)) a :=
            integral_sub (hu_int_B.const_mul k) (huν_int.integrableOn.add hint_kν)
          have hadd0 : (∫ a in B, ((fun x ↦ u x * ν x) + fun x ↦ u_r * (k - ν x)) a) =
              (∫ a in B, u a * ν a) + ∫ a in B, u_r * (k - ν a) :=
            integral_add huν_int.integrableOn hint_kν
          have hpt_eq : (fun x : E ↦ (u x - u_r) * (k - ν x)) =
              (fun x : E ↦ k * u x) - (fun x : E ↦ u x * ν x + u_r * (k - ν x)) :=
            funext fun x ↦ by dsimp; ring
          rw [hpt_eq, hsub0, hadd0, integral_const_mul, integral_const_mul]
        refine le_antisymm ?_ (setIntegral_nonneg hB_meas h_nonneg)
        rw [h_id]
        nlinarith
      have hae_B := (setIntegral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hB_meas).mpr (.of_forall fun x hx ↦
          mul_nonneg (sub_nonneg.mpr (hu_gt_on_B x hx).le) (sub_nonneg.mpr (hν_bounds x).2)))
        (by
          have hpt_eq : (fun x : E ↦ (u x - u_r) * (k - ν x)) =
              (fun x : E ↦ k * u x) - (fun x : E ↦ u x * ν x + u_r * (k - ν x)) :=
            funext fun x ↦ by dsimp; ring
          rw [hpt_eq]
          exact (hu_int_B.const_mul k).sub (huν_int.integrableOn.add hint_kν))).mp h_B_tight
      rw [Filter.EventuallyEq, ae_restrict_iff' hB_meas] at hae_B
      filter_upwards [hae_B] with x hx hmem
      have hprod0 := hx hmem
      simp only [Pi.zero_apply, mul_eq_zero] at hprod0
      rcases hprod0 with h1 | h2
      · linarith [hu_gt_on_B x hmem]
      · linarith
    have h_off_B_eq : ∀ᵐ x ∂volume, x ∉ B → ν x = 0 := by
      have h_Bc_zero : (∫ x in Bᶜ, ν x) = 0 := by
        have h_B_int : (∫ x in B, ν x) = l := by
          rw [setIntegral_congr_ae hB_meas h_on_B_eq, setIntegral_const, smul_eq_mul, Measure.real,
            hB_vol, ENNReal.toReal_ofReal (div_nonneg hl.le hk.le), mul_comm _ k,
            mul_div_cancel₀ _ hk.ne']
        have hsplit := integral_add_compl hB_meas hν_int_E
        have hcompl_nn : 0 ≤ ∫ x in Bᶜ, ν x :=
          setIntegral_nonneg hB_meas.compl fun x _ ↦ (hν_bounds x).1
        linarith
      have hae_Bc := (setIntegral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun x ↦ (hν_bounds x).1) hν_int_E.integrableOn).mp h_Bc_zero
      rw [Filter.EventuallyEq, ae_restrict_iff' hB_meas.compl] at hae_Bc
      filter_upwards [hae_Bc] with x hx hnotmem
      exact hx hnotmem
    filter_upwards [h_on_B_eq, h_off_B_eq] with x hx_on hx_off
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]; exact hx_on hx
    · rw [indicator_of_notMem hx]; exact hx_off hx
  · intro hae
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

end Lemma26

end Papers.arxiv_0903_2821
