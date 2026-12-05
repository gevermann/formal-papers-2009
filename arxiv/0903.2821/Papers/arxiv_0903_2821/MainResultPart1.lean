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
public import Papers.arxiv_0903_2821.SupermodularDecomposition

import Papers.arxiv_0903_2821.HardyLittlewood
import Papers.arxiv_0903_2821.Polarization
import Papers.arxiv_0903_2821.RieszSupermodularEquality
import Papers.arxiv_0903_2821.RieszSupermodularRearrangement

/-!
# Main Result (Part 1): Absolutely Continuous Supermodular Integrands and Uniqueness

Formalizes Section 3, Part 1 (`main.tex`, lines 198–259,
equations `(3.1)` and `(3.2)`) of Hichem Hajaiej, *"Balls are maximizers of the Riesz-type
functionals with supermodular integrands"* (`arXiv:0903.2821v1`):

1. **Joint continuity from supermodularity and separate continuity**:
   `continuousOn_of_isSupermodular_separate` proves that any supermodular integrand `Ψ`
   vanishing at hyperplanes that is continuous in each variable separately on `[0, ∞)` is
   jointly continuous on `[0, ∞) × [0, ∞)`.
2. **Constraint preservation under Schwarz symmetrization**:
   `InConstraintSet.vanishesAtInfinity_left`, `InConstraintSet.vanishesAtInfinity_right`, and
   `InConstraintSet.schwarzSymm` show that `(f₁, f₂) ∈ C` implies `f₁, f₂ ∈ F_n` and
   `(f₁*, f₂*) ∈ C`, while `(k₁ 1_{B₁}, k₂ 1_{B₂}) ∈ C`.
3. **One-variable ball replacement inequalities (eqs. `(3.1)` and `(3.2)`)**:
   `rieszFunctional_le_centeredBall_left` and `rieszFunctional_le_centeredBall_right` prove
   $J(f_1^*, f_2^*) \le J(k_1 \mathbf{1}_{B_1}, f_2^*)$ and
   $J(k_1 \mathbf{1}_{B_1}, f_2^*) \le J(k_1 \mathbf{1}_{B_1}, k_2 \mathbf{1}_{B_2})$
   when `Ψ` is separately absolutely continuous.
4. **Part 1 maximality**:
   `rieszFunctional_le_centeredBalls_of_absContinuous` and
   `rieszFunctional_le_centeredBalls_of_continuous_luzinN` (with uniqueness up to translation
   proved in `Uniqueness.lean`).

## Main declarations

* `Papers.«arxiv-0903.2821».continuousOn_of_isSupermodular_separate`: joint continuity of
  separately continuous supermodular integrands.
* `Papers.«arxiv-0903.2821».rieszFunctional_le_centeredBall_left` and
  `Papers.«arxiv-0903.2821».rieszFunctional_le_centeredBall_right`: equations `(3.1)` and `(3.2)`.
* `Papers.«arxiv-0903.2821».rieszFunctional_le_centeredBalls_of_absContinuous` and
  `Papers.«arxiv-0903.2821».rieszFunctional_le_centeredBalls_of_continuous_luzinN`: Part 1
  inequality.

## Source correspondence

* Section 1, Main Result (`main.tex`, lines 61–73).
* Section 3, Part 1, equations `(3.1)` and `(3.2)` (`main.tex`,
  lines 198–259).
-/

public section

noncomputable section

namespace Papers.arxiv_0903_2821

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

section JointContinuityAndConstraints

/-- A supermodular function `Ψ` vanishing at hyperplanes that is continuous in each variable
separately on `[0, ∞)` is jointly continuous on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_of_isSupermodular_separate {Ψ : ℝ → ℝ → ℝ}
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hcont₁ : ∀ y : ℝ, 0 ≤ y → ContinuousOn (fun x : ℝ ↦ Ψ x y) (Ici 0))
    (hcont₂ : ∀ x : ℝ, 0 ≤ x → ContinuousOn (fun y : ℝ ↦ Ψ x y) (Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩ ε hε
  have hy₀_nn : 0 ≤ y₀ := hy₀
  have hy₀1 : (0 : ℝ) ≤ y₀ + 1 := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousOn_iff.mp (hcont₁ (y₀ + 1) hy₀1) x₀ hx₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousOn_iff.mp (hcont₂ x₀ hx₀) y₀ hy₀ (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have hx_d₁ : dist x x₀ < δ₁ := by
    rw [Real.dist_eq]
    exact hdist.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy_d₂ : dist y y₀ < δ₂ := by
    rw [Real.dist_eq]
    exact hdist.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hy_1 : |y - y₀| < 1 := hdist.2.trans_le (min_le_right _ _)
  have hy_le : y ≤ y₀ + 1 := by linarith [(abs_lt.mp hy_1).2]
  have hterm₂ : |Ψ x₀ y - Ψ x₀ y₀| < ε / 2 := by
    simpa only [Real.dist_eq] using hδ₂ y hy hy_d₂
  have hterm₁_aux : |Ψ x (y₀ + 1) - Ψ x₀ (y₀ + 1)| < ε / 2 := by
    simpa only [Real.dist_eq] using hδ₁ x hx hx_d₁
  have hterm₁ : |Ψ x y - Ψ x₀ y| < ε / 2 := by
    rcases le_total x₀ x with hxx₀ | hx₀x
    · have hdiff1 := hsup.diff_nonneg hx₀ hxx₀ hy hy_le
      have hdiff2 := hsup.diff_nonneg hx₀ hxx₀ le_rfl hy
      rw [hvan.1 x (hx₀.trans hxx₀), hvan.1 x₀ hx₀] at hdiff2
      have h0 : 0 ≤ Ψ x y - Ψ x₀ y := by linarith
      have h1 : Ψ x y - Ψ x₀ y ≤ Ψ x (y₀ + 1) - Ψ x₀ (y₀ + 1) := by linarith
      rw [abs_of_nonneg h0]
      exact h1.trans_lt ((le_abs_self _).trans_lt hterm₁_aux)
    · have hdiff1 := hsup.diff_nonneg hx hx₀x hy hy_le
      have hdiff2 := hsup.diff_nonneg hx hx₀x le_rfl hy
      rw [hvan.1 x₀ hx₀, hvan.1 x hx] at hdiff2
      have h0 : 0 ≤ Ψ x₀ y - Ψ x y := by linarith
      have h1 : Ψ x₀ y - Ψ x y ≤ Ψ x₀ (y₀ + 1) - Ψ x (y₀ + 1) := by linarith
      rw [abs_sub_comm, abs_of_nonneg h0]
      exact h1.trans_lt ((le_abs_self _).trans_lt (by simpa only [abs_sub_comm] using hterm₁_aux))
  rw [Real.dist_eq]
  calc |Ψ x y - Ψ x₀ y₀|
      = |(Ψ x y - Ψ x₀ y) + (Ψ x₀ y - Ψ x₀ y₀)| := by ring_nf
    _ ≤ |Ψ x y - Ψ x₀ y| + |Ψ x₀ y - Ψ x₀ y₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm₁ hterm₂
    _ = ε := add_halves ε

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma vanishesAtInfinity_of_lintegral_lt_top {f : E → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x : E, 0 ≤ f x) (hf_int : (∫⁻ x : E, ENNReal.ofReal (f x)) < ⊤) :
    VanishesAtInfinity f := by
  refine ⟨hf_meas, hf_nn, fun t ht ↦ ?_⟩
  have hsub : {x : E | t < f x} ⊆ {x : E | ENNReal.ofReal t ≤ ENNReal.ofReal (f x)} := fun x hx ↦
    ENNReal.ofReal_le_ofReal (le_of_lt hx)
  have hmarkov := mul_meas_ge_le_lintegral (μ := volume)
    (ENNReal.measurable_ofReal.comp hf_meas) (ENNReal.ofReal t)
  have hpos : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hfin : ENNReal.ofReal t * volume {x : E | t < f x} < ⊤ :=
    ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov).trans_lt hf_int
  exact ENNReal.lt_top_of_mul_ne_top_right hfin.ne hpos

/-- Any pair `(f₁, f₂) ∈ InConstraintSet k₁ l₁ k₂ l₂` with `l₁, l₂ ≥ 0` satisfies
`VanishesAtInfinity f₁`. -/
theorem InConstraintSet.vanishesAtInfinity_left {k₁ l₁ k₂ l₂ : ℝ} {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    VanishesAtInfinity f₁ :=
  vanishesAtInfinity_of_lintegral_lt_top hc.1 (fun x ↦ (hc.2.2.1 x).1)
    (hc.2.2.2.2.1.trans_lt ENNReal.ofReal_lt_top)

/-- Any pair `(f₁, f₂) ∈ InConstraintSet k₁ l₁ k₂ l₂` with `l₁, l₂ ≥ 0` satisfies
`VanishesAtInfinity f₂`. -/
theorem InConstraintSet.vanishesAtInfinity_right {k₁ l₁ k₂ l₂ : ℝ} {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    VanishesAtInfinity f₂ :=
  vanishesAtInfinity_of_lintegral_lt_top hc.2.1 (fun x ↦ (hc.2.2.2.1 x).1)
    (hc.2.2.2.2.2.trans_lt ENNReal.ofReal_lt_top)

/-- Equal-volume centered ball indicators belong to `InConstraintSet k₁ l₁ k₂ l₂` when
`k₁, l₁, k₂, l₂ > 0`. -/
theorem centeredBall_indicators_mem_constraintSet [Nontrivial E] {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂) :
    InConstraintSet k₁ l₁ k₂ l₂
      ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
      ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) := by
  let B₁ := centeredBall E (l₁ / k₁)
  let B₂ := centeredBall E (l₂ / k₂)
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₂_meas : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
  refine ⟨measurable_const.indicator hB₁_meas, measurable_const.indicator hB₂_meas,
    fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · by_cases hx : x ∈ B₁
    · simp [B₁, indicator_of_mem hx, hk₁.le]
    · simp [B₁, indicator_of_notMem hx, hk₁.le]
  · by_cases hx : x ∈ B₂
    · simp [B₂, indicator_of_mem hx, hk₂.le]
    · simp [B₂, indicator_of_notMem hx, hk₂.le]
  · have hpt : (fun x : E ↦ ENNReal.ofReal (B₁.indicator (fun _ ↦ k₁) x)) =
        B₁.indicator (fun _ ↦ ENNReal.ofReal k₁) := by
      ext x; by_cases hx : x ∈ B₁ <;> simp [B₁, hx]
    rw [hpt, lintegral_indicator hB₁_meas, setLIntegral_const,
      volume_centeredBall (div_pos hl₁ hk₁).le, ← ENNReal.ofReal_mul hk₁.le,
      mul_div_cancel₀ _ hk₁.ne']
  · have hpt : (fun x : E ↦ ENNReal.ofReal (B₂.indicator (fun _ ↦ k₂) x)) =
        B₂.indicator (fun _ ↦ ENNReal.ofReal k₂) := by
      ext x; by_cases hx : x ∈ B₂ <;> simp [B₂, hx]
    rw [hpt, lintegral_indicator hB₂_meas, setLIntegral_const,
      volume_centeredBall (div_pos hl₂ hk₂).le, ← ENNReal.ofReal_mul hk₂.le,
      mul_div_cancel₀ _ hk₂.ne']

/-- If `(f₁, f₂) ∈ InConstraintSet k₁ l₁ k₂ l₂` with `k₁, k₂ ≥ 0`, then
`(schwarzSymm f₁, schwarzSymm f₂) ∈ InConstraintSet k₁ l₁ k₂ l₂`. -/
theorem InConstraintSet.schwarzSymm {k₁ l₁ k₂ l₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {f₁ f₂ : E → ℝ} (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    InConstraintSet k₁ l₁ k₂ l₂
      (Papers.arxiv_0903_2821.schwarzSymm f₁) (Papers.arxiv_0903_2821.schwarzSymm f₂) := by
  have hint_eq : ∀ {f : E → ℝ} {k : ℝ}, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ k) →
      (∫⁻ x : E, ENNReal.ofReal (Papers.arxiv_0903_2821.schwarzSymm f x)) =
        ∫⁻ x : E, ENNReal.ofReal (f x) := by
    intro f k hf_m hf_b
    have hpt : (fun x : E ↦ ENNReal.ofReal (Papers.arxiv_0903_2821.schwarzSymm f x)) =
        TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (f z)) := by
      ext x
      rw [schwarzSymm_def, ENNReal.ofReal_toReal
        ((schwarzRearrangement_ofReal_le_of_le_const (fun z ↦ (hf_b z).2) x).trans_lt
          ENNReal.ofReal_lt_top).ne]
    rw [hpt]
    exact TauCeti.lintegral_schwarzRearrangement volume
      (ENNReal.measurable_ofReal.comp hf_m).aemeasurable
  refine ⟨measurable_schwarzSymm f₁, measurable_schwarzSymm f₂, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · refine ⟨schwarzSymm_nonneg f₁ x, ?_⟩
    rw [schwarzSymm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (schwarzRearrangement_ofReal_le_of_le_const (fun z ↦ (hc.2.2.1 z).2) x)).trans_eq
      (ENNReal.toReal_ofReal hk₁)
  · refine ⟨schwarzSymm_nonneg f₂ x, ?_⟩
    rw [schwarzSymm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (schwarzRearrangement_ofReal_le_of_le_const (fun z ↦ (hc.2.2.2.1 z).2) x)).trans_eq
      (ENNReal.toReal_ofReal hk₂)
  · rw [hint_eq hc.1 hc.2.2.1]; exact hc.2.2.2.2.1
  · rw [hint_eq hc.2.1 hc.2.2.2.1]; exact hc.2.2.2.2.2

/-- A centered open ball indicator `k • 1_{B}` with `B = centeredBall E (l / k)` agrees
everywhere with its Schwarz symmetrization `schwarzSymm (k • 1_{B})` when `k > 0, l > 0`
and `[Nontrivial E]`. -/
theorem schwarzSymm_centeredBall_indicator
    [Nontrivial E] {k l : ℝ} (hk : 0 < k) (_hl : 0 < l) :
    schwarzSymm ((centeredBall E (l / k)).indicator (fun _ ↦ k)) =
      (centeredBall E (l / k)).indicator (fun _ ↦ k) := by
  let B := centeredBall E (l / k)
  ext x
  rw [schwarzSymm_def]
  have hofReal : (fun z : E ↦ ENNReal.ofReal (B.indicator (fun _ ↦ k) z)) =
      B.indicator (fun _ ↦ ENNReal.ofReal k) := by
    ext z; by_cases hz : z ∈ B <;> simp [B, hz]
  rw [hofReal, TauCeti.schwarzRearrangement_indicator]
  have hiff : volume (Metric.ball (0 : E) ‖x‖) < volume B ↔ x ∈ B := by
    constructor
    · intro hlt
      by_contra hx
      dsimp only [B] at hx
      rw [centeredBall_def, Metric.mem_ball, dist_zero_right, not_lt] at hx
      exact not_lt.mpr (measure_mono (Metric.ball_subset_ball hx)) hlt
    · intro hx
      dsimp only [B] at hx ⊢
      rw [centeredBall_def] at hx ⊢
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hpos : 0 < volume (Metric.ball (0 : E) (centeredBallRadius E (l / k)) \
          Metric.closedBall (0 : E) ‖x‖) := by
        obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
        let m := (‖x‖ + centeredBallRadius E (l / k)) / 2
        have hm_pos : 0 < m := by dsimp only [m]; linarith [norm_nonneg x]
        have hm_norm : ‖m • e‖ = m := by
          rw [norm_smul, Real.norm_of_nonneg hm_pos.le, he, mul_one]
        refine (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume
          ⟨m • e, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, hm_norm]; dsimp only [m]; linarith
        · rw [Metric.mem_closedBall, dist_zero_right, hm_norm, not_le]; dsimp only [m]; linarith
      have hdiff_le : volume (Metric.ball (0 : E) (centeredBallRadius E (l / k)) \
          Metric.closedBall (0 : E) ‖x‖) ≤
          volume (Metric.ball (0 : E) (centeredBallRadius E (l / k))) -
            volume (Metric.ball (0 : E) ‖x‖) := by
        calc volume (Metric.ball (0 : E) (centeredBallRadius E (l / k)) \
              Metric.closedBall (0 : E) ‖x‖)
            ≤ volume (Metric.ball (0 : E) (centeredBallRadius E (l / k)) \
                Metric.ball (0 : E) ‖x‖) :=
              measure_mono (sdiff_subset_sdiff_right Metric.ball_subset_closedBall)
          _ = volume (Metric.ball (0 : E) (centeredBallRadius E (l / k))) -
                volume (Metric.ball (0 : E) ‖x‖) :=
              measure_sdiff (Metric.ball_subset_ball hx.le) Metric.isOpen_ball.nullMeasurableSet
                measure_ball_lt_top.ne
      exact tsub_pos_iff_lt.mp (hpos.trans_le hdiff_le)
  by_cases hx : x ∈ B
  · have hx' : volume (Metric.ball (0 : E) ‖x‖) < volume B := hiff.mpr hx
    simp [B, hx, hx', ENNReal.toReal_ofReal hk.le]
  · have hx' : ¬ volume (Metric.ball (0 : E) ‖x‖) < volume B := fun h ↦ hx (hiff.mp h)
    simp [B, hx, hx']

end JointContinuityAndConstraints

section Equations31And32

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
/-- Symmetry of `rieszFunctional` under swapping `(f, g)` and the two arguments of `Ψ`. -/
theorem rieszFunctional_swap (Ψ : ℝ → ℝ → ℝ) (j : ℝ → ℝ) (f g : E → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y)
    (hΨ_meas : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0))
    (hj_meas : Measurable fun r : ℝ ↦ j (max r 0)) :
    rieszFunctional Ψ j f g = rieszFunctional (fun a b ↦ Ψ b a) j g f := by
  have hj_norm : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
    have : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
      funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
    rw [this]; exact hj_meas.comp (measurable_fst.sub measurable_snd).norm
  have hm1 : Measurable fun p : E × E ↦ ENNReal.ofReal (Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ hj_norm)
    convert hΨ_meas.comp
      ((hf_meas.comp measurable_fst).prodMk (hg_meas.comp measurable_snd)) using 1
    ext p; simp [max_eq_left (hf_nn p.1), max_eq_left (hg_nn p.2)]
  simp only [rieszFunctional_def]
  refine (lintegral_lintegral_swap hm1.aemeasurable).trans ?_
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  rw [norm_sub_rev]

private lemma measurable_acDerivativeDensity_joint_Ioi {Ψ : ℝ → ℝ → ℝ}
    (hmeas_prod : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0)) :
    Measurable fun q : ℝ × ℝ ↦
      (Ioi (0 : ℝ)).indicator
        (fun s ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (max q.1 0) u) s) q.2 := by
  let D : ℝ × ℝ → ℝ := fun q ↦
    (Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        ((2 : ℝ) ^ n * (Ψ (max q.1 0) (max (q.2 + (2 : ℝ)⁻¹ ^ n) 0) - Ψ (max q.1 0) (max q.2 0))))
      atTop).toReal
  have hD_meas : Measurable D := by
    refine ENNReal.measurable_toReal.comp (Measurable.liminf fun n ↦ ?_)
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Measurable.sub ?_ ?_))
    · exact hmeas_prod.comp
        (measurable_fst.prodMk (measurable_snd.add measurable_const))
    · exact hmeas_prod.comp (measurable_fst.prodMk measurable_snd)
  have heq : (fun q : ℝ × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun s ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (max q.1 0) u) s) q.2) =
      {q : ℝ × ℝ | 0 < q.2}.indicator D := by
    ext q
    by_cases hq : 0 < q.2
    · have hmem : q.2 ∈ Ioi (0 : ℝ) := hq
      have hmax1 : max q.2 0 = q.2 := max_eq_left hq.le
      have hmax2 : ∀ n : ℕ, max (q.2 + (2 : ℝ)⁻¹ ^ n) 0 = q.2 + (2 : ℝ)⁻¹ ^ n := fun n ↦
        max_eq_left (by linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)])
      simp only [hmem, indicator_of_mem, mem_ofPred_eq, hq, D, acDerivativeDensity_def,
        hmax1, hmax2]
    · have hnot : q.2 ∉ Ioi (0 : ℝ) := hq
      simp [hnot, hq]
  rw [heq]
  exact hD_meas.indicator (measurableSet_lt measurable_const measurable_snd)

/-- Fubini representation of `rieszFunctional Ψ j f g` using `acDerivativeDensity` in the second
variable when `Ψ(s₁, ·)` is absolutely continuous on `[0, b]` for all `s₁, b ≥ 0`. -/
private lemma rieszFunctional_eq_lintegral_acDerivativeDensity {Ψ : ℝ → ℝ → ℝ}
    (hmeas_prod : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0))
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hac₂ : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Ψ s₁ u) 0 b)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f g : E → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x : E, 0 ≤ f x)
    (hg_meas : Measurable g) (hg_nn : ∀ y : E, 0 ≤ g y) :
    rieszFunctional Ψ j f g =
      ∫⁻ x : E, ∫⁻ s in Ioi (0 : ℝ),
        (∫⁻ y : E,
          ({z : E | s ≤ g z}).indicator (1 : E → ℝ≥0∞) y * ENNReal.ofReal (j ‖x - y‖)) *
        ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (f x) u) s) := by
  have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hj_meas : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
    have : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
      funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
    rw [this]; exact hj_anti.measurable.comp (measurable_fst.sub measurable_snd).norm
  have hD_meas := measurable_acDerivativeDensity_joint_Ioi hmeas_prod
  let Φ : (E × E) × ℝ → ℝ≥0∞ := fun q ↦
    ({z : E | q.2 ≤ g z}).indicator (1 : E → ℝ≥0∞) q.1.2 *
    ENNReal.ofReal (j ‖q.1.1 - q.1.2‖) *
    ENNReal.ofReal
      ((Ioi (0 : ℝ)).indicator (fun s ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (max (f q.1.1) 0) u) s)
        q.2)
  have hΦ_meas : Measurable Φ := by
    have hset : MeasurableSet {q : (E × E) × ℝ | q.2 ≤ g q.1.2} :=
      measurableSet_le measurable_snd (hg_meas.comp (measurable_snd.comp measurable_fst))
    have hind : Measurable fun q : (E × E) × ℝ ↦
        ({z : E | q.2 ≤ g z}).indicator (1 : E → ℝ≥0∞) q.1.2 := by
      have : (fun q : (E × E) × ℝ ↦ ({z : E | q.2 ≤ g z}).indicator (1 : E → ℝ≥0∞) q.1.2) =
          {q : (E × E) × ℝ | q.2 ≤ g q.1.2}.indicator 1 := by
        ext q; by_cases hq : q.2 ≤ g q.1.2 <;> simp [hq]
      rw [this]; exact measurable_const.indicator hset
    refine (hind.mul (ENNReal.measurable_ofReal.comp (hj_meas.comp measurable_fst))).mul ?_
    exact ENNReal.measurable_ofReal.comp
      (hD_meas.comp ((hf_meas.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  have h_prod_lhs : rieszFunctional Ψ j f g =
      ∫⁻ p : E × E, ENNReal.ofReal (Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) := by
    have hm : Measurable fun p : E × E ↦ ENNReal.ofReal (Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ hj_meas)
      convert hmeas_prod.comp
        ((hf_meas.comp measurable_fst).prodMk (hg_meas.comp measurable_snd)) using 1
      ext p; simp [max_eq_left (hf_nn p.1), max_eq_left (hg_nn p.2)]
    exact (lintegral_prod _ hm.aemeasurable).symm
  rw [h_prod_lhs]
  have hpt_pair : ∀ p : E × E,
      ENNReal.ofReal (Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) = ∫⁻ s : ℝ, Φ (p, s) := by
    intro p
    have hΨ_id : ENNReal.ofReal (Ψ (f p.1) (g p.2)) =
        ∫⁻ s in Ioc (0 : ℝ) (g p.2),
          ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (f p.1) u) s) := by
      have hint_on : IntegrableOn (acDerivativeDensity (fun u : ℝ ↦ Ψ (f p.1) u))
          (Ioc 0 (g p.2)) volume := by
        have hae_eq : (fun s : ℝ ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (f p.1) u) s) =ᵐ[
            volume.restrict (Ioc 0 (g p.2))] deriv (fun u : ℝ ↦ Ψ (f p.1) u) := by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [(hac₂ (f p.1) (hf_nn p.1) (g p.2) (hg_nn p.2)).boundedVariationOn
            |>.ae_differentiableAt_of_mem_uIcc] with s hs hmem
          have hdiff := hs (uIoc_subset_uIcc (by rwa [uIoc_of_le (hg_nn p.2)]))
          have hderiv_nn : 0 ≤ deriv (fun u : ℝ ↦ Ψ (f p.1) u) s := by
            have hsl : Tendsto
                (fun n : ℕ ↦ (2 : ℝ) ^ n * (Ψ (f p.1) (s + (2 : ℝ)⁻¹ ^ n) - Ψ (f p.1) s))
                atTop (𝓝 (deriv (fun u : ℝ ↦ Ψ (f p.1) u) s)) := by
              have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
                tendsto_pow_atTop_nhds_zero_of_lt_one
                  (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
              have h1 := hdiff.hasDerivAt.tendsto_slope_zero_right.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
                  (.of_forall fun n ↦ pow_pos (by norm_num) n))
              refine h1.congr fun n ↦ ?_
              simp only [Function.comp_apply, smul_eq_mul, inv_pow, inv_inv]
            refine ge_of_tendsto' hsl fun n ↦ ?_
            have hstep_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := pow_pos (by norm_num) n
            refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
            exact hsup.mono_right hvan (hf_nn p.1) hmem.1.le (le_add_of_nonneg_right hstep_pos.le)
          exact acDerivativeDensity_eq_of_hasDerivAt hderiv_nn hdiff.hasDerivAt
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hg_nn p.2)).mp
          (hac₂ (f p.1) (hf_nn p.1) (g p.2) (hg_nn p.2)).intervalIntegrable_deriv).congr_fun_ae
          hae_eq.symm
      have hsub := setIntegral_Ioc_acDerivativeDensity_eq_sub
        (fun _ hu₁ _ _ hu ↦ hsup.mono_right hvan (hf_nn p.1) hu₁ hu)
        (hg_nn p.2) (hac₂ (f p.1) (hf_nn p.1) (g p.2) (hg_nn p.2))
      rw [hvan.1 (f p.1) (hf_nn p.1), sub_zero] at hsub
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (.of_forall fun s ↦ acDerivativeDensity_nonneg _ s), hsub]
    rw [ENNReal.ofReal_mul (hsup.nonneg hvan (hf_nn p.1) (hg_nn p.2)), hΨ_id,
      mul_comm _ (ENNReal.ofReal (j ‖p.1 - p.2‖)),
      ← lintegral_indicator measurableSet_Ioc]
    have h_ind_eq : ∀ s : ℝ,
        ENNReal.ofReal (j ‖p.1 - p.2‖) *
          (Ioc (0 : ℝ) (g p.2)).indicator
            (fun t ↦ ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (f p.1) u) t)) s =
        ENNReal.ofReal (j ‖p.1 - p.2‖) *
          ENNReal.ofReal
            ((Ioi (0 : ℝ)).indicator
              (fun t ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (max (f p.1) 0) u) t) s) *
          (Ioc (0 : ℝ) (g p.2)).indicator (1 : ℝ → ℝ≥0∞) s := by
      intro s
      by_cases hs : s ∈ Ioc (0 : ℝ) (g p.2)
      · have hs0 : s ∈ Ioi (0 : ℝ) := hs.1
        simp [hs, hs0, max_eq_left (hf_nn p.1)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero, mul_zero]
    have hpull :
        ENNReal.ofReal (j ‖p.1 - p.2‖) *
          (∫⁻ s : ℝ,
            (Ioc (0 : ℝ) (g p.2)).indicator
              (fun t ↦ ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (f p.1) u) t)) s) =
        ∫⁻ s : ℝ,
          ENNReal.ofReal (j ‖p.1 - p.2‖) *
            (Ioc (0 : ℝ) (g p.2)).indicator
              (fun t ↦ ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (f p.1) u) t)) s :=
      (lintegral_const_mul' (ENNReal.ofReal (j ‖p.1 - p.2‖)) _ ENNReal.ofReal_ne_top).symm
    rw [hpull, lintegral_congr h_ind_eq]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs0 : 0 < s
    · by_cases hsg : s ≤ g p.2
      · have hmem_ioc : s ∈ Ioc (0 : ℝ) (g p.2) := ⟨hs0, hsg⟩
        have hmem_ioi : s ∈ Ioi (0 : ℝ) := hs0
        dsimp only [Φ]
        rw [Set.indicator_of_mem hmem_ioc, Set.indicator_of_mem hmem_ioi,
          Set.indicator_of_mem (show p.2 ∈ {z : E | s ≤ g z} from hsg),
          max_eq_left (hf_nn p.1), Pi.one_apply, Pi.one_apply, mul_one, one_mul, mul_comm]
      · have hnot_ioc : s ∉ Ioc (0 : ℝ) (g p.2) := fun h ↦ hsg h.2
        dsimp only [Φ]
        rw [Set.indicator_of_notMem hnot_ioc,
          Set.indicator_of_notMem (show p.2 ∉ {z : E | s ≤ g z} from hsg),
          mul_zero, zero_mul, zero_mul]
    · have hnot_ioc : s ∉ Ioc (0 : ℝ) (g p.2) := fun h ↦ hs0 h.1
      have hnot_ioi : s ∉ Ioi (0 : ℝ) := hs0
      dsimp only [Φ]
      rw [Set.indicator_of_notMem hnot_ioc, Set.indicator_of_notMem hnot_ioi,
        ENNReal.ofReal_zero, mul_zero, mul_zero]
  have hΦ_curried : Measurable fun p : E × E ↦ ∫⁻ s : ℝ, Φ (p, s) :=
    Measurable.lintegral_prod_right' hΦ_meas
  have h_prod_split :
      (∫⁻ p : E × E, ∫⁻ s : ℝ, Φ (p, s)) = ∫⁻ x : E, ∫⁻ y : E, ∫⁻ s : ℝ, Φ ((x, y), s) :=
    lintegral_prod (fun p : E × E ↦ ∫⁻ s : ℝ, Φ (p, s)) hΦ_curried.aemeasurable
  rw [lintegral_congr hpt_pair, h_prod_split]
  refine lintegral_congr fun x ↦ ?_
  have hΦx_meas : Measurable fun q : E × ℝ ↦ Φ ((x, q.1), q.2) :=
    hΦ_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hΦx_meas.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : 0 < s
  · have hmem : s ∈ Ioi (0 : ℝ) := hs
    simp only [hmem, indicator_of_mem, Φ, max_eq_left (hf_nn x)]
    have h_const_meas : Measurable fun y : E ↦
        ({z : E | s ≤ g z}).indicator (1 : E → ℝ≥0∞) y * ENNReal.ofReal (j ‖x - y‖) :=
      (measurable_const.indicator (measurableSet_le measurable_const hg_meas)).mul
        (ENNReal.measurable_ofReal.comp (hj_meas.comp (measurable_const.prodMk measurable_id)))
    rw [← lintegral_mul_const _ h_const_meas]
  · have hnot : s ∉ Ioi (0 : ℝ) := hs
    dsimp only [Φ]
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot,
      ENNReal.ofReal_zero]
    simp

/-- **Equation `(3.1)` (ray-subhomogeneous form)**: replacing `f₁*` by `k₁ • 1_{B₁}` does not
decrease `J(f₁*, f₂*)` when `Ψ(s₁, ·)` is absolutely continuous on `[0, b]` and
`Ψ(t * x, r) ≤ t * Ψ(x, r)`. -/
theorem rieszFunctional_le_centeredBall_left_of_ray {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (_hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ}
    (hmeas_prod : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0))
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hray : ∀ ⦃x t r : ℝ⦄, 0 ≤ x → x ≤ k₁ → 0 < t → t < 1 → 0 ≤ r → Ψ (t * x) r ≤ t * Ψ x r)
    (hac₂ : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Ψ s₁ u) 0 b)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) ≤
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) := by
  let B₁ := centeredBall E (l₁ / k₁)
  let b₁ : E → ℝ := B₁.indicator (fun _ ↦ k₁)
  have hc_star := hc.schwarzSymm hk₁.le hk₂.le
  have hb₁_meas : Measurable b₁ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hb₁_nn : ∀ x : E, 0 ≤ b₁ x := fun x ↦ by
    by_cases hx : x ∈ B₁ <;> simp [b₁, hx, hk₁.le]
  rw [rieszFunctional_eq_lintegral_acDerivativeDensity hmeas_prod hvan hsup hac₂ hj
      (measurable_schwarzSymm f₁) (schwarzSymm_nonneg f₁)
      (measurable_schwarzSymm f₂) (schwarzSymm_nonneg f₂),
    rieszFunctional_eq_lintegral_acDerivativeDensity hmeas_prod hvan hsup hac₂ hj
      hb₁_meas hb₁_nn (measurable_schwarzSymm f₂) (schwarzSymm_nonneg f₂)]
  have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hj_meas : Measurable fun r : ℝ ↦ j (max r 0) := hj_anti.measurable
  let u_enn : E → ℝ → ℝ≥0∞ := fun x s ↦
    ∫⁻ y : E, ({z : E | s ≤ schwarzSymm f₂ z}).indicator (1 : E → ℝ≥0∞) y *
      ENNReal.ofReal (j ‖x - y‖)
  let u_real : E → ℝ → ℝ := fun x s ↦ (u_enn x s).toReal
  have hu_fin : ∀ (x : E) {s : ℝ}, 0 < s → u_enn x s ≠ ⊤ := by
    intro x s hs
    have hvol : volume {z : E | s ≤ schwarzSymm f₂ z} ≠ ⊤ := by
      have hsub : {z : E | s ≤ schwarzSymm f₂ z} ⊆
          {z : E | ENNReal.ofReal s ≤ ENNReal.ofReal (schwarzSymm f₂ z)} := fun z hz ↦
        ENNReal.ofReal_le_ofReal hz
      have hmarkov := mul_meas_ge_le_lintegral (μ := volume)
        (ENNReal.measurable_ofReal.comp (measurable_schwarzSymm f₂)) (ENNReal.ofReal s)
      have hlt : ENNReal.ofReal s * volume {z : E | s ≤ schwarzSymm f₂ z} < ⊤ :=
        ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov).trans_lt
          (hc_star.2.2.2.2.2.trans_lt ENNReal.ofReal_lt_top)
      exact (ENNReal.lt_top_of_mul_ne_top_right hlt.ne (ENNReal.ofReal_pos.mpr hs).ne').ne
    have hle : u_enn x s ≤ ENNReal.ofReal (j 0) * volume {z : E | s ≤ schwarzSymm f₂ z} := by
      calc u_enn x s
          ≤ ∫⁻ y : E,
              ({z : E | s ≤ schwarzSymm f₂ z}).indicator (fun _ ↦ ENNReal.ofReal (j 0)) y := by
              refine lintegral_mono fun y ↦ ?_
              by_cases hy : s ≤ schwarzSymm f₂ y
              · simp only [mem_ofPred_eq, hy, indicator_of_mem, Pi.one_apply, one_mul]
                exact ENNReal.ofReal_le_ofReal (hj.2 le_rfl (norm_nonneg _) (norm_nonneg _))
              · simp [hy]
        _ = ENNReal.ofReal (j 0) * volume {z : E | s ≤ schwarzSymm f₂ z} := by
              rw [lintegral_indicator
                (measurableSet_le measurable_const (measurable_schwarzSymm f₂)),
                setLIntegral_const]
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol.lt_top)).ne
  have hu_ofReal : ∀ (x : E) {s : ℝ}, 0 < s → ENNReal.ofReal (u_real x s) = u_enn x s :=
    fun x s hs ↦ ENNReal.ofReal_toReal (hu_fin x hs)
  have hu_meas_x : ∀ {s : ℝ}, 0 < s → Measurable fun x : E ↦ u_real x s := by
    intro s hs
    have hset : MeasurableSet {z : E | s ≤ schwarzSymm f₂ z} :=
      measurableSet_le measurable_const (measurable_schwarzSymm f₂)
    have hjn : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
      have : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
        funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
      rw [this]; exact hj_meas.comp (measurable_fst.sub measurable_snd).norm
    have h_pair : Measurable fun q : E × E ↦
        ({z : E | s ≤ schwarzSymm f₂ z}).indicator (1 : E → ℝ≥0∞) q.2 *
          ENNReal.ofReal (j ‖q.1 - q.2‖) :=
      ((measurable_const.indicator hset).comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp hjn)
    exact ENNReal.measurable_toReal.comp (Measurable.lintegral_prod_right' h_pair)
  have hu_anti_x : ∀ {s : ℝ}, 0 < s → ∀ ⦃x₁ x₂ : E⦄, ‖x₁‖ ≤ ‖x₂‖ → u_real x₂ s ≤ u_real x₁ s := by
    intro s hs x₁ x₂ hx
    refine ENNReal.toReal_mono (hu_fin x₁ hs) ?_
    have hpt : ∀ x : E,
        (fun y : E ↦ ({z : E | s ≤ schwarzSymm f₂ z}).indicator (1 : E → ℝ≥0∞) y *
          ENNReal.ofReal (j ‖x - y‖)) =
        fun y : E ↦ ENNReal.ofReal
          (j ‖x - y‖ * ({z : E | s ≤ schwarzSymm f₂ z}).indicator (1 : E → ℝ) y) := fun x ↦ by
      ext y
      by_cases hy : s ≤ schwarzSymm f₂ y <;> simp [hy, mul_comm]
    dsimp only [u_enn]
    rw [hpt x₂, hpt x₁]
    refine lintegral_kernel_radial_antitone hj
      (measurable_const.indicator (measurableSet_le measurable_const (measurable_schwarzSymm f₂)))
      (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
      (fun y₁ y₂ hy ↦ ?_) hx
    by_cases hy₂ : s ≤ schwarzSymm f₂ y₂
    · have hfin₂ : TauCeti.schwarzRearrangement volume
          (fun z : E ↦ ENNReal.ofReal (f₂ z)) y₂ ≠ ⊤ :=
        ((schwarzRearrangement_ofReal_le_of_le_const (fun z ↦ (hc.2.2.2.1 z).2) y₂).trans_lt
          ENNReal.ofReal_lt_top).ne
      have hfin₁ : TauCeti.schwarzRearrangement volume
          (fun z : E ↦ ENNReal.ofReal (f₂ z)) y₁ ≠ ⊤ :=
        ((schwarzRearrangement_ofReal_le_of_le_const (fun z ↦ (hc.2.2.2.1 z).2) y₁).trans_lt
          ENNReal.ofReal_lt_top).ne
      have hy₁ : s ≤ schwarzSymm f₂ y₁ := hy₂.trans (schwarzSymm_le_of_norm_le f₂ hy hfin₁)
      simp [hy₁, hy₂]
    · simp only [mem_ofPred_eq, hy₂, not_false_eq_true, indicator_of_notMem]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁
  -- Step A: For each `x : E`, compare `∫⁻ s in Ioi 0` via
  -- `lintegral_antitone_mul_acDerivativeDensity_le`
  have h_stepA : ∀ x : E,
      (∫⁻ s in Ioi (0 : ℝ),
        u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (schwarzSymm f₁ x) u) s)) ≤
      ENNReal.ofReal (schwarzSymm f₁ x / k₁) *
        ∫⁻ s in Ioi (0 : ℝ),
          u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s) := by
    intro x
    have hw_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ u_real x s := fun _ _ ↦ ENNReal.toReal_nonneg
    have hw_anti : AntitoneOn (u_real x) (Ioi 0) := fun s₁ hs₁ s₂ _ hss ↦
      ENNReal.toReal_mono (hu_fin x hs₁)
        (lintegral_mono fun y ↦ mul_le_mul_left
          (Set.indicator_le_indicator_of_subset (fun z hz ↦ hss.trans hz) (fun _ ↦ zero_le) y) _)
    let g_pos : ℝ → ℝ → ℝ := fun r u ↦ Ψ (max r 0) (max u 0)
    have hrew : ∀ (r : ℝ), 0 ≤ r →
        (∫⁻ s in Ioi (0 : ℝ),
          u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ r u) s)) =
        ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (u_real x s * acDerivativeDensity (g_pos r) s) := by
      intro r hr
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hd_eq : acDerivativeDensity (g_pos r) s =
          acDerivativeDensity (fun u : ℝ ↦ Ψ r u) s := by
        rw [acDerivativeDensity_def, acDerivativeDensity_def]
        dsimp only [g_pos]
        refine congrArg ENNReal.toReal (Filter.liminf_congr (.of_forall fun n ↦ ?_))
        have hstep_nn : 0 ≤ s + (2 : ℝ)⁻¹ ^ n := by
          have h1 : (0 : ℝ) < s := hs
          have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
          linarith
        simp only [max_eq_left hr, max_eq_left hs.le, max_eq_left hstep_nn]
      rw [← hu_ofReal x hs, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hd_eq]
    have hg_ac : ∀ (r : ℝ), 0 ≤ r → ∀ (b : ℝ), 0 ≤ b →
        AbsolutelyContinuousOnInterval (g_pos r) 0 b := by
      intro r hr b hb
      refine (hac₂ r hr b hb).congr fun u hu ↦ ?_
      rw [uIcc_of_le hb] at hu
      simp [g_pos, max_eq_left hr, max_eq_left hu.1]
    rw [hrew (schwarzSymm f₁ x) (schwarzSymm_nonneg f₁ x), hrew k₁ hk₁.le]
    refine lintegral_antitone_mul_acDerivativeDensity_le hw_nn hw_anti
      (hmeas_prod.comp (measurable_const.prodMk measurable_id))
      (by
        change Ψ (max (schwarzSymm f₁ x) 0) (max 0 0) = 0
        rw [max_eq_left (schwarzSymm_nonneg f₁ x), max_eq_right le_rfl,
          hvan.1 _ (schwarzSymm_nonneg f₁ x)])
      (fun u₁ hu₁ u₂ hu₂ hu ↦ by
        change Ψ (max (schwarzSymm f₁ x) 0) (max u₁ 0) ≤ Ψ (max (schwarzSymm f₁ x) 0) (max u₂ 0)
        rw [max_eq_left (schwarzSymm_nonneg f₁ x), max_eq_left (mem_Ici.mp hu₁),
          max_eq_left (mem_Ici.mp hu₂)]
        exact hsup.mono_right hvan (schwarzSymm_nonneg f₁ x) (mem_Ici.mp hu₁) hu)
      (hg_ac _ (schwarzSymm_nonneg f₁ x))
      (hmeas_prod.comp (measurable_const.prodMk measurable_id))
      (by
        change Ψ (max k₁ 0) (max 0 0) = 0
        rw [max_eq_left hk₁.le, max_eq_right le_rfl, hvan.1 k₁ hk₁.le])
      (fun u₁ hu₁ u₂ hu₂ hu ↦ by
        change Ψ (max k₁ 0) (max u₁ 0) ≤ Ψ (max k₁ 0) (max u₂ 0)
        rw [max_eq_left hk₁.le, max_eq_left (mem_Ici.mp hu₁), max_eq_left (mem_Ici.mp hu₂)]
        exact hsup.mono_right hvan hk₁.le (mem_Ici.mp hu₁) hu)
      (hg_ac k₁ hk₁.le)
      (div_nonneg (schwarzSymm_nonneg f₁ x) hk₁.le)
      (fun r hr ↦ ?_)
    change Ψ (max (schwarzSymm f₁ x) 0) (max r 0) ≤
      (schwarzSymm f₁ x / k₁) * Ψ (max k₁ 0) (max r 0)
    rw [max_eq_left (schwarzSymm_nonneg f₁ x), max_eq_left hk₁.le, max_eq_left hr]
    have hfx_le : schwarzSymm f₁ x ≤ k₁ := (hc_star.2.2.1 x).2
    rcases eq_or_lt_of_le (schwarzSymm_nonneg f₁ x) with h0 | hpos
    · rw [← h0, hvan.2 r hr, zero_div, zero_mul]
    · rcases eq_or_lt_of_le hfx_le with heqk | hltk
      · rw [heqk, div_self hk₁.ne', one_mul]
      · have h1 := hray hk₁.le le_rfl (div_pos hpos hk₁) ((div_lt_one hk₁).mpr hltk) hr
        rwa [div_mul_cancel₀ _ hk₁.ne'] at h1
  -- Step B: Swap `x` and `s ∈ Ioi 0` and apply Lemma 2.6 (`lintegral_mul_comp_le_centeredBall`)
  have hD_meas := measurable_acDerivativeDensity_joint_Ioi hmeas_prod
  have hu_joint : Measurable fun p : E × ℝ ↦ u_enn p.1 p.2 := by
    have hset : MeasurableSet {q : (E × ℝ) × E | q.1.2 ≤ schwarzSymm f₂ q.2} :=
      measurableSet_le (measurable_snd.comp measurable_fst)
        ((measurable_schwarzSymm f₂).comp measurable_snd)
    have hind : Measurable fun q : (E × ℝ) × E ↦
        ({z : E | q.1.2 ≤ schwarzSymm f₂ z}).indicator (1 : E → ℝ≥0∞) q.2 := by
      have : (fun q : (E × ℝ) × E ↦
          ({z : E | q.1.2 ≤ schwarzSymm f₂ z}).indicator (1 : E → ℝ≥0∞) q.2) =
          {q : (E × ℝ) × E | q.1.2 ≤ schwarzSymm f₂ q.2}.indicator 1 := by
        ext q; by_cases hq : q.1.2 ≤ schwarzSymm f₂ q.2 <;> simp [hq]
      rw [this]; exact measurable_const.indicator hset
    have hjn : Measurable fun q : (E × ℝ) × E ↦ j ‖q.1.1 - q.2‖ := by
      have : (fun q : (E × ℝ) × E ↦ j ‖q.1.1 - q.2‖) =
          fun q : (E × ℝ) × E ↦ j (max ‖q.1.1 - q.2‖ 0) :=
        funext fun q ↦ by rw [max_eq_left (norm_nonneg _)]
      rw [this]; exact hj_meas.comp ((measurable_fst.comp measurable_fst).sub measurable_snd).norm
    exact Measurable.lintegral_prod_right' (hind.mul (ENNReal.measurable_ofReal.comp hjn))
  have h_integrand_meas : ∀ (g : E → ℝ), Measurable g → (∀ x, 0 ≤ g x) →
      Measurable fun p : E × ℝ ↦
        u_enn p.1 p.2 * ENNReal.ofReal
          ((Ioi (0 : ℝ)).indicator
            (fun s ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (g p.1) u) s) p.2) := by
    intro g hg_m hg_nn
    have hF_joint : Measurable fun p : E × ℝ ↦
        ENNReal.ofReal
          ((Ioi (0 : ℝ)).indicator
            (fun s ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (max (g p.1) 0) u) s) p.2) :=
      ENNReal.measurable_ofReal.comp
        (hD_meas.comp ((hg_m.comp measurable_fst).prodMk measurable_snd))
    have heq : (fun p : E × ℝ ↦
        u_enn p.1 p.2 * ENNReal.ofReal
          ((Ioi (0 : ℝ)).indicator
            (fun s ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (g p.1) u) s) p.2)) =
        fun p : E × ℝ ↦
          u_enn p.1 p.2 * ENNReal.ofReal
            ((Ioi (0 : ℝ)).indicator
              (fun s ↦ acDerivativeDensity (fun u : ℝ ↦ Ψ (max (g p.1) 0) u) s) p.2) := by
      ext p; simp [max_eq_left (hg_nn p.1)]
    rw [heq]
    exact hu_joint.mul hF_joint
  have h_ae_Ioi : ∀ᵐ p : E × ℝ ∂(volume.prod (volume.restrict (Ioi 0))), p.2 ∈ Ioi (0 : ℝ) := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)]
    exact .of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioi
  have h_aem_k₁ :
      AEMeasurable
        (fun p : E × ℝ ↦
          u_enn p.1 p.2 * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) p.2))
        (volume.prod (volume.restrict (Ioi 0))) := by
    refine (h_integrand_meas (fun _ ↦ k₁) measurable_const (fun _ ↦ hk₁.le)).aemeasurable.congr ?_
    filter_upwards [h_ae_Ioi] with p hp
    simp [hp]
  calc (∫⁻ x : E, ∫⁻ s in Ioi (0 : ℝ),
        u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (schwarzSymm f₁ x) u) s))
      ≤ ∫⁻ x : E, ENNReal.ofReal (schwarzSymm f₁ x / k₁) *
          ∫⁻ s in Ioi (0 : ℝ),
            u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s) :=
        lintegral_mono h_stepA
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : E,
          ENNReal.ofReal (schwarzSymm f₁ x / k₁) *
            (u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s)) := by
        have haem : AEMeasurable
            (Function.uncurry fun x s ↦
              ENNReal.ofReal (schwarzSymm f₁ x / k₁) *
                (u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s)))
            (volume.prod (volume.restrict (Ioi 0))) :=
          ((ENNReal.measurable_ofReal.comp
            ((measurable_schwarzSymm f₁).div_const k₁)).comp measurable_fst).aemeasurable.mul
            h_aem_k₁
        simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_lintegral_swap haem
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : E,
          ENNReal.ofReal (b₁ x / k₁) *
            (u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
        let w_s : E → ℝ := fun x ↦ u_real x s * acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s / k₁
        have hw_s_meas : Measurable w_s :=
          ((hu_meas_x hs).mul measurable_const).div_const k₁
        have hw_s_nn : ∀ x : E, 0 ≤ w_s x := fun x ↦
          div_nonneg (mul_nonneg ENNReal.toReal_nonneg (acDerivativeDensity_nonneg _ s)) hk₁.le
        have hw_s_anti : ∀ ⦃x₁ x₂ : E⦄, ‖x₁‖ ≤ ‖x₂‖ → w_s x₂ ≤ w_s x₁ := fun x₁ x₂ hx ↦
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hu_anti_x hs hx) (acDerivativeDensity_nonneg _ s)) hk₁.le
        have h_id_lhs : (∫⁻ x : E, ENNReal.ofReal (schwarzSymm f₁ x / k₁) *
            (u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s))) =
            ∫⁻ x : E, ENNReal.ofReal (w_s x * schwarzSymm f₁ x) := by
          refine lintegral_congr fun x ↦ ?_
          rw [← hu_ofReal x hs, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (div_nonneg (schwarzSymm_nonneg f₁ x) hk₁.le)]
          refine congrArg ENNReal.ofReal ?_
          dsimp only [w_s, u_real]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
        have h_id_rhs : (∫⁻ x : E, ENNReal.ofReal (b₁ x / k₁) *
            (u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s))) =
            ∫⁻ x : E, ENNReal.ofReal (w_s x * B₁.indicator (fun _ ↦ k₁) x) := by
          refine lintegral_congr fun x ↦ ?_
          rw [← hu_ofReal x hs, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (div_nonneg (hb₁_nn x) hk₁.le)]
          refine congrArg ENNReal.ofReal ?_
          dsimp only [w_s, u_real, b₁]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
        rw [h_id_lhs, h_id_rhs]
        exact lintegral_mul_comp_le_centeredBall (Γ := id) hl₁ hk₁ rfl (fun _ hx ↦ hx)
          (fun _ _ _ _ _ ↦ le_rfl) hw_s_meas hw_s_nn hw_s_anti
          (measurable_schwarzSymm f₁) hc_star.2.2.1 hc_star.2.2.2.2.1
    _ = ∫⁻ x : E, ∫⁻ s in Ioi (0 : ℝ),
          u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (b₁ x) u) s) := by
        have haem : AEMeasurable
            (Function.uncurry fun x s ↦
              ENNReal.ofReal (b₁ x / k₁) *
                (u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) s)))
            (volume.prod (volume.restrict (Ioi 0))) :=
          ((ENNReal.measurable_ofReal.comp
            (hb₁_meas.div_const k₁)).comp measurable_fst).aemeasurable.mul
            h_aem_k₁
        rw [(lintegral_lintegral_swap haem).symm]
        refine lintegral_congr fun x ↦ ?_
        calc ∫⁻ y : ℝ in Ioi (0 : ℝ),
              ENNReal.ofReal (b₁ x / k₁) *
                (u_enn x y * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) y))
            = ENNReal.ofReal (b₁ x / k₁) *
                ∫⁻ y : ℝ in Ioi (0 : ℝ),
                  u_enn x y * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ k₁ u) y) :=
              lintegral_const_mul' (ENNReal.ofReal (b₁ x / k₁)) _ ENNReal.ofReal_ne_top
          _ = ∫⁻ s : ℝ in Ioi (0 : ℝ),
                u_enn x s * ENNReal.ofReal (acDerivativeDensity (fun u : ℝ ↦ Ψ (b₁ x) u) s) := by
              rw [← lintegral_const_mul' (ENNReal.ofReal (b₁ x / k₁)) _ ENNReal.ofReal_ne_top]
              refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
              by_cases hx : x ∈ B₁
              · simp [b₁, hx, div_self hk₁.ne']
              · have h0 : acDerivativeDensity (fun u : ℝ ↦ Ψ 0 u) s = 0 := by
                  rw [acDerivativeDensity_def]
                  have hterm : ∀ n : ℕ,
                      ENNReal.ofReal ((2 : ℝ) ^ n * (Ψ 0 (s + (2 : ℝ)⁻¹ ^ n) - Ψ 0 s)) = 0 :=
                    fun n ↦ by
                      have hnn : 0 ≤ s + (2 : ℝ)⁻¹ ^ n := by
                        have h1 : (0 : ℝ) < s := hs
                        have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
                        linarith
                      rw [hvan.2 _ hnn, hvan.2 s hs.le, sub_self, mul_zero, ENNReal.ofReal_zero]
                  simp_rw [hterm]
                  simp
                simp [b₁, hx, h0]

/-- **Equation `(3.1)`**: replacing `f₁*` by `k₁ • 1_{B₁}` does not decrease `J(f₁*, f₂*)`
when `Ψ(s₁, ·)` is absolutely continuous on `[0, b]` for all `s₁, b ≥ 0`. -/
theorem rieszFunctional_le_centeredBall_left {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₁ : SubhomogeneousFirstDiff Ψ)
    (hac₂ : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Ψ s₁ u) 0 b)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) ≤
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) := by
  have hmeas_prod : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) :=
    (hcont.comp_continuous ((continuous_fst.max continuous_const).prodMk
      (continuous_snd.max continuous_const))
      fun _ ↦ ⟨le_max_right _ _, le_max_right _ _⟩).measurable
  refine rieszFunctional_le_centeredBall_left_of_ray hk₁ hl₁ hk₂ hl₂ hmeas_prod hvan hsup
    (fun x t r hx _ ht₀ ht₁ hr ↦ ?_) hac₂ hj hc
  have h1 := hsub₁.le_zero hvan hx le_rfl hr ht₀.le ht₁.le
  rw [hvan.1 (t * x) (mul_nonneg ht₀.le hx), hvan.1 x hx] at h1
  linarith

/-- **Equation `(3.2)`**: replacing `f₂*` by `k₂ • 1_{B₂}` does not decrease `J(k₁ • 1_{B₁}, f₂*)`
when `Ψ(·, s₂)` is absolutely continuous on `[0, a]` for all `a, s₂ ≥ 0`. -/
theorem rieszFunctional_le_centeredBall_right {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₂ : SubhomogeneousSecondDiff Ψ)
    (hac₁ : ∀ s₂ : ℝ, 0 ≤ s₂ → ∀ a : ℝ, 0 ≤ a →
      AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Ψ u s₂) 0 a)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) ≤
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
        ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) := by
  let b₁ : E → ℝ := (centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)
  let b₂ : E → ℝ := (centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)
  have hb₁_meas : Measurable b₁ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hb₂_meas : Measurable b₂ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hb₁_nn : ∀ x : E, 0 ≤ b₁ x := fun x ↦ by
    by_cases hx : x ∈ centeredBall E (l₁ / k₁) <;> simp [b₁, hx, hk₁.le]
  have hb₂_nn : ∀ x : E, 0 ≤ b₂ x := fun x ↦ by
    by_cases hx : x ∈ centeredBall E (l₂ / k₂) <;> simp [b₂, hx, hk₂.le]
  have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hΨ_meas : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) :=
    (hcont.comp_continuous ((continuous_fst.max continuous_const).prodMk
      (continuous_snd.max continuous_const))
      fun _ ↦ ⟨le_max_right _ _, le_max_right _ _⟩).measurable
  rw [rieszFunctional_swap Ψ j b₁ (schwarzSymm f₂) hb₁_meas (measurable_schwarzSymm f₂)
      hb₁_nn (schwarzSymm_nonneg f₂) hΨ_meas hj_anti.measurable,
    rieszFunctional_swap Ψ j b₁ b₂ hb₁_meas hb₂_meas hb₁_nn hb₂_nn hΨ_meas hj_anti.measurable]
  have hc_balls := centeredBall_indicators_mem_constraintSet (E := E) hk₁ hl₁ hk₂ hl₂
  have hc_swap : InConstraintSet k₂ l₂ k₁ l₁ f₂ b₁ :=
    ⟨hc.2.1, hc_balls.1, hc.2.2.2.1, hc_balls.2.2.1, hc.2.2.2.2.2, hc_balls.2.2.2.2.1⟩
  have hcont_swap : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.2 p.1) (Ici 0 ×ˢ Ici 0) :=
    hcont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hvan_swap : VanishesAtHyperplanes (fun a b ↦ Ψ b a) := ⟨hvan.2, hvan.1⟩
  have hsup_swap : IsSupermodular (fun a b ↦ Ψ b a) := fun a b c d ha hab hc hcd ↦ by
    have h := hsup hc hcd ha hab; linarith
  have hsub_swap : SubhomogeneousFirstDiff (fun a b ↦ Ψ b a) := fun x b₁ b₂ t hx hb₁ hb₂ ht₀ ht₁ ↦
    hsub₂ hx hb₁ hb₂ ht₀ ht₁
  have hres := rieszFunctional_le_centeredBall_left hk₂ hl₂ hk₁ hl₁ hcont_swap hvan_swap hsup_swap
    hsub_swap hac₁ hj hc_swap
  simpa only [b₁, schwarzSymm_centeredBall_indicator hk₁ hl₁] using hres

private lemma continuousOn_Ici_of_forall_uIcc {f : ℝ → ℝ}
    (hf : ∀ a : ℝ, 0 ≤ a → ContinuousOn f (uIcc 0 a)) : ContinuousOn f (Ici 0) := by
  intro y hy
  have hy0 : 0 ≤ y := hy
  have hy1 : 0 ≤ y + 1 := by linarith
  have hsub : Ici (0 : ℝ) ∩ Iio (y + 1) ⊆ uIcc 0 (y + 1) := by
    rw [uIcc_of_le hy1]
    exact fun z hz ↦ ⟨hz.1, hz.2.le⟩
  exact (((hf (y + 1) hy1).mono hsub) y ⟨hy, lt_add_one y⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one y)))

/-- **Part 1 of Main Result (absolutely continuous case)**: for any separately absolutely
continuous supermodular integrand `Ψ` satisfying `(Ψ1)`, `(Ψ2)`, `(Ψ3)` and Riesz kernel `j`,
`J(f₁, f₂) ≤ J(k₁ 1_{B₁}, k₂ 1_{B₂})` for all `(f₁, f₂) ∈ C`. -/
theorem rieszFunctional_le_centeredBalls_of_absContinuous {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ}
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₁ : SubhomogeneousFirstDiff Ψ) (hsub₂ : SubhomogeneousSecondDiff Ψ)
    (hac₁ : ∀ s₂ : ℝ, 0 ≤ s₂ → ∀ a : ℝ, 0 ≤ a →
      AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Ψ u s₂) 0 a)
    (hac₂ : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Ψ s₁ u) 0 b)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j f₁ f₂ ≤
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
        ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) := by
  have hcont := continuousOn_of_isSupermodular_separate hvan hsup
    (fun y hy ↦ continuousOn_Ici_of_forall_uIcc fun a ha ↦ (hac₁ y hy a ha).continuousOn)
    (fun x hx ↦ continuousOn_Ici_of_forall_uIcc fun b hb ↦ (hac₂ x hx b hb).continuousOn)
  calc rieszFunctional Ψ j f₁ f₂
      ≤ rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) :=
        rieszFunctional_le_schwarzRearrangement hcont hvan hsup hj
          hc.vanishesAtInfinity_left hc.vanishesAtInfinity_right
    _ ≤ rieszFunctional Ψ j
          ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) :=
        rieszFunctional_le_centeredBall_left hk₁ hl₁ hk₂ hl₂ hcont hvan hsup hsub₁ hac₂ hj hc
    _ ≤ rieszFunctional Ψ j
          ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
          ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) :=
        rieszFunctional_le_centeredBall_right hk₁ hl₁ hk₂ hl₂ hcont hvan hsup hsub₂ hac₁ hj hc

/-- **Part 1 of Main Result (continuous + N-Luzin formulation via Remark 1)**: equivalent
statement assuming separate continuity and Luzin's condition `(N)` in each variable. -/
theorem rieszFunctional_le_centeredBalls_of_continuous_luzinN {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ}
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₁ : SubhomogeneousFirstDiff Ψ) (hsub₂ : SubhomogeneousSecondDiff Ψ)
    (hcont₁ : ∀ s₂ : ℝ, 0 ≤ s₂ → ∀ a : ℝ, 0 ≤ a →
      ContinuousOn (fun u : ℝ ↦ Ψ u s₂) (uIcc 0 a))
    (hluz₁ : ∀ s₂ : ℝ, 0 ≤ s₂ → ∀ a : ℝ, 0 ≤ a →
      HasLuzinNPropertyOn (fun u : ℝ ↦ Ψ u s₂) (uIcc 0 a))
    (hcont₂ : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      ContinuousOn (fun u : ℝ ↦ Ψ s₁ u) (uIcc 0 b))
    (hluz₂ : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      HasLuzinNPropertyOn (fun u : ℝ ↦ Ψ s₁ u) (uIcc 0 b))
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j f₁ f₂ ≤
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
        ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) := by
  refine rieszFunctional_le_centeredBalls_of_absContinuous hk₁ hl₁ hk₂ hl₂ hvan hsup hsub₁ hsub₂
    (fun s₂ hs₂ a ha ↦ ?_) (fun s₁ hs₁ b hb ↦ ?_) hj hc
  · rw [absContinuousOnInterval_iff_continuousOn_and_luzinN]
    · exact ⟨hcont₁ s₂ hs₂ a ha, hluz₁ s₂ hs₂ a ha⟩
    · intro u₁ hu₁ u₂ hu₂ hu
      rw [uIcc_of_le ha] at hu₁ hu₂
      exact hsup.mono_left hvan hu₁.1 hu hs₂
  · rw [absContinuousOnInterval_iff_continuousOn_and_luzinN]
    · exact ⟨hcont₂ s₁ hs₁ b hb, hluz₂ s₁ hs₁ b hb⟩
    · intro u₁ hu₁ u₂ hu₂ hu
      rw [uIcc_of_le hb] at hu₁ hu₂
      exact hsup.mono_right hvan hs₁ hu₁.1 hu

end Equations31And32

end Papers.arxiv_0903_2821
