module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hichem Hajaiej (H. Hajaiej), "Quantitative stability estimate for an optimization problem
   under constraints" (arXiv title: "Quantitative Stability Estimate of the Hardy-Littlewood
   Functional Under Constraints"), arXiv:0903.2826 (arXiv:0903.2826v1),
   https://arxiv.org/abs/0903.2826. Original paper copyright (c) 2009 Hichem Hajaiej, licensed
   under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_0903_2826.RadialTransport

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Source Statement Discrepancy and Proof-Step Notes for `arXiv:0903.2826v1`

Formal counterexamples on canonical $L^p(\mathbb{R}^n)$ and Euclidean ball/annulus carriers
documenting one statement discrepancy and two proof-step notes encountered when formalizing
H. Hajaiej, `arXiv:0903.2826v1`:

1. **Global linear radial decay vs. nonnegativity** (statement discrepancy in Corollary 2,
   Eq. (12)): an integrand $F : [0, \infty) \times [0, \infty) \to [0, \infty)$ cannot satisfy
   $F(r_1, a) \ge F(r_2, a) + \lambda(r_2 - r_1)$ globally for all $0 < r_1 < r_2$ with
   $\lambda > 0$, because fixing $r_1 = 1$ and taking $r_2 > 1 + F(1, a) / \lambda$ forces
   $F(r_2, a) < 0$. Consequently, the literal hypothesis conjunction of Corollary 2 is empty;
   quantitative stability requires localizing the linear slope lower bound near the level-set
   radius $R$ (or restricting to the unit-mass slice where the transport occurs).
2. **Star-shaped set volume when $\int u^p < 1$** (proof-step note in Step 2 of Theorem 1):
   because `radialConstraintSet` imposes the inequality constraint $\int_{\mathbb{R}^n} u^p \le 1$
   while $E$ is normalized by $a^p |E| = 1$, the star-shaped set $G$ satisfies
   $a^p |G| = \int_{\mathbb{R}^n} u^p \le 1 = a^p |E|$, so $|G| = |E|$ and
   $|E \setminus G| = |G \setminus E|$ need not hold when $\int_{\mathbb{R}^n} u^p < 1$
   (witnessed by $u = 0$ and $F = \mathrm{expIntegrand}\;p$). The conclusion $\mathcal{F}(v) \le
   \mathcal{F}(w)$ of Theorem 1 nevertheless holds via the inequality-measure bathtub principle.
3. **Concavity direction and inner-ray integral in Step 2 of Corollary 2** (proof-step notes
   preceding Eq. (17)): for $n \ge 2$, $x \mapsto x^{1/n}$ is strictly concave on $(0, \infty)$, so
   its derivative $\frac{1}{n} x^{(1/n)-1}$ at the left endpoint $x_1 = r^n - n \tau_2 / a^p$
   yields an upper bound rather than a lower bound for $r - (r^n - n \tau_2 / a^p)^{1/n}$;
   moreover, an admissible unit-mass annulus indicator in `radialConstraintSet 2 1 1` achieves
   $\tau_1(\nu) = 0$ and $\tau_2(\nu) = (2\pi)^{-1} > 0$ on every unit ray, so
   $\int_{S^1} \tau_1(\nu)^{1 - 1/2}\,d\sigma(\nu) = 0$ while
   $\int_{S^1} \tau_2(\nu)\,d\sigma(\nu) = 1$.

## Main declarations

All declarations live in `namespace Papers.arxiv_0903_2826`:

- `not_exists_global_linear_decay_of_nonneg`: nonexistence of $\lambda > 0$ satisfying
  $F(r_1, a) \ge F(r_2, a) + \lambda (r_2 - r_1)$ for all $0 < r_1 < r_2$ whenever $F \ge 0$ on
  $[0, \infty) \times [0, \infty)$ and $a \ge 0$.
- `cor_quant_literal_hypotheses_inconsistent`: mutual inconsistency of the literal hypotheses of
  Corollary 2 in `arXiv:0903.2826v1`.
- `starSet_volume_ne_levelSet_of_zero_mem`: joint witness with $F = \mathrm{expIntegrand}\;p$ and
  $u = 0 \in \mathrm{radialConstraintSet}\;n\;a\;p$ satisfying all hypotheses of Theorem 1 while
  $|G| = 0 < |E|$ and $|E \setminus G| \neq |G \setminus E|$.
- `cor_quant_step2_concavity_counterexample`: concrete evaluation at $n = 2$, $a = 1$, $p = 1$,
  $r = 2$, $\tau_1 = 1/2$, $\tau_2 = 3/2$, $\kappa = 2$ showing
  $r - (r^n - n \tau_2 / a^p)^{1/n} < (\tau_2 / a^p)(r^n - n \tau_2 / a^p)^{(1/n) - 1}$.
- `cor_quant_step2_ray_integral_counterexample`: admissible unit-mass annulus indicator
  $u \in \mathrm{radialConstraintSet}\;2\;1\;1$ (with pointwise Borel representative $u_0$)
  satisfying $\tau_1(\nu) = 0$ and $\tau_2(\nu) = (2\pi)^{-1} > 0$ along unit rays, with
  vanishing $\int_{S^1} \tau_1(\nu)^{1 - 1/2}\,d\sigma(\nu) = 0$ and positive
  $\int_{S^1} \tau_2(\nu)\,d\sigma(\nu) = 1$.

## Source correspondence

Corresponds to the statement discrepancy and intermediate proof-step notes in H. Hajaiej,
`arXiv:0903.2826v1` (`main.tex`):

- Corollary 2 and Eq. (12) (`main.tex`, lines 183–186):
  `Papers.arxiv_0903_2826.not_exists_global_linear_decay_of_nonneg`,
  `Papers.arxiv_0903_2826.cor_quant_literal_hypotheses_inconsistent`.
- Theorem 1, Step 2 (`main.tex`, lines 151–155):
  `Papers.arxiv_0903_2826.starSet_volume_ne_levelSet_of_zero_mem`.
- Corollary 2, Step 2 (`main.tex`, lines 225–255):
  `Papers.arxiv_0903_2826.cor_quant_step2_concavity_counterexample`,
  `Papers.arxiv_0903_2826.cor_quant_step2_ray_integral_counterexample`.

## Formalization notes

Documents the three items summarized above for `arXiv:0903.2826v1`; see
`Papers/arxiv_0903_2826/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_0903_2826

/-! ### 1. Global linear radial decay vs. nonnegativity -/

/-- No nonnegative function $F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ on
$[0, \infty) \times [0, \infty)$ can satisfy a uniform positive linear decay bound
$F(r_1, a) \ge F(r_2, a) + \lambda (r_2 - r_1)$ for all $0 < r_1 < r_2$ at $a \ge 0$. -/
theorem not_exists_global_linear_decay_of_nonneg {F : ℝ → ℝ → ℝ} {a : ℝ}
    (hF : ∀ r ≥ 0, ∀ s ≥ 0, 0 ≤ F r s) (ha : 0 ≤ a) :
    ¬ ∃ lam > 0, ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → F r₁ a ≥ F r₂ a + lam * (r₂ - r₁) := by
  rintro ⟨lam, hlam, hdecay⟩
  have hF1 : 0 ≤ F 1 a := hF 1 zero_le_one a ha
  let r₂ : ℝ := 1 + (F 1 a + 1) / lam
  have hdiv_pos : 0 < (F 1 a + 1) / lam := div_pos (by linarith) hlam
  have hr₂_gt : 1 < r₂ := by
    dsimp only [r₂]
    linarith
  have hFr₂ : 0 ≤ F r₂ a := hF r₂ (by linarith) a ha
  have hineq := hdecay 1 r₂ zero_lt_one hr₂_gt
  have hmul : lam * (r₂ - 1) = F 1 a + 1 := by
    dsimp only [r₂]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hlam.ne']
  linarith

/-- Mutual inconsistency of combining `IsDecreasingCaratheodory F` and $a > 0$ with a global
positive linear radial decay rate $\lambda > 0$ over all $0 < r_1 < r_2$. -/
theorem cor_quant_literal_hypotheses_inconsistent (n : ℕ) (F : ℝ → ℝ → ℝ)
    (a p t lam : ℝ) :
    ¬ (0 < a ∧ 1 ≤ p ∧ 0 < t ∧ IsDecreasingCaratheodory F ∧ HasRadialDomination n F ∧
      a ^ p * volume.real (radialLevelSet n F a t) = 1 ∧
      (∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a) ∧
      0 < lam ∧ ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → F r₁ a ≥ F r₂ a + lam * (r₂ - r₁)) := by
  rintro ⟨ha, _, _, hF, _, _, _, hlam, hdecay⟩
  exact not_exists_global_linear_decay_of_nonneg
    (fun _ hr _ hs ↦ hF.nonneg hr hs) ha.le ⟨lam, hlam, hdecay⟩

/-! ### 2. Strict inequality $|G| < |E|$ for admissible sub-unit-mass elements -/

/-- For every dimension $n \ge 1$, $a > 0$, and $p \ge 1$, the exponential integrand
`expIntegrand p` and $u = 0 \in \mathrm{radialConstraintSet}\;n\;a\;p$ satisfy all standing,
scaling, strict-antitonicity, and level-set normalization hypotheses while the star-shaped set
`starSet n u a p` has volume $0$, strictly smaller than the volume of `radialLevelSet` (and with
unequal set-difference volumes $|E \setminus G| \neq |G \setminus E|$). -/
theorem starSet_volume_ne_levelSet_of_zero_mem (n : ℕ) [NeZero n] {a p : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) :
    ∃ t > 0,
      ∃ u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))),
        IsDecreasingCaratheodory (expIntegrand p) ∧
          HasRadialDomination n (expIntegrand p) ∧
          StrictAntiOn (fun r ↦ expIntegrand p r a) (Ici 0) ∧
          (∀ᵐ r ∂(volume.restrict (Ici 0)),
            ∀ l ∈ Icc (0 : ℝ) 1, expIntegrand p r (l * a) ≤ l ^ p * expIntegrand p r a) ∧
          a ^ p * volume.real (radialLevelSet n (expIntegrand p) a t) = 1 ∧
          u ∈ radialConstraintSet n a p ∧
          volume.real (starSet n u a p) = 0 ∧
          volume.real (starSet n u a p) <
            volume.real (radialLevelSet n (expIntegrand p) a t) ∧
          volume.real (radialLevelSet n (expIntegrand p) a t \ starSet n u a p) ≠
            volume.real (starSet n u a p \ radialLevelSet n (expIntegrand p) a t) := by
  obtain ⟨t, ht_pos, hF_car, hF_dom, hF_strict, hF_scale, ht_vol⟩ :=
    exists_joint_witness_expIntegrand n ha hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  let u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))) := 0
  have hu_mem : u ∈ radialConstraintSet n a p := zero_mem_radialConstraintSet ha.le hp_pos
  have hu_int_zero : ∫ x, (u x) ^ p ∂volume = 0 := by
    have hpow : (fun x : EuclideanSpace ℝ (Fin n) ↦ (u x) ^ p) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (volume : Measure (EuclideanSpace ℝ (Fin n)))] with x hx
      dsimp only [u]
      rw [hx, Pi.zero_apply, Real.zero_rpow hp_pos.ne']
    rw [integral_congr_ae hpow, Pi.zero_def, integral_zero]
  have hG_real : volume.real (starSet n u a p) = 0 := by
    have hmul := volume_starSet_mul ha hp_pos hu_mem
    rw [hu_int_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hap_pos.ne'
  have hE_pos : 0 < volume.real (radialLevelSet n (expIntegrand p) a t) := by
    by_contra hle
    have h0 : volume.real (radialLevelSet n (expIntegrand p) a t) = 0 :=
      le_antisymm (not_lt.mp hle) measureReal_nonneg
    rw [h0, mul_zero] at ht_vol
    exact zero_ne_one ht_vol
  have hsdiff_ne :
      volume.real (radialLevelSet n (expIntegrand p) a t \ starSet n u a p) ≠
        volume.real (starSet n u a p \ radialLevelSet n (expIntegrand p) a t) := by
    have hG_fin : volume (starSet n u a p) ≠ ⊤ := volume_starSet_ne_top ha hp_pos hu_mem
    have hG_toReal : (volume (starSet n u a p)).toReal = 0 := hG_real
    have hG_vol : volume (starSet n u a p) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hG_toReal |>.resolve_right hG_fin
    have hGE_zero :
        volume.real (starSet n u a p \ radialLevelSet n (expIntegrand p) a t) = 0 := by
      have h0 : volume (starSet n u a p \ radialLevelSet n (expIntegrand p) a t) = 0 :=
        measure_mono_null sdiff_subset hG_vol
      simp [Measure.real, h0]
    have hEG_eq :
        volume.real (radialLevelSet n (expIntegrand p) a t \ starSet n u a p) =
          volume.real (radialLevelSet n (expIntegrand p) a t) := by
      simp [Measure.real, measure_sdiff_null hG_vol]
    rw [hEG_eq, hGE_zero]
    exact hE_pos.ne'
  exact ⟨t, ht_pos, u, hF_car, hF_dom, hF_strict, Eventually.of_forall hF_scale, ht_vol,
    hu_mem, hG_real, hG_real ▸ hE_pos, hsdiff_ne⟩

/-! ### 3. Concavity direction and annulus ray-integral counterexample in dimension $2$ -/

/-- At $n = 2$, $a = 1$, $p = 1$, $r = 2$, $\tau_1 = 1/2$, $\tau_2 = 3/2$, and $\kappa = 2$
(so $\kappa^2 / 2 = \tau_1 + \tau_2$ and $\kappa \le r$), the difference
$r - (r^2 - 2\tau_2)^{1/2} = 1$ is strictly smaller than the left-endpoint tangent expression
$\tau_2 (r^2 - 2\tau_2)^{1/2 - 1} = 3/2$. -/
theorem cor_quant_step2_concavity_counterexample :
    (2 : ℝ) - ((2 : ℝ) ^ (2 : ℕ) - 2 * (3 / 2 : ℝ)) ^ (1 / (2 : ℝ)) <
      (3 / 2 : ℝ) * ((2 : ℝ) ^ (2 : ℕ) - 2 * (3 / 2 : ℝ)) ^ (1 / (2 : ℝ) - 1) := by
  have hbase : (2 : ℝ) ^ (2 : ℕ) - 2 * (3 / 2 : ℝ) = 1 := by norm_num
  rw [hbase, Real.one_rpow, Real.one_rpow]
  norm_num

private lemma setIntegral_annulus_ray_Ioi {R c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (h1R : 1 < R) (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (∫ r in Ioi c,
        (((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.ball 0 1).indicator
            (fun _ ↦ (1 : ℝ)) (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) *
          r ^ (2 - 1))) =
      (R ^ 2 - 1) / 2 := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.ball 0 1
  have hcongr :
      (∫ r in Ioi c,
          ((A.indicator (fun _ ↦ (1 : ℝ)) (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) *
            r ^ (2 - 1))) =
        ∫ r in Ioi c, (Ico (1 : ℝ) R).indicator (fun t : ℝ ↦ t ^ 1) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hc_nn.trans_lt hr
    have hnorm : ‖r • (ν : EuclideanSpace ℝ (Fin 2))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ν, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hmem : r • (ν : EuclideanSpace ℝ (Fin 2)) ∈ A ↔ r ∈ Ico (1 : ℝ) R := by
      simp only [A, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, hnorm, not_lt, mem_Ico]
      exact and_comm
    rw [Real.rpow_one]
    by_cases hIco : r ∈ Ico (1 : ℝ) R
    · rw [indicator_of_mem (hmem.mpr hIco), indicator_of_mem hIco, one_mul]
    · rw [indicator_of_notMem (mt hmem.mp hIco), indicator_of_notMem hIco, zero_mul]
  have hsub : Ico (1 : ℝ) R ⊆ Ioi c := fun r hr ↦ hc_lt.trans_le hr.1
  rw [hcongr, setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub,
    Measure.restrict_congr_set (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc),
    ← intervalIntegral.integral_of_le h1R.le, integral_pow]
  norm_num

/-- There exists an admissible unit-mass function $u \in \mathrm{radialConstraintSet}\;2\;1\;1$
(namely the $L^1(\mathbb{R}^2)$ indicator of the annulus
$B(0, \sqrt{1 + \pi^{-1}}) \setminus B(0, 1)$, with pointwise Borel representative $u_0$) such
that along every unit ray $\nu \in S^1$ the inner ray integral $\tau_1(\nu) =
\int_0^{\kappa(\nu)} u_0(r\nu)\,r\,dr$ vanishes while the outer ray integral $\tau_2(\nu) =
\int_{\kappa(\nu)}^\infty u_0(r\nu)\,r\,dr = (2\pi)^{-1}$ is strictly positive; consequently,
for $u$ itself, $\tau_1(\nu) = 0 < \tau_2(\nu)$ holds for `volume.toSphere`-a.e. $\nu \in S^1$,
$\int_{S^1} \tau_1(\nu)^{1 - 1/2}\,d\sigma(\nu) = 0$, and
$\int_{S^1} \tau_2(\nu)\,d\sigma(\nu) = 1$. -/
theorem cor_quant_step2_ray_integral_counterexample :
    ∃ (u : Lp ℝ (ENNReal.ofReal 1) (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ),
      u ∈ radialConstraintSet 2 1 1 ∧
        (∫ x, (u x) ^ (1 : ℝ) ∂volume) = 1 ∧
        Measurable u₀ ∧
        (∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1) ∧
        (⇑u =ᵐ[volume] u₀) ∧
        (∀ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫ r in Ioo (0 : ℝ) (starRadius 2 u₀ 1 1 ν),
              (u₀ (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) = 0 ∧
            (∫ r in Ioi (starRadius 2 u₀ 1 1 ν),
              (u₀ (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) =
              1 / (2 * Real.pi) ∧
            0 < ∫ r in Ioi (starRadius 2 u₀ 1 1 ν),
              (u₀ (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) ∧
        (∀ᵐ ν ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere,
          (∫ r in Ioo (0 : ℝ) (starRadius 2 u 1 1 ν),
              (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) = 0 ∧
            0 < ∫ r in Ioi (starRadius 2 u 1 1 ν),
              (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) ∧
        (∫ ν,
            (∫ r in Ioo (0 : ℝ) (starRadius 2 u 1 1 ν),
              (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) ^
              (1 - 1 / (2 : ℝ))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = 0 ∧
        (∫ ν,
            (∫ r in Ioi (starRadius 2 u 1 1 ν),
              (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = 1 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt_one : 1 < Real.pi := by linarith [Real.two_le_pi]
  let R : ℝ := Real.sqrt (1 + 1 / Real.pi)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 1 + 1 / Real.pi := Real.sq_sqrt (by positivity)
  have h1_lt_R : 1 < R := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (one_div_pos.mpr hpi_pos))
  let B_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  let B_1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let A : Set (EuclideanSpace ℝ (Fin 2)) := B_R \ B_1
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
  have hB_R_real : volume.real B_R = R ^ 2 * Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR_pos.le,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hB_1_real : volume.real B_1 = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal hpi_pos.le]
  have hA_real : volume.real A = 1 := by
    have hadd : volume.real B_R = volume.real (B_R ∩ B_1) + volume.real A :=
      (measureReal_inter_add_sdiff₀ measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne).symm
    have hinter : B_R ∩ B_1 = B_1 := inter_eq_right.mpr (Metric.ball_subset_ball h1_lt_R.le)
    rw [hinter, hB_R_real, hB_1_real, hR_sq] at hadd
    have hcalc : (1 + 1 / Real.pi) * Real.pi = Real.pi + 1 := by
      field_simp [hpi_pos.ne']
    linarith
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := A.indicator (fun _ ↦ 1)
  let u : Lp ℝ (ENNReal.ofReal 1) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    indicatorConstLp (ENNReal.ofReal 1) hA_meas hA_fin 1
  have hu_ae : ⇑u =ᵐ[volume] u₀ := indicatorConstLp_coeFn
  have hu₀_meas : Measurable u₀ := measurable_const.indicator hA_meas
  have hu₀_bd : ∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [u₀, hx]
  have hu_int_one : (∫ x, (u x) ^ (1 : ℝ) ∂volume) = 1 := by
    have hpow : (fun x ↦ (u x) ^ (1 : ℝ)) =ᵐ[volume] u₀ := by
      filter_upwards [hu_ae] with x hx
      rw [Real.rpow_one, hx]
    rw [integral_congr_ae hpow, integral_indicator hA_meas, setIntegral_const, smul_eq_mul,
      mul_one, hA_real]
  have hu_mem : u ∈ radialConstraintSet 2 1 1 := by
    rw [mem_radialConstraintSet_iff]
    exact ⟨hu_ae.mono fun x hx ↦ hx ▸ hu₀_bd x, hu_int_one.le⟩
  have hray_mass_u₀ : ∀ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      rayMass 2 u₀ 1 ν = 1 / (2 * Real.pi) := fun ν ↦ by
    rw [rayMass_def, setIntegral_annulus_ray_Ioi le_rfl zero_lt_one h1_lt_R ν, hR_sq]
    ring
  have hκ_bounds : ∀ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 < starRadius 2 u₀ 1 1 ν ∧ starRadius 2 u₀ 1 1 ν < 1 := fun ν ↦ by
    rw [starRadius_def, hray_mass_u₀ ν, Real.one_rpow, Nat.cast_ofNat]
    have harg : (2 : ℝ) / 1 * (1 / (2 * Real.pi)) = 1 / Real.pi := by
      field_simp [hpi_pos.ne']
    rw [harg]
    have hinv_pos : 0 < 1 / Real.pi := one_div_pos.mpr hpi_pos
    have hinv_lt : 1 / Real.pi < 1 := (div_lt_one hpi_pos).mpr hpi_gt_one
    exact ⟨Real.rpow_pos_of_pos hinv_pos _, Real.rpow_lt_one hinv_pos.le hinv_lt (by norm_num)⟩
  have htau_u₀ : ∀ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫ r in Ioo (0 : ℝ) (starRadius 2 u₀ 1 1 ν),
          (u₀ (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) = 0 ∧
        (∫ r in Ioi (starRadius 2 u₀ 1 1 ν),
          (u₀ (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) =
          1 / (2 * Real.pi) ∧
        0 < ∫ r in Ioi (starRadius 2 u₀ 1 1 ν),
          (u₀ (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1) := fun ν ↦ by
    obtain ⟨hκ_pos, hκ_lt⟩ := hκ_bounds ν
    have hτ₁ : (∫ r in Ioo (0 : ℝ) (starRadius 2 u₀ 1 1 ν),
        (u₀ (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      have hnorm : ‖r • (ν : EuclideanSpace ℝ (Fin 2))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere ν, mul_one, Real.norm_of_nonneg hr.1.le]
      have hnotMem : r • (ν : EuclideanSpace ℝ (Fin 2)) ∉ A := fun hA ↦
        hA.2 (by simpa [B_1, Metric.mem_ball, dist_zero_right, hnorm] using hr.2.trans hκ_lt)
      simp [u₀, indicator_of_notMem hnotMem]
    have hτ₂ : (∫ r in Ioi (starRadius 2 u₀ 1 1 ν),
        (u₀ (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) =
        1 / (2 * Real.pi) := by
      rw [setIntegral_annulus_ray_Ioi hκ_pos.le hκ_lt h1_lt_R ν, hR_sq]
      ring
    exact ⟨hτ₁, hτ₂, hτ₂ ▸ by positivity⟩
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨⟨EuclideanSpace.single 0 (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
      simp [h]
    simp [EuclideanSpace.single] at h1
  have hu_ray_ae :
      ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∂volume.toSphere,
        ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
          u (r • (ν : EuclideanSpace ℝ (Fin 2))) =
            u₀ (r • (ν : EuclideanSpace ℝ (Fin 2))) := by
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 2))).ae_toSphere_ae_Ioi_of_ae
      hu_ae] with ν hν
    exact (ae_restrict_iff' measurableSet_Ioi).mpr hν
  have htau_u_ae : ∀ᵐ ν ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere,
      (∫ r in Ioo (0 : ℝ) (starRadius 2 u 1 1 ν),
          (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) = 0 ∧
        (∫ r in Ioi (starRadius 2 u 1 1 ν),
          (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) =
          rayMass 2 u 1 ν ∧
        0 < ∫ r in Ioi (starRadius 2 u 1 1 ν),
          (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1) := by
    filter_upwards [hu_ray_ae] with ν hν
    have hmass_eq : rayMass 2 u 1 ν = rayMass 2 u₀ 1 ν := by
      rw [rayMass_def, rayMass_def]
      refine integral_congr_ae (hν.mono fun r hr ↦ ?_)
      dsimp only
      rw [hr]
    have hκ_eq : starRadius 2 u 1 1 ν = starRadius 2 u₀ 1 1 ν := by
      rw [starRadius_def, starRadius_def, hmass_eq]
    obtain ⟨hκ_pos, _⟩ := hκ_bounds ν
    obtain ⟨hτ₁_0, hτ₂_0, _⟩ := htau_u₀ ν
    have hτ₁_u : (∫ r in Ioo (0 : ℝ) (starRadius 2 u 1 1 ν),
        (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) = 0 := by
      rw [hκ_eq]
      refine (integral_congr_ae ?_).trans hτ₁_0
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hν] with r hr
      rw [hr]
    have hτ₂_u : (∫ r in Ioi (starRadius 2 u 1 1 ν),
        (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) =
        1 / (2 * Real.pi) := by
      rw [hκ_eq]
      refine (integral_congr_ae ?_).trans hτ₂_0
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hκ_pos.le) hν] with r hr
      rw [hr]
    refine ⟨hτ₁_u, ?_, by rw [hτ₂_u]; positivity⟩
    rw [hτ₂_u, hmass_eq, hray_mass_u₀ ν]
  have hint_τ₁_zero :
      (∫ ν,
          (∫ r in Ioo (0 : ℝ) (starRadius 2 u 1 1 ν),
            (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) ^
            (1 - 1 / (2 : ℝ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = 0 := by
    have hae0 : (fun ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (∫ r in Ioo (0 : ℝ) (starRadius 2 u 1 1 ν),
          (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) ^
          (1 - 1 / (2 : ℝ))) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere] 0 := by
      filter_upwards [htau_u_ae] with ν hν
      rw [hν.1, Real.zero_rpow (by norm_num)]
      rfl
    rw [integral_congr_ae hae0, Pi.zero_def, integral_zero]
  have hint_τ₂_one :
      (∫ ν,
          (∫ r in Ioi (starRadius 2 u 1 1 ν),
            (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = 1 := by
    have hae_eq : (fun ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ∫ r in Ioi (starRadius 2 u 1 1 ν),
          (u (r • (ν : EuclideanSpace ℝ (Fin 2)))) ^ (1 : ℝ) * r ^ (2 - 1)) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere] rayMass 2 u 1 :=
      htau_u_ae.mono fun _ h ↦ h.2.1
    rw [integral_congr_ae hae_eq, ← integral_rpow_eq_integral_toSphere_rayMass zero_lt_one hu_mem,
      hu_int_one]
  exact ⟨u, u₀, hu_mem, hu_int_one, hu₀_meas, hu₀_bd, hu_ae, htau_u₀,
    htau_u_ae.mono fun _ h ↦ ⟨h.1, h.2.2⟩, hint_τ₁_zero, hint_τ₂_one⟩

end Papers.arxiv_0903_2826
