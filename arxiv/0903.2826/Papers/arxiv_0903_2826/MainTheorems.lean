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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_0903_2826.RadialTransport

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# Ball Maximizers and Quantitative $L^p$ Stability for Radially Decreasing Energy Functionals

Step 2 Brenier set-difference optimal transport and unconditional level-set comparison, existence
and uniqueness of centered ball-indicator maximizers on the constrained $L^p(\mathbb{R}^n)$ domain,
quantitative $L^p$ stability with explicit dimensional constant, and concrete instantiations for
exponential and nonlinear Schrödinger optical refraction integrands.

## Main declarations

All declarations live in `namespace Papers.arxiv_0903_2826`:

- `exists_brenier_sdiff_transport`: Brenier optimal transport map (gradient of a proper lower
  semicontinuous convex potential) pushing `volume.restrict (G \ E)` forward to
  `volume.restrict (E \ G)` with `‖T x‖ ≤ ‖x‖` a.e. when `G \ E` is bounded of positive volume
  and `volume.real G = volume.real E`.
- `radialEnergyFunctional_rearrangement_le_maximizer`,
  `radialRearrangement_eq_maximizer_of_energy_eq`: unconditional Step 2 inequality
  $\mathcal{F}(v) \le \mathcal{F}(w)$ across all $u \in X$ (allowing $\int u^p \le 1$ and
  unbounded star-shaped sets $G$) and the equality characterization $v = w$ in $L^p(\mathbb{R}^n)$
  when $t > 0$.
- `radialLevelMaximizer_isMaxOn`, `radialLevelMaximizer_unique_of_strictAntiOn`,
  `radialLevelMaximizer_unique`: existence of the ball-indicator maximizer $w = a\,1_E \in X$,
  uniqueness under strict radial antitonicity of $r \mapsto F(r, a)$, and unconditional uniqueness
  without `StrictAntiOn`.
- `radialStabilityConst`, `radialStabilityConst_def`, `radialStabilityConst_pos`,
  `hardyLittlewood_quantitative_stability`, `hardyLittlewood_quantitative_stability_of_Ioo`:
  explicit quantitative $L^p$ stability bound $\int_{\mathbb{R}^n} |u - w|^p \le C(n, p, a)
  \sqrt{(\mathcal{F}(w) - \mathcal{F}(u)) / \lambda}$ under radial slope lower bounds on $(0, R)$
  or $(0, R_1)$.
- `expIntegrand_maximizer_and_stability`, `nlsIntegrand`, `nlsIntegrand_def`, `nlsIntegrand_apply`,
  `isDecreasingCaratheodory_nlsIntegrand_exp`, `hasRadialDomination_nlsIntegrand_exp`,
  `strictAntiOn_nlsIntegrand_exp`, `nlsIntegrand_exp_scaling`,
  `exists_threshold_nlsIntegrand_exp`, `nlsIntegrand_exp_maximizer_and_stability`: concrete
  intended-domain instantiations for $F(r, s) = e^{-r} s^p$ and $F(r, s) = p(r) s^2 + q(r) s^d$
  ($d > 2$).

## Source correspondence

Formalizes Step 2 and the main conclusions of Theorem 1, the quantitative stability estimate
Corollary 2, and the nonlinear Schrödinger refraction integrand of Eq. (1) in H. Hajaiej,
`arXiv:0903.2826v1`:

- Eq. (8), Eq. (9), Eq. (10), and Eq. (11):
  `Papers.arxiv_0903_2826.exists_brenier_sdiff_transport`,
  `Papers.arxiv_0903_2826.radialEnergyFunctional_rearrangement_le_maximizer`,
  `Papers.arxiv_0903_2826.radialRearrangement_eq_maximizer_of_energy_eq`.
- Theorem 1 (existence and uniqueness of the ball maximizer $w = a\,1_E$):
  `Papers.arxiv_0903_2826.radialLevelMaximizer_isMaxOn`,
  `Papers.arxiv_0903_2826.radialLevelMaximizer_unique_of_strictAntiOn`,
  `Papers.arxiv_0903_2826.radialLevelMaximizer_unique`.
- Corollary 2, Eq. (12), and Eq. (13) (quantitative $L^p$ stability):
  `Papers.arxiv_0903_2826.radialStabilityConst`,
  `Papers.arxiv_0903_2826.hardyLittlewood_quantitative_stability`,
  `Papers.arxiv_0903_2826.hardyLittlewood_quantitative_stability_of_Ioo`.
- Eq. (1) and benchmark examples:
  `Papers.arxiv_0903_2826.expIntegrand_maximizer_and_stability`,
  `Papers.arxiv_0903_2826.nlsIntegrand`,
  `Papers.arxiv_0903_2826.nlsIntegrand_exp_maximizer_and_stability`.

## Formalization notes

In `arXiv:0903.2826v1`, Corollary 2 states the radial slope condition Eq. (12)
($F(r_1, a) \ge F(r_2, a) + \lambda(r_2 - r_1)$ with $\lambda > 0$) for all $0 < r_1 < r_2$. Under
standing nonnegativity $F \ge 0$, sending $r_2 \to \infty$ at fixed $r_1 > 0$ would force
$F(r_1, a) = +\infty$, so no nonnegative real-valued integrand satisfies Eq. (12) on all of
$(0, \infty)$. Restricting $0 < r_1 < r_2 < R$ (where $R$ is the level-set ball radius satisfying
$a^p |B(0, R)| = 1$, or $0 < r_1 < r_2 < R_1$ with $R \le R_1$) restores consistency while
preserving the quantitative $L^p$ stability conclusion Eq. (13) on $X$. In addition, Step 2 of
Theorem 1 treats $|G| = |E|$ directly, whereas $X$ permits $\int_{\mathbb{R}^n} u^p \le 1$ and
unbounded star-shaped sets $G$;
`Papers.arxiv_0903_2826.radialEnergyFunctional_rearrangement_le_maximizer` establishes
$\mathcal{F}(v) \le \mathcal{F}(w)$ unconditionally for all $u \in X$.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace Papers.arxiv_0903_2826

/-! ### 1. Step 2: Brenier set-difference transport and unconditional ball comparison -/

private lemma nontrivial_euclidean_of_neZero (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let i₀ : Fin n := ⟨0, hpos⟩
  refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have h1 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₀ = 0 := by simp [h]
  simp [EuclideanSpace.single] at h1

private lemma norm_euclidean_single_one {n : ℕ} (i₀ : Fin n) :
    ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj
    simp [EuclideanSpace.single, hj]
  · intro hnotMem
    exact False.elim (hnotMem (Finset.mem_univ i₀))

private lemma memLp_two_id_smul_restrict {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_meas : MeasurableSet S) (hS_fin : volume S ≠ ⊤) (hS_bdd : Bornology.IsBounded S)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    MemLp id 2 (c • (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict S) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := c • volume.restrict S
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top hS_fin.lt_top
  obtain ⟨M, _, hM⟩ := hS_bdd.exists_pos_norm_le
  refine MemLp.of_bound aestronglyMeasurable_id M ?_
  have hae_res : ∀ᵐ x ∂(volume.restrict S), ‖(id x : EuclideanSpace ℝ (Fin n))‖ ≤ M :=
    (ae_restrict_mem hS_meas).mono fun x hx ↦ hM x hx
  refine mem_ae_iff.mpr ?_
  simp only [smul_apply, smul_eq_mul]
  rw [mem_ae_iff.mp hae_res, mul_zero]

private lemma measureReal_sdiff_eq_of_measureReal_eq {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {Ω Ω_sharp : Set E}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤) (heq : μ.real Ω_sharp = μ.real Ω) :
    μ.real (Ω_sharp \ Ω) = μ.real (Ω \ Ω_sharp) := by
  have h1 : μ.real Ω_sharp = μ.real (Ω_sharp ∩ Ω) + μ.real (Ω_sharp \ Ω) :=
    (measureReal_inter_add_sdiff₀ hΩ.nullMeasurableSet hfin_sharp).symm
  have h2 : μ.real Ω = μ.real (Ω_sharp ∩ Ω) + μ.real (Ω \ Ω_sharp) :=
    Set.inter_comm Ω Ω_sharp ▸
      (measureReal_inter_add_sdiff₀ hΩ_sharp.nullMeasurableSet hfin).symm
  linarith

private lemma measureReal_ball_eq_pow_mul_unitBall {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.addHaar_real_ball_center volume x₀ r, Measure.real,
    Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), Measure.real]

/-- Brenier optimal transport between set differences: if $n \ge 1$, $F$ is a radially decreasing
Carathéodory integrand, $a > 0$, $E = \mathrm{radialLevelSet}\;n\;F\;a\;t$ satisfies $a^p |E| = 1$,
and $G \subseteq \mathbb{R}^n$ is a measurable set with $G \setminus E$ bounded,
$\mathrm{vol}(G) = \mathrm{vol}(E)$, and $\mathrm{vol}(G \setminus E) > 0$, then there exists a
Borel measurable map $T : \mathbb{R}^n \to \mathbb{R}^n$ realized as the gradient of a proper lower
semicontinuous convex potential $\varphi : \mathbb{R}^n \to \overline{\mathbb{R}}$ such that $T$
pushes `volume.restrict (G \ E)` forward to `volume.restrict (E \ G)` and satisfies
$T(x) \in E \setminus G$ and $\|T(x)\| \le \|x\|$ for a.e. $x \in G \setminus E$. -/
theorem exists_brenier_sdiff_transport {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_meas : MeasurableSet G)
    (hbdd : Bornology.IsBounded (G \ radialLevelSet n F a t))
    (hG_vol : volume.real G = volume.real (radialLevelSet n F a t))
    (hpos : 0 < volume.real (G \ radialLevelSet n F a t)) :
    ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∃ φ : EuclideanSpace ℝ (Fin n) → EReal,
        Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | φ q.1 ≤ q.2} ∧
          LowerSemicontinuous φ ∧ (∀ x, φ x ≠ ⊥) ∧
          T = ∇ fun x ↦ (φ x).toReal) ∧
      Measurable T ∧
      MeasurePreserving T (volume.restrict (G \ radialLevelSet n F a t))
        (volume.restrict (radialLevelSet n F a t \ G)) ∧
      (∀ᵐ x ∂(volume.restrict (G \ radialLevelSet n F a t)),
        T x ∈ radialLevelSet n F a t \ G ∧ ‖T x‖ ≤ ‖x‖) := by
  let E := radialLevelSet n F a t
  let A := G \ E
  let B := E \ G
  have hE_meas : MeasurableSet E := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  have hE_fin : volume E ≠ ⊤ := volume_radialLevelSet_ne_top hvol
  have hE_vol_ne : volume.real E ≠ 0 := fun h0 ↦ by linarith [mul_zero (a ^ p), h0 ▸ hvol]
  have hG_fin : volume G ≠ ⊤ := by
    intro htop
    have h0 : volume.real G = 0 := by simp [Measure.real, htop]
    exact hE_vol_ne (hG_vol.symm.trans h0)
  have hA_meas : MeasurableSet A := hG_meas.diff hE_meas
  have hB_meas : MeasurableSet B := hE_meas.diff hG_meas
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hG_fin (measure_mono sdiff_subset)
  have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset)
  have hAB_real : volume.real A = volume.real B :=
    measureReal_sdiff_eq_of_measureReal_eq hE_meas hG_meas hE_fin hG_fin hG_vol
  have hA_ne_zero : volume A ≠ 0 := by
    intro h0
    have hpos' : (0 : ℝ) < (volume A).toReal := hpos
    rw [h0, ENNReal.toReal_zero] at hpos'
    exact lt_irrefl 0 hpos'
  have hAB_vol : volume B = volume A := by
    rw [← ENNReal.ofReal_toReal hB_fin, ← ENNReal.ofReal_toReal hA_fin]
    exact congrArg ENNReal.ofReal hAB_real.symm
  let c : ℝ≥0∞ := (volume A)⁻¹
  have hc_ne_zero : c ≠ 0 := ENNReal.inv_ne_zero.mpr hA_fin
  have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hA_ne_zero
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := c • volume.restrict A
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := c • volume.restrict B
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, c]
    exact ENNReal.inv_mul_cancel hA_ne_zero hA_fin
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, c, hAB_vol]
    exact ENNReal.inv_mul_cancel hA_ne_zero hA_fin
  have hμ_ac : μ ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    simp only [μ, smul_apply, Measure.restrict_apply' hA_meas, smul_eq_mul]
    rw [measure_mono_null inter_subset_left hs, mul_zero]
  have hB_bdd : Bornology.IsBounded B :=
    Metric.isBounded_closedBall.subset
      (sdiff_subset.trans (radialLevelSet_subset_closedBall hF ha hvol))
  have hμ2 : MemLp id 2 μ := memLp_two_id_smul_restrict hA_meas hA_fin hbdd hc_ne_top
  have hν2 : MemLp id 2 ν := memLp_two_id_smul_restrict hB_meas hB_fin hB_bdd hc_ne_top
  have hfin_cost : TauCeti.transportCost
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_
      (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) _)
    rw [(TauCeti.isCoupling_prod μ ν).lintegral_norm_sub_sq_div_two hμ2 hν2]
    exact ENNReal.ofReal_ne_top
  obtain ⟨φ, hconv, hlsc, hbot, -, hopt, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient hμ_ac hfin_cost
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := ∇ fun x ↦ (φ x).toReal
  have hT_meas : Measurable T := TauCeti.measurable_gradient _
  have hmap_eq : (volume.restrict A).map T = volume.restrict B := by
    ext S hS
    have hS_eq := Measure.ext_iff.mp hopt.toHasLaw.map_eq S hS
    rw [Measure.map_apply hT_meas hS] at hS_eq
    simp only [μ, ν, smul_apply, smul_eq_mul] at hS_eq
    rw [Measure.map_apply hT_meas hS]
    exact (ENNReal.mul_right_inj hc_ne_zero hc_ne_top).mp hS_eq
  have hmp : MeasurePreserving T (volume.restrict A) (volume.restrict B) := ⟨hT_meas, hmap_eq⟩
  have hae_mem : ∀ᵐ x ∂(volume.restrict A), T x ∈ B := by
    refine mem_ae_iff.mpr ?_
    change (volume.restrict A) (T ⁻¹' Bᶜ) = 0
    rw [← Measure.map_apply hT_meas hB_meas.compl, hmap_eq, Measure.restrict_apply hB_meas.compl,
      compl_inter_self, measure_empty]
  have hsub_in := ball_subset_radialLevelSet hF ha hvol
  have hsub_out := radialLevelSet_subset_closedBall hF ha hvol
  refine ⟨T, ⟨φ, hconv, hlsc, hbot, rfl⟩, hT_meas, hmp, ?_⟩
  filter_upwards [ae_restrict_mem hA_meas, hae_mem] with x hxA hTxB
  refine ⟨hTxB, ?_⟩
  have hx_ge : radialLevelBallRadius n a p ≤ ‖x‖ := by
    by_contra hlt
    push Not at hlt
    have hx_ball :
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p) := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    exact hxA.2 (hsub_in hx_ball)
  have hTx_le : ‖T x‖ ≤ radialLevelBallRadius n a p := by
    have hcb := hsub_out hTxB.1
    simpa [Metric.mem_closedBall, dist_zero_right] using hcb
  exact hTx_le.trans hx_ge

private lemma radialEnergyFunctional_radialRearrangement {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (hF : IsDecreasingCaratheodory F)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    radialEnergyFunctional n F p (radialRearrangement n a p u) =
      ∫ x in starSet n u a p, F ‖x‖ a ∂volume := by
  have hG_meas := measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p
  have hF0 := hF.ae_map_zero_of_scaling_le hp hscale
  rw [radialEnergyFunctional_eq_integral, ← integral_indicator hG_meas]
  refine integral_congr_ae ?_
  filter_upwards [radialRearrangement_ae_eq ha hp hu, ae_norm_of_ae_restrict_Ici hF0] with
    x hx hx0
  rw [hx]
  by_cases hxG : x ∈ starSet n u a p
  · simp [hxG]
  · simp [hxG, hx0]

private lemma levelSet_energy_diff_decomposition {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) -
        radialEnergyFunctional n F p (radialRearrangement n a p u) =
      (∫ x in radialLevelSet n F a t \ starSet n u a p, (F ‖x‖ a - t) ∂volume) +
        (∫ x in starSet n u a p \ radialLevelSet n F a t, (t - F ‖x‖ a) ∂volume) +
        t * (volume.real (radialLevelSet n F a t) - volume.real (starSet n u a p)) := by
  let E := radialLevelSet n F a t
  let G := starSet n u a p
  have hF0 := hF.ae_map_zero_of_scaling_le hp hscale
  have hE_meas : MeasurableSet E := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  have hG_meas : MeasurableSet G := measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p
  have hE_fin : volume E ≠ ⊤ := volume_radialLevelSet_ne_top hvol
  have hG_fin : volume G ≠ ⊤ := volume_starSet_ne_top ha hp hu
  have hEG_fin : volume (E \ G) ≠ ⊤ := ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset)
  have hGE_fin : volume (G \ E) ≠ ⊤ := ne_top_of_le_ne_top hG_fin (measure_mono sdiff_subset)
  have hFa_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ F ‖x‖ a) volume :=
    integrable_caratheodory_const hF hdom ha.le
  rw [radialEnergyFunctional_radialLevelMaximizer hF ha hvol hF0,
    radialEnergyFunctional_radialRearrangement ha hp hF hscale hu]
  have hsplit_E : (∫ x in E, F ‖x‖ a ∂volume) =
      (∫ x in E ∩ G, F ‖x‖ a ∂volume) + ∫ x in E \ G, F ‖x‖ a ∂volume :=
    (integral_inter_add_sdiff₀ hG_meas.nullMeasurableSet hFa_int.integrableOn).symm
  have hsplit_G : (∫ x in G, F ‖x‖ a ∂volume) =
      (∫ x in E ∩ G, F ‖x‖ a ∂volume) + ∫ x in G \ E, F ‖x‖ a ∂volume := by
    rw [inter_comm E G]
    exact (integral_inter_add_sdiff₀ hE_meas.nullMeasurableSet hFa_int.integrableOn).symm
  have hvol_E : volume.real E = volume.real (E ∩ G) + volume.real (E \ G) :=
    (measureReal_inter_add_sdiff₀ hG_meas.nullMeasurableSet hE_fin).symm
  have hvol_G : volume.real G = volume.real (E ∩ G) + volume.real (G \ E) := by
    rw [inter_comm E G]
    exact (measureReal_inter_add_sdiff₀ hE_meas.nullMeasurableSet hG_fin).symm
  have hsdiff_EG : (∫ x in E \ G, (F ‖x‖ a - t) ∂volume) =
      (∫ x in E \ G, F ‖x‖ a ∂volume) - t * volume.real (E \ G) := by
    rw [integral_sub hFa_int.integrableOn (integrableOn_const hEG_fin), setIntegral_const,
      smul_eq_mul, mul_comm]
  have hsdiff_GE : (∫ x in G \ E, (t - F ‖x‖ a) ∂volume) =
      t * volume.real (G \ E) - ∫ x in G \ E, F ‖x‖ a ∂volume := by
    rw [integral_sub (integrableOn_const hGE_fin) hFa_int.integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  dsimp only [E, G] at hsplit_E hsplit_G hsdiff_EG hsdiff_GE hvol_E hvol_G
  rw [hsplit_E, hsplit_G, hsdiff_EG, hsdiff_GE, hvol_E, hvol_G]
  ring

/-- Unconditional Step 2 energy inequality: for every $u \in \mathrm{radialConstraintSet}\;n\;a\;p$
(allowing $\int_{\mathbb{R}^n} u^p \le 1$ and unbounded star-shaped sets $G$) and $t \ge 0$,
$\mathcal{F}(\mathrm{radialRearrangement}\;n\;a\;p\;u) \le
\mathcal{F}(\mathrm{radialLevelMaximizer}\;n\;F\;a\;p\;t)$. -/
theorem radialEnergyFunctional_rearrangement_le_maximizer {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 0 < p) (ht : 0 ≤ t)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    radialEnergyFunctional n F p (radialRearrangement n a p u) ≤
      radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) := by
  let E := radialLevelSet n F a t
  let G := starSet n u a p
  have hE_meas : MeasurableSet E := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  have hG_meas : MeasurableSet G := measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hvol_le : volume.real G ≤ volume.real E := by
    have hmul : a ^ p * volume.real G ≤ a ^ p * volume.real E := by
      rw [volume_starSet_mul ha hp hu, hvol]
      exact (mem_radialConstraintSet_iff.mp hu).2
    exact le_of_mul_le_mul_left hmul hap_pos
  have h1_nn : 0 ≤ ∫ x in E \ G, (F ‖x‖ a - t) ∂volume := by
    refine setIntegral_nonneg (hE_meas.diff hG_meas) fun x hx ↦ ?_
    exact sub_nonneg.mpr (mem_radialLevelSet_iff.mp hx.1).le
  have h2_nn : 0 ≤ ∫ x in G \ E, (t - F ‖x‖ a) ∂volume := by
    refine setIntegral_nonneg (hG_meas.diff hE_meas) fun x hx ↦ ?_
    have hnot : ¬ t < F ‖x‖ a := fun h ↦ hx.2 (mem_radialLevelSet_iff.mpr h)
    exact sub_nonneg.mpr (not_lt.mp hnot)
  have h3_nn : 0 ≤ t * (volume.real E - volume.real G) :=
    mul_nonneg ht (sub_nonneg.mpr hvol_le)
  have hdecomp := levelSet_energy_diff_decomposition ha hp hF hdom hvol hscale hu
  dsimp only [E, G] at h1_nn h2_nn h3_nn
  linarith

/-- Equality characterization in Step 2: when $t > 0$ and
$\mathcal{F}(\mathrm{radialRearrangement}\;n\;a\;p\;u) =
\mathcal{F}(\mathrm{radialLevelMaximizer}\;n\;F\;a\;p\;t)$, the star-shaped rearrangement agrees
with `radialLevelMaximizer n F a p t` in $L^p(\mathbb{R}^n)$. -/
theorem radialRearrangement_eq_maximizer_of_energy_eq {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 0 < p) (ht : 0 < t)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p)
    (heq : radialEnergyFunctional n F p (radialRearrangement n a p u) =
      radialEnergyFunctional n F p (radialLevelMaximizer n F a p t)) :
    radialRearrangement n a p u = radialLevelMaximizer n F a p t := by
  let E := radialLevelSet n F a t
  let G := starSet n u a p
  have hE_meas : MeasurableSet E := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  have hG_meas : MeasurableSet G := measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p
  have hE_fin : volume E ≠ ⊤ := volume_radialLevelSet_ne_top hvol
  have hG_fin : volume G ≠ ⊤ := volume_starSet_ne_top ha hp hu
  have hEG_fin : volume (E \ G) ≠ ⊤ := ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset)
  have hGE_fin : volume (G \ E) ≠ ⊤ := ne_top_of_le_ne_top hG_fin (measure_mono sdiff_subset)
  have hFa_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ F ‖x‖ a) volume :=
    integrable_caratheodory_const hF hdom ha.le
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hvol_le : volume.real G ≤ volume.real E := by
    have hmul : a ^ p * volume.real G ≤ a ^ p * volume.real E := by
      rw [volume_starSet_mul ha hp hu, hvol]
      exact (mem_radialConstraintSet_iff.mp hu).2
    exact le_of_mul_le_mul_left hmul hap_pos
  have h1_ae_nn : (0 : EuclideanSpace ℝ (Fin n) → ℝ) ≤ᵐ[volume.restrict (E \ G)]
      fun x ↦ F ‖x‖ a - t := by
    filter_upwards [ae_restrict_mem (hE_meas.diff hG_meas)] with x hx
    exact sub_nonneg.mpr (mem_radialLevelSet_iff.mp hx.1).le
  have h1_nn : 0 ≤ ∫ x in E \ G, (F ‖x‖ a - t) ∂volume := integral_nonneg_of_ae h1_ae_nn
  have h2_nn : 0 ≤ ∫ x in G \ E, (t - F ‖x‖ a) ∂volume := by
    refine setIntegral_nonneg (hG_meas.diff hE_meas) fun x hx ↦ ?_
    have hnot : ¬ t < F ‖x‖ a := fun h ↦ hx.2 (mem_radialLevelSet_iff.mpr h)
    exact sub_nonneg.mpr (not_lt.mp hnot)
  have h3_nn : 0 ≤ t * (volume.real E - volume.real G) :=
    mul_nonneg ht.le (sub_nonneg.mpr hvol_le)
  have hdecomp := levelSet_energy_diff_decomposition ha hp hF hdom hvol hscale hu
  rw [heq, sub_self] at hdecomp
  dsimp only [E, G] at h1_nn h2_nn h3_nn
  have h1_zero : (∫ x in E \ G, (F ‖x‖ a - t) ∂volume) = 0 := by
    dsimp only [E, G]; linarith
  have h3_zero : t * (volume.real E - volume.real G) = 0 := by
    dsimp only [E, G]; linarith
  have hvol_eq : volume.real G = volume.real E := by
    have hsub0 : volume.real E - volume.real G = 0 :=
      (mul_eq_zero.mp h3_zero).resolve_left ht.ne'
    linarith
  have hEG_int : IntegrableOn (fun x ↦ F ‖x‖ a - t) (E \ G) volume :=
    hFa_int.integrableOn.sub (integrableOn_const hEG_fin)
  have hae_sub_zero := (integral_eq_zero_iff_of_nonneg_ae h1_ae_nn hEG_int).mp h1_zero
  have hEG_null : volume (E \ G) = 0 := by
    have hae_false : ∀ᵐ _ ∂(volume.restrict (E \ G)), False := by
      filter_upwards [ae_restrict_mem (hE_meas.diff hG_meas), hae_sub_zero] with x hx hx0
      have hlt : t < F ‖x‖ a := mem_radialLevelSet_iff.mp hx.1
      have heq_t : F ‖x‖ a = t := sub_eq_zero.mp hx0
      linarith
    have hres_univ : (volume.restrict (E \ G)) univ = 0 := by
      simpa using mem_ae_iff.mp hae_false
    simpa [Measure.restrict_apply_univ] using hres_univ
  have hGE_real_zero : volume.real (G \ E) = 0 := by
    rw [measureReal_sdiff_eq_of_measureReal_eq hE_meas hG_meas hE_fin hG_fin hvol_eq]
    simp [Measure.real, hEG_null]
  have hGE_null : volume (G \ E) = 0 := by
    rw [← ENNReal.ofReal_toReal hGE_fin]
    simpa [Measure.real] using congrArg ENNReal.ofReal hGE_real_zero
  have hGE_ae_eq : G =ᵐ[volume] E := ae_eq_set.mpr ⟨hGE_null, hEG_null⟩
  refine Lp.ext ?_
  exact (radialRearrangement_ae_eq ha hp hu).trans
    ((indicator_ae_eq_of_ae_eq_set hGE_ae_eq).trans (radialLevelMaximizer_ae_eq hF ha hvol).symm)

/-! ### 2. Existence and uniqueness of the centered ball maximizer -/

/-- Existence of the ball-indicator maximizer: for $n \ge 1$, $a > 0$, $p \ge 1$, $t > 0$, and $F$
satisfying `IsDecreasingCaratheodory`, `HasRadialDomination n`, $a^p |E| = 1$, and
$F(r, \lambda a) \le \lambda^p F(r, a)$ for $\lambda \in [0, 1]$ at a.e. $r \ge 0$, the candidate
$w = \mathrm{radialLevelMaximizer}\;n\;F\;a\;p\;t$ belongs to `radialConstraintSet n a p` and
maximizes `radialEnergyFunctional n F p` on `radialConstraintSet n a p`. -/
theorem radialLevelMaximizer_isMaxOn {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (ht : 0 < t)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)),
      ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a) :
    radialLevelMaximizer n F a p t ∈ radialConstraintSet n a p ∧
      IsMaxOn (radialEnergyFunctional n F p) (radialConstraintSet n a p)
        (radialLevelMaximizer n F a p t) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨radialLevelMaximizer_mem_radialConstraintSet hF ha hp_pos hvol, fun u hu ↦ ?_⟩
  exact (radialEnergyFunctional_le_radialRearrangement ha hp_pos hF hdom hscale hu).trans
    (radialEnergyFunctional_rearrangement_le_maximizer ha hp_pos ht.le hF hdom hvol hscale hu)

/-- Uniqueness of the ball-indicator maximizer under strict radial antitonicity of
$r \mapsto F(r, a)$ on $[0, \infty)$, combining Step 1 ray-transport equality and Step 2 level-set
equality. -/
theorem radialLevelMaximizer_unique_of_strictAntiOn {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (ht : 0 < t)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    (hstrict : StrictAntiOn (fun r ↦ F r a) (Ici 0))
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p)
    (hmax : IsMaxOn (radialEnergyFunctional n F p) (radialConstraintSet n a p) u) :
    u = radialLevelMaximizer n F a p t := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hw_mem := radialLevelMaximizer_mem_radialConstraintSet hF ha hp_pos hvol
  have hw_le_u : radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) ≤
      radialEnergyFunctional n F p u := isMaxOn_iff.mp hmax _ hw_mem
  have hu_le_v := radialEnergyFunctional_le_radialRearrangement ha hp_pos hF hdom hscale hu
  have hv_le_w :=
    radialEnergyFunctional_rearrangement_le_maximizer ha hp_pos ht.le hF hdom hvol hscale hu
  have huv_eq : radialEnergyFunctional n F p u =
      radialEnergyFunctional n F p (radialRearrangement n a p u) :=
    le_antisymm hu_le_v (hv_le_w.trans hw_le_u)
  have hvw_eq : radialEnergyFunctional n F p (radialRearrangement n a p u) =
      radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) :=
    le_antisymm hv_le_w (hw_le_u.trans hu_le_v)
  exact (ae_eq_indicator_of_radialEnergyFunctional_eq_radialRearrangement ha hp_pos hF hdom hscale
    hstrict hu huv_eq).trans
    (radialRearrangement_eq_maximizer_of_energy_eq ha hp_pos ht hF hdom hvol hscale hu hvw_eq)

private lemma integrable_rpow_div_mul_caratheodory {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (hF : IsDecreasingCaratheodory F)
    (hdom : HasRadialDomination n F)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    Integrable (fun x ↦ ((u x) ^ p / a ^ p) * F ‖x‖ a) volume := by
  obtain ⟨hu_bd, _⟩ := mem_radialConstraintSet_iff.mp hu
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have ha_F_int := integrable_caratheodory_const hF hdom ha.le
  have hρ_int : Integrable (fun x ↦ (u x) ^ p / a ^ p) volume :=
    (integrable_rpow_of_mem_radialConstraintSet hp hu).div_const (a ^ p)
  refine ha_F_int.mono' (hρ_int.aestronglyMeasurable.mul ha_F_int.aestronglyMeasurable) ?_
  filter_upwards [hu_bd] with x hx
  have hρ_nn : 0 ≤ (u x) ^ p / a ^ p := div_nonneg (Real.rpow_nonneg hx.1 p) hap_pos.le
  have hρ_le : (u x) ^ p / a ^ p ≤ 1 :=
    (div_le_one hap_pos).mpr (Real.rpow_le_rpow hx.1 hx.2 hp.le)
  have hF_nn := hF.nonneg (norm_nonneg x) ha.le
  rw [Real.norm_of_nonneg (mul_nonneg hρ_nn hF_nn)]
  exact mul_le_of_le_one_left hF_nn hρ_le

private lemma integrableOn_levelSet_deficit {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 0 < p) (hF : IsDecreasingCaratheodory F)
    (hdom : HasRadialDomination n F) {S : Set (EuclideanSpace ℝ (Fin n))} (hS_fin : volume S ≠ ⊤)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    IntegrableOn (fun x ↦ (F ‖x‖ a - t) * (1 - (u x) ^ p / a ^ p)) S volume := by
  have ha_F_int := integrable_caratheodory_const hF hdom ha.le
  have hρ_int : Integrable (fun x ↦ (u x) ^ p / a ^ p) volume :=
    (integrable_rpow_of_mem_radialConstraintSet hp hu).div_const (a ^ p)
  have hρF_int := integrable_rpow_div_mul_caratheodory ha hp hF hdom hu
  have hrew : (fun x ↦ (F ‖x‖ a - t) * (1 - (u x) ^ p / a ^ p)) =
      fun x ↦ (F ‖x‖ a - ((u x) ^ p / a ^ p) * F ‖x‖ a) - t * (1 - (u x) ^ p / a ^ p) := by
    ext x; ring
  rw [hrew]
  have h1 : IntegrableOn (fun x ↦ F ‖x‖ a - ((u x) ^ p / a ^ p) * F ‖x‖ a) S volume :=
    ha_F_int.integrableOn.sub hρF_int.integrableOn
  have h2 : IntegrableOn (fun x ↦ t * (1 - (u x) ^ p / a ^ p)) S volume :=
    ((integrableOn_const hS_fin).sub hρ_int.integrableOn).const_mul t
  exact h1.sub h2

private lemma maximizer_energy_sub_decomposition {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (u x) ^ p / a ^ p
    radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) -
        radialEnergyFunctional n F p u =
      (∫ x, (ρ x * F ‖x‖ a - F ‖x‖ (u x)) ∂volume) +
        (∫ x in radialLevelSet n F a t, (F ‖x‖ a - t) * (1 - ρ x) ∂volume) +
        (∫ x in (radialLevelSet n F a t)ᶜ, ρ x * (t - F ‖x‖ a) ∂volume) +
        t * (volume.real (radialLevelSet n F a t) - ∫ x, ρ x ∂volume) := by
  intro ρ
  let E := radialLevelSet n F a t
  have hF0 := hF.ae_map_zero_of_scaling_le hp hscale
  have hE_meas : MeasurableSet E := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  have hE_fin : volume E ≠ ⊤ := volume_radialLevelSet_ne_top hvol
  have hu_F_int := integrable_of_mem_radialConstraintSet hF hdom hu
  have ha_F_int := integrable_caratheodory_const hF hdom ha.le
  have hρ_int : Integrable ρ volume :=
    (integrable_rpow_of_mem_radialConstraintSet hp hu).div_const (a ^ p)
  have hρF_int : Integrable (fun x ↦ ρ x * F ‖x‖ a) volume :=
    integrable_rpow_div_mul_caratheodory ha hp hF hdom hu
  rw [radialEnergyFunctional_radialLevelMaximizer hF ha hvol hF0,
    radialEnergyFunctional_eq_integral]
  have h1 : (∫ x, (ρ x * F ‖x‖ a - F ‖x‖ (u x)) ∂volume) =
      (∫ x, ρ x * F ‖x‖ a ∂volume) - ∫ x, F ‖x‖ (u x) ∂volume :=
    integral_sub hρF_int hu_F_int
  have h2 : (∫ x in E, (F ‖x‖ a - t) * (1 - ρ x) ∂volume) =
      (∫ x in E, F ‖x‖ a ∂volume) - (∫ x in E, ρ x * F ‖x‖ a ∂volume) -
        t * (volume.real E - ∫ x in E, ρ x ∂volume) := by
    have hrew : (fun x ↦ (F ‖x‖ a - t) * (1 - ρ x)) =
        fun x ↦ (F ‖x‖ a - ρ x * F ‖x‖ a) - t * (1 - ρ x) := by ext x; ring
    have hf1 : IntegrableOn (fun x ↦ F ‖x‖ a - ρ x * F ‖x‖ a) E volume :=
      ha_F_int.integrableOn.sub hρF_int.integrableOn
    have hf2 : IntegrableOn (fun x ↦ t * (1 - ρ x)) E volume :=
      ((integrableOn_const hE_fin).sub hρ_int.integrableOn).const_mul t
    rw [hrew, integral_sub hf1 hf2, integral_sub ha_F_int.integrableOn hρF_int.integrableOn,
      integral_const_mul, integral_sub (integrableOn_const hE_fin) hρ_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]
  have h3 : (∫ x in Eᶜ, ρ x * (t - F ‖x‖ a) ∂volume) =
      t * (∫ x in Eᶜ, ρ x ∂volume) - ∫ x in Eᶜ, ρ x * F ‖x‖ a ∂volume := by
    have hrew : (fun x ↦ ρ x * (t - F ‖x‖ a)) = fun x ↦ t * ρ x - ρ x * F ‖x‖ a := by ext x; ring
    have hf1 : IntegrableOn (fun x ↦ t * ρ x) Eᶜ volume := (hρ_int.const_mul t).integrableOn
    rw [hrew, integral_sub hf1 hρF_int.integrableOn, integral_const_mul]
  have hsum_ρF : (∫ x in E, ρ x * F ‖x‖ a ∂volume) + (∫ x in Eᶜ, ρ x * F ‖x‖ a ∂volume) =
      ∫ x, ρ x * F ‖x‖ a ∂volume := integral_add_compl hE_meas hρF_int
  have hsum_ρ : (∫ x in E, ρ x ∂volume) + (∫ x in Eᶜ, ρ x ∂volume) =
      ∫ x, ρ x ∂volume := integral_add_compl hE_meas hρ_int
  have hsum_tρ : t * (∫ x in E, ρ x ∂volume) + t * (∫ x in Eᶜ, ρ x ∂volume) =
      t * ∫ x, ρ x ∂volume := by
    rw [← mul_add, hsum_ρ]
  dsimp only [E] at h2 h3 hsum_ρF hsum_tρ
  rw [h1, h2, h3, mul_sub, mul_sub]
  linarith

private lemma maximizer_decomp_terms_nonneg {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 0 < p) (ht : 0 ≤ t) (hF : IsDecreasingCaratheodory F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (u x) ^ p / a ^ p
    let E := radialLevelSet n F a t
    0 ≤ (∫ x, (ρ x * F ‖x‖ a - F ‖x‖ (u x)) ∂volume) ∧
      ((0 : EuclideanSpace ℝ (Fin n) → ℝ) ≤ᵐ[volume.restrict E]
        fun x ↦ (F ‖x‖ a - t) * (1 - ρ x)) ∧
      0 ≤ (∫ x in Eᶜ, ρ x * (t - F ‖x‖ a) ∂volume) ∧
      0 ≤ t * (volume.real E - ∫ x, ρ x ∂volume) := by
  intro ρ E
  obtain ⟨hu_bd, hu_int⟩ := mem_radialConstraintSet_iff.mp hu
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hE_meas : MeasurableSet E := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hu_bd, ae_norm_of_ae_restrict_Ici hscale] with x hx hsc
    have hsc_l := hsc (u x / a) ⟨div_nonneg hx.1 ha.le, (div_le_one ha).mpr hx.2⟩
    rw [div_mul_cancel₀ _ ha.ne', Real.div_rpow hx.1 ha.le] at hsc_l
    exact sub_nonneg.mpr hsc_l
  · filter_upwards [ae_restrict_mem hE_meas, ae_restrict_of_ae hu_bd] with x hxE hx
    have hρ_le : ρ x ≤ 1 := (div_le_one hap_pos).mpr (Real.rpow_le_rpow hx.1 hx.2 hp.le)
    exact mul_nonneg (sub_nonneg.mpr (mem_radialLevelSet_iff.mp hxE).le) (sub_nonneg.mpr hρ_le)
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hE_meas.compl, ae_restrict_of_ae hu_bd] with x hxE hx
    have hnot : ¬ t < F ‖x‖ a := fun h ↦ hxE (mem_radialLevelSet_iff.mpr h)
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hx.1 p) hap_pos.le)
      (sub_nonneg.mpr (not_lt.mp hnot))
  · refine mul_nonneg ht (sub_nonneg.mpr ?_)
    dsimp only [ρ]
    rw [integral_div]
    exact (div_le_iff₀ hap_pos).mpr (by rw [mul_comm, hvol]; exact hu_int)

/-- Unconditional uniqueness of the centered ball-indicator maximizer without assuming
`StrictAntiOn`: any $u \in \mathrm{radialConstraintSet}\;n\;a\;p$ maximizing
`radialEnergyFunctional n F p` on `radialConstraintSet n a p` equals
`radialLevelMaximizer n F a p t` in $L^p(\mathbb{R}^n)$. -/
theorem radialLevelMaximizer_unique {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (ht : 0 < t)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p)
    (hmax : IsMaxOn (radialEnergyFunctional n F p) (radialConstraintSet n a p) u) :
    u = radialLevelMaximizer n F a p t := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let E := radialLevelSet n F a t
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (u x) ^ p / a ^ p
  obtain ⟨hu_bd, _⟩ := mem_radialConstraintSet_iff.mp hu
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hE_meas : MeasurableSet E := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  have hE_fin : volume E ≠ ⊤ := volume_radialLevelSet_ne_top hvol
  have hρ_int : Integrable ρ volume :=
    (integrable_rpow_of_mem_radialConstraintSet hp_pos hu).div_const (a ^ p)
  obtain ⟨hw_mem, hw_max⟩ := radialLevelMaximizer_isMaxOn ha hp ht hF hdom hvol hscale
  have hwu_eq : radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) =
      radialEnergyFunctional n F p u :=
    le_antisymm (isMaxOn_iff.mp hmax _ hw_mem) (isMaxOn_iff.mp hw_max _ hu)
  have hdecomp := maximizer_energy_sub_decomposition ha hp_pos hF hdom hvol hscale hu
  dsimp only at hdecomp
  rw [hwu_eq, sub_self] at hdecomp
  obtain ⟨hA_nn, hB_ae_nn, hC_nn, hD_nn⟩ :=
    maximizer_decomp_terms_nonneg ha hp_pos ht.le hF hvol hscale hu
  have hB_nn : 0 ≤ ∫ x in E, (F ‖x‖ a - t) * (1 - ρ x) ∂volume := integral_nonneg_of_ae hB_ae_nn
  dsimp only [E, ρ] at hA_nn hB_nn hC_nn hD_nn
  have hB_zero : (∫ x in E, (F ‖x‖ a - t) * (1 - ρ x) ∂volume) = 0 := by
    dsimp only [E, ρ]; linarith
  have hD_zero : t * (volume.real E - ∫ x, ρ x ∂volume) = 0 := by
    dsimp only [E, ρ]; linarith
  have hB_int := integrableOn_levelSet_deficit (t := t) ha hp_pos hF hdom hE_fin hu
  have hae_B := (integral_eq_zero_iff_of_nonneg_ae hB_ae_nn hB_int).mp hB_zero
  have hρ_one_E : ∀ᵐ x ∂(volume.restrict E), ρ x = 1 := by
    filter_upwards [ae_restrict_mem hE_meas, hae_B] with x hxE hx0
    have hFt_pos : 0 < F ‖x‖ a - t := sub_pos.mpr (mem_radialLevelSet_iff.mp hxE)
    have h1 : 1 - ρ x = 0 := (mul_eq_zero.mp hx0).resolve_left hFt_pos.ne'
    linarith
  have hint_ρ_E : (∫ x in E, ρ x ∂volume) = volume.real E := by
    rw [integral_congr_ae hρ_one_E, setIntegral_const, smul_eq_mul, mul_one]
  have hint_ρ_tot : (∫ x, ρ x ∂volume) = volume.real E := by
    have hsub0 := (mul_eq_zero.mp hD_zero).resolve_left ht.ne'
    linarith
  have hint_ρ_Ec : (∫ x in Eᶜ, ρ x ∂volume) = 0 := by
    have hsplit := integral_add_compl hE_meas hρ_int
    linarith
  have hρ_ae_nn_Ec : (0 : EuclideanSpace ℝ (Fin n) → ℝ) ≤ᵐ[volume.restrict Eᶜ] ρ := by
    filter_upwards [ae_restrict_of_ae hu_bd] with x hx
    exact div_nonneg (Real.rpow_nonneg hx.1 p) hap_pos.le
  have hρ_zero_Ec : ∀ᵐ x ∂(volume.restrict Eᶜ), ρ x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hρ_ae_nn_Ec hρ_int.integrableOn).mp hint_ρ_Ec
  refine Lp.ext ?_
  filter_upwards [hu_bd, (ae_restrict_iff' hE_meas).mp hρ_one_E,
    (ae_restrict_iff' hE_meas.compl).mp hρ_zero_Ec,
    radialLevelMaximizer_ae_eq hF ha hvol] with x hx hx_in hx_out hwx
  rw [hwx]
  by_cases hxE : x ∈ E
  · rw [indicator_of_mem hxE]
    have hpow_eq : (u x) ^ p = a ^ p := (div_eq_one_iff_eq hap_pos.ne').mp (hx_in hxE)
    calc u x
        = ((u x) ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv hx.1 hp_pos.ne').symm
      _ = (a ^ p) ^ p⁻¹ := by rw [hpow_eq]
      _ = a := Real.rpow_rpow_inv ha.le hp_pos.ne'
  · rw [indicator_of_notMem hxE]
    have hpow_zero : (u x) ^ p = 0 :=
      (div_eq_zero_iff.mp (hx_out hxE)).resolve_right hap_pos.ne'
    by_contra hne0
    have hux_pos : 0 < u x := lt_of_le_of_ne hx.1 (Ne.symm hne0)
    exact (Real.rpow_pos_of_pos hux_pos p).ne' hpow_zero

/-! ### 3. Repaired quantitative $L^p$ stability estimate -/

/-- Explicit dimensional and scaling constant in the quantitative $L^p$ stability estimate for
`radialLevelMaximizer`. -/
noncomputable def radialStabilityConst (n : ℕ) (p a : ℝ) : ℝ :=
  max (4 * (radialLevelBallRadius n a p) ^ (-(((n : ℝ) + 1) / 2)))
    (2 * a ^ p *
      (1 + (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
      (radialLevelBallRadius n a p) ^ (((n : ℝ) - 1) / 2))

lemma radialStabilityConst_def (n : ℕ) (p a : ℝ) :
    radialStabilityConst n p a =
      max (4 * (radialLevelBallRadius n a p) ^ (-(((n : ℝ) + 1) / 2)))
        (2 * a ^ p *
          (1 + (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
          (radialLevelBallRadius n a p) ^ (((n : ℝ) - 1) / 2)) := by
  rfl

/-- Strict positivity of `radialStabilityConst n p a` whenever $a > 0$. -/
theorem radialStabilityConst_pos (n : ℕ) (p : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < radialStabilityConst n p a := by
  rw [radialStabilityConst_def, lt_max_iff]
  left
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (radialLevelBallRadius_pos ha p) _)

private lemma rpow_le_self_of_mem_Icc_zero_one {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp : 1 ≤ p) : x ^ p ≤ x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hp

private lemma sub_rpow_le_rpow_mul_one_sub_div {a s p : ℝ} (ha : 0 < a) (hs0 : 0 ≤ s)
    (hsa : s ≤ a) (hp : 1 ≤ p) :
    (a - s) ^ p ≤ a ^ p * (1 - s ^ p / a ^ p) := by
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have ht1_nn : 0 ≤ (a - s) / a := div_nonneg (sub_nonneg.mpr hsa) ha.le
  have ht1_le : (a - s) / a ≤ 1 := (div_le_one ha).mpr (by linarith)
  have ht2_nn : 0 ≤ s / a := div_nonneg hs0 ha.le
  have ht2_le : s / a ≤ 1 := (div_le_one ha).mpr hsa
  have hsum_le : ((a - s) / a) ^ p + (s / a) ^ p ≤ 1 := by
    calc ((a - s) / a) ^ p + (s / a) ^ p
        ≤ (a - s) / a + s / a :=
          add_le_add (rpow_le_self_of_mem_Icc_zero_one ht1_nn ht1_le hp)
            (rpow_le_self_of_mem_Icc_zero_one ht2_nn ht2_le hp)
      _ = 1 := by field_simp [ha.ne']; ring
  rw [Real.div_rpow (sub_nonneg.mpr hsa) ha.le, Real.div_rpow hs0 ha.le] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le hap_pos.le
  have hexp : a ^ p * ((a - s) ^ p / a ^ p + s ^ p / a ^ p) =
      (a - s) ^ p + a ^ p * (s ^ p / a ^ p) := by
    rw [mul_add, mul_div_cancel₀ _ hap_pos.ne']
  linarith

private lemma pow_succ_sub_pow_succ_le (k : ℕ) {R b : ℝ} (hb0 : 0 ≤ b) (hbR : b ≤ R) :
    R ^ (k + 1) - b ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * R ^ k * (R - b) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have hR0 : 0 ≤ R := hb0.trans hbR
    have hsplit : R ^ (m + 2) - b ^ (m + 2) =
        R * (R ^ (m + 1) - b ^ (m + 1)) + b ^ (m + 1) * (R - b) := by ring
    have h1 : R * (R ^ (m + 1) - b ^ (m + 1)) ≤
        ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * (R - b) := by
      calc R * (R ^ (m + 1) - b ^ (m + 1))
          ≤ R * (((m + 1 : ℕ) : ℝ) * R ^ m * (R - b)) := mul_le_mul_of_nonneg_left ih hR0
        _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * (R - b) := by ring
    have h2 : b ^ (m + 1) * (R - b) ≤ R ^ (m + 1) * (R - b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hbR _) (sub_nonneg.mpr hbR)
    have hsum : ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * (R - b) + R ^ (m + 1) * (R - b) =
        ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * (R - b) := by
      push_cast; ring
    rw [hsplit]
    linarith

private lemma pow_sub_pow_le_of_neZero (n : ℕ) [NeZero n] {R b : ℝ} (hb0 : 0 ≤ b)
    (hbR : b ≤ R) : R ^ n - b ^ n ≤ (n : ℝ) * R ^ (n - 1) * (R - b) := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))
  have h := pow_succ_sub_pow_succ_le (n - 1) hb0 hbR
  rwa [hn] at h

private lemma levelSet_slope_lower_bound {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ} {a p t lam : ℝ}
    (ha : 0 < a) (hF : IsDecreasingCaratheodory F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) (hlam : 0 < lam)
    (hslope : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ < radialLevelBallRadius n a p →
      F r₁ a ≥ F r₂ a + lam * (r₂ - r₁))
    {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < radialLevelBallRadius n a p) :
    lam * (radialLevelBallRadius n a p - r₁) ≤ F r₁ a - t := by
  let R := radialLevelBallRadius n a p
  by_contra hlt
  push Not at hlt
  let η := t + lam * (R - r₁) - F r₁ a
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  let r₂ := max ((r₁ + R) / 2) (R - η / (2 * lam))
  have hr₁_lt_r₂ : r₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr₂_lt_R : r₂ < R := by
    refine max_lt (by linarith) ?_
    have hdiv_pos : 0 < η / (2 * lam) := by positivity
    linarith
  have hRr₂ : R - r₂ ≤ η / (2 * lam) := by
    have hle := le_max_right ((r₁ + R) / 2) (R - η / (2 * lam))
    linarith
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let y : EuclideanSpace ℝ (Fin n) := r₂ • EuclideanSpace.single i₀ (1 : ℝ)
  have hy_norm : ‖y‖ = r₂ := by
    rw [norm_smul, norm_euclidean_single_one, mul_one,
      Real.norm_of_nonneg (hr₁_pos.trans hr₁_lt_r₂).le]
  have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    simpa [Metric.mem_ball, dist_zero_right, hy_norm] using hr₂_lt_R
  have hy_E : t < F r₂ a := by
    have hmem := ball_subset_radialLevelSet hF ha hvol hy_ball
    rwa [mem_radialLevelSet_iff, hy_norm] at hmem
  have hsl := hslope r₁ r₂ hr₁_pos hr₁_lt_r₂ hr₂_lt_R
  have hmul_le : lam * (R - r₂) ≤ η / 2 := by
    calc lam * (R - r₂)
        ≤ lam * (η / (2 * lam)) := mul_le_mul_of_nonneg_left hRr₂ hlam.le
      _ = η / 2 := by field_simp [hlam.ne']
  have hsplit : lam * (r₂ - r₁) = lam * (R - r₁) - lam * (R - r₂) := by ring
  dsimp only [η] at hη_pos hmul_le
  linarith

private lemma integrable_and_bound_diff_rpow {n : ℕ} {a p : ℝ} (hp : 1 ≤ p)
    {u w : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) (hw : w ∈ radialConstraintSet n a p) :
    Integrable (fun x ↦ |u x - w x| ^ p) volume ∧
      (∫ x, |u x - w x| ^ p ∂volume) ≤ 2 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  obtain ⟨hu_bd, hu_int⟩ := mem_radialConstraintSet_iff.mp hu
  obtain ⟨hw_bd, hw_int⟩ := mem_radialConstraintSet_iff.mp hw
  have hint_norm :=
    (Lp.memLp (u - w)).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at hint_norm
  have hint : Integrable (fun x ↦ |u x - w x| ^ p) volume := by
    refine hint_norm.congr ?_
    filter_upwards [Lp.coeFn_sub u w] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs]
  have hu_rpow := integrable_rpow_of_mem_radialConstraintSet hp_pos hu
  have hw_rpow := integrable_rpow_of_mem_radialConstraintSet hp_pos hw
  refine ⟨hint, ?_⟩
  have hle_ae : (fun x ↦ |u x - w x| ^ p) ≤ᵐ[volume] fun x ↦ (u x) ^ p + (w x) ^ p := by
    filter_upwards [hu_bd, hw_bd] with x hux hwx
    rcases le_total (u x) (w x) with hle | hle
    · have habs : |u x - w x| ≤ w x := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hux.1]
      exact (Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hux.1 p))
    · have habs : |u x - w x| ≤ u x := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hwx.1]
      exact (Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hwx.1 p))
  calc (∫ x, |u x - w x| ^ p ∂volume)
      ≤ ∫ x, ((u x) ^ p + (w x) ^ p) ∂volume := integral_mono_ae hint (hu_rpow.add hw_rpow) hle_ae
    _ = (∫ x, (u x) ^ p ∂volume) + ∫ x, (w x) ^ p ∂volume := integral_add hu_rpow hw_rpow
    _ ≤ 1 + 1 := add_le_add hu_int hw_int
    _ = 2 := by norm_num

private lemma diff_rpow_integral_le_two_ball_deficit {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hF : IsDecreasingCaratheodory F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p)
    (hint_diff : Integrable (fun x ↦ |u x - radialLevelMaximizer n F a p t x| ^ p) volume) :
    (∫ x, |u x - radialLevelMaximizer n F a p t x| ^ p ∂volume) ≤
      2 * a ^ p *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p),
          (1 - (u x) ^ p / a ^ p) ∂volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p)
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (u x) ^ p / a ^ p
  obtain ⟨hu_bd, hu_int⟩ := mem_radialConstraintSet_iff.mp hu
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hρ_int : Integrable ρ volume :=
    (integrable_rpow_of_mem_radialConstraintSet hp_pos hu).div_const (a ^ p)
  have h_one_sub_int : IntegrableOn (fun x ↦ 1 - ρ x) B volume :=
    (integrableOn_const hB_fin).sub hρ_int.integrableOn
  have hvol_B : volume.real B = 1 / a ^ p := by
    have hb := a_rpow_mul_volume_real_ball_radialLevelBallRadius (n := n) ha p
    exact eq_div_of_mul_eq hap_pos.ne' (mul_comm (volume.real B) (a ^ p) ▸ hb)
  have hw_ball := radialLevelMaximizer_ae_eq_indicator_ball hF ha hvol
  have hB_le : (∫ x in B, |u x - radialLevelMaximizer n F a p t x| ^ p ∂volume) ≤
      a ^ p * ∫ x in B, (1 - ρ x) ∂volume := by
    rw [← integral_const_mul]
    refine integral_mono_ae hint_diff.integrableOn (h_one_sub_int.const_mul (a ^ p)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hu_bd,
      ae_restrict_of_ae hw_ball] with x hxB hux hwx
    rw [hwx, indicator_of_mem hxB, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hux.2)]
    exact sub_rpow_le_rpow_mul_one_sub_div ha hux.1 hux.2 hp
  have hBc_eq : (∫ x in Bᶜ, |u x - radialLevelMaximizer n F a p t x| ^ p ∂volume) =
      a ^ p * ∫ x in Bᶜ, ρ x ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl, ae_restrict_of_ae hu_bd,
      ae_restrict_of_ae hw_ball] with x hxBc hux hwx
    rw [hwx, indicator_of_notMem hxBc, sub_zero, abs_of_nonneg hux.1]
    dsimp only [ρ]
    rw [mul_div_cancel₀ _ hap_pos.ne']
  have hBc_ρ_le : (∫ x in Bᶜ, ρ x ∂volume) ≤ ∫ x in B, (1 - ρ x) ∂volume := by
    have hρ_tot : (∫ x, ρ x ∂volume) ≤ volume.real B := by
      dsimp only [ρ]
      rw [integral_div, hvol_B]
      exact div_le_div_of_nonneg_right hu_int hap_pos.le
    have hadd := integral_add_compl (s := B) measurableSet_ball hρ_int
    have hsub_B : (∫ x in B, (1 - ρ x) ∂volume) = volume.real B - ∫ x in B, ρ x ∂volume := by
      rw [integral_sub (integrableOn_const hB_fin) hρ_int.integrableOn, setIntegral_const,
        smul_eq_mul, mul_one]
    linarith
  rw [← integral_add_compl (s := B) measurableSet_ball hint_diff, hBc_eq]
  have hBc_le : a ^ p * (∫ x in Bᶜ, ρ x ∂volume) ≤ a ^ p * ∫ x in B, (1 - ρ x) ∂volume :=
    mul_le_mul_of_nonneg_left hBc_ρ_le hap_pos.le
  dsimp only [B, ρ] at hB_le hBc_le ⊢
  linarith

private lemma setIntegral_ball_deficit_le_energy_sub {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hp : 0 < p) (ht : 0 ≤ t) (hF : IsDecreasingCaratheodory F)
    (hdom : HasRadialDomination n F) (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p),
        (F ‖x‖ a - t) * (1 - (u x) ^ p / a ^ p) ∂volume) ≤
      radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) -
        radialEnergyFunctional n F p u := by
  let E := radialLevelSet n F a t
  have hE_fin : volume E ≠ ⊤ := volume_radialLevelSet_ne_top hvol
  have hB_int_E := integrableOn_levelSet_deficit (t := t) ha hp hF hdom hE_fin hu
  obtain ⟨hA_nn, hB_ae_nn, hC_nn, hD_nn⟩ :=
    maximizer_decomp_terms_nonneg ha hp ht hF hvol hscale hu
  have hle_BE :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p),
          (F ‖x‖ a - t) * (1 - (u x) ^ p / a ^ p) ∂volume) ≤
        ∫ x in E, (F ‖x‖ a - t) * (1 - (u x) ^ p / a ^ p) ∂volume :=
    setIntegral_mono_set hB_int_E hB_ae_nn
      (Eventually.of_forall (ball_subset_radialLevelSet hF ha hvol))
  have hdecomp := maximizer_energy_sub_decomposition ha hp hF hdom hvol hscale hu
  dsimp only [E] at hA_nn hC_nn hD_nn hle_BE hdecomp
  linarith

private lemma stability_large_deficit {n : ℕ} [NeZero n] {a p δ lam : ℝ}
    (ha : 0 < a) (hδ_pos : 0 < δ) (hlam : 0 < lam)
    (hlarge : radialLevelBallRadius n a p / 2 ≤
      Real.sqrt (δ / (lam * (radialLevelBallRadius n a p) ^ (n - 1)))) :
    (2 : ℝ) ≤ radialStabilityConst n p a * Real.sqrt (δ / lam) := by
  let R := radialLevelBallRadius n a p
  have hR_pos : 0 < R := radialLevelBallRadius_pos ha p
  have hRpow_pos : 0 < R ^ (n - 1) := pow_pos hR_pos _
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsq_le : (R / 2) ^ 2 ≤ δ / (lam * R ^ (n - 1)) := by
    calc (R / 2) ^ 2
        ≤ (Real.sqrt (δ / (lam * R ^ (n - 1)))) ^ 2 := pow_le_pow_left₀ (by positivity) hlarge 2
      _ = δ / (lam * R ^ (n - 1)) :=
          Real.sq_sqrt (div_nonneg hδ_pos.le (mul_pos hlam hRpow_pos).le)
  have hR_exp : (R ^ (((n : ℝ) + 1) / 2) / 2) ^ 2 = (R / 2) ^ 2 * R ^ (n - 1) := by
    have h1 : (R ^ (((n : ℝ) + 1) / 2)) ^ 2 = R ^ ((n : ℝ) + 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR_pos.le]
      congr 1; ring
    have h2 : R ^ ((n : ℝ) + 1) = R ^ 2 * R ^ (n - 1) := by
      have hexp : (n : ℝ) + 1 = (2 : ℕ) + ((n - 1 : ℕ) : ℝ) := by rw [hn_cast]; push_cast; ring
      rw [hexp, Real.rpow_add hR_pos, Real.rpow_natCast, Real.rpow_natCast]
    calc (R ^ (((n : ℝ) + 1) / 2) / 2) ^ 2
        = (R ^ (((n : ℝ) + 1) / 2)) ^ 2 / 4 := by ring
      _ = (R ^ 2 * R ^ (n - 1)) / 4 := by rw [h1, h2]
      _ = (R / 2) ^ 2 * R ^ (n - 1) := by ring
  have hdiv_le : (R ^ (((n : ℝ) + 1) / 2) / 2) ^ 2 ≤ δ / lam := by
    rw [hR_exp]
    calc (R / 2) ^ 2 * R ^ (n - 1)
        ≤ (δ / (lam * R ^ (n - 1))) * R ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hsq_le hRpow_pos.le
      _ = δ / lam := by field_simp [hlam.ne', hRpow_pos.ne']
  have hsqrt_le : R ^ (((n : ℝ) + 1) / 2) / 2 ≤ Real.sqrt (δ / lam) := by
    have hnn : 0 ≤ R ^ (((n : ℝ) + 1) / 2) / 2 :=
      div_nonneg (Real.rpow_nonneg hR_pos.le _) zero_le_two
    simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hdiv_le
  have hprod : (4 * R ^ (-(((n : ℝ) + 1) / 2))) * (R ^ (((n : ℝ) + 1) / 2) / 2) = 2 := by
    calc (4 * R ^ (-(((n : ℝ) + 1) / 2))) * (R ^ (((n : ℝ) + 1) / 2) / 2)
        = 2 * (R ^ (-(((n : ℝ) + 1) / 2)) * R ^ (((n : ℝ) + 1) / 2)) := by ring
      _ = 2 * R ^ ((-(((n : ℝ) + 1) / 2)) + (((n : ℝ) + 1) / 2)) := by rw [← Real.rpow_add hR_pos]
      _ = 2 := by simp
  calc (2 : ℝ)
      = (4 * R ^ (-(((n : ℝ) + 1) / 2))) * (R ^ (((n : ℝ) + 1) / 2) / 2) := hprod.symm
    _ ≤ (4 * R ^ (-(((n : ℝ) + 1) / 2))) * Real.sqrt (δ / lam) :=
        mul_le_mul_of_nonneg_left hsqrt_le
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hR_pos.le _))
    _ ≤ radialStabilityConst n p a * Real.sqrt (δ / lam) := by
        rw [radialStabilityConst_def]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

private lemma stability_small_deficit {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t lam : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (ht : 0 ≤ t)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    (hlam : 0 < lam)
    (hslope : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ < radialLevelBallRadius n a p →
      F r₁ a ≥ F r₂ a + lam * (r₂ - r₁))
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p)
    (hint_diff : Integrable (fun x ↦ |u x - radialLevelMaximizer n F a p t x| ^ p) volume)
    (hδ_pos : 0 < radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) -
      radialEnergyFunctional n F p u)
    (hsmall : Real.sqrt ((radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) -
      radialEnergyFunctional n F p u) / (lam * (radialLevelBallRadius n a p) ^ (n - 1))) <
        radialLevelBallRadius n a p / 2) :
    ∫ x, |u x - radialLevelMaximizer n F a p t x| ^ p ∂volume ≤
      radialStabilityConst n p a *
        Real.sqrt
          ((radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) -
              radialEnergyFunctional n F p u) / lam) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclidean_of_neZero n
  let w := radialLevelMaximizer n F a p t
  let R := radialLevelBallRadius n a p
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
  let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let δ := radialEnergyFunctional n F p w - radialEnergyFunctional n F p u
  let ε := Real.sqrt (δ / (lam * R ^ (n - 1)))
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (u x) ^ p / a ^ p
  let Bin := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - ε)
  obtain ⟨hu_bd, _⟩ := mem_radialConstraintSet_iff.mp hu
  have hR_pos : 0 < R := radialLevelBallRadius_pos ha p
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hRpow_pos : 0 < R ^ (n - 1) := pow_pos hR_pos _
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hδ_pos (mul_pos hlam hRpow_pos))
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne n))
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBin_meas : MeasurableSet Bin := measurableSet_ball
  have hRε_pos : 0 < R - ε := by dsimp only [R, ε, δ, w] at hsmall ⊢; linarith
  have hBin_sub : Bin ⊆ B := Metric.ball_subset_ball (by linarith)
  have hρ_int : Integrable ρ volume :=
    (integrable_rpow_of_mem_radialConstraintSet hp_pos hu).div_const (a ^ p)
  have h_one_sub_int : IntegrableOn (fun x ↦ 1 - ρ x) B volume :=
    (integrableOn_const hB_fin).sub hρ_int.integrableOn
  have hdiff_le := diff_rpow_integral_le_two_ball_deficit ha hp hF hvol hu hint_diff
  have hδ_ge_B := setIntegral_ball_deficit_le_energy_sub ha hp_pos ht hF hdom hvol hscale hu
  have hB_integrand_int := integrableOn_levelSet_deficit (t := t) ha hp_pos hF hdom hB_fin hu
  have hBin_bound : (∫ x in Bin, (1 - ρ x) ∂volume) ≤ δ / (lam * ε) := by
    have hzero_null : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [← Metric.sphere_zero]; exact Measure.addHaar_sphere volume 0 0
    have hae_ne0 : ∀ᵐ x ∂(volume.restrict Bin), x ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero_null)
    have hmul_le : (lam * ε) * (∫ x in Bin, (1 - ρ x) ∂volume) ≤
        ∫ x in Bin, (F ‖x‖ a - t) * (1 - ρ x) ∂volume := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((h_one_sub_int.mono_set hBin_sub).const_mul (lam * ε))
        (hB_integrand_int.mono_set hBin_sub) ?_
      filter_upwards [ae_restrict_mem hBin_meas, hae_ne0,
        ae_restrict_of_ae hu_bd] with x hxBin hx0 hux
      have hρ_le : ρ x ≤ 1 := (div_le_one hap_pos).mpr (Real.rpow_le_rpow hux.1 hux.2 hp_pos.le)
      have hnorm_lt_Rε : ‖x‖ < R - ε := by simpa [Bin, Metric.mem_ball, dist_zero_right] using hxBin
      have hsl := levelSet_slope_lower_bound ha hF hvol hlam hslope (norm_pos_iff.mpr hx0)
        (by linarith)
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (by linarith) hlam.le).trans hsl) (sub_nonneg.mpr hρ_le)
    have hBin_le_B : (∫ x in Bin, (F ‖x‖ a - t) * (1 - ρ x) ∂volume) ≤
        ∫ x in B, (F ‖x‖ a - t) * (1 - ρ x) ∂volume := by
      refine setIntegral_mono_set hB_integrand_int ?_ (Eventually.of_forall hBin_sub)
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hu_bd] with x hxB hux
      have hρ_le : ρ x ≤ 1 := (div_le_one hap_pos).mpr (Real.rpow_le_rpow hux.1 hux.2 hp_pos.le)
      have hxE := ball_subset_radialLevelSet hF ha hvol hxB
      exact mul_nonneg (sub_nonneg.mpr (mem_radialLevelSet_iff.mp hxE).le) (sub_nonneg.mpr hρ_le)
    exact (le_div_iff₀' (mul_pos hlam hε_pos)).mpr ((hmul_le.trans hBin_le_B).trans hδ_ge_B)
  have hshell_bound : (∫ x in B \ Bin, (1 - ρ x) ∂volume) ≤ (n : ℝ) * ω * R ^ (n - 1) * ε := by
    have hshell_fin : volume (B \ Bin) ≠ ⊤ := ne_top_of_le_ne_top hB_fin (measure_mono sdiff_subset)
    have h1 : (∫ x in B \ Bin, (1 - ρ x) ∂volume) ≤ volume.real (B \ Bin) := by
      calc (∫ x in B \ Bin, (1 - ρ x) ∂volume)
          ≤ ∫ _ in B \ Bin, (1 : ℝ) ∂volume := by
            refine integral_mono_ae (h_one_sub_int.mono_set sdiff_subset)
              (integrableOn_const hshell_fin) ?_
            filter_upwards [ae_restrict_of_ae hu_bd] with x hux
            linarith [div_nonneg (Real.rpow_nonneg hux.1 p) hap_pos.le]
        _ = volume.real (B \ Bin) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hvol_shell : volume.real (B \ Bin) = (R ^ n - (R - ε) ^ n) * ω := by
      have hinter : B ∩ Bin = Bin := inter_eq_self_of_subset_right hBin_sub
      have hadd : volume.real B = volume.real Bin + volume.real (B \ Bin) := by
        have h := (measureReal_inter_add_sdiff₀ hBin_meas.nullMeasurableSet hB_fin).symm
        rwa [hinter] at h
      have hB_pow := measureReal_ball_eq_pow_mul_unitBall (0 : EuclideanSpace ℝ (Fin n)) hR_pos
      have hBin_pow := measureReal_ball_eq_pow_mul_unitBall (0 : EuclideanSpace ℝ (Fin n)) hRε_pos
      dsimp only [B, Bin, ω] at hadd ⊢
      rw [hB_pow, hBin_pow] at hadd; linarith
    have hpow_diff := pow_sub_pow_le_of_neZero n hRε_pos.le (by linarith : R - ε ≤ R)
    have hsub_eq : R - (R - ε) = ε := by ring
    rw [hsub_eq] at hpow_diff
    calc (∫ x in B \ Bin, (1 - ρ x) ∂volume)
        ≤ (R ^ n - (R - ε) ^ n) * ω := h1.trans_eq hvol_shell
      _ ≤ ((n : ℝ) * R ^ (n - 1) * ε) * ω :=
          mul_le_mul_of_nonneg_right hpow_diff ENNReal.toReal_nonneg
      _ = (n : ℝ) * ω * R ^ (n - 1) * ε := by ring
  have hB_split : (∫ x in B, (1 - ρ x) ∂volume) =
      (∫ x in Bin, (1 - ρ x) ∂volume) + ∫ x in B \ Bin, (1 - ρ x) ∂volume := by
    have hinter : B ∩ Bin = Bin := inter_eq_self_of_subset_right hBin_sub
    have h := (integral_inter_add_sdiff₀ hBin_meas.nullMeasurableSet h_one_sub_int).symm
    rwa [hinter] at h
  have hε_sq : ε ^ 2 = δ / (lam * R ^ (n - 1)) :=
    Real.sq_sqrt (div_nonneg hδ_pos.le (mul_pos hlam hRpow_pos).le)
  have hδ_div_eq : δ / (lam * ε) = R ^ (n - 1) * ε := by
    have hprod : (R ^ (n - 1) * ε) * (lam * ε) = δ := by
      calc (R ^ (n - 1) * ε) * (lam * ε) = (lam * R ^ (n - 1)) * ε ^ 2 := by ring
        _ = (lam * R ^ (n - 1)) * (δ / (lam * R ^ (n - 1))) := by rw [hε_sq]
        _ = δ := mul_div_cancel₀ _ (mul_pos hlam hRpow_pos).ne'
    exact (div_eq_iff (mul_pos hlam hε_pos).ne').mpr hprod.symm
  have hRpow_ε_eq : R ^ (n - 1) * ε = R ^ (((n : ℝ) - 1) / 2) * Real.sqrt (δ / lam) := by
    have h1_nn : 0 ≤ R ^ (n - 1) * ε := mul_nonneg hRpow_pos.le hε_pos.le
    have h2_nn : 0 ≤ R ^ (((n : ℝ) - 1) / 2) * Real.sqrt (δ / lam) :=
      mul_nonneg (Real.rpow_nonneg hR_pos.le _) (Real.sqrt_nonneg _)
    have hsq_eq : (R ^ (n - 1) * ε) ^ 2 =
        (R ^ (((n : ℝ) - 1) / 2) * Real.sqrt (δ / lam)) ^ 2 := by
      have hR_half_sq : (R ^ (((n : ℝ) - 1) / 2)) ^ 2 = R ^ (n - 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR_pos.le]
        have hexp : ((n : ℝ) - 1) / 2 * (2 : ℕ) = ((n - 1 : ℕ) : ℝ) := by
          rw [hn_cast]; push_cast; ring
        rw [hexp, Real.rpow_natCast]
      have hsqrt_sq : (Real.sqrt (δ / lam)) ^ 2 = δ / lam :=
        Real.sq_sqrt (div_nonneg hδ_pos.le hlam.le)
      calc (R ^ (n - 1) * ε) ^ 2 = (R ^ (n - 1)) ^ 2 * (δ / (lam * R ^ (n - 1))) := by
            rw [mul_pow, hε_sq]
        _ = R ^ (n - 1) * (δ / lam) := by field_simp [hlam.ne', hRpow_pos.ne']
        _ = (R ^ (((n : ℝ) - 1) / 2) * Real.sqrt (δ / lam)) ^ 2 := by
            rw [mul_pow, hR_half_sq, hsqrt_sq]
    rw [← Real.sqrt_sq h1_nn, hsq_eq, Real.sqrt_sq h2_nn]
  have hB_total : (∫ x in B, (1 - ρ x) ∂volume) ≤
      (1 + (n : ℝ) * ω) * R ^ (((n : ℝ) - 1) / 2) * Real.sqrt (δ / lam) := by
    calc (∫ x in B, (1 - ρ x) ∂volume)
        ≤ δ / (lam * ε) + (n : ℝ) * ω * R ^ (n - 1) * ε := by
          rw [hB_split]; exact add_le_add hBin_bound hshell_bound
      _ = (1 + (n : ℝ) * ω) * (R ^ (n - 1) * ε) := by rw [hδ_div_eq]; ring
      _ = (1 + (n : ℝ) * ω) * R ^ (((n : ℝ) - 1) / 2) * Real.sqrt (δ / lam) := by
          rw [hRpow_ε_eq]; ring
  calc (∫ x, |u x - w x| ^ p ∂volume)
      ≤ 2 * a ^ p * ((1 + (n : ℝ) * ω) * R ^ (((n : ℝ) - 1) / 2) * Real.sqrt (δ / lam)) :=
        hdiff_le.trans (mul_le_mul_of_nonneg_left hB_total (by positivity))
    _ = (2 * a ^ p * (1 + (n : ℝ) * ω) * R ^ (((n : ℝ) - 1) / 2)) * Real.sqrt (δ / lam) := by
        ring
    _ ≤ radialStabilityConst n p a * Real.sqrt (δ / lam) := by
        rw [radialStabilityConst_def]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- Quantitative $L^p$ stability estimate for the centered ball-indicator maximizer: under the
assumptions of `radialLevelMaximizer_isMaxOn`, $\lambda > 0$, and the radial slope lower bound
$F(r_1, a) \ge F(r_2, a) + \lambda(r_2 - r_1)$ for $0 < r_1 < r_2 < R$
($R = \mathrm{radialLevelBallRadius}\;n\;a\;p$), every $u \in \mathrm{radialConstraintSet}\;n\;a\;p$
satisfies
$\int_{\mathbb{R}^n} |u - w|^p \le \mathrm{radialStabilityConst}\;n\;p\;a \cdot
\sqrt{(\mathcal{F}(w) - \mathcal{F}(u)) / \lambda}$. -/
theorem hardyLittlewood_quantitative_stability {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t lam : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (ht : 0 < t)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    (hlam : 0 < lam)
    (hslope : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ < radialLevelBallRadius n a p →
      F r₁ a ≥ F r₂ a + lam * (r₂ - r₁))
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    ∫ x, |u x - radialLevelMaximizer n F a p t x| ^ p ∂volume ≤
      radialStabilityConst n p a *
        Real.sqrt
          ((radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) -
              radialEnergyFunctional n F p u) / lam) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let w := radialLevelMaximizer n F a p t
  let R := radialLevelBallRadius n a p
  let δ := radialEnergyFunctional n F p w - radialEnergyFunctional n F p u
  obtain ⟨hw_mem, hw_max⟩ := radialLevelMaximizer_isMaxOn ha hp ht hF hdom hvol hscale
  obtain ⟨hint_diff, hbound_two⟩ := integrable_and_bound_diff_rpow hp hu hw_mem
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (isMaxOn_iff.mp hw_max _ hu)
  rcases eq_or_lt_of_le hδ_nn with hδ0 | hδ_pos
  · have hu_max : IsMaxOn (radialEnergyFunctional n F p) (radialConstraintSet n a p) u := by
      refine isMaxOn_iff.mpr fun v hv ↦ ?_
      have hvw := isMaxOn_iff.mp hw_max v hv
      have huw : radialEnergyFunctional n F p w = radialEnergyFunctional n F p u := by
        dsimp only [δ] at hδ0; linarith
      dsimp only [w] at huw; linarith
    have hu_eq_w : u = w := radialLevelMaximizer_unique ha hp ht hF hdom hvol hscale hu hu_max
    rw [hu_eq_w]
    have hzero_int : (∫ x, |w x - w x| ^ p ∂volume) = 0 := by
      simp [sub_self, Real.zero_rpow hp_pos.ne']
    rw [hzero_int]
    exact mul_nonneg (radialStabilityConst_pos n p ha).le (Real.sqrt_nonneg _)
  · rcases le_or_gt (R / 2) (Real.sqrt (δ / (lam * R ^ (n - 1)))) with hlarge | hsmall
    · exact hbound_two.trans (stability_large_deficit ha hδ_pos hlam hlarge)
    · exact stability_small_deficit ha hp ht.le hF hdom hvol hscale hlam hslope hu hint_diff
        hδ_pos hsmall

/-- Quantitative $L^p$ stability corollary assuming the radial slope lower bound on an interval
$(0, R_1)$ with $\mathrm{radialLevelBallRadius}\;n\;a\;p \le R_1$. -/
theorem hardyLittlewood_quantitative_stability_of_Ioo {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t lam R₁ : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (ht : 0 < t)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    (hlam : 0 < lam) (hR₁ : radialLevelBallRadius n a p ≤ R₁)
    (hslope : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ < R₁ →
      F r₁ a ≥ F r₂ a + lam * (r₂ - r₁))
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    ∫ x, |u x - radialLevelMaximizer n F a p t x| ^ p ∂volume ≤
      radialStabilityConst n p a *
        Real.sqrt
          ((radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) -
              radialEnergyFunctional n F p u) / lam) :=
  hardyLittlewood_quantitative_stability ha hp ht hF hdom hvol hscale hlam
    (fun r₁ r₂ hr₁ hr₁₂ hr₂ ↦ hslope r₁ r₂ hr₁ hr₁₂ (hr₂.trans_le hR₁)) hu

/-! ### 4. Concrete intended-domain instantiations: exponential and NLS integrands -/

private lemma exp_neg_sub_ge {r₁ r₂ R k : ℝ} (hk : 0 < k) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) :
    Real.exp (-k * R) * (k * (r₂ - r₁)) ≤ Real.exp (-k * r₁) - Real.exp (-k * r₂) := by
  have hexp_eq : Real.exp (-k * r₁) = Real.exp (-k * r₂) * Real.exp (k * (r₂ - r₁)) := by
    rw [← Real.exp_add]
    congr 1; ring
  have h1 : Real.exp (-k * r₂) * (1 + k * (r₂ - r₁)) ≤ Real.exp (-k * r₁) := by
    rw [hexp_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (k * (r₂ - r₁))]
  have h2 : Real.exp (-k * R) ≤ Real.exp (-k * r₂) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (-k * R) * (k * (r₂ - r₁)) ≤ Real.exp (-k * r₂) * (k * (r₂ - r₁)) :=
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hk.le (sub_nonneg.mpr hr₁₂.le))
  linarith

/-- Joint intended-domain instantiation for `expIntegrand p` ($F(r, s) = e^{-r} s^p$) in every
dimension $n \ge 1$ and for all $a > 0$, $p \ge 1$: existence of $t > 0$ with $a^p |E| = 1$,
ball-indicator maximization, uniqueness (via `radialLevelMaximizer_unique_of_strictAntiOn`), and
quantitative $L^p$ stability with explicit slope constant $\lambda = e^{-R} a^p$. -/
theorem expIntegrand_maximizer_and_stability (n : ℕ) [NeZero n] {a p : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) :
    ∃ t > 0,
      a ^ p * volume.real (radialLevelSet n (expIntegrand p) a t) = 1 ∧
      radialLevelMaximizer n (expIntegrand p) a p t ∈ radialConstraintSet n a p ∧
      IsMaxOn (radialEnergyFunctional n (expIntegrand p) p) (radialConstraintSet n a p)
        (radialLevelMaximizer n (expIntegrand p) a p t) ∧
      (∀ u ∈ radialConstraintSet n a p,
        IsMaxOn (radialEnergyFunctional n (expIntegrand p) p) (radialConstraintSet n a p) u →
          u = radialLevelMaximizer n (expIntegrand p) a p t) ∧
      (∀ u ∈ radialConstraintSet n a p,
        ∫ x, |u x - radialLevelMaximizer n (expIntegrand p) a p t x| ^ p ∂volume ≤
          radialStabilityConst n p a *
            Real.sqrt
              ((radialEnergyFunctional n (expIntegrand p) p
                  (radialLevelMaximizer n (expIntegrand p) a p t) -
                radialEnergyFunctional n (expIntegrand p) p u) /
                (Real.exp (-radialLevelBallRadius n a p) * a ^ p))) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨t, ht_pos, ht_vol⟩ := exists_threshold_expIntegrand n ha p
  have hF := isDecreasingCaratheodory_expIntegrand hp0
  have hdom := hasRadialDomination_expIntegrand n hp0
  have hstrict := strictAntiOn_expIntegrand p ha
  have hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)),
      ∀ l ∈ Icc (0 : ℝ) 1, expIntegrand p r (l * a) ≤ l ^ p * expIntegrand p r a :=
    Eventually.of_forall fun r l hl ↦ (expIntegrand_scaling p r hl.1 ha.le).le
  obtain ⟨hw_mem, hw_max⟩ := radialLevelMaximizer_isMaxOn ha hp ht_pos hF hdom ht_vol hscale
  let R := radialLevelBallRadius n a p
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hlam_pos : 0 < Real.exp (-R) * a ^ p := mul_pos (Real.exp_pos _) hap_pos
  have hslope : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ < R →
      expIntegrand p r₁ a ≥ expIntegrand p r₂ a + (Real.exp (-R) * a ^ p) * (r₂ - r₁) := by
    intro r₁ r₂ _ hr₁₂ hr₂R
    simp only [expIntegrand_apply]
    have hexp := exp_neg_sub_ge (k := 1) zero_lt_one hr₁₂ hr₂R
    simp only [neg_one_mul, one_mul] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp hap_pos.le
    linarith
  refine ⟨t, ht_pos, ht_vol, hw_mem, hw_max,
    fun u hu hmax ↦
      radialLevelMaximizer_unique_of_strictAntiOn ha hp ht_pos hF hdom ht_vol hscale hstrict
        hu hmax,
    fun u hu ↦
      hardyLittlewood_quantitative_stability ha hp ht_pos hF hdom ht_vol hscale hlam_pos
        hslope hu⟩

/-- The nonlinear Schrödinger optical refraction integrand
$F(r, s) = p(r) s^2 + q(r) s^d$. -/
noncomputable def nlsIntegrand (pProf qProf : ℝ → ℝ) (d r s : ℝ) : ℝ :=
  pProf r * s ^ 2 + qProf r * s ^ d

lemma nlsIntegrand_def (pProf qProf : ℝ → ℝ) (d : ℝ) :
    nlsIntegrand pProf qProf d = fun r s ↦ pProf r * s ^ 2 + qProf r * s ^ d := by
  rfl

@[simp, grind =]
lemma nlsIntegrand_apply (pProf qProf : ℝ → ℝ) (d r s : ℝ) :
    nlsIntegrand pProf qProf d r s = pProf r * s ^ 2 + qProf r * s ^ d := by
  rfl

/-- For $d > 2$, the exponential nonlinear Schrödinger integrand
$F(r, s) = e^{-r} s^2 + e^{-2r} s^d$ satisfies `IsDecreasingCaratheodory`. -/
theorem isDecreasingCaratheodory_nlsIntegrand_exp {d : ℝ} (hd : 2 < d) :
    IsDecreasingCaratheodory
      (nlsIntegrand (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp (-2 * r)) d) := by
  have hd0 : 0 ≤ d := (zero_lt_two.trans hd).le
  rw [isDecreasingCaratheodory_iff]
  refine ⟨fun r _ s hs ↦ ?_, fun s hs r₁ _ r₂ _ hr ↦ ?_, Eventually.of_forall fun r ↦ ?_⟩
  · simp only [nlsIntegrand_apply]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg s))
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs d))
  · simp only [nlsIntegrand_apply]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hr)) (sq_nonneg s))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hs d))
  · exact (continuousOn_const.mul (continuousOn_id.pow 2)).add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hd0))

/-- For every dimension $n \in \mathbb{N}$ and $d > 2$, the exponential nonlinear Schrödinger
integrand $F(r, s) = e^{-r} s^2 + e^{-2r} s^d$ satisfies `HasRadialDomination n`. -/
theorem hasRadialDomination_nlsIntegrand_exp (n : ℕ) {d : ℝ} (hd : 2 < d) :
    HasRadialDomination n
      (nlsIntegrand (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp (-2 * r)) d) := by
  have hd0 : 0 ≤ d := (zero_lt_two.trans hd).le
  rw [hasRadialDomination_iff]
  refine ⟨fun r ↦ Real.exp (-r), fun s ↦ s ^ 2 + |s| ^ d, ?_, ?_,
    fun s ↦ add_nonneg (sq_nonneg s) (Real.rpow_nonneg (abs_nonneg s) d), ?_⟩
  · have hgamma := Real.GammaIntegral_convergent (s := ((n - 1 : ℕ) : ℝ) + 1) (by positivity)
    refine hgamma.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  · intro K hK
    have hcont : Continuous (fun s : ℝ ↦ s ^ 2 + |s| ^ d) :=
      (continuous_pow 2).add (continuous_abs.rpow_const fun _ ↦ Or.inr hd0)
    exact (hK.image hcont).bddAbove
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr s hs
    simp only [nlsIntegrand_apply]
    rw [abs_of_nonneg hs, mul_add]
    refine add_le_add le_rfl ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hr]))
      (Real.rpow_nonneg hs d)

/-- For $a > 0$ and any $d \in \mathbb{R}$, $r \mapsto e^{-r} a^2 + e^{-2r} a^d$ is strictly
antitone on $[0, \infty)$. -/
theorem strictAntiOn_nlsIntegrand_exp {d a : ℝ} (ha : 0 < a) :
    StrictAntiOn
      (fun r ↦ nlsIntegrand (fun r' ↦ Real.exp (-r')) (fun r' ↦ Real.exp (-2 * r')) d r a)
      (Ici 0) := by
  intro r₁ _ r₂ _ hr
  simp only [nlsIntegrand_apply]
  exact add_lt_add
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg hr)) (pow_pos ha 2))
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) (Real.rpow_pos_of_pos ha d))

/-- Subhomogeneous $L^2$-scaling bound $F(r, \lambda a) \le \lambda^2 F(r, a)$ on $\lambda \in
[0, 1]$ for the exponential nonlinear Schrödinger integrand when $d > 2$ and $a \ge 0$. -/
theorem nlsIntegrand_exp_scaling {d : ℝ} (hd : 2 < d) (r : ℝ) {l a : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) :
    nlsIntegrand (fun r' ↦ Real.exp (-r')) (fun r' ↦ Real.exp (-2 * r')) d r (l * a) ≤
      l ^ (2 : ℝ) *
        nlsIntegrand (fun r' ↦ Real.exp (-r')) (fun r' ↦ Real.exp (-2 * r')) d r a := by
  simp only [nlsIntegrand_apply]
  have hld : l ^ d ≤ l ^ (2 : ℝ) := by
    rcases eq_or_lt_of_le hl.1 with rfl | hl_pos
    · rw [Real.zero_rpow (zero_lt_two.trans hd).ne', Real.zero_rpow two_ne_zero]
    · exact Real.rpow_le_rpow_of_exponent_ge hl_pos hl.2 hd.le
  rw [mul_pow, Real.mul_rpow hl.1 ha, Real.rpow_two l]
  rw [Real.rpow_two l] at hld
  have h2 : Real.exp (-2 * r) * (l ^ d * a ^ d) ≤ Real.exp (-2 * r) * (l ^ 2 * a ^ d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hld (Real.rpow_nonneg ha d))
      (Real.exp_pos _).le
  linarith

/-- Existence of a positive level-set threshold $t > 0$ satisfying $a^2 |E| = 1$ for the
exponential nonlinear Schrödinger integrand when $n \ge 1$ and $a > 0$, proved via the
intermediate value theorem on the continuous strictly decreasing radial profile from $0$ to $\infty$
at the target level-ball radius. -/
theorem exists_threshold_nlsIntegrand_exp (n : ℕ) [NeZero n] (d : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ t > 0,
      a ^ (2 : ℝ) *
          volume.real
            (radialLevelSet n
              (nlsIntegrand (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp (-2 * r)) d) a t) =
        1 := by
  let F := nlsIntegrand (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp (-2 * r)) d
  let g : ℝ → ℝ := fun r ↦ F r a
  let R := radialLevelBallRadius n a 2
  have hR_pos : 0 < R := radialLevelBallRadius_pos ha 2
  have hg_cont : Continuous g := by
    dsimp only [g, F]
    simp_rw [nlsIntegrand_apply]
    exact ((Real.continuous_exp.comp continuous_neg).mul continuous_const).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hg_strict := strictAntiOn_nlsIntegrand_exp (d := d) ha
  have hgR_pos : 0 < g R := by
    dsimp only [g, F]
    rw [nlsIntegrand_apply]
    exact add_pos (mul_pos (Real.exp_pos _) (pow_pos ha 2))
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ha d))
  have hR1_mem : R + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
  have hmem_ivt : g R ∈ Icc (g (R + 1)) (g 0) :=
    ⟨(hg_strict hR_pos.le hR1_mem (by linarith)).le, (hg_strict le_rfl hR_pos.le hR_pos).le⟩
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ R + 1) hg_cont.continuousOn hmem_ivt
  have hr₀_eq_R : r₀ = R :=
    hg_strict.injOn hr₀_mem.1 hR_pos.le hr₀_eq
  refine ⟨g r₀, hr₀_eq ▸ hgR_pos, ?_⟩
  rw [hr₀_eq_R]
  have hset_eq : radialLevelSet n F a (g R) = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    ext x
    rw [mem_radialLevelSet_iff, Metric.mem_ball, dist_zero_right]
    exact hg_strict.lt_iff_gt hR_pos.le (norm_nonneg x)
  rw [hset_eq]
  exact a_rpow_mul_volume_real_ball_radialLevelBallRadius ha 2

/-- Joint intended-domain instantiation for the nonlinear Schrödinger refraction integrand
$F(r, s) = e^{-r} s^2 + e^{-2r} s^d$ ($d > 2$, $p = 2$) in every dimension $n \ge 1$ and for all
$a > 0$: simultaneously establishes `(H1)`, `(H2)`, strict radial antitonicity, $L^2$ scaling,
level-set threshold normalization $a^2 |E| = 1$, ball-indicator maximization and uniqueness, and
quantitative $L^2$ stability. -/
theorem nlsIntegrand_exp_maximizer_and_stability (n : ℕ) [NeZero n] {d a : ℝ}
    (hd : 2 < d) (ha : 0 < a) :
    let F := nlsIntegrand (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp (-2 * r)) d
    IsDecreasingCaratheodory F ∧
      HasRadialDomination n F ∧
      StrictAntiOn (fun r ↦ F r a) (Ici 0) ∧
      (∀ r : ℝ, ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ (2 : ℝ) * F r a) ∧
      ∃ t > 0, ∃ lam > 0,
        a ^ (2 : ℝ) * volume.real (radialLevelSet n F a t) = 1 ∧
        radialLevelMaximizer n F a 2 t ∈ radialConstraintSet n a 2 ∧
        IsMaxOn (radialEnergyFunctional n F 2) (radialConstraintSet n a 2)
          (radialLevelMaximizer n F a 2 t) ∧
        (∀ u ∈ radialConstraintSet n a 2,
          IsMaxOn (radialEnergyFunctional n F 2) (radialConstraintSet n a 2) u →
            u = radialLevelMaximizer n F a 2 t) ∧
        (∀ u ∈ radialConstraintSet n a 2,
          ∫ x, |u x - radialLevelMaximizer n F a 2 t x| ^ (2 : ℝ) ∂volume ≤
            radialStabilityConst n 2 a *
              Real.sqrt
                ((radialEnergyFunctional n F 2 (radialLevelMaximizer n F a 2 t) -
                    radialEnergyFunctional n F 2 u) / lam)) := by
  intro F
  have hF := isDecreasingCaratheodory_nlsIntegrand_exp hd
  have hdom := hasRadialDomination_nlsIntegrand_exp n hd
  have hstrict := strictAntiOn_nlsIntegrand_exp (d := d) ha
  have hscale_all : ∀ r : ℝ, ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ (2 : ℝ) * F r a :=
    fun r l hl ↦ nlsIntegrand_exp_scaling hd r hl ha.le
  have hscale_ae : ∀ᵐ r ∂(volume.restrict (Ici 0)),
      ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ (2 : ℝ) * F r a :=
    Eventually.of_forall hscale_all
  obtain ⟨t, ht_pos, ht_vol⟩ := exists_threshold_nlsIntegrand_exp n d ha
  have hp2 : (1 : ℝ) ≤ 2 := one_le_two
  obtain ⟨hw_mem, hw_max⟩ := radialLevelMaximizer_isMaxOn ha hp2 ht_pos hF hdom ht_vol hscale_ae
  let R := radialLevelBallRadius n a 2
  let lam := Real.exp (-R) * a ^ 2 + 2 * Real.exp (-2 * R) * a ^ d
  have hlam_pos : 0 < lam :=
    add_pos (mul_pos (Real.exp_pos _) (pow_pos ha 2))
      (mul_pos (mul_pos zero_lt_two (Real.exp_pos _)) (Real.rpow_pos_of_pos ha d))
  have hslope : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ < R →
      F r₁ a ≥ F r₂ a + lam * (r₂ - r₁) := by
    intro r₁ r₂ _ hr₁₂ hr₂R
    dsimp only [F, lam]
    simp only [nlsIntegrand_apply]
    have h1 := exp_neg_sub_ge (k := 1) zero_lt_one hr₁₂ hr₂R
    simp only [neg_one_mul, one_mul] at h1
    have h2 := exp_neg_sub_ge (k := 2) zero_lt_two hr₁₂ hr₂R
    have hm1 := mul_le_mul_of_nonneg_right h1 (pow_pos ha 2).le
    have hm2 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos ha d).le
    linarith
  exact ⟨hF, hdom, hstrict, hscale_all, t, ht_pos, lam, hlam_pos, ht_vol, hw_mem, hw_max,
    fun u hu hmax ↦
      radialLevelMaximizer_unique_of_strictAntiOn ha hp2 ht_pos hF hdom ht_vol hscale_ae hstrict
        hu hmax,
    fun u hu ↦
      hardyLittlewood_quantitative_stability ha hp2 ht_pos hF hdom ht_vol hscale_ae hlam_pos
        hslope hu⟩

end Papers.arxiv_0903_2826
