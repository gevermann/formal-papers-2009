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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Normed.Group.LocallyBounded

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Radially Decreasing Carathéodory Integrands, Constrained $L^p$ Energy, and Level-Set Balls

Core definitions, Carathéodory measurability and integrability theory, constrained
$L^p(\mathbb{R}^n)$ convexity, centered level-set ball geometry, and concrete exponential benchmark
witnesses for radially decreasing integral functionals under $L^\infty$ and $L^p$ constraints.

## Main declarations

All declarations live in `namespace Papers.arxiv_0903_2826`:

- `IsDecreasingCaratheodory`, `isDecreasingCaratheodory_def`, `isDecreasingCaratheodory_iff`,
  `IsDecreasingCaratheodory.nonneg`, `IsDecreasingCaratheodory.antitoneOn`,
  `IsDecreasingCaratheodory.ae_continuousOn`,
  `IsDecreasingCaratheodory.ae_map_zero_of_scaling_le`: nonnegativity, radial antitonicity, and
  a.e. fiber continuity of $F : \mathbb{R}^+ \times \mathbb{R}^+ \to \mathbb{R}^+$.
- `HasRadialDomination`, `hasRadialDomination_def`, `hasRadialDomination_iff`,
  `hasRadialDomination_iff_Ici`, `hasRadialDomination_iff_isLocallyBoundedOn`: product domination
  $F(r, s) \le \alpha(r)\beta(s)$ with $\alpha \in L^1((0, \infty), r^{n-1}\,dr)$ and locally
  bounded $\beta \ge 0$, bridged to `TauCeti.IsLocallyBoundedOn`.
- `radialConstraintSet`, `radialConstraintSet_def`, `mem_radialConstraintSet_iff`,
  `zero_mem_radialConstraintSet`, `integrable_rpow_of_mem_radialConstraintSet`,
  `eLpNorm_le_one_of_mem_radialConstraintSet`, `convex_radialConstraintSet`: the convex constraint
  set $X = \{u \in L^p(\mathbb{R}^n) : 0 \le u \le a \text{ a.e.},\ \int u^p \le 1\}$.
- `radialEnergyFunctional`, `radialEnergyFunctional_def`, `radialEnergyFunctional_eq_integral`,
  `radialEnergyFunctional_nonneg`: the radial energy functional
  $\mathcal{F}(u) = \int_{\mathbb{R}^n} F(\|x\|, u(x))\,dx$.
- `ae_norm_of_ae_restrict_Ici`, `aestronglyMeasurable_caratheodory_comp`,
  `integrable_caratheodory_comp`, `integrable_caratheodory_const`,
  `integrable_of_mem_radialConstraintSet`, `radialEnergyFunctional_nonneg_of_mem`: polar null-set
  transfer and dyadic step approximation for Carathéodory measurability and integrability.
- `radialLevelSet`, `radialLevelSet_def`, `mem_radialLevelSet_iff`, `radialLevelBallRadius`,
  `radialLevelBallRadius_def`, `radialLevelBallRadius_pos`,
  `a_rpow_mul_volume_real_ball_radialLevelBallRadius`, `measurableSet_radialLevelSet`,
  `volume_radialLevelSet_ne_top`, `ball_subset_radialLevelSet`,
  `radialLevelSet_subset_closedBall`, `ball_subset_radialLevelSet_subset_closedBall`,
  `radialLevelSet_ae_eq_ball`, `radialLevelMaximizer`, `radialLevelMaximizer_def`,
  `radialLevelMaximizer_eq_indicatorConstLp`, `radialLevelMaximizer_ae_eq`,
  `radialLevelMaximizer_ae_eq_indicator_ball`, `radialLevelMaximizer_mem_radialConstraintSet`,
  `radialEnergyFunctional_radialLevelMaximizer`,
  `radialEnergyFunctional_radialLevelMaximizer_eq_setIntegral_ball`: level-set ball sandwich
  $B(0, R) \subseteq E \subseteq \overline{B}(0, R)$ and candidate maximizer $w = a\,1_E$.
- `expIntegrand`, `expIntegrand_def`, `expIntegrand_apply`,
  `isDecreasingCaratheodory_expIntegrand`, `hasRadialDomination_expIntegrand`,
  `strictAntiOn_expIntegrand`, `expIntegrand_scaling`, `exists_threshold_expIntegrand`,
  `exists_joint_witness_expIntegrand`, `not_isDecreasingCaratheodory_mul`: concrete exponential
  non-vacuity witness $F(r, s) = e^{-r} s^p$ and negative witness $(r, s) \mapsto r s$.

## Source correspondence

Formalizes the standing hypotheses, constraint set, energy functional, measurability/integrability
remarks, and level-set ball geometry preceding and supporting Theorem 1 in H. Hajaiej,
`arXiv:0903.2826v1`:

- Hypothesis `(H1)` and domain $F : \mathbb{R}^+ \times \mathbb{R}^+ \to \mathbb{R}^+$:
  `Papers.arxiv_0903_2826.IsDecreasingCaratheodory`.
- Hypothesis `(H2)`: `Papers.arxiv_0903_2826.HasRadialDomination`,
  `Papers.arxiv_0903_2826.hasRadialDomination_iff_Ici`,
  `Papers.arxiv_0903_2826.hasRadialDomination_iff_isLocallyBoundedOn`.
- Constraint set $X \subseteq L^p(\mathbb{R}^n)$ and convexity:
  `Papers.arxiv_0903_2826.radialConstraintSet`,
  `Papers.arxiv_0903_2826.convex_radialConstraintSet`.
- Functional $\mathcal{F}(u) = \int_{\mathbb{R}^n} F(|x|, u(x))\,dx$ and measurability / finiteness
  under `(H1)` and `(H2)`: `Papers.arxiv_0903_2826.radialEnergyFunctional`,
  `Papers.arxiv_0903_2826.aestronglyMeasurable_caratheodory_comp`,
  `Papers.arxiv_0903_2826.integrable_of_mem_radialConstraintSet`,
  `Papers.arxiv_0903_2826.radialEnergyFunctional_nonneg_of_mem`.
- Level set $E = \{x \in \mathbb{R}^n : F(|x|, a) > t\}$ with $a^p |E| = 1$ and $w = a\,1_E$ in
  Theorem 1 and Eq. (2): `Papers.arxiv_0903_2826.radialLevelSet`,
  `Papers.arxiv_0903_2826.radialLevelBallRadius`,
  `Papers.arxiv_0903_2826.ball_subset_radialLevelSet_subset_closedBall`,
  `Papers.arxiv_0903_2826.radialLevelMaximizer`,
  `Papers.arxiv_0903_2826.radialLevelMaximizer_mem_radialConstraintSet`,
  `Papers.arxiv_0903_2826.radialEnergyFunctional_radialLevelMaximizer`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_0903_2826

/-! ### 1. Radially decreasing Carathéodory integrands -/

/-- An integrand $F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a radially decreasing
Carathéodory integrand on $[0, \infty) \times [0, \infty)$ if $F(r, s) \ge 0$ for $r, s \ge 0$,
$r \mapsto F(r, s)$ is antitone on $[0, \infty)$ for every $s \ge 0$, and $s \mapsto F(r, s)$ is
continuous on $[0, \infty)$ for Lebesgue-a.e. $r \in [0, \infty)$. -/
def IsDecreasingCaratheodory (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ r ≥ 0, ∀ s ≥ 0, 0 ≤ F r s) ∧
    (∀ s ≥ 0, AntitoneOn (fun r ↦ F r s) (Ici 0)) ∧
    (∀ᵐ r ∂(volume.restrict (Ici 0)), ContinuousOn (fun s ↦ F r s) (Ici 0))

lemma isDecreasingCaratheodory_def (F : ℝ → ℝ → ℝ) :
    IsDecreasingCaratheodory F =
      ((∀ r ≥ 0, ∀ s ≥ 0, 0 ≤ F r s) ∧
        (∀ s ≥ 0, AntitoneOn (fun r ↦ F r s) (Ici 0)) ∧
        (∀ᵐ r ∂(volume.restrict (Ici 0)), ContinuousOn (fun s ↦ F r s) (Ici 0))) := by rfl

@[simp, grind =]
lemma isDecreasingCaratheodory_iff {F : ℝ → ℝ → ℝ} :
    IsDecreasingCaratheodory F ↔
      (∀ r ≥ 0, ∀ s ≥ 0, 0 ≤ F r s) ∧
        (∀ s ≥ 0, AntitoneOn (fun r ↦ F r s) (Ici 0)) ∧
        (∀ᵐ r ∂(volume.restrict (Ici 0)), ContinuousOn (fun s ↦ F r s) (Ici 0)) := Iff.rfl

/-- Nonnegativity of a radially decreasing Carathéodory integrand on $[0, \infty) \times
[0, \infty)$. -/
theorem IsDecreasingCaratheodory.nonneg {F : ℝ → ℝ → ℝ} (hF : IsDecreasingCaratheodory F)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ F r s :=
  hF.1 r hr s hs

/-- Radial antitonicity of $r \mapsto F(r, s)$ on $[0, \infty)$ for every $s \ge 0$. -/
theorem IsDecreasingCaratheodory.antitoneOn {F : ℝ → ℝ → ℝ} (hF : IsDecreasingCaratheodory F)
    {s : ℝ} (hs : 0 ≤ s) : AntitoneOn (fun r ↦ F r s) (Ici 0) :=
  hF.2.1 s hs

/-- Almost-everywhere continuity of $s \mapsto F(r, s)$ on $[0, \infty)$ for $r \in [0, \infty)$. -/
theorem IsDecreasingCaratheodory.ae_continuousOn {F : ℝ → ℝ → ℝ} (hF : IsDecreasingCaratheodory F) :
    ∀ᵐ r ∂(volume.restrict (Ici 0)), ContinuousOn (fun s ↦ F r s) (Ici 0) :=
  hF.2.2

/-- If $F$ is a radially decreasing Carathéodory integrand satisfying the subhomogeneous scaling
bound $F(r, \lambda a) \le \lambda^p F(r, a)$ for $\lambda \in [0, 1]$ at a.e. $r \ge 0$ with
$p > 0$, then $F(r, 0) = 0$ for a.e. $r \in [0, \infty)$. -/
theorem IsDecreasingCaratheodory.ae_map_zero_of_scaling_le {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p : ℝ} (hp : 0 < p)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a) :
    ∀ᵐ r ∂(volume.restrict (Ici 0)), F r 0 = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ici, hscale] with r hr hsc
  have hle : F r 0 ≤ 0 := by
    have h0 := hsc 0 ⟨le_rfl, zero_le_one⟩
    simpa [Real.zero_rpow hp.ne'] using h0
  exact le_antisymm hle (hF.nonneg hr le_rfl)

/-! ### 2. Radial product domination -/

/-- Radial product domination in dimension $n$: there exist $\alpha : \mathbb{R} \to \mathbb{R}$
with $r \mapsto \alpha(r) r^{n - 1}$ integrable on $(0, \infty)$ and a locally bounded nonnegative
function $\beta : \mathbb{R} \to \mathbb{R}$ such that $F(r, s) \le \alpha(r)\beta(s)$ for
Lebesgue-a.e. $r \in [0, \infty)$ and every $s \ge 0$. -/
def HasRadialDomination (n : ℕ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ α β : ℝ → ℝ,
    IntegrableOn (fun r ↦ α r * r ^ (n - 1)) (Ioi 0) volume ∧
      (∀ K : Set ℝ, IsCompact K → BddAbove (β '' K)) ∧
      (∀ s : ℝ, 0 ≤ β s) ∧
      (∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ s ≥ 0, F r s ≤ α r * β s)

lemma hasRadialDomination_def (n : ℕ) (F : ℝ → ℝ → ℝ) :
    HasRadialDomination n F =
      (∃ α β : ℝ → ℝ,
        IntegrableOn (fun r ↦ α r * r ^ (n - 1)) (Ioi 0) volume ∧
          (∀ K : Set ℝ, IsCompact K → BddAbove (β '' K)) ∧
          (∀ s : ℝ, 0 ≤ β s) ∧
          (∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ s ≥ 0, F r s ≤ α r * β s)) := by rfl

@[simp, grind =]
lemma hasRadialDomination_iff {n : ℕ} {F : ℝ → ℝ → ℝ} :
    HasRadialDomination n F ↔
      ∃ α β : ℝ → ℝ,
        IntegrableOn (fun r ↦ α r * r ^ (n - 1)) (Ioi 0) volume ∧
          (∀ K : Set ℝ, IsCompact K → BddAbove (β '' K)) ∧
          (∀ s : ℝ, 0 ≤ β s) ∧
          (∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ s ≥ 0, F r s ≤ α r * β s) := Iff.rfl

/-- Equivalence between radial integrability of $\alpha(r) r^{n - 1}$ on $(0, \infty)$ and on
$[0, \infty)$ in `HasRadialDomination`. -/
theorem hasRadialDomination_iff_Ici {n : ℕ} {F : ℝ → ℝ → ℝ} :
    HasRadialDomination n F ↔
      ∃ α β : ℝ → ℝ,
        IntegrableOn (fun r ↦ α r * r ^ (n - 1)) (Ici 0) volume ∧
          (∀ K : Set ℝ, IsCompact K → BddAbove (β '' K)) ∧
          (∀ s : ℝ, 0 ≤ β s) ∧
          (∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ s ≥ 0, F r s ≤ α r * β s) := by
  refine exists_congr fun α ↦ exists_congr fun β ↦ and_congr_left fun _ ↦ ?_
  rw [IntegrableOn, IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici]

/-- Characterization of `HasRadialDomination` expressing compact-set boundedness of $\beta$ via
`TauCeti.IsLocallyBoundedOn`. -/
theorem hasRadialDomination_iff_isLocallyBoundedOn {n : ℕ} {F : ℝ → ℝ → ℝ} :
    HasRadialDomination n F ↔
      ∃ α β : ℝ → ℝ,
        IntegrableOn (fun r ↦ α r * r ^ (n - 1)) (Ioi 0) volume ∧
          TauCeti.IsLocallyBoundedOn (fun _ : Unit ↦ β) univ ∧
          (∀ s : ℝ, 0 ≤ β s) ∧
          (∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ s ≥ 0, F r s ≤ α r * β s) := by
  refine exists_congr fun α ↦ exists_congr fun β ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨hbdd, hnonneg, hdom⟩ ↦ ⟨?_, hnonneg, hdom⟩,
    fun ⟨hlb, hnonneg, hdom⟩ ↦ ⟨?_, hnonneg, hdom⟩⟩
  · rw [TauCeti.isLocallyBoundedOn_def]
    intro K _ hK
    obtain ⟨C, hC⟩ := hbdd K hK
    refine ⟨C, fun _ s hs ↦ ?_⟩
    rw [Real.norm_of_nonneg (hnonneg s)]
    exact hC (mem_image_of_mem β hs)
  · intro K hK
    obtain ⟨C, hC⟩ := TauCeti.isLocallyBoundedOn_def.mp hlb K (subset_univ K) hK
    refine ⟨C, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (le_abs_self (β s)).trans (Real.norm_eq_abs (β s) ▸ hC () s hs)

/-! ### 3. Constrained $L^p(\mathbb{R}^n)$ domain and convexity -/

/-- The constrained optimization domain
$X = \{u \in L^p(\mathbb{R}^n) : 0 \le u(x) \le a \text{ a.e. and } \int_{\mathbb{R}^n} u(x)^p\,dx
\le 1\}$. -/
def radialConstraintSet (n : ℕ) (a p : ℝ) :
    Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  {u | (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ a) ∧ ∫ x, (u x) ^ p ∂volume ≤ 1}

lemma radialConstraintSet_def (n : ℕ) (a p : ℝ) :
    radialConstraintSet n a p =
      {u | (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ a) ∧ ∫ x, (u x) ^ p ∂volume ≤ 1} := by rfl

@[simp, grind =]
lemma mem_radialConstraintSet_iff {n : ℕ} {a p : ℝ}
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    u ∈ radialConstraintSet n a p ↔
      (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ a) ∧ ∫ x, (u x) ^ p ∂volume ≤ 1 := Iff.rfl

/-- For $a \ge 0$ and $p > 0$, the zero element of $L^p(\mathbb{R}^n)$ belongs to
`radialConstraintSet n a p`. -/
theorem zero_mem_radialConstraintSet {n : ℕ} {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    (0 : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))) ∈
      radialConstraintSet n a p := by
  rw [mem_radialConstraintSet_iff]
  have hzero := Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))
  refine ⟨?_, ?_⟩
  · filter_upwards [hzero] with x hx
    rw [hx]
    simp [ha]
  · have hpow :
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((0 : Lp ℝ (ENNReal.ofReal p) volume) x) ^ p) =ᵐ[volume] 0 := by
      filter_upwards [hzero] with x hx
      rw [hx]
      simp [Real.zero_rpow hp.ne']
    rw [integral_congr_ae hpow]
    simp

/-- For $p > 0$ and any $u \in \mathrm{radialConstraintSet}\;n\;a\;p$, the function
$x \mapsto u(x)^p$ is Lebesgue integrable on $\mathbb{R}^n$. -/
theorem integrable_rpow_of_mem_radialConstraintSet {n : ℕ} {a p : ℝ} (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    Integrable (fun x ↦ (u x) ^ p) volume := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hint_norm : Integrable (fun x ↦ ‖u x‖ ^ (ENNReal.ofReal p).toReal) volume :=
    (Lp.memLp u).integrable_norm_rpow hp_ne_zero ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint_norm
  refine hint_norm.congr ?_
  filter_upwards [hu.1] with x hx
  rw [Real.norm_of_nonneg hx.1]

/-- For $p > 0$ and $u \in \mathrm{radialConstraintSet}\;n\;a\;p$, the $L^p$ seminorm satisfies
$\mathrm{eLpNorm}\;u\;(\mathrm{ENNReal.ofReal}\;p)\;\mathrm{volume} \le 1$. -/
theorem eLpNorm_le_one_of_mem_radialConstraintSet {n : ℕ} {a p : ℝ} (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ 1 := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp]
  rw [(Lp.memLp u).eLpNorm_eq_integral_rpow_norm hp_ne_zero ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have heq : (∫ x, ‖u x‖ ^ p ∂volume) = ∫ x, (u x) ^ p ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hu.1] with x hx
    rw [Real.norm_of_nonneg hx.1]
  rw [heq]
  have hint_nonneg : 0 ≤ ∫ x, (u x) ^ p ∂volume := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu.1] with x hx
    exact Real.rpow_nonneg hx.1 p
  have hrpow_le : (∫ x, (u x) ^ p ∂volume) ^ p⁻¹ ≤ 1 := by
    calc (∫ x, (u x) ^ p ∂volume) ^ p⁻¹
        ≤ (1 : ℝ) ^ p⁻¹ := Real.rpow_le_rpow hint_nonneg hu.2 (inv_nonneg.mpr hp.le)
      _ = 1 := Real.one_rpow p⁻¹
  simpa using ENNReal.ofReal_le_ofReal hrpow_le

/-- For $p \ge 1$, the constraint set `radialConstraintSet n a p` is convex in
$L^p(\mathbb{R}^n)$. -/
theorem convex_radialConstraintSet (n : ℕ) (a : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Convex ℝ (radialConstraintSet n a p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  intro u hu v hv c d hc hd hcd
  rw [mem_radialConstraintSet_iff]
  have hlin : ⇑(c • u + d • v) =ᵐ[volume] fun x ↦ c * u x + d * v x := by
    filter_upwards [Lp.coeFn_add (c • u) (d • v), Lp.coeFn_smul c u, Lp.coeFn_smul d v] with
      x hadd hcu hdv
    simp only [hadd, Pi.add_apply, hcu, hdv, Pi.smul_apply, smul_eq_mul]
  have hbounds : ∀ᵐ x ∂volume, 0 ≤ (c • u + d • v) x ∧ (c • u + d • v) x ≤ a := by
    filter_upwards [hlin, hu.1, hv.1] with x hx hux hvx
    rw [hx]
    refine ⟨add_nonneg (mul_nonneg hc hux.1) (mul_nonneg hd hvx.1), ?_⟩
    calc c * u x + d * v x
        ≤ c * a + d * a := add_le_add (mul_le_mul_of_nonneg_left hux.2 hc)
            (mul_le_mul_of_nonneg_left hvx.2 hd)
      _ = (c + d) * a := (add_mul c d a).symm
      _ = a := by rw [hcd, one_mul]
  refine ⟨hbounds, ?_⟩
  have hint_comb : Integrable (fun x ↦ ((c • u + d • v) x) ^ p) volume := by
    have hint_norm :=
      (Lp.memLp (c • u + d • v)).integrable_norm_rpow hp_ne_zero ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hint_norm
    refine hint_norm.congr ?_
    filter_upwards [hbounds] with x hx
    rw [Real.norm_of_nonneg hx.1]
  have hint_u := integrable_rpow_of_mem_radialConstraintSet hp_pos hu
  have hint_v := integrable_rpow_of_mem_radialConstraintSet hp_pos hv
  have hineq_ae :
      (fun x ↦ ((c • u + d • v) x) ^ p) ≤ᵐ[volume]
        fun x ↦ c * (u x) ^ p + d * (v x) ^ p := by
    filter_upwards [hlin, hu.1, hv.1] with x hx hux hvx
    rw [hx]
    exact (convexOn_rpow hp).2 hux.1 hvx.1 hc hd hcd
  calc ∫ x, ((c • u + d • v) x) ^ p ∂volume
      ≤ ∫ x, (c * (u x) ^ p + d * (v x) ^ p) ∂volume :=
        integral_mono_ae hint_comb ((hint_u.const_mul c).add (hint_v.const_mul d)) hineq_ae
    _ = c * (∫ x, (u x) ^ p ∂volume) + d * ∫ x, (v x) ^ p ∂volume := by
        rw [integral_add (hint_u.const_mul c) (hint_v.const_mul d),
          integral_const_mul, integral_const_mul]
    _ ≤ c * 1 + d * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu.2 hc) (mul_le_mul_of_nonneg_left hv.2 hd)
    _ = 1 := by linarith

/-! ### 4. Radial energy functional -/

/-- The radial energy functional $\mathcal{F}(u) = \int_{\mathbb{R}^n} F(\|x\|, u(x))\,dx$ on
$L^p(\mathbb{R}^n)$. -/
noncomputable def radialEnergyFunctional (n : ℕ) (F : ℝ → ℝ → ℝ) (p : ℝ)
    (u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  ∫ x, F ‖x‖ (u x) ∂volume

lemma radialEnergyFunctional_def (n : ℕ) (F : ℝ → ℝ → ℝ) (p : ℝ) :
    radialEnergyFunctional n F p = fun u ↦ ∫ x, F ‖x‖ (u x) ∂volume := by rfl

/-- Integral representation of `radialEnergyFunctional`. -/
lemma radialEnergyFunctional_eq_integral (n : ℕ) (F : ℝ → ℝ → ℝ) (p : ℝ)
    (u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    radialEnergyFunctional n F p u = ∫ x, F ‖x‖ (u x) ∂volume := by rfl

/-- Nonnegativity of `radialEnergyFunctional` whenever $F \ge 0$ on $[0, \infty) \times [0, \infty)$
and $u \ge 0$ a.e. -/
theorem radialEnergyFunctional_nonneg {n : ℕ} {F : ℝ → ℝ → ℝ} {p : ℝ}
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hF : ∀ r ≥ 0, ∀ s ≥ 0, 0 ≤ F r s) (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    0 ≤ radialEnergyFunctional n F p u := by
  rw [radialEnergyFunctional_eq_integral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu] with x hx
  exact hF ‖x‖ (norm_nonneg x) (u x) hx

/-! ### 5. Polar null-set transfer and Carathéodory measurability & integrability -/

private lemma nontrivial_euclideanSpace_of_neZero (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let i₀ : Fin n := ⟨0, hpos⟩
  refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have h1 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₀ = 0 := by simp [h]
  simp [EuclideanSpace.single] at h1

private lemma measurable_norm_comp_of_antitoneOn {n : ℕ} {g : ℝ → ℝ}
    (hg : AntitoneOn g (Ici 0)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) := by
  have hanti : Antitone (fun r : ℝ ↦ g (max 0 r)) := fun r₁ r₂ hr ↦
    hg (le_max_left 0 r₁) (le_max_left 0 r₂) (max_le_max_left 0 hr)
  have hcomp : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ g (max 0 ‖x‖)) :=
    hanti.measurable.comp continuous_norm.measurable
  convert hcomp using 1
  ext x
  rw [max_eq_right (norm_nonneg x)]

/-- In dimension $n \ge 1$, any predicate holding for Lebesgue-a.e. $r \in [0, \infty)$ holds for
$\|x\|$ at Lebesgue-a.e. $x \in \mathbb{R}^n$. -/
theorem ae_norm_of_ae_restrict_Ici {n : ℕ} [NeZero n] {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂(volume.restrict (Ici 0)), P r) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, P ‖x‖ := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  have hnull : volume ({r : ℝ | ¬ P r} ∩ Ici 0) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ici]
    exact mem_ae_iff.mp hP
  obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let B : Set (EuclideanSpace ℝ (Fin n)) := (fun x ↦ ‖x‖) ⁻¹' N
  have hB_meas : MeasurableSet B := hN_meas.preimage continuous_norm.measurable
  have hB_zero : volume B = 0 := by
    refine Measure.addHaar_eq_zero_of_ae_ray_notMem volume hB_meas (Eventually.of_forall fun ω ↦ ?_)
    refine measure_mono_null (fun t ht ↦ ?_) hN_zero
    have hnorm : ‖t • (ω : EuclideanSpace ℝ (Fin n))‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg ht.1.le]
    simpa [B, hnorm] using ht.2
  refine mem_ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hB_zero)
  exact hsub ⟨hx, norm_nonneg x⟩

/-- Carathéodory measurability via dyadic step approximation: if $F$ satisfies
`IsDecreasingCaratheodory`, $n \ge 1$, $a \ge 0$, and $u : \mathbb{R}^n \to \mathbb{R}$ is
a.e. measurable with $0 \le u(x) \le a$ a.e., then $x \mapsto F(\|x\|, u(x))$ is a.e. strongly
measurable on $\mathbb{R}^n$. -/
theorem aestronglyMeasurable_caratheodory_comp {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a : ℝ} (ha : 0 ≤ a)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_meas : AEMeasurable u volume)
    (hu_bounds : ∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ a) :
    AEStronglyMeasurable (fun x ↦ F ‖x‖ (u x)) volume := by
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ min a (max 0 (hu_meas.mk u x))
  have hu₀_meas : Measurable u₀ :=
    measurable_const.min (measurable_const.max hu_meas.measurable_mk)
  have hu₀_nonneg : ∀ x, 0 ≤ u₀ x := fun x ↦ le_min ha (le_max_left 0 _)
  have hu₀_le : ∀ x, u₀ x ≤ a := fun x ↦ min_le_left a _
  let step : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ (Nat.floor ((2 : ℝ) ^ k * u₀ x) : ℝ) / (2 : ℝ) ^ k
  have hstep_meas : ∀ k : ℕ, Measurable (fun x ↦ F ‖x‖ (step k x)) := fun k ↦ by
    let M : ℕ := Nat.floor ((2 : ℝ) ^ k * a) + 1
    have hsum_eq : (fun x ↦ F ‖x‖ (step k x)) = fun x ↦
        ∑ m ∈ Finset.range M,
          {y | Nat.floor ((2 : ℝ) ^ k * u₀ y) = m}.indicator
            (fun y ↦ F ‖y‖ ((m : ℝ) / (2 : ℝ) ^ k)) x := by
      ext x
      have hfloor_lt : Nat.floor ((2 : ℝ) ^ k * u₀ x) < M := by
        refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
        exact mul_le_mul_of_nonneg_left (hu₀_le x) (by positivity)
      rw [Finset.sum_eq_single (Nat.floor ((2 : ℝ) ^ k * u₀ x))]
      · rw [indicator_of_mem rfl]
      · intro m _ hm
        exact indicator_of_notMem hm.symm _
      · intro hnotMem
        exact False.elim (hnotMem (Finset.mem_range.mpr hfloor_lt))
    rw [hsum_eq]
    refine Finset.measurable_sum (Finset.range M) fun m _ ↦ ?_
    have hm_nonneg : 0 ≤ (m : ℝ) / (2 : ℝ) ^ k := by positivity
    have hF_m : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ F ‖y‖ ((m : ℝ) / (2 : ℝ) ^ k)) :=
      measurable_norm_comp_of_antitoneOn (hF.antitoneOn hm_nonneg)
    have hset_m : MeasurableSet {y | Nat.floor ((2 : ℝ) ^ k * u₀ y) = m} :=
      (measurableSet_singleton m).preimage
        ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp (measurable_const.mul hu₀_meas))
    exact hF_m.indicator hset_m
  have htendsto_step : ∀ x, Tendsto (fun k ↦ step k x) atTop (𝓝[Ici 0] (u₀ x)) := fun x ↦ by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, Eventually.of_forall fun k ↦ mem_Ici.mpr (by positivity)⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow_zero : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul_nonneg : 0 ≤ (2 : ℝ) ^ k * u₀ x := mul_nonneg h2pos.le (hu₀_nonneg x)
    have hle1 : step k x ≤ u₀ x := by
      dsimp only [step]
      exact (div_le_iff₀ h2pos).mpr (by simpa [mul_comm] using Nat.floor_le hmul_nonneg)
    have hle2 : u₀ x - (1 / 2 : ℝ) ^ k ≤ step k x := by
      dsimp only [step]
      have hlt : (2 : ℝ) ^ k * u₀ x < (Nat.floor ((2 : ℝ) ^ k * u₀ x) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiv : ((2 : ℝ) ^ k * u₀ x - 1) / (2 : ℝ) ^ k ≤
          (Nat.floor ((2 : ℝ) ^ k * u₀ x) : ℝ) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (by linarith) h2pos.le
      have hsplit : ((2 : ℝ) ^ k * u₀ x - 1) / (2 : ℝ) ^ k = u₀ x - (1 / 2 : ℝ) ^ k := by
        rw [sub_div, mul_div_cancel_left₀ (u₀ x) h2pos.ne', one_div_pow]
      linarith
    have hdist_step : dist (step k x) (u₀ x) ≤ (1 / 2 : ℝ) ^ k := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hK_k := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK_k
    exact lt_of_le_of_lt hdist_step hK_k
  have hae_cont : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      ContinuousOn (fun s ↦ F ‖x‖ s) (Ici 0) :=
    ae_norm_of_ae_restrict_Ici hF.ae_continuousOn
  have hae_tendsto : ∀ᵐ x ∂volume,
      Tendsto (fun k ↦ F ‖x‖ (step k x)) atTop (𝓝 (F ‖x‖ (u₀ x))) := by
    filter_upwards [hae_cont] with x hcont
    exact (hcont (u₀ x) (hu₀_nonneg x)).tendsto.comp (htendsto_step x)
  have hu₀_aem : AEStronglyMeasurable (fun x ↦ F ‖x‖ (u₀ x)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hstep_meas k).aestronglyMeasurable)
      hae_tendsto
  refine hu₀_aem.congr ?_
  filter_upwards [hu_meas.ae_eq_mk, hu_bounds] with x hmk hbd
  have heq : u₀ x = u x := by
    dsimp only [u₀]
    rw [← hmk, max_eq_right hbd.1, min_eq_right hbd.2]
  rw [heq]

/-- Under `IsDecreasingCaratheodory F` and `HasRadialDomination n F` ($n \ge 1$), for any $a \ge 0$
and any a.e. measurable $u : \mathbb{R}^n \to \mathbb{R}$ with $0 \le u(x) \le a$ a.e., the
composed function $x \mapsto F(\|x\|, u(x))$ is Lebesgue integrable on $\mathbb{R}^n$. -/
theorem integrable_caratheodory_comp {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F) {a : ℝ} (ha : 0 ≤ a)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_meas : AEMeasurable u volume)
    (hu_bounds : ∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ a) :
    Integrable (fun x ↦ F ‖x‖ (u x)) volume := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  obtain ⟨α, β, hα_int, hβ_bdd, hβ_nonneg, hdom_ae⟩ := hdom
  obtain ⟨M, hM⟩ := hβ_bdd (Icc 0 a) isCompact_Icc
  have hα_norm_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ α ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
    refine hα_int.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, mul_comm]
  have hbound_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖α ‖x‖‖ * M) volume :=
    hα_norm_int.norm.mul_const M
  refine hbound_int.mono' (aestronglyMeasurable_caratheodory_comp hF ha hu_meas hu_bounds) ?_
  filter_upwards [ae_norm_of_ae_restrict_Ici hdom_ae, hu_bounds] with x hx_dom hx_bd
  rw [Real.norm_of_nonneg (hF.nonneg (norm_nonneg x) hx_bd.1)]
  calc F ‖x‖ (u x)
      ≤ α ‖x‖ * β (u x) := hx_dom (u x) hx_bd.1
    _ ≤ ‖α ‖x‖‖ * β (u x) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)
          (hβ_nonneg (u x))
    _ ≤ ‖α ‖x‖‖ * M :=
        mul_le_mul_of_nonneg_left (hM (mem_image_of_mem β ⟨hx_bd.1, hx_bd.2⟩)) (norm_nonneg _)

/-- Under `IsDecreasingCaratheodory F` and `HasRadialDomination n F` ($n \ge 1$), for every
constant fiber value $s \ge 0$, $x \mapsto F(\|x\|, s)$ is Lebesgue integrable on
$\mathbb{R}^n$. -/
theorem integrable_caratheodory_const {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ F ‖x‖ s) volume :=
  integrable_caratheodory_comp hF hdom hs aemeasurable_const
    (Eventually.of_forall fun _ ↦ ⟨hs, le_rfl⟩)

/-- For $n \ge 1$, every $u \in \mathrm{radialConstraintSet}\;n\;a\;p$ makes
$x \mapsto F(\|x\|, u(x))$ Lebesgue integrable on $\mathbb{R}^n$ under `IsDecreasingCaratheodory F`
and `HasRadialDomination n F`. -/
theorem integrable_of_mem_radialConstraintSet {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F) {a p : ℝ}
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    Integrable (fun x ↦ F ‖x‖ (u x)) volume := by
  obtain ⟨x₀, hx₀⟩ := hu.1.exists
  exact integrable_caratheodory_comp hF hdom (hx₀.1.trans hx₀.2)
    (Lp.aestronglyMeasurable u).aemeasurable hu.1

/-- Nonnegativity of `radialEnergyFunctional` on `radialConstraintSet n a p` for any radially
decreasing Carathéodory integrand $F$. -/
theorem radialEnergyFunctional_nonneg_of_mem {n : ℕ} {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p : ℝ}
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    0 ≤ radialEnergyFunctional n F p u :=
  radialEnergyFunctional_nonneg (fun _ hr _ hs ↦ hF.nonneg hr hs) (hu.1.mono fun _ hx ↦ hx.1)

/-! ### 6. Level-set ball geometry and candidate ball-indicator maximizer -/

/-- The strict superlevel set $E = \{x \in \mathbb{R}^n : F(\|x\|, a) > t\}$. -/
def radialLevelSet (n : ℕ) (F : ℝ → ℝ → ℝ) (a t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | t < F ‖x‖ a}

lemma radialLevelSet_def (n : ℕ) (F : ℝ → ℝ → ℝ) (a t : ℝ) :
    radialLevelSet n F a t = {x | t < F ‖x‖ a} := by rfl

@[simp, grind =]
lemma mem_radialLevelSet_iff {n : ℕ} {F : ℝ → ℝ → ℝ} {a t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ radialLevelSet n F a t ↔ t < F ‖x‖ a := Iff.rfl

/-- Radius $R = (a^p |B(0, 1)|)^{-1/n}$ of the centered Euclidean ball $B(0, R) \subseteq
\mathbb{R}^n$ satisfying $a^p |B(0, R)| = 1$. -/
noncomputable def radialLevelBallRadius (n : ℕ) (a p : ℝ) : ℝ :=
  (a ^ p * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (-(1 / (n : ℝ)))

lemma radialLevelBallRadius_def (n : ℕ) (a p : ℝ) :
    radialLevelBallRadius n a p =
      (a ^ p * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (-(1 / (n : ℝ))) := by
  rfl

/-- Strict positivity of `radialLevelBallRadius n a p` whenever $a > 0$. -/
theorem radialLevelBallRadius_pos {n : ℕ} {a : ℝ} (ha : 0 < a) (p : ℝ) :
    0 < radialLevelBallRadius n a p := by
  have h1_pos := Metric.measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos ha p) h1_pos) _

private lemma measureReal_ball_eq_pow_mul_unitBall {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.addHaar_real_ball_center volume x₀ r, Measure.real,
    Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), Measure.real]

/-- Volume normalization $a^p |B(0, R)| = 1$ for $R = \mathrm{radialLevelBallRadius}\;n\;a\;p$
when $n \ge 1$ and $a > 0$. -/
theorem a_rpow_mul_volume_real_ball_radialLevelBallRadius {n : ℕ} [NeZero n] {a : ℝ}
    (ha : 0 < a) (p : ℝ) :
    a ^ p * volume.real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p)) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1_pos := Metric.measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hprod_pos : 0 < a ^ p * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    mul_pos hap_pos h1_pos
  rw [measureReal_ball_eq_pow_mul_unitBall 0 (radialLevelBallRadius_pos ha p),
    radialLevelBallRadius_def, ← Real.rpow_natCast _ n, ← Real.rpow_mul hprod_pos.le,
    neg_mul, one_div_mul_cancel hn_ne, Real.rpow_neg_one]
  field_simp [hap_pos.ne', h1_pos.ne']

/-- Measurability of `radialLevelSet n F a t` whenever $r \mapsto F(r, a)$ is antitone on
$[0, \infty)$. -/
theorem measurableSet_radialLevelSet (n : ℕ) {F : ℝ → ℝ → ℝ} {a : ℝ}
    (hF : AntitoneOn (fun r ↦ F r a) (Ici 0)) (t : ℝ) :
    MeasurableSet (radialLevelSet n F a t) :=
  measurableSet_Ioi.preimage (measurable_norm_comp_of_antitoneOn hF)

/-- Any `radialLevelSet n F a t` satisfying $a^p |E| = 1$ has finite Lebesgue measure. -/
theorem volume_radialLevelSet_ne_top {n : ℕ} {F : ℝ → ℝ → ℝ} {a p t : ℝ}
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    volume (radialLevelSet n F a t) ≠ ⊤ := by
  intro htop
  simp [Measure.real, htop] at hvol

private lemma volume_real_radialLevelSet_eq_ball {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p t : ℝ} (ha : 0 < a) (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    volume.real (radialLevelSet n F a t) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p)) := by
  have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha p).ne'
  have hball := a_rpow_mul_volume_real_ball_radialLevelBallRadius (n := n) ha p
  exact mul_left_cancel₀ hap_ne (hvol.trans hball.symm)

/-- Inner ball inclusion $B(0, R) \subseteq \mathrm{radialLevelSet}\;n\;F\;a\;t$ for
$R = \mathrm{radialLevelBallRadius}\;n\;a\;p$ when $n \ge 1$, $F$ is radially decreasing
Carathéodory, $a > 0$, and $a^p |E| = 1$. -/
theorem ball_subset_radialLevelSet {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p) ⊆
      radialLevelSet n F a t := by
  let R := radialLevelBallRadius n a p
  have hR_pos : 0 < R := radialLevelBallRadius_pos ha p
  have hveq := volume_real_radialLevelSet_eq_ball ha hvol
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  by_contra hx_not
  rw [mem_radialLevelSet_iff, not_lt] at hx_not
  have hsub : radialLevelSet n F a t ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖ := by
    intro y hy
    rw [mem_radialLevelSet_iff] at hy
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hy_ge
    rw [not_lt] at hy_ge
    have hle := hF.antitoneOn ha.le (norm_nonneg x) (norm_nonneg y) hy_ge
    linarith
  have hmeas_le : volume.real (radialLevelSet n F a t) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖) :=
    measureReal_mono hsub measure_ball_lt_top.ne
  have h1_pos := Metric.measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hnorm_pos
  · rw [← h0, Metric.ball_zero, measureReal_empty, hveq,
      measureReal_ball_eq_pow_mul_unitBall 0 hR_pos] at hmeas_le
    linarith [mul_pos (pow_pos hR_pos n) h1_pos]
  · rw [hveq, measureReal_ball_eq_pow_mul_unitBall 0 hR_pos,
      measureReal_ball_eq_pow_mul_unitBall 0 hnorm_pos] at hmeas_le
    have hpow_lt : ‖x‖ ^ n < R ^ n := pow_lt_pow_left₀ hx (norm_nonneg x) (NeZero.ne n)
    linarith [mul_lt_mul_of_pos_right hpow_lt h1_pos]

/-- Outer closed-ball inclusion $\mathrm{radialLevelSet}\;n\;F\;a\;t \subseteq \overline{B}(0, R)$
for $R = \mathrm{radialLevelBallRadius}\;n\;a\;p$ when $n \ge 1$, $F$ is radially decreasing
Carathéodory, $a > 0$, and $a^p |E| = 1$. -/
theorem radialLevelSet_subset_closedBall {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    radialLevelSet n F a t ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p) := by
  let R := radialLevelBallRadius n a p
  have hR_pos : 0 < R := radialLevelBallRadius_pos ha p
  have hveq := volume_real_radialLevelSet_eq_ball ha hvol
  have hfin := volume_radialLevelSet_ne_top hvol
  intro x hx
  rw [mem_radialLevelSet_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hx_gt
  rw [not_le] at hx_gt
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖ ⊆ radialLevelSet n F a t := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [mem_radialLevelSet_iff]
    exact lt_of_lt_of_le hx (hF.antitoneOn ha.le (norm_nonneg y) (norm_nonneg x) hy.le)
  have hmeas_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖) ≤
      volume.real (radialLevelSet n F a t) :=
    measureReal_mono hsub hfin
  have h1_pos := Metric.measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  rw [hveq, measureReal_ball_eq_pow_mul_unitBall 0 (hR_pos.trans hx_gt),
    measureReal_ball_eq_pow_mul_unitBall 0 hR_pos] at hmeas_le
  have hpow_lt : R ^ n < ‖x‖ ^ n := pow_lt_pow_left₀ hx_gt hR_pos.le (NeZero.ne n)
  linarith [mul_lt_mul_of_pos_right hpow_lt h1_pos]

/-- Almost-everywhere ball identification $\mathrm{radialLevelSet}\;n\;F\;a\;t =^{\mathrm{ae}}
B(0, R)$ for $R = \mathrm{radialLevelBallRadius}\;n\;a\;p$. -/
theorem radialLevelSet_ae_eq_ball {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    radialLevelSet n F a t =ᵐ[volume]
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p) := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  have hsub₁ := ball_subset_radialLevelSet hF ha hvol
  have hsub₂ := radialLevelSet_subset_closedBall hF ha hvol
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_)
      (Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin n))
        (radialLevelBallRadius n a p))
    have hcb := hsub₂ hx.1
    rw [Metric.mem_closedBall, dist_zero_right] at hcb
    have hnb : ¬ ‖x‖ < radialLevelBallRadius n a p := by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2
    rw [Metric.mem_sphere, dist_zero_right]
    exact le_antisymm hcb (not_lt.mp hnb)
  · rw [sdiff_eq_empty.mpr hsub₁, measure_empty]

/-- Complete level-set ball characterization for $E = \mathrm{radialLevelSet}\;n\;F\;a\;t$ with
$a^p |E| = 1$ and $R = \mathrm{radialLevelBallRadius}\;n\;a\;p$: $B(0, R) \subseteq E \subseteq
\overline{B}(0, R)$, $\mathrm{vol}(E) < \infty$, $E =^{\mathrm{ae}} B(0, R)$, and
$|E| = |B(0, R)|$. -/
theorem ball_subset_radialLevelSet_subset_closedBall {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p) ⊆
        radialLevelSet n F a t ∧
      radialLevelSet n F a t ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p) ∧
      volume (radialLevelSet n F a t) ≠ ⊤ ∧
      (radialLevelSet n F a t =ᵐ[volume]
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p)) ∧
      volume.real (radialLevelSet n F a t) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p)) :=
  ⟨ball_subset_radialLevelSet hF ha hvol, radialLevelSet_subset_closedBall hF ha hvol,
    volume_radialLevelSet_ne_top hvol, radialLevelSet_ae_eq_ball hF ha hvol,
    volume_real_radialLevelSet_eq_ball ha hvol⟩

/-- The candidate ball-indicator maximizer $w = a\,1_E \in L^p(\mathbb{R}^n)$ associated with
$E = \mathrm{radialLevelSet}\;n\;F\;a\;t$ (totalized to $0$ when $E$ is either non-measurable or of
infinite measure). -/
noncomputable def radialLevelMaximizer (n : ℕ) (F : ℝ → ℝ → ℝ) (a p t : ℝ) :
    Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact if h : MeasurableSet (radialLevelSet n F a t) ∧ volume (radialLevelSet n F a t) ≠ ⊤ then
    indicatorConstLp (ENNReal.ofReal p) h.1 h.2 a
  else
    0

lemma radialLevelMaximizer_def (n : ℕ) (F : ℝ → ℝ → ℝ) (a p t : ℝ) :
    radialLevelMaximizer n F a p t = by
      classical
      exact if h : MeasurableSet (radialLevelSet n F a t) ∧
          volume (radialLevelSet n F a t) ≠ ⊤ then
        indicatorConstLp (ENNReal.ofReal p) h.1 h.2 a
      else
        0 := by rfl

/-- When $E = \mathrm{radialLevelSet}\;n\;F\;a\;t$ is measurable of finite volume,
`radialLevelMaximizer n F a p t` equals `indicatorConstLp (ENNReal.ofReal p) hmeas hfin a`. -/
theorem radialLevelMaximizer_eq_indicatorConstLp {n : ℕ} {F : ℝ → ℝ → ℝ} {a p t : ℝ}
    (hmeas : MeasurableSet (radialLevelSet n F a t))
    (hfin : volume (radialLevelSet n F a t) ≠ ⊤) :
    radialLevelMaximizer n F a p t = indicatorConstLp (ENNReal.ofReal p) hmeas hfin a := by
  classical
  have hcond : MeasurableSet (radialLevelSet n F a t) ∧ volume (radialLevelSet n F a t) ≠ ⊤ :=
    ⟨hmeas, hfin⟩
  simp [radialLevelMaximizer_def, hcond]

/-- Almost-everywhere identification of `radialLevelMaximizer n F a p t` with the level-set
indicator $a\,1_E$ when $F$ is radially decreasing Carathéodory, $a > 0$, and $a^p |E| = 1$. -/
theorem radialLevelMaximizer_ae_eq {n : ℕ} {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    ⇑(radialLevelMaximizer n F a p t) =ᵐ[volume]
      (radialLevelSet n F a t).indicator (fun _ ↦ a) := by
  have hmeas := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  have hfin := volume_radialLevelSet_ne_top hvol
  rw [radialLevelMaximizer_eq_indicatorConstLp hmeas hfin]
  exact indicatorConstLp_coeFn

/-- Almost-everywhere identification of `radialLevelMaximizer n F a p t` with the centered ball
indicator $a\,1_{B(0, R)}$ when $n \ge 1$, $F$ is radially decreasing Carathéodory, $a > 0$, and
$a^p |E| = 1$. -/
theorem radialLevelMaximizer_ae_eq_indicator_ball {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    ⇑(radialLevelMaximizer n F a p t) =ᵐ[volume]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p)).indicator
        (fun _ ↦ a) :=
  (radialLevelMaximizer_ae_eq hF ha hvol).trans
    (indicator_ae_eq_of_ae_eq_set (radialLevelSet_ae_eq_ball hF ha hvol))

/-- Membership $w \in \mathrm{radialConstraintSet}\;n\;a\;p$ for
$w = \mathrm{radialLevelMaximizer}\;n\;F\;a\;p\;t$ when $F$ is radially decreasing Carathéodory,
$a > 0$, $p > 0$, and $a^p |E| = 1$. -/
theorem radialLevelMaximizer_mem_radialConstraintSet {n : ℕ} {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1) :
    radialLevelMaximizer n F a p t ∈ radialConstraintSet n a p := by
  rw [mem_radialConstraintSet_iff]
  have hae := radialLevelMaximizer_ae_eq hF ha hvol
  have hmeas := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with x hx
    rw [hx]
    by_cases hxE : x ∈ radialLevelSet n F a t <;> simp [hxE, ha.le]
  · have hpow_ae :
        (fun x ↦ (radialLevelMaximizer n F a p t x) ^ p) =ᵐ[volume]
          (radialLevelSet n F a t).indicator (fun _ ↦ a ^ p) := by
      filter_upwards [hae] with x hx
      rw [hx]
      by_cases hxE : x ∈ radialLevelSet n F a t
      · simp [hxE]
      · simp [hxE, Real.zero_rpow hp.ne']
    rw [integral_congr_ae hpow_ae, integral_indicator hmeas, setIntegral_const, smul_eq_mul,
      mul_comm, hvol]

/-- Evaluation of the radial energy functional on `radialLevelMaximizer` as a set integral over
`radialLevelSet n F a t` when $F(r, 0) = 0$ for a.e. $r \ge 0$. -/
theorem radialEnergyFunctional_radialLevelMaximizer {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hF0 : ∀ᵐ r ∂(volume.restrict (Ici 0)), F r 0 = 0) :
    radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) =
      ∫ x in radialLevelSet n F a t, F ‖x‖ a ∂volume := by
  have hmeas := measurableSet_radialLevelSet n (hF.antitoneOn ha.le) t
  rw [radialEnergyFunctional_eq_integral, ← integral_indicator hmeas]
  refine integral_congr_ae ?_
  filter_upwards [radialLevelMaximizer_ae_eq hF ha hvol, ae_norm_of_ae_restrict_Ici hF0] with
    x hx hx0
  rw [hx]
  by_cases hxE : x ∈ radialLevelSet n F a t
  · simp [hxE]
  · simp [hxE, hx0]

/-- Evaluation of the radial energy functional on `radialLevelMaximizer` as a set integral over the
centered ball $B(0, R)$ ($R = \mathrm{radialLevelBallRadius}\;n\;a\;p$) when $F(r, 0) = 0$ for
a.e. $r \ge 0$. -/
theorem radialEnergyFunctional_radialLevelMaximizer_eq_setIntegral_ball {n : ℕ} [NeZero n]
    {F : ℝ → ℝ → ℝ} (hF : IsDecreasingCaratheodory F) {a p t : ℝ} (ha : 0 < a)
    (hvol : a ^ p * volume.real (radialLevelSet n F a t) = 1)
    (hF0 : ∀ᵐ r ∂(volume.restrict (Ici 0)), F r 0 = 0) :
    radialEnergyFunctional n F p (radialLevelMaximizer n F a p t) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (radialLevelBallRadius n a p),
        F ‖x‖ a ∂volume := by
  rw [radialEnergyFunctional_radialLevelMaximizer hF ha hvol hF0]
  exact setIntegral_congr_set (radialLevelSet_ae_eq_ball hF ha hvol)

/-! ### 7. Concrete exponential non-vacuity and negative witnesses -/

/-- Canonical exponential-power integrand $F(r, s) = e^{-r} s^p$. -/
noncomputable def expIntegrand (p r s : ℝ) : ℝ :=
  Real.exp (-r) * s ^ p

lemma expIntegrand_def (p : ℝ) :
    expIntegrand p = fun r s ↦ Real.exp (-r) * s ^ p := by rfl

@[simp, grind =]
lemma expIntegrand_apply (p r s : ℝ) :
    expIntegrand p r s = Real.exp (-r) * s ^ p := by rfl

/-- For $p \ge 0$, `expIntegrand p` satisfies `IsDecreasingCaratheodory`. -/
theorem isDecreasingCaratheodory_expIntegrand {p : ℝ} (hp : 0 ≤ p) :
    IsDecreasingCaratheodory (expIntegrand p) := by
  refine ⟨fun r _ s hs ↦ mul_nonneg (Real.exp_pos (-r)).le (Real.rpow_nonneg hs p),
    fun s hs r₁ _ r₂ _ hr ↦ ?_, Eventually.of_forall fun r ↦ ?_⟩
  · simp only [expIntegrand_apply]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hr)) (Real.rpow_nonneg hs p)
  · exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp)

/-- For every dimension $n \in \mathbb{N}$ and $p \ge 0$, `expIntegrand p` satisfies
`HasRadialDomination n`. -/
theorem hasRadialDomination_expIntegrand (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    HasRadialDomination n (expIntegrand p) := by
  refine ⟨fun r ↦ Real.exp (-r), fun s ↦ |s| ^ p, ?_, ?_,
    fun s ↦ Real.rpow_nonneg (abs_nonneg s) p, Eventually.of_forall fun r s hs ↦ ?_⟩
  · have hgamma := Real.GammaIntegral_convergent (s := ((n - 1 : ℕ) : ℝ) + 1) (by positivity)
    refine hgamma.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  · intro K hK
    have hcont : Continuous (fun s : ℝ ↦ |s| ^ p) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp
    exact (hK.image hcont).bddAbove
  · simp [expIntegrand_apply, abs_of_nonneg hs]

/-- For $a > 0$ and any $p \in \mathbb{R}$, $r \mapsto \mathrm{expIntegrand}\;p\;r\;a$ is strictly
antitone on $[0, \infty)$. -/
theorem strictAntiOn_expIntegrand (p : ℝ) {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun r ↦ expIntegrand p r a) (Ici 0) := by
  intro r₁ _ r₂ _ hr
  simp only [expIntegrand_apply]
  exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg hr)) (Real.rpow_pos_of_pos ha p)

/-- Homogeneous power scaling identity $\mathrm{expIntegrand}\;p\;r\;(\lambda a) = \lambda^p\,
\mathrm{expIntegrand}\;p\;r\;a$ for $\lambda, a \ge 0$. -/
theorem expIntegrand_scaling (p r : ℝ) {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) :
    expIntegrand p r (l * a) = l ^ p * expIntegrand p r a := by
  simp only [expIntegrand_apply, Real.mul_rpow hl ha]
  ring

/-- For $n \ge 1$, $a > 0$, and any $p \in \mathbb{R}$, there exists a positive threshold $t > 0$
such that $a^p |\mathrm{radialLevelSet}\;n\;(\mathrm{expIntegrand}\;p)\;a\;t| = 1$. -/
theorem exists_threshold_expIntegrand (n : ℕ) [NeZero n] {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ∃ t > 0, a ^ p * volume.real (radialLevelSet n (expIntegrand p) a t) = 1 := by
  let R := radialLevelBallRadius n a p
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  refine ⟨Real.exp (-R) * a ^ p, mul_pos (Real.exp_pos (-R)) hap_pos, ?_⟩
  have hset_eq :
      radialLevelSet n (expIntegrand p) a (Real.exp (-R) * a ^ p) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    ext x
    rw [mem_radialLevelSet_iff, expIntegrand_apply, mul_lt_mul_iff_left₀ hap_pos,
      Real.exp_lt_exp, neg_lt_neg_iff, Metric.mem_ball, dist_zero_right]
  rw [hset_eq]
  exact a_rpow_mul_volume_real_ball_radialLevelBallRadius ha p

/-- Joint intended-domain inhabitation witness: for every $n \ge 1$, $a > 0$, and $p \ge 1$,
`expIntegrand p` simultaneously satisfies `IsDecreasingCaratheodory`, `HasRadialDomination n`,
strict radial antitonicity at $a$, homogeneous scaling on $[0, 1]$, and level-set volume
normalization $a^p |E| = 1$ for some $t > 0$. -/
theorem exists_joint_witness_expIntegrand (n : ℕ) [NeZero n] {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    ∃ t > 0,
      IsDecreasingCaratheodory (expIntegrand p) ∧
        HasRadialDomination n (expIntegrand p) ∧
        StrictAntiOn (fun r ↦ expIntegrand p r a) (Ici 0) ∧
        (∀ r : ℝ, ∀ l ∈ Icc (0 : ℝ) 1,
          expIntegrand p r (l * a) ≤ l ^ p * expIntegrand p r a) ∧
        a ^ p * volume.real (radialLevelSet n (expIntegrand p) a t) = 1 := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨t, ht_pos, ht_vol⟩ := exists_threshold_expIntegrand n ha p
  exact ⟨t, ht_pos, isDecreasingCaratheodory_expIntegrand hp0,
    hasRadialDomination_expIntegrand n hp0, strictAntiOn_expIntegrand p ha,
    fun r l hl ↦ (expIntegrand_scaling p r hl.1 ha.le).le, ht_vol⟩

/-- Negative benchmark witness: $(r, s) \mapsto r s$ fails `IsDecreasingCaratheodory` because it is
strictly increasing rather than antitone in $r$ for $s > 0$. -/
theorem not_isDecreasingCaratheodory_mul :
    ¬ IsDecreasingCaratheodory (fun r s : ℝ ↦ r * s) := by
  intro hF
  have hle := hF.antitoneOn zero_le_one (le_rfl : (0 : ℝ) ∈ Ici 0)
    (zero_le_one : (1 : ℝ) ∈ Ici 0) zero_le_one
  linarith

end Papers.arxiv_0903_2826
