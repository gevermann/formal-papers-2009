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

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_0903_2826.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Star-Shaped Radial Rearrangement and One-Dimensional Ray Mass Transport

Step 1 of the mass-transportation argument for radially decreasing constrained optimization
functionals: ray mass, star-shaped radius $\kappa(\nu)$, star-shaped indicator rearrangement
$v = a\,1_G$, explicit one-dimensional monotone ray transport $T_\nu$, the energy monotonicity
inequality $\mathcal{F}(u) \le \mathcal{F}(v)$, and the equality characterization $u = v$ under
strict radial antitonicity.

## Main declarations

All declarations live in `namespace Papers.arxiv_0903_2826`:

- `rayMass`, `rayMass_def`, `rayMass_nonneg`, `measurable_rayMass`,
  `integral_rpow_eq_integral_toSphere_rayMass`: ray integral
  $\int_0^\infty u(r\nu)^p r^{n-1}\,dr$ and polar decomposition.
- `starRadius`, `starRadius_def`, `starRadius_nonneg`, `measurable_starRadius`,
  `starRadius_pow_div`: star-shaped radius
  $\kappa(\nu) = (\frac{n}{a^p} \int_0^\infty u(r\nu)^p r^{n-1}\,dr)^{1/n}$.
- `unitDirection`, `starSet`, `starSet_def`, `mem_starSet_iff`, `smul_mem_starSet_iff`,
  `measurableSet_starSet`, `volume_starSet_mul`, `volume_starSet_ne_top`: star-shaped region
  $G = \{x \neq 0 : \|x\| < \kappa(x / \|x\|)\}$ and volume identity $a^p |G| = \int u^p$.
- `radialRearrangement`, `radialRearrangement_def`, `radialRearrangement_ae_eq`,
  `radialRearrangement_mem_radialConstraintSet`, `integral_rpow_radialRearrangement_eq`:
  star-shaped indicator rearrangement $v = a\,1_G \in X$.
- `rayMonotoneMap`, `rayMonotoneMap_def`, `rayMonotoneMap_of_nonpos`, `rayMonotoneMap_of_pos`,
  `rayMonotoneMap_pow_div`, `monotone_rayMonotoneMap`, `rayMonotoneMap_nonneg`,
  `rayMonotoneMap_le_starRadius`, `rayMonotoneMap_le_self`, `measurePreserving_rayMonotoneMap`,
  `lintegral_rayMonotoneMap_pushforward`, `integral_rayMonotoneMap_pushforward`: explicit
  one-dimensional monotone transport map $T_\nu$ pushing forward $u(r\nu)^p r^{n-1}\,dr$ to
  $a^p 1_{(0, \kappa(\nu))}(s) s^{n-1}\,ds$.
- `radialEnergyFunctional_le_radialRearrangement`,
  `ae_eq_indicator_of_radialEnergyFunctional_eq_radialRearrangement`: Step 1 energy inequality
  $\mathcal{F}(u) \le \mathcal{F}(v)$ and equality characterization $u = v$ in $L^p$.

## Source correspondence

Formalizes Step 1 and the corresponding ray-transport uniqueness deduction of Theorem 1
in H. Hajaiej, `arXiv:0903.2826v1`:

- Eq. (4): `Papers.arxiv_0903_2826.rayMass`, `Papers.arxiv_0903_2826.starRadius`,
  `Papers.arxiv_0903_2826.starRadius_pow_div`.
- Star-shaped region $G$ and auxiliary function $v = a\,1_G$:
  `Papers.arxiv_0903_2826.starSet`, `Papers.arxiv_0903_2826.volume_starSet_mul`,
  `Papers.arxiv_0903_2826.radialRearrangement`,
  `Papers.arxiv_0903_2826.radialRearrangement_mem_radialConstraintSet`.
- Eq. (5) and Eq. (6): `Papers.arxiv_0903_2826.rayMonotoneMap`,
  `Papers.arxiv_0903_2826.rayMonotoneMap_le_self`,
  `Papers.arxiv_0903_2826.measurePreserving_rayMonotoneMap`,
  `Papers.arxiv_0903_2826.lintegral_rayMonotoneMap_pushforward`,
  `Papers.arxiv_0903_2826.integral_rayMonotoneMap_pushforward`.
- Eq. (7) and ray-level uniqueness:
  `Papers.arxiv_0903_2826.radialEnergyFunctional_le_radialRearrangement`,
  `Papers.arxiv_0903_2826.ae_eq_indicator_of_radialEnergyFunctional_eq_radialRearrangement`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_0903_2826

/-! ### 1. Ray mass and polar decomposition -/

private lemma nontrivial_euclideanSpace (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let i₀ : Fin n := ⟨0, hpos⟩
  refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have h1 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₀ = 0 := by simp [h]
  simp [EuclideanSpace.single] at h1

private lemma antitone_ext_nonneg {g : ℝ → ℝ} (hg : AntitoneOn g (Ici 0)) :
    Antitone (fun r : ℝ ↦ g (max 0 r)) :=
  fun _ _ h ↦ hg (le_max_left 0 _) (le_max_left 0 _) (max_le_max_left 0 h)

private lemma measurable_antitone_on_Ici {g : ℝ → ℝ} (hg : AntitoneOn g (Ici 0)) :
    Measurable (fun r : ℝ ↦ g (max 0 r)) :=
  (antitone_ext_nonneg hg).measurable

private lemma integral_Ioo_pow_pred (n : ℕ) [NeZero n] {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in Ioo (0 : ℝ) s, t ^ (n - 1)) = s ^ n / (n : ℝ) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs,
    integral_pow, zero_pow (by omega), sub_zero, hsub, hcast]

/-- The weighted radial $L^p$-mass of $u$ along the unit ray generated by $\nu \in S^{n-1}$:
$\int_0^\infty u(r\nu)^p r^{n-1}\,dr$. -/
noncomputable def rayMass (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  ∫ r in Ioi (0 : ℝ), (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)

lemma rayMass_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    rayMass n u p ν =
      ∫ r in Ioi (0 : ℝ), (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1) := by
  rfl

/-- Nonnegativity of `rayMass n u p ν` when $u(r\nu) \ge 0$ for Lebesgue-a.e. $r > 0$. -/
theorem rayMass_nonneg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hu : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (r • (ν : EuclideanSpace ℝ (Fin n)))) :
    0 ≤ rayMass n u p ν := by
  rw [rayMass_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hu] with r hr hur
  exact mul_nonneg (Real.rpow_nonneg hur p) (pow_nonneg hr.le _)

/-- Measurability of $\nu \mapsto \mathrm{rayMass}\;n\;u\;p\;\nu$ whenever $u$ is measurable. -/
theorem measurable_rayMass {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u)
    (p : ℝ) : Measurable (rayMass n u p) := by
  have hprod : StronglyMeasurable
      (Function.uncurry fun (r : ℝ) (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) := by
    have hsmul : Measurable
        (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          q.1 • (q.2 : EuclideanSpace ℝ (Fin n))) :=
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable
    exact (((hu.comp hsmul).pow_const p).mul
      (measurable_fst.pow_const (n - 1))).stronglyMeasurable
  exact (hprod.integral_prod_left (μ := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- Polar decomposition of $\int_{\mathbb{R}^n} u(x)^p\,dx$ as the spherical integral of
`rayMass n u p` for $u \in \mathrm{radialConstraintSet}\;n\;a\;p$. -/
theorem integral_rpow_eq_integral_toSphere_rayMass {n : ℕ} [NeZero n] {a p : ℝ} (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    (∫ x, (u x) ^ p ∂volume) = ∫ ν, rayMass n u p ν ∂(volume.toSphere) := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  have hint := integrable_rpow_of_mem_radialConstraintSet hp hu
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint, finrank_euclideanSpace_fin]
  refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_)
  rw [rayMass_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-! ### 2. Star-shaped radius $\kappa(\nu)$ -/

/-- The star-shaped radius $\kappa(\nu) = \left(\frac{n}{a^p} \int_0^\infty u(r\nu)^p r^{n-1}\,dr
\right)^{1/n}$. -/
noncomputable def starRadius (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (a p : ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  ((n : ℝ) / a ^ p * rayMass n u p ν) ^ (1 / (n : ℝ))

lemma starRadius_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (a p : ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    starRadius n u a p ν = ((n : ℝ) / a ^ p * rayMass n u p ν) ^ (1 / (n : ℝ)) := by
  rfl

/-- Nonnegativity of `starRadius n u a p ν` when $a > 0$ and `0 ≤ rayMass n u p ν`. -/
theorem starRadius_nonneg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hmass : 0 ≤ rayMass n u p ν) : 0 ≤ starRadius n u a p ν := by
  rw [starRadius_def]
  exact Real.rpow_nonneg
    (mul_nonneg (div_nonneg (Nat.cast_nonneg n) (Real.rpow_pos_of_pos ha p).le) hmass) _

/-- Measurability of $\nu \mapsto \mathrm{starRadius}\;n\;u\;a\;p\;\nu$ when $u$ is measurable. -/
theorem measurable_starRadius {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u)
    (a p : ℝ) : Measurable (starRadius n u a p) :=
  (measurable_const.mul (measurable_rayMass hu p)).pow_const _

/-- Algebraic inversion identity $\kappa(\nu)^n / n = \mathrm{rayMass}\;n\;u\;p\;\nu / a^p$
for $n \ge 1$, $a > 0$, and nonnegative ray mass. -/
theorem starRadius_pow_div {n : ℕ} [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hmass : 0 ≤ rayMass n u p ν) :
    (starRadius n u a p ν) ^ n / (n : ℝ) = rayMass n u p ν / a ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have harg : 0 ≤ (n : ℝ) / a ^ p * rayMass n u p ν :=
    mul_nonneg (div_nonneg hn_pos.le hap_pos.le) hmass
  rw [starRadius_def, ← Real.rpow_natCast _ n, ← Real.rpow_mul harg,
    one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  field_simp [hn_pos.ne', hap_pos.ne']

/-! ### 3. Unit direction and star-shaped region $G$ -/

/-- The unit direction $x / \|x\| \in S^{n-1}$ of a nonzero vector $x \in \mathbb{R}^n$. -/
noncomputable def unitDirection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

lemma unitDirection_coe {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    (unitDirection x hx : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x := by
  rfl

lemma unitDirection_smul {n : ℕ} {r : ℝ} (hr : 0 < r)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h : r • (ν : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    unitDirection (r • (ν : EuclideanSpace ℝ (Fin n))) h = ν := by
  apply Subtype.ext
  rw [unitDirection_coe, norm_smul, norm_eq_of_mem_sphere ν, mul_one,
    Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The star-shaped set $G = \{x \in \mathbb{R}^n \setminus \{0\} : \|x\| < \kappa(x / \|x\|)\}$. -/
def starSet (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (a p : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ hx : x ≠ 0, ‖x‖ < starRadius n u a p (unitDirection x hx)}

lemma starSet_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (a p : ℝ) :
    starSet n u a p = {x | ∃ hx : x ≠ 0, ‖x‖ < starRadius n u a p (unitDirection x hx)} := by
  rfl

@[simp, grind =]
lemma mem_starSet_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ starSet n u a p ↔ ∃ hx : x ≠ 0, ‖x‖ < starRadius n u a p (unitDirection x hx) := Iff.rfl

/-- Ray slice membership: for $r > 0$, $r\nu \in G$ if and only if $r < \kappa(\nu)$. -/
theorem smul_mem_starSet_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p r : ℝ} (hr : 0 < r)
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    r • (ν : EuclideanSpace ℝ (Fin n)) ∈ starSet n u a p ↔ r < starRadius n u a p ν := by
  rw [starSet_def, Set.mem_ofPred_eq]
  have hν_ne : (ν : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h0
    have h1 := norm_eq_of_mem_sphere ν
    simp [h0] at h1
  have hx : r • (ν : EuclideanSpace ℝ (Fin n)) ≠ 0 := smul_ne_zero hr.ne' hν_ne
  constructor
  · rintro ⟨hx', hlt⟩
    rw [unitDirection_smul hr ν hx', norm_smul, norm_eq_of_mem_sphere ν, mul_one,
      Real.norm_of_nonneg hr.le] at hlt
    exact hlt
  · intro hlt
    refine ⟨hx, ?_⟩
    rw [unitDirection_smul hr ν hx, norm_smul, norm_eq_of_mem_sphere ν, mul_one,
      Real.norm_of_nonneg hr.le]
    exact hlt

/-- Measurability of `starSet n u a p` whenever $u$ is measurable. -/
theorem measurableSet_starSet {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u)
    (a p : ℝ) : MeasurableSet (starSet n u a p) := by
  let S : Set ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    {x | ‖(x : EuclideanSpace ℝ (Fin n))‖ <
      starRadius n u a p (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) x).1}
  have hS_meas : MeasurableSet S := by
    have hnorm : Measurable (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ↦
        ‖(x : EuclideanSpace ℝ (Fin n))‖) :=
      continuous_norm.measurable.comp measurable_subtype_coe
    have hdir : Measurable (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ↦
        (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) x).1) :=
      continuous_fst.measurable.comp (homeomorphUnitSphereProd _).continuous.measurable
    exact measurableSet_lt hnorm ((measurable_starRadius hu a p).comp hdir)
  have himg : ((↑) : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) '' S =
      starSet n u a p := by
    ext x
    rw [starSet_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y, hy⟩, hyS, rfl⟩
      have hy_ne : y ≠ 0 := hy
      refine ⟨hy_ne, ?_⟩
      have hfst : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) ⟨y, hy⟩).1 =
          unitDirection y hy_ne := by
        apply Subtype.ext
        simp [homeomorphUnitSphereProd, unitDirection_coe]
      simpa only [S, Set.mem_ofPred_eq, hfst] using hyS
    · rintro ⟨hx, hlt⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have hfst : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) ⟨x, hx⟩).1 =
          unitDirection x hx := by
        apply Subtype.ext
        simp [homeomorphUnitSphereProd, unitDirection_coe]
      simpa only [S, Set.mem_ofPred_eq, hfst] using hlt
  have hcompl : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl
  rw [← himg]
  exact (MeasurableEmbedding.subtype_coe hcompl).measurableSet_image.mpr hS_meas

private lemma volume_starSet_eq_ofReal {n : ℕ} [NeZero n] {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    volume (starSet n u a p) =
      ENNReal.ofReal ((∫ ν, rayMass n u p ν ∂volume.toSphere) / a ^ p) := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  obtain ⟨hu_bd, _⟩ := mem_radialConstraintSet_iff.mp hu
  have hmeas := measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p
  have hae_ray : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ u (r • (ν : EuclideanSpace ℝ (Fin n))) := by
    have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_toSphere_ae_Ioi_of_ae
      (hu_bd.mono fun _ hx ↦ hx.1)
    filter_upwards [h1] with ν hν
    exact (ae_restrict_iff' measurableSet_Ioi).mpr hν
  have hmass_nonneg : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      0 ≤ rayMass n u p ν :=
    hae_ray.mono fun _ h ↦ rayMass_nonneg h
  have hint_prod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (fun x ↦ (u x) ^ p) (integrable_rpow_of_mem_radialConstraintSet hp hu)).1
  have hint_rayMass : Integrable (rayMass n u p) volume.toSphere := by
    refine hint_prod.integral_prod_left.congr (Eventually.of_forall fun ν ↦ ?_)
    dsimp only
    rw [TauCeti.integral_volumeIoiPow _ (fun r ↦ (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p),
      finrank_euclideanSpace_fin, rayMass_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  rw [← lintegral_indicator_one hmeas,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hmeas),
    finrank_euclideanSpace_fin]
  have hcongr : (fun ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        (starSet n u a p).indicator 1 (r • (ν : EuclideanSpace ℝ (Fin n)))) =ᵐ[volume.toSphere]
      fun ν ↦ ENNReal.ofReal (rayMass n u p ν / a ^ p) := by
    filter_upwards [hmass_nonneg] with ν hν
    have hκ_nonneg := starRadius_nonneg ha hν
    have hinner :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
          (starSet n u a p).indicator 1 (r • (ν : EuclideanSpace ℝ (Fin n)))) =
          ∫⁻ r in Ioo (0 : ℝ) (starRadius n u a p ν), ENNReal.ofReal (r ^ (n - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : 0 < r
      · by_cases hlt : r < starRadius n u a p ν
        · have hmem := (smul_mem_starSet_iff hr (u := u) (a := a) (p := p)).mpr hlt
          simp [mem_Ioi.mpr hr, mem_Ioo.mpr ⟨hr, hlt⟩, hmem]
        · have hnot : r • (ν : EuclideanSpace ℝ (Fin n)) ∉ starSet n u a p :=
            fun h ↦ hlt ((smul_mem_starSet_iff hr).mp h)
          have hnotIoo : r ∉ Ioo (0 : ℝ) (starRadius n u a p ν) := fun h ↦ hlt h.2
          simp [mem_Ioi.mpr hr, hnotIoo, hnot]
      · have hnotIoi : r ∉ Ioi (0 : ℝ) := hr
        have hnotIoo : r ∉ Ioo (0 : ℝ) (starRadius n u a p ν) := fun h ↦ hr h.1
        simp [hnotIoi, hnotIoo]
    rw [hinner, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Ioo_pow_pred n hκ_nonneg, starRadius_pow_div ha hν]
    · exact (continuous_pow (n - 1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact pow_nonneg hr.1.le _
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint_rayMass.div_const _)]
  · rw [integral_div]
  · filter_upwards [hmass_nonneg] with ν hν
    exact div_nonneg hν (Real.rpow_pos_of_pos ha p).le

/-- Volume identity $a^p |G| = \int_{\mathbb{R}^n} u(x)^p\,dx$ for $u \in
\mathrm{radialConstraintSet}\;n\;a\;p$ with $n \ge 1$, $a > 0$, $p > 0$. -/
theorem volume_starSet_mul {n : ℕ} [NeZero n] {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    a ^ p * volume.real (starSet n u a p) = ∫ x, (u x) ^ p ∂volume := by
  obtain ⟨hu_bd, _⟩ := mem_radialConstraintSet_iff.mp hu
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hint_nonneg : 0 ≤ ∫ x, (u x) ^ p ∂volume := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_bd] with x hx
    exact Real.rpow_nonneg hx.1 p
  rw [Measure.real, volume_starSet_eq_ofReal ha hp hu,
    ← integral_rpow_eq_integral_toSphere_rayMass hp hu,
    ENNReal.toReal_ofReal (div_nonneg hint_nonneg hap_pos.le), mul_div_cancel₀ _ hap_pos.ne']

/-- Finiteness of the Lebesgue measure of `starSet n u a p` for $u \in
\mathrm{radialConstraintSet}\;n\;a\;p$ with $n \ge 1$, $a > 0$, $p > 0$. -/
theorem volume_starSet_ne_top {n : ℕ} [NeZero n] {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    volume (starSet n u a p) ≠ ⊤ := by
  rw [volume_starSet_eq_ofReal ha hp hu]
  exact ENNReal.ofReal_ne_top

/-! ### 4. Star-shaped indicator rearrangement $v = a\,1_G$ -/

/-- The star-shaped indicator rearrangement $v = a\,1_G \in L^p(\mathbb{R}^n)$ associated with
$u \in L^p(\mathbb{R}^n)$ (totalized to $0$ when `starSet n u a p` has infinite measure). -/
noncomputable def radialRearrangement (n : ℕ) (a p : ℝ)
    (u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact if h : volume (starSet n u a p) ≠ ⊤ then
    indicatorConstLp (ENNReal.ofReal p)
      (measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p) h a
  else
    0

lemma radialRearrangement_def (n : ℕ) (a p : ℝ)
    (u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    radialRearrangement n a p u = by
      classical
      exact if h : volume (starSet n u a p) ≠ ⊤ then
        indicatorConstLp (ENNReal.ofReal p)
          (measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p) h a
      else
        0 := by
  rfl

/-- Almost-everywhere identification of `radialRearrangement n a p u` with $a\,1_G$ for
$u \in \mathrm{radialConstraintSet}\;n\;a\;p$ with $n \ge 1$, $a > 0$, $p > 0$. -/
theorem radialRearrangement_ae_eq {n : ℕ} [NeZero n] {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    ⇑(radialRearrangement n a p u) =ᵐ[volume] (starSet n u a p).indicator (fun _ ↦ a) := by
  classical
  have hfin := volume_starSet_ne_top ha hp hu
  have heq : radialRearrangement n a p u = indicatorConstLp (ENNReal.ofReal p)
      (measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p) hfin a := by
    simp [radialRearrangement_def, hfin]
  rw [heq]
  exact indicatorConstLp_coeFn

/-- Preservation of the $L^p$ integral: $\int_{\mathbb{R}^n} v(x)^p\,dx = \int_{\mathbb{R}^n}
u(x)^p\,dx$ for $v = \mathrm{radialRearrangement}\;n\;a\;p\;u$. -/
theorem integral_rpow_radialRearrangement_eq {n : ℕ} [NeZero n] {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    (∫ x, (radialRearrangement n a p u x) ^ p ∂volume) = ∫ x, (u x) ^ p ∂volume := by
  have hmeas := measurableSet_starSet (Lp.stronglyMeasurable u).measurable a p
  have hpow : (fun x ↦ (radialRearrangement n a p u x) ^ p) =ᵐ[volume]
      (starSet n u a p).indicator (fun _ ↦ a ^ p) := by
    filter_upwards [radialRearrangement_ae_eq ha hp hu] with x hx
    rw [hx]
    by_cases hxG : x ∈ starSet n u a p
    · simp [hxG]
    · simp [hxG, Real.zero_rpow hp.ne']
  rw [integral_congr_ae hpow, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_comm]
  exact volume_starSet_mul ha hp hu

/-- Membership $v \in \mathrm{radialConstraintSet}\;n\;a\;p$ for
$v = \mathrm{radialRearrangement}\;n\;a\;p\;u$ when $n \ge 1$, $a > 0$, $p > 0$, and
$u \in \mathrm{radialConstraintSet}\;n\;a\;p$. -/
theorem radialRearrangement_mem_radialConstraintSet {n : ℕ} [NeZero n] {a p : ℝ} (ha : 0 < a)
    (hp : 0 < p)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    radialRearrangement n a p u ∈ radialConstraintSet n a p := by
  obtain ⟨_, hu_int⟩ := mem_radialConstraintSet_iff.mp hu
  rw [mem_radialConstraintSet_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [radialRearrangement_ae_eq ha hp hu] with x hx
    rw [hx]
    by_cases hxG : x ∈ starSet n u a p <;> simp [hxG, ha.le]
  · rw [integral_rpow_radialRearrangement_eq ha hp hu]
    exact hu_int

/-! ### 5. One-dimensional monotone ray transport $T_\nu$ -/

/-- The explicit one-dimensional monotone transport map $T_\nu$ along the unit ray $\nu$, defined
by $T_\nu(r) = 0$ for $r \le 0$ and
$T_\nu(r) = \left(\frac{n}{a^p} \int_0^r u(t\nu)^p t^{n-1}\,dt\right)^{1/n}$ for $r > 0$. -/
noncomputable def rayMonotoneMap (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (a p : ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) : ℝ :=
  if 0 < r then
    ((n : ℝ) / a ^ p *
      ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)) ^
        (1 / (n : ℝ))
  else
    0

lemma rayMonotoneMap_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (a p : ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) :
    rayMonotoneMap n u a p ν r =
      if 0 < r then
        ((n : ℝ) / a ^ p *
          ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)) ^
            (1 / (n : ℝ))
      else
        0 := by
  rfl

/-- Evaluation of `rayMonotoneMap` for $r \le 0$. -/
theorem rayMonotoneMap_of_nonpos {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (a p : ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : r ≤ 0) :
    rayMonotoneMap n u a p ν r = 0 := by
  rw [rayMonotoneMap_def]
  simp [not_lt.mpr hr]

/-- Evaluation of `rayMonotoneMap` for $r > 0$. -/
theorem rayMonotoneMap_of_pos {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (a p : ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : 0 < r) :
    rayMonotoneMap n u a p ν r =
      ((n : ℝ) / a ^ p *
        ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)) ^
          (1 / (n : ℝ)) := by
  rw [rayMonotoneMap_def]
  simp only [hr, ↓reduceIte]

private lemma rayMonotoneMap_inner_nonneg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n)))) (r : ℝ) :
    0 ≤ ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1) := by
  refine integral_nonneg_of_ae ?_
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) r)),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n))) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h1] with t ht hut
  exact mul_nonneg (Real.rpow_nonneg hut p) (pow_nonneg ht.1.le _)

/-- Nonnegativity of `rayMonotoneMap n u a p ν r` for all $r \in \mathbb{R}$. -/
theorem rayMonotoneMap_nonneg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n)))) (r : ℝ) :
    0 ≤ rayMonotoneMap n u a p ν r := by
  rw [rayMonotoneMap_def]
  split_ifs with hr
  · exact Real.rpow_nonneg
      (mul_nonneg (div_nonneg (Nat.cast_nonneg n) (Real.rpow_pos_of_pos ha p).le)
        (rayMonotoneMap_inner_nonneg hu r)) _
  · exact le_rfl

/-- Monotonicity of $r \mapsto \mathrm{rayMonotoneMap}\;n\;u\;a\;p\;\nu\;r$ on $\mathbb{R}$. -/
theorem monotone_rayMonotoneMap {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hint : IntegrableOn (fun t ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
      (Ioi 0) volume)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n)))) :
    Monotone (rayMonotoneMap n u a p ν) := by
  intro r₁ r₂ hr
  by_cases h1 : 0 < r₁
  · have h2 : 0 < r₂ := h1.trans_le hr
    rw [rayMonotoneMap_def, rayMonotoneMap_def]
    simp only [h1, h2, ↓reduceIte]
    refine Real.rpow_le_rpow ?_ ?_ (by positivity)
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (Real.rpow_pos_of_pos ha p).le)
        (rayMonotoneMap_inner_nonneg hu r₁)
    · refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (Nat.cast_nonneg n) (Real.rpow_pos_of_pos ha p).le)
      refine setIntegral_mono_set (hint.mono_set Ioo_subset_Ioi_self) ?_
        (Eventually.of_forall (Ioo_subset_Ioo_right hr))
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu] with t ht hut
      exact mul_nonneg (Real.rpow_nonneg hut p) (pow_nonneg ht.1.le _)
  · have hleft : rayMonotoneMap n u a p ν r₁ = 0 := by
      rw [rayMonotoneMap_def]; simp [h1]
    rw [hleft]
    exact rayMonotoneMap_nonneg ha hu r₂

/-- Upper bound $T_\nu(r) \le \kappa(\nu)$ for all $r \in \mathbb{R}$. -/
theorem rayMonotoneMap_le_starRadius {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hint : IntegrableOn (fun t ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
      (Ioi 0) volume)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n)))) (r : ℝ) :
    rayMonotoneMap n u a p ν r ≤ starRadius n u a p ν := by
  rw [rayMonotoneMap_def]
  split_ifs with hr
  · rw [starRadius_def, rayMass_def]
    refine Real.rpow_le_rpow ?_ ?_ (by positivity)
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (Real.rpow_pos_of_pos ha p).le)
        (rayMonotoneMap_inner_nonneg hu r)
    · refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (Nat.cast_nonneg n) (Real.rpow_pos_of_pos ha p).le)
      refine setIntegral_mono_set hint ?_ (Eventually.of_forall Ioo_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu] with t ht hut
      exact mul_nonneg (Real.rpow_nonneg hut p) (pow_nonneg ht.le _)
  · exact starRadius_nonneg ha (rayMass_nonneg hu)

/-- Contraction bound $T_\nu(r) \le r$ for all $r \ge 0$ whenever $0 \le u(t\nu) \le a$ a.e.
on $(0, \infty)$. -/
theorem rayMonotoneMap_le_self {n : ℕ} [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a) (hp : 0 < p)
    (hint : IntegrableOn (fun t ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
      (Ioi 0) volume)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n))) ∧ u (t • (ν : EuclideanSpace ℝ (Fin n))) ≤ a)
    {r : ℝ} (hr : 0 ≤ r) :
    rayMonotoneMap n u a p ν r ≤ r := by
  rw [rayMonotoneMap_def]
  split_ifs with hr_pos
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
    have hbound : (∫ t in Ioo (0 : ℝ) r,
        (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)) ≤
        a ^ p * (r ^ n / (n : ℝ)) := by
      have hint_rhs : IntegrableOn (fun t : ℝ ↦ a ^ p * t ^ (n - 1)) (Ioo 0 r) volume :=
        ((continuous_const.mul (continuous_pow (n - 1))).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hle_ae : (fun t : ℝ ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
          ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)] fun t : ℝ ↦ a ^ p * t ^ (n - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu] with t ht hut
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hut.1 hut.2 hp.le)
          (pow_nonneg ht.1.le _)
      calc (∫ t in Ioo (0 : ℝ) r,
              (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
          ≤ ∫ t in Ioo (0 : ℝ) r, a ^ p * t ^ (n - 1) :=
            integral_mono_ae (hint.mono_set Ioo_subset_Ioi_self) hint_rhs hle_ae
        _ = a ^ p * ∫ t in Ioo (0 : ℝ) r, t ^ (n - 1) := integral_const_mul _ _
        _ = a ^ p * (r ^ n / (n : ℝ)) := by rw [integral_Ioo_pow_pred n hr]
    have hmul : (n : ℝ) / a ^ p *
        (∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)) ≤
        r ^ n := by
      calc (n : ℝ) / a ^ p *
            (∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
          ≤ (n : ℝ) / a ^ p * (a ^ p * (r ^ n / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hbound (div_nonneg hn_pos.le hap_pos.le)
        _ = r ^ n := by field_simp [hn_pos.ne', hap_pos.ne']
    have hnonneg : 0 ≤ (n : ℝ) / a ^ p *
        (∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)) :=
      mul_nonneg (div_nonneg hn_pos.le hap_pos.le)
        (rayMonotoneMap_inner_nonneg (hu.mono fun _ h ↦ h.1) r)
    calc ((n : ℝ) / a ^ p *
            ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)) ^
              (1 / (n : ℝ))
        ≤ (r ^ n) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow hnonneg hmul (by positivity)
      _ = r := by
          rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr, mul_one_div_cancel hn_pos.ne',
            Real.rpow_one]
  · exact hr

private lemma continuous_rayIntegral {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0) volume) :
    Continuous (fun r : ℝ ↦ if 0 < r then ∫ t in Ioo (0 : ℝ) r, f t else 0) := by
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator f
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ioi).mpr hint
  have hg_cont : Continuous (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, g t) :=
    hg_int.continuous_primitive 0
  have heq : (fun r : ℝ ↦ if 0 < r then ∫ t in Ioo (0 : ℝ) r, f t else 0) =
      fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, g t := by
    ext r
    split_ifs with hr
    · rw [intervalIntegral.integral_of_le hr.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).symm
      exact indicator_of_mem ht.1 f
    · push Not at hr
      rw [intervalIntegral.integral_of_ge hr]
      have hzero : (∫ t in Ioc r 0, g t) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        exact indicator_of_notMem (not_lt.mpr ht.2) f
      simp [hzero]
  rw [heq]
  exact hg_cont

private lemma tendsto_rayIntegral_atTop {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0) volume) :
    Tendsto (fun r : ℝ ↦ if 0 < r then ∫ t in Ioo (0 : ℝ) r, f t else 0) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
  have h1 : Tendsto (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, f t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp only [hr, ↓reduceIte]
  rw [intervalIntegral.integral_of_le hr.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma continuous_rayMonotoneMap {n : ℕ} [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {a p : ℝ} {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hint : IntegrableOn (fun t ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
      (Ioi 0) volume) :
    Continuous (rayMonotoneMap n u a p ν) := by
  let G : ℝ → ℝ := fun r ↦ if 0 < r then
    ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1) else 0
  have hG_cont : Continuous G := continuous_rayIntegral hint
  have hpow : Continuous (fun r : ℝ ↦ ((n : ℝ) / a ^ p * G r) ^ (1 / (n : ℝ))) :=
    (continuous_const.mul hG_cont).rpow_const fun _ ↦ Or.inr (by positivity)
  have hn_ne : (1 : ℝ) / (n : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have heq : rayMonotoneMap n u a p ν = fun r ↦ ((n : ℝ) / a ^ p * G r) ^ (1 / (n : ℝ)) := by
    ext r
    rw [rayMonotoneMap_def]
    dsimp only [G]
    split_ifs with hr
    · rfl
    · rw [mul_zero, Real.zero_rpow hn_ne]
  rw [heq]
  exact hpow

/-- Cumulative mass identity $a^p \frac{T_\nu(r)^n}{n} = \int_0^r u(t\nu)^p t^{n-1}\,dt$ for
$n \ge 1$, $a > 0$, $r > 0$, and $u(t\nu) \ge 0$ a.e. on $(0, \infty)$. -/
theorem rayMonotoneMap_pow_div {n : ℕ} [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {a p : ℝ} {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n)))) {r : ℝ} (hr : 0 < r) :
    a ^ p * ((rayMonotoneMap n u a p ν r) ^ n / (n : ℝ)) =
      ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have harg : 0 ≤ (n : ℝ) / a ^ p *
      ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1) :=
    mul_nonneg (div_nonneg hn_pos.le hap_pos.le) (rayMonotoneMap_inner_nonneg hu r)
  have hdef : rayMonotoneMap n u a p ν r =
      ((n : ℝ) / a ^ p *
        ∫ t in Ioo (0 : ℝ) r, (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)) ^
          (1 / (n : ℝ)) := by
    rw [rayMonotoneMap_def]; simp only [hr, ↓reduceIte]
  rw [hdef, ← Real.rpow_natCast _ n, ← Real.rpow_mul harg, one_div_mul_cancel hn_pos.ne',
    Real.rpow_one]
  field_simp [hn_pos.ne', hap_pos.ne']

private lemma target_measure_Iic {n : ℕ} [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {a p : ℝ} {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n)))) (y : ℝ) :
    ((volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))).withDensity
        (fun s ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1)))) (Iic y) =
      if y ≤ 0 then 0
      else if y < starRadius n u a p ν then ENNReal.ofReal (a ^ p * (y ^ n / (n : ℝ)))
      else ENNReal.ofReal (rayMass n u p ν) := by
  have hκ_nonneg : 0 ≤ starRadius n u a p ν := starRadius_nonneg ha (rayMass_nonneg hu)
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  split_ifs with hy0 hyκ
  · have hemp : Iic y ∩ Ioo (0 : ℝ) (starRadius n u a p ν) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨hty, ht1, _⟩; linarith
    rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
  · push Not at hy0
    have hinter : Iic y ∩ Ioo (0 : ℝ) (starRadius n u a p ν) = Ioc 0 y := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hyκ⟩⟩
    rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_const_mul, integral_Ioo_pow_pred n hy0.le]
    · exact ((continuous_const.mul (continuous_pow (n - 1))).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg hap_pos.le (pow_nonneg hs.1.le _)
  · push Not at hy0 hyκ
    have hinter : Iic y ∩ Ioo (0 : ℝ) (starRadius n u a p ν) = Ioo 0 (starRadius n u a p ν) :=
      inter_eq_right.mpr fun t ht ↦ ht.2.le.trans hyκ
    rw [hinter, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_const_mul, integral_Ioo_pow_pred n hκ_nonneg,
        starRadius_pow_div ha (rayMass_nonneg hu), mul_div_cancel₀ _ hap_pos.ne']
    · exact ((continuous_const.mul (continuous_pow (n - 1))).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg hap_pos.le (pow_nonneg hs.1.le _)

/-- The one-dimensional ray transport map $T_\nu$ is measure-preserving from the weighted radial
measure $u(t\nu)^p t^{n-1}\,1_{(0, \infty)}(t)\,dt$ to
$a^p s^{n-1}\,1_{(0, \kappa(\nu))}(s)\,ds$. -/
theorem measurePreserving_rayMonotoneMap {n : ℕ} [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {a p : ℝ} {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hint : IntegrableOn (fun t ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
      (Ioi 0) volume)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n)))) :
    MeasurePreserving (rayMonotoneMap n u a p ν)
      ((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal ((u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))))
      ((volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))).withDensity
        (fun s ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1)))) := by
  let f : ℝ → ℝ := fun t ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1)
  let μ₁ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (f t))
  have hf_nonneg : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu] with t ht hut
    exact mul_nonneg (Real.rpow_nonneg hut p) (pow_nonneg ht.le _)
  have hT_cont : Continuous (rayMonotoneMap n u a p ν) := continuous_rayMonotoneMap hint
  have hT_mono : Monotone (rayMonotoneMap n u a p ν) := monotone_rayMonotoneMap ha hint hu
  have hT_meas : Measurable (rayMonotoneMap n u a p ν) := hT_cont.measurable
  have hμ₁_univ : μ₁ univ = ENNReal.ofReal (rayMass n u p ν) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hf_nonneg, rayMass_def]
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.ofReal_lt_top⟩
  have hmap_fin : IsFiniteMeasure (μ₁.map (rayMonotoneMap n u a p ν)) :=
    Measure.isFiniteMeasure_map μ₁ (rayMonotoneMap n u a p ν)
  have hμ₁_Ioo : ∀ r : ℝ, 0 < r → μ₁ (Iic r) = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) r, f t) := by
    intro r _
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioi_self)]
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf_nonneg
  have hμ₁_Iic_zero : μ₁ (Iic 0) = 0 := by
    have hemp : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hemp,
      Measure.restrict_empty, lintegral_zero_measure]
  refine ⟨hT_meas, Measure.ext_of_Iic _ _ fun y ↦ ?_⟩
  rw [Measure.map_apply hT_meas measurableSet_Iic, target_measure_Iic ha hu y]
  change μ₁ (rayMonotoneMap n u a p ν ⁻¹' Iic y) = _
  split_ifs with hy0 hyκ
  · rcases lt_or_eq_of_le hy0 with hy_lt | rfl
    · have hemp : rayMonotoneMap n u a p ν ⁻¹' Iic y = ∅ := by
        ext r; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hy_lt.trans_le (rayMonotoneMap_nonneg ha hu r)
      rw [hemp, measure_empty]
    · have hzero_set : rayMonotoneMap n u a p ν ⁻¹' Iic 0 =
          {r : ℝ | rayMonotoneMap n u a p ν r = 0} := by
        ext r; simp only [mem_preimage, mem_Iic, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ le_antisymm h (rayMonotoneMap_nonneg ha hu r), fun h ↦ h.le⟩
      rw [hzero_set]
      let A : Set ℝ := {r : ℝ | rayMonotoneMap n u a p ν r = 0}
      have hA_Iic : ∀ r ∈ A, 0 < r → μ₁ (Iic r) = 0 := fun r hr hrpos ↦ by
        have h0 : a ^ p * ((rayMonotoneMap n u a p ν r) ^ n / (n : ℝ)) =
            ∫ t in Ioo (0 : ℝ) r, f t := rayMonotoneMap_pow_div ha hu hrpos
        have hr0 : rayMonotoneMap n u a p ν r = 0 := hr
        rw [hr0, zero_pow (NeZero.ne n), zero_div, mul_zero] at h0
        rw [hμ₁_Ioo r hrpos, ← h0, ENNReal.ofReal_zero]
      by_cases hbdd : BddAbove A
      · have hAne : A.Nonempty := ⟨0, by rw [Set.mem_ofPred_eq, rayMonotoneMap_def]; simp⟩
        let r₀ := sSup A
        have hr₀_mem : r₀ ∈ A := (isClosed_eq hT_cont continuous_const).csSup_mem hAne hbdd
        have hsub : A ⊆ Iic r₀ := fun r hr ↦ le_csSup hbdd hr
        by_cases hr₀_pos : 0 < r₀
        · exact measure_mono_null hsub (hA_Iic r₀ hr₀_mem hr₀_pos)
        · push Not at hr₀_pos
          exact measure_mono_null (hsub.trans (Iic_subset_Iic.mpr hr₀_pos)) hμ₁_Iic_zero
      · have hAll : ∀ r : ℝ, 0 < r → ∫ t in Ioo (0 : ℝ) r, f t = 0 := fun r hr ↦ by
          rw [not_bddAbove_iff] at hbdd
          obtain ⟨r', hr'A, hrr'⟩ := hbdd r
          have h0 : μ₁ (Iic r) = 0 :=
            measure_mono_null (Iic_subset_Iic.mpr hrr'.le) (hA_Iic r' hr'A (hr.trans hrr'))
          rw [hμ₁_Ioo r hr, ENNReal.ofReal_eq_zero] at h0
          exact le_antisymm h0 (rayMonotoneMap_inner_nonneg hu r)
        have hmass0 : rayMass n u p ν = 0 := by
          have htend := tendsto_rayIntegral_atTop hint
          have hconst : (fun r : ℝ ↦ if 0 < r then ∫ t in Ioo (0 : ℝ) r, f t else 0) = 0 := by
            ext r; split_ifs with hr
            · exact hAll r hr
            · rfl
          rw [hconst] at htend
          rw [rayMass_def]
          exact tendsto_nhds_unique htend tendsto_const_nhds
        exact measure_mono_null (subset_univ A) (by rw [hμ₁_univ, hmass0, ENNReal.ofReal_zero])
  · push Not at hy0
    let A : Set ℝ := rayMonotoneMap n u a p ν ⁻¹' Iic y
    have h0A : (0 : ℝ) ∈ A := by
      simp only [A, mem_preimage, mem_Iic, rayMonotoneMap_def, lt_irrefl, ↓reduceIte]
      exact hy0.le
    have hT_tend : Tendsto (rayMonotoneMap n u a p ν) atTop (𝓝 (starRadius n u a p ν)) := by
      have h1 := tendsto_rayIntegral_atTop hint
      have h2 : Tendsto (fun r : ℝ ↦
          ((n : ℝ) / a ^ p * (if 0 < r then ∫ t in Ioo (0 : ℝ) r, f t else 0)) ^ (1 / (n : ℝ)))
          atTop (𝓝 (((n : ℝ) / a ^ p * ∫ t in Ioi (0 : ℝ), f t) ^ (1 / (n : ℝ)))) :=
        (tendsto_const_nhds.mul h1).rpow_const (Or.inr (by positivity))
      rw [← rayMass_def, ← starRadius_def] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [rayMonotoneMap_def]
      simp only [hr, ↓reduceIte]
      rfl
    have hbdd : BddAbove A := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hT_tend.eventually (Ioi_mem_nhds hyκ))
      refine ⟨M, fun r hr ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hr (hM r hgt.le)
    let r₀ := sSup A
    have hr₀_mem : r₀ ∈ A := (isClosed_Iic.preimage hT_cont).csSup_mem ⟨0, h0A⟩ hbdd
    have hr₀_eq : rayMonotoneMap n u a p ν r₀ = y := by
      refine le_antisymm hr₀_mem ?_
      have hgt : ∀ k : ℕ, y < rayMonotoneMap n u a p ν (r₀ + 1 / ((k : ℝ) + 1)) := fun k ↦ by
        by_contra hle
        push Not at hle
        have hle_sup := le_csSup hbdd (hle : r₀ + 1 / ((k : ℝ) + 1) ∈ A)
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have htend_seq : Tendsto (fun k : ℕ ↦ r₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 r₀) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := r₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto (hT_cont.continuousAt.tendsto.comp htend_seq)
        (Eventually.of_forall fun k ↦ (hgt k).le)
    have hr₀_pos : 0 < r₀ := by
      by_contra hle
      have h0 : rayMonotoneMap n u a p ν r₀ = 0 := by
        rw [rayMonotoneMap_def]; simp only [hle, ↓reduceIte]
      linarith
    have hA_eq : A = Iic r₀ :=
      Subset.antisymm (fun _ hr ↦ le_csSup hbdd hr) (fun _ hr ↦ (hT_mono hr).trans hr₀_mem)
    change μ₁ A = _
    rw [hA_eq, hμ₁_Ioo r₀ hr₀_pos, ← rayMonotoneMap_pow_div ha hu hr₀_pos, hr₀_eq]
  · push Not at hy0 hyκ
    have huniv : rayMonotoneMap n u a p ν ⁻¹' Iic y = univ :=
      eq_univ_of_forall fun r ↦ (rayMonotoneMap_le_starRadius ha hint hu r).trans hyκ
    rw [huniv, hμ₁_univ]

/-- Pushforward identity for nonnegative Borel functions $H : \mathbb{R} \to [0, \infty]$ along
$T_\nu$ (Eq. (5) for `lintegral`). -/
theorem lintegral_rayMonotoneMap_pushforward {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hint : IntegrableOn (fun t ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
      (Ioi 0) volume)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n))))
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ s in Ioo (0 : ℝ) (starRadius n u a p ν),
        ENNReal.ofReal (a ^ p * s ^ (n - 1)) * H s) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
          H (rayMonotoneMap n u a p ν r) := by
  have hmp := measurePreserving_rayMonotoneMap ha hint hu
  have hρ₂_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1))) :=
    (measurable_const.mul (measurable_id.pow_const (n - 1))).ennreal_ofReal
  have hmap : (∫⁻ s, H s ∂((volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))).withDensity
      (fun s ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1))))) =
      ∫⁻ r, H (rayMonotoneMap n u a p ν r) ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)))) := by
    rw [← hmp.map_eq, lintegral_map hH hmp.measurable]
  have h1 : (∫⁻ s, H s ∂((volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))).withDensity
      (fun s ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1))))) =
      ∫⁻ s in Ioo (0 : ℝ) (starRadius n u a p ν),
        ENNReal.ofReal (a ^ p * s ^ (n - 1)) * H s :=
    lintegral_withDensity_eq_lintegral_mul _ hρ₂_meas hH
  have h2 : (∫⁻ r, H (rayMonotoneMap n u a p ν r) ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1))))) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
          H (rayMonotoneMap n u a p ν r) :=
    lintegral_withDensity_eq_lintegral_mul₀
      hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal (hH.comp hmp.measurable).aemeasurable
  rw [← h1, ← h2]
  exact hmap

/-- Pushforward identity for real-valued measurable functions $H : \mathbb{R} \to \mathbb{R}$
along $T_\nu$ (Eq. (5) for Bochner integrals). -/
theorem integral_rayMonotoneMap_pushforward {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a p : ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (ha : 0 < a)
    (hint : IntegrableOn (fun t ↦ (u (t • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * t ^ (n - 1))
      (Ioi 0) volume)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (t • (ν : EuclideanSpace ℝ (Fin n))))
    {H : ℝ → ℝ} (hH : Measurable H) :
    (∫ s in Ioo (0 : ℝ) (starRadius n u a p ν),
        (a ^ p * s ^ (n - 1)) * H s) =
      ∫ r in Ioi (0 : ℝ),
        ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
          H (rayMonotoneMap n u a p ν r) := by
  have hmp := measurePreserving_rayMonotoneMap ha hint hu
  have hρ₂_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1))) :=
    (measurable_const.mul (measurable_id.pow_const (n - 1))).ennreal_ofReal
  have hmap : (∫ s, H s ∂((volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))).withDensity
      (fun s ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1))))) =
      ∫ r, H (rayMonotoneMap n u a p ν r) ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)))) := by
    rw [← hmp.map_eq, integral_map_of_stronglyMeasurable hmp.measurable hH.stronglyMeasurable]
  have h1 : (∫ s, H s ∂((volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))).withDensity
      (fun s ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1))))) =
      ∫ s in Ioo (0 : ℝ) (starRadius n u a p ν), (a ^ p * s ^ (n - 1)) * H s := by
    rw [integral_withDensity_eq_integral_toReal_smul hρ₂_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with s hs
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_pos_of_pos ha p).le (pow_nonneg hs.1.le _)),
      smul_eq_mul]
  have h2 : (∫ r, H (rayMonotoneMap n u a p ν r) ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1))))) =
      ∫ r in Ioi (0 : ℝ),
        ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
          H (rayMonotoneMap n u a p ν r) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu] with r hr hur
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hur p) (pow_nonneg hr.le _)),
      smul_eq_mul]
  rw [← h1, ← h2]
  exact hmap

/-! ### 6. Step 1 energy inequality $\mathcal{F}(u) \le \mathcal{F}(v)$ and uniqueness -/

private lemma integrableOn_ray_of_integrable {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g volume) :
    ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      IntegrableOn (fun r ↦ r ^ (n - 1) * g (r • (ν : EuclideanSpace ℝ (Fin n))))
        (Ioi 0) volume := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere g hg).1
  filter_upwards [hprod.prod_right_ae] with ν hν
  rw [finrank_euclideanSpace_fin] at hν
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul'
    ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hν
  refine (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr (hν.congr ?_)
  refine Eventually.of_forall fun r ↦ ?_
  dsimp only [Function.comp_def]
  rw [ENNReal.toReal_ofReal (pow_nonneg r.2.le _), smul_eq_mul]

private lemma integrable_ray_integral_of_integrable {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g volume) :
    Integrable (fun ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * g (r • (ν : EuclideanSpace ℝ (Fin n))))
      volume.toSphere := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere g hg).1
  refine hprod.integral_prod_left.congr (Eventually.of_forall fun ν ↦ ?_)
  dsimp only
  rw [TauCeti.integral_volumeIoiPow _ (fun r ↦ g (r • (ν : EuclideanSpace ℝ (Fin n)))),
    finrank_euclideanSpace_fin]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [smul_eq_mul]

private lemma ray_energy_ineq_chain {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      (∫ r in Ioi (0 : ℝ),
          r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖
            (u (r • (ν : EuclideanSpace ℝ (Fin n))))) ≤
        (∫ r in Ioi (0 : ℝ),
          ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
            (F (max 0 r) a / a ^ p)) ∧
      (∫ r in Ioi (0 : ℝ),
          ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
            (F (max 0 r) a / a ^ p)) ≤
        (∫ r in Ioi (0 : ℝ),
          r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖
            (radialRearrangement n a p u (r • (ν : EuclideanSpace ℝ (Fin n))))) ∧
      (∫ r in Ioi (0 : ℝ),
          r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖
            (radialRearrangement n a p u (r • (ν : EuclideanSpace ℝ (Fin n))))) =
        (∫ r in Ioi (0 : ℝ),
          ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
            (F (max 0 (rayMonotoneMap n u a p ν r)) a / a ^ p)) ∧
      IntegrableOn (fun r ↦ ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
          (F (max 0 r) a / a ^ p)) (Ioi 0) volume ∧
      IntegrableOn (fun r ↦ ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
          (F (max 0 (rayMonotoneMap n u a p ν r)) a / a ^ p)) (Ioi 0) volume := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  obtain ⟨hu_bd, _⟩ := mem_radialConstraintSet_iff.mp hu
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hint_u : Integrable (fun x ↦ F ‖x‖ (u x)) volume :=
    integrable_of_mem_radialConstraintSet hF hdom hu
  have hint_rpow := integrable_rpow_of_mem_radialConstraintSet hp hu
  have hF0_Ioi : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), F r 0 = 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
      (hF.ae_map_zero_of_scaling_le hp hscale)
  have hscale_Ioi : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a :=
    ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hscale
  have hFa_ray : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * F r a) (Ioi 0) volume := by
    have hFa_int := (integrable_fun_norm_addHaar volume (f := fun r ↦ F r a)).mp
      (integrable_caratheodory_const hF hdom ha.le)
    rw [finrank_euclideanSpace_fin] at hFa_int
    exact hFa_int.congr_fun (fun _ _ ↦ smul_eq_mul _ _) measurableSet_Ioi
  let H : ℝ → ℝ := fun r ↦ F (max 0 r) a / a ^ p
  have hH_meas : Measurable H := (measurable_antitone_on_Ici (hF.antitoneOn ha.le)).div_const _
  have hρ₂_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1))) :=
    (measurable_const.mul (measurable_id.pow_const (n - 1))).ennreal_ofReal
  have hu_ae_ray : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ u (r • (ν : EuclideanSpace ℝ (Fin n))) ∧
          u (r • (ν : EuclideanSpace ℝ (Fin n))) ≤ a := by
    have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_toSphere_ae_Ioi_of_ae hu_bd
    filter_upwards [h1] with ν hν
    exact (ae_restrict_iff' measurableSet_Ioi).mpr hν
  have hv_ae_ray : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        radialRearrangement n a p u (r • (ν : EuclideanSpace ℝ (Fin n))) =
          (starSet n u a p).indicator (fun _ ↦ a) (r • (ν : EuclideanSpace ℝ (Fin n))) := by
    have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_toSphere_ae_Ioi_of_ae
      (radialRearrangement_ae_eq ha hp hu)
    filter_upwards [h1] with ν hν
    exact (ae_restrict_iff' measurableSet_Ioi).mpr hν
  have hint_rpow_ray : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      IntegrableOn (fun r ↦ (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1))
        (Ioi 0) volume := by
    filter_upwards [integrableOn_ray_of_integrable hint_rpow] with ν hν
    exact hν.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  filter_upwards [hu_ae_ray, hv_ae_ray, hint_rpow_ray, integrableOn_ray_of_integrable hint_u] with
    ν hu_ν hv_ν hint_rpow_ν hint_u_ν
  have hu_nonneg_ν := hu_ν.mono fun _ h ↦ h.1
  have hpush := integral_rayMonotoneMap_pushforward ha hint_rpow_ν hu_nonneg_ν hH_meas
  have hnorm_ray : ∀ r : ℝ, 0 < r → ‖r • (ν : EuclideanSpace ℝ (Fin n))‖ = r := fun r hr ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere ν, mul_one, Real.norm_of_nonneg hr.le]
  have hv_ray_eq : (∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖
        (radialRearrangement n a p u (r • (ν : EuclideanSpace ℝ (Fin n))))) =
      ∫ r in Ioi (0 : ℝ), ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
        H (rayMonotoneMap n u a p ν r) := by
    rw [← hpush]
    have h1 : (∫ r in Ioi (0 : ℝ),
        r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖
          (radialRearrangement n a p u (r • (ν : EuclideanSpace ℝ (Fin n))))) =
        ∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) (starRadius n u a p ν)).indicator
          (fun s ↦ s ^ (n - 1) * F s a) r := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hv_ν, hF0_Ioi] with r hr hvr hr0
      rw [hnorm_ray r hr, hvr]
      by_cases hlt : r < starRadius n u a p ν
      · have hmem := (smul_mem_starSet_iff hr (u := u) (a := a) (p := p)).mpr hlt
        simp [mem_Ioo.mpr ⟨hr, hlt⟩, hmem]
      · have hnot : r • (ν : EuclideanSpace ℝ (Fin n)) ∉ starSet n u a p :=
          fun h ↦ hlt ((smul_mem_starSet_iff hr).mp h)
        have hnotIoo : r ∉ Ioo (0 : ℝ) (starRadius n u a p ν) := fun h ↦ hlt h.2
        simp [hnotIoo, hnot, hr0]
    rw [h1, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [H]
    rw [max_eq_right hs.1.le]
    field_simp [hap_pos.ne']
  have hmid_int : IntegrableOn
      (fun r ↦ ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) * H r)
      (Ioi 0) volume := by
    refine hFa_ray.mono' (hint_rpow_ν.aestronglyMeasurable.mul hH_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_ν] with r hr hur
    dsimp only [H]
    rw [max_eq_right hr.le]
    have hnonneg : 0 ≤ ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
        (F r a / a ^ p) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hur.1 p) (pow_nonneg hr.le _))
        (div_nonneg (hF.nonneg hr.le ha.le) hap_pos.le)
    rw [Real.norm_of_nonneg hnonneg]
    have hdiv_le : (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p / a ^ p ≤ 1 :=
      (div_le_one hap_pos).mpr (Real.rpow_le_rpow hur.1 hur.2 hp.le)
    calc ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) * (F r a / a ^ p)
        = ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p / a ^ p) * (r ^ (n - 1) * F r a) := by
          ring
      _ ≤ 1 * (r ^ (n - 1) * F r a) :=
          mul_le_mul_of_nonneg_right hdiv_le
            (mul_nonneg (pow_nonneg hr.le _) (hF.nonneg hr.le ha.le))
      _ = r ^ (n - 1) * F r a := one_mul _
  have hT_int : IntegrableOn
      (fun r ↦ ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
        H (rayMonotoneMap n u a p ν r)) (Ioi 0) volume := by
    have hmp := measurePreserving_rayMonotoneMap ha hint_rpow_ν hu_nonneg_ν
    have hH_int_μ₂ : Integrable H
        ((volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))).withDensity
          (fun s ↦ ENNReal.ofReal (a ^ p * s ^ (n - 1)))) := by
      rw [integrable_withDensity_iff hρ₂_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hFa_ray.mono_set Ioo_subset_Ioi_self).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [H]
      rw [max_eq_right hs.1.le,
        ENNReal.toReal_ofReal (mul_nonneg hap_pos.le (pow_nonneg hs.1.le _))]
      field_simp [hap_pos.ne']
    have hcomp_int := hmp.integrable_comp_of_integrable hH_int_μ₂
    rw [integrable_withDensity_iff_integrable_smul₀'
      hint_rpow_ν.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hcomp_int
    refine hcomp_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg_ν] with r hr hur
    dsimp only [Function.comp_def]
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hur p) (pow_nonneg hr.le _)),
      smul_eq_mul]
  have h1_le : (∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖
        (u (r • (ν : EuclideanSpace ℝ (Fin n))))) ≤
      ∫ r in Ioi (0 : ℝ), ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) * H r := by
    refine integral_mono_ae hint_u_ν hmid_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_ν, hscale_Ioi] with r hr hur hsc
    dsimp only [H]
    rw [hnorm_ray r hr, max_eq_right hr.le]
    let l := u (r • (ν : EuclideanSpace ℝ (Fin n))) / a
    have hsc_l := hsc l ⟨div_nonneg hur.1 ha.le, (div_le_one ha).mpr hur.2⟩
    have hla : l * a = u (r • (ν : EuclideanSpace ℝ (Fin n))) := div_mul_cancel₀ _ ha.ne'
    rw [hla, Real.div_rpow hur.1 ha.le] at hsc_l
    calc r ^ (n - 1) * F r (u (r • (ν : EuclideanSpace ℝ (Fin n))))
        ≤ r ^ (n - 1) * ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p / a ^ p * F r a) :=
          mul_le_mul_of_nonneg_left hsc_l (pow_nonneg hr.le _)
      _ = ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) * (F r a / a ^ p) := by
          ring
  have h2_le : (∫ r in Ioi (0 : ℝ),
      ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) * H r) ≤
      ∫ r in Ioi (0 : ℝ),
        r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖
          (radialRearrangement n a p u (r • (ν : EuclideanSpace ℝ (Fin n)))) := by
    rw [hv_ray_eq]
    refine integral_mono_ae hmid_int hT_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_ν] with r hr hur
    have hT_nn : 0 ≤ rayMonotoneMap n u a p ν r := rayMonotoneMap_nonneg ha hu_nonneg_ν r
    have hT_le := rayMonotoneMap_le_self ha hp hint_rpow_ν hu_ν hr.le
    dsimp only [H]
    rw [max_eq_right hr.le, max_eq_right hT_nn]
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hF.antitoneOn ha.le hT_nn hr.le hT_le) hap_pos.le)
      (mul_nonneg (Real.rpow_nonneg hur.1 p) (pow_nonneg hr.le _))
  exact ⟨h1_le, h2_le, hv_ray_eq, hmid_int, hT_int⟩

/-- Step 1 energy monotonicity inequality (Eq. (7)): under `IsDecreasingCaratheodory F`,
`HasRadialDomination n F`, and the scaling condition $F(r, \lambda a) \le \lambda^p F(r, a)$
for $\lambda \in [0, 1]$ at a.e. $r \ge 0$, every $u \in \mathrm{radialConstraintSet}\;n\;a\;p$
satisfies $\mathcal{F}(u) \le \mathcal{F}(\mathrm{radialRearrangement}\;n\;a\;p\;u)$. -/
theorem radialEnergyFunctional_le_radialRearrangement {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p) :
    radialEnergyFunctional n F p u ≤
      radialEnergyFunctional n F p (radialRearrangement n a p u) := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  have hint_u := integrable_of_mem_radialConstraintSet hF hdom hu
  have hint_v := integrable_of_mem_radialConstraintSet hF hdom
    (radialRearrangement_mem_radialConstraintSet ha hp hu)
  rw [radialEnergyFunctional_eq_integral, radialEnergyFunctional_eq_integral,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_u,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_v, finrank_euclideanSpace_fin]
  simp_rw [smul_eq_mul]
  refine integral_mono_ae (integrable_ray_integral_of_integrable hint_u)
    (integrable_ray_integral_of_integrable hint_v) ?_
  filter_upwards [ray_energy_ineq_chain ha hp hF hdom hscale hu] with ν hν
  exact hν.1.trans hν.2.1

private lemma ray_ae_eq_of_strictAntiOn {n : ℕ} [NeZero n] {F : ℝ → ℝ → ℝ}
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (hF : IsDecreasingCaratheodory F)
    (hstrict : StrictAntiOn (fun r ↦ F r a) (Ici 0))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hu_ν : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ u (r • (ν : EuclideanSpace ℝ (Fin n))) ∧ u (r • (ν : EuclideanSpace ℝ (Fin n))) ≤ a)
    (hint_rpow_ν : IntegrableOn
      (fun r ↦ (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) (Ioi 0) volume)
    (hmid_int : IntegrableOn
      (fun r ↦ ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
        (F (max 0 r) a / a ^ p)) (Ioi 0) volume)
    (hT_int : IntegrableOn
      (fun r ↦ ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
        (F (max 0 (rayMonotoneMap n u a p ν r)) a / a ^ p)) (Ioi 0) volume)
    (hmid_eq_T : (∫ r in Ioi (0 : ℝ),
        ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
          (F (max 0 r) a / a ^ p)) =
      ∫ r in Ioi (0 : ℝ),
        ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
          (F (max 0 (rayMonotoneMap n u a p ν r)) a / a ^ p)) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      u (r • (ν : EuclideanSpace ℝ (Fin n))) =
        (starSet n u a p).indicator (fun _ ↦ a) (r • (ν : EuclideanSpace ℝ (Fin n))) := by
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hu_nonneg_ν := hu_ν.mono fun _ h ↦ h.1
  let H : ℝ → ℝ := fun r ↦ F (max 0 r) a / a ^ p
  have hdiff_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r ↦
      ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
        H (rayMonotoneMap n u a p ν r) -
      ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) * H r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_ν] with r hr hur
    have hT_nn : 0 ≤ rayMonotoneMap n u a p ν r := rayMonotoneMap_nonneg ha hu_nonneg_ν r
    have hT_le := rayMonotoneMap_le_self ha hp hint_rpow_ν hu_ν hr.le
    dsimp only [H, Pi.zero_apply]
    rw [max_eq_right hr.le, max_eq_right hT_nn]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hF.antitoneOn ha.le hT_nn hr.le hT_le) hap_pos.le)
      (mul_nonneg (Real.rpow_nonneg hur.1 p) (pow_nonneg hr.le _)))
  have hdiff_zero : (∫ r in Ioi (0 : ℝ),
      (((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) *
        H (rayMonotoneMap n u a p ν r) -
      ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) * H r)) = 0 := by
    rw [integral_sub hT_int hmid_int, hmid_eq_T, sub_self]
  have hae_H_eq :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hT_int.sub hmid_int)).mp hdiff_zero
  have hae_T_eq : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      0 < u (r • (ν : EuclideanSpace ℝ (Fin n))) → rayMonotoneMap n u a p ν r = r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_ν, hae_H_eq] with r hr _ h0 hpos
    have hwt_pos : 0 < (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1) :=
      mul_pos (Real.rpow_pos_of_pos hpos p) (pow_pos hr _)
    have hH_eq : H (rayMonotoneMap n u a p ν r) = H r :=
      mul_left_cancel₀ hwt_pos.ne' (sub_eq_zero.mp h0)
    have hT_nn : 0 ≤ rayMonotoneMap n u a p ν r := rayMonotoneMap_nonneg ha hu_nonneg_ν r
    have hT_le := rayMonotoneMap_le_self ha hp hint_rpow_ν hu_ν hr.le
    dsimp only [H] at hH_eq
    rw [max_eq_right hT_nn, max_eq_right hr.le] at hH_eq
    have hF_eq : F (rayMonotoneMap n u a p ν r) a = F r a :=
      (div_left_inj₀ hap_pos.ne').mp hH_eq
    rcases lt_or_eq_of_le hT_le with hlt | heq_T
    · exact False.elim ((hstrict hT_nn hr.le hlt).ne' hF_eq)
    · exact heq_T
  have hne_κ : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ≠ starRadius n u a p ν :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  have hu_zero_ge : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      starRadius n u a p ν ≤ r → u (r • (ν : EuclideanSpace ℝ (Fin n))) = 0 := by
    filter_upwards [hu_ν, hae_T_eq, hne_κ] with r hur hTr hne hge
    by_contra hne0
    have hpos : 0 < u (r • (ν : EuclideanSpace ℝ (Fin n))) :=
      lt_of_le_of_ne hur.1 (Ne.symm hne0)
    have hle_κ : r ≤ starRadius n u a p ν :=
      (hTr hpos) ▸ rayMonotoneMap_le_starRadius ha hint_rpow_ν hu_nonneg_ν r
    exact hne (le_antisymm hle_κ hge)
  have hIoi_eq_Ioo : rayMass n u p ν =
      ∫ s in Ioo (0 : ℝ) (starRadius n u a p ν),
        (u (s • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * s ^ (n - 1) := by
    have hinter : Ioi (0 : ℝ) ∩ Ioo 0 (starRadius n u a p ν) =
        Ioo 0 (starRadius n u a p ν) := inter_eq_right.mpr Ioo_subset_Ioi_self
    rw [rayMass_def, ← hinter, ← setIntegral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_zero_ge] with r hr hr0
    by_cases hlt : r < starRadius n u a p ν
    · simp [mem_Ioo.mpr ⟨hr, hlt⟩]
    · have hnotIoo : r ∉ Ioo (0 : ℝ) (starRadius n u a p ν) := fun h ↦ hlt h.2
      simp [hnotIoo, hr0 (not_lt.mp hlt), Real.zero_rpow hp.ne']
  have hmass_nn : 0 ≤ rayMass n u p ν := rayMass_nonneg hu_nonneg_ν
  have hκ_nonneg : 0 ≤ starRadius n u a p ν := starRadius_nonneg ha hmass_nn
  have hIoo_a_eq : (∫ s in Ioo (0 : ℝ) (starRadius n u a p ν), a ^ p * s ^ (n - 1)) =
      rayMass n u p ν := by
    rw [integral_const_mul, integral_Ioo_pow_pred n hκ_nonneg,
      starRadius_pow_div ha hmass_nn, mul_div_cancel₀ _ hap_pos.ne']
  have hint_a_Ioo : IntegrableOn (fun s : ℝ ↦ a ^ p * s ^ (n - 1))
      (Ioo (0 : ℝ) (starRadius n u a p ν)) volume :=
    ((continuous_const.mul (continuous_pow (n - 1))).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint_u_Ioo : IntegrableOn
      (fun s ↦ (u (s • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * s ^ (n - 1))
      (Ioo (0 : ℝ) (starRadius n u a p ν)) volume :=
    hint_rpow_ν.mono_set Ioo_subset_Ioi_self
  have hu_eq_a_Ioo : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))),
      u (s • (ν : EuclideanSpace ℝ (Fin n))) = a := by
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (starRadius n u a p ν))] fun s ↦
        a ^ p * s ^ (n - 1) -
          (u (s • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * s ^ (n - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu_ν] with s hs hus
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hus.1 hus.2 hp.le) (pow_nonneg hs.1.le _))
    have hzero : (∫ s in Ioo (0 : ℝ) (starRadius n u a p ν),
        (a ^ p * s ^ (n - 1) -
          (u (s • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * s ^ (n - 1))) = 0 := by
      rw [integral_sub hint_a_Ioo hint_u_Ioo, hIoo_a_eq, hIoi_eq_Ioo, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (hint_a_Ioo.sub hint_u_Ioo)).mp hzero
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu_ν, hae0] with s hs hus h0
    have hpow_eq : (u (s • (ν : EuclideanSpace ℝ (Fin n)))) ^ p = a ^ p :=
      mul_right_cancel₀ (pow_pos hs.1 _).ne' (sub_eq_zero.mp h0).symm
    calc u (s • (ν : EuclideanSpace ℝ (Fin n)))
        = ((u (s • (ν : EuclideanSpace ℝ (Fin n)))) ^ p) ^ p⁻¹ :=
          (Real.rpow_rpow_inv hus.1 hp.ne').symm
      _ = (a ^ p) ^ p⁻¹ := by rw [hpow_eq]
      _ = a := Real.rpow_rpow_inv ha.le hp.ne'
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_zero_ge,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hu_eq_a_Ioo)] with
    r hr hu0 hua
  by_cases hlt : r < starRadius n u a p ν
  · rw [hua ⟨hr, hlt⟩, indicator_of_mem ((smul_mem_starSet_iff hr).mpr hlt)]
  · have hnot : r • (ν : EuclideanSpace ℝ (Fin n)) ∉ starSet n u a p :=
      fun h ↦ hlt ((smul_mem_starSet_iff hr).mp h)
    rw [hu0 (not_lt.mp hlt), indicator_of_notMem hnot]

/-- Equality characterization in Step 1: if $r \mapsto F(r, a)$ is strictly decreasing on
$[0, \infty)$ and $\mathcal{F}(u) = \mathcal{F}(\mathrm{radialRearrangement}\;n\;a\;p\;u)$, then
$u = \mathrm{radialRearrangement}\;n\;a\;p\;u$ in $L^p(\mathbb{R}^n)$. -/
theorem ae_eq_indicator_of_radialEnergyFunctional_eq_radialRearrangement {n : ℕ} [NeZero n]
    {F : ℝ → ℝ → ℝ} {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hF : IsDecreasingCaratheodory F) (hdom : HasRadialDomination n F)
    (hscale : ∀ᵐ r ∂(volume.restrict (Ici 0)), ∀ l ∈ Icc (0 : ℝ) 1, F r (l * a) ≤ l ^ p * F r a)
    (hstrict : StrictAntiOn (fun r ↦ F r a) (Ici 0))
    {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ radialConstraintSet n a p)
    (heq : radialEnergyFunctional n F p u =
      radialEnergyFunctional n F p (radialRearrangement n a p u)) :
    u = radialRearrangement n a p u := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  obtain ⟨hu_bd, _⟩ := mem_radialConstraintSet_iff.mp hu
  let v := radialRearrangement n a p u
  have hint_u := integrable_of_mem_radialConstraintSet hF hdom hu
  have hint_v := integrable_of_mem_radialConstraintSet hF hdom
    (radialRearrangement_mem_radialConstraintSet ha hp hu)
  have hint_rpow := integrable_rpow_of_mem_radialConstraintSet hp hu
  let φ_u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun ν ↦
    ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖ (u (r • (ν : EuclideanSpace ℝ (Fin n))))
  let φ_v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun ν ↦
    ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * F ‖r • (ν : EuclideanSpace ℝ (Fin n))‖ (v (r • (ν : EuclideanSpace ℝ (Fin n))))
  have hint_φu : Integrable φ_u volume.toSphere := integrable_ray_integral_of_integrable hint_u
  have hint_φv : Integrable φ_v volume.toSphere := integrable_ray_integral_of_integrable hint_v
  have hφ_int_eq : (∫ ν, φ_u ν ∂volume.toSphere) = ∫ ν, φ_v ν ∂volume.toSphere := by
    have h1 := heq
    rw [radialEnergyFunctional_eq_integral, radialEnergyFunctional_eq_integral,
      TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_u,
      TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_v, finrank_euclideanSpace_fin] at h1
    simpa only [φ_u, φ_v, smul_eq_mul] using h1
  have hchain := ray_energy_ineq_chain ha hp hF hdom hscale hu
  have hφ_ae_eq : φ_u =ᵐ[volume.toSphere] φ_v := by
    have hsub_nn : (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) ≤ᵐ[volume.toSphere]
        fun ν ↦ φ_v ν - φ_u ν :=
      hchain.mono fun _ h ↦ sub_nonneg.mpr (h.1.trans h.2.1)
    have hsub_zero : (∫ ν, (φ_v ν - φ_u ν) ∂volume.toSphere) = 0 := by
      rw [integral_sub hint_φv hint_φu, hφ_int_eq, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hsub_nn (hint_φv.sub hint_φu)).mp hsub_zero
    filter_upwards [hae0] with ν hν
    exact (sub_eq_zero.mp hν).symm
  have hu_ae_ray : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ u (r • (ν : EuclideanSpace ℝ (Fin n))) ∧
          u (r • (ν : EuclideanSpace ℝ (Fin n))) ≤ a := by
    have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_toSphere_ae_Ioi_of_ae hu_bd
    filter_upwards [h1] with ν hν
    exact (ae_restrict_iff' measurableSet_Ioi).mpr hν
  have hv_ae_ray : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        v (r • (ν : EuclideanSpace ℝ (Fin n))) =
          (starSet n u a p).indicator (fun _ ↦ a) (r • (ν : EuclideanSpace ℝ (Fin n))) := by
    have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_toSphere_ae_Ioi_of_ae
      (radialRearrangement_ae_eq ha hp hu)
    filter_upwards [h1] with ν hν
    exact (ae_restrict_iff' measurableSet_Ioi).mpr hν
  have hint_rpow_ray : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      IntegrableOn (fun r ↦ (u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1))
        (Ioi 0) volume := by
    filter_upwards [integrableOn_ray_of_integrable hint_rpow] with ν hν
    exact hν.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hray_uv_ae : ∀ᵐ (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        u (r • (ν : EuclideanSpace ℝ (Fin n))) = v (r • (ν : EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hchain, hφ_ae_eq, hu_ae_ray, hv_ae_ray, hint_rpow_ray] with
      ν ⟨h1_le, h2_le, hv_eq, hmid_int, hT_int⟩ hφ_eq hu_ν hv_ν hint_rpow_ν
    have hv_le_mid : φ_v ν ≤ ∫ r in Ioi (0 : ℝ),
        ((u (r • (ν : EuclideanSpace ℝ (Fin n)))) ^ p * r ^ (n - 1)) * (F (max 0 r) a / a ^ p) := by
      rw [← hφ_eq]; exact h1_le
    have hmid_eq_T := (le_antisymm hv_le_mid h2_le).symm.trans hv_eq
    filter_upwards [ray_ae_eq_of_strictAntiOn ha hp hF hstrict hu_ν hint_rpow_ν hmid_int hT_int
      hmid_eq_T, hv_ν] with r hur hvr
    exact hur.trans hvr.symm
  refine Lp.ext ?_
  have hmeas_ne : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | u x ≠ v x} :=
    (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable
      (Lp.stronglyMeasurable v).measurable).compl
  refine mem_ae_iff.mpr ?_
  change volume {x : EuclideanSpace ℝ (Fin n) | u x ≠ v x} = 0
  refine Measure.addHaar_eq_zero_of_ae_ray_notMem volume hmeas_ne ?_
  filter_upwards [hray_uv_ae] with ν hν
  have h1 : ∀ᵐ r : ℝ, 0 < r → u (r • (ν : EuclideanSpace ℝ (Fin n))) =
      v (r • (ν : EuclideanSpace ℝ (Fin n))) :=
    (ae_restrict_iff' measurableSet_Ioi).mp hν
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1] with r hr ⟨hrpos, hne⟩
  exact hne (hr hrpos)

end Papers.arxiv_0903_2826
