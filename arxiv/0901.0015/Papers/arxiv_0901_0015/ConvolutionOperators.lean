module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Maximum Entropy on
   Compact Groups", arXiv:0901.0015 (2009-03-29 revision), https://arxiv.org/abs/0901.0015, DOI:
   https://doi.org/10.3390/e11020222. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Papers.arxiv_0901_0015.Haar

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Convolution Operators, `L²(U)` Contraction, and Equicontinuity (Section 5 Support)

This module supplies the non-coset support predicate, convolution KL contraction inequalities,
inversion invariance, and the `L²(U)` Markov convolution operator with its equicontinuity and
Arzelà–Ascoli cluster-point analysis used in Theorem 17 (`compgr6.tex:711-749`) of Peter Harremoës,
"Maximum Entropy on Compact Groups" (`arXiv:0901.0015`, staged 2009-03-29 revision).

## Main declarations

- `HasNonCosetSupport`: `P.support` is contained in no left coset of a proper closed subgroup.
- `klDiv_mconv_haarProbMeasure_le_right`, `klDiv_mconv_haarProbMeasure_le_left`: data-processing
  monotonicity `D(P ∗ ν ‖ U) ≤ D(ν ‖ U)` and `D(ν ∗ P ‖ U) ≤ D(ν ‖ U)`.
- `convStep`: convolution operator `(u, z) ↦ ∫ p, u (p⁻¹ * z) dP`.
- `mconvPow_mconv_withDensity_haarProbMeasure`: pushforward of `U.withDensity g` under `P^{*n}`.
- `integral_sq_convStep_le`, `integral_sq_iterate_convStep_le`: `L²(U)` contraction of `convStep`.
- `tendsto_integral_sq_convStep_zero_of_continuous`: Arzelà–Ascoli + closed stabilizer proof that
  `∫ ((convStep P)^[n] h)^2 dU → 0` for mean-zero continuous `h` when `HasNonCosetSupport P`.

## Source correspondence

- `compgr6.tex:711-749` (Theorem 17): `HasNonCosetSupport`,
  `klDiv_mconv_haarProbMeasure_le_right`, `klDiv_mconv_haarProbMeasure_le_left`, and the
  `L²(U)`/equicontinuity infrastructure.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Non-coset support, inversion invariance, and KL contraction -/

section NonCosetAndContraction

/-- A Borel measure `P` on a topological group `G` has non-coset support if its support is not
contained in any coset `g • F` of a proper closed subgroup `(F : Subgroup G) ≠ ⊤`
(`compgr6.tex:712-714`). -/
def HasNonCosetSupport {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (P : Measure G) : Prop :=
  ∀ (F : ClosedSubgroup G) (g : G), (F : Subgroup G) ≠ ⊤ → ¬ (P.support ⊆ g • (F : Set G))

/-- Definitional unfolding of `HasNonCosetSupport`. -/
theorem hasNonCosetSupport_def {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (P : Measure G) :
    HasNonCosetSupport P =
      (∀ (F : ClosedSubgroup G) (g : G),
        (F : Subgroup G) ≠ ⊤ → ¬ (P.support ⊆ g • (F : Set G))) := by
  rfl

@[simp]
theorem hasNonCosetSupport_iff {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (P : Measure G) :
    HasNonCosetSupport P ↔
      ∀ (F : ClosedSubgroup G) (g : G),
        (F : Subgroup G) ≠ ⊤ → ¬ (P.support ⊆ g • (F : Set G)) := by
  rfl

theorem hasNonCosetSupport_inv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {P : Measure G} (hP : HasNonCosetSupport P) :
    HasNonCosetSupport P.inv := by
  intro F g hF hsub
  let H : Subgroup G :=
    { carrier := {x : G | g⁻¹ * x * g ∈ F}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change g⁻¹ * (x * y) * g ∈ F
        rw [show g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) by group]
        exact F.mul_mem hx hy
      inv_mem' := by
        intro x hx
        change g⁻¹ * x⁻¹ * g ∈ F
        rw [show g⁻¹ * x⁻¹ * g = (g⁻¹ * x * g)⁻¹ by group]
        exact F.inv_mem hx }
  have hH_closed : IsClosed (H : Set G) := by
    have hcont : Continuous fun x : G ↦ g⁻¹ * x * g := (continuous_const_mul g⁻¹).mul_const g
    change IsClosed ((fun x : G ↦ g⁻¹ * x * g) ⁻¹' (F : Set G))
    exact F.isClosed'.preimage hcont
  let F' : ClosedSubgroup G := ⟨H, hH_closed⟩
  have hF'_ne : (F' : Subgroup G) ≠ ⊤ := by
    intro htop; apply hF; ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hx : g * x * g⁻¹ ∈ (F' : Subgroup G) := by rw [htop]; trivial
    change g⁻¹ * (g * x * g⁻¹) * g ∈ F at hx
    change x ∈ F
    rwa [← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] at hx
  refine hP F' g⁻¹ hF'_ne fun x hx ↦ ?_
  have hxinv : x⁻¹ ∈ P.inv.support := by
    rw [Measure.mem_support_iff_forall] at hx ⊢
    intro U hU
    have hinter : Inv.inv ⁻¹' interior U ∈ 𝓝 x :=
      continuous_inv.continuousAt.preimage_mem_nhds (interior_mem_nhds.mpr hU)
    have hpos : 0 < P.inv (interior U) := by
      rw [Measure.inv_def,
        Measure.map_apply continuous_inv.measurable isOpen_interior.measurableSet]
      exact hx _ hinter
    exact hpos.trans_le (measure_mono interior_subset)
  obtain ⟨y, hyF, hy_eq⟩ := hsub hxinv
  have hy_eq' : g * y = x⁻¹ := hy_eq
  refine ⟨g * x, ?_, by simp [smul_eq_mul]⟩
  change g⁻¹ * (g * x) * g ∈ F
  have hinv_eq : x * g = y⁻¹ := by
    have h1 := congrArg Inv.inv hy_eq'
    rw [mul_inv_rev, inv_inv] at h1
    rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
  rw [show g⁻¹ * (g * x) * g = x * g by group, hinv_eq]
  exact F.inv_mem hyF

theorem mconv_inv_haar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] (μ ν : Measure G) [SFinite μ]
    [SFinite ν] : (μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv := by
  have hi : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  rw [Measure.inv_def, Measure.mconv, Measure.mconv, Measure.map_map hi measurable_mul,
    show ((fun x : G ↦ x⁻¹) ∘ fun p : G × G ↦ p.1 * p.2) = (fun p : G × G ↦ p.1 * p.2) ∘
      Prod.swap ∘ Prod.map Inv.inv Inv.inv from funext fun ⟨_, _⟩ ↦ mul_inv_rev _ _,
    ← Measure.map_map measurable_mul (measurable_swap.comp (hi.prodMap hi)),
    ← Measure.map_map measurable_swap (hi.prodMap hi),
    ← Measure.map_prod_map μ ν hi hi, Measure.prod_swap, ← Measure.inv_def, ← Measure.inv_def]

theorem mconvPow_inv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] (P : Measure G) [IsProbabilityMeasure P] :
    ∀ n : ℕ, (mconvPow P n).inv = mconvPow P.inv n
  | 0 => by
      rw [mconvPow_zero, mconvPow_zero, Measure.inv_def,
        Measure.map_dirac' continuous_inv.measurable, inv_one]
  | n + 1 => by
      have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
      have hprob : IsProbabilityMeasure P.inv :=
        ⟨by rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable .univ]; simp⟩
      rw [mconvPow_succ_right, mconv_inv_haar, mconvPow_inv P n, mconvPow_succ]

theorem klDiv_inv_haarProbMeasure {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] :
    klDiv μ.inv (Measure.haarProbMeasure G) = klDiv μ (Measure.haarProbMeasure G) := by
  let U := Measure.haarProbMeasure G
  have h1 : klDiv μ.inv U = klDiv (μ.map Inv.inv) (U.map Inv.inv) := by
    rw [Measure.inv_def, Measure.map_inv_eq_self U]
  rw [h1]
  refine le_antisymm (klDiv_map_le μ U continuous_inv.measurable) ?_
  have h2 := klDiv_map_le (μ.map Inv.inv) (U.map Inv.inv) continuous_inv.measurable
  rwa [Measure.map_map continuous_inv.measurable continuous_inv.measurable,
    Measure.map_map continuous_inv.measurable continuous_inv.measurable,
    show (Inv.inv ∘ Inv.inv : G → G) = id from funext inv_inv,
    Measure.map_id, Measure.map_id] at h2

/-- Left convolution by a probability measure `P` contracts KL divergence to `haarProbMeasure G`. -/
theorem klDiv_mconv_haarProbMeasure_le_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (P ν : Measure G) [IsProbabilityMeasure P] [IsProbabilityMeasure ν] :
    klDiv (P ∗ₘ ν) (Measure.haarProbMeasure G) ≤ klDiv ν (Measure.haarProbMeasure G) := by
  let U := Measure.haarProbMeasure G
  calc klDiv (P ∗ₘ ν) U
      = klDiv (P ∗ₘ ν) (P ∗ₘ U) := by rw [mconv_haarProbMeasure_right]
    _ = klDiv ((P.prod ν).map (fun q : G × G ↦ q.1 * q.2))
          ((P.prod U).map (fun q : G × G ↦ q.1 * q.2)) := by
        rw [Measure.mconv, Measure.mconv]
    _ ≤ klDiv (P.prod ν) (P.prod U) := klDiv_map_le _ _ measurable_mul
    _ = klDiv ν U := by simp

/-- Right convolution by a probability measure `P` contracts KL divergence to
`haarProbMeasure G`. -/
theorem klDiv_mconv_haarProbMeasure_le_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (ν P : Measure G) [IsProbabilityMeasure ν] [IsProbabilityMeasure P] :
    klDiv (ν ∗ₘ P) (Measure.haarProbMeasure G) ≤ klDiv ν (Measure.haarProbMeasure G) := by
  let U := Measure.haarProbMeasure G
  calc klDiv (ν ∗ₘ P) U
      = klDiv (ν ∗ₘ P) (U ∗ₘ P) := by rw [haarProbMeasure_mconv_left]
    _ = klDiv ((ν.prod P).map (fun q : G × G ↦ q.1 * q.2))
          ((U.prod P).map (fun q : G × G ↦ q.1 * q.2)) := by
        rw [Measure.mconv, Measure.mconv]
    _ ≤ klDiv (ν.prod P) (U.prod P) := klDiv_map_le _ _ measurable_mul
    _ = klDiv ν U := by simp

end NonCosetAndContraction

/-! ### 2. Markov convolution operator `convStep`, `L²(U)` contraction, and equicontinuity -/

section L2OperatorAndAscoli

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Dual Markov convolution operator `(convStep P u) z = ∫ p, u (p⁻¹ * z) dP` acting on real
functions on `G`, satisfying `P ∗ (U.withDensity g) = U.withDensity (convStep P g)`. -/
noncomputable def convStep (P : Measure G) (u : G → ℝ) (z : G) : ℝ :=
  ∫ p, u (p⁻¹ * z) ∂P

omit [CompactSpace G] in
private lemma integrable_conv_shift (P : Measure G) [IsFiniteMeasure P] {u : G → ℝ}
    (hu_meas : Measurable u) {M : ℝ} (hu_bd : ∀ x, |u x| ≤ M) (z : G) :
    Integrable (fun p : G ↦ u (p⁻¹ * z)) P := by
  refine Integrable.of_bound ?_ M (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hu_bd _)
  exact (hu_meas.comp (continuous_inv.measurable.mul_const z)).aestronglyMeasurable

omit [CompactSpace G] in
theorem abs_convStep_le (P : Measure G) [IsProbabilityMeasure P] {u : G → ℝ}
    (hu_meas : Measurable u) {M : ℝ} (hu_bd : ∀ x, |u x| ≤ M) (z : G) :
    |convStep P u z| ≤ M := by
  rw [convStep, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ p, ‖u (p⁻¹ * z)‖ ∂P
      ≤ ∫ _, M ∂P := integral_mono (integrable_conv_shift P hu_meas hu_bd z).norm
        (integrable_const M) fun p ↦ by simpa [Real.norm_eq_abs] using hu_bd _
    _ = M := by simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem convStep_nonneg (P : Measure G) {u : G → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (z : G) :
    0 ≤ convStep P u z :=
  integral_nonneg fun _ ↦ hu_nn _

omit [CompactSpace G] in
theorem convStep_sub_const (P : Measure G) [IsProbabilityMeasure P] {u : G → ℝ}
    (hu_meas : Measurable u) {M : ℝ} (hu_bd : ∀ x, |u x| ≤ M) (c : ℝ) :
    convStep P (fun x ↦ u x - c) = fun z ↦ convStep P u z - c := by
  ext z; dsimp only [convStep]
  rw [integral_sub (integrable_conv_shift P hu_meas hu_bd z) (integrable_const c),
    integral_const, probReal_univ, one_smul]

omit [CompactSpace G] in
theorem convStep_sub (P : Measure G) [IsFiniteMeasure P] {u v : G → ℝ}
    (hu_meas : Measurable u) {Mu : ℝ} (hu_bd : ∀ x, |u x| ≤ Mu)
    (hv_meas : Measurable v) {Mv : ℝ} (hv_bd : ∀ x, |v x| ≤ Mv) :
    convStep P (fun x ↦ u x - v x) = fun z ↦ convStep P u z - convStep P v z := by
  ext z
  exact integral_sub (integrable_conv_shift P hu_meas hu_bd z)
    (integrable_conv_shift P hv_meas hv_bd z)

omit [CompactSpace G] in
theorem measurable_convStep [MeasurableMul₂ G] (P : Measure G) [SFinite P] {u : G → ℝ}
    (hu_meas : Measurable u) : Measurable (convStep P u) := by
  have hm : Measurable (fun p : G × G ↦ u (p.1⁻¹ * p.2)) :=
    hu_meas.comp ((continuous_inv.measurable.comp measurable_fst).mul measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_left.measurable

omit [CompactSpace G] in
theorem iterate_convStep_bdd [MeasurableMul₂ G] (P : Measure G) [IsProbabilityMeasure P]
    {u : G → ℝ} (hu_meas : Measurable u) {M : ℝ} (hu_bd : ∀ x, |u x| ≤ M) :
    ∀ n : ℕ, Measurable ((convStep P)^[n] u) ∧ ∀ x, |(convStep P)^[n] u x| ≤ M
  | 0 => ⟨hu_meas, hu_bd⟩
  | n + 1 => by
      obtain ⟨hm, hbd⟩ := iterate_convStep_bdd P hu_meas hu_bd n
      rw [Function.iterate_succ_apply']
      exact ⟨measurable_convStep P hm, abs_convStep_le P hm hbd⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem iterate_convStep_nonneg (P : Measure G) {u : G → ℝ} (hu_nn : ∀ x, 0 ≤ u x) :
    ∀ n : ℕ, ∀ x, 0 ≤ (convStep P)^[n] u x
  | 0, x => hu_nn x
  | n + 1, x => by
      rw [Function.iterate_succ_apply']
      exact convStep_nonneg P (iterate_convStep_nonneg P hu_nn n) x

omit [CompactSpace G] in
theorem iterate_convStep_sub_one [MeasurableMul₂ G] (P : Measure G) [IsProbabilityMeasure P]
    {u : G → ℝ} (hu_meas : Measurable u) {M : ℝ} (hu_bd : ∀ x, |u x| ≤ M) :
    ∀ n : ℕ, (convStep P)^[n] (fun x ↦ u x - 1) = fun z ↦ (convStep P)^[n] u z - 1
  | 0 => rfl
  | n + 1 => by
      obtain ⟨hm, hbd⟩ := iterate_convStep_bdd P hu_meas hu_bd n
      rw [Function.iterate_succ_apply', iterate_convStep_sub_one P hu_meas hu_bd n]
      conv_rhs => rw [Function.iterate_succ_apply']
      exact convStep_sub_const P hm hbd 1

omit [CompactSpace G] in
theorem iterate_convStep_sub [MeasurableMul₂ G] (P : Measure G) [IsProbabilityMeasure P]
    {u v : G → ℝ} (hu_meas : Measurable u) {Mu : ℝ} (hu_bd : ∀ x, |u x| ≤ Mu)
    (hv_meas : Measurable v) {Mv : ℝ} (hv_bd : ∀ x, |v x| ≤ Mv) :
    ∀ n : ℕ, (convStep P)^[n] (fun x ↦ u x - v x) =
      fun z ↦ (convStep P)^[n] u z - (convStep P)^[n] v z
  | 0 => rfl
  | n + 1 => by
      obtain ⟨hmu, hbdu⟩ := iterate_convStep_bdd P hu_meas hu_bd n
      obtain ⟨hmv, hbdv⟩ := iterate_convStep_bdd P hv_meas hv_bd n
      rw [Function.iterate_succ_apply', iterate_convStep_sub P hu_meas hu_bd hv_meas hv_bd n]
      conv_rhs => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact convStep_sub P hmu hbdu hmv hbdv

theorem mconv_withDensity_haarProbMeasure [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] {g : G → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    P ∗ₘ (Measure.haarProbMeasure G).withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      (Measure.haarProbMeasure G).withDensity (fun z ↦ ENNReal.ofReal (convStep P g z)) := by
  let U := Measure.haarProbMeasure G
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_mconv hφ]
  conv_rhs =>
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (measurable_convStep P hg_meas).ennreal_ofReal.aemeasurable hφ.aemeasurable]
  have hrhs : ∀ z : G, ENNReal.ofReal (convStep P g z) =
      ∫⁻ p, ENNReal.ofReal (g (p⁻¹ * z)) ∂P := fun z ↦ by
    dsimp only [convStep]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_conv_shift P hg_meas hg_bd z)
      (ae_of_all _ fun p ↦ hg_nn _)
  simp_rw [Pi.mul_apply, hrhs]
  have hlhs : ∀ p : G, ∫⁻ y, φ (p * y) ∂(Measure.haarProbMeasure G).withDensity
        (fun x ↦ ENNReal.ofReal (g x)) =
      ∫⁻ z, ENNReal.ofReal (g (p⁻¹ * z)) * φ z ∂(Measure.haarProbMeasure G) := fun p ↦ by
    change ∫⁻ y, (φ ∘ fun y ↦ p * y) y ∂U.withDensity (fun x ↦ ENNReal.ofReal (g x)) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hg_meas.ennreal_ofReal.aemeasurable
      (hφ.comp (measurable_const_mul p)).aemeasurable]
    have hmul := MeasureTheory.lintegral_mul_left_eq_self (μ := U)
      (fun z ↦ ENNReal.ofReal (g (p⁻¹ * z)) * φ z) p
    simpa only [Function.comp_def, Pi.mul_apply, inv_mul_cancel_left] using hmul
  simp_rw [hlhs]
  have hmeas_pz : Measurable (fun q : G × G ↦ ENNReal.ofReal (g (q.1⁻¹ * q.2)) * φ q.2) :=
    (hg_meas.comp ((continuous_inv.measurable.comp measurable_fst).mul
      measurable_snd)).ennreal_ofReal.mul (hφ.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas_pz.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  exact lintegral_mul_const (φ z)
    ((hg_meas.comp (continuous_inv.measurable.mul_const z)).ennreal_ofReal)

theorem mconvPow_mconv_withDensity_haarProbMeasure [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] {g : G → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    ∀ n : ℕ, mconvPow P n ∗ₘ (Measure.haarProbMeasure G).withDensity
        (fun x ↦ ENNReal.ofReal (g x)) =
      (Measure.haarProbMeasure G).withDensity (fun z ↦ ENNReal.ofReal ((convStep P)^[n] g z))
  | 0 => by simp [mconvPow_zero]
  | n + 1 => by
      have ih := mconvPow_mconv_withDensity_haarProbMeasure P hg_meas hg_nn hg_bd n
      obtain ⟨hm, hbd⟩ := iterate_convStep_bdd P hg_meas hg_bd n
      have hnn := iterate_convStep_nonneg P hg_nn n
      rw [mconvPow_succ, Measure.mconv_assoc, ih,
        mconv_withDensity_haarProbMeasure P hm hnn hbd, Function.iterate_succ_apply']

private lemma sq_le_sq_of_abs_le {a M : ℝ} (h : |a| ≤ M) : a ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs a]
  exact pow_le_pow_left₀ (abs_nonneg a) h 2

theorem integral_sq_convStep_le [MeasurableMul₂ G] (P : Measure G) [IsProbabilityMeasure P]
    {u : G → ℝ} (hu_meas : Measurable u) {M : ℝ} (hu_bd : ∀ x, |u x| ≤ M) :
    ∫ z, (convStep P u z) ^ 2 ∂Measure.haarProbMeasure G ≤
      ∫ z, u z ^ 2 ∂Measure.haarProbMeasure G := by
  let U := Measure.haarProbMeasure G
  have hconv_meas : Measurable (convStep P u) := measurable_convStep P hu_meas
  have hint_lhs : Integrable (fun z ↦ (convStep P u z) ^ 2) U :=
    Integrable.of_bound (hconv_meas.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun z ↦
      by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq_of_abs_le (abs_convStep_le P hu_meas hu_bd z))
  have hint_prod : Integrable (fun q : G × G ↦ u (q.1⁻¹ * q.2) ^ 2) (P.prod U) :=
    Integrable.of_bound
      ((hu_meas.comp ((continuous_inv.measurable.comp measurable_fst).mul
        measurable_snd)).pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq_of_abs_le (hu_bd (q.1⁻¹ * q.2)))
  have hjensen : ∀ z : G, (convStep P u z) ^ 2 ≤ ∫ p, u (p⁻¹ * z) ^ 2 ∂P := fun z ↦ by
    have hshift := integrable_conv_shift P hu_meas hu_bd z
    have hshift2 : Integrable (fun p : G ↦ u (p⁻¹ * z) ^ 2) P :=
      Integrable.of_bound
        ((hu_meas.comp (continuous_inv.measurable.mul_const z)).pow_const 2).aestronglyMeasurable
        (M ^ 2) (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hu_bd (p⁻¹ * z)))
    set m : ℝ := convStep P u z
    have h0 : 0 ≤ ∫ p, (u (p⁻¹ * z) - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hid : (fun p : G ↦ (u (p⁻¹ * z) - m) ^ 2) =
        fun p ↦ (u (p⁻¹ * z) ^ 2 - (2 * m) * u (p⁻¹ * z)) + m ^ 2 := by
      ext p; ring
    rw [hid] at h0
    rw [integral_add (f := fun p ↦ u (p⁻¹ * z) ^ 2 - (2 * m) * u (p⁻¹ * z))
      (g := fun _ ↦ m ^ 2) (hshift2.sub (hshift.const_mul (2 * m))) (integrable_const _)] at h0
    rw [integral_sub (f := fun p ↦ u (p⁻¹ * z) ^ 2) (g := fun p ↦ (2 * m) * u (p⁻¹ * z))
      hshift2 (hshift.const_mul (2 * m))] at h0
    rw [integral_const_mul, integral_const, probReal_univ, one_smul] at h0
    change 0 ≤ (∫ p, u (p⁻¹ * z) ^ 2 ∂P) - 2 * m * m + m ^ 2 at h0
    linarith
  have hint_inner : Integrable (fun z ↦ ∫ p, u (p⁻¹ * z) ^ 2 ∂P) U := hint_prod.integral_prod_right
  calc ∫ z, (convStep P u z) ^ 2 ∂U
      ≤ ∫ z, ∫ p, u (p⁻¹ * z) ^ 2 ∂P ∂U := integral_mono hint_lhs hint_inner hjensen
    _ = ∫ p, ∫ z, u (p⁻¹ * z) ^ 2 ∂U ∂P := (integral_integral_swap hint_prod).symm
    _ = ∫ p, ∫ z, u z ^ 2 ∂U ∂P := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        exact MeasureTheory.integral_mul_left_eq_self (μ := U) (fun z ↦ u z ^ 2) p⁻¹
    _ = ∫ z, u z ^ 2 ∂U := by simp

theorem integral_sq_iterate_convStep_le [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] {u : G → ℝ} (hu_meas : Measurable u) {M : ℝ}
    (hu_bd : ∀ x, |u x| ≤ M) :
    ∀ n : ℕ, ∫ z, ((convStep P)^[n] u z) ^ 2 ∂Measure.haarProbMeasure G ≤
      ∫ z, u z ^ 2 ∂Measure.haarProbMeasure G
  | 0 => le_rfl
  | n + 1 => by
      obtain ⟨hm, hbd⟩ := iterate_convStep_bdd P hu_meas hu_bd n
      rw [Function.iterate_succ_apply']
      exact (integral_sq_convStep_le P hm hbd).trans
        (integral_sq_iterate_convStep_le P hu_meas hu_bd n)

private lemma continuous_convStep (P : Measure G) [IsFiniteMeasure P] (u : C(G, ℝ)) :
    Continuous (convStep P u) := by
  let Φ : C(G, C(G, ℝ)) := ContinuousMap.curry ⟨fun q : G × G ↦ u (q.2⁻¹ * q.1), by fun_prop⟩
  have hc : ∀ ψ : C(G, ℝ), Integrable ψ P := fun ψ ↦
    Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
      (ae_of_all _ fun p ↦ ψ.norm_coe_le_norm p)
  let L : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun ψ := ∫ p, ψ p ∂P
      map_add' ψ₁ ψ₂ := integral_add (hc ψ₁) (hc ψ₂)
      map_smul' c ψ := integral_smul c ψ } (P.real Set.univ) fun ψ ↦
    (norm_integral_le_integral_norm _).trans <| (integral_mono (hc ψ).norm (integrable_const _)
      fun p ↦ ψ.norm_coe_le_norm p).trans_eq (by simp [smul_eq_mul])
  exact (L.continuous.comp Φ.continuous).congr fun _ ↦ rfl

private noncomputable def convMap (P : Measure G) [IsFiniteMeasure P] (u : C(G, ℝ)) : C(G, ℝ) :=
  ⟨convStep P u, continuous_convStep P u⟩

private lemma convMap_iterate (P : Measure G) [IsFiniteMeasure P] (u : C(G, ℝ)) :
    ∀ n : ℕ, ⇑((convMap P)^[n] u) = (convStep P)^[n] ⇑u
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change convStep P ⇑((convMap P)^[n] u) = _
      rw [convMap_iterate P u n]

omit [Group G] [IsTopologicalGroup G] in
private lemma integrable_continuous_shift (μ : Measure G) [IsFiniteMeasure μ] (v : C(G, ℝ))
    (f : G → G) (hf : Measurable f) : Integrable (fun p : G ↦ v (f p)) μ :=
  Integrable.of_bound (v.continuous.measurable.comp hf).aestronglyMeasurable ‖v‖
    (ae_of_all _ fun p ↦ v.norm_coe_le_norm (f p))

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma abs_coe_le_norm (u : C(G, ℝ)) (z : G) : |u z| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using u.norm_coe_le_norm z

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma abs_sub_coe_le_dist (w v : C(G, ℝ)) (z : G) : |w z - v z| ≤ dist w v := by
  simpa [Real.norm_eq_abs, dist_eq_norm] using ContinuousMap.norm_coe_le_norm (w - v) z

private lemma equicontinuous_iterate_convMap (P : Measure G) [IsProbabilityMeasure P]
    (h : C(G, ℝ)) : Equicontinuous (fun n : ℕ ↦ ⇑((convMap P)^[n] h)) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let W₀ : Set (G × G) := {q : G × G | |h (q.1 * q.2) - h q.1| < ε}
  have hW₀_open : IsOpen W₀ := isOpen_lt
    ((h.continuous.comp continuous_mul).sub (h.continuous.comp continuous_fst)).abs
    continuous_const
  have hW₀_sub : (Set.univ : Set G) ×ˢ ({(1 : G)} : Set G) ⊆ W₀ := by
    rintro ⟨w, δ⟩ ⟨_, h1⟩
    have h1' : δ = 1 := Set.mem_singleton_iff.mp h1
    simpa [W₀, h1'] using hε
  obtain ⟨u0, v0, _, hv0_open, hu0_univ, hv0_one, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW₀_open hW₀_sub
  have h1_mem : (1 : G) ∈ v0 := hv0_one (Set.mem_singleton 1)
  let V : Set G := (fun y : G ↦ x⁻¹ * y) ⁻¹' v0
  have hV_open : IsOpen V := hv0_open.preimage (continuous_const_mul x⁻¹)
  refine Filter.eventually_of_mem (hV_open.mem_nhds (by simpa [V] using h1_mem)) fun y hy n ↦ ?_
  have hδ : x⁻¹ * y ∈ v0 := hy
  have hlt_eps : ∀ k : ℕ, ∀ z : G,
      |((convMap P)^[k] h) (z * (x⁻¹ * y)) - ((convMap P)^[k] h) z| < ε := by
    intro k
    induction k with
    | zero =>
        intro z
        change (z, x⁻¹ * y) ∈ W₀
        exact hprod ⟨hu0_univ (Set.mem_univ z), hδ⟩
    | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply']
        let f₁ : G → ℝ := fun p ↦ ((convMap P)^[k] h) (p⁻¹ * (z * (x⁻¹ * y)))
        let f₂ : G → ℝ := fun p ↦ ((convMap P)^[k] h) (p⁻¹ * z)
        let ψ : G → ℝ := fun p ↦ |f₁ p - f₂ p|
        have hf1_cont : Continuous f₁ :=
          ((convMap P)^[k] h).continuous.comp (continuous_inv.mul continuous_const)
        have hf2_cont : Continuous f₂ :=
          ((convMap P)^[k] h).continuous.comp (continuous_inv.mul continuous_const)
        have hψ_cont : Continuous ψ := (hf1_cont.sub hf2_cont).abs
        have hψ_lt : ∀ p : G, ψ p < ε := fun p ↦ by
          dsimp [ψ, f₁, f₂]; rw [← mul_assoc]; exact ih (p⁻¹ * z)
        obtain ⟨p₀, -, hp₀_max⟩ :=
          isCompact_univ.exists_isMaxOn Set.univ_nonempty hψ_cont.continuousOn
        have hint1 : Integrable f₁ P := integrable_continuous_shift P ((convMap P)^[k] h) _
          (continuous_inv.measurable.mul_const _)
        have hint2 : Integrable f₂ P := integrable_continuous_shift P ((convMap P)^[k] h) _
          (continuous_inv.measurable.mul_const _)
        have hψ_int : Integrable ψ P := (hint1.sub hint2).abs
        change |∫ p, f₁ p ∂P - ∫ p, f₂ p ∂P| < ε
        rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
        calc ‖∫ p, f₁ p - f₂ p ∂P‖
            ≤ ∫ p, ψ p ∂P := norm_integral_le_integral_norm _
          _ ≤ ∫ _, ψ p₀ ∂P :=
              integral_mono hψ_int (integrable_const _) fun p ↦ hp₀_max (Set.mem_univ p)
          _ = ψ p₀ := by simp
          _ < ε := hψ_lt p₀
  rw [Real.dist_eq, abs_sub_comm]
  simpa [mul_inv_cancel_left] using hlt_eps n x

private lemma variance_inner_eq (u : C(G, ℝ)) (p q : G) :
    ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂Measure.haarProbMeasure G =
      2 * (∫ z, u z ^ 2 ∂Measure.haarProbMeasure G) -
        2 * ∫ z, u (p⁻¹ * z) * u (q⁻¹ * z) ∂Measure.haarProbMeasure G := by
  let U := Measure.haarProbMeasure G
  have h2 : ∀ r : G, Integrable (fun z ↦ u (r⁻¹ * z) ^ 2) U := fun r ↦
    Integrable.of_bound ((u.continuous.comp
      (continuous_const_mul r⁻¹)).pow 2).measurable.aestronglyMeasurable (‖u‖ ^ 2)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq_of_abs_le (abs_coe_le_norm u (r⁻¹ * z)))
  have h3 : Integrable (fun z ↦ 2 * (u (p⁻¹ * z) * u (q⁻¹ * z))) U :=
    Integrable.of_bound ((continuous_const.mul ((u.continuous.comp (continuous_const_mul p⁻¹)).mul
      (u.continuous.comp (continuous_const_mul q⁻¹)))).measurable).aestronglyMeasurable
      (2 * (‖u‖ * ‖u‖)) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_coe_le_norm u _) (abs_coe_le_norm u _)
          (abs_nonneg _) (norm_nonneg _)) (by norm_num))
  have h2sum : Integrable (fun z ↦ u (p⁻¹ * z) ^ 2 + u (q⁻¹ * z) ^ 2) U :=
    Integrable.of_bound ((((u.continuous.comp (continuous_const_mul p⁻¹)).pow 2).add
      ((u.continuous.comp (continuous_const_mul q⁻¹)).pow 2)).measurable).aestronglyMeasurable
      (‖u‖ ^ 2 + ‖u‖ ^ 2) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add
          (by simpa [abs_of_nonneg (sq_nonneg (u (p⁻¹ * z)))] using
            sq_le_sq_of_abs_le (abs_coe_le_norm u (p⁻¹ * z)))
          (by simpa [abs_of_nonneg (sq_nonneg (u (q⁻¹ * z)))] using
            sq_le_sq_of_abs_le (abs_coe_le_norm u (q⁻¹ * z)))))
  have hexp : (fun z : G ↦ (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2) =
      fun z ↦ u (p⁻¹ * z) ^ 2 + u (q⁻¹ * z) ^ 2 - 2 * (u (p⁻¹ * z) * u (q⁻¹ * z)) := by
    ext z; ring
  rw [hexp, integral_sub h2sum h3,
    integral_add (f := fun z ↦ u (p⁻¹ * z) ^ 2) (g := fun z ↦ u (q⁻¹ * z) ^ 2) (h2 p) (h2 q),
    integral_const_mul]
  have hp : ∫ z, u (p⁻¹ * z) ^ 2 ∂U = ∫ z, u z ^ 2 ∂U :=
    MeasureTheory.integral_mul_left_eq_self (μ := U) (fun z ↦ u z ^ 2) p⁻¹
  have hq : ∫ z, u (q⁻¹ * z) ^ 2 ∂U = ∫ z, u z ^ 2 ∂U :=
    MeasureTheory.integral_mul_left_eq_self (μ := U) (fun z ↦ u z ^ 2) q⁻¹
  rw [hp, hq]; ring

private lemma continuous_cross_integral (u : C(G, ℝ)) (p : G) :
    Continuous fun q : G ↦ ∫ z, u (p⁻¹ * z) * u (q⁻¹ * z) ∂Measure.haarProbMeasure G := by
  let U := Measure.haarProbMeasure G
  let Φ : C(G, C(G, ℝ)) := ContinuousMap.curry
    ⟨fun r : G × G ↦ u (p⁻¹ * r.2) * u (r.1⁻¹ * r.2), by fun_prop⟩
  have hc : ∀ ψ : C(G, ℝ), Integrable ψ U := fun ψ ↦
    Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
      (ae_of_all _ fun z ↦ ψ.norm_coe_le_norm z)
  let L : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun ψ := ∫ z, ψ z ∂U, map_add' ψ₁ ψ₂ := integral_add (hc ψ₁) (hc ψ₂),
      map_smul' c ψ := integral_smul c ψ } (U.real Set.univ) fun ψ ↦
    (norm_integral_le_integral_norm _).trans <| (integral_mono (hc ψ).norm
      (integrable_const _) fun z ↦ ψ.norm_coe_le_norm z).trans_eq (by simp [smul_eq_mul])
  exact (L.continuous.comp Φ.continuous).congr fun _ ↦ rfl

private lemma continuous_convStep_mul_integral (P : Measure G) [IsProbabilityMeasure P]
    (u : C(G, ℝ)) :
    Continuous fun p : G ↦ ∫ z, u (p⁻¹ * z) * convStep P u z ∂Measure.haarProbMeasure G := by
  let U := Measure.haarProbMeasure G
  let Φ : C(G, C(G, ℝ)) := ContinuousMap.curry
    ⟨fun r : G × G ↦ u (r.1⁻¹ * r.2) * convStep P u r.2,
      (u.continuous.comp ((continuous_inv.comp continuous_fst).mul continuous_snd)).mul
        ((continuous_convStep P u).comp continuous_snd)⟩
  have hc : ∀ ψ : C(G, ℝ), Integrable ψ U := fun ψ ↦
    Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
      (ae_of_all _ fun z ↦ ψ.norm_coe_le_norm z)
  let L : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun ψ := ∫ z, ψ z ∂U, map_add' ψ₁ ψ₂ := integral_add (hc ψ₁) (hc ψ₂),
      map_smul' c ψ := integral_smul c ψ } (U.real Set.univ) fun ψ ↦
    (norm_integral_le_integral_norm _).trans <| (integral_mono (hc ψ).norm
      (integrable_const _) fun z ↦ ψ.norm_coe_le_norm z).trans_eq (by simp [smul_eq_mul])
  exact (L.continuous.comp Φ.continuous).congr fun _ ↦ rfl

private lemma variance_identity_continuous [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] (u : C(G, ℝ)) :
    ∫ p, ∫ q, ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂Measure.haarProbMeasure G ∂P ∂P =
      2 * ((∫ z, u z ^ 2 ∂Measure.haarProbMeasure G) -
        ∫ z, (convStep P u z) ^ 2 ∂Measure.haarProbMeasure G) := by
  let U := Measure.haarProbMeasure G
  simp_rw [variance_inner_eq u]
  have h_prod_int : ∀ p : G,
      Integrable (fun r : G × G ↦ u (p⁻¹ * r.2) * u (r.1⁻¹ * r.2)) (P.prod U) := fun p ↦
    Integrable.of_bound ((u.continuous.measurable.comp
      ((measurable_const_mul p⁻¹).comp measurable_snd)).mul (u.continuous.measurable.comp
      ((continuous_inv.measurable.comp measurable_fst).mul measurable_snd))).aestronglyMeasurable
      (‖u‖ * ‖u‖) (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_coe_le_norm u _) (abs_coe_le_norm u _)
          (abs_nonneg _) (norm_nonneg _))
  have h_mid : ∀ p : G,
      ∫ q, (2 * (∫ z, u z ^ 2 ∂Measure.haarProbMeasure G) -
        2 * ∫ z, u (p⁻¹ * z) * u (q⁻¹ * z) ∂Measure.haarProbMeasure G) ∂P =
        2 * (∫ z, u z ^ 2 ∂U) - 2 * ∫ z, u (p⁻¹ * z) * convStep P u z ∂U := fun p ↦ by
    have hq_int : Integrable (fun q : G ↦ 2 * ∫ z, u (p⁻¹ * z) * u (q⁻¹ * z) ∂U) P :=
      Integrable.of_bound
        (continuous_const.mul (continuous_cross_integral u p)).measurable.aestronglyMeasurable
        (2 * (‖u‖ * ‖u‖)) (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hint : Integrable (fun z ↦ ‖u (p⁻¹ * z) * u (q⁻¹ * z)‖) U :=
            Integrable.of_bound (((u.continuous.comp (continuous_const_mul p⁻¹)).mul
              (u.continuous.comp (continuous_const_mul q⁻¹))).norm.measurable).aestronglyMeasurable
              (‖u‖ * ‖u‖) (ae_of_all _ fun z ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (abs_coe_le_norm u _) (abs_coe_le_norm u _)
                  (abs_nonneg _) (norm_nonneg _))
          calc ∫ z, ‖u (p⁻¹ * z) * u (q⁻¹ * z)‖ ∂U
              ≤ ∫ _, ‖u‖ * ‖u‖ ∂U := integral_mono hint (integrable_const _) fun z ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (abs_coe_le_norm u _) (abs_coe_le_norm u _)
                  (abs_nonneg _) (norm_nonneg _)
            _ = ‖u‖ * ‖u‖ := by simp)
    rw [integral_sub (integrable_const _) hq_int, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_integral_swap (h_prod_int p)]
    congr 2; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [integral_const_mul]; rfl
  simp_rw [h_mid]
  have hp_int : Integrable (fun p : G ↦ 2 * ∫ z, u (p⁻¹ * z) * convStep P u z ∂U) P :=
    Integrable.of_bound
      (continuous_const.mul (continuous_convStep_mul_integral P u)).measurable.aestronglyMeasurable
      (2 * (‖u‖ * ‖u‖)) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint : Integrable (fun z ↦ ‖u (p⁻¹ * z) * convStep P u z‖) U :=
          Integrable.of_bound (((u.continuous.comp (continuous_const_mul p⁻¹)).mul
            (continuous_convStep P u)).norm.measurable).aestronglyMeasurable (‖u‖ * ‖u‖)
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (abs_coe_le_norm u _)
                (abs_convStep_le P u.continuous.measurable (abs_coe_le_norm u) z)
                (abs_nonneg _) (norm_nonneg _))
        calc ∫ z, ‖u (p⁻¹ * z) * convStep P u z‖ ∂U
            ≤ ∫ _, ‖u‖ * ‖u‖ ∂U := integral_mono hint (integrable_const _) fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (abs_coe_le_norm u _)
                (abs_convStep_le P u.continuous.measurable (abs_coe_le_norm u) z)
                (abs_nonneg _) (norm_nonneg _)
          _ = ‖u‖ * ‖u‖ := by simp)
  have hpu_int : Integrable (fun r : G × G ↦ u (r.1⁻¹ * r.2) * convStep P u r.2) (P.prod U) :=
    Integrable.of_bound ((u.continuous.measurable.comp ((continuous_inv.measurable.comp
      measurable_fst).mul measurable_snd)).mul ((continuous_convStep P
      u).measurable.comp measurable_snd)).aestronglyMeasurable (‖u‖ * ‖u‖)
      (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_coe_le_norm u _)
          (abs_convStep_le P u.continuous.measurable (abs_coe_le_norm u) r.2)
          (abs_nonneg _) (norm_nonneg _))
  rw [integral_sub (integrable_const _) hp_int, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_integral_swap hpu_int]
  have hlast : ∫ z, (∫ p, u (p⁻¹ * z) * convStep P u z ∂P) ∂U = ∫ z, convStep P u z ^ 2 ∂U := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [integral_mul_const, sq]; rfl
  rw [hlast]; ring

private lemma continuous_integral_convStep_zero [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] {h : C(G, ℝ)} (hh0 : ∫ z, h z ∂Measure.haarProbMeasure G = 0) :
    ∀ n : ℕ, ∫ z, (convMap P)^[n] h z ∂Measure.haarProbMeasure G = 0
  | 0 => hh0
  | n + 1 => by
      let U := Measure.haarProbMeasure G
      have ih := continuous_integral_convStep_zero P hh0 n
      rw [Function.iterate_succ_apply']
      change ∫ z, convStep P ⇑((convMap P)^[n] h) z ∂U = 0
      have hint_prod :
          Integrable (fun q : G × G ↦ ((convMap P)^[n] h) (q.1⁻¹ * q.2)) (P.prod U) :=
        Integrable.of_bound (((convMap P)^[n] h).continuous.measurable.comp
          ((continuous_inv.measurable.comp measurable_fst).mul
            measurable_snd)).aestronglyMeasurable ‖(convMap P)^[n] h‖
          (ae_of_all _ fun q ↦ ((convMap P)^[n] h).norm_coe_le_norm _)
      calc ∫ z, ∫ p, ((convMap P)^[n] h) (p⁻¹ * z) ∂P ∂U
          = ∫ p, ∫ z, ((convMap P)^[n] h) (p⁻¹ * z) ∂U ∂P := (integral_integral_swap hint_prod).symm
        _ = ∫ p, ∫ z, ((convMap P)^[n] h) z ∂U ∂P := by
            refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
            exact MeasureTheory.integral_mul_left_eq_self (μ := U) (⇑((convMap P)^[n] h)) p⁻¹
        _ = 0 := by
            simp_rw [show ∫ z, ((convMap P)^[n] h) z ∂U = 0 from ih, integral_zero]

/-- If `P` has non-coset support and `h ∈ C(G, ℝ)` has mean zero under `haarProbMeasure G`,
then `∫ ((convStep P)^[n] h)^2 dU → 0` as `n → ∞`. -/
theorem tendsto_integral_sq_convStep_zero_of_continuous [MeasurableMul₂ G] (P : Measure G)
    [IsProbabilityMeasure P] [P.Regular] (hsupp : HasNonCosetSupport P) (h : C(G, ℝ))
    (hh0 : ∫ z, h z ∂Measure.haarProbMeasure G = 0) :
    Tendsto (fun n : ℕ ↦ ∫ z, ((convStep P)^[n] ⇑h z) ^ 2 ∂Measure.haarProbMeasure G)
      atTop (𝓝 0) := by
  let U := Measure.haarProbMeasure G
  let seq : ℕ → C(G, ℝ) := fun n ↦ (convMap P)^[n] h
  let sqN : C(G, ℝ) → ℝ := fun u ↦ ∫ z, u z ^ 2 ∂U
  have hsq_anti : Antitone (fun n : ℕ ↦ sqN (seq n)) := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [seq, sqN]
    rw [Function.iterate_succ_apply']
    change ∫ z, (convStep P ⇑((convMap P)^[n] h) z) ^ 2 ∂U ≤
      ∫ z, ((convMap P)^[n] h z) ^ 2 ∂U
    exact integral_sq_convStep_le P ((convMap P)^[n] h).continuous.measurable
      (abs_coe_le_norm ((convMap P)^[n] h))
  let L : ℝ := ⨅ n : ℕ, sqN (seq n)
  have hsq_tendsto : Tendsto (fun n : ℕ ↦ sqN (seq n)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hsq_anti
      ⟨0, by rintro _ ⟨n, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hsq_succ_tendsto : Tendsto (fun n : ℕ ↦ sqN (convMap P (seq n))) atTop (𝓝 L) := by
    have h1 := hsq_tendsto.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, seq, Function.iterate_succ_apply'] using h1
  have hpt : ∀ x : G, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ n : ℕ, seq n x ∈ Q := fun x ↦ by
    refine ⟨Set.Icc (-‖h‖) ‖h‖, isCompact_Icc, fun n ↦ ?_⟩
    rw [Set.mem_Icc, ← abs_le]
    have hbd := (iterate_convStep_bdd P h.continuous.measurable (abs_coe_le_norm h) n).2 x
    dsimp only [seq]
    rw [convMap_iterate]
    exact hbd
  have hcomp : IsCompact (closure (Set.range seq)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous (equicontinuous_iterate_convMap P h) hpt
  obtain ⟨u, _, hu_clust⟩ := hcomp.exists_clusterPt (f := Filter.map seq atTop)
    (Filter.le_principal_iff.mpr
      (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
        subset_closure (Set.mem_range_self n))))
  have hu_ne : (𝓝 u ⊓ Filter.map seq atTop).NeBot := hu_clust
  have hcont_int : Continuous fun v : C(G, ℝ) ↦ ∫ z, v z ∂U := by
    have hc : ∀ ψ : C(G, ℝ), Integrable ψ U := fun ψ ↦
      Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
        (ae_of_all _ fun z ↦ ψ.norm_coe_le_norm z)
    let L0 : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun ψ := ∫ z, ψ z ∂U, map_add' ψ₁ ψ₂ := integral_add (hc ψ₁) (hc ψ₂),
        map_smul' c ψ := integral_smul c ψ } (U.real Set.univ) fun ψ ↦
      (norm_integral_le_integral_norm _).trans <| (integral_mono (hc ψ).norm (integrable_const _)
        fun z ↦ ψ.norm_coe_le_norm z).trans_eq (by simp [smul_eq_mul])
    exact L0.continuous
  have hcont_sq : Continuous sqN := by
    rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨min 1 (ε / (2 * (2 * ‖v‖ + 2))),
      lt_min zero_lt_one (div_pos hε (by positivity)), fun {w} hw ↦ ?_⟩
    have hw_norm : ∀ z : G, |w z + v z| ≤ 2 * ‖v‖ + 1 := fun z ↦ by
      have hwz : |w z - v z| ≤ dist w v := abs_sub_coe_le_dist w v z
      have hvz : |v z| ≤ ‖v‖ := abs_coe_le_norm v z
      have hw1 : dist w v < 1 := hw.trans_le (min_le_left _ _)
      rw [abs_le]
      constructor <;>
        linarith [(abs_le.mp hwz).1, (abs_le.mp hwz).2, (abs_le.mp hvz).1, (abs_le.mp hvz).2]
    have hdiff : |sqN w - sqN v| ≤ dist w v * (2 * ‖v‖ + 1) := by
      have hiw : Integrable (fun z ↦ w z ^ 2) U :=
        Integrable.of_bound (w.continuous.pow 2).measurable.aestronglyMeasurable (‖w‖ ^ 2)
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_le_sq_of_abs_le (abs_coe_le_norm w z))
      have hiv : Integrable (fun z ↦ v z ^ 2) U :=
        Integrable.of_bound (v.continuous.pow 2).measurable.aestronglyMeasurable (‖v‖ ^ 2)
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_le_sq_of_abs_le (abs_coe_le_norm v z))
      dsimp only [sqN]
      rw [← integral_sub hiw hiv, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ z, ‖w z ^ 2 - v z ^ 2‖ ∂U
          ≤ ∫ _, dist w v * (2 * ‖v‖ + 1) ∂U := by
            refine integral_mono (hiw.sub hiv).norm (integrable_const _) fun z ↦ ?_
            rw [Real.norm_eq_abs, show w z ^ 2 - v z ^ 2 = (w z - v z) * (w z + v z) by ring,
              abs_mul]
            exact mul_le_mul (abs_sub_coe_le_dist w v z) (hw_norm z) (abs_nonneg _) (by positivity)
        _ = dist w v * (2 * ‖v‖ + 1) := by simp
    rw [Real.dist_eq]
    have hbound : dist w v * (2 * ‖v‖ + 1) < ε := by
      have h2 : dist w v < ε / (2 * (2 * ‖v‖ + 2)) := hw.trans_le (min_le_right _ _)
      have hpos : 0 < 2 * ‖v‖ + 1 := by positivity
      calc dist w v * (2 * ‖v‖ + 1)
          < (ε / (2 * (2 * ‖v‖ + 2))) * (2 * ‖v‖ + 1) := mul_lt_mul_of_pos_right h2 hpos
        _ ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [norm_nonneg v]
        _ < ε := half_lt_self hε
    exact hdiff.trans_lt hbound
  have hcont_conv : Continuous (convMap P) := by
    rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {w} hw ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro z
    have hsub_eq : convMap P w z - convMap P v z = ∫ p, (w (p⁻¹ * z) - v (p⁻¹ * z)) ∂P := by
      have hw_int := integrable_continuous_shift P w _ (continuous_inv.measurable.mul_const z)
      have hv_int := integrable_continuous_shift P v _ (continuous_inv.measurable.mul_const z)
      exact (integral_sub hw_int hv_int).symm
    change ‖convMap P w z - convMap P v z‖ < ε
    rw [hsub_eq]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hint_diff : Integrable (fun p : G ↦ ‖w (p⁻¹ * z) - v (p⁻¹ * z)‖) P :=
      (integrable_continuous_shift P (w - v) _ (continuous_inv.measurable.mul_const z)).norm
    calc ∫ p, ‖w (p⁻¹ * z) - v (p⁻¹ * z)‖ ∂P
        ≤ ∫ _, dist w v ∂P := integral_mono hint_diff (integrable_const _) fun p ↦ by
          simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (w - v) (p⁻¹ * z)
      _ = dist w v := by simp
      _ < ε := hw
  have hu_int0 : ∫ z, u z ∂U = 0 := by
    have ht1 : Tendsto (fun v : C(G, ℝ) ↦ ∫ z, v z ∂U) (𝓝 u ⊓ Filter.map seq atTop)
        (𝓝 (∫ z, u z ∂U)) := hcont_int.continuousAt.tendsto.mono_left inf_le_left
    have ht2 : Tendsto (fun v : C(G, ℝ) ↦ ∫ z, v z ∂U) (Filter.map seq atTop) (𝓝 0) := by
      rw [Filter.Tendsto, Filter.map_map]
      exact tendsto_const_nhds.congr fun n ↦ (continuous_integral_convStep_zero P hh0 n).symm
    exact tendsto_nhds_unique ht1 (ht2.mono_left inf_le_right)
  have hu_sq : sqN u = L := by
    have ht1 : Tendsto sqN (𝓝 u ⊓ Filter.map seq atTop) (𝓝 (sqN u)) :=
      hcont_sq.continuousAt.tendsto.mono_left inf_le_left
    have ht2 : Tendsto sqN (Filter.map seq atTop) (𝓝 L) := by
      rw [Filter.Tendsto, Filter.map_map]
      exact hsq_tendsto
    exact tendsto_nhds_unique ht1 (ht2.mono_left inf_le_right)
  have hcu_sq : sqN (convMap P u) = L := by
    have ht1 : Tendsto (fun v ↦ sqN (convMap P v)) (𝓝 u ⊓ Filter.map seq atTop)
        (𝓝 (sqN (convMap P u))) :=
      (hcont_sq.comp hcont_conv).continuousAt.tendsto.mono_left inf_le_left
    have ht2 : Tendsto (fun v ↦ sqN (convMap P v)) (Filter.map seq atTop) (𝓝 L) := by
      rw [Filter.Tendsto, Filter.map_map]
      exact hsq_succ_tendsto
    exact tendsto_nhds_unique ht1 (ht2.mono_left inf_le_right)
  have hvar0 : ∫ p, ∫ q, ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U ∂P ∂P = 0 := by
    rw [variance_identity_continuous P u]
    change 2 * (sqN u - sqN (convMap P u)) = 0
    rw [hu_sq, hcu_sq, sub_self, mul_zero]
  have hinner_cont : ∀ p q : G, Continuous fun z : G ↦ (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 :=
    fun p q ↦ ((u.continuous.comp (continuous_const_mul p⁻¹)).sub
      (u.continuous.comp (continuous_const_mul q⁻¹))).pow 2
  have hΦ_joint_cont :
      Continuous fun r : G × G ↦ ∫ z, (u (r.1⁻¹ * z) - u (r.2⁻¹ * z)) ^ 2 ∂U := by
    let Φ : C(G × G, C(G, ℝ)) := ContinuousMap.curry
      ⟨fun w : (G × G) × G ↦ (u (w.1.1⁻¹ * w.2) - u (w.1.2⁻¹ * w.2)) ^ 2, by fun_prop⟩
    have hc : ∀ ψ : C(G, ℝ), Integrable ψ U := fun ψ ↦
      Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
        (ae_of_all _ fun z ↦ ψ.norm_coe_le_norm z)
    let L0 : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun ψ := ∫ z, ψ z ∂U, map_add' ψ₁ ψ₂ := integral_add (hc ψ₁) (hc ψ₂),
        map_smul' c ψ := integral_smul c ψ } (U.real Set.univ) fun ψ ↦
      (norm_integral_le_integral_norm _).trans <| (integral_mono (hc ψ).norm (integrable_const _)
        fun z ↦ ψ.norm_coe_le_norm z).trans_eq (by simp [smul_eq_mul])
    exact (L0.continuous.comp Φ.continuous).congr fun _ ↦ rfl
  have hΦ2_cont : ∀ p : G, Continuous fun q : G ↦ ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U :=
    fun p ↦ hΦ_joint_cont.comp (continuous_const.prodMk continuous_id)
  have hΦ1_cont : Continuous fun p : G ↦ ∫ q, ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U ∂P := by
    let Φ : C(G, C(G, ℝ)) := ContinuousMap.curry
      ⟨fun r : G × G ↦ ∫ z, (u (r.1⁻¹ * z) - u (r.2⁻¹ * z)) ^ 2 ∂U, hΦ_joint_cont⟩
    have hc : ∀ ψ : C(G, ℝ), Integrable ψ P := fun ψ ↦
      Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
        (ae_of_all _ fun q ↦ ψ.norm_coe_le_norm q)
    let L0 : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun ψ := ∫ q, ψ q ∂P, map_add' ψ₁ ψ₂ := integral_add (hc ψ₁) (hc ψ₂),
        map_smul' c ψ := integral_smul c ψ } (P.real Set.univ) fun ψ ↦
      (norm_integral_le_integral_norm _).trans <| (integral_mono (hc ψ).norm (integrable_const _)
        fun q ↦ ψ.norm_coe_le_norm q).trans_eq (by simp [smul_eq_mul])
    exact (L0.continuous.comp Φ.continuous).congr fun _ ↦ rfl
  have h1_int : ∀ p q : G, Integrable (fun z ↦ (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2) U := fun p q ↦
    Integrable.of_bound (hinner_cont p q).measurable.aestronglyMeasurable ((2 * ‖u‖) ^ 2)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq_of_abs_le (show |u (p⁻¹ * z) - u (q⁻¹ * z)| ≤ 2 * ‖u‖ from
          (abs_sub _ _).trans (by
            linarith [abs_coe_le_norm u (p⁻¹ * z), abs_coe_le_norm u (q⁻¹ * z)])))
  have hΦ2_bd : ∀ p q : G, ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U ≤ (2 * ‖u‖) ^ 2 := fun p q ↦
    (integral_mono (h1_int p q) (integrable_const _) fun z ↦
      sq_le_sq_of_abs_le (show |u (p⁻¹ * z) - u (q⁻¹ * z)| ≤ 2 * ‖u‖ from
        (abs_sub _ _).trans (by
          linarith [abs_coe_le_norm u (p⁻¹ * z), abs_coe_le_norm u (q⁻¹ * z)]))).trans_eq
      (by simp)
  have hΦ2_int : ∀ p : G, Integrable (fun q : G ↦ ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U) P :=
    fun p ↦ Integrable.of_bound (hΦ2_cont p).measurable.aestronglyMeasurable ((2 * ‖u‖) ^ 2)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact hΦ2_bd p q)
  have hΦ1_zero : ∀ p ∈ P.support, ∫ q, ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U ∂P = 0 := by
    intro p hp
    have hint_Φ1 : Integrable (fun p : G ↦ ∫ q, ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U ∂P) P :=
      Integrable.of_bound hΦ1_cont.measurable.aestronglyMeasurable ((2 * ‖u‖) ^ 2)
        (ae_of_all _ fun r ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
          exact (integral_mono (hΦ2_int r) (integrable_const _) (hΦ2_bd r)).trans_eq (by simp))
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun q ↦ integral_nonneg fun z ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      hint_Φ1).mp hvar0
    by_contra hne
    have hpos : 0 < ∫ q, ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U ∂P :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hne)
    have hopen : IsOpen {x : G | 0 < ∫ q, ∫ z, (u (x⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U ∂P} :=
      isOpen_lt continuous_const hΦ1_cont
    have hm_pos : 0 < P {x : G | 0 < ∫ q, ∫ z, (u (x⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U ∂P} :=
      (Measure.mem_support_iff_forall p).mp hp _ (hopen.mem_nhds hpos)
    exact hm_pos.ne' (measure_mono_null (fun _ hx ↦ hx.ne') (ae_iff.mp hae))
  have hΦ2_zero : ∀ p ∈ P.support, ∀ q ∈ P.support,
      ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U = 0 := by
    intro p hp q hq
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hΦ2_int p)).mp (hΦ1_zero p hp)
    by_contra hne
    have hpos : 0 < ∫ z, (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 ∂U :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hne)
    have hopen : IsOpen {y : G | 0 < ∫ z, (u (p⁻¹ * z) - u (y⁻¹ * z)) ^ 2 ∂U} :=
      isOpen_lt continuous_const (hΦ2_cont p)
    have hm_pos : 0 < P {y : G | 0 < ∫ z, (u (p⁻¹ * z) - u (y⁻¹ * z)) ^ 2 ∂U} :=
      (Measure.mem_support_iff_forall q).mp hq _ (hopen.mem_nhds hpos)
    exact hm_pos.ne' (measure_mono_null (fun _ hx ↦ hx.ne') (ae_iff.mp hae))
  have hu_eq : ∀ p ∈ P.support, ∀ q ∈ P.support, ∀ z : G, u (p⁻¹ * z) = u (q⁻¹ * z) := by
    intro p hp q hq z
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) (h1_int p q)).mp (hΦ2_zero p hp q hq)
    by_contra hne
    have hpos : 0 < (u (p⁻¹ * z) - u (q⁻¹ * z)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hopen : IsOpen {w : G | 0 < (u (p⁻¹ * w) - u (q⁻¹ * w)) ^ 2} :=
      isOpen_lt continuous_const (hinner_cont p q)
    have hm_pos : 0 < U {w : G | 0 < (u (p⁻¹ * w) - u (q⁻¹ * w)) ^ 2} :=
      hopen.measure_pos U ⟨z, hpos⟩
    exact hm_pos.ne' (measure_mono_null (fun _ hx ↦ hx.ne') (ae_iff.mp hae))
  let H : Subgroup G :=
    { carrier := {g : G | ∀ w : G, u (g * w) = u w}
      one_mem' := fun w ↦ by simp
      mul_mem' := fun hg₁ hg₂ w ↦ by
        change ∀ x, u (_ * x) = u x at hg₁ hg₂
        rw [mul_assoc, hg₁ _, hg₂ _]
      inv_mem' := fun {g} hg w ↦ by
        change ∀ x, u (g * x) = u x at hg
        simpa [mul_inv_cancel_left] using (hg (g⁻¹ * w)).symm }
  have hH_closed : IsClosed (H : Set G) := by
    have heq : (H : Set G) = ⋂ w : G, {g : G | u (g * w) = u w} := by ext g; simp [H]
    rw [heq]
    exact isClosed_iInter fun w ↦ isClosed_eq
      (u.continuous.comp (continuous_id.mul_const w)) continuous_const
  let F : ClosedSubgroup G := ⟨H, hH_closed⟩
  have hP_supp_ne : P.support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem : P.support ∈ ae P := Measure.support_mem_ae_of_regular
    rw [hemp] at hmem
    simp at hmem
  obtain ⟨p₀, hp₀⟩ := hP_supp_ne
  have hF_top : (F : Subgroup G) = ⊤ := by
    by_contra hne
    refine hsupp F p₀ hne fun q hq ↦ ?_
    refine ⟨p₀⁻¹ * q, ?_, by simp⟩
    intro w
    rw [mul_assoc, hu_eq p₀ hp₀ q hq (q * w), inv_mul_cancel_left]
  have hu_const : ∀ g : G, u g = u 1 := fun g ↦ by
    have hg : g ∈ (F : Subgroup G) := by rw [hF_top]; trivial
    simpa using hg 1
  have hu_zero_val : u 1 = 0 := by
    have h1 : ∫ z, u z ∂U = u 1 := by simp [hu_const]
    linarith
  have hL0 : L = 0 := by rw [← hu_sq]; dsimp [sqN]; simp [hu_const, hu_zero_val]
  rw [← hL0]
  dsimp only [seq, sqN, U] at hsq_tendsto
  simpa only [convMap_iterate] using hsq_tendsto

end L2OperatorAndAscoli

end Papers.arxiv_0901_0015
