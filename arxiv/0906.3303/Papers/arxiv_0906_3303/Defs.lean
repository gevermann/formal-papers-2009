module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shklyar, "On Zero Controllability of
   Evolution Equations", arXiv:0906.3303 (v1), https://arxiv.org/abs/0906.3303v1. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.RieszFischer
public import PaperLib.Analysis.OperatorSemigroup.ComplexExtrapolation.HilbertDuality
public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Optimization.Control.SemilinearControl.MildSolution
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Core Definitions for Evolution-Equation Exact Null-Controllability

Core abstractions, control mild solutions in the complex extrapolation space, admissibility,
exact null-controllability, standing eigenvector-expansion assumptions, and $L^2$-exponential
moment vectors for B. Shklyar, *"On Zero Controllability of Evolution Equations"*
(`arXiv:0906.3303v1`).

## Main declarations

- **Measure & `Lp` conjugation helpers**: `Papers.arxiv_0906_3303.restrict_Ioc_eq_restrict_Icc`,
  `Papers.arxiv_0906_3303.memLp_Ioc_of_memLp_Icc_of_ae_zero_Ici`,
  `Papers.arxiv_0906_3303.conjLp`,
  `Papers.arxiv_0906_3303.isMinimalFamily_conjLp_iff`,
  `Papers.arxiv_0906_3303.isStronglyMinimal_conjLp_iff`.
- **One-input operators & mild solutions**: `Papers.arxiv_0906_3303.oneInputOperator`,
  `Papers.arxiv_0906_3303.oneInputRealOperator`, `Papers.arxiv_0906_3303.extrapMildSolution`,
  `Papers.arxiv_0906_3303.extrapMildSolution_add_right`,
  `Papers.arxiv_0906_3303.extrapMildSolution_eq_zero_of_le_of_eq_zero_at`.
- **Admissibility & exact null-controllability**: `Papers.arxiv_0906_3303.IsAdmissibleControl`,
  `Papers.arxiv_0906_3303.IsExactNullControllable`,
  `Papers.arxiv_0906_3303.isAdmissibleControl_comp_embed`.
- **Spectral expansion & dual pairing identity**:
  `Papers.arxiv_0906_3303.HasUniformEigenvectorExpansion`,
  `Papers.arxiv_0906_3303.HasUniformEigenvectorExpansion.apply_eq_zero_of_forall_inner_eq_zero`,
  `Papers.arxiv_0906_3303.extrapDualPairing_extrapMildSolution_eq`,
  `Papers.arxiv_0906_3303.extrapDualPairing_extrapMildSolution_real_eq`.
- **Exponential $L^2$ moment vectors**: `Papers.arxiv_0906_3303.expMomentVec`,
  `Papers.arxiv_0906_3303.inner_conjLp_expMomentVec_eq_integral`.

## Source correspondence

From `main.tex` (`arXiv:0906.3303v1`, Section 1 and Section 2.1):

- Eq. `(1.1)`–`(1.2)` (`main.tex:124-166`): `extrapMildSolution`, `IsAdmissibleControl`.
- Definition 1.1 (`main.tex:169-178`): `IsExactNullControllable`.
- Assumptions 1–2 (`main.tex:184-194`): `HasUniformEigenvectorExpansion`.
- Eq. `(2.1)`–`(2.3)` (`main.tex:202-237`): `oneInputOperator`, `oneInputRealOperator`.
- Eq. `(2.6)` (`main.tex:267-269`): `extrapDualPairing_extrapMildSolution_eq`.

## Formalization notes

See `Papers/arxiv_0906_3303/README.md` (`## Formalization Notes`) regarding scalar control space
$U = \mathbb{C}$ vs $U = \mathbb{R}$ and continuity at $t = T$ under
`HasUniformEigenvectorExpansion`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal InnerProductSpace ENNReal

namespace Papers.arxiv_0906_3303

open OperatorSemigroup TauCeti.Semigroups

/-! ### Measure-restriction and `Lp` helpers -/

section MeasureAndLp

/-- The restrictions of Lebesgue measure to `(0, a]` and `[0, a]` coincide. -/
theorem restrict_Ioc_eq_restrict_Icc (a : ℝ) :
    (volume.restrict (Set.Ioc 0 a) : Measure ℝ) = volume.restrict (Set.Icc 0 a) :=
  Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc

/-- A control belonging to `L^2([0, t₂])` and vanishing almost everywhere on `[t₂, ∞)` belongs to
`L^2((0, T'])` for every `T' ≥ 0`. -/
theorem memLp_Ioc_of_memLp_Icc_of_ae_zero_Ici {U : Type*} [NormedAddCommGroup U]
    {u : ℝ → U} {t₂ T' : ℝ}
    (hu_mem : MemLp u 2 (volume.restrict (Set.Icc 0 t₂)))
    (hu_zero : ∀ᵐ t ∂(volume.restrict (Set.Ici t₂)), u t = 0) :
    MemLp u 2 (volume.restrict (Set.Ioc 0 T')) := by
  have hu_ioc : MemLp u 2 (volume.restrict (Set.Ioc 0 t₂)) := by
    rwa [restrict_Ioc_eq_restrict_Icc]
  by_cases hle : T' ≤ t₂
  · exact hu_ioc.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hle) le_rfl)
  · have hu_ind : MemLp ((Set.Ioc 0 t₂).indicator u) 2 (volume.restrict (Set.Ioc 0 T')) := by
      rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (le_of_not_ge hle))]
      exact hu_ioc
    refine hu_ind.ae_eq ?_
    have hae_ici : ∀ᵐ t ∂(volume : Measure ℝ), t₂ ≤ t → u t = 0 :=
      (ae_restrict_iff' measurableSet_Ici).mp hu_zero
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hae_ici] with t ht ht_ioc
    by_cases ht2 : t ≤ t₂
    · exact Set.indicator_of_mem (show t ∈ Set.Ioc 0 t₂ from ⟨ht_ioc.1, ht2⟩) u
    · rw [Set.indicator_of_notMem (fun (h : t ∈ Set.Ioc 0 t₂) ↦ ht2 h.2), ht (le_of_not_ge ht2)]

/-- Pointwise complex conjugation on `Lp ℂ p μ` via `Complex.conjCLE`. -/
def conjLp {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    (f : Lp ℂ p μ) : Lp ℂ p μ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f

/-- Definitional unfolding of `conjLp`. -/
lemma conjLp_def {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    (f : Lp ℂ p μ) : conjLp f = (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f := by
  rw [conjLp]

/-- Almost-everywhere evaluation of `conjLp f`. -/
lemma coeFn_conjLp {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    (f : Lp ℂ p μ) : (conjLp f : α → ℂ) =ᵐ[μ] fun x ↦ star (f x) := by
  rw [conjLp_def]
  filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp f] with x hx
  simpa using hx

/-- Real additivity of `conjLp`. -/
@[simp]
lemma conjLp_add {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    (f g : Lp ℂ p μ) : conjLp (f + g) = conjLp f + conjLp g := by
  apply Lp.ext
  filter_upwards [coeFn_conjLp (f + g), Lp.coeFn_add f g,
    Lp.coeFn_add (conjLp f) (conjLp g), coeFn_conjLp f, coeFn_conjLp g] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h2 h3
  rw [h1, h2, star_add, h3, h4, h5]

/-- Conjugate-linear scalar multiplication of `conjLp`. -/
@[simp]
lemma conjLp_smul {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    (c : ℂ) (f : Lp ℂ p μ) : conjLp (c • f) = star c • conjLp f := by
  apply Lp.ext
  filter_upwards [coeFn_conjLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul (star c) (conjLp f), coeFn_conjLp f] with x h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
  rw [h1, h2, star_mul', h3, h4]

/-- Involution identity `conjLp (conjLp f) = f`. -/
@[simp]
lemma conjLp_conjLp {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    (f : Lp ℂ p μ) : conjLp (conjLp f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_conjLp (conjLp f), coeFn_conjLp f] with x h1 h2
  rw [h1, h2, star_star]

/-- Norm preservation of `conjLp`. -/
@[simp]
lemma norm_conjLp {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    (f : Lp ℂ p μ) : ‖conjLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_conjLp f] with x hx
  rw [hx, norm_star]

/-- Complex conjugation preserves `InnerProductSpace.IsMinimalFamily` on `Lp ℂ 2 μ`. -/
theorem isMinimalFamily_conjLp_iff {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {v : ι → Lp ℂ 2 μ} :
    InnerProductSpace.IsMinimalFamily ℂ (fun i ↦ conjLp (v i)) ↔
      InnerProductSpace.IsMinimalFamily ℂ v := by
  let e : Lp ℂ 2 μ ≃ₗᵢ[ℝ] Lp ℂ 2 μ :=
    { toFun := conjLp
      invFun := conjLp
      left_inv := conjLp_conjLp
      right_inv := conjLp_conjLp
      map_add' := conjLp_add
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul ℂ r f, conjLp_smul, Complex.coe_algebraMap,
          Complex.star_def, Complex.conj_ofReal, ← Complex.coe_algebraMap, algebraMap_smul]
      norm_map' := norm_conjLp }
  have hmem : ∀ f : Lp ℂ 2 μ, ∀ S : Set (Lp ℂ 2 μ),
      e f ∈ (Submodule.span ℂ (e '' S)).topologicalClosure ↔
        f ∈ (Submodule.span ℂ S).topologicalClosure := fun f S ↦ by
    have hsp : (Submodule.span ℂ (e '' S) : Set (Lp ℂ 2 μ)) =
        e '' (Submodule.span ℂ S : Set (Lp ℂ 2 μ)) := by
      ext g
      constructor
      · intro hg
        refine Submodule.span_induction
          (p := fun g _ ↦ g ∈ e '' (Submodule.span ℂ S : Set _)) ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨w, hw, rfl⟩
          exact ⟨w, Submodule.subset_span hw, rfl⟩
        · exact ⟨0, Submodule.zero_mem _, map_zero e⟩
        · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, Submodule.add_mem _ ha hb, map_add e a b⟩
        · rintro c _ _ ⟨a, ha, rfl⟩
          refine ⟨star c • a, Submodule.smul_mem _ (star c) ha, ?_⟩
          change conjLp (star c • a) = c • conjLp a
          rw [conjLp_smul, star_star]
      · rintro ⟨w, hw, rfl⟩
        refine Submodule.span_induction
          (p := fun w _ ↦ e w ∈ Submodule.span ℂ (e '' S)) ?_ ?_ ?_ ?_ hw
        · intro x hx
          exact Submodule.subset_span ⟨x, hx, rfl⟩
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          rw [map_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          change conjLp (c • a) ∈ Submodule.span ℂ (e '' S)
          rw [conjLp_smul]
          exact Submodule.smul_mem _ (star c) ha
    have him : closure (e '' (Submodule.span ℂ S : Set (Lp ℂ 2 μ))) =
        e '' closure (Submodule.span ℂ S : Set (Lp ℂ 2 μ)) :=
      (e.toHomeomorph.image_closure _).symm
    change e f ∈ closure (Submodule.span ℂ (e '' S) : Set (Lp ℂ 2 μ)) ↔
      f ∈ closure (Submodule.span ℂ S : Set (Lp ℂ 2 μ))
    rw [hsp, him]
    exact ⟨fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw, fun hf ↦ ⟨f, hf, rfl⟩⟩
  simp only [InnerProductSpace.isMinimalFamily_iff]
  refine forall_congr' fun i ↦ not_congr ?_
  have himg : (fun j ↦ conjLp (v j)) '' {j : ι | j ≠ i} = e '' (v '' {j : ι | j ≠ i}) := by
    ext g; simp [e]
  rw [himg]
  exact hmem (v i) (v '' {j : ι | j ≠ i})

/-- Complex conjugation preserves `InnerProductSpace.IsRieszFischer` on `Lp ℂ 2 μ`. -/
theorem isRieszFischer_conjLp_iff {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {v : ι → Lp ℂ 2 μ} :
    InnerProductSpace.IsRieszFischer ℂ (fun i ↦ conjLp (v i)) ↔
      InnerProductSpace.IsRieszFischer ℂ v := by
  classical
  have hconj_zero : conjLp (0 : Lp ℂ 2 μ) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_conjLp (0 : Lp ℂ 2 μ), Lp.coeFn_zero ℂ 2 μ] with x h1 h2
    rw [h1, h2, Pi.zero_apply, star_zero]
  have heq_conj : ∀ (s : Finset ι) (c : ι → ℂ),
      ∑ i ∈ s, star (c i) • conjLp (v i) = conjLp (∑ i ∈ s, c i • v i) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp [hconj_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, conjLp_add, conjLp_smul, ih]
  simp only [InnerProductSpace.isRieszFischer_iff]
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨fun h s c ↦ ?_, fun h s c ↦ ?_⟩
  · have hc := h s (fun i ↦ star (c i))
    have hnorm : ‖∑ i ∈ s, star (c i) • conjLp (v i)‖ = ‖∑ i ∈ s, c i • v i‖ := by
      rw [heq_conj, norm_conjLp]
    have hsum : ∑ i ∈ s, ‖star (c i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_star]
    simpa only [hnorm, hsum] using hc
  · have hc := h s (fun i ↦ star (c i))
    have hnorm : ‖∑ i ∈ s, c i • conjLp (v i)‖ = ‖∑ i ∈ s, star (c i) • v i‖ := by
      have heq2 : ∑ i ∈ s, c i • conjLp (v i) = conjLp (∑ i ∈ s, star (c i) • v i) := by
        simpa only [star_star] using heq_conj s (fun i ↦ star (c i))
      rw [heq2, norm_conjLp]
    have hsum : ∑ i ∈ s, ‖star (c i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_star]
    simpa only [hnorm, ← hsum] using hc

/-- Complex conjugation preserves `InnerProductSpace.IsStronglyMinimal` on `Lp ℂ 2 μ`. -/
theorem isStronglyMinimal_conjLp_iff {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {v : ℕ → Lp ℂ 2 μ} :
    InnerProductSpace.IsStronglyMinimal ℂ (fun n ↦ conjLp (v n)) ↔
      InnerProductSpace.IsStronglyMinimal ℂ v := by
  rw [InnerProductSpace.isStronglyMinimal_iff_isRieszFischer,
    InnerProductSpace.isStronglyMinimal_iff_isRieszFischer]
  exact isRieszFischer_conjLp_iff

end MeasureAndLp

/-! ### One-input control operators and extrapolated mild solutions -/

section MildSolutions

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- One-input `ℂ`-control operator `u ↦ u • b` into the complex extrapolation space associated to
an element `b : ComplexExtrapolationSpace S hS`. -/
def oneInputOperator (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (b : ComplexExtrapolationSpace S hS) :
    ℂ →L[ℝ] ComplexExtrapolationSpace S hS :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight b).restrictScalars ℝ

/-- Function-level unfolding of `oneInputOperator`. -/
lemma oneInputOperator_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (b : ComplexExtrapolationSpace S hS) :
    oneInputOperator S hS b = ((ContinuousLinearMap.id ℂ ℂ).smulRight b).restrictScalars ℝ := by
  rw [oneInputOperator]

/-- Pointwise evaluation of `oneInputOperator`. -/
@[simp, grind =]
lemma oneInputOperator_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (b : ComplexExtrapolationSpace S hS) (u : ℂ) :
    oneInputOperator S hS b u = u • b := by
  rw [oneInputOperator_def]; rfl

/-- One-input `ℝ`-control operator `u ↦ (u : ℂ) • b` into the complex extrapolation space. -/
def oneInputRealOperator (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (b : ComplexExtrapolationSpace S hS) :
    ℝ →L[ℝ] ComplexExtrapolationSpace S hS :=
  (oneInputOperator S hS b).comp Complex.ofRealCLM

/-- Function-level unfolding of `oneInputRealOperator`. -/
lemma oneInputRealOperator_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (b : ComplexExtrapolationSpace S hS) :
    oneInputRealOperator S hS b = (oneInputOperator S hS b).comp Complex.ofRealCLM := by
  rw [oneInputRealOperator]

/-- Pointwise evaluation of `oneInputRealOperator`. -/
@[simp, grind =]
lemma oneInputRealOperator_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (b : ComplexExtrapolationSpace S hS) (u : ℝ) :
    oneInputRealOperator S hS b u = (u : ℂ) • b := by
  rw [oneInputRealOperator_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    oneInputOperator_apply]

variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Extrapolation mild solution of `x'(t) = A x(t) + B u(t)`, `x(0) = x₀`:
`extSemigroup S hS` Duhamel formula `S(t) x₀ + ∫ τ in (0, t], 𝒮(t - τ) B u(τ)` inside
`ComplexExtrapolationSpace S hS`. -/
def extrapMildSolution (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (x₀ : X) (u : ℝ → U) (t : ℝ) :
    ComplexExtrapolationSpace S hS :=
  (ComplexExtrapolationSpace.extSemigroup S hS).duhamel (fun τ ↦ B (u τ))
    (ComplexExtrapolationSpace.embedCLM S hS x₀) t

/-- Function-level unfolding of `extrapMildSolution`. -/
lemma extrapMildSolution_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (x₀ : X) (u : ℝ → U) :
    extrapMildSolution S hS B x₀ u =
      (ComplexExtrapolationSpace.extSemigroup S hS).duhamel (fun τ ↦ B (u τ))
        (ComplexExtrapolationSpace.embedCLM S hS x₀) := by
  ext t; rw [extrapMildSolution]

/-- Pointwise evaluation of `extrapMildSolution`. -/
@[simp, grind =]
lemma extrapMildSolution_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (x₀ : X) (u : ℝ → U) (t : ℝ) :
    extrapMildSolution S hS B x₀ u t =
      (ComplexExtrapolationSpace.extSemigroup S hS).duhamel (fun τ ↦ B (u τ))
        (ComplexExtrapolationSpace.embedCLM S hS x₀) t := by
  rw [extrapMildSolution]

/-- At `t = 0`, `extrapMildSolution` evaluates to `embedCLM S hS x₀`. -/
lemma extrapMildSolution_zero (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (x₀ : X) (u : ℝ → U) :
    extrapMildSolution S hS B x₀ u 0 = ComplexExtrapolationSpace.embedCLM S hS x₀ := by
  simp [extrapMildSolution_apply]

/-- Decomposition of `extrapMildSolution` at `t ≥ 0` into `embedCLM S hS (S.realOperator t x₀)`
plus the Duhamel control integral in `ComplexExtrapolationSpace S hS`. -/
theorem extrapMildSolution_eq_embedCLM_add_integral (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (x₀ : X)
    (u : ℝ → U) (t : ℝ) :
    extrapMildSolution S hS B x₀ u t =
      ComplexExtrapolationSpace.embedCLM S hS (S.realOperator t x₀) +
        ∫ τ in Set.Ioc 0 t,
          (ComplexExtrapolationSpace.extSemigroup S hS).realOperator (t - τ) (B (u τ)) := by
  rw [extrapMildSolution_apply, StronglyContinuousSemigroup.duhamel_apply]
  congr 1
  rw [(ComplexExtrapolationSpace.extSemigroup S hS).realOperator_def, S.realOperator_def,
    ComplexExtrapolationSpace.extSemigroup_apply_embedCLM]

/-- Cocycle evolution identity for `extrapMildSolution` under `L^2` controls on `(0, t + h]`. -/
theorem extrapMildSolution_add_right (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (x₀ : X) {u : ℝ → U} {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 (t + h)))) :
    extrapMildSolution S hS B x₀ u (t + h) =
      (ComplexExtrapolationSpace.extSemigroup S hS).realOperator h
        (extrapMildSolution S hS B x₀ u t) +
      ∫ s in Set.Ioc 0 h,
        (ComplexExtrapolationSpace.extSemigroup S hS).realOperator (h - s) (B (u (t + s))) := by
  let S_ext := ComplexExtrapolationSpace.extSemigroup S hS
  have h_bu : IntegrableOn (fun τ ↦ B (u τ)) (Set.Ioc 0 (t + h)) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (t + h))) := ⟨by simp⟩
    exact B.integrable_comp (hu.integrable one_le_two)
  have hfull_int :
      IntegrableOn (fun τ ↦ S_ext.realOperator (t + h - τ) (B (u τ))) (Set.Ioc 0 (t + h))
        volume :=
    PaperLib.SemilinearControl.integrableOn_semigroup_apply S_ext h_bu ⟨add_nonneg ht hh, le_rfl⟩
  have hleft_int :
      IntervalIntegrable (fun τ ↦ S_ext.realOperator (t + h - τ) (B (u τ))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hfull_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith))
  have hright_int :
      IntervalIntegrable (fun τ ↦ S_ext.realOperator (t + h - τ) (B (u τ))) volume t (t + h) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hfull_int.mono_set (Set.Ioc_subset_Ioc_left ht)
  have ht_bu : IntegrableOn (fun τ ↦ B (u τ)) (Set.Ioc 0 t) volume :=
    h_bu.mono_set (Set.Ioc_subset_Ioc_right (by linarith))
  have ht_int :
      IntervalIntegrable (fun τ ↦ S_ext.realOperator (t - τ) (B (u τ))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact PaperLib.SemilinearControl.integrableOn_semigroup_apply S_ext ht_bu ⟨ht, le_rfl⟩
  rw [extrapMildSolution_apply, StronglyContinuousSemigroup.duhamel_apply,
    extrapMildSolution_apply, StronglyContinuousSemigroup.duhamel_apply,
    ContinuousLinearMap.map_add, ← S_ext.realOperator_add_apply h t hh ht, add_comm h t]
  rw [← intervalIntegral.integral_of_le (add_nonneg ht hh),
    ← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int]
  have hpush :
      S_ext.realOperator h (∫ s in Set.Ioc 0 t, S_ext.realOperator (t - s) (B (u s))) =
        ∫ s in (0 : ℝ)..t, S_ext.realOperator (t + h - s) (B (u s)) := by
    rw [← intervalIntegral.integral_of_le ht,
      ← (S_ext.realOperator h).intervalIntegral_comp_comm ht_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [← S_ext.realOperator_add_apply h (t - s) hh (sub_nonneg.mpr hs.2)]
    congr 2; ring
  have hshift :
      ∫ s in t..(t + h), S_ext.realOperator (t + h - s) (B (u s)) =
        ∫ s in Set.Ioc 0 h, S_ext.realOperator (h - s) (B (u (t + s))) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun τ ↦ S_ext.realOperator (t + h - τ) (B (u τ))) t (a := 0) (b := h)
    rw [add_zero] at hcomp
    rw [← intervalIntegral.integral_of_le hh, ← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 2; ring
  rw [hpush, hshift, add_assoc]

/-- Once `extrapMildSolution` reaches `0` at `t₁ ≥ t₂` for a control vanishing a.e. on `[t₂, ∞)`,
it remains identically `0` for all `t ≥ t₁`. -/
theorem extrapMildSolution_eq_zero_of_le_of_eq_zero_at (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (x₀ : X)
    {u : ℝ → U} {t₂ t₁ t : ℝ} (ht₂ : 0 ≤ t₂) (ht₂₁ : t₂ ≤ t₁) (ht₁t : t₁ ≤ t)
    (hu_mem : MemLp u 2 (volume.restrict (Set.Icc 0 t₂)))
    (hu_zero : ∀ᵐ τ ∂(volume.restrict (Set.Ici t₂)), u τ = 0)
    (hzero : extrapMildSolution S hS B x₀ u t₁ = 0) :
    extrapMildSolution S hS B x₀ u t = 0 := by
  let S_ext := ComplexExtrapolationSpace.extSemigroup S hS
  let h : ℝ := t - t₁
  have hh : 0 ≤ h := sub_nonneg.mpr ht₁t
  have ht₁ : 0 ≤ t₁ := ht₂.trans ht₂₁
  have ht_eq : t = t₁ + h := by dsimp [h]; ring
  have hu_full : MemLp u 2 (volume.restrict (Set.Ioc 0 (t₁ + h))) :=
    memLp_Ioc_of_memLp_Icc_of_ae_zero_Ici hu_mem hu_zero
  rw [ht_eq, extrapMildSolution_add_right S hS B x₀ ht₁ hh hu_full, hzero, map_zero, zero_add]
  have hback :
      ∫ s in Set.Ioc 0 h, S_ext.realOperator (h - s) (B (u (t₁ + s))) =
        ∫ τ in Set.Ioc t₁ (t₁ + h), S_ext.realOperator (t₁ + h - τ) (B (u τ)) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun τ ↦ S_ext.realOperator (t₁ + h - τ) (B (u τ))) t₁ (a := 0) (b := h)
    rw [add_zero, intervalIntegral.integral_of_le hh,
      intervalIntegral.integral_of_le (by linarith : t₁ ≤ t₁ + h)] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    congr 2; ring
  rw [hback]
  refine integral_eq_zero_of_ae ?_
  have hae_ici : ∀ᵐ τ ∂(volume : Measure ℝ), t₂ ≤ τ → u τ = 0 :=
    (ae_restrict_iff' measurableSet_Ici).mp hu_zero
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [hae_ici] with τ hτ hτ_mem
  rw [hτ (ht₂₁.trans hτ_mem.1.le), map_zero, map_zero]
  rfl

end MildSolutions

/-! ### Admissibility and exact null-controllability (`D2.1`) -/

section AdmissibilityAndControllability

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Admissibility** of a control operator `B : U →L[ℝ] ComplexExtrapolationSpace S hS`: for every
`u ∈ L^2_loc([0, ∞), U)` and every `t ≥ 0`, the Duhamel control integral
`∫ τ in (0, t], 𝒮(t - τ) B u(τ)` lies inside `range (embedCLM S hS)`. -/
def IsAdmissibleControl (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) : Prop :=
  ∀ (u : ℝ → U) (t : ℝ), 0 ≤ t →
    (∀ T' : ℝ, 0 ≤ T' → MemLp u 2 (volume.restrict (Set.Ioc 0 T'))) →
    ∫ τ in Set.Ioc 0 t,
      (ComplexExtrapolationSpace.extSemigroup S hS).realOperator (t - τ) (B (u τ)) ∈
        Set.range (ComplexExtrapolationSpace.embedCLM S hS)

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) :
    IsAdmissibleControl S hS B =
      (∀ (u : ℝ → U) (t : ℝ), 0 ≤ t →
        (∀ T' : ℝ, 0 ≤ T' → MemLp u 2 (volume.restrict (Set.Ioc 0 T'))) →
        ∫ τ in Set.Ioc 0 t,
          (ComplexExtrapolationSpace.extSemigroup S hS).realOperator (t - τ) (B (u τ)) ∈
            Set.range (ComplexExtrapolationSpace.embedCLM S hS)) := by
  rw [IsAdmissibleControl]

/-- Logical unfolding of `IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {B : U →L[ℝ] ComplexExtrapolationSpace S hS} :
    IsAdmissibleControl S hS B ↔
      ∀ (u : ℝ → U) (t : ℝ), 0 ≤ t →
        (∀ T' : ℝ, 0 ≤ T' → MemLp u 2 (volume.restrict (Set.Ioc 0 T'))) →
        ∫ τ in Set.Ioc 0 t,
          (ComplexExtrapolationSpace.extSemigroup S hS).realOperator (t - τ) (B (u τ)) ∈
            Set.range (ComplexExtrapolationSpace.embedCLM S hS) := Iff.rfl

/-- Under `IsAdmissibleControl`, `extrapMildSolution S hS B x₀ u t` takes values inside `X`
(embedded via `embedCLM S hS`) for every `u ∈ L^2_loc` and every `t ≥ 0`. -/
theorem IsAdmissibleControl.extrapMildSolution_mem_range
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {B : U →L[ℝ] ComplexExtrapolationSpace S hS} (hadm : IsAdmissibleControl S hS B)
    (x₀ : X) {u : ℝ → U} (hu : ∀ T' : ℝ, 0 ≤ T' → MemLp u 2 (volume.restrict (Set.Ioc 0 T')))
    {t : ℝ} (ht : 0 ≤ t) :
    extrapMildSolution S hS B x₀ u t ∈ Set.range (ComplexExtrapolationSpace.embedCLM S hS) := by
  obtain ⟨y, hy⟩ := hadm u t ht hu
  rw [extrapMildSolution_eq_embedCLM_add_integral, ← hy, ← map_add]
  exact ⟨S.realOperator t x₀ + y, rfl⟩

/-- Every bounded control operator `B₀ : U →L[ℝ] X` composed with `embed S hS` is admissible. -/
theorem isAdmissibleControl_comp_embed (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B₀ : U →L[ℝ] X) :
    IsAdmissibleControl S hS ((ComplexExtrapolationSpace.embed S hS).comp B₀) := by
  intro u t ht hu
  have hu_t : MemLp u 2 (volume.restrict (Set.Ioc 0 t)) := hu t ht
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
  have hbu : IntegrableOn (fun τ ↦ B₀ (u τ)) (Set.Ioc 0 t) volume :=
    B₀.integrable_comp (hu_t.integrable one_le_two)
  have hint_X : Integrable (fun τ ↦ S.realOperator (t - τ) (B₀ (u τ)))
      (volume.restrict (Set.Ioc 0 t)) :=
    PaperLib.SemilinearControl.integrableOn_semigroup_apply S hbu ⟨ht, le_rfl⟩
  refine ⟨∫ τ in Set.Ioc 0 t, S.realOperator (t - τ) (B₀ (u τ)), ?_⟩
  rw [← ComplexExtrapolationSpace.embed_apply,
    ← (ComplexExtrapolationSpace.embed S hS).integral_comp_comm hint_X]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ComplexExtrapolationSpace.embed_apply,
    ComplexExtrapolationSpace.embed_apply,
    (ComplexExtrapolationSpace.extSemigroup S hS).realOperator_def, S.realOperator_def,
    ComplexExtrapolationSpace.extSemigroup_apply_embedCLM]

/-- **Exact null-controllability:** equation `x'(t) = A x(t) + B u(t)` is exact
null-controllable on `[0, t₁]` by controls vanishing after time moment `t₂` if for every initial
state `x₀ ∈ X` there exists `u ∈ L^2([0, t₂], U)` with `u = 0` a.e. on `[t₂, ∞)` steering
`extrapMildSolution S hS B x₀ u t₁ = 0`. -/
def IsExactNullControllable (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (t₁ t₂ : ℝ) : Prop :=
  ∀ x₀ : X, ∃ u : ℝ → U,
    MemLp u 2 (volume.restrict (Set.Icc 0 t₂)) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ici t₂)), u t = 0) ∧
    extrapMildSolution S hS B x₀ u t₁ = 0

/-- Definitional unfolding of `IsExactNullControllable`. -/
theorem isExactNullControllable_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B : U →L[ℝ] ComplexExtrapolationSpace S hS) (t₁ t₂ : ℝ) :
    IsExactNullControllable S hS B t₁ t₂ =
      (∀ x₀ : X, ∃ u : ℝ → U,
        MemLp u 2 (volume.restrict (Set.Icc 0 t₂)) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ici t₂)), u t = 0) ∧
        extrapMildSolution S hS B x₀ u t₁ = 0) := by
  rw [IsExactNullControllable]

/-- Logical unfolding of `IsExactNullControllable`. -/
@[simp, grind =]
theorem isExactNullControllable_iff {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {B : U →L[ℝ] ComplexExtrapolationSpace S hS} {t₁ t₂ : ℝ} :
    IsExactNullControllable S hS B t₁ t₂ ↔
      ∀ x₀ : X, ∃ u : ℝ → U,
        MemLp u 2 (volume.restrict (Set.Icc 0 t₂)) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ici t₂)), u t = 0) ∧
        extrapMildSolution S hS B x₀ u t₁ = 0 := Iff.rfl

/-- Exact null-controllability is monotone in the cutoff time `t₂ ≤ t₂'`. -/
theorem IsExactNullControllable.mono_cutoff {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} {B : U →L[ℝ] ComplexExtrapolationSpace S hS}
    {t₁ t₂ t₂' : ℝ} (hc : IsExactNullControllable S hS B t₁ t₂) (hle : t₂ ≤ t₂') :
    IsExactNullControllable S hS B t₁ t₂' := fun x₀ ↦ by
  obtain ⟨u, hu_mem, hu_zero, hu_sol⟩ := hc x₀
  have hu_mem' : MemLp u 2 (volume.restrict (Set.Icc 0 t₂')) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact memLp_Ioc_of_memLp_Icc_of_ae_zero_Ici hu_mem hu_zero
  have hu_zero' : ∀ᵐ t ∂(volume.restrict (Set.Ici t₂')), u t = 0 := by
    have hae_ici : ∀ᵐ t ∂(volume : Measure ℝ), t₂ ≤ t → u t = 0 :=
      (ae_restrict_iff' measurableSet_Ici).mp hu_zero
    refine (ae_restrict_iff' measurableSet_Ici).mpr ?_
    filter_upwards [hae_ici] with t ht ht'
    exact ht (hle.trans ht')
  exact ⟨u, hu_mem', hu_zero', hu_sol⟩

/-- Exact null-controllability persists at all later final times `t₁' ≥ t₁` whenever
`0 ≤ t₂ ≤ t₁`. -/
theorem IsExactNullControllable.mono_final {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} {B : U →L[ℝ] ComplexExtrapolationSpace S hS}
    {t₁ t₁' t₂ : ℝ} (hc : IsExactNullControllable S hS B t₁ t₂)
    (ht₂ : 0 ≤ t₂) (ht₂₁ : t₂ ≤ t₁) (ht₁₁ : t₁ ≤ t₁') :
    IsExactNullControllable S hS B t₁' t₂ := fun x₀ ↦ by
  obtain ⟨u, hu_mem, hu_zero, hu_sol⟩ := hc x₀
  exact ⟨u, hu_mem, hu_zero,
    extrapMildSolution_eq_zero_of_le_of_eq_zero_at S hS B x₀ ht₂ ht₂₁ ht₁₁ hu_mem hu_zero hu_sol⟩

end AdmissibilityAndControllability

/-! ### Standing eigenvector expansion and dual-pairing moment identity -/

section SpectralAndDuality

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- **Uniform eigenvector expansion:** there exists `T ≥ 0` such that every homogeneous mild
solution `t ↦ S.realOperator t z₀` expands into a series of eigenvectors `∑ c_j e^{λ_j t} φ_j`
converging uniformly on every closed bounded interval `[T₁, T₂]` with `T < T₁ < T₂`. -/
def HasUniformEigenvectorExpansion (S : StronglyContinuousSemigroup X) (T : ℝ)
    (lam : ℕ → ℂ) (φ : ℕ → X) : Prop :=
  0 ≤ T ∧ ∀ z₀ : X, ∃ c : ℕ → ℂ, ∀ T₁ T₂ : ℝ, T < T₁ → T₁ < T₂ →
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        ∑ j ∈ Finset.range N, (c j * Complex.exp (lam j * (t : ℂ))) • φ j)
      (fun t : ℝ ↦ S.realOperator t z₀) atTop (Set.Icc T₁ T₂)

/-- Definitional unfolding of `HasUniformEigenvectorExpansion`. -/
theorem hasUniformEigenvectorExpansion_def (S : StronglyContinuousSemigroup X) (T : ℝ)
    (lam : ℕ → ℂ) (φ : ℕ → X) :
    HasUniformEigenvectorExpansion S T lam φ =
      (0 ≤ T ∧ ∀ z₀ : X, ∃ c : ℕ → ℂ, ∀ T₁ T₂ : ℝ, T < T₁ → T₁ < T₂ →
        TendstoUniformlyOn
          (fun (N : ℕ) (t : ℝ) ↦
            ∑ j ∈ Finset.range N, (c j * Complex.exp (lam j * (t : ℂ))) • φ j)
          (fun t : ℝ ↦ S.realOperator t z₀) atTop (Set.Icc T₁ T₂)) := by
  rw [HasUniformEigenvectorExpansion]

/-- Logical unfolding of `HasUniformEigenvectorExpansion`. -/
@[simp, grind =]
theorem hasUniformEigenvectorExpansion_iff {S : StronglyContinuousSemigroup X} {T : ℝ}
    {lam : ℕ → ℂ} {φ : ℕ → X} :
    HasUniformEigenvectorExpansion S T lam φ ↔
      0 ≤ T ∧ ∀ z₀ : X, ∃ c : ℕ → ℂ, ∀ T₁ T₂ : ℝ, T < T₁ → T₁ < T₂ →
        TendstoUniformlyOn
          (fun (N : ℕ) (t : ℝ) ↦
            ∑ j ∈ Finset.range N, (c j * Complex.exp (lam j * (t : ℂ))) • φ j)
          (fun t : ℝ ↦ S.realOperator t z₀) atTop (Set.Icc T₁ T₂) := Iff.rfl

/-- Nonnegativity of `T` from `HasUniformEigenvectorExpansion`. -/
theorem HasUniformEigenvectorExpansion.nonneg {S : StronglyContinuousSemigroup X} {T : ℝ}
    {lam : ℕ → ℂ} {φ : ℕ → X} (hexp : HasUniformEigenvectorExpansion S T lam φ) : 0 ≤ T :=
  hexp.1

variable [CompleteSpace X]

/-- In any biorthogonal eigenbasis satisfying `HasUniformEigenvectorExpansion`, the expansion
coefficients of `S.realOperator t z₀` for `t > T` are uniquely `c j = ⟪(ψ j : X), z₀⟫_ℂ`. -/
theorem HasUniformEigenvectorExpansion.tendsto_sum_inner {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} {T : ℝ} {lam : ℕ → ℂ} {φ : ℕ → X}
    {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ_eig : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    (hexp : HasUniformEigenvectorExpansion S T lam φ) (z₀ : X) {t : ℝ} (ht : T < t) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        (⟪(ψ j : X), z₀⟫_ℂ * Complex.exp (lam j * (t : ℂ))) • φ j)
      atTop (𝓝 (S.realOperator t z₀)) := by
  obtain ⟨c, hc⟩ := hexp.2 z₀
  have ht_pt : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (c j * Complex.exp (lam j * (t : ℂ))) • φ j)
      atTop (𝓝 (S.realOperator t z₀)) :=
    (hc t (t + 1) ht (by linarith)).tendsto_at ⟨le_rfl, by linarith⟩
  have ht_nn : 0 ≤ t := hexp.nonneg.trans ht.le
  have hcoeff : ∀ k : ℕ, c k = ⟪(ψ k : X), z₀⟫_ℂ := fun k ↦ by
    have hinner_lim := ((innerSL ℂ (ψ k : X)).continuous.tendsto _).comp ht_pt
    have hconst : ∀ᶠ N : ℕ in atTop,
        ⟪(ψ k : X), ∑ j ∈ Finset.range N, (c j * Complex.exp (lam j * (t : ℂ))) • φ j⟫_ℂ =
          c k * Complex.exp (lam k * (t : ℂ)) := by
      refine eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩
      rw [inner_sum]
      have hterm : ∀ j : ℕ,
          ⟪(ψ k : X), (c j * Complex.exp (lam j * (t : ℂ))) • φ j⟫_ℂ =
            if j = k then c k * Complex.exp (lam k * (t : ℂ)) else 0 := fun j ↦ by
        rw [inner_smul_right, hbio k j]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hkj : k ≠ j := Ne.symm hjk
          simp [hjk, hkj]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hN) h]
    have heq_prod : c k * Complex.exp (lam k * (t : ℂ)) =
        ⟪(ψ k : X), S.realOperator t z₀⟫_ℂ :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hinner_lim
    have hsem := S.inner_apply_eq_exp_mul_of_adjoint_eigenvector hS (hψ_eig k) t.toNNReal z₀
    rw [← S.realOperator_def, Real.coe_toNNReal t ht_nn] at hsem
    rw [hsem, mul_comm (Complex.exp (lam k * (t : ℂ)))] at heq_prod
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) heq_prod
  simpa only [hcoeff] using ht_pt

/-- Under `HasUniformEigenvectorExpansion`, if `z₀` is orthogonal to every adjoint eigenvector
`ψ j`, then `S.realOperator t z₀ = 0` for all `t ≥ T`. -/
theorem HasUniformEigenvectorExpansion.apply_eq_zero_of_forall_inner_eq_zero
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {T : ℝ} {lam : ℕ → ℂ}
    {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ_eig : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    (hexp : HasUniformEigenvectorExpansion S T lam φ) {z₀ : X}
    (hz : ∀ j : ℕ, ⟪(ψ j : X), z₀⟫_ℂ = 0) {t : ℝ} (ht : T ≤ t) :
    S.realOperator t z₀ = 0 := by
  have hgt : ∀ s : ℝ, T < s → S.realOperator s z₀ = 0 := fun s hs ↦ by
    have hlim := hexp.tendsto_sum_inner hψ_eig hbio z₀ hs
    have hzero_seq : (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        (⟪(ψ j : X), z₀⟫_ℂ * Complex.exp (lam j * (s : ℂ))) • φ j) = fun _ ↦ 0 := by
      ext N; simp [hz]
    rw [hzero_seq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hcont : ContinuousWithinAt (fun s : ℝ ↦ S.realOperator s z₀) (Set.Ioi T) T :=
      (S.continuous_realOperator_apply z₀).continuousWithinAt
    have hev : ∀ᶠ s in 𝓝[>] T, S.realOperator s z₀ = 0 :=
      eventually_mem_nhdsWithin.mono fun s hs ↦ hgt s hs
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  · exact hgt t hlt

/-- **Dual-pairing trajectory formula:** along any `L^2` complex scalar control `u` and any
adjoint eigenvector `ψ` with `A* ψ = star lam • ψ`,
`extrapDualPairing S hS ψ (extrapMildSolution S hS (oneInputOperator S hS b) x₀ u t)` equals
`exp (lam * t) * (⟪(ψ : X), x₀⟫_ℂ + ∫ τ in (0, t], exp (-lam * τ) * extrapDualPairing ψ b * u τ)`.
-/
theorem extrapDualPairing_extrapMildSolution_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {ψ : (S.complexAdjointGenerator hS).domain} {lam : ℂ}
    (hψ : S.complexAdjointGenerator hS ψ = star lam • (ψ : X))
    (x₀ : X) {u : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 t))) :
    ComplexExtrapolationSpace.extrapDualPairing S hS ψ
        (extrapMildSolution S hS (oneInputOperator S hS b) x₀ u t) =
      Complex.exp (lam * (t : ℂ)) *
        (⟪(ψ : X), x₀⟫_ℂ +
          ∫ τ in Set.Ioc 0 t,
            Complex.exp (-lam * (τ : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS ψ b * u τ) := by
  let S_ext := ComplexExtrapolationSpace.extSemigroup S hS
  let f : ℝ → ComplexExtrapolationSpace S hS := fun τ ↦ oneInputOperator S hS b (u τ)
  have hf_int : IntegrableOn f (Set.Ioc 0 t) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
    exact (oneInputOperator S hS b).integrable_comp (hu.integrable one_le_two)
  have hconv_int :
      Integrable (fun τ ↦ S_ext.realOperator (t - τ) (f τ)) (volume.restrict (Set.Ioc 0 t)) :=
    PaperLib.SemilinearControl.integrableOn_semigroup_apply S_ext hf_int ⟨ht, le_rfl⟩
  let φ_pair : ComplexExtrapolationSpace S hS →L[ℝ] ℂ :=
    (ComplexExtrapolationSpace.extrapDualPairing S hS ψ).restrictScalars ℝ
  rw [extrapMildSolution_eq_embedCLM_add_integral, map_add,
    ComplexExtrapolationSpace.extrapDualPairing_embedCLM]
  have hterm1 : ⟪(ψ : X), S.realOperator t x₀⟫_ℂ =
      Complex.exp (lam * (t : ℂ)) * ⟪(ψ : X), x₀⟫_ℂ := by
    rw [S.realOperator_def]
    simpa [Real.coe_toNNReal t ht] using
      S.inner_apply_eq_exp_mul_of_adjoint_eigenvector hS hψ t.toNNReal x₀
  have hterm2 :
      ComplexExtrapolationSpace.extrapDualPairing S hS ψ
          (∫ τ in Set.Ioc 0 t, S_ext.realOperator (t - τ) (f τ)) =
        ∫ τ in Set.Ioc 0 t,
          Complex.exp (lam * ((t - τ : ℝ) : ℂ)) *
            (ComplexExtrapolationSpace.extrapDualPairing S hS ψ b * u τ) := by
    change φ_pair (∫ τ in Set.Ioc 0 t, S_ext.realOperator (t - τ) (f τ)) = _
    rw [← φ_pair.integral_comp_comm hconv_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have htτ : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
    change ComplexExtrapolationSpace.extrapDualPairing S hS ψ
        (S_ext.realOperator (t - τ) (u τ • b)) = _
    rw [S_ext.realOperator_def,
      ComplexExtrapolationSpace.extrapDualPairing_extSemigroup_of_eigenvector S hS hψ,
      map_smul, smul_eq_mul, Real.coe_toNNReal (t - τ) htτ]
    ring
  have hpull :
      (∫ τ in Set.Ioc 0 t,
          Complex.exp (lam * ((t - τ : ℝ) : ℂ)) *
            (ComplexExtrapolationSpace.extrapDualPairing S hS ψ b * u τ)) =
        Complex.exp (lam * (t : ℂ)) *
          ∫ τ in Set.Ioc 0 t,
            Complex.exp (-lam * (τ : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS ψ b * u τ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    have hexp : Complex.exp (lam * ((t - τ : ℝ) : ℂ)) =
        Complex.exp (lam * (t : ℂ)) * Complex.exp (-lam * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]
    ring
  rw [hterm1, hterm2, hpull, mul_add]

/-- Real-control variant of `extrapDualPairing_extrapMildSolution_eq` for
`oneInputRealOperator`. -/
theorem extrapDualPairing_extrapMildSolution_real_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {ψ : (S.complexAdjointGenerator hS).domain} {lam : ℂ}
    (hψ : S.complexAdjointGenerator hS ψ = star lam • (ψ : X))
    (x₀ : X) {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 t))) :
    ComplexExtrapolationSpace.extrapDualPairing S hS ψ
        (extrapMildSolution S hS (oneInputRealOperator S hS b) x₀ u t) =
      Complex.exp (lam * (t : ℂ)) *
        (⟪(ψ : X), x₀⟫_ℂ +
          ∫ τ in Set.Ioc 0 t,
            Complex.exp (-lam * (τ : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS ψ b * (u τ : ℂ)) := by
  have huC : MemLp (fun τ ↦ (u τ : ℂ)) 2 (volume.restrict (Set.Ioc 0 t)) :=
    Complex.ofRealCLM.comp_memLp' hu
  have hsol : extrapMildSolution S hS (oneInputRealOperator S hS b) x₀ u t =
      extrapMildSolution S hS (oneInputOperator S hS b) x₀ (fun τ ↦ (u τ : ℂ)) t := by
    simp [extrapMildSolution_apply, oneInputRealOperator_apply, oneInputOperator_apply]
  rw [hsol]
  exact extrapDualPairing_extrapMildSolution_eq S hS b hψ x₀ ht huC

end SpectralAndDuality

/-! ### Exponential moment vectors in `L²([0, a], ℂ)` -/

section ExpMomentVec

private lemma continuous_exp_mul (lam b : ℂ) :
    Continuous (fun τ : ℝ ↦ Complex.exp (-lam * (τ : ℂ)) * b) := by
  fun_prop

/-- `MemLp` certificate for `τ ↦ Complex.exp (-lam * (τ : ℂ)) * b` on `[0, a]`. -/
theorem memLp_two_Icc_exp_mul (a : ℝ) (lam b : ℂ) :
    MemLp (fun τ : ℝ ↦ Complex.exp (-lam * (τ : ℂ)) * b) 2 (volume.restrict (Set.Icc 0 a)) :=
  (continuous_exp_mul lam b).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Icc Set.Subset.rfl 2

/-- The `L^2([0, a], ℂ)` element `τ ↦ exp (-lam * τ) * b`. -/
def expMomentVec (a : ℝ) (lam b : ℂ) :
    Lp ℂ 2 (volume.restrict (Set.Icc 0 a)) :=
  (memLp_two_Icc_exp_mul a lam b).toLp (fun τ : ℝ ↦ Complex.exp (-lam * (τ : ℂ)) * b)

/-- Almost-everywhere evaluation of `expMomentVec a lam b`. -/
lemma coeFn_expMomentVec (a : ℝ) (lam b : ℂ) :
    (expMomentVec a lam b : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 a)]
      fun τ : ℝ ↦ Complex.exp (-lam * (τ : ℂ)) * b := by
  rw [expMomentVec]
  exact MemLp.coeFn_toLp (memLp_two_Icc_exp_mul a lam b)

/-- Scalar factorization `b • expMomentVec a lam 1 = expMomentVec a lam b`. -/
@[simp]
lemma smul_expMomentVec_one (a : ℝ) (lam b : ℂ) :
    b • expMomentVec a lam 1 = expMomentVec a lam b := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul b (expMomentVec a lam 1), coeFn_expMomentVec a lam 1,
    coeFn_expMomentVec a lam b] with τ h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [h1, h2, h3]
  ring

/-- `L^2([0, a], ℂ)` inner product of `conjLp (expMomentVec a lam b)` against any `uLp` equals
the moment integral `∫ τ in [0, a], exp (-lam * τ) * b * uLp τ`. -/
theorem inner_conjLp_expMomentVec_eq_integral (a : ℝ) (lam b : ℂ)
    (uLp : Lp ℂ 2 (volume.restrict (Set.Icc 0 a))) :
    ⟪conjLp (expMomentVec a lam b), uLp⟫_ℂ =
      ∫ τ in Set.Icc 0 a, Complex.exp (-lam * (τ : ℂ)) * b * uLp τ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLp (expMomentVec a lam b), coeFn_expMomentVec a lam b] with τ h1 h2
  rw [RCLike.inner_apply, h1, h2]
  simp [mul_comm]

end ExpMomentVec

end Papers.arxiv_0906_3303

end
