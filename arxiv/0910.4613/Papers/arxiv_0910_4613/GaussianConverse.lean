module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoheng Liu, Yingbin Liang, H. Vincent
   Poor, "Fading Cognitive Multiple-Access Channels With Confidential Messages", arXiv:0910.4613
   (v1), https://arxiv.org/abs/0910.4613. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Appendix C Coupled Kernel Converse & Gaussian Superposition Helpers

Provides the coupled probability-space definitions (`jointLaw`, `sumLaw`, `condVar`,
`condDiffEntropy`), translation invariance of shifted conditional differential entropy
(`diffEntropy_map_add_const_conv`), orthogonal decomposition and Cauchy–Schwarz sum-variance
bound (`variance_sumLaw_le`, Eq. 77), conditional 1D Entropy Power Inequality
(`condDiffEntropy_epi_bound`, Eq. 76), and explicit Gaussian superposition kernels
(`gaussianSuperpositionQX₂`, `gaussianSuperpositionKernel`) used to prove Theorem 3
in `Papers.arxiv_0910_4613.GaussianChannel`.
-/

@[expose] public section

namespace Papers.arxiv_0910_4613

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Coupled Subchannel Laws, Conditional Variance & Conditional Differential Entropy -/

/-- Joint law of `((Q_j, X_{2,j}), X_{1,j})` formed by composing the marginal law `μQX₂` of
`(Q_j, X_{2,j})` with the conditional Markov kernel `κ₁` of `X_{1,j}` given `(Q_j, X_{2,j})`. -/
noncomputable def jointLaw {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) : Measure ((α × ℝ) × ℝ) :=
  μQX₂ ⊗ₘ κ₁

theorem jointLaw_def {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) : jointLaw μQX₂ κ₁ = μQX₂ ⊗ₘ κ₁ := rfl

/-- Marginal law of the coherent sum `X_{1,j} + X_{2,j}` induced by `(μQX₂, κ₁)`. -/
noncomputable def sumLaw {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) : Measure ℝ :=
  (jointLaw μQX₂ κ₁).map fun z ↦ z.2 + z.1.2

theorem sumLaw_def {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) : sumLaw μQX₂ κ₁ = (jointLaw μQX₂ κ₁).map fun z ↦ z.2 + z.1.2 := rfl

/-- Conditional variance `E[Var(X_{1,j} | Q_j, X_{2,j})]` induced by `(μQX₂, κ₁)`. -/
noncomputable def condVar {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) : ℝ :=
  ∫ w, Var[id; κ₁ w] ∂μQX₂

theorem condVar_def {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) : condVar μQX₂ κ₁ = ∫ w, Var[id; κ₁ w] ∂μQX₂ := rfl

/-- Conditional differential entropy `h(X_{1,j} + Z | Q_j, X_{2,j})` for Gaussian noise variance
`v`, equal by translation invariance to `h(X_{1,j} + X_{2,j} + Z | Q_j, X_{2,j})`. -/
noncomputable def condDiffEntropy {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) (v : ℝ) : ℝ :=
  ∫ w, (diffEntropy (κ₁ w ∗ gaussianReal 0 v.toNNReal)).toReal ∂μQX₂

theorem condDiffEntropy_def {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) (v : ℝ) :
    condDiffEntropy μQX₂ κ₁ v =
      ∫ w, (diffEntropy (κ₁ w ∗ gaussianReal 0 v.toNNReal)).toReal ∂μQX₂ := rfl

theorem isProbabilityMeasure_jointLaw {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    [IsProbabilityMeasure μQX₂] (κ₁ : Kernel (α × ℝ) ℝ) [IsMarkovKernel κ₁] :
    IsProbabilityMeasure (jointLaw μQX₂ κ₁) :=
  inferInstanceAs (IsProbabilityMeasure (μQX₂ ⊗ₘ κ₁))

theorem isProbabilityMeasure_sumLaw {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    [IsProbabilityMeasure μQX₂] (κ₁ : Kernel (α × ℝ) ℝ) [IsMarkovKernel κ₁] :
    IsProbabilityMeasure (sumLaw μQX₂ κ₁) := by
  have := isProbabilityMeasure_jointLaw μQX₂ κ₁
  have hm : Measurable (fun z : (α × ℝ) × ℝ ↦ z.2 + z.1.2) :=
    measurable_snd.add (measurable_snd.comp measurable_fst)
  exact ⟨by
    rw [sumLaw_def, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Translation invariance of Gaussian-smoothed differential entropy: shifting the conditional
input law `P` by any constant `c` (such as `X_{2,j}`) leaves `h(X_{1,j} + c + Z)` unchanged. -/
theorem diffEntropy_map_add_const_conv (P : Measure ℝ) [IsProbabilityMeasure P] (c : ℝ)
    (v : ℝ≥0) :
    diffEntropy (P.map (· + c) ∗ gaussianReal 0 v) = diffEntropy (P ∗ gaussianReal 0 v) := by
  have hconv : P.map (· + c) ∗ gaussianReal 0 v = (P ∗ gaussianReal 0 v).map (· + c) := by
    rw [Measure.conv, Measure.conv,
      Measure.map_map (measurable_add_const c) measurable_add]
    have hprod : (P.map (· + c)).prod (gaussianReal 0 v) =
        (P.prod (gaussianReal 0 v)).map (Prod.map (· + c) id) := by
      simpa [Measure.map_id] using Measure.map_prod_map P (gaussianReal 0 v)
        (measurable_add_const c) measurable_id
    rw [hprod, Measure.map_map measurable_add
      ((measurable_add_const c).prodMap measurable_id)]
    congr 1; funext p; simp [add_right_comm]
  rw [hconv, diffEntropy_map_add_const c]

/-- Conditional differential entropy of `X_{1,j} + X_{2,j} + Z` given `(Q_j, X_{2,j})` equals
`condDiffEntropy μQX₂ κ₁ v`. -/
theorem condDiffEntropy_shifted_eq {α : Type*} [MeasurableSpace α] (μQX₂ : Measure (α × ℝ))
    (κ₁ : Kernel (α × ℝ) ℝ) [IsMarkovKernel κ₁] (v : ℝ) :
    (∫ w, (diffEntropy ((κ₁ w).map (· + w.2) ∗ gaussianReal 0 v.toNNReal)).toReal ∂μQX₂) =
      condDiffEntropy μQX₂ κ₁ v := by
  rw [condDiffEntropy_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
    dsimp only; rw [diffEntropy_map_add_const_conv])

/-! ### Orthogonal Decomposition & Coupled Sum-Variance Bound (Eq. 77) -/

private lemma integral_sq_snd_jointLaw {α : Type*} [MeasurableSpace α] {μQX₂ : Measure (α × ℝ)}
    [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁)) :
    (∀ᵐ w ∂μQX₂, MemLp id 2 (κ₁ w)) ∧
      Integrable (fun w ↦ ∫ x₁, x₁ ^ 2 ∂(κ₁ w)) μQX₂ ∧
      ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂ = ∫ z, z.2 ^ 2 ∂(jointLaw μQX₂ κ₁) := by
  have := isProbabilityMeasure_jointLaw μQX₂ κ₁
  have hsq : Integrable (fun z : (α × ℝ) × ℝ ↦ z.2 ^ 2) (μQX₂ ⊗ₘ κ₁) := hX₁.integrable_sq
  have hae : ∀ᵐ w ∂μQX₂, Integrable (fun x₁ : ℝ ↦ x₁ ^ 2) (κ₁ w) :=
    (Measure.integrable_compProd_iff hsq.aestronglyMeasurable).mp hsq |>.1
  have hmem : ∀ᵐ w ∂μQX₂, MemLp id 2 (κ₁ w) :=
    hae.mono fun w hw ↦ (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hw
  refine ⟨hmem, hsq.integral_compProd, (Measure.integral_compProd hsq).symm⟩

private lemma condMean_memLp_and_condVar_eq {α : Type*} [MeasurableSpace α]
    {μQX₂ : Measure (α × ℝ)} [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ}
    [IsMarkovKernel κ₁] (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁)) :
    let m := fun w ↦ ∫ x₁, x₁ ∂(κ₁ w)
    MemLp m 2 μQX₂ ∧
      Integrable (fun w ↦ Var[id; κ₁ w]) μQX₂ ∧
      condVar μQX₂ κ₁ = (∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂) - ∫ w, m w ^ 2 ∂μQX₂ := by
  intro m
  have := isProbabilityMeasure_jointLaw μQX₂ κ₁
  obtain ⟨hmem_ae, hint_sq, _⟩ := integral_sq_snd_jointLaw hX₁
  have hint_X₁ : Integrable (fun z : (α × ℝ) × ℝ ↦ z.2) (μQX₂ ⊗ₘ κ₁) :=
    hX₁.integrable one_le_two
  have hm_int : Integrable m μQX₂ := hint_X₁.integral_compProd
  have hvar_ae : (fun w ↦ Var[id; κ₁ w]) =ᵐ[μQX₂]
      fun w ↦ (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) - m w ^ 2 :=
    hmem_ae.mono fun w hw ↦ by
      simpa [m] using variance_eq_sub hw
  have hm_sq_le : ∀ᵐ w ∂μQX₂, ‖m w ^ 2‖ ≤ ∫ x₁, x₁ ^ 2 ∂(κ₁ w) :=
    hmem_ae.mono fun w hw ↦ by
      have hv_nn : 0 ≤ Var[id; κ₁ w] := variance_nonneg id (κ₁ w)
      have hv_eq : Var[id; κ₁ w] = (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) - m w ^ 2 := by
        simpa [m] using variance_eq_sub hw
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith
  have hm_sq_int : Integrable (fun w ↦ m w ^ 2) μQX₂ :=
    hint_sq.mono' (hm_int.aestronglyMeasurable.pow 2) hm_sq_le
  have hm_mem : MemLp m 2 μQX₂ :=
    (memLp_two_iff_integrable_sq hm_int.aestronglyMeasurable).mpr hm_sq_int
  have hvar_int : Integrable (fun w ↦ Var[id; κ₁ w]) μQX₂ :=
    (hint_sq.sub hm_sq_int).congr hvar_ae.symm
  refine ⟨hm_mem, hvar_int, ?_⟩
  rw [condVar_def, integral_congr_ae hvar_ae, integral_sub hint_sq hm_sq_int]

/-- Nonnegativity and power upper bound on conditional variance:
`0 ≤ condVar μQX₂ κ₁ ≤ p₁`. -/
theorem condVar_nonneg_and_le {α : Type*} [MeasurableSpace α] {μQX₂ : Measure (α × ℝ)}
    [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    {p₁ : ℝ} (hp₁ : ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂ ≤ p₁) :
    0 ≤ condVar μQX₂ κ₁ ∧ condVar μQX₂ κ₁ ≤ p₁ := by
  obtain ⟨_, _, hdecomp⟩ := condMean_memLp_and_condVar_eq hX₁
  have hnn : 0 ≤ condVar μQX₂ κ₁ :=
    integral_nonneg fun w ↦ variance_nonneg id (κ₁ w)
  have hm_nn : 0 ≤ ∫ w, (∫ x₁, x₁ ∂(κ₁ w)) ^ 2 ∂μQX₂ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact ⟨hnn, by linarith⟩

/-- Orthogonal decomposition bound on the conditional mean energy:
`∫ w, (∫ x₁, x₁ ∂(κ₁ w)) ^ 2 ∂μQX₂ ≤ p₁ - condVar μQX₂ κ₁`. -/
theorem integral_condMean_sq_le {α : Type*} [MeasurableSpace α] {μQX₂ : Measure (α × ℝ)}
    [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    {p₁ : ℝ} (hp₁ : ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂ ≤ p₁) :
    ∫ w, (∫ x₁, x₁ ∂(κ₁ w)) ^ 2 ∂μQX₂ ≤ p₁ - condVar μQX₂ κ₁ := by
  obtain ⟨_, _, hdecomp⟩ := condMean_memLp_and_condVar_eq hX₁
  linarith

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt ((∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P)) := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P := hg.integrable_sq
  have hfg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  set A := ∫ ω, f ω ^ 2 ∂P
  set B := ∫ ω, g ω ^ 2 ∂P
  set C := ∫ ω, f ω * g ω ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hnn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) P := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) P := hfg.const_mul (2 * t)
    have h12 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) P := h1.sub h2
    have hexp : (fun ω ↦ (t * f ω - g ω) ^ 2) =
        fun ω ↦ (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) + g ω ^ 2 := by
      funext ω; ring
    rw [hexp, integral_add h12 hg2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hC_sq : C ^ 2 ≤ A * B := by
    rcases hA.eq_or_lt with hA0 | hApos
    · have h0 : ∀ t : ℝ, 0 ≤ -2 * t * C + B := fun t ↦ by
        have := hquad t; rw [← hA0, mul_zero, zero_sub] at this; linarith
      have hC0 : C = 0 := by
        by_contra hne
        have := h0 ((B + 1) / (2 * C))
        have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hne]
        linarith
      rw [hC0, ← hA0]; norm_num
    · have h := hquad (C / A)
      have hmul : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hApos.ne']; ring
      nlinarith [mul_nonneg hApos.le h]
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC_sq

theorem memLp_id_sumLaw {α : Type*} [MeasurableSpace α] {μQX₂ : Measure (α × ℝ)}
    [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    (hX₂ : MemLp (fun w : α × ℝ ↦ w.2) 2 μQX₂) :
    MemLp id 2 (sumLaw μQX₂ κ₁) := by
  have := isProbabilityMeasure_jointLaw μQX₂ κ₁
  have hfst : (jointLaw μQX₂ κ₁).map Prod.fst = μQX₂ := Measure.fst_compProd μQX₂ κ₁
  have hX₂_joint : MemLp (fun z : (α × ℝ) × ℝ ↦ z.1.2) 2 (jointLaw μQX₂ κ₁) :=
    (memLp_map_measure_iff (μ := jointLaw μQX₂ κ₁)
      (f := Prod.fst) (g := fun w : α × ℝ ↦ w.2)
      (hf := measurable_fst.aemeasurable)
      (hg := (hfst.symm ▸ hX₂).aestronglyMeasurable)).mp (hfst.symm ▸ hX₂)
  have hsum : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2 + z.1.2) 2 (jointLaw μQX₂ κ₁) :=
    hX₁.add hX₂_joint
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_snd.add (measurable_snd.comp measurable_fst)).aemeasurable).mpr hsum

/-- **Coupled Sum-Variance Bound (Appendix C, Eq. 77)**: for any coupled probability law
`(μQX₂, κ₁)` satisfying the second-moment power bounds `p₁` and `p₂`, the marginal sum
`X_{1,j} + X_{2,j}` has variance bounded by
`p₁ + p₂ + 2 * √((p₁ - condVar μQX₂ κ₁) * p₂)`. -/
theorem variance_sumLaw_le {α : Type*} [MeasurableSpace α] {μQX₂ : Measure (α × ℝ)}
    [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    (hX₂ : MemLp (fun w : α × ℝ ↦ w.2) 2 μQX₂)
    {p₁ p₂ : ℝ} (hp₁ : ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂ ≤ p₁)
    (hp₂ : ∫ w, w.2 ^ 2 ∂μQX₂ ≤ p₂) :
    Var[id; sumLaw μQX₂ κ₁] ≤
      p₁ + p₂ + 2 * Real.sqrt ((p₁ - condVar μQX₂ κ₁) * p₂) := by
  have := isProbabilityMeasure_jointLaw μQX₂ κ₁
  have := isProbabilityMeasure_sumLaw μQX₂ κ₁
  have hfst : (jointLaw μQX₂ κ₁).map Prod.fst = μQX₂ := Measure.fst_compProd μQX₂ κ₁
  have hX₂_joint : MemLp (fun z : (α × ℝ) × ℝ ↦ z.1.2) 2 (jointLaw μQX₂ κ₁) :=
    (memLp_map_measure_iff (μ := jointLaw μQX₂ κ₁)
      (f := Prod.fst) (g := fun w : α × ℝ ↦ w.2)
      (hf := measurable_fst.aemeasurable)
      (hg := (hfst.symm ▸ hX₂).aestronglyMeasurable)).mp (hfst.symm ▸ hX₂)
  have hS_meas : Measurable (fun z : (α × ℝ) × ℝ ↦ z.2 + z.1.2) :=
    measurable_snd.add (measurable_snd.comp measurable_fst)
  have hS_mem : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2 + z.1.2) 2 (jointLaw μQX₂ κ₁) :=
    hX₁.add hX₂_joint
  have hvar_le : Var[id; sumLaw μQX₂ κ₁] ≤ ∫ z, (z.2 + z.1.2) ^ 2 ∂(jointLaw μQX₂ κ₁) := by
    rw [sumLaw_def, variance_map aemeasurable_id hS_meas.aemeasurable]
    change Var[fun z : (α × ℝ) × ℝ ↦ z.2 + z.1.2; jointLaw μQX₂ κ₁] ≤ _
    have hv := variance_eq_sub hS_mem
    simp only [Pi.pow_apply] at hv
    linarith [sq_nonneg ((jointLaw μQX₂ κ₁)[fun z : (α × ℝ) × ℝ ↦ z.2 + z.1.2])]
  have hsq1 : Integrable (fun z : (α × ℝ) × ℝ ↦ z.2 ^ 2) (jointLaw μQX₂ κ₁) := hX₁.integrable_sq
  have hsq2 : Integrable (fun z : (α × ℝ) × ℝ ↦ z.1.2 ^ 2) (jointLaw μQX₂ κ₁) :=
    hX₂_joint.integrable_sq
  have hmul : Integrable (fun z : (α × ℝ) × ℝ ↦ z.2 * z.1.2) (jointLaw μQX₂ κ₁) :=
    hX₁.integrable_mul hX₂_joint
  have hexp : ∫ z, (z.2 + z.1.2) ^ 2 ∂(jointLaw μQX₂ κ₁) =
      (∫ z, z.2 ^ 2 ∂(jointLaw μQX₂ κ₁)) + (∫ z, z.1.2 ^ 2 ∂(jointLaw μQX₂ κ₁)) +
        2 * ∫ z, z.2 * z.1.2 ∂(jointLaw μQX₂ κ₁) := by
    have h12 : Integrable (fun z : (α × ℝ) × ℝ ↦ z.2 ^ 2 + z.1.2 ^ 2) (jointLaw μQX₂ κ₁) :=
      hsq1.add hsq2
    have h2m : Integrable (fun z : (α × ℝ) × ℝ ↦ 2 * (z.2 * z.1.2)) (jointLaw μQX₂ κ₁) :=
      hmul.const_mul 2
    have hfun : (fun z : (α × ℝ) × ℝ ↦ (z.2 + z.1.2) ^ 2) =
        fun z ↦ (z.2 ^ 2 + z.1.2 ^ 2) + 2 * (z.2 * z.1.2) := by funext z; ring
    rw [hfun, integral_add h12 h2m, integral_add hsq1 hsq2, integral_const_mul]
  have hterm1 : ∫ z, z.2 ^ 2 ∂(jointLaw μQX₂ κ₁) ≤ p₁ := by
    rw [← (integral_sq_snd_jointLaw hX₁).2.2]; exact hp₁
  have hterm2 : ∫ z, z.1.2 ^ 2 ∂(jointLaw μQX₂ κ₁) ≤ p₂ := by
    have heq : ∫ z, z.1.2 ^ 2 ∂(jointLaw μQX₂ κ₁) = ∫ w, w.2 ^ 2 ∂μQX₂ := by
      have hmap := integral_map (μ := jointLaw μQX₂ κ₁) (φ := Prod.fst)
        measurable_fst.aemeasurable
        (f := fun w : α × ℝ ↦ w.2 ^ 2) (hfst.symm ▸ hX₂.integrable_sq.aestronglyMeasurable)
      rw [hfst] at hmap; exact hmap.symm
    rw [heq]; exact hp₂
  have hterm3 : ∫ z, z.2 * z.1.2 ∂(jointLaw μQX₂ κ₁) ≤
      Real.sqrt ((p₁ - condVar μQX₂ κ₁) * p₂) := by
    have hcomp : ∫ z, z.2 * z.1.2 ∂(jointLaw μQX₂ κ₁) =
        ∫ w, (∫ x₁, x₁ ∂(κ₁ w)) * w.2 ∂μQX₂ := by
      rw [jointLaw_def, Measure.integral_compProd hmul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
        simp [integral_mul_const])
    rw [hcomp]
    obtain ⟨hm_mem, _, _⟩ := condMean_memLp_and_condVar_eq hX₁
    have hcs := integral_mul_le_sqrt_mul_sqrt hm_mem hX₂
    have hm_le := integral_condMean_sq_le hX₁ hp₁
    have hX₂_nn : 0 ≤ ∫ w, w.2 ^ 2 ∂μQX₂ := integral_nonneg fun _ ↦ sq_nonneg _
    have hm_nn : 0 ≤ ∫ w, (∫ x₁, x₁ ∂(κ₁ w)) ^ 2 ∂μQX₂ := integral_nonneg fun _ ↦ sq_nonneg _
    exact hcs.trans (Real.sqrt_le_sqrt (mul_le_mul hm_le hp₂ hX₂_nn (hm_nn.trans hm_le)))
  linarith

theorem variance_sumLaw_le_unfav {α : Type*} [MeasurableSpace α] {μQX₂ : Measure (α × ℝ)}
    [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    (hX₂ : MemLp (fun w : α × ℝ ↦ w.2) 2 μQX₂)
    {p₁ p₂ : ℝ} (hp₁ : ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂ ≤ p₁)
    (hp₂ : ∫ w, w.2 ^ 2 ∂μQX₂ ≤ p₂) :
    Var[id; sumLaw μQX₂ κ₁] ≤ p₁ + p₂ + 2 * Real.sqrt (p₁ * p₂) := by
  have hle := variance_sumLaw_le hX₁ hX₂ hp₁ hp₂
  have hcv := (condVar_nonneg_and_le hX₁ hp₁).1
  have hp₂_nn : 0 ≤ p₂ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hp₂
  have hsq : Real.sqrt ((p₁ - condVar μQX₂ κ₁) * p₂) ≤ Real.sqrt (p₁ * p₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hp₂_nn)
  linarith

/-! ### Conditional 1D Entropy Power Inequality & Conditional Entropy Bounds (Eq. 76) -/

private noncomputable def epiPsi (c t : ℝ) : ℝ :=
  2⁻¹ * Real.log (Real.exp (2 * t) + c)

private noncomputable def epiPsiDeriv (c t : ℝ) : ℝ :=
  Real.exp (2 * t) / (Real.exp (2 * t) + c)

private lemma hasDerivAt_epiPsi {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (epiPsi c) (epiPsiDeriv c t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s) + c) (2 * Real.exp (2 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    simpa [mul_comm] using (h1.exp).add_const c
  have hpos : 0 < Real.exp (2 * t) + c := add_pos (Real.exp_pos _) hc
  have hlog := (hexp.log hpos.ne').const_mul (2⁻¹ : ℝ)
  refine hlog.congr_deriv ?_
  dsimp only [epiPsiDeriv]; field_simp [hpos.ne']

private lemma epiPsiDeriv_mono {c : ℝ} (hc : 0 < c) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    epiPsiDeriv c s₁ ≤ epiPsiDeriv c s₂ := by
  have he1 : 0 < Real.exp (2 * s₁) := Real.exp_pos _
  have he2 : 0 < Real.exp (2 * s₂) := Real.exp_pos _
  have h1 : 0 < Real.exp (2 * s₁) + c := add_pos he1 hc
  have h2 : 0 < Real.exp (2 * s₂) + c := add_pos he2 hc
  have hle : Real.exp (2 * s₁) ≤ Real.exp (2 * s₂) := Real.exp_le_exp.mpr (by linarith)
  dsimp only [epiPsiDeriv]
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

private lemma epiPsi_tangent_le {c : ℝ} (hc : 0 < c) (t₀ t : ℝ) :
    epiPsi c t₀ + epiPsiDeriv c t₀ * (t - t₀) ≤ epiPsi c t := by
  set g : ℝ → ℝ := fun s ↦ epiPsi c s - epiPsi c t₀ - epiPsiDeriv c t₀ * (s - t₀)
  have hg0 : g t₀ = 0 := by simp [g]
  have hd (s : ℝ) : HasDerivAt g (epiPsiDeriv c s - epiPsiDeriv c t₀) s := by
    have h1 := (hasDerivAt_epiPsi hc s).sub_const (epiPsi c t₀)
    have h2 : HasDerivAt (fun x : ℝ ↦ epiPsiDeriv c t₀ * (x - t₀)) (epiPsiDeriv c t₀) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (epiPsiDeriv c t₀)
    exact h1.sub h2
  suffices 0 ≤ g t by dsimp only [g] at this; linarith
  rcases le_total t₀ t with hle | hge
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd s).deriv, sub_nonneg]
        exact epiPsiDeriv_mono hc (interior_subset hs).1)
    rw [← hg0]
    exact hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t t₀)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd s).deriv, sub_nonpos]
        exact epiPsiDeriv_mono hc (interior_subset hs).2)
    rw [← hg0]
    exact hanti (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge

private lemma pointwise_toReal_diffEntropy_conv_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {v t : ℝ} (hv : Var[id; P] ≤ v) (ht : 0 < t) :
    (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + t)) := by
  have hv_nn : 0 ≤ v := (variance_nonneg id P).trans hv
  have hvt_pos : 0 < v + t := add_pos_of_nonneg_of_pos hv_nn ht
  have hQ2 := memLp_id_two_conv_gaussianReal h2 t.toNNReal
  have hρ := hasLocationScore_gaussianSmoothedScore P (Real.toNNReal_pos.mpr ht).ne'
  have hvar : Var[id; P ∗ gaussianReal 0 t.toNNReal] ≤ v + t := by
    rw [Measure.conv, variance_map aemeasurable_id measurable_add.aemeasurable]
    have hadd := variance_add_prod h2 (memLp_id_gaussianReal 2 (μ := 0) (v := t.toNNReal))
    simp only [variance_id_gaussianReal, Real.coe_toNNReal _ ht.le, id_eq] at hadd
    change Var[fun p : ℝ × ℝ ↦ p.1 + p.2; P.prod (gaussianReal 0 t.toNNReal)] ≤ v + t
    linarith
  exact EReal.toReal_le_toReal (diffEntropy_le_of_variance_le hQ2 hvt_pos hvar)
    (hρ.diffEntropy_ne_bot hQ2) (EReal.coe_ne_top _)

private lemma pointwise_gaussian_diffEntropy_le_conv {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {t : ℝ} (ht : 0 < t) :
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * t) ≤
      (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal := by
  have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have hρ := hasLocationScore_gaussianSmoothedScore P ht_ne
  have hQ2 := memLp_id_two_conv_gaussianReal h2 t.toNNReal
  have hstam := hρ.two_pi_exp_one_le_exp_mul_locationFisherInfo hQ2
  have hJ_le : (locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal)).toReal ≤ t⁻¹ := by
    have h1 := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr ht_ne))
      (locationFisherInfo_conv_gaussianReal_le P t.toNNReal)
    rwa [ENNReal.toReal_inv, ENNReal.coe_toReal, Real.coe_toNNReal _ ht.le] at h1
  have hmul := hstam.trans (mul_le_mul_of_nonneg_left hJ_le (Real.exp_pos _).le)
  have hexp : 2 * Real.pi * Real.exp 1 * t ≤
      Real.exp (2 * (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal) :=
    (le_div_iff₀ ht).mp (by simpa [div_eq_mul_inv] using hmul)
  have hlog := Real.log_le_log (by positivity) hexp
  rw [Real.log_exp] at hlog; linarith

private lemma pointwise_epiPsi_le_conv {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {ν_j μ_j : ℝ} (hν : 0 < ν_j) (hfav : ν_j < μ_j) :
    epiPsi (2 * Real.pi * Real.exp 1 * (μ_j - ν_j))
        (diffEntropy (P ∗ gaussianReal 0 ν_j.toNNReal)).toReal ≤
      (diffEntropy (P ∗ gaussianReal 0 μ_j.toNNReal)).toReal := by
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hdiff : 0 < μ_j - ν_j := sub_pos.mpr hfav
  set P_Y := P ∗ gaussianReal 0 ν_j.toNNReal
  set P_Z' := gaussianReal 0 (μ_j - ν_j).toNNReal
  have hPY_Z' : P_Y ∗ P_Z' = P ∗ gaussianReal 0 μ_j.toNNReal := by
    dsimp only [P_Y, P_Z']
    rw [Measure.conv_assoc, gaussianReal_conv_gaussianReal, add_zero,
      ← Real.toNNReal_add hν.le hdiff.le, add_sub_cancel]
  have hρY := hasLocationScore_gaussianSmoothedScore P (Real.toNNReal_pos.mpr hν).ne'
  have hρZ' := hasLocationScore_gaussianReal 0 (Real.toNNReal_pos.mpr hdiff).ne'
  have hPY2 := memLp_id_two_conv_gaussianReal h2 ν_j.toNNReal
  have hepi := hρY.exp_two_mul_diffEntropy_add_le_conv hρZ' hPY2 (memLp_id_gaussianReal 2)
  have hZ'_ent : (diffEntropy P_Z').toReal =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (μ_j - ν_j)) := by
    dsimp only [P_Z']
    rw [diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr hdiff).ne', EReal.toReal_coe,
      Real.coe_toNNReal _ hdiff.le]
  rw [hPY_Z', hZ'_ent,
    show 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (μ_j - ν_j))) =
      Real.log (2 * Real.pi * Real.exp 1 * (μ_j - ν_j)) by ring,
    Real.exp_log (mul_pos h2pe hdiff)] at hepi
  have hlog := Real.log_le_log (add_pos (Real.exp_pos _) (mul_pos h2pe hdiff)) hepi
  rw [Real.log_exp] at hlog
  dsimp only [epiPsi]; linarith

/-- **Conditional 1D Entropy Power Inequality (Appendix C, Eq. 76)**: for any coupled law
`(μQX₂, κ₁)` and favorable subchannel `0 < ν_j < μ_j`, averaging the pointwise 1D EPI via
convexity of `t ↦ (1/2) log(e^{2t} + 2πe(μ_j - ν_j))` and Jensen's inequality for `log` yields
an effective conditional variance `ṽ ∈ [0, condVar μQX₂ κ₁]` satisfying Eq. (76) for all
`γ₁ ≥ 0`. -/
theorem condDiffEntropy_epi_bound {α : Type*} [MeasurableSpace α] {μQX₂ : Measure (α × ℝ)}
    [IsProbabilityMeasure μQX₂] {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    {γ₁ ν_j μ_j : ℝ} (hγ : 0 ≤ γ₁) (hν : 0 < ν_j) (hfav : ν_j < μ_j)
    (hEnt_ν : Integrable
      (fun w ↦ (diffEntropy (κ₁ w ∗ gaussianReal 0 ν_j.toNNReal)).toReal) μQX₂)
    (hEnt_μ : Integrable
      (fun w ↦ (diffEntropy (κ₁ w ∗ gaussianReal 0 μ_j.toNNReal)).toReal) μQX₂) :
    ∃ v_tilde : ℝ, 0 ≤ v_tilde ∧ v_tilde ≤ condVar μQX₂ κ₁ ∧
      (γ₁ - 1) * condDiffEntropy μQX₂ κ₁ ν_j - γ₁ * condDiffEntropy μQX₂ κ₁ μ_j ≤
        ((γ₁ - 1) / 2) * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + ν_j)) -
          (γ₁ / 2) * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + μ_j)) := by
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hdiff : 0 < μ_j - ν_j := sub_pos.mpr hfav
  have hc : 0 < 2 * Real.pi * Real.exp 1 * (μ_j - ν_j) := mul_pos h2pe hdiff
  obtain ⟨hmem_ae, _, _⟩ := integral_sq_snd_jointLaw hX₁
  obtain ⟨_, hvar_int, _⟩ := condMean_memLp_and_condVar_eq hX₁
  set H_Y := condDiffEntropy μQX₂ κ₁ ν_j
  set H_Y2 := condDiffEntropy μQX₂ κ₁ μ_j
  set v := condVar μQX₂ κ₁
  have hv_nn : 0 ≤ v := integral_nonneg fun w ↦ variance_nonneg id (κ₁ w)
  have hHY_lb : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_j) ≤ H_Y := by
    have hconst := integral_const (μ := μQX₂) (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_j))
    simp only [probReal_univ, smul_eq_mul, one_mul] at hconst
    rw [← hconst]
    exact integral_mono_ae (integrable_const _) hEnt_ν
      (hmem_ae.mono fun w hw ↦ pointwise_gaussian_diffEntropy_le_conv hw hν)
  have hHY_ub : H_Y ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + ν_j)) := by
    have hvν_pos : 0 < v + ν_j := add_pos_of_nonneg_of_pos hv_nn hν
    set c₀ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + ν_j))
    set g : α × ℝ → ℝ := fun w ↦ c₀ + 2⁻¹ * ((Var[id; κ₁ w] - v) / (v + ν_j))
    have hsub_int : Integrable (fun w ↦ Var[id; κ₁ w] - v) μQX₂ :=
      hvar_int.sub (integrable_const v)
    have hterm_int : Integrable (fun w ↦ 2⁻¹ * ((Var[id; κ₁ w] - v) / (v + ν_j))) μQX₂ :=
      (hsub_int.div_const (v + ν_j)).const_mul (2⁻¹ : ℝ)
    have hg_int : Integrable g μQX₂ := (integrable_const c₀).add hterm_int
    have hg_eq : ∫ w, g w ∂μQX₂ = c₀ := by
      dsimp only [g]
      rw [integral_add (integrable_const c₀) hterm_int,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_div, integral_sub hvar_int (integrable_const v), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      change c₀ + 2⁻¹ * ((v - v) / (v + ν_j)) = c₀
      simp
    rw [← hg_eq]
    refine integral_mono_ae hEnt_ν hg_int (hmem_ae.mono fun w hw ↦ ?_)
    have hpt := pointwise_toReal_diffEntropy_conv_le hw le_rfl hν
    have hwν_pos : 0 < Var[id; κ₁ w] + ν_j := add_pos_of_nonneg_of_pos (variance_nonneg id _) hν
    have hlog_step : Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ₁ w] + ν_j)) -
        Real.log (2 * Real.pi * Real.exp 1 * (v + ν_j)) ≤ (Var[id; κ₁ w] - v) / (v + ν_j) := by
      rw [← Real.log_div (mul_pos h2pe hwν_pos).ne' (mul_pos h2pe hvν_pos).ne']
      have hratio : (2 * Real.pi * Real.exp 1 * (Var[id; κ₁ w] + ν_j)) /
          (2 * Real.pi * Real.exp 1 * (v + ν_j)) = (Var[id; κ₁ w] + ν_j) / (v + ν_j) :=
        mul_div_mul_left _ _ h2pe.ne'
      rw [hratio]
      have hlin := Real.log_le_sub_one_of_pos (div_pos hwν_pos hvν_pos)
      have hsub : (Var[id; κ₁ w] + ν_j) / (v + ν_j) - 1 = (Var[id; κ₁ w] - v) / (v + ν_j) := by
        field_simp [hvν_pos.ne']; ring
      linarith
    dsimp only [g, c₀]; linarith
  have hHY2_lb : epiPsi (2 * Real.pi * Real.exp 1 * (μ_j - ν_j)) H_Y ≤ H_Y2 := by
    set c := 2 * Real.pi * Real.exp 1 * (μ_j - ν_j)
    set L : α × ℝ → ℝ := fun w ↦ epiPsi c H_Y + epiPsiDeriv c H_Y *
      ((diffEntropy (κ₁ w ∗ gaussianReal 0 ν_j.toNNReal)).toReal - H_Y)
    have hsub_int : Integrable
        (fun w ↦ (diffEntropy (κ₁ w ∗ gaussianReal 0 ν_j.toNNReal)).toReal - H_Y) μQX₂ :=
      hEnt_ν.sub (integrable_const H_Y)
    have hterm_int : Integrable
        (fun w ↦ epiPsiDeriv c H_Y *
          ((diffEntropy (κ₁ w ∗ gaussianReal 0 ν_j.toNNReal)).toReal - H_Y)) μQX₂ :=
      hsub_int.const_mul (epiPsiDeriv c H_Y)
    have hL_int : Integrable L μQX₂ := (integrable_const _).add hterm_int
    have hL_eq : ∫ w, L w ∂μQX₂ = epiPsi c H_Y := by
      dsimp only [L]
      rw [integral_add (integrable_const _) hterm_int,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_sub hEnt_ν (integrable_const H_Y), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      change epiPsi c H_Y + epiPsiDeriv c H_Y * (H_Y - H_Y) = epiPsi c H_Y
      simp
    rw [← hL_eq]
    refine integral_mono_ae hL_int hEnt_μ (hmem_ae.mono fun w hw ↦ ?_)
    exact (epiPsi_tangent_le hc H_Y _).trans (pointwise_epiPsi_le_conv hw hν hfav)
  set v_tilde := Real.exp (2 * H_Y) / (2 * Real.pi * Real.exp 1) - ν_j
  have hv_tilde_nn : 0 ≤ v_tilde := by
    dsimp only [v_tilde]
    rw [sub_nonneg, le_div_iff₀ h2pe]
    have hexp := Real.exp_le_exp.mpr (by linarith : Real.log (2 * Real.pi * Real.exp 1 * ν_j) ≤
      2 * H_Y)
    rwa [Real.exp_log (mul_pos h2pe hν), mul_comm] at hexp
  have hv_tilde_le : v_tilde ≤ v := by
    dsimp only [v_tilde]
    rw [sub_le_iff_le_add, div_le_iff₀ h2pe]
    have hexp := Real.exp_le_exp.mpr (by linarith : 2 * H_Y ≤
      Real.log (2 * Real.pi * Real.exp 1 * (v + ν_j)))
    rw [Real.exp_log (mul_pos h2pe (add_pos_of_nonneg_of_pos hv_nn hν))] at hexp
    linarith
  have hHY_eq : H_Y = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + ν_j)) := by
    have hmul : 2 * Real.pi * Real.exp 1 * (v_tilde + ν_j) = Real.exp (2 * H_Y) := by
      dsimp only [v_tilde]; field_simp [h2pe.ne']; ring
    rw [hmul, Real.log_exp]; ring
  have hHY2_ge : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + μ_j)) ≤ H_Y2 := by
    have hsum : 2 * Real.pi * Real.exp 1 * (v_tilde + μ_j) =
        Real.exp (2 * H_Y) + 2 * Real.pi * Real.exp 1 * (μ_j - ν_j) := by
      dsimp only [v_tilde]; field_simp [h2pe.ne']; ring
    simpa [epiPsi, hsum] using hHY2_lb
  refine ⟨v_tilde, hv_tilde_nn, hv_tilde_le, ?_⟩
  rw [hHY_eq]; nlinarith

/-! ### Explicit Coupled Gaussian Superposition Kernels (Appendix C Achievability) -/

/-- Marginal joint law of `(Q, X₂)` where `Q ~ N(0, 1)` and `X₂ = √p₂ * Q`. -/
noncomputable def gaussianSuperpositionQX₂ (p₂ : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).map fun q ↦ (q, Real.sqrt p₂ * q)

/-- Conditional Gaussian Markov kernel of `X₁ | (Q, X₂) ~ N(√a * Q, b)`. -/
noncomputable def gaussianSuperpositionKernel (a b : ℝ) : Kernel (ℝ × ℝ) ℝ :=
  Kernel.mk (fun w ↦ gaussianReal (Real.sqrt a * w.1) b.toNNReal)
    (measurable_gaussianReal.comp ((measurable_const.mul measurable_fst).prodMk measurable_const))

theorem isProbabilityMeasure_gaussianSuperpositionQX₂ (p₂ : ℝ) :
    IsProbabilityMeasure (gaussianSuperpositionQX₂ p₂) := by
  have hφ : Measurable (fun q : ℝ ↦ (q, Real.sqrt p₂ * q)) :=
    measurable_id.prodMk (measurable_const.mul measurable_id)
  exact ⟨by rw [gaussianSuperpositionQX₂, Measure.map_apply hφ MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem isMarkovKernel_gaussianSuperpositionKernel (a b : ℝ) :
    IsMarkovKernel (gaussianSuperpositionKernel a b) :=
  ⟨fun w ↦ by
    change IsProbabilityMeasure (gaussianReal (Real.sqrt a * w.1) b.toNNReal)
    infer_instance⟩

theorem memLp_snd_gaussianSuperpositionQX₂ (p₂ : ℝ) :
    MemLp (fun w : ℝ × ℝ ↦ w.2) 2 (gaussianSuperpositionQX₂ p₂) := by
  have hφ : Measurable (fun q : ℝ ↦ (q, Real.sqrt p₂ * q)) :=
    measurable_id.prodMk (measurable_const.mul measurable_id)
  rw [gaussianSuperpositionQX₂]
  refine (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hφ.aemeasurable).mpr ?_
  change MemLp (fun q : ℝ ↦ Real.sqrt p₂ * q) 2 (gaussianReal 0 1)
  exact (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).const_mul (Real.sqrt p₂)

theorem memLp_snd_jointLaw_gaussianSuperposition {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p₂ : ℝ) :
    MemLp (fun z : (ℝ × ℝ) × ℝ ↦ z.2) 2
      (jointLaw (gaussianSuperpositionQX₂ p₂) (gaussianSuperpositionKernel a b)) := by
  have := isProbabilityMeasure_gaussianSuperpositionQX₂ p₂
  have := isMarkovKernel_gaussianSuperpositionKernel a b
  rw [memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable, jointLaw_def,
    Measure.integrable_compProd_iff (measurable_snd.pow_const 2).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun w ↦ (memLp_id_gaussianReal 2).integrable_sq, ?_⟩
  have hinner (w : ℝ × ℝ) :
      ∫ x₁, ‖x₁ ^ 2‖ ∂(gaussianSuperpositionKernel a b w) = a * w.1 ^ 2 + b := by
    have hnorm : (fun x₁ : ℝ ↦ ‖x₁ ^ 2‖) = fun x₁ ↦ x₁ ^ 2 :=
      funext fun x₁ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x₁)]
    rw [hnorm]
    change ∫ x₁, x₁ ^ 2 ∂(gaussianReal (Real.sqrt a * w.1) b.toNNReal) = a * w.1 ^ 2 + b
    have hvar := variance_eq_sub (μ := gaussianReal (Real.sqrt a * w.1) b.toNNReal) (X := id)
      (memLp_id_gaussianReal 2)
    simp only [variance_id_gaussianReal, integral_id_gaussianReal, Pi.pow_apply, id_eq,
      Real.coe_toNNReal _ hb] at hvar
    have hsq : (Real.sqrt a * w.1) ^ 2 = a * w.1 ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]
    linarith
  simp_rw [hinner]
  have hφ : Measurable (fun q : ℝ ↦ (q, Real.sqrt p₂ * q)) :=
    measurable_id.prodMk (measurable_const.mul measurable_id)
  have hcont : Continuous (fun w : ℝ × ℝ ↦ a * w.1 ^ 2 + b) :=
    (continuous_const.mul (continuous_fst.pow 2)).add continuous_const
  rw [gaussianSuperpositionQX₂, integrable_map_measure hcont.aestronglyMeasurable hφ.aemeasurable]
  exact ((memLp_id_gaussianReal 2).integrable_sq.const_mul a).add (integrable_const b)

theorem gaussianSuperpositionQX₂_second_moment {p₂ : ℝ} (hp₂ : 0 ≤ p₂) :
    ∫ w, w.2 ^ 2 ∂(gaussianSuperpositionQX₂ p₂) = p₂ := by
  have hφ : Measurable (fun q : ℝ ↦ (q, Real.sqrt p₂ * q)) :=
    measurable_id.prodMk (measurable_const.mul measurable_id)
  have hcont : Continuous (fun w : ℝ × ℝ ↦ w.2 ^ 2) := continuous_snd.pow 2
  rw [gaussianSuperpositionQX₂, integral_map hφ.aemeasurable hcont.aestronglyMeasurable]
  simp only [mul_pow, Real.sq_sqrt hp₂, integral_const_mul]
  have h1 : ∫ q : ℝ, q ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := variance_eq_sub (μ := gaussianReal 0 1) (X := id) (memLp_id_gaussianReal 2)
    simp [variance_id_gaussianReal, integral_id_gaussianReal] at hvar
    linarith
  rw [h1, mul_one]

theorem gaussianSuperpositionKernel_second_moment {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p₂ : ℝ) :
    ∫ w, (∫ x₁, x₁ ^ 2 ∂(gaussianSuperpositionKernel a b w)) ∂(gaussianSuperpositionQX₂ p₂) =
      a + b := by
  have hinner (w : ℝ × ℝ) :
      ∫ x₁, x₁ ^ 2 ∂(gaussianSuperpositionKernel a b w) = a * w.1 ^ 2 + b := by
    change ∫ x₁, x₁ ^ 2 ∂(gaussianReal (Real.sqrt a * w.1) b.toNNReal) = a * w.1 ^ 2 + b
    have hvar := variance_eq_sub (μ := gaussianReal (Real.sqrt a * w.1) b.toNNReal) (X := id)
      (memLp_id_gaussianReal 2)
    simp only [variance_id_gaussianReal, integral_id_gaussianReal, Pi.pow_apply, id_eq,
      Real.coe_toNNReal _ hb] at hvar
    have hsq : (Real.sqrt a * w.1) ^ 2 = a * w.1 ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]
    linarith
  have hφ : Measurable (fun q : ℝ ↦ (q, Real.sqrt p₂ * q)) :=
    measurable_id.prodMk (measurable_const.mul measurable_id)
  have hcont : Continuous (fun w : ℝ × ℝ ↦ a * w.1 ^ 2 + b) :=
    (continuous_const.mul (continuous_fst.pow 2)).add continuous_const
  simp_rw [hinner]
  rw [gaussianSuperpositionQX₂, integral_map hφ.aemeasurable hcont.aestronglyMeasurable]
  have hsq_int : Integrable (fun q : ℝ ↦ q ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [integral_add (hsq_int.const_mul a) (integrable_const b), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h1 : ∫ q : ℝ, q ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := variance_eq_sub (μ := gaussianReal 0 1) (X := id) (memLp_id_gaussianReal 2)
    simp [variance_id_gaussianReal, integral_id_gaussianReal] at hvar
    linarith
  rw [h1, mul_one]

theorem sumLaw_gaussianSuperposition {a b p₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp₂ : 0 ≤ p₂) :
    sumLaw (gaussianSuperpositionQX₂ p₂) (gaussianSuperpositionKernel a b) =
      gaussianReal 0 (a + p₂ + 2 * Real.sqrt (a * p₂) + b).toNNReal := by
  have := isProbabilityMeasure_gaussianSuperpositionQX₂ p₂
  have := isMarkovKernel_gaussianSuperpositionKernel a b
  have hφ : Measurable (fun q : ℝ ↦ (q, Real.sqrt p₂ * q)) :=
    measurable_id.prodMk (measurable_const.mul measurable_id)
  have hsum_meas : Measurable (fun z : (ℝ × ℝ) × ℝ ↦ z.2 + z.1.2) :=
    measurable_snd.add (measurable_snd.comp measurable_fst)
  set c := Real.sqrt a + Real.sqrt p₂
  have hc_sq : c ^ 2 = a + p₂ + 2 * Real.sqrt (a * p₂) := by
    dsimp only [c]; rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hp₂, Real.sqrt_mul ha]; ring
  have hrhs_eq :
      gaussianReal 0 (a + p₂ + 2 * Real.sqrt (a * p₂) + b).toNNReal =
        ((gaussianReal 0 1).map (c * ·)) ∗ gaussianReal 0 b.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, gaussianReal_conv_gaussianReal, add_zero]
    congr 1; ext
    simp [Real.coe_toNNReal _ (by positivity : 0 ≤ a + p₂ + 2 * Real.sqrt (a * p₂) + b),
      Real.coe_toNNReal _ hb, hc_sq]
  rw [hrhs_eq]
  ext s hs
  rw [sumLaw_def, jointLaw_def, Measure.map_apply hsum_meas hs,
    Measure.compProd_apply (hsum_meas hs), gaussianSuperpositionQX₂,
    lintegral_map ((gaussianSuperpositionKernel a b).measurable_kernel_prodMk_left
      (hsum_meas hs)) hφ]
  have hm_const : Measurable (fun x : ℝ ↦ (gaussianReal 0 b.toNNReal)
      (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s))) :=
    (Kernel.const ℝ (gaussianReal 0 b.toNNReal)).measurable_kernel_prodMk_left (measurable_add hs)
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (measurable_add hs), lintegral_map hm_const (measurable_const_mul c)]
  refine lintegral_congr fun q ↦ ?_
  change (gaussianReal (Real.sqrt a * q) b.toNNReal) ((fun x₁ ↦ x₁ + Real.sqrt p₂ * q) ⁻¹' s) =
    (gaussianReal 0 b.toNNReal) ((fun y ↦ c * q + y) ⁻¹' s)
  rw [← Measure.map_apply (measurable_add_const (Real.sqrt p₂ * q)) hs,
    ← Measure.map_apply (measurable_const_add (c * q)) hs,
    gaussianReal_map_add_const, gaussianReal_map_const_add, zero_add]
  congr 2; dsimp only [c]; ring

theorem integrable_diffEntropy_gaussianSuperposition (a : ℝ) {b ν : ℝ} (hb : 0 ≤ b) (hν : 0 < ν)
    (p₂ : ℝ) :
    Integrable (fun w ↦ (diffEntropy (gaussianSuperpositionKernel a b w ∗
      gaussianReal 0 ν.toNNReal)).toReal) (gaussianSuperpositionQX₂ p₂) := by
  have := isProbabilityMeasure_gaussianSuperpositionQX₂ p₂
  have hconst : (fun w ↦ (diffEntropy (gaussianSuperpositionKernel a b w ∗
      gaussianReal 0 ν.toNNReal)).toReal) =
      fun _ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (b + ν)) := by
    funext w
    change (diffEntropy (gaussianReal (Real.sqrt a * w.1) b.toNNReal ∗
      gaussianReal 0 ν.toNNReal)).toReal = _
    rw [gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add hb hν.le,
      diffEntropy_gaussianReal _ (Real.toNNReal_pos.mpr (by linarith)).ne',
      EReal.toReal_coe, Real.coe_toNNReal _ (by linarith)]
  rw [hconst]
  exact integrable_const _

theorem condDiffEntropy_gaussianSuperposition (a : ℝ) {b ν : ℝ} (hb : 0 ≤ b) (hν : 0 < ν)
    (p₂ : ℝ) :
    condDiffEntropy (gaussianSuperpositionQX₂ p₂) (gaussianSuperpositionKernel a b) ν =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (b + ν)) := by
  have := isProbabilityMeasure_gaussianSuperpositionQX₂ p₂
  rw [condDiffEntropy_def]
  have hconst (w : ℝ × ℝ) :
      (diffEntropy (gaussianSuperpositionKernel a b w ∗ gaussianReal 0 ν.toNNReal)).toReal =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (b + ν)) := by
    change (diffEntropy (gaussianReal (Real.sqrt a * w.1) b.toNNReal ∗
      gaussianReal 0 ν.toNNReal)).toReal = _
    rw [gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add hb hν.le,
      diffEntropy_gaussianReal _ (Real.toNNReal_pos.mpr (by linarith)).ne',
      EReal.toReal_coe, Real.coe_toNNReal _ (by linarith)]
  simp_rw [hconst]
  simp [probReal_univ]

end Papers.arxiv_0910_4613
