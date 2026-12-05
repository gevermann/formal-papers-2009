module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Jun, Wu Junde, "Spectral
   representation of infimum of bounded quantum observables", arXiv:0906.1028 (v1),
   https://arxiv.org/abs/0906.1028, DOI: https://doi.org/10.1063/1.3253609. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0906_1028.SpectralMeasure

/-!
# Theorem 2: Spectral Representation of the Logic Infimum

This module proves Theorem 2 of `arXiv:0906.1028v1` (Shen Jun and Wu Junde, *Spectral
representation of infimum of bounded quantum observables*, J. Math. Phys. 50, 113501, 2009),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For any nonempty family `{A_α}` of bounded self-adjoint operators on a complex Hilbert space `H`:
- `infSpectralPVM_proj_compl_Icc_norm_eq_zero` and `infSpectralPVM_proj_compl_Icc_iInf_eq_zero`
  show that the spectral PVM `G = infSpectralPVM A hA` is supported on `[-‖A_α‖, ‖A_α‖]` for
  every `α`, and in fact on `[-R₀, R₀]` where `R₀ = ⨅ α, ‖A_α‖`.
- `infOperator A hA` defines the bounded self-adjoint spectral integral `∫_ℝ λ dG(λ)` via
  `ContinuousLinearMap.realIdCutoff R₀`, shown independent of any valid cutoff radius `R` via
  `infOperator_eq_integral_realIdCutoff`, with `realSpectralPVM_infOperator` identifying
  `P^C = G`.
- `isLogicInfimum_infOperator` (**Theorem 2**) proves that `C = infOperator A hA` is the unique
  Gudder logic infimum `⋀_α A_α`.
- `existsUnique_isLogicInfimum`, `isGLB_infOperator_gudderPartialOrder`, and
  `existsUnique_isLogicInfimum_set` give the resulting existence, GLB, and subset-infimum
  corollaries.
- `exists_nontrivial_infOperator_fin2` gives a concrete non-degenerate computation on
  `EuclideanSpace ℂ (Fin 2)` verifying joint non-vacuity and exactness of `infOperator`.
-/

public section

noncomputable section

namespace Papers.arxiv_0906_1028

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexOrder

section Theorem2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma loewner_add_le_add' {A₁ B₁ A₂ B₂ : H →L[ℂ] H}
    (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) : A₁ + A₂ ≤ B₁ + B₂ := by
  rw [ContinuousLinearMap.le_def] at h₁ h₂ ⊢
  have h : (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
  rw [h]
  exact h₁.add h₂

omit [CompleteSpace H] in
private lemma loewner_sum_le_sum' {κ : Type*} (s : Finset κ) (f g : κ → (H →L[ℂ] H))
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact loewner_add_le_add' (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eq_zero_of_isStarProjection_le_zero {p : H →L[ℂ] H}
    (hp : IsStarProjection p) (hle : p ≤ 0) : p = 0 := by
  ext x
  have h0 : IsStarProjection (0 : H →L[ℂ] H) :=
    isStarProjection_iff'.mpr ⟨zero_mul 0, star_zero _⟩
  have hnorm : ‖p x‖ ≤ ‖(0 : H →L[ℂ] H) x‖ :=
    StarProjection.norm_apply_le_of_le hp h0 hle x
  rw [zero_apply, norm_zero] at hnorm
  exact norm_le_zero_iff.mp hnorm

private lemma projValMeasure_proj_eq_sum_partition (P : TauCeti.ProjValMeasure ℝ H)
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (γ : BorelPartition Δ) :
    P.proj Δ hΔ = ∑ s ∈ γ.parts.attach, P.proj s.1 (γ.measurable s.1 s.2) := by
  classical
  let pm : Set ℝ → (H →L[ℂ] H) := fun s ↦
    @dite _ (MeasurableSet s) (Classical.propDecidable _) (fun hs ↦ P.proj s hs) (fun _ ↦ 0)
  have hpm : ∀ {s : Set ℝ} (hs : MeasurableSet s), pm s = P.proj s hs := fun hs ↦ by
    dsimp only [pm]; exact dite_eq_left hs
  have hRHS : (∑ s ∈ γ.parts.attach, P.proj s.1 (γ.measurable s.1 s.2)) =
      ∑ s ∈ γ.parts, pm s :=
    (Finset.sum_congr rfl fun s _ ↦ (hpm (γ.measurable s.1 s.2)).symm).trans
      (Finset.sum_attach γ.parts pm)
  rw [hRHS]
  have hind : ∀ (t : Finset (Set ℝ)) (hm : ∀ s ∈ t, MeasurableSet s),
      (t : Set (Set ℝ)).Pairwise Disjoint →
      P.proj (⋃ s ∈ t, s) (Finset.measurableSet_biUnion t hm) = ∑ s ∈ t, pm s := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
      exact P.proj_empty
    | insert a t ha ih =>
      intro hm hd
      have hma : MeasurableSet a := hm a (Finset.mem_insert_self a t)
      have hmt : ∀ s ∈ t, MeasurableSet s := fun s hs ↦ hm s (Finset.mem_insert_of_mem hs)
      have hdt : (t : Set (Set ℝ)).Pairwise Disjoint :=
        hd.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
      have hdisj : Disjoint a (⋃ s ∈ t, s) := by
        rw [Set.disjoint_iUnion₂_right]
        intro s hs
        exact hd (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hs)
          (fun heq ↦ ha (heq ▸ hs))
      have hunion : (⋃ s ∈ insert a t, s) = a ∪ ⋃ s ∈ t, s := by
        ext x; simp [Finset.mem_insert]
      have hmt_union : MeasurableSet (⋃ s ∈ t, s) := Finset.measurableSet_biUnion t hmt
      rw [P.proj_congr hunion _ (hma.union hmt_union), P.proj_union hma hmt_union hdisj,
        Finset.sum_insert ha, hpm hma, ih hmt hdt]
  rw [P.proj_congr γ.iUnion_eq.symm hΔ (Finset.measurableSet_biUnion γ.parts γ.measurable)]
  exact hind γ.parts γ.measurable γ.pairwise_disjoint

/-- For every `α`, the spectral measure `infSpectralPVM A hA` vanishes outside `[-‖A α‖, ‖A α‖]`. -/
theorem infSpectralPVM_proj_compl_Icc_norm_eq_zero {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) (α : ι) :
    (infSpectralPVM A hA).proj (Set.Icc (-‖A α‖) ‖A α‖)ᶜ measurableSet_Icc.compl = 0 := by
  have h0 : (0 : ℝ) ∉ (Set.Icc (-‖A α‖) ‖A α‖)ᶜ := by
    rw [notMem_compl_iff, mem_Icc]
    exact ⟨neg_nonpos.mpr (norm_nonneg (A α)), norm_nonneg (A α)⟩
  have hle : (infSpectralPVM A hA).proj (Set.Icc (-‖A α‖) ‖A α‖)ᶜ measurableSet_Icc.compl ≤ 0 := by
    rw [infSpectralPVM_proj]
    calc infSpectralCandidate A hA (Set.Icc (-‖A α‖) ‖A α‖)ᶜ measurableSet_Icc.compl
        ≤ infFamilyProj A hA (Set.Icc (-‖A α‖) ‖A α‖)ᶜ measurableSet_Icc.compl :=
          infSpectralCandidate_le_infFamilyProj A hA measurableSet_Icc.compl h0
      _ ≤ ((A α).realSpectralPVM (hA α)).proj (Set.Icc (-‖A α‖) ‖A α‖)ᶜ
            measurableSet_Icc.compl :=
          infFamilyProj_le A hA (Set.Icc (-‖A α‖) ‖A α‖)ᶜ measurableSet_Icc.compl α
      _ = 0 := ContinuousLinearMap.realSpectralPVM_proj_compl_Icc_norm_eq_zero (A α) (hA α) le_rfl
  exact eq_zero_of_isStarProjection_le_zero
    ((infSpectralPVM A hA).isStarProjection_proj _ _) hle

/-- The spectral measure `infSpectralPVM A hA` vanishes outside `[-R₀, R₀]` where
`R₀ = ⨅ α, ‖A α‖`. -/
theorem infSpectralPVM_proj_compl_Icc_iInf_eq_zero {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    (infSpectralPVM A hA).proj (Set.Icc (-(⨅ α, ‖A α‖)) (⨅ α, ‖A α‖))ᶜ
      measurableSet_Icc.compl = 0 := by
  let R₀ : ℝ := ⨅ α, ‖A α‖
  have hbdd : BddBelow (Set.range fun α ↦ ‖A α‖) :=
    ⟨0, Set.forall_mem_range.mpr fun α ↦ norm_nonneg (A α)⟩
  have hex : ∀ n : ℕ, ∃ α : ι, ‖A α‖ < R₀ + (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : R₀ < R₀ + (1 : ℝ) / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact (ciInf_lt_iff hbdd).mp hlt
  choose seq hseq using hex
  have hsub : (Set.Icc (-R₀) R₀)ᶜ ⊆ ⋃ n : ℕ, (Set.Icc (-‖A (seq n)‖) ‖A (seq n)‖)ᶜ := by
    intro x hx
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    have hlt_abs : R₀ < |x| := by
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith [le_ciInf fun α ↦ norm_nonneg (A α)])]; linarith
      · rw [abs_of_pos (by linarith [le_ciInf fun α ↦ norm_nonneg (A α)])]; exact h2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_abs)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le]
    have hlt : ‖A (seq n)‖ < |x| := by linarith [hseq n]
    rcases lt_or_ge x 0 with hneg | hnonneg
    · left; rw [abs_of_neg hneg] at hlt; linarith
    · right; rw [abs_of_nonneg hnonneg] at hlt; exact hlt
  ext ξ
  have hdiag_zero : ((infSpectralPVM A hA).diag ξ) (Set.Icc (-R₀) R₀)ᶜ = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have hsq := (infSpectralPVM A hA).norm_sq_proj_apply
      (Set.Icc (-‖A (seq n)‖) ‖A (seq n)‖)ᶜ measurableSet_Icc.compl ξ
    rw [infSpectralPVM_proj_compl_Icc_norm_eq_zero A hA (seq n), zero_apply,
      norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact (ENNReal.toReal_eq_zero_iff _).mp hsq.symm |>.resolve_right (measure_ne_top _ _)
  have hsq := (infSpectralPVM A hA).norm_sq_proj_apply (Set.Icc (-R₀) R₀)ᶜ
    measurableSet_Icc.compl ξ
  rw [hdiag_zero, ENNReal.toReal_zero] at hsq
  have hnorm0 : ‖(infSpectralPVM A hA).proj (Set.Icc (-R₀) R₀)ᶜ measurableSet_Icc.compl ξ‖ = 0 :=
    sq_eq_zero_iff.mp hsq
  exact norm_eq_zero.mp hnorm0

/-- The spectral integral `C = ∫_ℝ λ dG(λ)` representing the Gudder logic infimum of the family
`A`, defined using the sharp cutoff radius `R₀ = ⨅ α, ‖A α‖`. -/
def infOperator {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) : H →L[ℂ] H :=
  (infSpectralPVM A hA).integral (ContinuousLinearMap.realIdCutoff (⨅ α, ‖A α‖))

/-- Definitional unfolding of `infOperator`. -/
theorem infOperator_def {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    infOperator A hA =
      (infSpectralPVM A hA).integral (ContinuousLinearMap.realIdCutoff (⨅ α, ‖A α‖)) := by
  rfl

/-- `infOperator A hA` equals `(infSpectralPVM A hA).integral (realIdCutoff R)` for any cutoff
radius `R` outside which `infSpectralPVM A hA` vanishes. -/
theorem infOperator_eq_integral_realIdCutoff {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) {R : ℝ}
    (hsupp : (infSpectralPVM A hA).proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl = 0) :
    infOperator A hA = (infSpectralPVM A hA).integral (ContinuousLinearMap.realIdCutoff R) := by
  rw [infOperator_def]
  exact ContinuousLinearMap.integral_realIdCutoff_congr_of_proj_compl_eq_zero
    (infSpectralPVM A hA) (infSpectralPVM_proj_compl_Icc_iInf_eq_zero A hA) hsupp

/-- `infOperator A hA` equals `(infSpectralPVM A hA).integral (realIdCutoff R)` whenever
`‖A α‖ ≤ R` for some `α`. -/
theorem infOperator_eq_integral_realIdCutoff_of_norm_le {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) (α : ι) {R : ℝ} (hR : ‖A α‖ ≤ R) :
    infOperator A hA = (infSpectralPVM A hA).integral (ContinuousLinearMap.realIdCutoff R) := by
  refine infOperator_eq_integral_realIdCutoff A hA ?_
  have hsub : (Set.Icc (-R) R)ᶜ ⊆ (Set.Icc (-‖A α‖) ‖A α‖)ᶜ :=
    compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_le_neg hR) hR)
  have hmul := (infSpectralPVM A hA).proj_mul_eq_left_of_subset hsub
    measurableSet_Icc.compl measurableSet_Icc.compl
  rw [infSpectralPVM_proj_compl_Icc_norm_eq_zero A hA α, mul_zero] at hmul
  exact hmul.symm

/-- `infOperator A hA` is a bounded self-adjoint operator. -/
theorem isSelfAdjoint_infOperator {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    IsSelfAdjoint (infOperator A hA) := by
  rw [infOperator_def]
  exact ContinuousLinearMap.isSelfAdjoint_integral_realIdCutoff _ _

/-- Sharp norm bound: `‖infOperator A hA‖ ≤ ⨅ α, ‖A α‖`. -/
theorem norm_infOperator_le_iInf {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    ‖infOperator A hA‖ ≤ ⨅ α, ‖A α‖ := by
  rw [infOperator_def]
  exact ContinuousLinearMap.norm_integral_realIdCutoff_le _
    (le_ciInf fun α ↦ norm_nonneg (A α))

/-- Norm bound: `‖infOperator A hA‖ ≤ ‖A α‖` for every `α`. -/
theorem norm_infOperator_le {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) (α : ι) :
    ‖infOperator A hA‖ ≤ ‖A α‖ :=
  (norm_infOperator_le_iInf A hA).trans
    (ciInf_le ⟨0, Set.forall_mem_range.mpr fun β ↦ norm_nonneg (A β)⟩ α)

/-- The real spectral PVM of `infOperator A hA` equals `infSpectralPVM A hA`. -/
theorem realSpectralPVM_infOperator {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    (infOperator A hA).realSpectralPVM (isSelfAdjoint_infOperator A hA) = infSpectralPVM A hA :=
  ContinuousLinearMap.realSpectralPVM_integral_realIdCutoff_eq (infSpectralPVM A hA)
    (le_ciInf fun α ↦ norm_nonneg (A α)) (infSpectralPVM_proj_compl_Icc_iInf_eq_zero A hA)

/-- **Theorem 2** (`arXiv:0906.1028v1`, Section 2): for any nonempty family `{A_α}` of bounded
self-adjoint operators on a complex Hilbert space `H`, `C = infOperator A hA = ∫_ℝ λ dG(λ)` is
the Gudder logic infimum `⋀_α A_α`. -/
theorem isLogicInfimum_infOperator {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    IsLogicInfimum A (infOperator A hA) := by
  have hC : IsSelfAdjoint (infOperator A hA) := isSelfAdjoint_infOperator A hA
  have hPC : (infOperator A hA).realSpectralPVM hC = infSpectralPVM A hA :=
    realSpectralPVM_infOperator A hA
  rw [isLogicInfimum_iff]
  refine ⟨hC, fun α ↦ ?_, fun D hD hDA ↦ ?_⟩
  · rw [ContinuousLinearMap.logicLe_iff_realSpectralPVM_le (infOperator A hA) (A α) hC (hA α)]
    intro Δ hΔ h0
    rw [hPC, infSpectralPVM_proj]
    exact (infSpectralCandidate_le_infFamilyProj A hA hΔ h0).trans
      (infFamilyProj_le A hA Δ hΔ α)
  · rw [ContinuousLinearMap.logicLe_iff_realSpectralPVM_le D (infOperator A hA) hD hC]
    intro Δ hΔ h0
    rw [hPC, infSpectralPVM_proj]
    refine le_infSpectralCandidate_of_notMem A hA hΔ h0
      ((D.realSpectralPVM hD).isStarProjection_proj Δ hΔ) fun γ ↦ ?_
    rw [projValMeasure_proj_eq_sum_partition (D.realSpectralPVM hD) hΔ γ]
    refine loewner_sum_le_sum' γ.parts.attach _ _ fun s _ ↦ ?_
    have hs := γ.measurable s.1 s.2
    have h0s : (0 : ℝ) ∉ s.1 := γ.notMem_of_mem h0 s.2
    refine le_infFamilyProj A hA s.1 hs ((D.realSpectralPVM hD).isStarProjection_proj s.1 hs)
      fun α ↦ ?_
    exact (ContinuousLinearMap.logicLe_iff_realSpectralPVM_le D (A α) hD (hA α)).mp
      (hDA α) s.1 hs h0s

/-- Existence and uniqueness of the Gudder logic infimum of any nonempty family of bounded
self-adjoint operators (explicitly realized by `infOperator A hA`). -/
theorem existsUnique_isLogicInfimum {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    ∃! C : H →L[ℂ] H, IsLogicInfimum A C :=
  ⟨infOperator A hA, isLogicInfimum_infOperator A hA,
    fun _ h ↦ h.unique (isLogicInfimum_infOperator A hA)⟩

/-- `infOperator A hA` is the greatest lower bound of the range of `A` in `selfAdjoint (H →L[ℂ] H)`
under `ContinuousLinearMap.gudderPartialOrder ℂ H`. -/
theorem isGLB_infOperator_gudderPartialOrder {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    @IsGLB (selfAdjoint (H →L[ℂ] H)) (ContinuousLinearMap.gudderPartialOrder ℂ H).toLE
      (Set.range fun α ↦ (⟨A α, selfAdjoint.mem_iff.mpr (hA α)⟩ : selfAdjoint (H →L[ℂ] H)))
      ⟨infOperator A hA, selfAdjoint.mem_iff.mpr (isSelfAdjoint_infOperator A hA)⟩ :=
  (isLogicInfimum_iff_isGLB A hA (isSelfAdjoint_infOperator A hA)).mp
    (isLogicInfimum_infOperator A hA)

/-- Subset formulation of Theorem 2: every nonempty subset `𝒟 ⊆ S(H)` has a unique Gudder logic
infimum, given by `infOperator` on the subtype `𝒟`. -/
theorem existsUnique_isLogicInfimum_set (𝒟 : Set (H →L[ℂ] H)) (h𝒟_ne : 𝒟.Nonempty)
    (h𝒟 : ∀ T ∈ 𝒟, IsSelfAdjoint T) :
    ∃! C : H →L[ℂ] H, IsSelfAdjoint C ∧
      (∀ T ∈ 𝒟, ContinuousLinearMap.LogicLe C T) ∧
      (∀ D : H →L[ℂ] H, IsSelfAdjoint D →
        (∀ T ∈ 𝒟, ContinuousLinearMap.LogicLe D T) → ContinuousLinearMap.LogicLe D C) := by
  have : Nonempty 𝒟 := h𝒟_ne.to_subtype
  let A : 𝒟 → (H →L[ℂ] H) := fun T ↦ T.1
  have hA : ∀ T : 𝒟, IsSelfAdjoint (A T) := fun T ↦ h𝒟 T.1 T.2
  have hinf := isLogicInfimum_infOperator A hA
  refine ⟨infOperator A hA, ⟨hinf.isSelfAdjoint, fun T hT ↦ hinf.logicLe ⟨T, hT⟩,
    fun D hD hle ↦ hinf.le_of_forall_logicLe hD fun T ↦ hle T.1 T.2⟩, ?_⟩
  rintro C ⟨hC, hlb, hglb⟩
  exact IsLogicInfimum.unique ((isLogicInfimum_iff A C).mpr ⟨hC, fun T ↦ hlb T.1 T.2,
    fun D hD hle ↦ hglb D hD fun T hT ↦ hle ⟨T, hT⟩⟩) hinf

end Theorem2

section NonVacuityWitness

private noncomputable def diagOpFin2 (a b : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (a : ℂ) * v 0 else (b : ℂ) * v 1)
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [mul_left_comm] })

private lemma diagOpFin2_apply_0 (a b : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    diagOpFin2 a b v 0 = (a : ℂ) * v 0 := rfl

private lemma diagOpFin2_apply_1 (a b : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    diagOpFin2 a b v 1 = (b : ℂ) * v 1 := rfl

private lemma diagOpFin2_mul (a₁ b₁ a₂ b₂ : ℝ) :
    diagOpFin2 a₁ b₁ * diagOpFin2 a₂ b₂ = diagOpFin2 (a₁ * a₂) (b₁ * b₂) := by
  ext v i
  fin_cases i <;>
    simp [diagOpFin2_apply_0, diagOpFin2_apply_1, mul_assoc]

private lemma diagOpFin2_add (a₁ b₁ a₂ b₂ : ℝ) :
    diagOpFin2 a₁ b₁ + diagOpFin2 a₂ b₂ = diagOpFin2 (a₁ + a₂) (b₁ + b₂) := by
  ext v i
  fin_cases i <;>
    simp [add_apply, diagOpFin2_apply_0, diagOpFin2_apply_1, add_mul]

private lemma diagOpFin2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    diagOpFin2 a₁ b₁ - diagOpFin2 a₂ b₂ = diagOpFin2 (a₁ - a₂) (b₁ - b₂) := by
  ext v i
  fin_cases i <;>
    simp [sub_apply, diagOpFin2_apply_0, diagOpFin2_apply_1, sub_mul]

private lemma isSelfAdjoint_diagOpFin2 (a b : ℝ) : IsSelfAdjoint (diagOpFin2 a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪diagOpFin2 a b u, v⟫_ℂ = ⟪u, diagOpFin2 a b v⟫_ℂ
  have h0 : ∀ w : EuclideanSpace ℂ (Fin 2), (diagOpFin2 a b w).ofLp 0 = (a : ℂ) * w.ofLp 0 :=
    fun _ ↦ rfl
  have h1 : ∀ w : EuclideanSpace ℂ (Fin 2), (diagOpFin2 a b w).ofLp 1 = (b : ℂ) * w.ofLp 1 :=
    fun _ ↦ rfl
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, h0, h1, map_mul,
    Complex.conj_ofReal]
  ring

/-- Concrete non-vacuity and exact computation on `EuclideanSpace ℂ (Fin 2)`: the bounded
self-adjoint observables `diag(2, 3)` and `diag(2, 5)` are distinct non-projections whose logic
infimum `infOperator` is strictly nonzero and strictly smaller than both, equal to `diag(2, 0)`. -/
theorem exists_nontrivial_infOperator_fin2 :
    ∃ (A : Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (hA : ∀ b, IsSelfAdjoint (A b)),
      A true ≠ A false ∧
      infOperator A hA ≠ 0 ∧
      infOperator A hA ≠ A true ∧
      infOperator A hA ≠ A false ∧
      IsLogicInfimum A (infOperator A hA) := by
  let A : Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun b ↦ if b then diagOpFin2 2 3 else diagOpFin2 2 5
  have hA : ∀ b, IsSelfAdjoint (A b) := fun b ↦ by
    cases b <;> exact isSelfAdjoint_diagOpFin2 _ _
  let C := diagOpFin2 2 0
  have hC_sa : IsSelfAdjoint C := isSelfAdjoint_diagOpFin2 2 0
  have hC_inf : IsLogicInfimum A C := by
    rw [isLogicInfimum_iff]
    refine ⟨hC_sa, fun b ↦ ?_, fun D hD hDA ↦ ?_⟩
    · rw [ContinuousLinearMap.logicLe_iff_mul_eq_sq hC_sa (hA b)]
      cases b <;> simp [A, C, diagOpFin2_mul]
    · have h1 : D * diagOpFin2 2 3 = D * D := (hDA true).mul_eq_sq
      have h2 : D * diagOpFin2 2 5 = D * D := (hDA false).mul_eq_sq
      have hdiff : D * diagOpFin2 0 2 = 0 := by
        have hsub : diagOpFin2 2 5 - diagOpFin2 2 3 = diagOpFin2 0 2 := by
          rw [diagOpFin2_sub]; norm_num
        rw [← hsub, mul_sub, h2, h1, sub_self]
      have hP1 : D * diagOpFin2 0 1 = 0 := by
        have hscale : diagOpFin2 0 1 = diagOpFin2 0 2 * diagOpFin2 0 (1 / 2) := by
          rw [diagOpFin2_mul]; norm_num
        rw [hscale, ← mul_assoc, hdiff, zero_mul]
      rw [ContinuousLinearMap.logicLe_iff_mul_eq_sq hD hC_sa]
      have hsplit : diagOpFin2 2 3 = C + diagOpFin2 0 1 * diagOpFin2 0 3 := by
        rw [diagOpFin2_mul, diagOpFin2_add]; norm_num
      calc D * C = D * C + D * diagOpFin2 0 1 * diagOpFin2 0 3 := by rw [hP1, zero_mul, add_zero]
        _ = D * (C + diagOpFin2 0 1 * diagOpFin2 0 3) := by rw [mul_add, mul_assoc]
        _ = D * diagOpFin2 2 3 := by rw [← hsplit]
        _ = D * D := h1
  have hEq : infOperator A hA = C := (isLogicInfimum_infOperator A hA).unique hC_inf
  let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨A, hA, ?_, ?_, ?_, ?_, isLogicInfimum_infOperator A hA⟩
  · intro h
    have hv := congrArg
      (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T e1 1) h
    simp [A, e1, diagOpFin2_apply_1] at hv
  · rw [hEq]
    intro h
    have hv := congrArg
      (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T e0 0) h
    simp [C, e0, diagOpFin2_apply_0] at hv
  · rw [hEq]
    intro h
    have hv := congrArg
      (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T e1 1) h
    simp [A, C, e1, diagOpFin2_apply_1] at hv
  · rw [hEq]
    intro h
    have hv := congrArg
      (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T e1 1) h
    simp [A, C, e1, diagOpFin2_apply_1] at hv

end NonVacuityWitness

end Papers.arxiv_0906_1028

end
