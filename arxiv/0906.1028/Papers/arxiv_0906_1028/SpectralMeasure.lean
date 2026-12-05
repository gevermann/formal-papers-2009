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

public import Papers.arxiv_0906_1028.Defs

/-!
# Theorem 1: Spectral Measure of the Logic Infimum

This module proves Theorem 1 of `arXiv:0906.1028v1` (Shen Jun and Wu Junde, *Spectral
representation of infimum of bounded quantum observables*, J. Math. Phys. 50, 113501, 2009),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For any nonempty family `{A_α}` of bounded self-adjoint operators on a complex Hilbert space `H`,
the candidate projection map `infSpectralCandidate A hA : B(ℝ) → P(H)` defined in
`Papers.arxiv_0906_1028.Defs` satisfies:
1. Normalization: `G(∅) = 0` and `G(ℝ) = I`.
2. Finite additivity: `G(Δ₁ ∪ Δ₂) = G(Δ₁) + G(Δ₂)` for disjoint Borel sets `Δ₁, Δ₂`, proved first
   when `0 ∉ Δ₁ ∪ Δ₂` (splitting into `≥` via partition restriction and `≤` via disjoint union of
   partitions) and then when `0 ∈ Δ₁ ∪ Δ₂` via complementation.
3. Strong countable additivity: for pairwise disjoint Borel sets `{Δ_n}`, the tail projections
   `G(⋃_{i ≥ n} Δ_i)` converge to `0` in the strong operator topology.

Combining (1)–(3) via `OperatorDilation.projValMeasureOfFiniteAdditive` yields the spectral
projection-valued measure `infSpectralPVM A hA : TauCeti.ProjValMeasure ℝ H` together with its
strong countable additivity theorem `infSpectralPVM_hasSum_proj`.
-/

public section

noncomputable section

namespace Papers.arxiv_0906_1028

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ComplexOrder

section Theorem1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma loewner_add_le_add {A₁ B₁ A₂ B₂ : H →L[ℂ] H}
    (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) : A₁ + A₂ ≤ B₁ + B₂ := by
  rw [ContinuousLinearMap.le_def] at h₁ h₂ ⊢
  have h : (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
  rw [h]
  exact h₁.add h₂

omit [CompleteSpace H] in
private lemma loewner_sum_le_sum {κ : Type*} (s : Finset κ) (f g : κ → (H →L[ℂ] H))
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact loewner_add_le_add (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Step 2(i), `≥` direction: for disjoint Borel sets `Δ₁, Δ₂` with `0 ∉ Δ₁ ∪ Δ₂`,
`G(Δ₁) + G(Δ₂) ≤ G(Δ₁ ∪ Δ₂)`. -/
theorem infSpectralCandidate_add_le_union_of_notMem {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) (h0 : (0 : ℝ) ∉ Δ₁ ∪ Δ₂) :
    infSpectralCandidate A hA Δ₁ h₁ + infSpectralCandidate A hA Δ₂ h₂ ≤
      infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) := by
  have h01 : (0 : ℝ) ∉ Δ₁ := fun h ↦ h0 (Or.inl h)
  have h02 : (0 : ℝ) ∉ Δ₂ := fun h ↦ h0 (Or.inr h)
  have hprod : infSpectralCandidate A hA Δ₁ h₁ * infSpectralCandidate A hA Δ₂ h₂ = 0 :=
    infSpectralCandidate_mul_eq_zero_of_disjoint_notMem A hA h₁ h₂ h01 h02 hdisj
  have hadd_proj :
      IsStarProjection (infSpectralCandidate A hA Δ₁ h₁ + infSpectralCandidate A hA Δ₂ h₂) :=
    (StarProjection.isStarProjection_add_iff_mul_eq_zero
      (isStarProjection_infSpectralCandidate A hA Δ₁ h₁)
      (isStarProjection_infSpectralCandidate A hA Δ₂ h₂)).mpr hprod
  refine le_infSpectralCandidate_of_notMem A hA (h₁.union h₂) h0 hadd_proj fun γ ↦ ?_
  let γ₁ : BorelPartition Δ₁ := γ.restrictInter h₁ subset_union_left
  let γ₂ : BorelPartition Δ₂ := γ.restrictInter h₂ subset_union_right
  have hle1 : infSpectralCandidate A hA Δ₁ h₁ ≤
      ∑ u ∈ γ₁.parts.attach, infFamilyProj A hA u.1 (γ₁.measurable u.1 u.2) :=
    infSpectralCandidate_le_sum_partition A hA h₁ h01 γ₁
  have hle2 : infSpectralCandidate A hA Δ₂ h₂ ≤
      ∑ u ∈ γ₂.parts.attach, infFamilyProj A hA u.1 (γ₂.measurable u.1 u.2) :=
    infSpectralCandidate_le_sum_partition A hA h₂ h02 γ₂
  have hsum1 := sum_infFamilyProj_restrictInter A hA γ h₁ subset_union_left
  have hsum2 := sum_infFamilyProj_restrictInter A hA γ h₂ subset_union_right
  have hstep :
      (∑ s ∈ γ.parts.attach,
        infFamilyProj A hA (s.1 ∩ Δ₁) ((γ.measurable s.1 s.2).inter h₁)) +
      (∑ s ∈ γ.parts.attach,
        infFamilyProj A hA (s.1 ∩ Δ₂) ((γ.measurable s.1 s.2).inter h₂)) ≤
      ∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2) := by
    rw [← Finset.sum_add_distrib]
    refine loewner_sum_le_sum γ.parts.attach _ _ fun s _ ↦ ?_
    have hs := γ.measurable s.1 s.2
    exact StarProjection.add_le_of_mul_eq_zero
      (isStarProjection_infFamilyProj A hA (s.1 ∩ Δ₁) (hs.inter h₁))
      (isStarProjection_infFamilyProj A hA (s.1 ∩ Δ₂) (hs.inter h₂))
      (isStarProjection_infFamilyProj A hA s.1 hs)
      (infFamilyProj_mul_eq_zero_of_disjoint A hA (hs.inter h₁) (hs.inter h₂)
        (hdisj.mono inter_subset_right inter_subset_right))
      (infFamilyProj_mono A hA inter_subset_left (hs.inter h₁) hs)
      (infFamilyProj_mono A hA inter_subset_left (hs.inter h₂) hs)
  exact (loewner_add_le_add (hle1.trans_eq hsum1) (hle2.trans_eq hsum2)).trans hstep

private lemma infSpectralCandidate_apply_eq_infFamilyProj_of_union_fix {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) (h0 : (0 : ℝ) ∉ Δ₁ ∪ Δ₂)
    {x : H} (hx : infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) x = x) :
    infSpectralCandidate A hA Δ₁ h₁ x = infFamilyProj A hA Δ₁ h₁ x := by
  have h01 : (0 : ℝ) ∉ Δ₁ := fun h ↦ h0 (Or.inl h)
  have hfix_all := (infSpectralCandidate_apply_eq_self_iff_of_notMem A hA (h₁.union h₂) h0 x).mp hx
  have hpart : ∀ γ₁ : BorelPartition Δ₁,
      (∑ s ∈ γ₁.parts.attach, infFamilyProj A hA s.1 (γ₁.measurable s.1 s.2)) x =
        infFamilyProj A hA Δ₁ h₁ x := fun γ₁ ↦ by
    let γ₂ : BorelPartition Δ₂ := BorelPartition.singleton h₂
    let γ₃ : BorelPartition (Δ₁ ∪ Δ₂) := γ₁.unionDisjoint γ₂ hdisj
    have h3 : (∑ s ∈ γ₃.parts.attach, infFamilyProj A hA s.1 (γ₃.measurable s.1 s.2)) x = x :=
      hfix_all γ₃
    rw [sum_infFamilyProj_unionDisjoint A hA γ₁ γ₂ hdisj, add_apply] at h3
    have hmul := congrArg (infFamilyProj A hA Δ₁ h₁) h3.symm
    rw [map_add] at hmul
    have hleft :
        infFamilyProj A hA Δ₁ h₁
          ((∑ s ∈ γ₁.parts.attach, infFamilyProj A hA s.1 (γ₁.measurable s.1 s.2)) x) =
        (∑ s ∈ γ₁.parts.attach, infFamilyProj A hA s.1 (γ₁.measurable s.1 s.2)) x := by
      change (infFamilyProj A hA Δ₁ h₁ *
        ∑ s ∈ γ₁.parts.attach, infFamilyProj A hA s.1 (γ₁.measurable s.1 s.2)) x = _
      rw [infFamilyProj_mul_sum_partition A hA h₁ γ₁ Subset.rfl]
    have hright :
        infFamilyProj A hA Δ₁ h₁
          ((∑ s ∈ γ₂.parts.attach, infFamilyProj A hA s.1 (γ₂.measurable s.1 s.2)) x) = 0 := by
      change (infFamilyProj A hA Δ₁ h₁ *
        ∑ s ∈ γ₂.parts.attach, infFamilyProj A hA s.1 (γ₂.measurable s.1 s.2)) x = 0
      rw [infFamilyProj_mul_sum_partition_of_disjoint A hA h₁ γ₂ hdisj, zero_apply]
    rw [hleft, hright, add_zero] at hmul
    exact hmul.symm
  let y : H := infFamilyProj A hA Δ₁ h₁ x
  have hGy : infSpectralCandidate A hA Δ₁ h₁ y = y := by
    rw [infSpectralCandidate_apply_eq_self_iff_of_notMem A hA h₁ h01 y]
    intro γ₁
    have hmul : (∑ s ∈ γ₁.parts.attach, infFamilyProj A hA s.1 (γ₁.measurable s.1 s.2)) *
        infFamilyProj A hA Δ₁ h₁ =
        ∑ s ∈ γ₁.parts.attach, infFamilyProj A hA s.1 (γ₁.measurable s.1 s.2) :=
      StarProjection.mul_eq_self_of_le (isStarProjection_sum_infFamilyProj A hA γ₁)
        (isStarProjection_infFamilyProj A hA Δ₁ h₁)
        (sum_infFamilyProj_le_infFamilyProj A hA h₁ γ₁)
    change ((∑ s ∈ γ₁.parts.attach, infFamilyProj A hA s.1 (γ₁.measurable s.1 s.2)) *
      infFamilyProj A hA Δ₁ h₁) x = y
    rw [hmul]
    exact hpart γ₁
  have hGmul : infSpectralCandidate A hA Δ₁ h₁ * infFamilyProj A hA Δ₁ h₁ =
      infSpectralCandidate A hA Δ₁ h₁ :=
    StarProjection.mul_eq_self_of_le (isStarProjection_infSpectralCandidate A hA Δ₁ h₁)
      (isStarProjection_infFamilyProj A hA Δ₁ h₁)
      (infSpectralCandidate_le_infFamilyProj A hA h₁ h01)
  calc infSpectralCandidate A hA Δ₁ h₁ x
      = (infSpectralCandidate A hA Δ₁ h₁ * infFamilyProj A hA Δ₁ h₁) x := by rw [hGmul]
    _ = infSpectralCandidate A hA Δ₁ h₁ y := rfl
    _ = y := hGy

/-- Step 2(i), `≤` direction: for disjoint Borel sets `Δ₁, Δ₂` with `0 ∉ Δ₁ ∪ Δ₂`,
`G(Δ₁ ∪ Δ₂) ≤ G(Δ₁) + G(Δ₂)`. -/
theorem infSpectralCandidate_union_le_add_of_notMem {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) (h0 : (0 : ℝ) ∉ Δ₁ ∪ Δ₂) :
    infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) ≤
      infSpectralCandidate A hA Δ₁ h₁ + infSpectralCandidate A hA Δ₂ h₂ := by
  have h01 : (0 : ℝ) ∉ Δ₁ := fun h ↦ h0 (Or.inl h)
  have h02 : (0 : ℝ) ∉ Δ₂ := fun h ↦ h0 (Or.inr h)
  have hprod : infSpectralCandidate A hA Δ₁ h₁ * infSpectralCandidate A hA Δ₂ h₂ = 0 :=
    infSpectralCandidate_mul_eq_zero_of_disjoint_notMem A hA h₁ h₂ h01 h02 hdisj
  have hadd_proj :
      IsStarProjection (infSpectralCandidate A hA Δ₁ h₁ + infSpectralCandidate A hA Δ₂ h₂) :=
    (StarProjection.isStarProjection_add_iff_mul_eq_zero
      (isStarProjection_infSpectralCandidate A hA Δ₁ h₁)
      (isStarProjection_infSpectralCandidate A hA Δ₂ h₂)).mpr hprod
  have hunion_proj := isStarProjection_infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂)
  rw [StarProjection.le_iff_mul_eq_right hunion_proj hadd_proj]
  ext v
  let x : H := infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) v
  have hx : infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) x = x := by
    change (infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) *
      infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂)) v = _
    rw [hunion_proj.isIdempotentElem.eq]
  have hG1 : infSpectralCandidate A hA Δ₁ h₁ x = infFamilyProj A hA Δ₁ h₁ x :=
    infSpectralCandidate_apply_eq_infFamilyProj_of_union_fix A hA h₁ h₂ hdisj h0 hx
  have h0' : (0 : ℝ) ∉ Δ₂ ∪ Δ₁ := by rwa [union_comm]
  have hx' : infSpectralCandidate A hA (Δ₂ ∪ Δ₁) (h₂.union h₁) x = x := by
    rwa [infSpectralCandidate_congr A hA (union_comm Δ₂ Δ₁) (h₂.union h₁) (h₁.union h₂)]
  have hG2 : infSpectralCandidate A hA Δ₂ h₂ x = infFamilyProj A hA Δ₂ h₂ x :=
    infSpectralCandidate_apply_eq_infFamilyProj_of_union_fix A hA h₂ h₁ hdisj.symm h0' hx'
  have hfix_all := (infSpectralCandidate_apply_eq_self_iff_of_notMem A hA (h₁.union h₂) h0 x).mp hx
  let γ₁ : BorelPartition Δ₁ := BorelPartition.singleton h₁
  let γ₂ : BorelPartition Δ₂ := BorelPartition.singleton h₂
  let γ₃ : BorelPartition (Δ₁ ∪ Δ₂) := γ₁.unionDisjoint γ₂ hdisj
  have hsum : (∑ s ∈ γ₃.parts.attach, infFamilyProj A hA s.1 (γ₃.measurable s.1 s.2)) x = x :=
    hfix_all γ₃
  rw [sum_infFamilyProj_unionDisjoint A hA γ₁ γ₂ hdisj, sum_infFamilyProj_singleton,
    sum_infFamilyProj_singleton, add_apply] at hsum
  change (infSpectralCandidate A hA Δ₁ h₁ + infSpectralCandidate A hA Δ₂ h₂) x = x
  rw [add_apply, hG1, hG2, hsum]

/-- Step 2(i): finite additivity of `infSpectralCandidate` on disjoint Borel sets not containing
`0`. -/
theorem infSpectralCandidate_union_of_notMem {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) (h0 : (0 : ℝ) ∉ Δ₁ ∪ Δ₂) :
    infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) =
      infSpectralCandidate A hA Δ₁ h₁ + infSpectralCandidate A hA Δ₂ h₂ :=
  le_antisymm
    (infSpectralCandidate_union_le_add_of_notMem A hA h₁ h₂ hdisj h0)
    (infSpectralCandidate_add_le_union_of_notMem A hA h₁ h₂ hdisj h0)

private lemma infSpectralCandidate_union_of_mem_left {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) (h01 : (0 : ℝ) ∈ Δ₁) :
    infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) =
      infSpectralCandidate A hA Δ₁ h₁ + infSpectralCandidate A hA Δ₂ h₂ := by
  have hcompl_eq : Δ₂ ∪ (Δ₁ ∪ Δ₂)ᶜ = Δ₁ᶜ := by
    ext x
    simp only [mem_union, mem_compl_iff]
    refine ⟨?_, fun hx1 ↦ by tauto⟩
    rintro (hx2 | hxn)
    · exact fun hx1 ↦ hdisj.notMem_of_mem_left hx1 hx2
    · exact fun hx1 ↦ hxn (Or.inl hx1)
  have hdisj' : Disjoint Δ₂ (Δ₁ ∪ Δ₂)ᶜ :=
    Set.disjoint_left.mpr fun x hx2 hxn ↦ hxn (Or.inr hx2)
  have h0' : (0 : ℝ) ∉ Δ₂ ∪ (Δ₁ ∪ Δ₂)ᶜ := by
    rw [hcompl_eq]
    exact notMem_compl_iff.mpr h01
  have hadd := infSpectralCandidate_union_of_notMem A hA h₂ (h₁.union h₂).compl hdisj' h0'
  rw [infSpectralCandidate_congr A hA hcompl_eq (h₂.union (h₁.union h₂).compl) h₁.compl] at hadd
  have hG1 : infSpectralCandidate A hA Δ₁ h₁ =
      ContinuousLinearMap.id ℂ H - infSpectralCandidate A hA Δ₁ᶜ h₁.compl :=
    infSpectralCandidate_of_mem A hA h₁ h01
  have hG3 : infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) =
      ContinuousLinearMap.id ℂ H - infSpectralCandidate A hA (Δ₁ ∪ Δ₂)ᶜ (h₁.union h₂).compl :=
    infSpectralCandidate_of_mem A hA (h₁.union h₂) (Or.inl h01)
  rw [hG3, hG1, hadd]
  abel

/-- Step 2 of Theorem 1: finite additivity of `infSpectralCandidate` on arbitrary disjoint Borel
subsets of `ℝ`. -/
theorem infSpectralCandidate_union {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) :
    infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂) =
      infSpectralCandidate A hA Δ₁ h₁ + infSpectralCandidate A hA Δ₂ h₂ := by
  by_cases h0 : (0 : ℝ) ∈ Δ₁ ∪ Δ₂
  · rcases h0 with h01 | h02
    · exact infSpectralCandidate_union_of_mem_left A hA h₁ h₂ hdisj h01
    · rw [infSpectralCandidate_congr A hA (union_comm Δ₁ Δ₂) (h₁.union h₂) (h₂.union h₁),
        infSpectralCandidate_union_of_mem_left A hA h₂ h₁ hdisj.symm h02, add_comm]
  · exact infSpectralCandidate_union_of_notMem A hA h₁ h₂ hdisj h0

/-- Orthogonality of `infSpectralCandidate` on arbitrary disjoint Borel sets. -/
theorem infSpectralCandidate_mul_eq_zero_of_disjoint {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) :
    infSpectralCandidate A hA Δ₁ h₁ * infSpectralCandidate A hA Δ₂ h₂ = 0 := by
  rw [← StarProjection.isStarProjection_add_iff_mul_eq_zero
    (isStarProjection_infSpectralCandidate A hA Δ₁ h₁)
    (isStarProjection_infSpectralCandidate A hA Δ₂ h₂),
    ← infSpectralCandidate_union A hA h₁ h₂ hdisj]
  exact isStarProjection_infSpectralCandidate A hA (Δ₁ ∪ Δ₂) (h₁.union h₂)

/-- Step 3 of Theorem 1: for any sequence of pairwise disjoint Borel subsets of `ℝ`, the tail
projections `G(⋃ i, f (n + i))` converge to `0` in the strong operator topology. -/
theorem tendsto_infSpectralCandidate_iUnion_tail {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (f : ℕ → Set ℝ) (hf : ∀ n, MeasurableSet (f n))
    (hdisj : Pairwise (Function.onFun Disjoint f)) (ξ : H) :
    Tendsto
      (fun n ↦ infSpectralCandidate A hA (⋃ i, f (n + i))
        (MeasurableSet.iUnion fun i ↦ hf (n + i)) ξ)
      atTop (nhds 0) := by
  obtain ⟨α⟩ := ‹Nonempty ι›
  let P : TauCeti.ProjValMeasure ℝ H := (A α).realSpectralPVM (hA α)
  let tail : ℕ → Set ℝ := fun n ↦ ⋃ i, f (n + i)
  have htail_meas : ∀ n, MeasurableSet (tail n) :=
    fun n ↦ MeasurableSet.iUnion fun i ↦ hf (n + i)
  have hN : ∃ N : ℕ, ∀ n ≥ N, (0 : ℝ) ∉ tail n := by
    by_cases h0 : ∃ k : ℕ, (0 : ℝ) ∈ f k
    · obtain ⟨k, hk⟩ := h0
      refine ⟨k + 1, fun n hn hmem ↦ ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      have hne : n + i ≠ k := by omega
      exact (hdisj hne).notMem_of_mem_left hi hk
    · refine ⟨0, fun n _ hmem ↦ ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      exact h0 ⟨n + i, hi⟩
  have hanti : Antitone tail := by
    intro m n hmn x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨n - m + i, ?_⟩
    have hadd : m + (n - m + i) = n + i := by omega
    rwa [hadd]
  have hinter_empty : (⋂ n, tail n) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hx0 : x ∈ tail 0
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hx0
      rw [zero_add] at hk
      refine ⟨k + 1, fun hx' ↦ ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      have hne : k + 1 + i ≠ k := by omega
      exact (hdisj hne).notMem_of_mem_left hi hk
    · exact ⟨0, hx0⟩
  have hdiag_tendsto : Tendsto (fun n ↦ P.diag ξ (tail n)) atTop (nhds 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := P.diag ξ)
      (fun n ↦ (htail_meas n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rwa [hinter_empty, measure_empty] at ht
  have htoReal : Tendsto (fun n ↦ (P.diag ξ (tail n)).toReal) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiag_tendsto
  have hnorm_P : Tendsto (fun n ↦ ‖P.proj (tail n) (htail_meas n) ξ‖) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt ((P.diag ξ (tail n)).toReal)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp htoReal
    refine hsqrt.congr fun n ↦ ?_
    rw [← P.norm_sq_proj_apply (tail n) (htail_meas n) ξ, Real.sqrt_sq (norm_nonneg _)]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨N, hN⟩ := hN
  refine squeeze_zero_norm' ?_ hnorm_P
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hle : infSpectralCandidate A hA (tail n) (htail_meas n) ≤
      P.proj (tail n) (htail_meas n) :=
    (infSpectralCandidate_le_infFamilyProj A hA (htail_meas n) (hN n hn)).trans
      (infFamilyProj_le A hA (tail n) (htail_meas n) α)
  exact StarProjection.norm_apply_le_of_le
    (isStarProjection_infSpectralCandidate A hA (tail n) (htail_meas n))
    (P.isStarProjection_proj (tail n) (htail_meas n)) hle ξ

/-- **Theorem 1** (`arXiv:0906.1028v1`, Section 2): for any nonempty family `A` of bounded
self-adjoint operators on a complex Hilbert space `H`, the projection map
`infSpectralCandidate A hA` forms a spectral projection-valued measure on `(ℝ, B(ℝ))`. -/
def infSpectralPVM {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    TauCeti.ProjValMeasure ℝ H :=
  OperatorDilation.projValMeasureOfFiniteAdditive
    (infSpectralCandidate A hA)
    (isStarProjection_infSpectralCandidate A hA)
    (infSpectralCandidate_univ A hA)
    (fun _ _ h₁ h₂ hd ↦ infSpectralCandidate_union A hA h₁ h₂ hd)
    (tendsto_infSpectralCandidate_iUnion_tail A hA)

/-- Evaluating the spectral PVM `infSpectralPVM A hA` on a Borel set `Δ` recovers
`infSpectralCandidate A hA Δ hΔ`. -/
@[simp]
theorem infSpectralPVM_proj {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    (infSpectralPVM A hA).proj Δ hΔ = infSpectralCandidate A hA Δ hΔ :=
  OperatorDilation.projValMeasureOfFiniteAdditive_proj _ _ _ _ _ Δ hΔ

/-- Strong countable additivity of `infSpectralPVM A hA` on pairwise disjoint Borel sets. -/
theorem infSpectralPVM_hasSum_proj {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (f : ℕ → Set ℝ) (hf : ∀ n, MeasurableSet (f n))
    (hdisj : Pairwise (Function.onFun Disjoint f)) (ξ : H) :
    HasSum (fun n ↦ infSpectralCandidate A hA (f n) (hf n) ξ)
      (infSpectralCandidate A hA (⋃ n, f n) (MeasurableSet.iUnion hf) ξ) := by
  have h := (infSpectralPVM A hA).hasSum_proj_of_pairwise_disjoint hf hdisj ξ
  simpa only [infSpectralPVM_proj] using h

end Theorem1

end Papers.arxiv_0906_1028

end
