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

public import PaperLib.Analysis.Spectral.GudderLogicOrder

/-!
# Quantum Observables, Gudder's Logic Order, and Candidate Spectral Projections

This module sets up the core definitions, order equivalences, and candidate spectral projection
construction for `arXiv:0906.1028v1` (Shen Jun and Wu Junde, *Spectral representation of infimum
of bounded quantum observables*, J. Math. Phys. 50, 113501, 2009), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Following Section 1 and Section 2 on a complex Hilbert space `H`:
- `IsSelfAdjoint`, `ContinuousLinearMap.IsPositive`, and `IsStarProjection` model `S(H)`,
  `S^+(H)`, and `P(H)`.
- `numericalOrder_iff_inner_le`, `numericalOrder_iff_inner_re_le`, and
  `numericalOrder_iff_exists_pos_add` characterize the Loewner numerical order `≤` on `H →L[ℂ] H`.
- `IsLogicInfimum` formalizes infima under Gudder's logic order (`ContinuousLinearMap.LogicLe`,
  `ContinuousLinearMap.gudderPartialOrder`), related to `Order.IsGLB` and restricted to
  orthogonal projections via `proj_logicLe_iff_le`, `proj_isLogicInfimum_iff_isGLB`, and
  `proj_inf_coincide`.
- `BorelPartition`, `infFamilyProj`, and `infSpectralCandidate` build the candidate spectral
  measure for the infimum of a nonempty family of bounded self-adjoint operators.
-/

public section

noncomputable section

namespace Papers.arxiv_0906_1028

open Set
open scoped InnerProductSpace ComplexOrder

section NumericalOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Loewner numerical order `A ≤ B` holds iff `⟪A x, x⟫_ℂ ≤ ⟪B x, x⟫_ℂ` for all `x`. -/
theorem numericalOrder_iff_inner_le {A B : H →L[ℂ] H} :
    A ≤ B ↔ ∀ x : H, ⟪A x, x⟫_ℂ ≤ ⟪B x, x⟫_ℂ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  refine forall_congr' fun x ↦ ?_
  have hsub : ⟪(B - A) x, x⟫_ℂ = ⟪B x, x⟫_ℂ - ⟪A x, x⟫_ℂ := by rw [sub_apply, inner_sub_left]
  rw [hsub, RCLike.le_iff_re_im (K := ℂ), Complex.ext_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  exact ⟨fun ⟨⟨_, him⟩, hre⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hre, him⟩ ↦ ⟨⟨trivial, by linarith⟩, by linarith⟩⟩

/-- The numerical order `A ≤ B` holds iff `∃ C, C.IsPositive ∧ A + C = B`. -/
theorem numericalOrder_iff_exists_pos_add {A B : H →L[ℂ] H} :
    A ≤ B ↔ ∃ C : H →L[ℂ] H, C.IsPositive ∧ A + C = B := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨fun h ↦ ⟨B - A, h, add_sub_cancel A B⟩, fun ⟨C, hC, hsum⟩ ↦ ?_⟩
  rwa [eq_sub_of_add_eq' hsum] at hC

/-- For bounded self-adjoint `A, B`, `A ≤ B` iff `(⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re` for all
`x : H`. -/
theorem numericalOrder_iff_inner_re_le [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hB.sub hA, fun x ↦ ?_⟩⟩
  · have hx := h x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left,
      RCLike.re_to_complex, Complex.sub_re, sub_nonneg] at hx
    exact hx
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left,
      RCLike.re_to_complex, Complex.sub_re, sub_nonneg]
    exact h x

end NumericalOrder

section LogicOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `C` is a Gudder logic infimum of `A` when `C` is self-adjoint, `LogicLe C (A α)` for all
`α`, and every common self-adjoint logic lower bound `D` satisfies `LogicLe D C`. -/
def IsLogicInfimum {ι : Sort*} (A : ι → (H →L[ℂ] H)) (C : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint C ∧ (∀ α, ContinuousLinearMap.LogicLe C (A α)) ∧
    (∀ D : H →L[ℂ] H, IsSelfAdjoint D →
      (∀ α, ContinuousLinearMap.LogicLe D (A α)) → ContinuousLinearMap.LogicLe D C)

/-- Definitional unfolding of `IsLogicInfimum`. -/
theorem isLogicInfimum_def {ι : Sort*} (A : ι → (H →L[ℂ] H)) (C : H →L[ℂ] H) :
    IsLogicInfimum A C =
      (IsSelfAdjoint C ∧ (∀ α, ContinuousLinearMap.LogicLe C (A α)) ∧
        (∀ D : H →L[ℂ] H, IsSelfAdjoint D →
          (∀ α, ContinuousLinearMap.LogicLe D (A α)) → ContinuousLinearMap.LogicLe D C)) := by
  rfl

/-- Characterizing equivalence for `IsLogicInfimum`. -/
theorem isLogicInfimum_iff {ι : Sort*} (A : ι → (H →L[ℂ] H)) (C : H →L[ℂ] H) :
    IsLogicInfimum A C ↔
      IsSelfAdjoint C ∧ (∀ α, ContinuousLinearMap.LogicLe C (A α)) ∧
        (∀ D : H →L[ℂ] H, IsSelfAdjoint D →
          (∀ α, ContinuousLinearMap.LogicLe D (A α)) → ContinuousLinearMap.LogicLe D C) := by
  rfl

/-- A Gudder logic infimum is self-adjoint. -/
theorem IsLogicInfimum.isSelfAdjoint {ι : Sort*} {A : ι → (H →L[ℂ] H)} {C : H →L[ℂ] H}
    (h : IsLogicInfimum A C) : IsSelfAdjoint C := h.1

/-- A Gudder logic infimum precedes every member of the family in Gudder's logic order. -/
theorem IsLogicInfimum.logicLe {ι : Sort*} {A : ι → (H →L[ℂ] H)} {C : H →L[ℂ] H}
    (h : IsLogicInfimum A C) (α : ι) : ContinuousLinearMap.LogicLe C (A α) := h.2.1 α

/-- Every self-adjoint common logic lower bound precedes the logic infimum. -/
theorem IsLogicInfimum.le_of_forall_logicLe {ι : Sort*} {A : ι → (H →L[ℂ] H)} {C : H →L[ℂ] H}
    (h : IsLogicInfimum A C) {D : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (hle : ∀ α, ContinuousLinearMap.LogicLe D (A α)) :
    ContinuousLinearMap.LogicLe D C := h.2.2 D hD hle

/-- Uniqueness of the Gudder logic infimum of a family of operators. -/
theorem IsLogicInfimum.unique {ι : Sort*} {A : ι → (H →L[ℂ] H)} {C₁ C₂ : H →L[ℂ] H}
    (h₁ : IsLogicInfimum A C₁) (h₂ : IsLogicInfimum A C₂) : C₁ = C₂ :=
  (h₂.le_of_forall_logicLe h₁.isSelfAdjoint h₁.logicLe).antisymm
    (h₁.le_of_forall_logicLe h₂.isSelfAdjoint h₂.logicLe)

/-- `IsLogicInfimum A C` holds iff `C` is the greatest lower bound of the range of `A` in
`selfAdjoint (H →L[ℂ] H)` under `ContinuousLinearMap.gudderPartialOrder ℂ H`. -/
theorem isLogicInfimum_iff_isGLB {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) :
    IsLogicInfimum A C ↔
      @IsGLB (selfAdjoint (H →L[ℂ] H)) (ContinuousLinearMap.gudderPartialOrder ℂ H).toLE
        (Set.range fun α ↦ (⟨A α, selfAdjoint.mem_iff.mpr (hA α)⟩ : selfAdjoint (H →L[ℂ] H)))
        ⟨C, selfAdjoint.mem_iff.mpr hC⟩ := by
  let _ := (ContinuousLinearMap.gudderPartialOrder ℂ H).toPreorder
  let sa := fun (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) ↦
    (⟨X, selfAdjoint.mem_iff.mpr hX⟩ : selfAdjoint (H →L[ℂ] H))
  rw [isLogicInfimum_iff]
  refine ⟨fun ⟨_, hlb, hglb⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlb, hglb⟩ ↦ ⟨hC, ?_, ?_⟩⟩
  · rintro _ ⟨α, rfl⟩
    exact (ContinuousLinearMap.gudderPartialOrder_le_iff (sa C hC) (sa (A α) (hA α))).mpr (hlb α)
  · rintro ⟨D, hD⟩ hDlb
    exact (ContinuousLinearMap.gudderPartialOrder_le_iff ⟨D, hD⟩ (sa C hC)).mpr
      (hglb D (selfAdjoint.mem_iff.mp hD) fun α ↦
        (ContinuousLinearMap.gudderPartialOrder_le_iff ⟨D, hD⟩ (sa (A α) (hA α))).mp
          (hDlb ⟨α, rfl⟩))
  · exact fun α ↦ (ContinuousLinearMap.gudderPartialOrder_le_iff (sa C hC)
      (sa (A α) (hA α))).mp (hlb ⟨α, rfl⟩)
  · refine fun D hD hDA ↦ (ContinuousLinearMap.gudderPartialOrder_le_iff
      (sa D hD) (sa C hC)).mp (hglb ?_)
    rintro _ ⟨α, rfl⟩
    exact (ContinuousLinearMap.gudderPartialOrder_le_iff (sa D hD) (sa (A α) (hA α))).mpr (hDA α)

end LogicOrder

section ProjectionRestriction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On orthogonal projections, Gudder's logic order coincides with the Loewner numerical order. -/
theorem proj_logicLe_iff_le {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ContinuousLinearMap.LogicLe p q ↔ p ≤ q :=
  StarProjection.logicLe_iff_le hp hq

/-- `StarProjection.projInf p hp` is a Gudder logic infimum of `p` in `S(H)`. -/
theorem isLogicInfimum_projInf {ι : Sort*} [Nonempty ι] (p : ι → (H →L[ℂ] H))
    (hp : ∀ i, IsStarProjection (p i)) :
    IsLogicInfimum p (StarProjection.projInf p hp) := by
  have h := StarProjection.isGLB_projInf_logicLe p hp
  exact ⟨(StarProjection.isStarProjection_projInf p hp).isSelfAdjoint, h.1, h.2⟩

/-- For orthogonal projections `p` and `q`, `IsLogicInfimum p q` holds iff `q` is the Loewner GLB
of the range of `p` in `starProjectionSet (H →L[ℂ] H)`. -/
theorem proj_isLogicInfimum_iff_isGLB {ι : Sort*} [Nonempty ι] (p : ι → (H →L[ℂ] H))
    (hp : ∀ i, IsStarProjection (p i)) {q : H →L[ℂ] H} (hq : IsStarProjection q) :
    IsLogicInfimum p q ↔
      IsGLB (Set.range fun i ↦ (⟨p i, hp i⟩ : StarProjection.starProjectionSet (H →L[ℂ] H)))
        ⟨q, hq⟩ := by
  have hinf := isLogicInfimum_projInf p hp
  have hglb := StarProjection.isGLB_projInf_subtype p hp
  refine ⟨fun hq_inf ↦ ?_, fun hq_glb ↦ ?_⟩
  · have heq : (⟨q, hq⟩ : StarProjection.starProjectionSet (H →L[ℂ] H)) =
        ⟨StarProjection.projInf p hp, StarProjection.isStarProjection_projInf p hp⟩ :=
      Subtype.ext (hq_inf.unique hinf)
    rwa [heq]
  · have heq : q = StarProjection.projInf p hp := congrArg Subtype.val (hq_glb.unique hglb)
    rwa [heq]

/-- `StarProjection.projInf p hp` is simultaneously the Gudder logic infimum in `S(H)` and the
Loewner greatest lower bound in `starProjectionSet (H →L[ℂ] H)`. -/
theorem proj_inf_coincide {ι : Sort*} [Nonempty ι] (p : ι → (H →L[ℂ] H))
    (hp : ∀ i, IsStarProjection (p i)) :
    IsLogicInfimum p (StarProjection.projInf p hp) ∧
      IsGLB (Set.range fun i ↦ (⟨p i, hp i⟩ : StarProjection.starProjectionSet (H →L[ℂ] H)))
        ⟨StarProjection.projInf p hp, StarProjection.isStarProjection_projInf p hp⟩ :=
  ⟨isLogicInfimum_projInf p hp, StarProjection.isGLB_projInf_subtype p hp⟩

end ProjectionRestriction

section BorelPartitions

/-- A finite Borel partition of `Δ ⊆ ℝ`: a finite set of pairwise disjoint Borel sets whose
union equals `Δ`. -/
@[ext]
structure BorelPartition (Δ : Set ℝ) where
  /-- The finite collection of partition pieces. -/
  parts : Finset (Set ℝ)
  /-- Each piece of the partition is Borel measurable. -/
  measurable : ∀ s ∈ parts, MeasurableSet s
  /-- Distinct pieces of the partition are pairwise disjoint. -/
  pairwise_disjoint : (parts : Set (Set ℝ)).Pairwise Disjoint
  /-- The union of all pieces equals `Δ`. -/
  iUnion_eq : (⋃ s ∈ parts, s) = Δ

namespace BorelPartition

/-- The trivial one-part Borel partition `{Δ}` of a Borel set `Δ`. -/
def singleton {Δ : Set ℝ} (hΔ : MeasurableSet Δ) : BorelPartition Δ where
  parts := {Δ}
  measurable s hs := (Finset.mem_singleton.mp hs) ▸ hΔ
  pairwise_disjoint := by simp
  iUnion_eq := by simp

/-- The parts finset of `BorelPartition.singleton hΔ` is `{Δ}`. -/
theorem singleton_parts {Δ : Set ℝ} (hΔ : MeasurableSet Δ) : (singleton hΔ).parts = {Δ} := by rfl

/-- The empty Borel partition of `∅`. -/
def empty : BorelPartition (∅ : Set ℝ) where
  parts := ∅
  measurable _ hs := absurd hs (Finset.notMem_empty _)
  pairwise_disjoint := by simp
  iUnion_eq := by simp

/-- The parts finset of `BorelPartition.empty` is `∅`. -/
theorem empty_parts : (empty).parts = ∅ := by rfl

/-- Every part of a `BorelPartition Δ` is a subset of `Δ`. -/
theorem subset_of_mem {Δ : Set ℝ} (γ : BorelPartition Δ) {s : Set ℝ} (hs : s ∈ γ.parts) :
    s ⊆ Δ :=
  fun _ hx ↦ γ.iUnion_eq ▸ Set.mem_biUnion hs hx

/-- If `x ∉ Δ`, then `x` does not belong to any part of a `BorelPartition Δ`. -/
theorem notMem_of_mem {Δ : Set ℝ} (γ : BorelPartition Δ) {x : ℝ} (hx : x ∉ Δ)
    {s : Set ℝ} (hs : s ∈ γ.parts) : x ∉ s :=
  fun hxs ↦ hx (γ.subset_of_mem hs hxs)

/-- Restriction of a Borel partition `γ` of `Δ` to a Borel subset `E ⊆ Δ` by intersecting each
part with `E`. -/
def restrictInter {Δ E : Set ℝ} (γ : BorelPartition Δ)
    (hE : MeasurableSet E) (hsub : E ⊆ Δ) : BorelPartition E where
  parts := by
    classical
    exact γ.parts.image (· ∩ E)
  measurable u hu := by
    classical
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    exact (γ.measurable s hs).inter hE
  pairwise_disjoint u hu v hv huv := by
    classical
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    obtain ⟨s₁, hs₁, rfl⟩ := hu; obtain ⟨s₂, hs₂, rfl⟩ := hv
    exact (γ.pairwise_disjoint hs₁ hs₂ fun h ↦ huv (by rw [h])).mono
      inter_subset_left inter_subset_left
  iUnion_eq := by
    classical
    ext x; simp only [mem_iUnion, Finset.mem_image, exists_prop]
    refine ⟨fun ⟨_, ⟨s, _, rfl⟩, _, hxE⟩ ↦ hxE, fun hxE ↦ ?_⟩
    have hxΔ : x ∈ Δ := hsub hxE
    rw [← γ.iUnion_eq, mem_iUnion₂] at hxΔ
    obtain ⟨s, hs, hxs⟩ := hxΔ; exact ⟨s ∩ E, ⟨s, hs, rfl⟩, hxs, hxE⟩

/-- Membership characterization for `(γ.restrictInter hE hsub).parts`. -/
theorem mem_restrictInter {Δ E : Set ℝ} (γ : BorelPartition Δ)
    (hE : MeasurableSet E) (hsub : E ⊆ Δ) (u : Set ℝ) :
    u ∈ (γ.restrictInter hE hsub).parts ↔ ∃ s ∈ γ.parts, s ∩ E = u := by
  classical
  dsimp only [restrictInter]
  exact Finset.mem_image

/-- Characterization of the parts finset of `restrictInter`. -/
theorem restrictInter_parts {Δ E : Set ℝ} (γ : BorelPartition Δ)
    (hE : MeasurableSet E) (hsub : E ⊆ Δ) [DecidableEq (Set ℝ)] :
    (γ.restrictInter hE hsub).parts = γ.parts.image (· ∩ E) := by
  ext u; rw [mem_restrictInter, Finset.mem_image]

/-- Disjoint union of Borel partitions of two disjoint Borel sets. -/
def unionDisjoint {Δ₁ Δ₂ : Set ℝ} (γ₁ : BorelPartition Δ₁) (γ₂ : BorelPartition Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) : BorelPartition (Δ₁ ∪ Δ₂) where
  parts := by
    classical
    exact γ₁.parts ∪ γ₂.parts
  measurable s hs := by
    classical
    exact (Finset.mem_union.mp hs).elim (γ₁.measurable s) (γ₂.measurable s)
  pairwise_disjoint s hs t ht hst := by
    classical
    rw [Finset.mem_coe, Finset.mem_union] at hs ht
    rcases hs with hs₁ | hs₂ <;> rcases ht with ht₁ | ht₂
    · exact γ₁.pairwise_disjoint hs₁ ht₁ hst
    · exact hdisj.mono (γ₁.subset_of_mem hs₁) (γ₂.subset_of_mem ht₂)
    · exact (hdisj.mono (γ₁.subset_of_mem ht₁) (γ₂.subset_of_mem hs₂)).symm
    · exact γ₂.pairwise_disjoint hs₂ ht₂ hst
  iUnion_eq := by
    classical
    ext x; simp only [mem_iUnion, Finset.mem_union, mem_union, exists_prop]
    refine ⟨fun ⟨s, hs, hxs⟩ ↦ hs.elim (fun h ↦ Or.inl (γ₁.subset_of_mem h hxs))
      (fun h ↦ Or.inr (γ₂.subset_of_mem h hxs)), ?_⟩
    rintro (hx₁ | hx₂)
    · rw [← γ₁.iUnion_eq, mem_iUnion₂] at hx₁
      obtain ⟨s, hs, hxs⟩ := hx₁; exact ⟨s, Or.inl hs, hxs⟩
    · rw [← γ₂.iUnion_eq, mem_iUnion₂] at hx₂
      obtain ⟨s, hs, hxs⟩ := hx₂; exact ⟨s, Or.inr hs, hxs⟩

/-- Membership characterization for `(γ₁.unionDisjoint γ₂ hdisj).parts`. -/
theorem mem_unionDisjoint {Δ₁ Δ₂ : Set ℝ} (γ₁ : BorelPartition Δ₁)
    (γ₂ : BorelPartition Δ₂) (hdisj : Disjoint Δ₁ Δ₂) (s : Set ℝ) :
    s ∈ (γ₁.unionDisjoint γ₂ hdisj).parts ↔ s ∈ γ₁.parts ∨ s ∈ γ₂.parts := by
  classical
  dsimp only [unionDisjoint]
  exact Finset.mem_union

/-- Characterization of the parts finset of `unionDisjoint`. -/
theorem unionDisjoint_parts {Δ₁ Δ₂ : Set ℝ} (γ₁ : BorelPartition Δ₁)
    (γ₂ : BorelPartition Δ₂) (hdisj : Disjoint Δ₁ Δ₂) [DecidableEq (Set ℝ)] :
    (γ₁.unionDisjoint γ₂ hdisj).parts = γ₁.parts ∪ γ₂.parts := by
  ext s; rw [mem_unionDisjoint, Finset.mem_union]

end BorelPartition

end BorelPartitions

section FamilyProjInf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Infimum of the spectral projections `((A α).realSpectralPVM (hA α)).proj Δ hΔ` over `α`. -/
def infFamilyProj {ι : Sort*} (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) : H →L[ℂ] H :=
  StarProjection.projInf
    (fun α ↦ ((A α).realSpectralPVM (hA α)).proj Δ hΔ)
    (fun α ↦ ((A α).realSpectralPVM (hA α)).isStarProjection_proj Δ hΔ)

/-- Definitional unfolding of `infFamilyProj`. -/
theorem infFamilyProj_def {ι : Sort*} (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    infFamilyProj A hA Δ hΔ =
      StarProjection.projInf (fun α ↦ ((A α).realSpectralPVM (hA α)).proj Δ hΔ)
        (fun α ↦ ((A α).realSpectralPVM (hA α)).isStarProjection_proj Δ hΔ) := by rfl

/-- `infFamilyProj A hA Δ hΔ` is an orthogonal projection. -/
@[simp]
theorem isStarProjection_infFamilyProj {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    IsStarProjection (infFamilyProj A hA Δ hΔ) := by
  rw [infFamilyProj_def]; exact StarProjection.isStarProjection_projInf _ _

/-- `infFamilyProj A hA Δ hΔ` lies below each `((A α).realSpectralPVM (hA α)).proj Δ hΔ`. -/
theorem infFamilyProj_le {ι : Sort*} (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) (α : ι) :
    infFamilyProj A hA Δ hΔ ≤ ((A α).realSpectralPVM (hA α)).proj Δ hΔ := by
  rw [infFamilyProj_def]; exact StarProjection.projInf_le _ _ α

/-- Any orthogonal projection below every `((A α).realSpectralPVM (hA α)).proj Δ hΔ` lies below
`infFamilyProj A hA Δ hΔ`. -/
theorem le_infFamilyProj {ι : Sort*} (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) {q : H →L[ℂ] H} (hq : IsStarProjection q)
    (h : ∀ α, q ≤ ((A α).realSpectralPVM (hA α)).proj Δ hΔ) :
    q ≤ infFamilyProj A hA Δ hΔ := by
  rw [infFamilyProj_def]; exact StarProjection.le_projInf _ _ hq h

/-- `infFamilyProj A hA Δ hΔ` fixes `x` iff every `((A α).realSpectralPVM (hA α)).proj Δ hΔ`
fixes `x`. -/
theorem infFamilyProj_apply_eq_self_iff {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) (Δ : Set ℝ) (hΔ : MeasurableSet Δ) (x : H) :
    infFamilyProj A hA Δ hΔ x = x ↔
      ∀ α, ((A α).realSpectralPVM (hA α)).proj Δ hΔ x = x := by
  rw [infFamilyProj_def]; exact StarProjection.projInf_apply_eq_self_iff _ _ x

/-- On the empty set, `infFamilyProj` vanishes when `ι` is nonempty. -/
@[simp]
theorem infFamilyProj_empty {ι : Sort*} [Nonempty ι] (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) :
    infFamilyProj A hA ∅ MeasurableSet.empty = 0 := by
  obtain ⟨α⟩ := ‹Nonempty ι›
  rw [infFamilyProj_def]
  exact StarProjection.projInf_eq_zero_of_eq_zero _ _
    ⟨α, ((A α).realSpectralPVM (hA α)).proj_empty⟩

/-- Monotonicity of `infFamilyProj` with respect to Borel set inclusion. -/
theorem infFamilyProj_mono {ι : Sort*} (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (hsub : Δ₁ ⊆ Δ₂) (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    infFamilyProj A hA Δ₁ h₁ ≤ infFamilyProj A hA Δ₂ h₂ := by
  refine le_infFamilyProj A hA Δ₂ h₂ (isStarProjection_infFamilyProj A hA Δ₁ h₁) fun α ↦ ?_
  have hP := ((A α).realSpectralPVM (hA α)).isStarProjection_proj
  have hle : ((A α).realSpectralPVM (hA α)).proj Δ₁ h₁ ≤
      ((A α).realSpectralPVM (hA α)).proj Δ₂ h₂ :=
    (StarProjection.le_iff_mul_eq_left (hP Δ₁ h₁) (hP Δ₂ h₂)).mpr
      (((A α).realSpectralPVM (hA α)).proj_mul_eq_left_of_subset hsub h₁ h₂)
  exact (infFamilyProj_le A hA Δ₁ h₁ α).trans hle

/-- Product of `infFamilyProj` on disjoint Borel sets is zero when `ι` is nonempty. -/
theorem infFamilyProj_mul_eq_zero_of_disjoint {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) :
    infFamilyProj A hA Δ₁ h₁ * infFamilyProj A hA Δ₂ h₂ = 0 := by
  obtain ⟨α⟩ := ‹Nonempty ι›
  let P := (A α).realSpectralPVM (hA α)
  have hL : infFamilyProj A hA Δ₁ h₁ * P.proj Δ₁ h₁ = infFamilyProj A hA Δ₁ h₁ :=
    StarProjection.mul_eq_self_of_le (isStarProjection_infFamilyProj A hA Δ₁ h₁)
      (P.isStarProjection_proj Δ₁ h₁) (infFamilyProj_le A hA Δ₁ h₁ α)
  have hR : P.proj Δ₂ h₂ * infFamilyProj A hA Δ₂ h₂ = infFamilyProj A hA Δ₂ h₂ :=
    StarProjection.mul_eq_self_right_of_le (isStarProjection_infFamilyProj A hA Δ₂ h₂)
      (P.isStarProjection_proj Δ₂ h₂) (infFamilyProj_le A hA Δ₂ h₂ α)
  calc infFamilyProj A hA Δ₁ h₁ * infFamilyProj A hA Δ₂ h₂
      = (infFamilyProj A hA Δ₁ h₁ * P.proj Δ₁ h₁) *
          (P.proj Δ₂ h₂ * infFamilyProj A hA Δ₂ h₂) := by rw [hL, hR]
    _ = infFamilyProj A hA Δ₁ h₁ * (P.proj Δ₁ h₁ * P.proj Δ₂ h₂) *
          infFamilyProj A hA Δ₂ h₂ := by simp only [mul_assoc]
    _ = 0 := by rw [P.proj_mul_eq_zero_of_disjoint h₁ h₂ hdisj, mul_zero, zero_mul]

/-- Left absorption for `infFamilyProj` under Borel set inclusion. -/
theorem infFamilyProj_mul_eq_left_of_subset {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) {Δ₁ Δ₂ : Set ℝ} (hsub : Δ₁ ⊆ Δ₂)
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    infFamilyProj A hA Δ₁ h₁ * infFamilyProj A hA Δ₂ h₂ = infFamilyProj A hA Δ₁ h₁ :=
  StarProjection.mul_eq_self_of_le (isStarProjection_infFamilyProj A hA Δ₁ h₁)
    (isStarProjection_infFamilyProj A hA Δ₂ h₂) (infFamilyProj_mono A hA hsub h₁ h₂)

/-- Right absorption for `infFamilyProj` under Borel set inclusion. -/
theorem infFamilyProj_mul_eq_right_of_subset {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) {Δ₁ Δ₂ : Set ℝ} (hsub : Δ₁ ⊆ Δ₂)
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    infFamilyProj A hA Δ₂ h₂ * infFamilyProj A hA Δ₁ h₁ = infFamilyProj A hA Δ₁ h₁ :=
  StarProjection.mul_eq_self_right_of_le (isStarProjection_infFamilyProj A hA Δ₁ h₁)
    (isStarProjection_infFamilyProj A hA Δ₂ h₂) (infFamilyProj_mono A hA hsub h₁ h₂)

/-- Proof-irrelevance congruence for `infFamilyProj` on equal sets. -/
theorem infFamilyProj_congr {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) {Δ₁ Δ₂ : Set ℝ} (h : Δ₁ = Δ₂)
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    infFamilyProj A hA Δ₁ h₁ = infFamilyProj A hA Δ₂ h₂ := by subst h; rfl

/-- Sum of `infFamilyProj` over the singleton partition `{Δ}` equals `infFamilyProj A hA Δ hΔ`. -/
theorem sum_infFamilyProj_singleton {ι : Sort*}
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    ∑ s ∈ (BorelPartition.singleton hΔ).parts.attach,
        infFamilyProj A hA s.1 ((BorelPartition.singleton hΔ).measurable s.1 s.2) =
      infFamilyProj A hA Δ hΔ := by
  have hmem : Δ ∈ (BorelPartition.singleton hΔ).parts :=
    Eq.mp (congrArg (Δ ∈ ·) (BorelPartition.singleton_parts hΔ).symm)
      (Finset.mem_singleton_self Δ)
  rw [Finset.sum_eq_single ⟨Δ, hmem⟩]
  · intro s _ hne
    exact False.elim (hne (Subtype.ext (Finset.mem_singleton.mp
      (Eq.mp (congrArg (s.1 ∈ ·) (BorelPartition.singleton_parts hΔ)) s.2))))
  · exact fun hnot ↦ absurd (Finset.mem_attach _ _) hnot

/-- Sum of `infFamilyProj` over the empty partition is `0`. -/
theorem sum_infFamilyProj_empty {ι : Sort*}
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    ∑ s ∈ BorelPartition.empty.parts.attach,
        infFamilyProj A hA s.1 (BorelPartition.empty.measurable s.1 s.2) = 0 :=
  Finset.sum_eq_zero fun s _ ↦ False.elim (Finset.notMem_empty s.1
    (Eq.mp (congrArg (s.1 ∈ ·) BorelPartition.empty_parts) s.2))

private noncomputable def infFamilyProjMap {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) (s : Set ℝ) : H →L[ℂ] H :=
  @dite _ (MeasurableSet s) (Classical.propDecidable _)
    (fun hs ↦ infFamilyProj A hA s hs) (fun _ ↦ 0)

private lemma infFamilyProjMap_of_measurable {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) {s : Set ℝ} (hs : MeasurableSet s) :
    infFamilyProjMap A hA s = infFamilyProj A hA s hs := by
  dsimp only [infFamilyProjMap]; exact dite_eq_left hs

private lemma sum_attach_infFamilyProj_eq {ι : Sort*} (A : ι → (H →L[ℂ] H))
    (hA : ∀ α, IsSelfAdjoint (A α)) {Δ : Set ℝ} (γ : BorelPartition Δ) :
    (∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) =
      ∑ s ∈ γ.parts, infFamilyProjMap A hA s := by
  have ha : (∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) =
      ∑ s ∈ γ.parts.attach, infFamilyProjMap A hA s.1 := Finset.sum_congr rfl fun s _ ↦
    (infFamilyProjMap_of_measurable A hA (γ.measurable s.1 s.2)).symm
  exact ha.trans (Finset.sum_attach γ.parts (infFamilyProjMap A hA))

/-- Summing `infFamilyProj` over `γ.restrictInter hE hsub` equals summing `infFamilyProj` on
`s ∩ E` over `γ`. -/
theorem sum_infFamilyProj_restrictInter {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ E : Set ℝ} (γ : BorelPartition Δ) (hE : MeasurableSet E) (hsub : E ⊆ Δ) :
    ∑ u ∈ (γ.restrictInter hE hsub).parts.attach,
        infFamilyProj A hA u.1 ((γ.restrictInter hE hsub).measurable u.1 u.2) =
      ∑ s ∈ γ.parts.attach,
        infFamilyProj A hA (s.1 ∩ E) ((γ.measurable s.1 s.2).inter hE) := by
  classical
  have hRHS : (∑ s ∈ γ.parts.attach,
      infFamilyProj A hA (s.1 ∩ E) ((γ.measurable s.1 s.2).inter hE)) =
      ∑ s ∈ γ.parts, infFamilyProjMap A hA (s ∩ E) :=
    (Finset.sum_congr rfl fun s _ ↦
      (infFamilyProjMap_of_measurable A hA ((γ.measurable s.1 s.2).inter hE)).symm).trans
      (Finset.sum_attach γ.parts fun s ↦ infFamilyProjMap A hA (s ∩ E))
  rw [sum_attach_infFamilyProj_eq, BorelPartition.restrictInter_parts, hRHS,
    ← Finset.sum_fiberwise_of_maps_to (s := γ.parts) (t := γ.parts.image (· ∩ E))
      (g := (· ∩ E)) (fun s hs ↦ Finset.mem_image_of_mem _ hs)
      (fun s ↦ infFamilyProjMap A hA (s ∩ E))]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  by_cases hu_empty : u = ∅
  · subst hu_empty
    have hf0 : infFamilyProjMap A hA ∅ = 0 := by
      rw [infFamilyProjMap_of_measurable A hA MeasurableSet.empty, infFamilyProj_empty]
    rw [hf0]
    exact (Finset.sum_eq_zero fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2, hf0]).symm
  · obtain ⟨x, hxu⟩ := Set.nonempty_iff_ne_empty.mpr hu_empty
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hu
    have huniq : Finset.filter (fun s ↦ s ∩ E = s₀ ∩ E) γ.parts = {s₀} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hs, hseq⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hs₀, rfl⟩⟩
      by_contra hne
      exact (γ.pairwise_disjoint hs hs₀ hne).notMem_of_mem_left (hseq ▸ hxu).1 hxu.1
    rw [huniq, Finset.sum_singleton]

/-- Summing `infFamilyProj` over `γ₁.unionDisjoint γ₂ hdisj` splits as the sum over `γ₁` plus
the sum over `γ₂`. -/
theorem sum_infFamilyProj_unionDisjoint {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (γ₁ : BorelPartition Δ₁) (γ₂ : BorelPartition Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) :
    ∑ s ∈ (γ₁.unionDisjoint γ₂ hdisj).parts.attach,
        infFamilyProj A hA s.1 ((γ₁.unionDisjoint γ₂ hdisj).measurable s.1 s.2) =
      (∑ s ∈ γ₁.parts.attach, infFamilyProj A hA s.1 (γ₁.measurable s.1 s.2)) +
        (∑ s ∈ γ₂.parts.attach, infFamilyProj A hA s.1 (γ₂.measurable s.1 s.2)) := by
  classical
  rw [sum_attach_infFamilyProj_eq, sum_attach_infFamilyProj_eq, sum_attach_infFamilyProj_eq,
    BorelPartition.unionDisjoint_parts]
  have hinter : ∑ s ∈ γ₁.parts ∩ γ₂.parts, infFamilyProjMap A hA s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_inter] at hs
    have hs_empty : s = ∅ := Set.eq_empty_of_subset
      (Set.subset_inter (γ₁.subset_of_mem hs.1) (γ₂.subset_of_mem hs.2)) hdisj.inter_eq
    subst hs_empty
    rw [infFamilyProjMap_of_measurable A hA MeasurableSet.empty, infFamilyProj_empty]
  have hsum := Finset.sum_union_inter (s₁ := γ₁.parts) (s₂ := γ₂.parts)
    (f := infFamilyProjMap A hA)
  rwa [hinter, add_zero] at hsum

/-- For any Borel partition `γ`, the partition sum of `infFamilyProj` is an orthogonal
projection. -/
theorem isStarProjection_sum_infFamilyProj {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (γ : BorelPartition Δ) :
    IsStarProjection
      (∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) :=
  StarProjection.isStarProjection_sum_of_pairwise_mul_eq_zero γ.parts.attach
    (fun s ↦ infFamilyProj A hA s.1 (γ.measurable s.1 s.2))
    (fun s _ ↦ isStarProjection_infFamilyProj A hA s.1 (γ.measurable s.1 s.2))
    fun s _ t _ hst ↦ infFamilyProj_mul_eq_zero_of_disjoint A hA
      (γ.measurable s.1 s.2) (γ.measurable t.1 t.2)
      (γ.pairwise_disjoint s.2 t.2 (Subtype.coe_ne_coe.mpr hst))

/-- For any Borel partition `γ` of `Δ`, the partition sum lies below `infFamilyProj A hA Δ hΔ`. -/
theorem sum_infFamilyProj_le_infFamilyProj {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (γ : BorelPartition Δ) :
    (∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) ≤
      infFamilyProj A hA Δ hΔ :=
  StarProjection.sum_le_of_pairwise_mul_eq_zero γ.parts.attach
    (fun s ↦ infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) (infFamilyProj A hA Δ hΔ)
    (fun s _ ↦ isStarProjection_infFamilyProj A hA s.1 (γ.measurable s.1 s.2))
    (fun s _ t _ hst ↦ infFamilyProj_mul_eq_zero_of_disjoint A hA (γ.measurable s.1 s.2)
      (γ.measurable t.1 t.2) (γ.pairwise_disjoint s.2 t.2 (Subtype.coe_ne_coe.mpr hst)))
    (isStarProjection_infFamilyProj A hA Δ hΔ)
    fun s _ ↦ infFamilyProj_mono A hA (γ.subset_of_mem s.2) (γ.measurable s.1 s.2) hΔ

/-- Left multiplication by `infFamilyProj A hA E hE` preserves a partition sum over `Δ ⊆ E`. -/
theorem infFamilyProj_mul_sum_partition {ι : Sort*}
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ E : Set ℝ} (hE : MeasurableSet E) (γ : BorelPartition Δ) (hsub : Δ ⊆ E) :
    infFamilyProj A hA E hE *
        (∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) =
      ∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦
    infFamilyProj_mul_eq_right_of_subset A hA ((γ.subset_of_mem s.2).trans hsub)
      (γ.measurable s.1 s.2) hE

/-- Left multiplication by `infFamilyProj A hA E hE` annihilates a partition sum over a disjoint
set `Δ`. -/
theorem infFamilyProj_mul_sum_partition_of_disjoint {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ E : Set ℝ} (hE : MeasurableSet E) (γ : BorelPartition Δ) (hdisj : Disjoint E Δ) :
    infFamilyProj A hA E hE *
        (∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) = 0 := by
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun s _ ↦ infFamilyProj_mul_eq_zero_of_disjoint A hA hE
    (γ.measurable s.1 s.2) (hdisj.mono_right (γ.subset_of_mem s.2))

end FamilyProjInf

section CandidateSpectralMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def infSpectralCandidateAux {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (_hΔ : MeasurableSet Δ) : H →L[ℂ] H :=
  StarProjection.projInf
    (fun γ : BorelPartition Δ ↦
      ∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2))
    (fun γ ↦ isStarProjection_sum_infFamilyProj A hA γ)

private lemma isStarProjection_id_sub {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsStarProjection (ContinuousLinearMap.id ℂ H - p) := by
  rw [← ContinuousLinearMap.one_def, isStarProjection_iff']
  exact ⟨by rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hp.isIdempotentElem.eq]; abel,
    by rw [star_sub, star_one, hp.isSelfAdjoint.star_eq]⟩

/-- Candidate spectral projection map `G(Δ)` for a nonempty family `A` of bounded self-adjoint
operators: `infSpectralCandidateAux` when `0 ∉ Δ`, and `id - infSpectralCandidateAux Δᶜ` when
`0 ∈ Δ`. -/
def infSpectralCandidate {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) : H →L[ℂ] H :=
  @ite _ ((0 : ℝ) ∉ Δ) (Classical.propDecidable _)
    (infSpectralCandidateAux A hA Δ hΔ)
    (ContinuousLinearMap.id ℂ H - infSpectralCandidateAux A hA Δᶜ hΔ.compl)

/-- Explicit partition-infimum formula for `infSpectralCandidate` when `0 ∉ Δ`. -/
theorem infSpectralCandidate_of_notMem {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : (0 : ℝ) ∉ Δ) :
    infSpectralCandidate A hA Δ hΔ =
      StarProjection.projInf
        (fun γ : BorelPartition Δ ↦
          ∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2))
        (fun γ ↦ isStarProjection_sum_infFamilyProj A hA γ) := by
  dsimp only [infSpectralCandidate]; split_ifs; rfl

/-- Complementation formula for `infSpectralCandidate` when `0 ∈ Δ`. -/
theorem infSpectralCandidate_of_mem {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : (0 : ℝ) ∈ Δ) :
    infSpectralCandidate A hA Δ hΔ =
      ContinuousLinearMap.id ℂ H - infSpectralCandidate A hA Δᶜ hΔ.compl := by
  rw [infSpectralCandidate_of_notMem A hA hΔ.compl (notMem_compl_iff.mpr h0)]
  dsimp only [infSpectralCandidate]; split_ifs; rfl

/-- Proof-irrelevance congruence for `infSpectralCandidate` on equal sets. -/
theorem infSpectralCandidate_congr {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h : Δ₁ = Δ₂) (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    infSpectralCandidate A hA Δ₁ h₁ = infSpectralCandidate A hA Δ₂ h₂ := by subst h; rfl

/-- On the empty set, `infSpectralCandidate` vanishes. -/
@[simp]
theorem infSpectralCandidate_empty {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    infSpectralCandidate A hA ∅ MeasurableSet.empty = 0 := by
  rw [infSpectralCandidate_of_notMem A hA MeasurableSet.empty (notMem_empty 0)]
  exact StarProjection.projInf_eq_zero_of_eq_zero _ _
    ⟨BorelPartition.empty, sum_infFamilyProj_empty A hA⟩

/-- On the complement of any Borel set `Δ`, `infSpectralCandidate` equals `id - G(Δ)`. -/
@[simp]
theorem infSpectralCandidate_compl {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    infSpectralCandidate A hA Δᶜ hΔ.compl =
      ContinuousLinearMap.id ℂ H - infSpectralCandidate A hA Δ hΔ := by
  by_cases h0 : (0 : ℝ) ∈ Δ
  · rw [infSpectralCandidate_of_mem A hA hΔ h0, sub_sub_cancel]
  · rw [infSpectralCandidate_of_mem A hA hΔ.compl h0,
      infSpectralCandidate_congr A hA (compl_compl Δ) hΔ.compl.compl hΔ]

/-- On `Set.univ`, `infSpectralCandidate` is the identity operator. -/
@[simp]
theorem infSpectralCandidate_univ {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α)) :
    infSpectralCandidate A hA Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H := by
  rw [infSpectralCandidate_of_mem A hA MeasurableSet.univ (mem_univ 0),
    infSpectralCandidate_congr A hA compl_univ MeasurableSet.univ.compl MeasurableSet.empty,
    infSpectralCandidate_empty, sub_zero]

/-- For every Borel set `Δ`, `infSpectralCandidate A hA Δ hΔ` is an orthogonal projection. -/
@[simp]
theorem isStarProjection_infSpectralCandidate {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    IsStarProjection (infSpectralCandidate A hA Δ hΔ) := by
  by_cases h0 : (0 : ℝ) ∈ Δ
  · rw [infSpectralCandidate_of_mem A hA hΔ h0]
    exact isStarProjection_id_sub (by
      rw [infSpectralCandidate_of_notMem A hA hΔ.compl (notMem_compl_iff.mpr h0)]
      exact StarProjection.isStarProjection_projInf _ _)
  · rw [infSpectralCandidate_of_notMem A hA hΔ h0]
    exact StarProjection.isStarProjection_projInf _ _

/-- When `0 ∉ Δ`, `infSpectralCandidate A hA Δ hΔ` lies below every partition sum over `Δ`. -/
theorem infSpectralCandidate_le_sum_partition {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : (0 : ℝ) ∉ Δ) (γ : BorelPartition Δ) :
    infSpectralCandidate A hA Δ hΔ ≤
      ∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2) := by
  rw [infSpectralCandidate_of_notMem A hA hΔ h0]; exact StarProjection.projInf_le _ _ γ

/-- When `0 ∉ Δ`, `infSpectralCandidate A hA Δ hΔ ≤ infFamilyProj A hA Δ hΔ`. -/
theorem infSpectralCandidate_le_infFamilyProj {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : (0 : ℝ) ∉ Δ) :
    infSpectralCandidate A hA Δ hΔ ≤ infFamilyProj A hA Δ hΔ :=
  (infSpectralCandidate_le_sum_partition A hA hΔ h0 (BorelPartition.singleton hΔ)).trans_eq
    (sum_infFamilyProj_singleton A hA hΔ)

/-- When `0 ∉ Δ`, any orthogonal projection below every partition sum over `Δ` lies below
`infSpectralCandidate A hA Δ hΔ`. -/
theorem le_infSpectralCandidate_of_notMem {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : (0 : ℝ) ∉ Δ)
    {q : H →L[ℂ] H} (hq : IsStarProjection q)
    (h : ∀ γ : BorelPartition Δ,
      q ≤ ∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) :
    q ≤ infSpectralCandidate A hA Δ hΔ := by
  rw [infSpectralCandidate_of_notMem A hA hΔ h0]; exact StarProjection.le_projInf _ _ hq h

/-- When `0 ∉ Δ`, `infSpectralCandidate A hA Δ hΔ` fixes `x` iff every partition sum over `Δ`
fixes `x`. -/
theorem infSpectralCandidate_apply_eq_self_iff_of_notMem {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : (0 : ℝ) ∉ Δ) (x : H) :
    infSpectralCandidate A hA Δ hΔ x = x ↔
      ∀ γ : BorelPartition Δ,
        (∑ s ∈ γ.parts.attach, infFamilyProj A hA s.1 (γ.measurable s.1 s.2)) x = x := by
  rw [infSpectralCandidate_of_notMem A hA hΔ h0]
  exact StarProjection.projInf_apply_eq_self_iff _ _ x

/-- When `Δ₁, Δ₂` are disjoint Borel sets neither containing `0`, the candidate projections
`infSpectralCandidate A hA Δ₁ h₁` and `infSpectralCandidate A hA Δ₂ h₂` have zero product. -/
theorem infSpectralCandidate_mul_eq_zero_of_disjoint_notMem {ι : Sort*} [Nonempty ι]
    (A : ι → (H →L[ℂ] H)) (hA : ∀ α, IsSelfAdjoint (A α))
    {Δ₁ Δ₂ : Set ℝ} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂)
    (h01 : (0 : ℝ) ∉ Δ₁) (h02 : (0 : ℝ) ∉ Δ₂) (hdisj : Disjoint Δ₁ Δ₂) :
    infSpectralCandidate A hA Δ₁ h₁ * infSpectralCandidate A hA Δ₂ h₂ = 0 := by
  have hL : infSpectralCandidate A hA Δ₁ h₁ * infFamilyProj A hA Δ₁ h₁ =
      infSpectralCandidate A hA Δ₁ h₁ :=
    StarProjection.mul_eq_self_of_le (isStarProjection_infSpectralCandidate A hA Δ₁ h₁)
      (isStarProjection_infFamilyProj A hA Δ₁ h₁)
      (infSpectralCandidate_le_infFamilyProj A hA h₁ h01)
  have hR : infFamilyProj A hA Δ₂ h₂ * infSpectralCandidate A hA Δ₂ h₂ =
      infSpectralCandidate A hA Δ₂ h₂ :=
    StarProjection.mul_eq_self_right_of_le (isStarProjection_infSpectralCandidate A hA Δ₂ h₂)
      (isStarProjection_infFamilyProj A hA Δ₂ h₂)
      (infSpectralCandidate_le_infFamilyProj A hA h₂ h02)
  calc infSpectralCandidate A hA Δ₁ h₁ * infSpectralCandidate A hA Δ₂ h₂
      = (infSpectralCandidate A hA Δ₁ h₁ * infFamilyProj A hA Δ₁ h₁) *
          (infFamilyProj A hA Δ₂ h₂ * infSpectralCandidate A hA Δ₂ h₂) := by rw [hL, hR]
    _ = infSpectralCandidate A hA Δ₁ h₁ *
          (infFamilyProj A hA Δ₁ h₁ * infFamilyProj A hA Δ₂ h₂) *
          infSpectralCandidate A hA Δ₂ h₂ := by simp only [mul_assoc]
    _ = 0 := by rw [infFamilyProj_mul_eq_zero_of_disjoint A hA h₁ h₂ hdisj, mul_zero, zero_mul]

end CandidateSpectralMap

end Papers.arxiv_0906_1028

end
