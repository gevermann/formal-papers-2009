module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Weihua, Wu Junde, "On supremum of
   bounded quantum observable", arXiv:0904.3954 (v1), https://arxiv.org/abs/0904.3954, DOI:
   https://doi.org/10.1063/1.3204082. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Orthogonal Projections and Gudder's Logic Order on Bounded Quantum Observables

This module defines the lattice operations `projInf` and `projSup` on orthogonal projections
(`IsStarProjection`), the range projection `rangeProj` (`P_A`) and null projection `nullProj`
(`N_A`) of a bounded linear operator on a complex Hilbert space `H`, and Gudder's logic order
`logicLE` (`A ≼ B`) on bounded self-adjoint observables `selfAdjoint (H →L[ℂ] H)`. It establishes
the partial-order properties of `logicLE` and proves Lemma 1.1 (`A = B * P_A` when `A ≼ B`)
and Lemma 1.2 (agreement of the numerical Loewner order `≤` and the logic order `≼`, together
with infima and suprema, on orthogonal projections).

## Main declarations

- Orthogonal projection lattice operations: `projInf`, `projInf_def`, `projSup`, `projSup_def`,
  `isStarProjection_projInf`, `isStarProjection_projSup`, `projInf_le_left`, `projInf_le_right`,
  `le_projInf`, `left_le_projSup`, `right_le_projSup`, `projSup_le`, `projSup_of_mul_eq_zero`.
- Range and null projections: `rangeProj`, `rangeProj_def`, `nullProj`, `nullProj_def`,
  `isStarProjection_rangeProj`, `isStarProjection_nullProj`, `rangeProj_add_nullProj`,
  `mul_rangeProj_of_isSelfAdjoint`, `rangeProj_mul_of_isSelfAdjoint`, `mul_nullProj`,
  `nullProj_mul_of_isSelfAdjoint`, `rangeProj_sup_rangeProj`.
- Gudder's logic order and Section 1 lemmas: `logicLE`, `logicLE_def`, `logicLE_iff_mul_eq`,
  `logicLE_refl`, `logicLE_trans`, `logicLE_antisymm`, `commute_of_logicLE`,
  `eq_mul_rangeProj_of_logicLE` (Lemma 1.1), `starProjection_le_iff_logicLE`,
  `isGLB_projInf_logicLE`, `isLUB_projSup_logicLE` (Lemma 1.2).

## Source correspondence

Corresponds to Section 1 of Liu Weihua and Wu Junde, "On supremum of bounded quantum
observable", `arXiv:0904.3954v1` (`main.tex`, lines 36–106):
- Definitions of `P_A`, `N_A`, `≤`, `≼`, `P ∧ Q`, `P ∨ Q` (lines 38–66):
  `rangeProj`, `nullProj`, `logicLE`, `projInf`, `projSup`.
- Lemma 1.1 (lines 95–96): `eq_mul_rangeProj_of_logicLE`.
- Lemma 1.2 (lines 98–101): `starProjection_le_iff_logicLE`, `isGLB_projInf_logicLE`,
  `isLUB_projSup_logicLE`.
- Lemma 1.3 range/null identities (lines 103–105): `rangeProj_add_nullProj`,
  `rangeProj_sup_rangeProj`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_0904_3954

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma topologicalClosure_le_of_isClosed {s t : Submodule ℂ H}
    (h₁ : s ≤ t) (h₂ : IsClosed (t : Set H)) : s.topologicalClosure ≤ t :=
  closure_minimal h₁ h₂

/-! ### Orthogonal projection lattice operations -/

/-- The infimum `P ∧ Q` of two orthogonal projections `P, Q : H →L[ℂ] H`, defined as the
orthogonal projection onto the closed intersection `(P.range ⊓ Q.range).topologicalClosure`
of their ranges. -/
def projInf (P Q : H →L[ℂ] H) : H →L[ℂ] H :=
  (LinearMap.range (P : H →ₗ[ℂ] H) ⊓
    LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure.starProjection

/-- Definitional unfolding of `projInf`. -/
theorem projInf_def (P Q : H →L[ℂ] H) :
    projInf P Q =
      (LinearMap.range (P : H →ₗ[ℂ] H) ⊓
        LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure.starProjection := rfl

/-- The supremum `P ∨ Q` of two orthogonal projections `P, Q : H →L[ℂ] H`, defined as the
orthogonal projection onto the closed linear span `(P.range ⊔ Q.range).topologicalClosure`
of their ranges. -/
def projSup (P Q : H →L[ℂ] H) : H →L[ℂ] H :=
  (LinearMap.range (P : H →ₗ[ℂ] H) ⊔
    LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure.starProjection

/-- Definitional unfolding of `projSup`. -/
theorem projSup_def (P Q : H →L[ℂ] H) :
    projSup P Q =
      (LinearMap.range (P : H →ₗ[ℂ] H) ⊔
        LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure.starProjection := rfl

/-- `projInf P Q` is an orthogonal projection. -/
theorem isStarProjection_projInf (P Q : H →L[ℂ] H) : IsStarProjection (projInf P Q) :=
  isStarProjection_starProjection

/-- `projSup P Q` is an orthogonal projection. -/
theorem isStarProjection_projSup (P Q : H →L[ℂ] H) : IsStarProjection (projSup P Q) :=
  isStarProjection_starProjection

/-- `LinearMap.range (P : H →ₗ[ℂ] H)` is closed whenever `P` is an orthogonal projection. -/
theorem isClosed_range_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    IsClosed ((LinearMap.range (P : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
  have hker : LinearMap.range (P : H →ₗ[ℂ] H) =
      LinearMap.ker ((1 - P : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, one_apply_eq_self, sub_eq_zero]
    refine ⟨?_, fun hx ↦ ⟨x, hx.symm⟩⟩
    rintro ⟨y, rfl⟩
    have hidem : P * P = P := (isStarProjection_iff'.mp hP).1
    have hmul := congrArg (fun T : H →L[ℂ] H ↦ T y) hidem
    simpa [mul_apply_eq_comp] using hmul.symm
  rw [hker]
  exact (1 - P).isClosed_ker

/-- Every orthogonal projection `P` equals the star projection onto the closure of its range. -/
theorem eq_topologicalClosure_range_starProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    P = (LinearMap.range (P : H →ₗ[ℂ] H)).topologicalClosure.starProjection := by
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  have hcl : (LinearMap.range (P : H →ₗ[ℂ] H)).topologicalClosure =
      LinearMap.range (P : H →ₗ[ℂ] H) :=
    (isClosed_range_of_isStarProjection hP).submodule_topologicalClosure_eq
  calc
    P = (LinearMap.range (P : H →ₗ[ℂ] H)).starProjection := h
    _ = (LinearMap.range (P : H →ₗ[ℂ] H)).topologicalClosure.starProjection := by
      congr 1; exact hcl.symm

/-- Order characterization on orthogonal projections: `P ≤ Q` in Loewner order iff
`P.range ≤ Q.range`. -/
theorem starProjection_le_iff_range_le {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ LinearMap.range (P : H →ₗ[ℂ] H) ≤ LinearMap.range (Q : H →ₗ[ℂ] H) := by
  have h1 := eq_topologicalClosure_range_starProjection hP
  have h2 := eq_topologicalClosure_range_starProjection hQ
  have hclP : (LinearMap.range (P : H →ₗ[ℂ] H)).topologicalClosure =
      LinearMap.range (P : H →ₗ[ℂ] H) :=
    (isClosed_range_of_isStarProjection hP).submodule_topologicalClosure_eq
  have hclQ : (LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure =
      LinearMap.range (Q : H →ₗ[ℂ] H) :=
    (isClosed_range_of_isStarProjection hQ).submodule_topologicalClosure_eq
  calc
    P ≤ Q ↔ (LinearMap.range (P : H →ₗ[ℂ] H)).topologicalClosure.starProjection ≤
        (LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure.starProjection := by
      conv_lhs => rw [h1, h2]
    _ ↔ (LinearMap.range (P : H →ₗ[ℂ] H)).topologicalClosure ≤
        (LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure :=
      Submodule.starProjection_le_starProjection_iff
    _ ↔ LinearMap.range (P : H →ₗ[ℂ] H) ≤ LinearMap.range (Q : H →ₗ[ℂ] H) := by
      rw [hclP, hclQ]

/-- Left projection bound `projInf P Q ≤ P` for orthogonal projections. -/
theorem projInf_le_left {P : H →L[ℂ] H} (hP : IsStarProjection P) (Q : H →L[ℂ] H) :
    projInf P Q ≤ P := by
  rw [projInf_def]
  conv_rhs => rw [eq_topologicalClosure_range_starProjection hP]
  rw [Submodule.starProjection_le_starProjection_iff]
  exact Submodule.topologicalClosure_mono inf_le_left

/-- Right projection bound `projInf P Q ≤ Q` for orthogonal projections. -/
theorem projInf_le_right (P : H →L[ℂ] H) {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    projInf P Q ≤ Q := by
  rw [projInf_def]
  conv_rhs => rw [eq_topologicalClosure_range_starProjection hQ]
  rw [Submodule.starProjection_le_starProjection_iff]
  exact Submodule.topologicalClosure_mono inf_le_right

/-- Greatest lower bound property of `projInf P Q` for orthogonal projections. -/
theorem le_projInf {P Q R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hRP : R ≤ P) (hRQ : R ≤ Q) :
    R ≤ projInf P Q := by
  rw [projInf_def]
  conv_lhs => rw [eq_topologicalClosure_range_starProjection hR]
  rw [Submodule.starProjection_le_starProjection_iff]
  exact Submodule.topologicalClosure_mono
    (le_inf ((starProjection_le_iff_range_le hR hP).mp hRP)
      ((starProjection_le_iff_range_le hR hQ).mp hRQ))

/-- Left projection bound `P ≤ projSup P Q` for orthogonal projections. -/
theorem left_le_projSup {P : H →L[ℂ] H} (hP : IsStarProjection P) (Q : H →L[ℂ] H) :
    P ≤ projSup P Q := by
  rw [projSup_def]
  conv_lhs => rw [eq_topologicalClosure_range_starProjection hP]
  rw [Submodule.starProjection_le_starProjection_iff]
  exact Submodule.topologicalClosure_mono le_sup_left

/-- Right projection bound `Q ≤ projSup P Q` for orthogonal projections. -/
theorem right_le_projSup (P : H →L[ℂ] H) {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    Q ≤ projSup P Q := by
  rw [projSup_def]
  conv_lhs => rw [eq_topologicalClosure_range_starProjection hQ]
  rw [Submodule.starProjection_le_starProjection_iff]
  exact Submodule.topologicalClosure_mono le_sup_right

/-- Least upper bound property of `projSup P Q` for orthogonal projections. -/
theorem projSup_le {P Q R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hPR : P ≤ R) (hQR : Q ≤ R) :
    projSup P Q ≤ R := by
  rw [projSup_def]
  conv_rhs => rw [eq_topologicalClosure_range_starProjection hR]
  rw [Submodule.starProjection_le_starProjection_iff]
  exact Submodule.topologicalClosure_mono
    (sup_le ((starProjection_le_iff_range_le hP hR).mp hPR)
      ((starProjection_le_iff_range_le hQ hR).mp hQR))

/-- Commutativity of `projInf`. -/
theorem projInf_comm (P Q : H →L[ℂ] H) : projInf P Q = projInf Q P := by
  rw [projInf_def, inf_comm, ← projInf_def]

/-- Commutativity of `projSup`. -/
theorem projSup_comm (P Q : H →L[ℂ] H) : projSup P Q = projSup Q P := by
  rw [projSup_def, sup_comm, ← projSup_def]

/-- Idempotence `projSup 0 0 = 0`. -/
@[simp]
theorem projSup_zero_zero : projSup (0 : H →L[ℂ] H) 0 = 0 := by
  rw [projSup_def]
  have h0 :
      (LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔
        LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = ⊥ := by
    simp
  have h1 := Submodule.starProjection_bot (𝕜 := ℂ) (E := H)
  have h2 :
      (LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔
        LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure.starProjection =
      (⊥ : Submodule ℂ H).starProjection := by
    congr 1
  exact h2.trans h1

/-- Annihilation on the left of `projSup`: if `R * P = 0` and `R * Q = 0`, then
`R * projSup P Q = 0`. -/
theorem mul_projSup_eq_zero {P Q R : H →L[ℂ] H}
    (hRP : R * P = 0) (hRQ : R * Q = 0) :
    R * projSup P Q = 0 := by
  ext x
  simp only [mul_apply_eq_comp, zero_apply]
  have hmem : projSup P Q x ∈
      (LinearMap.range (P : H →ₗ[ℂ] H) ⊔ LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure :=
    Submodule.starProjection_apply_mem _ x
  have hker :
      (LinearMap.range (P : H →ₗ[ℂ] H) ⊔ LinearMap.range (Q : H →ₗ[ℂ] H)).topologicalClosure ≤
        LinearMap.ker (R : H →ₗ[ℂ] H) := by
    refine topologicalClosure_le_of_isClosed (sup_le ?_ ?_) R.isClosed_ker
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T y) hRP
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T y) hRQ
  exact hker hmem

/-- Annihilation on the right of `projSup`: if `P * R = 0` and `Q * R = 0` for self-adjoint
projections `P, Q`, then `projSup P Q * R = 0`. -/
theorem projSup_mul_eq_zero {P Q R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPR : P * R = 0) (hQR : Q * R = 0) :
    projSup P Q * R = 0 := by
  have h1 : star R * P = 0 := by
    have := congrArg star hPR
    simpa [star_mul, (isStarProjection_iff'.mp hP).2] using this
  have h2 : star R * Q = 0 := by
    have := congrArg star hQR
    simpa [star_mul, (isStarProjection_iff'.mp hQ).2] using this
  have h3 := mul_projSup_eq_zero h1 h2
  have h4 := congrArg star h3
  have hsup : star (projSup P Q) = projSup P Q :=
    (isStarProjection_iff'.mp (isStarProjection_projSup P Q)).2
  simpa [star_mul, hsup] using h4

/-- If `P` and `Q` are orthogonal projections with `P * Q = 0`, then `projSup P Q = P + Q`. -/
theorem projSup_of_mul_eq_zero {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = 0) :
    projSup P Q = P + Q := by
  have hsum : IsStarProjection (P + Q) := hP.add hQ hPQ
  have hP_le : P ≤ P + Q := by
    rw [ContinuousLinearMap.le_def, add_sub_cancel_left]
    exact ContinuousLinearMap.IsPositive.of_isStarProjection hQ
  have hQ_le : Q ≤ P + Q := by
    rw [ContinuousLinearMap.le_def, add_sub_cancel_right]
    exact ContinuousLinearMap.IsPositive.of_isStarProjection hP
  refine le_antisymm (projSup_le hP hQ hsum hP_le hQ_le) ?_
  rw [starProjection_le_iff_range_le hsum (isStarProjection_projSup P Q)]
  rintro _ ⟨x, rfl⟩
  change (P + Q) x ∈ LinearMap.range ((projSup P Q : H →L[ℂ] H) : H →ₗ[ℂ] H)
  rw [add_apply, projSup_def, Submodule.range_starProjection]
  exact subset_closure (Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)

/-- Absorption on the left: if `P` and `Q` are orthogonal projections with `P ≤ Q`, then
`P * Q = P`. -/
theorem starProjection_mul_eq_left_of_le {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q) :
    P * Q = P := by
  have hr : LinearMap.range (P : H →ₗ[ℂ] H) ≤ LinearMap.range (Q : H →ₗ[ℂ] H) :=
    (starProjection_le_iff_range_le hP hQ).mp hPQ
  have hQP : Q * P = P := by
    ext x
    simp only [mul_apply_eq_comp]
    conv_lhs => rw [eq_topologicalClosure_range_starProjection hQ]
    exact Submodule.starProjection_eq_self_iff.mpr (subset_closure (hr ⟨x, rfl⟩))
  have := congrArg star hQP
  simpa [star_mul, (isStarProjection_iff'.mp hP).2, (isStarProjection_iff'.mp hQ).2] using this

/-- Absorption on the right: if `P` and `Q` are orthogonal projections with `P ≤ Q`, then
`Q * P = P`. -/
theorem starProjection_mul_eq_right_of_le {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q) :
    Q * P = P := by
  have := congrArg star (starProjection_mul_eq_left_of_le hP hQ hPQ)
  simpa [star_mul, (isStarProjection_iff'.mp hP).2, (isStarProjection_iff'.mp hQ).2] using this

/-- Conversely, if `P` and `Q` are orthogonal projections with `Q * P = P`, then `P ≤ Q`. -/
theorem starProjection_le_of_mul_eq_right {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hQP : Q * P = P) :
    P ≤ Q := by
  rw [starProjection_le_iff_range_le hP hQ]
  rintro _ ⟨x, rfl⟩
  have hx : Q (P x) = P x := by
    simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T x) hQP
  exact ⟨P x, hx⟩

/-- Orthogonality of a projection below `1 - Q`: if `P, Q` are star projections and
`P ≤ 1 - Q`, then `P * Q = 0`. -/
theorem starProjection_mul_eq_zero_of_le_one_sub {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h : P ≤ 1 - Q) :
    P * Q = 0 := by
  have h1 := starProjection_mul_eq_left_of_le hP hQ.one_sub h
  rw [mul_sub, mul_one, sub_eq_self] at h1
  exact h1

/-! ### Range projection `P_A` and null projection `N_A` -/

/-- The range projection `P_A` of `A : H →L[ℂ] H`, defined as the orthogonal projection onto
the closure `overline{R(A)}` of the range of `A`. -/
def rangeProj (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure.starProjection

/-- Definitional unfolding of `rangeProj`. -/
theorem rangeProj_def (A : H →L[ℂ] H) :
    rangeProj A = (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure.starProjection := rfl

/-- The null projection `N_A` of `A : H →L[ℂ] H`, defined as the orthogonal projection onto
the kernel `null(A)` of `A`. -/
def nullProj (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection

/-- Definitional unfolding of `nullProj`. -/
theorem nullProj_def (A : H →L[ℂ] H) :
    nullProj A = (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection := rfl

/-- `rangeProj A` is an orthogonal projection. -/
theorem isStarProjection_rangeProj (A : H →L[ℂ] H) : IsStarProjection (rangeProj A) :=
  isStarProjection_starProjection

/-- `nullProj A` is an orthogonal projection. -/
theorem isStarProjection_nullProj (A : H →L[ℂ] H) : IsStarProjection (nullProj A) :=
  isStarProjection_starProjection

omit [CompleteSpace H] in
/-- Orthogonal complement of the closure of a submodule equals the orthogonal complement of the
submodule itself. -/
private lemma topologicalClosure_orthogonal_eq (U : Submodule ℂ H) :
    U.topologicalClosureᗮ = Uᗮ := by
  refine le_antisymm (Submodule.orthogonal_le (Submodule.le_topologicalClosure (s := U))) ?_
  intro x hx u hu
  have hcl : (U.topologicalClosure : Set H) ⊆ {z : H | ⟪z, x⟫_ℂ = 0} :=
    closure_minimal (fun y hy ↦ hx y hy) (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const)
  exact hcl hu

omit [CompleteSpace H] in
/-- Orthogonal complement of a supremum of submodules equals the infimum of their orthogonal
complements. -/
private lemma orthogonal_sup_eq_inf (U V : Submodule ℂ H) :
    (U ⊔ V)ᗮ = Uᗮ ⊓ Vᗮ := by
  ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_sup, Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨fun u hu ↦ hx u ⟨u, hu, 0, Submodule.zero_mem V, add_zero u⟩,
      fun v hv ↦ hx v ⟨0, Submodule.zero_mem U, v, hv, zero_add v⟩⟩
  · rintro ⟨hu, hv⟩ _ ⟨u, hu', v, hv', rfl⟩
    rw [inner_add_left, hu u hu', hv v hv', add_zero]

/-- For a self-adjoint operator `A`, `overline{R(A)}ᗮ = ker A`. -/
theorem orthogonal_topologicalClosure_range_of_isSelfAdjoint {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosureᗮ = LinearMap.ker (A : H →ₗ[ℂ] H) := by
  rw [topologicalClosure_orthogonal_eq]
  have hadj : ContinuousLinearMap.adjoint A = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hA.star_eq
  calc
    (LinearMap.range (A : H →ₗ[ℂ] H))ᗮ =
        LinearMap.ker ((ContinuousLinearMap.adjoint A : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
      ContinuousLinearMap.orthogonal_range A
    _ = LinearMap.ker (A : H →ₗ[ℂ] H) := by rw [hadj]

/-- Identity resolution `P_A + N_A = I` for self-adjoint `A`. -/
theorem rangeProj_add_nullProj {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    rangeProj A + nullProj A = 1 := by
  have horth := orthogonal_topologicalClosure_range_of_isSelfAdjoint hA
  have h1 := Submodule.starProjection_orthogonal
    (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure
  have h2 : (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosureᗮ.starProjection =
      (LinearMap.ker (A : H →ₗ[ℂ] H)).starProjection := by
    congr 1
  rw [rangeProj_def, nullProj_def, ← h2, h1, ContinuousLinearMap.one_def, add_sub_cancel]

/-- Orthogonality `P_A * N_A = 0` for self-adjoint `A`. -/
theorem rangeProj_mul_nullProj {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    rangeProj A * nullProj A = 0 := by
  have h1 : nullProj A = 1 - rangeProj A :=
    eq_sub_of_add_eq' (rangeProj_add_nullProj hA)
  rw [h1]
  exact (isStarProjection_rangeProj A).mul_one_sub_self

/-- Orthogonality `N_A * P_A = 0` for self-adjoint `A`. -/
theorem nullProj_mul_rangeProj {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    nullProj A * rangeProj A = 0 := by
  have h1 : nullProj A = 1 - rangeProj A :=
    eq_sub_of_add_eq' (rangeProj_add_nullProj hA)
  rw [h1]
  exact (isStarProjection_rangeProj A).one_sub_mul_self

/-- `A * N_A = 0` for any bounded operator `A`. -/
theorem mul_nullProj (A : H →L[ℂ] H) : A * nullProj A = 0 := by
  ext x
  simp only [mul_apply_eq_comp, zero_apply, nullProj_def]
  exact Submodule.starProjection_apply_mem (LinearMap.ker (A : H →ₗ[ℂ] H)) x

/-- `N_A * A = 0` for self-adjoint `A`. -/
theorem nullProj_mul_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    nullProj A * A = 0 := by
  have := congrArg star (mul_nullProj A)
  have hN : star (nullProj A) = nullProj A :=
    (isStarProjection_iff'.mp (isStarProjection_nullProj A)).2
  simpa [star_mul, hA.star_eq, hN] using this

/-- `A * P_A = A` for self-adjoint `A`. -/
theorem mul_rangeProj_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    A * rangeProj A = A := by
  have h1 : rangeProj A = 1 - nullProj A :=
    eq_sub_of_add_eq (rangeProj_add_nullProj hA)
  rw [h1, mul_sub, mul_one, mul_nullProj, sub_zero]

/-- `P_A * A = A` for self-adjoint `A`. -/
theorem rangeProj_mul_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    rangeProj A * A = A := by
  have h1 : rangeProj A = 1 - nullProj A :=
    eq_sub_of_add_eq (rangeProj_add_nullProj hA)
  rw [h1, sub_mul, one_mul, nullProj_mul_of_isSelfAdjoint hA, sub_zero]

/-- De Morgan identity `P_A ∨ P_B = I - N_A ∧ N_B` for self-adjoint operators `A, B`. -/
theorem rangeProj_sup_rangeProj {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    projSup (rangeProj A) (rangeProj B) = 1 - projInf (nullProj A) (nullProj B) := by
  have hPA : LinearMap.range ((rangeProj A : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure := by
    rw [rangeProj_def]
    exact Submodule.range_starProjection _
  have hPB : LinearMap.range ((rangeProj B : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      (LinearMap.range (B : H →ₗ[ℂ] H)).topologicalClosure := by
    rw [rangeProj_def]
    exact Submodule.range_starProjection _
  have hNA : LinearMap.range ((nullProj A : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      LinearMap.ker (A : H →ₗ[ℂ] H) := by
    rw [nullProj_def]
    exact Submodule.range_starProjection _
  have hNB : LinearMap.range ((nullProj B : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      LinearMap.ker (B : H →ₗ[ℂ] H) := by
    rw [nullProj_def]
    exact Submodule.range_starProjection _
  have hcl : (LinearMap.ker (A : H →ₗ[ℂ] H) ⊓ LinearMap.ker (B : H →ₗ[ℂ] H)).topologicalClosure =
      LinearMap.ker (A : H →ₗ[ℂ] H) ⊓ LinearMap.ker (B : H →ₗ[ℂ] H) :=
    (A.isClosed_ker.inter B.isClosed_ker).submodule_topologicalClosure_eq
  have horth :
      ((LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure ⊔
        (LinearMap.range (B : H →ₗ[ℂ] H)).topologicalClosure).topologicalClosureᗮ =
      (LinearMap.ker (A : H →ₗ[ℂ] H) ⊓ LinearMap.ker (B : H →ₗ[ℂ] H)).topologicalClosure := by
    rw [hcl, topologicalClosure_orthogonal_eq, orthogonal_sup_eq_inf,
      orthogonal_topologicalClosure_range_of_isSelfAdjoint hA,
      orthogonal_topologicalClosure_range_of_isSelfAdjoint hB]
  have hproj :
      ((LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure ⊔
        (LinearMap.range (B : H →ₗ[ℂ] H)).topologicalClosure).topologicalClosureᗮ.starProjection =
      (LinearMap.ker (A : H →ₗ[ℂ] H) ⊓
        LinearMap.ker (B : H →ₗ[ℂ] H)).topologicalClosure.starProjection := by
    congr 1
  rw [projSup_def, projInf_def, hPA, hPB, hNA, hNB, ← hproj,
    Submodule.starProjection_orthogonal, ContinuousLinearMap.one_def, sub_sub_cancel]

omit [CompleteSpace H] in
private lemma starProjection_apply_eq_zero_of_mem_orthogonal {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] {v : H} (hv : v ∈ Uᗮ) :
    U.starProjection v = 0 := by
  have hv' : ⟪v, U.starProjection v⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hv (U.starProjection v) (Submodule.starProjection_apply_mem U v),
      map_zero]
  have h0 : ⟪U.starProjection v, U.starProjection v⟫_ℂ = 0 := by
    calc
      ⟪U.starProjection v, U.starProjection v⟫_ℂ =
          ⟪U.starProjection v - v, U.starProjection v⟫_ℂ + ⟪v, U.starProjection v⟫_ℂ := by
        rw [inner_sub_left, sub_add_cancel]
      _ = -⟪v - U.starProjection v, U.starProjection v⟫_ℂ + ⟪v, U.starProjection v⟫_ℂ := by
        rw [← neg_sub v (U.starProjection v), inner_neg_left]
      _ = 0 := by
        rw [Submodule.starProjection_inner_eq_zero v (U.starProjection v)
          (Submodule.starProjection_apply_mem U v), hv', neg_zero, add_zero]
  exact inner_self_eq_zero.mp h0

/-- Any operator `T` commuting with self-adjoint `A` also commutes with `rangeProj A`. -/
theorem commute_rangeProj_of_commute {A T : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hTA : Commute T A) :
    Commute T (rangeProj A) := by
  have hcomm_apply : ∀ y : H, A (T y) = T (A y) := by
    intro y
    simpa [mul_apply_eq_comp] using congrArg (fun S : H →L[ℂ] H ↦ S y) hTA.symm
  have hker : ∀ x ∈ LinearMap.ker (A : H →ₗ[ℂ] H), T x ∈ LinearMap.ker (A : H →ₗ[ℂ] H) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change A (T x) = 0
    have hx' : A x = 0 := hx
    rw [hcomm_apply, hx', map_zero]
  have hran : ∀ x ∈ (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure,
      T x ∈ (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure := by
    have hmap : (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure ≤
        Submodule.comap (T : H →ₗ[ℂ] H)
          (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure := by
      refine topologicalClosure_le_of_isClosed ?_
        ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
      rintro _ ⟨y, rfl⟩
      rw [Submodule.mem_comap]
      refine subset_closure ⟨T y, ?_⟩
      change A (T y) = T (A y)
      exact hcomm_apply y
    intro x hx
    exact hmap hx
  ext x
  simp only [mul_apply_eq_comp]
  have hdecomp : x = rangeProj A x + nullProj A x := by
    have := congrArg (fun S : H →L[ℂ] H ↦ S x) (rangeProj_add_nullProj hA)
    simpa [add_apply, one_apply_eq_self] using this.symm
  have h1 : rangeProj A (T (rangeProj A x)) = T (rangeProj A x) := by
    rw [rangeProj_def, Submodule.starProjection_eq_self_iff]
    exact hran _ (Submodule.starProjection_apply_mem _ x)
  have h2 : rangeProj A (T (nullProj A x)) = 0 := by
    have hmem : T (nullProj A x) ∈ (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosureᗮ := by
      rw [orthogonal_topologicalClosure_range_of_isSelfAdjoint hA]
      exact hker _ (Submodule.starProjection_apply_mem _ x)
    rw [rangeProj_def]
    exact starProjection_apply_eq_zero_of_mem_orthogonal hmem
  calc
    T (rangeProj A x) = rangeProj A (T (rangeProj A x)) + rangeProj A (T (nullProj A x)) := by
      rw [h1, h2, add_zero]
    _ = rangeProj A (T (rangeProj A x) + T (nullProj A x)) := by
      rw [← map_add]
    _ = rangeProj A (T (rangeProj A x + nullProj A x)) := by
      rw [← map_add]
    _ = rangeProj A (T x) := by rw [← hdecomp]

/-! ### Gudder's logic order `A ≼ B` on bounded self-adjoint observables -/

/-- Gudder's logic order `A ≼ B` on bounded self-adjoint observables `A, B ∈ S(H)`:
there exists `C ∈ S(H)` such that `A * C = 0` and `A + C = B`. -/
def logicLE (A B : selfAdjoint (H →L[ℂ] H)) : Prop :=
  ∃ C : selfAdjoint (H →L[ℂ] H),
    (A : H →L[ℂ] H) * (C : H →L[ℂ] H) = 0 ∧ A + C = B

/-- Definitional unfolding of `logicLE`. -/
theorem logicLE_def (A B : selfAdjoint (H →L[ℂ] H)) :
    logicLE A B ↔ ∃ C : selfAdjoint (H →L[ℂ] H),
      (A : H →L[ℂ] H) * (C : H →L[ℂ] H) = 0 ∧ A + C = B := Iff.rfl

/-- Characterization `A ≼ B ↔ A * (B - A) = 0`. -/
theorem logicLE_iff_mul_sub_eq_zero (A B : selfAdjoint (H →L[ℂ] H)) :
    logicLE A B ↔ (A : H →L[ℂ] H) * ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) = 0 := by
  constructor
  · rintro ⟨C, hAC, rfl⟩
    simp [hAC]
  · intro h
    refine ⟨B - A, ?_, add_sub_cancel A B⟩
    simpa [AddSubgroup.coe_sub] using h

/-- Characterization `A ≼ B ↔ A * B = A * A`. -/
theorem logicLE_iff_mul_eq (A B : selfAdjoint (H →L[ℂ] H)) :
    logicLE A B ↔ (A : H →L[ℂ] H) * (B : H →L[ℂ] H) = (A : H →L[ℂ] H) * (A : H →L[ℂ] H) := by
  rw [logicLE_iff_mul_sub_eq_zero, mul_sub, sub_eq_zero]

/-- If `A ≼ B`, then `A` and `B` commute. -/
theorem commute_of_logicLE {A B : selfAdjoint (H →L[ℂ] H)} (hAB : logicLE A B) :
    Commute (A : H →L[ℂ] H) (B : H →L[ℂ] H) := by
  have h1 : (A : H →L[ℂ] H) * (B : H →L[ℂ] H) = (A : H →L[ℂ] H) * (A : H →L[ℂ] H) :=
    (logicLE_iff_mul_eq A B).mp hAB
  have h2 := congrArg star h1
  simp only [star_mul, A.prop.star_eq, B.prop.star_eq] at h2
  exact h1.trans h2.symm

/-- If `A, B ∈ S(H)` satisfy `A ≼ B`, then `A = B * P_A`. -/
theorem eq_mul_rangeProj_of_logicLE {A B : selfAdjoint (H →L[ℂ] H)} (hAB : logicLE A B) :
    (A : H →L[ℂ] H) = (B : H →L[ℂ] H) * rangeProj (A : H →L[ℂ] H) := by
  obtain ⟨C, hAC, rfl⟩ := hAB
  have hCA : (C : H →L[ℂ] H) * (A : H →L[ℂ] H) = 0 := by
    have := congrArg star hAC
    simpa [star_mul, A.prop.star_eq, C.prop.star_eq] using this
  have hCP : (C : H →L[ℂ] H) * rangeProj (A : H →L[ℂ] H) = 0 := by
    ext x
    simp only [mul_apply_eq_comp, zero_apply, rangeProj_def]
    have hmem :
        (LinearMap.range ((A : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure.starProjection x ∈
          (LinearMap.range ((A : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure :=
      Submodule.starProjection_apply_mem _ x
    have hker : (LinearMap.range ((A : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure ≤
        LinearMap.ker ((C : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      refine topologicalClosure_le_of_isClosed ?_ (C : H →L[ℂ] H).isClosed_ker
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T y) hCA
    exact hker hmem
  rw [AddSubgroup.coe_add, add_mul, mul_rangeProj_of_isSelfAdjoint A.prop, hCP, add_zero]

/-- Reflexivity of `logicLE`. -/
theorem logicLE_refl (A : selfAdjoint (H →L[ℂ] H)) : logicLE A A := by
  rw [logicLE_iff_mul_sub_eq_zero, sub_self, mul_zero]

/-- Transitivity of `logicLE`. -/
theorem logicLE_trans {A B D : selfAdjoint (H →L[ℂ] H)}
    (hAB : logicLE A B) (hBD : logicLE B D) : logicLE A D := by
  have hA_eq : (A : H →L[ℂ] H) = rangeProj (A : H →L[ℂ] H) * (B : H →L[ℂ] H) := by
    have h1 := congrArg star (eq_mul_rangeProj_of_logicLE hAB)
    have hP : star (rangeProj (A : H →L[ℂ] H)) = rangeProj (A : H →L[ℂ] H) :=
      (isStarProjection_iff'.mp (isStarProjection_rangeProj _)).2
    simpa [star_mul, A.prop.star_eq, B.prop.star_eq, hP] using h1
  rw [logicLE_iff_mul_sub_eq_zero] at hAB hBD ⊢
  have hsplit : (D : H →L[ℂ] H) - (A : H →L[ℂ] H) =
      ((D : H →L[ℂ] H) - (B : H →L[ℂ] H)) + ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) := by
    abel
  rw [hsplit, mul_add, hAB, add_zero, hA_eq, mul_assoc, hBD, mul_zero]

/-- Antisymmetry of `logicLE`. -/
theorem logicLE_antisymm {A B : selfAdjoint (H →L[ℂ] H)}
    (hAB : logicLE A B) (hBA : logicLE B A) : A = B := by
  have h1 := (logicLE_iff_mul_eq A B).mp hAB
  have h2 := (logicLE_iff_mul_eq B A).mp hBA
  have hsq : ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) * ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) = 0 := by
    calc
      ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) * ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) =
          (B : H →L[ℂ] H) * (B : H →L[ℂ] H) - (B : H →L[ℂ] H) * (A : H →L[ℂ] H) -
            (A : H →L[ℂ] H) * (B : H →L[ℂ] H) + (A : H →L[ℂ] H) * (A : H →L[ℂ] H) := by
        noncomm_ring
      _ = (B : H →L[ℂ] H) * (A : H →L[ℂ] H) - (B : H →L[ℂ] H) * (A : H →L[ℂ] H) -
            (A : H →L[ℂ] H) * (B : H →L[ℂ] H) + (A : H →L[ℂ] H) * (B : H →L[ℂ] H) := by
        rw [← h2, ← h1]
      _ = 0 := by abel
  ext1
  ext x
  have hinner : ⟪((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) x,
      ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) x⟫_ℂ = 0 := by
    calc
      ⟪((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) x,
          ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) x⟫_ℂ =
          ⟪x, (((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) *
            ((B : H →L[ℂ] H) - (A : H →L[ℂ] H))) x⟫_ℂ := by
        rw [mul_apply_eq_comp]
        exact (B - A).prop.isSymmetric x (((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) x)
      _ = 0 := by
        rw [hsq, zero_apply, inner_zero_right]
  have hzero : ((B : H →L[ℂ] H) - (A : H →L[ℂ] H)) x = 0 :=
    inner_self_eq_zero.mp hinner
  exact (sub_eq_zero.mp hzero).symm

/-- For orthogonal projections `P, Q ∈ P(H)`, `P ≤ Q` in Loewner order iff `P ≼ Q` in Gudder's
logic order. -/
theorem starProjection_le_iff_logicLE {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔
      logicLE ⟨P, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hP).2⟩
        ⟨Q, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hQ).2⟩ := by
  rw [logicLE_iff_mul_sub_eq_zero]
  constructor
  · intro hPQ
    have hmul := starProjection_mul_eq_left_of_le hP hQ hPQ
    change P * (Q - P) = 0
    rw [mul_sub, hmul, (isStarProjection_iff'.mp hP).1, sub_self]
  · intro hsub
    change P * (Q - P) = 0 at hsub
    rw [mul_sub, (isStarProjection_iff'.mp hP).1, sub_eq_zero] at hsub
    have hQP : Q * P = P := by
      have := congrArg star hsub
      simpa [star_mul, (isStarProjection_iff'.mp hP).2, (isStarProjection_iff'.mp hQ).2] using this
    exact starProjection_le_of_mul_eq_right hP hQ hQP

/-- For orthogonal projections `P, Q ∈ P(H)`, `projInf P Q` is the greatest lower bound of `P`
and `Q` in `S(H)` with respect to Gudder's logic order `≼` (agreeing with their infimum in `P(H)`
with respect to `≤`). -/
theorem isGLB_projInf_logicLE {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    let hI := isStarProjection_projInf P Q
    let pI : selfAdjoint (H →L[ℂ] H) :=
      ⟨projInf P Q, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hI).2⟩
    let pP : selfAdjoint (H →L[ℂ] H) :=
      ⟨P, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hP).2⟩
    let pQ : selfAdjoint (H →L[ℂ] H) :=
      ⟨Q, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hQ).2⟩
    logicLE pI pP ∧ logicLE pI pQ ∧
      ∀ F : selfAdjoint (H →L[ℂ] H), logicLE F pP → logicLE F pQ → logicLE F pI := by
  intro hI pI pP pQ
  refine ⟨(starProjection_le_iff_logicLE hI hP).mp (projInf_le_left hP Q),
    (starProjection_le_iff_logicLE hI hQ).mp (projInf_le_right P hQ), ?_⟩
  intro F hFP hFQ
  have hF_eq : (F : H →L[ℂ] H) = P * rangeProj (F : H →L[ℂ] H) :=
    eq_mul_rangeProj_of_logicLE hFP
  have hcomm : Commute P (rangeProj (F : H →L[ℂ] H)) :=
    commute_rangeProj_of_commute F.prop (commute_of_logicLE hFP).symm
  have hF : IsStarProjection (F : H →L[ℂ] H) := by
    rw [hF_eq]
    exact hP.mul (isStarProjection_rangeProj (F : H →L[ℂ] H)) hcomm
  have hF_sub :
      (⟨(F : H →L[ℂ] H), selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hF).2⟩ :
        selfAdjoint (H →L[ℂ] H)) = F :=
    Subtype.ext rfl
  have hFP_le : (F : H →L[ℂ] H) ≤ P :=
    (starProjection_le_iff_logicLE hF hP).mpr (hF_sub.symm ▸ hFP)
  have hFQ_le : (F : H →L[ℂ] H) ≤ Q :=
    (starProjection_le_iff_logicLE hF hQ).mpr (hF_sub.symm ▸ hFQ)
  have hFI : logicLE
      ⟨(F : H →L[ℂ] H), selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hF).2⟩ pI :=
    (starProjection_le_iff_logicLE hF hI).mp (le_projInf hP hQ hF hFP_le hFQ_le)
  exact hF_sub ▸ hFI

/-- For orthogonal projections `P, Q ∈ P(H)`, `projSup P Q` is the least upper bound of `P` and
`Q` in `S(H)` with respect to Gudder's logic order `≼` (agreeing with their supremum in `P(H)`
with respect to `≤`). -/
theorem isLUB_projSup_logicLE {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    let hS := isStarProjection_projSup P Q
    let pS : selfAdjoint (H →L[ℂ] H) :=
      ⟨projSup P Q, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hS).2⟩
    let pP : selfAdjoint (H →L[ℂ] H) :=
      ⟨P, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hP).2⟩
    let pQ : selfAdjoint (H →L[ℂ] H) :=
      ⟨Q, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp hQ).2⟩
    logicLE pP pS ∧ logicLE pQ pS ∧
      ∀ F : selfAdjoint (H →L[ℂ] H), logicLE pP F → logicLE pQ F → logicLE pS F := by
  intro hS pS pP pQ
  refine ⟨(starProjection_le_iff_logicLE hP hS).mp (left_le_projSup hP Q),
    (starProjection_le_iff_logicLE hQ hS).mp (right_le_projSup P hQ), ?_⟩
  intro F hPF hQF
  have hFP : (F : H →L[ℂ] H) * P = P := by
    have h1 := eq_mul_rangeProj_of_logicLE hPF
    change P = (F : H →L[ℂ] H) * rangeProj P at h1
    rw [rangeProj_def, ← eq_topologicalClosure_range_starProjection hP] at h1
    exact h1.symm
  have hFQ : (F : H →L[ℂ] H) * Q = Q := by
    have h1 := eq_mul_rangeProj_of_logicLE hQF
    change Q = (F : H →L[ℂ] H) * rangeProj Q at h1
    rw [rangeProj_def, ← eq_topologicalClosure_range_starProjection hQ] at h1
    exact h1.symm
  have hFS : (F : H →L[ℂ] H) * projSup P Q = projSup P Q := by
    have h1 : (1 - (F : H →L[ℂ] H)) * P = 0 := by rw [sub_mul, one_mul, hFP, sub_self]
    have h2 : (1 - (F : H →L[ℂ] H)) * Q = 0 := by rw [sub_mul, one_mul, hFQ, sub_self]
    have h3 := mul_projSup_eq_zero h1 h2
    rw [sub_mul, one_mul, sub_eq_zero] at h3
    exact h3.symm
  have hSF : projSup P Q * (F : H →L[ℂ] H) = projSup P Q := by
    have := congrArg star hFS
    simpa [star_mul, (isStarProjection_iff'.mp hS).2, F.prop.star_eq] using this
  rw [logicLE_iff_mul_eq]
  change projSup P Q * (F : H →L[ℂ] H) = projSup P Q * projSup P Q
  rw [hSF, (isStarProjection_iff'.mp hS).1]

end HilbertSpace

end Papers.arxiv_0904_3954
