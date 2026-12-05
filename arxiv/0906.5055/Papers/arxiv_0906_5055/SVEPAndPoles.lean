module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Shifang, Zhong Huaijie, Wu Junde,
   "Spectra of Upper-triangular Operator Matrix", arXiv:0906.5055,
   https://arxiv.org/abs/0906.5055. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_0906_5055.Defs

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Single-Valued Extension Property, Resolvent Poles, and Block Propagation

Preparatory local spectral theory, semi-Fredholm index bounds, eigenvalue-free neighborhood Drazin
invertibility, errata counterexamples, and upper-triangular block propagation for the
single-valued extension property (SVEP) on complex Banach spaces, formalized under standard Lean
axioms.

## Source correspondence (`main.tex` §2–§3)

* Finite-descent SVEP characterization and four-way resolvent-pole equivalence
  (`main.tex:424-430`, Lemma 2.3), together with the resolvent-set counterexample `T = 0` at
  `z₀ = 1` showing that `z₀ ∈ spec T` is required for `(i)–(ii) → (iii)–(iv)`:
  `lemma2_3_i_iff_ii`, `lemma2_3_tfae`, `lemma2_3_erratum_counterexample`.
* Boundary witness `1 ∈ svepSet (lpLeftShift ℂ ℂ) \ interior (spec (lpLeftShift ℂ ℂ))` refuting
  the proof slip `S(T) ⊆ int(σ(T))` in `main.tex:664`, paired with the sound replacement
  `svepSet T ⊆ drazinSpec T`: `svepSet_lpLeftShift_mem_boundary`, `svepSet_subset_drazinSpec`.
* Semi-Fredholm index bounds under SVEP of `T` or `T*` (`main.tex:632-637`, Lemma 2.9) in both
  `z₀ • id - T` and `T - z₀ • id` conventions: `lemma2_9_i`, `lemma2_9_i_sub`, `lemma2_9_ii`,
  `lemma2_9_ii_sub`.
* Drazin invertibility from finite descent and non-eigenvalue density near `z₀`
  (`main.tex:639-642`, Lemma 2.10): `lemma2_10`, `lemma2_10_sub`.
* Upper-triangular and Banach-transpose SVEP propagation: `hasSVEPAt_upperTriangularBlock`,
  `svepSet_upperTriangularBlock_subset`, `hasSVEPAt_precomp_upperTriangularBlock`,
  `svepSet_precomp_upperTriangularBlock_subset`.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology ENNReal InnerProductSpace

public noncomputable section

/-! ### 1. Sign-Symmetry Helpers Between `T - z₀ • id` and `z₀ • id - T` -/

section SignSymmetry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma ker_neg_eq (A : X →L[ℂ] X) : (-A).ker = A.ker := by
  ext x; simp

private lemma range_neg_eq (A : X →L[ℂ] X) : (-A).range = A.range := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩

/-- Finite ascent is invariant under operator negation. -/
theorem hasFiniteAscent_neg_iff (A : X →L[ℂ] X) :
    HasFiniteAscent (-A).toLinearMap ↔ HasFiniteAscent A.toLinearMap := by
  rw [← ascent_lt_top_iff, ← ascent_lt_top_iff]
  change ascent (-A.toLinearMap) < ⊤ ↔ ascent A.toLinearMap < ⊤
  rw [ascent_neg]

/-- Finite descent is invariant under operator negation. -/
theorem hasFiniteDescent_neg_iff (A : X →L[ℂ] X) :
    HasFiniteDescent (-A).toLinearMap ↔ HasFiniteDescent A.toLinearMap := by
  rw [← descent_lt_top_iff, ← descent_lt_top_iff]
  change descent (-A.toLinearMap) < ⊤ ↔ descent A.toLinearMap < ⊤
  rw [descent_neg]

/-- Finite ascent of `z₀ • id - T` agrees with finite ascent of `T - z₀ • id`. -/
theorem hasFiniteAscent_smul_id_sub_iff (T : X →L[ℂ] X) (z₀ : ℂ) :
    HasFiniteAscent (z₀ • ContinuousLinearMap.id ℂ X - T).toLinearMap ↔
      HasFiniteAscent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap := by
  rw [← neg_sub, hasFiniteAscent_neg_iff]

/-- Finite descent of `z₀ • id - T` agrees with finite descent of `T - z₀ • id`. -/
theorem hasFiniteDescent_smul_id_sub_iff (T : X →L[ℂ] X) (z₀ : ℂ) :
    HasFiniteDescent (z₀ • ContinuousLinearMap.id ℂ X - T).toLinearMap ↔
      HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap := by
  rw [← neg_sub, hasFiniteDescent_neg_iff]

/-- Drazin invertibility is invariant under negation in any ring. -/
theorem isDrazinInvertible_neg_iff {R : Type*} [Ring R] (a : R) :
    IsDrazinInvertible (-a) ↔ IsDrazinInvertible a := by
  have himp : ∀ b : R, IsDrazinInvertible b → IsDrazinInvertible (-b) := by
    rintro b ⟨x, k, hcomm, hbab, hpow⟩
    refine ⟨-x, k, hcomm.neg_left.neg_right, ?_, ?_⟩
    · calc (-x) * (-b) * (-x) = (x * b) * (-x) := by rw [neg_mul_neg]
        _ = -(x * b * x) := mul_neg (x * b) x
        _ = -x := by rw [hbab]
    · rw [mul_assoc, neg_mul_neg, ← mul_assoc, neg_pow]
      have h1 : (-1 : R) ^ k * b ^ k * x * b = (-1 : R) ^ k * (b ^ k * x * b) := by
        simp only [mul_assoc]
      rw [h1, hpow, ← neg_pow]
  exact ⟨fun h ↦ neg_neg a ▸ himp (-a) h, himp a⟩

/-- Drazin invertibility of `z₀ • id - T` agrees with Drazin invertibility of `T - z₀ • id`. -/
theorem isDrazinInvertible_smul_id_sub_iff (T : X →L[ℂ] X) (z₀ : ℂ) :
    IsDrazinInvertible (z₀ • ContinuousLinearMap.id ℂ X - T) ↔
      IsDrazinInvertible (T - z₀ • ContinuousLinearMap.id ℂ X) := by
  rw [← neg_sub, isDrazinInvertible_neg_iff]

private lemma isStrictMap_neg_iff (A : X →L[ℂ] X) :
    Topology.IsStrictMap (-A) ↔ Topology.IsStrictMap A := by
  have himp : ∀ B : X →L[ℂ] X, Topology.IsStrictMap B → Topology.IsStrictMap (-B) := by
    intro B hB
    rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization] at hB ⊢
    have hp1 : ∀ z : Set.range B, -z.1 ∈ Set.range (-B) :=
      fun ⟨_, x, hx⟩ ↦ ⟨x, by simp [hx]⟩
    have hp2 : ∀ w : Set.range (-B), -w.1 ∈ Set.range B :=
      fun ⟨_, x, hx⟩ ↦ ⟨x, by simpa using congrArg Neg.neg hx⟩
    let r : Set.range B ≃ₜ Set.range (-B) :=
      { toFun := fun z ↦ ⟨-z.1, hp1 z⟩
        invFun := fun w ↦ ⟨-w.1, hp2 w⟩
        left_inv := fun z ↦ Subtype.ext (neg_neg z.1)
        right_inv := fun w ↦ Subtype.ext (neg_neg w.1)
        continuous_toFun := continuous_subtype_val.neg.subtype_mk hp1
        continuous_invFun := continuous_subtype_val.neg.subtype_mk hp2 }
    have hcomp : Set.rangeFactorization (-B) = r ∘ Set.rangeFactorization B :=
      funext fun _ ↦ Subtype.ext rfl
    rw [hcomp]
    exact r.isQuotientMap.comp hB
  exact ⟨fun h ↦ neg_neg A ▸ himp (-A) h, himp A⟩

/-- Upper semi-Fredholmness is invariant under operator negation. -/
theorem isUpperSemiFredholm_neg_iff (A : X →L[ℂ] X) :
    (-A).IsUpperSemiFredholm ↔ A.IsUpperSemiFredholm := by
  rw [isUpperSemiFredholm_iff, isUpperSemiFredholm_iff, isStrictMap_neg_iff, range_neg_eq,
    ker_neg_eq]

/-- Closed finite-codimension range is invariant under operator negation. -/
theorem hasClosedFiniteCoker_neg_iff (A : X →L[ℂ] X) :
    (-A).HasClosedFiniteCoker ↔ A.HasClosedFiniteCoker := by
  rw [hasClosedFiniteCoker_iff, hasClosedFiniteCoker_iff, isStrictMap_neg_iff, range_neg_eq]

/-- The extended Fredholm index is invariant under operator negation. -/
theorem extendedIndex_neg (A : X →L[ℂ] X) : (-A).extendedIndex = A.extendedIndex := by
  classical
  have hker_eq := ker_neg_eq A
  have hran_eq := range_neg_eq A
  have hk_iff : FiniteDimensional ℂ (-A).ker ↔ FiniteDimensional ℂ A.ker := by rw [hker_eq]
  have hc_iff : (-A).range.CoFG ↔ A.range.CoFG := by rw [hran_eq]
  by_cases hk : FiniteDimensional ℂ A.ker <;> by_cases hc : A.range.CoFG
  · rw [extendedIndex_of_finite_ker_coker (hk_iff.mpr hk) (hc_iff.mpr hc),
      extendedIndex_of_finite_ker_coker hk hc]
    congr 2
    rw [index_eq_finrank_sub, index_eq_finrank_sub, hker_eq, hran_eq]
  · rw [(extendedIndex_eq_bot_iff _).mpr ⟨hk_iff.mpr hk, mt hc_iff.mp hc⟩,
      (extendedIndex_eq_bot_iff _).mpr ⟨hk, hc⟩]
  · rw [(extendedIndex_eq_top_iff _).mpr ⟨mt hk_iff.mp hk, hc_iff.mpr hc⟩,
      (extendedIndex_eq_top_iff _).mpr ⟨hk, hc⟩]
  · rw [extendedIndex_def, extendedIndex_def, hk_iff, hc_iff]
    simp [hk, hc]

end SignSymmetry

/-! ### 2. Finite-Descent SVEP Characterization, Resolvent Poles, and Errata
(`main.tex:424-430, 664`, Lemma 2.3) -/

section Lemma2_3

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Unconditional equivalence `(i) ↔ (ii)`: on a complex Banach space, if `T - z₀ • id` has finite
descent, then `T` has SVEP at `z₀` if and only if `T - z₀ • id` has finite ascent. -/
theorem lemma2_3_i_iff_ii [CompleteSpace X] {T : X →L[ℂ] X} {z₀ : ℂ}
    (hdsc : HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap) :
    T.HasSVEPAt z₀ ↔ HasFiniteAscent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap :=
  HasFiniteDescent.hasSVEPAt_iff_hasFiniteAscent hdsc

/-- Unconditional equivalence `(i) ↔ (ii)` in `z₀ • id - T` form. -/
theorem lemma2_3_i_iff_ii_smul_sub [CompleteSpace X] {T : X →L[ℂ] X} {z₀ : ℂ}
    (hdsc : HasFiniteDescent (z₀ • ContinuousLinearMap.id ℂ X - T).toLinearMap) :
    T.HasSVEPAt z₀ ↔ HasFiniteAscent (z₀ • ContinuousLinearMap.id ℂ X - T).toLinearMap := by
  rw [hasFiniteDescent_smul_id_sub_iff] at hdsc
  rw [hasFiniteAscent_smul_id_sub_iff]
  exact lemma2_3_i_iff_ii hdsc

/-- On a complex Banach space, SVEP at `z₀` together with finite descent of `T - z₀ • id` yields
Drazin invertibility of `T - z₀ • id`. -/
theorem isDrazinInvertible_of_hasSVEPAt_of_hasFiniteDescent [CompleteSpace X]
    {T : X →L[ℂ] X} {z₀ : ℂ} (hsvep : T.HasSVEPAt z₀)
    (hdsc : HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap) :
    IsDrazinInvertible (T - z₀ • ContinuousLinearMap.id ℂ X) :=
  isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨(lemma2_3_i_iff_ii hdsc).mp hsvep, hdsc⟩

/-- Four-way equivalence for a spectral point `z₀ ∈ spec T` when `T - z₀ • id` has finite descent
on a complex Banach space:
(i) `T` has SVEP at `z₀`,
(ii) `T - z₀ • id` has finite ascent,
(iii) the resolvent `μ ↦ Ring.inverse (μ • id - T)` is meromorphic at `z₀` of negative order,
(iv) `z₀` is an isolated point of `spec T` (`¬ AccPt z₀ (𝓟 (spec T))`). -/
theorem lemma2_3_tfae [CompleteSpace X] {T : X →L[ℂ] X} {z₀ : ℂ}
    (hz : z₀ ∈ spec T)
    (hdsc : HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap) :
    [ T.HasSVEPAt z₀,
      HasFiniteAscent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap,
      MeromorphicAt (fun μ : ℂ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ X - T)) z₀ ∧
        meromorphicOrderAt (fun μ : ℂ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ X - T)) z₀ < 0,
      ¬ AccPt z₀ (𝓟 (spec T)) ].TFAE := by
  rw [spec_eq_spectrum] at hz ⊢
  exact HasFiniteDescent.hasSVEPAt_tfae hz hdsc

/-- Isolated-spectrum reformulation of `(i) ↔ (iv)` for `z₀ ∈ spec T` under finite descent. -/
theorem lemma2_3_hasSVEPAt_iff_isolated [CompleteSpace X] {T : X →L[ℂ] X} {z₀ : ℂ}
    (hz : z₀ ∈ spec T)
    (hdsc : HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap) :
    T.HasSVEPAt z₀ ↔ z₀ ∈ spec T ∧ ¬ AccPt z₀ (𝓟 (spec T)) := by
  have h14 := (lemma2_3_tfae hz hdsc).out 1 4
  exact ⟨fun h ↦ ⟨hz, h14.mp h⟩, fun ⟨_, hacc⟩ ↦ h14.mpr hacc⟩

/-- Counterexample showing that `z₀ ∈ spec T` is indispensable for `(i)–(ii) → (iii)–(iv)`:
for `T = 0` on `ℓ²(ℕ, ℂ)` and `z₀ = 1`, `T - 1 • id` has finite descent and finite ascent and `T`
has SVEP at `1`, yet `1 ∉ spec T` and the resolvent `μ ↦ Ring.inverse (μ • id - T)` is analytic
(hence does not have negative meromorphic order) at `1`. -/
theorem lemma2_3_erratum_counterexample :
    let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 0
    HasFiniteDescent
        (T - (1 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap ∧
      T.HasSVEPAt (1 : ℂ) ∧
      HasFiniteAscent
        (T - (1 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap ∧
      (1 : ℂ) ∉ spec T ∧
      ¬ (meromorphicOrderAt
        (fun μ : ℂ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - T))
        (1 : ℂ) < 0) := by
  dsimp only
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let T : H →L[ℂ] H := 0
  have hunit : IsUnit (T - (1 : ℂ) • ContinuousLinearMap.id ℂ H) := by
    have heq : T - (1 : ℂ) • ContinuousLinearMap.id ℂ H = -(1 : H →L[ℂ] H) := by
      simp [T, ContinuousLinearMap.one_def]
    rw [heq]
    exact (isUnit_one : IsUnit (1 : H →L[ℂ] H)).neg
  have hnot_spec : (1 : ℂ) ∉ spec T := by
    rw [mem_spec_iff, not_not]
    exact hunit
  have hsvep : T.HasSVEPAt (1 : ℂ) := by
    refine hasSVEPAt_of_notMem_spectrum ?_
    rwa [← spec_eq_spectrum]
  have hdsc : HasFiniteDescent (T - (1 : ℂ) • ContinuousLinearMap.id ℂ H).toLinearMap :=
    .of_surjective ((isUnit_iff_bijective.mp hunit).2)
  have hasc : HasFiniteAscent (T - (1 : ℂ) • ContinuousLinearMap.id ℂ H).toLinearMap :=
    (lemma2_3_i_iff_ii hdsc).mp hsvep
  have han : AnalyticAt ℂ
      (fun μ : ℂ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ H - T)) (1 : ℂ) := by
    have heq : (fun μ : ℂ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ H - T)) =ᶠ[𝓝 (1 : ℂ)]
        (fun μ : ℂ ↦ μ⁻¹ • ContinuousLinearMap.id ℂ H) := by
      filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with μ hμ
      let u : (H →L[ℂ] H)ˣ :=
        { val := μ • ContinuousLinearMap.id ℂ H
          inv := μ⁻¹ • ContinuousLinearMap.id ℂ H
          val_inv := ContinuousLinearMap.ext fun x ↦ by
            simp only [ContinuousLinearMap.mul_def, comp_apply, smul_apply,
              ContinuousLinearMap.one_def, id_apply, smul_smul]
            rw [mul_inv_cancel₀ hμ, one_smul]
          inv_val := ContinuousLinearMap.ext fun x ↦ by
            simp only [ContinuousLinearMap.mul_def, comp_apply, smul_apply,
              ContinuousLinearMap.one_def, id_apply, smul_smul]
            rw [inv_mul_cancel₀ hμ, one_smul] }
      simpa [T, u] using Ring.inverse_unit u
    exact ((analyticAt_id.inv one_ne_zero).smul analyticAt_const).congr heq.symm
  have hord_nonneg : 0 ≤ meromorphicOrderAt
      (fun μ : ℂ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ H - T)) (1 : ℂ) :=
    han.meromorphicOrderAt_nonneg
  exact ⟨hdsc, hsvep, hasc, hnot_spec, not_lt_of_ge hord_nonneg⟩

/-- For the unilateral left shift `L = lpLeftShift ℂ ℂ` on `ℓ²(ℕ, ℂ)`, `1 ∈ svepSet L` whereas
`1 ∉ interior (spec L)`, refuting the claim `svepSet T ⊆ interior (spec T)` in general. -/
theorem svepSet_lpLeftShift_mem_boundary :
    (1 : ℂ) ∈ svepSet (InnerProductSpace.lpLeftShift ℂ ℂ) ∧
      (1 : ℂ) ∉ interior (spec (InnerProductSpace.lpLeftShift ℂ ℂ)) := by
  let L := InnerProductSpace.lpLeftShift ℂ ℂ
  have hmem_svep : (1 : ℂ) ∈ svepSet L := by
    rw [svepSet_def]
    have hclos : closure (Metric.ball (0 : ℂ) 1) ⊆ L.svepDefectSet :=
      L.isClosed_svepDefectSet.closure_subset_iff.mpr lpLeftShift_nonSVEP_witness.2.1
    rw [closure_ball (0 : ℂ) one_ne_zero] at hclos
    exact hclos (by simp [Metric.mem_closedBall])
  have hnot_int : (1 : ℂ) ∉ interior (spec L) := by
    have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
      ⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
        have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h
        simp at h0⟩
    have hsub_closed : spec L ⊆ Metric.closedBall (0 : ℂ) 1 := by
      rw [spec_eq_spectrum]
      exact (spectrum.subset_closedBall_norm L).trans
        (Metric.closedBall_subset_closedBall InnerProductSpace.opNorm_lpLeftShift_le)
    intro hint
    have hball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← interior_closedBall (0 : ℂ) one_ne_zero]
      exact interior_mono hsub_closed hint
    simp [Metric.mem_ball] at hball
  exact ⟨hmem_svep, hnot_int⟩

/-- The inclusion `svepSet T ⊆ interior (spec T)` fails for `T = lpLeftShift ℂ ℂ`. -/
theorem not_svepSet_lpLeftShift_subset_interior_spec :
    ¬ (svepSet (InnerProductSpace.lpLeftShift ℂ ℂ) ⊆
      interior (spec (InnerProductSpace.lpLeftShift ℂ ℂ))) :=
  fun hsub ↦ svepSet_lpLeftShift_mem_boundary.2 (hsub svepSet_lpLeftShift_mem_boundary.1)

end Lemma2_3

/-! ### 3. Semi-Fredholm Index Bounds Under SVEP (`main.tex:632-637`, Lemma 2.9) -/

section Lemma2_9

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If `T - z₀ • id` is upper or lower semi-Fredholm and `T` has SVEP at `z₀` on a complex Banach
space, then `(T - z₀ • id).extendedIndex ≤ 0`. -/
theorem lemma2_9_i_sub {T : X →L[ℂ] X} {z₀ : ℂ}
    (hsf : (T - z₀ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm ∨
      (T - z₀ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker)
    (hsvep : T.HasSVEPAt z₀) :
    (T - z₀ • ContinuousLinearMap.id ℂ X).extendedIndex ≤ 0 := by
  rcases hsf with hu | hc
  · exact hu.extendedIndex_le_zero_of_hasSVEPAt hsvep
  · exact hc.extendedIndex_le_zero_of_hasSVEPAt hsvep

/-- If `z₀ • id - T` is upper or lower semi-Fredholm and `T` has SVEP at `z₀` on a complex Banach
space, then `(z₀ • id - T).extendedIndex ≤ 0`. -/
theorem lemma2_9_i {T : X →L[ℂ] X} {z₀ : ℂ}
    (hsf : (z₀ • ContinuousLinearMap.id ℂ X - T).IsUpperSemiFredholm ∨
      (z₀ • ContinuousLinearMap.id ℂ X - T).HasClosedFiniteCoker)
    (hsvep : T.HasSVEPAt z₀) :
    (z₀ • ContinuousLinearMap.id ℂ X - T).extendedIndex ≤ 0 := by
  rw [← neg_sub, isUpperSemiFredholm_neg_iff, hasClosedFiniteCoker_neg_iff] at hsf
  rw [← neg_sub, extendedIndex_neg]
  exact lemma2_9_i_sub hsf hsvep

/-- If `T - z₀ • id` is upper or lower semi-Fredholm and the Banach transpose `precomp ℂ T` has
SVEP at `z₀` on a complex Banach space, then `0 ≤ (T - z₀ • id).extendedIndex`. -/
theorem lemma2_9_ii_sub {T : X →L[ℂ] X} {z₀ : ℂ}
    (hsf : (T - z₀ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm ∨
      (T - z₀ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker)
    (hsvep : (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt z₀) :
    0 ≤ (T - z₀ • ContinuousLinearMap.id ℂ X).extendedIndex := by
  rcases hsf with hu | hc
  · exact hu.zero_le_extendedIndex_of_hasSVEPAt_precomp hsvep
  · exact hc.zero_le_extendedIndex_of_hasSVEPAt_precomp hsvep

/-- If `z₀ • id - T` is upper or lower semi-Fredholm and the Banach transpose `precomp ℂ T` has
SVEP at `z₀` on a complex Banach space, then `0 ≤ (z₀ • id - T).extendedIndex`. -/
theorem lemma2_9_ii {T : X →L[ℂ] X} {z₀ : ℂ}
    (hsf : (z₀ • ContinuousLinearMap.id ℂ X - T).IsUpperSemiFredholm ∨
      (z₀ • ContinuousLinearMap.id ℂ X - T).HasClosedFiniteCoker)
    (hsvep : (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt z₀) :
    0 ≤ (z₀ • ContinuousLinearMap.id ℂ X - T).extendedIndex := by
  rw [← neg_sub, isUpperSemiFredholm_neg_iff, hasClosedFiniteCoker_neg_iff] at hsf
  rw [← neg_sub, extendedIndex_neg]
  exact lemma2_9_ii_sub hsf hsvep

/-- If `T - z₀ • id` is upper semi-Fredholm and `T` has SVEP at `z₀`, then `T - z₀ • id` is upper
semi-Weyl. -/
theorem isUpperSemiWeyl_of_isUpperSemiFredholm_of_hasSVEPAt {T : X →L[ℂ] X} {z₀ : ℂ}
    (hu : (T - z₀ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm) (hsvep : T.HasSVEPAt z₀) :
    IsUpperSemiWeyl (T - z₀ • ContinuousLinearMap.id ℂ X) :=
  isUpperSemiWeyl_iff.mpr ⟨hu, hu.extendedIndex_le_zero_of_hasSVEPAt hsvep⟩

/-- If `T - z₀ • id` has closed finite-codimension range and `precomp ℂ T` has SVEP at `z₀`, then
`T - z₀ • id` is lower semi-Weyl. -/
theorem isLowerSemiWeyl_of_hasClosedFiniteCoker_of_hasSVEPAt_precomp {T : X →L[ℂ] X} {z₀ : ℂ}
    (hc : (T - z₀ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker)
    (hsvep : (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt z₀) :
    IsLowerSemiWeyl (T - z₀ • ContinuousLinearMap.id ℂ X) :=
  isLowerSemiWeyl_iff.mpr ⟨hc, hc.zero_le_extendedIndex_of_hasSVEPAt_precomp hsvep⟩

/-- If `T - z₀ • id` is semi-Fredholm and both `T` and `precomp ℂ T` have SVEP at `z₀`, then
`T - z₀ • id` is Weyl. -/
theorem isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp {T : X →L[ℂ] X} {z₀ : ℂ}
    (hsf : (T - z₀ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm ∨
      (T - z₀ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker)
    (hsvep : T.HasSVEPAt z₀)
    (hsvep' : (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt z₀) :
    (T - z₀ • ContinuousLinearMap.id ℂ X).IsWeyl := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ X
  have heq : A.extendedIndex = 0 :=
    le_antisymm (lemma2_9_i_sub hsf hsvep) (lemma2_9_ii_sub hsf hsvep')
  have hfred : A.IsFredholm := by
    rw [isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker]
    rcases hsf with hu | hc
    · refine ⟨hu, .of_cofg_range A ?_⟩
      by_contra hnot_coker
      have hbot := (extendedIndex_eq_bot_iff A).mpr ⟨hu.finite_ker, hnot_coker⟩
      rw [heq] at hbot
      exact EReal.zero_ne_bot hbot
    · refine ⟨.of_isClosed_range_of_finite_ker A hc.isClosed_range ?_, hc⟩
      by_contra hnot_ker
      have htop := (extendedIndex_eq_top_iff A).mpr ⟨hnot_ker, hc.finite_coker⟩
      rw [heq] at htop
      exact EReal.zero_ne_top htop
  rw [extendedIndex_of_isFredholm hfred] at heq
  exact isWeyl_iff.mpr ⟨hfred, by exact_mod_cast heq⟩

end Lemma2_9

/-! ### 4. Drazin Invertibility from Non-Eigenvalue Density (`main.tex:639-642`, Lemma 2.10) -/

section Lemma2_10

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma disjoint_ker_analyticCore_of_nhds_not_hasEigenvalue {T : X →L[ℂ] X} {z₀ : ℂ}
    (heig : ∀ U ∈ 𝓝 z₀, ∃ μ ∈ U, ¬ HasEigenvalue T.toLinearMap μ) :
    Disjoint (T - z₀ • ContinuousLinearMap.id ℂ X).ker
      (T - z₀ • ContinuousLinearMap.id ℂ X).analyticCore := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ X
  rw [Submodule.disjoint_def]
  intro x hxker hxcore
  rw [LinearMap.mem_ker] at hxker
  by_contra hx_ne
  obtain ⟨u, c, hc, hu0, huA, hub⟩ := mem_analyticCore_iff.mp hxcore
  set δ : ℝ := (2 * c)⁻¹
  have hδ : 0 < δ := by positivity
  let f : ℂ → X := fun μ ↦ ∑' n : ℕ, (μ - z₀) ^ n • u n
  have hmul_lt (μ : ℂ) (hμ : μ ∈ Metric.ball z₀ δ) : ‖μ - z₀‖ * c < 2⁻¹ := by
    have hnorm : ‖μ - z₀‖ < (2 * c)⁻¹ := dist_eq_norm μ z₀ ▸ Metric.mem_ball.mp hμ
    calc ‖μ - z₀‖ * c < (2 * c)⁻¹ * c := mul_lt_mul_of_pos_right hnorm hc
      _ = 2⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hbd (μ : ℂ) (hμ : μ ∈ Metric.ball z₀ δ) (n : ℕ) :
      ‖(μ - z₀) ^ n • u n‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖x‖ := by
    rw [norm_smul, norm_pow]
    calc ‖μ - z₀‖ ^ n * ‖u n‖ ≤ ‖μ - z₀‖ ^ n * (c ^ n * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hub n) (by positivity)
      _ = (‖μ - z₀‖ * c) ^ n * ‖x‖ := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ)⁻¹ ^ n * ‖x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hmul_lt μ hμ).le n)
            (norm_nonneg _)
  have hsum_geom : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * ‖x‖ :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right ‖x‖
  have hsumm (μ : ℂ) (hμ : μ ∈ Metric.ball z₀ δ) :
      Summable fun n : ℕ ↦ (μ - z₀) ^ n • u n :=
    Summable.of_norm_bounded hsum_geom (hbd μ hμ)
  have hf_cont : ContinuousOn f (Metric.ball z₀ δ) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsum_geom (fun n μ hμ ↦ hbd μ hμ n)
  have hf_at : ContinuousAt f z₀ :=
    hf_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hfz₀ : f z₀ = x := by
    dsimp [f]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simpa only [sub_self, pow_zero, one_smul] using hu0
  have hfker (μ : ℂ) (hμ : μ ∈ Metric.ball z₀ δ) :
      (T - μ • ContinuousLinearMap.id ℂ X) (f μ) = 0 := by
    have hs := hsumm μ hμ
    have hTμ : T - μ • ContinuousLinearMap.id ℂ X =
        A - (μ - z₀) • ContinuousLinearMap.id ℂ X := by ext y; simp [A, sub_smul]
    have hAs : Summable fun n : ℕ ↦ A ((μ - z₀) ^ n • u n) := hs.map A A.continuous
    have hsm : (μ - z₀) • f μ = ∑' n : ℕ, (μ - z₀) ^ (n + 1) • u n := by
      have h1 := ((μ - z₀) • ContinuousLinearMap.id ℂ X).map_tsum hs
      simp only [smul_apply, id_apply] at h1
      rw [h1]
      exact tsum_congr fun n ↦ by rw [smul_smul, pow_succ']
    have hterm : (∑' n : ℕ, A ((μ - z₀) ^ (n + 1) • u (n + 1))) =
        ∑' n : ℕ, (μ - z₀) ^ (n + 1) • u n :=
      tsum_congr fun n ↦ by rw [map_smul, huA n]
    rw [hTμ, sub_apply, smul_apply, id_apply, A.map_tsum hs, hAs.tsum_eq_zero_add,
      pow_zero, one_smul, hu0, show A x = 0 from hxker, zero_add, hterm, hsm, sub_self]
  let U : Set ℂ := Metric.ball z₀ δ ∩ {μ : ℂ | f μ ≠ 0}
  have hU : U ∈ 𝓝 z₀ := Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (hf_at.eventually_ne (hfz₀.symm ▸ hx_ne))
  obtain ⟨μ, ⟨hμ_ball, hμ_ne⟩, hμ_not_eig⟩ := heig U hU
  refine hμ_not_eig (hasEigenvalue_of_hasEigenvector ⟨?_, hμ_ne⟩)
  rw [mem_eigenspace_iff]
  have h0 := hfker μ hμ_ball
  rw [sub_apply, smul_apply, id_apply, sub_eq_zero] at h0
  exact h0

private lemma hasFiniteAscent_of_hasFiniteDescent_of_disjoint_analyticCore {A : X →L[ℂ] X}
    (hdsc : HasFiniteDescent A.toLinearMap) (hdisj : Disjoint A.ker A.analyticCore) :
    HasFiniteAscent A.toLinearMap := by
  obtain ⟨d, hd⟩ := hdsc
  let K : Submodule ℂ X := LinearMap.ker (A ^ d).toLinearMap
  have hK_closed : IsClosed (K : Set X) := (A ^ d).isClosed_ker
  have : CompleteSpace (X ⧸ K) := inferInstance
  have hK_inv : K ≤ (K.mkQL.comp A).ker := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    change Submodule.Quotient.mk (A x) = 0
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    change (A ^ d) (A x) = 0
    change (A ^ d) x = 0 at hx
    rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ, pow_succ',
      ContinuousLinearMap.mul_def, comp_apply, hx, map_zero]
  let φ : (X ⧸ K) →L[ℂ] (X ⧸ K) := K.liftQL (K.mkQL.comp A) hK_inv
  let J : (X ⧸ K) →L[ℂ] X := K.liftQL (A ^ d) le_rfl
  have hJ_inj : Function.Injective J := fun q₁ q₂ hq ↦ by
    rw [← sub_eq_zero, ← map_sub] at hq
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q₁ - q₂)
    rw [← sub_eq_zero, ← hx] at hq ⊢
    rw [Submodule.Quotient.mk_eq_zero]
    rwa [sub_zero] at hq
  have hAJ : A.comp J = J.comp φ := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change A ((A ^ d) x) = (A ^ d) (A x)
    rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ', pow_succ,
      ContinuousLinearMap.mul_def, comp_apply]
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v, hv⟩ : (A.toLinearMap ^ d) u ∈ LinearMap.range (A.toLinearMap ^ (d + 1)) :=
      hd ▸ ⟨u, rfl⟩
    rw [← toLinearMap_pow, ← toLinearMap_pow] at hv
    refine ⟨K.mkQ v, ?_⟩
    change Submodule.Quotient.mk (A v) = Submodule.Quotient.mk u
    rw [Submodule.Quotient.eq, LinearMap.mem_ker]
    change (A ^ d) (A v - u) = 0
    rwa [map_sub, sub_eq_zero, ← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
  obtain ⟨C, hC, hpre⟩ := φ.exists_preimage_norm_le hφ_surj
  have hφ_ker : φ.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w₀ hw₀
    rw [LinearMap.mem_ker] at hw₀
    choose next hnext_eq hnext_norm using hpre
    let w : ℕ → X ⧸ K := Nat.rec w₀ (fun _ prev ↦ next prev)
    have hw_norm (n : ℕ) : ‖w n‖ ≤ C ^ n * ‖w₀‖ := by
      induction n with
      | zero => simp [w]
      | succ n ih =>
        calc ‖w (n + 1)‖ ≤ C * ‖w n‖ := hnext_norm (w n)
          _ ≤ C * (C ^ n * ‖w₀‖) := mul_le_mul_of_nonneg_left ih hC.le
          _ = C ^ (n + 1) * ‖w₀‖ := by rw [pow_succ', mul_assoc]
    have hJw_core : J w₀ ∈ A.analyticCore := by
      refine mem_analyticCore_iff_exists_const.mpr
        ⟨fun n ↦ J (w n), ‖J‖ * ‖w₀‖, C, by positivity, hC, rfl, fun n ↦ ?_, fun n ↦ ?_⟩
      · have h1 := DFunLike.congr_fun hAJ (w (n + 1))
        simp only [ContinuousLinearMap.comp_apply] at h1
        rw [h1, hnext_eq (w n)]
      · calc ‖J (w n)‖ ≤ ‖J‖ * ‖w n‖ := J.le_opNorm _
          _ ≤ ‖J‖ * (C ^ n * ‖w₀‖) := mul_le_mul_of_nonneg_left (hw_norm n) (opNorm_nonneg J)
          _ = (‖J‖ * ‖w₀‖) * C ^ n := by ring
    have hJw_ker : J w₀ ∈ A.ker := by
      rw [LinearMap.mem_ker]
      change A (J w₀) = 0
      have h1 := DFunLike.congr_fun hAJ w₀
      simp only [ContinuousLinearMap.comp_apply] at h1
      change φ w₀ = 0 at hw₀
      rw [h1, hw₀, map_zero]
    exact hJ_inj
      ((Submodule.disjoint_def.mp hdisj (J w₀) hJw_ker hJw_core).trans (map_zero J).symm)
  refine ⟨d, le_antisymm (LinearMap.ker_pow_le_succ A.toLinearMap d) fun x hx ↦ ?_⟩
  rw [LinearMap.mem_ker, ← toLinearMap_pow] at hx ⊢
  change (A ^ d) x = 0
  change (A ^ (d + 1)) x = 0 at hx
  have hmkQ : φ (K.mkQ x) = 0 := by
    change Submodule.Quotient.mk (A x) = 0
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    change (A ^ d) (A x) = 0
    rwa [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
  have hxk : K.mkQ x = 0 := LinearMap.ker_eq_bot.mp hφ_ker (hmkQ.trans (map_zero φ).symm)
  change Submodule.Quotient.mk x = 0 at hxk
  rwa [Submodule.Quotient.mk_eq_zero] at hxk

/-- If every neighborhood of `z₀` contains a point that is not an eigenvalue of `T` and
`T - z₀ • id` has finite descent on a complex Banach space, then `T - z₀ • id` is Drazin
invertible. -/
theorem lemma2_10_sub {T : X →L[ℂ] X} {z₀ : ℂ}
    (heig : ∀ U ∈ 𝓝 z₀, ∃ μ ∈ U, ¬ HasEigenvalue T.toLinearMap μ)
    (hdsc : HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap) :
    IsDrazinInvertible (T - z₀ • ContinuousLinearMap.id ℂ X) :=
  isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨hasFiniteAscent_of_hasFiniteDescent_of_disjoint_analyticCore hdsc
      (disjoint_ker_analyticCore_of_nhds_not_hasEigenvalue heig), hdsc⟩

/-- If every neighborhood of `z₀` contains a point that is not an eigenvalue of `T` and
`z₀ • id - T` has finite descent on a complex Banach space, then `z₀ • id - T` is Drazin
invertible. -/
theorem lemma2_10 {T : X →L[ℂ] X} {z₀ : ℂ}
    (heig : ∀ U ∈ 𝓝 z₀, ∃ μ ∈ U, ¬ HasEigenvalue T.toLinearMap μ)
    (hdsc : HasFiniteDescent (z₀ • ContinuousLinearMap.id ℂ X - T).toLinearMap) :
    IsDrazinInvertible (z₀ • ContinuousLinearMap.id ℂ X - T) := by
  rw [hasFiniteDescent_smul_id_sub_iff] at hdsc
  rw [isDrazinInvertible_smul_id_sub_iff]
  exact lemma2_10_sub heig hdsc

/-- Under the hypotheses of non-eigenvalue density near `z₀` and finite descent of `T - z₀ • id`,
`T` has SVEP at `z₀`. -/
theorem hasSVEPAt_of_nhds_not_hasEigenvalue_of_hasFiniteDescent {T : X →L[ℂ] X} {z₀ : ℂ}
    (heig : ∀ U ∈ 𝓝 z₀, ∃ μ ∈ U, ¬ HasEigenvalue T.toLinearMap μ)
    (hdsc : HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ X).toLinearMap) :
    T.HasSVEPAt z₀ :=
  hasSVEPAt_of_isDrazinInvertible (lemma2_10_sub heig hdsc)

end Lemma2_10

/-! ### 5. SVEP Defect Set Inclusions and Upper-Triangular Block Propagation -/

section BlockPropagation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The SVEP defect set `svepSet T` is closed in `ℂ`. -/
theorem isClosed_svepSet (T : X →L[ℂ] X) : IsClosed (svepSet T) := by
  rw [svepSet_def]
  exact T.isClosed_svepDefectSet

/-- On a complex Banach space, the SVEP defect set is contained in the Drazin spectrum:
`svepSet T ⊆ drazinSpec T`. -/
theorem svepSet_subset_drazinSpec [CompleteSpace X] (T : X →L[ℂ] X) :
    svepSet T ⊆ drazinSpec T := by
  rw [svepSet_def, drazinSpec_eq_drazinSpectrum]
  exact T.svepDefectSet_subset_drazinSpectrum

/-- On a complex Banach space, the SVEP defect set is contained in the spectrum:
`svepSet T ⊆ spec T`. -/
theorem svepSet_subset_spec [CompleteSpace X] (T : X →L[ℂ] X) :
    svepSet T ⊆ spec T :=
  (svepSet_subset_drazinSpec T).trans
    ((drazinSpec_subset_browderSpec T).trans (browderSpec_subset_spec T))

/-- Local SVEP propagates from the diagonal entries `A` and `B` to any upper-triangular block
operator `upperTriangularBlock A B C`. -/
theorem hasSVEPAt_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    {z₀ : ℂ} (hA : A.HasSVEPAt z₀) (hB : B.HasSVEPAt z₀) :
    (upperTriangularBlock A B C).HasSVEPAt z₀ := by
  obtain ⟨rA, hrA, hA_ball⟩ := hasSVEPAt_iff.mp hA
  obtain ⟨rB, hrB, hB_ball⟩ := hasSVEPAt_iff.mp hB
  refine hasSVEPAt_iff.mpr ⟨min rA rB, lt_min hrA hrB, fun V hV hVsub f hf hker μ hμ ↦ ?_⟩
  let f₁ : ℂ → X := fun ν ↦ (f ν).1
  let f₂ : ℂ → Y := fun ν ↦ (f ν).2
  have hf₁_an : AnalyticOnNhd ℂ f₁ V :=
    fun ν hν ↦ ((ContinuousLinearMap.fst ℂ X Y).analyticAt _).comp (hf ν hν)
  have hf₂_an : AnalyticOnNhd ℂ f₂ V :=
    fun ν hν ↦ ((ContinuousLinearMap.snd ℂ X Y).analyticAt _).comp (hf ν hν)
  have hf₂_ker : ∀ ν ∈ V, (B - ν • ContinuousLinearMap.id ℂ Y) (f₂ ν) = 0 := fun ν hν ↦ by
    have h0 := hker ν hν
    rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_apply] at h0
    exact congrArg Prod.snd h0
  have hf₂_zero : ∀ ν ∈ V, f₂ ν = 0 :=
    hB_ball V hV (hVsub.trans (Metric.ball_subset_ball (min_le_right _ _))) f₂ hf₂_an hf₂_ker
  have hf₁_ker : ∀ ν ∈ V, (A - ν • ContinuousLinearMap.id ℂ X) (f₁ ν) = 0 := fun ν hν ↦ by
    have hk := hker ν hν
    rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_apply] at hk
    have h0 : (A - ν • ContinuousLinearMap.id ℂ X) (f₁ ν) + C (f₂ ν) = 0 :=
      congrArg Prod.fst hk
    rw [hf₂_zero ν hν, map_zero, add_zero] at h0
    exact h0
  have hf₁_zero : ∀ ν ∈ V, f₁ ν = 0 :=
    hA_ball V hV (hVsub.trans (Metric.ball_subset_ball (min_le_left _ _))) f₁ hf₁_an hf₁_ker
  exact Prod.ext (hf₁_zero μ hμ) (hf₂_zero μ hμ)

/-- Global SVEP propagates from `A` and `B` to `upperTriangularBlock A B C`. -/
theorem hasSVEP_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X)
    (hA : A.HasSVEP) (hB : B.HasSVEP) :
    (upperTriangularBlock A B C).HasSVEP :=
  hasSVEP_iff.mpr fun z₀ ↦ hasSVEPAt_upperTriangularBlock (hasSVEP_iff.mp hA z₀)
    (hasSVEP_iff.mp hB z₀)

/-- Inclusion of SVEP defect sets for an upper-triangular block operator:
`svepSet (upperTriangularBlock A B C) ⊆ svepSet A ∪ svepSet B`. -/
theorem svepSet_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    svepSet (upperTriangularBlock A B C) ⊆ svepSet A ∪ svepSet B := by
  intro z₀ hz₀
  rw [mem_svepSet_iff] at hz₀
  rw [Set.mem_union, mem_svepSet_iff, mem_svepSet_iff]
  by_contra! h
  exact hz₀ (hasSVEPAt_upperTriangularBlock h.1 h.2)

/-- Local SVEP of the Banach transpose propagates from `precomp ℂ A` and `precomp ℂ B` to
`precomp ℂ (upperTriangularBlock A B C)`. -/
theorem hasSVEPAt_precomp_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    {z₀ : ℂ}
    (hA : (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt z₀)
    (hB : (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).HasSVEPAt z₀) :
    (precomp ℂ (upperTriangularBlock A B C) :
        StrongDual ℂ (X × Y) →L[ℂ] StrongDual ℂ (X × Y)).HasSVEPAt z₀ := by
  rw [← hasSVEPAt_conjContinuousAlgEquiv_iff (prodSwapDualEquiv X Y),
    conj_precomp_upperTriangularBlock]
  exact hasSVEPAt_upperTriangularBlock hB hA

/-- Global SVEP of the Banach transpose propagates from `precomp ℂ A` and `precomp ℂ B` to
`precomp ℂ (upperTriangularBlock A B C)`. -/
theorem hasSVEP_precomp_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X)
    (hA : (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEP)
    (hB : (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).HasSVEP) :
    (precomp ℂ (upperTriangularBlock A B C) :
        StrongDual ℂ (X × Y) →L[ℂ] StrongDual ℂ (X × Y)).HasSVEP :=
  hasSVEP_iff.mpr fun z₀ ↦ hasSVEPAt_precomp_upperTriangularBlock (hasSVEP_iff.mp hA z₀)
    (hasSVEP_iff.mp hB z₀)

/-- Inclusion of SVEP defect sets for the Banach transpose of an upper-triangular block operator:
`svepSet (precomp ℂ M_C) ⊆ svepSet (precomp ℂ A) ∪ svepSet (precomp ℂ B)`. -/
theorem svepSet_precomp_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    svepSet (precomp ℂ (upperTriangularBlock A B C) :
        StrongDual ℂ (X × Y) →L[ℂ] StrongDual ℂ (X × Y)) ⊆
      svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) := by
  intro z₀ hz₀
  rw [mem_svepSet_iff] at hz₀
  rw [Set.mem_union, mem_svepSet_iff, mem_svepSet_iff]
  by_contra! h
  exact hz₀ (hasSVEPAt_precomp_upperTriangularBlock h.1 h.2)

end BlockPropagation

end

end Papers.arxiv_0906_5055
