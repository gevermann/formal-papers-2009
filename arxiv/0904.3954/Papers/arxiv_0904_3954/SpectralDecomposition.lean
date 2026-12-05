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

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Papers.arxiv_0904_3954.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

/-!
# Spectral Measures Under Gudder's Logic Order (Lemmas 1.3, 2.1, and 2.2)

This module relates the real spectral projection-valued measure
`ContinuousLinearMap.realSpectralPVM` of a bounded self-adjoint observable `A ∈ S(H)` to its null
and range projections (Lemma 1.3), constructs the truncated identity symbol `truncIdSymbol` for
spectral representations on `[-M, M]`, proves Lemma 2.1 (the piecewise formula for `P^A(Δ)` in
terms of `P^F` and `P_A` when `A ≼ F`), establishes Gudder's (2006) spectral characterization
`A ≼ B ↔ ∀ Δ ∉ 0, P^A(Δ) ≤ P^B(Δ)`, and proves Lemma 2.2 (`P^A(Δ₁) * P^B(Δ₂) = 0` for
disjoint Borel sets `Δ₁, Δ₂` avoiding `0` when `A, B ≼ F`).

## Main declarations

- Truncated identity Borel symbol and spectral representation: `truncIdSymbol`,
  `truncIdSymbol_apply`, `integral_truncIdSymbol_realSpectralPVM`,
  `eq_realSpectralPVM_of_integral_resolvent_neg_I`.
- Lemma 1.3 spectral identities: `realSpectralPVM_singleton_zero`,
  `realSpectralPVM_compl_singleton_zero`.
- Lemma 2.1 (spectral measure of a logic lower bound): `restrictedPVM`,
  `restrictedPVM_eq_realSpectralPVM`, `realSpectralPVM_proj_of_logicLE`,
  `realSpectralPVM_proj_of_notMem_zero_of_logicLE`, `realSpectralPVM_proj_of_mem_zero_of_logicLE`.
- Gudder's spectral order characterization and Lemma 2.2:
  `logicLE_iff_forall_realSpectralPVM_proj_le`,
  `realSpectralPVM_proj_mul_eq_zero_of_logicLE`.

## Source correspondence

Corresponds to Sections 1–2 of Liu Weihua and Wu Junde, "On supremum of bounded quantum
observable", `arXiv:0904.3954v1` (`main.tex`, lines 68–70 and
103–157):
- Gudder's spectral characterization of `≼` (lines 68–70):
  `logicLE_iff_forall_realSpectralPVM_proj_le`.
- Lemma 1.3 (lines 103–105): `realSpectralPVM_singleton_zero`,
  `realSpectralPVM_compl_singleton_zero` (together with `rangeProj_add_nullProj` and
  `rangeProj_sup_rangeProj` in `Basic.lean`).
- Lemma 2.1 (lines 127–136): `realSpectralPVM_proj_of_logicLE`,
  `realSpectralPVM_proj_of_notMem_zero_of_logicLE`, `realSpectralPVM_singleton_zero`,
  `realSpectralPVM_proj_of_mem_zero_of_logicLE`.
- Lemma 2.2 (lines 151–157): `realSpectralPVM_proj_mul_eq_zero_of_logicLE`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_0904_3954

/-! ### Truncated identity Borel symbol for bounded spectral integrals -/

/-- The bounded Borel symbol `λ ↦ 1_{[-M, M]}(λ) · λ` on `ℝ` used to express bounded spectral
integrals `∫_{-M}^M λ dE_λ`. -/
def truncIdSymbol (M : ℝ) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ if t ∈ Icc (-M) M then (t : ℂ) else 0)
    (Measurable.ite measurableSet_Icc Complex.measurable_ofReal measurable_const)
    ⟨max M 0, le_max_right M 0, fun t ↦ by
      split_ifs with ht
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left M 0)) ht.1, ht.2.trans (le_max_left M 0)⟩
      · simp⟩

/-- Pointwise evaluation of `truncIdSymbol M`. -/
@[simp]
theorem truncIdSymbol_apply (M t : ℝ) :
    truncIdSymbol M t = if t ∈ Icc (-M) M then (t : ℂ) else 0 := by
  rw [truncIdSymbol, TauCeti.BoundedBorelFunction.ofFunction_apply]

/-- Value of `truncIdSymbol M` at `0` is always `0`. -/
theorem truncIdSymbol_zero (M : ℝ) : truncIdSymbol M 0 = 0 := by
  rw [truncIdSymbol_apply]
  split_ifs <;> simp

private lemma continuous_eval_boundedBorel (x₀ : ℝ) :
    Continuous fun g : TauCeti.BoundedBorelFunction ℝ ↦ g x₀ := by
  rw [Metric.continuous_iff]
  intro g ε hε
  refine ⟨ε, hε, fun f hf ↦ ?_⟩
  have h1 : ‖(f - g) x₀‖ ≤ ‖f - g‖ :=
    TauCeti.BoundedBorelFunction.norm_coe_le_norm (f - g) x₀
  rw [TauCeti.BoundedBorelFunction.sub_apply] at h1
  rw [dist_eq_norm] at hf ⊢
  exact h1.trans_lt hf

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private def zeroTerm (Δ : Set ℝ) (P : H →L[ℂ] H) : H →L[ℂ] H :=
  @ite _ (0 ∈ Δ) (Classical.propDecidable _) P 0

omit [CompleteSpace H] in
private lemma zeroTerm_of_mem {Δ : Set ℝ} (h0 : 0 ∈ Δ) (P : H →L[ℂ] H) :
    zeroTerm Δ P = P := by
  simp [zeroTerm, h0]

omit [CompleteSpace H] in
private lemma zeroTerm_of_notMem {Δ : Set ℝ} (h0 : 0 ∉ Δ) (P : H →L[ℂ] H) :
    zeroTerm Δ P = 0 := by
  simp [zeroTerm, h0]

private theorem saOf (A : selfAdjoint (H →L[ℂ] H)) : IsSelfAdjoint (A : H →L[ℂ] H) :=
  selfAdjoint.mem_iff.mp A.prop

private def pvmOf (A : selfAdjoint (H →L[ℂ] H)) : TauCeti.ProjValMeasure ℝ H :=
  (A : H →L[ℂ] H).realSpectralPVM (saOf A)

private lemma pvmOf_eq (A : selfAdjoint (H →L[ℂ] H)) :
    pvmOf A = (A : H →L[ℂ] H).realSpectralPVM A.prop := rfl

private theorem neg_I_im_ne_zero : (-Complex.I).im ≠ 0 := by simp

/-- Uniqueness of the real spectral projection-valued measure of a bounded self-adjoint
operator via its resolvent at `-i`. -/
theorem eq_realSpectralPVM_of_integral_resolvent_neg_I {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {Q : TauCeti.ProjValMeasure ℝ H}
    (hQ : Q.integral (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)) =
      (T.realSpectralPVM hT).integral
        (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp))) :
    Q = T.realSpectralPVM hT := by
  have htop := LinearPMap.isSelfAdjoint_toPMap_top hT
  have hres : ((T : H →ₗ[ℂ] H).toPMap ⊤).resolvent (-Complex.I) =
      (T.realSpectralPVM hT).integral
        (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)) := by
    rw [LinearPMap.resolvent_eq_integral_realSpectralPVM htop (by simp),
      LinearPMap.realSpectralPVM_toPMap_top hT]
  rw [← LinearPMap.realSpectralPVM_toPMap_top hT]
  exact LinearPMap.eq_realSpectralPVM_of_integral_resolvent htop (hQ.trans hres.symm)

/-- Right resolvent identity `((-i) • 1 - T) * ∫ (-i - λ)⁻¹ dP^T(λ) = 1` for bounded
self-adjoint `T`. -/
theorem neg_I_sub_mul_integral_resolvent_neg_I {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((-Complex.I) • (1 : H →L[ℂ] H) - T) *
      (T.realSpectralPVM hT).integral
        (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)) = 1 := by
  have := hT.isStarNormal
  have hmul :
      (algebraMap ℂ _ (-Complex.I) -
        TauCeti.BoundedBorelFunction.ofContinuousMap
          ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))) *
      TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : spectrum ℂ T ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtype_coe)
        (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) neg_I_im_ne_zero) = 1 := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.sub_apply,
      TauCeti.BoundedBorelFunction.algebraMap_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply,
      TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, TauCeti.BoundedBorelFunction.one_apply]
    rw [TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) neg_I_im_ne_zero,
      hT.mem_spectrum_eq_re z.2]
    refine mul_inv_cancel₀ (G₀ := ℂ) ?_
    intro h0
    simpa using congrArg Complex.im h0
  rw [T.integral_realSpectralPVM hT]
  have hcalc := congrArg (fun f ↦ T.borelCalculus f) hmul
  simpa [map_mul, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
    T.borelCalculus_restrict_id] using hcalc

/-- Left resolvent identity `(∫ (-i - λ)⁻¹ dP^T(λ)) * ((-i) • 1 - T) = 1` for bounded
self-adjoint `T`. -/
theorem integral_resolvent_neg_I_mul_neg_I_sub {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    (T.realSpectralPVM hT).integral
        (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)) *
      ((-Complex.I) • (1 : H →L[ℂ] H) - T) = 1 := by
  have := hT.isStarNormal
  have hmul :
      TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : spectrum ℂ T ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtype_coe)
        (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) neg_I_im_ne_zero) *
      (algebraMap ℂ _ (-Complex.I) -
        TauCeti.BoundedBorelFunction.ofContinuousMap
          ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))) = 1 := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.sub_apply,
      TauCeti.BoundedBorelFunction.algebraMap_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply,
      TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, TauCeti.BoundedBorelFunction.one_apply]
    rw [TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) neg_I_im_ne_zero,
      hT.mem_spectrum_eq_re z.2]
    refine inv_mul_cancel₀ (G₀ := ℂ) ?_
    intro h0
    simpa using congrArg Complex.im h0
  rw [T.integral_realSpectralPVM hT]
  have hcalc := congrArg (fun f ↦ T.borelCalculus f) hmul
  simpa [map_mul, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
    T.borelCalculus_restrict_id] using hcalc

/-- Spectral representation `T = ∫_{-M}^M λ dP^T(λ)` whenever `‖T‖ ≤ M`. -/
theorem integral_truncIdSymbol_realSpectralPVM {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {M : ℝ} (hM : ‖T‖ ≤ M) :
    (T.realSpectralPVM hT).integral (truncIdSymbol M) = T := by
  have := hT.isStarNormal
  have heq :
      TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : spectrum ℂ T ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtype_coe)
        (truncIdSymbol M) =
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)) := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, truncIdSymbol_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply]
    have hre : (z : ℂ) = ((z : ℂ).re : ℂ) := hT.mem_spectrum_eq_re z.2
    have hnorm : |(z : ℂ).re| ≤ M := by
      have h1 : ‖(z : ℂ)‖ ≤ ‖T‖ := by
        by_cases hH : Nontrivial H
        · have := hH
          exact spectrum.norm_le_norm_of_mem z.2
        · exfalso
          have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
          have hemp : spectrum ℂ T = ∅ := spectrum.of_subsingleton T
          exact Set.notMem_empty (z : ℂ) (hemp ▸ z.2)
      rw [hre, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.trans hM
    simp [abs_le.mp hnorm, ← hre]
  rw [T.integral_realSpectralPVM hT, heq, T.borelCalculus_restrict_id]

/-- An operator `B : H →L[ℂ] H` commuting with self-adjoint `T` commutes with every spectral
projection `(T.realSpectralPVM hT).proj Δ hΔ`. -/
theorem commute_realSpectralPVM_proj_of_commute {T B : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hBT : Commute B T) (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    Commute B ((T.realSpectralPVM hT).proj Δ hΔ) := by
  have := hT.isStarNormal
  rw [T.realSpectralPVM_proj hT Δ hΔ]
  exact (T.forall_commute_spectralPVM_proj_iff B).mpr hBT _ _

/-! ### Lemma 1.3: Spectral projections at `{0}` and `ℝ \ {0}` -/

/-- For `A ∈ S(H)`, the spectral projection at `{0}` equals the null projection `N(A)`. -/
theorem realSpectralPVM_singleton_zero (A : selfAdjoint (H →L[ℂ] H)) :
    ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj {0} (measurableSet_singleton 0) =
      nullProj (A : H →L[ℂ] H) := by
  have hker := ContinuousLinearMap.ker_sub_smul_eq_range_realSpectralPVM_singleton
    (A : H →L[ℂ] H) (saOf A) 0
  have h0 : ((A : H →L[ℂ] H) - ((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H).ker =
      LinearMap.ker ((A : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    simp
  rw [h0] at hker
  have hproj := ((pvmOf A).isStarProjection_proj {0} (measurableSet_singleton 0))
  obtain ⟨_, hp⟩ := isStarProjection_iff_eq_starProjection_range.mp hproj
  have hcongr :
      (LinearMap.ker ((A : H →L[ℂ] H) : H →ₗ[ℂ] H)).starProjection =
      (LinearMap.range (((pvmOf A).proj
        {0} (measurableSet_singleton 0) : H →L[ℂ] H) : H →ₗ[ℂ] H)).starProjection := by
    congr 1
  rw [← pvmOf_eq A, nullProj_def, hcongr, ← hp]

/-- For `A ∈ S(H)`, the spectral projection on `ℝ \ {0}` equals the range projection `P_A`. -/
theorem realSpectralPVM_compl_singleton_zero (A : selfAdjoint (H →L[ℂ] H)) :
    ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj ({0}ᶜ) (measurableSet_singleton 0).compl =
      rangeProj (A : H →L[ℂ] H) := by
  rw [TauCeti.ProjValMeasure.proj_compl ((A : H →L[ℂ] H).realSpectralPVM A.prop)
      (B := {0}) (measurableSet_singleton 0),
    realSpectralPVM_singleton_zero A, ← ContinuousLinearMap.one_def]
  exact (eq_sub_of_add_eq (rangeProj_add_nullProj (saOf A))).symm

/-! ### Lemma 2.1: Spectral measure of a logic lower bound `A ≼ F` -/

/-- When `A ≼ F` in `S(H)`, `rangeProj A` commutes with every spectral projection `P^F(Δ)`. -/
theorem commute_rangeProj_realSpectralPVM_of_logicLE {A F : selfAdjoint (H →L[ℂ] H)}
    (hAF : logicLE A F) (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    Commute (rangeProj (A : H →L[ℂ] H))
      (((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ hΔ) := by
  have hcomm : Commute (rangeProj (A : H →L[ℂ] H)) (F : H →L[ℂ] H) :=
    (commute_rangeProj_of_commute (saOf A) (commute_of_logicLE hAF).symm).symm
  exact commute_realSpectralPVM_proj_of_commute (saOf F) hcomm Δ hΔ

/-- When `A ≼ F` in `S(H)`, `P^F({0}) * P_A = 0`. -/
theorem realSpectralPVM_singleton_zero_mul_rangeProj_of_logicLE {A F : selfAdjoint (H →L[ℂ] H)}
    (hAF : logicLE A F) :
    ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj {0} (measurableSet_singleton 0) *
      rangeProj (A : H →L[ℂ] H) = 0 := by
  rw [realSpectralPVM_singleton_zero F]
  have hNA : nullProj (F : H →L[ℂ] H) * (A : H →L[ℂ] H) = 0 := by
    rw [eq_mul_rangeProj_of_logicLE hAF, ← mul_assoc, nullProj_mul_of_isSelfAdjoint (saOf F),
      zero_mul]
  have hAN : (A : H →L[ℂ] H) * nullProj (F : H →L[ℂ] H) = 0 := by
    have := congrArg star hNA
    have hN : star (nullProj (F : H →L[ℂ] H)) = nullProj (F : H →L[ℂ] H) :=
      (isStarProjection_iff'.mp (isStarProjection_nullProj _)).2
    simpa [star_mul, (saOf A).star_eq, hN] using this
  have hPN : rangeProj (A : H →L[ℂ] H) * nullProj (F : H →L[ℂ] H) = 0 := by
    ext x
    simp only [mul_apply_eq_comp, zero_apply, rangeProj_def]
    set U := (LinearMap.range ((A : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure
    set v := nullProj (F : H →L[ℂ] H) x
    have hmem : v ∈ Uᗮ := by
      rw [orthogonal_topologicalClosure_range_of_isSelfAdjoint (saOf A), LinearMap.mem_ker]
      simpa [mul_apply_eq_comp, v] using congrArg (fun T : H →L[ℂ] H ↦ T x) hAN
    have hv' : ⟪v, U.starProjection v⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hmem _ (Submodule.starProjection_apply_mem U v), map_zero]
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
  have := congrArg star hPN
  have hPA : star (rangeProj (A : H →L[ℂ] H)) = rangeProj (A : H →L[ℂ] H) :=
    (isStarProjection_iff'.mp (isStarProjection_rangeProj _)).2
  have hNF : star (nullProj (F : H →L[ℂ] H)) = nullProj (F : H →L[ℂ] H) :=
    (isStarProjection_iff'.mp (isStarProjection_nullProj _)).2
  simpa [star_mul, hPA, hNF] using this

/-- Auxiliary projection-valued measure `Δ ↦ P^F(Δ \ {0}) * P_A + 1_{0 ∈ Δ} · N_A` associated
with `A ≼ F`. -/
def restrictedPVM (F A : selfAdjoint (H →L[ℂ] H)) (hAF : logicLE A F) :
    TauCeti.ProjValMeasure ℝ H where
  proj Δ hΔ :=
    ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj (Δ \ {0})
      (hΔ.diff (measurableSet_singleton 0)) * rangeProj (A : H →L[ℂ] H) +
      @ite _ (0 ∈ Δ) (Classical.propDecidable _) (nullProj (A : H →L[ℂ] H)) 0
  diag ξ :=
    (((F : H →L[ℂ] H).realSpectralPVM F.prop).diag
      (rangeProj (A : H →L[ℂ] H) ξ)).restrict ({0}ᶜ) +
      (‖nullProj (A : H →L[ℂ] H) ξ‖ₑ ^ 2) • Measure.dirac 0
  diag_finite ξ := by
    refine ⟨?_⟩
    rw [add_apply, Measure.restrict_apply_univ]
    refine ENNReal.add_lt_top.mpr ⟨measure_lt_top ((pvmOf F).diag _) _, ?_⟩
    simp
  inner_proj Δ hΔ ξ := by
    change ⟪ξ, ((pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) *
        rangeProj (A : H →L[ℂ] H) + zeroTerm Δ (nullProj (A : H →L[ℂ] H))) ξ⟫_ℂ =
      (((((pvmOf F).diag (rangeProj (A : H →L[ℂ] H) ξ)).restrict ({0}ᶜ) +
        (‖nullProj (A : H →L[ℂ] H) ξ‖ₑ ^ 2) • Measure.dirac (0 : ℝ)) Δ).toReal : ℂ)
    simp only [add_apply, mul_apply_eq_comp, inner_add_right]
    have hPA_sa : IsSelfAdjoint (rangeProj (A : H →L[ℂ] H)) :=
      (isStarProjection_iff'.mp (isStarProjection_rangeProj _)).2
    have hPA_symm : (rangeProj (A : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := hPA_sa.isSymmetric
    have hcomm : Commute (rangeProj (A : H →L[ℂ] H))
        ((pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0))) :=
      commute_rangeProj_realSpectralPVM_of_logicLE hAF (Δ \ {0})
        (hΔ.diff (measurableSet_singleton 0))
    have hcomm_apply :
        rangeProj (A : H →L[ℂ] H)
          ((pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ξ) =
        (pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0))
          (rangeProj (A : H →L[ℂ] H) ξ) := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ) hcomm
    have hterm1 :
        ⟪ξ, (pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0))
          (rangeProj (A : H →L[ℂ] H) ξ)⟫_ℂ =
        ((((pvmOf F).diag (rangeProj (A : H →L[ℂ] H) ξ)).restrict ({0}ᶜ) Δ).toReal : ℂ) := by
      calc
        ⟪ξ, (pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0))
            (rangeProj (A : H →L[ℂ] H) ξ)⟫_ℂ =
            ⟪ξ, rangeProj (A : H →L[ℂ] H)
              ((pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ξ)⟫_ℂ := by
          rw [hcomm_apply]
        _ = ⟪rangeProj (A : H →L[ℂ] H) ξ,
              (pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ξ⟫_ℂ :=
          (hPA_symm ξ _).symm
        _ = ⟪rangeProj (A : H →L[ℂ] H) ξ,
              rangeProj (A : H →L[ℂ] H)
                ((pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ξ)⟫_ℂ := by
          have hidem : rangeProj (A : H →L[ℂ] H) (rangeProj (A : H →L[ℂ] H) ξ) =
              rangeProj (A : H →L[ℂ] H) ξ := by
            simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ)
              (isStarProjection_iff'.mp (isStarProjection_rangeProj _)).1
          calc
            ⟪rangeProj (A : H →L[ℂ] H) ξ,
                (pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ξ⟫_ℂ =
                ⟪rangeProj (A : H →L[ℂ] H) (rangeProj (A : H →L[ℂ] H) ξ),
                  (pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ξ⟫_ℂ := by
              rw [hidem]
            _ = ⟪rangeProj (A : H →L[ℂ] H) ξ,
                  rangeProj (A : H →L[ℂ] H)
                    ((pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ξ)⟫_ℂ :=
              hPA_symm _ _
        _ = ⟪rangeProj (A : H →L[ℂ] H) ξ,
              (pvmOf F).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0))
                (rangeProj (A : H →L[ℂ] H) ξ)⟫_ℂ := by
          rw [hcomm_apply]
        _ = ((((pvmOf F).diag (rangeProj (A : H →L[ℂ] H) ξ)) (Δ \ {0})).toReal : ℂ) :=
          (pvmOf F).inner_proj _ _ _
        _ = ((((pvmOf F).diag (rangeProj (A : H →L[ℂ] H) ξ)).restrict ({0}ᶜ) Δ).toReal : ℂ) := by
          rw [Measure.restrict_apply hΔ, Set.sdiff_eq]
    have hNA_sa : IsSelfAdjoint (nullProj (A : H →L[ℂ] H)) :=
      (isStarProjection_iff'.mp (isStarProjection_nullProj _)).2
    have hNA_symm : (nullProj (A : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := hNA_sa.isSymmetric
    have hNA_idem : nullProj (A : H →L[ℂ] H) (nullProj (A : H →L[ℂ] H) ξ) =
        nullProj (A : H →L[ℂ] H) ξ := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ)
        (isStarProjection_iff'.mp (isStarProjection_nullProj _)).1
    have hterm2 :
        ⟪ξ, zeroTerm Δ (nullProj (A : H →L[ℂ] H)) ξ⟫_ℂ =
        ((((‖nullProj (A : H →L[ℂ] H) ξ‖ₑ ^ 2) • Measure.dirac (0 : ℝ)) Δ).toReal : ℂ) := by
      by_cases h0 : 0 ∈ Δ
      · rw [zeroTerm_of_mem h0]
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hΔ,
          Set.indicator_of_mem h0, Pi.one_apply, mul_one, ENNReal.toReal_pow,
          toReal_eNorm, Complex.ofReal_pow]
        calc
          ⟪ξ, nullProj (A : H →L[ℂ] H) ξ⟫_ℂ =
              ⟪ξ, nullProj (A : H →L[ℂ] H) (nullProj (A : H →L[ℂ] H) ξ)⟫_ℂ := by
            rw [hNA_idem]
          _ = ⟪nullProj (A : H →L[ℂ] H) ξ, nullProj (A : H →L[ℂ] H) ξ⟫_ℂ :=
            (hNA_symm ξ _).symm
          _ = (‖nullProj (A : H →L[ℂ] H) ξ‖ : ℂ) ^ 2 :=
            inner_self_eq_norm_sq_to_K _
      · rw [zeroTerm_of_notMem h0]
        simp [h0, Measure.dirac_apply' _ hΔ]
    rw [hterm1, hterm2, ENNReal.toReal_add (measure_ne_top _ _)
      (by by_cases h0 : 0 ∈ Δ <;> simp [h0]), Complex.ofReal_add]
  proj_univ := by
    change (pvmOf F).proj (Set.univ \ {0}) (MeasurableSet.univ.diff (measurableSet_singleton 0)) *
        rangeProj (A : H →L[ℂ] H) + zeroTerm Set.univ (nullProj (A : H →L[ℂ] H)) =
      ContinuousLinearMap.id ℂ H
    rw [zeroTerm_of_mem (mem_univ (0 : ℝ))]
    have huniv : (Set.univ : Set ℝ) \ {0} = ({0}ᶜ : Set ℝ) := by
      rw [Set.sdiff_eq, univ_inter]
    rw [TauCeti.ProjValMeasure.proj_congr (pvmOf F) huniv _ (measurableSet_singleton 0).compl,
      TauCeti.ProjValMeasure.proj_compl (pvmOf F) (B := {0}) (measurableSet_singleton 0),
      sub_mul, ← ContinuousLinearMap.one_def, one_mul,
      pvmOf_eq F, realSpectralPVM_singleton_zero_mul_rangeProj_of_logicLE hAF, sub_zero]
    exact rangeProj_add_nullProj (saOf A)
  proj_inter Δ₁ Δ₂ h₁ h₂ := by
    change ((pvmOf F).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
          rangeProj (A : H →L[ℂ] H) + zeroTerm Δ₁ (nullProj (A : H →L[ℂ] H))) *
        ((pvmOf F).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) *
          rangeProj (A : H →L[ℂ] H) + zeroTerm Δ₂ (nullProj (A : H →L[ℂ] H))) =
      (pvmOf F).proj ((Δ₁ ∩ Δ₂) \ {0}) ((h₁.inter h₂).diff (measurableSet_singleton 0)) *
        rangeProj (A : H →L[ℂ] H) + zeroTerm (Δ₁ ∩ Δ₂) (nullProj (A : H →L[ℂ] H))
    set P1 := (pvmOf F).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0))
    set P2 := (pvmOf F).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0))
    set PA := rangeProj (A : H →L[ℂ] H)
    set NA := nullProj (A : H →L[ℂ] H)
    have hcomm : Commute PA P2 :=
      commute_rangeProj_realSpectralPVM_of_logicLE hAF (Δ₂ \ {0})
        (h₂.diff (measurableSet_singleton 0))
    have hPA_idem : PA * PA = PA := (isStarProjection_iff'.mp (isStarProjection_rangeProj _)).1
    have hNA_idem : NA * NA = NA := (isStarProjection_iff'.mp (isStarProjection_nullProj _)).1
    have hPANA : PA * NA = 0 := rangeProj_mul_nullProj (saOf A)
    have hNAPA : NA * PA = 0 := nullProj_mul_rangeProj (saOf A)
    have hP12 : P1 * P2 = (pvmOf F).proj ((Δ₁ ∩ Δ₂) \ {0})
        ((h₁.inter h₂).diff (measurableSet_singleton 0)) := by
      rw [TauCeti.ProjValMeasure.proj_inter]
      exact TauCeti.ProjValMeasure.proj_congr _
        (by ext x; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]; tauto) _ _
    have hmain : (P1 * PA) * (P2 * PA) =
        (pvmOf F).proj ((Δ₁ ∩ Δ₂) \ {0})
          ((h₁.inter h₂).diff (measurableSet_singleton 0)) * PA := by
      calc
        (P1 * PA) * (P2 * PA) = P1 * (PA * P2) * PA := by simp only [mul_assoc]
        _ = P1 * (P2 * PA) * PA := by rw [hcomm]
        _ = (P1 * P2) * (PA * PA) := by simp only [mul_assoc]
        _ = (pvmOf F).proj ((Δ₁ ∩ Δ₂) \ {0})
              ((h₁.inter h₂).diff (measurableSet_singleton 0)) * PA := by
          rw [hP12, hPA_idem]
    have hNAP2PA : NA * (P2 * PA) = 0 := by
      calc
        NA * (P2 * PA) = NA * (PA * P2) := by rw [hcomm]
        _ = (NA * PA) * P2 := by rw [mul_assoc]
        _ = 0 := by rw [hNAPA, zero_mul]
    have hP1PANA : (P1 * PA) * NA = 0 := by
      rw [mul_assoc, hPANA, mul_zero]
    by_cases h01 : 0 ∈ Δ₁ <;> by_cases h02 : 0 ∈ Δ₂
    · rw [zeroTerm_of_mem h01, zeroTerm_of_mem h02, zeroTerm_of_mem (mem_inter h01 h02),
        add_mul, mul_add, mul_add, hmain, hP1PANA, hNAP2PA, hNA_idem, add_zero, zero_add]
    · have h012 : 0 ∉ Δ₁ ∩ Δ₂ := fun h ↦ h02 h.2
      rw [zeroTerm_of_mem h01, zeroTerm_of_notMem h02, zeroTerm_of_notMem h012,
        add_zero, add_zero, add_mul, hmain, hNAP2PA, add_zero]
    · have h012 : 0 ∉ Δ₁ ∩ Δ₂ := fun h ↦ h01 h.1
      rw [zeroTerm_of_notMem h01, zeroTerm_of_mem h02, zeroTerm_of_notMem h012,
        add_zero, add_zero, mul_add, hmain, hP1PANA, add_zero]
    · have h012 : 0 ∉ Δ₁ ∩ Δ₂ := fun h ↦ h01 h.1
      rw [zeroTerm_of_notMem h01, zeroTerm_of_notMem h02, zeroTerm_of_notMem h012,
        add_zero, add_zero, add_zero, hmain]

/-- Formula for the spectral integral against `restrictedPVM F A hAF`. -/
theorem integral_restrictedPVM (F A : selfAdjoint (H →L[ℂ] H)) (hAF : logicLE A F)
    (f : TauCeti.BoundedBorelFunction ℝ) :
    (restrictedPVM F A hAF).integral f =
      ((F : H →L[ℂ] H).realSpectralPVM F.prop).integral f * rangeProj (A : H →L[ℂ] H) +
        f 0 • nullProj (A : H →L[ℂ] H) := by
  rw [← pvmOf_eq F]
  let Φ : TauCeti.BoundedBorelFunction ℝ → H →L[ℂ] H := fun g ↦
    (pvmOf F).integral g * rangeProj (A : H →L[ℂ] H) +
      g 0 • nullProj (A : H →L[ℂ] H)
  have hΦ_cont : Continuous Φ :=
    ((pvmOf F).continuous_integral.mul continuous_const).add
      ((continuous_eval_boundedBorel 0).smul continuous_const)
  have heq : ⇑(restrictedPVM F A hAF).integral = Φ := by
    symm
    refine (restrictedPVM F A hAF).eq_integral_of_continuous hΦ_cont fun s ↦ ?_
    dsimp only [Φ]
    rw [(restrictedPVM F A hAF).integral_ofSimpleFunc, (pvmOf F).integral_ofSimpleFunc]
    dsimp only [restrictedPVM]
    simp only [TauCeti.BoundedBorelFunction.ofSimpleFunc_apply, smul_add, Finset.sum_add_distrib,
      Finset.sum_mul, smul_mul_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hdecomp : s ⁻¹' {c} = ((s ⁻¹' {c}) \ {0}) ∪ ((s ⁻¹' {c}) ∩ {0}) := by
        ext x; by_cases hx : x = 0 <;> simp [hx]
      have hdisj : Disjoint ((s ⁻¹' {c}) \ {0}) ((s ⁻¹' {c}) ∩ {0}) :=
        disjoint_sdiff_self_left.mono_right inter_subset_right
      have hproj := (pvmOf F).proj_union
        ((s.measurableSet_fiber c).diff (measurableSet_singleton 0))
        ((s.measurableSet_fiber c).inter (measurableSet_singleton 0)) hdisj
      have hcongr := TauCeti.ProjValMeasure.proj_congr
        (pvmOf F) hdecomp (s.measurableSet_fiber c)
        (((s.measurableSet_fiber c).diff (measurableSet_singleton 0)).union
          ((s.measurableSet_fiber c).inter (measurableSet_singleton 0)))
      rw [hcongr, hproj, add_mul]
      have hinter :
          (pvmOf F).proj ((s ⁻¹' {c}) ∩ {0})
            ((s.measurableSet_fiber c).inter (measurableSet_singleton 0)) *
          rangeProj (A : H →L[ℂ] H) = 0 := by
        by_cases hc : s 0 = c
        · have heq0 : (s ⁻¹' {c}) ∩ {0} = {0} := by
            ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]; aesop
          rw [TauCeti.ProjValMeasure.proj_congr _ heq0 _ (measurableSet_singleton 0), pvmOf_eq F]
          exact realSpectralPVM_singleton_zero_mul_rangeProj_of_logicLE hAF
        · have heq0 : (s ⁻¹' {c}) ∩ {0} = ∅ := by
            ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
              iff_false, not_and]; rintro h1 rfl; exact hc h1
          rw [TauCeti.ProjValMeasure.proj_congr _ heq0 _ MeasurableSet.empty,
            TauCeti.ProjValMeasure.proj_empty, zero_mul]
      rw [hinter, add_zero]
      rfl
    · have hsum :
          (∑ c ∈ s.range, c • @ite _ (0 ∈ s ⁻¹' {c}) (Classical.propDecidable _)
            (nullProj (A : H →L[ℂ] H)) 0) =
          ∑ c ∈ s.range, (if c = s 0 then s 0 • nullProj (A : H →L[ℂ] H) else 0) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : c = s 0
        · subst hc
          simp
        · have h0 : 0 ∉ s ⁻¹' {c} := by simp [Ne.symm hc]
          simp [h0, hc]
      rw [hsum, Finset.sum_ite_eq' s.range (s 0)]
      simp [s.mem_range_self 0]
  exact congrFun heq f

/-- Equality `restrictedPVM F A hAF = P^A` for `A ≼ F`. -/
theorem restrictedPVM_eq_realSpectralPVM (F A : selfAdjoint (H →L[ℂ] H)) (hAF : logicLE A F) :
    restrictedPVM F A hAF = (A : H →L[ℂ] H).realSpectralPVM A.prop := by
  rw [← pvmOf_eq A]
  refine eq_realSpectralPVM_of_integral_resolvent_neg_I (saOf A) ?_
  set r := TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)
  set RF := (pvmOf F).integral r
  set RA := (pvmOf A).integral r
  set PA := rangeProj (A : H →L[ℂ] H)
  set NA := nullProj (A : H →L[ℂ] H)
  have hr0 : r 0 = Complex.I := by
    dsimp only [r]
    rw [TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) neg_I_im_ne_zero]
    simp
  rw [integral_restrictedPVM F A hAF r, hr0, ← pvmOf_eq F]
  have hcomm_PA_RF : Commute PA RF := by
    have hiff := ((pvmOf F).forall_commute_integral_iff PA).mpr
      (fun B hB ↦ commute_rangeProj_realSpectralPVM_of_logicLE hAF B hB)
    exact hiff r
  have hprod :
      ((-Complex.I) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H)) *
        (RF * PA + Complex.I • NA) = 1 := by
    have hA_eq : (A : H →L[ℂ] H) = (F : H →L[ℂ] H) * PA :=
      eq_mul_rangeProj_of_logicLE hAF
    have hPA_idem : PA * PA = PA := (isStarProjection_iff'.mp (isStarProjection_rangeProj _)).1
    have hpart1 :
        ((-Complex.I) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H)) * (RF * PA) = PA := by
      calc
        ((-Complex.I) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H)) * (RF * PA) =
            (-Complex.I) • (RF * PA) - ((F : H →L[ℂ] H) * PA) * (RF * PA) := by
          rw [sub_mul, smul_mul_assoc, one_mul]
          conv_lhs => rw [hA_eq]
        _ = (-Complex.I) • (RF * PA) - (F : H →L[ℂ] H) * (PA * RF) * PA := by
          simp only [mul_assoc]
        _ = (-Complex.I) • (RF * PA) - (F : H →L[ℂ] H) * (RF * PA) * PA := by
          rw [hcomm_PA_RF]
        _ = (-Complex.I) • (RF * PA) - ((F : H →L[ℂ] H) * RF) * (PA * PA) := by
          simp only [mul_assoc]
        _ = (((-Complex.I) • (1 : H →L[ℂ] H) - (F : H →L[ℂ] H)) * RF) * PA := by
          rw [hPA_idem]
          symm
          rw [sub_mul, smul_mul_assoc, one_mul, sub_mul, smul_mul_assoc, mul_assoc]
        _ = PA := by
          dsimp only [RF, pvmOf, r]
          rw [neg_I_sub_mul_integral_resolvent_neg_I (saOf F), one_mul]
    have hpart2 :
        ((-Complex.I) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H)) * (Complex.I • NA) = NA := by
      rw [sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
        mul_smul_comm, mul_nullProj, smul_zero, sub_zero]
      have hi : (-Complex.I) * Complex.I = 1 := by
        calc
          (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := neg_mul _ _
          _ = -(-1) := by rw [Complex.I_mul_I]
          _ = 1 := neg_neg 1
      rw [hi, one_smul]
    rw [mul_add, hpart1, hpart2]
    exact rangeProj_add_nullProj (saOf A)
  calc
    RF * PA + Complex.I • NA = 1 * (RF * PA + Complex.I • NA) := (one_mul _).symm
    _ = (RA * ((-Complex.I) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H))) *
          (RF * PA + Complex.I • NA) := by
      congr 1
      exact (integral_resolvent_neg_I_mul_neg_I_sub (saOf A)).symm
    _ = RA * (((-Complex.I) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H)) *
          (RF * PA + Complex.I • NA)) := by
      rw [mul_assoc]
    _ = RA := by rw [hprod, mul_one]

/-- If `A, F ∈ S(H)` and `A ≼ F`, then for every Borel set `Δ : Set ℝ`,
`P^A(Δ) = P^F(Δ \ {0}) * P_A + (if 0 ∈ Δ then N(A) else 0)`. -/
theorem realSpectralPVM_proj_of_logicLE {A F : selfAdjoint (H →L[ℂ] H)} (hAF : logicLE A F)
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ hΔ =
      ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj (Δ \ {0})
        (hΔ.diff (measurableSet_singleton 0)) * rangeProj (A : H →L[ℂ] H) +
      @ite _ (0 ∈ Δ) (Classical.propDecidable _) (nullProj (A : H →L[ℂ] H)) 0 := by
  rw [← restrictedPVM_eq_realSpectralPVM F A hAF]
  rfl

/-- If `A, F ∈ S(H)` satisfy `A ≼ F` and `0 ∉ Δ`, then `P^A(Δ) = P^F(Δ) * P_A`. -/
theorem realSpectralPVM_proj_of_notMem_zero_of_logicLE {A F : selfAdjoint (H →L[ℂ] H)}
    (hAF : logicLE A F) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : 0 ∉ Δ) :
    ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ hΔ =
      ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ hΔ * rangeProj (A : H →L[ℂ] H) := by
  rw [realSpectralPVM_proj_of_logicLE hAF Δ hΔ]
  have hsdiff : Δ \ {0} = Δ := by
    ext x
    simp only [mem_sdiff, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by rintro rfl; exact h0 hx⟩⟩
  have hite : @ite _ (0 ∈ Δ) (Classical.propDecidable _) (nullProj (A : H →L[ℂ] H)) 0 = 0 := by
    simp [h0]
  rw [hite, add_zero]
  congr 1
  exact TauCeti.ProjValMeasure.proj_congr _ hsdiff _ _

/-- If `A, F ∈ S(H)` satisfy `A ≼ F` and `0 ∈ Δ`, then
`P^A(Δ) = P^F(Δ \ {0}) * P_A + N(A)`. -/
theorem realSpectralPVM_proj_of_mem_zero_of_logicLE {A F : selfAdjoint (H →L[ℂ] H)}
    (hAF : logicLE A F) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : 0 ∈ Δ) :
    ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ hΔ =
      ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj (Δ \ {0})
        (hΔ.diff (measurableSet_singleton 0)) * rangeProj (A : H →L[ℂ] H) +
      nullProj (A : H →L[ℂ] H) := by
  rw [realSpectralPVM_proj_of_logicLE hAF Δ hΔ]
  have hite : @ite _ (0 ∈ Δ) (Classical.propDecidable _) (nullProj (A : H →L[ℂ] H)) 0 =
      nullProj (A : H →L[ℂ] H) := by
    simp [h0]
  rw [hite]

/-! ### Gudder's spectral characterization of `≼` and Lemma 2.2 -/

/-- Spectral characterization of Gudder's logic order: for `A, B ∈ S(H)`,
`A ≼ B ↔ ∀ Δ ∈ B(ℝ), 0 ∉ Δ → P^A(Δ) ≤ P^B(Δ)`. -/
theorem logicLE_iff_forall_realSpectralPVM_proj_le (A B : selfAdjoint (H →L[ℂ] H)) :
    logicLE A B ↔
      ∀ (Δ : Set ℝ) (hΔ : MeasurableSet Δ), 0 ∉ Δ →
        ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ hΔ ≤
          ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ hΔ := by
  constructor
  · intro hAB Δ hΔ h0
    rw [realSpectralPVM_proj_of_notMem_zero_of_logicLE hAB hΔ h0]
    have hcomm := commute_rangeProj_realSpectralPVM_of_logicLE hAB Δ hΔ
    have hP_proj := ((B : H →L[ℂ] H).realSpectralPVM B.prop).isStarProjection_proj Δ hΔ
    have hPA_proj := isStarProjection_rangeProj (A : H →L[ℂ] H)
    have hprod_proj : IsStarProjection
        (((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ hΔ * rangeProj (A : H →L[ℂ] H)) :=
      hP_proj.mul hPA_proj hcomm.symm
    refine starProjection_le_of_mul_eq_right hprod_proj hP_proj ?_
    rw [← mul_assoc, (isStarProjection_iff'.mp hP_proj).1]
  · intro hspec
    set PA := rangeProj (A : H →L[ℂ] H)
    have hPA_le_PB : PA ≤ rangeProj (B : H →L[ℂ] H) := by
      dsimp only [PA]
      rw [← realSpectralPVM_compl_singleton_zero A, ← realSpectralPVM_compl_singleton_zero B]
      exact hspec ({0}ᶜ) (measurableSet_singleton 0).compl (by simp)
    have hPB0_PA : (pvmOf B).proj {0} (measurableSet_singleton 0) * PA = 0 := by
      have hcomm_symm : PA * (pvmOf B).proj {0} (measurableSet_singleton 0) = 0 := by
        refine starProjection_mul_eq_zero_of_le_one_sub (isStarProjection_rangeProj _)
          ((pvmOf B).isStarProjection_proj {0} (measurableSet_singleton 0)) ?_
        have hcompl : 1 - (pvmOf B).proj {0} (measurableSet_singleton 0) =
            rangeProj (B : H →L[ℂ] H) := by
          rw [pvmOf_eq B, ← realSpectralPVM_compl_singleton_zero B,
            TauCeti.ProjValMeasure.proj_compl, ContinuousLinearMap.one_def]
        rw [hcompl]
        exact hPA_le_PB
      have := congrArg star hcomm_symm
      have hPA_sa : star PA = PA :=
        (isStarProjection_iff'.mp (isStarProjection_rangeProj _)).2
      have hB0_sa : star ((pvmOf B).proj {0} (measurableSet_singleton 0)) =
          (pvmOf B).proj {0} (measurableSet_singleton 0) :=
        ((pvmOf B).isSelfAdjoint_proj _ _).star_eq
      simpa [star_mul, hPA_sa, hB0_sa] using this
    have hrel : ∀ (Δ : Set ℝ) (hΔ : MeasurableSet Δ), 0 ∉ Δ →
        (pvmOf A).proj Δ hΔ = (pvmOf B).proj Δ hΔ * PA := by
      intro Δ hΔ h0
      set Γ := ({0}ᶜ : Set ℝ) \ Δ
      have hΓ : MeasurableSet Γ := (measurableSet_singleton 0).compl.diff hΔ
      have h0Γ : 0 ∉ Γ := fun h ↦ h.1 rfl
      have hdisj : Disjoint Δ Γ := disjoint_sdiff_self_right
      have hunion : Δ ∪ Γ = ({0}ᶜ : Set ℝ) :=
        Set.union_sdiff_cancel (subset_compl_singleton_iff.mpr h0)
      have hPA_split : PA = (pvmOf A).proj Δ hΔ + (pvmOf A).proj Γ hΓ := by
        dsimp only [PA]
        rw [← realSpectralPVM_compl_singleton_zero A, ← pvmOf_eq A,
          TauCeti.ProjValMeasure.proj_congr _ hunion.symm _ (hΔ.union hΓ),
          TauCeti.ProjValMeasure.proj_union _ hΔ hΓ hdisj]
      have h1 : (pvmOf B).proj Δ hΔ * (pvmOf A).proj Δ hΔ = (pvmOf A).proj Δ hΔ :=
        starProjection_mul_eq_right_of_le
          ((pvmOf A).isStarProjection_proj Δ hΔ)
          ((pvmOf B).isStarProjection_proj Δ hΔ)
          (hspec Δ hΔ h0)
      have h2 : (pvmOf B).proj Δ hΔ * (pvmOf A).proj Γ hΓ = 0 := by
        have hle_sub : (pvmOf A).proj Γ hΓ ≤ 1 - (pvmOf B).proj Δ hΔ := by
          have hspecΓ : (pvmOf A).proj Γ hΓ ≤ (pvmOf B).proj Γ hΓ := hspec Γ hΓ h0Γ
          refine hspecΓ.trans ?_
          rw [ContinuousLinearMap.le_def]
          have h1sub : 1 - (pvmOf B).proj Δ hΔ = (pvmOf B).proj Δᶜ hΔ.compl := by
            rw [TauCeti.ProjValMeasure.proj_compl, ContinuousLinearMap.one_def]
          have hdiff : (1 - (pvmOf B).proj Δ hΔ) - (pvmOf B).proj Γ hΓ =
              (pvmOf B).proj ({0} ∪ (Δ ∪ Γ)ᶜ)
                ((measurableSet_singleton 0).union (hΔ.union hΓ).compl) := by
            rw [h1sub, sub_eq_iff_eq_add, add_comm]
            have hdisj2 : Disjoint Γ ({0} ∪ (Δ ∪ Γ)ᶜ) := by
              rw [disjoint_union_right]
              refine ⟨disjoint_singleton_right.mpr h0Γ, ?_⟩
              exact disjoint_compl_right.mono_left subset_union_right
            have hunion2 : Δᶜ = Γ ∪ ({0} ∪ (Δ ∪ Γ)ᶜ) := by
              rw [hunion]
              ext x
              simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_not, Γ, mem_sdiff]
              by_cases hx0 : x = 0 <;> by_cases hxΔ : x ∈ Δ <;> simp [hx0, hxΔ, h0]
            rw [← TauCeti.ProjValMeasure.proj_union _ hΓ _ hdisj2]
            exact TauCeti.ProjValMeasure.proj_congr _ hunion2 hΔ.compl
              (hΓ.union ((measurableSet_singleton 0).union (hΔ.union hΓ).compl))
          rw [hdiff]
          exact (pvmOf B).isPositive_proj _ _
        have hsymm0 : (pvmOf A).proj Γ hΓ * (pvmOf B).proj Δ hΔ = 0 :=
          starProjection_mul_eq_zero_of_le_one_sub
            ((pvmOf A).isStarProjection_proj Γ hΓ)
            ((pvmOf B).isStarProjection_proj Δ hΔ)
            hle_sub
        have := congrArg star hsymm0
        have hA_sa : star ((pvmOf A).proj Γ hΓ) = (pvmOf A).proj Γ hΓ :=
          ((pvmOf A).isSelfAdjoint_proj _ _).star_eq
        have hB_sa : star ((pvmOf B).proj Δ hΔ) = (pvmOf B).proj Δ hΔ :=
          ((pvmOf B).isSelfAdjoint_proj _ _).star_eq
        simpa [star_mul, hA_sa, hB_sa] using this
      rw [hPA_split, mul_add, h1, h2, add_zero]
    let M : ℝ := max ‖(A : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖
    have hA_int : (pvmOf A).integral (truncIdSymbol M) = (A : H →L[ℂ] H) :=
      integral_truncIdSymbol_realSpectralPVM (saOf A) (le_max_left _ _)
    have hB_int : (pvmOf B).integral (truncIdSymbol M) = (B : H →L[ℂ] H) :=
      integral_truncIdSymbol_realSpectralPVM (saOf B) (le_max_right _ _)
    have hAB_int : (pvmOf A).integral (truncIdSymbol M) =
        (pvmOf B).integral (truncIdSymbol M) * PA := by
      let Φ : TauCeti.BoundedBorelFunction ℝ → H →L[ℂ] H := fun g ↦
        (pvmOf B).integral g * PA + g 0 • nullProj (A : H →L[ℂ] H)
      have hΦ_cont : Continuous Φ :=
        ((pvmOf B).continuous_integral.mul continuous_const).add
          ((continuous_eval_boundedBorel 0).smul continuous_const)
      have heq : ⇑(pvmOf A).integral = Φ := by
        symm
        refine (pvmOf A).eq_integral_of_continuous hΦ_cont fun s ↦ ?_
        dsimp only [Φ]
        rw [(pvmOf A).integral_ofSimpleFunc, (pvmOf B).integral_ofSimpleFunc]
        simp only [TauCeti.BoundedBorelFunction.ofSimpleFunc_apply, Finset.sum_mul, smul_mul_assoc]
        have hsplit : ∀ c ∈ s.range,
            c • (pvmOf A).proj (s ⁻¹' {c}) (s.measurableSet_fiber c) =
            c • ((pvmOf B).proj (s ⁻¹' {c}) (s.measurableSet_fiber c) * PA) +
            zeroTerm (s ⁻¹' {c}) (s 0 • nullProj (A : H →L[ℂ] H)) := by
          intro c _
          have hdecomp : s ⁻¹' {c} = ((s ⁻¹' {c}) \ {0}) ∪ ((s ⁻¹' {c}) ∩ {0}) := by
            ext x; by_cases hx : x = 0 <;> simp [hx]
          have hdisj : Disjoint ((s ⁻¹' {c}) \ {0}) ((s ⁻¹' {c}) ∩ {0}) :=
            disjoint_sdiff_self_left.mono_right inter_subset_right
          have hPA_c := TauCeti.ProjValMeasure.proj_congr
            (pvmOf A) hdecomp (s.measurableSet_fiber c)
            (((s.measurableSet_fiber c).diff (measurableSet_singleton 0)).union
              ((s.measurableSet_fiber c).inter (measurableSet_singleton 0)))
          have hPB_c := TauCeti.ProjValMeasure.proj_congr
            (pvmOf B) hdecomp (s.measurableSet_fiber c)
            (((s.measurableSet_fiber c).diff (measurableSet_singleton 0)).union
              ((s.measurableSet_fiber c).inter (measurableSet_singleton 0)))
          rw [hPA_c, hPB_c,
            TauCeti.ProjValMeasure.proj_union (pvmOf A)
              ((s.measurableSet_fiber c).diff (measurableSet_singleton 0))
              ((s.measurableSet_fiber c).inter (measurableSet_singleton 0)) hdisj,
            TauCeti.ProjValMeasure.proj_union (pvmOf B)
              ((s.measurableSet_fiber c).diff (measurableSet_singleton 0))
              ((s.measurableSet_fiber c).inter (measurableSet_singleton 0)) hdisj,
            add_mul, smul_add, smul_add]
          have hdiff_eq :
              (pvmOf A).proj ((s ⁻¹' {c}) \ {0})
                ((s.measurableSet_fiber c).diff (measurableSet_singleton 0)) =
              (pvmOf B).proj ((s ⁻¹' {c}) \ {0})
                ((s.measurableSet_fiber c).diff (measurableSet_singleton 0)) * PA :=
            hrel _ _ (fun h ↦ h.2 rfl)
          rw [hdiff_eq, add_assoc]
          congr 1
          by_cases hc : c = s 0
          · subst hc
            have heq0 : (s ⁻¹' {s 0}) ∩ {0} = {0} := by
              ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]; aesop
            rw [TauCeti.ProjValMeasure.proj_congr (pvmOf A) heq0
                  ((s.measurableSet_fiber (s 0)).inter (measurableSet_singleton 0))
                  (measurableSet_singleton 0),
              TauCeti.ProjValMeasure.proj_congr (pvmOf B) heq0
                  ((s.measurableSet_fiber (s 0)).inter (measurableSet_singleton 0))
                  (measurableSet_singleton 0),
              pvmOf_eq A, realSpectralPVM_singleton_zero A, hPB0_PA, smul_zero, zero_add,
              zeroTerm_of_mem (by simp)]
          · have heq0 : (s ⁻¹' {c}) ∩ {0} = ∅ := by
              ext x
              simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
                iff_false, not_and]
              rintro h1 rfl
              exact hc h1.symm
            have h0 : 0 ∉ s ⁻¹' {c} := by simp [Ne.symm hc]
            rw [TauCeti.ProjValMeasure.proj_congr (pvmOf A) heq0
                  ((s.measurableSet_fiber c).inter (measurableSet_singleton 0))
                  MeasurableSet.empty,
              TauCeti.ProjValMeasure.proj_congr (pvmOf B) heq0
                  ((s.measurableSet_fiber c).inter (measurableSet_singleton 0))
                  MeasurableSet.empty,
              TauCeti.ProjValMeasure.proj_empty, TauCeti.ProjValMeasure.proj_empty,
              zero_mul, smul_zero, zeroTerm_of_notMem h0, zero_add]
        have hsum0 :
            (∑ c ∈ s.range, zeroTerm (s ⁻¹' {c}) (s 0 • nullProj (A : H →L[ℂ] H))) =
            s 0 • nullProj (A : H →L[ℂ] H) := by
          have heq_ite :
              (∑ c ∈ s.range, zeroTerm (s ⁻¹' {c}) (s 0 • nullProj (A : H →L[ℂ] H))) =
              ∑ c ∈ s.range, (if c = s 0 then s 0 • nullProj (A : H →L[ℂ] H) else 0) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hc : c = s 0
            · subst hc
              rw [zeroTerm_of_mem (by simp)]
              simp
            · have h0 : 0 ∉ s ⁻¹' {c} := by simp [Ne.symm hc]
              rw [zeroTerm_of_notMem h0]
              simp [hc]
          rw [heq_ite, Finset.sum_ite_eq' s.range (s 0)]
          simp [s.mem_range_self 0]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsum0]
      have hval := congrFun heq (truncIdSymbol M)
      dsimp only [Φ] at hval
      rw [truncIdSymbol_zero, zero_smul, add_zero] at hval
      exact hval
    have hA_eq_BPA : (A : H →L[ℂ] H) = (B : H →L[ℂ] H) * PA := by
      rw [← hA_int, hAB_int, hB_int]
    have hPA_B : PA * (B : H →L[ℂ] H) = (A : H →L[ℂ] H) := by
      have := congrArg star hA_eq_BPA
      have hPA_sa : star PA = PA :=
        (isStarProjection_iff'.mp (isStarProjection_rangeProj _)).2
      simpa [star_mul, (saOf A).star_eq, (saOf B).star_eq, hPA_sa] using this.symm
    rw [logicLE_iff_mul_eq]
    calc
      (A : H →L[ℂ] H) * (B : H →L[ℂ] H) = ((B : H →L[ℂ] H) * PA) * (B : H →L[ℂ] H) := by
        conv_lhs => rw [hA_eq_BPA]
      _ = (B : H →L[ℂ] H) * (PA * (B : H →L[ℂ] H)) := mul_assoc _ _ _
      _ = (B : H →L[ℂ] H) * (A : H →L[ℂ] H) := by rw [hPA_B]
      _ = (B : H →L[ℂ] H) * (PA * (A : H →L[ℂ] H)) := by
        conv_lhs => rw [← rangeProj_mul_of_isSelfAdjoint (saOf A)]
      _ = ((B : H →L[ℂ] H) * PA) * (A : H →L[ℂ] H) := (mul_assoc _ _ _).symm
      _ = (A : H →L[ℂ] H) * (A : H →L[ℂ] H) := by rw [← hA_eq_BPA]

/-- If `A, B, F ∈ S(H)` satisfy `A ≼ F` and `B ≼ F`, then for any disjoint Borel subsets `Δ₁`
and `Δ₂` of `ℝ` with `0 ∉ Δ₁` and `0 ∉ Δ₂`,
`P^A(Δ₁) * P^B(Δ₂) = P^F(Δ₁) * P_A * P^F(Δ₂) * P_B = P_A * P^F(Δ₁) * P^F(Δ₂) * P_B = 0`. -/
theorem realSpectralPVM_proj_mul_eq_zero_of_logicLE {A B F : selfAdjoint (H →L[ℂ] H)}
    (hAF : logicLE A F) (hBF : logicLE B F)
    {Δ₁ Δ₂ : Set ℝ} (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) (h01 : 0 ∉ Δ₁) (h02 : 0 ∉ Δ₂) :
    ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ₁ hΔ₁ *
      ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ₂ hΔ₂ =
      ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₁ hΔ₁ * rangeProj (A : H →L[ℂ] H) *
        ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₂ hΔ₂ * rangeProj (B : H →L[ℂ] H) ∧
    ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₁ hΔ₁ * rangeProj (A : H →L[ℂ] H) *
        ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₂ hΔ₂ * rangeProj (B : H →L[ℂ] H) =
      rangeProj (A : H →L[ℂ] H) * ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₁ hΔ₁ *
        ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₂ hΔ₂ * rangeProj (B : H →L[ℂ] H) ∧
    rangeProj (A : H →L[ℂ] H) * ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₁ hΔ₁ *
        ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₂ hΔ₂ * rangeProj (B : H →L[ℂ] H) = 0 := by
  have hcomm := commute_rangeProj_realSpectralPVM_of_logicLE hAF Δ₁ hΔ₁
  have h1 :
      ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ₁ hΔ₁ *
        ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ₂ hΔ₂ =
      ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₁ hΔ₁ * rangeProj (A : H →L[ℂ] H) *
        ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₂ hΔ₂ * rangeProj (B : H →L[ℂ] H) := by
    rw [realSpectralPVM_proj_of_notMem_zero_of_logicLE hAF hΔ₁ h01,
      realSpectralPVM_proj_of_notMem_zero_of_logicLE hBF hΔ₂ h02, ← mul_assoc]
  have h2 :
      ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₁ hΔ₁ * rangeProj (A : H →L[ℂ] H) *
        ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₂ hΔ₂ * rangeProj (B : H →L[ℂ] H) =
      rangeProj (A : H →L[ℂ] H) * ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₁ hΔ₁ *
        ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₂ hΔ₂ * rangeProj (B : H →L[ℂ] H) := by
    rw [hcomm.symm]
  have h3 :
      rangeProj (A : H →L[ℂ] H) * ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₁ hΔ₁ *
        ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj Δ₂ hΔ₂ * rangeProj (B : H →L[ℂ] H) = 0 := by
    rw [mul_assoc (rangeProj (A : H →L[ℂ] H)),
      ((F : H →L[ℂ] H).realSpectralPVM F.prop).proj_mul_eq_zero_of_disjoint hΔ₁ hΔ₂ hdisj,
      mul_zero, zero_mul]
  exact ⟨h1, h2, h3⟩

end HilbertSpace

end Papers.arxiv_0904_3954
