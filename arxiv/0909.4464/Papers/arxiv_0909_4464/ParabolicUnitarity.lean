module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Erlangen Program at
   Large-2.5: Induced Representations and Hypercomplex Numbers", arXiv:0909.4464,
   https://arxiv.org/abs/0909.4464, DOI: https://doi.org/10.1007/s00006-012-0373-1. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_0909_4464.ParabolicGeometry

/-!
# Invariant Dual-Half-Plane Measure, Unitarity, and Krein-Type Indefiniteness

Global $\mathrm{SL}_2(\mathbb{R})$-invariance of $\frac{du\,dv}{v^2}$ (`dualHalfPlaneMeasure`),
unitarity of `parabolicComplexIndRep`, `parabolicAlgIndRep`, and `parabolicGeomIndRep`,
positive-definiteness of `complexHalfPlaneInner`, and Krein-type indefiniteness of the dual-number
inner products from Section 7 of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced
Representations and Hypercomplex Numbers* (`arXiv:0909.4464`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_0909_4464.regDomain`, `measurable_dualMoebiusInv`,
  `measurePreserving_dualMoebiusInv`, `integrable_comp_dualMoebiusInv`, and
  `integral_comp_dualMoebiusInv`: global $\mathrm{SL}_2(\mathbb{R})$ invariance of
  `dualHalfPlaneMeasure`.
* `Papers.arxiv_0909_4464.dualIntegral`, `DualIntegrable`, `complexHalfPlaneInner`,
  `algDualHalfPlaneInner`, and `geomDualHalfPlaneInner`: upper-half-plane inner products.
* `Papers.arxiv_0909_4464.unitarity_parabolicComplexIndRep`, `unitarity_parabolicAlgIndRep`, and
  `unitarity_parabolicGeomIndRep`: global unitarity of all three $N'$-induced representations.
* `Papers.arxiv_0909_4464.complexHalfPlaneInner_self_eq_zero_iff`, `sampleBoxFn`, `algNullBoxFn`,
  `geomNullBoxFn`, and `geomNegBoxFn`: positive-definiteness vs. Krein-type indefiniteness.

## Source correspondence

* `eph-wheel-mi.tex`, `arXiv:0909.4464`, Section 7
  (`\label{ex:n-induced}`, `\eqref{eq:inner-product}`, lines 1522–1553).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0909_4464

open Matrix Matrix.SpecialLinearGroup MeasureTheory DualNumber
open scoped MatrixGroups ENNReal

/-! ### 1. Global `SL(2, ℝ)`-invariance of `dualHalfPlaneMeasure` -/

/-- Explicit coordinate formula $(u, v) \mapsto \left(\frac{a u + b}{c u + d},
\frac{v}{(c u + d)^2}\right)$ for `dualMoebiusInv g` with $g^{-1} = \begin{pmatrix} a & b \\
c & d \end{pmatrix}$. -/
theorem dualMoebiusInv_apply (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    dualMoebiusInv g p = ((g⁻¹ 0 0 * p.1 + g⁻¹ 0 1) / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1),
      p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) ^ 2) := by
  rw [dualMoebiusInv_def, sl2BruteAct_def]; simp only [zero_mul, sub_zero]
  refine Prod.ext ?_ rfl
  change (g⁻¹ 0 0 * p.1 + g⁻¹ 0 1) * (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) /
      (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) ^ 2 = (g⁻¹ 0 0 * p.1 + g⁻¹ 0 1) / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)
  by_cases h : g⁻¹ 1 0 * p.1 + g⁻¹ 1 1 = 0
  · rw [h]; simp
  · rw [sq, mul_div_mul_right _ _ h]

/-- Regular open upper-half-plane domain $\{ (u, v) \in \mathbb{R}^2 \mid v > 0 \wedge
M_{10} u + M_{11} \ne 0 \}$ away from the pole line of $M \in \mathrm{SL}_2(\mathbb{R})$. -/
def regDomain (M : SL(2, ℝ)) : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.2 ∧ M 1 0 * p.1 + M 1 1 ≠ 0 }

@[simp] theorem mem_regDomain {M : SL(2, ℝ)} {p : ℝ × ℝ} :
    p ∈ regDomain M ↔ 0 < p.2 ∧ M 1 0 * p.1 + M 1 1 ≠ 0 := Iff.rfl

/-- `dualMoebiusInv g` is Borel measurable on $\mathbb{R} \times \mathbb{R}$ for every
$g \in \mathrm{SL}_2(\mathbb{R})$. -/
@[fun_prop] theorem measurable_dualMoebiusInv (g : SL(2, ℝ)) : Measurable (dualMoebiusInv g) := by
  rw [funext (dualMoebiusInv_apply g)]; fun_prop

private lemma measurableSet_regDomain (M : SL(2, ℝ)) : MeasurableSet (regDomain M) :=
  ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_ne.preimage ((continuous_const.mul continuous_fst).add continuous_const))).measurableSet

private lemma sl2_det_eq (M : SL(2, ℝ)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.prop; rwa [Matrix.det_fin_two] at h

private lemma sl2_inv_entries (g : SL(2, ℝ)) :
    g 0 0 = g⁻¹ 1 1 ∧ g 0 1 = -g⁻¹ 0 1 ∧ g 1 0 = -g⁻¹ 1 0 ∧ g 1 1 = g⁻¹ 0 0 := by
  have h := Matrix.SpecialLinearGroup.coe_inv g; rw [Matrix.adjugate_fin_two] at h
  have h00 : g⁻¹ 0 0 = g 1 1 := by simpa using congr_fun (congr_fun h 0) 0
  have h01 : g⁻¹ 0 1 = -g 0 1 := by simpa using congr_fun (congr_fun h 0) 1
  have h10 : g⁻¹ 1 0 = -g 1 0 := by simpa using congr_fun (congr_fun h 1) 0
  have h11 : g⁻¹ 1 1 = g 0 0 := by simpa using congr_fun (congr_fun h 1) 1
  exact ⟨h11.symm, by linarith, by linarith, h00.symm⟩

private lemma volume_upperHalf_diff_regDomain (M : SL(2, ℝ)) :
    volume ({ p : ℝ × ℝ | 0 < p.2 } \ regDomain M) = 0 := by
  refine measure_mono_null (t := { p : ℝ × ℝ | M 1 0 * p.1 + M 1 1 = 0 })
    (fun p hp ↦ not_ne_iff.mp fun hne ↦ hp.2 ⟨hp.1, hne⟩) ?_
  by_cases hc : M 1 0 = 0
  · have hd : M 1 1 ≠ 0 := fun hd0 ↦ by have hdet := sl2_det_eq M; simp [hc, hd0] at hdet
    have hemp : { p : ℝ × ℝ | M 1 0 * p.1 + M 1 1 = 0 } = ∅ := by ext p; simp [hc, hd]
    simp [hemp]
  · refine measure_mono_null (t := ({-M 1 1 / M 1 0} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
      (fun p hp ↦ ⟨Set.mem_singleton_iff.mpr ((eq_div_iff hc).mpr
        (by linarith [Set.mem_ofPred_eq.mp hp])), trivial⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma dualHalfPlaneMeasure_compl_regDomain (M : SL(2, ℝ)) :
    dualHalfPlaneMeasure (regDomain M)ᶜ = 0 := by
  have hm_low : MeasurableSet { p : ℝ × ℝ | ¬ 0 < p.2 } :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.compl
  have hlow : dualHalfPlaneMeasure { p : ℝ × ℝ | ¬ 0 < p.2 } = 0 := by
    have hemp : { p : ℝ × ℝ | ¬ 0 < p.2 } ∩ { p : ℝ × ℝ | 0 < p.2 } = ∅ := by ext p; simp
    rw [dualHalfPlaneMeasure_def, withDensity_apply _ hm_low, Measure.restrict_restrict hm_low,
      hemp]
    simp
  have hsub : (regDomain M)ᶜ ⊆
      { p : ℝ × ℝ | ¬ 0 < p.2 } ∪ ({ p : ℝ × ℝ | 0 < p.2 } \ regDomain M) := fun p hp ↦
    if hv : 0 < p.2 then Or.inr ⟨hv, hp⟩ else Or.inl hv
  refine measure_mono_null hsub (measure_union_null hlow ?_)
  have hm : MeasurableSet ({ p : ℝ × ℝ | 0 < p.2 } \ regDomain M) :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.diff (measurableSet_regDomain M)
  rw [dualHalfPlaneMeasure_def, withDensity_apply _ hm, Measure.restrict_restrict hm,
    Measure.restrict_eq_zero.mpr (measure_mono_null Set.inter_subset_left
      (volume_upperHalf_diff_regDomain M)), lintegral_zero_measure]

/-- Almost every point with respect to `dualHalfPlaneMeasure` belongs to `regDomain M`. -/
theorem ae_mem_regDomain (M : SL(2, ℝ)) : ∀ᵐ p ∂dualHalfPlaneMeasure, p ∈ regDomain M :=
  mem_ae_iff.mpr (dualHalfPlaneMeasure_compl_regDomain M)

private lemma dualHalfPlaneMeasure_apply_regDomain (M : SL(2, ℝ)) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) :
    dualHalfPlaneMeasure s = ∫⁻ p in s ∩ regDomain M, ENNReal.ofReal (1 / p.2 ^ 2) ∂volume := by
  have hs_diff : dualHalfPlaneMeasure (s \ regDomain M) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl s (regDomain M))
      (dualHalfPlaneMeasure_compl_regDomain M)
  have hmr : MeasurableSet (s ∩ regDomain M) := hs.inter (measurableSet_regDomain M)
  have hsub : s ∩ regDomain M ⊆ { p : ℝ × ℝ | 0 < p.2 } := fun _ hp ↦ hp.2.1
  have hu := measure_inter_add_sdiff s (measurableSet_regDomain M) (μ := dualHalfPlaneMeasure)
  rw [hs_diff, add_zero] at hu
  rw [← hu, dualHalfPlaneMeasure_def, withDensity_apply _ hmr, Measure.restrict_restrict hmr,
    Set.inter_eq_left.mpr hsub]

private lemma denom_dualMoebiusInv {g : SL(2, ℝ)} {p : ℝ × ℝ} (hp : p ∈ regDomain g⁻¹) :
    g 1 0 * (dualMoebiusInv g p).1 + g 1 1 = 1 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) := by
  obtain ⟨-, -, hg10, hg11⟩ := sl2_inv_entries g
  rw [dualMoebiusInv_apply, hg10, hg11, eq_div_iff hp.2, add_mul, mul_assoc,
    div_mul_cancel₀ _ hp.2]
  linear_combination sl2_det_eq g⁻¹

/-- `dualMoebiusInv g` maps `regDomain g⁻¹` into `regDomain g`. -/
theorem dualMoebiusInv_mem_regDomain {g : SL(2, ℝ)} {p : ℝ × ℝ} (hp : p ∈ regDomain g⁻¹) :
    dualMoebiusInv g p ∈ regDomain g :=
  ⟨by rw [dualMoebiusInv_apply]; exact div_pos hp.1 (sq_pos_of_ne_zero hp.2),
    by rw [denom_dualMoebiusInv hp]; exact one_div_ne_zero hp.2⟩

/-- `dualMoebiusInv g⁻¹` is the pointwise left inverse of `dualMoebiusInv g` on `regDomain g⁻¹`. -/
theorem dualMoebiusInv_inv_apply {g : SL(2, ℝ)} {p : ℝ × ℝ} (hp : p ∈ regDomain g⁻¹) :
    dualMoebiusInv g⁻¹ (dualMoebiusInv g p) = p := by
  obtain ⟨hg00, hg01, -, -⟩ := sl2_inv_entries g
  have hden : (g⁻¹)⁻¹ 1 0 * (dualMoebiusInv g p).1 + (g⁻¹)⁻¹ 1 1 =
      1 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) := by simpa [inv_inv] using denom_dualMoebiusInv hp
  rw [dualMoebiusInv_apply g⁻¹, hden]; simp only [inv_inv, hg00, hg01]; rw [dualMoebiusInv_apply g]
  ext
  · change (g⁻¹ 1 1 * ((g⁻¹ 0 0 * p.1 + g⁻¹ 0 1) / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)) + -g⁻¹ 0 1) /
        (1 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)) = p.1
    rw [one_div, div_inv_eq_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hp.2]
    linear_combination p.1 * sl2_det_eq g⁻¹
  · change p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) ^ 2 / (1 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)) ^ 2 = p.2
    rw [one_div, inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hp.2)]

private def dualMoebiusInvFDeriv (g : SL(2, ℝ)) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let c := g⁻¹ 1 0; let den := c * p.1 + g⁻¹ 1 1
  ((1 / den ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (p.2 • ((-(2 * den ^ (2 - 1) * c) / (den ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (den ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_dualMoebiusInv {g : SL(2, ℝ)} {p : ℝ × ℝ} (hp : p ∈ regDomain g⁻¹) :
    HasFDerivAt (dualMoebiusInv g) (dualMoebiusInvFDeriv g p) p := by
  let a := g⁻¹ 0 0; let b := g⁻¹ 0 1; let c := g⁻¹ 1 0; let d := g⁻¹ 1 1; let den := c * p.1 + d
  have hnum : HasDerivAt (fun u : ℝ ↦ a * u + b) a p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul a).add_const b
  have hden_d : HasDerivAt (fun u : ℝ ↦ c * u + d) c p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul c).add_const d
  have hu₁ : HasDerivAt (fun u : ℝ ↦ (a * u + b) / (c * u + d)) (1 / den ^ 2) p.1 := by
    convert hnum.fun_div hden_d hp.2 using 1
    congr 1; dsimp only [den, a, b, c, d]; linear_combination -(sl2_det_eq g⁻¹)
  have hf₁ := hu₁.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  have hu₂ := (hden_d.pow 2).inv (pow_ne_zero 2 hp.2)
  have hf₂_mul := (hasFDerivAt_snd (𝕜 := ℝ)).fun_mul
    (hu₂.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ)))
  have hf₂ : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 / (c * q.1 + d) ^ 2)
      (p.2 • ((-(2 * den ^ (2 - 1) * c) / (den ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (den ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simp only [div_eq_mul_inv]; exact hf₂_mul
  rw [funext (dualMoebiusInv_apply g)]; exact hf₁.prodMk hf₂

private lemma det_dualMoebiusInvFDeriv (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    (dualMoebiusInvFDeriv g p).det = 1 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) ^ 4 := by
  let L := dualMoebiusInvFDeriv g p
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
  have hdet : L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b, Module.Basis.coe_ofEquivFun,
      Module.Basis.ofEquivFun_repr_apply, LinearEquiv.finTwoArrow]
  let den := g⁻¹ 1 0 * p.1 + g⁻¹ 1 1
  have h10_1 : (L (1, 0)).1 = 1 / den ^ 2 := by simp [L, dualMoebiusInvFDeriv, den]
  have h01_1 : (L (0, 1)).1 = 0 := by simp [L, dualMoebiusInvFDeriv]
  have h01_2 : (L (0, 1)).2 = (den ^ 2)⁻¹ := by simp [L, dualMoebiusInvFDeriv, den]
  rw [hdet, h10_1, h01_1, h01_2, zero_mul, sub_zero, one_div, ← mul_inv, ← pow_add, ← one_div]

/-- Global $\mathrm{SL}_2(\mathbb{R})$-invariance of `dualHalfPlaneMeasure`:
`dualMoebiusInv g` preserves $\frac{du\,dv}{v^2}$ on $\mathbb{R} \times \mathbb{R}$ for every
$g \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem measurePreserving_dualMoebiusInv (g : SL(2, ℝ)) :
    MeasurePreserving (dualMoebiusInv g) dualHalfPlaneMeasure dualHalfPlaneMeasure := by
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨measurable_dualMoebiusInv g, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_dualMoebiusInv g) hs,
    dualHalfPlaneMeasure_apply_regDomain g⁻¹ (hs.preimage (measurable_dualMoebiusInv g)),
    dualHalfPlaneMeasure_apply_regDomain g hs]
  let E : Set (ℝ × ℝ) := dualMoebiusInv g ⁻¹' s ∩ regDomain g⁻¹
  have hE : MeasurableSet E :=
    (hs.preimage (measurable_dualMoebiusInv g)).inter (measurableSet_regDomain g⁻¹)
  have himg : dualMoebiusInv g '' E = s ∩ regDomain g := by
    ext q; constructor
    · rintro ⟨p, ⟨hps, hpr⟩, rfl⟩; exact ⟨hps, dualMoebiusInv_mem_regDomain hpr⟩
    · rintro ⟨hqs, hqr⟩
      have hqr' : q ∈ regDomain (g⁻¹)⁻¹ := by simpa [inv_inv] using hqr
      have hp_eq : dualMoebiusInv g (dualMoebiusInv g⁻¹ q) = q := by
        simpa [inv_inv] using dualMoebiusInv_inv_apply hqr'
      exact ⟨dualMoebiusInv g⁻¹ q,
        ⟨by simpa [Set.mem_preimage, hp_eq] using hqs, dualMoebiusInv_mem_regDomain hqr'⟩, hp_eq⟩
  have hinj : Set.InjOn (dualMoebiusInv g) E := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rw [← dualMoebiusInv_inv_apply hp₁.2, heq, dualMoebiusInv_inv_apply hp₂.2]
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE
    (fun p hp ↦ (hasFDerivAt_dualMoebiusInv hp.2).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hE fun p hp ↦ ?_
  have hden_ne : g⁻¹ 1 0 * p.1 + g⁻¹ 1 1 ≠ 0 := hp.2.2
  have hdet_nonneg : 0 ≤ (dualMoebiusInvFDeriv g p).det := by
    rw [det_dualMoebiusInvFDeriv]; positivity
  rw [abs_of_nonneg hdet_nonneg, det_dualMoebiusInvFDeriv, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [dualMoebiusInv_apply]; dsimp only
  have hp2_ne : p.2 ≠ 0 := hp.2.1.ne'; field_simp [hden_ne, hp2_ne]

/-- Precomposition with `dualMoebiusInv g` preserves integrability with respect to
`dualHalfPlaneMeasure` for every $g \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem integrable_comp_dualMoebiusInv {E : Type*} [NormedAddCommGroup E] (g : SL(2, ℝ))
    (f : ℝ × ℝ → E) :
    Integrable (fun p ↦ f (dualMoebiusInv g p)) dualHalfPlaneMeasure ↔
      Integrable f dualHalfPlaneMeasure := by
  refine ⟨fun hfg ↦ ?_,
    fun hf ↦ (measurePreserving_dualMoebiusInv g).integrable_comp_of_integrable hf⟩
  refine ((measurePreserving_dualMoebiusInv g⁻¹).integrable_comp_of_integrable hfg).congr ?_
  filter_upwards [ae_mem_regDomain g] with p hp
  have hp' : p ∈ regDomain (g⁻¹)⁻¹ := by simpa [inv_inv] using hp
  have hid : dualMoebiusInv g (dualMoebiusInv g⁻¹ p) = p := by
    simpa [inv_inv] using dualMoebiusInv_inv_apply hp'
  simp only [Function.comp_apply, hid]

/-- Global $\mathrm{SL}_2(\mathbb{R})$-invariance of the Bochner integral against
`dualHalfPlaneMeasure` for arbitrary Banach-space-valued functions. -/
theorem integral_comp_dualMoebiusInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SL(2, ℝ)) (f : ℝ × ℝ → E) :
    ∫ p, f (dualMoebiusInv g p) ∂dualHalfPlaneMeasure = ∫ p, f p ∂dualHalfPlaneMeasure := by
  by_cases hf : Integrable f dualHalfPlaneMeasure
  · have hmp := measurePreserving_dualMoebiusInv g
    have hfm : AEStronglyMeasurable f (Measure.map (dualMoebiusInv g) dualHalfPlaneMeasure) := by
      rw [hmp.map_eq]; exact hf.aestronglyMeasurable
    rw [← MeasureTheory.integral_map (measurable_dualMoebiusInv g).aemeasurable hfm, hmp.map_eq]
  · rw [integral_undef (mt (integrable_comp_dualMoebiusInv g f).mp hf), integral_undef hf]

/-! ### 2. Dual-number integration and unitarity of parabolic induced representations -/

/-- Componentwise Bochner integral $\int_{\mathbb{R}^2_+} F(w)\,\frac{du\,dv}{v^2}$ of a
dual-number-valued function with respect to `dualHalfPlaneMeasure`. -/
def dualIntegral (F : ℝ × ℝ → DualNumber ℝ) : DualNumber ℝ :=
  ⟨∫ p, (F p).fst ∂dualHalfPlaneMeasure, ∫ p, (F p).snd ∂dualHalfPlaneMeasure⟩

/-- Componentwise integrability of a `DualNumber ℝ`-valued function with respect to
`dualHalfPlaneMeasure`. -/
def DualIntegrable (F : ℝ × ℝ → DualNumber ℝ) : Prop :=
  Integrable (fun p ↦ (F p).fst) dualHalfPlaneMeasure ∧
    Integrable (fun p ↦ (F p).snd) dualHalfPlaneMeasure

@[simp] theorem fst_dualIntegral (F : ℝ × ℝ → DualNumber ℝ) :
    (dualIntegral F).fst = ∫ p, (F p).fst ∂dualHalfPlaneMeasure := rfl
@[simp] theorem snd_dualIntegral (F : ℝ × ℝ → DualNumber ℝ) :
    (dualIntegral F).snd = ∫ p, (F p).snd ∂dualHalfPlaneMeasure := rfl
theorem dualIntegrable_iff (F : ℝ × ℝ → DualNumber ℝ) :
    DualIntegrable F ↔ Integrable (fun p ↦ (F p).fst) dualHalfPlaneMeasure ∧
      Integrable (fun p ↦ (F p).snd) dualHalfPlaneMeasure := Iff.rfl

/-- Precomposition with `dualMoebiusInv g` preserves `dualIntegral`. -/
theorem dualIntegral_comp_dualMoebiusInv (g : SL(2, ℝ)) (F : ℝ × ℝ → DualNumber ℝ) :
    dualIntegral (fun p ↦ F (dualMoebiusInv g p)) = dualIntegral F :=
  TrivSqZeroExt.ext (integral_comp_dualMoebiusInv g (fun q ↦ (F q).fst))
    (integral_comp_dualMoebiusInv g (fun q ↦ (F q).snd))

/-- Precomposition with `dualMoebiusInv g` preserves `DualIntegrable`. -/
theorem dualIntegrable_comp_dualMoebiusInv (g : SL(2, ℝ)) (F : ℝ × ℝ → DualNumber ℝ) :
    DualIntegrable (fun p ↦ F (dualMoebiusInv g p)) ↔ DualIntegrable F :=
  and_congr (integrable_comp_dualMoebiusInv g (fun q ↦ (F q).fst))
    (integrable_comp_dualMoebiusInv g (fun q ↦ (F q).snd))

/-- Complex-valued upper-half-plane inner product
$\langle f_1, f_2 \rangle_{\mathbb{C}} = \int_{\mathbb{R}^2_+} f_1(w) \overline{f_2(w)}\,
\frac{du\,dv}{v^2}$. -/
def complexHalfPlaneInner (f₁ f₂ : ℝ × ℝ → ℂ) : ℂ :=
  ∫ p, f₁ p * star (f₂ p) ∂dualHalfPlaneMeasure

/-- Algebraic dual-number upper-half-plane inner product using standard dual-number multiplication
and `dualAlgConj`. -/
def algDualHalfPlaneInner (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) : DualNumber ℝ :=
  dualIntegral (fun p ↦ f₁ p * dualAlgConj (f₂ p))

/-- Geometric dual-number upper-half-plane inner product using `parabolicMulN` and `parabolicConj`.
-/
def geomDualHalfPlaneInner (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) : DualNumber ℝ :=
  dualIntegral (fun p ↦ parabolicMulN (f₁ p) (parabolicConj (f₂ p)))

theorem complexHalfPlaneInner_def (f₁ f₂ : ℝ × ℝ → ℂ) :
    complexHalfPlaneInner f₁ f₂ = ∫ p, f₁ p * star (f₂ p) ∂dualHalfPlaneMeasure := rfl
theorem algDualHalfPlaneInner_def (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    algDualHalfPlaneInner f₁ f₂ = dualIntegral (fun p ↦ f₁ p * dualAlgConj (f₂ p)) := rfl
theorem geomDualHalfPlaneInner_def (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    geomDualHalfPlaneInner f₁ f₂ =
      dualIntegral (fun p ↦ parabolicMulN (f₁ p) (parabolicConj (f₂ p))) := rfl

/-- Conjugate symmetry of `complexHalfPlaneInner`. -/
theorem complexHalfPlaneInner_comm_star (f₁ f₂ : ℝ × ℝ → ℂ) :
    complexHalfPlaneInner f₂ f₁ = star (complexHalfPlaneInner f₁ f₂) := by
  rw [complexHalfPlaneInner_def, complexHalfPlaneInner_def]
  have hpt : (fun p ↦ f₂ p * star (f₁ p)) = fun p ↦ star (f₁ p * star (f₂ p)) := by
    ext p; simp [mul_comm]
  rw [hpt]; exact integral_conj

/-- Conjugate symmetry of `algDualHalfPlaneInner` with respect to `dualAlgConj`. -/
theorem algDualHalfPlaneInner_comm_conj (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    algDualHalfPlaneInner f₂ f₁ = dualAlgConj (algDualHalfPlaneInner f₁ f₂) := by
  refine TrivSqZeroExt.ext (by simp [algDualHalfPlaneInner_def, mul_comm]) ?_
  simp only [algDualHalfPlaneInner_def, snd_dualIntegral, snd_dualAlgConj, DualNumber.snd_mul,
    fst_dualAlgConj]
  rw [← integral_neg]; congr 1; ext p; ring

/-- Conjugate symmetry of `geomDualHalfPlaneInner` with respect to `parabolicConj`. -/
theorem geomDualHalfPlaneInner_comm_conj (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    geomDualHalfPlaneInner f₂ f₁ = parabolicConj (geomDualHalfPlaneInner f₁ f₂) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [geomDualHalfPlaneInner_def, fst_dualIntegral, fst_parabolicConj, fst_parabolicMulN]
    rw [← integral_neg]; congr 1; ext p; ring
  · simp only [geomDualHalfPlaneInner_def, snd_dualIntegral, snd_parabolicConj, snd_parabolicMulN,
      fst_parabolicConj]
    congr 1; ext p; ring

private lemma exp_I_mul_star (s : ℝ) :
    Complex.exp (Complex.I * (s : ℂ)) * star (Complex.exp (Complex.I * (s : ℂ))) = 1 := by
  have hstar : star (Complex.exp (Complex.I * (s : ℂ))) = Complex.exp (-(Complex.I * (s : ℂ))) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; simp
  rw [hstar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- Pointwise algebraic unitarity $e^{\varepsilon s} \overline{e^{\varepsilon s}} = 1$ of
`parabolicAlgExp`. -/
@[simp] theorem parabolicAlgExp_mul_conj (s : ℝ) :
    parabolicAlgExp s * dualAlgConj (parabolicAlgExp s) = 1 :=
  TrivSqZeroExt.ext (by simp [parabolicAlgExp_def]) (by simp [parabolicAlgExp_def])

private lemma parabolicComplexIndRep_mul_star (τ : ℝ) (g : SL(2, ℝ)) (f₁ f₂ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) :
    parabolicComplexIndRep τ g f₁ p * star (parabolicComplexIndRep τ g f₂ p) =
      f₁ (dualMoebiusInv g p) * star (f₂ (dualMoebiusInv g p)) := by
  rw [parabolicComplexIndRep_def, parabolicComplexIndRep_def]
  let s : ℝ := τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)
  have hcast :
      (τ : ℂ) * (g⁻¹ 1 0 : ℂ) * (p.2 : ℂ) / ((g⁻¹ 1 0 : ℂ) * (p.1 : ℂ) + (g⁻¹ 1 1 : ℂ)) =
        (s : ℂ) := by dsimp only [s]; push_cast; rfl
  rw [hcast, star_mul]
  calc (Complex.exp (Complex.I * (s : ℂ)) * f₁ (dualMoebiusInv g p)) *
          (star (f₂ (dualMoebiusInv g p)) * star (Complex.exp (Complex.I * (s : ℂ))))
      = (Complex.exp (Complex.I * (s : ℂ)) * star (Complex.exp (Complex.I * (s : ℂ)))) *
          (f₁ (dualMoebiusInv g p) * star (f₂ (dualMoebiusInv g p))) := by ring
    _ = f₁ (dualMoebiusInv g p) * star (f₂ (dualMoebiusInv g p)) := by rw [exp_I_mul_star, one_mul]

private lemma parabolicAlgIndRep_mul_conj (τ : ℝ) (g : SL(2, ℝ)) (f₁ f₂ : ℝ × ℝ → DualNumber ℝ)
    (p : ℝ × ℝ) :
    parabolicAlgIndRep τ g f₁ p * dualAlgConj (parabolicAlgIndRep τ g f₂ p) =
      f₁ (dualMoebiusInv g p) * dualAlgConj (f₂ (dualMoebiusInv g p)) := by
  rw [parabolicAlgIndRep_def, parabolicAlgIndRep_def, map_mul]
  set s : ℝ := τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)
  calc (parabolicAlgExp s * f₁ (dualMoebiusInv g p)) *
          (dualAlgConj (parabolicAlgExp s) * dualAlgConj (f₂ (dualMoebiusInv g p)))
      = (parabolicAlgExp s * dualAlgConj (parabolicAlgExp s)) *
          (f₁ (dualMoebiusInv g p) * dualAlgConj (f₂ (dualMoebiusInv g p))) := by ring
    _ = f₁ (dualMoebiusInv g p) * dualAlgConj (f₂ (dualMoebiusInv g p)) := by
        rw [parabolicAlgExp_mul_conj, one_mul]

private lemma parabolicGeomIndRep_eq_parabolicRotN_aux (τ : ℝ) (g : SL(2, ℝ))
    (f : ℝ × ℝ → DualNumber ℝ) (p : ℝ × ℝ) :
    parabolicGeomIndRep τ g f p =
      parabolicRotN (τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)) (f (dualMoebiusInv g p)) := by
  rw [parabolicGeomIndRep_def, parabolicRotN_eq_mul_add]
  let s : ℝ := τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)
  dsimp only; congr 1; refine TrivSqZeroExt.ext ?_ ?_
  · change s = (TrivSqZeroExt.inl s + s ^ 2 • DualNumber.eps : DualNumber ℝ).fst; simp
  · change s ^ 2 = (TrivSqZeroExt.inl s + s ^ 2 • DualNumber.eps : DualNumber ℝ).snd; simp

private lemma parabolicGeomIndRep_mul_conj (τ : ℝ) (g : SL(2, ℝ)) (f₁ f₂ : ℝ × ℝ → DualNumber ℝ)
    (p : ℝ × ℝ) :
    parabolicMulN (parabolicGeomIndRep τ g f₁ p)
        (parabolicConj (parabolicGeomIndRep τ g f₂ p)) =
      parabolicMulN (f₁ (dualMoebiusInv g p)) (parabolicConj (f₂ (dualMoebiusInv g p))) := by
  rw [parabolicGeomIndRep_eq_parabolicRotN_aux, parabolicGeomIndRep_eq_parabolicRotN_aux,
    parabolicMulN_rot_conj]

/-- Unitarity of `parabolicComplexIndRep` on the dual upper half-plane for all $\tau \in
\mathbb{R}$, $g \in \mathrm{SL}_2(\mathbb{R})$, and $f_1, f_2 : \mathbb{R} \times \mathbb{R} \to
\mathbb{C}$. -/
theorem unitarity_parabolicComplexIndRep (τ : ℝ) (g : SL(2, ℝ)) (f₁ f₂ : ℝ × ℝ → ℂ) :
    complexHalfPlaneInner (parabolicComplexIndRep τ g f₁) (parabolicComplexIndRep τ g f₂) =
      complexHalfPlaneInner f₁ f₂ := by
  simp only [complexHalfPlaneInner_def, parabolicComplexIndRep_mul_star]
  exact integral_comp_dualMoebiusInv g (fun q ↦ f₁ q * star (f₂ q))

/-- `parabolicComplexIndRep` preserves integrability of the Hermitian inner-product integrand. -/
theorem integrable_parabolicComplexIndRep_inner_iff (τ : ℝ) (g : SL(2, ℝ)) (f₁ f₂ : ℝ × ℝ → ℂ) :
    Integrable (fun p ↦ parabolicComplexIndRep τ g f₁ p * star (parabolicComplexIndRep τ g f₂ p))
        dualHalfPlaneMeasure ↔
      Integrable (fun p ↦ f₁ p * star (f₂ p)) dualHalfPlaneMeasure := by
  simp only [parabolicComplexIndRep_mul_star]
  exact integrable_comp_dualMoebiusInv g (fun q ↦ f₁ q * star (f₂ q))

/-- Unitarity of `parabolicAlgIndRep` with respect to `algDualHalfPlaneInner` for all $\tau \in
\mathbb{R}$, $g \in \mathrm{SL}_2(\mathbb{R})$, and $f_1, f_2$. -/
theorem unitarity_parabolicAlgIndRep (τ : ℝ) (g : SL(2, ℝ)) (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    algDualHalfPlaneInner (parabolicAlgIndRep τ g f₁) (parabolicAlgIndRep τ g f₂) =
      algDualHalfPlaneInner f₁ f₂ := by
  simp only [algDualHalfPlaneInner_def, parabolicAlgIndRep_mul_conj]
  exact dualIntegral_comp_dualMoebiusInv g (fun q ↦ f₁ q * dualAlgConj (f₂ q))

/-- `parabolicAlgIndRep` preserves `DualIntegrable` of the algebraic inner-product integrand. -/
theorem dualIntegrable_parabolicAlgIndRep_inner_iff (τ : ℝ) (g : SL(2, ℝ))
    (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    DualIntegrable (fun p ↦ parabolicAlgIndRep τ g f₁ p * dualAlgConj (parabolicAlgIndRep τ g f₂ p))
      ↔ DualIntegrable (fun p ↦ f₁ p * dualAlgConj (f₂ p)) := by
  simp only [parabolicAlgIndRep_mul_conj]
  exact dualIntegrable_comp_dualMoebiusInv g (fun q ↦ f₁ q * dualAlgConj (f₂ q))

/-- Unitarity of `parabolicGeomIndRep` with respect to `geomDualHalfPlaneInner` for all $\tau \in
\mathbb{R}$, $g \in \mathrm{SL}_2(\mathbb{R})$, and $f_1, f_2$. -/
theorem unitarity_parabolicGeomIndRep (τ : ℝ) (g : SL(2, ℝ)) (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    geomDualHalfPlaneInner (parabolicGeomIndRep τ g f₁) (parabolicGeomIndRep τ g f₂) =
      geomDualHalfPlaneInner f₁ f₂ := by
  simp only [geomDualHalfPlaneInner_def, parabolicGeomIndRep_mul_conj]
  exact dualIntegral_comp_dualMoebiusInv g (fun q ↦ parabolicMulN (f₁ q) (parabolicConj (f₂ q)))

/-- `parabolicGeomIndRep` preserves `DualIntegrable` of the geometric inner-product integrand. -/
theorem dualIntegrable_parabolicGeomIndRep_inner_iff (τ : ℝ) (g : SL(2, ℝ))
    (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    DualIntegrable (fun p ↦ parabolicMulN (parabolicGeomIndRep τ g f₁ p)
        (parabolicConj (parabolicGeomIndRep τ g f₂ p))) ↔
      DualIntegrable (fun p ↦ parabolicMulN (f₁ p) (parabolicConj (f₂ p))) := by
  simp only [parabolicGeomIndRep_mul_conj]
  exact dualIntegrable_comp_dualMoebiusInv g (fun q ↦ parabolicMulN (f₁ q) (parabolicConj (f₂ q)))

/-! ### 3. Positive-definiteness vs. Krein-type indefiniteness and non-vacuity -/

/-- Self-inner-product identity expressing `complexHalfPlaneInner f f` as the real integral
$\int_{\mathbb{R}^2_+} \lVert f(p) \rVert^2\,\frac{du\,dv}{v^2}$ coerced to $\mathbb{C}$. -/
theorem complexHalfPlaneInner_self_eq_ofReal (f : ℝ × ℝ → ℂ) :
    complexHalfPlaneInner f f = ((∫ p, ‖f p‖ ^ 2 ∂dualHalfPlaneMeasure : ℝ) : ℂ) := by
  rw [complexHalfPlaneInner_def, ← integral_complex_ofReal]
  congr 1; ext p; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Nonnegativity of the real part of `complexHalfPlaneInner f f`. -/
theorem re_complexHalfPlaneInner_self_nonneg (f : ℝ × ℝ → ℂ) :
    0 ≤ (complexHalfPlaneInner f f).re := by
  rw [complexHalfPlaneInner_self_eq_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun p ↦ sq_nonneg ‖f p‖

/-- Vanishing of the imaginary part of `complexHalfPlaneInner f f`. -/
@[simp] theorem im_complexHalfPlaneInner_self (f : ℝ × ℝ → ℂ) :
    (complexHalfPlaneInner f f).im = 0 := by
  rw [complexHalfPlaneInner_self_eq_ofReal, Complex.ofReal_im]

/-- Positive-definiteness of `complexHalfPlaneInner`: for any square-integrable $f$,
$\langle f, f \rangle_{\mathbb{C}} = 0$ iff $f = 0$ almost everywhere wrt `dualHalfPlaneMeasure`. -/
theorem complexHalfPlaneInner_self_eq_zero_iff {f : ℝ × ℝ → ℂ}
    (hf : Integrable (fun p ↦ ‖f p‖ ^ 2) dualHalfPlaneMeasure) :
    complexHalfPlaneInner f f = 0 ↔ f =ᵐ[dualHalfPlaneMeasure] 0 := by
  rw [complexHalfPlaneInner_self_eq_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun p ↦ sq_nonneg ‖f p‖) hf]
  exact ⟨fun h ↦ h.mono fun _ hp ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hp),
    fun h ↦ h.mono fun _ hp ↦ by simp [hp]⟩

/-- Compact test rectangle $[0, 1] \times [1, 2] \subset \{ (u, v) \in \mathbb{R}^2 \mid v > 0 \}$.
-/
def sampleBox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2

private lemma measurableSet_sampleBox : MeasurableSet sampleBox :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma volume_sampleBox : volume sampleBox = 1 := by
  change volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) = 1
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num

/-- Positive finite bounds $\frac{1}{4} \le \mu([0, 1] \times [1, 2]) \le 1$ for
`dualHalfPlaneMeasure` on `sampleBox`. -/
theorem dualHalfPlaneMeasure_sampleBox_bounds :
    ENNReal.ofReal (1 / 4 : ℝ) ≤ dualHalfPlaneMeasure sampleBox ∧
      dualHalfPlaneMeasure sampleBox ≤ 1 := by
  have hsub : sampleBox ⊆ { p : ℝ × ℝ | 0 < p.2 } := fun _ hp ↦ lt_of_lt_of_le zero_lt_one hp.2.1
  rw [dualHalfPlaneMeasure_def, withDensity_apply _ measurableSet_sampleBox,
    Measure.restrict_restrict measurableSet_sampleBox, Set.inter_eq_left.mpr hsub]
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (1 / 4 : ℝ)
        = ∫⁻ _ in sampleBox, ENNReal.ofReal (1 / 4 : ℝ) ∂volume := by
            rw [setLIntegral_const, volume_sampleBox, mul_one]
      _ ≤ ∫⁻ p in sampleBox, ENNReal.ofReal (1 / p.2 ^ 2) ∂volume :=
            setLIntegral_mono' measurableSet_sampleBox fun p hp ↦ ENNReal.ofReal_le_ofReal
              (div_le_div_of_nonneg_left zero_le_one
                (by have := hp.2.1; positivity) (by nlinarith [hp.2.1, hp.2.2]))
  · calc ∫⁻ p in sampleBox, ENNReal.ofReal (1 / p.2 ^ 2) ∂volume
        ≤ ∫⁻ _ in sampleBox, (1 : ℝ≥0∞) ∂volume :=
            setLIntegral_mono' measurableSet_sampleBox fun p hp ↦ by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal
                (div_le_one_of_le₀ (by nlinarith [hp.2.1]) (sq_nonneg p.2))
      _ = 1 := by rw [setLIntegral_const, volume_sampleBox, mul_one]

private lemma toReal_dualHalfPlaneMeasure_sampleBox_pos :
    0 < (dualHalfPlaneMeasure sampleBox).toReal := by
  obtain ⟨hlo, hhi⟩ := dualHalfPlaneMeasure_sampleBox_bounds
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos hlo).ne' (lt_of_le_of_lt hhi ENNReal.one_lt_top).ne

private lemma integrable_indicator_sampleBox {E : Type*} [NormedAddCommGroup E] (c : E) :
    Integrable (sampleBox.indicator fun _ ↦ c) dualHalfPlaneMeasure :=
  (integrable_indicator_iff measurableSet_sampleBox).mpr
    (integrableOn_const (lt_of_le_of_lt dualHalfPlaneMeasure_sampleBox_bounds.2
      ENNReal.one_lt_top).ne)

private lemma dualIntegrable_indicator_sampleBox (c : DualNumber ℝ) :
    DualIntegrable (sampleBox.indicator fun _ ↦ c) := by
  have h1 : (fun p ↦ (sampleBox.indicator (fun _ ↦ c) p).fst) =
      sampleBox.indicator (fun _ ↦ c.fst) := by ext p; by_cases hp : p ∈ sampleBox <;> simp [hp]
  have h2 : (fun p ↦ (sampleBox.indicator (fun _ ↦ c) p).snd) =
      sampleBox.indicator (fun _ ↦ c.snd) := by ext p; by_cases hp : p ∈ sampleBox <;> simp [hp]
  exact ⟨h1 ▸ integrable_indicator_sampleBox c.fst, h2 ▸ integrable_indicator_sampleBox c.snd⟩

private lemma not_ae_zero_indicator_sampleBox {α : Type*} [Zero α] {c : α} (hc : c ≠ 0) :
    ¬ ((sampleBox.indicator fun _ ↦ c) =ᵐ[dualHalfPlaneMeasure] 0) := fun hae ↦ by
  have hsub : sampleBox ⊆ { p | sampleBox.indicator (fun _ ↦ c) p ≠ 0 } := fun p hp ↦ by
    simp [hp, hc]
  have hbox0 : dualHalfPlaneMeasure sampleBox = 0 := measure_mono_null hsub (ae_iff.mp hae)
  have hlo := dualHalfPlaneMeasure_sampleBox_bounds.1; rw [hbox0] at hlo
  exact not_lt_of_ge hlo (ENNReal.ofReal_pos.mpr (by norm_num))

/-- Explicit compactly-supported complex test function $\mathbf{1}_{[0, 1] \times [1, 2]}$. -/
def sampleBoxFn : ℝ × ℝ → ℂ := sampleBox.indicator fun _ ↦ 1

/-- Non-vacuity of `complexHalfPlaneInner`: `sampleBoxFn` has integrable self-inner-product
integrand and strictly positive inner product $\mathrm{Re}\,\langle f, f \rangle_{\mathbb{C}} > 0$.
-/
theorem integrable_and_pos_complexHalfPlaneInner_sampleBoxFn :
    Integrable (fun p ↦ sampleBoxFn p * star (sampleBoxFn p)) dualHalfPlaneMeasure ∧
      0 < (complexHalfPlaneInner sampleBoxFn sampleBoxFn).re := by
  have hmul : (fun p ↦ sampleBoxFn p * star (sampleBoxFn p)) = sampleBoxFn := by
    ext p; by_cases hp : p ∈ sampleBox <;> simp [sampleBoxFn, hp]
  refine ⟨by rw [hmul]; exact integrable_indicator_sampleBox (1 : ℂ), ?_⟩
  rw [complexHalfPlaneInner_def, hmul, show sampleBoxFn = sampleBox.indicator (fun _ ↦ (1 : ℂ))
    from rfl, integral_indicator measurableSet_sampleBox, setIntegral_const]
  simp only [Measure.real, Complex.real_smul, mul_one, Complex.ofReal_re]
  exact toReal_dualHalfPlaneMeasure_sampleBox_pos

/-- Self-inner-product formula for `algDualHalfPlaneInner`: nonnegative real part and zero dual
part for every $f$. -/
theorem algDualHalfPlaneInner_self_parts (f : ℝ × ℝ → DualNumber ℝ) :
    0 ≤ (algDualHalfPlaneInner f f).fst ∧ (algDualHalfPlaneInner f f).snd = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [algDualHalfPlaneInner_def, fst_dualIntegral, TrivSqZeroExt.fst_mul, fst_dualAlgConj]
    exact integral_nonneg fun p ↦ mul_self_nonneg (f p).fst
  · simp only [algDualHalfPlaneInner_def, snd_dualIntegral, DualNumber.snd_mul, fst_dualAlgConj,
      snd_dualAlgConj]
    have h0 : (fun p : ℝ × ℝ ↦ (f p).fst * -(f p).snd + (f p).snd * (f p).fst) =
        fun _ ↦ (0 : ℝ) := by ext p; ring
    rw [h0, integral_zero]

/-- Explicit compactly-supported pure-dual function $\varepsilon \mathbf{1}_{[0, 1] \times [1, 2]}$
witnessing non-positive-definiteness of `algDualHalfPlaneInner`. -/
def algNullBoxFn : ℝ × ℝ → DualNumber ℝ := sampleBox.indicator fun _ ↦ DualNumber.eps

/-- `algNullBoxFn` is not a.e. zero with respect to `dualHalfPlaneMeasure`, yet has integrable
self-inner-product integrand and satisfies $\langle f, f \rangle_{\mathrm{alg}} = 0$. -/
theorem algDualHalfPlaneInner_algNullBoxFn_null :
    ¬ (algNullBoxFn =ᵐ[dualHalfPlaneMeasure] 0) ∧
      DualIntegrable algNullBoxFn ∧
      DualIntegrable (fun p ↦ algNullBoxFn p * dualAlgConj (algNullBoxFn p)) ∧
      algDualHalfPlaneInner algNullBoxFn algNullBoxFn = 0 := by
  have heps_ne : (DualNumber.eps : DualNumber ℝ) ≠ 0 := fun h ↦ by
    have hs := congr_arg TrivSqZeroExt.snd h; simp at hs
  have hprod : (fun p ↦ algNullBoxFn p * dualAlgConj (algNullBoxFn p)) = 0 := by
    ext p : 1; by_cases hp : p ∈ sampleBox
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [algNullBoxFn, hp]
    · simp [algNullBoxFn, hp]
  refine ⟨not_ae_zero_indicator_sampleBox heps_ne,
    dualIntegrable_indicator_sampleBox DualNumber.eps,
    hprod ▸ ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩,
    by rw [algDualHalfPlaneInner_def, hprod]; exact TrivSqZeroExt.ext (by simp) (by simp)⟩

/-- Self-inner-product formula for `geomDualHalfPlaneInner`: zero real coordinate and nonpositive
dual coordinate $-\int_{\mathbb{R}^2_+} |f(p)|^2\,\frac{du\,dv}{v^2} \le 0$. -/
theorem geomDualHalfPlaneInner_self_parts (f : ℝ × ℝ → DualNumber ℝ) :
    (geomDualHalfPlaneInner f f).fst = 0 ∧
      (geomDualHalfPlaneInner f f).snd =
        -∫ p, parabolicModN (f p) ^ 2 ∂dualHalfPlaneMeasure ∧
      (geomDualHalfPlaneInner f f).snd ≤ 0 := by
  have hfst : (geomDualHalfPlaneInner f f).fst = 0 := by
    simp only [geomDualHalfPlaneInner_def, fst_dualIntegral, fst_parabolicMulN, fst_parabolicConj,
      add_neg_cancel, integral_zero]
  have hsnd : (geomDualHalfPlaneInner f f).snd =
      -∫ p, parabolicModN (f p) ^ 2 ∂dualHalfPlaneMeasure := by
    simp only [geomDualHalfPlaneInner_def, snd_dualIntegral, snd_parabolicMulN, fst_parabolicConj,
      snd_parabolicConj, parabolicModN_apply]
    rw [← integral_neg]; congr 1; ext p; ring
  exact ⟨hfst, hsnd, hsnd ▸ Left.neg_nonpos_iff.mpr
    (integral_nonneg fun p ↦ sq_nonneg (parabolicModN (f p)))⟩

/-- Explicit compactly-supported isotropic function $(1 + \varepsilon) \mathbf{1}_{[0, 1] \times
[1, 2]}$ on the zero-$N$-modulus parabola $u^2 - v = 0$. -/
def geomNullBoxFn : ℝ × ℝ → DualNumber ℝ := sampleBox.indicator fun _ ↦ 1 + DualNumber.eps

/-- Explicit compactly-supported function $\varepsilon \mathbf{1}_{[0, 1] \times [1, 2]}$ with
strictly negative dual self-inner-product coordinate under `geomDualHalfPlaneInner`. -/
def geomNegBoxFn : ℝ × ℝ → DualNumber ℝ := sampleBox.indicator fun _ ↦ DualNumber.eps

/-- Krein-type indefiniteness and null-vector existence for `geomDualHalfPlaneInner`:
`geomNullBoxFn` is not a.e. zero yet satisfies $\langle f, f \rangle_{\mathrm{geom}} = 0$, while
`geomNegBoxFn` satisfies $(\langle g, g \rangle_{\mathrm{geom}}).\mathrm{snd} < 0$. -/
theorem geomDualHalfPlaneInner_indefinite_witnesses :
    ¬ (geomNullBoxFn =ᵐ[dualHalfPlaneMeasure] 0) ∧
      DualIntegrable geomNullBoxFn ∧
      DualIntegrable (fun p ↦ parabolicMulN (geomNullBoxFn p) (parabolicConj (geomNullBoxFn p))) ∧
      geomDualHalfPlaneInner geomNullBoxFn geomNullBoxFn = 0 ∧
      DualIntegrable geomNegBoxFn ∧
      DualIntegrable (fun p ↦ parabolicMulN (geomNegBoxFn p) (parabolicConj (geomNegBoxFn p))) ∧
      (geomDualHalfPlaneInner geomNegBoxFn geomNegBoxFn).snd < 0 := by
  have h11_ne : (1 + DualNumber.eps : DualNumber ℝ) ≠ 0 := fun h ↦ by
    have hf := congr_arg TrivSqZeroExt.fst h; simp at hf
  have hnull_prod :
      (fun p ↦ parabolicMulN (geomNullBoxFn p) (parabolicConj (geomNullBoxFn p))) = 0 := by
    ext p : 1; by_cases hp : p ∈ sampleBox <;>
      (refine TrivSqZeroExt.ext ?_ ?_ <;> simp [geomNullBoxFn, hp])
  have hneg_prod :
      (fun p ↦ parabolicMulN (geomNegBoxFn p) (parabolicConj (geomNegBoxFn p))) =
        sampleBox.indicator (fun _ ↦ -DualNumber.eps) := by
    ext p : 1; by_cases hp : p ∈ sampleBox <;>
      (refine TrivSqZeroExt.ext ?_ ?_ <;> simp [geomNegBoxFn, hp])
  have hneg_snd :
      (fun p ↦ (sampleBox.indicator (fun _ ↦ -DualNumber.eps) p).snd) =
        sampleBox.indicator (fun _ ↦ (-1 : ℝ)) := by
    ext p; by_cases hp : p ∈ sampleBox <;> simp [hp]
  refine ⟨not_ae_zero_indicator_sampleBox h11_ne,
    dualIntegrable_indicator_sampleBox (1 + DualNumber.eps),
    hnull_prod ▸ ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩,
    by rw [geomDualHalfPlaneInner_def, hnull_prod]; exact TrivSqZeroExt.ext (by simp) (by simp),
    dualIntegrable_indicator_sampleBox DualNumber.eps,
    hneg_prod ▸ dualIntegrable_indicator_sampleBox (-DualNumber.eps), ?_⟩
  rw [geomDualHalfPlaneInner_def, hneg_prod, snd_dualIntegral, hneg_snd,
    integral_indicator measurableSet_sampleBox, setIntegral_const]
  simp only [Measure.real, smul_eq_mul, mul_neg, mul_one, Left.neg_neg_iff]
  exact toReal_dualHalfPlaneMeasure_sampleBox_pos

end Papers.arxiv_0909_4464

end
