module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Cinquemani, Mayank Agarwal,
   Debasish Chatterjee, and John Lygeros, "On convex problems in chance-constrained stochastic
   model predictive control", arXiv:0905.3447v1 (2009-05-21; DOI: 10.1016/j.automatica.2011.01.023),
   https://arxiv.org/abs/0905.3447v1. Original paper copyright (c) 2009 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_0905_3447.SystemModel
public import TauCeti.Analysis.Convex.EffectiveDomain

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Data.EReal.Operations

/-!
# Stochastic Model Predictive Control: Objective and Expectation Convexity

Formalization of Section 2.2 of Eugenio Cinquemani, Mayank Agarwal, Debasish Chatterjee, and
John Lygeros, *On convex problems in chance-constrained stochastic model predictive control*
(`arXiv:0905.3447v1`).

## Main declarations

- **Extended-real expectation functionals**: `Papers.arxiv_0905_3447.erealExpectationPos`,
  `Papers.arxiv_0905_3447.erealExpectationNeg`.
- **General expectation convexity (Proposition 3)**:
  `Papers.arxiv_0905_3447.convexOn_integral_comp`,
  `Papers.arxiv_0905_3447.convex_epigraph_erealExpectationPos_comp`,
  `Papers.arxiv_0905_3447.convex_effectiveDomain_erealExpectationPos_comp`,
  `Papers.arxiv_0905_3447.convexOn_toReal_erealExpectationPos_comp`,
  `Papers.arxiv_0905_3447.erealExpectationNeg_comp_le_convex_comb`.
- **Objective convexity (Assumption 1 `\label{a:convexobj}` and Proposition 4
  `\label{proposition:CostConvexity}`)**:
  `Papers.arxiv_0905_3447.convexOn_expectedCost_of_convex`,
  `Papers.arxiv_0905_3447.convex_epigraph_expectedCost_erealPos`,
  `Papers.arxiv_0905_3447.convexOn_univ_quadForm_of_posSemidef`,
  `Papers.arxiv_0905_3447.convexOn_expectedQuadraticCost_of_posSemidef`,
  `Papers.arxiv_0905_3447.exists_costConvexity_nontrivial_witness`.

## Source correspondence

Anchored to `ConvexSMPC.tex` (Section 2.2, lines 451--592):
- Proposition 3: `convexOn_integral_comp`.
- Alternative assumptions `(iii')` and `(iii'')` (lines 515--521):
  `convex_epigraph_erealExpectationPos_comp`,
  `convex_effectiveDomain_erealExpectationPos_comp`,
  `convexOn_toReal_erealExpectationPos_comp`,
  `erealExpectationNeg_comp_le_convex_comb`.
- Assumption 1 & Proposition 4:
  `convexOn_expectedCost_of_convex`, `convex_epigraph_expectedCost_erealPos`.
- Quadratic cost remark (`M ≥ 0`, lines 580--582):
  `convexOn_univ_quadForm_of_posSemidef`, `convexOn_expectedQuadraticCost_of_posSemidef`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0905_3447

open MeasureTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Extended-real expectation functionals `(iii')` and `(iii'')` -/

section ExtendedExpectation

/-- Extended-real expectation $\mathbb{E}[f] \in \mathbb{R} \cup \{+\infty\}$ for functions
with integrable negative part: $\int f^+ - \int f^-$. -/
def erealExpectationPos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P : ℝ≥0∞) : EReal) -
    ((∫ ω, max (-f ω) 0 ∂P : ℝ) : EReal)

/-- Definitional formula for `erealExpectationPos`. -/
theorem erealExpectationPos_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) :
    erealExpectationPos P f =
      ((∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P : ℝ≥0∞) : EReal) -
        ((∫ ω, max (-f ω) 0 ∂P : ℝ) : EReal) := rfl

/-- `erealExpectationPos` never takes the value `⊥`. -/
@[simp]
theorem erealExpectationPos_ne_bot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) :
    erealExpectationPos P f ≠ ⊥ := by
  rw [erealExpectationPos_def, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ennreal_ne_bot _, EReal.coe_ne_bot _⟩

/-- For an integrable function, `erealExpectationPos` coincides with the real Bochner integral. -/
theorem erealExpectationPos_eq_integral_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    erealExpectationPos P f = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  have hf_pos : Integrable (fun ω ↦ max (f ω) 0) P := hf.pos_part
  have hf_neg : Integrable (fun ω ↦ max (-f ω) 0) P := hf.neg_part
  have hlin : (∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P) =
      ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hf_pos (ae_of_all P fun _ ↦ le_max_right _ _)).symm
  have hint_pos_nonneg : 0 ≤ ∫ ω, max (f ω) 0 ∂P :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have hdecomp : ∀ ω, max (f ω) 0 - max (-f ω) 0 = f ω := fun ω ↦ by
    simp only [max_def]
    split_ifs <;> linarith
  rw [erealExpectationPos_def, hlin, EReal.coe_ennreal_ofReal, max_eq_left hint_pos_nonneg,
    ← EReal.coe_sub, ← integral_sub hf_pos hf_neg]
  congr 2
  exact funext hdecomp

/-- Extended-real expectation $\mathbb{E}[f] \in \mathbb{R} \cup \{-\infty\}$ for functions
with integrable positive part: $-\mathbb{E}[-f]$. -/
def erealExpectationNeg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : EReal :=
  -erealExpectationPos P (-f)

/-- Definitional formula for `erealExpectationNeg`. -/
theorem erealExpectationNeg_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) :
    erealExpectationNeg P f = -erealExpectationPos P (-f) := rfl

/-- `erealExpectationNeg` never takes the value `⊤`. -/
@[simp]
theorem erealExpectationNeg_ne_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) :
    erealExpectationNeg P f ≠ ⊤ := by
  rw [erealExpectationNeg_def, ne_eq, EReal.neg_eq_top_iff]
  exact erealExpectationPos_ne_bot P (-f)

/-- For an integrable function, `erealExpectationNeg` coincides with the real Bochner integral. -/
theorem erealExpectationNeg_eq_integral_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    erealExpectationNeg P f = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  rw [erealExpectationNeg_def, erealExpectationPos_eq_integral_of_integrable hf.neg,
    ← EReal.coe_neg]
  simp only [Pi.neg_apply, integral_neg, neg_neg]

private lemma lintegral_triple_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v w : Ω → ℝ≥0∞} {a b : ℝ}
    (hu : AEMeasurable u P) (hv : AEMeasurable v P) :
    ∫⁻ ω, u ω + ENNReal.ofReal a * v ω + ENNReal.ofReal b * w ω ∂P =
      (∫⁻ ω, u ω ∂P) + ENNReal.ofReal a * (∫⁻ ω, v ω ∂P) + ENNReal.ofReal b * (∫⁻ ω, w ω ∂P) := by
  have huv : AEMeasurable (fun ω ↦ u ω + ENNReal.ofReal a * v ω) P :=
    hu.add (hv.const_mul _)
  rw [lintegral_add_left' huv (fun ω ↦ ENNReal.ofReal b * w ω),
    lintegral_add_left' hu (fun ω ↦ ENNReal.ofReal a * v ω),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma ereal_sub_le_sub_of_add_le {A B : ℝ≥0∞} {r s : ℝ}
    (h : (A : EReal) + (s : EReal) ≤ (r : EReal) + (B : EReal)) :
    (A : EReal) - (r : EReal) ≤ (B : EReal) - (s : EReal) := by
  rcases eq_or_ne B ⊤ with rfl | hB
  · simp
  · rcases eq_or_ne A ⊤ with rfl | hA
    · simp only [EReal.coe_ennreal_top, EReal.top_add_coe] at h
      exfalso
      have hne : (r : EReal) + (B : EReal) ≠ ⊤ :=
        EReal.add_ne_top (EReal.coe_ne_top r) (mt EReal.coe_ennreal_eq_top_iff.mp hB)
      exact hne (top_unique h)
    · rw [add_comm (A : EReal) (s : EReal),
        EReal.coe_add_coe_ennreal_le_coe_add_coe_ennreal_iff hA hB] at h
      rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

private lemma ofReal_convex_comb_split {a b u v₁ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : u ≤ a * v₁ + b * v₂) :
    ENNReal.ofReal (max u 0) + ENNReal.ofReal a * ENNReal.ofReal (max (-v₁) 0) +
        ENNReal.ofReal b * ENNReal.ofReal (max (-v₂) 0) ≤
      ENNReal.ofReal (max (-u) 0) + ENNReal.ofReal a * ENNReal.ofReal (max v₁ 0) +
        ENNReal.ofReal b * ENNReal.ofReal (max v₂ 0) := by
  have hp (z : ℝ) : 0 ≤ max z 0 := le_max_right _ _
  have hsplit (z : ℝ) : z = max z 0 - max (-z) 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  have hreal : max u 0 + a * max (-v₁) 0 + b * max (-v₂) 0 ≤
      max (-u) 0 + a * max v₁ 0 + b * max v₂ 0 := by
    have hu := hsplit u
    have hv₁ := hsplit v₁
    have hv₂ := hsplit v₂
    rw [hu, hv₁, hv₂, mul_sub, mul_sub] at hle
    linarith
  have hof := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_add (add_nonneg (hp _) (mul_nonneg ha (hp _))) (mul_nonneg hb (hp _)),
    ENNReal.ofReal_add (hp _) (mul_nonneg ha (hp _)), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul hb,
    ENNReal.ofReal_add (add_nonneg (hp _) (mul_nonneg ha (hp _))) (mul_nonneg hb (hp _)),
    ENNReal.ofReal_add (hp _) (mul_nonneg ha (hp _)), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul hb] at hof

private lemma erealExpectationPos_le_convex_comb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g₁ g₂ : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf_meas : AEStronglyMeasurable f P)
    (hg₁_meas : AEStronglyMeasurable g₁ P)
    (hf_neg : Integrable (fun ω ↦ max (-f ω) 0) P)
    (hg₁_neg : Integrable (fun ω ↦ max (-g₁ ω) 0) P)
    (hg₂_neg : Integrable (fun ω ↦ max (-g₂ ω) 0) P)
    (hle : ∀ᵐ ω ∂P, f ω ≤ a * g₁ ω + b * g₂ ω) :
    erealExpectationPos P f ≤
      (a : EReal) * erealExpectationPos P g₁ + (b : EReal) * erealExpectationPos P g₂ := by
  have hp_nonneg (x : ℝ) : 0 ≤ max x 0 := le_max_right _ _
  have hf_p_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (f ω) 0)) P :=
    (hf_meas.aemeasurable.sup aemeasurable_const).ennreal_ofReal
  have hf_n_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (-f ω) 0)) P :=
    hf_neg.aemeasurable.ennreal_ofReal
  have hg₁_p_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (g₁ ω) 0)) P :=
    (hg₁_meas.aemeasurable.sup aemeasurable_const).ennreal_ofReal
  have hg₁_n_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (-g₁ ω) 0)) P :=
    hg₁_neg.aemeasurable.ennreal_ofReal
  have hlin := lintegral_mono_ae (hle.mono fun ω hω ↦ ofReal_convex_comb_split ha hb hω)
  change ∫⁻ ω, _ ∂P ≤ ∫⁻ ω, _ ∂P at hlin
  rw [lintegral_triple_add hf_p_m hg₁_n_m, lintegral_triple_add hf_n_m hg₁_p_m] at hlin
  have hfn_eq : (∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P) =
      ENNReal.ofReal (∫ ω, max (-f ω) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hf_neg (ae_of_all P fun _ ↦ hp_nonneg _)).symm
  have hg₁n_eq : (∫⁻ ω, ENNReal.ofReal (max (-g₁ ω) 0) ∂P) =
      ENNReal.ofReal (∫ ω, max (-g₁ ω) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hg₁_neg (ae_of_all P fun _ ↦ hp_nonneg _)).symm
  have hg₂n_eq : (∫⁻ ω, ENNReal.ofReal (max (-g₂ ω) 0) ∂P) =
      ENNReal.ofReal (∫ ω, max (-g₂ ω) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hg₂_neg (ae_of_all P fun _ ↦ hp_nonneg _)).symm
  set Ifp := ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P
  set Ig₁p := ∫⁻ ω, ENNReal.ofReal (max (g₁ ω) 0) ∂P
  set Ig₂p := ∫⁻ ω, ENNReal.ofReal (max (g₂ ω) 0) ∂P
  set rf : ℝ := ∫ ω, max (-f ω) 0 ∂P
  set rg₁ : ℝ := ∫ ω, max (-g₁ ω) 0 ∂P
  set rg₂ : ℝ := ∫ ω, max (-g₂ ω) 0 ∂P
  have hrf_nn : 0 ≤ rf := integral_nonneg fun _ ↦ hp_nonneg _
  have hrg₁_nn : 0 ≤ rg₁ := integral_nonneg fun _ ↦ hp_nonneg _
  have hrg₂_nn : 0 ≤ rg₂ := integral_nonneg fun _ ↦ hp_nonneg _
  rw [hfn_eq, hg₁n_eq, hg₂n_eq] at hlin
  have hrhs_eq :
      (a : EReal) * ((Ig₁p : EReal) - (rg₁ : EReal)) +
          (b : EReal) * ((Ig₂p : EReal) - (rg₂ : EReal)) =
        ((ENNReal.ofReal a * Ig₁p + ENNReal.ofReal b * Ig₂p : ℝ≥0∞) : EReal) -
          ((a * rg₁ + b * rg₂ : ℝ) : EReal) := by
    rw [EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha) (EReal.coe_ne_top _),
      EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hb) (EReal.coe_ne_top _),
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_ennreal_add, EReal.coe_ennreal_mul,
      EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      max_eq_left ha, max_eq_left hb]
    rw [EReal.coe_add]
    simp only [sub_eq_add_neg]
    rw [EReal.neg_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), sub_eq_add_neg,
      add_add_add_comm]
  rw [erealExpectationPos_def, erealExpectationPos_def, erealExpectationPos_def, hrhs_eq]
  refine ereal_sub_le_sub_of_add_le ?_
  have hlin' : Ifp + ENNReal.ofReal (a * rg₁ + b * rg₂) ≤
      ENNReal.ofReal rf + (ENNReal.ofReal a * Ig₁p + ENNReal.ofReal b * Ig₂p) := by
    rw [ENNReal.ofReal_add (mul_nonneg ha hrg₁_nn) (mul_nonneg hb hrg₂_nn),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    simpa only [add_assoc] using hlin
  have he := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlin'
  rwa [EReal.coe_ennreal_add, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg (mul_nonneg ha hrg₁_nn)
      (mul_nonneg hb hrg₂_nn)), max_eq_left hrf_nn] at he

end ExtendedExpectation

/-! ### Proposition 3: Convexity of expected compositions -/

section Proposition3

/-- If `γ ω ·` is convex on `Θ` and takes values in `D ⊆ ℝ` almost surely, `φ` is monotone
nondecreasing and convex on `D`, and `ω ↦ φ (γ ω θ)` is integrable for all `θ ∈ Θ`, then
`θ ↦ ∫ ω, φ (γ ω θ) ∂P` is convex on `Θ`. -/
theorem convexOn_integral_comp
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [AddCommGroup E] [Module ℝ E] {Θ : Set E} {D : Set ℝ}
    {γ : Ω → E → ℝ} {φ : ℝ → ℝ}
    (hγ_mem : ∀ᵐ ω ∂P, ∀ θ ∈ Θ, γ ω θ ∈ D)
    (hγ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ Θ (γ ω))
    (hφ_mono : MonotoneOn φ D)
    (hφ_conv : ConvexOn ℝ D φ)
    (hJ_int : ∀ θ ∈ Θ, Integrable (fun ω ↦ φ (γ ω θ)) P) :
    ConvexOn ℝ Θ (fun θ ↦ ∫ ω, φ (γ ω θ) ∂P) := by
  have hΘ : Convex ℝ Θ := (hγ_conv.exists.choose_spec).1
  refine ⟨hΘ, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hθ : a • θ₁ + b • θ₂ ∈ Θ := hΘ h₁ h₂ ha hb hab
  have hae : ∀ᵐ ω ∂P,
      φ (γ ω (a • θ₁ + b • θ₂)) ≤ a * φ (γ ω θ₁) + b * φ (γ ω θ₂) := by
    filter_upwards [hγ_mem, hγ_conv] with ω hmem hconv
    have hg₁ : γ ω θ₁ ∈ D := hmem θ₁ h₁
    have hg₂ : γ ω θ₂ ∈ D := hmem θ₂ h₂
    have hcomb_mem : a • γ ω θ₁ + b • γ ω θ₂ ∈ D := hφ_conv.1 hg₁ hg₂ ha hb hab
    have h1 := hφ_mono (hmem _ hθ) hcomb_mem (hconv.2 h₁ h₂ ha hb hab)
    have h2 := hφ_conv.2 hg₁ hg₂ ha hb hab
    simpa only [smul_eq_mul] using h1.trans h2
  have hint_rhs : Integrable (fun ω ↦ a * φ (γ ω θ₁) + b * φ (γ ω θ₂)) P :=
    ((hJ_int θ₁ h₁).const_mul a).add ((hJ_int θ₂ h₂).const_mul b)
  calc ∫ ω, φ (γ ω (a • θ₁ + b • θ₂)) ∂P
      ≤ ∫ ω, (a * φ (γ ω θ₁) + b * φ (γ ω θ₂)) ∂P :=
        integral_mono_ae (hJ_int _ hθ) hint_rhs hae
    _ = a * ∫ ω, φ (γ ω θ₁) ∂P + b * ∫ ω, φ (γ ω θ₂) ∂P := by
        rw [integral_add ((hJ_int θ₁ h₁).const_mul a) ((hJ_int θ₂ h₂).const_mul b),
          integral_const_mul, integral_const_mul]

/-- When `γ ω ·` is almost surely convex on `Θ` taking values in `D`, `φ` is monotone
nondecreasing and convex on `D`, and `ω ↦ φ (γ ω θ)` is a.e. strongly measurable with integrable
negative part on `Θ`, `θ ↦ erealExpectationPos P (fun ω ↦ φ (γ ω θ))` has a convex epigraph. -/
theorem convex_epigraph_erealExpectationPos_comp
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [AddCommGroup E] [Module ℝ E] {Θ : Set E} {D : Set ℝ}
    {γ : Ω → E → ℝ} {φ : ℝ → ℝ}
    (hγ_mem : ∀ᵐ ω ∂P, ∀ θ ∈ Θ, γ ω θ ∈ D)
    (hγ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ Θ (γ ω))
    (hφ_mono : MonotoneOn φ D)
    (hφ_conv : ConvexOn ℝ D φ)
    (hJ_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun ω ↦ φ (γ ω θ)) P)
    (hJ_neg : ∀ θ ∈ Θ, Integrable (fun ω ↦ max (-(φ (γ ω θ))) 0) P) :
    Convex ℝ {p : E × ℝ |
      p.1 ∈ Θ ∧ erealExpectationPos P (fun ω ↦ φ (γ ω p.1)) ≤ (p.2 : EReal)} := by
  have hΘ : Convex ℝ Θ := (hγ_conv.exists.choose_spec).1
  rintro ⟨θ₁, r₁⟩ ⟨h₁, hp₁⟩ ⟨θ₂, r₂⟩ ⟨h₂, hp₂⟩ a b ha hb hab
  have hθ : a • θ₁ + b • θ₂ ∈ Θ := hΘ h₁ h₂ ha hb hab
  refine ⟨hθ, ?_⟩
  have hae : ∀ᵐ ω ∂P,
      φ (γ ω (a • θ₁ + b • θ₂)) ≤ a * φ (γ ω θ₁) + b * φ (γ ω θ₂) := by
    filter_upwards [hγ_mem, hγ_conv] with ω hmem hconv
    have hcomb_mem : a • γ ω θ₁ + b • γ ω θ₂ ∈ D :=
      hφ_conv.1 (hmem θ₁ h₁) (hmem θ₂ h₂) ha hb hab
    have hm := hφ_mono (hmem _ hθ) hcomb_mem (hconv.2 h₁ h₂ ha hb hab)
    have hc := hφ_conv.2 (hmem θ₁ h₁) (hmem θ₂ h₂) ha hb hab
    simpa only [smul_eq_mul] using hm.trans hc
  have hconv_J := erealExpectationPos_le_convex_comb ha hb (hJ_meas _ hθ) (hJ_meas _ h₁)
    (hJ_neg _ hθ) (hJ_neg _ h₁) (hJ_neg _ h₂) hae
  have hbound := EReal.coe_mul_add_coe_mul_sub_le_of_le hp₁ hp₂ ha hb 0
  simp only [sub_zero] at hbound
  calc erealExpectationPos P (fun ω ↦ φ (γ ω (a • θ₁ + b • θ₂)))
      ≤ (a : EReal) * erealExpectationPos P (fun ω ↦ φ (γ ω θ₁)) +
          (b : EReal) * erealExpectationPos P (fun ω ↦ φ (γ ω θ₂)) := hconv_J
    _ ≤ (a : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal) := hbound
    _ = (((a • (θ₁, r₁) + b • (θ₂, r₂)).2 : ℝ) : EReal) := by
      change ((a : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal)) =
        ((a * r₁ + b * r₂ : ℝ) : EReal)
      rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]

private lemma convex_epigraph_ite_erealExpectationPos_comp
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [AddCommGroup E] [Module ℝ E] {Θ : Set E} [DecidablePred (· ∈ Θ)] {D : Set ℝ}
    {γ : Ω → E → ℝ} {φ : ℝ → ℝ}
    (hγ_mem : ∀ᵐ ω ∂P, ∀ θ ∈ Θ, γ ω θ ∈ D)
    (hγ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ Θ (γ ω))
    (hφ_mono : MonotoneOn φ D)
    (hφ_conv : ConvexOn ℝ D φ)
    (hJ_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun ω ↦ φ (γ ω θ)) P)
    (hJ_neg : ∀ θ ∈ Θ, Integrable (fun ω ↦ max (-(φ (γ ω θ))) 0) P) :
    Convex ℝ {p : E × ℝ |
      (if p.1 ∈ Θ then erealExpectationPos P (fun ω ↦ φ (γ ω p.1)) else ⊤) ≤ (p.2 : EReal)} := by
  have hep := convex_epigraph_erealExpectationPos_comp P hγ_mem hγ_conv hφ_mono hφ_conv
    hJ_meas hJ_neg
  rintro ⟨θ₁, r₁⟩ hp₁ ⟨θ₂, r₂⟩ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  by_cases h1 : θ₁ ∈ Θ
  · by_cases h2 : θ₂ ∈ Θ
    · rw [ite_eq_left h1] at hp₁
      rw [ite_eq_left h2] at hp₂
      have hres := hep (x := (θ₁, r₁)) ⟨h1, hp₁⟩ (y := (θ₂, r₂)) ⟨h2, hp₂⟩ ha hb hab
      change (if (a • (θ₁, r₁) + b • (θ₂, r₂)).1 ∈ Θ then
        erealExpectationPos P (fun ω ↦ φ (γ ω (a • (θ₁, r₁) + b • (θ₂, r₂)).1)) else ⊤) ≤
          ((a • (θ₁, r₁) + b • (θ₂, r₂)).2 : EReal)
      rw [ite_eq_left hres.1]
      exact hres.2
    · rw [ite_eq_right h2] at hp₂
      exact absurd hp₂ (not_le_of_gt (EReal.coe_lt_top _))
  · rw [ite_eq_right h1] at hp₁
    exact absurd hp₁ (not_le_of_gt (EReal.coe_lt_top _))

/-- Under the hypotheses of `convex_epigraph_erealExpectationPos_comp`, the finite-expectation
effective domain `{θ ∈ Θ | erealExpectationPos P (fun ω ↦ φ (γ ω θ)) ≠ ⊤}` is convex. -/
theorem convex_effectiveDomain_erealExpectationPos_comp
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [AddCommGroup E] [Module ℝ E] {Θ : Set E} {D : Set ℝ}
    {γ : Ω → E → ℝ} {φ : ℝ → ℝ}
    (hγ_mem : ∀ᵐ ω ∂P, ∀ θ ∈ Θ, γ ω θ ∈ D)
    (hγ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ Θ (γ ω))
    (hφ_mono : MonotoneOn φ D)
    (hφ_conv : ConvexOn ℝ D φ)
    (hJ_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun ω ↦ φ (γ ω θ)) P)
    (hJ_neg : ∀ θ ∈ Θ, Integrable (fun ω ↦ max (-(φ (γ ω θ))) 0) P) :
    Convex ℝ {θ ∈ Θ | erealExpectationPos P (fun ω ↦ φ (γ ω θ)) ≠ ⊤} := by
  classical
  let f : E → EReal := fun θ ↦
    if θ ∈ Θ then erealExpectationPos P (fun ω ↦ φ (γ ω θ)) else ⊤
  have hep_ite : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_ite_erealExpectationPos_comp P hγ_mem hγ_conv hφ_mono hφ_conv hJ_meas hJ_neg
  have hdom : Convex ℝ {θ | f θ ≠ ⊤} := TauCeti.convex_setOf_ne_top hep_ite
  convert hdom using 1
  ext θ
  simp only [f, Set.mem_ofPred_eq, ne_eq]
  split_ifs with hθ <;> simp [hθ]

/-- Under the hypotheses of `convex_epigraph_erealExpectationPos_comp`,
`θ ↦ (erealExpectationPos P (fun ω ↦ φ (γ ω θ))).toReal` is convex on its effective domain
`{θ ∈ Θ | erealExpectationPos P (fun ω ↦ φ (γ ω θ)) ≠ ⊤}`. -/
theorem convexOn_toReal_erealExpectationPos_comp
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [AddCommGroup E] [Module ℝ E] {Θ : Set E} {D : Set ℝ}
    {γ : Ω → E → ℝ} {φ : ℝ → ℝ}
    (hγ_mem : ∀ᵐ ω ∂P, ∀ θ ∈ Θ, γ ω θ ∈ D)
    (hγ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ Θ (γ ω))
    (hφ_mono : MonotoneOn φ D)
    (hφ_conv : ConvexOn ℝ D φ)
    (hJ_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun ω ↦ φ (γ ω θ)) P)
    (hJ_neg : ∀ θ ∈ Θ, Integrable (fun ω ↦ max (-(φ (γ ω θ))) 0) P) :
    ConvexOn ℝ {θ ∈ Θ | erealExpectationPos P (fun ω ↦ φ (γ ω θ)) ≠ ⊤}
      (fun θ ↦ (erealExpectationPos P (fun ω ↦ φ (γ ω θ))).toReal) := by
  classical
  let f : E → EReal := fun θ ↦
    if θ ∈ Θ then erealExpectationPos P (fun ω ↦ φ (γ ω θ)) else ⊤
  have hep_ite : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_ite_erealExpectationPos_comp P hγ_mem hγ_conv hφ_mono hφ_conv hJ_meas hJ_neg
  have hbot : ∀ θ, f θ ≠ ⊥ := fun θ ↦ by
    dsimp only [f]
    split_ifs <;> simp [erealExpectationPos_ne_bot]
  have hconv := TauCeti.convexOn_toReal hep_ite hbot
  have hdom : {θ | f θ ≠ ⊤} = {θ ∈ Θ | erealExpectationPos P (fun ω ↦ φ (γ ω θ)) ≠ ⊤} := by
    ext θ
    simp only [f, Set.mem_ofPred_eq, ne_eq]
    split_ifs with hθ <;> simp [hθ]
  rw [hdom] at hconv
  refine ⟨hconv.1, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hθ := hconv.1 h₁ h₂ ha hb hab
  have hres := hconv.2 h₁ h₂ ha hb hab
  simpa only [f, h₁.1, h₂.1, hθ.1, ↓reduceIte] using hres

/-- When `γ ω ·` is almost surely convex on `Θ` taking values in `D`, `φ` is monotone
nondecreasing and convex on `D`, and `ω ↦ φ (γ ω θ)` is a.e. strongly measurable with integrable
positive part on `Θ`, `erealExpectationNeg P (fun ω ↦ φ (γ ω θ))` satisfies the extended-real
convexity inequality on `Θ`. -/
theorem erealExpectationNeg_comp_le_convex_comb
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [AddCommGroup E] [Module ℝ E] {Θ : Set E} {D : Set ℝ}
    {γ : Ω → E → ℝ} {φ : ℝ → ℝ}
    (hγ_mem : ∀ᵐ ω ∂P, ∀ θ ∈ Θ, γ ω θ ∈ D)
    (hγ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ Θ (γ ω))
    (hφ_mono : MonotoneOn φ D)
    (hφ_conv : ConvexOn ℝ D φ)
    (hJ_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun ω ↦ φ (γ ω θ)) P)
    (hJ_pos : ∀ θ ∈ Θ, Integrable (fun ω ↦ max (φ (γ ω θ)) 0) P)
    {θ₁ θ₂ : E} (h₁ : θ₁ ∈ Θ) (h₂ : θ₂ ∈ Θ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    erealExpectationNeg P (fun ω ↦ φ (γ ω (a • θ₁ + b • θ₂))) ≤
      (a : EReal) * erealExpectationNeg P (fun ω ↦ φ (γ ω θ₁)) +
        (b : EReal) * erealExpectationNeg P (fun ω ↦ φ (γ ω θ₂)) := by
  have hΘ : Convex ℝ Θ := (hγ_conv.exists.choose_spec).1
  have hθ : a • θ₁ + b • θ₂ ∈ Θ := hΘ h₁ h₂ ha hb hab
  have hae : ∀ᵐ ω ∂P,
      φ (γ ω (a • θ₁ + b • θ₂)) ≤ a * φ (γ ω θ₁) + b * φ (γ ω θ₂) := by
    filter_upwards [hγ_mem, hγ_conv] with ω hmem hconv
    have hcomb_mem : a • γ ω θ₁ + b • γ ω θ₂ ∈ D :=
      hφ_conv.1 (hmem θ₁ h₁) (hmem θ₂ h₂) ha hb hab
    simpa only [smul_eq_mul] using
      (hφ_mono (hmem _ hθ) hcomb_mem (hconv.2 h₁ h₂ ha hb hab)).trans
        (hφ_conv.2 (hmem θ₁ h₁) (hmem θ₂ h₂) ha hb hab)
  have hf_p_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (φ (γ ω (a • θ₁ + b • θ₂))) 0)) P :=
    ((hJ_meas _ hθ).aemeasurable.sup (aemeasurable_const (b := (0 : ℝ)))).ennreal_ofReal
  have hf_n_m :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (max (-(φ (γ ω (a • θ₁ + b • θ₂)))) 0)) P :=
    ((hJ_meas _ hθ).neg.aemeasurable.sup (aemeasurable_const (b := (0 : ℝ)))).ennreal_ofReal
  have hg₁_p_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (φ (γ ω θ₁)) 0)) P :=
    ((hJ_meas _ h₁).aemeasurable.sup (aemeasurable_const (b := (0 : ℝ)))).ennreal_ofReal
  have hg₁_n_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (max (-(φ (γ ω θ₁))) 0)) P :=
    ((hJ_meas _ h₁).neg.aemeasurable.sup (aemeasurable_const (b := (0 : ℝ)))).ennreal_ofReal
  have hlin := lintegral_mono_ae (hae.mono fun ω hω ↦ ofReal_convex_comb_split ha hb hω)
  change ∫⁻ ω, _ ∂P ≤ ∫⁻ ω, _ ∂P at hlin
  rw [lintegral_triple_add hf_p_m hg₁_n_m, lintegral_triple_add hf_n_m hg₁_p_m] at hlin
  have hp_nonneg (x : ℝ) : 0 ≤ max x 0 := le_max_right _ _
  have hfp_eq : (∫⁻ ω, ENNReal.ofReal (max (φ (γ ω (a • θ₁ + b • θ₂))) 0) ∂P) =
      ENNReal.ofReal (∫ ω, max (φ (γ ω (a • θ₁ + b • θ₂))) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hJ_pos _ hθ) (ae_of_all P fun _ ↦ hp_nonneg _)).symm
  have hg₁p_eq : (∫⁻ ω, ENNReal.ofReal (max (φ (γ ω θ₁)) 0) ∂P) =
      ENNReal.ofReal (∫ ω, max (φ (γ ω θ₁)) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hJ_pos _ h₁) (ae_of_all P fun _ ↦ hp_nonneg _)).symm
  have hg₂p_eq : (∫⁻ ω, ENNReal.ofReal (max (φ (γ ω θ₂)) 0) ∂P) =
      ENNReal.ofReal (∫ ω, max (φ (γ ω θ₂)) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hJ_pos _ h₂) (ae_of_all P fun _ ↦ hp_nonneg _)).symm
  rw [hfp_eq, hg₁p_eq, hg₂p_eq] at hlin
  set Ifn := ∫⁻ ω, ENNReal.ofReal (max (-(φ (γ ω (a • θ₁ + b • θ₂)))) 0) ∂P
  set Ig₁n := ∫⁻ ω, ENNReal.ofReal (max (-(φ (γ ω θ₁))) 0) ∂P
  set Ig₂n := ∫⁻ ω, ENNReal.ofReal (max (-(φ (γ ω θ₂))) 0) ∂P
  set rf : ℝ := ∫ ω, max (φ (γ ω (a • θ₁ + b • θ₂))) 0 ∂P
  set rg₁ : ℝ := ∫ ω, max (φ (γ ω θ₁)) 0 ∂P
  set rg₂ : ℝ := ∫ ω, max (φ (γ ω θ₂)) 0 ∂P
  have hrf_nn : 0 ≤ rf := integral_nonneg fun _ ↦ hp_nonneg _
  have hrg₁_nn : 0 ≤ rg₁ := integral_nonneg fun _ ↦ hp_nonneg _
  have hrg₂_nn : 0 ≤ rg₂ := integral_nonneg fun _ ↦ hp_nonneg _
  have hrew (s : ℝ) (I : ℝ≥0∞) :
      -((I : EReal) - (s : EReal)) = (s : EReal) - (I : EReal) :=
    EReal.neg_sub_coe (I : EReal) s
  simp only [erealExpectationNeg_def, erealExpectationPos_def, Pi.neg_apply, neg_neg]
  change -((Ifn : EReal) - (rf : EReal)) ≤
    (a : EReal) * -((Ig₁n : EReal) - (rg₁ : EReal)) +
      (b : EReal) * -((Ig₂n : EReal) - (rg₂ : EReal))
  rw [hrew rf Ifn, hrew rg₁ Ig₁n, hrew rg₂ Ig₂n,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha) (EReal.coe_ne_top _),
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hb) (EReal.coe_ne_top _),
    ← EReal.coe_mul, ← EReal.coe_mul]
  have hrhs_eq :
      ((a * rg₁ : ℝ) : EReal) - (a : EReal) * (Ig₁n : EReal) +
          (((b * rg₂ : ℝ) : EReal) - (b : EReal) * (Ig₂n : EReal)) =
        ((a * rg₁ + b * rg₂ : ℝ) : EReal) -
          ((ENNReal.ofReal a * Ig₁n + ENNReal.ofReal b * Ig₂n : ℝ≥0∞) : EReal) := by
    have hbot₁ : (a : EReal) * (Ig₁n : EReal) ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨.inl (EReal.coe_ne_bot _), .inr (EReal.coe_ennreal_ne_bot _),
        .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 ha)⟩
    have hbot₂ : (b : EReal) * (Ig₂n : EReal) ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨.inl (EReal.coe_ne_bot _), .inr (EReal.coe_ennreal_ne_bot _),
        .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hb)⟩
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul,
      EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left ha, max_eq_left hb]
    simp only [sub_eq_add_neg, EReal.coe_add]
    rw [EReal.neg_add (.inl hbot₁) (.inr hbot₂), sub_eq_add_neg, add_add_add_comm]
  rw [hrhs_eq]
  set S : ℝ≥0∞ := ENNReal.ofReal a * Ig₁n + ENNReal.ofReal b * Ig₂n
  rcases eq_or_ne Ifn ⊤ with hIfn | hIfn
  · rw [hIfn]
    simp
  · rcases eq_or_ne S ⊤ with hS | hS
    · exfalso
      have hfin : ENNReal.ofReal rf + S = ⊤ := by rw [hS]; simp
      rw [add_assoc] at hlin
      rw [show ENNReal.ofReal rf + (ENNReal.ofReal a * Ig₁n + ENNReal.ofReal b * Ig₂n) =
        ENNReal.ofReal rf + S from rfl, hfin] at hlin
      have hrhs_ne : Ifn + ENNReal.ofReal (a * rg₁) + ENNReal.ofReal (b * rg₂) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hIfn, ENNReal.ofReal_ne_top⟩,
          ENNReal.ofReal_ne_top⟩
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb] at hlin
      exact hrhs_ne (top_unique hlin)
    · have hlin' : ENNReal.ofReal rf + S ≤ Ifn + ENNReal.ofReal (a * rg₁ + b * rg₂) := by
        rw [ENNReal.ofReal_add (mul_nonneg ha hrg₁_nn) (mul_nonneg hb hrg₂_nn),
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
        simpa only [S, add_assoc] using hlin
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hIfn, ENNReal.ofReal_ne_top⟩) hlin'
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hS,
        ENNReal.toReal_add hIfn ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hrf_nn,
        ENNReal.toReal_ofReal (add_nonneg (mul_nonneg ha hrg₁_nn) (mul_nonneg hb hrg₂_nn))] at hto
      rw [← EReal.coe_ennreal_toReal hIfn, ← EReal.coe_ennreal_toReal hS, ← EReal.coe_sub,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

end Proposition3

/-! ### Assumption 1 and Proposition 4: Objective convexity -/

section Proposition4

private lemma convexOn_comp_affineMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {Θ : Set E} (hΘ : Convex ℝ Θ) (f : E →ᵃ[ℝ] F)
    {V : F → ℝ} (hV : ConvexOn ℝ Set.univ V) :
    ConvexOn ℝ Θ (fun θ ↦ V (f θ)) := by
  refine ⟨hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y = b • (y -ᵥ x) +ᵥ x := by
    rw [vsub_eq_sub, vadd_eq_add, smul_sub]
    have hx' : x = (a + b) • x := by rw [hab, one_smul]
    conv_rhs => rhs; rw [hx']
    rw [add_smul]
    abel
  have hf_comb : f (a • x + b • y) = a • f x + b • f y := by
    rw [hcomb, AffineMap.map_vadd, f.linear.map_smul, f.linear_apply_vsub, vsub_eq_sub,
      vadd_eq_add, smul_sub]
    have hfx : f x = (a + b) • f x := by rw [hab, one_smul]
    conv_lhs => rhs; rw [hfx]
    rw [add_smul]
    abel
  dsimp only
  rw [hf_comb]
  exact hV.2 (mem_univ _) (mem_univ _) ha hb hab

/-- If `V` is convex on the joint trajectory space and `ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))`
is integrable for every `θ ∈ causalPolicySubspace N m n`, then
`θ ↦ ∫ ω, V (closedLoopJoint A B x₀ θ (wBar ω)) ∂P` is convex on `causalPolicySubspace N m n`. -/
theorem convexOn_expectedCost_of_convex {N m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ (causalPolicySubspace N m n :
        Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)))
      (fun θ ↦ ∫ ω, V (closedLoopJoint A B x₀ θ (wBar ω)) ∂P) := by
  refine convexOn_integral_comp P (ae_of_all P fun _ _ _ ↦ mem_univ _)
    (ae_of_all P fun ω ↦ ?_) monotoneOn_id (convexOn_id convex_univ) hV_int
  exact convexOn_comp_affineMap (convex_causalPolicySubspace N m n)
    (closedLoopJointAffineParam A B x₀ (wBar ω)) hV_conv

/-- When `V` is convex on the joint trajectory space and
`ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))` is a.e. strongly measurable with integrable negative
part on `causalPolicySubspace N m n`, the extended-real expected objective has a convex epigraph on
`causalPolicySubspace N m n`. -/
theorem convex_epigraph_expectedCost_erealPos {N m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_meas : ∀ θ ∈ causalPolicySubspace N m n,
      AEStronglyMeasurable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P)
    (hV_neg : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ max (-(V (closedLoopJoint A B x₀ θ (wBar ω)))) 0) P) :
    Convex ℝ {p :
      (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) × ℝ |
        p.1 ∈ causalPolicySubspace N m n ∧
          erealExpectationPos P (fun ω ↦ V (closedLoopJoint A B x₀ p.1 (wBar ω))) ≤
            (p.2 : EReal)} := by
  refine convex_epigraph_erealExpectationPos_comp P (ae_of_all P fun _ _ _ ↦ mem_univ _)
    (ae_of_all P fun ω ↦ ?_) monotoneOn_id (convexOn_id convex_univ) hV_meas hV_neg
  exact convexOn_comp_affineMap (convex_causalPolicySubspace N m n)
    (closedLoopJointAffineParam A B x₀ (wBar ω)) hV_conv

/-- Global convexity of the quadratic form `z ↦ ⟪z, M.toEuclideanLin z⟫` for any
positive-semidefinite real matrix `M`. -/
theorem convexOn_univ_quadForm_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ ι ↦ ⟪z, M.toEuclideanLin z⟫) := by
  let T := M.toEuclideanLin
  have hsym : ∀ x y : EuclideanSpace ℝ ι, ⟪x, T y⟫ = ⟪y, T x⟫ := fun x y ↦ by
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    have htr : M.transpose = M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
    rw [htr] at hadj
    change ⟪x, M.toEuclideanLin y⟫ = ⟪y, M.toEuclideanLin x⟫
    conv_lhs => rw [hadj]
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  have hnonneg : ∀ z : EuclideanSpace ℝ ι, 0 ≤ ⟪z, T z⟫ := fun z ↦ by
    simpa [T, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm] using hM.dotProduct_mulVec_nonneg z.ofLp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have hdiff :
      a • ⟪x, T x⟫ + (1 - a) • ⟪y, T y⟫ - ⟪a • x + (1 - a) • y, T (a • x + (1 - a) • y)⟫ =
        (a * (1 - a)) * ⟪x - y, T (x - y)⟫ := by
    simp only [T, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, smul_eq_mul,
      conj_trivial, hsym y x]
    ring
  have hrhs : 0 ≤ (a * (1 - a)) * ⟪x - y, T (x - y)⟫ :=
    mul_nonneg (mul_nonneg ha hb) (hnonneg (x - y))
  linarith

private lemma integrable_quadForm_affine_of_sq {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (c : EuclideanSpace ℝ κ)
    (M : Matrix κ κ ℝ) (w : Ω → EuclideanSpace ℝ ι)
    (hw_meas : AEStronglyMeasurable w P) (hw_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ⟪L (w ω) + c, M.toEuclideanLin (L (w ω) + c)⟫) P := by
  let MC := M.toEuclideanLin.toContinuousLinearMap
  have hz_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦ L x + c) :=
    L.continuous.add continuous_const
  have hz_meas : AEStronglyMeasurable (fun ω ↦ L (w ω) + c) P :=
    (hz_cont.measurable.comp_aemeasurable hw_meas.aemeasurable).aestronglyMeasurable
  have hq_cont : Continuous (fun z : EuclideanSpace ℝ κ ↦ ⟪z, M.toEuclideanLin z⟫) :=
    Continuous.inner continuous_id M.toEuclideanLin.continuous_of_finiteDimensional
  have hq_meas : AEStronglyMeasurable
      (fun ω ↦ ⟪L (w ω) + c, M.toEuclideanLin (L (w ω) + c)⟫) P :=
    (hq_cont.measurable.comp_aemeasurable hz_meas.aemeasurable).aestronglyMeasurable
  have hsq_add (u v : ℝ) : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (u - v)]
  have hbound (ω : Ω) :
      ‖⟪L (w ω) + c, M.toEuclideanLin (L (w ω) + c)⟫‖ ≤
        ‖MC‖ * (2 * (‖L‖ ^ 2 * ‖w ω‖ ^ 2 + ‖c‖ ^ 2)) := by
    set z := L (w ω) + c
    have h1 : ‖⟪z, M.toEuclideanLin z⟫‖ ≤ ‖z‖ * ‖MC z‖ := norm_inner_le_norm z (MC z)
    have h2 : ‖MC z‖ ≤ ‖MC‖ * ‖z‖ := MC.le_opNorm z
    have hnorm : ‖z‖ ≤ ‖L‖ * ‖w ω‖ + ‖c‖ :=
      (norm_add_le (L (w ω)) c).trans (add_le_add (L.le_opNorm (w ω)) le_rfl)
    have h3 : ‖z‖ ^ 2 ≤ 2 * (‖L‖ ^ 2 * ‖w ω‖ ^ 2 + ‖c‖ ^ 2) := by
      have hsq1 : ‖z‖ ^ 2 ≤ (‖L‖ * ‖w ω‖ + ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) hnorm 2
      have hsq2 := hsq_add (‖L‖ * ‖w ω‖) ‖c‖
      rw [mul_pow] at hsq2
      exact hsq1.trans hsq2
    calc ‖⟪z, M.toEuclideanLin z⟫‖
        ≤ ‖z‖ * (‖MC‖ * ‖z‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg z))
      _ = ‖MC‖ * ‖z‖ ^ 2 := by ring
      _ ≤ ‖MC‖ * (2 * (‖L‖ ^ 2 * ‖w ω‖ ^ 2 + ‖c‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg MC)
  have hrhs_int : Integrable (fun ω ↦ ‖MC‖ * (2 * (‖L‖ ^ 2 * ‖w ω‖ ^ 2 + ‖c‖ ^ 2))) P :=
    (((hw_sq.const_mul (‖L‖ ^ 2)).add (integrable_const (‖c‖ ^ 2))).const_mul 2).const_mul ‖MC‖
  exact hrhs_int.mono' hq_meas (ae_of_all P hbound)

/-- Convexity of the finite-horizon expected quadratic cost on `causalPolicySubspace N m n`
whenever every `Q t` and `R t` is positive semidefinite and `wBar` is a.e. strongly measurable
with finite second moment (`Integrable (fun ω ↦ ‖wBar ω‖ ^ 2) P`). -/
theorem convexOn_expectedQuadraticCost_of_posSemidef {N m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    (hw_meas : AEStronglyMeasurable wBar P)
    (hw_sq : Integrable (fun ω ↦ ‖wBar ω‖ ^ 2) P)
    {Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef) :
    ConvexOn ℝ (causalPolicySubspace N m n :
        Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)))
      (fun θ ↦ ∫ ω, ⟪closedLoopJoint A B x₀ θ (wBar ω),
        (blockDiagQuadraticCost Q R).toEuclideanLin
          (closedLoopJoint A B x₀ θ (wBar ω))⟫ ∂P) := by
  have hM : (blockDiagQuadraticCost Q R).PosSemidef := posSemidef_blockDiagQuadraticCost hQ hR
  have hV_conv : ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ↦
        ⟪z, (blockDiagQuadraticCost Q R).toEuclideanLin z⟫) :=
    convexOn_univ_quadForm_of_posSemidef hM
  refine convexOn_expectedCost_of_convex P A B x₀ wBar hV_conv fun θ _ ↦ ?_
  let L := (closedLoopJointAffineNoise A B x₀ θ).linear.toContinuousLinearMap
  let c := closedLoopJoint A B x₀ θ 0
  have hz_eq (ω : Ω) : closedLoopJoint A B x₀ θ (wBar ω) = L (wBar ω) + c := by
    have hv := (closedLoopJointAffineNoise A B x₀ θ).map_vadd 0 (wBar ω)
    simpa [L, c, vadd_eq_add] using hv
  have hcongr :
      (fun ω ↦ ⟪closedLoopJoint A B x₀ θ (wBar ω),
          (blockDiagQuadraticCost Q R).toEuclideanLin (closedLoopJoint A B x₀ θ (wBar ω))⟫) =
        (fun ω ↦ ⟪L (wBar ω) + c, (blockDiagQuadraticCost Q R).toEuclideanLin (L (wBar ω) + c)⟫) :=
    funext fun ω ↦ by rw [hz_eq ω]
  rw [hcongr]
  exact integrable_quadForm_affine_of_sq L c (blockDiagQuadraticCost Q R) wBar hw_meas hw_sq

/-- Nontrivial two-stage witness establishing joint inhabitation of finite-horizon expected
quadratic objective convexity on `causalPolicySubspace 2 1 1` with nonzero symmetric disturbances
and strictly positive expected cost. -/
theorem exists_costConvexity_nontrivial_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 1)))
      (_ : IsProbabilityMeasure P)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1))
      (Q : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ) (R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (θ₁ θ₂ : causalPolicySubspace 2 1 1),
      θ₁.1 ≠ θ₂.1 ∧
        ConvexOn ℝ (causalPolicySubspace 2 1 1 :
          Set (Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ × EuclideanSpace ℝ (Fin 2 × Fin 1)))
          (fun θ ↦ ∫ w, ⟪closedLoopJoint A B x₀ θ w,
            (blockDiagQuadraticCost Q R).toEuclideanLin (closedLoopJoint A B x₀ θ w)⟫ ∂P) ∧
        0 < ∫ w, ⟪closedLoopJoint A B x₀ θ₁.1 w,
          (blockDiagQuadraticCost Q R).toEuclideanLin (closedLoopJoint A B x₀ θ₁.1 w)⟫ ∂P := by
  let w₁ : EuclideanSpace ℝ (Fin 2 × Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let w₂ : EuclideanSpace ℝ (Fin 2 × Fin 1) := WithLp.toLp 2 fun _ ↦ -1
  let P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac w₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac w₂
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _
      MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let Q : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hQ : ∀ t, (Q t).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hR : ∀ t, (R t).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hw_sq : Integrable (fun w : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ ‖w‖ ^ 2) P := by
    refine Integrable.add_measure ?_ ?_ <;>
      exact (integrable_dirac (f := fun w : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ ‖w‖ ^ 2)
        (by simp)).smul_measure (by norm_num)
  have hconv := convexOn_expectedQuadraticCost_of_posSemidef P A B x₀ id
    aemeasurable_id.aestronglyMeasurable hw_sq hQ hR
  let θ₁ : causalPolicySubspace 2 1 1 := 0
  let G₂ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1.val = 1 ∧ q.1.val = 0 then 1 else 0
  have hG₂ : IsStrictlyBlockLowerTriangular G₂ := by
    rw [isStrictlyBlockLowerTriangular_def]
    intro t i hti j₁ j₂
    have hnot : ¬ (t.val = 1 ∧ i.val = 0) := by omega
    dsimp only [G₂]
    rw [Matrix.of_apply, ite_eq_right hnot]
  let d₂ : EuclideanSpace ℝ (Fin 2 × Fin 1) := 0
  let θ₂ : causalPolicySubspace 2 1 1 := ⟨(G₂, d₂), mem_causalPolicySubspace.mpr hG₂⟩
  have hne : θ₁.1 ≠ θ₂.1 := fun heq ↦ by
    have hv := congrArg (fun p : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ ×
      EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ p.1 (1, 0) (0, 0)) heq
    simp [θ₁, θ₂, G₂] at hv
  let M := blockDiagQuadraticCost Q R
  have hM_pd : M.PosDef := posDef_blockDiagQuadraticCost (fun _ ↦ Matrix.PosDef.one)
    (fun _ ↦ Matrix.PosDef.one)
  have hpos_pt (w : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
      0 < ⟪closedLoopJoint A B x₀ θ₁.1 w, M.toEuclideanLin (closedLoopJoint A B x₀ θ₁.1 w)⟫ := by
    have hz_ne : (closedLoopJoint A B x₀ θ₁.1 w).ofLp ≠ 0 := fun h0 ↦ by
      have hv := congrFun h0 (Sum.inl (0, 0))
      simp [closedLoopJoint_inl, stackStateInitMat_apply,
        stackControlMat_apply, stackNoiseMat_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, x₀, Fintype.sum_prod_type] at hv
    have hquad := hM_pd.dotProduct_mulVec_pos hz_ne
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm] using hquad
  have hint_const : Integrable
      (fun w ↦ ⟪closedLoopJoint A B x₀ θ₁.1 w, M.toEuclideanLin (closedLoopJoint A B x₀ θ₁.1 w)⟫)
      P := by
    refine Integrable.add_measure ?_ ?_ <;>
      exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hpos : 0 < ∫ w, ⟪closedLoopJoint A B x₀ θ₁.1 w,
      M.toEuclideanLin (closedLoopJoint A B x₀ θ₁.1 w)⟫ ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all P fun w ↦ (hpos_pt w).le) hint_const]
    have hsupp : Function.support (fun w ↦
        ⟪closedLoopJoint A B x₀ θ₁.1 w, M.toEuclideanLin (closedLoopJoint A B x₀ θ₁.1 w)⟫) =
        Set.univ := by
      ext w
      simp [ne_of_gt (hpos_pt w)]
    rw [hsupp, IsProbabilityMeasure.measure_univ]
    exact zero_lt_one
  exact ⟨P, hP_prob, A, B, x₀, Q, R, θ₁, θ₂, hne, hconv, hpos⟩

end Proposition4

end Papers.arxiv_0905_3447
