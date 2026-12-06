module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yong Wu, Er-Min Wang, Yu Zheng, "First
   eigenvalue of the $p$-Laplace operator along the Ricci flow", arXiv:0912.4775,
   https://arxiv.org/abs/0912.4775, DOI: https://doi.org/10.1007/s10455-010-9199-z. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Monotonicity Calculus, Almost-Everywhere Differentiability, and Geometric Flow ODE Weights

Real-analytic toolkit for `main.tex` (`arXiv:0912.4775`), proved
under standard Lean axioms: one-sided local-to-global monotonicity on `[a, b)` and `[a, ∞)`,
local upper-barrier differential inequalities for `lam * w` and `log lam + ψ`, Lebesgue a.e.
differentiability with open-cover gluing and `C¹` reparametrization invariance, and ODE weights
`surfaceNegCurvBarrier`, `surfaceNegWeight` (limit `ρ₀ / r` at `∞`), `riccatiPowerWeight`, and
`yamabeFactor`.

Source correspondence (`main.tex`, `arXiv:0912.4775`):
`\label{T101a}`, `\label{Yamadiff}`.
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775
open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

/-! ### 1. Local-to-Global Monotonicity from One-Sided Neighborhoods -/

section LocalToGlobalMonotonicity
variable {F : ℝ → ℝ} {a b : ℝ}

private lemma mid_Ioo {u v : ℝ} (h : u < v) : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
private lemma monotone_endpoint_aux {x y : ℝ} (hxy : x < y) (hcont : ContinuousOn F (Icc x y))
    (hleft : ∀ t₀ ∈ Ioo x y, ∃ δ > 0, ∀ t₁ ∈ Ioo (max x (t₀ - δ)) t₀, F t₁ ≤ F t₀) :
    F x ≤ F y := by
  by_contra hlt; push Not at hlt; let m := (F x + F y) / 2
  have hmy : F y < m := by dsimp only [m]; linarith
  let S : Set ℝ := {t ∈ Icc x y | F t ≤ m}
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hcont y ⟨hxy.le, le_rfl⟩).eventually (isOpen_Iio.mem_nhds hmy))
  obtain ⟨hz_gt, hz_lt⟩ := mid_Ioo (max_lt hxy (sub_lt_self y hε))
  have hz_cc : (max x (y - ε) + y) / 2 ∈ Icc x y := ⟨(le_max_left x _).trans hz_gt.le, hz_lt.le⟩
  have hzS : (max x (y - ε) + y) / 2 ∈ S :=
    ⟨hz_cc, (hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
      ⟨by linarith [(le_max_right x _).trans_lt hz_gt], by linarith⟩, hz_cc⟩).le⟩
  have hSbdd : BddBelow S := ⟨x, fun _ ht ↦ ht.1.1⟩
  have hc_mem : sInf S ∈ S := (hcont.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Iic (a := m))).csInf_mem ⟨_, hzS⟩ hSbdd
  have hcx : x < sInf S := lt_of_le_of_ne hc_mem.1.1 fun hxc ↦ by
    have hFxm : F x ≤ m := hxc.symm ▸ hc_mem.2; dsimp only [m] at hFxm; linarith
  obtain ⟨δ, hδ, hδ_le⟩ := hleft (sInf S) ⟨hcx, (csInf_le hSbdd hzS).trans_lt hz_lt⟩
  obtain ⟨ht₁_gt, ht₁_lt⟩ := mid_Ioo (max_lt hcx (sub_lt_self (sInf S) hδ))
  exact absurd (csInf_le hSbdd ⟨⟨(le_max_left x _).trans ht₁_gt.le, ht₁_lt.le.trans hc_mem.1.2⟩,
    (hδ_le _ ⟨ht₁_gt, ht₁_lt⟩).trans hc_mem.2⟩) (not_le.mpr ht₁_lt)
private lemma monotoneOn_Icc_aux (hcont : ContinuousOn F (Icc a b))
    (hleft : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo (max a (t₀ - δ)) t₀, F t₁ ≤ F t₀) :
    MonotoneOn F (Icc a b) := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  refine monotone_endpoint_aux hlt (hcont.mono (Icc_subset_Icc hx.1 hy.2)) fun t₀ ht₀ ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hleft t₀ ⟨hx.1.trans_lt ht₀.1, ht₀.2.trans_le hy.2⟩
  exact ⟨δ, hδ, fun t₁ ht₁ ↦ h t₁ ⟨(max_le_max_right (t₀ - δ) hx.1).trans_lt ht₁.1, ht₁.2⟩⟩
private lemma strictMonoOn_Icc_aux (hcont : ContinuousOn F (Icc a b))
    (hleft : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo (max a (t₀ - δ)) t₀, F t₁ < F t₀) :
    StrictMonoOn F (Icc a b) := by
  have hmono := monotoneOn_Icc_aux hcont fun t₀ ht₀ ↦
    let ⟨δ, hδ, h⟩ := hleft t₀ ht₀; ⟨δ, hδ, fun t₁ ht₁ ↦ (h t₁ ht₁).le⟩
  intro x hx y hy hxy; obtain ⟨hxz, hzy⟩ := mid_Ioo hxy; set z := (x + y) / 2
  obtain ⟨δ, hδ, hlt⟩ := hleft z ⟨hx.1.trans_lt hxz, hzy.trans_le hy.2⟩
  obtain ⟨ht₁_gt, ht₁_lt⟩ :=
    mid_Ioo (max_lt hxz (max_lt (hx.1.trans_lt hxz) (sub_lt_self z hδ)))
  have hxt₁ : x < (max x (max a (z - δ)) + z) / 2 := (le_max_left x _).trans_lt ht₁_gt
  exact ((hmono hx ⟨hx.1.trans hxt₁.le, (ht₁_lt.trans hzy).le.trans hy.2⟩ hxt₁.le).trans_lt
    (hlt _ ⟨(le_max_right x _).trans_lt ht₁_gt, ht₁_lt⟩)).trans_le
    (hmono ⟨(hx.1.trans_lt hxz).le, hzy.le.trans hy.2⟩ hy hzy.le)
private lemma neg_right_to_left {R : ℝ → ℝ → Prop}
    (hright : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo t₀ (min b (t₀ + δ)), R (F t₁) (F t₀)) :
    ∀ s₀ ∈ Ioo (-b) (-a), ∃ δ > 0, ∀ s₁ ∈ Ioo (max (-b) (s₀ - δ)) s₀, R (F (-s₁)) (F (-s₀)) :=
  fun s₀ hs₀ ↦ let ⟨δ, hδ, h⟩ := hright (-s₀) ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩
    ⟨δ, hδ, fun s₁ hs₁ ↦ h (-s₁) ⟨by linarith [hs₁.2],
      lt_min (by linarith [(le_max_left (-b) (s₀ - δ)).trans_lt hs₁.1])
        (by linarith [(le_max_right (-b) (s₀ - δ)).trans_lt hs₁.1])⟩⟩
private lemma antitoneOn_Icc_aux (hcont : ContinuousOn F (Icc a b))
    (hright : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo t₀ (min b (t₀ + δ)), F t₁ ≤ F t₀) :
    AntitoneOn F (Icc a b) := fun u hu v hv huv ↦ by
  have hG : ContinuousOn (fun s ↦ F (-s)) (Icc (-b) (-a)) :=
    hcont.comp continuous_neg.continuousOn fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa only [neg_neg] using monotoneOn_Icc_aux hG (neg_right_to_left hright)
    ⟨by linarith [hv.2], by linarith [hv.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    (neg_le_neg huv)
private lemma strictAntiOn_Icc_aux (hcont : ContinuousOn F (Icc a b))
    (hright : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo t₀ (min b (t₀ + δ)), F t₁ < F t₀) :
    StrictAntiOn F (Icc a b) := fun u hu v hv huv ↦ by
  have hG : ContinuousOn (fun s ↦ F (-s)) (Icc (-b) (-a)) :=
    hcont.comp continuous_neg.continuousOn fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa only [neg_neg] using strictMonoOn_Icc_aux hG (neg_right_to_left hright)
    ⟨by linarith [hv.2], by linarith [hv.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    (neg_lt_neg huv)

/-- Monotonicity on `[a, b)` from continuity and left-neighborhood domination on `(a, b)`. -/
theorem monotoneOn_of_continuousOn_of_forall_left_le (hcont : ContinuousOn F (Ico a b))
    (hleft : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo (max a (t₀ - δ)) t₀, F t₁ ≤ F t₀) :
    MonotoneOn F (Ico a b) := fun _ hx _ hy hxy ↦
  monotoneOn_Icc_aux (hcont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hy.2⟩)
    (fun t₀ ht₀ ↦ hleft t₀ ⟨ht₀.1, ht₀.2.trans hy.2⟩) ⟨hx.1, hxy⟩ ⟨hy.1, le_rfl⟩ hxy
/-- Monotonicity on `[a, ∞)` from continuity and left-neighborhood domination on `(a, ∞)`. -/
theorem monotoneOn_Ici_of_continuousOn_of_forall_left_le (hcont : ContinuousOn F (Ici a))
    (hleft : ∀ t₀ ∈ Ioi a, ∃ δ > 0, ∀ t₁ ∈ Ioo (max a (t₀ - δ)) t₀, F t₁ ≤ F t₀) :
    MonotoneOn F (Ici a) := fun _ hx _ hy hxy ↦
  monotoneOn_Icc_aux (hcont.mono Icc_subset_Ici_self) (fun t₀ ht₀ ↦ hleft t₀ ht₀.1)
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy
/-- Strict monotonicity on `[a, b)` from continuity and strict left-neighborhood domination. -/
theorem strictMonoOn_of_continuousOn_of_forall_left_lt (hcont : ContinuousOn F (Ico a b))
    (hleft : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo (max a (t₀ - δ)) t₀, F t₁ < F t₀) :
    StrictMonoOn F (Ico a b) := fun _ hx _ hy hxy ↦
  strictMonoOn_Icc_aux (hcont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hy.2⟩)
    (fun t₀ ht₀ ↦ hleft t₀ ⟨ht₀.1, ht₀.2.trans hy.2⟩) ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy
/-- Strict monotonicity on `[a, ∞)` from continuity and strict left-neighborhood domination. -/
theorem strictMonoOn_Ici_of_continuousOn_of_forall_left_lt (hcont : ContinuousOn F (Ici a))
    (hleft : ∀ t₀ ∈ Ioi a, ∃ δ > 0, ∀ t₁ ∈ Ioo (max a (t₀ - δ)) t₀, F t₁ < F t₀) :
    StrictMonoOn F (Ici a) := fun _ hx _ hy hxy ↦
  strictMonoOn_Icc_aux (hcont.mono Icc_subset_Ici_self) (fun t₀ ht₀ ↦ hleft t₀ ht₀.1)
    ⟨hx, hxy.le⟩ ⟨hy, le_rfl⟩ hxy
/-- Antitonicity on `[a, b)` from continuity and right-neighborhood domination on `(a, b)`. -/
theorem antitoneOn_of_continuousOn_of_forall_right_le (hcont : ContinuousOn F (Ico a b))
    (hright : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo t₀ (min b (t₀ + δ)), F t₁ ≤ F t₀) :
    AntitoneOn F (Ico a b) := fun _ hx _ hy hxy ↦
  antitoneOn_Icc_aux (hcont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hy.2⟩)
    (fun t₀ ht₀ ↦ let ⟨δ, hδ, h⟩ := hright t₀ ⟨ht₀.1, ht₀.2.trans hy.2⟩
      ⟨δ, hδ, fun t₁ ht₁ ↦ h t₁ ⟨ht₁.1, ht₁.2.trans_le (min_le_min_right _ hy.2.le)⟩⟩)
    ⟨hx.1, hxy⟩ ⟨hy.1, le_rfl⟩ hxy
/-- Antitonicity on `[a, ∞)` from continuity and right-neighborhood domination on `(a, ∞)`. -/
theorem antitoneOn_Ici_of_continuousOn_of_forall_right_le (hcont : ContinuousOn F (Ici a))
    (hright : ∀ t₀ ∈ Ioi a, ∃ δ > 0, ∀ t₁ ∈ Ioo t₀ (t₀ + δ), F t₁ ≤ F t₀) :
    AntitoneOn F (Ici a) := fun _ hx _ hy hxy ↦
  antitoneOn_Icc_aux (hcont.mono Icc_subset_Ici_self) (fun t₀ ht₀ ↦
    let ⟨δ, hδ, h⟩ := hright t₀ ht₀.1
    ⟨δ, hδ, fun t₁ ht₁ ↦ h t₁ ⟨ht₁.1, ht₁.2.trans_le (min_le_right _ _)⟩⟩)
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy
/-- Strict antitonicity on `[a, b)` from continuity and strict right-neighborhood domination. -/
theorem strictAntiOn_of_continuousOn_of_forall_right_lt (hcont : ContinuousOn F (Ico a b))
    (hright : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t₁ ∈ Ioo t₀ (min b (t₀ + δ)), F t₁ < F t₀) :
    StrictAntiOn F (Ico a b) := fun _ hx _ hy hxy ↦
  strictAntiOn_Icc_aux (hcont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hy.2⟩)
    (fun t₀ ht₀ ↦ let ⟨δ, hδ, h⟩ := hright t₀ ⟨ht₀.1, ht₀.2.trans hy.2⟩
      ⟨δ, hδ, fun t₁ ht₁ ↦ h t₁ ⟨ht₁.1, ht₁.2.trans_le (min_le_min_right _ hy.2.le)⟩⟩)
    ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy
/-- Strict antitonicity on `[a, ∞)` from continuity and strict right-neighborhood domination. -/
theorem strictAntiOn_Ici_of_continuousOn_of_forall_right_lt (hcont : ContinuousOn F (Ici a))
    (hright : ∀ t₀ ∈ Ioi a, ∃ δ > 0, ∀ t₁ ∈ Ioo t₀ (t₀ + δ), F t₁ < F t₀) :
    StrictAntiOn F (Ici a) := fun _ hx _ hy hxy ↦
  strictAntiOn_Icc_aux (hcont.mono Icc_subset_Ici_self) (fun t₀ ht₀ ↦
    let ⟨δ, hδ, h⟩ := hright t₀ ht₀.1
    ⟨δ, hδ, fun t₁ ht₁ ↦ h t₁ ⟨ht₁.1, ht₁.2.trans_le (min_le_right _ _)⟩⟩)
    ⟨hx, hxy.le⟩ ⟨hy, le_rfl⟩ hxy

end LocalToGlobalMonotonicity

/-! ### 2. Differential-Inequality-to-Monotonicity Helpers for Locally Dominated Families -/

section LocallyDominatedDerivMonotonicity
variable {lam w w' ψ ψ' : ℝ → ℝ} {a b : ℝ}

private lemma hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun τ ↦ c * τ) c t := by
  simpa only [mul_one] using (show HasDerivAt (fun τ ↦ c * τ) (c * 1) t from
    (hasDerivAt_id t).const_mul c)
private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  simpa only [mul_comm] using (hasDerivAt_const_mul_id c t).exp
private lemma le_of_forall_pos_exp {x y c₁ c₂ : ℝ}
    (h : ∀ ε > 0, x * Real.exp (ε * c₁) < y * Real.exp (ε * c₂)) : x ≤ y := by
  have hlim (z c : ℝ) : Tendsto (fun ε : ℝ ↦ z * Real.exp (ε * c)) (𝓝[>] 0) (𝓝 z) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ z * Real.exp (ε * c)) 0 := (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).continuousAt
    simpa only [zero_mul, Real.exp_zero, mul_one] using h0.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (hlim x c₁) (hlim y c₂)
    (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (h ε hε).le)
private abbrev LocalBar (U S : Set ℝ) (f : ℝ → ℝ) (R : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ t₀ ∈ U, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = f t₀ ∧
    (∀ t ∈ S ∩ Ioo (t₀ - η) (t₀ + η), f t ≤ G t) ∧ R t₀ G'₀ (G t₀)
private lemma restrict_bar_Ici {R : ℝ → ℝ → ℝ → Prop}
    (hbar : LocalBar (Ioi a) (Ici a) lam R) : LocalBar (Ioo a b) (Ico a b) lam R :=
  fun t₀ ht₀ ↦ let ⟨G, G'₀, η, hη, h1, h2, h3, h4⟩ := hbar t₀ ht₀.1
    ⟨G, G'₀, η, hη, h1, h2, fun t ht ↦ h3 t ⟨ht.1.1, ht.2⟩, h4⟩
private lemma exists_left_lt_mul_of_deriv_gt_aux {G : ℝ → ℝ} {t₀ G'₀ η : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hw_pos : ∀ t ∈ Ico a b, 0 < w t) (hw_deriv : ∀ t ∈ Ico a b, HasDerivAt w (w' t) t)
    (hη : 0 < η) (hGd : HasDerivAt G G'₀ t₀) (hGeq : G t₀ = lam t₀)
    (hGdom : ∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t)
    (hgt : -(w' t₀ / w t₀) * G t₀ < G'₀) :
    ∃ δ > 0, ∀ t₁ ∈ Ioo (max a (t₀ - δ)) t₀, lam t₁ * w t₁ < lam t₀ * w t₀ := by
  have hw0 : 0 < w t₀ := hw_pos t₀ ⟨ht₀.1.le, ht₀.2⟩
  have hs : -(w' t₀ / w t₀) * G t₀ * w t₀ = -(G t₀ * w' t₀) := by field_simp [hw0.ne']
  have hD : 0 < G'₀ * w t₀ + G t₀ * w' t₀ := by linarith [mul_lt_mul_of_pos_right hgt hw0]
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope.mp
    (hGd.mul (hw_deriv t₀ ⟨ht₀.1.le, ht₀.2⟩))).eventually (isOpen_Ioi.mem_nhds hD))
  refine ⟨min η δ₁, lt_min hη hδ₁, fun t₁ ht₁ ↦ ?_⟩
  have hslope : 0 < (G t₁ * w t₁ - G t₀ * w t₀) / (t₁ - t₀) := by
    simpa only [slope_def_field, Set.mem_ofPred_eq, Pi.mul_apply] using hball
      ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
        ⟨by linarith [(le_max_right a _).trans_lt ht₁.1, min_le_right η δ₁], by linarith [ht₁.2]⟩,
        ht₁.2.ne⟩
  have hH_lt : G t₁ * w t₁ < lam t₀ * w t₀ := by
    rw [← hGeq]; linarith [mul_neg_of_pos_of_neg hslope (sub_neg.mpr ht₁.2),
      div_mul_cancel₀ (G t₁ * w t₁ - G t₀ * w t₀) (sub_ne_zero.mpr ht₁.2.ne)]
  have ht₁J : t₁ ∈ Ico a b := ⟨((le_max_left a _).trans_lt ht₁.1).le, ht₁.2.trans ht₀.2⟩
  exact (mul_le_mul_of_nonneg_right (hGdom t₁ ⟨ht₁J,
    by linarith [(le_max_right a _).trans_lt ht₁.1, min_le_left η δ₁], by linarith [ht₁.2]⟩)
    (hw_pos t₁ ht₁J).le).trans_lt hH_lt
private lemma exists_right_lt_mul_of_deriv_lt_aux {G : ℝ → ℝ} {t₀ G'₀ η : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hw_pos : ∀ t ∈ Ico a b, 0 < w t) (hw_deriv : ∀ t ∈ Ico a b, HasDerivAt w (w' t) t)
    (hη : 0 < η) (hGd : HasDerivAt G G'₀ t₀) (hGeq : G t₀ = lam t₀)
    (hGdom : ∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t)
    (hlt : G'₀ < -(w' t₀ / w t₀) * G t₀) :
    ∃ δ > 0, ∀ t₁ ∈ Ioo t₀ (min b (t₀ + δ)), lam t₁ * w t₁ < lam t₀ * w t₀ := by
  have hw0 : 0 < w t₀ := hw_pos t₀ ⟨ht₀.1.le, ht₀.2⟩
  have hs : -(w' t₀ / w t₀) * G t₀ * w t₀ = -(G t₀ * w' t₀) := by field_simp [hw0.ne']
  have hD : G'₀ * w t₀ + G t₀ * w' t₀ < 0 := by linarith [mul_lt_mul_of_pos_right hlt hw0]
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope.mp
    (hGd.mul (hw_deriv t₀ ⟨ht₀.1.le, ht₀.2⟩))).eventually (isOpen_Iio.mem_nhds hD))
  refine ⟨min η δ₁, lt_min hη hδ₁, fun t₁ ht₁ ↦ ?_⟩
  have hslope : (G t₁ * w t₁ - G t₀ * w t₀) / (t₁ - t₀) < 0 := by
    simpa only [slope_def_field, Set.mem_ofPred_eq, Pi.mul_apply] using hball
      ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
        ⟨by linarith [ht₁.1], by linarith [ht₁.2.trans_le (min_le_right _ _), min_le_right η δ₁]⟩,
        ht₁.1.ne'⟩
  have hH_lt : G t₁ * w t₁ < lam t₀ * w t₀ := by
    rw [← hGeq]; linarith [mul_neg_of_neg_of_pos hslope (sub_pos.mpr ht₁.1),
      div_mul_cancel₀ (G t₁ * w t₁ - G t₀ * w t₀) (sub_ne_zero.mpr ht₁.1.ne')]
  have ht₁J : t₁ ∈ Ico a b := ⟨(ht₀.1.trans ht₁.1).le, ht₁.2.trans_le (min_le_left _ _)⟩
  exact (mul_le_mul_of_nonneg_right (hGdom t₁ ⟨ht₁J, by linarith [ht₁.1],
    by linarith [ht₁.2.trans_le (min_le_right _ _), min_le_left η δ₁]⟩)
    (hw_pos t₁ ht₁J).le).trans_lt hH_lt
private lemma eps_log_deriv_eq {t₀ : ℝ} (hw : w t₀ ≠ 0) (c : ℝ) :
    (w' t₀ * Real.exp (c * t₀) + w t₀ * (c * Real.exp (c * t₀))) / (w t₀ * Real.exp (c * t₀)) =
      w' t₀ / w t₀ + c := by field_simp [hw, (Real.exp_pos (c * t₀)).ne']

/-- Strict monotonicity of `t ↦ lam t * w t` on `[a, b)` from local upper barriers. -/
theorem strictMonoOn_mul_of_locally_dominated_deriv_gt (hlam_cont : ContinuousOn lam (Ico a b))
    (hw_pos : ∀ t ∈ Ico a b, 0 < w t) (hw_deriv : ∀ t ∈ Ico a b, HasDerivAt w (w' t) t)
    (hbar : ∀ t₀ ∈ Ioo a b, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = lam t₀ ∧ (∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧
      -(w' t₀ / w t₀) * G t₀ < G'₀) : StrictMonoOn (fun t ↦ lam t * w t) (Ico a b) :=
  strictMonoOn_of_continuousOn_of_forall_left_lt
    (hlam_cont.mul fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt) fun t₀ ht₀ ↦
    let ⟨_, _, _, hη, hGd, hGeq, hGdom, hgt⟩ := hbar t₀ ht₀
    exists_left_lt_mul_of_deriv_gt_aux ht₀ hw_pos hw_deriv hη hGd hGeq hGdom hgt
/-- Strict monotonicity of `t ↦ lam t * w t` on `[a, ∞)` from local upper barriers. -/
theorem strictMonoOn_Ici_mul_of_locally_dominated_deriv_gt (hlam_cont : ContinuousOn lam (Ici a))
    (hw_pos : ∀ t ∈ Ici a, 0 < w t) (hw_deriv : ∀ t ∈ Ici a, HasDerivAt w (w' t) t)
    (hbar : ∀ t₀ ∈ Ioi a, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = lam t₀ ∧ (∀ t ∈ Ici a ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧
      -(w' t₀ / w t₀) * G t₀ < G'₀) : StrictMonoOn (fun t ↦ lam t * w t) (Ici a) :=
  fun _ ht₁ t₂ ht₂ ht₁₂ ↦ strictMonoOn_mul_of_locally_dominated_deriv_gt (b := t₂ + 1)
    (hlam_cont.mono Ico_subset_Ici_self) (fun _ h ↦ hw_pos _ h.1) (fun _ h ↦ hw_deriv _ h.1)
    (restrict_bar_Ici (R := fun t g' g ↦ -(w' t / w t) * g < g') hbar) ⟨ht₁, by linarith⟩
    ⟨ht₂, by linarith⟩ ht₁₂
/-- Monotonicity of `t ↦ lam t * w t` on `[a, b)` from non-strict local upper barriers. -/
theorem monotoneOn_mul_of_locally_dominated_deriv_ge (hlam_cont : ContinuousOn lam (Ico a b))
    (hlam_pos : ∀ t ∈ Ico a b, 0 < lam t) (hw_pos : ∀ t ∈ Ico a b, 0 < w t)
    (hw_deriv : ∀ t ∈ Ico a b, HasDerivAt w (w' t) t)
    (hbar : ∀ t₀ ∈ Ioo a b, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = lam t₀ ∧ (∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧
      -(w' t₀ / w t₀) * G t₀ ≤ G'₀) : MonotoneOn (fun t ↦ lam t * w t) (Ico a b) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂; rcases eq_or_lt_of_le ht₁₂ with rfl | hlt; · exact le_rfl
  refine le_of_forall_pos_exp (c₁ := t₁) (c₂ := t₂) fun ε hε ↦ ?_
  simpa only [mul_assoc] using strictMonoOn_mul_of_locally_dominated_deriv_gt hlam_cont
    (fun t ht ↦ mul_pos (hw_pos t ht) (Real.exp_pos _))
    (fun t ht ↦ (hw_deriv t ht).mul (hasDerivAt_exp_mul ε t)) (fun t₀ ht₀ ↦
      let ⟨G, G'₀, η, hη, hGd, hGeq, hGdom, hge⟩ := hbar t₀ ht₀
      ⟨G, G'₀, η, hη, hGd, hGeq, hGdom, by
        rw [eps_log_deriv_eq (hw_pos t₀ ⟨ht₀.1.le, ht₀.2⟩).ne' ε]
        nlinarith [hGeq.symm ▸ hlam_pos t₀ ⟨ht₀.1.le, ht₀.2⟩]⟩) ht₁ ht₂ hlt
/-- Monotonicity of `t ↦ lam t * w t` on `[a, ∞)` from non-strict local upper barriers. -/
theorem monotoneOn_Ici_mul_of_locally_dominated_deriv_ge (hlam_cont : ContinuousOn lam (Ici a))
    (hlam_pos : ∀ t ∈ Ici a, 0 < lam t) (hw_pos : ∀ t ∈ Ici a, 0 < w t)
    (hw_deriv : ∀ t ∈ Ici a, HasDerivAt w (w' t) t)
    (hbar : ∀ t₀ ∈ Ioi a, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = lam t₀ ∧ (∀ t ∈ Ici a ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧
      -(w' t₀ / w t₀) * G t₀ ≤ G'₀) : MonotoneOn (fun t ↦ lam t * w t) (Ici a) :=
  fun _ ht₁ t₂ ht₂ ht₁₂ ↦ monotoneOn_mul_of_locally_dominated_deriv_ge (b := t₂ + 1)
    (hlam_cont.mono Ico_subset_Ici_self) (fun _ h ↦ hlam_pos _ h.1) (fun _ h ↦ hw_pos _ h.1)
    (fun _ h ↦ hw_deriv _ h.1) (restrict_bar_Ici (R := fun t g' g ↦ -(w' t / w t) * g ≤ g') hbar)
    ⟨ht₁, by linarith⟩ ⟨ht₂, by linarith⟩ ht₁₂
/-- Strict antitonicity of `t ↦ lam t * w t` on `[a, b)` from local upper barriers. -/
theorem strictAntiOn_mul_of_locally_dominated_deriv_lt (hlam_cont : ContinuousOn lam (Ico a b))
    (hw_pos : ∀ t ∈ Ico a b, 0 < w t) (hw_deriv : ∀ t ∈ Ico a b, HasDerivAt w (w' t) t)
    (hbar : ∀ t₀ ∈ Ioo a b, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = lam t₀ ∧ (∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧
      G'₀ < -(w' t₀ / w t₀) * G t₀) : StrictAntiOn (fun t ↦ lam t * w t) (Ico a b) :=
  strictAntiOn_of_continuousOn_of_forall_right_lt
    (hlam_cont.mul fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt) fun t₀ ht₀ ↦
    let ⟨_, _, _, hη, hGd, hGeq, hGdom, hlt⟩ := hbar t₀ ht₀
    exists_right_lt_mul_of_deriv_lt_aux ht₀ hw_pos hw_deriv hη hGd hGeq hGdom hlt
/-- Strict antitonicity of `t ↦ lam t * w t` on `[a, ∞)` from local upper barriers. -/
theorem strictAntiOn_Ici_mul_of_locally_dominated_deriv_lt (hlam_cont : ContinuousOn lam (Ici a))
    (hw_pos : ∀ t ∈ Ici a, 0 < w t) (hw_deriv : ∀ t ∈ Ici a, HasDerivAt w (w' t) t)
    (hbar : ∀ t₀ ∈ Ioi a, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = lam t₀ ∧ (∀ t ∈ Ici a ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧
      G'₀ < -(w' t₀ / w t₀) * G t₀) : StrictAntiOn (fun t ↦ lam t * w t) (Ici a) :=
  fun _ ht₁ t₂ ht₂ ht₁₂ ↦ strictAntiOn_mul_of_locally_dominated_deriv_lt (b := t₂ + 1)
    (hlam_cont.mono Ico_subset_Ici_self) (fun _ h ↦ hw_pos _ h.1) (fun _ h ↦ hw_deriv _ h.1)
    (restrict_bar_Ici (R := fun t g' g ↦ g' < -(w' t / w t) * g) hbar) ⟨ht₁, by linarith⟩
    ⟨ht₂, by linarith⟩ ht₁₂
/-- Antitonicity of `t ↦ lam t * w t` on `[a, b)` from non-strict local upper barriers. -/
theorem antitoneOn_mul_of_locally_dominated_deriv_le (hlam_cont : ContinuousOn lam (Ico a b))
    (hlam_pos : ∀ t ∈ Ico a b, 0 < lam t) (hw_pos : ∀ t ∈ Ico a b, 0 < w t)
    (hw_deriv : ∀ t ∈ Ico a b, HasDerivAt w (w' t) t)
    (hbar : ∀ t₀ ∈ Ioo a b, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = lam t₀ ∧ (∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧
      G'₀ ≤ -(w' t₀ / w t₀) * G t₀) : AntitoneOn (fun t ↦ lam t * w t) (Ico a b) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂; rcases eq_or_lt_of_le ht₁₂ with rfl | hlt; · exact le_rfl
  refine le_of_forall_pos_exp (c₁ := -t₂) (c₂ := -t₁) fun ε hε ↦ ?_
  simpa only [mul_assoc, mul_neg, neg_mul] using strictAntiOn_mul_of_locally_dominated_deriv_lt
    hlam_cont (fun t ht ↦ mul_pos (hw_pos t ht) (Real.exp_pos _))
    (fun t ht ↦ (hw_deriv t ht).mul (hasDerivAt_exp_mul (-ε) t)) (fun t₀ ht₀ ↦
      let ⟨G, G'₀, η, hη, hGd, hGeq, hGdom, hle⟩ := hbar t₀ ht₀
      ⟨G, G'₀, η, hη, hGd, hGeq, hGdom, by
        rw [eps_log_deriv_eq (hw_pos t₀ ⟨ht₀.1.le, ht₀.2⟩).ne' (-ε)]
        nlinarith [hGeq.symm ▸ hlam_pos t₀ ⟨ht₀.1.le, ht₀.2⟩]⟩) ht₁ ht₂ hlt
/-- Antitonicity of `t ↦ lam t * w t` on `[a, ∞)` from non-strict local upper barriers. -/
theorem antitoneOn_Ici_mul_of_locally_dominated_deriv_le (hlam_cont : ContinuousOn lam (Ici a))
    (hlam_pos : ∀ t ∈ Ici a, 0 < lam t) (hw_pos : ∀ t ∈ Ici a, 0 < w t)
    (hw_deriv : ∀ t ∈ Ici a, HasDerivAt w (w' t) t)
    (hbar : ∀ t₀ ∈ Ioi a, ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧
      G t₀ = lam t₀ ∧ (∀ t ∈ Ici a ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧
      G'₀ ≤ -(w' t₀ / w t₀) * G t₀) : AntitoneOn (fun t ↦ lam t * w t) (Ici a) :=
  fun _ ht₁ t₂ ht₂ ht₁₂ ↦ antitoneOn_mul_of_locally_dominated_deriv_le (b := t₂ + 1)
    (hlam_cont.mono Ico_subset_Ici_self) (fun _ h ↦ hlam_pos _ h.1) (fun _ h ↦ hw_pos _ h.1)
    (fun _ h ↦ hw_deriv _ h.1) (restrict_bar_Ici (R := fun t g' g ↦ g' ≤ -(w' t / w t) * g) hbar)
    ⟨ht₁, by linarith⟩ ⟨ht₂, by linarith⟩ ht₁₂
private lemma log_lt_of_mul {u v : ℝ} (hu : 0 < lam u) (hv : 0 < lam v)
    (h : lam u * Real.exp (ψ u) < lam v * Real.exp (ψ v)) :
    Real.log (lam u) + ψ u < Real.log (lam v) + ψ v := by
  simpa only [Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_mul hv.ne' (Real.exp_pos _).ne',
    Real.log_exp] using Real.log_lt_log (mul_pos hu (Real.exp_pos _)) h
private lemma log_le_of_mul {u v : ℝ} (hu : 0 < lam u) (hv : 0 < lam v)
    (h : lam u * Real.exp (ψ u) ≤ lam v * Real.exp (ψ v)) :
    Real.log (lam u) + ψ u ≤ Real.log (lam v) + ψ v := by
  simpa only [Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_mul hv.ne' (Real.exp_pos _).ne',
    Real.log_exp] using Real.log_le_log (mul_pos hu (Real.exp_pos _)) h
private lemma exp_barrier_of_log_barrier {R : ℝ → ℝ → Prop}
    (hbar : LocalBar (Ioo a b) (Ico a b) lam (fun t₀ g' g ↦ R g' (-ψ' t₀ * g))) :
    LocalBar (Ioo a b) (Ico a b) lam
      (fun t₀ g' g ↦ R g' (-((Real.exp (ψ t₀) * ψ' t₀) / Real.exp (ψ t₀)) * g)) := fun t₀ ht₀ ↦
  let ⟨G, G'₀, η, hη, h1, h2, h3, h4⟩ := hbar t₀ ht₀; ⟨G, G'₀, η, hη, h1, h2, h3, by
    dsimp only; rwa [mul_div_cancel_left₀ (ψ' t₀) (Real.exp_pos _).ne']⟩
/-- Strict monotonicity of `t ↦ log (lam t) + ψ t` on `[a, b)` from local upper barriers. -/
theorem strictMonoOn_log_add_of_locally_dominated_deriv_gt
    (hlam_cont : ContinuousOn lam (Ico a b)) (hlam_pos : ∀ t ∈ Ico a b, 0 < lam t)
    (hψ_deriv : ∀ t ∈ Ico a b, HasDerivAt ψ (ψ' t) t) (hbar : ∀ t₀ ∈ Ioo a b,
      ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = lam t₀ ∧
      (∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧ -ψ' t₀ * G t₀ < G'₀) :
    StrictMonoOn (fun t ↦ Real.log (lam t) + ψ t) (Ico a b) := fun _ ht₁ _ ht₂ ht₁₂ ↦
  log_lt_of_mul (hlam_pos _ ht₁) (hlam_pos _ ht₂) (strictMonoOn_mul_of_locally_dominated_deriv_gt
    hlam_cont (fun _ _ ↦ Real.exp_pos _) (fun t ht ↦ (hψ_deriv t ht).exp)
    (exp_barrier_of_log_barrier (R := (· > ·)) hbar) ht₁ ht₂ ht₁₂)
/-- Strict monotonicity of `t ↦ log (lam t) + ψ t` on `[a, ∞)` from local upper barriers. -/
theorem strictMonoOn_Ici_log_add_of_locally_dominated_deriv_gt
    (hlam_cont : ContinuousOn lam (Ici a)) (hlam_pos : ∀ t ∈ Ici a, 0 < lam t)
    (hψ_deriv : ∀ t ∈ Ici a, HasDerivAt ψ (ψ' t) t) (hbar : ∀ t₀ ∈ Ioi a,
      ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = lam t₀ ∧
      (∀ t ∈ Ici a ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧ -ψ' t₀ * G t₀ < G'₀) :
    StrictMonoOn (fun t ↦ Real.log (lam t) + ψ t) (Ici a) := fun _ ht₁ t₂ ht₂ ht₁₂ ↦
  strictMonoOn_log_add_of_locally_dominated_deriv_gt (b := t₂ + 1)
    (hlam_cont.mono Ico_subset_Ici_self) (fun _ h ↦ hlam_pos _ h.1) (fun _ h ↦ hψ_deriv _ h.1)
    (restrict_bar_Ici (R := fun t g' g ↦ -ψ' t * g < g') hbar) ⟨ht₁, by linarith⟩
    ⟨ht₂, by linarith⟩ ht₁₂
/-- Monotonicity of `t ↦ log (lam t) + ψ t` on `[a, b)` from non-strict local upper barriers. -/
theorem monotoneOn_log_add_of_locally_dominated_deriv_ge
    (hlam_cont : ContinuousOn lam (Ico a b)) (hlam_pos : ∀ t ∈ Ico a b, 0 < lam t)
    (hψ_deriv : ∀ t ∈ Ico a b, HasDerivAt ψ (ψ' t) t) (hbar : ∀ t₀ ∈ Ioo a b,
      ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = lam t₀ ∧
      (∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧ -ψ' t₀ * G t₀ ≤ G'₀) :
    MonotoneOn (fun t ↦ Real.log (lam t) + ψ t) (Ico a b) := fun _ ht₁ _ ht₂ ht₁₂ ↦
  log_le_of_mul (hlam_pos _ ht₁) (hlam_pos _ ht₂) (monotoneOn_mul_of_locally_dominated_deriv_ge
    hlam_cont hlam_pos (fun _ _ ↦ Real.exp_pos _) (fun t ht ↦ (hψ_deriv t ht).exp)
    (exp_barrier_of_log_barrier (R := (· ≥ ·)) hbar) ht₁ ht₂ ht₁₂)
/-- Monotonicity of `t ↦ log (lam t) + ψ t` on `[a, ∞)` from non-strict local upper barriers. -/
theorem monotoneOn_Ici_log_add_of_locally_dominated_deriv_ge
    (hlam_cont : ContinuousOn lam (Ici a)) (hlam_pos : ∀ t ∈ Ici a, 0 < lam t)
    (hψ_deriv : ∀ t ∈ Ici a, HasDerivAt ψ (ψ' t) t) (hbar : ∀ t₀ ∈ Ioi a,
      ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = lam t₀ ∧
      (∀ t ∈ Ici a ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧ -ψ' t₀ * G t₀ ≤ G'₀) :
    MonotoneOn (fun t ↦ Real.log (lam t) + ψ t) (Ici a) := fun _ ht₁ t₂ ht₂ ht₁₂ ↦
  monotoneOn_log_add_of_locally_dominated_deriv_ge (b := t₂ + 1)
    (hlam_cont.mono Ico_subset_Ici_self) (fun _ h ↦ hlam_pos _ h.1) (fun _ h ↦ hψ_deriv _ h.1)
    (restrict_bar_Ici (R := fun t g' g ↦ -ψ' t * g ≤ g') hbar) ⟨ht₁, by linarith⟩
    ⟨ht₂, by linarith⟩ ht₁₂
/-- Strict antitonicity of `t ↦ log (lam t) + ψ t` on `[a, b)` from local upper barriers. -/
theorem strictAntiOn_log_add_of_locally_dominated_deriv_lt
    (hlam_cont : ContinuousOn lam (Ico a b)) (hlam_pos : ∀ t ∈ Ico a b, 0 < lam t)
    (hψ_deriv : ∀ t ∈ Ico a b, HasDerivAt ψ (ψ' t) t) (hbar : ∀ t₀ ∈ Ioo a b,
      ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = lam t₀ ∧
      (∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧ G'₀ < -ψ' t₀ * G t₀) :
    StrictAntiOn (fun t ↦ Real.log (lam t) + ψ t) (Ico a b) := fun _ ht₁ _ ht₂ ht₁₂ ↦
  log_lt_of_mul (hlam_pos _ ht₂) (hlam_pos _ ht₁) (strictAntiOn_mul_of_locally_dominated_deriv_lt
    hlam_cont (fun _ _ ↦ Real.exp_pos _) (fun t ht ↦ (hψ_deriv t ht).exp)
    (exp_barrier_of_log_barrier (R := (· < ·)) hbar) ht₁ ht₂ ht₁₂)
/-- Strict antitonicity of `t ↦ log (lam t) + ψ t` on `[a, ∞)` from local upper barriers. -/
theorem strictAntiOn_Ici_log_add_of_locally_dominated_deriv_lt
    (hlam_cont : ContinuousOn lam (Ici a)) (hlam_pos : ∀ t ∈ Ici a, 0 < lam t)
    (hψ_deriv : ∀ t ∈ Ici a, HasDerivAt ψ (ψ' t) t) (hbar : ∀ t₀ ∈ Ioi a,
      ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = lam t₀ ∧
      (∀ t ∈ Ici a ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧ G'₀ < -ψ' t₀ * G t₀) :
    StrictAntiOn (fun t ↦ Real.log (lam t) + ψ t) (Ici a) := fun _ ht₁ t₂ ht₂ ht₁₂ ↦
  strictAntiOn_log_add_of_locally_dominated_deriv_lt (b := t₂ + 1)
    (hlam_cont.mono Ico_subset_Ici_self) (fun _ h ↦ hlam_pos _ h.1) (fun _ h ↦ hψ_deriv _ h.1)
    (restrict_bar_Ici (R := fun t g' g ↦ g' < -ψ' t * g) hbar) ⟨ht₁, by linarith⟩
    ⟨ht₂, by linarith⟩ ht₁₂
/-- Antitonicity of `t ↦ log (lam t) + ψ t` on `[a, b)` from non-strict local upper barriers. -/
theorem antitoneOn_log_add_of_locally_dominated_deriv_le
    (hlam_cont : ContinuousOn lam (Ico a b)) (hlam_pos : ∀ t ∈ Ico a b, 0 < lam t)
    (hψ_deriv : ∀ t ∈ Ico a b, HasDerivAt ψ (ψ' t) t) (hbar : ∀ t₀ ∈ Ioo a b,
      ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = lam t₀ ∧
      (∀ t ∈ Ico a b ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧ G'₀ ≤ -ψ' t₀ * G t₀) :
    AntitoneOn (fun t ↦ Real.log (lam t) + ψ t) (Ico a b) := fun _ ht₁ _ ht₂ ht₁₂ ↦
  log_le_of_mul (hlam_pos _ ht₂) (hlam_pos _ ht₁) (antitoneOn_mul_of_locally_dominated_deriv_le
    hlam_cont hlam_pos (fun _ _ ↦ Real.exp_pos _) (fun t ht ↦ (hψ_deriv t ht).exp)
    (exp_barrier_of_log_barrier (R := (· ≤ ·)) hbar) ht₁ ht₂ ht₁₂)
/-- Antitonicity of `t ↦ log (lam t) + ψ t` on `[a, ∞)` from non-strict local upper barriers. -/
theorem antitoneOn_Ici_log_add_of_locally_dominated_deriv_le
    (hlam_cont : ContinuousOn lam (Ici a)) (hlam_pos : ∀ t ∈ Ici a, 0 < lam t)
    (hψ_deriv : ∀ t ∈ Ici a, HasDerivAt ψ (ψ' t) t) (hbar : ∀ t₀ ∈ Ioi a,
      ∃ G : ℝ → ℝ, ∃ G'₀ η : ℝ, 0 < η ∧ HasDerivAt G G'₀ t₀ ∧ G t₀ = lam t₀ ∧
      (∀ t ∈ Ici a ∩ Ioo (t₀ - η) (t₀ + η), lam t ≤ G t) ∧ G'₀ ≤ -ψ' t₀ * G t₀) :
    AntitoneOn (fun t ↦ Real.log (lam t) + ψ t) (Ici a) := fun _ ht₁ t₂ ht₂ ht₁₂ ↦
  antitoneOn_log_add_of_locally_dominated_deriv_le (b := t₂ + 1)
    (hlam_cont.mono Ico_subset_Ici_self) (fun _ h ↦ hlam_pos _ h.1) (fun _ h ↦ hψ_deriv _ h.1)
    (restrict_bar_Ici (R := fun t g' g ↦ g' ≤ -ψ' t * g) hbar) ⟨ht₁, by linarith⟩
    ⟨ht₂, by linarith⟩ ht₁₂

end LocallyDominatedDerivMonotonicity

/-! ### 3. Almost-Everywhere Differentiability and Reparametrization Invariance -/

section AeDifferentiability
variable {f lam w ψ φ φ' : ℝ → ℝ} {a b : ℝ}

private lemma ae_Ico_of_ae_Ioo {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Ioo a b)), P t) : ∀ᵐ t ∂(volume.restrict (Ico a b)), P t := by
  rw [ae_restrict_iff' measurableSet_Ioo] at h; rw [ae_restrict_iff' measurableSet_Ico]
  filter_upwards [h, volume.ae_ne a] with t ht hne hmem
  exact ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩

/-- Open-cover gluing for almost-everywhere differentiability on `[a, b)`. -/
theorem ae_differentiableAt_Ico_of_locally_Ioo
    (h : ∀ t₀ ∈ Ioo a b, ∃ c d, t₀ ∈ Ioo c d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ᵐ t ∂(volume.restrict (Ioo c d)), DifferentiableAt ℝ f t) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ f t := by
  refine ae_Ico_of_ae_Ioo ?_; let Q : Set (ℚ × ℚ) := {q | (q.1 : ℝ) < (q.2 : ℝ) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo (q.1 : ℝ) (q.2 : ℝ))), DifferentiableAt ℝ f t}
  have hsub : Ioo a b ⊆ ⋃ q ∈ Q, Ioo (q.1 : ℝ) (q.2 : ℝ) := fun t₀ ht₀ ↦ by
    obtain ⟨c, d, ht₀_cd, _, hae⟩ := h t₀ ht₀
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn ht₀_cd.1
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn ht₀_cd.2
    exact mem_iUnion₂.mpr ⟨(q₁, q₂), ⟨hq₁_lt.trans hq₂_gt,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hq₁_gt.le hq₂_lt.le) hae⟩,
      ⟨hq₁_lt, hq₂_gt⟩⟩
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  rw [ae_restrict_biUnion_iff _ (Set.to_countable Q)]; exact fun _ hq ↦ hq.2
/-- Subinterval exhaustion for almost-everywhere differentiability on `[a, b)`. -/
theorem ae_differentiableAt_Ico_of_forall_Ioo (h : ∀ c d, a < c → c < d → d < b →
    ∀ᵐ t ∂(volume.restrict (Ioo c d)), DifferentiableAt ℝ f t) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ f t :=
  ae_differentiableAt_Ico_of_locally_Ioo fun t₀ ht₀ ↦
    ⟨(a + t₀) / 2, (t₀ + b) / 2, ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩,
      fun _ ht ↦ ⟨by linarith [ht₀.1, ht.1], by linarith [ht₀.2, ht.2]⟩,
      h _ _ (by linarith [ht₀.1]) (by linarith [ht₀.1, ht₀.2]) (by linarith [ht₀.2])⟩
/-- Countable exhaustion for almost-everywhere differentiability on `[a, ∞)`. -/
theorem ae_differentiableAt_Ici_of_forall_Ico
    (h : ∀ b > a, ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ f t) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), DifferentiableAt ℝ f t := by
  have hcover : Ici a ⊆ ⋃ n : ℕ, Ico a (a + (n : ℝ) + 1) := fun t ht ↦
    let ⟨n, hn⟩ := exists_nat_gt (t - a); mem_iUnion.mpr ⟨n, ht, by linarith⟩
  refine ae_restrict_of_ae_restrict_of_subset hcover ?_; rw [ae_restrict_iUnion_iff]
  exact fun n ↦ h (a + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
/-- Any function monotone on `[a, b)` is differentiable almost everywhere on `[a, b)`. -/
theorem ae_differentiableAt_of_monotoneOn_Ico (hf : MonotoneOn f (Ico a b)) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ f t := by
  refine ae_Ico_of_ae_Ioo ?_
  filter_upwards [(hf.mono Ioo_subset_Ico_self).ae_differentiableWithinAt measurableSet_Ioo,
    ae_restrict_mem measurableSet_Ioo] with t hdiff ht
  exact hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht)
/-- Any function monotone on `[a, ∞)` is differentiable almost everywhere on `[a, ∞)`. -/
theorem ae_differentiableAt_of_monotoneOn_Ici (hf : MonotoneOn f (Ici a)) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), DifferentiableAt ℝ f t :=
  ae_differentiableAt_Ici_of_forall_Ico fun _ _ ↦
    ae_differentiableAt_of_monotoneOn_Ico (hf.mono Ico_subset_Ici_self)
/-- Any function antitone on `[a, b)` is differentiable almost everywhere on `[a, b)`. -/
theorem ae_differentiableAt_of_antitoneOn_Ico (hf : AntitoneOn f (Ico a b)) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ f t := by
  filter_upwards [ae_differentiableAt_of_monotoneOn_Ico hf.neg] with t ht
  exact (show f = fun x ↦ -((-f) x) from funext fun x ↦ (neg_neg (f x)).symm) ▸ ht.neg
/-- Any function antitone on `[a, ∞)` is differentiable almost everywhere on `[a, ∞)`. -/
theorem ae_differentiableAt_of_antitoneOn_Ici (hf : AntitoneOn f (Ici a)) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), DifferentiableAt ℝ f t :=
  ae_differentiableAt_Ici_of_forall_Ico fun _ _ ↦
    ae_differentiableAt_of_antitoneOn_Ico (hf.mono Ico_subset_Ici_self)
/-- Almost-everywhere differentiability of `lam` on `[a, b)` from monotonicity of `lam * w`. -/
theorem ae_differentiableAt_of_monotoneOn_mul_pos
    (hmono : MonotoneOn (fun t ↦ lam t * w t) (Ico a b))
    (hw_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ w t) (hw_ne : ∀ t ∈ Ioo a b, w t ≠ 0) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ lam t := by
  refine ae_Ico_of_ae_Ioo ?_; filter_upwards [ae_restrict_of_ae_restrict_of_subset
    Ioo_subset_Ico_self (ae_differentiableAt_of_monotoneOn_Ico hmono),
    ae_restrict_mem measurableSet_Ioo] with t hd ht
  exact (hd.div (hw_diff t ht) (hw_ne t ht)).congr_of_eventuallyEq (eventually_of_mem
    (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦ (mul_div_cancel_right₀ (lam τ) (hw_ne τ hτ)).symm)
/-- Almost-everywhere differentiability of `lam` on `[a, ∞)` from monotonicity of `lam * w`. -/
theorem ae_differentiableAt_of_monotoneOn_Ici_mul_pos
    (hmono : MonotoneOn (fun t ↦ lam t * w t) (Ici a))
    (hw_diff : ∀ t ∈ Ioi a, DifferentiableAt ℝ w t) (hw_ne : ∀ t ∈ Ioi a, w t ≠ 0) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), DifferentiableAt ℝ lam t :=
  ae_differentiableAt_Ici_of_forall_Ico fun _ _ ↦ ae_differentiableAt_of_monotoneOn_mul_pos
    (hmono.mono Ico_subset_Ici_self) (fun t ht ↦ hw_diff t ht.1) (fun t ht ↦ hw_ne t ht.1)
/-- Almost-everywhere differentiability of `lam` on `[a, b)` from antitonicity of `lam * w`. -/
theorem ae_differentiableAt_of_antitoneOn_mul_pos
    (hanti : AntitoneOn (fun t ↦ lam t * w t) (Ico a b))
    (hw_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ w t) (hw_ne : ∀ t ∈ Ioo a b, w t ≠ 0) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ lam t :=
  ae_differentiableAt_of_monotoneOn_mul_pos (w := fun t ↦ -w t)
    (fun _ hx _ hy hxy ↦ by simpa only [mul_neg, neg_le_neg_iff] using hanti hx hy hxy)
    (fun t ht ↦ (hw_diff t ht).fun_neg) (fun t ht ↦ neg_ne_zero.mpr (hw_ne t ht))
/-- Almost-everywhere differentiability of `lam` on `[a, ∞)` from antitonicity of `lam * w`. -/
theorem ae_differentiableAt_of_antitoneOn_Ici_mul_pos
    (hanti : AntitoneOn (fun t ↦ lam t * w t) (Ici a))
    (hw_diff : ∀ t ∈ Ioi a, DifferentiableAt ℝ w t) (hw_ne : ∀ t ∈ Ioi a, w t ≠ 0) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), DifferentiableAt ℝ lam t :=
  ae_differentiableAt_Ici_of_forall_Ico fun _ _ ↦ ae_differentiableAt_of_antitoneOn_mul_pos
    (hanti.mono Ico_subset_Ici_self) (fun t ht ↦ hw_diff t ht.1) (fun t ht ↦ hw_ne t ht.1)
private lemma ae_differentiableAt_of_log_add_Ico_aux (hdiff : ∀ᵐ t ∂(volume.restrict (Ico a b)),
      DifferentiableAt ℝ (fun τ ↦ Real.log (lam τ) + ψ τ) t)
    (hlam_pos : ∀ t ∈ Ioo a b, 0 < lam t) (hψ_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ ψ t) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ lam t := by
  refine ae_Ico_of_ae_Ioo ?_; filter_upwards [ae_restrict_of_ae_restrict_of_subset
    Ioo_subset_Ico_self hdiff, ae_restrict_mem measurableSet_Ioo] with t hd ht
  refine ((hd.sub (hψ_diff t ht)).exp).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
  rw [Pi.sub_apply, add_sub_cancel_right, Real.exp_log (hlam_pos τ hτ)]
/-- Almost-everywhere differentiability of `lam` on `[a, b)` from monotone `log lam + ψ`. -/
theorem ae_differentiableAt_of_monotoneOn_log_add (hlam_pos : ∀ t ∈ Ioo a b, 0 < lam t)
    (hψ_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ ψ t)
    (hmono : MonotoneOn (fun t ↦ Real.log (lam t) + ψ t) (Ico a b)) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ lam t :=
  ae_differentiableAt_of_log_add_Ico_aux (ae_differentiableAt_of_monotoneOn_Ico hmono)
    hlam_pos hψ_diff
/-- Almost-everywhere differentiability of `lam` on `[a, ∞)` from monotone `log lam + ψ`. -/
theorem ae_differentiableAt_of_monotoneOn_Ici_log_add (hlam_pos : ∀ t ∈ Ioi a, 0 < lam t)
    (hψ_diff : ∀ t ∈ Ioi a, DifferentiableAt ℝ ψ t)
    (hmono : MonotoneOn (fun t ↦ Real.log (lam t) + ψ t) (Ici a)) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), DifferentiableAt ℝ lam t :=
  ae_differentiableAt_Ici_of_forall_Ico fun _ _ ↦ ae_differentiableAt_of_monotoneOn_log_add
    (fun t ht ↦ hlam_pos t ht.1) (fun t ht ↦ hψ_diff t ht.1) (hmono.mono Ico_subset_Ici_self)
/-- Almost-everywhere differentiability of `lam` on `[a, b)` from antitone `log lam + ψ`. -/
theorem ae_differentiableAt_of_antitoneOn_log_add (hlam_pos : ∀ t ∈ Ioo a b, 0 < lam t)
    (hψ_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ ψ t)
    (hanti : AntitoneOn (fun t ↦ Real.log (lam t) + ψ t) (Ico a b)) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ lam t :=
  ae_differentiableAt_of_log_add_Ico_aux (ae_differentiableAt_of_antitoneOn_Ico hanti)
    hlam_pos hψ_diff
/-- Almost-everywhere differentiability of `lam` on `[a, ∞)` from antitone `log lam + ψ`. -/
theorem ae_differentiableAt_of_antitoneOn_Ici_log_add (hlam_pos : ∀ t ∈ Ioi a, 0 < lam t)
    (hψ_diff : ∀ t ∈ Ioi a, DifferentiableAt ℝ ψ t)
    (hanti : AntitoneOn (fun t ↦ Real.log (lam t) + ψ t) (Ici a)) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), DifferentiableAt ℝ lam t :=
  ae_differentiableAt_Ici_of_forall_Ico fun _ _ ↦ ae_differentiableAt_of_antitoneOn_log_add
    (fun t ht ↦ hlam_pos t ht.1) (fun t ht ↦ hψ_diff t ht.1) (hanti.mono Ico_subset_Ici_self)
private lemma volume_preimage_Icc_eq_zero_of_deriv_pos {c d : ℝ} (hcd : c ≤ d)
    (hφ_deriv : ∀ t ∈ Icc c d, HasDerivAt φ (φ' t) t) (hφ'_cont : ContinuousOn φ' (Icc c d))
    (hφ'_pos : ∀ t ∈ Icc c d, 0 < φ' t) {N : Set ℝ} (hN : volume N = 0) :
    volume (Icc c d ∩ φ ⁻¹' N) = 0 := by
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd⟩ hφ'_cont
  let m := φ' t_min; have hm_pos : 0 < m := hφ'_pos t_min ht_min
  have hm_dist : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, m * dist x y ≤ dist (φ x) (φ y) := by
    intro x hx y hy; wlog hxy : y ≤ x generalizing x y
    · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
    have hsub : Icc y x ⊆ Icc c d := Icc_subset_Icc hy.1 hx.2
    have h1 := (convex_Icc y x).mul_sub_le_image_sub_of_le_deriv
      (fun z hz ↦ (hφ_deriv z (hsub hz)).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun z hz ↦
        (hφ_deriv z (hsub ⟨hz.1.le, hz.2.le⟩)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro z hz; rw [(hφ_deriv z (hsub ⟨hz.1.le, hz.2.le⟩)).deriv]
          exact hmin (hsub ⟨hz.1.le, hz.2.le⟩)) y ⟨le_rfl, hxy⟩ x ⟨hxy, le_rfl⟩ hxy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (by nlinarith))]; exact h1
  have hinj : InjOn φ (Icc c d) := fun x hx y hy hxy ↦ dist_le_zero.mp
    (nonpos_of_mul_nonpos_right (by simpa only [hxy, dist_self] using hm_dist x hx y hy) hm_pos)
  let A := Icc c d ∩ φ ⁻¹' N; let B := φ '' A; let g : ℝ → ℝ := Function.invFunOn φ A
  have hB0 : volume B = 0 := measure_mono_null (by rintro _ ⟨_, hx, rfl⟩; exact hx.2) hN
  have hg_inv : ∀ x ∈ A, g (φ x) = x := fun x hx ↦
    hinj (Function.invFunOn_apply_mem hx).1 hx.1 (Function.invFunOn_apply_eq hx)
  let K : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm_pos.le⟩; have hg_lip : LipschitzOnWith K g B := by
    rw [lipschitzOnWith_iff_dist_le_mul]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hg_inv x hx, hg_inv y hy]; change dist x y ≤ m⁻¹ * dist (φ x) (φ y)
    rw [← div_eq_inv_mul, le_div_iff₀' hm_pos]; exact hm_dist x hx.1 y hy.1
  have hhaus := hg_lip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [MeasureTheory.hausdorffMeasure_real, ENNReal.rpow_one, hB0, mul_zero,
    nonpos_iff_eq_zero] at hhaus
  have hAgB : A ⊆ g '' B := fun x hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, hg_inv x hx⟩
  exact measure_mono_null hAgB hhaus
/-- Reparametrization invariance of almost-everywhere differentiability on `[a, b)`. -/
theorem ae_differentiableAt_comp_of_strictMono_deriv_pos_Ico
    (hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t) (hφ'_cont : ContinuousOn φ' (Ioo a b))
    (hφ'_pos : ∀ t ∈ Ioo a b, 0 < φ' t)
    (hf_ae : ∀ᵐ s ∂(volume.restrict (φ '' Ioo a b)), DifferentiableAt ℝ f s) :
    ∀ᵐ t ∂(volume.restrict (Ico a b)), DifferentiableAt ℝ (f ∘ φ) t := by
  refine ae_differentiableAt_Ico_of_forall_Ioo fun c d hac hcd hdb ↦ ?_
  have hsub : Icc c d ⊆ Ioo a b := fun t ht ↦ ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hmeas : MeasurableSet (φ '' Icc c d) := (isCompact_Icc.image_of_continuousOn fun t ht ↦
    (hφ_deriv t (hsub ht)).continuousAt.continuousWithinAt).isClosed.measurableSet
  have hf_sub := ae_restrict_of_ae_restrict_of_subset (image_mono hsub) hf_ae
  rw [ae_restrict_iff' hmeas, ae_iff] at hf_sub
  let N := {s : ℝ | s ∈ φ '' Icc c d ∧ ¬DifferentiableAt ℝ f s}
  have hsubN : N ⊆ {s : ℝ | ¬(s ∈ φ '' Icc c d → DifferentiableAt ℝ f s)} :=
    fun _ hs h ↦ hs.2 (h hs.1)
  have hpre := volume_preimage_Icc_eq_zero_of_deriv_pos hcd.le (fun t ht ↦ hφ_deriv t (hsub ht))
    (hφ'_cont.mono hsub) (fun t ht ↦ hφ'_pos t (hsub ht)) (measure_mono_null hsubN hf_sub)
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]; refine measure_mono_null (fun t ht ↦ ?_) hpre
  simp only [Set.mem_ofPred_eq, not_forall] at ht; have hc : t ∈ Icc c d := ⟨ht.1.1.le, ht.1.2.le⟩
  exact ⟨hc, ⟨t, hc, rfl⟩, fun hd ↦ ht.2 (hd.comp t (hφ_deriv t (hsub hc)).differentiableAt)⟩
/-- Reparametrization invariance of almost-everywhere differentiability on `[a, ∞)`. -/
theorem ae_differentiableAt_comp_of_strictMono_deriv_pos_Ici
    (hφ_deriv : ∀ t ∈ Ioi a, HasDerivAt φ (φ' t) t) (hφ'_cont : ContinuousOn φ' (Ioi a))
    (hφ'_pos : ∀ t ∈ Ioi a, 0 < φ' t)
    (hf_ae : ∀ᵐ s ∂(volume.restrict (φ '' Ioi a)), DifferentiableAt ℝ f s) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), DifferentiableAt ℝ (f ∘ φ) t :=
  ae_differentiableAt_Ici_of_forall_Ico fun _ _ ↦
    ae_differentiableAt_comp_of_strictMono_deriv_pos_Ico (fun t ht ↦ hφ_deriv t ht.1)
      (hφ'_cont.mono Ioo_subset_Ioi_self) (fun t ht ↦ hφ'_pos t ht.1)
      (ae_restrict_of_ae_restrict_of_subset (image_mono Ioo_subset_Ioi_self) hf_ae)

end AeDifferentiability

/-! ### 4. Explicit ODE Barriers and Monotonic Weights for Geometric Flows -/

section OdeBarriersAndWeights

/-- Sharp scalar-curvature ODE lower barrier `r / (1 - (1 - r / ρ₀) * exp (r * t))`. -/
def surfaceNegCurvBarrier (r ρ₀ t : ℝ) : ℝ := r / (1 - (1 - r / ρ₀) * Real.exp (r * t))
/-- Defining formula for `surfaceNegCurvBarrier`. -/
theorem surfaceNegCurvBarrier_def (r ρ₀ t : ℝ) :
    surfaceNegCurvBarrier r ρ₀ t = r / (1 - (1 - r / ρ₀) * Real.exp (r * t)) := by rfl
/-- Initial value `surfaceNegCurvBarrier r ρ₀ 0 = ρ₀` when `r ≠ 0` and `ρ₀ ≠ 0`. -/
@[simp] theorem surfaceNegCurvBarrier_zero {r ρ₀ : ℝ} (hr : r ≠ 0) (hρ₀ : ρ₀ ≠ 0) :
    surfaceNegCurvBarrier r ρ₀ 0 = ρ₀ := by
  rw [surfaceNegCurvBarrier_def, mul_zero, Real.exp_zero, mul_one, sub_sub_cancel]
  field_simp [hr, hρ₀]
/-- Monotonicity weight `(ρ₀ / r) - (ρ₀ / r) * exp (r * t) + exp (r * t)`. -/
def surfaceNegWeight (r ρ₀ t : ℝ) : ℝ := ρ₀ / r - (ρ₀ / r) * Real.exp (r * t) + Real.exp (r * t)
/-- Defining formula for `surfaceNegWeight`. -/
theorem surfaceNegWeight_def (r ρ₀ t : ℝ) :
    surfaceNegWeight r ρ₀ t = ρ₀ / r - (ρ₀ / r) * Real.exp (r * t) + Real.exp (r * t) := by rfl
/-- Initial normalization `surfaceNegWeight r ρ₀ 0 = 1`. -/
@[simp] theorem surfaceNegWeight_zero (r ρ₀ : ℝ) : surfaceNegWeight r ρ₀ 0 = 1 := by
  rw [surfaceNegWeight_def, mul_zero, Real.exp_zero, mul_one, sub_self, zero_add]
/-- Strict positivity of `1 - (1 - r / ρ₀) * exp (r * t)` for `r < 0`, `ρ₀ ≤ r`, and `0 ≤ t`. -/
theorem surfaceNegCurvBarrier_denom_pos {r ρ₀ t : ℝ} (hr : r < 0) (hρ : ρ₀ ≤ r) (ht : 0 ≤ t) :
    0 < 1 - (1 - r / ρ₀) * Real.exp (r * t) := by
  have hρ_neg : ρ₀ < 0 := hρ.trans_lt hr
  have hcoeff_nn : 0 ≤ 1 - r / ρ₀ := sub_nonneg.mpr ((div_le_one_of_neg hρ_neg).mpr hρ)
  have hexp_le : Real.exp (r * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr.le ht)
  linarith [(mul_le_mul_of_nonneg_left hexp_le hcoeff_nn).trans_lt
    (by rw [mul_one]; linarith [div_pos_of_neg_of_neg hr hρ_neg] : (1 - r / ρ₀) * 1 < 1)]
/-- Strict negativity of `surfaceNegCurvBarrier r ρ₀ t` for `r < 0`, `ρ₀ ≤ r`, and `0 ≤ t`. -/
theorem surfaceNegCurvBarrier_neg {r ρ₀ t : ℝ} (hr : r < 0) (hρ : ρ₀ ≤ r) (ht : 0 ≤ t) :
    surfaceNegCurvBarrier r ρ₀ t < 0 :=
  div_neg_of_neg_of_pos hr (surfaceNegCurvBarrier_denom_pos hr hρ ht)
/-- Factorization `surfaceNegWeight r ρ₀ t = (ρ₀ / r) * (1 - (1 - r / ρ₀) * exp (r * t))`. -/
theorem surfaceNegWeight_eq_mul_denom {r ρ₀ : ℝ} (hr : r ≠ 0) (hρ : ρ₀ ≠ 0) (t : ℝ) :
    surfaceNegWeight r ρ₀ t = (ρ₀ / r) * (1 - (1 - r / ρ₀) * Real.exp (r * t)) := by
  rw [surfaceNegWeight_def]; field_simp [hr, hρ]; ring
/-- Strict positivity of `surfaceNegWeight r ρ₀ t` for `r < 0`, `ρ₀ ≤ r`, and `0 ≤ t`. -/
theorem surfaceNegWeight_pos {r ρ₀ t : ℝ} (hr : r < 0) (hρ : ρ₀ ≤ r) (ht : 0 ≤ t) :
    0 < surfaceNegWeight r ρ₀ t := by
  have hρ_neg : ρ₀ < 0 := hρ.trans_lt hr; rw [surfaceNegWeight_eq_mul_denom hr.ne hρ_neg.ne t]
  exact mul_pos (div_pos_of_neg_of_neg hρ_neg hr) (surfaceNegCurvBarrier_denom_pos hr hρ ht)
/-- Asymptotic limit `surfaceNegWeight r ρ₀ t → ρ₀ / r` as `t → ∞` when `r < 0`. -/
theorem tendsto_surfaceNegWeight_atTop {r ρ₀ : ℝ} (hr : r < 0) :
    Tendsto (surfaceNegWeight r ρ₀) atTop (𝓝 (ρ₀ / r)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hr)
  have hlim : Tendsto (fun t : ℝ ↦ ρ₀ / r - (ρ₀ / r) * Real.exp (r * t) + Real.exp (r * t))
      atTop (𝓝 (ρ₀ / r - (ρ₀ / r) * 0 + 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp)).add hexp
  simpa only [mul_zero, sub_zero, add_zero, ← surfaceNegWeight_def] using hlim
/-- Riccati ODE satisfied by `surfaceNegCurvBarrier` for `r < 0`, `ρ₀ ≤ r`, and `0 ≤ t`. -/
theorem hasDerivAt_surfaceNegCurvBarrier {r ρ₀ t : ℝ} (hr : r < 0) (hρ : ρ₀ ≤ r) (ht : 0 ≤ t) :
    HasDerivAt (surfaceNegCurvBarrier r ρ₀)
      (surfaceNegCurvBarrier r ρ₀ t * (surfaceNegCurvBarrier r ρ₀ t - r)) t := by
  have hdenom_pos := surfaceNegCurvBarrier_denom_pos hr hρ ht
  have hden : HasDerivAt (fun τ ↦ 1 - (1 - r / ρ₀) * Real.exp (r * τ))
      (-((1 - r / ρ₀) * (r * Real.exp (r * t)))) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_exp_mul r t).const_mul (1 - r / ρ₀))
    change HasDerivAt (fun τ ↦ 1 - (1 - r / ρ₀) * Real.exp (r * τ))
      (0 - (1 - r / ρ₀) * (r * Real.exp (r * t))) t at h; simpa only [zero_sub] using h
  refine (((hasDerivAt_const t r).div hden hdenom_pos.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (surfaceNegCurvBarrier_def r ρ₀ τ).symm)).congr_deriv ?_
  rw [surfaceNegCurvBarrier_def]; field_simp [hdenom_pos.ne']; ring
/-- Continuity of `surfaceNegCurvBarrier r ρ₀` on `[0, ∞)` for `r < 0` and `ρ₀ ≤ r`. -/
theorem continuousOn_surfaceNegCurvBarrier {r ρ₀ : ℝ} (hr : r < 0) (hρ : ρ₀ ≤ r) :
    ContinuousOn (surfaceNegCurvBarrier r ρ₀) (Ici 0) := fun _ ht ↦
  (hasDerivAt_surfaceNegCurvBarrier hr hρ ht).continuousAt.continuousWithinAt
/-- Derivative `(d/dt) surfaceNegWeight r ρ₀ t = (1 - ρ₀ / r) * r * exp (r * t)`. -/
theorem hasDerivAt_surfaceNegWeight (r ρ₀ t : ℝ) :
    HasDerivAt (surfaceNegWeight r ρ₀) ((1 - ρ₀ / r) * r * Real.exp (r * t)) t := by
  have hexp := hasDerivAt_exp_mul r t
  have h1 := ((hasDerivAt_const t (ρ₀ / r)).sub (hexp.const_mul (ρ₀ / r))).add hexp
  change HasDerivAt (fun τ ↦ ρ₀ / r - (ρ₀ / r) * Real.exp (r * τ) + Real.exp (r * τ))
    (0 - (ρ₀ / r) * (r * Real.exp (r * t)) + r * Real.exp (r * t)) t at h1
  exact (h1.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (surfaceNegWeight_def r ρ₀ τ).symm)).congr_deriv (by ring)
/-- Continuity of `surfaceNegWeight r ρ₀` on `ℝ`. -/
theorem continuous_surfaceNegWeight (r ρ₀ : ℝ) : Continuous (surfaceNegWeight r ρ₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_surfaceNegWeight r ρ₀ t).continuousAt
/-- Logarithmic derivative of `surfaceNegWeight` for `r < 0`, `ρ₀ ≤ r`, and `0 ≤ t`. -/
theorem hasDerivAt_log_surfaceNegWeight {r ρ₀ t : ℝ} (hr : r < 0) (hρ : ρ₀ ≤ r) (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ Real.log (surfaceNegWeight r ρ₀ τ))
      (r - surfaceNegCurvBarrier r ρ₀ t) t := by
  have hw_pos := surfaceNegWeight_pos hr hρ ht
  have hd_pos := surfaceNegCurvBarrier_denom_pos hr hρ ht; have hρ_neg : ρ₀ < 0 := hρ.trans_lt hr
  refine ((hasDerivAt_surfaceNegWeight r ρ₀ t).log hw_pos.ne').congr_deriv ?_
  rw [surfaceNegWeight_eq_mul_denom hr.ne hρ_neg.ne t, surfaceNegCurvBarrier_def]
  set D := 1 - (1 - r / ρ₀) * Real.exp (r * t) with hD_def
  rw [div_eq_iff (mul_ne_zero (div_ne_zero hρ_neg.ne hr.ne) hd_pos.ne')]
  have hcancel : (r - r / D) * (ρ₀ / r * D) = ρ₀ * (D - 1) := by field_simp [hr.ne, hd_pos.ne']
  rw [hcancel, hD_def]; field_simp [hr.ne, hρ_neg.ne]; ring
/-- Power-weight derivative of `surfaceNegWeight` for `r < 0`, `ρ₀ ≤ r`, and `0 ≤ t`. -/
theorem hasDerivAt_surfaceNegWeight_rpow {r ρ₀ α t : ℝ} (hr : r < 0) (hρ : ρ₀ ≤ r) (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ surfaceNegWeight r ρ₀ τ ^ α)
      (α * (r - surfaceNegCurvBarrier r ρ₀ t) * surfaceNegWeight r ρ₀ t ^ α) t := by
  have hw_pos := surfaceNegWeight_pos hr hρ ht
  have hev : (fun τ ↦ surfaceNegWeight r ρ₀ τ ^ α) =ᶠ[𝓝 t]
      fun τ ↦ Real.exp (α * Real.log (surfaceNegWeight r ρ₀ τ)) := by
    filter_upwards [(hasDerivAt_surfaceNegWeight r ρ₀ t).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hw_pos)] with τ hτ; rw [Real.rpow_def_of_pos hτ, mul_comm]
  refine ((((hasDerivAt_log_surfaceNegWeight hr hρ ht).const_mul α).exp).congr_of_eventuallyEq
    hev).congr_deriv (by rw [mul_comm α, ← Real.rpow_def_of_pos hw_pos]; ring)
/-- Linearized lower bound `r - (r - ρ₀) * exp (r * t) ≤ surfaceNegCurvBarrier r ρ₀ t`. -/
theorem le_surfaceNegCurvBarrier {r ρ₀ t : ℝ} (hr : r < 0) (hρ : ρ₀ ≤ r) (ht : 0 ≤ t) :
    r - (r - ρ₀) * Real.exp (r * t) ≤ surfaceNegCurvBarrier r ρ₀ t := by
  have hdenom_pos := surfaceNegCurvBarrier_denom_pos hr hρ ht
  have hρ_neg : ρ₀ < 0 := hρ.trans_lt hr; rw [surfaceNegCurvBarrier_def, le_div_iff₀ hdenom_pos]
  have hdiff : r - (r - (r - ρ₀) * Real.exp (r * t)) * (1 - (1 - r / ρ₀) * Real.exp (r * t)) =
      (r - ρ₀) ^ 2 / (-ρ₀) * Real.exp (r * t) * (1 - Real.exp (r * t)) := by
    field_simp [hρ_neg.ne]; ring
  linarith [mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg (r - ρ₀)) (neg_nonneg.mpr hρ_neg.le))
    (Real.exp_pos (r * t)).le) (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr.le ht)))]
/-- Riccati blow-up weight `(c₀⁻¹ - 2 * a * t) ^ (1 / (2 * a))`. -/
def riccatiPowerWeight (c₀ a t : ℝ) : ℝ := (c₀⁻¹ - 2 * a * t) ^ (1 / (2 * a))
/-- Defining formula for `riccatiPowerWeight`. -/
theorem riccatiPowerWeight_def (c₀ a t : ℝ) :
    riccatiPowerWeight c₀ a t = (c₀⁻¹ - 2 * a * t) ^ (1 / (2 * a)) := by rfl
/-- Initial value `riccatiPowerWeight c₀ a 0 = (c₀⁻¹) ^ (1 / (2 * a))`. -/
@[simp] theorem riccatiPowerWeight_zero (c₀ a : ℝ) :
    riccatiPowerWeight c₀ a 0 = (c₀⁻¹) ^ (1 / (2 * a)) := by
  rw [riccatiPowerWeight_def, mul_zero, sub_zero]
/-- Strict positivity of `c₀⁻¹ - 2 * a * t` for `0 < c₀`, `0 < a`, and `t < 1 / (2 * a * c₀)`. -/
theorem riccatiPowerWeight_base_pos {c₀ a t : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a)
    (ht : t < 1 / (2 * a * c₀)) : 0 < c₀⁻¹ - 2 * a * t := by
  have h2 : 2 * a * (1 / (2 * a * c₀)) = c₀⁻¹ := by field_simp [ha.ne', hc₀.ne']
  linarith [mul_lt_mul_of_pos_left ht (show 0 < 2 * a by positivity)]
/-- Strict positivity of `riccatiPowerWeight c₀ a t` on `(-∞, 1 / (2 * a * c₀))`. -/
theorem riccatiPowerWeight_pos {c₀ a t : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a)
    (ht : t < 1 / (2 * a * c₀)) : 0 < riccatiPowerWeight c₀ a t :=
  Real.rpow_pos_of_pos (riccatiPowerWeight_base_pos hc₀ ha ht) _
/-- Derivative of `riccatiPowerWeight` for `0 < c₀`, `0 < a`, and `t < 1 / (2 * a * c₀)`. -/
theorem hasDerivAt_riccatiPowerWeight {c₀ a t : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a)
    (ht : t < 1 / (2 * a * c₀)) :
    HasDerivAt (riccatiPowerWeight c₀ a) (-riccatiPowerWeight c₀ a t / (c₀⁻¹ - 2 * a * t)) t := by
  have hbase_pos := riccatiPowerWeight_base_pos hc₀ ha ht
  have hlin : HasDerivAt (fun τ ↦ c₀⁻¹ - 2 * a * τ) (-(2 * a)) t := by
    have h := (hasDerivAt_const t c₀⁻¹).sub (hasDerivAt_const_mul_id (2 * a) t)
    change HasDerivAt (fun τ ↦ c₀⁻¹ - 2 * a * τ) (0 - 2 * a) t at h; simpa only [zero_sub] using h
  refine ((hlin.rpow_const (Or.inl hbase_pos.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (riccatiPowerWeight_def c₀ a τ).symm)).congr_deriv ?_
  rw [riccatiPowerWeight_def, Real.rpow_sub hbase_pos, Real.rpow_one]
  field_simp [ha.ne', hbase_pos.ne']
/-- Continuity of `riccatiPowerWeight c₀ a` on `(-∞, 1 / (2 * a * c₀))` for `0 < c₀`, `0 < a`. -/
theorem continuousOn_riccatiPowerWeight {c₀ a : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a) :
    ContinuousOn (riccatiPowerWeight c₀ a) (Iio (1 / (2 * a * c₀))) := fun _ ht ↦
  (hasDerivAt_riccatiPowerWeight hc₀ ha ht).continuousAt.continuousWithinAt
/-- Strict antitonicity of `riccatiPowerWeight c₀ a` on `(-∞, 1 / (2 * a * c₀))`. -/
theorem strictAntiOn_riccatiPowerWeight {c₀ a : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a) :
    StrictAntiOn (riccatiPowerWeight c₀ a) (Iio (1 / (2 * a * c₀))) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio _)
    (continuousOn_riccatiPowerWeight hc₀ ha) fun t ht ↦ ?_
  rw [interior_Iio] at ht; rw [(hasDerivAt_riccatiPowerWeight hc₀ ha ht).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (riccatiPowerWeight_pos hc₀ ha ht))
    (riccatiPowerWeight_base_pos hc₀ ha ht)
/-- Logarithmic derivative quotient identity for `riccatiPowerWeight`. -/
theorem riccatiPowerWeight_deriv_div {c₀ a t : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a)
    (ht : t < 1 / (2 * a * c₀)) :
    (-riccatiPowerWeight c₀ a t / (c₀⁻¹ - 2 * a * t)) / riccatiPowerWeight c₀ a t =
      -1 / (c₀⁻¹ - 2 * a * t) := by
  field_simp [(riccatiPowerWeight_pos hc₀ ha ht).ne', (riccatiPowerWeight_base_pos hc₀ ha ht).ne']
/-- Linear blow-up factor `1 - c₀ * t` for scalar curvature along unnormalized Yamabe flow. -/
def yamabeFactor (c₀ t : ℝ) : ℝ := 1 - c₀ * t
/-- Defining formula for `yamabeFactor`. -/
theorem yamabeFactor_def (c₀ t : ℝ) : yamabeFactor c₀ t = 1 - c₀ * t := by rfl
/-- Initial value `yamabeFactor c₀ 0 = 1`. -/
@[simp] theorem yamabeFactor_zero (c₀ : ℝ) : yamabeFactor c₀ 0 = 1 := by
  rw [yamabeFactor_def, mul_zero, sub_zero]
/-- Derivative `(d/dt) yamabeFactor c₀ t = -c₀`. -/
theorem hasDerivAt_yamabeFactor (c₀ t : ℝ) : HasDerivAt (yamabeFactor c₀) (-c₀) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_const_mul_id c₀ t)
  change HasDerivAt (fun τ ↦ 1 - c₀ * τ) (0 - c₀) t at h
  exact (show HasDerivAt (fun τ ↦ 1 - c₀ * τ) (-c₀) t by simpa only [zero_sub] using h)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ (yamabeFactor_def c₀ τ).symm)
/-- Continuity of `yamabeFactor c₀` on `ℝ`. -/
theorem continuous_yamabeFactor (c₀ : ℝ) : Continuous (yamabeFactor c₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_yamabeFactor c₀ t).continuousAt
/-- Strict positivity of `yamabeFactor c₀ t` for `0 < c₀` and `t < c₀⁻¹`. -/
theorem yamabeFactor_pos {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : t < c₀⁻¹) : 0 < yamabeFactor c₀ t := by
  rw [yamabeFactor_def]; have hmul : c₀ * t < c₀ * c₀⁻¹ := mul_lt_mul_of_pos_left ht hc₀
  rw [mul_inv_cancel₀ hc₀.ne'] at hmul; linarith
/-- Derivative `(d/dt) (yamabeFactor c₀ t ^ α) = -α * c₀ * yamabeFactor c₀ t ^ (α - 1)`. -/
theorem hasDerivAt_yamabeFactor_rpow {c₀ α t : ℝ} (hpos : 0 < yamabeFactor c₀ t) :
    HasDerivAt (fun τ ↦ yamabeFactor c₀ τ ^ α) (-α * c₀ * yamabeFactor c₀ t ^ (α - 1)) t :=
  ((hasDerivAt_yamabeFactor c₀ t).rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
/-- Derivative of `t ↦ yamabeFactor ρ₀ t ^ α * yamabeFactor σ₀ t ^ β` when positive at `t`. -/
theorem hasDerivAt_yamabeFactor_rpow_mul {ρ₀ σ₀ α β t : ℝ}
    (hρ : 0 < yamabeFactor ρ₀ t) (hσ : 0 < yamabeFactor σ₀ t) :
    HasDerivAt (fun τ ↦ yamabeFactor ρ₀ τ ^ α * yamabeFactor σ₀ τ ^ β)
      ((-(α * ρ₀ / yamabeFactor ρ₀ t) - β * σ₀ / yamabeFactor σ₀ t) *
        (yamabeFactor ρ₀ t ^ α * yamabeFactor σ₀ t ^ β)) t := by
  refine ((hasDerivAt_yamabeFactor_rpow (α := α) hρ).mul
    (hasDerivAt_yamabeFactor_rpow (α := β) hσ)).congr_deriv ?_
  rw [Real.rpow_sub hρ, Real.rpow_one, Real.rpow_sub hσ, Real.rpow_one]
  field_simp [hρ.ne', hσ.ne']; ring

end OdeBarriersAndWeights

end Papers.arxiv_0912_4775
