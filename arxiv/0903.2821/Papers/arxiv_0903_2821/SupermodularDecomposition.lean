module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "Balls are Maximizers of
   the Riesz-Type Functionals with Supermodular Integrands", arXiv:0903.2821 (v1),
   https://arxiv.org/abs/0903.2821. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.BanachZaretskii
public import Papers.arxiv_0903_2821.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Decomposition of Bounded Supermodular Integrands and Absolute Continuity

Formalizes Lemma 2.5 (`\label{lem22}`), Remark 1, and the monotone derivative density calculus
from Sections 2 and 3 of Hichem Hajaiej, *"Balls are maximizers of the Riesz-type functionals
with supermodular integrands"* (`arXiv:0903.2821v1`):

1. **One-sided McShane Lipschitz extension along a monotone map (eq. (2.0))**:
   For a bounded nondecreasing map `φ : [0, ∞) → [0, M]` with `φ(0) = 0` and any function `f`
   satisfying `0 ≤ f(v) - f(u) ≤ c (φ(v) - φ(u))` for `0 ≤ u ≤ v`, constructs a `c`-Lipschitz,
   monotone extension `mcshaneMonotoneExt c φ f : ℝ → ℝ` with `f̃ ∘ φ = f` on `[0, ∞)` and
   shows that it preserves subhomogeneity `f₁ ≤ t f₂`.
2. **Decomposition of bounded supermodular functions (`\label{lem22}`)**:
   Factorizes any bounded supermodular function `Ψ : ℝ₊ × ℝ₊ → ℝ` vanishing at hyperplanes as
   `Ψ(u, v) = Ψ̃(φ₁(u), φ₂(v))` with bounded nondecreasing `φ₁, φ₂` (`φᵢ(0) = 0`) and a
   Lipschitz continuous function `Ψ̃` vanishing at hyperplanes and nondecreasing in each variable
   (`supermodular_bounded_decomp`).
3. **Remark 1 (Banach–Zaretskii equivalence)**:
   Equivalence between absolute continuity on `[a, b]` and continuity together with Luzin's
   condition `(N)` for monotone functions (`absContinuousOnInterval_iff_continuousOn_and_luzinN`).
4. **Canonical `liminf` derivative density (`acDerivativeDensity`)**:
   Constructs a measurable, nonnegative density `acDerivativeDensity g` recovering
   `∫ s in Ioc 0 b, acDerivativeDensity g s = g b - g 0` for monotone absolutely continuous `g`,
   together with an antitone-weight integral comparison lemma used in Part 2.

## Main declarations

* `Papers.«arxiv-0903.2821».mcshaneMonotoneExt` and
  `Papers.«arxiv-0903.2821».mcshaneMonotoneExt_comp_eq`: one-sided McShane Lipschitz extension.
* `Papers.«arxiv-0903.2821».supermodular_bounded_decomp`: Lemma 2.5.
* `Papers.«arxiv-0903.2821».absContinuousOnInterval_iff_continuousOn_and_luzinN`: Remark 1.
* `Papers.«arxiv-0903.2821».acDerivativeDensity`,
  `Papers.«arxiv-0903.2821».setIntegral_Ioc_acDerivativeDensity_eq_sub`, and
  `Papers.«arxiv-0903.2821».lintegral_antitone_mul_acDerivativeDensity_le`: canonical derivative
  density, fundamental theorem of calculus representation, and antitone-weight comparison.

## Source correspondence

* Section 2, Lemma 2.5 (`\label{lem22}`) and equation (2.0)
  (`main.tex`, lines 130–165): `mcshaneMonotoneExt`,
  `supermodular_bounded_decomp`.
* Section 3, Remark 1 and Part 2 (`main.tex`, lines 260–285):
  `absContinuousOnInterval_iff_continuousOn_and_luzinN`, `acDerivativeDensity`,
  `lintegral_antitone_mul_acDerivativeDensity_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0903_2821

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section McShaneExtension

/-- One-sided McShane Lipschitz extension of `f` along a monotone map `φ : [0, ∞) → ℝ`
with Lipschitz constant `c ≥ 0` (equation (2.0)). -/
def mcshaneMonotoneExt (c : ℝ) (φ f : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = f u - c * max (φ u - s) 0}

private lemma mcshane_set_nonempty (c : ℝ) (φ f : ℝ → ℝ) (s : ℝ) :
    {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = f u - c * max (φ u - s) 0}.Nonempty :=
  ⟨f 0 - c * max (φ 0 - s) 0, 0, le_rfl, rfl⟩

private lemma mcshane_set_bddAbove {c M : ℝ} (hc : 0 ≤ c) {φ f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hφ_bound : ∀ u : ℝ, 0 ≤ u → φ u ≤ M)
    (hf_lip : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → f v - f u ≤ c * (φ v - φ u))
    (hφ0 : φ 0 = 0) (s : ℝ) :
    BddAbove {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = f u - c * max (φ u - s) 0} := by
  refine ⟨c * M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hfu : f u ≤ c * φ u := by
    have h1 := hf_lip le_rfl hu
    rw [hf0, hφ0, sub_zero, sub_zero] at h1
    exact h1
  have hnonneg : 0 ≤ c * max (φ u - s) 0 := mul_nonneg hc (le_max_right _ _)
  have hφM : c * φ u ≤ c * M := mul_le_mul_of_nonneg_left (hφ_bound u hu) hc
  linarith

/-- Exact recovery `mcshaneMonotoneExt c φ f (φ v) = f v` for all `v ≥ 0`. -/
theorem mcshaneMonotoneExt_comp_eq {c M : ℝ} (hc : 0 ≤ c) {φ f : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ_mono : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → φ u ≤ φ v)
    (hφ_bound : ∀ u : ℝ, 0 ≤ u → φ u ≤ M)
    (hf0 : f 0 = 0) (hf_mono : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → f u ≤ f v)
    (hf_lip : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → f v - f u ≤ c * (φ v - φ u))
    {v : ℝ} (hv : 0 ≤ v) :
    mcshaneMonotoneExt c φ f (φ v) = f v := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (mcshane_set_nonempty c φ f (φ v)) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u v with huv | hvu
    · have hmax : max (φ u - φ v) 0 = 0 := max_eq_right (sub_nonpos.mpr (hφ_mono hu huv))
      rw [hmax, mul_zero, sub_zero]
      exact hf_mono hu huv
    · have hmax : max (φ u - φ v) 0 = φ u - φ v :=
        max_eq_left (sub_nonneg.mpr (hφ_mono hv hvu.le))
      rw [hmax]
      linarith [hf_lip hv hvu.le]
  · refine le_csSup (mcshane_set_bddAbove hc hf0 hφ_bound hf_lip hφ0 (φ v)) ?_
    exact ⟨v, hv, by simp⟩

/-- `mcshaneMonotoneExt c φ f` is monotone on `ℝ` when `c ≥ 0`. -/
theorem mcshaneMonotoneExt_monotone {c M : ℝ} (hc : 0 ≤ c) {φ f : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ_bound : ∀ u : ℝ, 0 ≤ u → φ u ≤ M)
    (hf0 : f 0 = 0) (hf_lip : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → f v - f u ≤ c * (φ v - φ u)) :
    Monotone (mcshaneMonotoneExt c φ f) := by
  intro s₁ s₂ hs
  refine csSup_le (mcshane_set_nonempty c φ f s₁) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hle : f u - c * max (φ u - s₁) 0 ≤ f u - c * max (φ u - s₂) 0 := by
    have hmax : max (φ u - s₂) 0 ≤ max (φ u - s₁) 0 :=
      max_le_max (sub_le_sub_left hs _) le_rfl
    nlinarith
  exact hle.trans (le_csSup (mcshane_set_bddAbove hc hf0 hφ_bound hf_lip hφ0 s₂) ⟨u, hu, rfl⟩)

/-- `mcshaneMonotoneExt c φ f` is `c`-Lipschitz on `ℝ`. -/
theorem mcshaneMonotoneExt_lipschitzWith {c M : ℝ} (hc : 0 ≤ c) {φ f : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ_bound : ∀ u : ℝ, 0 ≤ u → φ u ≤ M)
    (hf0 : f 0 = 0) (hf_lip : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → f v - f u ≤ c * (φ v - φ u)) :
    LipschitzWith (Real.toNNReal c) (mcshaneMonotoneExt c φ f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s₁ s₂
  rw [Real.coe_toNNReal c hc, Real.dist_eq, abs_sub_le_iff]
  have h_one_side : ∀ a b : ℝ,
      mcshaneMonotoneExt c φ f a - mcshaneMonotoneExt c φ f b ≤ c * |a - b| := fun a b ↦ by
    rw [sub_le_iff_le_add]
    refine csSup_le (mcshane_set_nonempty c φ f a) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hterm : f u - c * max (φ u - a) 0 ≤ (f u - c * max (φ u - b) 0) + c * |a - b| := by
      have hmax : max (φ u - b) 0 - max (φ u - a) 0 ≤ |a - b| := by
        rcases le_total (φ u) b with h1 | h1
        · rw [max_eq_right (sub_nonpos.mpr h1), zero_sub]
          linarith [le_max_right (φ u - a) 0, abs_nonneg (a - b)]
        · rw [max_eq_left (sub_nonneg.mpr h1)]
          have h2 : φ u - a ≤ max (φ u - a) 0 := le_max_left _ _
          have h3 : a - b ≤ |a - b| := le_abs_self _
          linarith
      nlinarith
    exact hterm.trans ((add_le_add_left
      (le_csSup (mcshane_set_bddAbove hc hf0 hφ_bound hf_lip hφ0 b) ⟨u, hu, rfl⟩) _).trans_eq
      (add_comm _ _))
  refine ⟨?_, ?_⟩
  · exact h_one_side s₁ s₂
  · rw [Real.dist_eq, abs_sub_comm]; exact h_one_side s₂ s₁

/-- `mcshaneMonotoneExt` preserves subhomogeneity `f₁ ≤ t * f₂` (`0 ≤ t ≤ 1`). -/
theorem mcshaneMonotoneExt_subhomogeneous {c M : ℝ} (hc : 0 ≤ c) {φ f₁ f₂ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ_bound : ∀ u : ℝ, 0 ≤ u → φ u ≤ M)
    (hf₂0 : f₂ 0 = 0) (hf₂_lip : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → f₂ v - f₂ u ≤ c * (φ v - φ u))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hf_le : ∀ u : ℝ, 0 ≤ u → f₁ u ≤ t * f₂ u) (s : ℝ) :
    mcshaneMonotoneExt c φ f₁ s ≤ t * mcshaneMonotoneExt c φ f₂ s := by
  refine csSup_le (mcshane_set_nonempty c φ f₁ s) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hnonneg : 0 ≤ c * max (φ u - s) 0 := mul_nonneg hc (le_max_right _ _)
  have h1 : f₁ u - c * max (φ u - s) 0 ≤ t * (f₂ u - c * max (φ u - s) 0) := by
    nlinarith [hf_le u hu]
  have h2 : f₂ u - c * max (φ u - s) 0 ≤ mcshaneMonotoneExt c φ f₂ s :=
    le_csSup (mcshane_set_bddAbove hc hf₂0 hφ_bound hf₂_lip hφ0 s) ⟨u, hu, rfl⟩
  exact h1.trans (mul_le_mul_of_nonneg_left h2 ht₀)

/-- `mcshaneMonotoneExt` preserves supermodularity when `φ` is monotone on `[0, ∞)`. -/
theorem mcshaneMonotoneExt_supermodular {c M : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ_mono : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → φ u ≤ φ v)
    (hφ_bound : ∀ u : ℝ, 0 ≤ u → φ u ≤ M)
    {F : ℝ → ℝ → ℝ} (hF0 : ∀ u : ℝ, 0 ≤ u → F u 0 = 0)
    (hF_lip : ∀ ⦃u v₁ v₂ : ℝ⦄, 0 ≤ u → 0 ≤ v₁ → v₁ ≤ v₂ → F u v₂ - F u v₁ ≤ c * (φ v₂ - φ v₁))
    (hF_sup : ∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → 0 ≤ v₁ → v₁ ≤ v₂ →
      0 ≤ F u₂ v₂ - F u₂ v₁ - F u₁ v₂ + F u₁ v₁) :
    IsSupermodular (fun u s ↦ mcshaneMonotoneExt c φ (fun v ↦ F u v) s) := by
  intro u₁ u₂ s₁ s₂ hu₁ hu _ hs
  have h1 : mcshaneMonotoneExt c φ (fun v ↦ F u₂ v) s₁ +
      mcshaneMonotoneExt c φ (fun v ↦ F u₁ v) s₂ ≤
      mcshaneMonotoneExt c φ (fun v ↦ F u₂ v) s₂ +
      mcshaneMonotoneExt c φ (fun v ↦ F u₁ v) s₁ := by
    have hbdd22 := mcshane_set_bddAbove hc (hF0 u₂ (hu₁.trans hu.le)) hφ_bound
      (fun _ _ hv₁ hv ↦ hF_lip (hu₁.trans hu.le) hv₁ hv) hφ0 s₂
    have hbdd11 := mcshane_set_bddAbove hc (hF0 u₁ hu₁) hφ_bound
      (fun _ _ hv₁ hv ↦ hF_lip hu₁ hv₁ hv) hφ0 s₁
    suffices h1' : mcshaneMonotoneExt c φ (fun v ↦ F u₂ v) s₁ ≤
        mcshaneMonotoneExt c φ (fun v ↦ F u₂ v) s₂ +
          mcshaneMonotoneExt c φ (fun v ↦ F u₁ v) s₁ -
          mcshaneMonotoneExt c φ (fun v ↦ F u₁ v) s₂ by linarith
    refine csSup_le (mcshane_set_nonempty c φ (fun v ↦ F u₂ v) s₁) ?_
    rintro _ ⟨va, hva, rfl⟩
    suffices h2' : mcshaneMonotoneExt c φ (fun v ↦ F u₁ v) s₂ ≤
        mcshaneMonotoneExt c φ (fun v ↦ F u₂ v) s₂ +
          mcshaneMonotoneExt c φ (fun v ↦ F u₁ v) s₁ -
          (F u₂ va - c * max (φ va - s₁) 0) by linarith
    refine csSup_le (mcshane_set_nonempty c φ (fun v ↦ F u₁ v) s₂) ?_
    rintro _ ⟨vb, hvb, rfl⟩
    rcases le_total va vb with hvab | hvba
    · have hsupF := hF_sup hu₁ hu.le hva hvab
      have h22' : F u₂ vb - c * max (φ vb - s₂) 0 ≤ mcshaneMonotoneExt c φ (fun v ↦ F u₂ v) s₂ :=
        le_csSup hbdd22 ⟨vb, hvb, rfl⟩
      have h11' : F u₁ va - c * max (φ va - s₁) 0 ≤ mcshaneMonotoneExt c φ (fun v ↦ F u₁ v) s₁ :=
        le_csSup hbdd11 ⟨va, hva, rfl⟩
      linarith
    · have hφ_le : φ vb ≤ φ va := hφ_mono hvb hvba
      have hmax : max (φ va - s₂) 0 + max (φ vb - s₁) 0 ≤
          max (φ va - s₁) 0 + max (φ vb - s₂) 0 := by
        rcases le_total (φ va) s₂ with h1 | h1
        · have h2 : φ vb ≤ s₂ := hφ_le.trans h1
          rw [max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr h2)]
          linarith [le_max_right (φ va - s₁) 0, le_max_right (φ vb - s₂) 0,
            max_le_max (sub_le_sub_right hφ_le s₁) (le_rfl (a := (0 : ℝ)))]
        · rcases le_total (φ vb) s₁ with h3 | h3
          · have h4 : φ vb ≤ s₂ := h3.trans hs.le
            rw [max_eq_right (sub_nonpos.mpr h3), max_eq_right (sub_nonpos.mpr h4),
              max_eq_left (sub_nonneg.mpr h1)]
            linarith [le_max_left (φ va - s₁) 0]
          · have h5 : s₁ ≤ φ va := h3.trans hφ_le
            rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr h3),
              max_eq_left (sub_nonneg.mpr h5)]
            linarith [le_max_left (φ vb - s₂) 0]
      have h22 : F u₂ va - c * max (φ va - s₂) 0 ≤ mcshaneMonotoneExt c φ (fun v ↦ F u₂ v) s₂ :=
        le_csSup hbdd22 ⟨va, hva, rfl⟩
      have h11 : F u₁ vb - c * max (φ vb - s₁) 0 ≤ mcshaneMonotoneExt c φ (fun v ↦ F u₁ v) s₁ :=
        le_csSup hbdd11 ⟨vb, hvb, rfl⟩
      nlinarith
  linarith

end McShaneExtension

section Lemma25

/-- **Lemma 2.5 (`\label{lem22}`)**: every bounded supermodular function `Ψ : ℝ₊ × ℝ₊ → ℝ`
vanishing at hyperplanes decomposes as `Ψ(u, v) = Ψ̃(φ₁(u), φ₂(v))` for bounded nondecreasing
`φ₁, φ₂` vanishing at `0` and a Lipschitz continuous supermodular function `Ψ̃` vanishing at
hyperplanes and nondecreasing in each variable. Moreover, if `Ψ` satisfies `(\Psi 3)(\mathrm{i})`,
then `Ψ̃(φ₁(t * x), s) ≤ t * Ψ̃(φ₁(x), s)` for all `x ≥ 0`, `0 < t < 1`, and `s ≥ 0`. -/
theorem supermodular_bounded_decomp {Ψ : ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → Ψ u v ≤ M)
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ) :
    ∃ (φ₁ φ₂ : ℝ → ℝ) (Ψ_tilde : ℝ → ℝ → ℝ),
      φ₁ 0 = 0 ∧ φ₂ 0 = 0 ∧
      (∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → φ₁ u₁ ≤ φ₁ u₂) ∧
      (∀ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → φ₂ v₁ ≤ φ₂ v₂) ∧
      (∀ u : ℝ, 0 ≤ u → 0 ≤ φ₁ u ∧ φ₁ u ≤ M) ∧
      (∀ v : ℝ, 0 ≤ v → 0 ≤ φ₂ v ∧ φ₂ v ≤ M) ∧
      (∀ r : ℝ, 0 ≤ r → Ψ_tilde r 0 = 0) ∧
      (∀ s : ℝ, 0 ≤ s → Ψ_tilde 0 s = 0) ∧
      (∀ s : ℝ, LipschitzWith 1 (fun r ↦ Ψ_tilde r s)) ∧
      (∀ r : ℝ, LipschitzWith 1 (fun s ↦ Ψ_tilde r s)) ∧
      (∀ s : ℝ, Monotone (fun r ↦ Ψ_tilde r s)) ∧
      (∀ r : ℝ, Monotone (fun s ↦ Ψ_tilde r s)) ∧
      IsSupermodular Ψ_tilde ∧
      (∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → Ψ_tilde (φ₁ u) (φ₂ v) = Ψ u v) ∧
      (SubhomogeneousFirstDiff Ψ →
        ∀ ⦃x t s : ℝ⦄, 0 ≤ x → 0 < t → t < 1 → 0 ≤ s →
          Ψ_tilde (φ₁ (t * x)) s ≤ t * Ψ_tilde (φ₁ x) s) := by
  let φ₂ : ℝ → ℝ := fun v ↦ sSup {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = Ψ u v}
  have hφ₂_ne : ∀ v : ℝ, {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = Ψ u v}.Nonempty := fun v ↦
    ⟨Ψ 0 v, 0, le_rfl, rfl⟩
  have hφ₂_bdd : ∀ v : ℝ, 0 ≤ v → BddAbove {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = Ψ u v} :=
    fun v hv ↦ ⟨M, by rintro _ ⟨u, hu, rfl⟩; exact hbound hu hv⟩
  have hφ₂0 : φ₂ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hφ₂_ne 0) ?_
      rintro _ ⟨u, hu, rfl⟩; rw [hvan.1 u hu]
    · exact le_csSup (hφ₂_bdd 0 le_rfl) ⟨0, le_rfl, (hvan.1 0 le_rfl).symm⟩
  have hφ₂_mono : ∀ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → φ₂ v₁ ≤ φ₂ v₂ := fun v₁ v₂ hv₁ hv ↦ by
    refine csSup_le (hφ₂_ne v₁) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hsup.mono_right hvan hu hv₁ hv).trans
      (le_csSup (hφ₂_bdd v₂ (hv₁.trans hv)) ⟨u, hu, rfl⟩)
  have hφ₂_bounds : ∀ v : ℝ, 0 ≤ v → 0 ≤ φ₂ v ∧ φ₂ v ≤ M := fun v hv ↦ by
    rcases eq_or_lt_of_le hv with rfl | _
    · rw [hφ₂0]
      exact ⟨le_rfl, hM⟩
    · exact ⟨by rw [← hφ₂0]; exact hφ₂_mono le_rfl hv,
        csSup_le (hφ₂_ne v) (by rintro _ ⟨u, hu, rfl⟩; exact hbound hu hv)⟩
  have hΨ_lip_v : ∀ ⦃u v₁ v₂ : ℝ⦄, 0 ≤ u → 0 ≤ v₁ → v₁ ≤ v₂ →
      Ψ u v₂ - Ψ u v₁ ≤ φ₂ v₂ - φ₂ v₁ := fun u v₁ v₂ hu hv₁ hv ↦ by
    have hbound_w : ∀ w : ℝ, 0 ≤ w → Ψ u v₂ - Ψ u v₁ ≤ φ₂ v₂ - Ψ w v₁ := fun w hw ↦ by
      rcases le_total u w with huw | hwu
      · have h1 : Ψ u v₂ - Ψ u v₁ ≤ Ψ w v₂ - Ψ w v₁ := by
          linarith [hsup.diff_nonneg hu huw hv₁ hv]
        have h2 : Ψ w v₂ ≤ φ₂ v₂ := le_csSup (hφ₂_bdd v₂ (hv₁.trans hv)) ⟨w, hw, rfl⟩
        linarith
      · have h1 : Ψ w v₁ ≤ Ψ u v₁ := hsup.mono_left hvan hw hwu hv₁
        have h2 : Ψ u v₂ ≤ φ₂ v₂ := le_csSup (hφ₂_bdd v₂ (hv₁.trans hv)) ⟨u, hu, rfl⟩
        linarith
    have hshift : φ₂ v₁ ≤ φ₂ v₂ - (Ψ u v₂ - Ψ u v₁) := by
      refine csSup_le (hφ₂_ne v₁) ?_
      rintro _ ⟨w, hw, rfl⟩
      linarith [hbound_w w hw]
    linarith
  let Ψ₂ : ℝ → ℝ → ℝ := fun u s ↦ mcshaneMonotoneExt 1 φ₂ (fun v ↦ Ψ u v) s
  have hΨ₂_comp : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → Ψ₂ u (φ₂ v) = Ψ u v := fun u v hu hv ↦
    mcshaneMonotoneExt_comp_eq zero_le_one hφ₂0 hφ₂_mono (fun w hw ↦ (hφ₂_bounds w hw).2)
      (hvan.1 u hu) (fun _ _ hv₁ hv ↦ hsup.mono_right hvan hu hv₁ hv)
      (fun _ _ hv₁ hv ↦ by simpa only [one_mul] using hΨ_lip_v hu hv₁ hv) hv
  have hΨ₂_zero_right : ∀ {u : ℝ}, 0 ≤ u → Ψ₂ u 0 = 0 := fun {u} hu ↦ by
    calc Ψ₂ u 0 = Ψ₂ u (φ₂ 0) := by rw [hφ₂0]
      _ = Ψ u 0 := hΨ₂_comp hu le_rfl
      _ = 0 := hvan.1 u hu
  have hΨ₂_zero_left : ∀ {s : ℝ}, 0 ≤ s → Ψ₂ 0 s = 0 := fun {s} hs ↦ by
    refine le_antisymm ?_ ?_
    · refine csSup_le (mcshane_set_nonempty 1 φ₂ (fun v ↦ Ψ 0 v) s) ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [hvan.2 v hv]
      linarith [le_max_right (φ₂ v - s) 0]
    · have hbdd := mcshane_set_bddAbove (M := M) zero_le_one (hvan.1 0 le_rfl)
        (fun w hw ↦ (hφ₂_bounds w hw).2)
        (fun _ _ hv₁ hv ↦ by simpa only [one_mul] using hΨ_lip_v le_rfl hv₁ hv) hφ₂0 s
      refine le_trans ?_ (le_csSup hbdd ⟨0, le_rfl, rfl⟩)
      dsimp only
      rw [hvan.2 0 le_rfl, hφ₂0, max_eq_right (by linarith)]
      simp
  have hΨ₂_mono_u : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → ∀ s : ℝ, Ψ₂ u₁ s ≤ Ψ₂ u₂ s :=
    fun u₁ u₂ hu₁ hu s ↦ by
      refine csSup_le (mcshane_set_nonempty 1 φ₂ (fun v ↦ Ψ u₁ v) s) ?_
      rintro _ ⟨v, hv, rfl⟩
      have hbdd := mcshane_set_bddAbove (M := M) zero_le_one (hvan.1 u₂ (hu₁.trans hu))
        (fun w hw ↦ (hφ₂_bounds w hw).2)
        (fun _ _ hv₁ hv ↦ by simpa only [one_mul] using hΨ_lip_v (hu₁.trans hu) hv₁ hv) hφ₂0 s
      exact (sub_le_sub_right (hsup.mono_left hvan hu₁ hu hv) _).trans
        (le_csSup hbdd ⟨v, hv, rfl⟩)
  have hΨ₂_mono_s : ∀ {u : ℝ}, 0 ≤ u → Monotone (fun s ↦ Ψ₂ u s) := fun {u} hu ↦
    mcshaneMonotoneExt_monotone (M := M) zero_le_one hφ₂0 (fun w hw ↦ (hφ₂_bounds w hw).2)
      (hvan.1 u hu) (fun _ _ hv₁ hv ↦ by simpa only [one_mul] using hΨ_lip_v hu hv₁ hv)
  have hΨ₂_lip_s : ∀ {u : ℝ}, 0 ≤ u → LipschitzWith 1 (fun s ↦ Ψ₂ u s) := fun {u} hu ↦ by
    simpa only [Real.toNNReal_one] using
      mcshaneMonotoneExt_lipschitzWith (M := M) zero_le_one hφ₂0 (fun w hw ↦ (hφ₂_bounds w hw).2)
        (hvan.1 u hu) (fun _ _ hv₁ hv ↦ by simpa only [one_mul] using hΨ_lip_v hu hv₁ hv)
  have hΨ₂_bound : ∀ {u s : ℝ}, 0 ≤ u → 0 ≤ s → Ψ₂ u s ≤ M := fun {u s} hu hs ↦ by
    refine csSup_le (mcshane_set_nonempty 1 φ₂ (fun v ↦ Ψ u v) s) ?_
    rintro _ ⟨v, hv, rfl⟩
    linarith [hbound hu hv, le_max_right (φ₂ v - s) 0]
  -- Now construct `φ₁(u) = sSup {Ψ u v | v ≥ 0}` and extend `u ↦ Ψ₂ u s` along `φ₁`
  let φ₁ : ℝ → ℝ := fun u ↦ sSup {y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = Ψ u v}
  have hφ₁_ne : ∀ u : ℝ, {y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = Ψ u v}.Nonempty := fun u ↦
    ⟨Ψ u 0, 0, le_rfl, rfl⟩
  have hφ₁_bdd : ∀ u : ℝ, 0 ≤ u → BddAbove {y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = Ψ u v} :=
    fun u hu ↦ ⟨M, by rintro _ ⟨v, hv, rfl⟩; exact hbound hu hv⟩
  have hφ₁0 : φ₁ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hφ₁_ne 0) ?_
      rintro _ ⟨v, hv, rfl⟩; rw [hvan.2 v hv]
    · exact le_csSup (hφ₁_bdd 0 le_rfl) ⟨0, le_rfl, (hvan.2 0 le_rfl).symm⟩
  have hφ₁_mono : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → φ₁ u₁ ≤ φ₁ u₂ := fun u₁ u₂ hu₁ hu ↦ by
    refine csSup_le (hφ₁_ne u₁) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hsup.mono_left hvan hu₁ hu hv).trans
      (le_csSup (hφ₁_bdd u₂ (hu₁.trans hu)) ⟨v, hv, rfl⟩)
  have hφ₁_bounds : ∀ u : ℝ, 0 ≤ u → 0 ≤ φ₁ u ∧ φ₁ u ≤ M := fun u hu ↦
    ⟨by rw [← hφ₁0]; exact hφ₁_mono le_rfl hu,
      csSup_le (hφ₁_ne u) (by rintro _ ⟨v, hv, rfl⟩; exact hbound hu hv)⟩
  have hΨ₂_lip_u : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → ∀ {s : ℝ}, 0 ≤ s →
      Ψ₂ u₂ s - Ψ₂ u₁ s ≤ φ₁ u₂ - φ₁ u₁ := fun u₁ u₂ hu₁ hu {s} hs ↦ by
    have hΨ_lip_u_v : ∀ v : ℝ, 0 ≤ v → Ψ u₂ v - Ψ u₁ v ≤ φ₁ u₂ - φ₁ u₁ := fun v hv ↦ by
      have hbound_w : ∀ w : ℝ, 0 ≤ w → Ψ u₂ v - Ψ u₁ v ≤ φ₁ u₂ - Ψ u₁ w := fun w hw ↦ by
        rcases le_total v w with hvw | hwv
        · have h1 : Ψ u₂ v - Ψ u₁ v ≤ Ψ u₂ w - Ψ u₁ w := by
            linarith [hsup.diff_nonneg hu₁ hu hv hvw]
          have h2 : Ψ u₂ w ≤ φ₁ u₂ := le_csSup (hφ₁_bdd u₂ (hu₁.trans hu)) ⟨w, hw, rfl⟩
          linarith
        · have h1 : Ψ u₁ w ≤ Ψ u₁ v := hsup.mono_right hvan hu₁ hw hwv
          have h2 : Ψ u₂ v ≤ φ₁ u₂ := le_csSup (hφ₁_bdd u₂ (hu₁.trans hu)) ⟨v, hv, rfl⟩
          linarith
      have hshift : φ₁ u₁ ≤ φ₁ u₂ - (Ψ u₂ v - Ψ u₁ v) := by
        refine csSup_le (hφ₁_ne u₁) ?_
        rintro _ ⟨w, hw, rfl⟩
        linarith [hbound_w w hw]
      linarith
    have hbdd₁ := mcshane_set_bddAbove (M := M) zero_le_one (hvan.1 u₁ hu₁)
      (fun w hw ↦ (hφ₂_bounds w hw).2)
      (fun _ _ hv₁ hv ↦ by simpa only [one_mul] using hΨ_lip_v hu₁ hv₁ hv) hφ₂0 s
    rw [sub_le_iff_le_add]
    refine csSup_le (mcshane_set_nonempty 1 φ₂ (fun v ↦ Ψ u₂ v) s) ?_
    rintro _ ⟨v, hv, rfl⟩
    have h1 := hΨ_lip_u_v v hv
    have h2 : Ψ u₁ v - 1 * max (φ₂ v - s) 0 ≤ Ψ₂ u₁ s := le_csSup hbdd₁ ⟨v, hv, rfl⟩
    linarith
  have hΨ₂_sup : IsSupermodular Ψ₂ :=
    mcshaneMonotoneExt_supermodular (M := M) zero_le_one hφ₂0 hφ₂_mono
      (fun w hw ↦ (hφ₂_bounds w hw).2) hvan.1
      (fun u v₁ v₂ hu hv₁ hv ↦ by simpa only [one_mul] using hΨ_lip_v hu hv₁ hv)
      (fun u₁ u₂ v₁ v₂ hu₁ hu hv₁ hv ↦ hsup.diff_nonneg hu₁ hu hv₁ hv)
  let Ψ_tilde : ℝ → ℝ → ℝ := fun r s ↦ mcshaneMonotoneExt 1 φ₁ (fun u ↦ Ψ₂ u s) r
  refine ⟨φ₁, φ₂, Ψ_tilde, hφ₁0, hφ₂0, hφ₁_mono, hφ₂_mono, hφ₁_bounds, hφ₂_bounds, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    refine le_antisymm ?_ ?_
    · refine csSup_le (mcshane_set_nonempty 1 φ₁ (fun u ↦ Ψ₂ u 0) r) ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      rw [hΨ₂_zero_right hu]
      linarith [le_max_right (φ₁ u - r) 0]
    · have hbdd := mcshane_set_bddAbove (M := M) zero_le_one (φ := φ₁) (f := fun u ↦ Ψ₂ u 0)
        (hΨ₂_zero_left le_rfl) (fun w hw ↦ (hφ₁_bounds w hw).2)
        (fun _ _ hu₁ hu ↦ by simpa only [one_mul] using hΨ₂_lip_u hu₁ hu (s := 0) le_rfl) hφ₁0 r
      refine le_trans ?_ (le_csSup hbdd ⟨0, le_rfl, rfl⟩)
      dsimp only
      rw [hΨ₂_zero_right le_rfl, hφ₁0, max_eq_right (by linarith)]
      simp
  · intro s hs
    have hcomp0 : Ψ_tilde (φ₁ 0) s = Ψ₂ 0 s :=
      mcshaneMonotoneExt_comp_eq (M := M) zero_le_one (φ := φ₁) (f := fun u ↦ Ψ₂ u s)
        hφ₁0 hφ₁_mono (fun w hw ↦ (hφ₁_bounds w hw).2)
        (hΨ₂_zero_left hs) (fun _ _ hu₁ hu ↦ hΨ₂_mono_u hu₁ hu s)
        (fun _ _ hu₁ hu ↦ by simpa only [one_mul] using hΨ₂_lip_u hu₁ hu (s := s) hs) le_rfl
    calc Ψ_tilde 0 s = Ψ_tilde (φ₁ 0) s := by rw [hφ₁0]
      _ = Ψ₂ 0 s := hcomp0
      _ = 0 := hΨ₂_zero_left hs
  · intro s
    by_cases hs : 0 ≤ s
    · simpa only [Real.toNNReal_one] using
        mcshaneMonotoneExt_lipschitzWith (M := M) zero_le_one (φ := φ₁) (f := fun u ↦ Ψ₂ u s)
          hφ₁0 (fun w hw ↦ (hφ₁_bounds w hw).2)
          (hΨ₂_zero_left hs)
          (fun _ _ hu₁ hu ↦ by simpa only [one_mul] using hΨ₂_lip_u hu₁ hu (s := s) hs)
    · rw [lipschitzWith_iff_dist_le_mul]
      intro r₁ r₂
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
      have hone : ∀ a b : ℝ, Ψ_tilde a s - Ψ_tilde b s ≤ |a - b| := fun a b ↦ by
        rw [sub_le_iff_le_add]
        refine csSup_le (mcshane_set_nonempty 1 φ₁ (fun u ↦ Ψ₂ u s) a) ?_
        rintro _ ⟨u, hu, rfl⟩
        have hbdd_b : BddAbove {y : ℝ | ∃ w : ℝ, 0 ≤ w ∧ y = Ψ₂ w s - 1 * max (φ₁ w - b) 0} := by
          refine ⟨M, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          have hw_le : Ψ₂ w s ≤ M := (hΨ₂_mono_s hw (le_of_not_ge hs)).trans (hΨ₂_bound hw le_rfl)
          linarith [le_max_right (φ₁ w - b) 0]
        have hmax : max (φ₁ u - b) 0 - max (φ₁ u - a) 0 ≤ |a - b| := by
          rcases le_total (φ₁ u) b with h1 | h1
          · rw [max_eq_right (sub_nonpos.mpr h1), zero_sub]
            linarith [le_max_right (φ₁ u - a) 0, abs_nonneg (a - b)]
          · rw [max_eq_left (sub_nonneg.mpr h1)]
            have h2 : φ₁ u - a ≤ max (φ₁ u - a) 0 := le_max_left _ _
            have h3 : a - b ≤ |a - b| := le_abs_self _
            linarith
        have hsup_b : Ψ₂ u s - 1 * max (φ₁ u - b) 0 ≤ Ψ_tilde b s :=
          le_csSup hbdd_b ⟨u, hu, rfl⟩
        linarith
      exact ⟨hone r₁ r₂, by rw [Real.dist_eq, abs_sub_comm]; exact hone r₂ r₁⟩
  · intro r
    rw [lipschitzWith_iff_dist_le_mul]
    intro s₁ s₂
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    have hone : ∀ a b : ℝ, Ψ_tilde r a - Ψ_tilde r b ≤ |a - b| := fun a b ↦ by
      rw [sub_le_iff_le_add]
      refine csSup_le (mcshane_set_nonempty 1 φ₁ (fun u ↦ Ψ₂ u a) r) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hlip_u := (lipschitzWith_iff_dist_le_mul.mp (hΨ₂_lip_s hu)) a b
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff] at hlip_u
      have hbdd_b : BddAbove {y : ℝ | ∃ w : ℝ, 0 ≤ w ∧ y = Ψ₂ w b - 1 * max (φ₁ w - r) 0} := by
        refine ⟨M, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have hw_le : Ψ₂ w b ≤ M := by
          rcases le_total b 0 with hb | hb
          · exact (hΨ₂_mono_s hw hb).trans (hΨ₂_bound hw le_rfl)
          · exact hΨ₂_bound hw hb
        linarith [le_max_right (φ₁ w - r) 0]
      have hsup_b : Ψ₂ u b - 1 * max (φ₁ u - r) 0 ≤ Ψ_tilde r b :=
        le_csSup hbdd_b ⟨u, hu, rfl⟩
      linarith [hlip_u.1]
    exact ⟨hone s₁ s₂, by rw [Real.dist_eq, abs_sub_comm]; exact hone s₂ s₁⟩
  · intro s r₁ r₂ hr
    refine csSup_le (mcshane_set_nonempty 1 φ₁ (fun u ↦ Ψ₂ u s) r₁) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hbdd_r₂ : BddAbove {y : ℝ | ∃ w : ℝ, 0 ≤ w ∧ y = Ψ₂ w s - 1 * max (φ₁ w - r₂) 0} := by
      refine ⟨M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hw_le : Ψ₂ w s ≤ M := by
        rcases le_total s 0 with hs | hs
        · exact (hΨ₂_mono_s hw hs).trans (hΨ₂_bound hw le_rfl)
        · exact hΨ₂_bound hw hs
      linarith [le_max_right (φ₁ w - r₂) 0]
    have hmax : max (φ₁ u - r₂) 0 ≤ max (φ₁ u - r₁) 0 :=
      max_le_max (sub_le_sub_left hr _) le_rfl
    exact (by linarith : Ψ₂ u s - 1 * max (φ₁ u - r₁) 0 ≤ Ψ₂ u s - 1 * max (φ₁ u - r₂) 0).trans
      (le_csSup hbdd_r₂ ⟨u, hu, rfl⟩)
  · intro r s₁ s₂ hs
    refine csSup_le (mcshane_set_nonempty 1 φ₁ (fun u ↦ Ψ₂ u s₁) r) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hbdd_s₂ : BddAbove {y : ℝ | ∃ w : ℝ, 0 ≤ w ∧ y = Ψ₂ w s₂ - 1 * max (φ₁ w - r) 0} := by
      refine ⟨M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hw_le : Ψ₂ w s₂ ≤ M := by
        rcases le_total s₂ 0 with hs₂ | hs₂
        · exact (hΨ₂_mono_s hw hs₂).trans (hΨ₂_bound hw le_rfl)
        · exact hΨ₂_bound hw hs₂
      linarith [le_max_right (φ₁ w - r) 0]
    exact (sub_le_sub_right (hΨ₂_mono_s hu hs) _).trans (le_csSup hbdd_s₂ ⟨u, hu, rfl⟩)
  · have hsup_swap : IsSupermodular (fun s r ↦ mcshaneMonotoneExt 1 φ₁ (fun u ↦ Ψ₂ u s) r) :=
      mcshaneMonotoneExt_supermodular (M := M) zero_le_one hφ₁0 hφ₁_mono
        (fun w hw ↦ (hφ₁_bounds w hw).2) (fun _ hs ↦ hΨ₂_zero_left hs)
        (fun _ _ _ hs hu₁ hu ↦ by simpa only [one_mul] using hΨ₂_lip_u hu₁ hu hs)
        (fun _ _ u₁ u₂ hs₁ hs hu₁ hu ↦ by
          have h := hΨ₂_sup.diff_nonneg hu₁ hu hs₁ hs
          linarith)
    intro r₁ r₂ s₁ s₂ hr₁ hr hs₁ hs
    have h := hsup_swap hs₁ hs hr₁ hr
    dsimp only at h
    linarith
  · intro u v hu hv
    have hcomp1 : Ψ_tilde (φ₁ u) (φ₂ v) = Ψ₂ u (φ₂ v) :=
      mcshaneMonotoneExt_comp_eq (M := M) zero_le_one (φ := φ₁) (f := fun w ↦ Ψ₂ w (φ₂ v))
        hφ₁0 hφ₁_mono (fun w hw ↦ (hφ₁_bounds w hw).2)
        (hΨ₂_zero_left (hφ₂_bounds v hv).1) (fun _ _ hu₁ hu' ↦ hΨ₂_mono_u hu₁ hu' (φ₂ v))
        (fun _ _ hu₁ hu' ↦ by
          simpa only [one_mul] using hΨ₂_lip_u hu₁ hu' (s := φ₂ v) (hφ₂_bounds v hv).1) hu
    rw [hcomp1, hΨ₂_comp hu hv]
  · intro hsub x t s hx ht₀ ht₁ hs
    have hcomp_tx : Ψ_tilde (φ₁ (t * x)) s = Ψ₂ (t * x) s :=
      mcshaneMonotoneExt_comp_eq (M := M) zero_le_one (φ := φ₁) (f := fun w ↦ Ψ₂ w s)
        hφ₁0 hφ₁_mono (fun w hw ↦ (hφ₁_bounds w hw).2)
        (hΨ₂_zero_left hs) (fun _ _ hu₁ hu' ↦ hΨ₂_mono_u hu₁ hu' s)
        (fun _ _ hu₁ hu' ↦ by simpa only [one_mul] using hΨ₂_lip_u hu₁ hu' (s := s) hs)
        (mul_nonneg ht₀.le hx)
    have hcomp_x : Ψ_tilde (φ₁ x) s = Ψ₂ x s :=
      mcshaneMonotoneExt_comp_eq (M := M) zero_le_one (φ := φ₁) (f := fun w ↦ Ψ₂ w s)
        hφ₁0 hφ₁_mono (fun w hw ↦ (hφ₁_bounds w hw).2)
        (hΨ₂_zero_left hs) (fun _ _ hu₁ hu' ↦ hΨ₂_mono_u hu₁ hu' s)
        (fun _ _ hu₁ hu' ↦ by simpa only [one_mul] using hΨ₂_lip_u hu₁ hu' (s := s) hs) hx
    rw [hcomp_tx, hcomp_x]
    refine mcshaneMonotoneExt_subhomogeneous (M := M) zero_le_one hφ₂0
      (fun w hw ↦ (hφ₂_bounds w hw).2) (hvan.1 x hx)
      (fun _ _ hv₁ hv ↦ by simpa only [one_mul] using hΨ_lip_v hx hv₁ hv) ht₀.le ht₁.le ?_ s
    intro v hv
    have h1 := hsub.le_zero hvan hx le_rfl hv ht₀.le ht₁.le
    rw [hvan.1 (t * x) (mul_nonneg ht₀.le hx), hvan.1 x hx] at h1
    linarith

end Lemma25

section Remark1AndDerivativeDensity

/-- **Remark 1 (Banach–Zaretskii equivalence)**: a monotone function on `[a, b]` (`a ≤ b`) is
absolutely continuous on `[a, b]` if and only if it is continuous on `uIcc a b` and satisfies
Luzin's condition `(N)` (`HasLuzinNPropertyOn f (uIcc a b)`). -/
theorem absContinuousOnInterval_iff_continuousOn_and_luzinN {f : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn f (uIcc a b)) :
    AbsolutelyContinuousOnInterval f a b ↔
      ContinuousOn f (uIcc a b) ∧ HasLuzinNPropertyOn f (uIcc a b) := by
  have hbv : BoundedVariationOn f (uIcc a b) := by
    rcases le_total a b with hab | hba
    · exact (hmono.locallyBoundedVariationOn a b left_mem_uIcc right_mem_uIcc).mono
        fun _ hx ↦ ⟨hx, uIcc_of_le hab ▸ hx⟩
    · exact (hmono.locallyBoundedVariationOn b a right_mem_uIcc left_mem_uIcc).mono
        fun _ hx ↦ ⟨hx, uIcc_of_ge hba ▸ hx⟩
  rw [absolutelyContinuousOnInterval_iff_hasLuzinNPropertyOn]
  exact ⟨fun ⟨hc, _, hl⟩ ↦ ⟨hc, hl⟩, fun ⟨hc, hl⟩ ↦ ⟨hc, hbv, hl⟩⟩

/-- Canonical measurable nonnegative derivative density of `g : ℝ → ℝ`, defined via `ENNReal`
`liminf` of dyadic forward difference quotients. -/
def acDerivativeDensity (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Filter.liminf
    (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ n * (g (s + (2 : ℝ)⁻¹ ^ n) - g s)))
    Filter.atTop).toReal

/-- Definitional unfolding of `acDerivativeDensity`. -/
theorem acDerivativeDensity_def (g : ℝ → ℝ) (s : ℝ) :
    acDerivativeDensity g s =
      (Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ n * (g (s + (2 : ℝ)⁻¹ ^ n) - g s)))
        Filter.atTop).toReal :=
  rfl

/-- `acDerivativeDensity g` is everywhere nonnegative. -/
theorem acDerivativeDensity_nonneg (g : ℝ → ℝ) (s : ℝ) : 0 ≤ acDerivativeDensity g s :=
  ENNReal.toReal_nonneg

/-- If `g : ℝ → ℝ` is measurable, then `acDerivativeDensity g` is measurable. -/
@[fun_prop]
theorem measurable_acDerivativeDensity {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (acDerivativeDensity g) := by
  refine ENNReal.measurable_toReal.comp (Measurable.liminf fun n ↦ ?_)
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact (hg.comp (measurable_id.add measurable_const)).sub hg

/-- At any point `s` where `HasDerivAt g d s` with `0 ≤ d`, `acDerivativeDensity g s = d`. -/
theorem acDerivativeDensity_eq_of_hasDerivAt {g : ℝ → ℝ} {d s : ℝ} (hd : 0 ≤ d)
    (hderiv : HasDerivAt g d s) :
    acDerivativeDensity g s = d := by
  have hslopes : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (g (s + (2 : ℝ)⁻¹ ^ n) - g s)) atTop (𝓝 d) := by
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have h1 := hderiv.tendsto_slope_zero_right.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
        (.of_forall fun n ↦ pow_pos (by norm_num) n))
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, inv_pow, inv_inv]
  have henn : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ n * (g (s + (2 : ℝ)⁻¹ ^ n) - g s)))
      atTop (𝓝 (ENNReal.ofReal d)) :=
    (ENNReal.continuous_ofReal.tendsto d).comp hslopes
  simp only [acDerivativeDensity, henn.liminf_eq, ENNReal.toReal_ofReal hd]

/-- Fundamental theorem of calculus for `acDerivativeDensity`: for a monotone function `g` on
`[0, ∞)` that is `AbsolutelyContinuousOnInterval` on `0..b` (`0 ≤ b`),
`∫ s in Ioc 0 b, acDerivativeDensity g s = g b - g 0`. -/
theorem setIntegral_Ioc_acDerivativeDensity_eq_sub {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Ici 0)) {b : ℝ} (hb : 0 ≤ b)
    (hac : AbsolutelyContinuousOnInterval g 0 b) :
    (∫ s in Ioc 0 b, acDerivativeDensity g s) = g b - g 0 := by
  have hae_diff : ∀ᵐ s ∂volume, s ∈ uIcc 0 b → DifferentiableAt ℝ g s :=
    hac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hae_eq : ∀ᵐ s ∂volume, s ∈ Ioc 0 b → acDerivativeDensity g s = deriv g s := by
    filter_upwards [hae_diff] with s hs hmem
    have hs_uIcc : s ∈ uIcc 0 b := uIoc_subset_uIcc (by rwa [uIoc_of_le hb])
    have hdiff := hs hs_uIcc
    have hderiv_nn : 0 ≤ deriv g s := by
      have hsl : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (g (s + (2 : ℝ)⁻¹ ^ n) - g s)) atTop
          (𝓝 (deriv g s)) := by
        have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
        have h1 := hdiff.hasDerivAt.tendsto_slope_zero_right.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
            (.of_forall fun n ↦ pow_pos (by norm_num) n))
        refine h1.congr fun n ↦ ?_
        simp only [Function.comp_apply, smul_eq_mul, inv_pow, inv_inv]
      refine ge_of_tendsto' hsl fun n ↦ ?_
      have hstep_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := pow_pos (by norm_num) n
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact hmono hmem.1.le (hmem.1.le.trans (le_add_of_nonneg_right hstep_pos.le))
        (le_add_of_nonneg_right hstep_pos.le)
    exact acDerivativeDensity_eq_of_hasDerivAt hderiv_nn hdiff.hasDerivAt
  rw [setIntegral_congr_ae measurableSet_Ioc hae_eq,
    ← intervalIntegral.integral_of_le hb, hac.integral_deriv_eq_sub]

/-- **Antitone-weight comparison for monotone AC densities**: if `w : ℝ → ℝ` is nonnegative on
`[0, ∞)` and antitone on `(0, ∞)`, and `g₁, g₂` are nonnegative, monotone on `[0, ∞)`,
`AbsolutelyContinuousOnInterval` on `0..b` for all `b ≥ 0`, with `g₁ 0 = 0`, `g₂ 0 = 0`, and
`g₁ r ≤ t * g₂ r` (`0 ≤ t`), then
`∫⁻ s in Ioi 0, ENNReal.ofReal (w s * acDerivativeDensity g₁ s) ≤`
`  ENNReal.ofReal t * ∫⁻ s in Ioi 0, ENNReal.ofReal (w s * acDerivativeDensity g₂ s)`. -/
theorem lintegral_antitone_mul_acDerivativeDensity_le {w g₁ g₂ : ℝ → ℝ}
    (hw_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ w s) (hw_anti : AntitoneOn w (Ioi 0))
    (hg₁_meas : Measurable g₁) (hg₁0 : g₁ 0 = 0) (hg₁_mono : MonotoneOn g₁ (Ici 0))
    (hg₁_ac : ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval g₁ 0 b)
    (hg₂_meas : Measurable g₂) (hg₂0 : g₂ 0 = 0) (hg₂_mono : MonotoneOn g₂ (Ici 0))
    (hg₂_ac : ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval g₂ 0 b)
    {t : ℝ} (ht : 0 ≤ t) (hle : ∀ r : ℝ, 0 ≤ r → g₁ r ≤ t * g₂ r) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (w s * acDerivativeDensity g₁ s)) ≤
      ENNReal.ofReal t *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (w s * acDerivativeDensity g₂ s) := by
  have hlayer_w : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (w s) = ∫⁻ u in Ioi (0 : ℝ), ({r : ℝ | r < w s}).indicator 1 u := fun s hs ↦ by
    rcases eq_or_lt_of_le (hw_nn s hs.le) with hw0 | _
    · have hm0 : MeasurableSet {r : ℝ | r < 0} := measurableSet_Iio
      rw [← hw0, ENNReal.ofReal_zero, lintegral_indicator_one hm0, Measure.restrict_apply hm0]
      have hemp : {r : ℝ | r < 0} ∩ Ioi (0 : ℝ) = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        linarith
      rw [hemp, measure_empty]
    · have hm : MeasurableSet {r : ℝ | r < w s} := measurableSet_Iio
      rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
      have hinter : {r : ℝ | r < w s} ∩ Ioi (0 : ℝ) = Ioo 0 (w s) := by
        ext r; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]; tauto
      rw [hinter, Real.volume_Ioo, sub_zero]
  have h_id_density : ∀ (g : ℝ → ℝ), Measurable g → g 0 = 0 → MonotoneOn g (Ici 0) →
      (∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval g 0 b) →
      ∀ b : ℝ, 0 ≤ b →
        (∫⁻ s in Ioc (0 : ℝ) b, ENNReal.ofReal (acDerivativeDensity g s)) =
          ENNReal.ofReal (g b) := by
    intro g hg_m hg0 hg_mo hg_ac b hb
    have hint_on : IntegrableOn (acDerivativeDensity g) (Ioc 0 b) volume := by
      have hae_eq :
          (fun s : ℝ ↦ acDerivativeDensity g s) =ᵐ[volume.restrict (Ioc 0 b)] deriv g := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards
          [(hg_ac b hb).boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hmem
        have hdiff := hs (uIoc_subset_uIcc (by rwa [uIoc_of_le hb]))
        have hderiv_nn : 0 ≤ deriv g s := by
          have hsl : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (g (s + (2 : ℝ)⁻¹ ^ n) - g s)) atTop
              (𝓝 (deriv g s)) := by
            have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one
                (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
            have h1 := hdiff.hasDerivAt.tendsto_slope_zero_right.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
                (.of_forall fun n ↦ pow_pos (by norm_num) n))
            refine h1.congr fun n ↦ ?_
            simp only [Function.comp_apply, smul_eq_mul, inv_pow, inv_inv]
          refine ge_of_tendsto' hsl fun n ↦ ?_
          have hstep_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := pow_pos (by norm_num) n
          refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
          exact hg_mo hmem.1.le (hmem.1.le.trans (le_add_of_nonneg_right hstep_pos.le))
            (le_add_of_nonneg_right hstep_pos.le)
        exact acDerivativeDensity_eq_of_hasDerivAt hderiv_nn hdiff.hasDerivAt
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
        (hg_ac b hb).intervalIntegrable_deriv).congr_fun_ae hae_eq.symm
    have h_int_eq := setIntegral_Ioc_acDerivativeDensity_eq_sub hg_mo hb (hg_ac b hb)
    rw [hg0, sub_zero] at h_int_eq
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (.of_forall fun s ↦ acDerivativeDensity_nonneg g s), h_int_eq]
  let W : ℝ → ℝ≥0∞ := fun s ↦ if 0 < s then ENNReal.ofReal (w s) else ⊤
  have hW_anti : Antitone W := by
    intro a b hab
    by_cases ha : 0 < a
    · have hb : 0 < b := ha.trans_le hab
      simp only [W, ha, hb, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal (hw_anti ha hb hab)
    · simp only [W, ha, ↓reduceIte, le_top]
  have hW_meas : Measurable W := hW_anti.measurable
  have htonelli : ∀ (g : ℝ → ℝ), Measurable g →
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (w s * acDerivativeDensity g s)) =
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ({r : ℝ | ENNReal.ofReal u < W r}).indicator
            (fun r ↦ ENNReal.ofReal (acDerivativeDensity g r)) s := by
    intro g hg_m
    let Φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ({r : ℝ | ENNReal.ofReal r < W p.1}).indicator
        (fun _ ↦ ENNReal.ofReal (acDerivativeDensity g p.1)) p.2
    have hΦ_meas : Measurable Φ := by
      have hset : MeasurableSet {p : ℝ × ℝ | ENNReal.ofReal p.2 < W p.1} :=
        measurableSet_lt
          (ENNReal.measurable_ofReal.comp measurable_snd) (hW_meas.comp measurable_fst)
      exact (ENNReal.measurable_ofReal.comp
        ((measurable_acDerivativeDensity hg_m).comp measurable_fst)).indicator hset
    calc (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (w s * acDerivativeDensity g s))
        = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), Φ (s, u) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          have hs0 : 0 < s := hs
          have hWs : W s = ENNReal.ofReal (w s) := by simp only [W, hs0, ↓reduceIte]
          have hΦs : ∀ u ∈ Ioi (0 : ℝ), Φ (s, u) =
              ENNReal.ofReal (acDerivativeDensity g s) * ({r : ℝ | r < w s}.indicator 1 u) := by
            intro u hu0
            by_cases hu : u < w s
            · have hu' : ENNReal.ofReal u < W s :=
                hWs ▸ (ENNReal.ofReal_lt_ofReal_iff (hu0.trans hu)).mpr hu
              simp [Φ, hu, hu']
            · have hu' : ¬ ENNReal.ofReal u < W s := by
                rw [hWs, not_lt]
                exact ENNReal.ofReal_le_ofReal (not_lt.mp hu)
              simp [Φ, hu, hu']
          rw [setLIntegral_congr_fun measurableSet_Ioi hΦs]
          rw [mul_comm (w s), ENNReal.ofReal_mul (acDerivativeDensity_nonneg g s), hlayer_w s hs0]
          exact (lintegral_const_mul (ENNReal.ofReal (acDerivativeDensity g s))
            (Measurable.indicator measurable_const measurableSet_Iio)).symm
      _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), Φ (s, u) :=
          lintegral_lintegral_swap hΦ_meas.aemeasurable
      _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ({r : ℝ | ENNReal.ofReal u < W r}).indicator
              (fun r ↦ ENNReal.ofReal (acDerivativeDensity g r)) s := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          by_cases hu : ENNReal.ofReal u < W s <;> simp [Φ, hu]
  have hΦ₂_meas : Measurable fun p : ℝ × ℝ ↦
      ({r : ℝ | ENNReal.ofReal r < W p.1}).indicator
        (fun _ ↦ ENNReal.ofReal (acDerivativeDensity g₂ p.1)) p.2 := by
    have hset : MeasurableSet {p : ℝ × ℝ | ENNReal.ofReal p.2 < W p.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hW_meas.comp measurable_fst)
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_acDerivativeDensity hg₂_meas).comp measurable_fst)).indicator hset
  have h_meas_u : Measurable fun u : ℝ ↦ ∫⁻ s in Ioi (0 : ℝ),
      ({r : ℝ | ENNReal.ofReal u < W r}).indicator
        (fun r ↦ ENNReal.ofReal (acDerivativeDensity g₂ r)) s :=
    Measurable.lintegral_prod_left' (μ := volume.restrict (Ioi 0)) hΦ₂_meas
  rw [htonelli g₁ hg₁_meas, htonelli g₂ hg₂_meas, ← lintegral_const_mul _ h_meas_u]
  refine setLIntegral_mono' measurableSet_Ioi fun u _ ↦ ?_
  have hm_u : MeasurableSet {r : ℝ | ENNReal.ofReal u < W r} :=
    measurableSet_lt measurable_const hW_meas
  let S_u : Set ℝ := Ioi (0 : ℝ) ∩ {r : ℝ | ENNReal.ofReal u < W r}
  have h_eq_Su : ∀ (g : ℝ → ℝ),
      (∫⁻ s in Ioi (0 : ℝ), ({r : ℝ | ENNReal.ofReal u < W r}).indicator
        (fun r ↦ ENNReal.ofReal (acDerivativeDensity g r)) s) =
      ∫⁻ s in S_u, ENNReal.ofReal (acDerivativeDensity g s) := fun g ↦ by
    rw [lintegral_indicator hm_u, Measure.restrict_restrict hm_u, inter_comm]
  rw [h_eq_Su g₁, h_eq_Su g₂]
  by_cases hS_empty : S_u = ∅
  · simp [S_u, hS_empty]
  · obtain ⟨r₀, hr₀⟩ := nonempty_iff_ne_empty.2 hS_empty
    by_cases hS_bdd : BddAbove S_u
    · let R : ℝ := sSup S_u
      have hR_nonneg : 0 ≤ R := hr₀.1.le.trans (le_csSup hS_bdd hr₀)
      have hS_sub : S_u ⊆ Ioc 0 R := fun s hs ↦ ⟨hs.1, le_csSup hS_bdd hs⟩
      have hIoo_sub : Ioo 0 R ⊆ S_u := fun s hs ↦ by
        obtain ⟨r₁, hr₁S, hsr₁⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀⟩ hs.2
        refine ⟨hs.1, ?_⟩
        change ENNReal.ofReal u < W s
        exact hr₁S.2.trans_le (hW_anti hsr₁.le)
      have h_ae_eq : (S_u : Set ℝ) =ᵐ[volume] Ioc 0 R := by
        refine ae_eq_of_subset_of_measure_ge hS_sub ?_
          ((measurableSet_Ioi.inter (measurableSet_lt measurable_const hW_meas)).nullMeasurableSet)
          measure_Ioc_lt_top.ne
        calc volume (Ioc (0 : ℝ) R) = volume (Ioo (0 : ℝ) R) := by
              rw [Real.volume_Ioc, Real.volume_Ioo]
          _ ≤ volume S_u := measure_mono hIoo_sub
      rw [setLIntegral_congr h_ae_eq, setLIntegral_congr h_ae_eq,
        h_id_density g₁ hg₁_meas hg₁0 hg₁_mono hg₁_ac R hR_nonneg,
        h_id_density g₂ hg₂_meas hg₂0 hg₂_mono hg₂_ac R hR_nonneg,
        ← ENNReal.ofReal_mul ht]
      exact ENNReal.ofReal_le_ofReal (hle R hR_nonneg)
    · have hS_univ : S_u = Ioi (0 : ℝ) := by
        refine subset_antisymm inter_subset_left fun s hs ↦ ⟨hs, ?_⟩
        obtain ⟨r₁, hr₁S, hsr₁⟩ := (not_bddAbove_iff.1 hS_bdd) s
        change ENNReal.ofReal u < W s
        exact hr₁S.2.trans_le (hW_anti hsr₁.le)
      rw [hS_univ]
      have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) (n + 1 : ℝ) := by
        ext s
        simp only [mem_Ioi, mem_iUnion, mem_Ioc]
        refine ⟨fun hs ↦ ?_, fun ⟨_, hs, _⟩ ↦ hs⟩
        obtain ⟨n, hn⟩ := exists_nat_gt s
        exact ⟨n, hs, by linarith⟩
      have h_iSup_Ioc : ∀ (g : ℝ → ℝ), Measurable g →
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (acDerivativeDensity g s)) =
            ⨆ n : ℕ, ∫⁻ s in Ioc (0 : ℝ) (n + 1 : ℝ), ENNReal.ofReal (acDerivativeDensity g s) := by
        intro g hg_m
        have h_ind_eq : ∀ s : ℝ,
            (Ioi (0 : ℝ)).indicator (fun x ↦ ENNReal.ofReal (acDerivativeDensity g x)) s =
              ⨆ n : ℕ,
                (Ioc (0 : ℝ) (n + 1 : ℝ)).indicator
                  (fun x ↦ ENNReal.ofReal (acDerivativeDensity g x)) s := fun s ↦ by
          by_cases hs : 0 < s
          · obtain ⟨n, hn⟩ := exists_nat_gt s
            have hmem : s ∈ Ioc (0 : ℝ) (n + 1 : ℝ) := ⟨hs, by linarith⟩
            simp only [mem_Ioi, hs, indicator_of_mem]
            symm
            refine iSup_eq_of_forall_le_of_forall_lt_exists_gt
              (fun m ↦ Set.indicator_le_self _ _ s) (fun w hw ↦ ⟨n, by simpa [hmem] using hw⟩)
          · simp only [mem_Ioi, hs, not_false_eq_true, indicator_of_notMem]
            symm
            refine iSup_eq_bot.mpr fun m ↦ ?_
            have hnot : s ∉ Ioc (0 : ℝ) (m + 1 : ℝ) := fun h ↦ hs h.1
            simp [hnot]
        have h_ind_mono : Monotone fun n : ℕ ↦
            (Ioc (0 : ℝ) (n + 1 : ℝ)).indicator
              (fun x ↦ ENNReal.ofReal (acDerivativeDensity g x)) := fun m n hmn s ↦
          Set.indicator_le_indicator_of_subset
            (Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1))
            (fun _ ↦ zero_le) s
        have h_meas_ind : ∀ n : ℕ, Measurable
            ((Ioc (0 : ℝ) (n + 1 : ℝ)).indicator
              (fun x ↦ ENNReal.ofReal (acDerivativeDensity g x))) := fun n ↦
          (ENNReal.measurable_ofReal.comp (measurable_acDerivativeDensity hg_m)).indicator
            measurableSet_Ioc
        rw [← lintegral_indicator measurableSet_Ioi, lintegral_congr h_ind_eq,
          lintegral_iSup h_meas_ind h_ind_mono]
        simp_rw [lintegral_indicator measurableSet_Ioc]
      rw [h_iSup_Ioc g₁ hg₁_meas, h_iSup_Ioc g₂ hg₂_meas, ENNReal.mul_iSup]
      refine iSup_mono fun n ↦ ?_
      have hn_nn : (0 : ℝ) ≤ n + 1 := by positivity
      rw [h_id_density g₁ hg₁_meas hg₁0 hg₁_mono hg₁_ac _ hn_nn,
        h_id_density g₂ hg₂_meas hg₂0 hg₂_mono hg₂_ac _ hn_nn,
        ← ENNReal.ofReal_mul ht]
      exact ENNReal.ofReal_le_ofReal (hle _ hn_nn)

end Remark1AndDerivativeDensity

end Papers.arxiv_0903_2821
