module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoheng Liu, Yingbin Liang, H. Vincent
   Poor, "Fading Cognitive Multiple-Access Channels With Confidential Messages", arXiv:0910.4613
   (v1), https://arxiv.org/abs/0910.4613. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0910_4613.FadingChannel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimal Power Allocation for Fading CMAC-CM (Corollary 2)

Formalization of Corollary 2 (Eqs. 30–36) of Ruoheng Liu, Yingbin Liang, and
H. Vincent Poor, *"Fading Cognitive Multiple-Access Channels With Confidential Messages"*
(`arXiv:0910.4613v1`), under standard Lean axioms: auxiliary thresholds, literal
(`fadingOptAllocPaper`) and repaired (`fadingOptAlloc`, including the $\|g_1\|^2 = 0$ limit)
allocations, agreement and suboptimality counterexample theorems
(see README.md ## Formalization Notes), global per-state Lagrangian and ergodic weighted sum-rate
optimality, and a concrete 2-state non-vacuity witness.
-/

public section

namespace Papers.arxiv_0910_4613

open MeasureTheory Real Set
open scoped ENNReal

/-! ### Thresholds, Branch Condition, and Power Allocations -/

/-- Auxiliary threshold $s_1$. -/
noncomputable def fadingS1 (s : FadingState) (ν lam₁ lam₂ : ℝ) : ℝ :=
  (lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) / (lam₁ * lam₂ * Real.log 2) - ν
/-- Definitional unfolding of `fadingS1`. -/
theorem fadingS1_def (s : FadingState) (ν lam₁ lam₂ : ℝ) : fadingS1 s ν lam₁ lam₂ =
    (lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) / (lam₁ * lam₂ * Real.log 2) - ν := by rfl
/-- Auxiliary weight $\omega$. -/
noncomputable def fadingOmega (s : FadingState) (lam₁ lam₂ : ℝ) : ℝ :=
  Real.log 2 * (lam₁ ^ 2 * ‖s.1.2‖ ^ 2) / (lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2)
/-- Definitional unfolding of `fadingOmega`. -/
theorem fadingOmega_def (s : FadingState) (lam₁ lam₂ : ℝ) : fadingOmega s lam₁ lam₂ =
    Real.log 2 * (lam₁ ^ 2 * ‖s.1.2‖ ^ 2) / (lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) := by rfl
/-- Auxiliary intersection root $\phi(\underline{h}, \underline{g})$. -/
noncomputable def fadingPhi (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) : ℝ :=
  let μg := μ / ‖s.2.1‖ ^ 2; let νh := ν / ‖s.1.1‖ ^ 2; let ω := fadingOmega s lam₁ lam₂
  (-(1 / 2)) * (μg + νh + 1 / ω) +
    (1 / 2) * √((μg + νh + 1 / ω) ^ 2 - 4 * (μg * νh - (γ₁ * (μg - νh) - μg) / ω))
/-- Definitional unfolding of `fadingPhi`. -/
theorem fadingPhi_def (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) : fadingPhi s ν μ γ₁ lam₁ lam₂ =
    let μg := μ / ‖s.2.1‖ ^ 2; let νh := ν / ‖s.1.1‖ ^ 2; let ω := fadingOmega s lam₁ lam₂
    (-(1 / 2)) * (μg + νh + 1 / ω) +
      (1 / 2) * √((μg + νh + 1 / ω) ^ 2 - 4 * (μg * νh - (γ₁ * (μg - νh) - μg) / ω)) := by rfl
/-- Continuous extension of `fadingPhi` to $\|h_2\|^2 = 0$ ($\omega = 0$). -/
noncomputable def fadingPhiEff (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) : ℝ :=
  if ‖s.1.2‖ ^ 2 = 0 then γ₁ * (μ / ‖s.2.1‖ ^ 2 - ν / ‖s.1.1‖ ^ 2) - μ / ‖s.2.1‖ ^ 2
  else fadingPhi s ν μ γ₁ lam₁ lam₂
/-- Definitional unfolding of `fadingPhiEff`. -/
theorem fadingPhiEff_def (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) :
    fadingPhiEff s ν μ γ₁ lam₁ lam₂ =
      if ‖s.1.2‖ ^ 2 = 0 then γ₁ * (μ / ‖s.2.1‖ ^ 2 - ν / ‖s.1.1‖ ^ 2) - μ / ‖s.2.1‖ ^ 2
      else fadingPhi s ν μ γ₁ lam₁ lam₂ := by rfl
/-- When $\|h_2\|^2 \ne 0$, `fadingPhiEff` coincides with `fadingPhi`. -/
@[simp, grind =]
theorem fadingPhiEff_of_ne_zero {s : FadingState} (hh₂ : ‖s.1.2‖ ^ 2 ≠ 0) (ν μ γ₁ lam₁ lam₂ : ℝ) :
    fadingPhiEff s ν μ γ₁ lam₁ lam₂ = fadingPhi s ν μ γ₁ lam₁ lam₂ := by simp [fadingPhiEff, hh₂]
/-- Literal source formula for $s_2$ with $2\gamma_1 / (\lambda_1 \ln 2)$. -/
noncomputable def fadingS2Paper (s : FadingState) (ν μ γ₁ lam₁ : ℝ) : ℝ :=
  let μg := μ / ‖s.2.1‖ ^ 2; let νh := ν / ‖s.1.1‖ ^ 2
  (1 / 2) * (√((μg - νh) * (μg - νh + 2 * γ₁ / (lam₁ * Real.log 2))) - (μg + νh))
/-- Definitional unfolding of `fadingS2Paper`. -/
theorem fadingS2Paper_def (s : FadingState) (ν μ γ₁ lam₁ : ℝ) : fadingS2Paper s ν μ γ₁ lam₁ =
    let μg := μ / ‖s.2.1‖ ^ 2; let νh := ν / ‖s.1.1‖ ^ 2
    (1 / 2) * (√((μg - νh) * (μg - νh + 2 * γ₁ / (lam₁ * Real.log 2))) - (μg + νh)) := by rfl
/-- Unit-consistent complex-channel root $s_2$ with $4\gamma_1 / (\lambda_1 \ln 2)$. -/
noncomputable def fadingS2 (s : FadingState) (ν μ γ₁ lam₁ : ℝ) : ℝ :=
  let μg := μ / ‖s.2.1‖ ^ 2; let νh := ν / ‖s.1.1‖ ^ 2
  (1 / 2) * (√((μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2))) - (μg + νh))
/-- Definitional unfolding of `fadingS2`. -/
theorem fadingS2_def (s : FadingState) (ν μ γ₁ lam₁ : ℝ) : fadingS2 s ν μ γ₁ lam₁ =
    let μg := μ / ‖s.2.1‖ ^ 2; let νh := ν / ‖s.1.1‖ ^ 2
    (1 / 2) * (√((μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2))) - (μg + νh)) := by rfl
/-- Branch condition deciding whether positive confidential power improves the Lagrangian. -/
def fadingBranchCond (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) : Prop :=
  fadingOmega s lam₁ lam₂ < (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν)
/-- Definitional unfolding of `fadingBranchCond`. -/
theorem fadingBranchCond_def (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) :
    fadingBranchCond s ν μ γ₁ lam₁ lam₂ ↔ fadingOmega s lam₁ lam₂ <
      (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) := by rfl
/-- Literal source power allocation formula. -/
noncomputable def fadingOptAllocPaper (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) : ℝ × ℝ × ℝ := by
  classical exact (
    let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2; let s₁ := fadingS1 s ν lam₁ lam₂
    let mk (X b : ℝ) :=
      (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 X, b, lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 X)
    if s ∈ fadingFavSet ν μ then
      if fadingBranchCond s ν μ γ₁ lam₁ lam₂ then
        let φ := fadingPhi s ν μ γ₁ lam₁ lam₂
        mk (s₁ - φ) (max 0 (min (fadingS2Paper s ν μ γ₁ lam₁) φ))
      else mk s₁ 0
    else mk s₁ 0)
/-- Unit-consistent repaired optimal power allocation, including the $\|g_1\|^2 \to 0$ limit. -/
noncomputable def fadingOptAlloc (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) : ℝ × ℝ × ℝ := by
  classical exact (
    let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2; let s₁ := fadingS1 s ν lam₁ lam₂
    let mk (X b : ℝ) :=
      (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 X, b, lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 X)
    if s ∈ fadingFavSet ν μ then
      if ‖s.2.1‖ ^ 2 = 0 then
        if fadingBranchCond s ν μ γ₁ lam₁ lam₂ then
          let νh := ν / ‖s.1.1‖ ^ 2; let s₂₀ := γ₁ / (lam₁ * Real.log 2) - νh
          if ‖s.1.2‖ ^ 2 = 0 then (0, max 0 s₂₀, 0)
          else
            let φ₀ := (γ₁ - 1) / fadingOmega s lam₁ lam₂ - νh
            mk (s₁ - ‖s.1.1‖ ^ 2 * φ₀) (max 0 (min s₂₀ φ₀))
        else mk s₁ 0
      else if fadingBranchCond s ν μ γ₁ lam₁ lam₂ then
        let φ := fadingPhiEff s ν μ γ₁ lam₁ lam₂
        mk (s₁ - ‖s.1.1‖ ^ 2 * φ) (max 0 (min (fadingS2 s ν μ γ₁ lam₁) φ))
      else mk s₁ 0
    else mk s₁ 0)
/-- Definitional unfolding of `fadingOptAlloc`. -/
theorem fadingOptAlloc_def (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) :
    fadingOptAlloc s ν μ γ₁ lam₁ lam₂ = by
      classical exact (
        let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2; let s₁ := fadingS1 s ν lam₁ lam₂
        let mk (X b : ℝ) :=
          (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 X, b, lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 X)
        if s ∈ fadingFavSet ν μ then
          if ‖s.2.1‖ ^ 2 = 0 then
            if fadingBranchCond s ν μ γ₁ lam₁ lam₂ then
              let νh := ν / ‖s.1.1‖ ^ 2; let s₂₀ := γ₁ / (lam₁ * Real.log 2) - νh
              if ‖s.1.2‖ ^ 2 = 0 then (0, max 0 s₂₀, 0)
              else
                let φ₀ := (γ₁ - 1) / fadingOmega s lam₁ lam₂ - νh
                mk (s₁ - ‖s.1.1‖ ^ 2 * φ₀) (max 0 (min s₂₀ φ₀))
            else mk s₁ 0
          else if fadingBranchCond s ν μ γ₁ lam₁ lam₂ then
            let φ := fadingPhiEff s ν μ γ₁ lam₁ lam₂
            mk (s₁ - ‖s.1.1‖ ^ 2 * φ) (max 0 (min (fadingS2 s ν μ γ₁ lam₁) φ))
          else mk s₁ 0
        else mk s₁ 0) := by rfl
/-- All three components of `fadingOptAlloc` are nonnegative. -/
theorem fadingOptAlloc_nonneg (s : FadingState) (ν μ γ₁ lam₁ lam₂ : ℝ) :
    0 ≤ (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).1 ∧
      0 ≤ (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.1 ∧
      0 ≤ (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.2 := by
  dsimp only [fadingOptAlloc]; split_ifs <;> refine ⟨by positivity, by positivity, by positivity⟩
/-- On $\bar{\mathcal{A}}$, `fadingOptAlloc` allocates zero confidential power $b^\star = 0$. -/
theorem fadingOptAlloc_b_eq_zero_of_not_mem {s : FadingState} {ν μ : ℝ}
    (hs : s ∉ fadingFavSet ν μ) (γ₁ lam₁ lam₂ : ℝ) :
    (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.1 = 0 := by simp [fadingOptAlloc, hs]
/-- Agreement of `fadingOptAlloc` and `fadingOptAllocPaper` on $\bar{\mathcal{A}}$. -/
theorem fadingOptAlloc_eq_paper_of_not_mem {s : FadingState} {ν μ : ℝ}
    (hs : s ∉ fadingFavSet ν μ) (γ₁ lam₁ lam₂ : ℝ) :
    fadingOptAlloc s ν μ γ₁ lam₁ lam₂ = fadingOptAllocPaper s ν μ γ₁ lam₁ lam₂ := by
  simp [fadingOptAlloc, fadingOptAllocPaper, hs]
/-- Agreement of `fadingOptAlloc` and `fadingOptAllocPaper` on the non-confidential branch. -/
theorem fadingOptAlloc_eq_paper_of_not_branchCond {s : FadingState} {ν μ γ₁ lam₁ lam₂ : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hcond : ¬ fadingBranchCond s ν μ γ₁ lam₁ lam₂) :
    fadingOptAlloc s ν μ γ₁ lam₁ lam₂ = fadingOptAllocPaper s ν μ γ₁ lam₁ lam₂ := by
  dsimp only [fadingOptAlloc, fadingOptAllocPaper]; split_ifs <;> rfl
/-- Agreement of $a^\star$ and $p_2^\star$ at $\|h_1\|^2 = 1$ when $\|h_2\|^2, \|g_1\|^2 \ne 0$. -/
theorem fadingOptAlloc_a_p2_eq_paper_of_norm_sq_h1_eq_one {s : FadingState} {ν μ γ₁ lam₁ lam₂ : ℝ}
    (hh₁ : ‖s.1.1‖ ^ 2 = 1) (hh₂ : ‖s.1.2‖ ^ 2 ≠ 0) (hg₁ : ‖s.2.1‖ ^ 2 ≠ 0) :
    (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).1 = (fadingOptAllocPaper s ν μ γ₁ lam₁ lam₂).1 ∧
      (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.2 = (fadingOptAllocPaper s ν μ γ₁ lam₁ lam₂).2.2 := by
  dsimp only [fadingOptAlloc, fadingOptAllocPaper]
  split_ifs <;> simp [hh₁, fadingPhiEff_of_ne_zero hh₂]
/-- Per-state Lagrangian $\mathcal{L}_{\underline{h}, \underline{g}}(a, b, p_2)$. -/
noncomputable def fadingStateLagrangian (ν μ γ₁ lam₁ lam₂ : ℝ) (s : FadingState) (a b p₂ : ℝ) : ℝ :=
  fadingInstCommonRate ν μ s a b p₂ + γ₁ * fadingInstSecrecyRate ν μ s b - lam₁ * (a + b) -
    lam₂ * p₂
/-- Definitional unfolding of `fadingStateLagrangian`. -/
theorem fadingStateLagrangian_def (ν μ γ₁ lam₁ lam₂ : ℝ) (s : FadingState) (a b p₂ : ℝ) :
    fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s a b p₂ = fadingInstCommonRate ν μ s a b p₂ +
      γ₁ * fadingInstSecrecyRate ν μ s b - lam₁ * (a + b) - lam₂ * p₂ := by rfl

/-! ### Private Convex-Analysis and Calculus Helpers -/

private noncomputable def favG1 (ν lam₁ lam₂ : ℝ) (s : FadingState) (x : ℝ) : ℝ :=
  Real.logb 2 (1 + x / (ν / ‖s.1.1‖ ^ 2)) -
    x / ((ν / ‖s.1.1‖ ^ 2 + fadingS1 s ν lam₁ lam₂ / ‖s.1.1‖ ^ 2) * Real.log 2)
private noncomputable def favDiffG (ν μ γ₁ lam₁ lam₂ : ℝ) (s : FadingState) (x : ℝ) : ℝ :=
  γ₁ * fadingInstSecrecyRate ν μ s x - Real.logb 2 (1 + x / (ν / ‖s.1.1‖ ^ 2)) -
    (fadingOmega s lam₁ lam₂ / Real.log 2) * x
private noncomputable def twoLog (νh μg a b c x : ℝ) : ℝ :=
  a * Real.logb 2 (1 + x / νh) - b * Real.logb 2 (1 + x / μg) - (c / Real.log 2) * x

private lemma fadingChi_mul_le (s : FadingState) {a p₂ : ℝ} (ha : 0 ≤ a) (hp₂ : 0 ≤ p₂)
    (lam₁ lam₂ : ℝ) : lam₁ * lam₂ * fadingChi s a p₂ ≤
      (lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) * (lam₁ * a + lam₂ * p₂) := by
  have h1 : lam₁ * lam₂ * fadingChi s a p₂ + (lam₁ * ‖s.1.2‖ * √a - lam₂ * ‖s.1.1‖ * √p₂) ^ 2 =
      (lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) * (lam₁ * √a ^ 2 + lam₂ * √p₂ ^ 2) := by
    rw [fadingChi_def]; ring
  rw [Real.sq_sqrt ha, Real.sq_sqrt hp₂] at h1
  nlinarith [sq_nonneg (lam₁ * ‖s.1.2‖ * √a - lam₂ * ‖s.1.1‖ * √p₂)]
private lemma fadingChi_aligned_eq (s : FadingState) {lam₁ lam₂ X : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hX : 0 ≤ X) (hD : 0 < lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) :
    let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2
    let a := lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * X; let p₂ := lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * X
    fadingChi s a p₂ = X ∧ lam₁ * a + lam₂ * p₂ = (lam₁ * lam₂ / D) * X := by
  intro D a p₂
  have hsq : ∀ c : ℝ, 0 ≤ c → √(c ^ 2 / D ^ 2 * X) = c / D * √X := fun c hc ↦ by
    rw [← div_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine ⟨?_, by rw [show lam₁ * a + lam₂ * p₂ = lam₁ * lam₂ * D / D ^ 2 * X by
      dsimp only [a, p₂, D]; ring]; field_simp [hD.ne']⟩
  rw [fadingChi_def, show √a = lam₂ * ‖s.1.1‖ / D * √X by
      simpa [a, mul_pow] using hsq (lam₂ * ‖s.1.1‖) (by positivity),
    show √p₂ = lam₁ * ‖s.1.2‖ / D * √X by
      simpa [p₂, mul_pow] using hsq (lam₁ * ‖s.1.2‖) (by positivity),
    show lam₂ * ‖s.1.1‖ / D * √X * ‖s.1.1‖ + lam₁ * ‖s.1.2‖ / D * √X * ‖s.1.2‖ = D / D * √X by
      dsimp only [D]; ring, div_self hD.ne', one_mul, Real.sq_sqrt hX]
private lemma logb_common_split {H₁ ν b X : ℝ} (hH₁ : 0 < H₁) (hν : 0 < ν) (hb : 0 ≤ b)
    (hX : 0 ≤ X) : Real.logb 2 (1 + X / (b * H₁ + ν)) =
      Real.logb 2 (1 + (b + X / H₁) / (ν / H₁)) - Real.logb 2 (1 + b / (ν / H₁)) := by
  rw [show 1 + X / (b * H₁ + ν) = (1 + (b + X / H₁) / (ν / H₁)) / (1 + b / (ν / H₁)) by
      field_simp [hH₁.ne', hν.ne', (by positivity : b * H₁ + ν ≠ 0),
        (by positivity : 1 + b / (ν / H₁) ≠ 0)]; ring,
    Real.logb, Real.log_div (by positivity) (by positivity), sub_div, ← Real.logb, ← Real.logb]
private lemma log_one_add_div_sub {v u₁ u₂ : ℝ} (hv : 0 < v) (hu₁ : 0 < v + u₁) (hu₂ : 0 < v + u₂) :
    Real.log (1 + u₁ / v) - Real.log (1 + u₂ / v) = Real.log ((v + u₁) / (v + u₂)) := by
  rw [show 1 + u₁ / v = (v + u₁) / v by field_simp [hv.ne'],
    show 1 + u₂ / v = (v + u₂) / v by field_simp [hv.ne'],
    ← Real.log_div (div_pos hu₁ hv).ne' (div_pos hu₂ hv).ne',
    show ((v + u₁) / v) / ((v + u₂) / v) = (v + u₁) / (v + u₂) by field_simp [hv.ne', hu₂.ne']]
private lemma logb_sub_linear_le {v s₁ u₁ u₂ : ℝ} (hv : 0 < v) (hvs : 0 < v + s₁)
    (hu₁ : 0 < v + u₁) (hu₂ : 0 < v + u₂) (hprod : (u₁ - u₂) * (s₁ - u₂) ≤ 0) :
    Real.logb 2 (1 + u₁ / v) - u₁ / ((v + s₁) * Real.log 2) ≤
      Real.logb 2 (1 + u₂ / v) - u₂ / ((v + s₁) * Real.log 2) := by
  have hlog : Real.log (1 + u₁ / v) - Real.log (1 + u₂ / v) ≤ (u₁ - u₂) / (v + u₂) := by
    rw [log_one_add_div_sub hv hu₁ hu₂, show (u₁ - u₂) / (v + u₂) = (v + u₁) / (v + u₂) - 1 by
      field_simp [hu₂.ne']; ring]; exact Real.log_le_sub_one_of_pos (div_pos hu₁ hu₂)
  have hneg : (u₁ - u₂) / (v + u₂) - (u₁ - u₂) / (v + s₁) ≤ 0 :=
    (show (u₁ - u₂) / (v + u₂) - (u₁ - u₂) / (v + s₁) = (u₁ - u₂) * (s₁ - u₂) /
        ((v + u₂) * (v + s₁)) by field_simp [hu₂.ne', hvs.ne']; ring) ▸
      div_nonpos_of_nonpos_of_nonneg hprod (by positivity)
  simpa [Real.logb, sub_div, div_div] using div_le_div_of_nonneg_right
    (show Real.log (1 + u₁ / v) - u₁ / (v + s₁) ≤ Real.log (1 + u₂ / v) - u₂ / (v + s₁) by
      linarith [sub_div u₁ u₂ (v + s₁)]) (Real.log_pos one_lt_two).le
private lemma logb_sub_linear_le_max {v s₁ u : ℝ} (hv : 0 < v) (hvs : 0 < v + s₁) (hu : 0 ≤ u) :
    Real.logb 2 (1 + u / v) - u / ((v + s₁) * Real.log 2) ≤
      Real.logb 2 (1 + max 0 s₁ / v) - max 0 s₁ / ((v + s₁) * Real.log 2) := by
  refine logb_sub_linear_le hv hvs (by linarith) (add_pos_of_pos_of_nonneg hv (le_max_left 0 s₁)) ?_
  rcases le_total s₁ 0 with h | h
  · rw [max_eq_left h]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · rw [max_eq_right h, sub_self, mul_zero]
private lemma s2_quad_and_lb {νh μg γ₁ lam₁ : ℝ} (hμg : νh < μg) (hγ₁ : 0 ≤ γ₁)
    (hlam₁ : 0 < lam₁) :
    let s₂ := (1 / 2) * (√((μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2))) - (μg + νh))
    (νh + s₂) * (μg + s₂) = γ₁ * (μg - νh) / (lam₁ * Real.log 2) ∧ 0 ≤ νh + s₂ := by
  intro s₂; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : (μg - νh) ^ 2 ≤ (μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2)) := by
    have : 0 ≤ 4 * γ₁ / (lam₁ * Real.log 2) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hμg.le) this]
  have hsq : (2 * s₂ + (μg + νh)) ^ 2 = (μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2)) := by
    rw [show 2 * s₂ + (μg + νh) = √((μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2))) by
      dsimp only [s₂]; ring, Real.sq_sqrt (le_trans (sq_nonneg _) hle)]
  have hsqrt := le_of_eq_of_le (Real.sqrt_sq (by linarith : 0 ≤ μg - νh)).symm
    (Real.sqrt_le_sqrt hle)
  refine ⟨by rw [show (νh + s₂) * (μg + s₂) = ((2 * s₂ + (μg + νh)) ^ 2 - (μg - νh) ^ 2) / 4 by
    ring, hsq]; ring, by dsimp only [s₂]; linarith⟩
private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hpos x (interior_subset hx)) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
private lemma hasDerivAt_twoLog {νh μg a b c u : ℝ} (hνh : 0 < νh) (hμg : 0 < μg)
    (hνu : 0 < νh + u) (hμu : 0 < μg + u) : HasDerivAt (twoLog νh μg a b c)
      ((a * (μg + u) - b * (νh + u) - c * (νh + u) * (μg + u)) /
        (Real.log 2 * (νh + u) * (μg + u))) u := by
  have hd : ∀ {v : ℝ}, 0 < v → 0 < v + u →
      HasDerivAt (fun x ↦ Real.logb 2 (1 + x / v)) (1 / (Real.log 2 * (v + u))) u := by
    intro v hv hvu; have heq : 1 + u / v = (v + u) / v := by field_simp [hv.ne']
    refine ((((by simpa using ((hasDerivAt_id u).div_const v).const_add 1 :
      HasDerivAt (fun x ↦ 1 + x / v) (1 / v) u).log
      (heq ▸ (div_pos hvu hv).ne')).div_const (Real.log 2)).congr_deriv ?_)
    rw [heq]; field_simp [hv.ne', hvu.ne', (Real.log_pos one_lt_two).ne']
  refine ((((hd hνh hνu).const_mul a).sub ((hd hμg hμu).const_mul b)).sub
    (by simpa using (hasDerivAt_id u).const_mul (c / Real.log 2))).congr_deriv ?_
  field_simp [(Real.log_pos one_lt_two).ne', hνu.ne', hμu.ne']
private lemma twoLog_mono {νh μg a b c r x₁ x₂ : ℝ} (hνh : 0 < νh) (hμg : 0 < μg) (hab : a ≤ b)
    (hc : 0 ≤ c) (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ r)
    (hQr : 0 ≤ a * (μg + r) - b * (νh + r) - c * (νh + r) * (μg + r)) :
    twoLog νh μg a b c x₁ ≤ twoLog νh μg a b c x₂ := by
  refine le_of_hasDerivAt_nonneg hx₁₂
    (fun x hx ↦ hasDerivAt_twoLog hνh hμg (by linarith [hx.1]) (by linarith [hx.1])) fun x hx ↦
    div_nonneg ?_ (mul_pos (mul_pos (Real.log_pos one_lt_two) (by linarith [hx.1]))
      (by linarith [hx.1])).le
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hx.2] : νh + x ≤ νh + r)
    (by linarith [hx.2] : μg + x ≤ μg + r) (by linarith [hx.1]) (by linarith [hx.1])) hc
  nlinarith [hx.2, hm]
private lemma twoLog_anti {νh μg a b c r x₁ x₂ : ℝ} (hνh : 0 < νh) (hμg : 0 < μg) (hab : a ≤ b)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hx₁ : r ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (hQr : a * (μg + r) - b * (νh + r) - c * (νh + r) * (μg + r) ≤ 0) :
    twoLog νh μg a b c x₂ ≤ twoLog νh μg a b c x₁ := by
  refine neg_le_neg_iff.mp (le_of_hasDerivAt_nonneg (f := -twoLog νh μg a b c) hx₁₂
    (fun x hx ↦ (hasDerivAt_twoLog hνh hμg (by linarith [hx.1]) (by linarith [hx.1])).neg)
    fun x hx ↦ neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ?_
      (mul_pos (mul_pos (Real.log_pos one_lt_two) (by linarith [hx.1])) (by linarith [hx.1])).le))
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hx.1] : νh + r ≤ νh + x)
    (by linarith [hx.1] : μg + r ≤ μg + x) (by linarith) (by linarith [hx.1])) hc
  nlinarith [hx.1, hm]
private lemma secrecy_sub_linear_le_max {νh μg γ₁ lam₁ u : ℝ} (hνh : 0 < νh) (hμg : νh < μg)
    (hγ₁ : 0 ≤ γ₁) (hlam₁ : 0 < lam₁) (hu : 0 ≤ u) :
    let s₂ := (1 / 2) * (√((μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2))) - (μg + νh))
    let uStar := max 0 s₂
    γ₁ * (Real.logb 2 (1 + u / νh) - Real.logb 2 (1 + u / μg)) - lam₁ * u ≤
      γ₁ * (Real.logb 2 (1 + uStar / νh) - Real.logb 2 (1 + uStar / μg)) - lam₁ * uStar := by
  intro s₂ uStar; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hs₂_q, hs₂_lb⟩ := s2_quad_and_lb hμg hγ₁ hlam₁; have hs₂_lb' : 0 ≤ νh + s₂ := hs₂_lb
  have hrew : ∀ x, γ₁ * (Real.logb 2 (1 + x / νh) - Real.logb 2 (1 + x / μg)) - lam₁ * x =
      twoLog νh μg γ₁ γ₁ (lam₁ * Real.log 2) x := fun x ↦ by
    dsimp only [twoLog]; rw [mul_div_cancel_right₀ _ hlog2.ne']; ring
  have hQ : γ₁ * (μg + s₂) - γ₁ * (νh + s₂) - lam₁ * Real.log 2 * (νh + s₂) * (μg + s₂) = 0 := by
    have : (lam₁ * Real.log 2) * ((νh + s₂) * (μg + s₂)) = γ₁ * (μg - νh) := by
      rw [hs₂_q, mul_div_cancel₀ _ (by positivity)]
    linarith
  rw [hrew u, hrew uStar]; rcases le_total u uStar with hle | hge
  · by_cases hs₂ : 0 ≤ s₂
    · exact twoLog_mono hνh (hνh.trans hμg) le_rfl (by positivity) hu hle
        (max_eq_right hs₂).le hQ.ge
    · rw [show uStar = 0 from max_eq_left (le_of_not_ge hs₂)] at hle ⊢; rw [le_antisymm hle hu]
  · refine twoLog_anti hνh (hνh.trans hμg) le_rfl (by positivity) (le_max_left 0 s₂) le_rfl hge ?_
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [le_max_right 0 s₂] :
      νh + s₂ ≤ νh + uStar) (by linarith [le_max_right 0 s₂] : μg + s₂ ≤ μg + uStar)
      (by linarith [hs₂_lb', hμg]) (by linarith [le_max_left 0 s₂]))
      (by positivity : 0 ≤ lam₁ * Real.log 2)
    nlinarith [hm]
private lemma fadingPhiEff_pos_and_root {s : FadingState} {ν μ γ₁ lam₁ lam₂ : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hg₁ : 0 < ‖s.2.1‖ ^ 2) (hν : 0 < ν) (hμ : 0 < μ)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hcond : fadingBranchCond s ν μ γ₁ lam₁ lam₂) :
    let νh := ν / ‖s.1.1‖ ^ 2; let μg := μ / ‖s.2.1‖ ^ 2
    let ω := fadingOmega s lam₁ lam₂; let φ := fadingPhiEff s ν μ γ₁ lam₁ lam₂
    0 < φ ∧ γ₁ * (μg - νh) - (μg + φ) - ω * (νh + φ) * (μg + φ) = 0 := by
  intro νh μg ω φ; have hh₁ := norm_sq_h1_pos_of_mem_fadingFavSet hs hν hμ
  have hνh : 0 < νh := div_pos hν hh₁; have hμg : 0 < μg := div_pos hμ hg₁
  have hQ0 : 0 < γ₁ * (μg - νh) - μg - ω * νh * μg := by
    rw [fadingBranchCond_def, show (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) /
        (μ * ν) = (γ₁ * (μg - νh) - μg) / (μg * νh) by
      dsimp only [νh, μg]; field_simp [sq_pos_iff.mp hh₁, sq_pos_iff.mp hg₁, hν.ne', hμ.ne'],
      lt_div_iff₀ (mul_pos hμg hνh)] at hcond
    linarith [show fadingOmega s lam₁ lam₂ * (μg * νh) = ω * νh * μg by dsimp only [ω]; ring]
  by_cases hh₂ : ‖s.1.2‖ ^ 2 = 0
  · have hω0 : ω = 0 := by simp [ω, fadingOmega_def, hh₂]
    rw [show φ = γ₁ * (μg - νh) - μg by simp [φ, fadingPhiEff_def, hh₂, νh, μg], hω0]
    exact ⟨by linarith [hω0 ▸ hQ0], by ring⟩
  · have hω_pos : 0 < ω := by
      have : 0 < ‖s.1.2‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hh₂)
      dsimp only [ω]; rw [fadingOmega_def]; have := Real.log_pos one_lt_two; positivity
    let B := μg + νh + 1 / ω; let C := μg * νh - (γ₁ * (μg - νh) - μg) / ω
    have hC_neg : C < 0 := sub_lt_zero.mpr ((lt_div_iff₀ hω_pos).mpr (by linarith))
    have hsqrt_gt : B < √(B ^ 2 - 4 * C) := lt_of_eq_of_lt
      (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ B)).symm
      (Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith))
    have hφ_val : φ = -(1 / 2) * B + (1 / 2) * √(B ^ 2 - 4 * C) := by
      rw [show φ = fadingPhi s ν μ γ₁ lam₁ lam₂ from fadingPhiEff_of_ne_zero hh₂ _ _ _ _ _,
        fadingPhi_def]
    have hsq : (2 * φ + B) ^ 2 = B ^ 2 - 4 * C := by
      rw [show 2 * φ + B = √(B ^ 2 - 4 * C) by linarith, Real.sq_sqrt (by nlinarith)]
    rw [show γ₁ * (μg - νh) - (μg + φ) - ω * (νh + φ) * (μg + φ) = -ω * (φ ^ 2 + B * φ + C) by
      dsimp only [B, C]; field_simp [hω_pos.ne']; ring]
    exact ⟨by linarith, by nlinarith⟩
private lemma fav_aux {s : FadingState} {ν μ lam₁ lam₂ : ℝ} (hs : s ∈ fadingFavSet ν μ)
    (hν : 0 < ν) (hμ : 0 < μ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2
    let νh := ν / ‖s.1.1‖ ^ 2; let s₁h := fadingS1 s ν lam₁ lam₂ / ‖s.1.1‖ ^ 2
    0 < ‖s.1.1‖ ^ 2 ∧ 0 < D ∧ 0 < νh + s₁h ∧
      νh + s₁h = D / (lam₁ * lam₂ * ‖s.1.1‖ ^ 2 * Real.log 2) ∧
      lam₁ * Real.log 2 - 1 / (νh + s₁h) = fadingOmega s lam₁ lam₂ ∧
      ∀ φ, max 0 (fadingS1 s ν lam₁ lam₂ - ‖s.1.1‖ ^ 2 * φ) / ‖s.1.1‖ ^ 2 = max 0 (s₁h - φ) := by
  intro D νh s₁h; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh₁ := norm_sq_h1_pos_of_mem_fadingFavSet hs hν hμ
  have hD : 0 < D := by dsimp only [D]; positivity
  have hνs₁ : νh + s₁h = D / (lam₁ * lam₂ * ‖s.1.1‖ ^ 2 * Real.log 2) := by
    dsimp only [νh, s₁h, D]; rw [fadingS1_def]
    field_simp [sq_pos_iff.mp hh₁, hlam₁.ne', hlam₂.ne', hlog2.ne']; ring
  refine ⟨hh₁, hD, by rw [hνs₁]; positivity, hνs₁, by
      rw [hνs₁]; dsimp only [D]; rw [fadingOmega_def]
      field_simp [hD.ne', hlam₁.ne', hlam₂.ne', sq_pos_iff.mp hh₁, hlog2.ne']; ring, fun φ ↦ ?_⟩
  rw [show fadingS1 s ν lam₁ lam₂ - ‖s.1.1‖ ^ 2 * φ = ‖s.1.1‖ ^ 2 * (s₁h - φ) by
    dsimp only [s₁h]; rw [mul_sub, mul_div_cancel₀ _ hh₁.ne']]
  rcases le_total 0 (s₁h - φ) with h | h
  · rw [max_eq_right (mul_nonneg hh₁.le h), max_eq_right h, mul_div_cancel_left₀ _ hh₁.ne']
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh₁.le h), max_eq_left h, zero_div]
private lemma fav_lag_decomp {s : FadingState} {ν μ γ₁ lam₁ lam₂ a b p₂ : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hb : 0 ≤ b) :
    let V := (ν / ‖s.1.1‖ ^ 2 + fadingS1 s ν lam₁ lam₂ / ‖s.1.1‖ ^ 2) * Real.log 2
    fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s a b p₂ =
      favG1 ν lam₁ lam₂ s (b + fadingChi s a p₂ / ‖s.1.1‖ ^ 2) + favDiffG ν μ γ₁ lam₁ lam₂ s b +
        ((fadingChi s a p₂ / ‖s.1.1‖ ^ 2) / V - (lam₁ * a + lam₂ * p₂)) := by
  intro V; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hh₁, _, hνs₁_pos, _, hc_ω, _⟩ := fav_aux hs hν hμ hlam₁ hlam₂
  have hsub : b / V + (fadingOmega s lam₁ lam₂ / Real.log 2) * b = lam₁ * b := by
    dsimp only [V]; rw [← hc_ω]; field_simp [hlog2.ne', hνs₁_pos.ne']; ring
  rw [fadingStateLagrangian_def, fadingInstCommonRate_of_mem hs,
    logb_common_split hh₁ hν hb (fadingChi_nonneg s a p₂)]
  dsimp only [favG1, favDiffG, V] at hsub ⊢; linarith [add_div b (fadingChi s a p₂ / ‖s.1.1‖ ^ 2) V]
private lemma fav_lag_att {s : FadingState} {ν μ γ₁ lam₁ lam₂ X bStar : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hX : 0 ≤ X) (hbStar : 0 ≤ bStar) :
    let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2
    fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * X) bStar
        (lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * X) =
      favG1 ν lam₁ lam₂ s (bStar + X / ‖s.1.1‖ ^ 2) + favDiffG ν μ γ₁ lam₁ lam₂ s bStar := by
  intro D; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hh₁, hD, _, hνs₁, _, _⟩ := fav_aux hs hν hμ hlam₁ hlam₂
  obtain ⟨hchi, hcost⟩ := fadingChi_aligned_eq s hlam₁ hlam₂ hX hD
  rw [fav_lag_decomp hs hν hμ hlam₁ hlam₂ hbStar, hchi, hcost, hνs₁]
  have : X / ‖s.1.1‖ ^ 2 / (D / (lam₁ * lam₂ * ‖s.1.1‖ ^ 2 * Real.log 2) * Real.log 2) =
      lam₁ * lam₂ / D * X := by
    dsimp only [D]; field_simp [sq_pos_iff.mp hh₁, hD.ne', hlam₁.ne', hlam₂.ne', hlog2.ne']
  linarith
private lemma fav_not_branch_le {s : FadingState} {ν μ γ₁ lam₁ lam₂ b u : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hdiff : favDiffG ν μ γ₁ lam₁ lam₂ s b ≤ favDiffG ν μ γ₁ lam₁ lam₂ s 0) :
    let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2; let s₁ := fadingS1 s ν lam₁ lam₂
    favG1 ν lam₁ lam₂ s (b + u) + favDiffG ν μ γ₁ lam₁ lam₂ s b ≤
      fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 s₁) 0
        (lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 s₁) := by
  intro D s₁; obtain ⟨hh₁, _, hνs₁_pos, _, _, hmax_div⟩ := fav_aux hs hν hμ hlam₁ hlam₂
  rw [fav_lag_att hs hν hμ hlam₁ hlam₂ (le_max_left 0 s₁) le_rfl,
    show 0 + max 0 s₁ / ‖s.1.1‖ ^ 2 = max 0 (s₁ / ‖s.1.1‖ ^ 2) by simpa using hmax_div 0]
  exact add_le_add (logb_sub_linear_le_max (div_pos hν hh₁) hνs₁_pos (by positivity)) hdiff
private lemma max_fav_of_phi {s : FadingState} {ν μ γ₁ lam₁ lam₂ φ s₂ c₁ c₂ b u : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hφ_pos : 0 < φ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hdiff_inc : ∀ x₁ x₂, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ φ →
      favDiffG ν μ γ₁ lam₁ lam₂ s x₁ ≤ favDiffG ν μ γ₁ lam₁ lam₂ s x₂)
    (hdiff_dec : ∀ x₁ x₂, φ ≤ x₁ → x₁ ≤ x₂ →
      favDiffG ν μ γ₁ lam₁ lam₂ s x₂ ≤ favDiffG ν μ γ₁ lam₁ lam₂ s x₁)
    (hG₂_max : ∀ x, 0 ≤ x → γ₁ * fadingInstSecrecyRate ν μ s x - lam₁ * x ≤
      γ₁ * fadingInstSecrecyRate ν μ s (max 0 s₂) - lam₁ * max 0 s₂)
    (hsign : c₁ * (fadingS1 s ν lam₁ lam₂ / ‖s.1.1‖ ^ 2 - φ) = c₂ * (s₂ - φ)) :
    favG1 ν lam₁ lam₂ s (b + u) + favDiffG ν μ γ₁ lam₁ lam₂ s b ≤
      favG1 ν lam₁ lam₂ s (max 0 (min s₂ φ) + max 0 (fadingS1 s ν lam₁ lam₂ / ‖s.1.1‖ ^ 2 - φ)) +
        favDiffG ν μ γ₁ lam₁ lam₂ s (max 0 (min s₂ φ)) := by
  obtain ⟨hh₁, _, hνs₁_pos, _, hc_ω, _⟩ := fav_aux hs hν hμ hlam₁ hlam₂
  have hνh : 0 < ν / ‖s.1.1‖ ^ 2 := div_pos hν hh₁; let s₁h := fadingS1 s ν lam₁ lam₂ / ‖s.1.1‖ ^ 2
  have hsum : ∀ x, favG1 ν lam₁ lam₂ s x + favDiffG ν μ γ₁ lam₁ lam₂ s x =
      γ₁ * fadingInstSecrecyRate ν μ s x - lam₁ * x := fun x ↦ by
    dsimp only [favG1, favDiffG]; rw [← hc_ω]
    field_simp [(Real.log_pos one_lt_two).ne', hνs₁_pos.ne']; ring
  have hG₁_dec : s₁h < φ → ∀ x₁ x₂, φ ≤ x₁ → x₁ ≤ x₂ →
      favG1 ν lam₁ lam₂ s x₂ ≤ favG1 ν lam₁ lam₂ s x₁ := fun hlt x₁ x₂ hx₁ hx₁₂ ↦
    logb_sub_linear_le hνh hνs₁_pos (by linarith) (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  rcases le_or_gt φ s₁h with hφ_le | hφ_gt
  · have hle : φ ≤ s₂ := by
      linarith [nonneg_of_mul_nonneg_right (hsign ▸ mul_nonneg hc₁.le (by linarith)) hc₂]
    rw [min_eq_right hle, max_eq_right hφ_pos.le, max_eq_right (by linarith : 0 ≤ s₁h - φ),
      add_sub_cancel]
    have hG₁_le : favG1 ν lam₁ lam₂ s (b + u) ≤ favG1 ν lam₁ lam₂ s s₁h :=
      max_eq_right (hφ_pos.le.trans hφ_le) ▸ logb_sub_linear_le_max hνh hνs₁_pos (by positivity)
    rcases le_or_gt b φ with h | h <;>
      [linarith [hdiff_inc b φ hb h le_rfl]; linarith [hdiff_dec φ b le_rfl h.le]]
  · have hlt : s₂ < φ := by
      linarith [neg_of_mul_neg_right (hsign ▸ mul_neg_of_pos_of_neg hc₁ (by linarith)) hc₂.le]
    rw [min_eq_left hlt.le, max_eq_left (by linarith : s₁h - φ ≤ 0), add_zero, hsum (max 0 s₂)]
    rcases le_or_gt b φ with hb_le | hb_gt
    · let b' := min (b + u) φ; have hb'_ge : b ≤ b' := le_min (le_add_of_nonneg_right hu) hb_le
      have hG₁_le : favG1 ν lam₁ lam₂ s (b + u) ≤ favG1 ν lam₁ lam₂ s b' := by
        rcases le_or_gt (b + u) φ with h | h
        · simp [b', min_eq_left h]
        · rw [show b' = φ from min_eq_right h.le]; exact hG₁_dec hφ_gt φ (b + u) le_rfl h.le
      linarith [hdiff_inc b b' hb hb'_ge (min_le_right _ _), hG₂_max b' (hb.trans hb'_ge), hsum b']
    · linarith [hG₁_dec hφ_gt b (b + u) hb_gt.le (le_add_of_nonneg_right hu), hG₂_max b hb, hsum b]

/-! ### Global Per-State Lagrangian and Ergodic Weighted Sum-Rate Optimality -/

private lemma stateLagrangian_not_mem (s : FadingState) {ν μ γ₁ lam₁ lam₂ : ℝ} (hν : 0 < ν)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hs : s ∉ fadingFavSet ν μ) {a b p₂ : ℝ}
    (ha : 0 ≤ a) (hp₂ : 0 ≤ p₂) (hb0 : b = 0) :
    fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s a b p₂ ≤
      fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).1
        (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.1 (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2; let s₁ := fadingS1 s ν lam₁ lam₂
  rw [show fadingOptAlloc s ν μ γ₁ lam₁ lam₂ = (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 s₁, 0,
      lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 s₁) by simp [fadingOptAlloc, hs, D, s₁], hb0]
  by_cases hD0 : D = 0
  · have h0 : ‖s.1.1‖ = 0 ∧ ‖s.1.2‖ = 0 := ⟨sq_eq_zero_iff.mp (by dsimp [D] at hD0; nlinarith),
      sq_eq_zero_iff.mp (by dsimp [D] at hD0; nlinarith)⟩
    rw [fadingStateLagrangian_def, fadingStateLagrangian_def, fadingInstCommonRate_of_not_mem hs,
      fadingInstCommonRate_of_not_mem hs, fadingInstSecrecyRate_of_not_mem hs, hD0]
    simp only [fadingChi_def, h0.1, h0.2]; norm_num; nlinarith
  · have hD_pos : 0 < D := lt_of_le_of_ne (by dsimp only [D]; positivity) (Ne.symm hD0)
    have hνs₁ : ν + s₁ = D / (lam₁ * lam₂ * Real.log 2) := by dsimp [s₁, D]; rw [fadingS1_def]; ring
    obtain ⟨hchi_eq, hcost_eq⟩ := fadingChi_aligned_eq s hlam₁ hlam₂ (le_max_left 0 s₁) hD_pos
    have hcost_le : fadingChi s a p₂ / ((ν + s₁) * Real.log 2) ≤ lam₁ * a + lam₂ * p₂ := by
      rw [hνs₁, show fadingChi s a p₂ / (D / (lam₁ * lam₂ * Real.log 2) * Real.log 2) =
          (lam₁ * lam₂ * fadingChi s a p₂) / D by
        field_simp [hD_pos.ne', hlam₁.ne', hlam₂.ne', hlog2.ne'], div_le_iff₀ hD_pos]
      dsimp only [D]; linarith [fadingChi_mul_le s ha hp₂ lam₁ lam₂]
    have hcost_att : lam₁ * (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 s₁) +
        lam₂ * (lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 s₁) =
        max 0 s₁ / ((ν + s₁) * Real.log 2) := by
      rw [hcost_eq, hνs₁]; dsimp only [D]; field_simp [hD_pos.ne', hlam₁.ne', hlam₂.ne', hlog2.ne']
    rw [fadingStateLagrangian_def, fadingStateLagrangian_def, fadingInstCommonRate_of_not_mem hs,
      fadingInstCommonRate_of_not_mem hs, fadingInstSecrecyRate_of_not_mem hs, hchi_eq]
    dsimp only [D] at hcost_att ⊢
    linarith [logb_sub_linear_le_max hν (by rw [hνs₁]; positivity) (fadingChi_nonneg s a p₂)]
private lemma stateLagrangian_fav_zero_g1 {s : FadingState} {ν μ γ₁ lam₁ lam₂ b u : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hg₁0 : ‖s.2.1‖ ^ 2 = 0) (hν : 0 < ν) (hμ : 0 < μ)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    favG1 ν lam₁ lam₂ s (b + u) + favDiffG ν μ γ₁ lam₁ lam₂ s b ≤
      fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).1
        (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.1 (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hh₁, _, hνs₁_pos, _, hc_ω, hmax_div⟩ := fav_aux hs hν hμ hlam₁ hlam₂
  let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2; let s₁ := fadingS1 s ν lam₁ lam₂
  let νh := ν / ‖s.1.1‖ ^ 2; let s₁h := s₁ / ‖s.1.1‖ ^ 2; let ω := fadingOmega s lam₁ lam₂
  have hνh : 0 < νh := div_pos hν hh₁; have hνs₁_ne : νh + s₁h ≠ 0 := hνs₁_pos.ne'
  have hω_nn : 0 ≤ ω := by dsimp only [ω]; rw [fadingOmega_def]; positivity
  have hr1_eq : ∀ x, fadingInstSecrecyRate ν μ s x = Real.logb 2 (1 + x / νh) := fun x ↦ by
    rw [fadingInstSecrecyRate_of_mem hs, hg₁0, show x * ‖s.1.1‖ ^ 2 / ν = x / νh by
      dsimp [νh]; field_simp [sq_pos_iff.mp hh₁, hν.ne']]; simp [Real.logb_one]
  have hdiff_eq : ∀ x, favDiffG ν μ γ₁ lam₁ lam₂ s x =
      (γ₁ - 1) * Real.logb 2 (1 + x / νh) - (ω / Real.log 2) * x := fun x ↦ by
    dsimp only [favDiffG]; rw [hr1_eq]; ring
  have hcond_iff : fadingBranchCond s ν μ γ₁ lam₁ lam₂ ↔ ω < (γ₁ - 1) / νh := by
    rw [fadingBranchCond_def, hg₁0, show (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * 0) - μ * ‖s.1.1‖ ^ 2) /
      (μ * ν) = (γ₁ - 1) / νh by dsimp [νh]; field_simp [hμ.ne', hν.ne', sq_pos_iff.mp hh₁]; ring]
  let s₂₀ := γ₁ / (lam₁ * Real.log 2) - νh
  have hG₂₀_max : 0 < γ₁ → ∀ x, 0 ≤ x → γ₁ * fadingInstSecrecyRate ν μ s x - lam₁ * x ≤
      γ₁ * fadingInstSecrecyRate ν μ s (max 0 s₂₀) - lam₁ * max 0 s₂₀ := fun hγ x hx ↦ by
    have hνs₂ : νh + s₂₀ = γ₁ / (lam₁ * Real.log 2) := by dsimp only [s₂₀]; ring
    have hrew : ∀ y, γ₁ * fadingInstSecrecyRate ν μ s y - lam₁ * y =
        γ₁ * (Real.logb 2 (1 + y / νh) - y / ((νh + s₂₀) * Real.log 2)) :=
      fun y ↦ by rw [hr1_eq, hνs₂]; field_simp [hγ.ne', hlam₁.ne', hlog2.ne']
    rw [hrew x, hrew (max 0 s₂₀)]
    exact mul_le_mul_of_nonneg_left (logb_sub_linear_le_max hνh (by rw [hνs₂]; positivity) hx) hγ.le
  by_cases hcond : fadingBranchCond s ν μ γ₁ lam₁ lam₂
  · have hω_lt := hcond_iff.mp hcond
    have hγ₁_gt1 : 1 < γ₁ := by linarith [(div_pos_iff_of_pos_right hνh).mp (hω_nn.trans_lt hω_lt)]
    by_cases hh₂ : ‖s.1.2‖ ^ 2 = 0
    · have hω0 : ω = 0 := by simp [ω, fadingOmega_def, hh₂]
      rw [show fadingOptAlloc s ν μ γ₁ lam₁ lam₂ = (0, max 0 s₂₀, 0) by
        simp [fadingOptAlloc, hs, hg₁0, hcond, hh₂, νh, s₂₀], fadingStateLagrangian_def,
        fadingInstCommonRate_of_mem hs, fadingChi_zero]
      simp only [zero_div, add_zero, Real.logb_one, zero_add, mul_zero, sub_zero]
      have hsum : favG1 ν lam₁ lam₂ s (b + u) + favDiffG ν μ γ₁ lam₁ lam₂ s (b + u) =
          γ₁ * fadingInstSecrecyRate ν μ s (b + u) - lam₁ * (b + u) := by
        dsimp only [favG1, favDiffG]; rw [← hc_ω]; field_simp [hlog2.ne', hνs₁_pos.ne']; ring
      have hdiff_le : favDiffG ν μ γ₁ lam₁ lam₂ s b ≤ favDiffG ν μ γ₁ lam₁ lam₂ s (b + u) := by
        rw [hdiff_eq, hdiff_eq, hω0]; simp only [zero_div, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (by positivity)
          (by gcongr; linarith)) (by linarith)
      linarith [hG₂₀_max (by linarith) (b + u) (by positivity)]
    · have hω_pos : 0 < ω := by
        have : 0 < ‖s.1.2‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hh₂)
        dsimp only [ω]; rw [fadingOmega_def]; positivity
      let φ₀ := (γ₁ - 1) / ω - νh
      have hφ₀_pos : 0 < φ₀ := by
        dsimp only [φ₀]; rw [sub_pos, lt_div_iff₀ hω_pos]; linarith [(lt_div_iff₀ hνh).mp hω_lt]
      have hγ_sub : γ₁ - 1 = ω * (νh + φ₀) := by dsimp only [φ₀]; field_simp [hω_pos.ne']; ring
      have hdiff_rew : ∀ x, favDiffG ν μ γ₁ lam₁ lam₂ s x =
          (γ₁ - 1) * (Real.logb 2 (1 + x / νh) - x / ((νh + φ₀) * Real.log 2)) := fun x ↦ by
        rw [hdiff_eq, hγ_sub]; field_simp [hlog2.ne', (by linarith : νh + φ₀ ≠ 0)]
      rw [show fadingOptAlloc s ν μ γ₁ lam₁ lam₂ =
          (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 (s₁ - ‖s.1.1‖ ^ 2 * φ₀), max 0 (min s₂₀ φ₀),
           lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 (s₁ - ‖s.1.1‖ ^ 2 * φ₀)) by
        simp [fadingOptAlloc, hs, hg₁0, hcond, hh₂, D, s₁, νh, s₂₀, ω, φ₀],
        fav_lag_att hs hν hμ hlam₁ hlam₂ (le_max_left _ _) (le_max_left _ _), hmax_div]
      refine max_fav_of_phi hs hν hμ hlam₁ hlam₂ hφ₀_pos (by positivity : 0 < 1 / (νh + s₁h))
        (by positivity : 0 < lam₁ * Real.log 2) hb hu
        (fun x₁ x₂ h1 h12 h2 ↦ hdiff_rew x₁ ▸ hdiff_rew x₂ ▸ mul_le_mul_of_nonneg_left
          (logb_sub_linear_le hνh (by linarith) (by linarith) (by linarith)
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) (by linarith))
        (fun x₁ x₂ h1 h12 ↦ hdiff_rew x₂ ▸ hdiff_rew x₁ ▸ mul_le_mul_of_nonneg_left
          (logb_sub_linear_le hνh (by linarith) (by linarith) (by linarith)
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))) (by linarith))
        (hG₂₀_max (by linarith)) ?_
      have h1 : (1 / (νh + s₁h)) * (s₁h - φ₀) = 1 - (1 / (νh + s₁h)) * (νh + φ₀) := by
        field_simp [hνs₁_ne]; ring
      have h2 : γ₁ = (lam₁ * Real.log 2) * (νh + s₂₀) := by
        dsimp only [s₂₀]; field_simp [hlam₁.ne', hlog2.ne']; ring
      change (1 / (νh + s₁h)) * (s₁h - φ₀) = (lam₁ * Real.log 2) * (s₂₀ - φ₀)
      rw [h1, show 1 / (νh + s₁h) = lam₁ * Real.log 2 - ω by linarith [hc_ω]]; linarith
  · rw [show fadingOptAlloc s ν μ γ₁ lam₁ lam₂ = (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 s₁, 0,
        lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 s₁) by simp [fadingOptAlloc, hs, hg₁0, hcond, D, s₁]]
    refine fav_not_branch_le hs hν hμ hlam₁ hlam₂ hb hu ?_
    rw [hdiff_eq b, hdiff_eq 0]; simp only [zero_div, add_zero, Real.logb_one, mul_zero, sub_zero]
    have hle_ω : (γ₁ - 1) / νh ≤ ω := not_lt.mp (hcond_iff.not.mp hcond)
    rcases le_or_gt (γ₁ - 1) 0 with hγ | hγ
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hγ (Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (by positivity : 0 ≤ b / νh))),
        show 0 ≤ ω / Real.log 2 * b by positivity]
    · have hlb : Real.logb 2 (1 + b / νh) ≤ (b / νh) / Real.log 2 := div_le_div_of_nonneg_right
        (by simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + b / νh)) hlog2.le
      have hmul : (γ₁ - 1) * ((b / νh) / Real.log 2) ≤ (ω / Real.log 2) * b := by
        rw [show (γ₁ - 1) * ((b / νh) / Real.log 2) = ((γ₁ - 1) / νh) * (b / Real.log 2) by ring,
          show (ω / Real.log 2) * b = ω * (b / Real.log 2) by ring]
        exact mul_le_mul_of_nonneg_right hle_ω (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hlb hγ.le]
private lemma stateLagrangian_fav_pos_g1 {s : FadingState} {ν μ γ₁ lam₁ lam₂ b u : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hg₁0 : ‖s.2.1‖ ^ 2 ≠ 0) (hν : 0 < ν) (hμ : 0 < μ)
    (hγ₁ : 0 ≤ γ₁) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    favG1 ν lam₁ lam₂ s (b + u) + favDiffG ν μ γ₁ lam₁ lam₂ s b ≤
      fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).1
        (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.1 (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hh₁, _, hνs₁_pos, _, hc_ω, hmax_div⟩ := fav_aux hs hν hμ hlam₁ hlam₂
  have hg₁_pos : 0 < ‖s.2.1‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg₁0)
  let D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2; let s₁ := fadingS1 s ν lam₁ lam₂
  let νh := ν / ‖s.1.1‖ ^ 2; let μg := μ / ‖s.2.1‖ ^ 2
  let s₁h := s₁ / ‖s.1.1‖ ^ 2; let ω := fadingOmega s lam₁ lam₂
  have hνh : 0 < νh := div_pos hν hh₁; have hμg : 0 < μg := div_pos hμ hg₁_pos
  have hνs₁_ne : νh + s₁h ≠ 0 := hνs₁_pos.ne'
  have hν_lt_μ : νh < μg := by
    dsimp only [νh, μg]; rw [div_lt_div_iff₀ hh₁ hg₁_pos]
    linarith [(mem_fadingFavSet_iff_mul_lt hν hμ).mp hs]
  have hω_nn : 0 ≤ ω := by dsimp only [ω]; rw [fadingOmega_def]; positivity
  have hdiv_ν : ∀ x, x * ‖s.1.1‖ ^ 2 / ν = x / νh := fun x ↦ by
    dsimp [νh]; field_simp [sq_pos_iff.mp hh₁, hν.ne']
  have hdiv_μ : ∀ x, x * ‖s.2.1‖ ^ 2 / μ = x / μg := fun x ↦ by
    dsimp [μg]; field_simp [sq_pos_iff.mp hg₁_pos, hμ.ne']
  have hdiff_eq : favDiffG ν μ γ₁ lam₁ lam₂ s = twoLog νh μg (γ₁ - 1) γ₁ ω := funext fun x ↦ by
    dsimp only [favDiffG, twoLog]; rw [fadingInstSecrecyRate_of_mem hs, hdiv_ν, hdiv_μ]; ring
  by_cases hcond : fadingBranchCond s ν μ γ₁ lam₁ lam₂
  · obtain ⟨hφ_pos, hQ_φ⟩ := fadingPhiEff_pos_and_root hs hg₁_pos hν hμ hlam₁ hlam₂ hcond
    let φ := fadingPhiEff s ν μ γ₁ lam₁ lam₂; let s₂ := fadingS2 s ν μ γ₁ lam₁
    have hQ_φ' : (γ₁ - 1) * (μg + φ) - γ₁ * (νh + φ) - ω * (νh + φ) * (μg + φ) = 0 := by linarith
    rw [show fadingOptAlloc s ν μ γ₁ lam₁ lam₂ =
        (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 (s₁ - ‖s.1.1‖ ^ 2 * φ), max 0 (min s₂ φ),
         lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 (s₁ - ‖s.1.1‖ ^ 2 * φ)) by
      simp [fadingOptAlloc, hs, hg₁0, hcond, D, s₁, φ, s₂],
      fav_lag_att hs hν hμ hlam₁ hlam₂ (le_max_left _ _) (le_max_left _ _), hmax_div]
    obtain ⟨hs₂_q, hs₂_lb⟩ := s2_quad_and_lb (νh := νh) (μg := μg) hν_lt_μ hγ₁ hlam₁
    have hpos2 : 0 < νh + μg + s₂ + φ := by
      dsimp only [s₂]; rw [fadingS2_def]; linarith [hs₂_lb, hμg, hφ_pos]
    refine max_fav_of_phi hs hν hμ hlam₁ hlam₂ hφ_pos
      (by positivity : 0 < (1 / (νh + s₁h)) * (μg + φ))
      (by positivity : 0 < (lam₁ * Real.log 2) * (νh + μg + s₂ + φ)) hb hu
      (fun x₁ x₂ h1 h12 h2 ↦ hdiff_eq ▸ twoLog_mono hνh hμg (by linarith) hω_nn h1 h12 h2 hQ_φ'.ge)
      (fun x₁ x₂ h1 h12 ↦ hdiff_eq ▸ twoLog_anti hνh hμg (by linarith) hω_nn hφ_pos.le h1 h12
        hQ_φ'.le)
      (fun x hx ↦ by
        rw [fadingInstSecrecyRate_of_mem hs, fadingInstSecrecyRate_of_mem hs, hdiv_ν, hdiv_ν,
          hdiv_μ, hdiv_μ]; dsimp only [s₂]; rw [fadingS2_def]
        exact secrecy_sub_linear_le_max hνh hν_lt_μ hγ₁ hlam₁ hx) ?_
    have hs₂_quad : (lam₁ * Real.log 2) * ((νh + s₂) * (μg + s₂)) = γ₁ * (μg - νh) := by
      dsimp only [s₂]; rw [fadingS2_def]; dsimp only [νh, μg] at hs₂_q ⊢
      rw [hs₂_q, mul_div_cancel₀ _ (by positivity)]
    have h1 : (1 / (νh + s₁h)) * (s₁h - φ) = 1 - (1 / (νh + s₁h)) * (νh + φ) := by
      field_simp [hνs₁_ne]; ring
    change (1 / (νh + s₁h)) * (μg + φ) * (s₁h - φ) =
      (lam₁ * Real.log 2) * (νh + μg + s₂ + φ) * (s₂ - φ)
    calc (1 / (νh + s₁h)) * (μg + φ) * (s₁h - φ)
        = (1 - (1 / (νh + s₁h)) * (νh + φ)) * (μg + φ) := by rw [← h1]; ring
      _ = (μg + φ) + ω * (νh + φ) * (μg + φ) - (lam₁ * Real.log 2) * ((νh + φ) * (μg + φ)) := by
          rw [show 1 / (νh + s₁h) = lam₁ * Real.log 2 - ω by linarith [hc_ω]]; ring
      _ = (lam₁ * Real.log 2) * ((νh + s₂) * (μg + s₂) - (νh + φ) * (μg + φ)) := by linarith
      _ = (lam₁ * Real.log 2) * (νh + μg + s₂ + φ) * (s₂ - φ) := by ring
  · rw [show fadingOptAlloc s ν μ γ₁ lam₁ lam₂ = (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 s₁, 0,
        lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 s₁) by simp [fadingOptAlloc, hs, hg₁0, hcond, D, s₁]]
    refine fav_not_branch_le hs hν hμ hlam₁ hlam₂ hb hu (hdiff_eq ▸
      twoLog_anti hνh hμg (by linarith) hω_nn le_rfl le_rfl hb ?_)
    have hcond' : (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) ≤ ω :=
      not_lt.mp hcond
    rw [show (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) =
        (γ₁ * (μg - νh) - μg) / (μg * νh) by
      dsimp [νh, μg]; field_simp [sq_pos_iff.mp hh₁, sq_pos_iff.mp hg₁_pos, hν.ne', hμ.ne'],
      div_le_iff₀ (mul_pos hμg hνh)] at hcond'
    linarith [show ω * (μg * νh) = ω * νh * μg by ring]

/-- **Global per-state Lagrangian optimality**: for every fading state `s` (including
$\|g_1\|^2 = 0$), all `0 < ν, 0 < μ, 0 < lam₁, 0 < lam₂`, `0 ≤ γ₁`, and any `0 ≤ a, 0 ≤ b, 0 ≤ p₂`
with `b = 0` on `(fadingFavSet ν μ)ᶜ`, `fadingOptAlloc s ν μ γ₁ lam₁ lam₂` maximizes
`fadingStateLagrangian`. -/
theorem fadingOptAlloc_maximizes_stateLagrangian (s : FadingState)
    {ν μ γ₁ lam₁ lam₂ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (hγ₁ : 0 ≤ γ₁) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) {a b p₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp₂ : 0 ≤ p₂)
    (hb0 : s ∉ fadingFavSet ν μ → b = 0) :
    fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s a b p₂ ≤
      fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).1
        (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.1 (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.2 := by
  by_cases hs : s ∈ fadingFavSet ν μ
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨hh₁, hD, _, hνs₁, _, _⟩ := fav_aux hs hν hμ hlam₁ hlam₂
    have hLag_le : fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s a b p₂ ≤
        favG1 ν lam₁ lam₂ s (b + fadingChi s a p₂ / ‖s.1.1‖ ^ 2) +
          favDiffG ν μ γ₁ lam₁ lam₂ s b := by
      rw [fav_lag_decomp hs hν hμ hlam₁ hlam₂ hb, hνs₁]
      have hcost : fadingChi s a p₂ / ‖s.1.1‖ ^ 2 /
          ((lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) /
            (lam₁ * lam₂ * ‖s.1.1‖ ^ 2 * Real.log 2) * Real.log 2) ≤ lam₁ * a + lam₂ * p₂ := by
        rw [show fadingChi s a p₂ / ‖s.1.1‖ ^ 2 /
            ((lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) /
              (lam₁ * lam₂ * ‖s.1.1‖ ^ 2 * Real.log 2) * Real.log 2) =
            (lam₁ * lam₂ * fadingChi s a p₂) / (lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2) by
          field_simp [sq_pos_iff.mp hh₁, hD.ne', hlam₁.ne', hlam₂.ne', hlog2.ne'], div_le_iff₀ hD]
        linarith [fadingChi_mul_le s ha hp₂ lam₁ lam₂]
      linarith
    by_cases hg₁0 : ‖s.2.1‖ ^ 2 = 0
    · exact hLag_le.trans (stateLagrangian_fav_zero_g1 hs hg₁0 hν hμ hlam₁ hlam₂ hb
        (div_nonneg (fadingChi_nonneg s a p₂) hh₁.le))
    · exact hLag_le.trans (stateLagrangian_fav_pos_g1 hs hg₁0 hν hμ hγ₁ hlam₁ hlam₂ hb
        (div_nonneg (fadingChi_nonneg s a p₂) hh₁.le))
  · exact stateLagrangian_not_mem s hν hlam₁ hlam₂ hs ha hp₂ (hb0 hs)

/-- **Global ergodic weighted sum-rate optimality**: for any fading state measure `μState`, if
`pOpt` belongs to `fadingPowerSet μState ν μ P₁ P₂` and satisfies both average power constraints
with equality, then its achieved rate pair `(R₀⋆, R₁⋆)` belongs to `fadingSecrecyCapacityRegion`
and maximizes $R_0 + \gamma_1 R_1$ over `fadingSecrecyCapacityRegion μState ν μ P₁ P₂`. -/
theorem fadingOptAlloc_maximizes_weightedSumRate (μState : Measure FadingState)
    {ν μ γ₁ lam₁ lam₂ P₁ P₂ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (hγ₁ : 0 ≤ γ₁)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hpOpt : (fun s ↦ fadingOptAlloc s ν μ γ₁ lam₁ lam₂) ∈ fadingPowerSet μState ν μ P₁ P₂)
    (hP₁_eq : (∫ s, ((fadingOptAlloc s ν μ γ₁ lam₁ lam₂).1 +
      (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.1) ∂μState) = P₁)
    (hP₂_eq : (∫ s, (fadingOptAlloc s ν μ γ₁ lam₁ lam₂).2.2 ∂μState) = P₂) :
    let pOpt := fun s ↦ fadingOptAlloc s ν μ γ₁ lam₁ lam₂
    let R₀Star := ∫ s, fadingInstCommonRate ν μ s (pOpt s).1 (pOpt s).2.1 (pOpt s).2.2 ∂μState
    let R₁Star := ∫ s, fadingInstSecrecyRate ν μ s (pOpt s).2.1 ∂μState
    (R₀Star, R₁Star) ∈ fadingSecrecyCapacityRegion μState ν μ P₁ P₂ ∧
      ∀ R ∈ fadingSecrecyCapacityRegion μState ν μ P₁ P₂,
        R.1 + γ₁ * R.2 ≤ R₀Star + γ₁ * R₁Star := by
  intro pOpt R₀Star R₁Star
  obtain ⟨hR₁_nn, hR₀_nn⟩ := integral_fadingRates_nonneg μState hν hμ hpOpt
  refine ⟨(mem_fadingSecrecyCapacityRegion_iff _ _ _ _ _ _).mpr
    ⟨hR₀_nn, hR₁_nn, pOpt, hpOpt, le_rfl, le_rfl⟩, ?_⟩
  rintro ⟨R₀, R₁⟩ hR
  rcases (mem_fadingSecrecyCapacityRegion_iff _ _ _ _ _ _).mp hR with ⟨_, _, p, hp, hR₁_le, hR₀_le⟩
  rcases (mem_fadingPowerSet_iff _ _ _ _ _ _).mp hp with
    ⟨hnn, hb0, ha_i, hb_i, hp2_i, hr1_i, hr0_i, hpow1, hpow2⟩
  rcases (mem_fadingPowerSet_iff _ _ _ _ _ _).mp hpOpt with
    ⟨_, _, haO_i, hbO_i, hp2O_i, hr1O_i, hr0O_i, _, _⟩
  have hLag_int : ∀ {q : FadingState → ℝ × ℝ × ℝ},
      Integrable (fun s ↦ (q s).1) μState → Integrable (fun s ↦ (q s).2.1) μState →
      Integrable (fun s ↦ (q s).2.2) μState →
      Integrable (fun s ↦ fadingInstSecrecyRate ν μ s (q s).2.1) μState →
      Integrable (fun s ↦ fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2) μState →
      Integrable (fun s ↦
        fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s (q s).1 (q s).2.1 (q s).2.2) μState ∧
      (∫ s, fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s (q s).1 (q s).2.1 (q s).2.2 ∂μState) =
        (∫ s, fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2 ∂μState) +
          γ₁ * (∫ s, fadingInstSecrecyRate ν μ s (q s).2.1 ∂μState) -
          lam₁ * (∫ s, ((q s).1 + (q s).2.1) ∂μState) - lam₂ * (∫ s, (q s).2.2 ∂μState) := by
    intro q ha hb hp2 hr1 hr0
    have hA := hr0.add (hr1.const_mul γ₁); have hB := (ha.add hb).const_mul lam₁
    refine ⟨(hA.sub hB).sub (hp2.const_mul lam₂), ?_⟩
    have h1 := integral_sub (hA.sub hB) (hp2.const_mul lam₂)
    have h2 := integral_sub hA hB; have h3 := integral_add hr0 (hr1.const_mul γ₁)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at h1 h2 h3
    simp only [fadingStateLagrangian_def]; linarith
  obtain ⟨hLag_i, hexp⟩ := hLag_int ha_i hb_i hp2_i hr1_i hr0_i
  obtain ⟨hLagO_i, hexpO⟩ := hLag_int haO_i hbO_i hp2O_i hr1O_i hr0O_i
  have hint_le := integral_mono hLag_i hLagO_i fun s ↦
    fadingOptAlloc_maximizes_stateLagrangian s hν hμ hγ₁ hlam₁ hlam₂
      (hnn s).1 (hnn s).2.1 (hnn s).2.2 (hb0 s)
  dsimp only [pOpt, R₀Star, R₁Star] at hR₁_le hR₀_le hint_le hexpO ⊢; rw [hP₁_eq, hP₂_eq] at hexpO
  linarith [mul_le_mul_of_nonneg_left hpow1 hlam₁.le,
    mul_le_mul_of_nonneg_left hpow2 hlam₂.le, mul_le_mul_of_nonneg_left hR₁_le hγ₁]

/-! ### Source Discrepancy Counterexample and Concrete Non-Vacuity Witness -/

/-- **Strict suboptimality counterexample to the literal scaling**: at fading state
`s = ((2, 2), (1, 0))` with $\nu = \mu = \gamma_1 = 4$ and $\lambda_1 = \lambda_2 = (\ln 2)^{-1}$,
`fadingOptAlloc` achieves a strictly larger state Lagrangian value than `fadingOptAllocPaper`. -/
theorem fadingOptAllocPaper_suboptimal_counterexample :
    let s : FadingState := (((2 : ℂ), (2 : ℂ)), ((1 : ℂ), (0 : ℂ)))
    let ν : ℝ := 4; let μ : ℝ := 4; let γ₁ : ℝ := 4
    let lam₁ : ℝ := 1 / Real.log 2; let lam₂ : ℝ := 1 / Real.log 2
    let pPaper := fadingOptAllocPaper s ν μ γ₁ lam₁ lam₂
    let pOpt := fadingOptAlloc s ν μ γ₁ lam₁ lam₂
    0 < ν ∧ 0 < μ ∧ 0 ≤ γ₁ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧
      ‖s.1.1‖ ^ 2 = 4 ∧ ‖s.1.2‖ ^ 2 = 4 ∧ ‖s.2.1‖ ^ 2 = 1 ∧
      s ∈ fadingFavSet ν μ ∧ fadingBranchCond s ν μ γ₁ lam₁ lam₂ ∧
      fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s pPaper.1 pPaper.2.1 pPaper.2.2 <
        fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s pOpt.1 pOpt.2.1 pOpt.2.2 := by
  intro s ν μ γ₁ lam₁ lam₂ pPaper pOpt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlam₁ : 0 < lam₁ := div_pos one_pos hlog2
  have hh₁ : ‖s.1.1‖ ^ 2 = 4 := by dsimp [s]; norm_num
  have hg₁ : ‖s.2.1‖ ^ 2 = 1 := by dsimp [s]; norm_num
  have hs_mem : s ∈ fadingFavSet ν μ := by
    rw [mem_fadingFavSet_iff, hh₁, hg₁]; dsimp [ν, μ]; norm_num
  have hω_val : fadingOmega s lam₁ lam₂ = 1 / 2 := by
    rw [fadingOmega_def, hh₁]; dsimp [lam₁, lam₂]; field_simp [hlog2.ne']; ring
  have hcond : fadingBranchCond s ν μ γ₁ lam₁ lam₂ := by
    rw [fadingBranchCond_def, hω_val, hh₁, hg₁]; dsimp [ν, μ, γ₁]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hlam₁, hlam₁, hh₁, hh₁, hg₁, hs_mem, hcond, ?_⟩
  have hs₁_val : fadingS1 s ν lam₁ lam₂ = 4 := by
    rw [fadingS1_def, hh₁]; dsimp [ν, lam₁, lam₂]; field_simp [hlog2.ne']; ring
  have hφ_val : fadingPhi s ν μ γ₁ lam₁ lam₂ = (√97 - 7) / 2 := by
    rw [fadingPhi_def, hω_val, hh₁, hg₁]; dsimp [ν, μ, γ₁]; norm_num; ring
  have hs₂P_val : fadingS2Paper s ν μ γ₁ lam₁ = (√33 - 5) / 2 := by
    rw [fadingS2Paper_def, hh₁, hg₁]; dsimp [ν, μ, γ₁, lam₁]
    rw [show 2 * (4 : ℝ) / (1 / Real.log 2 * Real.log 2) = 8 by field_simp [hlog2.ne']; ring]
    norm_num; ring
  have hsqL : ∀ {a b : ℝ}, 0 ≤ a → a ^ 2 < b → a < √b := fun ha h ↦
    Real.sqrt_sq ha ▸ Real.sqrt_lt_sqrt (sq_nonneg _) h
  have hsqR : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a < b ^ 2 → √a < b := fun ha hb h ↦
    Real.sqrt_sq hb ▸ Real.sqrt_lt_sqrt ha h
  have h97 : (9 : ℝ) < √97 ∧ √97 < 10 := ⟨hsqL (by norm_num) (by norm_num),
    hsqR (by norm_num) (by norm_num) (by norm_num)⟩
  have h33 : (5 : ℝ) < √33 ∧ √33 < 7 := ⟨hsqL (by norm_num) (by norm_num),
    hsqR (by norm_num) (by norm_num) (by norm_num)⟩
  let aP : ℝ := (15 - √97) / 32; let bP : ℝ := (√33 - 5) / 2; let yP : ℝ := bP + (15 - √97) / 8
  have hpPaper_eq : pPaper = (aP, bP, aP) := by
    dsimp only [pPaper, fadingOptAllocPaper, aP, bP]
    simp only [hs_mem, hcond, ↓reduceIte, hs₁_val, hφ_val, hs₂P_val]; rw [hh₁]
    rw [show max (0 : ℝ) (4 - (√97 - 7) / 2) = (15 - √97) / 2 by
      rw [max_eq_right (by linarith)]; ring, min_eq_left (by linarith), max_eq_right (by linarith)]
    dsimp only [lam₁, lam₂]; refine Prod.ext ?_ (Prod.ext rfl ?_) <;> (field_simp [hlog2.ne']; ring)
  have hyP_gt_one : 1 < yP := by
    have h104 : 104 * √33 < 600 := by
      have : √(104 ^ 2 * 33) < (600 : ℝ) := hsqR (by norm_num) (by norm_num) (by norm_num)
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at this
    have hsq : (97 : ℝ) < (4 * √33 - 13) ^ 2 := by
      have : (4 * √33 - 13) ^ 2 = 16 * (√33 ^ 2) + 169 - 104 * √33 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]; linarith
    have := hsqR (by norm_num) (by linarith) hsq; dsimp only [yP, bP]; linarith
  have hLagP_eq : fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s aP bP aP =
      favG1 ν lam₁ lam₂ s yP + favDiffG ν μ γ₁ lam₁ lam₂ s bP := by
    have h := fav_lag_att (γ₁ := γ₁) hs_mem (by norm_num : (0 : ℝ) < ν) (by norm_num : (0 : ℝ) < μ)
      hlam₁ (show 0 < lam₂ from hlam₁) (X := (15 - √97) / 2) (bStar := bP)
      (by linarith) (by dsimp [bP]; linarith)
    convert h using 2 <;> [skip; skip; skip]
    · dsimp only [aP, lam₁, lam₂]; rw [hh₁]; field_simp [hlog2.ne']; ring
    · dsimp only [aP, lam₁, lam₂]; rw [hh₁]; field_simp [hlog2.ne']; ring
    · dsimp only [yP, bP]; rw [hh₁]; ring
  have hLag1_eq : fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s 0 1 0 =
      favG1 ν lam₁ lam₂ s 1 + favDiffG ν μ γ₁ lam₁ lam₂ s 1 := by
    simpa only [mul_zero, zero_div, add_zero] using fav_lag_att (γ₁ := γ₁) hs_mem
      (by norm_num : (0 : ℝ) < ν) (by norm_num : (0 : ℝ) < μ) hlam₁
      (show 0 < lam₂ from hlam₁) (X := 0) (bStar := 1) le_rfl zero_le_one
  have hlt1 : fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s pPaper.1 pPaper.2.1 pPaper.2.2 <
      fadingStateLagrangian ν μ γ₁ lam₁ lam₂ s 0 1 0 := by
    rw [hpPaper_eq, hLagP_eq, hLag1_eq]
    have h1 : favG1 ν lam₁ lam₂ s yP < favG1 ν lam₁ lam₂ s 1 := by
      dsimp only [favG1]; rw [hh₁, hs₁_val]; dsimp only [ν]; rw [show (4 : ℝ) / 4 = 1 by norm_num]
      have hlog : Real.log (1 + yP / 1) - Real.log (1 + 1 / 1) < (yP - 1) / (1 + 1) := by
        rw [log_one_add_div_sub one_pos (by linarith) (by norm_num),
          show (yP - 1) / (1 + 1) = (1 + yP) / (1 + 1) - 1 by ring]
        exact Real.log_lt_sub_one_of_pos (by linarith)
          (by rw [ne_eq, div_eq_one_iff_eq (by norm_num)]; linarith)
      simpa only [Real.logb, sub_div, div_div] using div_lt_div_of_pos_right
        (show Real.log (1 + yP / 1) - yP / (1 + 1) < Real.log (1 + 1 / 1) - 1 / (1 + 1) by
          linarith [sub_div yP 1 (1 + 1)]) hlog2
    have h2 : favDiffG ν μ γ₁ lam₁ lam₂ s bP ≤ favDiffG ν μ γ₁ lam₁ lam₂ s 1 := by
      have hrew : ∀ x, favDiffG ν μ γ₁ lam₁ lam₂ s x = twoLog 1 4 3 4 (1 / 2) x := fun x ↦ by
        dsimp only [favDiffG, twoLog]
        rw [fadingInstSecrecyRate_of_mem hs_mem, hh₁, hg₁, hω_val]; dsimp only [ν, μ, γ₁]
        rw [show x * 4 / 4 = x / 1 by ring, show x * 1 / 4 = x / 4 by ring,
          show (4 : ℝ) / 4 = 1 by norm_num]; ring
      rw [hrew bP, hrew 1]
      exact twoLog_mono one_pos (by norm_num) (by norm_num) (by norm_num)
        (by dsimp [bP]; linarith) (by dsimp [bP]; linarith) le_rfl (by norm_num)
    linarith
  exact lt_of_lt_of_le hlt1 (fadingOptAlloc_maximizes_stateLagrangian s (by norm_num) (by norm_num)
    (by norm_num) hlam₁ hlam₁ le_rfl zero_le_one le_rfl (fun hnot ↦ (hnot hs_mem).elim))

/-- **Concrete non-vacuity witness for `fadingOptAlloc_maximizes_weightedSumRate`**: on the 2-state
discrete probability measure assigning mass $1/2$ to the favorable zero-eavesdropper-gain state
$s_1 = ((1, 0), (0, 0))$ and mass $1/2$ to the unfavorable state $s_2 = ((0, 1), (1, 0))$,
`fadingOptAlloc` is admissible, meets both power constraints with equality, achieves
$(R_0^\star, R_1^\star) = (1/2, 1/2)$, and maximizes $R_0 + \gamma_1 R_1$. -/
theorem exists_fadingOptAlloc_maximizes_weightedSumRate_witness :
    let s₁ : FadingState := (((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (0 : ℂ)))
    let s₂ : FadingState := (((0 : ℂ), (1 : ℂ)), ((1 : ℂ), (0 : ℂ)))
    let μState : Measure FadingState :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac s₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac s₂
    let ν : ℝ := 1; let μ : ℝ := 1; let γ₁ : ℝ := 2
    let lam₁ : ℝ := 1 / Real.log 2; let lam₂ : ℝ := 1 / (2 * Real.log 2)
    let P₁ : ℝ := 1 / 2; let P₂ : ℝ := 1 / 2
    let pOpt := fun s ↦ fadingOptAlloc s ν μ γ₁ lam₁ lam₂
    let R₀Star := ∫ s, fadingInstCommonRate ν μ s (pOpt s).1 (pOpt s).2.1 (pOpt s).2.2 ∂μState
    let R₁Star := ∫ s, fadingInstSecrecyRate ν μ s (pOpt s).2.1 ∂μState
    IsProbabilityMeasure μState ∧
      s₁ ∈ fadingFavSet ν μ ∧ ‖s₁.2.1‖ ^ 2 = 0 ∧ s₂ ∉ fadingFavSet ν μ ∧
      pOpt ∈ fadingPowerSet μState ν μ P₁ P₂ ∧
      (∫ s, ((pOpt s).1 + (pOpt s).2.1) ∂μState) = P₁ ∧ (∫ s, (pOpt s).2.2 ∂μState) = P₂ ∧
      R₀Star = 1 / 2 ∧ R₁Star = 1 / 2 ∧ 0 < R₀Star ∧ 0 < R₁Star ∧
      (R₀Star, R₁Star) ∈ fadingSecrecyCapacityRegion μState ν μ P₁ P₂ ∧
      ∀ R ∈ fadingSecrecyCapacityRegion μState ν μ P₁ P₂,
        R.1 + γ₁ * R.2 ≤ R₀Star + γ₁ * R₁Star := by
  intro s₁ s₂ μState ν μ γ₁ lam₁ lam₂ P₁ P₂ pOpt R₀Star R₁Star
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprob : IsProbabilityMeasure μState := ⟨by
    simp only [μState, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one, one_div]; exact ENNReal.inv_two_add_inv_two⟩
  have hint_all : ∀ f : FadingState → ℝ, Integrable f μState := fun f ↦
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hint_eq : ∀ f : FadingState → ℝ, ∫ s, f s ∂μState = (1 / 2) * f s₁ + (1 / 2) * f s₂ :=
    fun f ↦ by
      rw [show μState = (1 / 2 : ℝ≥0∞) • Measure.dirac s₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac s₂ from
        rfl, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]; simp [ENNReal.toReal_ofNat]
  have hs₁_mem : s₁ ∈ fadingFavSet ν μ := by rw [mem_fadingFavSet_iff]; dsimp [s₁, ν, μ]; norm_num
  have hs₂_nmem : s₂ ∉ fadingFavSet ν μ := by rw [mem_fadingFavSet_iff]; dsimp [s₂, ν, μ]; norm_num
  have hcond₁ : fadingBranchCond s₁ ν μ γ₁ lam₁ lam₂ := by
    rw [fadingBranchCond_def, fadingOmega_def]; dsimp [s₁, ν, μ, γ₁]; norm_num
  have hpOpt_s₁ : pOpt s₁ = (0, 1, 0) := by
    dsimp only [pOpt, fadingOptAlloc]
    simp only [hs₁_mem, hcond₁, ↓reduceIte, s₁, norm_zero, norm_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, ν, γ₁, lam₁]
    rw [show (2 : ℝ) / (1 / Real.log 2 * Real.log 2) - 1 / 1 = 1 by field_simp [hlog2.ne']; ring]
    norm_num
  have hpOpt_s₂ : pOpt s₂ = (0, 0, 1) := by
    dsimp only [pOpt, fadingOptAlloc, fadingS1]
    simp only [hs₂_nmem, ↓reduceIte, s₂, norm_zero, norm_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, mul_zero, add_zero, mul_one, zero_mul, zero_div, ν,
      lam₁, lam₂]
    rw [show 1 / Real.log 2 / (1 / Real.log 2 * (1 / (2 * Real.log 2)) * Real.log 2) - 1 = 1 by
      field_simp [hlog2.ne']; ring]; norm_num
  have hP₁_eq : (∫ s, ((pOpt s).1 + (pOpt s).2.1) ∂μState) = P₁ := by
    rw [hint_eq, hpOpt_s₁, hpOpt_s₂]; dsimp [P₁]; norm_num
  have hP₂_eq : (∫ s, (pOpt s).2.2 ∂μState) = P₂ := by
    rw [hint_eq, hpOpt_s₁, hpOpt_s₂]; dsimp [P₂]; norm_num
  have hpOpt_mem : pOpt ∈ fadingPowerSet μState ν μ P₁ P₂ :=
    (mem_fadingPowerSet_iff _ _ _ _ _ _).mpr ⟨fun s ↦ fadingOptAlloc_nonneg s ν μ γ₁ lam₁ lam₂,
      fun s hs ↦ fadingOptAlloc_b_eq_zero_of_not_mem hs γ₁ lam₁ lam₂,
      hint_all _, hint_all _, hint_all _, hint_all _, hint_all _, hP₁_eq.le, hP₂_eq.le⟩
  have hR₀_eq : R₀Star = 1 / 2 := by
    dsimp only [R₀Star]; rw [hint_eq, hpOpt_s₁, hpOpt_s₂, fadingInstCommonRate_of_mem hs₁_mem,
      fadingInstCommonRate_of_not_mem hs₂_nmem, fadingChi_def, fadingChi_def]
    dsimp only [s₁, s₂, ν]; norm_num [Real.logb_self_eq_one one_lt_two]
  have hR₁_eq : R₁Star = 1 / 2 := by
    dsimp only [R₁Star]; rw [hint_eq, hpOpt_s₁, hpOpt_s₂, fadingInstSecrecyRate_of_mem hs₁_mem,
      fadingInstSecrecyRate_of_not_mem hs₂_nmem]
    dsimp only [s₁, ν, μ]; norm_num [Real.logb_self_eq_one one_lt_two]
  obtain ⟨hmem_reg, hopt_reg⟩ := fadingOptAlloc_maximizes_weightedSumRate μState
    (by norm_num : (0 : ℝ) < ν) (by norm_num : (0 : ℝ) < μ) (by norm_num : (0 : ℝ) ≤ γ₁)
    (by dsimp [lam₁]; positivity) (by dsimp [lam₂]; positivity) hpOpt_mem hP₁_eq hP₂_eq
  exact ⟨hprob, hs₁_mem, by dsimp [s₁]; norm_num, hs₂_nmem, hpOpt_mem, hP₁_eq, hP₂_eq,
    hR₀_eq, hR₁_eq, by linarith, by linarith, hmem_reg, hopt_reg⟩

end Papers.arxiv_0910_4613
