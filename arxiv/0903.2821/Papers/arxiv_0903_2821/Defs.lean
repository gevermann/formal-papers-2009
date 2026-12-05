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

public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Riesz-Type Functionals with Supermodular Integrands

Formalizes the definitions, integrand assumptions, constraint sets, Schwarz symmetrization,
hyperplane reflections, two-point rearrangements (polarizations), and equal-volume centered balls
from Sections 1 and 2 of Hichem Hajaiej, *"Balls are maximizers of the Riesz-type functionals
with supermodular integrands"* (`arXiv:0903.2821v1`).

## Main declarations

* `Papers.«arxiv-0903.2821».rieszFunctional` and `Papers.«arxiv-0903.2821».rieszFunctionalReal`:
  the Riesz-type integral functional $J(f, g) = \iint \Psi(f(x), g(y)) j(\|x - y\|)\,dx\,dy$
  in `ℝ≥0∞` (allowing $+\infty$ for Tonelli and monotone convergence) and in `ℝ`.
* `Papers.«arxiv-0903.2821».InConstraintSet`: the constraint set $C$ of nonnegative measurable
  functions $(f, g)$ bounded by $(k_1, k_2)$ with $L^1$ norms bounded by $(\ell_1, \ell_2)$.
* `Papers.«arxiv-0903.2821».IsBorelOnNonneg`,
  `Papers.«arxiv-0903.2821».VanishesAtHyperplanes` ($\Psi 1$),
  `Papers.«arxiv-0903.2821».IsSupermodular` ($\Psi 2$),
  `Papers.«arxiv-0903.2821».IsStrictSupermodular`,
  `Papers.«arxiv-0903.2821».SubhomogeneousFirstDiff` ($\Psi 3(\mathrm{i})$),
  `Papers.«arxiv-0903.2821».StrictSubhomogeneousFirstDiff`,
  `Papers.«arxiv-0903.2821».SubhomogeneousSecondDiff` ($\Psi 3(\mathrm{ii})$),
  `Papers.«arxiv-0903.2821».StrictSubhomogeneousSecondDiff`, and
  `Papers.«arxiv-0903.2821».IsRieszKernel` ($j 1$) / `Papers.«arxiv-0903.2821».IsStrictRieszKernel`.
* `Papers.«arxiv-0903.2821».VanishesAtInfinity`, `Papers.«arxiv-0903.2821».schwarzSymm`, and
  `Papers.«arxiv-0903.2821».IsSchwarzSymmetric`: functions vanishing at infinity ($F_n$) and
  their symmetric decreasing rearrangement $u^*$.
* `Papers.«arxiv-0903.2821».HalfSpaceReflection` and `Papers.«arxiv-0903.2821».twoPointRearr`:
  hyperplane reflections $\sigma$ and two-point polarization $u^\sigma$.
* `Papers.«arxiv-0903.2821».centeredBallRadius` and `Papers.«arxiv-0903.2821».centeredBall`:
  centered open balls $B_i$ of prescribed volume $\ell_i / k_i$.

## Source correspondence

* Section 1, equations (1.1)–(1.2) and Main Result (`main.tex`,
  lines 41–73): `rieszFunctional`, `rieszFunctionalReal`, `InConstraintSet`,
  `IsBorelOnNonneg`, `VanishesAtHyperplanes`, `IsSupermodular`, `SubhomogeneousFirstDiff`,
  `SubhomogeneousSecondDiff`, `IsRieszKernel`.
* Section 2, Definitions 2.1, 2.2, and 2.4, and equation (2.1)
  (`main.tex`, lines 75–128): `centeredBall`,
  `VanishesAtInfinity`, `schwarzSymm`, `IsSchwarzSymmetric`, `HalfSpaceReflection`,
  `twoPointRearr`.

## Formalization notes

In Section 1, condition `(j1)` states that $j$ is nonincreasing while tacitly assuming $j \ge 0$
as standard for Riesz kernels in Tonelli and monotone convergence arguments; this nonnegativity
is made explicit in `IsRieszKernel` and `IsStrictRieszKernel`. Strict conditions
`StrictSubhomogeneousFirstDiff` and `StrictSubhomogeneousSecondDiff` are stated for `0 < x` and
`0 < y`, respectively, since `(Ψ1)` forces vanishing at `0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0903_2821

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

section FunctionalAndConstraints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Extended-real Riesz-type functional
`J(f, g) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Ψ (f x) (g y) * j ‖x - y‖)` (equation (1.1) in `ℝ≥0∞`). -/
def rieszFunctional (Ψ : ℝ → ℝ → ℝ) (j : ℝ → ℝ) (f g : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (Ψ (f x) (g y) * j ‖x - y‖)

/-- Definitional unfolding of `rieszFunctional`. -/
theorem rieszFunctional_def (Ψ : ℝ → ℝ → ℝ) (j : ℝ → ℝ) (f g : E → ℝ) :
    rieszFunctional Ψ j f g =
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (Ψ (f x) (g y) * j ‖x - y‖) :=
  rfl

/-- Real-valued Bochner Riesz-type functional
`J(f, g) = ∫ x, ∫ y, Ψ (f x) (g y) * j ‖x - y‖` (equation (1.1)). -/
def rieszFunctionalReal (Ψ : ℝ → ℝ → ℝ) (j : ℝ → ℝ) (f g : E → ℝ) : ℝ :=
  ∫ x : E, ∫ y : E, Ψ (f x) (g y) * j ‖x - y‖

/-- Definitional unfolding of `rieszFunctionalReal`. -/
theorem rieszFunctionalReal_def (Ψ : ℝ → ℝ → ℝ) (j : ℝ → ℝ) (f g : E → ℝ) :
    rieszFunctionalReal Ψ j f g = ∫ x : E, ∫ y : E, Ψ (f x) (g y) * j ‖x - y‖ :=
  rfl

/-- Congruence of `rieszFunctional` under almost-everywhere equality of `f` and `g`. -/
theorem rieszFunctional_congr_ae {Ψ : ℝ → ℝ → ℝ} {j : ℝ → ℝ} {f₁ f₂ g₁ g₂ : E → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    rieszFunctional Ψ j f₁ g₁ = rieszFunctional Ψ j f₂ g₂ := by
  simp only [rieszFunctional_def]
  refine lintegral_congr_ae ?_
  filter_upwards [hf] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hg] with y hy
  rw [hx, hy]

/-- Translation invariance of `rieszFunctional` under simultaneous translation of `f` and `g`. -/
theorem rieszFunctional_translate (Ψ : ℝ → ℝ → ℝ) (j : ℝ → ℝ) (f g : E → ℝ) (x₀ : E) :
    rieszFunctional Ψ j (fun x ↦ f (x - x₀)) (fun y ↦ g (y - x₀)) =
      rieszFunctional Ψ j f g := by
  simp only [rieszFunctional_def]
  conv_rhs =>
    rw [← lintegral_sub_right_eq_self
      (fun x : E ↦ ∫⁻ y : E, ENNReal.ofReal (Ψ (f x) (g y) * j ‖x - y‖)) x₀]
  refine lintegral_congr fun x ↦ ?_
  conv_rhs =>
    rw [← lintegral_sub_right_eq_self
      (fun y : E ↦ ENNReal.ofReal (Ψ (f (x - x₀)) (g y) * j ‖(x - x₀) - y‖)) x₀]
  refine lintegral_congr fun y ↦ ?_
  rw [sub_sub_sub_cancel_right]

/-- The constraint set `C` (equation (1.2)): measurable functions `(f, g)` satisfying
`0 ≤ f ≤ k₁`, `∫⁻ f ≤ ENNReal.ofReal l₁`, `0 ≤ g ≤ k₂`, and `∫⁻ g ≤ ENNReal.ofReal l₂`. -/
def InConstraintSet (k₁ l₁ k₂ l₂ : ℝ) (f g : E → ℝ) : Prop :=
  Measurable f ∧ Measurable g ∧
  (∀ x : E, 0 ≤ f x ∧ f x ≤ k₁) ∧ (∀ x : E, 0 ≤ g x ∧ g x ≤ k₂) ∧
  (∫⁻ x : E, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal l₁ ∧
  (∫⁻ x : E, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal l₂

/-- Characterization of `InConstraintSet`. -/
@[simp]
theorem inConstraintSet_iff {k₁ l₁ k₂ l₂ : ℝ} {f g : E → ℝ} :
    InConstraintSet k₁ l₁ k₂ l₂ f g ↔
      Measurable f ∧ Measurable g ∧
      (∀ x : E, 0 ≤ f x ∧ f x ≤ k₁) ∧ (∀ x : E, 0 ≤ g x ∧ g x ≤ k₂) ∧
      (∫⁻ x : E, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal l₁ ∧
      (∫⁻ x : E, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal l₂ :=
  Iff.rfl

/-- `InConstraintSet` is invariant under simultaneous translation. -/
theorem InConstraintSet.translate {k₁ l₁ k₂ l₂ : ℝ} {f g : E → ℝ}
    (h : InConstraintSet k₁ l₁ k₂ l₂ f g) (x₀ : E) :
    InConstraintSet k₁ l₁ k₂ l₂ (fun x ↦ f (x - x₀)) (fun x ↦ g (x - x₀)) := by
  rcases h with ⟨hf_m, hg_m, hf_b, hg_b, hf_i, hg_i⟩
  refine ⟨hf_m.comp (measurable_id.sub measurable_const),
    hg_m.comp (measurable_id.sub measurable_const),
    fun x ↦ hf_b (x - x₀), fun x ↦ hg_b (x - x₀), ?_, ?_⟩
  · rwa [lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (f x)) x₀]
  · rwa [lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (g x)) x₀]

end FunctionalAndConstraints

section IntegrandConditions

/-- Borel measurability of `Ψ` on `[0, ∞) × [0, ∞)` (H-Borel condition in Section 2). -/
def IsBorelOnNonneg (Ψ : ℝ → ℝ → ℝ) : Prop :=
  Measurable fun p : (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ↦ Ψ p.1.1 p.1.2

/-- Condition `(\Psi 1)`: `Ψ` vanishes at the coordinate hyperplanes `s₁ = 0` and `s₂ = 0`. -/
def VanishesAtHyperplanes (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ s₁ : ℝ, 0 ≤ s₁ → Ψ s₁ 0 = 0) ∧ (∀ s₂ : ℝ, 0 ≤ s₂ → Ψ 0 s₂ = 0)

/-- Condition `(\Psi 2)`: supermodularity of `Ψ` on `[0, ∞) × [0, ∞)`. -/
def IsSupermodular (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a b c d : ℝ⦄, 0 ≤ a → a < b → 0 ≤ c → c < d →
    0 ≤ Ψ b d - Ψ b c - Ψ a d + Ψ a c

/-- Strict supermodularity of `Ψ` on `[0, ∞) × [0, ∞)`. -/
def IsStrictSupermodular (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a b c d : ℝ⦄, 0 ≤ a → a < b → 0 ≤ c → c < d →
    0 < Ψ b d - Ψ b c - Ψ a d + Ψ a c

/-- Strict supermodularity implies supermodularity. -/
theorem IsStrictSupermodular.isSupermodular {Ψ : ℝ → ℝ → ℝ} (h : IsStrictSupermodular Ψ) :
    IsSupermodular Ψ :=
  fun _ _ _ _ ha hab hc hcd ↦ (h ha hab hc hcd).le

/-- Condition `(\Psi 3)(\mathrm{i})`: subhomogeneity of first-variable increments. -/
def SubhomogeneousFirstDiff (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x b₁ b₂ t : ℝ⦄, 0 ≤ x → 0 ≤ b₁ → b₁ < b₂ → 0 < t → t < 1 →
    Ψ (t * x) b₂ - t * Ψ x b₂ - Ψ (t * x) b₁ + t * Ψ x b₁ ≤ 0

/-- Strict condition `(\Psi 3)(\mathrm{i})` for `x > 0`. -/
def StrictSubhomogeneousFirstDiff (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x b₁ b₂ t : ℝ⦄, 0 < x → 0 ≤ b₁ → b₁ < b₂ → 0 < t → t < 1 →
    Ψ (t * x) b₂ - t * Ψ x b₂ - Ψ (t * x) b₁ + t * Ψ x b₁ < 0

/-- Strict `(\Psi 3)(\mathrm{i})` implies non-strict `(\Psi 3)(\mathrm{i})`. -/
theorem StrictSubhomogeneousFirstDiff.subhomogeneousFirstDiff {Ψ : ℝ → ℝ → ℝ}
    (h : StrictSubhomogeneousFirstDiff Ψ) (hvan : VanishesAtHyperplanes Ψ) :
    SubhomogeneousFirstDiff Ψ := by
  intro x b₁ b₂ t hx hb₁ hb₂ ht₀ ht₁
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [hvan.2 b₁ hb₁, hvan.2 b₂ (hb₁.trans hb₂.le)]
  · exact (h hxpos hb₁ hb₂ ht₀ ht₁).le

/-- Condition `(\Psi 3)(\mathrm{ii})`: subhomogeneity of second-variable increments. -/
def SubhomogeneousSecondDiff (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃y a₁ a₂ t : ℝ⦄, 0 ≤ y → 0 ≤ a₁ → a₁ < a₂ → 0 < t → t < 1 →
    Ψ a₂ (t * y) - t * Ψ a₂ y - Ψ a₁ (t * y) + t * Ψ a₁ y ≤ 0

/-- Strict condition `(\Psi 3)(\mathrm{ii})` for `y > 0`. -/
def StrictSubhomogeneousSecondDiff (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃y a₁ a₂ t : ℝ⦄, 0 < y → 0 ≤ a₁ → a₁ < a₂ → 0 < t → t < 1 →
    Ψ a₂ (t * y) - t * Ψ a₂ y - Ψ a₁ (t * y) + t * Ψ a₁ y < 0

/-- Strict `(\Psi 3)(\mathrm{ii})` implies non-strict `(\Psi 3)(\mathrm{ii})`. -/
theorem StrictSubhomogeneousSecondDiff.subhomogeneousSecondDiff {Ψ : ℝ → ℝ → ℝ}
    (h : StrictSubhomogeneousSecondDiff Ψ) (hvan : VanishesAtHyperplanes Ψ) :
    SubhomogeneousSecondDiff Ψ := by
  intro y a₁ a₂ t hy ha₁ ha₂ ht₀ ht₁
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [hvan.1 a₁ ha₁, hvan.1 a₂ (ha₁.trans ha₂.le)]
  · exact (h hypos ha₁ ha₂ ht₀ ht₁).le

/-- Non-strict supermodularity allowing `a ≤ b` and `c ≤ d`. -/
theorem IsSupermodular.diff_nonneg {Ψ : ℝ → ℝ → ℝ} (h : IsSupermodular Ψ)
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    0 ≤ Ψ b d - Ψ b c - Ψ a d + Ψ a c := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  · rcases eq_or_lt_of_le hcd with rfl | hcd'
    · simp
    · exact h ha hab' hc hcd'

/-- A supermodular function vanishing at hyperplanes is nonnegative on `[0, ∞) × [0, ∞)`. -/
theorem IsSupermodular.nonneg {Ψ : ℝ → ℝ → ℝ} (hsup : IsSupermodular Ψ)
    (hvan : VanishesAtHyperplanes Ψ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ Ψ u v := by
  have h := hsup.diff_nonneg le_rfl hu le_rfl hv
  rw [hvan.1 u hu, hvan.2 v hv, hvan.1 0 le_rfl] at h
  linarith

/-- A supermodular function vanishing at hyperplanes is nondecreasing in the first variable. -/
theorem IsSupermodular.mono_left {Ψ : ℝ → ℝ → ℝ} (hsup : IsSupermodular Ψ)
    (hvan : VanishesAtHyperplanes Ψ) {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hv : 0 ≤ v) :
    Ψ u₁ v ≤ Ψ u₂ v := by
  have h := hsup.diff_nonneg hu₁ hu le_rfl hv
  rw [hvan.1 u₂ (hu₁.trans hu), hvan.1 u₁ hu₁] at h
  linarith

/-- A supermodular function vanishing at hyperplanes is nondecreasing in the second variable. -/
theorem IsSupermodular.mono_right {Ψ : ℝ → ℝ → ℝ} (hsup : IsSupermodular Ψ)
    (hvan : VanishesAtHyperplanes Ψ) {u v₁ v₂ : ℝ} (hu : 0 ≤ u) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    Ψ u v₁ ≤ Ψ u v₂ := by
  have h := hsup.diff_nonneg le_rfl hu hv₁ hv
  rw [hvan.2 v₂ (hv₁.trans hv), hvan.2 v₁ hv₁] at h
  linarith

/-- Non-strict `(\Psi 3)(\mathrm{i})` allowing `0 ≤ t ≤ 1` and `b₁ ≤ b₂`. -/
theorem SubhomogeneousFirstDiff.le_zero {Ψ : ℝ → ℝ → ℝ} (h : SubhomogeneousFirstDiff Ψ)
    (hvan : VanishesAtHyperplanes Ψ)
    {x b₁ b₂ t : ℝ} (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Ψ (t * x) b₂ - t * Ψ x b₂ - Ψ (t * x) b₁ + t * Ψ x b₁ ≤ 0 := by
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp
  · rcases eq_or_lt_of_le ht₀ with rfl | ht₀'
    · simp [hvan.2 b₁ hb₁, hvan.2 b₂ (hb₁.trans hb)]
    · rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
      · simp
      · exact h hx hb₁ hb' ht₀' ht₁'

/-- Condition `(j1)`: `j : ℝ → ℝ` is nonnegative and nonincreasing on `[0, ∞)`. -/
def IsRieszKernel (j : ℝ → ℝ) : Prop :=
  (∀ r ∈ Ici (0 : ℝ), 0 ≤ j r) ∧ AntitoneOn j (Ici 0)

/-- Strict kernel condition: `j : ℝ → ℝ` is nonnegative and strictly decreasing on `[0, ∞)`. -/
def IsStrictRieszKernel (j : ℝ → ℝ) : Prop :=
  (∀ r ∈ Ici (0 : ℝ), 0 ≤ j r) ∧ StrictAntiOn j (Ici 0)

/-- A strict Riesz kernel is a Riesz kernel. -/
theorem IsStrictRieszKernel.isRieszKernel {j : ℝ → ℝ} (h : IsStrictRieszKernel j) :
    IsRieszKernel j :=
  ⟨h.1, h.2.antitoneOn⟩

/-- A strict Riesz kernel is strictly positive on `[0, ∞)`. -/
theorem IsStrictRieszKernel.pos {j : ℝ → ℝ} (h : IsStrictRieszKernel j) {r : ℝ} (hr : 0 ≤ r) :
    0 < j r := by
  have hr1 : (0 : ℝ) ≤ r + 1 := by linarith
  have hlt : j (r + 1) < j r := h.2 hr hr1 (by linarith)
  exact (h.1 (r + 1) hr1).trans_lt hlt

end IntegrandConditions

section RearrangementAndReflections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Class `F_n` of nonnegative measurable functions vanishing at infinity (Section 2):
all strict superlevel sets `{x | t < u x}` for `t > 0` have finite Lebesgue measure. -/
def VanishesAtInfinity (u : E → ℝ) : Prop :=
  Measurable u ∧ (∀ x : E, 0 ≤ u x) ∧ ∀ t : ℝ, 0 < t → volume {x : E | t < u x} < ⊤

/-- The symmetric decreasing rearrangement `u*` of `u : E → ℝ` (Section 2), defined via
`TauCeti.schwarzRearrangement`. -/
def schwarzSymm (u : E → ℝ) (x : E) : ℝ :=
  (TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u z)) x).toReal

/-- Definitional unfolding of `schwarzSymm`. -/
theorem schwarzSymm_def (u : E → ℝ) (x : E) :
    schwarzSymm u x =
      (TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u z)) x).toReal :=
  rfl

/-- `schwarzSymm u` is measurable. -/
@[fun_prop]
theorem measurable_schwarzSymm (u : E → ℝ) : Measurable (schwarzSymm u) :=
  ENNReal.measurable_toReal.comp (TauCeti.measurable_schwarzRearrangement volume _)

/-- `schwarzSymm u` is nonnegative everywhere. -/
theorem schwarzSymm_nonneg (u : E → ℝ) (x : E) : 0 ≤ schwarzSymm u x :=
  ENNReal.toReal_nonneg

/-- `schwarzSymm u` is radial. -/
theorem schwarzSymm_eq_of_norm_eq (u : E → ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    schwarzSymm u x = schwarzSymm u y := by
  simp only [schwarzSymm_def, TauCeti.schwarzRearrangement_eq_of_norm_eq volume _ h]

/-- `schwarzSymm u` is radially nonincreasing wherever finite at the inner point. -/
theorem schwarzSymm_le_of_norm_le (u : E → ℝ) {x y : E} (h : ‖x‖ ≤ ‖y‖)
    (hfin : TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u z)) x ≠ ⊤) :
    schwarzSymm u y ≤ schwarzSymm u x :=
  ENNReal.toReal_mono hfin
    (TauCeti.schwarzRearrangement_le_of_norm_le volume (fun z : E ↦ ENNReal.ofReal (u z)) h)

/-- For a bounded function `u ≤ k`, `schwarzRearrangement` is bounded by `ENNReal.ofReal k`
everywhere (hence finite everywhere). -/
theorem schwarzRearrangement_ofReal_le_of_le_const {u : E → ℝ} {k : ℝ}
    (hu : ∀ x : E, u x ≤ k) (x : E) :
    TauCeti.schwarzRearrangement volume
      (fun z : E ↦ ENNReal.ofReal (u z)) x ≤ ENNReal.ofReal k := by
  refine le_of_forall_lt fun t ht ↦ ?_
  rw [TauCeti.lt_schwarzRearrangement_iff] at ht
  by_contra! hle
  have hemp : {y : E | t < ENNReal.ofReal (u y)} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (ENNReal.ofReal_le_ofReal (hu y)).trans hle
  simp [hemp] at ht

/-- For a function `u` vanishing at infinity (`VanishesAtInfinity u`), `schwarzRearrangement` is
finite at every `x ≠ 0`. -/
theorem VanishesAtInfinity.schwarzRearrangement_ne_top {u : E → ℝ}
    (hu : VanishesAtInfinity u) {x : E} (hx : x ≠ 0) :
    TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u z)) x ≠ ⊤ := by
  intro htop
  have hpos : 0 < volume (Metric.ball (0 : E) ‖x‖) :=
    Metric.measure_ball_pos volume 0 (norm_pos_iff.mpr hx)
  let A : ℕ → Set E := fun n ↦ {y : E | (n + 1 : ℝ) < u y}
  have hA_anti : Antitone A := fun m n hmn y hy ↦ by
    simp only [A, mem_ofPred_eq] at hy ⊢
    have hle : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact hle.trans_lt hy
  have hA_null : ∀ n : ℕ, NullMeasurableSet (A n) volume := fun n ↦
    (measurableSet_lt measurable_const hu.1).nullMeasurableSet
  have hA_fin : ∃ n : ℕ, volume (A n) ≠ ⊤ := ⟨0, by simpa [A] using (hu.2.2 1 zero_lt_one).ne⟩
  have hA_inter : (⋂ n : ℕ, A n) = ∅ := by
    ext y
    simp only [mem_iInter, A, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt (u y)
    exact ⟨n, by linarith⟩
  have htend := tendsto_measure_iInter_atTop hA_null hA_anti hA_fin
  rw [hA_inter, measure_empty] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
  have hlt : ENNReal.ofReal (n + 1 : ℝ) <
      TauCeti.schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (u z)) x := by
    rw [htop]; exact ENNReal.ofReal_lt_top
  rw [TauCeti.lt_schwarzRearrangement_iff] at hlt
  have hset : {y : E | ENNReal.ofReal (n + 1 : ℝ) < ENNReal.ofReal (u y)} = A n := by
    ext y
    simp only [mem_ofPred_eq, A]
    have hnpos : (0 : ℝ) < n + 1 := by positivity
    exact ⟨fun h ↦ (ENNReal.ofReal_lt_iff_lt_toReal hnpos.le ENNReal.ofReal_ne_top).mp h
        |>.trans_eq (ENNReal.toReal_ofReal (hu.2.1 y)),
      fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (hnpos.trans h)).mpr h⟩
  rw [hset] at hlt
  exact lt_asymm hlt hn

/-- A function `u : E → ℝ` is Schwarz symmetric if it is nonnegative, measurable, and agrees
almost everywhere with `schwarzSymm u`. -/
def IsSchwarzSymmetric (u : E → ℝ) : Prop :=
  Measurable u ∧ (∀ x : E, 0 ≤ u x) ∧ u =ᵐ[volume] schwarzSymm u

end RearrangementAndReflections

section ReflectionsAndCenteredBalls

/-- A reflection `σ` on `E` (Definition 2.2): an isometric involution fixing a hyperplane `H₀`
that separates `E` into two open half-spaces `H₊` (containing `0`) and `H₋` interchanged by `σ`,
with `‖x - x'‖ < ‖x - σ x'‖` for all `x, x' ∈ H₊`. -/
structure HalfSpaceReflection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] where
  /-- The underlying linear-affine isometry of `E`. -/
  toEquiv : E ≃ᵢ E
  /-- `σ` is an involution (`σ ∘ σ = id`). -/
  involutive : ∀ x : E, toEquiv (toEquiv x) = x
  /-- The open half-space `H₊` containing the origin. -/
  halfSpacePos : Set E
  /-- The complementary open half-space `H₋`. -/
  halfSpaceNeg : Set E
  /-- The separating hyperplane `H₀` of fixed points of `σ`. -/
  fixedHyperplane : Set E
  /-- `H₊` is measurable. -/
  measurableSet_halfSpacePos : MeasurableSet halfSpacePos
  /-- `H₋` is measurable. -/
  measurableSet_halfSpaceNeg : MeasurableSet halfSpaceNeg
  /-- `H₀` has Lebesgue measure zero. -/
  volume_fixedHyperplane : volume fixedHyperplane = 0
  /-- `0 ∈ H₊`. -/
  zero_mem_halfSpacePos : (0 : E) ∈ halfSpacePos
  /-- `H₀` is fixed pointwise by `σ`. -/
  fixed_on_hyperplane : ∀ ⦃x : E⦄, x ∈ fixedHyperplane → toEquiv x = x
  /-- `E` is partitioned into `H₊`, `H₀`, and `H₋`. -/
  partition : ∀ x : E,
    (x ∈ halfSpacePos ∧ x ∉ fixedHyperplane ∧ x ∉ halfSpaceNeg) ∨
    (x ∉ halfSpacePos ∧ x ∈ fixedHyperplane ∧ x ∉ halfSpaceNeg) ∨
    (x ∉ halfSpacePos ∧ x ∉ fixedHyperplane ∧ x ∈ halfSpaceNeg)
  /-- `σ` interchanges `H₊` and `H₋`. -/
  symm_halfSpace : ∀ x : E, x ∈ halfSpacePos ↔ toEquiv x ∈ halfSpaceNeg
  /-- Reflection distance inequality on `H₊`: `‖x - x'‖ < ‖x - σ x'‖`. -/
  norm_sub_lt_of_mem_halfSpacePos : ∀ ⦃x x' : E⦄,
    x ∈ halfSpacePos → x' ∈ halfSpacePos → ‖x - x'‖ < ‖x - toEquiv x'‖

/-- Two-point rearrangement (polarization) `u^σ` of `u : E → ℝ` with respect to `σ` (eq. (2.1)). -/
def twoPointRearr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (σ : HalfSpaceReflection E) (u : E → ℝ) (x : E) : ℝ := by
  classical
  exact if x ∈ σ.halfSpaceNeg then min (u x) (u (σ.toEquiv x)) else max (u x) (u (σ.toEquiv x))

/-- Centered open ball radius `r ≥ 0` with `volume (Metric.ball (0 : E) r) = ENNReal.ofReal v`. -/
def centeredBallRadius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] (v : ℝ) : ℝ :=
  if 0 ≤ v then
    Classical.choose ((volume : Measure E).exists_nonneg_addHaar_ball_eq
      (ENNReal.ofReal_ne_top (r := v)))
  else 0

/-- Centered open ball `B = Metric.ball (0 : E) (centeredBallRadius E v)` of volume `v`. -/
def centeredBall (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] (v : ℝ) : Set E :=
  Metric.ball (0 : E) (centeredBallRadius E v)

/-- Definitional unfolding of `centeredBall`. -/
theorem centeredBall_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] (v : ℝ) :
    centeredBall E v = Metric.ball (0 : E) (centeredBallRadius E v) :=
  rfl

/-- For `0 ≤ v`, `centeredBallRadius E v` is nonnegative and `centeredBall E v` has
volume `ENNReal.ofReal v`. -/
theorem centeredBallRadius_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ centeredBallRadius E v ∧ volume (centeredBall E v) = ENNReal.ofReal v := by
  have hdef : centeredBallRadius E v =
      Classical.choose ((volume : Measure E).exists_nonneg_addHaar_ball_eq
        (ENNReal.ofReal_ne_top (r := v))) := by
    simp only [centeredBallRadius, hv, ↓reduceIte]
  rw [centeredBall, hdef]
  exact Classical.choose_spec
    ((volume : Measure E).exists_nonneg_addHaar_ball_eq (ENNReal.ofReal_ne_top (r := v)))

/-- For `0 ≤ v`, `volume (centeredBall E v) = ENNReal.ofReal v`. -/
@[simp]
theorem volume_centeredBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {v : ℝ} (hv : 0 ≤ v) :
    volume (centeredBall E v) = ENNReal.ofReal v :=
  (centeredBallRadius_spec (E := E) hv).2

/-- For `0 < v`, `centeredBallRadius E v` is strictly positive. -/
theorem centeredBallRadius_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {v : ℝ} (hv : 0 < v) :
    0 < centeredBallRadius E v := by
  obtain ⟨hr_nn, hvol⟩ := centeredBallRadius_spec (E := E) hv.le
  refine lt_of_le_of_ne hr_nn fun h0 ↦ ?_
  rw [centeredBall, ← h0, Metric.ball_zero, measure_empty] at hvol
  exact (ENNReal.ofReal_pos.mpr hv).ne' hvol.symm

end ReflectionsAndCenteredBalls

end Papers.arxiv_0903_2821
