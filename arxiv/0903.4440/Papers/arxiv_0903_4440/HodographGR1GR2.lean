module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Leznov, "To the question of the
   integration of Plebansky Equation", arXiv:0903.4440 (v1), https://arxiv.org/abs/0903.4440.
   Original paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_4440.Calculus
public import Papers.arxiv_0903_4440.SymmetrySystem
public import Papers.arxiv_0903_4440.HodographCoordinates

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bar-Integrability and Hodograph Equations (18)--(19)

Formalizes the second part of Section 5 (`main.tex`,
lines 267--300) of `arXiv:0903.4440v1` under standard Lean axioms:
1. Bar-integrability $v_{\bar{y},\bar{z}} = v_{\bar{z},\bar{y}}$ in $(R, \Delta)$ and
   $(\theta, d, \bar{y}, \bar{z})$ coordinates (`pderivZBar_pderivYBar_iff`,
   `barIntegrability_eq_expansion`).
2. Equivalence of bar-integrability with Eq. (18) (`gr1LHS`, `gr1RHS`, `IsGR1At`,
   `IsGR1SolOn`, `barIntegrability_iff_isGR1At`).
3. Legendre inversion $\theta = \Theta(\Delta, d, \bar{y}, \bar{z})$ and equivalence between
   Eq. (18) and Eq. (19) (`gr2LHS`, `gr2RHS`, `IsGR2At`, `IsGR2SolOn`,
   `isGR1At_iff_isGR2At`).

## Main declarations

* `Papers.«arxiv-0903.4440».pderivZBar_pderivYBar_iff`, `barIntegrability_eq_expansion`:
  bar-integrability in exponential $(R, \Delta)$ and hodograph variables.
* `Papers.«arxiv-0903.4440».gr1LHS`, `gr1RHS`, `IsGR1At`, `IsGR1SolOn`,
  `barIntegrability_iff_isGR1At`: Eq. (18) and its equivalence with bar-integrability.
* `Papers.«arxiv-0903.4440».gr2LHS`, `gr2RHS`, `IsGR2At`, `IsGR2SolOn`,
  `isGR1At_iff_isGR2At`: Eq. (19) and its equivalence with Eq. (18) under Legendre
  inversion.

## Source correspondence

Corresponds to `main.tex` (lines 267--300):
- Section 5, Eqs. (17) and (18) (lines 267--287):
  `pderivZBar_pderivYBar_iff`, `barIntegrability_eq_expansion`, `gr1LHS`, `gr1RHS`,
  `IsGR1At`, `IsGR1SolOn`, `barIntegrability_iff_isGR1At`.
- Section 5, Eq. (19) (lines 294--300):
  `gr2LHS`, `gr2RHS`, `IsGR2At`, `IsGR2SolOn`, `isGR1At_iff_isGR2At`.

## Formalization notes

In `main.tex` (`arXiv:0903.4440v1`), Eq. (17) at
`main.tex:278` writes `\ln \Delta_\theta` over $\mathbb{C}$, which on the real branch
$e^{-R} = -\Delta_\theta > 0$ corresponds to $\ln(-\Delta_\theta)$
(`barIntegrability_eq_expansion`).
At `main.tex:290`, the reduced equation for $\theta_{\bar z} = \theta_{\bar y} = 0$ prints
$e^{3\Delta}(e^{-\Delta})_{\theta,\bar z} = (e^\Delta)_{\theta,\bar y}$ (the signed form
with a minus sign on the right-hand side is addressed in the downstream reduced-bar modules).
At `main.tex:298`, Eq. (19) contains an unmatched closing parenthesis
`\Theta_{\Delta,\bar y})`, formalized as `\Theta_{\Delta,\bar y}` (`gr2RHS`).
-/

@[expose] public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Private hodograph and exponential-derivative helpers -/

/-- Helper computing `pderiv i (pderivYBar v)` and `pderiv i (pderivZBar v)` under
`IsExpBarParamOn v R Δ U`. -/
private lemma pderiv_expBar_eq {v R Δ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hexp : IsExpBarParamOn v R Δ U) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (hR : DifferentiableAt ℝ R x) (hΔ : DifferentiableAt ℝ Δ x) (i : Fin 4) :
    pderiv i (pderivYBar v) x =
      ((pderiv i R x + pderiv i Δ x) / 2) * Real.exp ((R x + Δ x) / 2) ∧
    pderiv i (pderivZBar v) x =
      ((pderiv i R x - pderiv i Δ x) / 2) * Real.exp ((R x - Δ x) / 2) := by
  have hc1 := pderiv_congr_on hU (fun u hu ↦ (hexp u hu).1) hx i
  have hc2 := pderiv_congr_on hU (fun u hu ↦ (hexp u hu).2) hx i
  have hhalf (f : (Fin 4 → ℝ) → ℝ) (hf : DifferentiableAt ℝ f x) :
      DifferentiableAt ℝ (fun u ↦ f u / 2) x ∧
        pderiv i (fun u ↦ f u / 2) x = pderiv i f x / 2 := by
    have heq : (fun u ↦ f u / 2) = (fun u ↦ (1 / 2 : ℝ) * f u) := funext fun u ↦ by ring
    refine ⟨by simpa only [heq] using hf.const_mul (1 / 2), ?_⟩
    rw [heq, pderiv_const_mul (1 / 2) hf i]
    ring
  obtain ⟨hd1, hp1⟩ := hhalf (fun u ↦ R u + Δ u) (hR.fun_add hΔ)
  obtain ⟨hd2, hp2⟩ := hhalf (fun u ↦ R u - Δ u) (hR.fun_sub hΔ)
  rw [hc1, hc2, pderiv_exp hd1 i, pderiv_exp hd2 i, hp1, hp2, pderiv_add hR hΔ i,
    pderiv_sub hR hΔ i]
  exact ⟨by ring, by ring⟩

/-- Differentiability of the components of `hodographCoords θ` when `x 0 ≠ 0`. -/
private lemma hodographCoords_differentiableAt {θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hx0 : x 0 ≠ 0) (hθ : DifferentiableAt ℝ θ x) (j : Fin 4) :
    DifferentiableAt ℝ (fun u ↦ hodographCoords θ u j) x := by
  have hp (k : Fin 4) : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u k) x :=
    differentiableAt_pi.mp differentiableAt_id k
  fin_cases j
  · exact hθ
  · change DifferentiableAt ℝ (fun u ↦ u 1 / u 0) x
    have hinv : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ (u 0)⁻¹) x :=
      ((hasDerivAt_inv hx0).comp_hasFDerivAt x (hp 0).hasFDerivAt).differentiableAt
    simpa only [div_eq_mul_inv] using (hp 1).fun_mul hinv
  · exact hp 2
  · exact hp 3

/-- Partial derivatives of `u ↦ u 1 / u 0` at `x` with `x 0 ≠ 0`. -/
private lemma pderiv_div_coords {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (i : Fin 4) :
    pderiv i (fun u : Fin 4 → ℝ ↦ u 1 / u 0) x =
      match i.val with
      | 0 => -(x 1 / x 0 ^ 2)
      | 1 => 1 / x 0
      | _ => 0 := by
  have hp0 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 0) x :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) 0
  have hp1 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 1) x :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) 1
  rw [pderiv_div hp1 hp0 hx0 i, pderiv_proj, pderiv_proj]
  fin_cases i <;> simp <;> field_simp [hx0]

/-- Chain rule for `pderiv i (fun u ↦ F (hodographCoords θ u)) x`. -/
private lemma pderiv_comp_hodograph {F θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hF : DifferentiableAt ℝ F (hodographCoords θ x))
    (i : Fin 4) :
    pderiv i (fun u ↦ F (hodographCoords θ u)) x =
      pderiv 0 F (hodographCoords θ x) * pderiv i θ x +
        pderiv 1 F (hodographCoords θ x) * pderiv i (fun u ↦ u 1 / u 0) x +
        pderiv 2 F (hodographCoords θ x) * (if 2 = i then 1 else 0) +
        pderiv 3 F (hodographCoords θ x) * (if 3 = i then 1 else 0) := by
  rw [pderiv_comp_four hF (hodographCoords_differentiableAt hx0 hθ) i]
  simp only [hodographCoords_zero, hodographCoords_one, hodographCoords_two, hodographCoords_three,
    pderiv_proj]

/-! ### Bar-integrability and Eqs. (17), (18) -/

/-- Under `IsExpBarParamOn v R Δ U`, the mixed-partial compatibility
$v_{\bar{y},\bar{z}} = v_{\bar{z},\bar{y}}$ is equivalent to
$e^\Delta (R_{\bar{z}} + \Delta_{\bar{z}}) = R_{\bar{y}} - \Delta_{\bar{y}}$. -/
theorem pderivZBar_pderivYBar_iff {v R Δ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hexp : IsExpBarParamOn v R Δ U)
    (hR : DifferentiableAt ℝ R x) (hΔ : DifferentiableAt ℝ Δ x) :
    pderivZBar (pderivYBar v) x = pderivYBar (pderivZBar v) x ↔
      Real.exp (Δ x) * (pderivZBar R x + pderivZBar Δ x) = pderivYBar R x - pderivYBar Δ x := by
  have h1 := (pderiv_expBar_eq hU hexp hx hR hΔ 3).1
  have h2 := (pderiv_expBar_eq hU hexp hx hR hΔ 2).2
  rw [pderivZBar_eq (pderivYBar v), pderivYBar_eq (pderivZBar v), h1, h2]
  simp only [← pderivYBar_eq, ← pderivZBar_eq]
  have hex : Real.exp ((R x + Δ x) / 2) = Real.exp (Δ x) * Real.exp ((R x - Δ x) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : Real.exp ((R x - Δ x) / 2) ≠ 0 := Real.exp_ne_zero _
  rw [hex]
  constructor
  · intro h
    have hmul : Real.exp ((R x - Δ x) / 2) *
        (Real.exp (Δ x) * (pderivZBar R x + pderivZBar Δ x) -
          (pderivYBar R x - pderivYBar Δ x)) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hpos]
  · intro h
    linear_combination (1 / 2) * Real.exp ((R x - Δ x) / 2) * h

private lemma pderiv_R_h_of_exp_neg {R_h Δ_h : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hV : IsOpen V) (hΔh : ContDiffOn ℝ 2 Δ_h V)
    (h!! : ∀ p ∈ V, Real.exp (-R_h p) = -pderiv 0 Δ_h p) {q : Fin 4 → ℝ} (hq : q ∈ V)
    (i : Fin 4) :
    pderiv 0 Δ_h q < 0 ∧
      pderiv i R_h q = -(pderiv i (pderiv 0 Δ_h) q / pderiv 0 Δ_h q) ∧
      pderiv i R_h q = -pderiv i (fun p ↦ Real.log (-pderiv 0 Δ_h p)) q := by
  have hneg : pderiv 0 Δ_h q < 0 := by
    have hpos : 0 < -pderiv 0 Δ_h q := by rw [← h!! q hq]; exact Real.exp_pos _
    linarith
  have hRlog : ∀ p ∈ V, R_h p = -Real.log (-pderiv 0 Δ_h p) := fun p hp ↦ by
    have hlog := congrArg Real.log (h!! p hp)
    rw [Real.log_exp] at hlog
    linarith
  have hc := pderiv_congr_on hV hRlog hq i
  have hd0 := differentiableAt_pderiv_of_contDiffOn_open hV hΔh hq 0
  have hnegd : DifferentiableAt ℝ (fun p ↦ -pderiv 0 Δ_h p) q := hd0.fun_neg
  have hlogd : pderiv i (fun p ↦ Real.log (-pderiv 0 Δ_h p)) q =
      pderiv i (pderiv 0 Δ_h) q / pderiv 0 Δ_h q := by
    rw [pderiv_log hnegd (neg_ne_zero.mpr hneg.ne) i, pderiv_neg]
    field_simp [hneg.ne]
  rw [hc, pderiv_neg]
  exact ⟨hneg, by rw [hlogd], rfl⟩

/-- Eq. (17) (line 278): chain-rule expansion of $R_{\bar{z}} + \Delta_{\bar{z}}$ and
$R_{\bar{y}} - \Delta_{\bar{y}}$ when $e^{-R_h} = -\Delta_\theta$. -/
theorem barIntegrability_eq_expansion {R R_h Δ Δ_h θ : (Fin 4 → ℝ) → ℝ}
    {U V : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hV : IsOpen V) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (hx0 : x 0 ≠ 0) (hq : hodographCoords θ x ∈ V) (hθ : DifferentiableAt ℝ θ x)
    (hΔh : ContDiffOn ℝ 2 Δ_h V) (hReq : ∀ u ∈ U, R u = R_h (hodographCoords θ u))
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u))
    (h!! : ∀ p ∈ V, Real.exp (-R_h p) = -pderiv 0 Δ_h p) :
    pderiv 0 Δ_h (hodographCoords θ x) < 0 ∧
      (pderivZBar R x + pderivZBar Δ x =
        -pderiv 3 (fun p ↦ Real.log (-pderiv 0 Δ_h p)) (hodographCoords θ x) +
          pderiv 3 Δ_h (hodographCoords θ x) +
          (-pderiv 0 (fun p ↦ Real.log (-pderiv 0 Δ_h p)) (hodographCoords θ x) +
            pderiv 0 Δ_h (hodographCoords θ x)) * pderivZBar θ x) ∧
      (pderivYBar R x - pderivYBar Δ x =
        -pderiv 2 (fun p ↦ Real.log (-pderiv 0 Δ_h p)) (hodographCoords θ x) -
          pderiv 2 Δ_h (hodographCoords θ x) +
          (-pderiv 0 (fun p ↦ Real.log (-pderiv 0 Δ_h p)) (hodographCoords θ x) -
            pderiv 0 Δ_h (hodographCoords θ x)) * pderivYBar θ x) := by
  have ⟨hneg, _, hR0⟩ := pderiv_R_h_of_exp_neg hV hΔh h!! hq 0
  have ⟨_, _, hR2⟩ := pderiv_R_h_of_exp_neg hV hΔh h!! hq 2
  have ⟨_, _, hR3⟩ := pderiv_R_h_of_exp_neg hV hΔh h!! hq 3
  have hΔd := differentiableAt_of_contDiffOn_two hV hΔh hq
  have hRd : DifferentiableAt ℝ R_h (hodographCoords θ x) := by
    have hlogd :
        DifferentiableAt ℝ (fun p ↦ -Real.log (-pderiv 0 Δ_h p)) (hodographCoords θ x) :=
      (((differentiableAt_pderiv_of_contDiffOn_open hV hΔh hq 0).fun_neg).log
        (neg_ne_zero.mpr hneg.ne)).fun_neg
    refine hlogd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hV.mem_nhds hq) fun p hp ↦ ?_)
    have hlog := congrArg Real.log (h!! p hp)
    rw [Real.log_exp] at hlog
    linarith
  have hRz := pderivZBar_comp_hodograph hU hx hx0 hθ hRd hReq
  have hΔz := pderivZBar_comp_hodograph hU hx hx0 hθ hΔd hΔeq
  have hRy := pderivYBar_comp_hodograph hU hx hx0 hθ hRd hReq
  have hΔy := pderivYBar_comp_hodograph hU hx hx0 hθ hΔd hΔeq
  exact ⟨hneg, by rw [hRz, hΔz, hR0, hR3]; ring, by rw [hRy, hΔy, hR0, hR2]; ring⟩

/-- Left-hand side of Eq. (18) (lines 283--284):
$e^{5\Delta} ((e^{-\Delta})_{\theta,\bar{z}}(e^{-\Delta})_{\theta,d} -
(e^{-\Delta})_{\theta,\theta}(e^{-\Delta})_{\bar{z},d})$. -/
noncomputable def gr1LHS (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : ℝ :=
  Real.exp (5 * Δ_h q) *
    (pderiv 0 (pderiv 3 (fun p ↦ Real.exp (-Δ_h p))) q *
      pderiv 0 (pderiv 1 (fun p ↦ Real.exp (-Δ_h p))) q -
     pderiv 0 (pderiv 0 (fun p ↦ Real.exp (-Δ_h p))) q *
      pderiv 3 (pderiv 1 (fun p ↦ Real.exp (-Δ_h p))) q)

/-- Definitional formula for `gr1LHS`. -/
lemma gr1LHS_def (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    gr1LHS Δ_h q =
      Real.exp (5 * Δ_h q) *
        (pderiv 0 (pderiv 3 (fun p ↦ Real.exp (-Δ_h p))) q *
          pderiv 0 (pderiv 1 (fun p ↦ Real.exp (-Δ_h p))) q -
         pderiv 0 (pderiv 0 (fun p ↦ Real.exp (-Δ_h p))) q *
          pderiv 3 (pderiv 1 (fun p ↦ Real.exp (-Δ_h p))) q) := rfl

/-- Right-hand side of Eq. (18) (lines 285--286):
$(e^{\Delta})_{\theta,\bar{y}}(e^{\Delta})_{\theta,d} -
(e^{\Delta})_{\theta,\theta}(e^{\Delta})_{\bar{y},d}$. -/
noncomputable def gr1RHS (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : ℝ :=
  pderiv 0 (pderiv 2 (fun p ↦ Real.exp (Δ_h p))) q *
    pderiv 0 (pderiv 1 (fun p ↦ Real.exp (Δ_h p))) q -
  pderiv 0 (pderiv 0 (fun p ↦ Real.exp (Δ_h p))) q *
    pderiv 2 (pderiv 1 (fun p ↦ Real.exp (Δ_h p))) q

/-- Definitional formula for `gr1RHS`. -/
lemma gr1RHS_def (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    gr1RHS Δ_h q =
      pderiv 0 (pderiv 2 (fun p ↦ Real.exp (Δ_h p))) q *
        pderiv 0 (pderiv 1 (fun p ↦ Real.exp (Δ_h p))) q -
      pderiv 0 (pderiv 0 (fun p ↦ Real.exp (Δ_h p))) q *
        pderiv 2 (pderiv 1 (fun p ↦ Real.exp (Δ_h p))) q := rfl

/-- Pointwise predicate that `Δ_h` satisfies Eq. (18) at `q`. -/
def IsGR1At (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : Prop := gr1LHS Δ_h q = gr1RHS Δ_h q

/-- Definitional unfolding of `IsGR1At`. -/
lemma isGR1At_iff (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    IsGR1At Δ_h q ↔ gr1LHS Δ_h q = gr1RHS Δ_h q := Iff.rfl

/-- `Δ_h` satisfies Eq. (18) on `V` if `IsGR1At Δ_h q` holds for every `q ∈ V`. -/
def IsGR1SolOn (Δ_h : (Fin 4 → ℝ) → ℝ) (V : Set (Fin 4 → ℝ)) : Prop :=
  ∀ q ∈ V, IsGR1At Δ_h q

/-- Definitional unfolding of `IsGR1SolOn`. -/
lemma isGR1SolOn_iff (Δ_h : (Fin 4 → ℝ) → ℝ) (V : Set (Fin 4 → ℝ)) :
    IsGR1SolOn Δ_h V ↔ ∀ q ∈ V, IsGR1At Δ_h q := Iff.rfl

/-- Second partial derivative of `exp ∘ g` for a $C^2$ function `g` on an open set `V`. -/
private lemma pderiv_pderiv_exp {g : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g V) {q : Fin 4 → ℝ} (hq : q ∈ V) (i j : Fin 4) :
    pderiv i (pderiv j (fun p ↦ Real.exp (g p))) q =
      Real.exp (g q) * (pderiv i (pderiv j g) q + pderiv i g q * pderiv j g q) := by
  have hc : pderiv i (pderiv j (fun p ↦ Real.exp (g p))) q =
      pderiv i (fun p ↦ Real.exp (g p) * pderiv j g p) q :=
    pderiv_congr_on hV (fun p hp ↦ pderiv_exp (differentiableAt_of_contDiffOn_two hV hg hp) j) hq i
  have hgd := differentiableAt_of_contDiffOn_two hV hg hq
  rw [hc, pderiv_mul hgd.exp (differentiableAt_pderiv_of_contDiffOn_open hV hg hq j) i,
    pderiv_exp hgd i]
  ring

/-- Polynomial factor of `gr1LHS Δ_h q` after dividing by `exp (3 * Δ_h q)`. -/
private noncomputable def gr1PolyZ (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : ℝ :=
  pderiv 0 (pderiv 3 Δ_h) q * pderiv 0 (pderiv 1 Δ_h) q -
    pderiv 0 (pderiv 0 Δ_h) q * pderiv 3 (pderiv 1 Δ_h) q -
    pderiv 0 Δ_h q * pderiv 1 Δ_h q * pderiv 0 (pderiv 3 Δ_h) q -
    pderiv 0 Δ_h q * pderiv 3 Δ_h q * pderiv 0 (pderiv 1 Δ_h) q +
    pderiv 0 Δ_h q ^ 2 * pderiv 3 (pderiv 1 Δ_h) q +
    pderiv 3 Δ_h q * pderiv 1 Δ_h q * pderiv 0 (pderiv 0 Δ_h) q

/-- Polynomial factor of `gr1RHS Δ_h q` after dividing by `exp (2 * Δ_h q)`. -/
private noncomputable def gr1PolyY (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : ℝ :=
  pderiv 0 (pderiv 2 Δ_h) q * pderiv 0 (pderiv 1 Δ_h) q -
    pderiv 0 (pderiv 0 Δ_h) q * pderiv 2 (pderiv 1 Δ_h) q +
    pderiv 0 Δ_h q * pderiv 1 Δ_h q * pderiv 0 (pderiv 2 Δ_h) q +
    pderiv 0 Δ_h q * pderiv 2 Δ_h q * pderiv 0 (pderiv 1 Δ_h) q -
    pderiv 0 Δ_h q ^ 2 * pderiv 2 (pderiv 1 Δ_h) q -
    pderiv 2 Δ_h q * pderiv 1 Δ_h q * pderiv 0 (pderiv 0 Δ_h) q

/-- Polynomial expansion of `gr1LHS Δ_h q` for $C^2$ `Δ_h` on open `V`. -/
private lemma gr1LHS_eq {Δ_h : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hV : IsOpen V) (hΔh : ContDiffOn ℝ 2 Δ_h V) {q : Fin 4 → ℝ} (hq : q ∈ V) :
    gr1LHS Δ_h q = Real.exp (3 * Δ_h q) * gr1PolyZ Δ_h q := by
  have hneg : ContDiffOn ℝ 2 (fun p ↦ -Δ_h p) V := hΔh.neg
  have hcongr (i j : Fin 4) :
      pderiv i (pderiv j (fun p ↦ -Δ_h p)) q = -pderiv i (pderiv j Δ_h) q := by
    rw [pderiv_congr_on hV (fun p _ ↦ pderiv_neg Δ_h j p) hq i, pderiv_neg]
  have hex : Real.exp (5 * Δ_h q) * (Real.exp (-Δ_h q) * Real.exp (-Δ_h q)) =
      Real.exp (3 * Δ_h q) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [gr1LHS_def, gr1PolyZ, pderiv_pderiv_exp hV hneg hq 0 3, pderiv_pderiv_exp hV hneg hq 0 1,
    pderiv_pderiv_exp hV hneg hq 0 0, pderiv_pderiv_exp hV hneg hq 3 1]
  simp only [hcongr, pderiv_neg]
  linear_combination
    ((-pderiv 0 (pderiv 3 Δ_h) q + (-pderiv 0 Δ_h q) * (-pderiv 3 Δ_h q)) *
      (-pderiv 0 (pderiv 1 Δ_h) q + (-pderiv 0 Δ_h q) * (-pderiv 1 Δ_h q)) -
    (-pderiv 0 (pderiv 0 Δ_h) q + (-pderiv 0 Δ_h q) * (-pderiv 0 Δ_h q)) *
      (-pderiv 3 (pderiv 1 Δ_h) q + (-pderiv 3 Δ_h q) * (-pderiv 1 Δ_h q))) * hex

/-- Polynomial expansion of `gr1RHS Δ_h q` for $C^2$ `Δ_h` on open `V`. -/
private lemma gr1RHS_eq {Δ_h : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hV : IsOpen V) (hΔh : ContDiffOn ℝ 2 Δ_h V) {q : Fin 4 → ℝ} (hq : q ∈ V) :
    gr1RHS Δ_h q = Real.exp (2 * Δ_h q) * gr1PolyY Δ_h q := by
  have hex : Real.exp (Δ_h q) * Real.exp (Δ_h q) = Real.exp (2 * Δ_h q) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [gr1RHS_def, gr1PolyY, pderiv_pderiv_exp hV hΔh hq 0 2, pderiv_pderiv_exp hV hΔh hq 0 1,
    pderiv_pderiv_exp hV hΔh hq 0 0, pderiv_pderiv_exp hV hΔh hq 2 1]
  linear_combination
    ((pderiv 0 (pderiv 2 Δ_h) q + pderiv 0 Δ_h q * pderiv 2 Δ_h q) *
      (pderiv 0 (pderiv 1 Δ_h) q + pderiv 0 Δ_h q * pderiv 1 Δ_h q) -
    (pderiv 0 (pderiv 0 Δ_h) q + pderiv 0 Δ_h q * pderiv 0 Δ_h q) *
      (pderiv 2 (pderiv 1 Δ_h) q + pderiv 2 Δ_h q * pderiv 1 Δ_h q)) * hex

private lemma barIntegrability_alg
    {x0 θ2 θ3 d0 d1 d2 d3 d00 d01 d02 d03 d21 d31 eΔ e2 e3 rZ rY gz gy : ℝ}
    (hd0 : d0 ≠ 0) (hK0 : d01 - x0 ^ 2 * d00 ≠ 0) (he2 : e2 ≠ 0) (he3 : e3 = e2 * eΔ)
    (hd1 : d1 = x0 ^ 2 * d0)
    (h2 : (d01 - x0 ^ 2 * d00) * θ2 = x0 ^ 2 * d02 - d21)
    (h3 : (d01 - x0 ^ 2 * d00) * θ3 = x0 ^ 2 * d03 - d31)
    (hrZ : d0 * rZ = -d03 + d0 * d3 + (-d00 + d0 ^ 2) * θ3)
    (hrY : d0 * rY = -d02 - d0 * d2 + (-d00 - d0 ^ 2) * θ2)
    (hgz : gz = d03 * d01 - d00 * d31 - d0 * d1 * d03 -
      d0 * d3 * d01 + d0 ^ 2 * d31 + d3 * d1 * d00)
    (hgy : gy = d02 * d01 - d00 * d21 + d0 * d1 * d02 +
      d0 * d2 * d01 - d0 ^ 2 * d21 - d2 * d1 * d00) :
    eΔ * rZ = rY ↔ e3 * gz = e2 * gy := by
  have hθz : d0 * (d01 - x0 ^ 2 * d00) * θ3 = d1 * d03 - d0 * d31 := by
    linear_combination d0 * h3 - d03 * hd1
  have hθy : d0 * (d01 - x0 ^ 2 * d00) * θ2 = d1 * d02 - d0 * d21 := by
    linear_combination d0 * h2 - d02 * hd1
  have hJz : d0 * (d0 * (d01 - x0 ^ 2 * d00)) * rZ = -(d0 * gz) := by
    linear_combination d0 * (d01 - x0 ^ 2 * d00) * hrZ + (-d00 + d0 ^ 2) * hθz -
      d00 * (d03 - d0 * d3) * hd1 + d0 * hgz
  have hJy : d0 * (d0 * (d01 - x0 ^ 2 * d00)) * rY = -(d0 * gy) := by
    linear_combination d0 * (d01 - x0 ^ 2 * d00) * hrY + (-d00 - d0 ^ 2) * hθy -
      d00 * (d02 + d0 * d2) * hd1 + d0 * hgy
  have hA0 : d0 * (d0 * (d01 - x0 ^ 2 * d00)) ≠ 0 := mul_ne_zero hd0 (mul_ne_zero hd0 hK0)
  have hB0 : d0 * e2 ≠ 0 := mul_ne_zero hd0 he2
  constructor
  · intro h
    have hm : d0 * e2 * (eΔ * gz - gy) = 0 := by
      linear_combination e2 * (eΔ * hJz - hJy) - e2 * d0 * (d0 * (d01 - x0 ^ 2 * d00)) * h
    have h0 := (mul_eq_zero.mp hm).resolve_left hB0
    linear_combination e2 * h0 + gz * he3
  · intro h
    have hm1 : e2 * (eΔ * gz - gy) = 0 := by linear_combination h - gz * he3
    have h0 := (mul_eq_zero.mp hm1).resolve_left he2
    have hm2 : d0 * (d0 * (d01 - x0 ^ 2 * d00)) * (eΔ * rZ - rY) = 0 := by
      linear_combination (eΔ * hJz - hJy) - d0 * h0
    linarith [(mul_eq_zero.mp hm2).resolve_left hA0]

/-- Eliminating $\theta_{\bar{y}}, \theta_{\bar{z}}$ via $\Delta_d = y^2 \Delta_\theta$
(equivalently $y z = d \Delta_d / \Delta_\theta$) shows that bar-integrability is equivalent to
Eq. (18) at `q = hodographCoords θ x`. -/
theorem barIntegrability_iff_isGR1At {R R_h Δ Δ_h θ : (Fin 4 → ℝ) → ℝ}
    {U V : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hV : IsOpen V) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (hx0 : x 0 ≠ 0) (hq : hodographCoords θ x ∈ V) (hθ : DifferentiableAt ℝ θ x)
    (hΔh : ContDiffOn ℝ 2 Δ_h V) (hReq : ∀ u ∈ U, R u = R_h (hodographCoords θ u))
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u))
    (h!! : ∀ p ∈ V, Real.exp (-R_h p) = -pderiv 0 Δ_h p)
    (hMS3 : ∀ u ∈ U, pderiv 1 Δ_h (hodographCoords θ u) =
      u 0 ^ 2 * pderiv 0 Δ_h (hodographCoords θ u)) :
    (Real.exp (Δ x) * (pderivZBar R x + pderivZBar Δ x) = pderivYBar R x - pderivYBar Δ x) ↔
      IsGR1At Δ_h (hodographCoords θ x) := by
  have hneg := (pderiv_R_h_of_exp_neg hV hΔh h!! hq 0).1
  have hΔd0 := differentiableAt_pderiv_of_contDiffOn_open hV hΔh hq 0
  have hΔd1 := differentiableAt_pderiv_of_contDiffOn_open hV hΔh hq 1
  have hp0 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 0) x :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) 0
  have hp0sq : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 0 ^ 2) x := hp0.pow 2
  have hcomp0 : DifferentiableAt ℝ (fun u ↦ pderiv 0 Δ_h (hodographCoords θ u)) x :=
    hΔd0.comp x (differentiableAt_pi.mpr (hodographCoords_differentiableAt hx0 hθ))
  have hstep (i : Fin 4) :
      pderiv 0 (pderiv 1 Δ_h) (hodographCoords θ x) * pderiv i θ x +
          pderiv 1 (pderiv 1 Δ_h) (hodographCoords θ x) * pderiv i (fun u ↦ u 1 / u 0) x +
          pderiv 2 (pderiv 1 Δ_h) (hodographCoords θ x) * (if 2 = i then 1 else 0) +
          pderiv 3 (pderiv 1 Δ_h) (hodographCoords θ x) * (if 3 = i then 1 else 0) =
        x 0 ^ 2 * (pderiv 0 (pderiv 0 Δ_h) (hodographCoords θ x) * pderiv i θ x +
          pderiv 1 (pderiv 0 Δ_h) (hodographCoords θ x) * pderiv i (fun u ↦ u 1 / u 0) x +
          pderiv 2 (pderiv 0 Δ_h) (hodographCoords θ x) * (if 2 = i then 1 else 0) +
          pderiv 3 (pderiv 0 Δ_h) (hodographCoords θ x) * (if 3 = i then 1 else 0)) +
        (2 * x 0 * (if (0 : Fin 4) = i then 1 else 0)) * pderiv 0 Δ_h (hodographCoords θ x) := by
    have h := pderiv_congr_on hU hMS3 hx i
    rw [pderiv_mul hp0sq hcomp0 i, pderiv_comp_hodograph hx0 hθ hΔd1 i,
      pderiv_comp_hodograph hx0 hθ hΔd0 i, pderiv_sq hp0 i, pderiv_proj] at h
    exact h
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
  rw [pderiv_div_coords hx0 0] at h0; rw [pderiv_div_coords hx0 1] at h1
  rw [pderiv_div_coords hx0 2] at h2; rw [pderiv_div_coords hx0 3] at h3
  simp only [↓reduceIte, Fin.reduceEq, mul_zero, mul_one, add_zero, zero_mul, Fin.val_zero,
    Fin.val_one] at h0 h1 h2 h3
  have hK : (pderiv 0 (pderiv 1 Δ_h) (hodographCoords θ x) -
      x 0 ^ 2 * pderiv 0 (pderiv 0 Δ_h) (hodographCoords θ x)) *
      (x 0 * pderiv 0 θ x + x 1 * pderiv 1 θ x) =
      2 * x 0 ^ 2 * pderiv 0 Δ_h (hodographCoords θ x) := by
    have hm : x 0 * ((pderiv 0 (pderiv 1 Δ_h) (hodographCoords θ x) -
        x 0 ^ 2 * pderiv 0 (pderiv 0 Δ_h) (hodographCoords θ x)) *
        (x 0 * pderiv 0 θ x + x 1 * pderiv 1 θ x) -
        2 * x 0 ^ 2 * pderiv 0 Δ_h (hodographCoords θ x)) = 0 := by
      field_simp [hx0] at h0 h1; linear_combination h0 + x 1 * h1
    linarith [(mul_eq_zero.mp hm).resolve_left hx0]
  have hK0 : pderiv 0 (pderiv 1 Δ_h) (hodographCoords θ x) -
      x 0 ^ 2 * pderiv 0 (pderiv 0 Δ_h) (hodographCoords θ x) ≠ 0 := by
    intro hc; rw [hc, zero_mul] at hK
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx0)) hneg.ne hK.symm
  have hc02 := pderiv_comm_on hV hΔh hq 2 0
  have hc03 := pderiv_comm_on hV hΔh hq 3 0
  obtain ⟨_, hbarZ, hbarY⟩ := barIntegrability_eq_expansion hU hV hx hx0 hq hθ hΔh hReq hΔeq h!!
  have hlog_neg (i : Fin 4) :
      pderiv i (fun p ↦ Real.log (-pderiv 0 Δ_h p)) (hodographCoords θ x) =
        pderiv i (pderiv 0 Δ_h) (hodographCoords θ x) / pderiv 0 Δ_h (hodographCoords θ x) := by
    rw [pderiv_log hΔd0.fun_neg (neg_ne_zero.mpr hneg.ne) i, pderiv_neg]
    field_simp [hneg.ne]
  rw [hlog_neg 0, hlog_neg 3, hc03] at hbarZ
  rw [hlog_neg 0, hlog_neg 2, hc02] at hbarY
  have hrZ : pderiv 0 Δ_h (hodographCoords θ x) * (pderivZBar R x + pderivZBar Δ x) =
      -pderiv 0 (pderiv 3 Δ_h) (hodographCoords θ x) +
        pderiv 0 Δ_h (hodographCoords θ x) * pderiv 3 Δ_h (hodographCoords θ x) +
        (-pderiv 0 (pderiv 0 Δ_h) (hodographCoords θ x) +
          pderiv 0 Δ_h (hodographCoords θ x) ^ 2) * pderivZBar θ x := by
    rw [hbarZ]; field_simp [hneg.ne]
  have hrY : pderiv 0 Δ_h (hodographCoords θ x) * (pderivYBar R x - pderivYBar Δ x) =
      -pderiv 0 (pderiv 2 Δ_h) (hodographCoords θ x) -
        pderiv 0 Δ_h (hodographCoords θ x) * pderiv 2 Δ_h (hodographCoords θ x) +
        (-pderiv 0 (pderiv 0 Δ_h) (hodographCoords θ x) -
          pderiv 0 Δ_h (hodographCoords θ x) ^ 2) * pderivYBar θ x := by
    rw [hbarY]; field_simp [hneg.ne]
  have hex3 : Real.exp (3 * Δ_h (hodographCoords θ x)) =
      Real.exp (2 * Δ_h (hodographCoords θ x)) * Real.exp (Δ x) := by
    rw [hΔeq x hx, ← Real.exp_add]; congr 1; ring
  rw [isGR1At_iff, gr1LHS_eq hV hΔh hq, gr1RHS_eq hV hΔh hq]
  exact barIntegrability_alg hneg.ne hK0 (Real.exp_ne_zero _) hex3 (hMS3 x hx)
    (by rw [pderivYBar_eq, ← hc02]; linarith) (by rw [pderivZBar_eq, ← hc03]; linarith)
    hrZ hrY rfl rfl

/-! ### Legendre inversion $\theta = \Theta(\Delta, d, \bar{y}, \bar{z})$ and Eq. (19) -/

/-- Left-hand side of Eq. (19) (lines 296--297):
$e^\Delta (\Theta_{\Delta,\Delta} \Theta_{d,\bar{z}} - \Theta_{\Delta,d} \Theta_{\Delta,\bar{z}} +
\Theta_\Delta \Theta_{d,\bar{z}})$. -/
noncomputable def gr2LHS (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  Real.exp (r 0) * (pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv 3 Θ) r -
    pderiv 0 (pderiv 1 Θ) r * pderiv 0 (pderiv 3 Θ) r +
    pderiv 0 Θ r * pderiv 1 (pderiv 3 Θ) r)

/-- Definitional formula for `gr2LHS`. -/
lemma gr2LHS_def (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) :
    gr2LHS Θ r = Real.exp (r 0) * (pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv 3 Θ) r -
      pderiv 0 (pderiv 1 Θ) r * pderiv 0 (pderiv 3 Θ) r +
      pderiv 0 Θ r * pderiv 1 (pderiv 3 Θ) r) := rfl

/-- Right-hand side of Eq. (19) (lines 298--299):
$\Theta_{\Delta,\Delta} \Theta_{d,\bar{y}} - \Theta_{\Delta,d} \Theta_{\Delta,\bar{y}} -
\Theta_\Delta \Theta_{d,\bar{y}}$. -/
noncomputable def gr2RHS (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv 2 Θ) r -
    pderiv 0 (pderiv 1 Θ) r * pderiv 0 (pderiv 2 Θ) r -
    pderiv 0 Θ r * pderiv 1 (pderiv 2 Θ) r

/-- Definitional formula for `gr2RHS`. -/
lemma gr2RHS_def (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) :
    gr2RHS Θ r = pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv 2 Θ) r -
      pderiv 0 (pderiv 1 Θ) r * pderiv 0 (pderiv 2 Θ) r -
      pderiv 0 Θ r * pderiv 1 (pderiv 2 Θ) r := rfl

/-- Pointwise predicate that `Θ` satisfies Eq. (19) at `r`. -/
def IsGR2At (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : Prop := gr2LHS Θ r = gr2RHS Θ r

/-- Definitional unfolding of `IsGR2At`. -/
lemma isGR2At_iff (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) :
    IsGR2At Θ r ↔ gr2LHS Θ r = gr2RHS Θ r := Iff.rfl

/-- `Θ` satisfies Eq. (19) on `W` if `IsGR2At Θ r` holds for every `r ∈ W`. -/
def IsGR2SolOn (Θ : (Fin 4 → ℝ) → ℝ) (W : Set (Fin 4 → ℝ)) : Prop :=
  ∀ r ∈ W, IsGR2At Θ r

/-- Definitional unfolding of `IsGR2SolOn`. -/
lemma isGR2SolOn_iff (Θ : (Fin 4 → ℝ) → ℝ) (W : Set (Fin 4 → ℝ)) :
    IsGR2SolOn Θ W ↔ ∀ r ∈ W, IsGR2At Θ r := Iff.rfl

/-- Chain rule for `p ↦ F (vec4 (Θ p) (p 1) (p 2) (p 3))`. -/
private lemma pderiv_comp_thetaInv {F Θ : (Fin 4 → ℝ) → ℝ} {r : Fin 4 → ℝ}
    (hΘ : DifferentiableAt ℝ Θ r) (hF : DifferentiableAt ℝ F (vec4 (Θ r) (r 1) (r 2) (r 3)))
    (i : Fin 4) :
    pderiv i (fun p ↦ F (vec4 (Θ p) (p 1) (p 2) (p 3))) r =
      pderiv 0 F (vec4 (Θ r) (r 1) (r 2) (r 3)) * pderiv i Θ r +
        if i = 0 then 0 else pderiv i F (vec4 (Θ r) (r 1) (r 2) (r 3)) := by
  have hp (k : Fin 4) : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u k) r :=
    differentiableAt_pi.mp differentiableAt_id k
  have hvec : ∀ j, DifferentiableAt ℝ (fun p ↦ vec4 (Θ p) (p 1) (p 2) (p 3) j) r := by
    intro j; fin_cases j <;> [exact hΘ; exact hp 1; exact hp 2; exact hp 3]
  rw [pderiv_comp_four hF hvec i]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three, pderiv_proj]
  fin_cases i <;> simp

private lemma scaled_equiv_neg_alg {e2 e1 t4 pz py gz gy : ℝ} (he2 : e2 ≠ 0) (ht4 : t4 ≠ 0)
    (hpz : pz * t4 = -gz) (hpy : py * t4 = -gy) :
    e2 * e1 * pz = e2 * py ↔ e1 * gz = gy := by
  constructor
  · intro h
    have h0 :=
      (mul_eq_zero.mp (show e2 * (e1 * pz - py) = 0 by linear_combination h)).resolve_left he2
    linarith [show e1 * gz - gy = 0 by linear_combination -t4 * h0 + e1 * hpz - hpy]
  · intro h
    have hm : t4 * (e1 * pz - py) = 0 := by linear_combination e1 * hpz - hpy - h
    linear_combination e2 * (mul_eq_zero.mp hm).resolve_left ht4

/-- Equivalence of Eq. (18) and Eq. (19) under the Legendre inversion
$\Delta_h(\Theta(\Delta, d, \bar{y}, \bar{z}), d, \bar{y}, \bar{z}) = \Delta$. -/
theorem isGR1At_iff_isGR2At {Δ_h Θ : (Fin 4 → ℝ) → ℝ} {V W : Set (Fin 4 → ℝ)}
    (hV : IsOpen V) (hW : IsOpen W) (hΔh : ContDiffOn ℝ 2 Δ_h V) (hΘ : ContDiffOn ℝ 2 Θ W)
    (hmaps : ∀ p ∈ W, vec4 (Θ p) (p 1) (p 2) (p 3) ∈ V)
    (hinv : ∀ p ∈ W, Δ_h (vec4 (Θ p) (p 1) (p 2) (p 3)) = p 0)
    {r : Fin 4 → ℝ} (hr : r ∈ W) :
    IsGR1At Δ_h (vec4 (Θ r) (r 1) (r 2) (r 3)) ↔ IsGR2At Θ r := by
  have hfirst : ∀ p ∈ W, pderiv 0 Θ p ≠ 0 ∧
      pderiv 0 Δ_h (vec4 (Θ p) (p 1) (p 2) (p 3)) = (pderiv 0 Θ p)⁻¹ ∧
      (∀ k : Fin 4, k ≠ 0 → pderiv k Δ_h (vec4 (Θ p) (p 1) (p 2) (p 3)) =
        -(pderiv k Θ p / pderiv 0 Θ p)) := by
    intro p hp
    have hΘp := differentiableAt_of_contDiffOn_two hW hΘ hp
    have hΔp := differentiableAt_of_contDiffOn_two hV hΔh (hmaps p hp)
    have hid (i : Fin 4) : pderiv i (fun u ↦ Δ_h (vec4 (Θ u) (u 1) (u 2) (u 3))) p =
        if (0 : Fin 4) = i then 1 else 0 := by
      rw [pderiv_congr_on hW hinv hp i, pderiv_proj]
    have h0 := hid 0
    rw [pderiv_comp_thetaInv hΘp hΔp 0] at h0
    simp only [↓reduceIte, add_zero] at h0
    have hΘ0 : pderiv 0 Θ p ≠ 0 := fun hc ↦ by rw [hc, mul_zero] at h0; exact zero_ne_one h0
    have hd0 := eq_inv_of_mul_eq_one_left h0
    refine ⟨hΘ0, hd0, fun k hk ↦ ?_⟩
    have hk' := hid k
    rw [pderiv_comp_thetaInv hΘp hΔp k, hd0] at hk'
    have hne : (0 : Fin 4) ≠ k := hk.symm
    simp only [hk, hne, ↓reduceIte] at hk'
    field_simp [hΘ0] at hk' ⊢; linarith
  have hΘ0 := (hfirst r hr).1
  have hΘd := differentiableAt_of_contDiffOn_two hW hΘ hr
  have hΘ1 := differentiableAt_pderiv_of_contDiffOn_open hW hΘ hr
  have hΔ1 := differentiableAt_pderiv_of_contDiffOn_open hV hΔh (hmaps r hr)
  have hd_inv (i : Fin 4) : pderiv i (fun p ↦ (pderiv 0 Θ p)⁻¹) r =
      -(pderiv i (pderiv 0 Θ) r / pderiv 0 Θ r ^ 2) := by rw [pderiv_inv (hΘ1 0) hΘ0 i]; ring
  have hd_div (k i : Fin 4) : pderiv i (fun p ↦ -(pderiv k Θ p / pderiv 0 Θ p)) r =
      -(pderiv i (pderiv k Θ) r * pderiv 0 Θ r - pderiv k Θ r * pderiv i (pderiv 0 Θ) r) /
        pderiv 0 Θ r ^ 2 := by rw [pderiv_neg, pderiv_div (hΘ1 k) (hΘ1 0) hΘ0 i]; ring
  have hs00 : pderiv 0 (pderiv 0 Δ_h) (vec4 (Θ r) (r 1) (r 2) (r 3)) =
      -(pderiv 0 (pderiv 0 Θ) r / pderiv 0 Θ r ^ 3) := by
    have h := pderiv_congr_on hW (fun p hp ↦ (hfirst p hp).2.1) hr 0
    rw [pderiv_comp_thetaInv hΘd (hΔ1 0) 0, hd_inv 0] at h
    simp only [↓reduceIte, add_zero] at h
    field_simp [hΘ0] at h ⊢; linarith
  have hs0i (i : Fin 4) (hi : i ≠ 0) :
      pderiv i (pderiv 0 Δ_h) (vec4 (Θ r) (r 1) (r 2) (r 3)) =
        (pderiv 0 (pderiv 0 Θ) r * pderiv i Θ r - pderiv 0 Θ r * pderiv i (pderiv 0 Θ) r) /
          pderiv 0 Θ r ^ 3 := by
    have h := pderiv_congr_on hW (fun p hp ↦ (hfirst p hp).2.1) hr i
    rw [pderiv_comp_thetaInv hΘd (hΔ1 0) i, hs00, hd_inv i] at h
    simp only [hi, ↓reduceIte] at h
    field_simp [hΘ0] at h ⊢; linarith
  have hs1j (j : Fin 4) (hj : j ≠ 0) :
      pderiv 1 (pderiv j Δ_h) (vec4 (Θ r) (r 1) (r 2) (r 3)) =
        (-pderiv 0 Θ r ^ 2 * pderiv 1 (pderiv j Θ) r +
          pderiv 0 Θ r * pderiv j Θ r * pderiv 1 (pderiv 0 Θ) r -
          pderiv 0 (pderiv 0 Θ) r * pderiv j Θ r * pderiv 1 Θ r +
          pderiv 0 Θ r * pderiv j (pderiv 0 Θ) r * pderiv 1 Θ r) / pderiv 0 Θ r ^ 3 := by
    have h := pderiv_congr_on hW (fun p hp ↦ (hfirst p hp).2.2 j hj) hr 1
    rw [pderiv_comp_thetaInv hΘd (hΔ1 j) 1, hd_div j 1,
      pderiv_comm_on hV hΔh (hmaps r hr) 0 j, hs0i j hj] at h
    simp only [Fin.reduceEq, ↓reduceIte] at h
    field_simp [hΘ0] at h ⊢; linarith
  have hcD := pderiv_comm_on hV hΔh (hmaps r hr)
  have hcT := pderiv_comm_on hW hΘ hr
  have hPZ : gr1PolyZ Δ_h (vec4 (Θ r) (r 1) (r 2) (r 3)) * pderiv 0 Θ r ^ 4 =
      -(pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv 3 Θ) r -
        pderiv 0 (pderiv 1 Θ) r * pderiv 0 (pderiv 3 Θ) r +
        pderiv 0 Θ r * pderiv 1 (pderiv 3 Θ) r) := by
    rw [gr1PolyZ, ← hcD 1 0, ← hcD 3 0, ← hcD 1 3, (hfirst r hr).2.1,
      (hfirst r hr).2.2 1 (by decide), (hfirst r hr).2.2 3 (by decide),
      hs00, hs0i 1 (by decide), hs0i 3 (by decide), hs1j 3 (by decide), hcT 1 0, hcT 3 0]
    field_simp [hΘ0]; ring
  have hPY : gr1PolyY Δ_h (vec4 (Θ r) (r 1) (r 2) (r 3)) * pderiv 0 Θ r ^ 4 =
      -(pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv 2 Θ) r -
        pderiv 0 (pderiv 1 Θ) r * pderiv 0 (pderiv 2 Θ) r -
        pderiv 0 Θ r * pderiv 1 (pderiv 2 Θ) r) := by
    rw [gr1PolyY, ← hcD 1 0, ← hcD 2 0, ← hcD 1 2, (hfirst r hr).2.1,
      (hfirst r hr).2.2 1 (by decide), (hfirst r hr).2.2 2 (by decide),
      hs00, hs0i 1 (by decide), hs0i 2 (by decide), hs1j 2 (by decide), hcT 1 0, hcT 2 0]
    field_simp [hΘ0]; ring
  have hex3 : Real.exp (3 * r 0) = Real.exp (2 * r 0) * Real.exp (r 0) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [isGR1At_iff, gr1LHS_eq hV hΔh (hmaps r hr), gr1RHS_eq hV hΔh (hmaps r hr), hinv r hr,
    hex3, isGR2At_iff, gr2LHS_def, gr2RHS_def]
  exact scaled_equiv_neg_alg (Real.exp_ne_zero _) (pow_ne_zero 4 hΘ0) hPZ hPY

end Papers.arxiv_0903_4440
