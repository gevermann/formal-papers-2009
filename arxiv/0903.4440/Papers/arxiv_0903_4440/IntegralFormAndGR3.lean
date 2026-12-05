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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_0903_4440.Calculus
public import Papers.arxiv_0903_4440.HodographCoordinates
public import Papers.arxiv_0903_4440.HodographGR1GR2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic Ratio Coordinates, Eq. (20), and Integral-of-Motion Form Eq. (21)

Formalizes Section 5 (`main.tex`, lines 236--337) under standard
Lean axioms: $D = \ln d$ (`isGR2At_logD_iff`), dual Eq. (20) (`IsGR3At`,
`isGR2At_iff_isGR3At`), reduced bar-integrability (`IsBarReducedAt`), and Subsection 5.1
operators $L^\pm, L^0$, commutators, and Eq. (21) (`IsGR2AAt`, `IsGR2ASignedAt`).

## Formalization notes

Line 290 writes $e^{3\Delta}(e^{-\Delta})_{\theta,\bar{z}} = (e^\Delta)_{\theta,\bar{y}}$ with a
missing minus sign on the RHS (`IsBarReducedAt`). Subsection 5.1 divides by $(\Theta_\Delta)^{1/2}$;
over $\mathbb{R}$, this corresponds to `IsGR2AAt` ($\Theta_\Delta > 0$) and `IsGR2ASignedAt (-1)`
($\Theta_\Delta < 0$).
-/

public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Logarithmic ratio coordinates $D = \ln d$ and Eq. (15) -/

/-- Inverse logarithmic ratio map $(\theta, D, \bar{y}, \bar{z}) \mapsto
(\theta, e^D, \bar{y}, \bar{z})$. -/
noncomputable def expDCoords (q : Fin 4 → ℝ) : Fin 4 → ℝ := vec4 (q 0) (Real.exp (q 1)) (q 2) (q 3)
lemma expDCoords_def (q) :
    expDCoords q = vec4 (q 0) (Real.exp (q 1)) (q 2) (q 3) := by rw [expDCoords]
@[simp] lemma expDCoords_zero (q) : expDCoords q 0 = q 0 := by rw [expDCoords_def, vec4_zero]
@[simp] lemma expDCoords_one (q) : expDCoords q 1 = Real.exp (q 1) := by simp [expDCoords_def]
@[simp] lemma expDCoords_two (q) : expDCoords q 2 = q 2 := by rw [expDCoords_def, vec4_two]
@[simp] lemma expDCoords_three (q) : expDCoords q 3 = q 3 := by rw [expDCoords_def, vec4_three]
lemma expDCoords_one_pos (q) : 0 < expDCoords q 1 := by rw [expDCoords_one]; exact Real.exp_pos _

/-- Logarithmic ratio map $(\theta, d, \bar{y}, \bar{z}) \mapsto
(\theta, \ln d, \bar{y}, \bar{z})$. -/
noncomputable def logDCoords (p : Fin 4 → ℝ) : Fin 4 → ℝ := vec4 (p 0) (Real.log (p 1)) (p 2) (p 3)
lemma logDCoords_def (p) :
    logDCoords p = vec4 (p 0) (Real.log (p 1)) (p 2) (p 3) := by rw [logDCoords]
@[simp] lemma logDCoords_zero (p) : logDCoords p 0 = p 0 := by rw [logDCoords_def, vec4_zero]
@[simp] lemma logDCoords_one (p) : logDCoords p 1 = Real.log (p 1) := by simp [logDCoords_def]
@[simp] lemma logDCoords_two (p) : logDCoords p 2 = p 2 := by rw [logDCoords_def, vec4_two]
@[simp] lemma logDCoords_three (p) : logDCoords p 3 = p 3 := by rw [logDCoords_def, vec4_three]

lemma expDCoords_logDCoords {p : Fin 4 → ℝ} (hp1 : 0 < p 1) : expDCoords (logDCoords p) = p := by
  ext i; fin_cases i <;> simp [Real.exp_log hp1]
lemma logDCoords_expDCoords (q : Fin 4 → ℝ) : logDCoords (expDCoords q) = q := by
  ext i; fin_cases i <;> simp [Real.log_exp]

lemma contDiff_expDCoords {n : ℕ∞ω} : ContDiff ℝ n expDCoords := by
  rw [show expDCoords = _ from funext expDCoords_def, contDiff_pi]
  intro i; have hpi := contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) (n := n) i
  fin_cases i <;> [exact hpi; exact Real.contDiff_exp.comp hpi; exact hpi; exact hpi]

lemma contDiffOn_logDCoords {n : ℕ∞ω} : ContDiffOn ℝ n logDCoords {p : Fin 4 → ℝ | p 1 ≠ 0} := by
  rw [show logDCoords = _ from funext logDCoords_def, contDiffOn_pi]
  intro i; have hpi := (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) (n := n) i).contDiffOn
    (s := {p : Fin 4 → ℝ | p 1 ≠ 0})
  fin_cases i <;> [exact hpi; exact hpi.log fun _ hp ↦ hp; exact hpi; exact hpi]

lemma continuousOn_logDCoords : ContinuousOn logDCoords {p : Fin 4 → ℝ | p 1 ≠ 0} :=
  (contDiffOn_logDCoords (n := 0)).continuousOn

private lemma differentiableAt_logDCoords {p : Fin 4 → ℝ} (hp1 : p 1 ≠ 0) :
    DifferentiableAt ℝ logDCoords p :=
  ((contDiffOn_logDCoords (n := 1)).contDiffAt (((continuous_apply 1).isOpen_preimage _
    isOpen_compl_singleton).mem_nhds hp1)).differentiableAt one_ne_zero

private lemma pderiv_comp_logDCoords {G : (Fin 4 → ℝ) → ℝ} {p : Fin 4 → ℝ} (hp1 : p 1 ≠ 0)
    (hG : DifferentiableAt ℝ G (logDCoords p)) (i : Fin 4) :
    pderiv i (fun u ↦ G (logDCoords u)) p =
      (if i = 1 then (p 1)⁻¹ else 1) * pderiv i G (logDCoords p) := by
  have hp1d : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 1) p :=
    differentiableAt_pi.mp differentiableAt_id 1
  rw [pderiv_comp_four hG (differentiableAt_pi.mp (differentiableAt_logDCoords hp1)) i]
  simp only [logDCoords_zero, logDCoords_one, logDCoords_two, logDCoords_three, pderiv_proj,
    pderiv_log hp1d hp1]
  fin_cases i <;> simp [mul_comm]

/-- Eq. (15): in $D = \ln d$, $\Delta_D / \Delta_\theta = d Y^2 = y z$ when $d = z / y > 0$. -/
theorem hodograph_D_ratio_eq {Δ Δ_h Δ_D Y θ : (Fin 4 → ℝ) → ℝ} {U S : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hS : IsOpen S) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hdpos : 0 < x 1 / x 0) (hq : logDCoords (hodographCoords θ x) ∈ S)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hΔh : DifferentiableAt ℝ Δ_h (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0)
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u))
    (hΔDeq : ∀ q ∈ S, Δ_D q = Δ_h (expDCoords q))
    (hΔ0 : pderiv 0 Δ_h (hodographCoords θ x) ≠ 0)
    (hfsi : pderivY Δ x * pderivZ θ x - pderivZ Δ x * pderivY θ x +
      x 1 * pderivZ Δ x + x 0 * pderivY Δ x = 0) :
    pderiv 1 Δ_D (logDCoords (hodographCoords θ x)) /
        pderiv 0 Δ_D (logDCoords (hodographCoords θ x)) =
      (x 1 / x 0) * Y (hodographCoords θ x) ^ 2 ∧
      pderiv 1 Δ_D (logDCoords (hodographCoords θ x)) /
        pderiv 0 Δ_D (logDCoords (hodographCoords θ x)) = x 0 * x 1 := by
  have hexp := expDCoords_logDCoords (p := hodographCoords θ x)
    (by simpa only [hodographCoords_one] using hdpos)
  have h1d : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 1)
      (logDCoords (hodographCoords θ x)) := differentiableAt_pi.mp differentiableAt_id 1
  have hd (i : Fin 4) : pderiv i Δ_D (logDCoords (hodographCoords θ x)) =
      (if i = 1 then x 1 / x 0 else 1) * pderiv i Δ_h (hodographCoords θ x) := by
    rw [pderiv_congr_on hS hΔDeq hq i, pderiv_comp_four (hexp.symm ▸ hΔh) (differentiableAt_pi.mp
      ((contDiff_expDCoords (n := 1)).differentiable one_ne_zero _)) i]
    simp only [expDCoords_zero, expDCoords_one, expDCoords_two, expDCoords_three, pderiv_proj,
      pderiv_exp h1d, hexp, logDCoords_one, hodographCoords_one, Real.exp_log hdpos]
    fin_cases i <;> simp [mul_comm]
  obtain ⟨h1, h2⟩ := hodograph_q_mul_Y_sq_eq hU hx hx0 hθ hY hΔh hYeq hΔeq hΔ0 hfsi
  rw [hodographCoords_one] at h1 h2; rw [hd 0, hd 1]
  simp only [Fin.reduceEq, ↓reduceIte, one_mul, ← h2]; exact ⟨h1.symm, trivial⟩

private lemma logD_partials {Θ Θ_D : (Fin 4 → ℝ) → ℝ} {W S : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hS : IsOpen S) (hpos : ∀ u ∈ W, 0 < u 1) (hmaps : ∀ u ∈ W, logDCoords u ∈ S)
    (hΘD : ContDiffOn ℝ 2 Θ_D S) (heq : ∀ u ∈ W, Θ u = Θ_D (logDCoords u)) {p : Fin 4 → ℝ}
    (hp : p ∈ W) : pderiv 0 Θ p = pderiv 0 Θ_D (logDCoords p) ∧
      pderiv 0 (pderiv 1 Θ) p = (p 1)⁻¹ * pderiv 0 (pderiv 1 Θ_D) (logDCoords p) ∧
      ∀ {j : Fin 4}, j ≠ 1 → ∀ i : Fin 4, pderiv i (pderiv j Θ) p =
        (if i = 1 then (p 1)⁻¹ else 1) * pderiv i (pderiv j Θ_D) (logDCoords p) := by
  have hp1 := (hpos p hp).ne'
  have hfirst (j : Fin 4) : ∀ u ∈ W, pderiv j Θ u =
      (if j = 1 then (u 1)⁻¹ else 1) * pderiv j Θ_D (logDCoords u) := fun u hu ↦ by
    rw [pderiv_congr_on hW heq hu j, pderiv_comp_logDCoords (hpos u hu).ne'
      (differentiableAt_of_contDiffOn_two hS hΘD (hmaps u hu)) j]
  refine ⟨by simpa using hfirst 0 p hp, ?_, fun {j} hj i ↦ ?_⟩
  · have hp1d : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 1) p :=
      differentiableAt_pi.mp differentiableAt_id 1
    have hD1 := differentiableAt_pderiv_of_contDiffOn_open hS hΘD (hmaps p hp) 1
    have hcomp : DifferentiableAt ℝ (fun u ↦ pderiv 1 Θ_D (logDCoords u)) p :=
      hD1.comp p (differentiableAt_logDCoords hp1)
    rw [pderiv_congr_on hW (fun u hu ↦ by simpa using hfirst 1 u hu) hp 0,
      pderiv_mul (hp1d.fun_inv hp1) hcomp 0, pderiv_inv hp1d hp1 0, pderiv_proj,
      pderiv_comp_logDCoords hp1 hD1 0]; simp
  · rw [pderiv_congr_on hW (fun u hu ↦ by simpa [hj] using hfirst j u hu) hp i]
    exact pderiv_comp_logDCoords hp1
      (differentiableAt_pderiv_of_contDiffOn_open hS hΘD (hmaps p hp) j) i

/-- Left-hand side of Eq. (19) scales by `(p 1)⁻¹` under $D = \ln d$. -/
theorem gr2LHS_logD {Θ Θ_D : (Fin 4 → ℝ) → ℝ} {W S : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hS : IsOpen S) (hpos : ∀ u ∈ W, 0 < u 1) (hmaps : ∀ u ∈ W, logDCoords u ∈ S)
    (hΘD : ContDiffOn ℝ 2 Θ_D S) (heq : ∀ u ∈ W, Θ u = Θ_D (logDCoords u))
    {p : Fin 4 → ℝ} (hp : p ∈ W) : gr2LHS Θ p = (p 1)⁻¹ * gr2LHS Θ_D (logDCoords p) := by
  obtain ⟨h0, h01, hne⟩ := logD_partials hW hS hpos hmaps hΘD heq hp
  rw [gr2LHS_def, gr2LHS_def, h0, hne (j := 0) (by decide) 0, h01, hne (j := 3) (by decide) 0,
    hne (j := 3) (by decide) 1, logDCoords_zero]
  simp only [Fin.reduceEq, ↓reduceIte, one_mul]; ring

/-- Right-hand side of Eq. (19) scales by `(p 1)⁻¹` under $D = \ln d$. -/
theorem gr2RHS_logD {Θ Θ_D : (Fin 4 → ℝ) → ℝ} {W S : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hS : IsOpen S) (hpos : ∀ u ∈ W, 0 < u 1) (hmaps : ∀ u ∈ W, logDCoords u ∈ S)
    (hΘD : ContDiffOn ℝ 2 Θ_D S) (heq : ∀ u ∈ W, Θ u = Θ_D (logDCoords u))
    {p : Fin 4 → ℝ} (hp : p ∈ W) : gr2RHS Θ p = (p 1)⁻¹ * gr2RHS Θ_D (logDCoords p) := by
  obtain ⟨h0, h01, hne⟩ := logD_partials hW hS hpos hmaps hΘD heq hp
  rw [gr2RHS_def, gr2RHS_def, h0, hne (j := 0) (by decide) 0, h01, hne (j := 2) (by decide) 0,
    hne (j := 2) (by decide) 1]; simp only [Fin.reduceEq, ↓reduceIte, one_mul]; ring

/-- Invariance of Eq. (19) under the logarithmic ratio coordinate change $D = \ln d$. -/
theorem isGR2At_logD_iff {Θ Θ_D : (Fin 4 → ℝ) → ℝ} {W S : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hS : IsOpen S) (hpos : ∀ u ∈ W, 0 < u 1) (hmaps : ∀ u ∈ W, logDCoords u ∈ S)
    (hΘD : ContDiffOn ℝ 2 Θ_D S) (heq : ∀ u ∈ W, Θ u = Θ_D (logDCoords u))
    {p : Fin 4 → ℝ} (hp : p ∈ W) : IsGR2At Θ p ↔ IsGR2At Θ_D (logDCoords p) := by
  rw [isGR2At_iff, isGR2At_iff, gr2LHS_logD hW hS hpos hmaps hΘD heq hp,
    gr2RHS_logD hW hS hpos hmaps hΘD heq hp]; exact mul_right_inj' (inv_ne_zero (hpos p hp).ne')

/-! ### Eq. (20) in variables $d = D(\Delta, \theta, \bar{y}, \bar{z})$ -/

/-- The $3 \times 3$ matrix on the left-hand side of Eq. (20) (lines 303--305). -/
noncomputable def gr3LHSMatrix (D : (Fin 4 → ℝ) → ℝ) (s : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![pderiv 3 D s, pderiv 0 D s, pderiv 1 D s;
     pderiv 0 (pderiv 3 D) s, pderiv 0 (pderiv 0 D) s + pderiv 0 D s, pderiv 0 (pderiv 1 D) s;
     pderiv 1 (pderiv 3 D) s, pderiv 1 (pderiv 0 D) s, pderiv 1 (pderiv 1 D) s]
lemma gr3LHSMatrix_def (D s) : gr3LHSMatrix D s = !![pderiv 3 D s, pderiv 0 D s, pderiv 1 D s;
    pderiv 0 (pderiv 3 D) s, pderiv 0 (pderiv 0 D) s + pderiv 0 D s, pderiv 0 (pderiv 1 D) s;
    pderiv 1 (pderiv 3 D) s, pderiv 1 (pderiv 0 D) s, pderiv 1 (pderiv 1 D) s] := by
  rw [gr3LHSMatrix]

/-- The $3 \times 3$ matrix on the right-hand side of Eq. (20) (lines 306--308). -/
noncomputable def gr3RHSMatrix (D : (Fin 4 → ℝ) → ℝ) (s : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![pderiv 2 D s, pderiv 0 D s, pderiv 1 D s;
     pderiv 0 (pderiv 2 D) s, pderiv 0 (pderiv 0 D) s - pderiv 0 D s, pderiv 0 (pderiv 1 D) s;
     pderiv 1 (pderiv 2 D) s, pderiv 1 (pderiv 0 D) s, pderiv 1 (pderiv 1 D) s]
lemma gr3RHSMatrix_def (D s) : gr3RHSMatrix D s = !![pderiv 2 D s, pderiv 0 D s, pderiv 1 D s;
    pderiv 0 (pderiv 2 D) s, pderiv 0 (pderiv 0 D) s - pderiv 0 D s, pderiv 0 (pderiv 1 D) s;
    pderiv 1 (pderiv 2 D) s, pderiv 1 (pderiv 0 D) s, pderiv 1 (pderiv 1 D) s] := by
  rw [gr3RHSMatrix]

/-- Left-hand side of Eq. (20): $e^\Delta \det(\mathrm{gr3LHSMatrix}\ D\ s)$. -/
noncomputable def gr3LHS (D : (Fin 4 → ℝ) → ℝ) (s : Fin 4 → ℝ) : ℝ :=
  Real.exp (s 0) * (gr3LHSMatrix D s).det
lemma gr3LHS_def (D s) : gr3LHS D s = Real.exp (s 0) * (gr3LHSMatrix D s).det := by rw [gr3LHS]
/-- Right-hand side of Eq. (20): $\det(\mathrm{gr3RHSMatrix}\ D\ s)$. -/
noncomputable def gr3RHS (D : (Fin 4 → ℝ) → ℝ) (s : Fin 4 → ℝ) : ℝ := (gr3RHSMatrix D s).det
lemma gr3RHS_def (D s) : gr3RHS D s = (gr3RHSMatrix D s).det := by rw [gr3RHS]
/-- Pointwise predicate that `D` satisfies Eq. (20) at `s`. -/
def IsGR3At (D : (Fin 4 → ℝ) → ℝ) (s : Fin 4 → ℝ) : Prop := gr3LHS D s = gr3RHS D s
lemma isGR3At_iff (D s) : IsGR3At D s ↔ gr3LHS D s = gr3RHS D s := Iff.rfl
/-- `D` satisfies Eq. (20) on `S` if `IsGR3At D s` holds for every `s ∈ S`. -/
def IsGR3SolOn (D : (Fin 4 → ℝ) → ℝ) (S : Set (Fin 4 → ℝ)) : Prop := ∀ s ∈ S, IsGR3At D s
lemma isGR3SolOn_iff (D S) : IsGR3SolOn D S ↔ ∀ s ∈ S, IsGR3At D s := Iff.rfl

private noncomputable def gr3Mat (sgn : ℝ) (m : Fin 4) (D : (Fin 4 → ℝ) → ℝ) (s : Fin 4 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![pderiv m D s, pderiv 0 D s, pderiv 1 D s;
     pderiv 0 (pderiv m D) s, pderiv 0 (pderiv 0 D) s + sgn * pderiv 0 D s, pderiv 0 (pderiv 1 D) s;
     pderiv 1 (pderiv m D) s, pderiv 1 (pderiv 0 D) s, pderiv 1 (pderiv 1 D) s]

private lemma det_fin3_explicit (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    (!![a00, a01, a02; a10, a11, a12; a20, a21, a22] : Matrix (Fin 3) (Fin 3) ℝ).det =
      a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +
        a02 * a10 * a21 - a02 * a11 * a20 := by rw [Matrix.det_fin_three]; rfl

private lemma pderiv_comp_dInv {F Θ : (Fin 4 → ℝ) → ℝ} {r : Fin 4 → ℝ}
    (hΘ : DifferentiableAt ℝ Θ r) (hF : DifferentiableAt ℝ F (vec4 (r 0) (Θ r) (r 2) (r 3)))
    (i : Fin 4) : pderiv i (fun p ↦ F (vec4 (p 0) (Θ p) (p 2) (p 3))) r =
      pderiv 1 F (vec4 (r 0) (Θ r) (r 2) (r 3)) * pderiv i Θ r +
        if i = 1 then 0 else pderiv i F (vec4 (r 0) (Θ r) (r 2) (r 3)) := by
  rw [pderiv_comp_four hF (fun j ↦ by
    have hp := differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id r)
    fin_cases j <;> [exact hp 0; exact hΘ; exact hp 2; exact hp 3]) i]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three, pderiv_proj]
  fin_cases i <;> simp [add_comm]

private lemma gr2_gr3_equiv_alg {e0 t4 gl gr dl dr : ℝ} (ht4 : t4 ≠ 0)
    (hL : dl * t4 = -gl) (hR : dr * t4 = -gr) : e0 * gl = gr ↔ e0 * dl = dr := by
  have h : t4 * (e0 * dl - dr) = -(e0 * gl - gr) := by linear_combination e0 * hL - hR
  rw [← sub_eq_zero, ← neg_eq_zero, ← h, mul_eq_zero, or_iff_right ht4, sub_eq_zero]

private lemma gr3_det_eq {Θ D : (Fin 4 → ℝ) → ℝ} {W S : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hS : IsOpen S) (hΘ : ContDiffOn ℝ 2 Θ W) (hD : ContDiffOn ℝ 2 D S)
    (hmaps : ∀ p ∈ W, vec4 (p 0) (Θ p) (p 2) (p 3) ∈ S)
    (hinv : ∀ p ∈ W, D (vec4 (p 0) (Θ p) (p 2) (p 3)) = p 1) {r : Fin 4 → ℝ} (hr : r ∈ W)
    (m : Fin 4) (hm : m ≠ 1) (sgn : ℝ) :
    pderiv 1 Θ r ≠ 0 ∧ (gr3Mat sgn m D (vec4 (r 0) (Θ r) (r 2) (r 3))).det * pderiv 1 Θ r ^ 4 =
      -(pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv m Θ) r -
        pderiv 0 (pderiv 1 Θ) r * pderiv 0 (pderiv m Θ) r +
        sgn * pderiv 0 Θ r * pderiv 1 (pderiv m Θ) r) := by
  have hfirst : ∀ p ∈ W, pderiv 1 Θ p ≠ 0 ∧ pderiv 1 D (vec4 (p 0) (Θ p) (p 2) (p 3)) =
      (pderiv 1 Θ p)⁻¹ ∧ ∀ k ≠ 1, pderiv k D (vec4 (p 0) (Θ p) (p 2) (p 3)) =
      -(pderiv k Θ p / pderiv 1 Θ p) := fun p hp ↦ by
    have hc (i : Fin 4) := (by rw [pderiv_congr_on hW hinv hp i, pderiv_proj] :
      (if (1 : Fin 4) = i then (1 : ℝ) else 0) = _).trans (pderiv_comp_dInv
      (differentiableAt_of_contDiffOn_two hW hΘ hp)
      (differentiableAt_of_contDiffOn_two hS hD (hmaps p hp)) i)
    have h1 := hc 1; simp only [↓reduceIte, add_zero] at h1
    have hΘ1p : pderiv 1 Θ p ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact one_ne_zero h1
    refine ⟨hΘ1p, eq_inv_of_mul_eq_one_left h1.symm, fun k hk ↦ ?_⟩
    have hk' := hc k; simp only [eq_inv_of_mul_eq_one_left h1.symm, hk, hk.symm, ↓reduceIte] at hk'
    field_simp [hΘ1p] at hk' ⊢; linarith
  have hΘ1 := (hfirst r hr).1; have hΘd := differentiableAt_of_contDiffOn_two hW hΘ hr
  have hΘp := differentiableAt_pderiv_of_contDiffOn_open hW hΘ hr
  have hDp := differentiableAt_pderiv_of_contDiffOn_open hS hD (hmaps r hr)
  let s := vec4 (r 0) (Θ r) (r 2) (r 3)
  have hs11 : pderiv 1 (pderiv 1 D) s = -(pderiv 1 (pderiv 1 Θ) r / pderiv 1 Θ r ^ 3) := by
    have h := pderiv_congr_on hW (fun p hp ↦ (hfirst p hp).2.1) hr 1
    rw [pderiv_comp_dInv hΘd (hDp 1) 1, pderiv_inv (hΘp 1) hΘ1 1] at h
    simp only [↓reduceIte, add_zero] at h; field_simp [hΘ1] at h ⊢; linarith
  have hs1k (k : Fin 4) (hk : k ≠ 1) : pderiv k (pderiv 1 D) s = (pderiv 1 (pderiv 1 Θ) r *
      pderiv k Θ r - pderiv 1 Θ r * pderiv k (pderiv 1 Θ) r) / pderiv 1 Θ r ^ 3 := by
    have h := pderiv_congr_on hW (fun p hp ↦ (hfirst p hp).2.1) hr k
    rw [pderiv_comp_dInv hΘd (hDp 1) k, hs11, pderiv_inv (hΘp 1) hΘ1 k] at h
    simp only [hk, ↓reduceIte] at h; field_simp [hΘ1] at h ⊢; linarith
  have hs0j (j : Fin 4) (hj : j ≠ 1) : pderiv 0 (pderiv j D) s = (-pderiv 1 Θ r ^ 2 *
      pderiv 0 (pderiv j Θ) r + pderiv 1 Θ r * pderiv j Θ r * pderiv 0 (pderiv 1 Θ) r -
      pderiv 1 (pderiv 1 Θ) r * pderiv j Θ r * pderiv 0 Θ r +
      pderiv 1 Θ r * pderiv j (pderiv 1 Θ) r * pderiv 0 Θ r) / pderiv 1 Θ r ^ 3 := by
    have h := pderiv_congr_on hW (fun p hp ↦ (hfirst p hp).2.2 j hj) hr 0
    rw [pderiv_comp_dInv hΘd (hDp j) 0, pderiv_neg, pderiv_div (hΘp j) (hΘp 1) hΘ1 0,
      pderiv_comm_on hS hD (hmaps r hr) 1 j, hs1k j hj] at h
    simp only [Fin.reduceEq, ↓reduceIte] at h; field_simp [hΘ1] at h ⊢; linarith
  have hcD := pderiv_comm_on hS hD (hmaps r hr); refine ⟨hΘ1, ?_⟩
  rw [gr3Mat, det_fin3_explicit, ← hcD 0 1, hcD 1 m, (hfirst r hr).2.1,
    (hfirst r hr).2.2 0 (by decide), (hfirst r hr).2.2 m hm, hs11, hs1k 0 (by decide),
    hs1k m hm, hs0j 0 (by decide), hs0j m hm, pderiv_comm_on hW hΘ hr m 1]
  field_simp [hΘ1]; ring

/-- Equivalence of Eq. (19) and Eq. (20) under $D(\Delta, \Theta, \bar{y}, \bar{z}) = d$. -/
theorem isGR2At_iff_isGR3At {Θ D : (Fin 4 → ℝ) → ℝ} {W S : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hS : IsOpen S) (hΘ : ContDiffOn ℝ 2 Θ W) (hD : ContDiffOn ℝ 2 D S)
    (hmaps : ∀ p ∈ W, vec4 (p 0) (Θ p) (p 2) (p 3) ∈ S)
    (hinv : ∀ p ∈ W, D (vec4 (p 0) (Θ p) (p 2) (p 3)) = p 1) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    IsGR2At Θ r ↔ IsGR3At D (vec4 (r 0) (Θ r) (r 2) (r 3)) := by
  let s := vec4 (r 0) (Θ r) (r 2) (r 3)
  obtain ⟨hΘ1, hDetL⟩ := gr3_det_eq hW hS hΘ hD hmaps hinv hr 3 (by decide) 1
  obtain ⟨_, hDetR⟩ := gr3_det_eq hW hS hΘ hD hmaps hinv hr 2 (by decide) (-1)
  have hL : gr3LHSMatrix D s = gr3Mat 1 3 D s := by rw [gr3LHSMatrix_def, gr3Mat]; simp
  have hR : gr3RHSMatrix D s = gr3Mat (-1) 2 D s := by
    rw [gr3RHSMatrix_def, gr3Mat]; simp [sub_eq_add_neg]
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hDetL hDetR
  rw [isGR2At_iff, gr2LHS_def, gr2RHS_def, isGR3At_iff, gr3LHS_def, gr3RHS_def, hL, hR, vec4_zero]
  exact gr2_gr3_equiv_alg (pow_ne_zero 4 hΘ1) hDetL hDetR

/-! ### Reduced bar-integrability for $\theta_{\bar{y}} = \theta_{\bar{z}} = 0$ -/

/-- Left-hand side of reduced bar-integrability:
$e^{3\Delta_h} (e^{-\Delta_h})_{\theta,\bar{z}}$. -/
noncomputable def barReducedLHS (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : ℝ :=
  Real.exp (3 * Δ_h q) * pderiv 0 (pderiv 3 (fun p ↦ Real.exp (-Δ_h p))) q
lemma barReducedLHS_def (Δ_h q) : barReducedLHS Δ_h q = Real.exp (3 * Δ_h q) *
    pderiv 0 (pderiv 3 (fun p ↦ Real.exp (-Δ_h p))) q := by rw [barReducedLHS]
/-- Right-hand side of reduced bar-integrability: $-(e^{\Delta_h})_{\theta,\bar{y}}$. -/
noncomputable def barReducedRHS (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : ℝ :=
  -pderiv 0 (pderiv 2 (fun p ↦ Real.exp (Δ_h p))) q
lemma barReducedRHS_def (Δ_h q) :
    barReducedRHS Δ_h q = -pderiv 0 (pderiv 2 (fun p ↦ Real.exp (Δ_h p))) q := by rw [barReducedRHS]
/-- Pointwise reduced bar-integrability:
$e^{3\Delta_h}(e^{-\Delta_h})_{\theta,\bar{z}} = -(e^{\Delta_h})_{\theta,\bar{y}}$. -/
def IsBarReducedAt (Δ_h : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : Prop :=
  barReducedLHS Δ_h q = barReducedRHS Δ_h q
lemma isBarReducedAt_iff (Δ_h q) :
    IsBarReducedAt Δ_h q ↔ barReducedLHS Δ_h q = barReducedRHS Δ_h q := Iff.rfl
/-- `Δ_h` satisfies reduced bar-integrability on `V` if `IsBarReducedAt Δ_h q` holds on `V`. -/
def IsBarReducedSolOn (Δ_h : (Fin 4 → ℝ) → ℝ) (V : Set (Fin 4 → ℝ)) : Prop :=
  ∀ q ∈ V, IsBarReducedAt Δ_h q
lemma isBarReducedSolOn_iff (Δ_h V) :
    IsBarReducedSolOn Δ_h V ↔ ∀ q ∈ V, IsBarReducedAt Δ_h q := Iff.rfl

private lemma pderiv_pderiv_exp_local {g : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)} (hV : IsOpen V)
    (hg : ContDiffOn ℝ 2 g V) {q : Fin 4 → ℝ} (hq : q ∈ V) {i j : Fin 4} :
    pderiv i (pderiv j (fun p ↦ Real.exp (g p))) q =
      Real.exp (g q) * (pderiv i (pderiv j g) q + pderiv i g q * pderiv j g q) := by
  have hgd := differentiableAt_of_contDiffOn_two hV hg hq
  rw [pderiv_congr_on hV (fun p hp ↦ pderiv_exp (differentiableAt_of_contDiffOn_two hV hg hp) j)
    hq i, pderiv_mul hgd.exp (differentiableAt_pderiv_of_contDiffOn_open hV hg hq j) i,
    pderiv_exp hgd i]; ring

private lemma barReduced_eq {Δ_h : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)} (hV : IsOpen V)
    (hΔh : ContDiffOn ℝ 2 Δ_h V) {q : Fin 4 → ℝ} (hq : q ∈ V) :
    barReducedLHS Δ_h q = Real.exp (2 * Δ_h q) *
        (-pderiv 0 (pderiv 3 Δ_h) q + pderiv 0 Δ_h q * pderiv 3 Δ_h q) ∧
      barReducedRHS Δ_h q = Real.exp (Δ_h q) *
        (-pderiv 0 (pderiv 2 Δ_h) q - pderiv 0 Δ_h q * pderiv 2 Δ_h q) := by
  refine ⟨?_, by rw [barReducedRHS_def, pderiv_pderiv_exp_local hV hΔh hq]; ring⟩
  rw [barReducedLHS_def, pderiv_pderiv_exp_local hV hΔh.neg hq,
    pderiv_congr_on hV (fun p _ ↦ pderiv_neg Δ_h 3 p) hq 0, ← mul_assoc, ← Real.exp_add,
    show 3 * Δ_h q + -Δ_h q = 2 * Δ_h q by ring]; simp only [pderiv_neg]; ring

/-- When $\theta_{\bar{y}} = \theta_{\bar{z}} = 0$ and $e^{-R_h} = -\Delta_\theta$,
bar-integrability reduces to `IsBarReducedAt Δ_h (hodographCoords θ x)`. -/
theorem barIntegrability_iff_isBarReducedAt {R R_h Δ Δ_h θ : (Fin 4 → ℝ) → ℝ}
    {U V : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hV : IsOpen V) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (hx0 : x 0 ≠ 0) (hq : hodographCoords θ x ∈ V) (hθ : DifferentiableAt ℝ θ x)
    (hΔh : ContDiffOn ℝ 2 Δ_h V) (hReq : ∀ u ∈ U, R u = R_h (hodographCoords θ u))
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u))
    (h!! : ∀ p ∈ V, Real.exp (-R_h p) = -pderiv 0 Δ_h p)
    (hθYBar : pderivYBar θ x = 0) (hθZBar : pderivZBar θ x = 0) :
    (Real.exp (Δ x) * (pderivZBar R x + pderivZBar Δ x) = pderivYBar R x - pderivYBar Δ x) ↔
      IsBarReducedAt Δ_h (hodographCoords θ x) := by
  obtain ⟨hneg, hbarZ, hbarY⟩ := barIntegrability_eq_expansion hU hV hx hx0 hq hθ hΔh hReq hΔeq h!!
  have hlog (i : Fin 4) : pderiv i (fun p ↦ Real.log (-pderiv 0 Δ_h p)) (hodographCoords θ x) =
      pderiv i (pderiv 0 Δ_h) (hodographCoords θ x) / pderiv 0 Δ_h (hodographCoords θ x) := by
    rw [pderiv_log (differentiableAt_pderiv_of_contDiffOn_open hV hΔh hq 0).fun_neg
      (neg_ne_zero.mpr hneg.ne) i, pderiv_neg]; field_simp [hneg.ne]
  rw [hθZBar, mul_zero, add_zero, hlog 3, pderiv_comm_on hV hΔh hq 3 0] at hbarZ
  rw [hθYBar, mul_zero, add_zero, hlog 2, pderiv_comm_on hV hΔh hq 2 0] at hbarY
  obtain ⟨hBL, hBR⟩ := barReduced_eq hV hΔh hq
  rw [isBarReducedAt_iff, ← sub_eq_zero (a := Real.exp (Δ x) * _),
    ← sub_eq_zero (a := barReducedLHS _ _),
    ← mul_eq_zero_iff_left (mul_ne_zero (Real.exp_ne_zero (Δ_h (hodographCoords θ x))) hneg.ne),
    show Real.exp (Δ_h (hodographCoords θ x)) * pderiv 0 Δ_h (hodographCoords θ x) *
      (Real.exp (Δ x) * (pderivZBar R x + pderivZBar Δ x) - (pderivYBar R x - pderivYBar Δ x)) =
      barReducedLHS Δ_h (hodographCoords θ x) - barReducedRHS Δ_h (hodographCoords θ x) by
      rw [hBL, hBR, hΔeq x hx, hbarZ, hbarY,
        show Real.exp (2 * Δ_h (hodographCoords θ x)) = Real.exp (Δ_h (hodographCoords θ x)) ^ 2
          from by rw [← Real.exp_nat_mul]; ring_nf]; field_simp [hneg.ne]]

/-- When $\Delta_d = Y^2 \Delta_\theta$ with $Y_{\bar{y}} = Y_{\bar{z}} = 0$, Eq. (18) is
equivalent to reduced bar-integrability `IsBarReducedAt Δ_h q`. -/
theorem isGR1At_iff_isBarReducedAt {Δ_h Y : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hV : IsOpen V) {q : Fin 4 → ℝ} (hq : q ∈ V) (hΔh : ContDiffOn ℝ 2 Δ_h V)
    (hY : DifferentiableAt ℝ Y q) (hY2 : pderiv 2 Y q = 0) (hY3 : pderiv 3 Y q = 0)
    (hMS3 : ∀ p ∈ V, pderiv 1 Δ_h p = Y p ^ 2 * pderiv 0 Δ_h p)
    (hYsq0 : pderiv 0 (fun p ↦ Y p ^ 2) q ≠ 0) (hΔ0 : pderiv 0 Δ_h q ≠ 0) :
    IsGR1At Δ_h q ↔ IsBarReducedAt Δ_h q := by
  have hstep (i : Fin 4) : pderiv i (pderiv 1 Δ_h) q =
      pderiv i (fun p ↦ Y p ^ 2) q * pderiv 0 Δ_h q + Y q ^ 2 * pderiv i (pderiv 0 Δ_h) q := by
    rw [pderiv_congr_on hV hMS3 hq i,
      pderiv_mul (hY.fun_pow 2) (differentiableAt_pderiv_of_contDiffOn_open hV hΔh hq 0) i]; ring
  have hdk (k : Fin 4) (hk : pderiv k Y q = 0) :
      pderiv k (pderiv 1 Δ_h) q = Y q ^ 2 * pderiv 0 (pderiv k Δ_h) q := by
    simpa [pderiv_sq hY k, hk, pderiv_comm_on hV hΔh hq k 0] using hstep k
  have hcneg (i j : Fin 4) : pderiv i (pderiv j (fun p ↦ -Δ_h p)) q = -pderiv i (pderiv j Δ_h) q :=
    by rw [pderiv_congr_on hV (fun p _ ↦ pderiv_neg Δ_h j p) hq i, pderiv_neg]
  obtain ⟨hBL, hBR⟩ := barReduced_eq hV hΔh hq
  have hdiff : gr1LHS Δ_h q - gr1RHS Δ_h q = -(pderiv 0 (fun p ↦ Y p ^ 2) q * pderiv 0 Δ_h q *
      Real.exp (Δ_h q)) * (barReducedLHS Δ_h q - barReducedRHS Δ_h q) := by
    rw [gr1LHS_def, gr1RHS_def, hBL, hBR]
    simp_rw [pderiv_pderiv_exp_local hV hΔh.neg hq, pderiv_pderiv_exp_local hV hΔh hq, hcneg,
      pderiv_neg]
    rw [hMS3 q hq, hstep 0, hdk 3 hY3, hdk 2 hY2, Real.exp_neg,
      show Real.exp (2 * Δ_h q) = Real.exp (Δ_h q) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
      show Real.exp (5 * Δ_h q) = Real.exp (Δ_h q) ^ 5 by rw [← Real.exp_nat_mul]; ring_nf]
    field_simp [Real.exp_ne_zero _]; ring
  rw [isGR1At_iff, isBarReducedAt_iff, ← sub_eq_zero (a := gr1LHS Δ_h q),
    ← sub_eq_zero (a := barReducedLHS Δ_h q), hdiff, mul_eq_zero_iff_left
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hYsq0 hΔ0) (Real.exp_ne_zero _)))]

/-! ### Subsection 5.1: Operators $L^\pm, L^0$ and Eq. (21) -/

/-- Differential operator $L^+ = e^{\Delta/2}\partial_{\bar{z}} +
e^{-\Delta/2}\partial_{\bar{y}}$. -/
noncomputable def opLPlus (F : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  Real.exp (r 0 / 2) * pderiv 3 F r + Real.exp (-r 0 / 2) * pderiv 2 F r
lemma opLPlus_def (F) : opLPlus F = fun r ↦ Real.exp (r 0 / 2) * pderiv 3 F r +
    Real.exp (-r 0 / 2) * pderiv 2 F r := funext fun r ↦ by rw [opLPlus]
lemma opLPlus_apply (F r) : opLPlus F r =
    Real.exp (r 0 / 2) * pderiv 3 F r + Real.exp (-r 0 / 2) * pderiv 2 F r := by rw [opLPlus]
/-- Differential operator $L^- = e^{\Delta/2}\partial_{\bar{z}} -
e^{-\Delta/2}\partial_{\bar{y}}$. -/
noncomputable def opLMinus (F : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  Real.exp (r 0 / 2) * pderiv 3 F r - Real.exp (-r 0 / 2) * pderiv 2 F r
lemma opLMinus_def (F) : opLMinus F = fun r ↦ Real.exp (r 0 / 2) * pderiv 3 F r -
    Real.exp (-r 0 / 2) * pderiv 2 F r := funext fun r ↦ by rw [opLMinus]
lemma opLMinus_apply (F r) : opLMinus F r =
    Real.exp (r 0 / 2) * pderiv 3 F r - Real.exp (-r 0 / 2) * pderiv 2 F r := by rw [opLMinus]
/-- Differential operator $L^0 = \partial_\Delta$. -/
noncomputable def opLZero (F : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ := pderiv 0 F r
lemma opLZero_def (F) : opLZero F = fun r ↦ pderiv 0 F r := by funext r; rw [opLZero]
lemma opLZero_apply (F r) : opLZero F r = pderiv 0 F r := by rw [opLZero]

private noncomputable def opLGen (s : ℝ) (F : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  Real.exp (r 0 / 2) * pderiv 3 F r + s * (Real.exp (-r 0 / 2) * pderiv 2 F r)

private lemma opL_gen_props (s : ℝ) {F : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ 2 F W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    DifferentiableAt ℝ (opLGen s F) r ∧ ∀ i : Fin 4, pderiv i (opLGen s F) r =
      (if (0 : Fin 4) = i then (1 / 2) * opLGen (-s) F r else 0) +
        (Real.exp (r 0 / 2) * pderiv i (pderiv 3 F) r +
          s * (Real.exp (-r 0 / 2) * pderiv i (pderiv 2 F) r)) := by
  have hp0 : DifferentiableAt ℝ (fun p : Fin 4 → ℝ ↦ p 0) r :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hexp (c : ℝ) : DifferentiableAt ℝ (fun p : Fin 4 → ℝ ↦ Real.exp (c * p 0)) r ∧
      ∀ i : Fin 4, pderiv i (fun p : Fin 4 → ℝ ↦ Real.exp (c * p 0)) r =
        (if (0 : Fin 4) = i then c else 0) * Real.exp (c * r 0) :=
    ⟨(hp0.const_mul c).exp, fun i ↦ by
      rw [pderiv_exp (hp0.const_mul c) i, pderiv_const_mul c hp0 i, pderiv_proj]
      split_ifs <;> ring⟩
  have hgen : opLGen s F = fun p ↦ Real.exp ((1 / 2 : ℝ) * p 0) * pderiv 3 F p +
      s * (Real.exp (-(1 / 2) * p 0) * pderiv 2 F p) := funext fun p ↦ by
    rw [opLGen, show p 0 / 2 = (1 / 2 : ℝ) * p 0 by ring, show -p 0 / 2 = -(1 / 2) * p 0 by ring]
  have hf := differentiableAt_pderiv_of_contDiffOn_open hW hF hr
  refine ⟨hgen ▸ ((hexp (1 / 2)).1.fun_mul (hf 3)).fun_add
    (((hexp (-(1 / 2))).1.fun_mul (hf 2)).const_mul s), fun i ↦ ?_⟩
  rw [hgen, pderiv_add ((hexp _).1.fun_mul (hf 3)) (((hexp _).1.fun_mul (hf 2)).const_mul s) i,
    pderiv_const_mul s ((hexp _).1.fun_mul (hf 2)) i, pderiv_mul (hexp _).1 (hf 3) i,
    pderiv_mul (hexp _).1 (hf 2) i, (hexp _).2 i, (hexp _).2 i, opLGen,
    show (1 / 2 : ℝ) * r 0 = r 0 / 2 by ring, show -(1 / 2) * r 0 = -r 0 / 2 by ring]
  split_ifs <;> ring

private lemma opLMinus_eq_gen (F) : opLMinus F = opLGen (-1) F :=
  funext fun p ↦ by rw [opLMinus_apply, opLGen]; ring

private lemma pderiv_opLPlus {F : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ 2 F W) {r : Fin 4 → ℝ} (hr : r ∈ W) (i : Fin 4) :
    pderiv i (opLPlus F) r = (if (0 : Fin 4) = i then (1 / 2) * opLMinus F r else 0) +
      (Real.exp (r 0 / 2) * pderiv i (pderiv 3 F) r +
        Real.exp (-r 0 / 2) * pderiv i (pderiv 2 F) r) := by
  rw [show opLPlus F = opLGen 1 F from funext fun p ↦ by rw [opLPlus_apply, opLGen]; ring]
  simpa only [← opLMinus_eq_gen, one_mul] using (opL_gen_props 1 hW hF hr).2 i

private lemma pderiv_opLMinus {F : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ 2 F W) {r : Fin 4 → ℝ} (hr : r ∈ W) (i : Fin 4) :
    pderiv i (opLMinus F) r = (if (0 : Fin 4) = i then (1 / 2) * opLPlus F r else 0) +
      (Real.exp (r 0 / 2) * pderiv i (pderiv 3 F) r -
        Real.exp (-r 0 / 2) * pderiv i (pderiv 2 F) r) := by
  rw [opLMinus_eq_gen]
  simpa only [show opLGen (-(-1)) F r = opLPlus F r by rw [opLGen, opLPlus_apply]; ring,
    neg_one_mul, ← sub_eq_add_neg] using (opL_gen_props (-1) hW hF hr).2 i

/-- Commutator $[L^0, L^+] = \frac{1}{2} L^-$ for $C^2$ functions on an open set `W`. -/
theorem opLZero_opLPlus_comm {F : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    opLZero (opLPlus F) r - opLPlus (opLZero F) r = (1 / 2) * opLMinus F r := by
  rw [opLZero_apply, pderiv_opLPlus hW hF hr 0, opLPlus_apply, opLZero_def,
    pderiv_comm_on hW hF hr 0 3, pderiv_comm_on hW hF hr 0 2]; simp

/-- Commutator $[L^0, L^-] = \frac{1}{2} L^+$ for $C^2$ functions on an open set `W`. -/
theorem opLZero_opLMinus_comm {F : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    opLZero (opLMinus F) r - opLMinus (opLZero F) r = (1 / 2) * opLPlus F r := by
  rw [opLZero_apply, pderiv_opLMinus hW hF hr 0, opLMinus_apply, opLZero_def,
    pderiv_comm_on hW hF hr 0 3, pderiv_comm_on hW hF hr 0 2]; simp

/-- Commutator $[L^+, L^-] = 0$ for $C^2$ functions on an open set `W`. -/
theorem opLPlus_opLMinus_comm {F : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    opLPlus (opLMinus F) r - opLMinus (opLPlus F) r = 0 := by
  rw [opLPlus_apply, opLMinus_apply, pderiv_opLMinus hW hF hr 3, pderiv_opLMinus hW hF hr 2,
    pderiv_opLPlus hW hF hr 3, pderiv_opLPlus hW hF hr 2, pderiv_comm_on hW hF hr 3 2]
  simp only [Fin.reduceEq, ↓reduceIte, zero_add]; ring

/-- $\partial_1$ commutes with $L^-$ for $C^2$ functions on an open set `W`. -/
theorem pderiv_one_opLMinus_comm {F : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    pderiv 1 (opLMinus F) r = opLMinus (pderiv 1 F) r := by
  rw [pderiv_opLMinus hW hF hr 1, opLMinus_apply, pderiv_comm_on hW hF hr 1 3,
    pderiv_comm_on hW hF hr 1 2]; simp

/-- $\partial_1$ commutes with $L^+$ for $C^2$ functions on an open set `W`. -/
theorem pderiv_one_opLPlus_comm {F : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    pderiv 1 (opLPlus F) r = opLPlus (pderiv 1 F) r := by
  rw [pderiv_opLPlus hW hF hr 1, opLPlus_apply, pderiv_comm_on hW hF hr 1 3,
    pderiv_comm_on hW hF hr 1 2]; simp

/-- Compact operator identity for Eq. (19) in terms of $L^\pm$. -/
theorem gr2_eq_opL {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hΘ : ContDiffOn ℝ 2 Θ W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    gr2LHS Θ r - gr2RHS Θ r = Real.exp (r 0 / 2) *
      (pderiv 0 (pderiv 0 Θ) r * opLMinus (pderiv 1 Θ) r -
        pderiv 0 (pderiv 1 Θ) r * opLMinus (pderiv 0 Θ) r +
        pderiv 0 Θ r * opLPlus (pderiv 1 Θ) r) := by
  rw [gr2LHS_def, gr2RHS_def, opLMinus_apply, opLMinus_apply, opLPlus_apply,
    pderiv_comm_on hW hΘ hr 1 3, pderiv_comm_on hW hΘ hr 1 2, pderiv_comm_on hW hΘ hr 0 3,
    pderiv_comm_on hW hΘ hr 0 2, neg_div, Real.exp_neg,
    show Real.exp (r 0) = Real.exp (r 0 / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  field_simp [Real.exp_ne_zero _]; ring

private lemma pderiv_zero_opLMinus_pderiv_one {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hΘ : ContDiffOn ℝ 3 Θ W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    pderiv 0 (opLMinus (pderiv 1 Θ)) r - opLMinus (pderiv 1 (pderiv 0 Θ)) r =
      (1 / 2) * opLPlus (pderiv 1 Θ) r := by
  have h0m := opLZero_opLMinus_comm hW
    (contDiffOn_pderiv_of_open hW (by convert hΘ using 2; norm_num) 1) hr
  rw [opLZero_apply, opLZero_def] at h0m
  rw [← h0m, opLMinus_apply, opLMinus_apply]
  simp only [pderiv_congr_on hW (fun p hp ↦ pderiv_comm_on hW (hΘ.of_le (by norm_num)) hp 0 1) hr]

/-- Line 326 operator form of Eq. (19). -/
theorem gr2_eq_opL_expanded {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hΘ : ContDiffOn ℝ 3 Θ W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    gr2LHS Θ r - gr2RHS Θ r = Real.exp (r 0 / 2) *
      (pderiv 0 (pderiv 0 Θ) r * pderiv 1 (opLMinus Θ) r +
        2 * pderiv 0 Θ r * pderiv 0 (opLMinus (pderiv 1 Θ)) r -
        2 * pderiv 0 Θ r * pderiv 1 (opLMinus (pderiv 0 Θ)) r -
        pderiv 0 (pderiv 1 Θ) r * opLMinus (pderiv 0 Θ) r) := by
  have hΘ2 : ContDiffOn ℝ 2 Θ W := hΘ.of_le (by norm_num)
  have hΘ0 : ContDiffOn ℝ 2 (pderiv 0 Θ) W :=
    contDiffOn_pderiv_of_open hW (by convert hΘ using 2; norm_num) 0
  rw [gr2_eq_opL hW hΘ2 hr, pderiv_one_opLMinus_comm hW hΘ2 hr, pderiv_one_opLMinus_comm hW hΘ0 hr]
  linear_combination -(2 * Real.exp (r 0 / 2) * pderiv 0 Θ r) *
    pderiv_zero_opLMinus_pderiv_one hW hΘ hr

/-- Left-hand side of Eq. (21): $((\Theta_\Delta)^{1/2} (L^- \Theta_d))_\Delta$. -/
noncomputable def gr2ALHS (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  pderiv 0 (fun p ↦ Real.sqrt (pderiv 0 Θ p) * opLMinus (pderiv 1 Θ) p) r
lemma gr2ALHS_def (Θ r) : gr2ALHS Θ r =
    pderiv 0 (fun p ↦ Real.sqrt (pderiv 0 Θ p) * opLMinus (pderiv 1 Θ) p) r := by rw [gr2ALHS]
/-- Right-hand side of Eq. (21): $((\Theta_\Delta)^{1/2} (L^- \Theta_\Delta))_d$. -/
noncomputable def gr2ARHS (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  pderiv 1 (fun p ↦ Real.sqrt (pderiv 0 Θ p) * opLMinus (pderiv 0 Θ) p) r
lemma gr2ARHS_def (Θ r) : gr2ARHS Θ r =
    pderiv 1 (fun p ↦ Real.sqrt (pderiv 0 Θ p) * opLMinus (pderiv 0 Θ) p) r := by rw [gr2ARHS]
/-- Pointwise predicate that `Θ` satisfies Eq. (21) at `r`. -/
def IsGR2AAt (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : Prop := gr2ALHS Θ r = gr2ARHS Θ r
lemma isGR2AAt_iff (Θ r) : IsGR2AAt Θ r ↔ gr2ALHS Θ r = gr2ARHS Θ r := Iff.rfl
/-- `Θ` satisfies Eq. (21) on `W` if `IsGR2AAt Θ r` holds for every `r ∈ W`. -/
def IsGR2ASolOn (Θ : (Fin 4 → ℝ) → ℝ) (W : Set (Fin 4 → ℝ)) : Prop := ∀ r ∈ W, IsGR2AAt Θ r
lemma isGR2ASolOn_iff (Θ W) : IsGR2ASolOn Θ W ↔ ∀ r ∈ W, IsGR2AAt Θ r := Iff.rfl
/-- Signed left-hand side of Eq. (21) using `(s * Θ_Δ)^{1/2}`. -/
noncomputable def gr2ASignedLHS (s : ℝ) (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  pderiv 0 (fun p ↦ Real.sqrt (s * pderiv 0 Θ p) * opLMinus (pderiv 1 Θ) p) r
lemma gr2ASignedLHS_def (s Θ r) : gr2ASignedLHS s Θ r = pderiv 0 (fun p ↦
    Real.sqrt (s * pderiv 0 Θ p) * opLMinus (pderiv 1 Θ) p) r := by rw [gr2ASignedLHS]
/-- Signed right-hand side of Eq. (21) using `(s * Θ_Δ)^{1/2}`. -/
noncomputable def gr2ASignedRHS (s : ℝ) (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : ℝ :=
  pderiv 1 (fun p ↦ Real.sqrt (s * pderiv 0 Θ p) * opLMinus (pderiv 0 Θ) p) r
lemma gr2ASignedRHS_def (s Θ r) : gr2ASignedRHS s Θ r = pderiv 1 (fun p ↦
    Real.sqrt (s * pderiv 0 Θ p) * opLMinus (pderiv 0 Θ) p) r := by rw [gr2ASignedRHS]
/-- Pointwise signed predicate for Eq. (21) with branch sign `s`. -/
def IsGR2ASignedAt (s : ℝ) (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : Prop :=
  gr2ASignedLHS s Θ r = gr2ASignedRHS s Θ r
lemma isGR2ASignedAt_iff (s Θ r) :
    IsGR2ASignedAt s Θ r ↔ gr2ASignedLHS s Θ r = gr2ASignedRHS s Θ r := Iff.rfl
/-- `Θ` satisfies signed Eq. (21) with parameter `s` on `W`. -/
def IsGR2ASignedSolOn (s : ℝ) (Θ : (Fin 4 → ℝ) → ℝ) (W : Set (Fin 4 → ℝ)) : Prop :=
  ∀ r ∈ W, IsGR2ASignedAt s Θ r
lemma isGR2ASignedSolOn_iff (s Θ W) :
    IsGR2ASignedSolOn s Θ W ↔ ∀ r ∈ W, IsGR2ASignedAt s Θ r := Iff.rfl
lemma isGR2ASignedAt_one (Θ r) : IsGR2ASignedAt 1 Θ r ↔ IsGR2AAt Θ r := by
  simp only [isGR2ASignedAt_iff, gr2ASignedLHS_def, gr2ASignedRHS_def, one_mul,
    isGR2AAt_iff, gr2ALHS_def, gr2ARHS_def]

/-- Exact algebraic relation between Eq. (19) and signed Eq. (21) when $s \Theta_\Delta > 0$. -/
theorem gr2ASigned_sub_eq {s : ℝ} {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hΘ : ContDiffOn ℝ 3 Θ W) {r : Fin 4 → ℝ} (hr : r ∈ W)
    (hpos : 0 < s * pderiv 0 Θ r) :
    2 * Real.sqrt (s * pderiv 0 Θ r) * (gr2ASignedLHS s Θ r - gr2ASignedRHS s Θ r) =
      s * Real.exp (-r 0 / 2) * (gr2LHS Θ r - gr2RHS Θ r) := by
  have hΘ2 : ContDiffOn ℝ 2 Θ W := hΘ.of_le (by norm_num)
  have hΘp (j : Fin 4) : ContDiffOn ℝ 2 (pderiv j Θ) W :=
    contDiffOn_pderiv_of_open hW (by convert hΘ using 2; norm_num) j
  have hd0 := differentiableAt_pderiv_of_contDiffOn_three hW hΘ hr 0
  have hL (j : Fin 4) : DifferentiableAt ℝ (opLMinus (pderiv j Θ)) r :=
    (opLMinus_eq_gen _).symm ▸ (opL_gen_props (-1) hW (hΘp j) hr).1
  rw [gr2ASignedLHS_def, gr2ASignedRHS_def, pderiv_mul ((hd0.const_mul s).sqrt hpos.ne') (hL 1) 0,
    pderiv_mul ((hd0.const_mul s).sqrt hpos.ne') (hL 0) 1, pderiv_sqrt (hd0.const_mul s) hpos.ne' 0,
    pderiv_sqrt (hd0.const_mul s) hpos.ne' 1, pderiv_const_mul s hd0 0, pderiv_const_mul s hd0 1,
    eq_add_of_sub_eq (pderiv_zero_opLMinus_pderiv_one hW hΘ hr),
    pderiv_one_opLMinus_comm hW (hΘp 0) hr, pderiv_comm_on hW hΘ2 hr 1 0, gr2_eq_opL hW hΘ2 hr,
    show Real.exp (-r 0 / 2) = (Real.exp (r 0 / 2))⁻¹ by rw [neg_div, Real.exp_neg]]
  field_simp [(Real.sqrt_pos.mpr hpos).ne', Real.exp_ne_zero _]; rw [Real.sq_sqrt hpos.le]; ring

/-- Equivalence of Eq. (19) and signed Eq. (21) when $s \neq 0$ and $s \Theta_\Delta > 0$. -/
theorem isGR2At_iff_isGR2ASignedAt {s : ℝ} {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hΘ : ContDiffOn ℝ 3 Θ W) {r : Fin 4 → ℝ} (hr : r ∈ W)
    (hs : s ≠ 0) (hpos : 0 < s * pderiv 0 Θ r) : IsGR2At Θ r ↔ IsGR2ASignedAt s Θ r := by
  rw [isGR2At_iff, isGR2ASignedAt_iff, ← sub_eq_zero (a := gr2LHS Θ r),
    ← sub_eq_zero (a := gr2ASignedLHS s Θ r),
    ← mul_eq_zero_iff_left (mul_ne_zero hs (Real.exp_ne_zero (-r 0 / 2))),
    ← gr2ASigned_sub_eq hW hΘ hr hpos,
    mul_eq_zero_iff_left (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne')]

/-- Equivalence of Eq. (19) and Eq. (21) on the positive branch $\Theta_\Delta > 0$. -/
theorem isGR2At_iff_isGR2AAt_pos {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hΘ : ContDiffOn ℝ 3 Θ W) {r : Fin 4 → ℝ} (hr : r ∈ W)
    (hpos : 0 < pderiv 0 Θ r) : IsGR2At Θ r ↔ IsGR2AAt Θ r :=
  (isGR2At_iff_isGR2ASignedAt hW hΘ hr one_ne_zero (by simpa only [one_mul] using hpos)).trans
    (isGR2ASignedAt_one Θ r)

/-- Equivalence of Eq. (19) and Eq. (21) on the negative branch $\Theta_\Delta < 0$. -/
theorem isGR2At_iff_isGR2AAt_neg {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW : IsOpen W) (hΘ : ContDiffOn ℝ 3 Θ W) {r : Fin 4 → ℝ} (hr : r ∈ W)
    (hneg : pderiv 0 Θ r < 0) : IsGR2At Θ r ↔ IsGR2ASignedAt (-1) Θ r :=
  isGR2At_iff_isGR2ASignedAt hW hΘ hr (neg_ne_zero.mpr one_ne_zero) (by linarith)

end Papers.arxiv_0903_4440
