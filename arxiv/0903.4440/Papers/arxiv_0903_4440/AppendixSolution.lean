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
public import Papers.arxiv_0903_4440.SimilarityReduction
public import Papers.arxiv_0903_4440.HodographCoordinates
public import Papers.arxiv_0903_4440.HodographGR1GR2
public import Papers.arxiv_0903_4440.ParticularBarIndep6A
public import Papers.arxiv_0903_4440.ParticularBUITMA3

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix Explicit Solution, Hodograph Ratio, and Eqs. (22)/(23) Instantiation

Formalizes the hodograph ratio and square-root identity of Subsection 6.1 and the full explicit
example of the Appendix of `arXiv:0903.4440v1` (`main.tex`, lines
344--409 and 489--506) under standard Lean axioms:

1. **Subsection 6.1 identities**: `barSim_ratio_of_firstOrderRD` derives
   $y z = g_D / g_\theta$ from `IsFirstOrderRDSystemOn` when $\theta = \theta(y, z)$ and
   $\Delta = g(\theta(y, z), \ln(z/y))$; `exp_half_R_add_delta_of_exp_neg_R` verifies
   $v_{\bar{y}} = (\exp(\Delta) / (-\Delta_\theta))^{1/2}$.
2. **Appendix potentials & Eqs. (22)/(19)**: defines `appF`, `appFBar`,
   `appPsi`, and `appTheta`, proves `isBUITOn_appF_appFBar_appPsi`, `isGR2At_appTheta`,
   `isZBarIndepGR2At_appTheta`, and the algebraic inversion `app_expDelta_and_psi_eq`.
3. **Explicit 4D Plebański solution**: defines `appSol` on `appDom`, proves smoothness
   (`contDiffOn_appSol`), first barred partials (`pderivYBar_appSol`, `pderivZBar_appSol`), the
   Plebański equation `isPlebanskiSolOn_appSol` over all of `appDom`, and instantiation of
   `isPlebanskiSolOn_ma3_neg_branch` on `appMatchDom` (`appSol_satisfies_ma3`).

## Formalization notes

Line 367 omits the closing parenthesis in `\exp ({R+\Delta\over 2}`. Lines 493--500 write $d$
interchangeably with $D = \ln(z/y)$. Line 390 writes $\Theta_{\bar{y}} = -\bar{F}_{\bar{y}}$,
whereas compatibility with Eq. (22) requires `+` (`pderiv_two_appTheta`), and line 397
writes $\psi^{1/2}$, which over $\mathbb{R}$ corresponds to the negative-$\psi$ branch
$\sqrt{-\psi}$ (`appSol_satisfies_ma3`).
-/

public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Private calculus helpers -/

private lemma diffAt_proj {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u j) x :=
  differentiableAt_pi.mp differentiableAt_id j

private lemma diffAt_sq {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun u ↦ f u ^ 2) x :=
  hf.pow 2

private lemma diffAt_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    DifferentiableAt ℝ (fun u ↦ f u / g u) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hne)

private lemma diffAt_div_const {n : ℕ} {f : (Fin n → ℝ) → ℝ} (c : ℝ) {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun u ↦ f u / c) x := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

private lemma pderiv_div_const {n : ℕ} {f : (Fin n → ℝ) → ℝ} (c : ℝ) {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i (fun u ↦ f u / c) x = pderiv i f x / c := by
  simpa only [div_eq_mul_inv] using pderiv_mul_const c⁻¹ hf i

private lemma diffAt_comp {m n : ℕ} {F : (Fin m → ℝ) → ℝ} {g : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F (g x))
    (hg : ∀ j, DifferentiableAt ℝ (fun u ↦ g u j) x) :
    DifferentiableAt ℝ (fun u ↦ F (g u)) x :=
  hF.comp x (differentiableAt_pi.mpr hg)

private lemma diffAt_coord2 {n : ℕ} {a b : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (j : Fin 2) :
    DifferentiableAt ℝ (fun u ↦ coord2 (a u) (b u) j) x := by
  fin_cases j <;> assumption

private lemma pderiv_comp_coord2 {n : ℕ} {F : (Fin 2 → ℝ) → ℝ} {a b : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F (coord2 (a x) (b x)))
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (i : Fin n) :
    pderiv i (fun u ↦ F (coord2 (a u) (b u))) x =
      pderiv 0 F (coord2 (a x) (b x)) * pderiv i a x +
        pderiv 1 F (coord2 (a x) (b x)) * pderiv i b x := by
  rw [pderiv_comp_two hF (diffAt_coord2 ha hb) i]
  simp only [coord2_zero, coord2_one]

private lemma contDiff_proj {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ x k) :=
  contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) k

private lemma contDiffOn_simLogD : ContDiffOn ℝ ∞ simLogD simDomain := by
  rw [show simLogD = fun x : Fin 4 → ℝ ↦ Real.log (x 1 / x 0) from funext simLogD_def]
  have hc0 := (contDiff_proj 0).contDiffOn (s := simDomain)
  have hc1 := (contDiff_proj 1).contDiffOn (s := simDomain)
  exact (hc1.div hc0 fun _ hx ↦ ((mem_simDomain_iff _).mp hx).1.ne').log
    fun _ hx ↦ (div_pos ((mem_simDomain_iff _).mp hx).2 ((mem_simDomain_iff _).mp hx).1).ne'

private lemma diffAt_simLogD {x : Fin 4 → ℝ} (hx : x ∈ simDomain) :
    DifferentiableAt ℝ simLogD x := by
  have hx' := (mem_simDomain_iff _).mp hx
  rw [show simLogD = fun u : Fin 4 → ℝ ↦ Real.log (u 1 / u 0) from funext simLogD_def]
  exact (diffAt_div (diffAt_proj x 1) (diffAt_proj x 0) hx'.1.ne').log (div_pos hx'.2 hx'.1).ne'

private lemma pderiv_simLogD {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (i : Fin 4) :
    pderiv i simLogD x = if i = 0 then -(x 0)⁻¹ else if i = 1 then (x 1)⁻¹ else 0 := by
  have hx' := (mem_simDomain_iff _).mp hx
  rw [show simLogD = fun u : Fin 4 → ℝ ↦ Real.log (u 1 / u 0) from funext simLogD_def,
    pderiv_log (diffAt_div (diffAt_proj x 1) (diffAt_proj x 0) hx'.1.ne')
      (div_pos hx'.2 hx'.1).ne' i,
    pderiv_div (diffAt_proj x 1) (diffAt_proj x 0) hx'.1.ne' i, pderiv_proj, pderiv_proj]
  have hx0 := hx'.1.ne'
  have hx1 := hx'.2.ne'
  fin_cases i <;> simp <;> field_simp [hx0, hx1]

private lemma pderiv_comp_barSimCoords {F θ : (Fin 2 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hθ : DifferentiableAt ℝ θ (coord2 (x 0) (x 1)))
    (hF : DifferentiableAt ℝ F (barSimCoords θ x)) (i : Fin 4) :
    pderiv i (fun u ↦ F (barSimCoords θ u)) x =
      if i = 0 then
        pderiv 0 F (barSimCoords θ x) * pderiv 0 θ (coord2 (x 0) (x 1)) -
          pderiv 1 F (barSimCoords θ x) * (x 0)⁻¹
      else if i = 1 then
        pderiv 0 F (barSimCoords θ x) * pderiv 1 θ (coord2 (x 0) (x 1)) +
          pderiv 1 F (barSimCoords θ x) * (x 1)⁻¹
      else 0 := by
  have heq : (fun u ↦ F (barSimCoords θ u)) =
      fun u ↦ F (coord2 (θ (coord2 (u 0) (u 1))) (simLogD u)) :=
    funext fun u ↦ by rw [barSimCoords_def]
  have hF' : DifferentiableAt ℝ F (coord2 (θ (coord2 (x 0) (x 1))) (simLogD x)) := by
    simpa only [barSimCoords_def] using hF
  rw [heq, pderiv_comp_coord2 hF' (diffAt_comp hθ (diffAt_coord2 (diffAt_proj x 0)
    (diffAt_proj x 1))) (diffAt_simLogD hx) i,
    pderiv_comp_coord2 hθ (diffAt_proj x 0) (diffAt_proj x 1) i, pderiv_simLogD hx i]
  simp only [pderiv_proj, ← barSimCoords_def]
  fin_cases i <;> simp [sub_eq_add_neg]

/-! ### Subsection 6.1: Hodograph ratio and square-root identity -/

/-- When $\theta = \theta(y, z)$ and $\Delta = g(\theta(y, z), \ln(z/y))$ solve the second
equation of `IsFirstOrderRDSystemOn`, nondegeneracy of $y\theta_y + z\theta_z$ and $g_\theta$
yields $y z = g_D / g_\theta$. -/
theorem barSim_ratio_of_firstOrderRD {R Δ : (Fin 4 → ℝ) → ℝ} {g θ : (Fin 2 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hU_sub : U ⊆ simDomain)
    (hΔ : ∀ u ∈ U, Δ u = g (barSimCoords θ u))
    (hrd : IsFirstOrderRDSystemOn R Δ (fun u ↦ θ (coord2 (u 0) (u 1))) U)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (hθ : DifferentiableAt ℝ θ (coord2 (x 0) (x 1)))
    (hg : DifferentiableAt ℝ g (barSimCoords θ x))
    (hg0 : pderiv 0 g (barSimCoords θ x) ≠ 0)
    (heuler : x 0 * pderiv 0 θ (coord2 (x 0) (x 1)) +
      x 1 * pderiv 1 θ (coord2 (x 0) (x 1)) ≠ 0) :
    x 0 * x 1 = pderiv 1 g (barSimCoords θ x) / pderiv 0 g (barSimCoords θ x) := by
  have hxsim := hU_sub hx
  have hsys := ((isFirstOrderRDSystemOn_iff _ _ _ _).mp hrd x hx).2
  simp only [pderivY_eq, pderivZ_eq] at hsys
  rw [pderiv_congr_on hU hΔ hx 0, pderiv_congr_on hU hΔ hx 1,
    pderiv_comp_barSimCoords hxsim hθ hg 0, pderiv_comp_barSimCoords hxsim hθ hg 1,
    pderiv_comp_coord2 hθ (diffAt_proj x 0) (diffAt_proj x 1) 0,
    pderiv_comp_coord2 hθ (diffAt_proj x 0) (diffAt_proj x 1) 1] at hsys
  simp only [pderiv_proj, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, zero_add, add_zero] at hsys
  have hmul : (x 0 * pderiv 0 θ (coord2 (x 0) (x 1)) + x 1 * pderiv 1 θ (coord2 (x 0) (x 1))) *
      (x 0 * x 1 * pderiv 0 g (barSimCoords θ x) - pderiv 1 g (barSimCoords θ x)) = 0 := by
    field_simp [hxsim.1.ne', hxsim.2.ne'] at hsys
    linear_combination hsys
  have hlin := (mul_eq_zero.mp hmul).resolve_left heuler
  exact (eq_div_iff hg0).mpr (sub_eq_zero.mp hlin)

/-- Under the exponential parameterization `IsExpBarParamOn v R Δ U` and $e^{-R} = -\Delta_\theta$
with $-\Delta_\theta > 0$, $v_{\bar{y}} = (\exp(\Delta) / (-\Delta_\theta))^{1/2}$. -/
theorem exp_half_R_add_delta_of_exp_neg_R {v R Δ Δ_h : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hexp : IsExpBarParamOn v R Δ U) {x q : Fin 4 → ℝ} (hx : x ∈ U)
    (hR : Real.exp (-R x) = -pderiv 0 Δ_h q) (hpos : 0 < -pderiv 0 Δ_h q) :
    pderivYBar v x = Real.sqrt (Real.exp (Δ x) / (-pderiv 0 Δ_h q)) := by
  have hnonneg : 0 ≤ Real.exp (Δ x) / (-pderiv 0 Δ_h q) :=
    div_nonneg (Real.exp_pos (Δ x)).le hpos.le
  rw [((isExpBarParamOn_iff _ _ _ _).mp hexp x hx).1]
  refine ((Real.sqrt_eq_iff_eq_sq hnonneg (Real.exp_pos _).le).mpr ?_).symm
  rw [← hR, ← Real.exp_sub, sub_neg_eq_add, add_comm, ← Real.exp_nat_mul]
  congr 1
  ring

/-! ### Appendix potentials and verification of Eq. (22) and Eq. (19) -/

/-- Appendix generating potential $F(q_0, q_1) = (q_0 + q_1)^2 / 2$. -/
noncomputable def appF (q : Fin 2 → ℝ) : ℝ := (q 0 + q 1) ^ 2 / 2

lemma appF_def : appF = fun q ↦ (q 0 + q 1) ^ 2 / 2 := by funext q; rw [appF]

@[simp] lemma appF_apply (q : Fin 2 → ℝ) : appF q = (q 0 + q 1) ^ 2 / 2 := by rw [appF]

/-- `appF` is $C^\infty$ on $\mathbb{R}^2$. -/
lemma contDiff_appF : ContDiff ℝ ∞ appF := by
  rw [appF_def]
  exact (((contDiff_proj 0).add (contDiff_proj 1)).pow 2).div_const 2

private lemma pderiv_appF (q : Fin 2 → ℝ) (i : Fin 2) : pderiv i appF q = q 0 + q 1 := by
  rw [appF_def]
  have hd : DifferentiableAt ℝ (fun u : Fin 2 → ℝ ↦ u 0 + u 1) q :=
    (diffAt_proj q 0).fun_add (diffAt_proj q 1)
  rw [pderiv_div_const 2 (diffAt_sq hd) i, pderiv_sq hd i, pderiv_add (diffAt_proj q 0)
    (diffAt_proj q 1) i, pderiv_proj, pderiv_proj]
  fin_cases i <;> simp

/-- First partial derivative of `appF` with respect to coordinate `0`. -/
lemma pderiv_zero_appF (q : Fin 2 → ℝ) : pderiv 0 appF q = q 0 + q 1 := pderiv_appF q 0

/-- First partial derivative of `appF` with respect to coordinate `1`. -/
lemma pderiv_one_appF (q : Fin 2 → ℝ) : pderiv 1 appF q = q 0 + q 1 := pderiv_appF q 1

/-- Appendix conjugate generating potential $\bar{F}(q_0, q_1) = (q_0 + q_1)^2 / 2$. -/
noncomputable def appFBar (q : Fin 2 → ℝ) : ℝ := (q 0 + q 1) ^ 2 / 2

lemma appFBar_def : appFBar = fun q ↦ (q 0 + q 1) ^ 2 / 2 := by funext q; rw [appFBar]

@[simp] lemma appFBar_apply (q : Fin 2 → ℝ) : appFBar q = (q 0 + q 1) ^ 2 / 2 := by rw [appFBar]

/-- `appFBar` is $C^\infty$ on $\mathbb{R}^2$. -/
lemma contDiff_appFBar : ContDiff ℝ ∞ appFBar := by
  rw [appFBar_def]
  exact (((contDiff_proj 0).add (contDiff_proj 1)).pow 2).div_const 2

/-- First partial derivative of `appFBar` with respect to coordinate `0`. -/
lemma pderiv_zero_appFBar (q : Fin 2 → ℝ) : pderiv 0 appFBar q = q 0 + q 1 := by
  rw [show appFBar = appF from funext fun u ↦ by rw [appFBar_apply, appF_apply]]
  exact pderiv_zero_appF q

/-- First partial derivative of `appFBar` with respect to coordinate `1`. -/
lemma pderiv_one_appFBar (q : Fin 2 → ℝ) : pderiv 1 appFBar q = q 0 + q 1 := by
  rw [show appFBar = appF from funext fun u ↦ by rw [appFBar_apply, appF_apply]]
  exact pderiv_one_appF q

/-- Explicit Appendix solution $\psi(\Delta, D, \bar{y}, \bar{z}) =
-(e^\Delta + \bar{y} + D) / 2$ of Eq. (22). -/
noncomputable def appPsi (r : Fin 4 → ℝ) : ℝ := -(Real.exp (r 0) + r 2 + r 1) / 2

lemma appPsi_def : appPsi = fun r ↦ -(Real.exp (r 0) + r 2 + r 1) / 2 := by
  funext r; rw [appPsi]

@[simp] lemma appPsi_apply (r : Fin 4 → ℝ) : appPsi r = -(Real.exp (r 0) + r 2 + r 1) / 2 := by
  rw [appPsi]

/-- `appPsi` is $C^\infty$ on $\mathbb{R}^4$. -/
lemma contDiff_appPsi : ContDiff ℝ ∞ appPsi := by
  rw [appPsi_def]
  exact ((((Real.contDiff_exp.comp (contDiff_proj 0)).add (contDiff_proj 2)).add
    (contDiff_proj 1)).neg).div_const 2

private lemma pderiv_appPsi (r : Fin 4 → ℝ) (i : Fin 4) :
    pderiv i appPsi r =
      if i = 0 then -Real.exp (r 0) / 2
      else if i = 1 then -1 / 2 else if i = 2 then -1 / 2 else 0 := by
  rw [appPsi_def]
  have hd0 := (diffAt_proj r 0).exp
  have hd02 := hd0.fun_add (diffAt_proj r 2)
  rw [pderiv_div_const 2 (hd02.fun_add (diffAt_proj r 1)).fun_neg i, pderiv_neg,
    pderiv_add hd02 (diffAt_proj r 1) i, pderiv_add hd0 (diffAt_proj r 2) i,
    pderiv_exp (diffAt_proj r 0) i, pderiv_proj, pderiv_proj, pderiv_proj]
  fin_cases i <;> simp

lemma pderiv_zero_appPsi (r : Fin 4 → ℝ) : pderiv 0 appPsi r = -Real.exp (r 0) / 2 := by
  rw [pderiv_appPsi]; simp

lemma pderiv_one_appPsi (r : Fin 4 → ℝ) : pderiv 1 appPsi r = -1 / 2 := by
  rw [pderiv_appPsi]; simp

lemma pderiv_two_appPsi (r : Fin 4 → ℝ) : pderiv 2 appPsi r = -1 / 2 := by
  rw [pderiv_appPsi]; simp

lemma pderiv_three_appPsi (r : Fin 4 → ℝ) : pderiv 3 appPsi r = 0 := by
  rw [pderiv_appPsi]; simp

/-- The explicit Appendix choice `(appF, appFBar, appPsi)` satisfies Eq. (22) everywhere on
$\mathbb{R}^4$. -/
theorem isBUITOn_appF_appFBar_appPsi : IsBUITOn appF appFBar appPsi Set.univ := by
  rw [isBUITOn_iff]
  intro r _
  rw [isBUITAt_iff, pderiv_one_appF, pderiv_one_appFBar, coord2_zero, coord2_one,
    coord2_zero, coord2_one, appPsi_apply]
  ring

/-- Explicit Legendre potential $\Theta(\Delta, D, \bar{y}, \bar{z}) =
-e^{2\Delta}/4 - (\bar{y} + D)e^\Delta/2 + (D - \bar{y})^2/4$. -/
noncomputable def appTheta (r : Fin 4 → ℝ) : ℝ :=
  -Real.exp (2 * r 0) / 4 - (r 2 + r 1) * Real.exp (r 0) / 2 + (r 1 - r 2) ^ 2 / 4

lemma appTheta_def :
    appTheta = fun r ↦
      -Real.exp (2 * r 0) / 4 - (r 2 + r 1) * Real.exp (r 0) / 2 + (r 1 - r 2) ^ 2 / 4 := by
  funext r; rw [appTheta]

@[simp] lemma appTheta_apply (r : Fin 4 → ℝ) :
    appTheta r =
      -Real.exp (2 * r 0) / 4 - (r 2 + r 1) * Real.exp (r 0) / 2 + (r 1 - r 2) ^ 2 / 4 := by
  rw [appTheta]

/-- `appTheta` is $C^\infty$ on $\mathbb{R}^4$. -/
lemma contDiff_appTheta : ContDiff ℝ ∞ appTheta := by
  rw [appTheta_def]
  have hc := fun k : Fin 4 ↦ contDiff_proj k
  have h1 := ((Real.contDiff_exp.comp
    ((contDiff_const (c := (2 : ℝ))).mul (hc 0))).neg).div_const 4
  have h2 := (((hc 2).add (hc 1)).mul (Real.contDiff_exp.comp (hc 0))).div_const 2
  have h3 := (((hc 1).sub (hc 2)).pow 2).div_const 4
  exact (h1.sub h2).add h3

private lemma pderiv_appTheta (r : Fin 4 → ℝ) (i : Fin 4) :
    pderiv i appTheta r =
      if i = 0 then -(Real.exp (2 * r 0) + (r 2 + r 1) * Real.exp (r 0)) / 2
      else if i = 1 then (-Real.exp (r 0) + r 1 - r 2) / 2
      else if i = 2 then (-Real.exp (r 0) - r 1 + r 2) / 2
      else 0 := by
  rw [appTheta_def]
  have he2 := ((diffAt_proj r 0).const_mul 2).exp
  have ht1 := diffAt_div_const 4 he2.fun_neg
  have hs21 := (diffAt_proj r 2).fun_add (diffAt_proj r 1)
  have he1 := (diffAt_proj r 0).exp
  have ht2 := diffAt_div_const 2 (hs21.fun_mul he1)
  have hd12 := (diffAt_proj r 1).fun_sub (diffAt_proj r 2)
  have ht3 := diffAt_div_const 4 (diffAt_sq hd12)
  rw [pderiv_add (ht1.fun_sub ht2) ht3 i, pderiv_sub ht1 ht2 i,
    pderiv_div_const 4 he2.fun_neg i, pderiv_neg, pderiv_exp ((diffAt_proj r 0).const_mul 2) i,
    pderiv_const_mul 2 (diffAt_proj r 0) i, pderiv_div_const 2 (hs21.fun_mul he1) i,
    pderiv_mul hs21 he1 i, pderiv_add (diffAt_proj r 2) (diffAt_proj r 1) i,
    pderiv_exp (diffAt_proj r 0) i, pderiv_div_const 4 (diffAt_sq hd12) i, pderiv_sq hd12 i,
    pderiv_sub (diffAt_proj r 1) (diffAt_proj r 2) i, pderiv_proj, pderiv_proj, pderiv_proj]
  have hex : Real.exp (2 * r 0) = Real.exp (r 0) * Real.exp (r 0) := by
    rw [← Real.exp_add]; congr 1; ring
  fin_cases i <;> simp <;> linarith

lemma pderiv_zero_appTheta (r : Fin 4 → ℝ) :
    pderiv 0 appTheta r = Real.exp (r 0) * appPsi r := by
  rw [pderiv_appTheta, appPsi_apply]
  have hex : Real.exp (2 * r 0) = Real.exp (r 0) * Real.exp (r 0) := by
    rw [← Real.exp_add]; congr 1; ring
  simp; linarith

lemma pderiv_one_appTheta (r : Fin 4 → ℝ) :
    pderiv 1 appTheta r = pderiv 0 appF (coord2 (r 1) (appPsi r)) := by
  rw [pderiv_appTheta, pderiv_zero_appF, coord2_zero, coord2_one, appPsi_apply]; simp; ring

/-- $\Theta_{\bar{y}} = +\bar{F}_{\bar{y}}(\bar{y}, \psi)$ (confirming `+` rather than `-` in line
390 of the source). -/
lemma pderiv_two_appTheta (r : Fin 4 → ℝ) :
    pderiv 2 appTheta r = pderiv 0 appFBar (coord2 (r 2) (appPsi r)) := by
  rw [pderiv_appTheta, pderiv_zero_appFBar, coord2_zero, coord2_one, appPsi_apply]; simp; ring

lemma pderiv_three_appTheta (r : Fin 4 → ℝ) : pderiv 3 appTheta r = 0 := by
  rw [pderiv_appTheta]; simp

/-- `appTheta` satisfies Eq. (19) everywhere on $\mathbb{R}^4$. -/
theorem isGR2At_appTheta (r : Fin 4 → ℝ) : IsGR2At appTheta r :=
  isGR2At_of_buit isOpen_univ isOpen_univ isOpen_univ
    (contDiff_appF.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (contDiff_appFBar.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (contDiff_appPsi.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (contDiff_appTheta.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) isBUITOn_appF_appFBar_appPsi
    (fun p _ ↦ pderiv_zero_appTheta p) (fun p _ ↦ pderiv_one_appTheta p)
    (fun p _ ↦ pderiv_two_appTheta p) (fun p _ ↦ pderiv_three_appTheta p) (Set.mem_univ r)

/-- `appTheta` satisfies the $\bar{z}$-independent Eq. (19) everywhere on $\mathbb{R}^4$.
-/
theorem isZBarIndepGR2At_appTheta (r : Fin 4 → ℝ) : IsZBarIndepGR2At appTheta r :=
  (isGR2At_of_zbar_indep isOpen_univ (fun p _ ↦ pderiv_three_appTheta p) (Set.mem_univ r)).mp
    (isGR2At_appTheta r)

/-- Algebraic inversion in lines 496--500 of the Appendix: from $y z = -F_D(D, \psi)$, obtain
$e^\Delta = 2 y z + D - \bar{y}$ and $\psi = -(y z + D)$. -/
theorem app_expDelta_and_psi_eq (x : Fin 4 → ℝ) (Δ D yBar zBar : ℝ)
    (h : x 0 * x 1 = -pderiv 0 appF (coord2 D (appPsi (vec4 Δ D yBar zBar)))) :
    Real.exp Δ = 2 * (x 0 * x 1) + D - yBar ∧
      appPsi (vec4 Δ D yBar zBar) = -(x 0 * x 1 + D) := by
  rw [pderiv_zero_appF, coord2_zero, coord2_one] at h
  have hpsi : appPsi (vec4 Δ D yBar zBar) = -(x 0 * x 1 + D) := by linarith
  have hpsi' := hpsi
  rw [appPsi_apply, vec4_zero, vec4_one, vec4_two] at hpsi'
  exact ⟨by linarith, hpsi⟩

/-! ### Explicit 4D Appendix Plebański solution -/

/-- Open domain $\{x \in \mathbb{R}^4 \mid y > 0 \land z > 0 \land y z + \ln(z/y) > 0\}$ where
`appSol` is real-analytic and solves the Plebański equation. -/
def appDom : Set (Fin 4 → ℝ) := {x | x ∈ simDomain ∧ 0 < x 0 * x 1 + simLogD x}

lemma appDom_def : appDom = {x | x ∈ simDomain ∧ 0 < x 0 * x 1 + simLogD x} := by rw [appDom]

@[simp] lemma mem_appDom_iff (x : Fin 4 → ℝ) :
    x ∈ appDom ↔ x ∈ simDomain ∧ 0 < x 0 * x 1 + simLogD x := by rw [appDom]; rfl

lemma isOpen_appDom : IsOpen appDom := by
  rw [appDom_def]
  have hcont : ContinuousOn (fun x : Fin 4 → ℝ ↦ x 0 * x 1 + simLogD x) simDomain :=
    ((continuous_apply 0).continuousOn.mul (continuous_apply 1).continuousOn).add
      contDiffOn_simLogD.continuousOn
  exact hcont.isOpen_inter_preimage isOpen_simDomain isOpen_Ioi

lemma appDom_subset_simDomain : appDom ⊆ simDomain := fun _ hx ↦ hx.1

lemma appDom_nonempty : appDom.Nonempty := by
  refine ⟨vec4 1 1 0 0, ?_⟩
  rw [mem_appDom_iff, mem_simDomain_iff]
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  rw [simLogD_def]; simp

/-- Open subdomain of `appDom` where $e^\Delta = 2 y z + \ln(z/y) - \bar{y} > 0$, matching the
Eq. (23) parameterization with real $\Delta = \ln(2 y z + \ln(z/y) - \bar{y})$. -/
def appMatchDom : Set (Fin 4 → ℝ) :=
  {x | x ∈ appDom ∧ 0 < 2 * (x 0 * x 1) + simLogD x - x 2}

lemma appMatchDom_def :
    appMatchDom = {x | x ∈ appDom ∧ 0 < 2 * (x 0 * x 1) + simLogD x - x 2} := by
  rw [appMatchDom]

@[simp] lemma mem_appMatchDom_iff (x : Fin 4 → ℝ) :
    x ∈ appMatchDom ↔ x ∈ appDom ∧ 0 < 2 * (x 0 * x 1) + simLogD x - x 2 := by
  rw [appMatchDom]; rfl

lemma isOpen_appMatchDom : IsOpen appMatchDom := by
  rw [appMatchDom_def]
  have hcont : ContinuousOn (fun x : Fin 4 → ℝ ↦ 2 * (x 0 * x 1) + simLogD x - x 2) appDom :=
    ((continuousOn_const.mul ((continuous_apply 0).continuousOn.mul
      (continuous_apply 1).continuousOn)).add
      (contDiffOn_simLogD.continuousOn.mono appDom_subset_simDomain)).sub
      (continuous_apply 2).continuousOn
  exact hcont.isOpen_inter_preimage isOpen_appDom isOpen_Ioi

lemma appMatchDom_subset_appDom : appMatchDom ⊆ appDom := fun _ hx ↦ hx.1

lemma appMatchDom_nonempty : appMatchDom.Nonempty := by
  refine ⟨vec4 1 1 0 0, ?_⟩
  rw [mem_appMatchDom_iff, mem_appDom_iff, mem_simDomain_iff]
  refine ⟨⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩ <;> rw [simLogD_def] <;> simp

/-- Explicit Appendix 4D Plebański solution:
$v = [(2 y z + \ln(z/y))\bar{y} - \bar{y}^2 / 2 + \bar{z}](y z + \ln(z/y))^{1/2}$. -/
noncomputable def appSol (x : Fin 4 → ℝ) : ℝ :=
  ((2 * x 0 * x 1 + simLogD x) * x 2 - x 2 ^ 2 / 2 + x 3) * Real.sqrt (x 0 * x 1 + simLogD x)

lemma appSol_def :
    appSol = fun x ↦
      ((2 * x 0 * x 1 + simLogD x) * x 2 - x 2 ^ 2 / 2 + x 3) *
        Real.sqrt (x 0 * x 1 + simLogD x) := by
  funext x; rw [appSol]

@[simp] lemma appSol_apply (x : Fin 4 → ℝ) :
    appSol x =
      ((2 * x 0 * x 1 + simLogD x) * x 2 - x 2 ^ 2 / 2 + x 3) *
        Real.sqrt (x 0 * x 1 + simLogD x) := by
  rw [appSol]

/-- `appSol` is $C^\infty$ on `appDom`. -/
theorem contDiffOn_appSol : ContDiffOn ℝ ∞ appSol appDom := by
  rw [appSol_def]
  have hc := fun k : Fin 4 ↦ (contDiff_proj k).contDiffOn (s := appDom)
  have hlog := contDiffOn_simLogD.mono appDom_subset_simDomain
  have hpoly := ((((((contDiffOn_const (c := (2 : ℝ))).mul (hc 0)).mul (hc 1)).add hlog).mul
    (hc 2)).sub (((hc 2).pow 2).div_const 2)).add (hc 3)
  exact hpoly.mul (((hc 0).mul (hc 1)).add hlog |>.sqrt fun _ hx ↦ hx.2.ne')

private lemma pderiv_uFn {x : Fin 4 → ℝ} (hx : x ∈ appDom) :
    DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x ∧
      pderiv 0 (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x = x 1 - (x 0)⁻¹ ∧
      pderiv 1 (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x = x 0 + (x 1)⁻¹ ∧
      pderiv 2 (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x = 0 ∧
      pderiv 3 (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x = 0 := by
  have hxsim := appDom_subset_simDomain hx
  have hp01 := (diffAt_proj x 0).fun_mul (diffAt_proj x 1)
  refine ⟨hp01.fun_add (diffAt_simLogD hxsim), ?_, ?_, ?_, ?_⟩ <;>
    rw [pderiv_add hp01 (diffAt_simLogD hxsim), pderiv_mul (diffAt_proj x 0) (diffAt_proj x 1),
      pderiv_simLogD hxsim, pderiv_proj, pderiv_proj] <;>
    simp only [↓reduceIte, Fin.reduceEq] <;>
    ring

private lemma pderiv_appSol_bar {x : Fin 4 → ℝ} (hx : x ∈ appDom) (k : Fin 4)
    (hk : k = 2 ∨ k = 3) :
    pderiv k appSol x =
      (if k = 2 then 2 * (x 0 * x 1) + simLogD x - x 2 else 1) *
        Real.sqrt (x 0 * x 1 + simLogD x) := by
  rw [appSol_def]
  obtain ⟨hu, _, _, hu2, hu3⟩ := pderiv_uFn hx
  have hxsim := appDom_subset_simDomain hx
  have h2x := ((diffAt_proj x 0).const_mul 2).fun_mul (diffAt_proj x 1)
  have hpre := h2x.fun_add (diffAt_simLogD hxsim)
  have hfac := hpre.fun_mul (diffAt_proj x 2)
  have hsq2 := diffAt_div_const 2 (diffAt_sq (diffAt_proj x 2))
  have hsub := hfac.fun_sub hsq2
  have hpfn := hsub.fun_add (diffAt_proj x 3)
  have hs := hu.sqrt hx.2.ne'
  have huk : pderiv k (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x = 0 := by
    rcases hk with rfl | rfl <;> assumption
  rw [pderiv_mul hpfn hs k, pderiv_sqrt hu hx.2.ne' k, huk, zero_div, mul_zero, zero_add,
    pderiv_add hsub (diffAt_proj x 3) k, pderiv_sub hfac hsq2 k,
    pderiv_mul hpre (diffAt_proj x 2) k, pderiv_div_const 2 (diffAt_sq (diffAt_proj x 2)) k,
    pderiv_sq (diffAt_proj x 2) k, pderiv_add h2x (diffAt_simLogD hxsim) k,
    pderiv_mul ((diffAt_proj x 0).const_mul 2) (diffAt_proj x 1) k,
    pderiv_const_mul 2 (diffAt_proj x 0) k, pderiv_simLogD hxsim k,
    pderiv_proj, pderiv_proj, pderiv_proj, pderiv_proj]
  rcases hk with rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte] <;> ring

/-- First $\bar{y}$-partial derivative of `appSol` on `appDom`. -/
theorem pderivYBar_appSol {x : Fin 4 → ℝ} (hx : x ∈ appDom) :
    pderivYBar appSol x =
      (2 * (x 0 * x 1) + simLogD x - x 2) * Real.sqrt (x 0 * x 1 + simLogD x) := by
  rw [pderivYBar_eq, pderiv_appSol_bar hx 2 (Or.inl rfl)]
  simp only [↓reduceIte]

/-- First $\bar{z}$-partial derivative of `appSol` on `appDom`. -/
theorem pderivZBar_appSol {x : Fin 4 → ℝ} (hx : x ∈ appDom) :
    pderivZBar appSol x = Real.sqrt (x 0 * x 1 + simLogD x) := by
  rw [pderivZBar_eq, pderiv_appSol_bar hx 3 (Or.inr rfl)]
  simp only [Fin.reduceEq, ↓reduceIte, one_mul]

/-- `appSol` satisfies the 4D Plebański first heavenly equation over all of `appDom`. -/
theorem isPlebanskiSolOn_appSol : IsPlebanskiSolOn appSol appDom := by
  intro x hx
  have hxsim := appDom_subset_simDomain hx
  obtain ⟨hu, hu0, hu1, _, _⟩ := pderiv_uFn hx
  have hmul01 := (diffAt_proj x 0).fun_mul (diffAt_proj x 1)
  have ha := ((hmul01.const_mul 2).fun_add (diffAt_simLogD hxsim)).fun_sub (diffAt_proj x 2)
  have hs := hu.sqrt hx.2.ne'
  have hai (i : Fin 4) :
      pderiv i (fun u : Fin 4 → ℝ ↦ 2 * (u 0 * u 1) + simLogD u - u 2) x =
        if i = 0 then 2 * x 1 - (x 0)⁻¹
        else if i = 1 then 2 * x 0 + (x 1)⁻¹
        else if i = 2 then -1 else 0 := by
    rw [pderiv_sub ((hmul01.const_mul 2).fun_add (diffAt_simLogD hxsim)) (diffAt_proj x 2) i,
      pderiv_add (hmul01.const_mul 2) (diffAt_simLogD hxsim) i, pderiv_const_mul 2 hmul01 i,
      pderiv_mul (diffAt_proj x 0) (diffAt_proj x 1) i, pderiv_simLogD hxsim i,
      pderiv_proj, pderiv_proj, pderiv_proj]
    (fin_cases i <;> simp); ring
  have hyy : pderivY (pderivYBar appSol) x =
      (2 * (x 0 * x 1) + simLogD x - x 2) * ((x 1 - (x 0)⁻¹) /
        (2 * Real.sqrt (x 0 * x 1 + simLogD x))) +
      (2 * x 1 - (x 0)⁻¹) * Real.sqrt (x 0 * x 1 + simLogD x) := by
    rw [pderivY_eq, pderiv_congr_on isOpen_appDom (fun _ h ↦ pderivYBar_appSol h) hx 0,
      pderiv_mul ha hs 0, pderiv_sqrt hu hx.2.ne' 0, hu0, hai 0]
    simp
  have hzy : pderivZ (pderivYBar appSol) x =
      (2 * (x 0 * x 1) + simLogD x - x 2) * ((x 0 + (x 1)⁻¹) /
        (2 * Real.sqrt (x 0 * x 1 + simLogD x))) +
      (2 * x 0 + (x 1)⁻¹) * Real.sqrt (x 0 * x 1 + simLogD x) := by
    rw [pderivZ_eq, pderiv_congr_on isOpen_appDom (fun _ h ↦ pderivYBar_appSol h) hx 1,
      pderiv_mul ha hs 1, pderiv_sqrt hu hx.2.ne' 1, hu1, hai 1]
    simp
  have hyz : pderivY (pderivZBar appSol) x =
      (x 1 - (x 0)⁻¹) / (2 * Real.sqrt (x 0 * x 1 + simLogD x)) := by
    rw [pderivY_eq, pderiv_congr_on isOpen_appDom (fun _ h ↦ pderivZBar_appSol h) hx 0,
      pderiv_sqrt hu hx.2.ne' 0, hu0]
  have hzz : pderivZ (pderivZBar appSol) x =
      (x 0 + (x 1)⁻¹) / (2 * Real.sqrt (x 0 * x 1 + simLogD x)) := by
    rw [pderivZ_eq, pderiv_congr_on isOpen_appDom (fun _ h ↦ pderivZBar_appSol h) hx 1,
      pderiv_sqrt hu hx.2.ne' 1, hu1]
  rw [plebanskiDet_def, hyy, hzy, hyz, hzz]
  have hsqne : Real.sqrt (x 0 * x 1 + simLogD x) ≠ 0 := (Real.sqrt_pos.mpr hx.2).ne'
  field_simp [hsqne, hxsim.1.ne', hxsim.2.ne']
  ring

/-- Explicit $\Delta(y, z, \bar{y}, \bar{z}) = \ln(2 y z + \ln(z/y) - \bar{y})$ on `appMatchDom`.
-/
noncomputable def appDelta (x : Fin 4 → ℝ) : ℝ :=
  Real.log (2 * (x 0 * x 1) + simLogD x - x 2)

lemma appDelta_def :
    appDelta = fun x ↦ Real.log (2 * (x 0 * x 1) + simLogD x - x 2) := by
  funext x; rw [appDelta]

@[simp] lemma appDelta_apply (x : Fin 4 → ℝ) :
    appDelta x = Real.log (2 * (x 0 * x 1) + simLogD x - x 2) := by rw [appDelta]

/-- Explicit $\psi(y, z, \bar{y}, \bar{z}) = -(y z + \ln(z/y))$ on `appDom`. -/
noncomputable def appPsiX (x : Fin 4 → ℝ) : ℝ := -(x 0 * x 1 + simLogD x)

lemma appPsiX_def : appPsiX = fun x ↦ -(x 0 * x 1 + simLogD x) := by funext x; rw [appPsiX]

@[simp] lemma appPsiX_apply (x : Fin 4 → ℝ) : appPsiX x = -(x 0 * x 1 + simLogD x) := by
  rw [appPsiX]

/-- `appDelta` is $C^\infty$ on `appMatchDom`. -/
lemma contDiffOn_appDelta : ContDiffOn ℝ ∞ appDelta appMatchDom := by
  rw [appDelta_def]
  have hc := fun k : Fin 4 ↦ (contDiff_proj k).contDiffOn (s := appMatchDom)
  have hlog := contDiffOn_simLogD.mono (appMatchDom_subset_appDom.trans appDom_subset_simDomain)
  exact (((contDiffOn_const.mul ((hc 0).mul (hc 1))).add hlog).sub (hc 2)).log
    fun _ hx ↦ hx.2.ne'

/-- `appPsiX` is $C^\infty$ on `appDom`. -/
lemma contDiffOn_appPsiX : ContDiffOn ℝ ∞ appPsiX appDom := by
  rw [appPsiX_def]
  have hc := fun k : Fin 4 ↦ (contDiff_proj k).contDiffOn (s := appDom)
  exact (((hc 0).mul (hc 1)).add (contDiffOn_simLogD.mono appDom_subset_simDomain)).neg

/-- On `appMatchDom`, `appSol`, `appDelta`, `appPsiX`, `appF`, and `appFBar` satisfy every
hypothesis of `isPlebanskiSolOn_ma3_neg_branch`. -/
theorem appSol_satisfies_ma3 :
    ContDiffOn ℝ 1 appDelta appMatchDom ∧
    ContDiffOn ℝ 1 appPsiX appMatchDom ∧
    (∀ x ∈ appMatchDom,
      pderivYBar appSol x = Real.exp (appDelta x) * Real.sqrt (-appPsiX x) ∧
      pderivZBar appSol x = Real.sqrt (-appPsiX x) ∧
      appPsiX x < 0 ∧
      IsBUITAt appF appFBar appPsi (vec4 (appDelta x) (simLogD x) (x 2) (x 3)) ∧
      Real.exp (appDelta x) + pderiv 1 appF (coord2 (simLogD x) (appPsiX x)) +
        pderiv 1 appFBar (coord2 (x 2) (appPsiX x)) = 0 ∧
      x 0 * x 1 + pderiv 0 appF (coord2 (simLogD x) (appPsiX x)) = 0) := by
  refine ⟨contDiffOn_appDelta.of_le (WithTop.coe_le_coe.mpr le_top),
    (contDiffOn_appPsiX.mono appMatchDom_subset_appDom).of_le
      (WithTop.coe_le_coe.mpr le_top), fun x hx ↦ ?_⟩
  have hdom := appMatchDom_subset_appDom hx
  have hexp : Real.exp (appDelta x) = 2 * (x 0 * x 1) + simLogD x - x 2 := by
    rw [appDelta_apply, Real.exp_log hx.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pderivYBar_appSol hdom, hexp, appPsiX_apply, neg_neg]
  · rw [pderivZBar_appSol hdom, appPsiX_apply, neg_neg]
  · rw [appPsiX_apply]; linarith [hdom.2]
  · exact (isBUITOn_iff _ _ _ _).mp isBUITOn_appF_appFBar_appPsi _ (Set.mem_univ _)
  · rw [hexp, pderiv_one_appF, pderiv_one_appFBar, coord2_zero, coord2_one,
      coord2_zero, coord2_one, appPsiX_apply]; ring
  · rw [pderiv_zero_appF, coord2_zero, coord2_one, appPsiX_apply]; ring

/-- Instantiation of `ParticularBUITMA3.isPlebanskiSolOn_ma3_neg_branch` for `appSol` on
`appMatchDom`. -/
theorem isPlebanskiSolOn_appSol_via_ma3 : IsPlebanskiSolOn appSol appMatchDom := by
  obtain ⟨hΔ, hψ, hpt⟩ := appSol_satisfies_ma3
  exact isPlebanskiSolOn_ma3_neg_branch isOpen_appMatchDom isOpen_univ isOpen_univ
    (appMatchDom_subset_appDom.trans appDom_subset_simDomain)
    (contDiff_appF.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (contDiff_appFBar.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    hΔ hψ (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun x hx ↦ (hpt x hx).1) (fun x hx ↦ (hpt x hx).2.1)
    (fun x hx ↦ (hpt x hx).2.2.1) (fun x hx ↦ (hpt x hx).2.2.2.2.1)
    (fun x hx ↦ (hpt x hx).2.2.2.2.2)

end Papers.arxiv_0903_4440
