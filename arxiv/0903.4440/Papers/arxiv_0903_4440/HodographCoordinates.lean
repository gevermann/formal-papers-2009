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
public import Papers.arxiv_0903_4440.SymmetrySystem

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
# Exponential Variables and Hodograph Coordinate Transformations

Formalizes Section 5 (`main.tex`, lines 205--265) of
`arXiv:0903.4440v1` under standard Lean axioms:
1. Exponential parameterization $v_{\bar{y}} = \exp((R + \Delta)/2)$,
   $v_{\bar{z}} = \exp((R - \Delta)/2)$ (`IsExpBarParamOn`) and the transformed first-order
   symmetry system (`IsFirstOrderRDSystemOn`, `isFirstOrderSystemI_iff_isFirstOrderRDSystemOn`).
2. Hodograph coordinate transformation $(y, z, \bar{y}, \bar{z}) \mapsto
   (\theta, d, \bar{y}, \bar{z})$ with $d = z / y$ (`hodographCoords`), inverse coordinate
   formulas (`hodograph_TF_eq`), transformed first-order relations (`hodograph_MS_R_iff`,
   `hodograph_MS_exp_R_iff`, `hodograph_MS_delta_iff`, `hodograph_MS_Y_sq_eq`,
   `hodograph_q_mul_Y_sq_eq`), and the Plebański determinant identity yielding
   $e^{-R} = -\Delta_\theta$ (`plebanskiDet_eq_exp_R`, `hodograph_plebanskiDet_iff`,
   `hodograph_exp_neg_R_eq`, `hodograph_exp_neg_R_of_sol`, `hodograph_MS_of_exp_neg_R`).

## Main declarations

* `Papers.«arxiv-0903.4440».IsExpBarParamOn`, `IsFirstOrderRDSystemOn`,
  `isFirstOrderSystemI_iff_isFirstOrderRDSystemOn`: exponential variables $(R, \Delta)$ and
  equivalence with `IsFirstOrderSystemI`.
* `Papers.«arxiv-0903.4440».hodographCoords`, `hodograph_TF_eq`, `hodograph_MS_R_iff`,
  `hodograph_MS_exp_R_iff`, `hodograph_MS_delta_iff`, `hodograph_MS_Y_sq_eq`,
  `hodograph_q_mul_Y_sq_eq`: hodograph transformation from $(y, z)$ to $(\theta, d)$.
* `Papers.«arxiv-0903.4440».plebanskiDet_eq_exp_R`, `hodograph_plebanskiDet_iff`,
  `hodograph_exp_neg_R_eq`, `hodograph_exp_neg_R_of_sol`, `hodograph_MS_of_exp_neg_R`:
  Plebański determinant in $(R, \Delta)$ and hodograph coordinates, yielding $e^{-R} =
  -\Delta_\theta$.

## Source correspondence

Corresponds to `main.tex` (lines 205--265):
- Section 5, Eq. (12) (lines 207--214): `IsExpBarParamOn`, `IsFirstOrderRDSystemOn`,
  `isFirstOrderSystemI_iff_isFirstOrderRDSystemOn`.
- Section 5, Eqs. (13), (14), (15), (16) (lines 215--265):
  `hodographCoords`, `hodograph_TF_eq`, `hodograph_MS_R_iff`, `hodograph_MS_exp_R_iff`,
  `hodograph_MS_delta_iff`, `hodograph_q_mul_Y_sq_eq`, `hodograph_plebanskiDet_iff`,
  `hodograph_exp_neg_R_of_sol`, `hodograph_MS_of_exp_neg_R`.

## Formalization notes

In `main.tex` (`arXiv:0903.4440v1`), line 209 (`main.tex:209`)
references an undefined key `LS`, corresponding to the first-order system Eq. (5)
(`IsFirstOrderSystemI`); line 212 (`main.tex:212`) contains a typographical comma in
`R_y,\theta_z` for the product $R_y \theta_z$ in Eq. (12); and line 222
(`main.tex:222`) writes a typographical double equals sign
`R_y==R_{\theta} \theta_y-R_d{z\over y^2}` for the chain-rule identity
$R_y = R_\theta \theta_y - R_d (z / y^2)$.
-/

@[expose] public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Exponential variables $(R, \Delta)$ and Eq. (12) -/

/-- Exponential parameterization of the barred first derivatives:
$v_{\bar{y}} = \exp((R + \Delta)/2)$ and $v_{\bar{z}} = \exp((R - \Delta)/2)$ on `U`. -/
def IsExpBarParamOn (v R Δ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U, pderivYBar v x = Real.exp ((R x + Δ x) / 2) ∧
    pderivZBar v x = Real.exp ((R x - Δ x) / 2)

/-- Definitional unfolding of `IsExpBarParamOn`. -/
lemma isExpBarParamOn_iff (v R Δ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsExpBarParamOn v R Δ U ↔
      ∀ x ∈ U, pderivYBar v x = Real.exp ((R x + Δ x) / 2) ∧
        pderivZBar v x = Real.exp ((R x - Δ x) / 2) := Iff.rfl

/-- Under `IsExpBarParamOn v R Δ U`, $v_{\bar{y}}(x) > 0$ for `x ∈ U`. -/
lemma pderivYBar_pos_of_isExpBarParamOn {v R Δ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hexp : IsExpBarParamOn v R Δ U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    0 < pderivYBar v x := by
  rw [(hexp x hx).1]
  exact Real.exp_pos _

/-- Under `IsExpBarParamOn v R Δ U`, $v_{\bar{z}}(x) > 0$ for `x ∈ U`. -/
lemma pderivZBar_pos_of_isExpBarParamOn {v R Δ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hexp : IsExpBarParamOn v R Δ U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    0 < pderivZBar v x := by
  rw [(hexp x hx).2]
  exact Real.exp_pos _

/-- Under `IsExpBarParamOn v R Δ U`, $R = \ln v_{\bar{y}} + \ln v_{\bar{z}}$. -/
theorem R_eq_log_pderivYBar_add_log_pderivZBar {v R Δ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hexp : IsExpBarParamOn v R Δ U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    R x = Real.log (pderivYBar v x) + Real.log (pderivZBar v x) := by
  obtain ⟨h1, h2⟩ := hexp x hx
  rw [h1, h2, Real.log_exp, Real.log_exp]
  ring

/-- Under `IsExpBarParamOn v R Δ U`, $\Delta = \ln v_{\bar{y}} - \ln v_{\bar{z}}$. -/
theorem delta_eq_log_pderivYBar_sub_log_pderivZBar {v R Δ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hexp : IsExpBarParamOn v R Δ U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    Δ x = Real.log (pderivYBar v x) - Real.log (pderivZBar v x) := by
  obtain ⟨h1, h2⟩ := hexp x hx
  rw [h1, h2, Real.log_exp, Real.log_exp]
  ring

/-- First-order linear system in $(R, \Delta)$ variables:
$R_y \theta_z - R_z \theta_y + z R_z + y R_y = 2$ and
$\Delta_y \theta_z - \Delta_z \theta_y + z \Delta_z + y \Delta_y = 0$. -/
def IsFirstOrderRDSystemOn (R Δ θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U,
    (pderivY R x * pderivZ θ x - pderivZ R x * pderivY θ x +
      x 1 * pderivZ R x + x 0 * pderivY R x = 2) ∧
    (pderivY Δ x * pderivZ θ x - pderivZ Δ x * pderivY θ x +
      x 1 * pderivZ Δ x + x 0 * pderivY Δ x = 0)

/-- Definitional unfolding of `IsFirstOrderRDSystemOn`. -/
lemma isFirstOrderRDSystemOn_iff (R Δ θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsFirstOrderRDSystemOn R Δ θ U ↔
      ∀ x ∈ U,
        (pderivY R x * pderivZ θ x - pderivZ R x * pderivY θ x +
          x 1 * pderivZ R x + x 0 * pderivY R x = 2) ∧
        (pderivY Δ x * pderivZ θ x - pderivZ Δ x * pderivY θ x +
          x 1 * pderivZ Δ x + x 0 * pderivY Δ x = 0) := Iff.rfl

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

/-- Under the exponential parameterization `IsExpBarParamOn v R Δ U` on an open set `U`,
the first-order system `IsFirstOrderSystemI v θ U` is equivalent to
`IsFirstOrderRDSystemOn R Δ θ U`. -/
theorem isFirstOrderSystemI_iff_isFirstOrderRDSystemOn {v R Δ θ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hR : DifferentiableOn ℝ R U)
    (hΔ : DifferentiableOn ℝ Δ U) (hexp : IsExpBarParamOn v R Δ U) :
    IsFirstOrderSystemI v θ U ↔ IsFirstOrderRDSystemOn R Δ θ U := by
  rw [isFirstOrderSystemI_iff, isFirstOrderRDSystemOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hRx := hR.differentiableAt (hU.mem_nhds hx)
  have hΔx := hΔ.differentiableAt (hU.mem_nhds hx)
  obtain ⟨hyy, hyz⟩ := pderiv_expBar_eq hU hexp hx hRx hΔx 0
  obtain ⟨hzy, hzz⟩ := pderiv_expBar_eq hU hexp hx hRx hΔx 1
  obtain ⟨hvy, hvz⟩ := hexp x hx
  simp only [pderivY_eq, pderivZ_eq] at hyy hyz hzy hzz ⊢
  rw [hvy, hvz, hyy, hyz, hzy, hzz]
  have hep1 : Real.exp ((R x + Δ x) / 2) ≠ 0 := Real.exp_ne_zero _
  have hep2 : Real.exp ((R x - Δ x) / 2) ≠ 0 := Real.exp_ne_zero _
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (pderiv 0 R x + pderiv 0 Δ x) * pderiv 1 θ x -
        (pderiv 1 R x + pderiv 1 Δ x) * pderiv 0 θ x +
        x 1 * (pderiv 1 R x + pderiv 1 Δ x) + x 0 * (pderiv 0 R x + pderiv 0 Δ x) = 2 := by
      have hm : Real.exp ((R x + Δ x) / 2) * 2 = Real.exp ((R x + Δ x) / 2) *
          ((pderiv 0 R x + pderiv 0 Δ x) * pderiv 1 θ x -
          (pderiv 1 R x + pderiv 1 Δ x) * pderiv 0 θ x +
          x 1 * (pderiv 1 R x + pderiv 1 Δ x) + x 0 * (pderiv 0 R x + pderiv 0 Δ x)) := by
        linarith
      exact (mul_left_cancel₀ hep1 hm).symm
    have h2' : (pderiv 0 R x - pderiv 0 Δ x) * pderiv 1 θ x -
        (pderiv 1 R x - pderiv 1 Δ x) * pderiv 0 θ x +
        x 1 * (pderiv 1 R x - pderiv 1 Δ x) + x 0 * (pderiv 0 R x - pderiv 0 Δ x) = 2 := by
      have hm : Real.exp ((R x - Δ x) / 2) * 2 = Real.exp ((R x - Δ x) / 2) *
          ((pderiv 0 R x - pderiv 0 Δ x) * pderiv 1 θ x -
          (pderiv 1 R x - pderiv 1 Δ x) * pderiv 0 θ x +
          x 1 * (pderiv 1 R x - pderiv 1 Δ x) + x 0 * (pderiv 0 R x - pderiv 0 Δ x)) := by
        linarith
      exact (mul_left_cancel₀ hep2 hm).symm
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hRsys, hΔsys⟩
    exact ⟨by linear_combination (1 / 2) * Real.exp ((R x + Δ x) / 2) * (-hRsys - hΔsys),
      by linear_combination (1 / 2) * Real.exp ((R x - Δ x) / 2) * (-hRsys + hΔsys)⟩

/-! ### Hodograph transformation $(y, z, \bar{y}, \bar{z}) \mapsto (\theta, d, \bar{y}, \bar{z})$ -/

/-- Hodograph coordinate map $(y, z, \bar{y}, \bar{z}) \mapsto (\theta(x), z/y, \bar{y}, \bar{z})$.
-/
noncomputable def hodographCoords (θ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  vec4 (θ x) (x 1 / x 0) (x 2) (x 3)

/-- Definitional formula for `hodographCoords`. -/
lemma hodographCoords_def (θ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    hodographCoords θ x = vec4 (θ x) (x 1 / x 0) (x 2) (x 3) := rfl

@[simp] lemma hodographCoords_zero (θ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    hodographCoords θ x 0 = θ x := rfl

@[simp] lemma hodographCoords_one (θ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    hodographCoords θ x 1 = x 1 / x 0 := rfl

@[simp] lemma hodographCoords_two (θ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    hodographCoords θ x 2 = x 2 := rfl

@[simp] lemma hodographCoords_three (θ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    hodographCoords θ x 3 = x 3 := rfl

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

/-- Chain rule in $y$ (`pderivY`) for `f u = F (hodographCoords θ u)` on open `U`. -/
theorem pderivY_comp_hodograph {f F θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hF : DifferentiableAt ℝ F (hodographCoords θ x))
    (hf : ∀ u ∈ U, f u = F (hodographCoords θ u)) :
    pderivY f x = pderiv 0 F (hodographCoords θ x) * pderivY θ x -
      pderiv 1 F (hodographCoords θ x) * (x 1 / x 0 ^ 2) := by
  rw [pderivY_eq, pderiv_congr_on hU hf hx 0, pderiv_comp_hodograph hx0 hθ hF 0,
    pderiv_div_coords hx0 0]
  simp [pderivY_eq]
  ring

/-- Chain rule in $z$ (`pderivZ`) for `f u = F (hodographCoords θ u)` on open `U`. -/
theorem pderivZ_comp_hodograph {f F θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hF : DifferentiableAt ℝ F (hodographCoords θ x))
    (hf : ∀ u ∈ U, f u = F (hodographCoords θ u)) :
    pderivZ f x = pderiv 0 F (hodographCoords θ x) * pderivZ θ x +
      pderiv 1 F (hodographCoords θ x) * (1 / x 0) := by
  rw [pderivZ_eq, pderiv_congr_on hU hf hx 1, pderiv_comp_hodograph hx0 hθ hF 1,
    pderiv_div_coords hx0 1]
  simp [pderivZ_eq]

/-- Chain rule in $\bar{y}$ (`pderivYBar`) for `f u = F (hodographCoords θ u)` on open `U`. -/
theorem pderivYBar_comp_hodograph {f F θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hF : DifferentiableAt ℝ F (hodographCoords θ x))
    (hf : ∀ u ∈ U, f u = F (hodographCoords θ u)) :
    pderivYBar f x = pderiv 0 F (hodographCoords θ x) * pderivYBar θ x +
      pderiv 2 F (hodographCoords θ x) := by
  rw [pderivYBar_eq, pderiv_congr_on hU hf hx 2, pderiv_comp_hodograph hx0 hθ hF 2,
    pderiv_div_coords hx0 2]
  simp [pderivYBar_eq]

/-- Chain rule in $\bar{z}$ (`pderivZBar`) for `f u = F (hodographCoords θ u)` on open `U`. -/
theorem pderivZBar_comp_hodograph {f F θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hF : DifferentiableAt ℝ F (hodographCoords θ x))
    (hf : ∀ u ∈ U, f u = F (hodographCoords θ u)) :
    pderivZBar f x = pderiv 0 F (hodographCoords θ x) * pderivZBar θ x +
      pderiv 3 F (hodographCoords θ x) := by
  rw [pderivZBar_eq, pderiv_congr_on hU hf hx 3, pderiv_comp_hodograph hx0 hθ hF 3,
    pderiv_div_coords hx0 3]
  simp [pderivZBar_eq]

/-- Transformation Eq. (13) for the inverse coordinate $y = Y(\theta, d, \bar{y}, \bar{z})$:
$1 = Y_\theta \theta_y - Y_d (z / y^2)$ and $0 = Y_\theta \theta_z + Y_d (1 / y)$. -/
theorem hodograph_TF_eq {Y θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0) :
    1 = pderiv 0 Y (hodographCoords θ x) * pderivY θ x -
        pderiv 1 Y (hodographCoords θ x) * (x 1 / x 0 ^ 2) ∧
    0 = pderiv 0 Y (hodographCoords θ x) * pderivZ θ x +
        pderiv 1 Y (hodographCoords θ x) * (1 / x 0) := by
  have hy := pderivY_comp_hodograph hU hx hx0 hθ hY (fun u hu ↦ (hYeq u hu).symm)
  have hz := pderivZ_comp_hodograph hU hx hx0 hθ hY (fun u hu ↦ (hYeq u hu).symm)
  rw [pderivY_eq, pderiv_proj] at hy
  rw [pderivZ_eq, pderiv_proj] at hz
  simp only [↓reduceIte, Fin.reduceEq] at hy hz
  exact ⟨hy, hz⟩

/-- Euler-type scaling consequence of Eq. (13): $Y_\theta (y \theta_y + z \theta_z) = y$. -/
private lemma hodograph_TF_euler {Y θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0) :
    pderiv 0 Y (hodographCoords θ x) * (x 0 * pderivY θ x + x 1 * pderivZ θ x) = x 0 := by
  obtain ⟨h1, h2⟩ := hodograph_TF_eq hU hx hx0 hθ hY hYeq
  have hmul : x 0 * (pderiv 0 Y (hodographCoords θ x) *
      (x 0 * pderivY θ x + x 1 * pderivZ θ x) - x 0) = 0 := by
    field_simp [hx0] at h1 h2
    linear_combination -h1 - x 1 * h2
  linarith [(mul_eq_zero.mp hmul).resolve_left hx0]

/-- Nonvanishing of $Y_\theta$ and $(Y^2)_\theta$ at `q = hodographCoords θ x` from Eq. (13). -/
private lemma hodograph_Y_deriv_ne_zero {Y θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0) :
    pderiv 0 Y (hodographCoords θ x) ≠ 0 ∧
      x 0 * pderivY θ x + x 1 * pderivZ θ x ≠ 0 ∧
      pderiv 0 (fun p ↦ Y p ^ 2) (hodographCoords θ x) ≠ 0 := by
  have heu := hodograph_TF_euler hU hx hx0 hθ hY hYeq
  have hY0 : pderiv 0 Y (hodographCoords θ x) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at heu
    exact hx0 heu.symm
  have hE0 : x 0 * pderivY θ x + x 1 * pderivZ θ x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heu
    exact hx0 heu.symm
  have hsq : pderiv 0 (fun p ↦ Y p ^ 2) (hodographCoords θ x) =
      2 * Y (hodographCoords θ x) * pderiv 0 Y (hodographCoords θ x) := pderiv_sq hY 0
  have hYsq0 : pderiv 0 (fun p ↦ Y p ^ 2) (hodographCoords θ x) ≠ 0 := by
    rw [hsq, hYeq x hx]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hx0) hY0
  exact ⟨hY0, hE0, hYsq0⟩

/-- Helper identity for the first-order operator in Eq. (12) on `f u = F (hodographCoords θ u)`. -/
private lemma fsi_op_comp_hodograph {f F θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hF : DifferentiableAt ℝ F (hodographCoords θ x))
    (hf : ∀ u ∈ U, f u = F (hodographCoords θ u)) :
    pderivY f x * pderivZ θ x - pderivZ f x * pderivY θ x +
        x 1 * pderivZ f x + x 0 * pderivY f x =
      (x 0 * pderivY θ x + x 1 * pderivZ θ x) *
        (pderiv 0 F (hodographCoords θ x) - pderiv 1 F (hodographCoords θ x) / x 0 ^ 2) := by
  rw [pderivY_comp_hodograph hU hx hx0 hθ hF hf, pderivZ_comp_hodograph hU hx hx0 hθ hF hf]
  field_simp [hx0]
  ring

private lemma hodograph_MS_R_alg {x0 E Y0 R0 R1 : ℝ} (hx0 : x0 ≠ 0) (hY0 : Y0 ≠ 0)
    (heu : Y0 * E = x0) :
    E * (R0 - R1 / x0 ^ 2) = 2 ↔ 2 * x0 * Y0 - x0 ^ 2 * R0 = -R1 := by
  have hsq : x0 ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  constructor
  · intro h
    have h1 : E * (x0 ^ 2 * R0 - R1) = 2 * x0 ^ 2 := by
      have hm : x0 ^ 2 * (E * (R0 - R1 / x0 ^ 2)) = x0 ^ 2 * 2 := by rw [h]
      field_simp [hx0] at hm
      linarith
    have h2 : x0 * (2 * x0 * Y0 - x0 ^ 2 * R0 + R1) = 0 := by
      linear_combination (x0 ^ 2 * R0 - R1) * heu - Y0 * h1
    linarith [(mul_eq_zero.mp h2).resolve_left hx0]
  · intro h
    have h1 : x0 * (2 * x0 * Y0 - x0 ^ 2 * R0 + R1) = 0 := by
      rw [show 2 * x0 * Y0 - x0 ^ 2 * R0 + R1 = 0 by linarith, mul_zero]
    have h2 : Y0 * (E * (x0 ^ 2 * R0 - R1) - 2 * x0 ^ 2) = 0 := by
      linear_combination (x0 ^ 2 * R0 - R1) * heu - h1
    have h3 := (mul_eq_zero.mp h2).resolve_left hY0
    field_simp [hx0]
    linarith

/-- First equation of Eq. (14): equivalence between the $R$-equation in Eq. (12) and
$(Y^2)_\theta - Y^2 R_\theta = -R_d$. -/
theorem hodograph_MS_R_iff {R R_h Y θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hRh : DifferentiableAt ℝ R_h (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0)
    (hReq : ∀ u ∈ U, R u = R_h (hodographCoords θ u)) :
    (pderivY R x * pderivZ θ x - pderivZ R x * pderivY θ x +
        x 1 * pderivZ R x + x 0 * pderivY R x = 2) ↔
      (pderiv 0 (fun p ↦ Y p ^ 2) (hodographCoords θ x) -
          Y (hodographCoords θ x) ^ 2 * pderiv 0 R_h (hodographCoords θ x) =
        -pderiv 1 R_h (hodographCoords θ x)) := by
  have hfsi := fsi_op_comp_hodograph hU hx hx0 hθ hRh hReq
  have heu := hodograph_TF_euler hU hx hx0 hθ hY hYeq
  obtain ⟨hY0, _, _⟩ := hodograph_Y_deriv_ne_zero hU hx hx0 hθ hY hYeq
  rw [hfsi, pderiv_sq hY 0, hYeq x hx]
  exact hodograph_MS_R_alg hx0 hY0 heu

/-- Second equation of Eq. (14): $(Y^2 e^{-R})_\theta = (e^{-R})_d$ is equivalent to
$(Y^2)_\theta - Y^2 R_\theta = -R_d$. -/
theorem hodograph_MS_exp_R_iff {R_h Y : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hY : DifferentiableAt ℝ Y q) (hRh : DifferentiableAt ℝ R_h q) :
    pderiv 0 (fun p ↦ Y p ^ 2 * Real.exp (-R_h p)) q =
        pderiv 1 (fun p ↦ Real.exp (-R_h p)) q ↔
      pderiv 0 (fun p ↦ Y p ^ 2) q - Y q ^ 2 * pderiv 0 R_h q = -pderiv 1 R_h q := by
  have hY2 : DifferentiableAt ℝ (fun p ↦ Y p ^ 2) q := hY.pow 2
  have hexp : DifferentiableAt ℝ (fun p ↦ Real.exp (-R_h p)) q := hRh.fun_neg.exp
  rw [pderiv_mul hY2 hexp 0, pderiv_exp hRh.fun_neg 0, pderiv_exp hRh.fun_neg 1,
    pderiv_neg R_h 0 q, pderiv_neg R_h 1 q]
  have hep : Real.exp (-R_h q) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h
    have hm : Real.exp (-R_h q) *
        (pderiv 0 (fun p ↦ Y p ^ 2) q - Y q ^ 2 * pderiv 0 R_h q + pderiv 1 R_h q) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hm).resolve_left hep]
  · intro h
    linear_combination Real.exp (-R_h q) * h

/-- Third equation of Eq. (14): equivalence between the $\Delta$-equation in Eq. (12) and
$Y^2 \Delta_\theta = \Delta_d$. -/
theorem hodograph_MS_delta_iff {Δ Δ_h Y θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hΔh : DifferentiableAt ℝ Δ_h (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0)
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u)) :
    (pderivY Δ x * pderivZ θ x - pderivZ Δ x * pderivY θ x +
        x 1 * pderivZ Δ x + x 0 * pderivY Δ x = 0) ↔
      (Y (hodographCoords θ x) ^ 2 * pderiv 0 Δ_h (hodographCoords θ x) =
        pderiv 1 Δ_h (hodographCoords θ x)) := by
  have hfsi := fsi_op_comp_hodograph hU hx hx0 hθ hΔh hΔeq
  obtain ⟨_, hE0, _⟩ := hodograph_Y_deriv_ne_zero hU hx hx0 hθ hY hYeq
  rw [hfsi, hYeq x hx]
  constructor
  · intro h
    have h0 := (mul_eq_zero.mp h).resolve_left hE0
    have h1 : x 0 ^ 2 * (pderiv 0 Δ_h (hodographCoords θ x) -
        pderiv 1 Δ_h (hodographCoords θ x) / x 0 ^ 2) = 0 := by rw [h0, mul_zero]
    field_simp [hx0] at h1
    linarith
  · intro h
    have h0 : pderiv 0 Δ_h (hodographCoords θ x) -
        pderiv 1 Δ_h (hodographCoords θ x) / x 0 ^ 2 = 0 := by
      field_simp [hx0]; linarith
    rw [h0, mul_zero]

/-- Quotient form of the third equation of Eq. (14): $Y^2 = \Delta_d / \Delta_\theta$. -/
theorem hodograph_MS_Y_sq_eq {Δ Δ_h Y θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hΔh : DifferentiableAt ℝ Δ_h (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0)
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u))
    (hΔ0 : pderiv 0 Δ_h (hodographCoords θ x) ≠ 0)
    (hfsi : pderivY Δ x * pderivZ θ x - pderivZ Δ x * pderivY θ x +
      x 1 * pderivZ Δ x + x 0 * pderivY Δ x = 0) :
    Y (hodographCoords θ x) ^ 2 =
      pderiv 1 Δ_h (hodographCoords θ x) / pderiv 0 Δ_h (hodographCoords θ x) :=
  (eq_div_iff hΔ0).mpr ((hodograph_MS_delta_iff hU hx hx0 hθ hY hΔh hYeq hΔeq).mp hfsi)

/-- Eq. (15): $d Y^2 = y z = d \Delta_d / \Delta_\theta$. -/
theorem hodograph_q_mul_Y_sq_eq {Δ Δ_h Y θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hΔh : DifferentiableAt ℝ Δ_h (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0)
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u))
    (hΔ0 : pderiv 0 Δ_h (hodographCoords θ x) ≠ 0)
    (hfsi : pderivY Δ x * pderivZ θ x - pderivZ Δ x * pderivY θ x +
      x 1 * pderivZ Δ x + x 0 * pderivY Δ x = 0) :
    hodographCoords θ x 1 * Y (hodographCoords θ x) ^ 2 = x 0 * x 1 ∧
      x 0 * x 1 = hodographCoords θ x 1 *
        pderiv 1 Δ_h (hodographCoords θ x) / pderiv 0 Δ_h (hodographCoords θ x) := by
  have hsq := hodograph_MS_Y_sq_eq hU hx hx0 hθ hY hΔh hYeq hΔeq hΔ0 hfsi
  have h1 : hodographCoords θ x 1 * Y (hodographCoords θ x) ^ 2 = x 0 * x 1 := by
    rw [hodographCoords_one, hYeq x hx]; field_simp [hx0]
  exact ⟨h1, by rw [← h1, hsq, mul_div_assoc]⟩

/-! ### Plebański determinant in $(R, \Delta)$ and hodograph coordinates, Eq. (16) -/

/-- Plebański determinant in exponential $(R, \Delta)$ variables:
$\mathrm{plebanskiDet}(v) = \frac{1}{2} e^R (R_z \Delta_y - R_y \Delta_z)$. -/
theorem plebanskiDet_eq_exp_R {v R Δ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hexp : IsExpBarParamOn v R Δ U)
    (hR : DifferentiableAt ℝ R x) (hΔ : DifferentiableAt ℝ Δ x) :
    plebanskiDet v x =
      (1 / 2) * Real.exp (R x) * (pderivZ R x * pderivY Δ x - pderivY R x * pderivZ Δ x) := by
  rw [plebanskiDet_def]
  obtain ⟨hyy, hyz⟩ := pderiv_expBar_eq hU hexp hx hR hΔ 0
  obtain ⟨hzy, hzz⟩ := pderiv_expBar_eq hU hexp hx hR hΔ 1
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at hyy hyz hzy hzz ⊢
  rw [hyy, hyz, hzy, hzz]
  have hex : Real.exp ((R x + Δ x) / 2) * Real.exp ((R x - Δ x) / 2) = Real.exp (R x) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination
    ((pderiv 0 R x + pderiv 0 Δ x) * (pderiv 1 R x - pderiv 1 Δ x) -
      (pderiv 0 R x - pderiv 0 Δ x) * (pderiv 1 R x + pderiv 1 Δ x)) / 4 * hex

/-- Identity relating $(R_z \Delta_y - R_y \Delta_z)$ to $(R_d \Delta_\theta - R_\theta \Delta_d)$
in hodograph coordinates. -/
private lemma hodograph_RD_bracket {R R_h Δ Δ_h Y θ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hθ : DifferentiableAt ℝ θ x) (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hRh : DifferentiableAt ℝ R_h (hodographCoords θ x))
    (hΔh : DifferentiableAt ℝ Δ_h (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0)
    (hReq : ∀ u ∈ U, R u = R_h (hodographCoords θ u))
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u)) :
    (pderivZ R x * pderivY Δ x - pderivY R x * pderivZ Δ x) *
        pderiv 0 (fun p ↦ Y p ^ 2) (hodographCoords θ x) =
      2 * (pderiv 1 R_h (hodographCoords θ x) * pderiv 0 Δ_h (hodographCoords θ x) -
        pderiv 0 R_h (hodographCoords θ x) * pderiv 1 Δ_h (hodographCoords θ x)) := by
  have heu := hodograph_TF_euler hU hx hx0 hθ hY hYeq
  have hjac : pderivZ R x * pderivY Δ x - pderivY R x * pderivZ Δ x =
      (pderiv 1 R_h (hodographCoords θ x) * pderiv 0 Δ_h (hodographCoords θ x) -
        pderiv 0 R_h (hodographCoords θ x) * pderiv 1 Δ_h (hodographCoords θ x)) *
        ((x 0 * pderivY θ x + x 1 * pderivZ θ x) / x 0 ^ 2) := by
    rw [pderivY_comp_hodograph hU hx hx0 hθ hRh hReq, pderivZ_comp_hodograph hU hx hx0 hθ hRh hReq,
      pderivY_comp_hodograph hU hx hx0 hθ hΔh hΔeq, pderivZ_comp_hodograph hU hx hx0 hθ hΔh hΔeq]
    field_simp [hx0]; ring
  rw [hjac, pderiv_sq hY 0, hYeq x hx]
  have hrhs : ((x 0 * pderivY θ x + x 1 * pderivZ θ x) / x 0 ^ 2) *
      (2 * x 0 * pderiv 0 Y (hodographCoords θ x)) = 2 := by
    have hmul : x 0 ^ 2 * (((x 0 * pderivY θ x + x 1 * pderivZ θ x) / x 0 ^ 2) *
        (2 * x 0 * pderiv 0 Y (hodographCoords θ x)) - 2) = 0 := by
      field_simp [hx0]; linear_combination 2 * x 0 * heu
    linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hx0)]
  rw [mul_assoc, hrhs, mul_comm]

private lemma hodograph_plebanskiDet_alg {eR emR J B Ysq0 : ℝ} (hinv : emR * eR = 1)
    (hYsq0 : Ysq0 ≠ 0) (hbr : B * Ysq0 = 2 * J) :
    (1 / 2) * eR * B = 1 ↔ J = emR * Ysq0 := by
  constructor
  · intro h
    have h1 : eR * (2 * J) = 2 * Ysq0 := by linear_combination -eR * hbr + 2 * Ysq0 * h
    linear_combination (1 / 2) * emR * h1 - J * hinv
  · intro h
    have h1 : eR * J = Ysq0 := by linear_combination eR * h + Ysq0 * hinv
    have h2 : Ysq0 * ((1 / 2) * eR * B - 1) = 0 := by
      linear_combination (1 / 2) * eR * hbr + h1
    linarith [(mul_eq_zero.mp h2).resolve_left hYsq0]

/-- Hodograph form of the Plebański equation (line 258):
`plebanskiDet v x = 1` is equivalent to
$R_d \Delta_\theta - R_\theta \Delta_d = e^{-R} (Y^2)_\theta$. -/
theorem hodograph_plebanskiDet_iff {v R R_h Δ Δ_h Y θ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0)
    (hexp : IsExpBarParamOn v R Δ U) (hR : DifferentiableAt ℝ R x)
    (hΔ : DifferentiableAt ℝ Δ x) (hθ : DifferentiableAt ℝ θ x)
    (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hRh : DifferentiableAt ℝ R_h (hodographCoords θ x))
    (hΔh : DifferentiableAt ℝ Δ_h (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0)
    (hReq : ∀ u ∈ U, R u = R_h (hodographCoords θ u))
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u)) :
    plebanskiDet v x = 1 ↔
      pderiv 1 R_h (hodographCoords θ x) * pderiv 0 Δ_h (hodographCoords θ x) -
          pderiv 0 R_h (hodographCoords θ x) * pderiv 1 Δ_h (hodographCoords θ x) =
        Real.exp (-R_h (hodographCoords θ x)) *
          pderiv 0 (fun p ↦ Y p ^ 2) (hodographCoords θ x) := by
  have hdet := plebanskiDet_eq_exp_R hU hx hexp hR hΔ
  have hbr := hodograph_RD_bracket hU hx hx0 hθ hY hRh hΔh hYeq hReq hΔeq
  obtain ⟨_, _, hYsq0⟩ := hodograph_Y_deriv_ne_zero hU hx hx0 hθ hY hYeq
  have hexp_inv : Real.exp (-R_h (hodographCoords θ x)) * Real.exp (R x) = 1 := by
    rw [hReq x hx, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hdet]
  exact hodograph_plebanskiDet_alg hexp_inv hYsq0 hbr

/-- Eq. (16): algebraic derivation of $e^{-R} = -\Delta_\theta$ from Eq. (14) and the hodograph
Plebański determinant equation when $(Y^2)_\theta \ne 0$. -/
theorem hodograph_exp_neg_R_eq {R_h Δ_h Y : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hYsq0 : pderiv 0 (fun p ↦ Y p ^ 2) q ≠ 0)
    (hMS1 : pderiv 0 (fun p ↦ Y p ^ 2) q - Y q ^ 2 * pderiv 0 R_h q = -pderiv 1 R_h q)
    (hMS3 : Y q ^ 2 * pderiv 0 Δ_h q = pderiv 1 Δ_h q)
    (hPL : pderiv 1 R_h q * pderiv 0 Δ_h q - pderiv 0 R_h q * pderiv 1 Δ_h q =
      Real.exp (-R_h q) * pderiv 0 (fun p ↦ Y p ^ 2) q) :
    Real.exp (-R_h q) = -pderiv 0 Δ_h q := by
  have hmul : pderiv 0 (fun p ↦ Y p ^ 2) q * (Real.exp (-R_h q) + pderiv 0 Δ_h q) = 0 := by
    linear_combination -hPL + pderiv 0 Δ_h q * hMS1 + pderiv 0 R_h q * hMS3
  linarith [(mul_eq_zero.mp hmul).resolve_left hYsq0]

/-- Eq. (16): full derivation of $e^{-R} = -\Delta_\theta$ from `IsPlebanskiSolOn v U` and
`IsFirstOrderSystemI v θ U`. -/
theorem hodograph_exp_neg_R_of_sol {v R R_h Δ Δ_h Y θ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hsol : IsPlebanskiSolOn v U)
    (hfs : IsFirstOrderSystemI v θ U) (hexp : IsExpBarParamOn v R Δ U)
    (hR : DifferentiableOn ℝ R U) (hΔ : DifferentiableOn ℝ Δ U)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (hx0 : x 0 ≠ 0) (hθ : DifferentiableAt ℝ θ x)
    (hY : DifferentiableAt ℝ Y (hodographCoords θ x))
    (hRh : DifferentiableAt ℝ R_h (hodographCoords θ x))
    (hΔh : DifferentiableAt ℝ Δ_h (hodographCoords θ x))
    (hYeq : ∀ u ∈ U, Y (hodographCoords θ u) = u 0)
    (hReq : ∀ u ∈ U, R u = R_h (hodographCoords θ u))
    (hΔeq : ∀ u ∈ U, Δ u = Δ_h (hodographCoords θ u)) :
    Real.exp (-R_h (hodographCoords θ x)) = -pderiv 0 Δ_h (hodographCoords θ x) := by
  have hrd := (isFirstOrderSystemI_iff_isFirstOrderRDSystemOn hU hR hΔ hexp).mp hfs x hx
  have hMS1 := (hodograph_MS_R_iff hU hx hx0 hθ hY hRh hYeq hReq).mp hrd.1
  have hMS3 := (hodograph_MS_delta_iff hU hx hx0 hθ hY hΔh hYeq hΔeq).mp hrd.2
  have hPL := (hodograph_plebanskiDet_iff hU hx hx0 hexp (hR.differentiableAt (hU.mem_nhds hx))
    (hΔ.differentiableAt (hU.mem_nhds hx)) hθ hY hRh hΔh hYeq hReq hΔeq).mp (hsol x hx)
  exact hodograph_exp_neg_R_eq (hodograph_Y_deriv_ne_zero hU hx hx0 hθ hY hYeq).2.2 hMS1 hMS3 hPL

/-- Converse implication (line 265): Eq. (16) and $Y^2 \Delta_\theta = \Delta_d$ on an open
set `V` imply the first two relations of Eq. (14). -/
theorem hodograph_MS_of_exp_neg_R {R_h Δ_h Y : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hV : IsOpen V) (hY : DifferentiableOn ℝ Y V) (hRh : DifferentiableOn ℝ R_h V)
    (hΔh : ContDiffOn ℝ 2 Δ_h V)
    (h!! : ∀ p ∈ V, Real.exp (-R_h p) = -pderiv 0 Δ_h p)
    (hMS3 : ∀ p ∈ V, Y p ^ 2 * pderiv 0 Δ_h p = pderiv 1 Δ_h p)
    {q : Fin 4 → ℝ} (hq : q ∈ V) :
    pderiv 0 (fun p ↦ Y p ^ 2 * Real.exp (-R_h p)) q =
        pderiv 1 (fun p ↦ Real.exp (-R_h p)) q ∧
      pderiv 0 (fun p ↦ Y p ^ 2) q - Y q ^ 2 * pderiv 0 R_h q = -pderiv 1 R_h q := by
  have hcongr0 : pderiv 0 (fun p ↦ Y p ^ 2 * Real.exp (-R_h p)) q =
      pderiv 0 (fun p ↦ -pderiv 1 Δ_h p) q :=
    pderiv_congr_on hV (fun p hp ↦ by rw [h!! p hp, ← hMS3 p hp]; ring) hq 0
  have hcongr1 : pderiv 1 (fun p ↦ Real.exp (-R_h p)) q =
      pderiv 1 (fun p ↦ -pderiv 0 Δ_h p) q :=
    pderiv_congr_on hV h!! hq 1
  have h2 : pderiv 0 (fun p ↦ Y p ^ 2 * Real.exp (-R_h p)) q =
      pderiv 1 (fun p ↦ Real.exp (-R_h p)) q := by
    rw [hcongr0, hcongr1, pderiv_neg, pderiv_neg, pderiv_comm_on hV hΔh hq 0 1]
  exact ⟨h2, (hodograph_MS_exp_R_iff (hY.differentiableAt (hV.mem_nhds hq))
    (hRh.differentiableAt (hV.mem_nhds hq))).mp h2⟩

end Papers.arxiv_0903_4440
