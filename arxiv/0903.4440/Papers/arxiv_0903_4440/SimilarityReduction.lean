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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Similarity Reduction, Wronskian Parameterization, and Hamilton--Jacobi Method

Formalizes Section 4 (`main.tex`, lines 151--203) of
`arXiv:0903.4440v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Specialization of `IsFirstOrderSystemI` to $\theta = \pm v_{\bar{y}}$
   (`isFirstOrderSystemI_neg_pderivYBar_iff`, `isFirstOrderSystemI_pos_pderivYBar_iff`).
2. Similarity ansätze on `simDomain = {x | 0 < x 0 ∧ 0 < x 1}` in both the literal ratio
   variable $d = z / y$ (`simArgsD`, `simAnsatzD`, yielding the weighted determinant
   `(x 1 / x 0) * mongeAmpereSimOp X (simArgsD x)`) and the logarithmic variable $D = \ln(z / y)$
   (`simArgs`, `simAnsatz`, `mongeAmpereSimOp`, yielding `plebanskiDet (simAnsatz X) x =
   mongeAmpereSimOp X (simArgs x)`).
3. Second-order ODE parameterization $X_{D,D} = F(X, D)$, conservation of the parameter Wronskian
   (`wronskianSimParam`, `pderiv_wronskianSimParam_eq_zero`), and canonical bracket factorization
   (`simParamComp`, `mongeAmpereSimOp_simParamComp`, `mongeAmpereSimOp_simParamComp_eq_one`).
4. Hamilton--Jacobi canonical transformation (`hjPt`, `IsHJCanonicalOn`), reduction to the 3D
   Monge--Ampère equation (`mongeAmpereSimOp_of_isHJCanonicalOn`), $\bar{y}$-invariance
   (`pderiv_hjEnergy_eq_zero_of_isHJCanonicalOn`), and reduction to $X_{D,D} = F_X(X, D)$
   (`pderiv_zero_pderiv_zero_of_hjPotential`).

## Main declarations

* `Papers.«arxiv-0903.4440».isFirstOrderSystemI_neg_pderivYBar_iff`,
  `Papers.«arxiv-0903.4440».isFirstOrderSystemI_pos_pderivYBar_iff`: specializations of the
  first-order system to $\theta = \mp v_{\bar{y}}$.
* `Papers.«arxiv-0903.4440».simDomain`, `Papers.«arxiv-0903.4440».simArgsD`,
  `Papers.«arxiv-0903.4440».simAnsatzD`, `Papers.«arxiv-0903.4440».plebanskiDet_simAnsatzD`:
  literal $d = z / y$ similarity parameterization and mixed-partial identities.
* `Papers.«arxiv-0903.4440».simArgs`, `Papers.«arxiv-0903.4440».simAnsatz`,
  `Papers.«arxiv-0903.4440».mongeAmpereSimOp`, `Papers.«arxiv-0903.4440».IsMongeAmpereSimSolOn`,
  `Papers.«arxiv-0903.4440».plebanskiDet_simAnsatz`,
  `Papers.«arxiv-0903.4440».isPlebanskiSolOn_and_firstOrder_simAnsatz`:
  reduction from $\theta = -v_{\bar{y}}$ to the 3D Monge--Ampère equation in $(D, \bar{y},
  \bar{z})$.
* `Papers.«arxiv-0903.4440».wronskianSimParam`, `Papers.«arxiv-0903.4440».simParamMap`,
  `Papers.«arxiv-0903.4440».simParamComp`,
  `Papers.«arxiv-0903.4440».pderiv_wronskianSimParam_eq_zero`,
  `Papers.«arxiv-0903.4440».mongeAmpereSimOp_simParamComp_eq_one`: Wronskian conservation for
  $\Phi_{D,D} = F(\Phi, D)$ and canonical bracket composition.
* `Papers.«arxiv-0903.4440».hjPt`, `Papers.«arxiv-0903.4440».IsHJCanonicalOn`,
  `Papers.«arxiv-0903.4440».mongeAmpereSimOp_of_isHJCanonicalOn`,
  `Papers.«arxiv-0903.4440».pderiv_hjEnergy_eq_zero_of_isHJCanonicalOn`,
  `Papers.«arxiv-0903.4440».pderiv_zero_pderiv_zero_of_hjPotential`: Hamilton--Jacobi canonical
  transformation and reduction to particle motion in potential $F(X, D)$.

## Source correspondence

Corresponds to `main.tex` Section 4 (lines 151--203), Eq.
(11) (line 182):
- Lines 158--165: `isFirstOrderSystemI_neg_pderivYBar_iff`,
  `isFirstOrderSystemI_pos_pderivYBar_iff`.
- Lines 168--179: `simArgsD`, `simAnsatzD`, `pderivY_pderivYBar_simAnsatzD`,
  `pderivZ_pderivYBar_simAnsatzD`, `pderivY_pderivZBar_simAnsatzD`,
  `pderivZ_pderivZBar_simAnsatzD`, `plebanskiDet_simAnsatzD`.
- Lines 181--183 (Eq. (11)): `simArgs`, `simAnsatz`, `mongeAmpereSimOp`,
  `IsMongeAmpereSimSolOn`, `plebanskiDet_simAnsatz`, `isPlebanskiSolOn_and_firstOrder_simAnsatz`.
- Lines 184--192: `wronskianSimParam`, `pderiv_wronskianSimParam_eq_zero`, `simParamMap`,
  `simParamComp`, `mongeAmpereSimOp_simParamComp`, `mongeAmpereSimOp_simParamComp_eq_one`.
- Lines 194--202: `hjPt`, `IsHJCanonicalOn`, `mongeAmpereSimOp_of_isHJCanonicalOn`,
  `pderiv_hjEnergy_eq_zero_of_isHJCanonicalOn`, `pderiv_zero_pderiv_zero_of_hjPotential`.

## Formalization notes

Three sign-convention adjustments relative to `main.tex` (`v1`,
lines 151--203) are handled explicitly so that all reductions hold verbatim:
1. `main.tex:159` states $\theta = v_{\bar{y}}$, which in Eq. (5) yields constant term `-1` in
   the $v_{\bar{z}}$ equation (`isFirstOrderSystemI_pos_pderivYBar_iff`), whereas `main.tex:164`
   displays $+1$, corresponding to $\theta = -v_{\bar{y}}$
   (`isFirstOrderSystemI_neg_pderivYBar_iff`). Both specializations are formalized, and the
   similarity reduction uses $\theta = -v_{\bar{y}}$ matching `main.tex:164`.
2. `main.tex:185` normalizes $X_{D,c_1} X_{c_2} - X_{D,c_2} X_{c_1} = 1$, while
   `main.tex:187-188` factors
   `(X_{c_1} X_{c_2,D} - X_{c_2} X_{c_1,D})((c_1)_{\bar{y}}(c_2)_{\bar{z}} -
   (c_1)_{\bar{z}}(c_2)_{\bar{y}}) = 1` using the opposite sign for the Wronskian factor.
   Theorem `mongeAmpereSimOp_simParamComp` proves the exact signed factorization
   `(-wronskianSimParam Φ ...) * bracket`, and `mongeAmpereSimOp_simParamComp_eq_one` obtains `= 1`
   when `wronskianSimParam Φ = -1` (equivalently $\Phi_{c_1}\Phi_{c_2,D} - \Phi_{c_2}\Phi_{c_1,D}
   = 1$).
3. `main.tex:196` writes $\bar{z} = W_{\bar{y}}(X, \bar{y}, D)$, which reverses the sign in
   Eq. (11); `IsHJCanonicalOn` uses the canonical relation $\bar{z} = -W_{\bar{y}}(X, \bar{y},
   D)$ so that `mongeAmpereSimOp X q = 1` (`mongeAmpereSimOp_of_isHJCanonicalOn`) while preserving
   the Hamilton--Jacobi reduction to $X_{D,D} = F_X(X, D)$
   (`pderiv_hjEnergy_eq_zero_of_isHJCanonicalOn`, `pderiv_zero_pderiv_zero_of_hjPotential`).
-/

@[expose] public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

private lemma differentiableAt_coord2 {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ coord2 (f y) (g y) j) x := by
  fin_cases j <;> simpa using ‹_›

private lemma differentiableAt_coord3 {n : ℕ} {f g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ coord3 (f y) (g y) (h y) j) x := by
  fin_cases j <;> simpa using ‹_›

/-! ### Section 4: First-order specialization $\theta = \mp v_{\bar{y}}$ -/

/-- Specialization of `IsFirstOrderSystemI v θ U` to $\theta = -v_{\bar{y}}$ when `v` solves
the Plebański equation on `U`: $v_{\bar{y}} = y v_{y,\bar{y}} + z v_{z,\bar{y}}$ and
$v_{\bar{z}} = 1 + y v_{y,\bar{z}} + z v_{z,\bar{z}}$. -/
theorem isFirstOrderSystemI_neg_pderivYBar_iff {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hsol : IsPlebanskiSolOn v U) :
    IsFirstOrderSystemI v (-pderivYBar v) U ↔
      ∀ x ∈ U,
        pderivYBar v x = x 0 * pderivY (pderivYBar v) x + x 1 * pderivZ (pderivYBar v) x ∧
        pderivZBar v x = 1 + x 0 * pderivY (pderivZBar v) x + x 1 * pderivZ (pderivZBar v) x := by
  rw [isFirstOrderSystemI_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hdet := hsol x hx
  rw [plebanskiDet_def] at hdet
  have hpn1 : pderivZ (-pderivYBar v) x = -pderivZ (pderivYBar v) x := by
    rw [pderivZ_eq]
    exact pderiv_neg (pderivYBar v) 1 x
  have hpn0 : pderivY (-pderivYBar v) x = -pderivY (pderivYBar v) x := by
    rw [pderivY_eq]
    exact pderiv_neg (pderivYBar v) 0 x
  rw [hpn1, hpn0]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2 + hdet⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2 - hdet⟩

/-- Specialization of `IsFirstOrderSystemI v θ U` to $\theta = +v_{\bar{y}}$ when `v` solves
the Plebański equation on `U`, giving constant term `-1` in the $v_{\bar{z}}$ equation. -/
theorem isFirstOrderSystemI_pos_pderivYBar_iff {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hsol : IsPlebanskiSolOn v U) :
    IsFirstOrderSystemI v (pderivYBar v) U ↔
      ∀ x ∈ U,
        pderivYBar v x = x 0 * pderivY (pderivYBar v) x + x 1 * pderivZ (pderivYBar v) x ∧
        pderivZBar v x =
          -1 + x 0 * pderivY (pderivZBar v) x + x 1 * pderivZ (pderivZBar v) x := by
  rw [isFirstOrderSystemI_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hdet := hsol x hx
  rw [plebanskiDet_def] at hdet
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2 - hdet⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2 + hdet⟩

/-! ### Similarity domain and $d = z / y$ parameterization (`main.tex:168-179`) -/

/-- Positive quadrant domain $\{x \in \mathbb{R}^4 \mid 0 < y \land 0 < z\}$ for the similarity
ansatz. -/
def simDomain : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < x 1}

/-- Membership characterization for `simDomain`. -/
lemma mem_simDomain_iff (x : Fin 4 → ℝ) :
    x ∈ simDomain ↔ 0 < x 0 ∧ 0 < x 1 := Iff.rfl

/-- `simDomain` is open in $\mathbb{R}^4$. -/
lemma isOpen_simDomain : IsOpen simDomain :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-- Similarity coordinates $(d, \bar{y}, \bar{z}) = (z / y, \bar{y}, \bar{z})$. -/
noncomputable def simArgsD (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  coord3 (x 1 / x 0) (x 2) (x 3)

/-- Definitional formula for `simArgsD`. -/
lemma simArgsD_def (x : Fin 4 → ℝ) :
    simArgsD x = coord3 (x 1 / x 0) (x 2) (x 3) := rfl

@[simp] lemma simArgsD_zero (x : Fin 4 → ℝ) : simArgsD x 0 = x 1 / x 0 := rfl
@[simp] lemma simArgsD_one (x : Fin 4 → ℝ) : simArgsD x 1 = x 2 := rfl
@[simp] lemma simArgsD_two (x : Fin 4 → ℝ) : simArgsD x 2 = x 3 := rfl

/-- Similarity ansatz in ratio variable $d = z / y$:
$v(y, z, \bar{y}, \bar{z}) = \bar{z} + \sqrt{y z}\, X(z / y, \bar{y}, \bar{z})$. -/
noncomputable def simAnsatzD (X : (Fin 3 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  x 3 + Real.sqrt (x 0 * x 1) * X (simArgsD x)

/-- Definitional formula for `simAnsatzD`. -/
lemma simAnsatzD_def (X : (Fin 3 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    simAnsatzD X x = x 3 + Real.sqrt (x 0 * x 1) * X (simArgsD x) := rfl

/-- Function-level definitional formula for `simAnsatzD`. -/
lemma simAnsatzD_eq (X : (Fin 3 → ℝ) → ℝ) :
    simAnsatzD X = fun x ↦ x 3 + Real.sqrt (x 0 * x 1) * X (simArgsD x) := rfl

/-- `simArgsD` is continuous on `simDomain`. -/
lemma continuousOn_simArgsD : ContinuousOn simArgsD simDomain := by
  refine continuousOn_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact (continuous_apply 1).continuousOn.div (continuous_apply 0).continuousOn fun x hx ↦
      hx.1.ne'
  · exact (continuous_apply 2).continuousOn
  · exact (continuous_apply 3).continuousOn

private lemma differentiableAt_y1_div_y0 {x : Fin 4 → ℝ} (hx : x ∈ simDomain) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1 / y 0) x := by
  have hp0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  have h : (fun y : Fin 4 → ℝ ↦ y 1 / y 0) = (fun y ↦ y 1 * (y 0)⁻¹) :=
    funext fun y ↦ div_eq_mul_inv _ _
  rw [h]
  exact hp1.fun_mul (hp0.inv hx.1.ne')

private lemma differentiableAt_sqrt_mul {x : Fin 4 → ℝ} (hx : x ∈ simDomain) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ Real.sqrt (y 0 * y 1)) x := by
  have hp0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  exact (hp0.fun_mul hp1).sqrt (mul_pos hx.1 hx.2).ne'

private lemma pderiv_sqrt_mul {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (i : Fin 4) :
    pderiv i (fun y : Fin 4 → ℝ ↦ Real.sqrt (y 0 * y 1)) x =
      if i = 0 then (1 / 2) * Real.sqrt (x 1 / x 0)
      else if i = 1 then (1 / 2) * Real.sqrt (x 0 / x 1) else 0 := by
  have hp0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hmul_pos : 0 < x 0 * x 1 := mul_pos hx.1 hx.2
  rw [pderiv_sqrt (hp0.fun_mul hp1) hmul_pos.ne' i, pderiv_mul hp0 hp1 i,
    pderiv_proj, pderiv_proj]
  have hs0 : Real.sqrt (x 0) ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have hs1 : Real.sqrt (x 1) ≠ 0 := (Real.sqrt_pos.mpr hx.2).ne'
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte, mul_zero, one_mul, zero_add,
      one_div]
    rw [Real.sqrt_mul hx.1.le, Real.sqrt_div hx.2.le]
    field_simp [hs0, hs1]
    rw [Real.sq_sqrt hx.2.le]
  · simp only [Fin.isValue, Fin.mk_one, ↓reduceIte, mul_one, zero_ne_one, zero_mul, add_zero,
      one_ne_zero, one_div]
    rw [Real.sqrt_mul hx.1.le, Real.sqrt_div hx.1.le]
    field_simp [hs0, hs1]
    rw [Real.sq_sqrt hx.1.le]
  · simp
  · simp

private lemma differentiableAt_simArgsD {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ simArgsD y j) x := by
  fin_cases j
  · exact differentiableAt_y1_div_y0 hx
  · exact differentiableAt_pi.mp differentiableAt_id 2
  · exact differentiableAt_pi.mp differentiableAt_id 3

private lemma pderiv_simArgsD_zero {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (i : Fin 4) :
    pderiv i (fun y ↦ simArgsD y 0) x =
      if i = 0 then -(x 1 / x 0 ^ 2) else if i = 1 then (x 0)⁻¹ else 0 := by
  have hp0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  change pderiv i (fun y ↦ y 1 / y 0) x = _
  rw [pderiv_div hp1 hp0 hx.1.ne' i, pderiv_proj, pderiv_proj]
  have hx0 : x 0 ≠ 0 := hx.1.ne'
  fin_cases i
  · simp [neg_div]
  · simp only [Fin.isValue, Fin.mk_one, ↓reduceIte, one_mul, zero_ne_one, mul_zero, sub_zero,
      one_ne_zero]
    field_simp [hx0]
  · simp
  · simp

/-- First $\bar{y}$-partial of the $d = z / y$ similarity ansatz:
$v_{\bar{y}} = \sqrt{y z}\, X_{\bar{y}}(d, \bar{y}, \bar{z})$. -/
theorem pderivYBar_simAnsatzD {X : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hX : DifferentiableAt ℝ X (simArgsD x)) :
    pderivYBar (simAnsatzD X) x = Real.sqrt (x 0 * x 1) * pderiv 1 X (simArgsD x) := by
  have hp3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 3) x :=
    differentiableAt_pi.mp differentiableAt_id 3
  have hcomp : DifferentiableAt ℝ (fun y ↦ X (simArgsD y)) x :=
    hX.comp x (differentiableAt_pi.mpr (differentiableAt_simArgsD hx))
  have hsqrt := differentiableAt_sqrt_mul hx
  rw [pderivYBar_eq, simAnsatzD_eq, pderiv_add hp3 (hsqrt.fun_mul hcomp) 2,
    pderiv_proj, pderiv_mul hsqrt hcomp 2, pderiv_sqrt_mul hx 2,
    pderiv_comp_three hX (differentiableAt_simArgsD hx) 2, pderiv_simArgsD_zero hx 2]
  simp [pderiv_proj]

/-- First $\bar{z}$-partial of the $d = z / y$ similarity ansatz:
$v_{\bar{z}} = 1 + \sqrt{y z}\, X_{\bar{z}}(d, \bar{y}, \bar{z})$. -/
theorem pderivZBar_simAnsatzD {X : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hX : DifferentiableAt ℝ X (simArgsD x)) :
    pderivZBar (simAnsatzD X) x = 1 + Real.sqrt (x 0 * x 1) * pderiv 2 X (simArgsD x) := by
  have hp3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 3) x :=
    differentiableAt_pi.mp differentiableAt_id 3
  have hcomp : DifferentiableAt ℝ (fun y ↦ X (simArgsD y)) x :=
    hX.comp x (differentiableAt_pi.mpr (differentiableAt_simArgsD hx))
  have hsqrt := differentiableAt_sqrt_mul hx
  rw [pderivZBar_eq, simAnsatzD_eq, pderiv_add hp3 (hsqrt.fun_mul hcomp) 3,
    pderiv_proj, pderiv_mul hsqrt hcomp 3, pderiv_sqrt_mul hx 3,
    pderiv_comp_three hX (differentiableAt_simArgsD hx) 3, pderiv_simArgsD_zero hx 3]
  simp [pderiv_proj]

private lemma pderiv_yz_sqrt_mul_compD {G : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hG : DifferentiableAt ℝ G (simArgsD x)) (i : Fin 4)
    (hi : i = 0 ∨ i = 1) :
    pderiv i (fun y ↦ Real.sqrt (y 0 * y 1) * G (simArgsD y)) x =
      if i = 0 then
        (1 / 2) * Real.sqrt (x 1 / x 0) * G (simArgsD x) -
          Real.sqrt (x 1 / x 0) * (x 1 / x 0) * pderiv 0 G (simArgsD x)
      else
        (1 / 2) * Real.sqrt (x 0 / x 1) * G (simArgsD x) +
          Real.sqrt (x 1 / x 0) * pderiv 0 G (simArgsD x) := by
  have hcomp : DifferentiableAt ℝ (fun y ↦ G (simArgsD y)) x :=
    hG.comp x (differentiableAt_pi.mpr (differentiableAt_simArgsD hx))
  have hsqrt := differentiableAt_sqrt_mul hx
  rw [pderiv_mul hsqrt hcomp i, pderiv_sqrt_mul hx i,
    pderiv_comp_three hG (differentiableAt_simArgsD hx) i, pderiv_simArgsD_zero hx i]
  have hs0 : Real.sqrt (x 0) ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  rcases hi with rfl | rfl
  · simp only [↓reduceIte, simArgsD_one, simArgsD_two, pderiv_proj, Fin.reduceEq, mul_zero,
      add_zero]
    rw [Real.sqrt_mul hx.1.le, Real.sqrt_div hx.2.le]
    have key : Real.sqrt (x 0) * Real.sqrt (x 1) * -(x 1 / x 0 ^ 2) =
        -(Real.sqrt (x 1) / Real.sqrt (x 0) * (x 1 / x 0)) := by
      field_simp [hs0, hx.1.ne']
      rw [Real.sq_sqrt hx.1.le]
      ring
    linear_combination pderiv 0 G (simArgsD x) * key
  · simp only [Fin.reduceEq, ↓reduceIte, simArgsD_one, simArgsD_two, pderiv_proj, mul_zero,
      add_zero]
    rw [Real.sqrt_mul hx.1.le, Real.sqrt_div hx.2.le]
    have key : Real.sqrt (x 0) * Real.sqrt (x 1) * (x 0)⁻¹ =
        Real.sqrt (x 1) / Real.sqrt (x 0) := by
      field_simp [hs0, hx.1.ne']
      rw [Real.sq_sqrt hx.1.le, mul_comm]
    linear_combination pderiv 0 G (simArgsD x) * key

private lemma isOpen_simPullbackD {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) :
    IsOpen (simDomain ∩ simArgsD ⁻¹' V) :=
  continuousOn_simArgsD.isOpen_inter_preimage isOpen_simDomain hV

/-- Second mixed partial $v_{y,\bar{y}}$ in the $d = z / y$ parameterization (`main.tex:173`):
$v_{\bar{y}, y} = \frac{1}{2} d^{1/2} X_{\bar{y}} - d^{3/2} X_{\bar{y}, d}$. -/
theorem pderivY_pderivYBar_simAnsatzD {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgsD x ∈ V) :
    pderivY (pderivYBar (simAnsatzD X)) x =
      (1 / 2) * Real.sqrt (x 1 / x 0) * pderiv 1 X (simArgsD x) -
        Real.sqrt (x 1 / x 0) * (x 1 / x 0) * pderiv 0 (pderiv 1 X) (simArgsD x) := by
  have hU := isOpen_simPullbackD hV
  have hcongr : ∀ u ∈ simDomain ∩ simArgsD ⁻¹' V,
      pderivYBar (simAnsatzD X) u = Real.sqrt (u 0 * u 1) * pderiv 1 X (simArgsD u) :=
    fun u hu ↦ pderivYBar_simAnsatzD hu.1 (differentiableAt_of_contDiffOn_two hV hX hu.2)
  rw [pderivY_eq, pderiv_congr_on hU hcongr ⟨hx, hxV⟩ 0]
  simpa using pderiv_yz_sqrt_mul_compD hx
    (differentiableAt_pderiv_of_contDiffOn_open hV hX hxV 1) 0 (Or.inl rfl)

/-- Second mixed partial $v_{z,\bar{y}}$ in the $d = z / y$ parameterization (`main.tex:174`):
$v_{\bar{y}, z} = \frac{1}{2} d^{-1/2} X_{\bar{y}} + d^{1/2} X_{\bar{y}, d}$. -/
theorem pderivZ_pderivYBar_simAnsatzD {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgsD x ∈ V) :
    pderivZ (pderivYBar (simAnsatzD X)) x =
      (1 / 2) * Real.sqrt (x 0 / x 1) * pderiv 1 X (simArgsD x) +
        Real.sqrt (x 1 / x 0) * pderiv 0 (pderiv 1 X) (simArgsD x) := by
  have hU := isOpen_simPullbackD hV
  have hcongr : ∀ u ∈ simDomain ∩ simArgsD ⁻¹' V,
      pderivYBar (simAnsatzD X) u = Real.sqrt (u 0 * u 1) * pderiv 1 X (simArgsD u) :=
    fun u hu ↦ pderivYBar_simAnsatzD hu.1 (differentiableAt_of_contDiffOn_two hV hX hu.2)
  rw [pderivZ_eq, pderiv_congr_on hU hcongr ⟨hx, hxV⟩ 1]
  simpa using pderiv_yz_sqrt_mul_compD hx
    (differentiableAt_pderiv_of_contDiffOn_open hV hX hxV 1) 1 (Or.inr rfl)

/-- Second mixed partial $v_{y,\bar{z}}$ in the $d = z / y$ parameterization (`main.tex:177`):
$v_{\bar{z}, y} = \frac{1}{2} d^{1/2} X_{\bar{z}} - d^{3/2} X_{\bar{z}, d}$. -/
theorem pderivY_pderivZBar_simAnsatzD {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgsD x ∈ V) :
    pderivY (pderivZBar (simAnsatzD X)) x =
      (1 / 2) * Real.sqrt (x 1 / x 0) * pderiv 2 X (simArgsD x) -
        Real.sqrt (x 1 / x 0) * (x 1 / x 0) * pderiv 0 (pderiv 2 X) (simArgsD x) := by
  have hU := isOpen_simPullbackD hV
  have hcongr : ∀ u ∈ simDomain ∩ simArgsD ⁻¹' V,
      pderivZBar (simAnsatzD X) u = 1 + Real.sqrt (u 0 * u 1) * pderiv 2 X (simArgsD u) :=
    fun u hu ↦ pderivZBar_simAnsatzD hu.1 (differentiableAt_of_contDiffOn_two hV hX hu.2)
  have hd2 := differentiableAt_pderiv_of_contDiffOn_open hV hX hxV 2
  have hcomp : DifferentiableAt ℝ (fun y ↦ pderiv 2 X (simArgsD y)) x :=
    hd2.comp x (differentiableAt_pi.mpr (differentiableAt_simArgsD hx))
  rw [pderivY_eq, pderiv_congr_on hU hcongr ⟨hx, hxV⟩ 0,
    pderiv_add (differentiableAt_const 1) ((differentiableAt_sqrt_mul hx).fun_mul hcomp) 0,
    pderiv_const, zero_add]
  simpa using pderiv_yz_sqrt_mul_compD hx hd2 0 (Or.inl rfl)

/-- Second mixed partial $v_{z,\bar{z}}$ in the $d = z / y$ parameterization (`main.tex:178`):
$v_{\bar{z}, z} = \frac{1}{2} d^{-1/2} X_{\bar{z}} + d^{1/2} X_{\bar{z}, d}$. -/
theorem pderivZ_pderivZBar_simAnsatzD {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgsD x ∈ V) :
    pderivZ (pderivZBar (simAnsatzD X)) x =
      (1 / 2) * Real.sqrt (x 0 / x 1) * pderiv 2 X (simArgsD x) +
        Real.sqrt (x 1 / x 0) * pderiv 0 (pderiv 2 X) (simArgsD x) := by
  have hU := isOpen_simPullbackD hV
  have hcongr : ∀ u ∈ simDomain ∩ simArgsD ⁻¹' V,
      pderivZBar (simAnsatzD X) u = 1 + Real.sqrt (u 0 * u 1) * pderiv 2 X (simArgsD u) :=
    fun u hu ↦ pderivZBar_simAnsatzD hu.1 (differentiableAt_of_contDiffOn_two hV hX hu.2)
  have hd2 := differentiableAt_pderiv_of_contDiffOn_open hV hX hxV 2
  have hcomp : DifferentiableAt ℝ (fun y ↦ pderiv 2 X (simArgsD y)) x :=
    hd2.comp x (differentiableAt_pi.mpr (differentiableAt_simArgsD hx))
  rw [pderivZ_eq, pderiv_congr_on hU hcongr ⟨hx, hxV⟩ 1,
    pderiv_add (differentiableAt_const 1) ((differentiableAt_sqrt_mul hx).fun_mul hcomp) 1,
    pderiv_const, zero_add]
  simpa using pderiv_yz_sqrt_mul_compD hx hd2 1 (Or.inr rfl)

/-! ### Logarithmic similarity coordinates $D = \ln(z / y)$ and Eq. (11) -/

/-- Similarity coordinates $(D, \bar{y}, \bar{z}) = (\ln(z/y), \bar{y}, \bar{z})$. -/
noncomputable def simArgs (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  coord3 (Real.log (x 1 / x 0)) (x 2) (x 3)

/-- Definitional formula for `simArgs`. -/
lemma simArgs_def (x : Fin 4 → ℝ) :
    simArgs x = coord3 (Real.log (x 1 / x 0)) (x 2) (x 3) := rfl

@[simp] lemma simArgs_zero (x : Fin 4 → ℝ) : simArgs x 0 = Real.log (x 1 / x 0) := rfl
@[simp] lemma simArgs_one (x : Fin 4 → ℝ) : simArgs x 1 = x 2 := rfl
@[simp] lemma simArgs_two (x : Fin 4 → ℝ) : simArgs x 2 = x 3 := rfl

/-- Similarity ansatz $v(y, z, \bar{y}, \bar{z}) = \bar{z} + \sqrt{y z}\, X(\ln(z/y), \bar{y},
\bar{z})$. -/
noncomputable def simAnsatz (X : (Fin 3 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  x 3 + Real.sqrt (x 0 * x 1) * X (simArgs x)

/-- Definitional formula for `simAnsatz`. -/
lemma simAnsatz_def (X : (Fin 3 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    simAnsatz X x = x 3 + Real.sqrt (x 0 * x 1) * X (simArgs x) := rfl

/-- Function-level definitional formula for `simAnsatz`. -/
lemma simAnsatz_eq (X : (Fin 3 → ℝ) → ℝ) :
    simAnsatz X = fun x ↦ x 3 + Real.sqrt (x 0 * x 1) * X (simArgs x) := rfl

/-- `simArgs` is continuous on `simDomain`. -/
lemma continuousOn_simArgs : ContinuousOn simArgs simDomain := by
  refine continuousOn_pi.mpr fun j ↦ ?_
  fin_cases j
  · refine ContinuousOn.log ((continuous_apply 1).continuousOn.div
      (continuous_apply 0).continuousOn fun x hx ↦ hx.1.ne') ?_
    intro x hx
    exact (div_pos hx.2 hx.1).ne'
  · exact (continuous_apply 2).continuousOn
  · exact (continuous_apply 3).continuousOn

private lemma differentiableAt_simArgs {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ simArgs y j) x := by
  fin_cases j
  · exact (differentiableAt_y1_div_y0 hx).log (div_pos hx.2 hx.1).ne'
  · exact differentiableAt_pi.mp differentiableAt_id 2
  · exact differentiableAt_pi.mp differentiableAt_id 3

private lemma pderiv_simArgs_zero {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (i : Fin 4) :
    pderiv i (fun y ↦ simArgs y 0) x =
      if i = 0 then -(x 0)⁻¹ else if i = 1 then (x 1)⁻¹ else 0 := by
  have hp0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  change pderiv i (fun y ↦ Real.log (y 1 / y 0)) x = _
  rw [pderiv_log (differentiableAt_y1_div_y0 hx) (div_pos hx.2 hx.1).ne' i,
    pderiv_div hp1 hp0 hx.1.ne' i, pderiv_proj, pderiv_proj]
  have hx0 : x 0 ≠ 0 := hx.1.ne'
  have hx1 : x 1 ≠ 0 := hx.2.ne'
  fin_cases i
  · simp; field_simp [hx0, hx1]
  · simp; field_simp [hx0, hx1]
  · simp
  · simp

private lemma mul_sqrt_div_left {x : Fin 4 → ℝ} (hx : x ∈ simDomain) :
    x 0 * Real.sqrt (x 1 / x 0) = Real.sqrt (x 0 * x 1) := by
  have hs0 : Real.sqrt (x 0) ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  rw [Real.sqrt_div hx.2.le, Real.sqrt_mul hx.1.le]
  field_simp [hs0]
  rw [Real.sq_sqrt hx.1.le, mul_comm]

private lemma mul_sqrt_div_right {x : Fin 4 → ℝ} (hx : x ∈ simDomain) :
    x 1 * Real.sqrt (x 0 / x 1) = Real.sqrt (x 0 * x 1) := by
  have hs1 : Real.sqrt (x 1) ≠ 0 := (Real.sqrt_pos.mpr hx.2).ne'
  rw [Real.sqrt_div hx.1.le, Real.sqrt_mul hx.1.le]
  field_simp [hs1]
  rw [Real.sq_sqrt hx.2.le, mul_comm]

/-- First $\bar{y}$-partial of the similarity ansatz:
$v_{\bar{y}} = \sqrt{y z}\, X_{\bar{y}}(D, \bar{y}, \bar{z})$. -/
theorem pderivYBar_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hX : DifferentiableAt ℝ X (simArgs x)) :
    pderivYBar (simAnsatz X) x = Real.sqrt (x 0 * x 1) * pderiv 1 X (simArgs x) := by
  have hp3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 3) x :=
    differentiableAt_pi.mp differentiableAt_id 3
  have hcomp : DifferentiableAt ℝ (fun y ↦ X (simArgs y)) x :=
    hX.comp x (differentiableAt_pi.mpr (differentiableAt_simArgs hx))
  have hsqrt := differentiableAt_sqrt_mul hx
  rw [pderivYBar_eq, simAnsatz_eq, pderiv_add hp3 (hsqrt.fun_mul hcomp) 2,
    pderiv_proj, pderiv_mul hsqrt hcomp 2, pderiv_sqrt_mul hx 2,
    pderiv_comp_three hX (differentiableAt_simArgs hx) 2, pderiv_simArgs_zero hx 2]
  simp [pderiv_proj]

/-- First $\bar{z}$-partial of the similarity ansatz:
$v_{\bar{z}} = 1 + \sqrt{y z}\, X_{\bar{z}}(D, \bar{y}, \bar{z})$. -/
theorem pderivZBar_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hX : DifferentiableAt ℝ X (simArgs x)) :
    pderivZBar (simAnsatz X) x = 1 + Real.sqrt (x 0 * x 1) * pderiv 2 X (simArgs x) := by
  have hp3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 3) x :=
    differentiableAt_pi.mp differentiableAt_id 3
  have hcomp : DifferentiableAt ℝ (fun y ↦ X (simArgs y)) x :=
    hX.comp x (differentiableAt_pi.mpr (differentiableAt_simArgs hx))
  have hsqrt := differentiableAt_sqrt_mul hx
  rw [pderivZBar_eq, simAnsatz_eq, pderiv_add hp3 (hsqrt.fun_mul hcomp) 3,
    pderiv_proj, pderiv_mul hsqrt hcomp 3, pderiv_sqrt_mul hx 3,
    pderiv_comp_three hX (differentiableAt_simArgs hx) 3, pderiv_simArgs_zero hx 3]
  simp [pderiv_proj]

private lemma pderiv_yz_sqrt_mul_comp {G : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hG : DifferentiableAt ℝ G (simArgs x)) (i : Fin 4)
    (hi : i = 0 ∨ i = 1) :
    pderiv i (fun y ↦ Real.sqrt (y 0 * y 1) * G (simArgs y)) x =
      if i = 0 then
        (1 / 2) * Real.sqrt (x 1 / x 0) * G (simArgs x) -
          Real.sqrt (x 1 / x 0) * pderiv 0 G (simArgs x)
      else
        (1 / 2) * Real.sqrt (x 0 / x 1) * G (simArgs x) +
          Real.sqrt (x 0 / x 1) * pderiv 0 G (simArgs x) := by
  have hcomp : DifferentiableAt ℝ (fun y ↦ G (simArgs y)) x :=
    hG.comp x (differentiableAt_pi.mpr (differentiableAt_simArgs hx))
  have hsqrt := differentiableAt_sqrt_mul hx
  rw [pderiv_mul hsqrt hcomp i, pderiv_sqrt_mul hx i,
    pderiv_comp_three hG (differentiableAt_simArgs hx) i, pderiv_simArgs_zero hx i]
  have hs0 : Real.sqrt (x 0) ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have hs1 : Real.sqrt (x 1) ≠ 0 := (Real.sqrt_pos.mpr hx.2).ne'
  rcases hi with rfl | rfl
  · simp only [↓reduceIte, simArgs_one, simArgs_two, pderiv_proj, Fin.reduceEq, mul_zero, add_zero]
    rw [Real.sqrt_mul hx.1.le, Real.sqrt_div hx.2.le]
    have key : Real.sqrt (x 0) * Real.sqrt (x 1) * -(x 0)⁻¹ =
        -(Real.sqrt (x 1) / Real.sqrt (x 0)) := by
      field_simp [hs0, hx.1.ne']
      rw [Real.sq_sqrt hx.1.le]
    linear_combination pderiv 0 G (simArgs x) * key
  · simp only [Fin.reduceEq, ↓reduceIte, simArgs_one, simArgs_two, pderiv_proj, mul_zero, add_zero]
    rw [Real.sqrt_mul hx.1.le, Real.sqrt_div hx.1.le]
    have key : Real.sqrt (x 0) * Real.sqrt (x 1) * (x 1)⁻¹ =
        Real.sqrt (x 0) / Real.sqrt (x 1) := by
      field_simp [hs1, hx.2.ne']
      rw [Real.sq_sqrt hx.2.le]
    linear_combination pderiv 0 G (simArgs x) * key

private lemma isOpen_simPullback {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) :
    IsOpen (simDomain ∩ simArgs ⁻¹' V) :=
  continuousOn_simArgs.isOpen_inter_preimage isOpen_simDomain hV

/-- Second mixed partial $v_{y,\bar{y}}$ of the similarity ansatz. -/
theorem pderivY_pderivYBar_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgs x ∈ V) :
    pderivY (pderivYBar (simAnsatz X)) x =
      (1 / 2) * Real.sqrt (x 1 / x 0) * pderiv 1 X (simArgs x) -
        Real.sqrt (x 1 / x 0) * pderiv 0 (pderiv 1 X) (simArgs x) := by
  have hU := isOpen_simPullback hV
  have hcongr : ∀ u ∈ simDomain ∩ simArgs ⁻¹' V,
      pderivYBar (simAnsatz X) u = Real.sqrt (u 0 * u 1) * pderiv 1 X (simArgs u) :=
    fun u hu ↦ pderivYBar_simAnsatz hu.1 (differentiableAt_of_contDiffOn_two hV hX hu.2)
  rw [pderivY_eq, pderiv_congr_on hU hcongr ⟨hx, hxV⟩ 0]
  simpa using pderiv_yz_sqrt_mul_comp hx
    (differentiableAt_pderiv_of_contDiffOn_open hV hX hxV 1) 0 (Or.inl rfl)

/-- Second mixed partial $v_{z,\bar{y}}$ of the similarity ansatz. -/
theorem pderivZ_pderivYBar_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgs x ∈ V) :
    pderivZ (pderivYBar (simAnsatz X)) x =
      (1 / 2) * Real.sqrt (x 0 / x 1) * pderiv 1 X (simArgs x) +
        Real.sqrt (x 0 / x 1) * pderiv 0 (pderiv 1 X) (simArgs x) := by
  have hU := isOpen_simPullback hV
  have hcongr : ∀ u ∈ simDomain ∩ simArgs ⁻¹' V,
      pderivYBar (simAnsatz X) u = Real.sqrt (u 0 * u 1) * pderiv 1 X (simArgs u) :=
    fun u hu ↦ pderivYBar_simAnsatz hu.1 (differentiableAt_of_contDiffOn_two hV hX hu.2)
  rw [pderivZ_eq, pderiv_congr_on hU hcongr ⟨hx, hxV⟩ 1]
  simpa using pderiv_yz_sqrt_mul_comp hx
    (differentiableAt_pderiv_of_contDiffOn_open hV hX hxV 1) 1 (Or.inr rfl)

/-- Second mixed partial $v_{y,\bar{z}}$ of the similarity ansatz. -/
theorem pderivY_pderivZBar_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgs x ∈ V) :
    pderivY (pderivZBar (simAnsatz X)) x =
      (1 / 2) * Real.sqrt (x 1 / x 0) * pderiv 2 X (simArgs x) -
        Real.sqrt (x 1 / x 0) * pderiv 0 (pderiv 2 X) (simArgs x) := by
  have hU := isOpen_simPullback hV
  have hcongr : ∀ u ∈ simDomain ∩ simArgs ⁻¹' V,
      pderivZBar (simAnsatz X) u = 1 + Real.sqrt (u 0 * u 1) * pderiv 2 X (simArgs u) :=
    fun u hu ↦ pderivZBar_simAnsatz hu.1 (differentiableAt_of_contDiffOn_two hV hX hu.2)
  have hd2 := differentiableAt_pderiv_of_contDiffOn_open hV hX hxV 2
  have hcomp : DifferentiableAt ℝ (fun y ↦ pderiv 2 X (simArgs y)) x :=
    hd2.comp x (differentiableAt_pi.mpr (differentiableAt_simArgs hx))
  rw [pderivY_eq, pderiv_congr_on hU hcongr ⟨hx, hxV⟩ 0,
    pderiv_add (differentiableAt_const 1) ((differentiableAt_sqrt_mul hx).fun_mul hcomp) 0,
    pderiv_const, zero_add]
  simpa using pderiv_yz_sqrt_mul_comp hx hd2 0 (Or.inl rfl)

/-- Second mixed partial $v_{z,\bar{z}}$ of the similarity ansatz. -/
theorem pderivZ_pderivZBar_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgs x ∈ V) :
    pderivZ (pderivZBar (simAnsatz X)) x =
      (1 / 2) * Real.sqrt (x 0 / x 1) * pderiv 2 X (simArgs x) +
        Real.sqrt (x 0 / x 1) * pderiv 0 (pderiv 2 X) (simArgs x) := by
  have hU := isOpen_simPullback hV
  have hcongr : ∀ u ∈ simDomain ∩ simArgs ⁻¹' V,
      pderivZBar (simAnsatz X) u = 1 + Real.sqrt (u 0 * u 1) * pderiv 2 X (simArgs u) :=
    fun u hu ↦ pderivZBar_simAnsatz hu.1 (differentiableAt_of_contDiffOn_two hV hX hu.2)
  have hd2 := differentiableAt_pderiv_of_contDiffOn_open hV hX hxV 2
  have hcomp : DifferentiableAt ℝ (fun y ↦ pderiv 2 X (simArgs y)) x :=
    hd2.comp x (differentiableAt_pi.mpr (differentiableAt_simArgs hx))
  rw [pderivZ_eq, pderiv_congr_on hU hcongr ⟨hx, hxV⟩ 1,
    pderiv_add (differentiableAt_const 1) ((differentiableAt_sqrt_mul hx).fun_mul hcomp) 1,
    pderiv_const, zero_add]
  simpa using pderiv_yz_sqrt_mul_comp hx hd2 1 (Or.inr rfl)

/-- Euler homogeneity relation $v_{\bar{y}} = y v_{y,\bar{y}} + z v_{z,\bar{y}}$ for
`simAnsatz X`. -/
theorem euler_pderivYBar_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgs x ∈ V) :
    pderivYBar (simAnsatz X) x =
      x 0 * pderivY (pderivYBar (simAnsatz X)) x + x 1 * pderivZ (pderivYBar (simAnsatz X)) x := by
  rw [pderivYBar_simAnsatz hx (differentiableAt_of_contDiffOn_two hV hX hxV),
    pderivY_pderivYBar_simAnsatz hV hX hx hxV, pderivZ_pderivYBar_simAnsatz hV hX hx hxV]
  linear_combination -(1 / 2) * pderiv 1 X (simArgs x) *
      (mul_sqrt_div_left hx + mul_sqrt_div_right hx) +
    pderiv 0 (pderiv 1 X) (simArgs x) * (mul_sqrt_div_left hx - mul_sqrt_div_right hx)

/-- Euler homogeneity relation $v_{\bar{z}} = 1 + y v_{y,\bar{z}} + z v_{z,\bar{z}}$ for
`simAnsatz X`. -/
theorem euler_pderivZBar_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgs x ∈ V) :
    pderivZBar (simAnsatz X) x =
      1 + x 0 * pderivY (pderivZBar (simAnsatz X)) x +
        x 1 * pderivZ (pderivZBar (simAnsatz X)) x := by
  rw [pderivZBar_simAnsatz hx (differentiableAt_of_contDiffOn_two hV hX hxV),
    pderivY_pderivZBar_simAnsatz hV hX hx hxV, pderivZ_pderivZBar_simAnsatz hV hX hx hxV]
  linear_combination -(1 / 2) * pderiv 2 X (simArgs x) *
      (mul_sqrt_div_left hx + mul_sqrt_div_right hx) +
    pderiv 0 (pderiv 2 X) (simArgs x) * (mul_sqrt_div_left hx - mul_sqrt_div_right hx)

/-- The 3D Monge--Ampère-type operator
$X_{\bar{y}} X_{\bar{z}, D} - X_{\bar{z}} X_{\bar{y}, D}$ in variables $(D, \bar{y}, \bar{z})$. -/
noncomputable def mongeAmpereSimOp (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  pderiv 1 X q * pderiv 2 (pderiv 0 X) q - pderiv 2 X q * pderiv 1 (pderiv 0 X) q

/-- Definitional formula for `mongeAmpereSimOp`. -/
lemma mongeAmpereSimOp_def (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    mongeAmpereSimOp X q =
      pderiv 1 X q * pderiv 2 (pderiv 0 X) q - pderiv 2 X q * pderiv 1 (pderiv 0 X) q := rfl

/-- `X` satisfies the similarity Monge--Ampère equation on `W` if `mongeAmpereSimOp X q = 1`
on `W`. -/
def IsMongeAmpereSimSolOn (X : (Fin 3 → ℝ) → ℝ) (W : Set (Fin 3 → ℝ)) : Prop :=
  ∀ q ∈ W, mongeAmpereSimOp X q = 1

/-- Definitional unfolding of `IsMongeAmpereSimSolOn`. -/
lemma isMongeAmpereSimSolOn_iff (X : (Fin 3 → ℝ) → ℝ) (W : Set (Fin 3 → ℝ)) :
    IsMongeAmpereSimSolOn X W ↔ ∀ q ∈ W, mongeAmpereSimOp X q = 1 := Iff.rfl

/-- Determinant reduction for the $d = z / y$ similarity ansatz (`main.tex:168-179`):
`plebanskiDet (simAnsatzD X) x = (x 1 / x 0) * mongeAmpereSimOp X (simArgsD x)` on
`simDomain`. -/
theorem plebanskiDet_simAnsatzD {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgsD x ∈ V) :
    plebanskiDet (simAnsatzD X) x = (x 1 / x 0) * mongeAmpereSimOp X (simArgsD x) := by
  rw [plebanskiDet_def, pderivY_pderivYBar_simAnsatzD hV hX hx hxV,
    pderivZ_pderivZBar_simAnsatzD hV hX hx hxV, pderivY_pderivZBar_simAnsatzD hV hX hx hxV,
    pderivZ_pderivYBar_simAnsatzD hV hX hx hxV, mongeAmpereSimOp_def,
    pderiv_comm_on hV hX hxV 0 1, pderiv_comm_on hV hX hxV 0 2]
  have hprod : Real.sqrt (x 1 / x 0) * Real.sqrt (x 0 / x 1) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hx.2.le hx.1.le), div_mul_div_cancel₀ hx.1.ne',
      div_self hx.2.ne', Real.sqrt_one]
  have hsq : Real.sqrt (x 1 / x 0) * Real.sqrt (x 1 / x 0) = x 1 / x 0 :=
    Real.mul_self_sqrt (div_nonneg hx.2.le hx.1.le)
  set d := x 1 / x 0
  set s₁ := Real.sqrt d
  set s₀ := Real.sqrt (x 0 / x 1)
  set a := pderiv 1 X (simArgsD x)
  set b := pderiv 2 (pderiv 0 X) (simArgsD x)
  set c := pderiv 2 X (simArgsD x)
  set e := pderiv 1 (pderiv 0 X) (simArgsD x)
  calc ((1 / 2 * s₁ * a - s₁ * d * e) * (1 / 2 * s₀ * c + s₁ * b) -
        (1 / 2 * s₁ * c - s₁ * d * b) * (1 / 2 * s₀ * a + s₁ * e))
      = (1 / 2) * (s₁ * s₁ + s₁ * s₀ * d) * (a * b - c * e) := by ring
    _ = (1 / 2) * (d + 1 * d) * (a * b - c * e) := by rw [hsq, hprod]
    _ = d * (a * b - c * e) := by ring

/-- Exact determinant reduction `plebanskiDet (simAnsatz X) x = mongeAmpereSimOp X (simArgs x)`
on `simDomain`. -/
theorem plebanskiDet_simAnsatz {X : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hxV : simArgs x ∈ V) :
    plebanskiDet (simAnsatz X) x = mongeAmpereSimOp X (simArgs x) := by
  rw [plebanskiDet_def, pderivY_pderivYBar_simAnsatz hV hX hx hxV,
    pderivZ_pderivZBar_simAnsatz hV hX hx hxV, pderivY_pderivZBar_simAnsatz hV hX hx hxV,
    pderivZ_pderivYBar_simAnsatz hV hX hx hxV, mongeAmpereSimOp_def,
    pderiv_comm_on hV hX hxV 0 1, pderiv_comm_on hV hX hxV 0 2]
  have hprod : Real.sqrt (x 1 / x 0) * Real.sqrt (x 0 / x 1) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hx.2.le hx.1.le), div_mul_div_cancel₀ hx.1.ne',
      div_self hx.2.ne', Real.sqrt_one]
  set a := pderiv 1 X (simArgs x)
  set b := pderiv 2 (pderiv 0 X) (simArgs x)
  set c := pderiv 2 X (simArgs x)
  set d := pderiv 1 (pderiv 0 X) (simArgs x)
  calc ((1 / 2 * Real.sqrt (x 1 / x 0) * a - Real.sqrt (x 1 / x 0) * d) *
        (1 / 2 * Real.sqrt (x 0 / x 1) * c + Real.sqrt (x 0 / x 1) * b) -
      (1 / 2 * Real.sqrt (x 1 / x 0) * c - Real.sqrt (x 1 / x 0) * b) *
        (1 / 2 * Real.sqrt (x 0 / x 1) * a + Real.sqrt (x 0 / x 1) * d))
      = (Real.sqrt (x 1 / x 0) * Real.sqrt (x 0 / x 1)) * (a * b - c * d) := by ring
    _ = a * b - c * d := by rw [hprod, one_mul]

/-- Any $C^2$ solution `X` of `IsMongeAmpereSimSolOn X V` yields a 4D Plebański solution
`simAnsatz X` satisfying `IsFirstOrderSystemI (simAnsatz X) (-pderivYBar (simAnsatz X)) U`. -/
theorem isPlebanskiSolOn_and_firstOrder_simAnsatz {X : (Fin 3 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X V)
    (hU : U ⊆ simDomain) (hUV : Set.MapsTo simArgs U V) (hsol : IsMongeAmpereSimSolOn X V) :
    IsPlebanskiSolOn (simAnsatz X) U ∧
      IsFirstOrderSystemI (simAnsatz X) (-pderivYBar (simAnsatz X)) U := by
  have hpleb : IsPlebanskiSolOn (simAnsatz X) U := by
    intro x hx
    rw [plebanskiDet_simAnsatz hV hX (hU hx) (hUV hx)]
    exact hsol (simArgs x) (hUV hx)
  refine ⟨hpleb, (isFirstOrderSystemI_neg_pderivYBar_iff hpleb).mpr fun x hx ↦ ?_⟩
  exact ⟨euler_pderivYBar_simAnsatz hV hX (hU hx) (hUV hx),
    euler_pderivZBar_simAnsatz hV hX (hU hx) (hUV hx)⟩

/-! ### Wronskian parameter method for Eq. (11) (`main.tex:184-192`) -/

/-- Parameter Wronskian $\Phi_{D, c_1} \Phi_{c_2} - \Phi_{D, c_2} \Phi_{c_1}$ of a 3-variable
family $\Phi(D, c_1, c_2)$. -/
noncomputable def wronskianSimParam (Φ : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  pderiv 1 (pderiv 0 Φ) p * pderiv 2 Φ p - pderiv 2 (pderiv 0 Φ) p * pderiv 1 Φ p

/-- Definitional formula for `wronskianSimParam`. -/
lemma wronskianSimParam_def (Φ : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    wronskianSimParam Φ p =
      pderiv 1 (pderiv 0 Φ) p * pderiv 2 Φ p - pderiv 2 (pderiv 0 Φ) p * pderiv 1 Φ p := rfl

/-- If $\Phi(D, c_1, c_2)$ solves $\Phi_{D,D} = F(\Phi, D)$ on an open set `P`, then the
parameter Wronskian `wronskianSimParam Φ` is conserved in `D`. -/
theorem pderiv_wronskianSimParam_eq_zero {Φ : (Fin 3 → ℝ) → ℝ} {F : (Fin 2 → ℝ) → ℝ}
    {P : Set (Fin 3 → ℝ)} (hP : IsOpen P) (hΦ : ContDiffOn ℝ 3 Φ P)
    (hode : ∀ p ∈ P, pderiv 0 (pderiv 0 Φ) p = F (coord2 (Φ p) (p 0)))
    {p : Fin 3 → ℝ} (hp : p ∈ P) (hF : DifferentiableAt ℝ F (coord2 (Φ p) (p 0))) :
    pderiv 0 (wronskianSimParam Φ) p = 0 := by
  have hΦ2 : ContDiffOn ℝ 2 Φ P := hΦ.of_le (by norm_num)
  have hd1 := differentiableAt_pderiv_of_contDiffOn_three hP hΦ hp
  have hd2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hP hΦ hp
  have hdΦ := differentiableAt_of_contDiffOn_three hP hΦ hp
  have hp0 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 0) p :=
    differentiableAt_pi.mp differentiableAt_id 0
  have harg := differentiableAt_coord2 hdΦ hp0
  have hdiff1 : pderiv 1 (pderiv 0 (pderiv 0 Φ)) p =
      pderiv 0 F (coord2 (Φ p) (p 0)) * pderiv 1 Φ p := by
    rw [pderiv_congr_on hP hode hp 1, pderiv_comp_two hF harg 1]
    simp [pderiv_proj]
  have hdiff2 : pderiv 2 (pderiv 0 (pderiv 0 Φ)) p =
      pderiv 0 F (coord2 (Φ p) (p 0)) * pderiv 2 Φ p := by
    rw [pderiv_congr_on hP hode hp 2, pderiv_comp_two hF harg 2]
    simp [pderiv_proj]
  change pderiv 0 (fun u ↦ pderiv 1 (pderiv 0 Φ) u * pderiv 2 Φ u -
    pderiv 2 (pderiv 0 Φ) u * pderiv 1 Φ u) p = 0
  rw [pderiv_sub ((hd2 1 0).fun_mul (hd1 2)) ((hd2 2 0).fun_mul (hd1 1)) 0,
    pderiv_mul (hd2 1 0) (hd1 2) 0, pderiv_mul (hd2 2 0) (hd1 1) 0,
    pderiv_comm_three_left_on hP hΦ hp 0 1 0,
    pderiv_comm_three_left_on hP hΦ hp 0 2 0,
    pderiv_comm_on hP hΦ2 hp 0 2, pderiv_comm_on hP hΦ2 hp 0 1,
    hdiff1, hdiff2]
  ring

/-- Substitution map $(D, \bar{y}, \bar{z}) \mapsto (D, c_1(\bar{y}, \bar{z}),
c_2(\bar{y}, \bar{z}))$. -/
def simParamMap (c₁ c₂ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  coord3 (q 0) (c₁ (coord2 (q 1) (q 2))) (c₂ (coord2 (q 1) (q 2)))

/-- Definitional formula for `simParamMap`. -/
lemma simParamMap_def (c₁ c₂ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    simParamMap c₁ c₂ q =
      coord3 (q 0) (c₁ (coord2 (q 1) (q 2))) (c₂ (coord2 (q 1) (q 2))) := rfl

@[simp] lemma simParamMap_zero (c₁ c₂ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    simParamMap c₁ c₂ q 0 = q 0 := rfl
@[simp] lemma simParamMap_one (c₁ c₂ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    simParamMap c₁ c₂ q 1 = c₁ (coord2 (q 1) (q 2)) := rfl
@[simp] lemma simParamMap_two (c₁ c₂ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    simParamMap c₁ c₂ q 2 = c₂ (coord2 (q 1) (q 2)) := rfl

/-- Parameterized similarity profile $X(D, \bar{y}, \bar{z}) = \Phi(D, c_1(\bar{y}, \bar{z}),
c_2(\bar{y}, \bar{z}))$. -/
def simParamComp (Φ : (Fin 3 → ℝ) → ℝ) (c₁ c₂ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  Φ (simParamMap c₁ c₂ q)

/-- Definitional formula for `simParamComp`. -/
lemma simParamComp_def (Φ : (Fin 3 → ℝ) → ℝ) (c₁ c₂ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    simParamComp Φ c₁ c₂ q = Φ (simParamMap c₁ c₂ q) := rfl

/-- Function-level definitional formula for `simParamComp`. -/
lemma simParamComp_eq (Φ : (Fin 3 → ℝ) → ℝ) (c₁ c₂ : (Fin 2 → ℝ) → ℝ) :
    simParamComp Φ c₁ c₂ = fun q ↦ Φ (simParamMap c₁ c₂ q) := rfl

private lemma pderiv_simParamComp {Φ : (Fin 3 → ℝ) → ℝ} {c₁ c₂ : (Fin 2 → ℝ) → ℝ}
    {q : Fin 3 → ℝ} (hΦ : DifferentiableAt ℝ Φ (simParamMap c₁ c₂ q))
    (hc₁ : DifferentiableAt ℝ c₁ (coord2 (q 1) (q 2)))
    (hc₂ : DifferentiableAt ℝ c₂ (coord2 (q 1) (q 2))) (i : Fin 3) :
    pderiv i (simParamComp Φ c₁ c₂) q =
      match i with
      | 0 => pderiv 0 Φ (simParamMap c₁ c₂ q)
      | 1 => pderiv 1 Φ (simParamMap c₁ c₂ q) * pderiv 0 c₁ (coord2 (q 1) (q 2)) +
          pderiv 2 Φ (simParamMap c₁ c₂ q) * pderiv 0 c₂ (coord2 (q 1) (q 2))
      | 2 => pderiv 1 Φ (simParamMap c₁ c₂ q) * pderiv 1 c₁ (coord2 (q 1) (q 2)) +
          pderiv 2 Φ (simParamMap c₁ c₂ q) * pderiv 1 c₂ (coord2 (q 1) (q 2)) := by
  have hp0 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 0) q :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp1 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 1) q :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hp2 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 2) q :=
    differentiableAt_pi.mp differentiableAt_id 2
  have h12 := differentiableAt_coord2 hp1 hp2
  have hc1u : DifferentiableAt ℝ (fun u ↦ c₁ (coord2 (u 1) (u 2))) q :=
    hc₁.comp q (differentiableAt_pi.mpr h12)
  have hc2u : DifferentiableAt ℝ (fun u ↦ c₂ (coord2 (u 1) (u 2))) q :=
    hc₂.comp q (differentiableAt_pi.mpr h12)
  rw [simParamComp_eq, pderiv_comp_three hΦ (differentiableAt_coord3 hp0 hc1u hc2u) i]
  have hdc₁ : ∀ k : Fin 3, pderiv k (fun u ↦ c₁ (coord2 (u 1) (u 2))) q =
      match k with
      | 0 => 0
      | 1 => pderiv 0 c₁ (coord2 (q 1) (q 2))
      | 2 => pderiv 1 c₁ (coord2 (q 1) (q 2)) := by
    intro k
    rw [pderiv_comp_two hc₁ h12 k]
    fin_cases k <;> simp [pderiv_proj]
  have hdc₂ : ∀ k : Fin 3, pderiv k (fun u ↦ c₂ (coord2 (u 1) (u 2))) q =
      match k with
      | 0 => 0
      | 1 => pderiv 0 c₂ (coord2 (q 1) (q 2))
      | 2 => pderiv 1 c₂ (coord2 (q 1) (q 2)) := by
    intro k
    rw [pderiv_comp_two hc₂ h12 k]
    fin_cases k <;> simp [pderiv_proj]
  fin_cases i <;> simp [simParamMap_def, pderiv_proj, hdc₁, hdc₂]

/-- Factorization of `mongeAmpereSimOp (simParamComp Φ c₁ c₂)` into the parameter Wronskian
and the canonical Jacobian bracket `(c₁)_{\bar{y}}(c₂)_{\bar{z}} -
(c₁)_{\bar{z}}(c₂)_{\bar{y}}`. -/
theorem mongeAmpereSimOp_simParamComp {Φ : (Fin 3 → ℝ) → ℝ} {c₁ c₂ : (Fin 2 → ℝ) → ℝ}
    {P : Set (Fin 3 → ℝ)} {R₂ : Set (Fin 2 → ℝ)} (hP : IsOpen P) (hR : IsOpen R₂)
    (hΦ : ContDiffOn ℝ 2 Φ P) (hc₁ : ContDiffOn ℝ 1 c₁ R₂) (hc₂ : ContDiffOn ℝ 1 c₂ R₂)
    {q : Fin 3 → ℝ} (hqR : coord2 (q 1) (q 2) ∈ R₂) (hqP : simParamMap c₁ c₂ q ∈ P) :
    mongeAmpereSimOp (simParamComp Φ c₁ c₂) q =
      (-wronskianSimParam Φ (simParamMap c₁ c₂ q)) *
        (pderiv 0 c₁ (coord2 (q 1) (q 2)) * pderiv 1 c₂ (coord2 (q 1) (q 2)) -
          pderiv 1 c₁ (coord2 (q 1) (q 2)) * pderiv 0 c₂ (coord2 (q 1) (q 2))) := by
  let S₀ : Set (Fin 3 → ℝ) := (fun u : Fin 3 → ℝ ↦ coord2 (u 1) (u 2)) ⁻¹' R₂
  have hcont_yz : Continuous (fun u : Fin 3 → ℝ ↦ coord2 (u 1) (u 2)) :=
    continuous_pi fun j ↦ by fin_cases j <;> simp [continuous_apply]
  have hS₀ : IsOpen S₀ := hR.preimage hcont_yz
  have hcont_map : ContinuousOn (simParamMap c₁ c₂) S₀ := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact (continuous_apply 0).continuousOn
    · exact hc₁.continuousOn.comp hcont_yz.continuousOn fun u hu ↦ hu
    · exact hc₂.continuousOn.comp hcont_yz.continuousOn fun u hu ↦ hu
  let S : Set (Fin 3 → ℝ) := S₀ ∩ simParamMap c₁ c₂ ⁻¹' P
  have hS : IsOpen S := hcont_map.isOpen_inter_preimage hS₀ hP
  have hcongr : ∀ u ∈ S, pderiv 0 (simParamComp Φ c₁ c₂) u =
      simParamComp (pderiv 0 Φ) c₁ c₂ u := by
    intro u hu
    exact pderiv_simParamComp (differentiableAt_of_contDiffOn_two hP hΦ hu.2)
      (differentiableAt_of_contDiffOn_open hR le_rfl hc₁ hu.1)
      (differentiableAt_of_contDiffOn_open hR le_rfl hc₂ hu.1) 0
  have hdΦ := differentiableAt_of_contDiffOn_two hP hΦ hqP
  have hdΦ0 := differentiableAt_pderiv_of_contDiffOn_open hP hΦ hqP 0
  have hdc₁ := differentiableAt_of_contDiffOn_open hR le_rfl hc₁ hqR
  have hdc₂ := differentiableAt_of_contDiffOn_open hR le_rfl hc₂ hqR
  rw [mongeAmpereSimOp_def, pderiv_congr_on hS hcongr ⟨hqR, hqP⟩ 2,
    pderiv_congr_on hS hcongr ⟨hqR, hqP⟩ 1,
    pderiv_simParamComp hdΦ hdc₁ hdc₂ 1, pderiv_simParamComp hdΦ hdc₁ hdc₂ 2,
    pderiv_simParamComp hdΦ0 hdc₁ hdc₂ 2, pderiv_simParamComp hdΦ0 hdc₁ hdc₂ 1,
    wronskianSimParam_def]
  ring

/-- Canonical bracket composition solving `mongeAmpereSimOp = 1`: if the Wronskian equals `-1`
(equivalently $\Phi_{c_1} \Phi_{c_2, D} - \Phi_{c_2} \Phi_{c_1, D} = 1$) and $(c_1, c_2)$
satisfies $(c_1)_{\bar{y}}(c_2)_{\bar{z}} - (c_1)_{\bar{z}}(c_2)_{\bar{y}} = 1$, then
`simParamComp Φ c₁ c₂` solves the similarity Monge--Ampère equation. -/
theorem mongeAmpereSimOp_simParamComp_eq_one {Φ : (Fin 3 → ℝ) → ℝ}
    {c₁ c₂ : (Fin 2 → ℝ) → ℝ} {P : Set (Fin 3 → ℝ)} {R₂ : Set (Fin 2 → ℝ)}
    (hP : IsOpen P) (hR : IsOpen R₂) (hΦ : ContDiffOn ℝ 2 Φ P)
    (hc₁ : ContDiffOn ℝ 1 c₁ R₂) (hc₂ : ContDiffOn ℝ 1 c₂ R₂)
    {q : Fin 3 → ℝ} (hqR : coord2 (q 1) (q 2) ∈ R₂) (hqP : simParamMap c₁ c₂ q ∈ P)
    (hwr : wronskianSimParam Φ (simParamMap c₁ c₂ q) = -1)
    (hjac : pderiv 0 c₁ (coord2 (q 1) (q 2)) * pderiv 1 c₂ (coord2 (q 1) (q 2)) -
      pderiv 1 c₁ (coord2 (q 1) (q 2)) * pderiv 0 c₂ (coord2 (q 1) (q 2)) = 1) :
    mongeAmpereSimOp (simParamComp Φ c₁ c₂) q = 1 := by
  rw [mongeAmpereSimOp_simParamComp hP hR hΦ hc₁ hc₂ hqR hqP, hwr, hjac]
  ring

/-! ### Hamilton--Jacobi canonical transformation (`main.tex:194-202`) -/

/-- Hamilton--Jacobi canonical evaluation point $(X(D, \bar{y}, \bar{z}), \bar{y}, D)$. -/
def hjPt (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  coord3 (X q) (q 1) (q 0)

/-- Definitional formula for `hjPt`. -/
lemma hjPt_def (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    hjPt X q = coord3 (X q) (q 1) (q 0) := rfl

@[simp] lemma hjPt_zero (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : hjPt X q 0 = X q := rfl
@[simp] lemma hjPt_one (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : hjPt X q 1 = q 1 := rfl
@[simp] lemma hjPt_two (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : hjPt X q 2 = q 0 := rfl

private lemma pderiv_comp_hjPt {X G : (Fin 3 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hG : DifferentiableAt ℝ G (hjPt X q)) (hX : DifferentiableAt ℝ X q) (i : Fin 3) :
    pderiv i (fun u ↦ G (hjPt X u)) q =
      pderiv 0 G (hjPt X q) * pderiv i X q +
        (if i = 1 then pderiv 1 G (hjPt X q) else 0) +
        (if i = 0 then pderiv 2 G (hjPt X q) else 0) := by
  have hp0 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 0) q :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp1 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 1) q :=
    differentiableAt_pi.mp differentiableAt_id 1
  rw [pderiv_comp_three hG (differentiableAt_coord3 hX hp1 hp0) i]
  fin_cases i <;> simp [hjPt_def, pderiv_proj]

/-- Canonical generating-function system for $(X_D, X)$ and $(\bar{z}, \bar{y})$:
$X_D = W_X(X, \bar{y}, D)$ and $\bar{z} = -W_{\bar{y}}(X, \bar{y}, D)$ with `hjPt X q ∈ R₃`. -/
def IsHJCanonicalOn (X W : (Fin 3 → ℝ) → ℝ) (Q R₃ : Set (Fin 3 → ℝ)) : Prop :=
  ∀ q ∈ Q, hjPt X q ∈ R₃ ∧
    pderiv 0 X q = pderiv 0 W (hjPt X q) ∧ q 2 = -pderiv 1 W (hjPt X q)

/-- Definitional unfolding of `IsHJCanonicalOn`. -/
lemma isHJCanonicalOn_iff (X W : (Fin 3 → ℝ) → ℝ) (Q R₃ : Set (Fin 3 → ℝ)) :
    IsHJCanonicalOn X W Q R₃ ↔
      ∀ q ∈ Q, hjPt X q ∈ R₃ ∧
        pderiv 0 X q = pderiv 0 W (hjPt X q) ∧ q 2 = -pderiv 1 W (hjPt X q) := Iff.rfl

private lemma hj_deriv_relations {X W : (Fin 3 → ℝ) → ℝ} {Q R₃ : Set (Fin 3 → ℝ)}
    (hQ : IsOpen Q) (hR : IsOpen R₃) (hX : ContDiffOn ℝ 2 X Q) (hW : ContDiffOn ℝ 2 W R₃)
    (hhj : IsHJCanonicalOn X W Q R₃) {q : Fin 3 → ℝ} (hq : q ∈ Q) :
    pderiv 1 (pderiv 0 X) q =
      pderiv 0 (pderiv 0 W) (hjPt X q) * pderiv 1 X q + pderiv 1 (pderiv 0 W) (hjPt X q) ∧
    pderiv 2 (pderiv 0 X) q = pderiv 0 (pderiv 0 W) (hjPt X q) * pderiv 2 X q ∧
    pderiv 0 (pderiv 1 W) (hjPt X q) * pderiv 2 X q = -1 ∧
    pderiv 0 (pderiv 1 W) (hjPt X q) * pderiv 0 X q + pderiv 2 (pderiv 1 W) (hjPt X q) = 0 := by
  have hr := (hhj q hq).1
  have dX := differentiableAt_of_contDiffOn_two hQ hX hq
  have dW0 := differentiableAt_pderiv_of_contDiffOn_open hR hW hr 0
  have dW1 := differentiableAt_pderiv_of_contDiffOn_open hR hW hr 1
  have e1 := pderiv_congr_on hQ (fun u hu ↦ (hhj u hu).2.1) hq 1
  have e2 := pderiv_congr_on hQ (fun u hu ↦ (hhj u hu).2.1) hq 2
  have z0 := pderiv_congr_on hQ (fun u hu ↦ (hhj u hu).2.2) hq 0
  have z2 := pderiv_congr_on hQ (fun u hu ↦ (hhj u hu).2.2) hq 2
  rw [pderiv_comp_hjPt dW0 dX 1] at e1
  rw [pderiv_comp_hjPt dW0 dX 2] at e2
  rw [pderiv_neg, pderiv_comp_hjPt dW1 dX 0, pderiv_proj] at z0
  rw [pderiv_neg, pderiv_comp_hjPt dW1 dX 2, pderiv_proj] at z2
  simp only [Fin.reduceEq, ↓reduceIte, add_zero] at e1 e2 z0 z2
  exact ⟨e1, e2, by linarith, by linarith⟩

/-- Any $C^2$ canonical-transformation solution `IsHJCanonicalOn X W Q R₃` satisfies
`mongeAmpereSimOp X q = 1`, `pderiv 1 (pderiv 0 W) (hjPt X q) ≠ 0`, and
$X_D = -W_{\bar{y}, D} / W_{\bar{y}, X}$. -/
theorem mongeAmpereSimOp_of_isHJCanonicalOn {X W : (Fin 3 → ℝ) → ℝ} {Q R₃ : Set (Fin 3 → ℝ)}
    (hQ : IsOpen Q) (hR : IsOpen R₃) (hX : ContDiffOn ℝ 2 X Q) (hW : ContDiffOn ℝ 2 W R₃)
    (hhj : IsHJCanonicalOn X W Q R₃) {q : Fin 3 → ℝ} (hq : q ∈ Q) :
    mongeAmpereSimOp X q = 1 ∧ pderiv 1 (pderiv 0 W) (hjPt X q) ≠ 0 ∧
      pderiv 0 X q =
        -pderiv 1 (pderiv 2 W) (hjPt X q) / pderiv 1 (pderiv 0 W) (hjPt X q) := by
  obtain ⟨e1, e2, z2, z0⟩ := hj_deriv_relations hQ hR hX hW hhj hq
  have hr := (hhj q hq).1
  have hcomm01 := pderiv_comm_on hR hW hr 0 1
  have hcomm12 := pderiv_comm_on hR hW hr 1 2
  have hma : mongeAmpereSimOp X q = 1 := by
    rw [mongeAmpereSimOp_def, e1, e2]
    linear_combination -z2 + pderiv 2 X q * hcomm01
  have hne : pderiv 1 (pderiv 0 W) (hjPt X q) ≠ 0 := by
    intro hzero
    rw [hcomm01, hzero, zero_mul] at z2
    norm_num at z2
  have hxd : pderiv 0 X q =
      -pderiv 1 (pderiv 2 W) (hjPt X q) / pderiv 1 (pderiv 0 W) (hjPt X q) := by
    rw [eq_div_iff hne]
    linear_combination z0 - pderiv 0 X q * hcomm01 + hcomm12
  exact ⟨hma, hne, hxd⟩

/-- The canonical transformation implies the $\bar{y}$-invariance of the Hamilton--Jacobi
expression: $(W_D + \frac{1}{2} W_X^2)_{\bar{y}} = 0$ at `hjPt X q`. -/
theorem pderiv_hjEnergy_eq_zero_of_isHJCanonicalOn {X W : (Fin 3 → ℝ) → ℝ}
    {Q R₃ : Set (Fin 3 → ℝ)} (hQ : IsOpen Q) (hR : IsOpen R₃)
    (hX : ContDiffOn ℝ 2 X Q) (hW : ContDiffOn ℝ 2 W R₃)
    (hhj : IsHJCanonicalOn X W Q R₃) {q : Fin 3 → ℝ} (hq : q ∈ Q) :
    pderiv 1 (fun r ↦ pderiv 2 W r + pderiv 0 W r ^ 2 / 2) (hjPt X q) = 0 := by
  obtain ⟨_, _, _, z0⟩ := hj_deriv_relations hQ hR hX hW hhj hq
  have hr := (hhj q hq).1
  have dW0 := differentiableAt_pderiv_of_contDiffOn_open hR hW hr 0
  have dW2 := differentiableAt_pderiv_of_contDiffOn_open hR hW hr 2
  have dW0sq : DifferentiableAt ℝ (fun r ↦ pderiv 0 W r ^ 2) (hjPt X q) := by
    simpa only [sq] using dW0.fun_mul dW0
  have dW0half : DifferentiableAt ℝ (fun r ↦ pderiv 0 W r ^ 2 / 2) (hjPt X q) := by
    simpa only [div_eq_mul_inv] using dW0sq.fun_mul (differentiableAt_const (2 : ℝ)⁻¹)
  rw [pderiv_add dW2 dW0half 1,
    pderiv_div dW0sq (differentiableAt_const (2 : ℝ)) two_ne_zero 1,
    pderiv_const, pderiv_sq dW0 1, pderiv_comm_on hR hW hr 1 2,
    pderiv_comm_on hR hW hr 1 0, ← (hhj q hq).2.1]
  linear_combination z0

/-- Reduction of the Hamilton--Jacobi equation $W_D + \frac{1}{2} W_X^2 = F(X, D)$ to the
second-order ODE $X_{D,D} = F_X(X, D)$. -/
theorem pderiv_zero_pderiv_zero_of_hjPotential {X W : (Fin 3 → ℝ) → ℝ} {F : (Fin 2 → ℝ) → ℝ}
    {Q R₃ : Set (Fin 3 → ℝ)} (hQ : IsOpen Q) (hR : IsOpen R₃)
    (hX : ContDiffOn ℝ 2 X Q) (hW : ContDiffOn ℝ 2 W R₃)
    (hXD : ∀ u ∈ Q, hjPt X u ∈ R₃ ∧ pderiv 0 X u = pderiv 0 W (hjPt X u))
    (hHJ : ∀ r ∈ R₃, pderiv 2 W r + pderiv 0 W r ^ 2 / 2 = F (coord2 (r 0) (r 2)))
    {q : Fin 3 → ℝ} (hq : q ∈ Q) (hF : DifferentiableAt ℝ F (coord2 (X q) (q 0))) :
    pderiv 0 (pderiv 0 X) q = pderiv 0 F (coord2 (X q) (q 0)) := by
  have hr := (hXD q hq).1
  have dX := differentiableAt_of_contDiffOn_two hQ hX hq
  have dW0 := differentiableAt_pderiv_of_contDiffOn_open hR hW hr 0
  have dW2 := differentiableAt_pderiv_of_contDiffOn_open hR hW hr 2
  have h1 := pderiv_congr_on hQ (fun u hu ↦ (hXD u hu).2) hq 0
  rw [pderiv_comp_hjPt dW0 dX 0] at h1
  simp only [Fin.reduceEq, ↓reduceIte, add_zero] at h1
  have h2 := pderiv_congr_on hR hHJ hr 0
  have hp0 : DifferentiableAt ℝ (fun r : Fin 3 → ℝ ↦ r 0) (hjPt X q) :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp2 : DifferentiableAt ℝ (fun r : Fin 3 → ℝ ↦ r 2) (hjPt X q) :=
    differentiableAt_pi.mp differentiableAt_id 2
  have dW0sq : DifferentiableAt ℝ (fun r ↦ pderiv 0 W r ^ 2) (hjPt X q) := by
    simpa only [sq] using dW0.fun_mul dW0
  have dW0half : DifferentiableAt ℝ (fun r ↦ pderiv 0 W r ^ 2 / 2) (hjPt X q) := by
    simpa only [div_eq_mul_inv] using dW0sq.fun_mul (differentiableAt_const (2 : ℝ)⁻¹)
  rw [pderiv_add dW2 dW0half 0,
    pderiv_div dW0sq (differentiableAt_const (2 : ℝ)) two_ne_zero 0, pderiv_const,
    pderiv_sq dW0 0,
    pderiv_comp_two (by simpa using hF) (differentiableAt_coord2 hp0 hp2) 0] at h2
  simp only [coord2_zero, coord2_one, pderiv_proj, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
    add_zero, sub_zero, hjPt_zero, hjPt_two] at h2
  rw [pderiv_comm_on hR hW hr 0 2, ← (hXD q hq).2] at h2
  linear_combination h1 + h2

end Papers.arxiv_0903_4440
