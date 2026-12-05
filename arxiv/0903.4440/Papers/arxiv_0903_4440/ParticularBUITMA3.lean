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
public import Papers.arxiv_0903_4440.IntegralFormAndGR3
public import Papers.arxiv_0903_4440.ParticularBarIndep6A

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\bar{z}$-Independent Solutions, Eq. (22), and Eq. (23)

Formalizes Subsection 6.2 (`main.tex`, lines 372--409) of
`arXiv:0903.4440v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Reduction of Eq. (19) for $\bar{z}$-independent solutions (`IsZBarIndepGR2At`,
   `isGR2At_of_zbar_indep`).
2. Implicit Eq. (22) (`IsBUITAt`, `IsBUITOn`), derivative and Frobenius 1-form
   compatibility identities (`buit_deriv_relations`, `buit_theta_compat`,
   `buit_integrability_relations`), and solution of Eq. (19) (`isGR2At_of_buit`).
3. Plebański solution ansatz Eq. (23) (`ma3_det_exp_eq`, `ma3_det_intermediate`,
   `ma3_deriv_y`, `ma3_deriv_z`, `ma3_yz_psi_sum`, `plebanskiDet_ma3`,
   `isPlebanskiSolOn_ma3_neg_branch`, `plebanskiDet_ma3_literal`).

## Main declarations

* `Papers.«arxiv-0903.4440».IsZBarIndepGR2At`, `isGR2At_of_zbar_indep`: $\bar{z}$-independent
  reduction of Eq. (19).
* `Papers.«arxiv-0903.4440».IsBUITAt`, `IsBUITOn`, `buit_deriv_relations`, `buit_theta_compat`,
  `buit_integrability_relations`, `isGR2At_of_buit`: implicit Eq. (22),
  compatibility of the Frobenius 1-form for $\Theta(D, \bar{y}, \Delta)$, and verification of Eq.
  (19).
* `Papers.«arxiv-0903.4440».ma3_det_exp_eq`, `ma3_det_intermediate`, `ma3_deriv_y`, `ma3_deriv_z`,
  `ma3_yz_psi_sum`, `plebanskiDet_ma3`, `isPlebanskiSolOn_ma3_neg_branch`,
  `plebanskiDet_ma3_literal`: reduction of Eq. (23) to `plebanskiDet v x = -(s_ψ * s_F)`.

## Source correspondence

Corresponds to `main.tex` Subsection 6.2 (lines 372--409):
- Lines 374--376: `IsZBarIndepGR2At`, `gr2RHS_exp_mul_eq`, `isGR2At_iff_isZBarIndepGR2At_of_pderiv`,
  `isGR2At_of_zbar_indep`.
- Lines 381--392 (Eq. (22)): `IsBUITAt`, `IsBUITOn`, `buit_deriv_relations`,
  `buit_theta_compat`, `buit_integrability_relations`, `isGR2At_of_buit`.
- Lines 394--408 (Eq. (23)): `ma3_det_exp_eq`, `ma3_det_intermediate`, `ma3_deriv_y`,
  `ma3_deriv_z`, `ma3_yz_psi_sum`, `plebanskiDet_ma3`, `isPlebanskiSolOn_ma3_neg_branch`,
  `plebanskiDet_ma3_literal`.

## Formalization notes

Three sign, branch, and typographical adjustments relative to
`main.tex` (`arXiv:0903.4440v1`, lines 372--409) are recorded
explicitly:
1. `main.tex:376` prints an unmatched closing parenthesis `\Theta_{\Delta,\bar y})` in the
   $\bar{z}$-independent reduction of Eq. (19), formalized as `\Theta_{\Delta,\bar y}` in
   `IsZBarIndepGR2At`.
2. `main.tex:390` writes $\Theta_{\bar{y}} = -\bar{F}_{\bar{y}}$, whereas mixed-partial symmetry
   $\Theta_{\Delta,\bar{y}} = \Theta_{\bar{y},\Delta}$ together with Eq. (22) forces
   $(1 - s_{\bar{}}) \bar{F}_{\bar{y},\psi} = 0$ (`buit_theta_compat`). Thus $s_{\bar{}} = 1$
   ($\Theta_{\bar{y}} = +\bar{F}_{\bar{y}}$) is required whenever $\bar{F}_{\bar{y},\psi} \neq 0$,
   and `buit_integrability_relations` and `isGR2At_of_buit` use $s_{\bar{}} = 1$.
3. `main.tex:397, 402` pair the positive real square-root branch
   $v_{\bar{y}} = e^\Delta \psi^{1/2}$, $v_{\bar{z}} = \psi^{1/2}$ ($\psi > 0$) with
   $y z + F_D(D, \psi) = 0$ and insert a minus sign in the intermediate display at
   `main.tex:402`. The exact intermediate identity has a $+$ sign (`ma3_det_intermediate`), so
   the literal positive-$\psi$ branch yields `plebanskiDet v x = -1`
   (`plebanskiDet_ma3_literal`), while tracking $(s_\psi, s_F)$ gives
   `plebanskiDet v x = -(s_ψ * s_F)` (`plebanskiDet_ma3`) and `+1` on the negative-$\psi$ branch
   ($s_\psi = -1, s_F = 1$, `isPlebanskiSolOn_ma3_neg_branch`).
-/

public section
namespace Papers.arxiv_0903_4440
open scoped Topology ContDiff

/-! ### Private calculus helpers and logarithmic similarity coordinate -/

private lemma diffAt_proj {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u j) x := differentiableAt_pi.mp differentiableAt_id j

private lemma diffAt_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    DifferentiableAt ℝ (fun u ↦ f u / g u) x := by
  simpa [div_eq_mul_inv] using hf.fun_mul (hg.inv hne)

private lemma diffAt_comp {m n : ℕ} {F : (Fin m → ℝ) → ℝ} {g : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F (g x)) (hg : ∀ j, DifferentiableAt ℝ (fun u ↦
      g u j) x) : DifferentiableAt ℝ (fun u ↦ F (g u)) x := hF.comp x (differentiableAt_pi.mpr hg)

private lemma diffAt_coord2 {n : ℕ} {a b : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (j : Fin 2) :
    DifferentiableAt ℝ (fun u ↦ coord2 (a u) (b u) j) x := by fin_cases j <;> assumption

private lemma da_c2 {n : ℕ} {F : (Fin 2 → ℝ) → ℝ} {a b : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (coord2 (a x) (b x))) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) : DifferentiableAt ℝ (fun u ↦ F (coord2 (a u) (b u))) x :=
  diffAt_comp hF (diffAt_coord2 ha hb)

private lemma pderiv_comp_coord2 {n : ℕ} {F : (Fin 2 → ℝ) → ℝ} {a b : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F (coord2 (a x) (b x))) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (i : Fin n) : pderiv i (fun u ↦ F (coord2 (a u) (b u))) x =
      pderiv 0 F (coord2 (a x) (b x)) * pderiv i a x + pderiv 1 F (coord2 (a x) (b x)) *
        pderiv i b x := by rw [pderiv_comp_two hF (diffAt_coord2 ha hb) i]; simp

private lemma da_cd1 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 1 f S) {x : Fin n → ℝ} (hx : x ∈ S) : DifferentiableAt ℝ f x :=
  differentiableAt_of_contDiffOn_open hS le_rfl hf hx

private lemma da_pd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 2 f S) {x : Fin n → ℝ} (hx : x ∈ S) (i : Fin n) :
    DifferentiableAt ℝ (pderiv i f) x := differentiableAt_pderiv_of_contDiffOn_open hS hf hx i

private lemma diffAt_simLogD {x : Fin 4 → ℝ} (hx : x ∈ simDomain) :
    DifferentiableAt ℝ simLogD x := by
  rw [show simLogD = fun u : Fin 4 → ℝ ↦ Real.log (u 1 / u 0) from funext simLogD_def]
  exact (diffAt_div (diffAt_proj x 1) (diffAt_proj x 0) hx.1.ne').log (div_pos hx.2 hx.1).ne'

private lemma pderiv_simLogD {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (i : Fin 4) :
    pderiv i simLogD x = if i = 0 then -(x 0)⁻¹ else if i = 1 then (x 1)⁻¹ else 0 := by
  rw [show simLogD = fun u : Fin 4 → ℝ ↦ Real.log (u 1 / u 0) from funext simLogD_def,
    pderiv_log (diffAt_div (diffAt_proj x 1) (diffAt_proj x 0) hx.1.ne')
      (div_pos hx.2 hx.1).ne' i,
    pderiv_div (diffAt_proj x 1) (diffAt_proj x 0) hx.1.ne' i, pderiv_proj, pderiv_proj]
  have hx0 := hx.1.ne'; have hx1 := hx.2.ne'; fin_cases i <;> simp <;> field_simp [hx0, hx1]

/-! ### Subsection 6.2: $\bar{z}$-independent solutions, Eq. (22), and Eq. (23) -/

/-- $\bar{z}$-independent reduction of Eq. (19). -/
def IsZBarIndepGR2At (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : Prop :=
  pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv 2 Θ) r -
    pderiv 0 (pderiv 1 Θ) r * pderiv 0 (pderiv 2 Θ) r - pderiv 0 Θ r * pderiv 1 (pderiv 2 Θ) r = 0

/-- Definitional unfolding of `IsZBarIndepGR2At`. -/
lemma isZBarIndepGR2At_iff (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) : IsZBarIndepGR2At Θ r ↔
    pderiv 0 (pderiv 0 Θ) r * pderiv 1 (pderiv 2 Θ) r - pderiv 0 (pderiv 1 Θ) r *
      pderiv 0 (pderiv 2 Θ) r - pderiv 0 Θ r * pderiv 1 (pderiv 2 Θ) r = 0 := Iff.rfl

/-- `IsZBarIndepGR2At Θ r` is equivalent to `gr2RHS Θ r = 0`. -/
lemma isZBarIndepGR2At_iff_gr2RHS (Θ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) :
    IsZBarIndepGR2At Θ r ↔ gr2RHS Θ r = 0 := by rw [isZBarIndepGR2At_iff, gr2RHS_def]

/-- Exponential identity for `gr2RHS Θ r`. -/
theorem gr2RHS_exp_mul_eq {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hΘ : ContDiffOn ℝ 2 Θ W) {r : Fin 4 → ℝ} (hr : r ∈ W) : Real.exp (-2 * r 0) * gr2RHS Θ r =
      Real.exp (-r 0) * pderiv 0 (fun p ↦ Real.exp (-p 0) * pderiv 0 Θ p) r *
        pderiv 1 (pderiv 2 Θ) r - (Real.exp (-r 0) * pderiv 0 (pderiv 1 Θ) r) *
        (Real.exp (-r 0) * pderiv 0 (pderiv 2 Θ) r) := by
  have hp0 := (diffAt_proj r 0).fun_neg
  rw [pderiv_mul hp0.exp (da_pd hW hΘ hr 0) 0, pderiv_exp hp0 0, pderiv_neg, pderiv_proj,
    show Real.exp (-2 * r 0) = Real.exp (-r 0) * Real.exp (-r 0) by rw [← Real.exp_add]; ring_nf,
    gr2RHS_def]; simp only [↓reduceIte]; ring

/-- When $\Theta_{\Delta,\bar{z}} = \Theta_{D,\bar{z}} = 0$, Eq. (19) is `IsZBarIndepGR2At`. -/
theorem isGR2At_iff_isZBarIndepGR2At_of_pderiv {Θ : (Fin 4 → ℝ) → ℝ} {r : Fin 4 → ℝ}
    (h13 : pderiv 1 (pderiv 3 Θ) r = 0) (h03 : pderiv 0 (pderiv 3 Θ) r = 0) :
    IsGR2At Θ r ↔ IsZBarIndepGR2At Θ r := by
  rw [isGR2At_iff, gr2LHS_def, h13, h03, isZBarIndepGR2At_iff_gr2RHS]; simp [eq_comm]

/-- For a $\bar{z}$-independent function on `W`, Eq. (19) reduces to `IsZBarIndepGR2At`. -/
theorem isGR2At_of_zbar_indep {Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hz : ∀ p ∈ W, pderiv 3 Θ p = 0) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    IsGR2At Θ r ↔ IsZBarIndepGR2At Θ r :=
  isGR2At_iff_isZBarIndepGR2At_of_pderiv (by rw [pderiv_congr_on hW hz hr 1, pderiv_const])
    (by rw [pderiv_congr_on hW hz hr 0, pderiv_const])

/-- Pointwise Eq. (22): $e^\Delta + F_\psi(D, \psi) + \bar{F}_\psi(\bar{y}, \psi) = 0$. -/
noncomputable def IsBUITAt (F FBar : (Fin 2 → ℝ) → ℝ) (ψ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) :
    Prop := Real.exp (r 0) + pderiv 1 F (coord2 (r 1) (ψ r)) +
  pderiv 1 FBar (coord2 (r 2) (ψ r)) = 0

/-- Definitional unfolding of `IsBUITAt`. -/
lemma isBUITAt_iff (F FBar : (Fin 2 → ℝ) → ℝ) (ψ : (Fin 4 → ℝ) → ℝ) (r : Fin 4 → ℝ) :
    IsBUITAt F FBar ψ r ↔ Real.exp (r 0) + pderiv 1 F (coord2 (r 1) (ψ r)) +
      pderiv 1 FBar (coord2 (r 2) (ψ r)) = 0 := Iff.rfl

/-- `ψ` satisfies Eq. (22) on `W`. -/
def IsBUITOn (F FBar : (Fin 2 → ℝ) → ℝ) (ψ : (Fin 4 → ℝ) → ℝ) (W : Set (Fin 4 → ℝ)) : Prop :=
  ∀ r ∈ W, IsBUITAt F FBar ψ r

/-- Definitional unfolding of `IsBUITOn`. -/
lemma isBUITOn_iff (F FBar : (Fin 2 → ℝ) → ℝ) (ψ : (Fin 4 → ℝ) → ℝ) (W : Set (Fin 4 → ℝ)) :
    IsBUITOn F FBar ψ W ↔ ∀ r ∈ W, IsBUITAt F FBar ψ r := Iff.rfl

/-- Differentiating Eq. (22) wrt $(\Delta, D, \bar{y}, \bar{z})$. -/
theorem buit_deriv_relations {F FBar : (Fin 2 → ℝ) → ℝ} {ψ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    {A B : Set (Fin 2 → ℝ)} (hW : IsOpen W) (hA : IsOpen A) (hB : IsOpen B)
    (hF : ContDiffOn ℝ 2 F A) (hFBar : ContDiffOn ℝ 2 FBar B) (hψ : ContDiffOn ℝ 1 ψ W)
    (hWA : ∀ p ∈ W, coord2 (p 1) (ψ p) ∈ A) (hWB : ∀ p ∈ W, coord2 (p 2) (ψ p) ∈ B)
    (hbuit : IsBUITOn F FBar ψ W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    pderiv 1 (pderiv 1 F) (coord2 (r 1) (ψ r)) + pderiv 1 (pderiv 1 FBar) (coord2 (r 2) (ψ r)) ≠ 0 ∧
      pderiv 0 ψ r ≠ 0 ∧ Real.exp (r 0) * pderiv 1 ψ r = pderiv 0 ψ r * pderiv 0 (pderiv 1 F)
        (coord2 (r 1) (ψ r)) ∧ Real.exp (r 0) * pderiv 2 ψ r = pderiv 0 ψ r * pderiv 0
        (pderiv 1 FBar) (coord2 (r 2) (ψ r)) ∧ pderiv 3 ψ r = 0 := by
  have hψd := da_cd1 hW hψ hr; have hF1 := da_pd hA hF (hWA r hr) 1
  have hFB1 := da_pd hB hFBar (hWB r hr) 1
  have hstep (i : Fin 4) := pderiv_congr_on hW (fun p hp ↦ (isBUITAt_iff F FBar ψ p).mp
    (hbuit p hp)) hr i
  simp only [pderiv_const, pderiv_add ((diffAt_proj r 0).exp.fun_add (da_c2 hF1 (diffAt_proj r 1)
    hψd)) (da_c2 hFB1 (diffAt_proj r 2) hψd), pderiv_add (diffAt_proj r 0).exp (da_c2 hF1
    (diffAt_proj r 1) hψd), pderiv_exp (diffAt_proj r 0), pderiv_comp_coord2 hF1 (diffAt_proj r 1)
    hψd, pderiv_comp_coord2 hFB1 (diffAt_proj r 2) hψd, pderiv_proj] at hstep
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
  simp only [↓reduceIte, Fin.reduceEq, mul_zero, mul_one, zero_add] at h0 h1 h2 h3
  have hne : (pderiv 1 (pderiv 1 F) (coord2 (r 1) (ψ r)) +
      pderiv 1 (pderiv 1 FBar) (coord2 (r 2) (ψ r))) * pderiv 0 ψ r ≠ 0 :=
    fun h ↦ Real.exp_ne_zero _ (by linear_combination h0 - h)
  refine ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne,
    by linear_combination pderiv 1 ψ r * h0 - pderiv 0 ψ r * h1,
    by linear_combination pderiv 2 ψ r * h0 - pderiv 0 ψ r * h2,
    (mul_eq_zero.mp (by linear_combination h3)).resolve_left (left_ne_zero_of_mul hne)⟩

/-- Mixed-partial $\Theta_{\Delta,\bar{y}} = \Theta_{\bar{y},\Delta}$ forces `s_bar = 1`. -/
theorem buit_theta_compat {F FBar : (Fin 2 → ℝ) → ℝ} {ψ Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    {A B : Set (Fin 2 → ℝ)} {s_bar : ℝ} (hW : IsOpen W) (hA : IsOpen A) (hB : IsOpen B)
    (hF : ContDiffOn ℝ 2 F A) (hFBar : ContDiffOn ℝ 2 FBar B) (hψ : ContDiffOn ℝ 1 ψ W)
    (hΘ : ContDiffOn ℝ 2 Θ W) (hWA : ∀ p ∈ W, coord2 (p 1) (ψ p) ∈ A)
    (hWB : ∀ p ∈ W, coord2 (p 2) (ψ p) ∈ B) (hbuit : IsBUITOn F FBar ψ W)
    (hΘ0 : ∀ p ∈ W, pderiv 0 Θ p = Real.exp (p 0) * ψ p) (hΘ2 : ∀ p ∈ W, pderiv 2 Θ p = s_bar *
      pderiv 0 FBar (coord2 (p 2) (ψ p))) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    (1 - s_bar) * pderiv 0 (pderiv 1 FBar) (coord2 (r 2) (ψ r)) = 0 := by
  have hψd := da_cd1 hW hψ hr; have hFB0 := da_pd hB hFBar (hWB r hr) 0
  have ⟨_, hψ0, _, h2r, _⟩ := buit_deriv_relations hW hA hB hF hFBar hψ hWA hWB hbuit hr
  have hc := pderiv_comm_on hW hΘ hr 2 0
  rw [pderiv_congr_on hW hΘ0 hr 2, pderiv_mul (diffAt_proj r 0).exp hψd 2, pderiv_exp (diffAt_proj
    r 0) 2, pderiv_proj, pderiv_congr_on hW hΘ2 hr 0, pderiv_const_mul s_bar (da_c2 hFB0
    (diffAt_proj r 2) hψd) 0, pderiv_comp_coord2 hFB0 (diffAt_proj r 2) hψd 0, pderiv_proj,
    pderiv_comm_on hB hFBar (hWB r hr) 1 0] at hc
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_add] at hc
  exact (mul_eq_zero.mp (by linear_combination hc - h2r : pderiv 0 ψ r * ((1 - s_bar) *
    pderiv 0 (pderiv 1 FBar) (coord2 (r 2) (ψ r))) = 0)).resolve_left hψ0

/-- Frobenius 1-form compatibility for $\Theta(D, \bar{y}, \Delta)$ with
$\Theta_\Delta = e^\Delta \psi$, $\Theta_D = F_D$, and $\Theta_{\bar{y}} = +\bar{F}_{\bar{y}}$
under Eq. (22). -/
theorem buit_integrability_relations {F FBar : (Fin 2 → ℝ) → ℝ} {ψ : (Fin 4 → ℝ) → ℝ}
    {W : Set (Fin 4 → ℝ)} {A B : Set (Fin 2 → ℝ)} (hW : IsOpen W) (hA : IsOpen A) (hB : IsOpen B)
    (hF : ContDiffOn ℝ 2 F A) (hFBar : ContDiffOn ℝ 2 FBar B) (hψ : ContDiffOn ℝ 1 ψ W)
    (hWA : ∀ p ∈ W, coord2 (p 1) (ψ p) ∈ A) (hWB : ∀ p ∈ W, coord2 (p 2) (ψ p) ∈ B)
    (hbuit : IsBUITOn F FBar ψ W) {r : Fin 4 → ℝ} (hr : r ∈ W) :
    pderiv 1 (fun p ↦ Real.exp (p 0) * ψ p) r =
      pderiv 0 (fun p ↦ pderiv 0 F (coord2 (p 1) (ψ p))) r ∧
    pderiv 2 (fun p ↦ Real.exp (p 0) * ψ p) r =
      pderiv 0 (fun p ↦ pderiv 0 FBar (coord2 (p 2) (ψ p))) r ∧
    pderiv 2 (fun p ↦ pderiv 0 F (coord2 (p 1) (ψ p))) r =
      pderiv 1 (fun p ↦ pderiv 0 FBar (coord2 (p 2) (ψ p))) r := by
  have hψd := da_cd1 hW hψ hr
  have hF0 := da_pd hA hF (hWA r hr) 0
  have hFB0 := da_pd hB hFBar (hWB r hr) 0
  have ⟨_, _, h1r, h2r, _⟩ := buit_deriv_relations hW hA hB hF hFBar hψ hWA hWB hbuit hr
  have hcF := pderiv_comm_on hA hF (hWA r hr) 1 0
  have hcFB := pderiv_comm_on hB hFBar (hWB r hr) 1 0
  have hF1_lhs : pderiv 1 (fun p ↦ Real.exp (p 0) * ψ p) r = Real.exp (r 0) * pderiv 1 ψ r := by
    simp only [pderiv_mul (diffAt_proj r 0).exp hψd 1, pderiv_exp (diffAt_proj r 0) 1, pderiv_proj]
    simp
  have hF1_rhs : pderiv 0 (fun p ↦ pderiv 0 F (coord2 (p 1) (ψ p))) r =
      pderiv 0 (pderiv 1 F) (coord2 (r 1) (ψ r)) * pderiv 0 ψ r := by
    rw [pderiv_comp_coord2 hF0 (diffAt_proj r 1) hψd 0, pderiv_proj, hcF]
    simp
  have hF2_lhs : pderiv 2 (fun p ↦ Real.exp (p 0) * ψ p) r = Real.exp (r 0) * pderiv 2 ψ r := by
    simp only [pderiv_mul (diffAt_proj r 0).exp hψd 2, pderiv_exp (diffAt_proj r 0) 2, pderiv_proj]
    simp
  have hF2_rhs : pderiv 0 (fun p ↦ pderiv 0 FBar (coord2 (p 2) (ψ p))) r =
      pderiv 0 (pderiv 1 FBar) (coord2 (r 2) (ψ r)) * pderiv 0 ψ r := by
    rw [pderiv_comp_coord2 hFB0 (diffAt_proj r 2) hψd 0, pderiv_proj, hcFB]
    simp
  have hF_ybar : pderiv 2 (fun p ↦ pderiv 0 F (coord2 (p 1) (ψ p))) r =
      pderiv 0 (pderiv 1 F) (coord2 (r 1) (ψ r)) * pderiv 2 ψ r := by
    rw [pderiv_comp_coord2 hF0 (diffAt_proj r 1) hψd 2, pderiv_proj, hcF]
    simp
  have hFB_D : pderiv 1 (fun p ↦ pderiv 0 FBar (coord2 (p 2) (ψ p))) r =
      pderiv 0 (pderiv 1 FBar) (coord2 (r 2) (ψ r)) * pderiv 1 ψ r := by
    rw [pderiv_comp_coord2 hFB0 (diffAt_proj r 2) hψd 1, pderiv_proj, hcFB]
    simp
  refine ⟨by rw [hF1_lhs, hF1_rhs]; linear_combination h1r,
    by rw [hF2_lhs, hF2_rhs]; linear_combination h2r, ?_⟩
  rw [hF_ybar, hFB_D]
  exact mul_left_cancel₀ (Real.exp_ne_zero (r 0)) (by
    linear_combination pderiv 0 (pderiv 1 F) (coord2 (r 1) (ψ r)) * h2r -
      pderiv 0 (pderiv 1 FBar) (coord2 (r 2) (ψ r)) * h1r)

/-- Solution of Eq. (19) from Eq. (22) on `s_bar = 1`. -/
theorem isGR2At_of_buit {F FBar : (Fin 2 → ℝ) → ℝ} {ψ Θ : (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    {A B : Set (Fin 2 → ℝ)} (hW : IsOpen W) (hA : IsOpen A) (hB : IsOpen B)
    (hF : ContDiffOn ℝ 2 F A) (hFBar : ContDiffOn ℝ 2 FBar B) (hψ : ContDiffOn ℝ 1 ψ W)
    (hΘ : ContDiffOn ℝ 2 Θ W) (hWA : ∀ p ∈ W, coord2 (p 1) (ψ p) ∈ A) (hWB : ∀ p ∈ W,
      coord2 (p 2) (ψ p) ∈ B) (hbuit : IsBUITOn F FBar ψ W) (hΘ0 : ∀ p ∈ W, pderiv 0 Θ p =
      Real.exp (p 0) * ψ p) (hΘ1 : ∀ p ∈ W, pderiv 1 Θ p = pderiv 0 F (coord2 (p 1) (ψ p)))
    (hΘ2 : ∀ p ∈ W, pderiv 2 Θ p = pderiv 0 FBar (coord2 (p 2) (ψ p)))
    (hΘ3 : ∀ p ∈ W, pderiv 3 Θ p = 0) {r : Fin 4 → ℝ} (hr : r ∈ W) : IsGR2At Θ r := by
  have hψd := da_cd1 hW hψ hr
  have ⟨_, _, h1r, h2r, _⟩ := buit_deriv_relations hW hA hB hF hFBar hψ hWA hWB hbuit hr
  rw [isGR2At_of_zbar_indep hW hΘ3 hr, isZBarIndepGR2At_iff, hΘ0 r hr,
    pderiv_congr_on hW hΘ0 hr 0, pderiv_congr_on hW hΘ1 hr 0, pderiv_comm_on hW hΘ hr 0 2,
    pderiv_congr_on hW hΘ0 hr 2, pderiv_congr_on hW hΘ2 hr 1,
    pderiv_comp_coord2 (da_pd hA hF (hWA r hr) 0) (diffAt_proj r 1) hψd 0,
    pderiv_comp_coord2 (da_pd hB hFBar (hWB r hr) 0) (diffAt_proj r 2) hψd 1,
    pderiv_comm_on hA hF (hWA r hr) 1 0, pderiv_comm_on hB hFBar (hWB r hr) 1 0]
  simp only [pderiv_mul (diffAt_proj r 0).exp hψd, pderiv_exp (diffAt_proj r 0), pderiv_proj,
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_add]
  linear_combination Real.exp (r 0) * pderiv 2 ψ r * h1r - Real.exp (r 0) * pderiv 1 ψ r * h2r

/-! ### Eq. (23) -/
section MA3
variable {v Δ ψ : (Fin 4 → ℝ) → ℝ} {F FBar : (Fin 2 → ℝ) → ℝ}
variable {U : Set (Fin 4 → ℝ)} {A B : Set (Fin 2 → ℝ)}

/-- Pre-Eq. (22) determinant reduction for Eq. (23). -/
theorem ma3_det_exp_eq {s_ψ : ℝ} (hU : IsOpen U) (hΔ : ContDiffOn ℝ 1 Δ U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hvy : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u) * Real.sqrt (s_ψ * ψ u))
    (hvz : ∀ u ∈ U, pderivZBar v u = Real.sqrt (s_ψ * ψ u)) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (hxpos : 0 < s_ψ * ψ x) : plebanskiDet v x = (s_ψ / 2) * (pderivY (fun u ↦ Real.exp (Δ u)) x *
      pderivZ ψ x - pderivZ (fun u ↦ Real.exp (Δ u)) x * pderivY ψ x) := by
  have hΔd := da_cd1 hU hΔ hx; have hψd := da_cd1 hU hψ hx
  simp only [plebanskiDet_def, pderivY_eq, pderivZ_eq, pderiv_congr_on hU hvy hx 0,
    pderiv_congr_on hU hvy hx 1, pderiv_congr_on hU hvz hx 0, pderiv_congr_on hU hvz hx 1,
    pderiv_mul hΔd.exp ((hψd.const_mul s_ψ).sqrt hxpos.ne'),
    pderiv_sqrt (hψd.const_mul s_ψ) hxpos.ne', pderiv_const_mul s_ψ hψd]
  field_simp [(Real.sqrt_pos.mpr hxpos).ne']; ring

/-- Intermediate Eq. (23) determinant identity. -/
theorem ma3_det_intermediate {s_ψ : ℝ} (hU : IsOpen U) (hA : IsOpen A) (hB : IsOpen B)
    (hU_sub : U ⊆ simDomain) (hF : ContDiffOn ℝ 2 F A) (hFBar : ContDiffOn ℝ 2 FBar B)
    (hΔ : ContDiffOn ℝ 1 Δ U) (hψ : ContDiffOn ℝ 1 ψ U) (hUA : ∀ u ∈ U, coord2 (simLogD u) (ψ u)
      ∈ A) (hUB : ∀ u ∈ U, coord2 (u 2) (ψ u) ∈ B) (hvy : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u) *
      Real.sqrt (s_ψ * ψ u)) (hvz : ∀ u ∈ U, pderivZBar v u = Real.sqrt (s_ψ * ψ u))
    (hbuit : ∀ u ∈ U, Real.exp (Δ u) + pderiv 1 F (coord2 (simLogD u) (ψ u)) +
      pderiv 1 FBar (coord2 (u 2) (ψ u)) = 0) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (hxpos : 0 < s_ψ * ψ x) : plebanskiDet v x = (s_ψ / 2) * pderiv 0 (pderiv 1 F)
      (coord2 (simLogD x) (ψ x)) * ((x 0 * pderivY ψ x + x 1 * pderivZ ψ x) / (x 0 * x 1)) := by
  have hxsim := hU_sub hx; have hψd := da_cd1 hU hψ hx; have hF1 := da_pd hA hF (hUA x hx) 1
  have hFB1 := da_pd hB hFBar (hUB x hx) 1
  have hdi (i : Fin 4) := pderiv_congr_on hU (fun u hu ↦ (by linarith [hbuit u hu] :
    Real.exp (Δ u) = -(pderiv 1 F (coord2 (simLogD u) (ψ u)) + pderiv 1 FBar (coord2 (u 2)
    (ψ u))))) hx i
  simp only [pderiv_neg, pderiv_add (da_c2 hF1 (diffAt_simLogD hxsim) hψd) (da_c2 hFB1
    (diffAt_proj x 2) hψd), pderiv_comp_coord2 hF1 (diffAt_simLogD hxsim) hψd, pderiv_comp_coord2
    hFB1 (diffAt_proj x 2) hψd, pderiv_proj, pderiv_simLogD hxsim] at hdi
  rw [ma3_det_exp_eq hU hΔ hψ hvy hvz hx hxpos]; simp only [pderivY_eq, pderivZ_eq, hdi,
    ↓reduceIte, Fin.reduceEq]; field_simp [hxsim.1.ne', hxsim.2.ne']; ring

/-- Differentiating `y z + s_F F_D = 0` wrt `y` yields
$z - s_F F_{D,D} / y + s_F F_{D,\psi} \psi_y = 0$. -/
theorem ma3_deriv_y {s_F : ℝ} (hU : IsOpen U) (hA : IsOpen A) (hU_sub : U ⊆ simDomain)
    (hF : ContDiffOn ℝ 2 F A) (hψ : ContDiffOn ℝ 1 ψ U)
    (hUA : ∀ u ∈ U, coord2 (simLogD u) (ψ u) ∈ A)
    (hma3 : ∀ u ∈ U, u 0 * u 1 + s_F * pderiv 0 F (coord2 (simLogD u) (ψ u)) = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ U) :
    x 1 - s_F * pderiv 0 (pderiv 0 F) (coord2 (simLogD x) (ψ x)) / x 0 +
      s_F * pderiv 1 (pderiv 0 F) (coord2 (simLogD x) (ψ x)) * pderivY ψ x = 0 := by
  have hxsim := hU_sub hx
  have hψd := da_cd1 hU hψ hx
  have hF0 := da_pd hA hF (hUA x hx) 0
  have hFc := da_c2 hF0 (diffAt_simLogD hxsim) hψd
  have h0 := pderiv_congr_on hU hma3 hx 0
  simp only [pderiv_const, pderiv_add ((diffAt_proj x 0).fun_mul (diffAt_proj x 1))
    (hFc.const_mul s_F), pderiv_mul (diffAt_proj x 0) (diffAt_proj x 1), pderiv_const_mul s_F hFc,
    pderiv_comp_coord2 hF0 (diffAt_simLogD hxsim) hψd, pderiv_proj, pderiv_simLogD hxsim,
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_add, one_mul] at h0
  rw [pderivY_eq]
  field_simp [hxsim.1.ne'] at h0 ⊢
  linear_combination h0

/-- Differentiating `y z + s_F F_D = 0` wrt `z` yields
$y + s_F F_{D,D} / z + s_F F_{D,\psi} \psi_z = 0$. -/
theorem ma3_deriv_z {s_F : ℝ} (hU : IsOpen U) (hA : IsOpen A) (hU_sub : U ⊆ simDomain)
    (hF : ContDiffOn ℝ 2 F A) (hψ : ContDiffOn ℝ 1 ψ U)
    (hUA : ∀ u ∈ U, coord2 (simLogD u) (ψ u) ∈ A)
    (hma3 : ∀ u ∈ U, u 0 * u 1 + s_F * pderiv 0 F (coord2 (simLogD u) (ψ u)) = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ U) :
    x 0 + s_F * pderiv 0 (pderiv 0 F) (coord2 (simLogD x) (ψ x)) / x 1 +
      s_F * pderiv 1 (pderiv 0 F) (coord2 (simLogD x) (ψ x)) * pderivZ ψ x = 0 := by
  have hxsim := hU_sub hx
  have hψd := da_cd1 hU hψ hx
  have hF0 := da_pd hA hF (hUA x hx) 0
  have hFc := da_c2 hF0 (diffAt_simLogD hxsim) hψd
  have h1 := pderiv_congr_on hU hma3 hx 1
  simp only [pderiv_const, pderiv_add ((diffAt_proj x 0).fun_mul (diffAt_proj x 1))
    (hFc.const_mul s_F), pderiv_mul (diffAt_proj x 0) (diffAt_proj x 1), pderiv_const_mul s_F hFc,
    pderiv_comp_coord2 hF0 (diffAt_simLogD hxsim) hψd, pderiv_proj, pderiv_simLogD hxsim,
    ↓reduceIte, Fin.reduceEq] at h1
  rw [pderivZ_eq]
  field_simp [hxsim.2.ne'] at h1 ⊢
  linear_combination h1

/-- `y z + s_F F_D = 0` differentiates to $s_F F_{\psi, D} (y \psi_y + z \psi_z) = -2 y z$. -/
theorem ma3_yz_psi_sum {s_F : ℝ} (hU : IsOpen U) (hA : IsOpen A) (hU_sub : U ⊆ simDomain)
    (hF : ContDiffOn ℝ 2 F A) (hψ : ContDiffOn ℝ 1 ψ U) (hUA : ∀ u ∈ U, coord2 (simLogD u) (ψ u)
      ∈ A) (hma3 : ∀ u ∈ U, u 0 * u 1 + s_F * pderiv 0 F (coord2 (simLogD u) (ψ u)) = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ U) : s_F * pderiv 0 (pderiv 1 F) (coord2 (simLogD x) (ψ x)) *
      (x 0 * pderivY ψ x + x 1 * pderivZ ψ x) = -2 * (x 0 * x 1) := by
  have hxsim := hU_sub hx; have hψd := da_cd1 hU hψ hx; have hF0 := da_pd hA hF (hUA x hx) 0
  have hFc := da_c2 hF0 (diffAt_simLogD hxsim) hψd
  have h0 := pderiv_congr_on hU hma3 hx 0; have h1 := pderiv_congr_on hU hma3 hx 1
  simp only [pderiv_const, pderiv_add ((diffAt_proj x 0).fun_mul (diffAt_proj x 1))
    (hFc.const_mul s_F), pderiv_mul (diffAt_proj x 0) (diffAt_proj x 1), pderiv_const_mul s_F hFc,
    pderiv_comp_coord2 hF0 (diffAt_simLogD hxsim) hψd, pderiv_proj, pderiv_simLogD hxsim,
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_add, one_mul] at h0 h1
  rw [pderivY_eq, pderivZ_eq, pderiv_comm_on hA hF (hUA x hx) 0 1]
  field_simp [hxsim.1.ne', hxsim.2.ne'] at h0 h1; linear_combination h0 + h1

/-- Full Plebański determinant evaluation for Eq. (23): `plebanskiDet v x = -(s_ψ * s_F)`. -/
theorem plebanskiDet_ma3 {s_ψ s_F : ℝ} (hU : IsOpen U) (hA : IsOpen A) (hB : IsOpen B)
    (hU_sub : U ⊆ simDomain) (hF : ContDiffOn ℝ 2 F A) (hFBar : ContDiffOn ℝ 2 FBar B)
    (hΔ : ContDiffOn ℝ 1 Δ U) (hψ : ContDiffOn ℝ 1 ψ U) (hUA : ∀ u ∈ U, coord2 (simLogD u) (ψ u)
      ∈ A) (hUB : ∀ u ∈ U, coord2 (u 2) (ψ u) ∈ B) (hvy : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u) *
      Real.sqrt (s_ψ * ψ u)) (hvz : ∀ u ∈ U, pderivZBar v u = Real.sqrt (s_ψ * ψ u))
    (hbuit : ∀ u ∈ U, Real.exp (Δ u) + pderiv 1 F (coord2 (simLogD u) (ψ u)) +
      pderiv 1 FBar (coord2 (u 2) (ψ u)) = 0) (hma3 : ∀ u ∈ U, u 0 * u 1 + s_F * pderiv 0 F
      (coord2 (simLogD u) (ψ u)) = 0) (hs_F : s_F ^ 2 = 1) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (hxpos : 0 < s_ψ * ψ x) : plebanskiDet v x = -(s_ψ * s_F) := by
  rw [ma3_det_intermediate hU hA hB hU_sub hF hFBar hΔ hψ hUA hUB hvy hvz hbuit hx hxpos]
  field_simp [(hU_sub hx).1.ne', (hU_sub hx).2.ne']
  linear_combination s_ψ * (s_F * ma3_yz_psi_sum hU hA hU_sub hF hψ hUA hma3 hx -
    pderiv 0 (pderiv 1 F) (coord2 (simLogD x) (ψ x)) * (x 0 * pderivY ψ x + x 1 * pderivZ ψ x) *
    hs_F)

/-- Negative-$\psi$ branch ($s_\psi = -1, s_F = 1$) solves the Plebański equation. -/
theorem isPlebanskiSolOn_ma3_neg_branch (hU : IsOpen U) (hA : IsOpen A) (hB : IsOpen B)
    (hU_sub : U ⊆ simDomain) (hF : ContDiffOn ℝ 2 F A) (hFBar : ContDiffOn ℝ 2 FBar B)
    (hΔ : ContDiffOn ℝ 1 Δ U) (hψ : ContDiffOn ℝ 1 ψ U) (hUA : ∀ u ∈ U, coord2 (simLogD u) (ψ u)
      ∈ A) (hUB : ∀ u ∈ U, coord2 (u 2) (ψ u) ∈ B) (hvy : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u) *
      Real.sqrt (-ψ u)) (hvz : ∀ u ∈ U, pderivZBar v u = Real.sqrt (-ψ u)) (hψneg : ∀ u ∈ U, ψ u
      < 0) (hbuit : ∀ u ∈ U, Real.exp (Δ u) + pderiv 1 F (coord2 (simLogD u) (ψ u)) + pderiv 1 FBar
      (coord2 (u 2) (ψ u)) = 0) (hma3 : ∀ u ∈ U, u 0 * u 1 + pderiv 0 F (coord2 (simLogD u) (ψ u))
      = 0) : IsPlebanskiSolOn v U := fun x hx ↦ by
  have hvy' : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u) * Real.sqrt ((-1 : ℝ) * ψ u) :=
    fun u hu ↦ by simpa only [neg_one_mul] using hvy u hu
  have hvz' : ∀ u ∈ U, pderivZBar v u = Real.sqrt ((-1 : ℝ) * ψ u) :=
    fun u hu ↦ by simpa only [neg_one_mul] using hvz u hu
  have hma' : ∀ u ∈ U, u 0 * u 1 + (1 : ℝ) * pderiv 0 F (coord2 (simLogD u) (ψ u)) = 0 :=
    fun u hu ↦ by simpa only [one_mul] using hma3 u hu
  rw [plebanskiDet_ma3 (s_ψ := -1) (s_F := 1) hU hA hB hU_sub hF hFBar hΔ hψ hUA hUB
    hvy' hvz' hbuit hma' (by norm_num) hx (by linarith [hψneg x hx])]; norm_num

/-- Literal Eq. (23) branch ($s_\psi = 1, s_F = 1$) gives `plebanskiDet v x = -1`. -/
theorem plebanskiDet_ma3_literal (hU : IsOpen U) (hA : IsOpen A) (hB : IsOpen B)
    (hU_sub : U ⊆ simDomain) (hF : ContDiffOn ℝ 2 F A) (hFBar : ContDiffOn ℝ 2 FBar B)
    (hΔ : ContDiffOn ℝ 1 Δ U) (hψ : ContDiffOn ℝ 1 ψ U) (hUA : ∀ u ∈ U, coord2 (simLogD u) (ψ u)
      ∈ A) (hUB : ∀ u ∈ U, coord2 (u 2) (ψ u) ∈ B) (hvy : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u) *
      Real.sqrt (ψ u)) (hvz : ∀ u ∈ U, pderivZBar v u = Real.sqrt (ψ u)) (hbuit : ∀ u ∈ U,
      Real.exp (Δ u) + pderiv 1 F (coord2 (simLogD u) (ψ u)) + pderiv 1 FBar (coord2 (u 2) (ψ u))
      = 0) (hma3 : ∀ u ∈ U, u 0 * u 1 + pderiv 0 F (coord2 (simLogD u) (ψ u)) = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (hxpos : 0 < ψ x) : plebanskiDet v x = -1 := by
  have hvy' : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u) * Real.sqrt ((1 : ℝ) * ψ u) :=
    fun u hu ↦ by simpa only [one_mul] using hvy u hu
  have hvz' : ∀ u ∈ U, pderivZBar v u = Real.sqrt ((1 : ℝ) * ψ u) :=
    fun u hu ↦ by simpa only [one_mul] using hvz u hu
  have hma' : ∀ u ∈ U, u 0 * u 1 + (1 : ℝ) * pderiv 0 F (coord2 (simLogD u) (ψ u)) = 0 :=
    fun u hu ↦ by simpa only [one_mul] using hma3 u hu
  rw [plebanskiDet_ma3 (s_ψ := 1) (s_F := 1) hU hA hB hU_sub hF hFBar hΔ hψ hUA hUB
    hvy' hvz' hbuit hma' (by norm_num) hx (by simpa only [one_mul] using hxpos)]; norm_num

end MA3
end Papers.arxiv_0903_4440
