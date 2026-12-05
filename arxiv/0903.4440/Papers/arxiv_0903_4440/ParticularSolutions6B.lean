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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_0903_4440.Calculus
public import Papers.arxiv_0903_4440.HodographCoordinates
public import Papers.arxiv_0903_4440.HodographGR1GR2
public import Papers.arxiv_0903_4440.IntegralFormAndGR3
public import Papers.arxiv_0903_4440.StaticReduction
public import Papers.arxiv_0903_4440.SimilarityReduction
public import Papers.arxiv_0903_4440.SymmetrySystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Particular Solutions of Eq. (19): Rational and Separable Transport Ansätze

Formalizes Subsubsections 6.2.1 and 6.2.2 of `main.tex`
(`arXiv:0903.4440v1`, lines 412--454) under standard Lean axioms, covering the rational ansatz
(`rationalTheta`, `ratReducedOp`, `r3OfX`, `isGR2At_rationalTheta_r3OfX_one`,
`not_isGR2At_rationalTheta_r3OfX_neg_one`) and the separable transport ansatz (`sepSumTheta`,
`sepTransportIntegral`, `isGR2At_sepSumTheta_sepTransportIntegral`, `plebanskiDet_sepTransport`,
`sepTransportExample`, `isPlebanskiSolOn_sepTransportExample`).

## Formalization notes

Several sign, exponent, and coordinate conventions in `main.tex`
(`arXiv:0903.4440v1`, lines 412--454) are tracked explicitly in the formalization:

1. **Rational ansatz (`main.tex:420, 424, 428, 431`)**: For
   $\Theta = (e^{-\Delta} - r(D, \bar{y}, \bar{z}))^{-1}$, `main.tex:420` writes the factor
   $e^{-\frac{1}{2}\Delta}$ in $\Theta_\Delta$, whereas direct differentiation gives
   $\Theta_\Delta = e^{-\Delta}\Theta^2$ (`pderiv_zero_rationalTheta`). Under this derivative,
   Eq. (19) reduces to $r^3 (1/r)_{D,\bar{y}} + r_{D,\bar{z}} = 0$ (`ratReducedOp`,
   `isGR2At_rationalTheta_iff`), contrasting with the sign in `main.tex:424`
   ($r^3 (1/r)_{D,\bar{y}} = r_{D,\bar{z}}$). Parameterizing $r = s_X (X_{\bar{z}}/X_{\bar{y}})$
   (`r3OfX`) under Eq. (11) gives $r_D = s_X / X_{\bar{y}}^2$ (`pderiv_zero_r3OfX`) and
   $r^3 (1/r)_{D,\bar{y}} + s_X r_{D,\bar{z}} = 0$ (`r3OfX_reduced_eq_zero`), so `sX = 1`
   ($r = +X_{\bar{z}}/X_{\bar{y}}$) satisfies Eq. (19) (`isGR2At_rationalTheta_r3OfX_one`)
   while `sX = -1` ($r = -X_{\bar{z}}/X_{\bar{y}}$, as written at `main.tex:428, 431`) satisfies
   the signed variant and fails `IsGR2At` whenever $X_{\bar{y},\bar{z}} \neq 0$
   (`not_isGR2At_rationalTheta_r3OfX_neg_one`).
2. **Coordinate notation $d$ vs. $D = \ln d$ (`main.tex:437, 453`)**: `main.tex:437` writes
   $Q(d, \Delta)$ while `main.tex:453` differentiates with respect to $D$ ($-Q_D$); the
   formalization consistently uses $D = \ln(z/y)$ (`sepSumTheta`, `plebanskiDet_sepTransport`),
   matching `isGR2At_logD_iff`.
3. **Branch and sign pairing `(s, sQ)` (`main.tex:451, 453`)**: `main.tex:451` takes the positive
   root branch $\Delta_\theta = 1/(P_\Delta + Q_\Delta) > 0$ (`s = 1`), while `main.tex:453`
   writes $y z = -\Theta_D = -Q_D$ (`sQ = 1`). Theorem `plebanskiDet_sepTransport` tracks both
   sign parameters explicitly (`sQ ^ 2 = 1`) and proves `plebanskiDet v x = -(s * sQ)`, showing
   that `plebanskiDet v x = 1` holds on the compatible pairings `(s = 1, sQ = -1)` (instantiated
   by `isPlebanskiSolOn_sepTransportExample`) and `(s = -1, sQ = 1)`, whereas `(s = 1, sQ = 1)`
   yields `plebanskiDet v x = -1`.
-/

public section
namespace Papers.arxiv_0903_4440
open scoped Topology ContDiff

/-! ### Private calculus helpers -/
private lemma contDiff_proj {n : ℕ} {m : ℕ∞} (i : Fin n) :
    ContDiff ℝ m (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff
private lemma diffAt_proj {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u i) x := differentiableAt_pi.mp differentiableAt_id i
private lemma diffAt_comp {n m : ℕ} {g : (Fin m → ℝ) → ℝ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} (hg : DifferentiableAt ℝ g (f x))
    (hf : ∀ j, DifferentiableAt ℝ (fun u ↦ f u j) x) : DifferentiableAt ℝ (fun u ↦ g (f u)) x :=
  by simpa only [Function.comp_def] using hg.comp x (differentiableAt_pi.mpr hf)
private lemma diffAt_div_const {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) : DifferentiableAt ℝ (fun u ↦ f u / c) x := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹
private lemma pderiv_div_const {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) (i : Fin n) : pderiv i (fun y ↦ f y / c) x = pderiv i f x / c :=
  by simp only [div_eq_mul_inv]; exact pderiv_mul_const c⁻¹ hf i
private lemma diffAt_c2 {n : ℕ} {a b : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (j : Fin 2) :
    DifferentiableAt ℝ (fun u ↦ coord2 (a u) (b u) j) p := by fin_cases j <;> [exact ha; exact hb]
private lemma diffAt_c3 {n : ℕ} {a b c : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hc : DifferentiableAt ℝ c p)
    (j : Fin 3) : DifferentiableAt ℝ (fun u ↦ coord3 (a u) (b u) (c u) j) p := by
  fin_cases j <;> [exact ha; exact hb; exact hc]
private lemma cont_c3 (a b c : Fin 4) : Continuous (fun u : Fin 4 → ℝ ↦ coord3 (u a) (u b) (u c))
    := continuous_pi fun j ↦ by fin_cases j <;> exact continuous_apply _
private lemma da2 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 2 f S) {x : Fin n → ℝ} (hx : x ∈ S) : DifferentiableAt ℝ f x :=
  differentiableAt_of_contDiffOn_two hS hf hx
private lemma da_pd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 2 f S) {x : Fin n → ℝ} (hx : x ∈ S) (i : Fin n) :
    DifferentiableAt ℝ (pderiv i f) x := differentiableAt_pderiv_of_contDiffOn_open hS hf hx i
private lemma pderiv_comp_c3 {f : (Fin 3 → ℝ) → ℝ} {p : Fin 4 → ℝ} (a b c : Fin 4)
    (hf : DifferentiableAt ℝ f (coord3 (p a) (p b) (p c))) (i : Fin 4) : pderiv i (fun u ↦
    f (coord3 (u a) (u b) (u c))) p = (if a = i then pderiv 0 f (coord3 (p a) (p b) (p c)) else 0)
    + (if b = i then pderiv 1 f (coord3 (p a) (p b) (p c)) else 0) + (if c = i then pderiv 2 f
    (coord3 (p a) (p b) (p c)) else 0) := by
  rw [pderiv_comp_three hf (diffAt_c3 (diffAt_proj p a) (diffAt_proj p b) (diffAt_proj p c)) i]
  simp [pderiv_proj]
private lemma pderiv_comp_c2 {f : (Fin 2 → ℝ) → ℝ} {p : Fin 4 → ℝ} (a b : Fin 4)
    (hf : DifferentiableAt ℝ f (coord2 (p a) (p b))) (i : Fin 4) : pderiv i (fun u ↦ f (coord2
    (u a) (u b))) p = (if a = i then pderiv 0 f (coord2 (p a) (p b)) else 0) + (if b = i then
    pderiv 1 f (coord2 (p a) (p b)) else 0) := by
  rw [pderiv_comp_two hf (diffAt_c2 (diffAt_proj p a) (diffAt_proj p b)) i]; simp [pderiv_proj]
private lemma pderiv_eq_of_upd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {i : Fin n}
    {v : ℝ} (hf : DifferentiableAt ℝ f x)
    (hv : HasDerivAt (fun t ↦ f (Function.update x i t)) v (x i)) : pderiv i f x = v := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  refine HasDerivAt.unique ?_ hv
  simpa [pderiv_apply, Function.comp_def] using hf'.comp_hasDerivAt (x i) (hasDerivAt_pi.2 fun j ↦
    by obtain rfl | hj := eq_or_ne j i <;> [simpa using hasDerivAt_id' (x j);
      simpa [hj] using hasDerivAt_const (x i) (x j)])
private lemma log_ratio_props {x : Fin 4 → ℝ} (hx : x ∈ simDomain) : DifferentiableAt ℝ
    (fun u : Fin 4 → ℝ ↦ Real.log (u 1 / u 0)) x ∧ ∀ i : Fin 4, pderiv i (fun u : Fin 4 → ℝ ↦
    Real.log (u 1 / u 0)) x = if i = 0 then -(x 0)⁻¹ else if i = 1 then (x 1)⁻¹ else 0 := by
  have hd : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 1 / u 0) x := by
    simpa only [div_eq_mul_inv] using (diffAt_proj x 1).fun_mul ((diffAt_proj x 0).fun_inv hx.1.ne')
  refine ⟨hd.log (div_pos hx.2 hx.1).ne', fun i ↦ ?_⟩
  rw [pderiv_log hd (div_pos hx.2 hx.1).ne' i, pderiv_div (diffAt_proj x 1) (diffAt_proj x 0)
    hx.1.ne' i, pderiv_proj, pderiv_proj]; fin_cases i <;> simp <;> field_simp [hx.1.ne', hx.2.ne']

/-!
### Subsubsection 6.2.1: Rational ansatz $\Theta = (e^{-\Delta} - r(D, \bar{y}, \bar{z}))^{-1}$
-/

/-- Rational ansatz $\Theta = (e^{-\Delta} - r(D, \bar{y}, \bar{z}))^{-1}$. -/
noncomputable def rationalTheta (r3 : (Fin 3 → ℝ) → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)))⁻¹
lemma rationalTheta_def (r3 : (Fin 3 → ℝ) → ℝ) : rationalTheta r3 = fun p ↦ (Real.exp (-p 0) -
    r3 (coord3 (p 1) (p 2) (p 3)))⁻¹ := funext fun _ ↦ by rw [rationalTheta]
@[simp] lemma rationalTheta_apply (r3 : (Fin 3 → ℝ) → ℝ) (p : Fin 4 → ℝ) : rationalTheta r3 p =
    (Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)))⁻¹ := by rw [rationalTheta]
private lemma pderiv_rationalTheta_coord {r3 : (Fin 3 → ℝ) → ℝ} {p : Fin 4 → ℝ}
    (hr3 : DifferentiableAt ℝ r3 (coord3 (p 1) (p 2) (p 3)))
    (hne : Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)) ≠ 0) (i : Fin 4) :
    DifferentiableAt ℝ (rationalTheta r3) p ∧ pderiv i (rationalTheta r3) p = (match i with
      | 0 => Real.exp (-p 0) | 1 => pderiv 0 r3 (coord3 (p 1) (p 2) (p 3))
      | 2 => pderiv 1 r3 (coord3 (p 1) (p 2) (p 3))
      | 3 => pderiv 2 r3 (coord3 (p 1) (p 2) (p 3))) * rationalTheta r3 p ^ 2 := by
  have hexp := (diffAt_proj p 0).fun_neg.exp
  have hc := diffAt_comp hr3 (diffAt_c3 (diffAt_proj p 1) (diffAt_proj p 2) (diffAt_proj p 3))
  refine ⟨by rw [rationalTheta_def]; exact (hexp.fun_sub hc).fun_inv hne, ?_⟩
  conv_lhs => rw [rationalTheta_def]
  rw [pderiv_inv (hexp.fun_sub hc) hne i, pderiv_sub hexp hc i, pderiv_exp (diffAt_proj p
    0).fun_neg i, pderiv_neg, pderiv_proj, pderiv_comp_c3 1 2 3 hr3 i, rationalTheta_apply]
  fin_cases i <;> simp <;> ring

/-- First $\Delta$-partial of `rationalTheta`: $\Theta_\Delta = e^{-\Delta}\Theta^2$. -/
theorem pderiv_zero_rationalTheta {r3 : (Fin 3 → ℝ) → ℝ} {p : Fin 4 → ℝ} (hr3 : DifferentiableAt ℝ
    r3 (coord3 (p 1) (p 2) (p 3))) (hne : Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)) ≠ 0) :
    pderiv 0 (rationalTheta r3) p = Real.exp (-p 0) * rationalTheta r3 p ^ 2 :=
  (pderiv_rationalTheta_coord hr3 hne 0).2
/-- First $D$-partial of `rationalTheta`: $\Theta_D = r_D \Theta^2$. -/
theorem pderiv_one_rationalTheta {r3 : (Fin 3 → ℝ) → ℝ} {p : Fin 4 → ℝ} (hr3 : DifferentiableAt ℝ r3
    (coord3 (p 1) (p 2) (p 3))) (hne : Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)) ≠ 0) :
    pderiv 1 (rationalTheta r3) p = pderiv 0 r3 (coord3 (p 1) (p 2) (p 3)) * rationalTheta r3 p ^ 2
    := (pderiv_rationalTheta_coord hr3 hne 1).2
/-- First $\bar{y}$-partial of `rationalTheta`: $\Theta_{\bar{y}} = r_{\bar{y}} \Theta^2$. -/
theorem pderiv_two_rationalTheta {r3 : (Fin 3 → ℝ) → ℝ} {p : Fin 4 → ℝ} (hr3 : DifferentiableAt ℝ r3
    (coord3 (p 1) (p 2) (p 3))) (hne : Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)) ≠ 0) :
    pderiv 2 (rationalTheta r3) p = pderiv 1 r3 (coord3 (p 1) (p 2) (p 3)) * rationalTheta r3 p ^ 2
    := (pderiv_rationalTheta_coord hr3 hne 2).2
/-- First $\bar{z}$-partial of `rationalTheta`: $\Theta_{\bar{z}} = r_{\bar{z}} \Theta^2$. -/
theorem pderiv_three_rationalTheta {r3 : (Fin 3 → ℝ) → ℝ} {p : Fin 4 → ℝ} (hr3 : DifferentiableAt ℝ
    r3 (coord3 (p 1) (p 2) (p 3))) (hne : Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)) ≠ 0) :
    pderiv 3 (rationalTheta r3) p = pderiv 2 r3 (coord3 (p 1) (p 2) (p 3)) * rationalTheta r3 p ^ 2
    := (pderiv_rationalTheta_coord hr3 hne 3).2

/-- Reduced differential operator $r^3 (1/r)_{D,\bar{y}} + r_{D,\bar{z}}$ for `rationalTheta`. -/
noncomputable def ratReducedOp (r3 : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  r3 q ^ 3 * pderiv 0 (pderiv 1 (fun u ↦ (r3 u)⁻¹)) q + pderiv 0 (pderiv 2 r3) q
lemma ratReducedOp_def (r3 : (Fin 3 → ℝ) → ℝ) : ratReducedOp r3 = fun q ↦ r3 q ^ 3 *
    pderiv 0 (pderiv 1 (fun u ↦ (r3 u)⁻¹)) q + pderiv 0 (pderiv 2 r3) q :=
  funext fun _ ↦ by rw [ratReducedOp]
@[simp] lemma ratReducedOp_apply (r3 : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ratReducedOp r3 q =
    r3 q ^ 3 * pderiv 0 (pderiv 1 (fun u ↦ (r3 u)⁻¹)) q + pderiv 0 (pderiv 2 r3) q := by
  rw [ratReducedOp]
private lemma pderiv_zero_pderiv_one_inv {r3 : (Fin 3 → ℝ) → ℝ} {W₃ : Set (Fin 3 → ℝ)}
    (hW₃ : IsOpen W₃) (hr3 : ContDiffOn ℝ 2 r3 W₃) {q : Fin 3 → ℝ} (hq : q ∈ W₃) (hr0 : r3 q ≠ 0) :
    r3 q ^ 3 * pderiv 0 (pderiv 1 (fun u ↦ (r3 u)⁻¹)) q =
      2 * pderiv 0 r3 q * pderiv 1 r3 q - r3 q * pderiv 0 (pderiv 1 r3) q := by
  have hrq := da2 hW₃ hr3 hq
  rw [pderiv_congr_on (hr3.continuousOn.isOpen_inter_preimage hW₃ isOpen_compl_singleton)
      (fun u hu ↦ pderiv_inv (da2 hW₃ hr3 hu.1) hu.2 1) ⟨hq, hr0⟩ 0, pderiv_mul
      ((hrq.fun_pow 2).fun_inv (pow_ne_zero 2 hr0)).fun_neg (da_pd hW₃ hr3 hq 1) 0, pderiv_neg,
    pderiv_inv (hrq.fun_pow 2) (pow_ne_zero 2 hr0) 0, pderiv_sq hrq 0]; field_simp [hr0]; ring

/-- Exact reduction of Eq. (19) for `rationalTheta r3`. -/
theorem gr2_rationalTheta_sub_eq {r3 : (Fin 3 → ℝ) → ℝ} {W₃ : Set (Fin 3 → ℝ)} (hW₃ : IsOpen W₃)
    (hr3 : ContDiffOn ℝ 2 r3 W₃) {p : Fin 4 → ℝ} (hp : coord3 (p 1) (p 2) (p 3) ∈ W₃)
    (hne : Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)) ≠ 0)
    (hr0 : r3 (coord3 (p 1) (p 2) (p 3)) ≠ 0) : gr2LHS (rationalTheta r3) p -
      gr2RHS (rationalTheta r3) p = 2 * Real.exp (-p 0) * rationalTheta r3 p ^ 5 *
      ratReducedOp r3 (coord3 (p 1) (p 2) (p 3)) := by
  let q := coord3 (p 1) (p 2) (p 3)
  let W := {u : Fin 4 → ℝ | coord3 (u 1) (u 2) (u 3) ∈ W₃ ∧ Real.exp (-u 0) -
    r3 (coord3 (u 1) (u 2) (u 3)) ≠ 0}
  have hW : IsOpen W := ((Real.continuous_exp.comp (continuous_apply 0).neg).continuousOn.sub
    (hr3.continuousOn.comp (cont_c3 1 2 3).continuousOn fun _ h ↦ h)).isOpen_inter_preimage
    (hW₃.preimage (cont_c3 1 2 3)) isOpen_compl_singleton
  have hdu u (hu : u ∈ W) := da2 hW₃ hr3 hu.1
  have hrq := hdu p ⟨hp, hne⟩; have hT := (pderiv_rationalTheta_coord hrq hne 0).1
  have h00 : pderiv 0 (pderiv 0 (rationalTheta r3)) p = -Real.exp (-p 0) * rationalTheta r3 p ^ 2 +
      2 * Real.exp (-p 0) ^ 2 * rationalTheta r3 p ^ 3 := by
    rw [pderiv_congr_on hW (fun u hu ↦ pderiv_zero_rationalTheta (hdu u hu) hu.2) ⟨hp, hne⟩ 0,
      pderiv_mul (diffAt_proj p 0).fun_neg.exp (hT.fun_pow 2) 0, pderiv_exp (diffAt_proj p
      0).fun_neg 0, pderiv_neg, pderiv_proj, pderiv_sq hT 0, pderiv_zero_rationalTheta hrq hne]
    simp only [↓reduceIte, mul_neg, mul_one]; ring
  have hd (j : Fin 4) (k : Fin 3) (hjk : ∀ u ∈ W, pderiv j (rationalTheta r3) u = pderiv k r3
      (coord3 (u 1) (u 2) (u 3)) * rationalTheta r3 u ^ 2) : pderiv 0 (pderiv j (rationalTheta r3))
      p = 2 * Real.exp (-p 0) * pderiv k r3 q * rationalTheta r3 p ^ 3 ∧ pderiv 1 (pderiv j
      (rationalTheta r3)) p = pderiv 0 (pderiv k r3) q * rationalTheta r3 p ^ 2 + 2 * pderiv 0 r3 q
      * pderiv k r3 q * rationalTheta r3 p ^ 3 := by
    have hc := diffAt_comp (da_pd hW₃ hr3 hp k) (diffAt_c3 (diffAt_proj p 1) (diffAt_proj p 2)
      (diffAt_proj p 3))
    refine ⟨?_, ?_⟩ <;> [rw [pderiv_congr_on hW hjk ⟨hp, hne⟩ 0, pderiv_mul hc (hT.fun_pow 2) 0,
        pderiv_comp_c3 1 2 3 (da_pd hW₃ hr3 hp k) 0, pderiv_sq hT 0, pderiv_zero_rationalTheta hrq
        hne]; rw [pderiv_congr_on hW hjk ⟨hp, hne⟩ 1, pderiv_mul hc (hT.fun_pow 2) 1, pderiv_comp_c3
        1 2 3 (da_pd hW₃ hr3 hp k) 1, pderiv_sq hT 1, pderiv_one_rationalTheta hrq hne]] <;>
      simp only [Fin.reduceEq, ↓reduceIte, add_zero] <;> ring
  have h21 := hd 2 1 fun u hu ↦ pderiv_two_rationalTheta (hdu u hu) hu.2
  have h32 := hd 3 2 fun u hu ↦ pderiv_three_rationalTheta (hdu u hu) hu.2
  rw [gr2LHS_def, gr2RHS_def, pderiv_zero_rationalTheta hrq hne, h00, (hd 1 0 fun u hu ↦
      pderiv_one_rationalTheta (hdu u hu) hu.2).1, h21.1, h32.1, h21.2, h32.2, ratReducedOp_apply,
    pderiv_zero_pderiv_one_inv hW₃ hr3 hp hr0, rationalTheta_apply, show Real.exp (p 0) =
      (Real.exp (-p 0))⁻¹ by rw [Real.exp_neg, inv_inv]]; field_simp [hne, Real.exp_ne_zero (-p 0)]
  ring

/-- Equivalence of Eq. (19) for `rationalTheta r3` with `ratReducedOp r3 q = 0`. -/
theorem isGR2At_rationalTheta_iff {r3 : (Fin 3 → ℝ) → ℝ} {W₃ : Set (Fin 3 → ℝ)} (hW₃ : IsOpen W₃)
    (hr3 : ContDiffOn ℝ 2 r3 W₃) {p : Fin 4 → ℝ} (hp : coord3 (p 1) (p 2) (p 3) ∈ W₃)
    (hne : Real.exp (-p 0) - r3 (coord3 (p 1) (p 2) (p 3)) ≠ 0) (hr0 : r3 (coord3 (p 1) (p 2)
    (p 3)) ≠ 0) :
    IsGR2At (rationalTheta r3) p ↔ ratReducedOp r3 (coord3 (p 1) (p 2) (p 3)) = 0 := by
  rw [isGR2At_iff, ← sub_eq_zero (a := gr2LHS (rationalTheta r3) p), gr2_rationalTheta_sub_eq
    hW₃ hr3 hp hne hr0, mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero two_ne_zero
      (Real.exp_ne_zero _)) (pow_ne_zero 5 (by rw [rationalTheta_apply]; exact inv_ne_zero hne)))]

/-- Profile $r(D, \bar{y}, \bar{z}) = s_X (X_{\bar{z}}/X_{\bar{y}})$ from Eq. (11)
(`sX = 1` gives $+X_{\bar{z}}/X_{\bar{y}}$, `sX = -1` gives the opposite sign). -/
noncomputable def r3OfX (sX : ℝ) (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  sX * (pderiv 2 X q / pderiv 1 X q)
lemma r3OfX_def (sX : ℝ) (X : (Fin 3 → ℝ) → ℝ) :
    r3OfX sX X = fun q ↦ sX * (pderiv 2 X q / pderiv 1 X q) := funext fun _ ↦ by rw [r3OfX]
@[simp] lemma r3OfX_apply (sX : ℝ) (X : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    r3OfX sX X q = sX * (pderiv 2 X q / pderiv 1 X q) := by rw [r3OfX]

section R3OfX
variable {sX : ℝ} {X : (Fin 3 → ℝ) → ℝ} {W₃ : Set (Fin 3 → ℝ)}
private lemma r3OfX_dom_props (sX : ℝ) (hW₃ : IsOpen W₃) (hX : ContDiffOn ℝ 3 X W₃) :
    let W₀ := {u : Fin 3 → ℝ | u ∈ W₃ ∧ pderiv 1 X u ≠ 0 ∧ pderiv 2 X u ≠ 0}
    IsOpen W₀ ∧ ContDiffOn ℝ 2 (r3OfX sX X) W₀ := by
  have hX3 : ContDiffOn ℝ ((2 : ℕ) + 1) X W₃ := by convert hX using 2; norm_num
  have h1 := contDiffOn_pderiv_of_open hW₃ hX3 1; have h2 := contDiffOn_pderiv_of_open hW₃ hX3 2
  have hsub : {u : Fin 3 → ℝ | u ∈ W₃ ∧ pderiv 1 X u ≠ 0 ∧ pderiv 2 X u ≠ 0} ⊆ W₃ := fun _ h ↦ h.1
  have heq : {u : Fin 3 → ℝ | u ∈ W₃ ∧ pderiv 1 X u ≠ 0 ∧ pderiv 2 X u ≠ 0} =
      (W₃ ∩ pderiv 1 X ⁻¹' {(0 : ℝ)}ᶜ) ∩ pderiv 2 X ⁻¹' {(0 : ℝ)}ᶜ := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, and_assoc]
  exact ⟨heq ▸ (h2.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
    (h1.continuousOn.isOpen_inter_preimage hW₃ isOpen_compl_singleton) isOpen_compl_singleton,
    by rw [r3OfX_def]; exact contDiffOn_const.mul ((h2.mono hsub).div (h1.mono hsub)
      fun _ h ↦ h.2.1)⟩

/-- First $D$-partial of `r3OfX sX X` under Eq. (11): $r_D = s_X / X_{\bar{y}}^2$. -/
theorem pderiv_zero_r3OfX (hW₃ : IsOpen W₃) (hX : ContDiffOn ℝ 3 X W₃)
    (hME : IsMongeAmpereSimSolOn X W₃) {q : Fin 3 → ℝ} (hq : q ∈ W₃) (hq1 : pderiv 1 X q ≠ 0) :
    pderiv 0 (r3OfX sX X) q = sX / pderiv 1 X q ^ 2 := by
  have hd1 := differentiableAt_pderiv_of_contDiffOn_three hW₃ hX hq 1
  have hd2 := differentiableAt_pderiv_of_contDiffOn_three hW₃ hX hq 2
  have hd : DifferentiableAt ℝ (fun u ↦ pderiv 2 X u / pderiv 1 X u) q := by
    simpa only [div_eq_mul_inv] using hd2.fun_mul (hd1.fun_inv hq1)
  have hme := hME q hq; rw [mongeAmpereSimOp_def] at hme
  rw [r3OfX_def, pderiv_const_mul sX hd 0, pderiv_div hd2 hd1 hq1 0, pderiv_comm_on hW₃
    (hX.of_le (by norm_num)) hq 0 2, pderiv_comm_on hW₃ (hX.of_le (by norm_num)) hq 0 1]
  linear_combination (sX / pderiv 1 X q ^ 2) * hme

private lemma pderiv_zero_pderiv_two_r3OfX (hW₃ : IsOpen W₃) (hX : ContDiffOn ℝ 3 X W₃)
    (hME : IsMongeAmpereSimSolOn X W₃) {q : Fin 3 → ℝ} (hq : q ∈ W₃) (hq1 : pderiv 1 X q ≠ 0)
    (hq2 : pderiv 2 X q ≠ 0) :
    pderiv 0 (pderiv 2 (r3OfX sX X)) q = -2 * sX * pderiv 1 (pderiv 2 X) q / pderiv 1 X q ^ 3 := by
  obtain ⟨hW₀, hr_c2⟩ := r3OfX_dom_props sX hW₃ hX
  have hd1 := differentiableAt_pderiv_of_contDiffOn_three hW₃ hX hq 1
  rw [pderiv_comm_on hW₀ hr_c2 ⟨hq, hq1, hq2⟩ 0 2, pderiv_congr_on hW₀ (fun u hu ↦ by
      rw [pderiv_zero_r3OfX hW₃ hX hME hu.1 hu.2.1, div_eq_mul_inv]) ⟨hq, hq1, hq2⟩ 2,
    pderiv_const_mul sX ((hd1.fun_pow 2).fun_inv (pow_ne_zero 2 hq1)) 2, pderiv_inv
    (hd1.fun_pow 2) (pow_ne_zero 2 hq1) 2, pderiv_sq hd1 2, pderiv_comm_on hW₃
    (hX.of_le (by norm_num)) hq 2 1]; field_simp [hq1]

/-- Signed reduced equation $r^3 (1/r)_{D,\bar{y}} + s_X r_{D,\bar{z}} = 0$ for $s_X^2 = 1$. -/
theorem r3OfX_reduced_eq_zero (hW₃ : IsOpen W₃) (hX : ContDiffOn ℝ 3 X W₃)
    (hME : IsMongeAmpereSimSolOn X W₃) (hs : sX ^ 2 = 1) {q : Fin 3 → ℝ} (hq : q ∈ W₃)
    (hq1 : pderiv 1 X q ≠ 0) (hq2 : pderiv 2 X q ≠ 0) : r3OfX sX X q ^ 3 * pderiv 0 (pderiv 1
    (fun u ↦ (r3OfX sX X u)⁻¹)) q + sX * pderiv 0 (pderiv 2 (r3OfX sX X)) q = 0 := by
  let W₀ := {u : Fin 3 → ℝ | u ∈ W₃ ∧ pderiv 1 X u ≠ 0 ∧ pderiv 2 X u ≠ 0}
  obtain ⟨hW₀, hr_c2⟩ := r3OfX_dom_props sX hW₃ hX
  have hsne : sX ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hs; exact zero_ne_one hs
  have hr_ne u (hu : u ∈ W₀) : r3OfX sX X u ≠ 0 := by
    rw [r3OfX_apply]; exact mul_ne_zero hsne (div_ne_zero hu.2.2 hu.2.1)
  have hinvD u (hu : u ∈ W₀) : pderiv 0 (fun w ↦ (r3OfX sX X w)⁻¹) u = -sX * (pderiv 2 X u ^ 2)⁻¹ :=
    by rw [pderiv_inv (da2 hW₀ hr_c2 hu) (hr_ne u hu) 0, pderiv_zero_r3OfX hW₃ hX hME hu.1 hu.2.1,
      r3OfX_apply]; field_simp [hu.2.1, hu.2.2, hsne]; rw [hs]
  have hd2q := differentiableAt_pderiv_of_contDiffOn_three hW₃ hX hq 2
  rw [pderiv_comm_on hW₀ (show ContDiffOn ℝ 2 (fun u ↦ (r3OfX sX X u)⁻¹) W₀ from hr_c2.inv hr_ne)
      ⟨hq, hq1, hq2⟩ 0 1, pderiv_congr_on hW₀ hinvD ⟨hq, hq1, hq2⟩ 1, pderiv_const_mul (-sX)
      ((hd2q.fun_pow 2).fun_inv (pow_ne_zero 2 hq2)) 1, pderiv_inv (hd2q.fun_pow 2)
      (pow_ne_zero 2 hq2) 1, pderiv_sq hd2q 1, pderiv_zero_pderiv_two_r3OfX hW₃ hX hME hq hq1 hq2,
    r3OfX_apply]; field_simp [hq1, hq2]; rw [hs]; ring

/-- For $s_X = 1$ ($r = +X_{\bar{z}}/X_{\bar{y}}$), Eq. (11) implies `ratReducedOp = 0`. -/
theorem ratReducedOp_r3OfX_one (hW₃ : IsOpen W₃) (hX : ContDiffOn ℝ 3 X W₃)
    (hME : IsMongeAmpereSimSolOn X W₃) {q : Fin 3 → ℝ} (hq : q ∈ W₃) (hq1 : pderiv 1 X q ≠ 0)
    (hq2 : pderiv 2 X q ≠ 0) : ratReducedOp (r3OfX 1 X) q = 0 := by
  simpa only [ratReducedOp_apply, one_mul] using
    r3OfX_reduced_eq_zero hW₃ hX hME (by norm_num : (1 : ℝ) ^ 2 = 1) hq hq1 hq2

/-- `rationalTheta (r3OfX 1 X)` satisfies Eq. (19) whenever `IsMongeAmpereSimSolOn X W₃`. -/
theorem isGR2At_rationalTheta_r3OfX_one (hW₃ : IsOpen W₃) (hX : ContDiffOn ℝ 3 X W₃)
    (hME : IsMongeAmpereSimSolOn X W₃) {p : Fin 4 → ℝ} (hp : coord3 (p 1) (p 2) (p 3) ∈ W₃)
    (hq1 : pderiv 1 X (coord3 (p 1) (p 2) (p 3)) ≠ 0) (hq2 : pderiv 2 X (coord3 (p 1) (p 2)
    (p 3)) ≠ 0) (hne : Real.exp (-p 0) - r3OfX 1 X (coord3 (p 1) (p 2) (p 3)) ≠ 0) :
    IsGR2At (rationalTheta (r3OfX 1 X)) p :=
  (isGR2At_rationalTheta_iff (r3OfX_dom_props 1 hW₃ hX).1 (r3OfX_dom_props 1 hW₃ hX).2
    ⟨hp, hq1, hq2⟩ hne (by rw [r3OfX_apply, one_mul]; exact div_ne_zero hq2 hq1)).mpr
    (ratReducedOp_r3OfX_one hW₃ hX hME hp hq1 hq2)

/-- Opposite-sign ansatz $s_X = -1$ fails `IsGR2At` whenever $X_{\bar{y},\bar{z}} \neq 0$. -/
theorem not_isGR2At_rationalTheta_r3OfX_neg_one (hW₃ : IsOpen W₃) (hX : ContDiffOn ℝ 3 X W₃)
    (hME : IsMongeAmpereSimSolOn X W₃) {p : Fin 4 → ℝ} (hp : coord3 (p 1) (p 2) (p 3) ∈ W₃)
    (hq1 : pderiv 1 X (coord3 (p 1) (p 2) (p 3)) ≠ 0) (hq2 : pderiv 2 X (coord3 (p 1) (p 2)
    (p 3)) ≠ 0) (hne : Real.exp (-p 0) - r3OfX (-1) X (coord3 (p 1) (p 2) (p 3)) ≠ 0)
    (h12 : pderiv 1 (pderiv 2 X) (coord3 (p 1) (p 2) (p 3)) ≠ 0) :
    ¬ IsGR2At (rationalTheta (r3OfX (-1) X)) p := by
  let q := coord3 (p 1) (p 2) (p 3); obtain ⟨hW₀, hr_c2⟩ := r3OfX_dom_props (-1) hW₃ hX
  have hr0 : r3OfX (-1) X q ≠ 0 := by
    rw [r3OfX_apply]; exact mul_ne_zero (by norm_num) (div_ne_zero hq2 hq1)
  have hred := r3OfX_reduced_eq_zero hW₃ hX hME (by norm_num : (-1 : ℝ) ^ 2 = 1) hp hq1 hq2
  have hsum : r3OfX (-1) X q ^ 3 * pderiv 0 (pderiv 1 (fun u ↦ (r3OfX (-1) X u)⁻¹)) q +
      pderiv 0 (pderiv 2 (r3OfX (-1) X)) q = 2 * pderiv 0 (pderiv 2 (r3OfX (-1) X)) q := by
    linear_combination hred
  rw [isGR2At_rationalTheta_iff hW₀ hr_c2 (p := p) ⟨hp, hq1, hq2⟩ hne hr0, ratReducedOp_apply,
    hsum, pderiv_zero_pderiv_two_r3OfX hW₃ hX hME hp hq1 hq2]
  exact mul_ne_zero two_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) h12) (pow_ne_zero 3 hq1))
end R3OfX

/-! ### Subsubsection 6.2.2: Separable transport ansatz $\Theta = P + Q$ -/

/-- Separable transport ansatz $\Theta = P(\Delta, \bar{y}, \bar{z}) + Q(\Delta, D)$. -/
def sepSumTheta (P3 : (Fin 3 → ℝ) → ℝ) (Q2 : (Fin 2 → ℝ) → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  P3 (coord3 (p 0) (p 2) (p 3)) + Q2 (coord2 (p 0) (p 1))
lemma sepSumTheta_def (P3 : (Fin 3 → ℝ) → ℝ) (Q2 : (Fin 2 → ℝ) → ℝ) : sepSumTheta P3 Q2 = fun p ↦
    P3 (coord3 (p 0) (p 2) (p 3)) + Q2 (coord2 (p 0) (p 1)) := funext fun _ ↦ by rw [sepSumTheta]
@[simp] lemma sepSumTheta_apply (P3 : (Fin 3 → ℝ) → ℝ) (Q2 : (Fin 2 → ℝ) → ℝ) (p : Fin 4 → ℝ) :
    sepSumTheta P3 Q2 p = P3 (coord3 (p 0) (p 2) (p 3)) + Q2 (coord2 (p 0) (p 1)) := by
  rw [sepSumTheta]

section SepTheta
variable {P3 : (Fin 3 → ℝ) → ℝ} {Q2 : (Fin 2 → ℝ) → ℝ}
variable {W_P : Set (Fin 3 → ℝ)} {W_Q : Set (Fin 2 → ℝ)}

/-- Action of `opLMinus` on the $\Delta$-derivative of $(u \mapsto P_3(u_0, u_2, u_3))$. -/
lemma opLMinus_pderiv_zero_sepP (hWP : IsOpen W_P) (hP : ContDiffOn ℝ 2 P3 W_P) {p : Fin 4 → ℝ}
    (hpP : coord3 (p 0) (p 2) (p 3) ∈ W_P) : opLMinus (pderiv 0 (fun u ↦ P3 (coord3 (u 0) (u 2)
    (u 3)))) p = Real.exp (p 0 / 2) * pderiv 2 (pderiv 0 P3) (coord3 (p 0) (p 2) (p 3)) -
      Real.exp (-p 0 / 2) * pderiv 1 (pderiv 0 P3) (coord3 (p 0) (p 2) (p 3)) := by
  have h0 (u : Fin 4 → ℝ) (hu : coord3 (u 0) (u 2) (u 3) ∈ W_P) :
      pderiv 0 (fun w ↦ P3 (coord3 (w 0) (w 2) (w 3))) u = pderiv 0 P3 (coord3 (u 0) (u 2) (u 3)) :=
    by rw [pderiv_comp_c3 0 2 3 (da2 hWP hP hu) 0]; simp
  rw [opLMinus_apply, pderiv_congr_on (hWP.preimage (cont_c3 0 2 3)) h0 hpP 3, pderiv_congr_on
    (hWP.preimage (cont_c3 0 2 3)) h0 hpP 2, pderiv_comp_c3 0 2 3 (da_pd hWP hP hpP 0) 3,
    pderiv_comp_c3 0 2 3 (da_pd hWP hP hpP 0) 2]; simp

/-- Exact reduction of Eq. (19) for `sepSumTheta P3 Q2` via $L^-(P_\Delta)$. -/
theorem gr2_sepSumTheta_sub_eq (hWP : IsOpen W_P) (hWQ : IsOpen W_Q) (hP : ContDiffOn ℝ 2 P3 W_P)
    (hQ : ContDiffOn ℝ 2 Q2 W_Q) {p : Fin 4 → ℝ} (hpP : coord3 (p 0) (p 2) (p 3) ∈ W_P)
    (hpQ : coord2 (p 0) (p 1) ∈ W_Q) :
    gr2LHS (sepSumTheta P3 Q2) p - gr2RHS (sepSumTheta P3 Q2) p =
      -Real.exp (p 0 / 2) * pderiv 0 (pderiv 1 Q2) (coord2 (p 0) (p 1)) *
        (Real.exp (p 0 / 2) * pderiv 2 (pderiv 0 P3) (coord3 (p 0) (p 2) (p 3)) -
          Real.exp (-p 0 / 2) * pderiv 1 (pderiv 0 P3) (coord3 (p 0) (p 2) (p 3))) := by
  let W := {u : Fin 4 → ℝ | coord3 (u 0) (u 2) (u 3) ∈ W_P ∧ coord2 (u 0) (u 1) ∈ W_Q}
  have hW : IsOpen W := (hWP.preimage (cont_c3 0 2 3)).inter (hWQ.preimage (continuous_pi fun j ↦
    by fin_cases j <;> exact continuous_apply _))
  have h123 {u : Fin 4 → ℝ} (hu : u ∈ W) : pderiv 1 (sepSumTheta P3 Q2) u = pderiv 1 Q2 (coord2
      (u 0) (u 1)) ∧ pderiv 2 (sepSumTheta P3 Q2) u = pderiv 1 P3 (coord3 (u 0) (u 2) (u 3)) ∧
      pderiv 3 (sepSumTheta P3 Q2) u = pderiv 2 P3 (coord3 (u 0) (u 2) (u 3)) := by
    have dcP := diffAt_comp (da2 hWP hP hu.1) (diffAt_c3 (diffAt_proj u 0) (diffAt_proj u 2)
      (diffAt_proj u 3))
    have dcQ := diffAt_comp (da2 hWQ hQ hu.2) (diffAt_c2 (diffAt_proj u 0) (diffAt_proj u 1))
    simp only [sepSumTheta_def, pderiv_add dcP dcQ, pderiv_comp_c3 0 2 3 (da2 hWP hP hu.1),
      pderiv_comp_c2 0 1 (da2 hWQ hQ hu.2)]; simp
  rw [gr2LHS_def, gr2RHS_def, pderiv_congr_on hW (fun u hu ↦ (h123 hu).1) ⟨hpP, hpQ⟩ 0,
    pderiv_comp_c2 0 1 (da_pd hWQ hQ hpQ 1) 0, pderiv_congr_on hW (fun u hu ↦ (h123 hu).2.1)
      ⟨hpP, hpQ⟩ 0, pderiv_comp_c3 0 2 3 (da_pd hWP hP hpP 1) 0, pderiv_congr_on hW
      (fun u hu ↦ (h123 hu).2.2) ⟨hpP, hpQ⟩ 0, pderiv_comp_c3 0 2 3 (da_pd hWP hP hpP 2) 0,
    pderiv_congr_on hW (fun u hu ↦ (h123 hu).2.1) ⟨hpP, hpQ⟩ 1, pderiv_comp_c3 0 2 3
      (da_pd hWP hP hpP 1) 1, pderiv_congr_on hW (fun u hu ↦ (h123 hu).2.2) ⟨hpP, hpQ⟩ 1,
    pderiv_comp_c3 0 2 3 (da_pd hWP hP hpP 2) 1, pderiv_comm_on hWP hP hpP 0 1,
    pderiv_comm_on hWP hP hpP 0 2, show Real.exp (p 0) = Real.exp (p 0 / 2) ^ 2 by
      rw [← Real.exp_nat_mul]; ring_nf, show Real.exp (-p 0 / 2) = (Real.exp (p 0 / 2))⁻¹ by
      rw [neg_div, Real.exp_neg]]; simp; field_simp [Real.exp_ne_zero (p 0 / 2)]; ring

/-- If $L^-(P_\Delta) = 0$, then `sepSumTheta P3 Q2` satisfies Eq. (19). -/
theorem isGR2At_sepSumTheta_of_lMinus (hWP : IsOpen W_P) (hWQ : IsOpen W_Q)
    (hP : ContDiffOn ℝ 2 P3 W_P) (hQ : ContDiffOn ℝ 2 Q2 W_Q) {p : Fin 4 → ℝ}
    (hpP : coord3 (p 0) (p 2) (p 3) ∈ W_P) (hpQ : coord2 (p 0) (p 1) ∈ W_Q)
    (hlm : Real.exp (p 0 / 2) * pderiv 2 (pderiv 0 P3) (coord3 (p 0) (p 2) (p 3)) -
      Real.exp (-p 0 / 2) * pderiv 1 (pderiv 0 P3) (coord3 (p 0) (p 2) (p 3)) = 0) :
    IsGR2At (sepSumTheta P3 Q2) p := by
  rw [isGR2At_iff, ← sub_eq_zero (a := gr2LHS (sepSumTheta P3 Q2) p),
    gr2_sepSumTheta_sub_eq hWP hWQ hP hQ hpP hpQ, hlm, mul_zero]
end SepTheta

/-- Characteristic wave argument $e^{-\Delta/2}\bar{z} + e^{\Delta/2}\bar{y}$. -/
noncomputable def waveCharArg (p : Fin 4 → ℝ) : ℝ :=
  Real.exp (-p 0 / 2) * p 3 + Real.exp (p 0 / 2) * p 2
lemma waveCharArg_def : waveCharArg = fun p ↦
    Real.exp (-p 0 / 2) * p 3 + Real.exp (p 0 / 2) * p 2 := funext fun _ ↦ by rw [waveCharArg]
@[simp] lemma waveCharArg_apply (p : Fin 4 → ℝ) :
    waveCharArg p = Real.exp (-p 0 / 2) * p 3 + Real.exp (p 0 / 2) * p 2 := by rw [waveCharArg]

/-- Integral representation $P(\Delta, \bar{y}, \bar{z}) =
\int_0^\Delta \mathrm{profile}(e^{-\delta/2}\bar{z} + e^{\delta/2}\bar{y}, \delta)\,d\delta$. -/
noncomputable def sepTransportIntegral (profile : (Fin 2 → ℝ) → ℝ) (qP : Fin 3 → ℝ) : ℝ :=
  ∫ δ in (0 : ℝ)..qP 0, profile (coord2 (Real.exp (-δ / 2) * qP 2 + Real.exp (δ / 2) * qP 1) δ)
lemma sepTransportIntegral_def (profile : (Fin 2 → ℝ) → ℝ) : sepTransportIntegral profile =
    fun qP ↦ ∫ δ in (0 : ℝ)..qP 0, profile (coord2 (Real.exp (-δ / 2) * qP 2 +
      Real.exp (δ / 2) * qP 1) δ) := funext fun _ ↦ by rw [sepTransportIntegral]
@[simp] lemma sepTransportIntegral_apply (profile : (Fin 2 → ℝ) → ℝ) (qP : Fin 3 → ℝ) :
    sepTransportIntegral profile qP = ∫ δ in (0 : ℝ)..qP 0, profile (coord2
      (Real.exp (-δ / 2) * qP 2 + Real.exp (δ / 2) * qP 1) δ) := by rw [sepTransportIntegral]

/-- FTC-1 derivative of `sepTransportIntegral profile` in $\Delta$ for continuous `profile`. -/
theorem hasDerivAt_sepTransportIntegral_delta {profile : (Fin 2 → ℝ) → ℝ}
    (hprof : Continuous profile) (qP : Fin 3 → ℝ) :
    HasDerivAt (fun t ↦ sepTransportIntegral profile (coord3 t (qP 1) (qP 2)))
      (profile (coord2 (Real.exp (-qP 0 / 2) * qP 2 + Real.exp (qP 0 / 2) * qP 1) (qP 0)))
      (qP 0) := by
  have hg : Continuous fun δ ↦ profile (coord2 (Real.exp (-δ / 2) * qP 2 + Real.exp (δ / 2) *
      qP 1) δ) := hprof.comp <| continuous_pi fun j ↦ by
    fin_cases j
    · exact ((Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul continuous_const).add
        ((Real.continuous_exp.comp (continuous_id.div_const 2)).mul continuous_const)
    · exact continuous_id
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (qP 0))
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-- Smoothness transfer: if `profile` is $C^n$, then `sepTransportIntegral profile` is $C^n$. -/
theorem contDiff_sepTransportIntegral {n : ℕ∞} {profile : (Fin 2 → ℝ) → ℝ}
    (hprof : ContDiff ℝ n profile) : ContDiff ℝ n (sepTransportIntegral profile) := by
  let F : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ p.1 0 * profile (coord2
    (Real.exp (-(p.1 0 * p.2) / 2) * p.1 2 + Real.exp (p.1 0 * p.2 / 2) * p.1 1) (p.1 0 * p.2))
  have hp (i : Fin 3) : ContDiff ℝ n (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 i) :=
    (contDiff_proj i).comp contDiff_fst
  have hδ := (hp 0).mul contDiff_snd
  have hF : ContDiff ℝ n F := (hp 0).mul (hprof.comp (contDiff_pi.mpr fun j ↦ by
    fin_cases j
    · exact (((hδ.neg.div_const 2).exp.mul (hp 2)).add ((hδ.div_const 2).exp.mul (hp 1)))
    · exact hδ))
  rw [show sepTransportIntegral profile = fun qP ↦ ∫ s in (0 : ℝ)..1, F (qP, s) from by
    ext qP; rw [sepTransportIntegral_apply]; simpa [F, intervalIntegral.integral_smul] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (fun δ ↦ profile
        (coord2 (Real.exp (-δ / 2) * qP 2 + Real.exp (δ / 2) * qP 1) δ)) (qP 0)).symm]
  exact hF.parametric_intervalIntegral

/-- $\Delta$-partial derivative of `sepTransportIntegral profile`. -/
theorem pderiv_zero_sepTransportIntegral {profile : (Fin 2 → ℝ) → ℝ}
    (hprof : ContDiff ℝ 1 profile) (qP : Fin 3 → ℝ) : pderiv 0 (sepTransportIntegral profile) qP =
      profile (coord2 (Real.exp (-qP 0 / 2) * qP 2 + Real.exp (qP 0 / 2) * qP 1) (qP 0)) :=
  pderiv_eq_of_upd ((contDiff_sepTransportIntegral hprof).differentiable one_ne_zero qP) (by
    simpa [Function.update_apply, coord3_zero, coord3_one, coord3_two] using
      hasDerivAt_sepTransportIntegral_delta hprof.continuous qP)

/-- Any $P_3$ with $P_{3,\Delta} = \mathrm{profile}(e^{-\Delta/2}\bar{z} + e^{\Delta/2}\bar{y},
\Delta)$ satisfies $L^-(P_\Delta) = 0$. -/
theorem lMinus_pderiv_zero_eq_zero {P3 : (Fin 3 → ℝ) → ℝ} {profile : (Fin 2 → ℝ) → ℝ}
    {W_P : Set (Fin 3 → ℝ)} (hWP : IsOpen W_P) {qP : Fin 3 → ℝ} (hqP : qP ∈ W_P)
    (hprof : DifferentiableAt ℝ profile
      (coord2 (Real.exp (-qP 0 / 2) * qP 2 + Real.exp (qP 0 / 2) * qP 1) (qP 0)))
    (hP : ∀ u ∈ W_P, pderiv 0 P3 u = profile (coord2 (Real.exp (-u 0 / 2) * u 2 +
      Real.exp (u 0 / 2) * u 1) (u 0))) : Real.exp (qP 0 / 2) * pderiv 2 (pderiv 0 P3) qP -
      Real.exp (-qP 0 / 2) * pderiv 1 (pderiv 0 P3) qP = 0 := by
  have hd0 := diffAt_proj qP 0; have hd1 := diffAt_proj qP 1; have hd2 := diffAt_proj qP 2
  have he1 := (diffAt_div_const hd0.fun_neg 2).exp; have he2 := (diffAt_div_const hd0 2).exp
  have harg (j : Fin 2) : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ coord2 (Real.exp (-u 0 / 2) *
      u 2 + Real.exp (u 0 / 2) * u 1) (u 0) j) qP := by
    fin_cases j <;> dsimp only <;> [exact (he1.fun_mul hd2).fun_add (he2.fun_mul hd1); exact hd0]
  have hstep (i : Fin 3) (hi0 : i ≠ 0) : pderiv i (pderiv 0 P3) qP = pderiv 0 profile (coord2
      (Real.exp (-qP 0 / 2) * qP 2 + Real.exp (qP 0 / 2) * qP 1) (qP 0)) * (if i = 1 then
      Real.exp (qP 0 / 2) else if i = 2 then Real.exp (-qP 0 / 2) else 0) := by
    rw [pderiv_congr_on hWP hP hqP i, pderiv_comp_two hprof harg i]
    simp only [coord2_zero, coord2_one, pderiv_proj, hi0.symm, ↓reduceIte, mul_zero, add_zero]
    rw [pderiv_add (he1.fun_mul hd2) (he2.fun_mul hd1) i, pderiv_mul he1 hd2 i, pderiv_mul he2 hd1
      i, pderiv_exp (diffAt_div_const hd0.fun_neg 2) i, pderiv_exp (diffAt_div_const hd0 2) i,
      pderiv_div_const 2 hd0.fun_neg i, pderiv_div_const 2 hd0 i, pderiv_neg, pderiv_proj]
    fin_cases i <;> simp at hi0 ⊢
  rw [hstep 1 (by decide), hstep 2 (by decide)]; simp; ring

private lemma pderiv_wave_sep {profile : (Fin 2 → ℝ) → ℝ} (hprof : ContDiff ℝ 2 profile)
    (qP : Fin 3 → ℝ) (j : Fin 3) (hj0 : j ≠ 0) (a b : ℝ → ℝ) (ha : Continuous a)
    (hb : Continuous b) (harg : ∀ t δ, Real.exp (-δ / 2) * Function.update qP j t 2 +
      Real.exp (δ / 2) * Function.update qP j t 1 = a δ + b δ * t) :
    pderiv j (sepTransportIntegral profile) qP = ∫ δ in (0 : ℝ)..qP 0, b δ * pderiv 0 profile
      (coord2 (Real.exp (-δ / 2) * qP 2 + Real.exp (δ / 2) * qP 1) δ) := by
  have hdp0 : Continuous (pderiv 0 profile) := continuousOn_univ.mp (contDiffOn_pderiv_of_open
    isOpen_univ (by convert hprof.contDiffOn using 2; norm_num : ContDiffOn ℝ ((1 : ℕ) + 1)
    profile Set.univ) 0).continuousOn
  have hFc (x : ℝ) : Continuous (fun δ ↦ profile (coord2 (a δ + b δ * x) δ)) :=
    hprof.continuous.comp <| continuous_pi fun k ↦ by
      fin_cases k
      · exact ha.add (hb.mul continuous_const)
      · exact continuous_id
  have hF'j : Continuous (fun p : ℝ × ℝ ↦ b p.2 * pderiv 0 profile (coord2 (a p.2 + b p.2 * p.1)
      p.2)) := (hb.comp continuous_snd).mul <| hdp0.comp <| continuous_pi fun k ↦ by
    fin_cases k
    · exact (ha.comp continuous_snd).add ((hb.comp continuous_snd).mul continuous_fst)
    · exact continuous_snd
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (qP j) 1).prod
    isCompact_uIcc).exists_bound_of_continuousOn hF'j.continuousOn
  have hd : HasDerivAt _ (∫ δ in (0 : ℝ)..qP 0, b δ * pderiv 0 profile (coord2 (a δ + b δ * qP j)
      δ)) (qP j) := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (qP j) one_pos) (Filter.Eventually.of_forall fun x ↦
      (hFc x).aestronglyMeasurable) ((hFc (qP j)).intervalIntegrable 0 (qP 0))
    (hF'j.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun δ hδ x hx ↦ hM (x, δ) ⟨Metric.ball_subset_closedBall hx,
      Set.uIoc_subset_uIcc hδ⟩) intervalIntegrable_const
    (Filter.Eventually.of_forall fun δ _ x _ ↦ by
      have hargd : HasDerivAt (fun t ↦ coord2 (a δ + b δ * t) δ)
          (b δ • Pi.single (0 : Fin 2) (1 : ℝ)) x := by
        refine hasDerivAt_pi.2 fun k ↦ ?_
        fin_cases k
        · simpa [Pi.single_apply] using
            ((hasDerivAt_id x).const_mul (b δ)).const_add (a δ)
        · simpa [Pi.single_apply] using hasDerivAt_const x δ
      simpa [pderiv_apply, Function.comp_def] using
        (hprof.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt x hargd)).2
  have harg0 δ : a δ + b δ * qP j = Real.exp (-δ / 2) * qP 2 + Real.exp (δ / 2) * qP 1 := by
    simpa only [Function.update_eq_self] using (harg (qP j) δ).symm
  refine pderiv_eq_of_upd ((contDiff_sepTransportIntegral (hprof.of_le
    (by norm_num))).differentiable one_ne_zero qP) ?_
  simpa only [sepTransportIntegral_apply, Function.update_of_ne hj0.symm, harg, harg0] using hd

/-- $\bar{y}$-partial derivative of `sepTransportIntegral profile`. -/
theorem pderiv_one_sepTransportIntegral {profile : (Fin 2 → ℝ) → ℝ}
    (hprof : ContDiff ℝ 2 profile) (qP : Fin 3 → ℝ) :
    pderiv 1 (sepTransportIntegral profile) qP = ∫ δ in (0 : ℝ)..qP 0, Real.exp (δ / 2) *
      pderiv 0 profile (coord2 (Real.exp (-δ / 2) * qP 2 + Real.exp (δ / 2) * qP 1) δ) :=
  pderiv_wave_sep hprof qP 1 (by decide) (fun δ ↦ Real.exp (-δ / 2) * qP 2)
    (fun δ ↦ Real.exp (δ / 2)) ((Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul
    continuous_const) (Real.continuous_exp.comp (continuous_id.div_const 2)) fun t δ ↦ by simp

/-- $\bar{z}$-partial derivative of `sepTransportIntegral profile`. -/
theorem pderiv_two_sepTransportIntegral {profile : (Fin 2 → ℝ) → ℝ}
    (hprof : ContDiff ℝ 2 profile) (qP : Fin 3 → ℝ) :
    pderiv 2 (sepTransportIntegral profile) qP = ∫ δ in (0 : ℝ)..qP 0, Real.exp (-δ / 2) *
      pderiv 0 profile (coord2 (Real.exp (-δ / 2) * qP 2 + Real.exp (δ / 2) * qP 1) δ) :=
  pderiv_wave_sep hprof qP 2 (by decide) (fun δ ↦ Real.exp (δ / 2) * qP 1)
    (fun δ ↦ Real.exp (-δ / 2)) ((Real.continuous_exp.comp (continuous_id.div_const 2)).mul
    continuous_const) (Real.continuous_exp.comp (continuous_id.neg.div_const 2))
    fun t δ ↦ by simp; ring

/-- `sepSumTheta (sepTransportIntegral profile) Q2` solves Eq. (19) for any $C^2$ data. -/
theorem isGR2At_sepSumTheta_sepTransportIntegral {profile : (Fin 2 → ℝ) → ℝ}
    {Q2 : (Fin 2 → ℝ) → ℝ} {W_Q : Set (Fin 2 → ℝ)} (hprof : ContDiff ℝ 2 profile)
    (hWQ : IsOpen W_Q) (hQ : ContDiffOn ℝ 2 Q2 W_Q) {p : Fin 4 → ℝ}
    (hpQ : coord2 (p 0) (p 1) ∈ W_Q) : IsGR2At (sepSumTheta (sepTransportIntegral profile) Q2) p :=
  isGR2At_sepSumTheta_of_lMinus isOpen_univ hWQ
    (contDiff_sepTransportIntegral (n := 2) hprof).contDiffOn hQ (Set.mem_univ _) hpQ
    (lMinus_pderiv_zero_eq_zero isOpen_univ (qP := coord3 (p 0) (p 2) (p 3)) (Set.mem_univ _)
      (hprof.differentiable (by norm_num) _)
      (fun u _ ↦ pderiv_zero_sepTransportIntegral (hprof.of_le (by norm_num)) u))

/-! ### Plebański verification and explicit 4D solution -/

section SepTransport
variable {v Δ : (Fin 4 → ℝ) → ℝ} {P3 : (Fin 3 → ℝ) → ℝ} {Q2 : (Fin 2 → ℝ) → ℝ}
variable {U : Set (Fin 4 → ℝ)} {W_P : Set (Fin 3 → ℝ)} {W_Q : Set (Fin 2 → ℝ)} {s sQ : ℝ}
private lemma sepTransport_bar_props {A : (Fin 4 → ℝ) → ℝ} (hU : IsOpen U)
    (hdΔ : ∀ x ∈ U, DifferentiableAt ℝ Δ x) (hdA : ∀ x ∈ U, DifferentiableAt ℝ A x)
    (hpos : ∀ u ∈ U, 0 < s * A u) (hvYBar : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u / 2) *
      Real.sqrt (s * A u)) (hvZBar : ∀ u ∈ U, pderivZBar v u = Real.exp (-Δ u / 2) *
      Real.sqrt (s * A u)) {x : Fin 4 → ℝ} (hx : x ∈ U) (i : Fin 4) :
    pderiv i (pderivYBar v) x = Real.exp (Δ x / 2) * ((1 / 2) * pderiv i Δ x * Real.sqrt (s * A x) +
      s * pderiv i A x / (2 * Real.sqrt (s * A x))) ∧
    pderiv i (pderivZBar v) x = Real.exp (-Δ x / 2) *
      (-(1 / 2) * pderiv i Δ x * Real.sqrt (s * A x) +
        s * pderiv i A x / (2 * Real.sqrt (s * A x))) := by
  have hΔ := hdΔ x hx; have hA := hdA x hx; have hBd := (hA.const_mul s).sqrt (hpos x hx).ne'
  refine ⟨?_, ?_⟩ <;> [rw [pderiv_congr_on hU hvYBar hx i, pderiv_mul (diffAt_div_const hΔ 2).exp
      hBd i, pderiv_exp (diffAt_div_const hΔ 2) i, pderiv_div_const 2 hΔ i];
    rw [pderiv_congr_on hU hvZBar hx i, pderiv_mul (diffAt_div_const hΔ.fun_neg 2).exp hBd i,
      pderiv_exp (diffAt_div_const hΔ.fun_neg 2) i, pderiv_div_const 2 hΔ.fun_neg i, pderiv_neg]]
    <;> rw [pderiv_sqrt (hA.const_mul s) (hpos x hx).ne' i, pderiv_const_mul s hA i] <;> ring
private lemma sepTransport_A_props (hU : IsOpen U) (hUsim : U ⊆ simDomain) (hWP : IsOpen W_P)
    (hWQ : IsOpen W_Q) (hΔ : ContDiffOn ℝ 1 Δ U) (hP : ContDiffOn ℝ 2 P3 W_P)
    (hQ : ContDiffOn ℝ 2 Q2 W_Q) (hmapP : ∀ u ∈ U, coord3 (Δ u) (u 2) (u 3) ∈ W_P)
    (hmapQ : ∀ u ∈ U, coord2 (Δ u) (Real.log (u 1 / u 0)) ∈ W_Q) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    let qP := coord3 (Δ x) (x 2) (x 3); let qQ := coord2 (Δ x) (Real.log (x 1 / x 0))
    let A : (Fin 4 → ℝ) → ℝ := fun u ↦ pderiv 0 P3 (coord3 (Δ u) (u 2) (u 3)) +
      pderiv 0 Q2 (coord2 (Δ u) (Real.log (u 1 / u 0)))
    DifferentiableAt ℝ A x ∧ ∀ i : Fin 4, pderiv i A x = (pderiv 0 (pderiv 0 P3) qP + pderiv 0
      (pderiv 0 Q2) qQ) * pderiv i Δ x + pderiv 1 (pderiv 0 P3) qP * (if (2 : Fin 4) = i then 1
      else 0) + pderiv 2 (pderiv 0 P3) qP * (if (3 : Fin 4) = i then 1 else 0) + pderiv 1
      (pderiv 0 Q2) qQ * (if i = 0 then -(x 0)⁻¹ else if i = 1 then (x 1)⁻¹ else 0) := by
  obtain ⟨hlog_d, hlog_pd⟩ := log_ratio_props (hUsim hx)
  have hdΔ := differentiableAt_of_contDiffOn_open hU le_rfl hΔ hx
  have hdP0 := da_pd hWP hP (hmapP x hx) 0; have hdQ0 := da_pd hWQ hQ (hmapQ x hx) 0
  have hqP := diffAt_c3 hdΔ (diffAt_proj x 2) (diffAt_proj x 3); have hqQ := diffAt_c2 hdΔ hlog_d
  have hAP := diffAt_comp hdP0 hqP; have hAQ := diffAt_comp hdQ0 hqQ
  refine ⟨hAP.fun_add hAQ, fun i ↦ ?_⟩
  rw [pderiv_add hAP hAQ i, pderiv_comp_three hdP0 hqP i, pderiv_comp_two hdQ0 hqQ i]
  simp only [coord3_zero, coord3_one, coord3_two, coord2_zero, coord2_one, pderiv_proj, hlog_pd i]
  ring
private lemma plebanskiDet_sepTransport_alg (E E' B s d0 d1 a0 a1 : ℝ) (hE : E * E' = 1)
    (hB : B ≠ 0) : E * (1 / 2 * d0 * B + s * a0 / (2 * B)) * (E' * (-(1 / 2) * d1 * B +
    s * a1 / (2 * B))) - E' * (-(1 / 2) * d0 * B + s * a0 / (2 * B)) * (E * (1 / 2 * d1 * B +
    s * a1 / (2 * B))) = s / 2 * (d0 * a1 - d1 * a0) := by
  rw [eq_inv_of_mul_eq_one_right hE]; field_simp [left_ne_zero_of_mul_eq_one hE]; ring

/-- Bar-integrability $v_{\bar{y},\bar{z}} = v_{\bar{z},\bar{y}}$ holds iff
$L^-(P_\Delta) = 0$ when $\Delta_{\bar{y}} = \Delta_{\bar{z}} = 0$. -/
theorem barIntegrability_sepTransport_iff (hU : IsOpen U) (hUsim : U ⊆ simDomain)
    (hWP : IsOpen W_P) (hWQ : IsOpen W_Q) (hΔ : ContDiffOn ℝ 1 Δ U) (hP : ContDiffOn ℝ 2 P3 W_P)
    (hQ : ContDiffOn ℝ 2 Q2 W_Q) (hs : s ≠ 0) (hmapP : ∀ u ∈ U, coord3 (Δ u) (u 2) (u 3) ∈ W_P)
    (hmapQ : ∀ u ∈ U, coord2 (Δ u) (Real.log (u 1 / u 0)) ∈ W_Q) (hpos : ∀ u ∈ U, 0 < s *
      (pderiv 0 P3 (coord3 (Δ u) (u 2) (u 3)) + pderiv 0 Q2 (coord2 (Δ u) (Real.log (u 1 / u 0)))))
    (hvYBar : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u / 2) * Real.sqrt (s * (pderiv 0 P3
      (coord3 (Δ u) (u 2) (u 3)) + pderiv 0 Q2 (coord2 (Δ u) (Real.log (u 1 / u 0))))))
    (hvZBar : ∀ u ∈ U, pderivZBar v u = Real.exp (-Δ u / 2) * Real.sqrt (s * (pderiv 0 P3
      (coord3 (Δ u) (u 2) (u 3)) + pderiv 0 Q2 (coord2 (Δ u) (Real.log (u 1 / u 0))))))
    {x : Fin 4 → ℝ} (hx : x ∈ U) (hΔy : pderivYBar Δ x = 0) (hΔz : pderivZBar Δ x = 0) :
    pderivZBar (pderivYBar v) x = pderivYBar (pderivZBar v) x ↔ Real.exp (Δ x / 2) * pderiv 2
      (pderiv 0 P3) (coord3 (Δ x) (x 2) (x 3)) - Real.exp (-Δ x / 2) * pderiv 1 (pderiv 0 P3)
      (coord3 (Δ x) (x 2) (x 3)) = 0 := by
  have hA u (hu : u ∈ U) := sepTransport_A_props hU hUsim hWP hWQ hΔ hP hQ hmapP hmapQ hu
  have hbar i := sepTransport_bar_props hU (fun u hu ↦ differentiableAt_of_contDiffOn_open hU
    le_rfl hΔ hu) (fun u hu ↦ (hA u hu).1) hpos hvYBar hvZBar hx i
  have hsub : pderivZBar (pderivYBar v) x - pderivYBar (pderivZBar v) x = s / (2 * Real.sqrt (s *
      (pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) + pderiv 0 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0))))))
      * (Real.exp (Δ x / 2) * pderiv 2 (pderiv 0 P3) (coord3 (Δ x) (x 2) (x 3)) -
      Real.exp (-Δ x / 2) * pderiv 1 (pderiv 0 P3) (coord3 (Δ x) (x 2) (x 3))) := by
    rw [pderivZBar_eq (pderivYBar v), pderivYBar_eq (pderivZBar v), (hbar 3).1, (hbar 2).2,
      (hA x hx).2 3, (hA x hx).2 2, show pderiv 3 Δ x = 0 by simpa [pderivZBar_eq] using hΔz,
      show pderiv 2 Δ x = 0 by simpa [pderivYBar_eq] using hΔy]; simp; ring
  rw [← sub_eq_zero (a := pderivZBar (pderivYBar v) x), hsub, mul_eq_zero_iff_left
    (div_ne_zero hs (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos x hx)).ne'))]

/-- Plebański determinant identity for the separable transport representation:
`plebanskiDet v x = -(s * sQ)` (`+1` for `s = -1, sQ = 1`; `-1` for `s = 1, sQ = 1`). -/
theorem plebanskiDet_sepTransport (hU : IsOpen U) (hUsim : U ⊆ simDomain) (hWP : IsOpen W_P)
    (hWQ : IsOpen W_Q) (hΔ : ContDiffOn ℝ 1 Δ U) (hP : ContDiffOn ℝ 2 P3 W_P)
    (hQ : ContDiffOn ℝ 2 Q2 W_Q) (hsQ : sQ ^ 2 = 1) (hmapP : ∀ u ∈ U, coord3 (Δ u) (u 2) (u 3) ∈
      W_P) (hmapQ : ∀ u ∈ U, coord2 (Δ u) (Real.log (u 1 / u 0)) ∈ W_Q) (hpos : ∀ u ∈ U, 0 < s *
      (pderiv 0 P3 (coord3 (Δ u) (u 2) (u 3)) + pderiv 0 Q2 (coord2 (Δ u) (Real.log (u 1 / u 0)))))
    (hvYBar : ∀ u ∈ U, pderivYBar v u = Real.exp (Δ u / 2) * Real.sqrt (s * (pderiv 0 P3
      (coord3 (Δ u) (u 2) (u 3)) + pderiv 0 Q2 (coord2 (Δ u) (Real.log (u 1 / u 0))))))
    (hvZBar : ∀ u ∈ U, pderivZBar v u = Real.exp (-Δ u / 2) * Real.sqrt (s * (pderiv 0 P3
      (coord3 (Δ u) (u 2) (u 3)) + pderiv 0 Q2 (coord2 (Δ u) (Real.log (u 1 / u 0))))))
    (hQD : ∀ u ∈ U, u 0 * u 1 = -sQ * pderiv 1 Q2 (coord2 (Δ u) (Real.log (u 1 / u 0))))
    {x : Fin 4 → ℝ} (hx : x ∈ U) : plebanskiDet v x = -(s * sQ) := by
  let qQ := coord2 (Δ x) (Real.log (x 1 / x 0))
  have hA u (hu : u ∈ U) := sepTransport_A_props hU hUsim hWP hWQ hΔ hP hQ hmapP hmapQ hu
  have hbar i := sepTransport_bar_props hU (fun u hu ↦ differentiableAt_of_contDiffOn_open hU
    le_rfl hΔ hu) (fun u hu ↦ (hA u hu).1) hpos hvYBar hvZBar hx i
  have hxsim := hUsim hx; obtain ⟨hlog_d, hlog_pd⟩ := log_ratio_props hxsim
  have hqd (i : Fin 4) : pderiv i (fun y ↦ y 0 * y 1) x = pderiv i (fun y ↦ -sQ * pderiv 1 Q2
      (coord2 (Δ y) (Real.log (y 1 / y 0)))) x := pderiv_congr_on hU hQD hx i
  simp only [pderiv_mul (diffAt_proj x 0) (diffAt_proj x 1), pderiv_proj, pderiv_const_mul (-sQ)
    (diffAt_comp (da_pd hWQ hQ (hmapQ x hx) 1) (diffAt_c2 (differentiableAt_of_contDiffOn_open hU
      le_rfl hΔ hx) hlog_d)), pderiv_comp_two (da_pd hWQ hQ (hmapQ x hx) 1)
    (diffAt_c2 (differentiableAt_of_contDiffOn_open hU le_rfl hΔ hx) hlog_d), coord2_zero,
    coord2_one, hlog_pd] at hqd
  have hqd0 := hqd 0; have hqd1 := hqd 1
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add,
    one_mul] at hqd0 hqd1
  have hm0 := mul_inv_cancel₀ hxsim.1.ne'; have hm1 := mul_inv_cancel₀ hxsim.2.ne'
  have heuler : -sQ * pderiv 0 (pderiv 1 Q2) qQ * (x 0 * pderiv 0 Δ x + x 1 * pderiv 1 Δ x) =
      2 * x 0 * x 1 := by
    linear_combination -x 0 * hqd0 - x 1 * hqd1 - sQ * pderiv 1 (pderiv 1 Q2) qQ * (hm0 - hm1)
  have hA0 := (hA x hx).2 0; have hA1 := (hA x hx).2 1
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero] at hA0 hA1
  simp only [plebanskiDet_def, pderivY_eq, pderivZ_eq, (hbar 0).1, (hbar 1).2, (hbar 1).1,
    (hbar 0).2]
  rw [plebanskiDet_sepTransport_alg _ _ _ s _ _ _ _ (by rw [← Real.exp_add]; ring_nf; simp)
    (Real.sqrt_pos.mpr (hpos x hx)).ne', hA0, hA1, pderiv_comm_on hWQ hQ (hmapQ x hx) 1 0]
  field_simp [hxsim.1.ne', hxsim.2.ne']
  have h1 : sQ ^ 2 * (s * pderiv 0 (pderiv 1 Q2) qQ * (x 0 * pderiv 0 Δ x + x 1 * pderiv 1 Δ x)) =
      -(2 * x 0 * x 1 * (s * sQ)) := by linear_combination -(s * sQ) * heuler
  rw [hsQ, one_mul] at h1; linear_combination h1
end SepTransport

/-- Open domain for the explicit closed-form 4D separable transport solution. -/
def sepTransportDomain : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ | x ∈ simDomain ∧ 0 < Real.exp
  (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 + Real.log (x 1 / x 0)}
lemma sepTransportDomain_def : sepTransportDomain = {x : Fin 4 → ℝ | x ∈ simDomain ∧ 0 < Real.exp
    (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 + Real.log (x 1 / x 0)} :=
  by rw [sepTransportDomain]
lemma mem_sepTransportDomain_iff (x : Fin 4 → ℝ) : x ∈ sepTransportDomain ↔ x ∈ simDomain ∧
    0 < Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 +
      Real.log (x 1 / x 0) := by rw [sepTransportDomain]; rfl
private lemma contDiffOn_sepExBase : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦
    Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 +
      Real.log (x 1 / x 0)) simDomain := by
  have hpi (i : Fin 4) : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x i) simDomain :=
    (contDiff_proj i).contDiffOn
  exact ((((hpi 0).mul (hpi 1)).neg.div_const 2).exp.mul (hpi 3)).add
    ((((hpi 0).mul (hpi 1)).div_const 2).exp.mul (hpi 2)) |>.add
    (((hpi 1).div (hpi 0) fun _ hx ↦ hx.1.ne').log fun _ hx ↦ (div_pos hx.2 hx.1).ne')

/-- `sepTransportDomain` is open in $\mathbb{R}^4$. -/
lemma isOpen_sepTransportDomain : IsOpen sepTransportDomain := by
  rw [sepTransportDomain_def]
  exact contDiffOn_sepExBase.continuousOn.isOpen_inter_preimage isOpen_simDomain isOpen_Ioi
/-- `sepTransportDomain` is nonempty (witnessed by `(1, 1, 1, 0)`). -/
lemma sepTransportDomain_nonempty : sepTransportDomain.Nonempty := by
  refine ⟨vec4 1 1 1 0, ?_⟩; rw [mem_sepTransportDomain_iff, mem_simDomain_iff]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three, one_pos, true_and, mul_zero, zero_add,
    div_self one_ne_zero, Real.log_one, add_zero, mul_one]; exact Real.exp_pos _

/-- Explicit closed-form $C^\infty$ 4D solution of the Plebański equation:
$v(y, z, \bar{y}, \bar{z}) = \frac{2}{3} (e^{-yz/2}\bar{z} + e^{yz/2}\bar{y} + \ln(z/y))^{3/2}$. -/
noncomputable def sepTransportExample (x : Fin 4 → ℝ) : ℝ :=
  (2 / 3 : ℝ) * (Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 +
    Real.log (x 1 / x 0)) ^ ((3 : ℝ) / 2)
lemma sepTransportExample_def : sepTransportExample = fun x ↦ (2 / 3 : ℝ) * (Real.exp
    (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 + Real.log (x 1 / x 0)) ^
    ((3 : ℝ) / 2) := funext fun _ ↦ by rw [sepTransportExample]
@[simp] lemma sepTransportExample_apply (x : Fin 4 → ℝ) : sepTransportExample x = (2 / 3 : ℝ) *
    (Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 +
      Real.log (x 1 / x 0)) ^ ((3 : ℝ) / 2) := by rw [sepTransportExample]

/-- `sepTransportExample` is $C^\infty$ on `sepTransportDomain`. -/
theorem contDiffOn_sepTransportExample : ContDiffOn ℝ ∞ sepTransportExample sepTransportDomain := by
  let w : (Fin 4 → ℝ) → ℝ := fun x ↦
    Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 + Real.log (x 1 / x 0)
  rw [sepTransportExample_def]
  exact contDiffOn_const.mul fun x hx ↦ by
    simpa only [Function.comp_def, id_eq] using ((Real.contDiffAt_rpow_of_ne (w x, (3 : ℝ) / 2)
      ((mem_sepTransportDomain_iff x).mp hx).2.ne' (n := ∞)).fun_comp (w x)
      (contDiffAt_id.prodMk contDiffAt_const)).comp_contDiffWithinAt x
      (contDiffOn_sepExBase.mono (fun _ hu ↦ ((mem_sepTransportDomain_iff _).mp hu).1) x hx)

/-- `sepTransportExample` is a genuine 4D Plebański solution on `sepTransportDomain`. -/
theorem isPlebanskiSolOn_sepTransportExample :
    IsPlebanskiSolOn sepTransportExample sepTransportDomain := by
  let w : (Fin 4 → ℝ) → ℝ := fun y ↦
    Real.exp (-(y 0 * y 1) / 2) * y 3 + Real.exp (y 0 * y 1 / 2) * y 2 + Real.log (y 1 / y 0)
  let P3 := sepTransportIntegral (fun q : Fin 2 → ℝ ↦ q 0); let Q2 : (Fin 2 → ℝ) → ℝ := fun q ↦
    q 0 * q 1
  have hP0 u : pderiv 0 P3 u = Real.exp (-u 0 / 2) * u 2 + Real.exp (u 0 / 2) * u 1 :=
    pderiv_zero_sepTransportIntegral (contDiff_proj 0) u
  have hQ0 q : pderiv 0 Q2 q = q 1 := by
    rw [show Q2 = fun y ↦ y 0 * y 1 from rfl, pderiv_mul (diffAt_proj q 0) (diffAt_proj q 1) 0]
    simp [pderiv_proj]
  have hQ1 q : pderiv 1 Q2 q = q 0 := by
    rw [show Q2 = fun y ↦ y 0 * y 1 from rfl, pderiv_mul (diffAt_proj q 0) (diffAt_proj q 1) 1]
    simp [pderiv_proj]
  have hdw u (hu : u ∈ sepTransportDomain) := da2 isOpen_sepTransportDomain
    ((contDiffOn_sepExBase.mono fun _ h ↦ ((mem_sepTransportDomain_iff _).mp h).1).of_le
      (by norm_num)) hu
  have hpd u (hu : u ∈ sepTransportDomain) (i : Fin 4) (c : ℝ)
      (hpi : HasDerivAt (fun t ↦ w (Function.update u i t)) c (u i)) :
      pderiv i sepTransportExample u = c * Real.sqrt (w u) := by
    have hpow : DifferentiableAt ℝ (fun y ↦ w y ^ ((3 : ℝ) / 2)) u := by
      simpa only [Function.comp_def] using ((Real.hasDerivAt_rpow_const (Or.inl
        ((mem_sepTransportDomain_iff u).mp hu).2.ne')).comp_hasFDerivAt u
        (hdw u hu).hasFDerivAt).differentiableAt
    rw [sepTransportExample_def, pderiv_const_mul (2 / 3 : ℝ) hpow i, pderiv_rpow_const ((3 : ℝ) /
      2) (hdw u hu) ((mem_sepTransportDomain_iff u).mp hu).2 i, pderiv_eq_of_upd (hdw u hu) hpi,
      Real.sqrt_eq_rpow]; norm_num; dsimp [w]; ring
  have hpos : ∀ u ∈ sepTransportDomain, 0 < 1 * (pderiv 0 P3 (coord3 (u 0 * u 1) (u 2) (u 3)) +
      pderiv 0 Q2 (coord2 (u 0 * u 1) (Real.log (u 1 / u 0)))) := fun u hu ↦ by
    simpa [hP0, hQ0] using ((mem_sepTransportDomain_iff u).mp hu).2
  have hvYBar : ∀ u ∈ sepTransportDomain, pderivYBar sepTransportExample u = Real.exp (u 0 * u 1 /
      2) * Real.sqrt (1 * (pderiv 0 P3 (coord3 (u 0 * u 1) (u 2) (u 3)) + pderiv 0 Q2 (coord2
      (u 0 * u 1) (Real.log (u 1 / u 0))))) := fun u hu ↦ by
    rw [pderivYBar_eq, hP0, hQ0, one_mul]
    refine hpd u hu 2 _ ?_
    simpa [w, Function.update_apply] using (((hasDerivAt_id (u 2)).const_mul
      (Real.exp (u 0 * u 1 / 2))).const_add (Real.exp (-(u 0 * u 1) / 2) * u 3)).add_const
      (Real.log (u 1 / u 0))
  have hvZBar : ∀ u ∈ sepTransportDomain, pderivZBar sepTransportExample u = Real.exp (-(u 0 *
      u 1) / 2) * Real.sqrt (1 * (pderiv 0 P3 (coord3 (u 0 * u 1) (u 2) (u 3)) + pderiv 0 Q2
      (coord2 (u 0 * u 1) (Real.log (u 1 / u 0))))) := fun u hu ↦ by
    rw [pderivZBar_eq, hP0, hQ0, one_mul]
    refine hpd u hu 3 _ ?_
    simpa [w, Function.update_apply] using (((hasDerivAt_id (u 3)).const_mul
      (Real.exp (-(u 0 * u 1) / 2))).add_const (Real.exp (u 0 * u 1 / 2) * u 2)).add_const
      (Real.log (u 1 / u 0))
  have hQD : ∀ u ∈ sepTransportDomain, u 0 * u 1 = -(-1 : ℝ) * pderiv 1 Q2 (coord2 (u 0 * u 1)
      (Real.log (u 1 / u 0))) := fun u _ ↦ by simp [hQ1]
  intro x hx
  simpa using plebanskiDet_sepTransport (v := sepTransportExample) (Δ := fun u ↦ u 0 * u 1)
    (P3 := P3) (Q2 := Q2) (s := 1) (sQ := -1) isOpen_sepTransportDomain
    (fun _ hu ↦ ((mem_sepTransportDomain_iff _).mp hu).1) isOpen_univ isOpen_univ
    ((contDiff_proj 0).mul (contDiff_proj 1)).contDiffOn (contDiff_sepTransportIntegral
    (contDiff_proj 0)).contDiffOn ((contDiff_proj 0).mul (contDiff_proj 1)).contDiffOn (by norm_num)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) hpos hvYBar hvZBar hQD hx

end Papers.arxiv_0903_4440
