module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Kudryashov, V. I. Reshetnyak,
   "Improved variational approach for the Cornell potential", arXiv:0911.4256 (v1),
   https://arxiv.org/abs/0911.4256v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0911_4256.Discrepancy

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Coulomb Specialization at `b = 1`

Formalizes the exact Coulomb specialization stated after Equation (4) of `arXiv:0911.4256v1`:
when `b = 1`, `trialCore l n 1 x = x ^ (l + 1) * exp (-x) * L_n^{(2l + 1)}(2 x)` satisfies the
hydrogenic radial differential identity, `coreL2NormSq l n 1` and `coreKineticInt l n 1` both
equal `(n + l + 1) * coreInvMoment l n 1` via the generalized Laguerre three-term recurrence and
Gamma-weight orthogonality, hence `u₂(1) = 1 / (2 (n + l + 1))`. Consequently, the Coulomb
virial parameter `a = k * u₂(1) = k / (2 (n + l + 1))` yields an exact unit-normalized
eigenfunction of `coulombSchrodingerOp l k` on `(0, ∞)` with eigenvalue
`E = -k² / (4 (n + l + 1)²)` and vanishing Coulomb discrepancy.

## Main declarations

* `trialCore_b_one`, `coreKineticOp_trialCore_one`, `coulombSchrodingerOp_trialWave_one`,
  `coulombSchrodingerOp_trialWave_exact`: exact Laguerre ODE Coulomb eigenfunction identities.
* `coreInvMoment_one_eq_mul_integral`, `coreL2NormSq_one_eq_mul_coreInvMoment`,
  `coreKineticInt_one_eq_mul_coreInvMoment`, `coreKineticInt_one_eq_coreL2NormSq`, `u2_one`:
  exact Laguerre moment ratios at `b = 1`.
* `coulomb_virial_eq_zero_iff`, `coulomb_b_one_exact_eigenfunction`, `coulomb_ground_witness`:
  Coulomb virial matching, exact bound-state theorem, and `(k = 1, l = 0, n = 0)` witness.

## Source correspondence

* `main.tex` (`arXiv:0911.4256v1`):
  - Line 71 ("reproduce the exact results for the Coulomb potential if we choose `b = 1`"):
    `coreKineticOp_trialCore_one`, `u2_one`, `coulomb_b_one_exact_eigenfunction`.
-/

public section

noncomputable section

namespace Papers.arxiv_0911_4256

open MeasureTheory Polynomial Set

/-! ### Exact Laguerre differential equation reduction at `b = 1` -/

section CoulombEigenfunction

/-- Closed-form expression for `trialCore l n 1` without fractional powers:
`trialCore l n 1 x = x ^ (l + 1) * exp (-x) * L_n^{(2l + 1)}(2 x)`. -/
theorem trialCore_b_one (l n : ℕ) (x : ℝ) :
    trialCore l n 1 x =
      x ^ (l + 1) * Real.exp (-x) *
        (genLaguerre ℝ (2 * (l : ℝ) + 1) n).eval (2 * x) := by
  rw [trialCore_def, Real.rpow_one, div_one]

/-- Exact differential identity for `coreKineticOp l (trialCore l n 1)` on `(0, ∞)`:
`(-d²/dx² + l(l+1)/x²) G_{l,n}(1, x) = (2(n + l + 1) / x - 1) G_{l,n}(1, x)`. -/
theorem coreKineticOp_trialCore_one (l n : ℕ) {x : ℝ} (hx : 0 < x) :
    coreKineticOp l (trialCore l n 1) x =
      (2 * ((n : ℝ) + l + 1) / x - 1) * trialCore l n 1 x := by
  set P := genLaguerre ℝ (2 * (l : ℝ) + 1) n
  have hG : trialCore l n 1 =
      fun t : ℝ ↦ (t ^ (l + 1) * Real.exp (-t)) * P.eval (2 * t) := by
    funext t
    rw [trialCore_b_one]
  let w : ℝ → ℝ := fun t ↦ t ^ l * Real.exp (-t)
  let Q : ℝ → ℝ := fun t ↦ ((l : ℝ) + 1 - t) * P.eval (2 * t) + 2 * t * P.derivative.eval (2 * t)
  have hd_inner : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ (l + 1) * Real.exp (-s) * P.eval (2 * s))
      (w t * Q t) t := by
    intro t
    have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * t ^ l) t := by
      simpa using hasDerivAt_pow (l + 1) t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hpre : HasDerivAt (fun s : ℝ ↦ s ^ (l + 1) * Real.exp (-s))
        ((((l : ℝ) + 1) * t ^ l - t ^ (l + 1)) * Real.exp (-t)) t := by
      refine (hp1.mul hexp).congr_deriv ?_
      push_cast
      ring
    have hP : HasDerivAt (fun s : ℝ ↦ P.eval (2 * s)) (2 * P.derivative.eval (2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      simpa [mul_comm, Function.comp_def] using HasDerivAt.comp t (P.hasDerivAt (2 * t)) hlin
    refine (hpre.mul hP).congr_deriv ?_
    simp only [w, Q]
    rw [pow_succ t l]
    ring
  have hd1 : deriv (trialCore l n 1) = fun t : ℝ ↦ w t * Q t := by
    rw [hG]
    funext t
    exact (hd_inner t).deriv
  have hw_deriv : HasDerivAt w (((l : ℝ) * x ^ (l - 1) - x ^ l) * Real.exp (-x)) x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ l) ((l : ℝ) * x ^ (l - 1)) x :=
      hasDerivAt_pow l x
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    refine (hpow.mul hexp).congr_deriv ?_
    ring
  have hQ_deriv : HasDerivAt Q
      (-P.eval (2 * x) + 2 * ((l : ℝ) + 2 - x) * P.derivative.eval (2 * x) +
        4 * x * P.derivative.derivative.eval (2 * x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hP0 : HasDerivAt (fun t : ℝ ↦ P.eval (2 * t)) (2 * P.derivative.eval (2 * x)) x := by
      simpa [mul_comm, Function.comp_def] using HasDerivAt.comp x (P.hasDerivAt (2 * x)) hlin
    have hP1 : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (2 * t))
        (2 * P.derivative.derivative.eval (2 * x)) x := by
      simpa [mul_comm, Function.comp_def] using
        HasDerivAt.comp x (P.derivative.hasDerivAt (2 * x)) hlin
    have hA : HasDerivAt (fun t : ℝ ↦ (l : ℝ) + 1 - t) (-1) x :=
      ((hasDerivAt_const x ((l : ℝ) + 1)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hB : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := hlin
    refine ((hA.mul hP0).add (hB.mul hP1)).congr_deriv ?_
    ring
  have hd2 : deriv (deriv (trialCore l n 1)) x =
      (((l : ℝ) * x ^ (l - 1) - x ^ l) * Real.exp (-x)) * Q x +
        w x * (-P.eval (2 * x) + 2 * ((l : ℝ) + 2 - x) * P.derivative.eval (2 * x) +
          4 * x * P.derivative.derivative.eval (2 * x)) := by
    rw [hd1]
    exact (hw_deriv.mul hQ_deriv).deriv
  have hx0 : x ≠ 0 := hx.ne'
  have hl1 : (l : ℝ) * x ^ (l - 1) = (l : ℝ) * x ^ l / x := by
    cases l with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ x m]
      field_simp [hx0]
  have hode := congrArg (eval (2 * x)) (genLaguerre_ode ℝ (2 * (l : ℝ) + 1) n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at hode
  have h4x : 4 * x * P.derivative.derivative.eval (2 * x) =
      -2 * ((2 * (l : ℝ) + 2 - 2 * x) * P.derivative.eval (2 * x) +
        (n : ℝ) * P.eval (2 * x)) := by
    linarith
  set p0 : ℝ := P.eval (2 * x)
  set p1 : ℝ := P.derivative.eval (2 * x)
  rw [coreKineticOp_apply, hd2, trialCore_b_one, hl1, pow_succ x l,
    show -P.eval (2 * x) + 2 * ((l : ℝ) + 2 - x) * P.derivative.eval (2 * x) +
        4 * x * P.derivative.derivative.eval (2 * x) =
      -p0 + 2 * ((l : ℝ) + 2 - x) * p1 +
        (-2 * ((2 * (l : ℝ) + 2 - 2 * x) * p1 + (n : ℝ) * p0)) by
      simpa only [p0, p1] using congrArg (-p0 + 2 * ((l : ℝ) + 2 - x) * p1 + ·) h4x]
  change -((((l : ℝ) * x ^ l / x - x ^ l) * Real.exp (-x)) *
      (((l : ℝ) + 1 - x) * p0 + 2 * x * p1) +
      x ^ l * Real.exp (-x) * (-p0 + 2 * ((l : ℝ) + 2 - x) * p1 +
        (-2 * ((2 * (l : ℝ) + 2 - 2 * x) * p1 + (n : ℝ) * p0)))) +
      (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * (x ^ l * x * Real.exp (-x) * p0) =
      (2 * ((n : ℝ) + l + 1) / x - 1) * (x ^ l * x * Real.exp (-x) * p0)
  field_simp [hx0]
  ring

/-- Action of `coulombSchrodingerOp l k` on `trialWave l n a 1` for arbitrary `a > 0`, `r > 0`. -/
theorem coulombSchrodingerOp_trialWave_one (l n : ℕ) (k : ℝ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    coulombSchrodingerOp l k (trialWave l n a 1) r =
      ((2 * ((n : ℝ) + l + 1) * a - k) / r - a ^ 2) * trialWave l n a 1 r := by
  have hkin := coreKineticOp_trialWave (l := l) (n := n) (b := 1) ha hr
  rw [coreKineticOp_trialCore_one l n (mul_pos ha hr)] at hkin
  have hcon : coreKineticOp l (trialWave l n a 1) r =
      (2 * ((n : ℝ) + l + 1) * a / r - a ^ 2) * trialWave l n a 1 r := by
    rw [hkin, trialWave_def]
    have ha0 : a ≠ 0 := ha.ne'
    have hr0 : r ≠ 0 := hr.ne'
    field_simp [ha0, hr0]
  rw [coulombSchrodingerOp_apply]
  have heq : -deriv (deriv (trialWave l n a 1)) r +
      ((l : ℝ) * ((l : ℝ) + 1) / r ^ 2 + -k / r) * trialWave l n a 1 r =
      coreKineticOp l (trialWave l n a 1) r + (-k / r) * trialWave l n a 1 r := by
    rw [coreKineticOp_apply]
    ring
  rw [heq, hcon]
  ring

/-- Exact hydrogenic eigenvalue equation at `a = k / (2 * (n + l + 1))` and `b = 1` on `(0, ∞)`. -/
theorem coulombSchrodingerOp_trialWave_exact (l n : ℕ) {k r : ℝ}
    (hk : 0 < k) (hr : 0 < r) :
    coulombSchrodingerOp l k (trialWave l n (k / (2 * ((n : ℝ) + l + 1))) 1) r =
      -(k / (2 * ((n : ℝ) + l + 1))) ^ 2 *
        trialWave l n (k / (2 * ((n : ℝ) + l + 1))) 1 r := by
  have hden : 0 < 2 * ((n : ℝ) + l + 1) := by positivity
  have ha : 0 < k / (2 * ((n : ℝ) + l + 1)) := div_pos hk hden
  rw [coulombSchrodingerOp_trialWave_one l n k ha hr]
  have hcancel : 2 * ((n : ℝ) + l + 1) * (k / (2 * ((n : ℝ) + l + 1))) - k = 0 := by
    field_simp [hden.ne']
    ring
  rw [hcancel, zero_div, zero_sub]

end CoulombEigenfunction

/-! ### Exact `b = 1` Laguerre moment ratios and `u₂(1) = 1 / (2 (n + l + 1))` -/

section CoulombMoments

private lemma laguerre_param_pos (l : ℕ) : (-1 : ℝ) < 2 * (l : ℝ) + 1 := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  linarith

/-- Expresses `coreInvMoment l n 1` in terms of the canonical Laguerre orthogonality integral
on `(0, ∞)`. -/
theorem coreInvMoment_one_eq_mul_integral (l n : ℕ) :
    coreInvMoment l n 1 =
      (1 / (2 : ℝ) ^ (2 * l + 2)) *
        ∫ y in Ioi (0 : ℝ),
          (genLaguerre ℝ (2 * (l : ℝ) + 1) n).eval y *
            (genLaguerre ℝ (2 * (l : ℝ) + 1) n).eval y *
            (y ^ (2 * (l : ℝ) + 1) * Real.exp (-y)) := by
  set α : ℝ := 2 * (l : ℝ) + 1
  set P := genLaguerre ℝ α n
  let f : ℝ → ℝ := fun y ↦ P.eval y * P.eval y * (y ^ α * Real.exp (-y))
  have hcongr : Set.EqOn (fun x : ℝ ↦ trialCore l n 1 x ^ 2 * x⁻¹)
      (fun x : ℝ ↦ (1 / (2 : ℝ) ^ (2 * l + 1)) * f (2 * x)) (Ioi 0) := by
    intro x hx
    have hxpos : 0 < x := hx
    have hx0 : x ≠ 0 := hxpos.ne'
    have hα : α = ((2 * l + 1 : ℕ) : ℝ) := by
      simp only [α]
      push_cast
      ring
    have hrpow : (2 * x) ^ α = (2 : ℝ) ^ (2 * l + 1) * x ^ (2 * l + 1) := by
      rw [hα, Real.rpow_natCast, mul_pow]
    have hexp : Real.exp (-x) ^ 2 = Real.exp (-(2 * x)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hpow : (x ^ (l + 1)) ^ 2 * x⁻¹ = x ^ (2 * l + 1) := by
      rw [← pow_mul, show (l + 1) * 2 = (2 * l + 1) + 1 by omega, pow_succ]
      field_simp [hx0]
    dsimp only [f]
    rw [trialCore_b_one, mul_pow, mul_pow, hexp, hrpow]
    rw [← hpow]
    field_simp
    ring
  rw [coreInvMoment_def, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi f 0 two_pos, mul_zero, smul_eq_mul]
  ring

/-- Exact ratio `coreL2NormSq l n 1 = (n + l + 1) * coreInvMoment l n 1` via the Laguerre
three-term recurrence and Gamma-weight orthogonality. -/
theorem coreL2NormSq_one_eq_mul_coreInvMoment (l n : ℕ) :
    coreL2NormSq l n 1 = ((n : ℝ) + l + 1) * coreInvMoment l n 1 := by
  set α : ℝ := 2 * (l : ℝ) + 1
  set P := genLaguerre ℝ α n
  have hα : -1 < α := laguerre_param_pos l
  let f : ℝ → ℝ := fun y ↦ P.eval y * P.eval y * (y ^ α * Real.exp (-y))
  let g : ℝ → ℝ := fun y ↦ y * P.eval y * P.eval y * (y ^ α * Real.exp (-y))
  have hcongr : Set.EqOn (fun x : ℝ ↦ trialCore l n 1 x ^ 2)
      (fun x : ℝ ↦ (1 / (2 : ℝ) ^ (2 * l + 2)) * g (2 * x)) (Ioi 0) := by
    intro x _
    have hαnat : α = ((2 * l + 1 : ℕ) : ℝ) := by
      simp only [α]
      push_cast
      ring
    have hrpow : (2 * x) ^ α = (2 : ℝ) ^ (2 * l + 1) * x ^ (2 * l + 1) := by
      rw [hαnat, Real.rpow_natCast, mul_pow]
    have hexp : Real.exp (-x) ^ 2 = Real.exp (-(2 * x)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hpow : (x ^ (l + 1)) ^ 2 = x * x ^ (2 * l + 1) := by
      rw [← pow_mul, show (l + 1) * 2 = (2 * l + 1) + 1 by omega, pow_succ']
    dsimp only [g]
    rw [trialCore_b_one, mul_pow, mul_pow, hexp, hrpow, hpow]
    field_simp
    ring
  have hg_int : ∫ y in Ioi (0 : ℝ), g y =
      2 * ((n : ℝ) + l + 1) * ∫ y in Ioi (0 : ℝ), f y := by
    have hI0 : IntegrableOn f (Ioi 0) := by
      simpa only [f, eval_mul] using integrableOn_poly_mul_laguerreWeight hα (P * P)
    cases n with
    | zero =>
      have hI1 : IntegrableOn
          (fun y : ℝ ↦ (genLaguerre ℝ α 1).eval y * P.eval y * (y ^ α * Real.exp (-y)))
          (Ioi 0) := by
        simpa only [eval_mul] using
          integrableOn_poly_mul_laguerreWeight hα (genLaguerre ℝ α 1 * P)
      have hcongr_g : Set.EqOn g
          (fun y : ℝ ↦
            2 * ((l : ℝ) + 1) * f y +
              (-(1 : ℝ)) *
                ((genLaguerre ℝ α 1).eval y * P.eval y * (y ^ α * Real.exp (-y))))
          (Ioi 0) := by
        intro y _
        have hev := congrArg (eval y) (genLaguerre_one ℝ α)
        simp only [eval_sub, eval_C, eval_X] at hev
        have hP0 : P.eval y = 1 := by
          simp only [P, genLaguerre_zero, eval_one]
        dsimp only [g, f, α] at hev ⊢
        rw [hev, hP0]
        ring
      have hadd := integral_add (hI0.const_mul (2 * ((l : ℝ) + 1))) (hI1.const_mul (-1))
      have hz1 : ∫ y in Ioi (0 : ℝ),
          (genLaguerre ℝ α 1).eval y * P.eval y * (y ^ α * Real.exp (-y)) = 0 :=
        integral_genLaguerre_mul_eq_zero hα (by omega : 1 ≠ 0)
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_g, hadd,
        integral_const_mul, integral_const_mul, hz1]
      simp only [Nat.cast_zero, zero_add]
      ring
    | succ m =>
      have hI1 : IntegrableOn
          (fun y : ℝ ↦ (genLaguerre ℝ α (m + 2)).eval y * P.eval y * (y ^ α * Real.exp (-y)))
          (Ioi 0) := by
        simpa only [eval_mul] using
          integrableOn_poly_mul_laguerreWeight hα (genLaguerre ℝ α (m + 2) * P)
      have hI2 : IntegrableOn
          (fun y : ℝ ↦ (genLaguerre ℝ α m).eval y * P.eval y * (y ^ α * Real.exp (-y)))
          (Ioi 0) := by
        simpa only [eval_mul] using
          integrableOn_poly_mul_laguerreWeight hα (genLaguerre ℝ α m * P)
      have hcongr_g : Set.EqOn g
          (fun y : ℝ ↦
            (2 * ((m : ℝ) + l + 2) * f y +
              (-((m : ℝ) + 2)) *
                ((genLaguerre ℝ α (m + 2)).eval y * P.eval y * (y ^ α * Real.exp (-y)))) +
              (-((m : ℝ) + α + 1)) *
                ((genLaguerre ℝ α m).eval y * P.eval y * (y ^ α * Real.exp (-y))))
          (Ioi 0) := by
        intro y _
        have hev := congrArg (eval y) (genLaguerre_mul_add_two ℝ α m)
        simp only [eval_sub, eval_mul, eval_C, eval_X] at hev
        have hyP : y * P.eval y =
            2 * ((m : ℝ) + l + 2) * P.eval y -
              ((m : ℝ) + 2) * (genLaguerre ℝ α (m + 2)).eval y -
              ((m : ℝ) + α + 1) * (genLaguerre ℝ α m).eval y := by
          have hαid : 2 * (m : ℝ) + α + 3 = 2 * ((m : ℝ) + l + 2) := by
            simp only [α]
            ring
          change ((m : ℝ) + 2) * (genLaguerre ℝ α (m + 2)).eval y =
              (2 * (m : ℝ) + α + 3 - y) * P.eval y -
                ((m : ℝ) + α + 1) * (genLaguerre ℝ α m).eval y at hev
          rw [hαid] at hev
          linarith
        dsimp only [g, f]
        rw [hyP]
        ring
      have h0 := hI0.const_mul (2 * ((m : ℝ) + l + 2))
      have h1 := hI1.const_mul (-((m : ℝ) + 2))
      have h2 := hI2.const_mul (-((m : ℝ) + α + 1))
      have hadd1 := integral_add (h0.add h1) h2
      have hadd2 := integral_add h0 h1
      simp only [Pi.add_apply] at hadd1 hadd2
      have hz1 : ∫ y in Ioi (0 : ℝ),
          (genLaguerre ℝ α (m + 2)).eval y * P.eval y * (y ^ α * Real.exp (-y)) = 0 :=
        integral_genLaguerre_mul_eq_zero hα (by omega : m + 2 ≠ m + 1)
      have hz2 : ∫ y in Ioi (0 : ℝ),
          (genLaguerre ℝ α m).eval y * P.eval y * (y ^ α * Real.exp (-y)) = 0 :=
        integral_genLaguerre_mul_eq_zero hα (by omega : m ≠ m + 1)
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_g, hadd1, hadd2,
        integral_const_mul, integral_const_mul, integral_const_mul, hz1, hz2]
      push_cast
      ring
  rw [coreL2NormSq_def, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 two_pos, mul_zero, smul_eq_mul, hg_int,
    coreInvMoment_one_eq_mul_integral]
  ring

/-- Exact ratio `coreKineticInt l n 1 = (n + l + 1) * coreInvMoment l n 1`. -/
theorem coreKineticInt_one_eq_mul_coreInvMoment (l n : ℕ) :
    coreKineticInt l n 1 = ((n : ℝ) + l + 1) * coreInvMoment l n 1 := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ trialCore l n 1 x * coreKineticOp l (trialCore l n 1) x)
      (fun x : ℝ ↦
        (2 * ((n : ℝ) + l + 1)) * (trialCore l n 1 x ^ 2 * x⁻¹) + -(trialCore l n 1 x ^ 2))
      (Ioi 0) := by
    intro x hx
    dsimp only
    rw [coreKineticOp_trialCore_one l n hx]
    have hx0 : x ≠ 0 := hx.ne'
    field_simp [hx0]
    ring
  have h1 := (integrableOn_coreInvMoment l n one_pos).const_mul (2 * ((n : ℝ) + l + 1))
  have h2 := (integrableOn_trialCore_sq l n one_pos).neg
  have hadd := integral_add h1 h2
  simp only [Pi.neg_apply] at hadd
  rw [coreKineticInt_def, setIntegral_congr_fun measurableSet_Ioi hcongr, hadd,
    integral_const_mul, integral_neg, ← coreInvMoment_def, ← coreL2NormSq_def,
    coreL2NormSq_one_eq_mul_coreInvMoment]
  ring

/-- At `b = 1`, `coreKineticInt l n 1 = coreL2NormSq l n 1`. -/
theorem coreKineticInt_one_eq_coreL2NormSq (l n : ℕ) :
    coreKineticInt l n 1 = coreL2NormSq l n 1 := by
  rw [coreKineticInt_one_eq_mul_coreInvMoment, coreL2NormSq_one_eq_mul_coreInvMoment]

/-- Exact rational value `u₂(1) = 1 / (2 (n + l + 1))` for all `l, n : ℕ`. -/
theorem u2_one (l n : ℕ) :
    u2 l n 1 = 1 / (2 * ((n : ℝ) + l + 1)) := by
  have hI : coreInvMoment l n 1 ≠ 0 := (coreInvMoment_pos l n one_pos).ne'
  have hpos : ((n : ℝ) + l + 1) ≠ 0 := by positivity
  rw [u2_def, coreKineticInt_one_eq_mul_coreInvMoment]
  field_simp [hI, hpos]

end CoulombMoments

/-! ### Coulomb virial matching, exact eigenfunction theorem, and ground-state witness -/

section CoulombExactTheorem

/-- For the pure Coulomb potential (`V(r) = -k / r`) at `b = 1`, the virial expectation vanishes
if and only if `a = k * u₂(1) = k / (2 (n + l + 1))`. -/
theorem coulomb_virial_eq_zero_iff (l n : ℕ) {k a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ),
        trialWave l n a 1 r *
          (coreKineticOp l (trialWave l n a 1) r - (1 / 2 : ℝ) * (k / r) * trialWave l n a 1 r)) =
        0 ↔
      a = k / (2 * ((n : ℝ) + l + 1)) := by
  have hkin := integrableOn_trialWave_kinetic l n ha one_pos
  have hinv := (integrableOn_trialWave_invRadius l n ha one_pos).const_mul (-(1 / 2 : ℝ) * k)
  have hcongr : Set.EqOn
      (fun r : ℝ ↦
        trialWave l n a 1 r *
          (coreKineticOp l (trialWave l n a 1) r - (1 / 2 : ℝ) * (k / r) * trialWave l n a 1 r))
      (fun r : ℝ ↦
        trialWave l n a 1 r * coreKineticOp l (trialWave l n a 1) r +
          (-(1 / 2 : ℝ) * k) * (trialWave l n a 1 r ^ 2 * r⁻¹)) (Ioi 0) := by
    intro r _
    ring
  have hadd := integral_add hkin hinv
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hadd, integral_const_mul,
    integral_trialWave_kinetic l n ha, integral_trialWave_invRadius l n ha,
    show a ^ 2 * trialNormConst l n 1 ^ 2 * coreKineticInt l n 1 +
        -(1 / 2 : ℝ) * k * (a * trialNormConst l n 1 ^ 2 * coreInvMoment l n 1) =
      trialNormConst l n 1 ^ 2 * a * coreKineticInt l n 1 *
        (a - k * u2 l n 1) by
      have hT : coreKineticInt l n 1 ≠ 0 := (coreKineticInt_pos l n one_pos).ne'
      rw [u2_def]
      field_simp [hT]
      ring]
  have hN : trialNormConst l n 1 ≠ 0 := (trialNormConst_pos l n one_pos).ne'
  have hT : coreKineticInt l n 1 ≠ 0 := (coreKineticInt_pos l n one_pos).ne'
  rw [mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) ha.ne') hT),
    sub_eq_zero, u2_one, mul_one_div]

/-- **Exact Coulomb specialization (`b = 1`, line 71 of `arXiv:0911.4256v1`)**:
for any `k > 0` and quantum numbers `l, n : ℕ`, choosing `b = 1` and the Coulomb virial scale
`a = k * u₂(1) = k / (2 (n + l + 1))` produces a unit-normalized `L²((0, ∞))` exact
eigenfunction of `coulombSchrodingerOp l k` with energy eigenvalue `E = -k² / (4 (n + l + 1)²)`
and vanishing Coulomb integral discrepancy. -/
theorem coulomb_b_one_exact_eigenfunction (l n : ℕ) {k : ℝ} (hk : 0 < k) :
    let a := k * u2 l n 1
    let E := -(k / (2 * ((n : ℝ) + l + 1))) ^ 2
    0 < a ∧
      a = k / (2 * ((n : ℝ) + l + 1)) ∧
      ∫ r in Ioi (0 : ℝ), trialWave l n a 1 r ^ 2 = 1 ∧
      (∀ r ∈ Ioi (0 : ℝ),
        coulombSchrodingerOp l k (trialWave l n a 1) r = E * trialWave l n a 1 r) ∧
      (∫ r in Ioi (0 : ℝ), trialWave l n a 1 r * coulombSchrodingerOp l k (trialWave l n a 1) r =
        E) ∧
      (∫ r in Ioi (0 : ℝ),
        (coulombSchrodingerOp l k (trialWave l n a 1) r / E - trialWave l n a 1 r) ^ 2 = 0) := by
  dsimp only
  have ha_eq : k * u2 l n 1 = k / (2 * ((n : ℝ) + l + 1)) := by
    rw [u2_one, mul_one_div]
  set a := k * u2 l n 1
  set E := -(k / (2 * ((n : ℝ) + l + 1))) ^ 2
  have hden : 0 < 2 * ((n : ℝ) + l + 1) := by positivity
  have ha : 0 < a := by
    rw [ha_eq]
    exact div_pos hk hden
  have hE0 : E ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (div_pos hk hden).ne')
  have hnorm1 : ∫ r in Ioi (0 : ℝ), trialWave l n a 1 r ^ 2 = 1 :=
    integral_sq_trialWave_eq_one l n ha one_pos
  have heig : ∀ r ∈ Ioi (0 : ℝ),
      coulombSchrodingerOp l k (trialWave l n a 1) r = E * trialWave l n a 1 r := by
    intro r hr
    rw [ha_eq]
    exact coulombSchrodingerOp_trialWave_exact l n hk hr
  have hexp :
      ∫ r in Ioi (0 : ℝ), trialWave l n a 1 r * coulombSchrodingerOp l k (trialWave l n a 1) r =
        E := by
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ trialWave l n a 1 r * coulombSchrodingerOp l k (trialWave l n a 1) r)
        (fun r : ℝ ↦ E * trialWave l n a 1 r ^ 2) (Ioi 0) := by
      intro r hr
      dsimp only
      rw [heig r hr]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hnorm1, mul_one]
  have hdisc :
      ∫ r in Ioi (0 : ℝ),
        (coulombSchrodingerOp l k (trialWave l n a 1) r / E - trialWave l n a 1 r) ^ 2 = 0 := by
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ (coulombSchrodingerOp l k (trialWave l n a 1) r / E - trialWave l n a 1 r) ^ 2)
        (fun _ ↦ 0) (Ioi 0) := by
      intro r hr
      dsimp only
      rw [heig r hr, mul_div_cancel_left₀ _ hE0, sub_self, zero_pow two_ne_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_zero]
  exact ⟨ha, ha_eq, hnorm1, heig, hexp, hdisc⟩

/-- Concrete non-vacuity witness for the Coulomb specialization at `(k = 1, l = 0, n = 0, b = 1)`:
`u₂(1) = 1/2`, `a = 1/2`, exact eigenvalue `E = -1/4`, and unit `L²` normalization. -/
theorem coulomb_ground_witness :
    u2 0 0 1 = 1 / 2 ∧
      (1 : ℝ) * u2 0 0 1 = 1 / 2 ∧
      (∀ r ∈ Ioi (0 : ℝ),
        coulombSchrodingerOp 0 1 (trialWave 0 0 (1 / 2) 1) r =
          -(1 / 4 : ℝ) * trialWave 0 0 (1 / 2) 1 r) ∧
      ∫ r in Ioi (0 : ℝ), trialWave 0 0 (1 / 2) 1 r ^ 2 = 1 := by
  have hu2 : u2 0 0 1 = 1 / 2 := by
    rw [u2_one]
    norm_num
  have hmain := coulomb_b_one_exact_eigenfunction 0 0 one_pos
  dsimp only at hmain
  obtain ⟨_, ha_eq, hnorm1, heig, _, _⟩ := hmain
  have hE : -(1 / (2 * (((0 : ℕ) : ℝ) + (0 : ℕ) + 1))) ^ 2 = -(1 / 4 : ℝ) := by norm_num
  rw [one_mul, hu2] at heig hnorm1
  refine ⟨hu2, by rw [one_mul, hu2], fun r hr ↦ ?_, hnorm1⟩
  rw [← hE]
  exact heig r hr

end CoulombExactTheorem

end Papers.arxiv_0911_4256
