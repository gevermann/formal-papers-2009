module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Erlangen Program at
   Large-2.5: Induced Representations and Hypercomplex Numbers", arXiv:0909.4464,
   https://arxiv.org/abs/0909.4464, DOI: https://doi.org/10.1007/s00006-012-0373-1. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Instances.TrivSqZeroExt
public import Papers.arxiv_0909_4464.Defs

/-!
# Parabolic Wheel Geometry, Rebuilt Products, and Tropical Operations

Sections 4, 5, and 6.1 of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced
Representations and Hypercomplex Numbers* (`arXiv:0909.4464`), verified under standard Lean axioms.

## Main declarations
* `Papers.arxiv_0909_4464.ellipticCayley_conj_matK`, `hyperbolicCayley_conj_matAPrime`,
  `parabolicCayley_conj_matN`, `parabolicCayley_conj_matNPrime`, `parabolicUnitN`,
  `parabolicUnitNPrime`, `sinp_sq_add_cosp`, `tendsto_parabolicRotNPrime_unitCycle`,
  `parabolicModN_rot`, `parabolicArgN_rot`, `parabolicMulN_unique`, `parabolicMulN_rot_conj`,
  `tropicalMin`, `tropicalMax`.

## Source correspondence
* `eph-wheel-mi.tex`, `arXiv:0909.4464`, Sections 4–6.1
  (`\eqref{eq:ell-cayley}`–`\label{ex:tropical}`, lines 541–991).

## Formalization Notes
* `\eqref{eq:ell-cayley}` (lines 566–580): `exists_ellipticCayley_conj_printed_ne` vs.
  `ellipticCayley_conj_matK`.
* `\eqref{eq:par-moebius-prime}` (lines 770–781): `printed_parabolicMoebiusPrime_counterexample`
  vs. `tendsto_parabolicRotNPrime_unitCycle`. See `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_0909_4464

open Matrix DualNumber TrivSqZeroExt Topology

private lemma tendsto_dualNumber_iff {α : Type*} {l : Filter α} {f : α → DualNumber ℝ}
    {w : DualNumber ℝ} :
    Filter.Tendsto f l (nhds w) ↔
      Filter.Tendsto (fun x ↦ (f x).fst) l (nhds w.fst) ∧
        Filter.Tendsto (fun x ↦ (f x).snd) l (nhds w.snd) := by
  refine ⟨fun h ↦ ⟨TrivSqZeroExt.continuous_fst.continuousAt.tendsto.comp h,
    TrivSqZeroExt.continuous_snd.continuousAt.tendsto.comp h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have h := (TrivSqZeroExt.continuous_inl.continuousAt.tendsto.comp h₁).add
    (TrivSqZeroExt.continuous_inr.continuousAt.tendsto.comp h₂)
  have heq : ∀ z : DualNumber ℝ, TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr z.snd = z :=
    TrivSqZeroExt.inl_fst_add_inr_snd_eq
  simp only [Function.comp_apply, heq] at h
  exact h

/-! ### 1. Elliptic, hyperbolic, and parabolic Cayley transforms -/

/-- The scaled product $\frac{1}{2} C_{\mathrm{i}} C_{\mathrm{i}}'$ of the elliptic Cayley matrices
is the $2 \times 2$ identity matrix. -/
theorem ellipticCayley_mul_right :
    (1 / 2 : ℂ) • (ellipticCayley * ellipticCayleyRight) = 1 := by
  rw [ellipticCayley_def, ellipticCayleyRight_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma ellipticExp_eq_cos_add_sin (t : ℝ) :
    ellipticExp t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [ellipticExp_def, mul_comm, Complex.exp_mul_I]; simp

/-- Repaired elliptic Cayley conjugation of the subgroup-$K$ rotation matrix
$\begin{pmatrix} \cos t & \sin t \\ -\sin t & \cos t \end{pmatrix}$ into
$\mathrm{diag}(e^{\mathrm{i} t}, e^{-\mathrm{i} t})$. -/
theorem ellipticCayley_conj_matK (t : ℝ) :
    (1 / 2 : ℂ) •
        (ellipticCayley *
          Matrix.of ![![(Real.cos t : ℂ), (Real.sin t : ℂ)],
            ![-(Real.sin t : ℂ), (Real.cos t : ℂ)]] *
          ellipticCayleyRight) =
      Matrix.of ![![ellipticExp t, 0], ![0, ellipticExp (-t)]] := by
  rw [ellipticCayley_def, ellipticCayleyRight_def, ellipticExp_eq_cos_add_sin,
    ellipticExp_eq_cos_add_sin]
  ext i j
  fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
    simp [Real.cos_neg, Real.sin_neg] <;> ring

/-- Exact evaluation of the elliptic Cayley conjugation on the opposite-orientation matrix
$\begin{pmatrix} \cos t & -\sin t \\ \sin t & \cos t \end{pmatrix}$, yielding
$\mathrm{diag}(e^{-\mathrm{i} t}, e^{\mathrm{i} t})$. -/
theorem ellipticCayley_conj_printed (t : ℝ) :
    (1 / 2 : ℂ) •
        (ellipticCayley *
          Matrix.of ![![(Real.cos t : ℂ), -(Real.sin t : ℂ)],
            ![(Real.sin t : ℂ), (Real.cos t : ℂ)]] *
          ellipticCayleyRight) =
      Matrix.of ![![ellipticExp (-t), 0], ![0, ellipticExp t]] := by
  simpa [Real.cos_neg, Real.sin_neg] using ellipticCayley_conj_matK (-t)

/-- Counterexample showing that the printed opposite-orientation matrix in the elliptic Cayley
identity does not conjugate to $\mathrm{diag}(e^{\mathrm{i} t}, e^{-\mathrm{i} t})$ (witnessed at
$t = \pi / 2$). -/
theorem exists_ellipticCayley_conj_printed_ne :
    ∃ t : ℝ,
      (1 / 2 : ℂ) •
          (ellipticCayley *
            Matrix.of ![![(Real.cos t : ℂ), -(Real.sin t : ℂ)],
              ![(Real.sin t : ℂ), (Real.cos t : ℂ)]] *
            ellipticCayleyRight) ≠
        Matrix.of ![![ellipticExp t, 0], ![0, ellipticExp (-t)]] := by
  refine ⟨Real.pi / 2, fun h ↦ ?_⟩
  rw [ellipticCayley_conj_printed] at h
  have h00 := congr_arg (fun M ↦ M 0 0) h
  simp only [of_apply, cons_val_zero, ellipticExp_eq_cos_add_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h00
  have him := congr_arg Complex.im h00
  norm_num at him

/-- The scaled product $\frac{1}{2} C_\epsilon C_\epsilon'$ of the hyperbolic Cayley matrices is the
$2 \times 2$ identity matrix over `QuadraticAlgebra ℝ 1 0`. -/
theorem hyperbolicCayley_mul_right :
    (1 / 2 : ℝ) • (hyperbolicCayley * hyperbolicCayleyRight) = 1 := by
  have hre : (1 : QuadraticAlgebra ℝ 1 0).re = 1 := rfl
  have him : (1 : QuadraticAlgebra ℝ 1 0).im = 0 := rfl
  rw [hyperbolicCayley_def, hyperbolicCayleyRight_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext ?_ ?_ <;> simp [hre, him] <;> norm_num

/-- Hyperbolic Cayley conjugation diagonalizing the subgroup-$A'$ matrix
$\begin{pmatrix} \cosh t & \sinh t \\ \sinh t & \cosh t \end{pmatrix}$ into
$\mathrm{diag}(e^{\epsilon t}, e^{-\epsilon t})$ over `QuadraticAlgebra ℝ 1 0`. -/
theorem hyperbolicCayley_conj_matAPrime (t : ℝ) :
    (1 / 2 : ℝ) •
        (hyperbolicCayley *
          Matrix.of ![![algebraMap ℝ _ (Real.cosh t), algebraMap ℝ _ (Real.sinh t)],
            ![algebraMap ℝ _ (Real.sinh t), algebraMap ℝ _ (Real.cosh t)]] *
          hyperbolicCayleyRight) =
      Matrix.of ![![hyperbolicExp t, 0], ![0, hyperbolicExp (-t)]] := by
  rw [hyperbolicCayley_def, hyperbolicCayleyRight_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext ?_ ?_ <;>
    simp [Real.cosh_neg, Real.sinh_neg] <;> ring

/-- Right inverse identity $C_\varepsilon C_\varepsilon^{-1} = I_2$ for the parabolic Cayley
matrices over `DualNumber ℝ`. -/
@[simp]
theorem parabolicCayley_mul_inv : parabolicCayley * parabolicCayleyInv = 1 := by
  rw [parabolicCayley_def, parabolicCayleyInv_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Left inverse identity $C_\varepsilon^{-1} C_\varepsilon = I_2$ for the parabolic Cayley
matrices over `DualNumber ℝ`. -/
@[simp]
theorem parabolicCayleyInv_mul : parabolicCayleyInv * parabolicCayley = 1 := by
  rw [parabolicCayley_def, parabolicCayleyInv_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Parabolic Cayley conjugation of the upper-unitriangular subgroup-$N$ matrix
$\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix}$ into
$\begin{pmatrix} e^{\varepsilon t} & t \\ 0 & e^{-\varepsilon t} \end{pmatrix}$. -/
theorem parabolicCayley_conj_matN (t : ℝ) :
    parabolicCayley * Matrix.of ![![1, TrivSqZeroExt.inl t], ![0, 1]] * parabolicCayleyInv =
      Matrix.of ![![parabolicAlgExp t, TrivSqZeroExt.inl t], ![0, parabolicAlgExp (-t)]] := by
  rw [parabolicCayley_def, parabolicCayleyInv_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Parabolic Cayley conjugation of the lower-unitriangular subgroup-$N'$ matrix
$\begin{pmatrix} 1 & 0 \\ t & 1 \end{pmatrix}$ into
$\begin{pmatrix} e^{-\varepsilon t} & 0 \\ t & e^{\varepsilon t} \end{pmatrix}$. -/
theorem parabolicCayley_conj_matNPrime (t : ℝ) :
    parabolicCayley * Matrix.of ![![1, 0], ![TrivSqZeroExt.inl t, 1]] * parabolicCayleyInv =
      Matrix.of ![![parabolicAlgExp (-t), 0], ![TrivSqZeroExt.inl t, parabolicAlgExp t]] := by
  rw [parabolicCayley_def, parabolicCayleyInv_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-! ### 2. Upper- and lower-triangular parabolic rotations and unit cycles -/

/-- Point $t + \varepsilon (t^2 - 1)$ on the parabolic unit cycle $x^2 - y = 1$ parametrized by
subgroup $N$. -/
def parabolicUnitN (t : ℝ) : DualNumber ℝ := ⟨t, t ^ 2 - 1⟩

/-- Point $\frac{1}{t} + \varepsilon \left(\frac{1}{t^2} - 1\right)$ on the parabolic unit cycle
$x^2 - y = 1$ obtained via $t \mapsto t^{-1}$ for subgroup $N'$. -/
def parabolicUnitNPrime (t : ℝ) : DualNumber ℝ := ⟨1 / t, 1 / t ^ 2 - 1⟩

@[simp] theorem fst_parabolicUnitN (t : ℝ) : (parabolicUnitN t).fst = t := rfl
@[simp] theorem snd_parabolicUnitN (t : ℝ) : (parabolicUnitN t).snd = t ^ 2 - 1 := rfl
@[simp] theorem fst_parabolicUnitNPrime (t : ℝ) : (parabolicUnitNPrime t).fst = 1 / t := rfl
@[simp] theorem snd_parabolicUnitNPrime (t : ℝ) :
    (parabolicUnitNPrime t).snd = 1 / t ^ 2 - 1 := rfl

/-- The $N'$-unit-cycle point at $t$ is obtained from `parabolicUnitN` under $t \mapsto 1 / t$. -/
theorem parabolicUnitNPrime_eq_inv (t : ℝ) : parabolicUnitNPrime t = parabolicUnitN (1 / t) := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Action of the $N$-parabolic Möbius rotation on the reference point $-\varepsilon$, yielding
$t + \varepsilon (t^2 - 1)$. -/
theorem parabolicRotN_neg_eps (t : ℝ) :
    parabolicRotN t (-DualNumber.eps) = TrivSqZeroExt.inl t + (t ^ 2 - 1) • DualNumber.eps := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring

/-- Parabolic Pythagoras identity $\mathrm{sinp}^2\,t + \mathrm{cosp}\,t = 1$. -/
theorem sinp_sq_add_cosp (t : ℝ) : sinp t ^ 2 + cosp t = 1 := by simp

/-- Comparison of the parabolic, elliptic, and hyperbolic Pythagoras identities. -/
theorem pythagoras_identities (t : ℝ) :
    sinp t ^ 2 + cosp t = 1 ∧
      Real.sin t ^ 2 + Real.cos t ^ 2 = 1 ∧
      Real.sinh t ^ 2 - Real.cosh t ^ 2 = -1 :=
  ⟨sinp_sq_add_cosp t, Real.sin_sq_add_cos_sq t, by linear_combination -Real.cosh_sq_sub_sinh_sq t⟩

/-- Identity action of `parabolicRotN` at angle $0$. -/
@[simp]
theorem parabolicRotN_zero (w : DualNumber ℝ) : parabolicRotN 0 w = w := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- One-parameter additive action law for `parabolicRotN`. -/
theorem parabolicRotN_parabolicRotN (s t : ℝ) (w : DualNumber ℝ) :
    parabolicRotN s (parabolicRotN t w) = parabolicRotN (s + t) w := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp <;> ring

/-- Expanded dual-number linear-plus-shift form
$(1 + 2 \varepsilon t) w + (t + \varepsilon t^2)$ of `parabolicRotN t w`. -/
theorem parabolicRotN_eq_mul_add (t : ℝ) (w : DualNumber ℝ) :
    parabolicRotN t w =
      (1 + (2 * t) • DualNumber.eps) * w + (TrivSqZeroExt.inl t + t ^ 2 • DualNumber.eps) := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring

/-- Real coordinate of the lower-triangular $N'$-parabolic Möbius rotation. -/
@[simp]
theorem fst_parabolicRotNPrime (t : ℝ) (w : DualNumber ℝ) :
    (parabolicRotNPrime t w).fst = w.fst / (1 + t * w.fst) := by
  rw [parabolicRotNPrime_def]; simp [div_eq_mul_inv, add_comm]

/-- Dual coordinate of `parabolicRotNPrime t w` away from the pole $1 + t u = 0$. -/
theorem snd_parabolicRotNPrime {t : ℝ} {w : DualNumber ℝ} (h : 1 + t * w.fst ≠ 0) :
    (parabolicRotNPrime t w).snd =
      (w.snd - 2 * t * w.fst - t ^ 2 * w.fst ^ 2) / (1 + t * w.fst) ^ 2 := by
  rw [parabolicRotNPrime_def]
  simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, fst_sub, fst_one, fst_smul, fst_eps,
    snd_sub, snd_one, snd_smul, snd_eps, smul_eq_mul, TrivSqZeroExt.snd_inv, fst_add, fst_inl,
    snd_add, snd_inl, TrivSqZeroExt.fst_inv, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    mul_zero, zero_mul, sub_zero, add_zero, zero_sub, one_mul, mul_one]
  have h1 : t * w.fst + 1 = 1 + t * w.fst := add_comm _ _
  have hd : (1 + t * w.fst)⁻¹ * (1 + t * w.fst) = 1 := inv_mul_cancel₀ h
  rw [h1, eq_div_iff (pow_ne_zero 2 h)]
  have hlhs :
      (w.fst * -((1 + t * w.fst)⁻¹ * (t * w.snd + (0 + t)) * (1 + t * w.fst)⁻¹) +
          (w.snd + -t * w.fst) * (1 + t * w.fst)⁻¹) *
        (1 + t * w.fst) ^ 2 =
      -w.fst * (t * w.snd + t) * ((1 + t * w.fst)⁻¹ * (1 + t * w.fst)) ^ 2 +
        (w.snd - t * w.fst) * (1 + t * w.fst) * ((1 + t * w.fst)⁻¹ * (1 + t * w.fst)) := by
    ring
  rw [hlhs, hd]
  ring

/-- Shifted dual coordinate $(w_t').\mathrm{snd} + 1 = \frac{v + 1}{(1 + t u)^2}$ for
`parabolicRotNPrime`. -/
theorem snd_parabolicRotNPrime_add_one {t : ℝ} {w : DualNumber ℝ} (h : 1 + t * w.fst ≠ 0) :
    (parabolicRotNPrime t w).snd + 1 = (w.snd + 1) / (1 + t * w.fst) ^ 2 := by
  rw [snd_parabolicRotNPrime h, div_add_one (pow_ne_zero 2 h)]; ring

/-- Every point on the vertical axis $u = 0$ is fixed by `parabolicRotNPrime t`. -/
@[simp]
theorem parabolicRotNPrime_zero_fst (t v : ℝ) :
    parabolicRotNPrime t (⟨0, v⟩ : DualNumber ℝ) = ⟨0, v⟩ := by
  change parabolicRotNPrime t (TrivSqZeroExt.inr v) = TrivSqZeroExt.inr v
  have h : 1 + t * (TrivSqZeroExt.inr v : DualNumber ℝ).fst ≠ 0 := by simp
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [snd_parabolicRotNPrime h]
  simp

/-- In particular, the $N$-reference point $-\varepsilon$ is fixed by `parabolicRotNPrime t`. -/
@[simp]
theorem parabolicRotNPrime_neg_eps (t : ℝ) :
    parabolicRotNPrime t (-DualNumber.eps) = -DualNumber.eps := by
  have h : 1 + t * (-DualNumber.eps : DualNumber ℝ).fst ≠ 0 := by simp
  refine TrivSqZeroExt.ext (by simp) (by rw [snd_parabolicRotNPrime h]; simp)

/-- Identity action of `parabolicRotNPrime` at angle $0$. -/
@[simp]
theorem parabolicRotNPrime_zero (w : DualNumber ℝ) : parabolicRotNPrime 0 w = w := by
  have h : 1 + (0 : ℝ) * w.fst ≠ 0 := by simp
  refine TrivSqZeroExt.ext (by simp) (by rw [snd_parabolicRotNPrime h]; simp)

/-- Group action law for `parabolicRotNPrime` away from denominator poles. -/
theorem parabolicRotNPrime_parabolicRotNPrime {s t : ℝ} {w : DualNumber ℝ}
    (ht : 1 + t * w.fst ≠ 0) (hst : 1 + (s + t) * w.fst ≠ 0) :
    parabolicRotNPrime s (parabolicRotNPrime t w) = parabolicRotNPrime (s + t) w := by
  have hq : 1 + s * (w.fst / (1 + t * w.fst)) = (1 + (s + t) * w.fst) / (1 + t * w.fst) := by
    rw [mul_div_assoc', one_add_div ht]; ring
  have hs : 1 + s * (parabolicRotNPrime t w).fst ≠ 0 := by
    rw [fst_parabolicRotNPrime, hq]; exact div_ne_zero hst ht
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_parabolicRotNPrime, fst_parabolicRotNPrime, fst_parabolicRotNPrime, hq,
      div_div_div_cancel_right₀ ht]
  · apply add_right_cancel (b := (1 : ℝ))
    rw [snd_parabolicRotNPrime_add_one hs, snd_parabolicRotNPrime_add_one ht,
      snd_parabolicRotNPrime_add_one hst, fst_parabolicRotNPrime, hq, div_pow,
      div_div_div_cancel_right₀ (pow_ne_zero 2 ht)]

/-- Every point `parabolicUnitN t` has unit $N$-modulus $x^2 - y = 1$. -/
theorem parabolicModN_parabolicUnitN (t : ℝ) : parabolicModN (parabolicUnitN t) = 1 := by simp

/-- Every point `parabolicUnitNPrime t` lies on the parabolic unit cycle $x^2 - y = 1$. -/
theorem parabolicUnitNPrime_unit_cycle (t : ℝ) :
    (parabolicUnitNPrime t).fst ^ 2 - (parabolicUnitNPrime t).snd = 1 := by simp

/-- For $t \ne 0$, `parabolicUnitNPrime t` has unit $N'$-modulus. -/
theorem parabolicModNPrime_parabolicUnitNPrime {t : ℝ} (ht : t ≠ 0) :
    parabolicModNPrime (parabolicUnitNPrime t) = 1 := by simp [ht]

/-- `parabolicUnitNPrime t` has $N'$-argument $t$. -/
theorem parabolicArgNPrime_parabolicUnitNPrime (t : ℝ) :
    parabolicArgNPrime (parabolicUnitNPrime t) = t := by simp

/-- `parabolicRotNPrime t` shifts `parabolicUnitNPrime y` to `parabolicUnitNPrime (y + t)` away
from $y = 0$ and $y + t = 0$. -/
theorem parabolicRotNPrime_parabolicUnitNPrime {t y : ℝ} (hy : y ≠ 0) (hyt : y + t ≠ 0) :
    parabolicRotNPrime t (parabolicUnitNPrime y) = parabolicUnitNPrime (y + t) := by
  have hq : 1 + t * (1 / y) = (y + t) / y := by rw [mul_one_div, one_add_div hy]
  have hd : 1 + t * (parabolicUnitNPrime y).fst ≠ 0 := by
    rw [fst_parabolicUnitNPrime, hq]; exact div_ne_zero hyt hy
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_parabolicRotNPrime, fst_parabolicUnitNPrime, fst_parabolicUnitNPrime, hq,
      div_div_div_cancel_right₀ hy]
  · apply add_right_cancel (b := (1 : ℝ))
    rw [snd_parabolicRotNPrime_add_one hd, snd_parabolicUnitNPrime, snd_parabolicUnitNPrime,
      fst_parabolicUnitNPrime, hq, sub_add_cancel, sub_add_cancel, div_pow,
      div_div_div_cancel_right₀ (pow_ne_zero 2 hy)]

/-- As $y \to 0$ ($y \ne 0$), `parabolicRotNPrime t` applied to the unit-cycle family
$\left(\frac{1}{y}, \frac{1}{y^2} - 1\right)$ approaches `parabolicUnitNPrime t` for $t \ne 0$. -/
theorem tendsto_parabolicRotNPrime_unitCycle {t : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto (fun y : ℝ ↦ parabolicRotNPrime t ⟨1 / y, 1 / y ^ 2 - 1⟩)
      (nhdsWithin 0 {0}ᶜ) (nhds (parabolicUnitNPrime t)) := by
  have hcont : Continuous fun y : ℝ ↦ y + t := continuous_id.add continuous_const
  have hev : (fun y : ℝ ↦ parabolicUnitNPrime (y + t)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun y : ℝ ↦ parabolicRotNPrime t ⟨1 / y, 1 / y ^ 2 - 1⟩ := by
    have hopen : IsOpen {y : ℝ | y + t ≠ 0} := isOpen_ne.preimage hcont
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using ht))] with y hy hyt
    exact (parabolicRotNPrime_parabolicUnitNPrime hy hyt).symm
  refine Filter.Tendsto.congr' hev (tendsto_dualNumber_iff.mpr ?_)
  have hadd : Filter.Tendsto (fun y : ℝ ↦ y + t) (nhdsWithin 0 {0}ᶜ) (nhds t) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' 0 t (zero_add t))
  exact ⟨tendsto_const_nhds.div hadd ht,
    (tendsto_const_nhds.div (hadd.pow 2) (pow_ne_zero 2 ht)).sub tendsto_const_nhds⟩

/-- Counterexample at $t = 1 / 2$ showing that the printed point
$\left(\frac{1}{t}, 1 - \frac{1}{t^2}\right)$ violates both the unit-cycle equation $x^2 - y = 1$
and unit $N'$-modulus. -/
theorem printed_parabolicMoebiusPrime_counterexample :
    let w : DualNumber ℝ := ⟨1 / (1 / 2 : ℝ), 1 - 1 / (1 / 2 : ℝ) ^ 2⟩
    w.fst ^ 2 - w.snd ≠ 1 ∧ parabolicModNPrime w ≠ 1 := by
  intro w
  rw [parabolicModNPrime_apply]
  change (1 / (1 / 2 : ℝ)) ^ 2 - (1 - 1 / (1 / 2 : ℝ) ^ 2) ≠ 1 ∧
    (1 / (1 / 2 : ℝ)) ^ 2 / (1 - 1 / (1 / 2 : ℝ) ^ 2 + 1) ≠ 1
  norm_num

/-! ### 3. Moduli, arguments, conjugation, and rebuilt parabolic products -/

/-- `parabolicRotN` preserves the $N$-parabolic modulus $|w| = u^2 - v$. -/
theorem parabolicModN_rot (t : ℝ) (w : DualNumber ℝ) :
    parabolicModN (parabolicRotN t w) = parabolicModN w := by simp; ring

/-- `parabolicRotN t` shifts the $N$-parabolic argument $\arg w = u$ by $t$. -/
theorem parabolicArgN_rot (t : ℝ) (w : DualNumber ℝ) :
    parabolicArgN (parabolicRotN t w) = parabolicArgN w + t := by simp

/-- `parabolicRotNPrime` preserves the $N'$-parabolic modulus $|w|' = \frac{u^2}{v + 1}$ away from
$1 + t u = 0$. -/
theorem parabolicModNPrime_rot {t : ℝ} {w : DualNumber ℝ} (h : 1 + t * w.fst ≠ 0) :
    parabolicModNPrime (parabolicRotNPrime t w) = parabolicModNPrime w := by
  rw [parabolicModNPrime_apply, snd_parabolicRotNPrime_add_one h, fst_parabolicRotNPrime, div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero 2 h), parabolicModNPrime_apply]

/-- `parabolicRotNPrime t` shifts the $N'$-parabolic argument $\arg' w = \frac{1}{u}$ by $t$ for
$u \ne 0$. -/
theorem parabolicArgNPrime_rot {t : ℝ} {w : DualNumber ℝ} (hu : w.fst ≠ 0) :
    parabolicArgNPrime (parabolicRotNPrime t w) = parabolicArgNPrime w + t := by
  simp only [parabolicArgNPrime_apply, fst_parabolicRotNPrime, one_div_div, add_div,
    mul_div_cancel_right₀ _ hu]

/-- Geometric parabolic conjugation is an involution. -/
@[simp]
theorem parabolicConj_parabolicConj (w : DualNumber ℝ) :
    parabolicConj (parabolicConj w) = w := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Geometric parabolic conjugation preserves `parabolicModN`. -/
theorem parabolicModN_conj (w : DualNumber ℝ) :
    parabolicModN (parabolicConj w) = parabolicModN w := by simp

/-- Geometric parabolic conjugation negates `parabolicArgN`. -/
@[simp]
theorem parabolicArgN_conj (w : DualNumber ℝ) :
    parabolicArgN (parabolicConj w) = -parabolicArgN w := by simp

/-- Geometric parabolic conjugation preserves `parabolicModNPrime`. -/
theorem parabolicModNPrime_conj (w : DualNumber ℝ) :
    parabolicModNPrime (parabolicConj w) = parabolicModNPrime w := by simp

/-- Geometric parabolic conjugation negates `parabolicArgNPrime`. -/
theorem parabolicArgNPrime_conj (w : DualNumber ℝ) :
    parabolicArgNPrime (parabolicConj w) = -parabolicArgNPrime w := by simp

/-- `parabolicMulN` adds $N$-parabolic arguments. -/
@[simp]
theorem parabolicArgN_mul (w₁ w₂ : DualNumber ℝ) :
    parabolicArgN (parabolicMulN w₁ w₂) = parabolicArgN w₁ + parabolicArgN w₂ := rfl

/-- `parabolicMulN` multiplies $N$-parabolic moduli. -/
theorem parabolicModN_mul (w₁ w₂ : DualNumber ℝ) :
    parabolicModN (parabolicMulN w₁ w₂) = parabolicModN w₁ * parabolicModN w₂ := by simp

/-- `parabolicMulN w₁ w₂` is the unique dual number whose $N$-argument is
$\arg w₁ + \arg w₂$ and whose $N$-modulus is $|w₁| \cdot |w₂|$. -/
theorem parabolicMulN_unique (w₁ w₂ : DualNumber ℝ) :
    ∃! w : DualNumber ℝ,
      parabolicArgN w = parabolicArgN w₁ + parabolicArgN w₂ ∧
        parabolicModN w = parabolicModN w₁ * parabolicModN w₂ := by
  refine ⟨parabolicMulN w₁ w₂, ⟨parabolicArgN_mul w₁ w₂, parabolicModN_mul w₁ w₂⟩, ?_⟩
  rintro w ⟨harg, hmod⟩
  refine TrivSqZeroExt.ext (by simpa using harg) ?_
  simp only [parabolicArgN_apply, parabolicModN_apply] at harg hmod
  rw [snd_parabolicMulN, ← harg]
  linarith

/-- `parabolicMulNPrime` adds $N'$-parabolic arguments when $u_1 \ne 0$ and $u_2 \ne 0$. -/
theorem parabolicArgNPrime_mul {w₁ w₂ : DualNumber ℝ} (hu₁ : w₁.fst ≠ 0) (hu₂ : w₂.fst ≠ 0) :
    parabolicArgNPrime (parabolicMulNPrime w₁ w₂) =
      parabolicArgNPrime w₁ + parabolicArgNPrime w₂ := by
  rw [parabolicArgNPrime_apply, parabolicArgNPrime_apply, parabolicArgNPrime_apply,
    fst_parabolicMulNPrime, one_div_div, div_add_div _ _ hu₁ hu₂]
  ring

/-- `parabolicMulNPrime` multiplies $N'$-parabolic moduli when $u_1 + u_2 \ne 0$. -/
theorem parabolicModNPrime_mul {w₁ w₂ : DualNumber ℝ} (hu : w₁.fst + w₂.fst ≠ 0) :
    parabolicModNPrime (parabolicMulNPrime w₁ w₂) =
      parabolicModNPrime w₁ * parabolicModNPrime w₂ := by
  simp only [parabolicModNPrime_apply, fst_parabolicMulNPrime, snd_parabolicMulNPrime,
    sub_add_cancel, div_pow, mul_pow]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hu), mul_div_mul_comm]

/-- `parabolicMulNPrime w₁ w₂` is the unique dual number satisfying the $N'$-argument and
$N'$-modulus product laws on the nondegenerate domain $u_1 \ne 0$, $u_2 \ne 0$, $v_1 + 1 \ne 0$,
$v_2 + 1 \ne 0$, $u_1 + u_2 \ne 0$. -/
theorem parabolicMulNPrime_unique {w₁ w₂ : DualNumber ℝ} (hu₁ : w₁.fst ≠ 0) (hu₂ : w₂.fst ≠ 0)
    (hv₁ : w₁.snd + 1 ≠ 0) (hv₂ : w₂.snd + 1 ≠ 0) (hu : w₁.fst + w₂.fst ≠ 0) :
    ∃! w : DualNumber ℝ,
      parabolicArgNPrime w = parabolicArgNPrime w₁ + parabolicArgNPrime w₂ ∧
        parabolicModNPrime w = parabolicModNPrime w₁ * parabolicModNPrime w₂ := by
  refine ⟨parabolicMulNPrime w₁ w₂,
    ⟨parabolicArgNPrime_mul hu₁ hu₂, parabolicModNPrime_mul hu⟩, ?_⟩
  rintro w ⟨harg, hmod⟩
  simp only [parabolicArgNPrime_apply, parabolicModNPrime_apply] at harg hmod
  have hq : 1 / w₁.fst + 1 / w₂.fst = (w₁.fst + w₂.fst) / (w₁.fst * w₂.fst) := by
    rw [div_add_div _ _ hu₁ hu₂]; ring
  have hfst : w.fst = w₁.fst * w₂.fst / (w₁.fst + w₂.fst) := by
    have hinv := congr_arg (fun x : ℝ ↦ 1 / x) harg
    rw [one_div_one_div, hq, one_div_div] at hinv
    exact hinv
  have hmod_ne : w₁.fst ^ 2 / (w₁.snd + 1) * (w₂.fst ^ 2 / (w₂.snd + 1)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero 2 hu₁) hv₁) (div_ne_zero (pow_ne_zero 2 hu₂) hv₂)
  have hw_v : w.snd + 1 ≠ 0 := fun h0 ↦ hmod_ne (by simpa [h0] using hmod.symm)
  refine TrivSqZeroExt.ext hfst ?_
  apply add_right_cancel (b := (1 : ℝ))
  rw [snd_parabolicMulNPrime, sub_add_cancel]
  rw [hfst, div_pow, mul_pow, div_div, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hu) hw_v) (mul_ne_zero hv₁ hv₂)] at hmod
  rw [eq_div_iff (pow_ne_zero 2 hu)]
  have hprod_ne : w₁.fst ^ 2 * w₂.fst ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hu₁) (pow_ne_zero 2 hu₂)
  apply mul_left_cancel₀ hprod_ne
  linear_combination -hmod

/-- Commutativity of `parabolicMulN`. -/
theorem parabolicMulN_comm (w₁ w₂ : DualNumber ℝ) :
    parabolicMulN w₁ w₂ = parabolicMulN w₂ w₁ := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp <;> ring

/-- Associativity of `parabolicMulN`. -/
theorem parabolicMulN_assoc (w₁ w₂ w₃ : DualNumber ℝ) :
    parabolicMulN (parabolicMulN w₁ w₂) w₃ = parabolicMulN w₁ (parabolicMulN w₂ w₃) := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp <;> ring

/-- Right multiplicative identity $-\varepsilon = (0, -1)$ for `parabolicMulN`. -/
@[simp]
theorem parabolicMulN_neg_eps (w : DualNumber ℝ) : parabolicMulN w (-DualNumber.eps) = w := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Left multiplicative identity $-\varepsilon = (0, -1)$ for `parabolicMulN`. -/
@[simp]
theorem neg_eps_parabolicMulN (w : DualNumber ℝ) : parabolicMulN (-DualNumber.eps) w = w := by
  rw [parabolicMulN_comm, parabolicMulN_neg_eps]

/-- Commutativity of `parabolicMulNPrime`. -/
theorem parabolicMulNPrime_comm (w₁ w₂ : DualNumber ℝ) :
    parabolicMulNPrime w₁ w₂ = parabolicMulNPrime w₂ w₁ := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [mul_comm, add_comm]

/-- Associativity of `parabolicMulNPrime` when $u_1 + u_2 \ne 0$ and $u_2 + u_3 \ne 0$. -/
theorem parabolicMulNPrime_assoc {w₁ w₂ w₃ : DualNumber ℝ}
    (h12 : w₁.fst + w₂.fst ≠ 0) (h23 : w₂.fst + w₃.fst ≠ 0) :
    parabolicMulNPrime (parabolicMulNPrime w₁ w₂) w₃ =
      parabolicMulNPrime w₁ (parabolicMulNPrime w₂ w₃) := by
  have hd12 : w₁.fst * w₂.fst / (w₁.fst + w₂.fst) + w₃.fst =
      (w₁.fst * w₂.fst + w₁.fst * w₃.fst + w₂.fst * w₃.fst) / (w₁.fst + w₂.fst) := by
    rw [div_add' _ _ _ h12]; ring
  have hd23 : w₁.fst + w₂.fst * w₃.fst / (w₂.fst + w₃.fst) =
      (w₁.fst * w₂.fst + w₁.fst * w₃.fst + w₂.fst * w₃.fst) / (w₂.fst + w₃.fst) := by
    rw [add_div' _ _ _ h23]; ring
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_parabolicMulNPrime, hd12, hd23, div_mul_eq_mul_div, mul_div_assoc', mul_assoc]
    rw [div_div_div_cancel_right₀ h12, div_div_div_cancel_right₀ h23]
  · simp only [snd_parabolicMulNPrime, fst_parabolicMulNPrime, sub_add_cancel, hd12, hd23, div_pow,
      div_mul_eq_mul_div, mul_div_assoc', mul_assoc]
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 h12),
      div_div_div_cancel_right₀ (pow_ne_zero 2 h23)]

/-- `parabolicRotN t` is multiplication by the unit-$N$-modulus point
`parabolicUnitN t` $= (t, t^2 - 1)$. -/
theorem parabolicRotN_eq_mul (t : ℝ) (w : DualNumber ℝ) :
    parabolicRotN t w = parabolicMulN w (parabolicUnitN t) := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring

/-- For $t \ne 0$ and $1 + t u \ne 0$, `parabolicRotNPrime t` is multiplication by the
unit-$N'$-modulus point `parabolicUnitNPrime t` $= \left(\frac{1}{t}, \frac{1}{t^2} - 1\right)$. -/
theorem parabolicRotNPrime_eq_mul {t : ℝ} {w : DualNumber ℝ} (ht : t ≠ 0)
    (h : 1 + t * w.fst ≠ 0) :
    parabolicRotNPrime t w = parabolicMulNPrime w (parabolicUnitNPrime t) := by
  have hd : w.fst + 1 / t = (1 + t * w.fst) / t := by rw [add_div' _ _ _ ht]; ring
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_parabolicRotNPrime, fst_parabolicMulNPrime, fst_parabolicUnitNPrime, hd, mul_one_div,
      div_div_div_cancel_right₀ ht]
  · apply add_right_cancel (b := (1 : ℝ))
    rw [snd_parabolicRotNPrime_add_one h, snd_parabolicMulNPrime, snd_parabolicUnitNPrime,
      fst_parabolicUnitNPrime, sub_add_cancel, sub_add_cancel, hd, mul_one_div, div_pow,
      div_div_div_cancel_right₀ (pow_ne_zero 2 ht)]

/-- Invariance of the Hermitian-type $N$-parabolic product $w_1 \bar{w}_2$ under `parabolicRotN`. -/
theorem parabolicMulN_rot_conj (t : ℝ) (w₁ w₂ : DualNumber ℝ) :
    parabolicMulN (parabolicRotN t w₁) (parabolicConj (parabolicRotN t w₂)) =
      parabolicMulN w₁ (parabolicConj w₂) := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring

/-- Invariance of the $N'$-parabolic product $w_1 \bar{w}_2$ under `parabolicRotNPrime` away from
the rotation poles $1 + t u_1 = 0$ and $1 + t u_2 = 0$. -/
theorem parabolicMulNPrime_rot_conj {t : ℝ} {w₁ w₂ : DualNumber ℝ}
    (h₁ : 1 + t * w₁.fst ≠ 0) (h₂ : 1 + t * w₂.fst ≠ 0) :
    parabolicMulNPrime (parabolicRotNPrime t w₁) (parabolicConj (parabolicRotNPrime t w₂)) =
      parabolicMulNPrime w₁ (parabolicConj w₂) := by
  have h12 : (1 + t * w₁.fst) * (1 + t * w₂.fst) ≠ 0 := mul_ne_zero h₁ h₂
  have hdiff : w₁.fst / (1 + t * w₁.fst) + -(w₂.fst / (1 + t * w₂.fst)) =
      (w₁.fst + -w₂.fst) / ((1 + t * w₁.fst) * (1 + t * w₂.fst)) := by
    rw [← neg_div, div_add_div _ _ h₁ h₂]; ring
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_parabolicMulNPrime, fst_parabolicMulNPrime, fst_parabolicRotNPrime, fst_parabolicConj,
      fst_parabolicConj, fst_parabolicRotNPrime, hdiff]
    have hnum : w₁.fst / (1 + t * w₁.fst) * -(w₂.fst / (1 + t * w₂.fst)) =
        (w₁.fst * -w₂.fst) / ((1 + t * w₁.fst) * (1 + t * w₂.fst)) := by
      rw [← neg_div, div_mul_div_comm]
    rw [hnum, div_div_div_cancel_right₀ h12]
  · rw [snd_parabolicMulNPrime, snd_parabolicMulNPrime, snd_parabolicConj, snd_parabolicConj,
      fst_parabolicConj, fst_parabolicConj, snd_parabolicRotNPrime_add_one h₁,
      snd_parabolicRotNPrime_add_one h₂, fst_parabolicRotNPrime, fst_parabolicRotNPrime, hdiff,
      div_pow]
    have hnum : (w₁.snd + 1) / (1 + t * w₁.fst) ^ 2 * ((w₂.snd + 1) / (1 + t * w₂.fst) ^ 2) =
        (w₁.snd + 1) * (w₂.snd + 1) / ((1 + t * w₁.fst) * (1 + t * w₂.fst)) ^ 2 := by
      rw [div_mul_div_comm, ← mul_pow]
    rw [hnum, div_div_div_cancel_right₀ (pow_ne_zero 2 h12)]

/-- For any dual number $w$, the $N$-parabolic modulus of $w \bar{w}$ equals $|w|^2$. -/
theorem parabolicModN_mul_conj (w : DualNumber ℝ) :
    parabolicModN (parabolicMulN w (parabolicConj w)) = parabolicModN w ^ 2 := by simp [sq]

/-! ### 4. Parabolic scalar multiplication and tropical linear structure -/

/-- `parabolicSMulN a` preserves `parabolicArgN` for every real scalar $a \in \mathbb{R}$. -/
@[simp]
theorem parabolicArgN_smul (a : ℝ) (w : DualNumber ℝ) :
    parabolicArgN (parabolicSMulN a w) = parabolicArgN w := rfl

/-- `parabolicSMulN a` scales `parabolicModN` by $a$ for every real scalar $a \in \mathbb{R}$
(including $a \le 0$). -/
theorem parabolicModN_smul (a : ℝ) (w : DualNumber ℝ) :
    parabolicModN (parabolicSMulN a w) = a * parabolicModN w := by simp; ring

/-- Unit scalar action of `parabolicSMulN`. -/
@[simp]
theorem parabolicSMulN_one (w : DualNumber ℝ) : parabolicSMulN 1 w = w := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Multiplicative associativity of `parabolicSMulN`. -/
theorem parabolicSMulN_smul (a b : ℝ) (w : DualNumber ℝ) :
    parabolicSMulN a (parabolicSMulN b w) = parabolicSMulN (a * b) w := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring

/-- `parabolicRotN t` commutes with `parabolicSMulN a` for all $t, a \in \mathbb{R}$. -/
theorem parabolicRotN_smul (t a : ℝ) (w : DualNumber ℝ) :
    parabolicRotN t (parabolicSMulN a w) = parabolicSMulN a (parabolicRotN t w) := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring

/-- `parabolicSMulNPrime a` preserves `parabolicArgNPrime` for every $a \in \mathbb{R}$. -/
@[simp]
theorem parabolicArgNPrime_smul (a : ℝ) (w : DualNumber ℝ) :
    parabolicArgNPrime (parabolicSMulNPrime a w) = parabolicArgNPrime w := rfl

/-- `parabolicSMulNPrime a` scales `parabolicModNPrime` by $a$ for every $a \in \mathbb{R}$. -/
theorem parabolicModNPrime_smul (a : ℝ) (w : DualNumber ℝ) :
    parabolicModNPrime (parabolicSMulNPrime a w) = a * parabolicModNPrime w := by
  simp [div_div_eq_mul_div, mul_div_assoc', mul_comm]

/-- Unit scalar action of `parabolicSMulNPrime`. -/
@[simp]
theorem parabolicSMulNPrime_one (w : DualNumber ℝ) : parabolicSMulNPrime 1 w = w := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Multiplicative associativity of `parabolicSMulNPrime`. -/
theorem parabolicSMulNPrime_smul (a b : ℝ) (w : DualNumber ℝ) :
    parabolicSMulNPrime a (parabolicSMulNPrime b w) = parabolicSMulNPrime (a * b) w := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [div_div, mul_comm]

/-- `parabolicRotNPrime t` commutes with `parabolicSMulNPrime a` away from $1 + t u = 0$. -/
theorem parabolicRotNPrime_smul {t : ℝ} {w : DualNumber ℝ} (a : ℝ) (h : 1 + t * w.fst ≠ 0) :
    parabolicRotNPrime t (parabolicSMulNPrime a w) =
      parabolicSMulNPrime a (parabolicRotNPrime t w) := by
  have ha : 1 + t * (parabolicSMulNPrime a w).fst ≠ 0 := h
  refine TrivSqZeroExt.ext (by simp) ?_
  apply add_right_cancel (b := (1 : ℝ))
  rw [snd_parabolicRotNPrime_add_one ha, snd_parabolicSMulNPrime, sub_add_cancel,
    snd_parabolicSMulNPrime, sub_add_cancel, snd_parabolicRotNPrime_add_one h,
    fst_parabolicSMulNPrime, div_right_comm]

/-- Lexicographic coordinate equivalence `DualNumber ℝ ≃ ℝ ×ₗ ℝ`. -/
def dualTropicalLexEquiv : DualNumber ℝ ≃ ℝ ×ₗ ℝ where
  toFun w := toLex (w.fst, w.snd)
  invFun p := ⟨(ofLex p).1, (ofLex p).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Strict lexicographic order $(u, v) \prec (u', v')$ on `DualNumber ℝ` ($u < u'$, or $u = u'$
and $v < v'$). -/
def tropicalLt (w₁ w₂ : DualNumber ℝ) : Prop :=
  w₁.fst < w₂.fst ∨ (w₁.fst = w₂.fst ∧ w₁.snd < w₂.snd)

/-- Reflexive lexicographic order on `DualNumber ℝ` associated to `tropicalLt`. -/
def tropicalLe (w₁ w₂ : DualNumber ℝ) : Prop :=
  w₁.fst < w₂.fst ∨ (w₁.fst = w₂.fst ∧ w₁.snd ≤ w₂.snd)

private lemma tropicalLe_iff_lex (w₁ w₂ : DualNumber ℝ) :
    tropicalLe w₁ w₂ ↔ dualTropicalLexEquiv w₁ ≤ dualTropicalLexEquiv w₂ :=
  Prod.Lex.le_iff.symm

/-- Tropical vector addition on `DualNumber ℝ` given by lexicographic minimum. -/
def tropicalMin (w₁ w₂ : DualNumber ℝ) : DualNumber ℝ :=
  dualTropicalLexEquiv.symm (min (dualTropicalLexEquiv w₁) (dualTropicalLexEquiv w₂))

/-- Tropical vector addition on `DualNumber ℝ` given by lexicographic maximum. -/
def tropicalMax (w₁ w₂ : DualNumber ℝ) : DualNumber ℝ :=
  dualTropicalLexEquiv.symm (max (dualTropicalLexEquiv w₁) (dualTropicalLexEquiv w₂))

/-- Commutativity and associativity of `tropicalMin` and `tropicalMax`. -/
theorem tropicalMin_comm_assoc (w₁ w₂ w₃ : DualNumber ℝ) :
    tropicalMin w₁ w₂ = tropicalMin w₂ w₁ ∧
      tropicalMin (tropicalMin w₁ w₂) w₃ = tropicalMin w₁ (tropicalMin w₂ w₃) ∧
      tropicalMax w₁ w₂ = tropicalMax w₂ w₁ ∧
      tropicalMax (tropicalMax w₁ w₂) w₃ = tropicalMax w₁ (tropicalMax w₂ w₃) :=
  ⟨by simp [tropicalMin, min_comm], by simp [tropicalMin, min_assoc],
    by simp [tropicalMax, max_comm], by simp [tropicalMax, max_assoc]⟩

private lemma map_tropicalMinMax {f : DualNumber ℝ → DualNumber ℝ}
    (hf : ∀ w₁ w₂, tropicalLe (f w₁) (f w₂) ↔ tropicalLe w₁ w₂) (w₁ w₂ : DualNumber ℝ) :
    f (tropicalMin w₁ w₂) = tropicalMin (f w₁) (f w₂) ∧
      f (tropicalMax w₁ w₂) = tropicalMax (f w₁) (f w₂) := by
  by_cases h : tropicalLe w₁ w₂
  · have h1 := (tropicalLe_iff_lex w₁ w₂).mp h
    have h2 := (tropicalLe_iff_lex (f w₁) (f w₂)).mp ((hf w₁ w₂).mpr h)
    simp [tropicalMin, tropicalMax, min_eq_left h1, min_eq_left h2, max_eq_right h1,
      max_eq_right h2]
  · have h1 : dualTropicalLexEquiv w₂ ≤ dualTropicalLexEquiv w₁ :=
      le_of_not_ge ((tropicalLe_iff_lex w₁ w₂).not.mp h)
    have h2 : dualTropicalLexEquiv (f w₂) ≤ dualTropicalLexEquiv (f w₁) :=
      le_of_not_ge ((tropicalLe_iff_lex (f w₁) (f w₂)).not.mp (mt (hf w₁ w₂).mp h))
    simp [tropicalMin, tropicalMax, min_eq_right h1, min_eq_right h2, max_eq_left h1,
      max_eq_left h2]

/-- Positive $N$-parabolic scalar multiplication distributes over `tropicalMin` and `tropicalMax`.
-/
theorem parabolicSMulN_tropical {a : ℝ} (ha : 0 < a) (w₁ w₂ : DualNumber ℝ) :
    parabolicSMulN a (tropicalMin w₁ w₂) =
        tropicalMin (parabolicSMulN a w₁) (parabolicSMulN a w₂) ∧
      parabolicSMulN a (tropicalMax w₁ w₂) =
        tropicalMax (parabolicSMulN a w₁) (parabolicSMulN a w₂) := by
  refine map_tropicalMinMax (fun z₁ z₂ ↦ ?_) w₁ w₂
  simp only [tropicalLe, fst_parabolicSMulN, snd_parabolicSMulN]
  refine or_congr Iff.rfl ⟨fun ⟨hu, hv⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, ?_⟩⟩
  · rw [hu] at hv; exact le_of_mul_le_mul_left (by linarith) ha
  · rw [hu]; linarith [mul_le_mul_of_nonneg_left hv ha.le]

/-- Positive $N'$-parabolic scalar multiplication distributes over `tropicalMin` and `tropicalMax`.
-/
theorem parabolicSMulNPrime_tropical {a : ℝ} (ha : 0 < a) (w₁ w₂ : DualNumber ℝ) :
    parabolicSMulNPrime a (tropicalMin w₁ w₂) =
        tropicalMin (parabolicSMulNPrime a w₁) (parabolicSMulNPrime a w₂) ∧
      parabolicSMulNPrime a (tropicalMax w₁ w₂) =
        tropicalMax (parabolicSMulNPrime a w₁) (parabolicSMulNPrime a w₂) := by
  refine map_tropicalMinMax (fun z₁ z₂ ↦ ?_) w₁ w₂
  simp only [tropicalLe, fst_parabolicSMulNPrime, snd_parabolicSMulNPrime, sub_le_sub_iff_right,
    div_le_div_iff_of_pos_right ha, add_le_add_iff_right]

/-- `parabolicRotN t` preserves `tropicalLt` and distributes over `tropicalMin` and `tropicalMax`.
-/
theorem parabolicRotN_tropical (t : ℝ) (w₁ w₂ : DualNumber ℝ) :
    (tropicalLt (parabolicRotN t w₁) (parabolicRotN t w₂) ↔ tropicalLt w₁ w₂) ∧
      parabolicRotN t (tropicalMin w₁ w₂) =
        tropicalMin (parabolicRotN t w₁) (parabolicRotN t w₂) ∧
      parabolicRotN t (tropicalMax w₁ w₂) =
        tropicalMax (parabolicRotN t w₁) (parabolicRotN t w₂) := by
  refine ⟨?_, map_tropicalMinMax (fun z₁ z₂ ↦ ?_) w₁ w₂⟩
  · simp only [tropicalLt, fst_parabolicRotN, snd_parabolicRotN, add_lt_add_iff_right, add_left_inj]
    exact or_congr Iff.rfl
      ⟨fun ⟨hu, hv⟩ ↦ ⟨hu, by rw [hu] at hv; linarith⟩,
        fun ⟨hu, hv⟩ ↦ ⟨hu, by rw [hu]; linarith⟩⟩
  · simp only [tropicalLe, fst_parabolicRotN, snd_parabolicRotN, add_lt_add_iff_right, add_left_inj]
    exact or_congr Iff.rfl
      ⟨fun ⟨hu, hv⟩ ↦ ⟨hu, by rw [hu] at hv; linarith⟩,
        fun ⟨hu, hv⟩ ↦ ⟨hu, by rw [hu]; linarith⟩⟩

/-- `parabolicRotNPrime t` distributes over `tropicalMin` and `tropicalMax` when
$1 + t u_1 > 0$ and $1 + t u_2 > 0$. -/
theorem parabolicRotNPrime_tropical {t : ℝ} {w₁ w₂ : DualNumber ℝ}
    (h₁ : 0 < 1 + t * w₁.fst) (h₂ : 0 < 1 + t * w₂.fst) :
    parabolicRotNPrime t (tropicalMin w₁ w₂) =
        tropicalMin (parabolicRotNPrime t w₁) (parabolicRotNPrime t w₂) ∧
      parabolicRotNPrime t (tropicalMax w₁ w₂) =
        tropicalMax (parabolicRotNPrime t w₁) (parabolicRotNPrime t w₂) := by
  have hle : tropicalLe (parabolicRotNPrime t w₁) (parabolicRotNPrime t w₂) ↔
      tropicalLe w₁ w₂ := by
    simp only [tropicalLe, fst_parabolicRotNPrime, snd_parabolicRotNPrime h₁.ne',
      snd_parabolicRotNPrime h₂.ne', div_lt_div_iff₀ h₁ h₂]
    have hlt : w₁.fst * (1 + t * w₂.fst) < w₂.fst * (1 + t * w₁.fst) ↔ w₁.fst < w₂.fst :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have heq : w₁.fst / (1 + t * w₁.fst) = w₂.fst / (1 + t * w₂.fst) ↔ w₁.fst = w₂.fst := by
      rw [div_eq_div_iff h₁.ne' h₂.ne']
      exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]⟩
    rw [hlt, heq]
    refine or_congr Iff.rfl ⟨fun ⟨hu, hv⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, ?_⟩⟩
    · rw [hu, div_le_div_iff_of_pos_right (sq_pos_of_pos h₂)] at hv; linarith
    · rw [hu, div_le_div_iff_of_pos_right (sq_pos_of_pos h₂)]; linarith
  by_cases h : tropicalLe w₁ w₂
  · have hc1 := (tropicalLe_iff_lex w₁ w₂).mp h
    have hc2 := (tropicalLe_iff_lex _ _).mp (hle.mpr h)
    simp [tropicalMin, tropicalMax, min_eq_left hc1, min_eq_left hc2, max_eq_right hc1,
      max_eq_right hc2]
  · have hc1 : dualTropicalLexEquiv w₂ ≤ dualTropicalLexEquiv w₁ :=
      le_of_not_ge ((tropicalLe_iff_lex w₁ w₂).not.mp h)
    have hc2 : dualTropicalLexEquiv (parabolicRotNPrime t w₂) ≤
        dualTropicalLexEquiv (parabolicRotNPrime t w₁) :=
      le_of_not_ge ((tropicalLe_iff_lex _ _).not.mp (mt hle.mp h))
    simp [tropicalMin, tropicalMax, min_eq_right hc1, min_eq_right hc2, max_eq_left hc1,
      max_eq_left hc2]


end Papers.arxiv_0909_4464

end
