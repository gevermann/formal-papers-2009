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

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Papers.arxiv_0909_4464.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Matrix.Compatibility
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility

/-!
# Subgroups of `SL(2, ℝ)`, Matrix Exponentials, and One-Parameter Conjugacy

Section 1 of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced Representations and
Hypercomplex Numbers* (`arXiv:0909.4464`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_0909_4464.iwasawa_param_exists`, `iwasawa_param_unique`,
  `iwasawa_subgroup_existsUnique`: parameter and subgroup Iwasawa decompositions of `SL(2, ℝ)`.
* `Papers.arxiv_0909_4464.traceless_sq_eq_neg_det_smul`, `traceless_mk_sq_and_neg_det`,
  `exp_smul_traceless_neg_sq`, `exp_smul_traceless_zero`, `exp_smul_traceless_pos_sq`: traceless
  $2 \times 2$ matrix squares and closed-form matrix exponentials.
* `Papers.arxiv_0909_4464.coe_matA_eq_exp`, `coe_matN_eq_exp`, `coe_matK_eq_exp`,
  `coe_matAPrime_eq_exp`, `coe_matNPrime_eq_exp`, `exists_sl2_generator_of_oneParameterSubgroup`,
  `oneParameterSubgroup_conj_classification`: exponential formulas and conjugacy classification of
  nontrivial continuous one-parameter subgroups of `SL(2, ℝ)`, together with pairwise non-conjugacy
  of $A, N, K$ and explicit conjugacies $A \sim A'$ and $N \sim N'$.

## Source correspondence

* `eph-wheel-mi.tex`, `arXiv:0909.4464`, Section 1
  (`\eqref{eq:iwasawa-decomp}`–`\eqref{eq:np-subgroup}`, Example 3,
  lines 162–264).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0909_4464

open Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-! ### 1. Iwasawa decomposition, matrix exponentials, and subgroup classification -/

private lemma sl2_det_eq (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe; rwa [Matrix.det_fin_two] at h

private lemma sl2_lie_diag (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    (X : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -(X : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  have h := LieAlgebra.SpecialLinear.mem_sl_iff.mp X.2
  rw [Matrix.trace_fin_two] at h; linarith

private lemma mat2_eq_of_iff (M : Matrix (Fin 2) (Fin 2) ℝ) {a b c d : ℝ} :
    M = Matrix.of ![![a, b], ![c, d]] ↔ M 0 0 = a ∧ M 0 1 = b ∧ M 1 0 = c ∧ M 1 1 = d := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

private lemma of_mul_of (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂],
        ![c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma mat_mul_of (M : Matrix (Fin 2) (Fin 2) ℝ) (a₂ b₂ c₂ d₂ : ℝ) :
    M * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![M 0 0 * a₂ + M 0 1 * c₂, M 0 0 * b₂ + M 0 1 * d₂],
        ![M 1 0 * a₂ + M 1 1 * c₂, M 1 0 * b₂ + M 1 1 * d₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma of_mul_mat (a₁ b₁ c₁ d₁ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] * M =
      Matrix.of ![![a₁ * M 0 0 + b₁ * M 1 0, a₁ * M 0 1 + b₁ * M 1 1],
        ![c₁ * M 0 0 + d₁ * M 1 0, c₁ * M 0 1 + d₁ * M 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma of_eq_of_iff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] = Matrix.of ![![a₂, b₂], ![c₂, d₂]] ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨fun h ↦ ⟨congr_fun (congr_fun h 0) 0, congr_fun (congr_fun h 0) 1,
    congr_fun (congr_fun h 1) 0, congr_fun (congr_fun h 1) 1⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ by rw [h1, h2, h3, h4]⟩

private lemma lower_row_sq_pos (g : SL(2, ℝ)) : 0 < g 1 0 ^ 2 + g 1 1 ^ 2 := by
  by_contra h
  have hc : g 1 0 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  have hd : g 1 1 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  have hdet := sl2_det_eq g
  rw [hc, hd] at hdet; norm_num at hdet

/-- Explicit parameter form of the $\mathrm{SL}_2(\mathbb{R})$ Iwasawa decomposition $g = A N K$
with $\alpha > 0$, $\nu \in \mathbb{R}$, and $\phi \in (-\pi, \pi]$. -/
theorem iwasawa_param_exists (g : SL(2, ℝ)) :
    ∃ α > 0, ∃ ν : ℝ, ∃ φ ∈ Set.Ioc (-Real.pi) Real.pi,
      (g : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![α, 0], ![0, α⁻¹]] * Matrix.of ![![1, ν], ![0, 1]] *
          Matrix.of ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]] := by
  have hsq : 0 < g 1 0 ^ 2 + g 1 1 ^ 2 := lower_row_sq_pos g
  set r := Real.sqrt (g 1 0 ^ 2 + g 1 1 ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hsq
  have hr_sq : r ^ 2 = g 1 0 ^ 2 + g 1 1 ^ 2 := Real.sq_sqrt hsq.le
  set z : ℂ := ⟨g 1 1, -g 1 0⟩
  have hnorm : ‖z‖ = r := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; exact congrArg Real.sqrt (by simp [z]; ring)
  have hz_ne : z ≠ 0 := fun hz ↦ hr.ne' (by simpa [hz] using hnorm.symm)
  refine ⟨r⁻¹, inv_pos.mpr hr, g 0 0 * g 1 0 + g 0 1 * g 1 1,
    Complex.arg z, Complex.arg_mem_Ioc z, ?_⟩
  have hcos : Real.cos (Complex.arg z) = g 1 1 / r := by rw [Complex.cos_arg hz_ne, hnorm]
  have hsin : Real.sin (Complex.arg z) = -g 1 0 / r := by rw [Complex.sin_arg, hnorm]
  have hdet := sl2_det_eq g
  rw [of_mul_of, of_mul_of, mat2_eq_of_iff, hcos, hsin, inv_inv]
  refine ⟨?_, ?_, by field_simp [hr.ne']; ring, by field_simp [hr.ne']; ring⟩ <;>
    field_simp [hr.ne']
  · linear_combination g 0 0 * hr_sq + g 1 1 * hdet
  · linear_combination g 0 1 * hr_sq - g 1 0 * hdet

/-- Uniqueness of the explicit parameters $(\alpha, \nu, \phi)$ in the $\mathrm{SL}_2(\mathbb{R})$
Iwasawa decomposition with $\alpha > 0$ and $\phi \in (-\pi, \pi]$. -/
theorem iwasawa_param_unique {α₁ α₂ ν₁ ν₂ φ₁ φ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hφ₁ : φ₁ ∈ Set.Ioc (-Real.pi) Real.pi) (hφ₂ : φ₂ ∈ Set.Ioc (-Real.pi) Real.pi)
    (heq :
      Matrix.of ![![α₁, 0], ![0, α₁⁻¹]] * Matrix.of ![![1, ν₁], ![0, 1]] *
          Matrix.of ![![Real.cos φ₁, Real.sin φ₁], ![-Real.sin φ₁, Real.cos φ₁]] =
        Matrix.of ![![α₂, 0], ![0, α₂⁻¹]] * Matrix.of ![![1, ν₂], ![0, 1]] *
          Matrix.of ![![Real.cos φ₂, Real.sin φ₂], ![-Real.sin φ₂, Real.cos φ₂]]) :
    α₁ = α₂ ∧ ν₁ = ν₂ ∧ φ₁ = φ₂ := by
  rw [of_mul_of, of_mul_of, of_mul_of, of_mul_of, of_eq_of_iff] at heq
  obtain ⟨h00, h01, h10, h11⟩ := heq
  have hα_sq : (α₁⁻¹) ^ 2 = (α₂⁻¹) ^ 2 := by
    have hsq12 := congrArg₂ (fun x y : ℝ ↦ x ^ 2 + y ^ 2) h10 h11
    linear_combination hsq12 - (α₁⁻¹) ^ 2 * Real.sin_sq_add_cos_sq φ₁ +
      (α₂⁻¹) ^ 2 * Real.sin_sq_add_cos_sq φ₂
  have hα : α₁ = α₂ :=
    inv_injective ((sq_eq_sq₀ (inv_nonneg.mpr hα₁.le) (inv_nonneg.mpr hα₂.le)).mp hα_sq)
  subst hα
  have hcos : Real.cos φ₁ = Real.cos φ₂ := mul_left_cancel₀ (inv_ne_zero hα₁.ne') (by linarith)
  have hsin : Real.sin φ₁ = Real.sin φ₂ :=
    mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hα₁.ne')) (by linarith)
  have hφ : φ₁ = φ₂ := by
    have hc : Complex.cos φ₁ + Complex.sin φ₁ * Complex.I =
        Complex.cos φ₂ + Complex.sin φ₂ * Complex.I := by
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rw [← Complex.arg_cos_add_sin_mul_I hφ₁, ← Complex.arg_cos_add_sin_mul_I hφ₂, hc]
  subst hφ
  refine ⟨rfl, mul_left_cancel₀ hα₁.ne' ?_, rfl⟩
  linear_combination -Real.sin φ₁ * h00 + Real.cos φ₁ * h01 -
    (α₁ * ν₁ - α₁ * ν₂) * Real.sin_sq_add_cos_sq φ₁

/-- Subgroup existence and uniqueness of the $\mathrm{SL}_2(\mathbb{R})$ Iwasawa decomposition
$G = A N K$. -/
theorem iwasawa_subgroup_existsUnique (g : SL(2, ℝ)) :
    ∃! x : subgroupA × subgroupN × subgroupK, (x.1 : SL(2, ℝ)) * x.2.1 * x.2.2 = g := by
  obtain ⟨α, hα, ν, φ, hφ, hg⟩ := iwasawa_param_exists g
  have hmatA : (matA (Real.log α) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![α, 0], ![0, α⁻¹]] := by rw [coe_matA, Real.exp_neg, Real.exp_log hα]
  refine ⟨(⟨matA (Real.log α), mem_subgroupA_iff.mpr ⟨Real.log α, rfl⟩⟩,
      ⟨matN ν, mem_subgroupN_iff.mpr ⟨ν, rfl⟩⟩,
      ⟨matK φ, mem_subgroupK_iff.mpr ⟨φ, rfl⟩⟩), ?_, ?_⟩
  · apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      hmatA, coe_matN, coe_matK, ← hg]
  · rintro ⟨a', n', k'⟩ hprod
    obtain ⟨t, ht⟩ := mem_subgroupA_iff.mp a'.2
    obtain ⟨ν', hν'⟩ := mem_subgroupN_iff.mp n'.2
    obtain ⟨θ, hθ⟩ := mem_subgroupK_iff.mp k'.2
    set w : ℂ := Complex.cos θ + Complex.sin θ * Complex.I
    have hw_norm : ‖w‖ = 1 := Complex.norm_cos_add_sin_mul_I θ
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
    set φ' := Complex.arg w
    have hw_re : w.re = Real.cos θ := by simp [w, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hw_im : w.im = Real.sin θ := by simp [w, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hk' : ((k' : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![Real.cos φ', Real.sin φ'], ![-Real.sin φ', Real.cos φ']] := by
      have hcos' : Real.cos φ' = Real.cos θ := by
        rw [Complex.cos_arg hw_ne, hw_norm, hw_re, div_one]
      have hsin' : Real.sin φ' = Real.sin θ := by rw [Complex.sin_arg, hw_norm, hw_im, div_one]
      rw [← hθ, coe_matK, hcos', hsin']
    have ha' : ((a' : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![Real.exp t, 0], ![0, (Real.exp t)⁻¹]] := by rw [← ht, coe_matA, Real.exp_neg]
    have hn' : ((n' : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, ν'], ![0, 1]] := by
      rw [← hν', coe_matN]
    have heq :
        Matrix.of ![![Real.exp t, 0], ![0, (Real.exp t)⁻¹]] * Matrix.of ![![1, ν'], ![0, 1]] *
            Matrix.of ![![Real.cos φ', Real.sin φ'], ![-Real.sin φ', Real.cos φ']] =
          Matrix.of ![![α, 0], ![0, α⁻¹]] * Matrix.of ![![1, ν], ![0, 1]] *
            Matrix.of ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]] := by
      rw [← ha', ← hn', ← hk', ← Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, congrArg Subtype.val hprod, hg]
    obtain ⟨hα_eq, rfl, rfl⟩ :=
      iwasawa_param_unique (Real.exp_pos t) hα (Complex.arg_mem_Ioc w) hφ heq
    exact Prod.ext (Subtype.ext (Subtype.ext (by rw [ha', hmatA, hα_eq])))
      (Prod.ext (Subtype.ext hν'.symm) (Subtype.ext (Subtype.ext (by rw [hk', coe_matK]))))

section MatrixExpHelper

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma linear_comb_eq_exp_smul_aux (X : Matrix (Fin 2) (Fin 2) ℝ) (c₁ c₂ : ℝ → ℝ)
    (hc₁0 : c₁ 0 = 1) (hc₂0 : c₂ 0 = 0)
    (hc₁_cont : Continuous c₁) (hc₂_cont : Continuous c₂)
    (hc₁_deriv : HasDerivAt c₁ 0 0) (hc₂_deriv : HasDerivAt c₂ 1 0)
    (hmul : ∀ s t : ℝ,
      c₁ (s + t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + c₂ (s + t) • X =
        (c₁ s • 1 + c₂ s • X) * (c₁ t • 1 + c₂ t • X))
    (t : ℝ) :
    NormedSpace.exp (t • X) = c₁ t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + c₂ t • X := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ c₁ s • 1 + c₂ s • X
  have hM0 : M 0 = 1 := by simp [M, hc₁0, hc₂0]
  have hM_mul (s r : ℝ) : M s * M r = M (s + r) := (hmul s r).symm
  let u : ℝ → (Matrix (Fin 2) (Fin 2) ℝ)ˣ := fun s ↦
    ⟨M s, M (-s), by rw [hM_mul, add_neg_cancel, hM0], by rw [hM_mul, neg_add_cancel, hM0]⟩
  have hu_cont : Continuous u :=
    Units.isOpenEmbedding_val.continuous_iff.mpr
      ((hc₁_cont.smul continuous_const).add (hc₂_cont.smul continuous_const))
  let φ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    { toFun := fun x ↦ u (Multiplicative.toAdd x)
      map_one' := Units.ext hM0
      map_mul' := fun x y ↦ Units.ext (hmul (Multiplicative.toAdd x) (Multiplicative.toAdd y))
      continuous_toFun := hu_cont.comp continuous_toAdd }
  have hderiv : HasDerivAt (fun s : ℝ ↦ (φ (Multiplicative.ofAdd s) : Matrix (Fin 2) (Fin 2) ℝ))
      X 0 := by
    change HasDerivAt M X 0
    have hd := (hc₁_deriv.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (hc₂_deriv.smul_const X)
    rwa [zero_smul, one_smul, zero_add] at hd
  have hφ := TauCeti.continuousMonoidHom_eq_expUnitHom_of_hasDerivAt φ X hderiv
  have ht := congrArg Units.val (DFunLike.congr_fun hφ (Multiplicative.ofAdd t))
  rw [TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] at ht
  exact ht.symm

end MatrixExpHelper

private lemma linear_comb_eq_exp_smul (X : Matrix (Fin 2) (Fin 2) ℝ) (c₁ c₂ : ℝ → ℝ)
    (hc₁0 : c₁ 0 = 1) (hc₂0 : c₂ 0 = 0)
    (hc₁_cont : Continuous c₁) (hc₂_cont : Continuous c₂)
    (hc₁_deriv : HasDerivAt c₁ 0 0) (hc₂_deriv : HasDerivAt c₂ 1 0)
    (hmul : ∀ s t : ℝ,
      c₁ (s + t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + c₂ (s + t) • X =
        (c₁ s • 1 + c₂ s • X) * (c₁ t • 1 + c₂ t • X))
    (t : ℝ) :
    NormedSpace.exp (t • X) = c₁ t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + c₂ t • X :=
  linear_comb_eq_exp_smul_aux X c₁ c₂ hc₁0 hc₂0 hc₁_cont hc₂_cont hc₁_deriv hc₂_deriv hmul t

private lemma smul_one_add_smul_mul (X : Matrix (Fin 2) (Fin 2) ℝ) (a b c d : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X) * (c • 1 + d • X) =
      (a * c) • 1 + (a * d + b * c) • X + (b * d) • (X * X) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The square of any traceless $2 \times 2$ real matrix $X$ equals $(-\det X) I$. -/
theorem traceless_sq_eq_neg_det_smul {X : Matrix (Fin 2) (Fin 2) ℝ} (htr : X.trace = 0) :
    X ^ 2 = (-X.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.trace_fin_two] at htr
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, sq, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.det_fin_two, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, smul_eq_mul, mul_one, mul_zero]
  · linear_combination X 0 0 * htr
  · linear_combination X 0 1 * htr
  · linear_combination X 1 0 * htr
  · linear_combination X 1 1 * htr

/-- Explicit traceless $2 \times 2$ identity $a^2 + b c = -\det X$ and $X^2 = (a^2 + b c) I$ for
$X = \begin{pmatrix} a & b \\ c & -a \end{pmatrix}$. -/
theorem traceless_mk_sq_and_neg_det (a b c : ℝ) :
    a ^ 2 + b * c = -(Matrix.of ![![a, b], ![c, -a]]).det ∧
      (Matrix.of ![![a, b], ![c, -a]]) ^ 2 =
        (a ^ 2 + b * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdet : a ^ 2 + b * c = -(Matrix.of ![![a, b], ![c, -a]]).det := by
    rw [Matrix.det_fin_two_of]; ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact traceless_sq_eq_neg_det_smul (by rw [Matrix.trace_fin_two_of]; ring)

/-- Elliptic closed-form exponential $\exp(t X) = \cos(r t) I + \frac{\sin(r t)}{r} X$ for a
traceless $2 \times 2$ real matrix with $-\det X = -r^2 < 0$. -/
theorem exp_smul_traceless_neg_sq {X : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} (htr : X.trace = 0)
    (hr : 0 < r) (hdet : -X.det = -r ^ 2) (t : ℝ) :
    NormedSpace.exp (t • X) = Real.cos (r * t) • 1 + (Real.sin (r * t) / r) • X := by
  have hX2 : X * X = (-r ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← sq, traceless_sq_eq_neg_det_smul htr, hdet]
  refine linear_comb_eq_exp_smul X (fun s ↦ Real.cos (r * s)) (fun s ↦ Real.sin (r * s) / r)
    (by simp) (by simp) (by fun_prop) (by fun_prop)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).cos)
    (by simpa [div_self hr.ne'] using (((hasDerivAt_id (0 : ℝ)).const_mul r).sin).div_const r)
    (fun s u ↦ ?_) t
  rw [smul_one_add_smul_mul, hX2, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Real.cos_add, Real.sin_add]
  field_simp [hr.ne']; ring

/-- Parabolic closed-form exponential $\exp(t X) = I + t X$ for a nilpotent traceless $2 \times 2$
real matrix with $-\det X = 0$. -/
theorem exp_smul_traceless_zero {X : Matrix (Fin 2) (Fin 2) ℝ} (htr : X.trace = 0)
    (hdet : -X.det = 0) (t : ℝ) :
    NormedSpace.exp (t • X) = 1 + t • X := by
  have hX2 : X * X = 0 := by rw [← sq, traceless_sq_eq_neg_det_smul htr, hdet, zero_smul]
  have h := linear_comb_eq_exp_smul X (fun _ ↦ 1) id rfl rfl continuous_const continuous_id
    (hasDerivAt_const 0 1) (hasDerivAt_id 0)
    (fun s u ↦ by rw [smul_one_add_smul_mul, hX2]; simp [add_comm]) t
  rwa [one_smul] at h

/-- Hyperbolic closed-form exponential $\exp(t X) = \cosh(r t) I + \frac{\sinh(r t)}{r} X$ for a
traceless $2 \times 2$ real matrix with $-\det X = r^2 > 0$. -/
theorem exp_smul_traceless_pos_sq {X : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} (htr : X.trace = 0)
    (hr : 0 < r) (hdet : -X.det = r ^ 2) (t : ℝ) :
    NormedSpace.exp (t • X) = Real.cosh (r * t) • 1 + (Real.sinh (r * t) / r) • X := by
  have hX2 : X * X = (r ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← sq, traceless_sq_eq_neg_det_smul htr, hdet]
  refine linear_comb_eq_exp_smul X (fun s ↦ Real.cosh (r * s)) (fun s ↦ Real.sinh (r * s) / r)
    (by simp) (by simp) (by fun_prop) (by fun_prop)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).cosh)
    (by simpa [div_self hr.ne'] using (((hasDerivAt_id (0 : ℝ)).const_mul r).sinh).div_const r)
    (fun s u ↦ ?_) t
  rw [smul_one_add_smul_mul, hX2, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Real.cosh_add,
    Real.sinh_add]
  field_simp [hr.ne']; ring

/-- Matrix exponential representation of the diagonal hyperbolic element `matA t`. -/
theorem coe_matA_eq_exp (t : ℝ) :
    (matA t : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (Matrix.of ![![t, 0], ![0, -t]]) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  have hsmul : Matrix.of ![![t, 0], ![0, -t]] = t • X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  rw [hsmul, exp_smul_traceless_pos_sq (r := 1) (by simp [X, Matrix.trace_fin_two_of]) zero_lt_one
    (by simp [X, Matrix.det_fin_two_of]) t, coe_matA]
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Real.cosh_eq, Real.sinh_eq] <;> ring

/-- Matrix exponential representation of the upper unitriangular element `matN t`. -/
theorem coe_matN_eq_exp (t : ℝ) :
    (matN t : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (Matrix.of ![![0, t], ![0, 0]]) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hsmul : Matrix.of ![![0, t], ![0, 0]] = t • X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  rw [hsmul, exp_smul_traceless_zero (by simp [X, Matrix.trace_fin_two_of])
    (by simp [X, Matrix.det_fin_two_of]) t, coe_matN]
  ext i j; fin_cases i <;> fin_cases j <;> simp [X]

/-- Matrix exponential representation of the rotation element `matK t`. -/
theorem coe_matK_eq_exp (t : ℝ) :
    (matK t : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (Matrix.of ![![0, t], ![-t, 0]]) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  have hsmul : Matrix.of ![![0, t], ![-t, 0]] = t • X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  rw [hsmul, exp_smul_traceless_neg_sq (r := 1) (by simp [X, Matrix.trace_fin_two_of]) zero_lt_one
    (by simp [X, Matrix.det_fin_two_of]) t, coe_matK]
  ext i j; fin_cases i <;> fin_cases j <;> simp [X]

/-- Matrix exponential representation of the symmetric hyperbolic element `matAPrime t`. -/
theorem coe_matAPrime_eq_exp (t : ℝ) :
    (matAPrime t : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (Matrix.of ![![0, t], ![t, 0]]) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hsmul : Matrix.of ![![0, t], ![t, 0]] = t • X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  rw [hsmul, exp_smul_traceless_pos_sq (r := 1) (by simp [X, Matrix.trace_fin_two_of]) zero_lt_one
    (by simp [X, Matrix.det_fin_two_of]) t, coe_matAPrime]
  ext i j; fin_cases i <;> fin_cases j <;> simp [X]

/-- Matrix exponential representation of the lower unitriangular element `matNPrime t`. -/
theorem coe_matNPrime_eq_exp (t : ℝ) :
    (matNPrime t : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (Matrix.of ![![0, 0], ![t, 0]]) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  have hsmul : Matrix.of ![![0, 0], ![t, 0]] = t • X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  rw [hsmul, exp_smul_traceless_zero (by simp [X, Matrix.trace_fin_two_of])
    (by simp [X, Matrix.det_fin_two_of]) t, coe_matNPrime]
  ext i j; fin_cases i <;> fin_cases j <;> simp [X]

section OneParameterClassification

open scoped Matrix.Norms.Operator ContDiff Manifold
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma exists_sl2_generator_aux
    (φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) (hφ : φ ≠ 1) :
    ∃ X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ, X ≠ 0 ∧
      ∀ t : ℝ, (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) =
        NormedSpace.exp (t • (X : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let ψ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    { toFun := fun x ↦ toGL (φ x)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp
      continuous_toFun := continuous_toGL.comp φ.continuous }
  obtain ⟨D, hD⟩ :=
    oneParameterSubgroup_surjective (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ψ
  set A : Matrix (Fin 2) (Fin 2) ℝ := unitsLieAlgebraEquiv D
  have hψ : ψ = TauCeti.expUnitHom A := by rw [← hD, oneParameterSubgroup_eq_expUnitHom]
  have hA_exp (t : ℝ) :
      (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (t • A) := by
    have ht := congrArg Units.val (DFunLike.congr_fun hψ (Multiplicative.ofAdd t))
    rw [TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] at ht
    exact ht
  have hA_sl : A ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    (Matrix.forall_det_exp_smul_eq_one_iff_mem_sl A).mp
      fun t ↦ (hA_exp t) ▸ (φ (Multiplicative.ofAdd t)).det_coe
  refine ⟨⟨A, hA_sl⟩, fun h0 ↦ hφ ?_, hA_exp⟩
  apply ContinuousMonoidHom.ext; intro x; apply Subtype.ext
  have hx := hA_exp (Multiplicative.toAdd x)
  have hA0 : A = 0 := congrArg Subtype.val h0
  rw [ofAdd_toAdd, hA0, smul_zero, NormedSpace.exp_zero] at hx
  exact hx

end OneParameterClassification

/-- Every nontrivial continuous one-parameter subgroup of $\mathrm{SL}_2(\mathbb{R})$ is the
exponential of a nonzero Lie-algebra element $X \in \mathfrak{sl}_2(\mathbb{R})$. -/
theorem exists_sl2_generator_of_oneParameterSubgroup
    (φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) (hφ : φ ≠ 1) :
    ∃ X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ, X ≠ 0 ∧
      ∀ t : ℝ, (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) =
        NormedSpace.exp (t • (X : Matrix (Fin 2) (Fin 2) ℝ)) :=
  exists_sl2_generator_aux φ hφ

private lemma conj_exp_range_eq {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {X Y : Matrix (Fin 2) (Fin 2) ℝ} {F : ℝ → SL(2, ℝ)} {H : Subgroup SL(2, ℝ)}
    (hφ : ∀ t : ℝ, (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • X))
    (hF : ∀ t : ℝ, (F t : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (t • Y))
    (hH : ∀ x : SL(2, ℝ), x ∈ H ↔ ∃ t : ℝ, F t = x)
    {g : SL(2, ℝ)} {c : ℝ} (hc : c ≠ 0)
    (hgX : (g : Matrix (Fin 2) (Fin 2) ℝ) * X = (c • Y) * (g : Matrix (Fin 2) (Fin 2) ℝ)) :
    Subgroup.map (MulAut.conj g) φ.toMonoidHom.range = H := by
  have hconj : (g : Matrix (Fin 2) (Fin 2) ℝ) * X * (g⁻¹ : SL(2, ℝ)) = c • Y := by
    rw [hgX, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, coe_one,
      Matrix.mul_one]
  have hstep (t : ℝ) : MulAut.conj g (φ (Multiplicative.ofAdd t)) = F (c * t) := by
    apply Subtype.ext
    let U : GL (Fin 2) ℝ := toGL g
    have hU : (U : Matrix (Fin 2) (Fin 2) ℝ) = g := rfl
    have hUi : (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = (g⁻¹ : SL(2, ℝ)) := rfl
    calc
      ((MulAut.conj g (φ (Multiplicative.ofAdd t)) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
          = (U : Matrix (Fin 2) (Fin 2) ℝ) * NormedSpace.exp (t • X) * ↑U⁻¹ := by
            simp [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, hφ t, hU, hUi]
      _ = NormedSpace.exp ((U : Matrix (Fin 2) (Fin 2) ℝ) * (t • X) * ↑U⁻¹) :=
            (Matrix.exp_units_conj U (t • X)).symm
      _ = NormedSpace.exp ((c * t) • Y) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, hU, hUi, hconj, smul_smul, mul_comm]
      _ = (F (c * t) : Matrix (Fin 2) (Fin 2) ℝ) := (hF (c * t)).symm
  ext x
  rw [Subgroup.mem_map, hH]
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨c * Multiplicative.toAdd m, (hstep (Multiplicative.toAdd m)).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨φ (Multiplicative.ofAdd (s / c)), ⟨Multiplicative.ofAdd (s / c), rfl⟩, ?_⟩
    simpa [mul_div_cancel₀ s hc] using hstep (s / c)

/-- A continuous one-parameter subgroup generated by $X \in \mathfrak{sl}_2(\mathbb{R})$ with
$-\det X < 0$ is conjugate in $\mathrm{SL}_2(\mathbb{R})$ to $K$. -/
theorem oneParameterSubgroup_conj_subgroupK
    {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ}
    (hφ : ∀ t : ℝ, (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • (X : Matrix (Fin 2) (Fin 2) ℝ)))
    (hdet : -(X : Matrix (Fin 2) (Fin 2) ℝ).det < 0) :
    ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g) φ.toMonoidHom.range = subgroupK := by
  have hM11 := sl2_lie_diag X
  have hdet_pos : 0 < (X : Matrix (Fin 2) (Fin 2) ℝ).det := by linarith
  set r := Real.sqrt (X : Matrix (Fin 2) (Fin 2) ℝ).det
  have hr : 0 < r := Real.sqrt_pos.mpr hdet_pos
  have hr_sq : r ^ 2 = (X : Matrix (Fin 2) (Fin 2) ℝ).det := Real.sq_sqrt hdet_pos.le
  set a := (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (X : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (X : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  have hrel : a ^ 2 + b * c = -r ^ 2 := by rw [hr_sq, Matrix.det_fin_two, hM11]; ring
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    nlinarith [show a ^ 2 = -r ^ 2 by simpa [hc0] using hrel, sq_nonneg a, sq_pos_of_pos hr]
  set p := Real.sqrt (|c| / r)
  have hp : 0 < p := Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hc_ne) hr)
  have hp_sq : p ^ 2 = |c| / r := Real.sq_sqrt (div_nonneg (abs_nonneg _) hr.le)
  have hr_eq : r ^ 2 = c ^ 2 / p ^ 4 := by
    have hcr : |c| = p ^ 2 * r := by field_simp [hr.ne'] at hp_sq; linarith
    field_simp [hp.ne']; rw [← sq_abs c, hcr]; ring
  have hb_eq : b = (-r ^ 2 - a ^ 2) / c := by field_simp [hc_ne]; linear_combination hrel
  set q := -p * a / c
  have hdet_g : (Matrix.of ![![p, q], ![0, p⁻¹]]).det = 1 := by simp [Matrix.det_fin_two_of, hp.ne']
  let g : SL(2, ℝ) := ⟨Matrix.of ![![p, q], ![0, p⁻¹]], hdet_g⟩
  have hFK (t : ℝ) : (matK t : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]) := by
    rw [coe_matK_eq_exp]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨g, conj_exp_range_eq hφ hFK (fun _ ↦ mem_subgroupK_iff) (c := -(p⁻¹ ^ 2 * c))
    (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hp.ne')) hc_ne)) ?_⟩
  have hsmul : (-(p⁻¹ ^ 2 * c)) • Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] =
      Matrix.of ![![0, -(p⁻¹ ^ 2 * c)], ![p⁻¹ ^ 2 * c, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [show (g : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![p, q], ![0, p⁻¹]] from rfl,
    hsmul, of_mul_mat, of_mul_of, hM11, of_eq_of_iff]
  change p * a + q * c = _ ∧ p * b + q * -a = _ ∧ 0 * a + p⁻¹ * c = _ ∧ 0 * b + p⁻¹ * -a = _
  dsimp only [q]
  rw [hb_eq, hr_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hp.ne', hc_ne] <;> ring

/-- A continuous one-parameter subgroup generated by a nonzero $X \in \mathfrak{sl}_2(\mathbb{R})$
with $-\det X = 0$ is conjugate in $\mathrm{SL}_2(\mathbb{R})$ to $N$. -/
theorem oneParameterSubgroup_conj_subgroupN
    {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ} (hX : X ≠ 0)
    (hφ : ∀ t : ℝ, (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • (X : Matrix (Fin 2) (Fin 2) ℝ)))
    (hdet : -(X : Matrix (Fin 2) (Fin 2) ℝ).det = 0) :
    ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g) φ.toMonoidHom.range = subgroupN := by
  have hM11 := sl2_lie_diag X
  set a := (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (X : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (X : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  have hrel : a ^ 2 + b * c = 0 := by rw [Matrix.det_fin_two, hM11] at hdet; linarith
  have hFN (t : ℝ) : (matN t : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) := by
    rw [coe_matN_eq_exp]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  by_cases hc : c = 0
  · have ha0 : a = 0 := by nlinarith [show a ^ 2 = 0 by simpa [hc] using hrel]
    have hb : b ≠ 0 := fun hb0 ↦ hX (Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, ha0, hb0, hc, hM11]))
    refine ⟨1, conj_exp_range_eq hφ hFN (fun _ ↦ mem_subgroupN_iff) hb ?_⟩
    rw [coe_one, Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, ha0, hc, hM11]
  · have hb_eq : b = -a ^ 2 / c := by field_simp [hc]; linear_combination hrel
    set q := a / c
    have hdet_g : (Matrix.of ![![0, 1], ![-1, q]]).det = 1 := by simp [Matrix.det_fin_two_of]
    let g : SL(2, ℝ) := ⟨Matrix.of ![![0, 1], ![-1, q]], hdet_g⟩
    refine ⟨g, conj_exp_range_eq hφ hFN (fun _ ↦ mem_subgroupN_iff) (neg_ne_zero.mpr hc) ?_⟩
    have hsmul : (-c) • Matrix.of ![![(0 : ℝ), 1], ![0, 0]] =
        Matrix.of ![![0, -c], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [show (g : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 1], ![-1, q]] from rfl,
      hsmul, of_mul_mat, of_mul_of, hM11, of_eq_of_iff]
    change 0 * a + 1 * c = _ ∧ 0 * b + 1 * -a = _ ∧ -1 * a + q * c = _ ∧ -1 * b + q * -a = _
    dsimp only [q]
    rw [hb_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hc] <;> ring

/-- A continuous one-parameter subgroup generated by $X \in \mathfrak{sl}_2(\mathbb{R})$ with
$-\det X > 0$ is conjugate in $\mathrm{SL}_2(\mathbb{R})$ to $A$. -/
theorem oneParameterSubgroup_conj_subgroupA
    {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ}
    (hφ : ∀ t : ℝ, (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • (X : Matrix (Fin 2) (Fin 2) ℝ)))
    (hdet : 0 < -(X : Matrix (Fin 2) (Fin 2) ℝ).det) :
    ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g) φ.toMonoidHom.range = subgroupA := by
  have hM11 := sl2_lie_diag X
  set r := Real.sqrt (-(X : Matrix (Fin 2) (Fin 2) ℝ).det)
  have hr : 0 < r := Real.sqrt_pos.mpr hdet
  have hr_sq : r ^ 2 = -(X : Matrix (Fin 2) (Fin 2) ℝ).det := Real.sq_sqrt hdet.le
  set a := (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (X : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (X : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  have hrel : a ^ 2 + b * c = r ^ 2 := by rw [hr_sq, Matrix.det_fin_two, hM11]; ring
  have hFA (t : ℝ) : (matA t : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • Matrix.of ![![(1 : ℝ), 0], ![0, -1]]) := by
    rw [coe_matA_eq_exp]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  by_cases hc : c = 0
  · have ha : a ≠ 0 := fun ha0 ↦ (sq_pos_of_pos hr).ne (by simpa [hc, ha0] using hrel)
    set q := b / (2 * a)
    have hdet_g : (Matrix.of ![![1, q], ![0, 1]]).det = 1 := by simp [Matrix.det_fin_two_of]
    let g : SL(2, ℝ) := ⟨Matrix.of ![![1, q], ![0, 1]], hdet_g⟩
    refine ⟨g, conj_exp_range_eq hφ hFA (fun _ ↦ mem_subgroupA_iff) ha ?_⟩
    have hsmul : a • Matrix.of ![![(1 : ℝ), 0], ![0, -1]] = Matrix.of ![![a, 0], ![0, -a]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [show (g : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, q], ![0, 1]] from rfl,
      hsmul, of_mul_mat, of_mul_of, hM11, of_eq_of_iff]
    change 1 * a + q * c = _ ∧ 1 * b + q * -a = _ ∧ 0 * a + 1 * c = _ ∧ 0 * b + 1 * -a = _
    dsimp only [q]
    rw [hc]
    refine ⟨by ring, by field_simp [ha]; ring, by ring, by ring⟩
  · have hb_eq : b = (r ^ 2 - a ^ 2) / c := by field_simp [hc]; linear_combination hrel
    have hdet_g : (Matrix.of ![![1 / (2 * r), (r - a) / (2 * r * c)], ![-c, r + a]]).det = 1 := by
      rw [Matrix.det_fin_two_of]; field_simp [hr.ne', hc]; ring
    let g : SL(2, ℝ) := ⟨Matrix.of ![![1 / (2 * r), (r - a) / (2 * r * c)], ![-c, r + a]], hdet_g⟩
    refine ⟨g, conj_exp_range_eq hφ hFA (fun _ ↦ mem_subgroupA_iff) hr.ne' ?_⟩
    have hsmul : r • Matrix.of ![![(1 : ℝ), 0], ![0, -1]] = Matrix.of ![![r, 0], ![0, -r]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [show (g : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![1 / (2 * r), (r - a) / (2 * r * c)], ![-c, r + a]] from rfl,
      hsmul, of_mul_mat, of_mul_of, hM11, of_eq_of_iff]
    change 1 / (2 * r) * a + (r - a) / (2 * r * c) * c = _ ∧
      1 / (2 * r) * b + (r - a) / (2 * r * c) * -a = _ ∧
      -c * a + (r + a) * c = _ ∧ -c * b + (r + a) * -a = _
    rw [hb_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hr.ne', hc] <;> ring

/-- Any nontrivial continuous one-parameter subgroup of $\mathrm{SL}_2(\mathbb{R})$ has image
conjugate in $\mathrm{SL}_2(\mathbb{R})$ to $A$, $N$, or $K$. -/
theorem oneParameterSubgroup_conj_classification
    (φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) (hφ : φ ≠ 1) :
    ∃ g : SL(2, ℝ),
      Subgroup.map (MulAut.conj g) φ.toMonoidHom.range = subgroupA ∨
        Subgroup.map (MulAut.conj g) φ.toMonoidHom.range = subgroupN ∨
        Subgroup.map (MulAut.conj g) φ.toMonoidHom.range = subgroupK := by
  obtain ⟨X, hX, hexp⟩ := exists_sl2_generator_of_oneParameterSubgroup φ hφ
  rcases lt_trichotomy (-(X : Matrix (Fin 2) (Fin 2) ℝ).det) 0 with hlt | heq | hgt
  · obtain ⟨g, hg⟩ := oneParameterSubgroup_conj_subgroupK hexp hlt
    exact ⟨g, Or.inr (Or.inr hg)⟩
  · obtain ⟨g, hg⟩ := oneParameterSubgroup_conj_subgroupN hX hexp heq
    exact ⟨g, Or.inr (Or.inl hg)⟩
  · obtain ⟨g, hg⟩ := oneParameterSubgroup_conj_subgroupA hexp hgt
    exact ⟨g, Or.inl hg⟩

private lemma trace_conj_sl2 (g x : SL(2, ℝ)) :
    ((MulAut.conj g x : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (x : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, coe_one, Matrix.one_mul]

private lemma two_lt_trace_matA_one : 2 < (matA 1 : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [coe_matA, Matrix.trace_fin_two_of, Real.exp_neg]
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hne : Real.exp 1 ≠ 1 := by simp
  have hdiv : 0 < (Real.exp 1 - 1) ^ 2 / Real.exp 1 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hexp
  linarith [show Real.exp 1 + (Real.exp 1)⁻¹ - 2 = (Real.exp 1 - 1) ^ 2 / Real.exp 1 by
    field_simp [hexp.ne']; ring]

/-- The subgroups $A$ and $N$ are not conjugate in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem not_conj_subgroupA_subgroupN :
    ¬∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g) subgroupA = subgroupN := by
  rintro ⟨g, hg⟩
  have hmem : MulAut.conj g (matA 1) ∈ subgroupN :=
    hg ▸ Subgroup.mem_map_of_mem _ (mem_subgroupA_iff.mpr ⟨1, rfl⟩)
  obtain ⟨t, ht⟩ := mem_subgroupN_iff.mp hmem
  have htr : ((MulAut.conj g (matA 1) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
    rw [← ht, coe_matN, Matrix.trace_fin_two_of]; norm_num
  rw [trace_conj_sl2] at htr; linarith [two_lt_trace_matA_one]

/-- The subgroups $A$ and $K$ are not conjugate in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem not_conj_subgroupA_subgroupK :
    ¬∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g) subgroupA = subgroupK := by
  rintro ⟨g, hg⟩
  have hmem : MulAut.conj g (matA 1) ∈ subgroupK :=
    hg ▸ Subgroup.mem_map_of_mem _ (mem_subgroupA_iff.mpr ⟨1, rfl⟩)
  obtain ⟨t, ht⟩ := mem_subgroupK_iff.mp hmem
  have htr : ((MulAut.conj g (matA 1) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ 2 := by
    rw [← ht, coe_matK, Matrix.trace_fin_two_of]; linarith [Real.cos_le_one t]
  rw [trace_conj_sl2] at htr; linarith [two_lt_trace_matA_one]

/-- The subgroups $N$ and $K$ are not conjugate in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem not_conj_subgroupN_subgroupK :
    ¬∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g) subgroupN = subgroupK := by
  rintro ⟨g, hg⟩
  have hmem : matK Real.pi ∈ Subgroup.map (MulAut.conj g) subgroupN :=
    hg.symm ▸ mem_subgroupK_iff.mpr ⟨Real.pi, rfl⟩
  rw [Subgroup.mem_map] at hmem
  obtain ⟨x, hx, hgx⟩ := hmem
  obtain ⟨t, rfl⟩ := mem_subgroupN_iff.mp hx
  have htr := congrArg (fun y : SL(2, ℝ) ↦ (y : Matrix (Fin 2) (Fin 2) ℝ).trace) hgx
  change ((MulAut.conj g (matN t) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = _ at htr
  rw [trace_conj_sl2, coe_matN, coe_matK, Matrix.trace_fin_two_of, Matrix.trace_fin_two_of,
    Real.cos_pi] at htr
  norm_num at htr

private lemma matK_inv (t : ℝ) : (matK t)⁻¹ = matK (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← matK_add, add_neg_cancel, matK_zero])

/-- Conjugation by `matK (-π / 4)` carries `matA t` to `matAPrime t`. -/
theorem conj_matK_neg_pi_div_four_matA (t : ℝ) :
    MulAut.conj (matK (-Real.pi / 4)) (matA t) = matAPrime t := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Subtype.ext
  rw [MulAut.conj_apply, matK_inv, neg_div, neg_neg, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, coe_matK, coe_matA, coe_matK, coe_matAPrime, of_mul_of,
    of_mul_of, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cosh_eq, Real.sinh_eq, of_eq_of_iff]
  exact ⟨by linear_combination (Real.exp t + Real.exp (-t)) / 4 * hsq,
    by linear_combination (Real.exp t - Real.exp (-t)) / 4 * hsq,
    by linear_combination (Real.exp t - Real.exp (-t)) / 4 * hsq,
    by linear_combination (Real.exp t + Real.exp (-t)) / 4 * hsq⟩

/-- The diagonal hyperbolic subgroup $A$ and symmetric hyperbolic subgroup $A'$ are conjugate in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem conj_subgroupA_eq_subgroupAPrime :
    ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g) subgroupA = subgroupAPrime := by
  refine ⟨matK (-Real.pi / 4), ?_⟩
  ext x
  simp only [Subgroup.mem_map, mem_subgroupA_iff, mem_subgroupAPrime_iff]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, conj_matK_neg_pi_div_four_matA t ▸ rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨matA t, ⟨t, rfl⟩, conj_matK_neg_pi_div_four_matA t⟩

/-- Conjugation by `matK (π / 2)` carries `matN t` to `matNPrime (-t)`. -/
theorem conj_matK_pi_div_two_matN (t : ℝ) :
    MulAut.conj (matK (Real.pi / 2)) (matN t) = matNPrime (-t) := by
  apply Subtype.ext
  rw [MulAut.conj_apply, matK_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, coe_matK, coe_matN, coe_matK, coe_matNPrime,
    of_mul_of, of_mul_of, of_eq_of_iff]
  simp

/-- The upper and lower unitriangular parabolic subgroups $N$ and $N'$ are conjugate in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem conj_subgroupN_eq_subgroupNPrime :
    ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g) subgroupN = subgroupNPrime := by
  refine ⟨matK (Real.pi / 2), ?_⟩
  ext x
  simp only [Subgroup.mem_map, mem_subgroupN_iff, mem_subgroupNPrime_iff]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨-t, conj_matK_pi_div_two_matN t ▸ rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨matN (-t), ⟨-t, rfl⟩, by simpa using conj_matK_pi_div_two_matN (-t)⟩


end Papers.arxiv_0909_4464

end
