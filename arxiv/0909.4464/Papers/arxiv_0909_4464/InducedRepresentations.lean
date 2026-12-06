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

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Papers.arxiv_0909_4464.HypercomplexActions
public import Papers.arxiv_0909_4464.ParabolicLinearAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Discrete-Series and Parabolic $N'$-Induced Representations of $\mathrm{SL}_2(\mathbb{R})$

Section 7 (Examples 25 and 27 and Proposition 26) of Vladimir V. Kisil, *Erlangen Program at
Large—2 1/2: Induced Representations and Hypercomplex Numbers* (`arXiv:0909.4464`), verified under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_0909_4464.charKHom`, `sl2RMapK`, `eq_sl2Section_mul_sl2RMapK`,
  `discreteIndRep_mul`, `discreteIndRepLinear`, `discreteIndRep_eq_charKHom_neg`: subgroup-$K$
  characters, explicit $K$-factor map, and discrete-series representation composition and linearity.
* `Papers.arxiv_0909_4464.discreteEigenRepaired`, `discreteIndRep_subgroupK_repaired`,
  `discreteIndRep_sl2Section_repaired`, `differentiableOn_bergmanKernelFactor`: nonsingular
  $K$-eigenvectors on $\mathbb{H}$ and weight-$k$ Bergman / Cauchy coherent-state kernels.
* `Papers.arxiv_0909_4464.charNPrimeComplex`, `charNPrimeAlg`, `sl2RMapNPrime`,
  `parabolicCocycle_mul`, `parabolicComplexIndRep_mul_apply`, `parabolicAlgIndRep_mul_apply`,
  `parabolicGeomIndRep_mul_apply`, `parabolicGeomIndRep_linear_exotic`, `parabolicHomogIndRep`:
  complex, algebraic dual-number, and geometric parabolic $N'$-induced representations, cocycle
  laws, and linearity over $\mathbb{C}$, `DualNumber ℝ`, and exotic parabolic linear operations.

## Source correspondence

* `eph-wheel-mi.tex`, `arXiv:0909.4464`, Section 7
  (`\eqref{eq:k-character}`, `\eqref{eq:discrete}`,
  `\eqref{eq:np-character}`, `\eqref{eq:np-char-part}`, lines 1353–1526).

## Formalization Notes

* Example 25 (`\eqref{eq:k-character}` vs. `\eqref{eq:discrete}`, lines 1368–1410): with
  $\chi_k(\mathrm{matK}\,t) = e^{-\mathrm{i}kt}$ and $s(u,v) =
  \begin{pmatrix} v^{1/2} & u v^{-1/2} \\ 0 & v^{-1/2} \end{pmatrix}$, evaluating
  $\chi_k(r(g^{-1} s(w)))$ in `\eqref{eq:def-ind}` gives $\frac{(c w + d)^k}{|c w + d|^k} =
  \left(\frac{|c w + d|}{c w + d}\right)^{-k}$, matching `discreteIndRep (-k)` rather than
  `discreteIndRep k` (`discreteIndRep_eq_charKHom_neg`, `charKHom_sl2RMapK_counterexample`).
* Proposition 26 (`\label{pr:k-eigen}`, lines 1414–1428): on $\mathbb{H} = \{\mathrm{Im}\,w >
  0\}$, the printed function $\frac{|w - \mathrm{i}|^k}{(w - \mathrm{i})^k}$ vanishes at
  $w = \mathrm{i} \in \mathbb{H}$ for $k \ne 0$ and transforms under $\mathrm{matK}\,t$ with
  phase $e^{\mathrm{i}kt}$ (`discreteEigenPrinted_matK_counterexample`,
  `discreteIndRep_sl2Section_printed_diag_eq_zero`); the nonsingular conjugate expression
  $\tilde{f}_k(w) = \frac{|w + \mathrm{i}|^k}{(w + \mathrm{i})^k}$ satisfies
  $\rho_k(h)\tilde{f}_k = \chi_k(h)\tilde{f}_k$ for all $h \in K$ and generates the
  holomorphic Bergman / Cauchy kernel factor $(w - \bar{z})^{-k}$ up to $|w - \bar{z}|^k$
  (`discreteIndRep_subgroupK_repaired`, `discreteIndRep_sl2Section_repaired`). See
  `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_0909_4464

open Matrix.SpecialLinearGroup DualNumber TrivSqZeroExt UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate

private lemma sl2_det_eq (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe; rwa [Matrix.det_fin_two] at h
private lemma lower_row_sq_pos (g : SL(2, ℝ)) : 0 < g 1 0 ^ 2 + g 1 1 ^ 2 := by
  by_contra h
  have hc : g 1 0 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  have hd : g 1 1 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  have hdet := sl2_det_eq g; rw [hc, hd] at hdet; norm_num at hdet
private lemma matK_inv (t : ℝ) : (matK t)⁻¹ = matK (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← matK_add, add_neg_cancel, matK_zero])
private lemma sl2Section_inv_coe (u v : ℝ) (hv : 0 < v) :
    (((sl2Section u v hv)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1 / Real.sqrt v, -u / Real.sqrt v], ![0, Real.sqrt v]] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_sl2Section, Matrix.adjugate_fin_two_of]
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div]
private lemma inv_mul_sl2Section_lower (g : SL(2, ℝ)) (u v : ℝ) (hv : 0 < v) :
    (g⁻¹ * sl2Section u v hv) 1 0 = g⁻¹ 1 0 * Real.sqrt v ∧
      (g⁻¹ * sl2Section u v hv) 1 1 = (g⁻¹ 1 0 * u + g⁻¹ 1 1) / Real.sqrt v := by
  refine ⟨by simp [Matrix.SpecialLinearGroup.coe_mul, coe_sl2Section, Matrix.mul_apply,
    Fin.sum_univ_two], ?_⟩
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_sl2Section, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-! ### 1. Subgroup `K` characters, explicit `K`-factor map, and discrete-series representation -/

/-- Trigonometric well-definedness: equal cosine and sine imply equal $e^{-\mathrm{i} t}$. -/
theorem exp_neg_I_mul_eq_of_cos_eq_sin_eq {t₁ t₂ : ℝ} (hcos : Real.cos t₁ = Real.cos t₂)
    (hsin : Real.sin t₁ = Real.sin t₂) :
    Complex.exp (-Complex.I * t₁) = Complex.exp (-Complex.I * t₂) := by
  have h (t : ℝ) : Complex.exp (-Complex.I * t) = Real.cos t - Real.sin t * Complex.I := by
    simpa [ellipticExp_def, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using
      ellipticExp_eq_cos_add_sin (-t)
  rw [h, h, hcos, hsin]
/-- Well-definedness of `charKParam k t` on `matK t`. -/
theorem charKParam_eq_of_matK_eq {t₁ t₂ : ℝ} (h : matK t₁ = matK t₂) (k : ℤ) :
    charKParam k t₁ = charKParam k t₂ := by
  have hm := congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ)) h
  have hcos : Real.cos t₁ = Real.cos t₂ := by simpa [coe_matK] using congr_fun (congr_fun hm 0) 0
  have hsin : Real.sin t₁ = Real.sin t₂ := by simpa [coe_matK] using congr_fun (congr_fun hm 0) 1
  have hexp (t : ℝ) : charKParam k t = Complex.exp (-Complex.I * t) ^ k := by
    rw [charKParam_def, ← Complex.exp_int_mul]; congr 1; ring
  rw [hexp, hexp, exp_neg_I_mul_eq_of_cos_eq_sin_eq hcos hsin]
/-- Multiplicative character $\chi_k : K \to \mathbb{T}$ sending `matK t` to $e^{-\mathrm{i}kt}$. -/
def charKHom (k : ℤ) : subgroupK →* Circle :=
  (zpowGroupHom (-k)).comp subgroupK_mulEquiv_circle.toMonoidHom
private lemma coe_charKHom_apply (k : ℤ) (g : subgroupK) :
    (charKHom k g : ℂ) = ((g.1 0 0 : ℂ) - (g.1 0 1 : ℂ) * Complex.I) ^ k := by
  change (((subgroupK_mulEquiv_circle g) ^ (-k) : Circle) : ℂ) = _
  rw [zpow_neg, ← inv_zpow, Circle.coe_zpow, Circle.coe_inv_eq_conj, coe_subgroupK_mulEquiv_circle]
  simp [sub_eq_add_neg]
/-- Evaluation of `charKHom k` on `matK t` as `charKParam k t`. -/
@[simp] theorem coe_charKHom_matK (k : ℤ) (t : ℝ) (ht : matK t ∈ subgroupK) :
    (charKHom k ⟨matK t, ht⟩ : ℂ) = charKParam k t := by
  have heul : (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I = Complex.exp (-Complex.I * t) := by
    simpa [ellipticExp_def, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using
      (ellipticExp_eq_cos_add_sin (-t)).symm
  rw [coe_charKHom_apply, show matK t 0 0 = Real.cos t by rw [coe_matK]; simp,
    show matK t 0 1 = Real.sin t by rw [coe_matK]; simp, charKParam_def, heul,
    ← Complex.exp_int_mul]; congr 1; ring

/-- Explicit $K$-factor projection $r(M) = (c^2 + d^2)^{-1/2} \mathrm{of}(![![d,-c],![c,d]])$. -/
def sl2RMapK (M : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨(Real.sqrt (M 1 0 ^ 2 + M 1 1 ^ 2))⁻¹ • Matrix.of ![![M 1 1, -M 1 0], ![M 1 0, M 1 1]], by
    have hpos := lower_row_sq_pos M
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
    change (Real.sqrt (M 1 0 ^ 2 + M 1 1 ^ 2))⁻¹ ^ 2 * (M 1 1 * M 1 1 - -M 1 0 * M 1 0) = 1
    rw [inv_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring⟩
/-- Underlying $2 \times 2$ matrix of `sl2RMapK M`. -/
@[simp] theorem coe_sl2RMapK (M : SL(2, ℝ)) : (sl2RMapK M : Matrix (Fin 2) (Fin 2) ℝ) =
    (Real.sqrt (M 1 0 ^ 2 + M 1 1 ^ 2))⁻¹ • Matrix.of ![![M 1 1, -M 1 0], ![M 1 0, M 1 1]] := rfl
/-- For every $M \in \mathrm{SL}_2(\mathbb{R})$, `sl2RMapK M` lies in `subgroupK`. -/
theorem sl2RMapK_mem_subgroupK (M : SL(2, ℝ)) : sl2RMapK M ∈ subgroupK := by
  have hr : 0 < Real.sqrt (M 1 0 ^ 2 + M 1 1 ^ 2) := Real.sqrt_pos.mpr (lower_row_sq_pos M)
  set z : ℂ := ⟨M 1 1, -M 1 0⟩
  have hnorm : ‖z‖ = Real.sqrt (M 1 0 ^ 2 + M 1 1 ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; exact congrArg Real.sqrt (by dsimp [z]; ring)
  have hz : z ≠ 0 := fun h0 ↦ hr.ne' (by simpa [h0] using hnorm.symm)
  refine mem_subgroupK_iff.mpr ⟨Complex.arg z, Subtype.ext ?_⟩
  rw [coe_matK, coe_sl2RMapK, Complex.cos_arg hz, Complex.sin_arg, hnorm]
  ext i j; fin_cases i <;> fin_cases j <;> simp [z, div_eq_inv_mul]
/-- Positivity $v' = (c^2 + d^2)^{-1} > 0$ for $(u', v') = \mathrm{sl2BruteAct}\,(-1)\,M\,(0,1)$. -/
theorem sl2BruteAct_neg_one_snd_pos (M : SL(2, ℝ)) : 0 < (sl2BruteAct (-1) M (0, 1)).2 := by
  rw [sl2BruteAct_def]; exact div_pos zero_lt_one (by linarith [lower_row_sq_pos M])
/-- Factorization $M = s(u', v') \, r(M)$ for $(u', v') = \mathrm{sl2BruteAct}\,(-1)\,M\,(0, 1)$. -/
theorem eq_sl2Section_mul_sl2RMapK (M : SL(2, ℝ))
    (hv' : 0 < (sl2BruteAct (-1) M (0, 1)).2 := sl2BruteAct_neg_one_snd_pos M) :
    M = sl2Section (sl2BruteAct (-1) M (0, 1)).1 (sl2BruteAct (-1) M (0, 1)).2 hv' *
      sl2RMapK M := by
  have hpos := lower_row_sq_pos M; set r := Real.sqrt (M 1 0 ^ 2 + M 1 1 ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = M 1 0 ^ 2 + M 1 1 ^ 2 := Real.sq_sqrt hpos.le
  have hden : (M 1 0 * 0 + M 1 1) ^ 2 - (-1 : ℝ) * (M 1 0 * 1) ^ 2 = r ^ 2 := by rw [hr_sq]; ring
  have hsqrt_v' : Real.sqrt (sl2BruteAct (-1) M (0, 1)).2 = 1 / r := by
    rw [sl2BruteAct_def, hden, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hr.le]
  have hu'_eq : (sl2BruteAct (-1) M (0, 1)).1 = (M 0 1 * M 1 1 + M 1 0 * M 0 0) / r ^ 2 := by
    rw [sl2BruteAct_def, hden]; ring
  have hdet := sl2_det_eq M; apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_sl2Section, coe_sl2RMapK, hsqrt_v', hu'_eq]
  change _ = Matrix.of ![![1 / r, (M 0 1 * M 1 1 + M 1 0 * M 0 0) / r ^ 2 / (1 / r)],
      ![0, 1 / (1 / r)]] * (r⁻¹ • Matrix.of ![![M 1 1, -M 1 0], ![M 1 0, M 1 1]])
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] <;> field_simp [hr.ne']
  · rw [hr_sq]; linear_combination M 1 1 * hdet
  · rw [hr_sq]; linear_combination -M 1 0 * hdet
  all_goals ring
/-- Explicit matrix formula for $r(g^{-1} s(u, v))$ with $v > 0$. -/
theorem coe_sl2RMapK_inv_mul_sl2Section (g : SL(2, ℝ)) (u v : ℝ) (hv : 0 < v) :
    (sl2RMapK (g⁻¹ * sl2Section u v hv) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt ((g⁻¹ 1 0 * u + g⁻¹ 1 1) ^ 2 + (g⁻¹ 1 0 * v) ^ 2))⁻¹ •
        Matrix.of ![![g⁻¹ 1 0 * u + g⁻¹ 1 1, -(g⁻¹ 1 0 * v)],
          ![g⁻¹ 1 0 * v, g⁻¹ 1 0 * u + g⁻¹ 1 1]] := by
  obtain ⟨hM10, hM11⟩ := inv_mul_sl2Section_lower g u v hv
  have hsqv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hv_sq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
  set R := Real.sqrt ((g⁻¹ 1 0 * u + g⁻¹ 1 1) ^ 2 + (g⁻¹ 1 0 * v) ^ 2)
  have hsqrt : Real.sqrt ((g⁻¹ * sl2Section u v hv) 1 0 ^ 2 +
      (g⁻¹ * sl2Section u v hv) 1 1 ^ 2) = R / Real.sqrt v := by
    rw [show (g⁻¹ * sl2Section u v hv) 1 0 ^ 2 + (g⁻¹ * sl2Section u v hv) 1 1 ^ 2 =
        ((g⁻¹ 1 0 * u + g⁻¹ 1 1) ^ 2 + (g⁻¹ 1 0 * v) ^ 2) / v by
      rw [hM10, hM11, mul_pow, div_pow, Real.sq_sqrt hv.le]; field_simp [hv.ne']; ring,
      Real.sqrt_div (by positivity)]
  rw [coe_sl2RMapK, hsqrt, hM10, hM11]
  change (R / Real.sqrt v)⁻¹ • Matrix.of ![![(g⁻¹ 1 0 * u + g⁻¹ 1 1) / Real.sqrt v,
      -(g⁻¹ 1 0 * Real.sqrt v)], ![g⁻¹ 1 0 * Real.sqrt v,
      (g⁻¹ 1 0 * u + g⁻¹ 1 1) / Real.sqrt v]] = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, inv_div]
  · rw [div_mul_div_comm, mul_comm (Real.sqrt v) _, mul_div_mul_right _ _ hsqv, div_eq_inv_mul]
  · rw [div_eq_inv_mul]; linear_combination -R⁻¹ * g⁻¹ 1 0 * hv_sq
  · rw [div_eq_inv_mul]; linear_combination R⁻¹ * g⁻¹ 1 0 * hv_sq
  · rw [div_mul_div_comm, mul_comm (Real.sqrt v) _, mul_div_mul_right _ _ hsqv, div_eq_inv_mul]

private lemma denom_mapGL_eq (g : SL(2, ℝ)) (w : ℍ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) (w : ℂ) =
      (g 1 0 : ℂ) * (w : ℂ) + (g 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
/-- Identity action $\rho_k(1) f = f$ for `discreteIndRep`. -/
@[simp] theorem discreteIndRep_one (k : ℤ) (f : ℍ → ℂ) : discreteIndRep k 1 f = f := by
  funext w; rw [discreteIndRep_def, inv_one, one_smul]
  simp [show ((1 : SL(2, ℝ)) 1 0 : ℝ) = 0 from rfl, show ((1 : SL(2, ℝ)) 1 1 : ℝ) = 1 from rfl]
/-- Group representation composition law $\rho_k(g_1 g_2) f = \rho_k(g_1)(\rho_k(g_2) f)$. -/
theorem discreteIndRep_mul (k : ℤ) (g₁ g₂ : SL(2, ℝ)) (f : ℍ → ℂ) :
    discreteIndRep k (g₁ * g₂) f = discreteIndRep k g₁ (discreteIndRep k g₂ f) := by
  funext w; simp only [discreteIndRep_def, mul_inv_rev]
  rw [← denom_mapGL_eq, ← denom_mapGL_eq, ← denom_mapGL_eq,
    Matrix.SpecialLinearGroup.denom_mapGL_mul g₂⁻¹ g₁⁻¹ w, mul_smul, norm_mul, Complex.ofReal_mul,
    mul_zpow, mul_zpow]; ring
/-- Discrete-series representation bundled as a group homomorphism into linear endomorphisms. -/
def discreteIndRepLinear (k : ℤ) : SL(2, ℝ) →* ((ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ)) where
  toFun g :=
    { toFun := discreteIndRep k g
      map_add' := fun _ _ ↦ by funext w; simp only [discreteIndRep_def, Pi.add_apply, mul_add]
      map_smul' := fun _ _ ↦ by
        funext w; simp only [discreteIndRep_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := LinearMap.ext (discreteIndRep_one k)
  map_mul' g₁ g₂ := LinearMap.ext (discreteIndRep_mul k g₁ g₂)
/-- Evaluation of `discreteIndRepLinear k g` as `discreteIndRep k g`. -/
@[simp] theorem discreteIndRepLinear_apply (k : ℤ) (g : SL(2, ℝ)) (f : ℍ → ℂ) :
    discreteIndRepLinear k g f = discreteIndRep k g f := rfl
/-- $\mathbb{C}$-linearity of `discreteIndRep k g` on `ℍ → ℂ`. -/
theorem discreteIndRep_linear (k : ℤ) (g : SL(2, ℝ)) (c : ℂ) (f₁ f₂ : ℍ → ℂ) :
    discreteIndRep k g (c • f₁ + f₂) = c • discreteIndRep k g f₁ + discreteIndRep k g f₂ := by
  funext w; simp only [discreteIndRep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Evaluation $\chi_k(r(g^{-1} s(w))) = ((c w + d)/|c w + d|)^k = (|c w + d|/(c w + d))^{-k}$. -/
theorem coe_charKHom_sl2RMapK (k : ℤ) (g : SL(2, ℝ)) (w : ℍ) :
    (charKHom k ⟨sl2RMapK (g⁻¹ * sl2Section w.re w.im w.im_pos),
        sl2RMapK_mem_subgroupK _⟩ : ℂ) =
      (((g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ)) /
          (‖(g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ)‖ : ℂ)) ^ k ∧
    (charKHom k ⟨sl2RMapK (g⁻¹ * sl2Section w.re w.im w.im_pos),
        sl2RMapK_mem_subgroupK _⟩ : ℂ) =
      ((‖(g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ)‖ : ℂ) /
          ((g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ))) ^ (-k) := by
  set d : ℂ := (g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ)
  have hnorm : ‖d‖ = Real.sqrt ((g⁻¹ 1 0 * w.re + g⁻¹ 1 1) ^ 2 + (g⁻¹ 1 0 * w.im) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [d]
  have hmat := coe_sl2RMapK_inv_mul_sl2Section g w.re w.im w.im_pos
  have h00 : sl2RMapK (g⁻¹ * sl2Section w.re w.im w.im_pos) 0 0 = d.re / ‖d‖ := by
    have h0 := congr_fun (congr_fun hmat 0) 0
    change (sl2RMapK _ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _; rw [h0, hnorm]; simp [d, div_eq_inv_mul]
  have h01 : sl2RMapK (g⁻¹ * sl2Section w.re w.im w.im_pos) 0 1 = -d.im / ‖d‖ := by
    have h1 := congr_fun (congr_fun hmat 0) 1
    change (sl2RMapK _ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _; rw [h1, hnorm]; simp [d, div_eq_inv_mul]
  have hval : (charKHom k ⟨sl2RMapK (g⁻¹ * sl2Section w.re w.im w.im_pos),
      sl2RMapK_mem_subgroupK _⟩ : ℂ) = (d / (‖d‖ : ℂ)) ^ k := by
    rw [coe_charKHom_apply]; congr 1
    change (sl2RMapK _ 0 0 : ℂ) - (sl2RMapK _ 0 1 : ℂ) * Complex.I = _
    rw [h00, h01, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_neg,
      show (d.re : ℂ) / (‖d‖ : ℂ) - -(d.im : ℂ) / (‖d‖ : ℂ) * Complex.I =
        ((d.re : ℂ) + (d.im : ℂ) * Complex.I) / (‖d‖ : ℂ) by ring, Complex.re_add_im]
  exact ⟨hval, by rw [hval, zpow_neg, ← inv_zpow, inv_div]⟩
/-- Exact multiplier correspondence between `charKHom k` and `discreteIndRep (-k)`. -/
theorem discreteIndRep_eq_charKHom_neg (k : ℤ) (g : SL(2, ℝ)) (f : ℍ → ℂ) (w : ℍ) :
    discreteIndRep (-k) g f w = (charKHom k ⟨sl2RMapK (g⁻¹ * sl2Section w.re w.im w.im_pos),
      sl2RMapK_mem_subgroupK _⟩ : ℂ) * f (g⁻¹ • w) := by
  rw [(coe_charKHom_sl2RMapK k g w).2, discreteIndRep_def, div_zpow]
/-- Counterexample at $k = 1$, $g = \mathrm{matK}(\pi / 2)$, $w = 2\mathrm{i}$ for `charKHom 1`. -/
theorem charKHom_sl2RMapK_counterexample :
    let g : SL(2, ℝ) := matK (Real.pi / 2); let w : ℍ := ⟨2 * Complex.I, by norm_num⟩
    (charKHom 1 ⟨sl2RMapK (g⁻¹ * sl2Section w.re w.im w.im_pos), sl2RMapK_mem_subgroupK _⟩ : ℂ) ≠
      (‖(g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ)‖ : ℂ) /
        ((g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ)) := by
  intro g w; rw [(coe_charKHom_sl2RMapK 1 g w).1, zpow_one,
    show g⁻¹ 1 0 = 1 by simp [g, matK_inv, coe_matK],
    show g⁻¹ 1 1 = 0 by simp [g, matK_inv, coe_matK], show (w : ℂ) = 2 * Complex.I from rfl]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, add_zero, norm_mul,
    Complex.norm_two, Complex.norm_I, mul_one, Complex.ofReal_ofNat]
  intro h; have him := congrArg Complex.im h; norm_num [Complex.div_im] at him

/-! ### 2. Repaired `K`-eigenvectors and Bergman / Cauchy coherent-state kernels -/

/-- Repaired $K$-eigenfunction $f_k(w) = |w + \mathrm{i}|^k / (w + \mathrm{i})^k$ on `ℍ`. -/
def discreteEigenRepaired (k : ℤ) (w : ℍ) : ℂ :=
  (‖(w : ℂ) + Complex.I‖ : ℂ) ^ k / ((w : ℂ) + Complex.I) ^ k
/-- Printed function $f_k^{\mathrm{print}}(w) = |w - \mathrm{i}|^k / (w - \mathrm{i})^k$ on `ℍ`. -/
def discreteEigenPrinted (k : ℤ) (w : ℍ) : ℂ :=
  (‖(w : ℂ) - Complex.I‖ : ℂ) ^ k / ((w : ℂ) - Complex.I) ^ k
/-- Positivity $\mathrm{Im}(w - \bar{z}) = \mathrm{Im}\,w + \mathrm{Im}\,z > 0$ on `ℍ × ℍ`. -/
theorem im_sub_star_pos_and_ne_zero (z w : ℍ) :
    ((w : ℂ) - star (z : ℂ)).im = w.im + z.im ∧
      0 < ((w : ℂ) - star (z : ℂ)).im ∧ (w : ℂ) - star (z : ℂ) ≠ 0 := by
  have him : ((w : ℂ) - star (z : ℂ)).im = w.im + z.im := by simp [sub_eq_add_neg]
  have hpos : 0 < ((w : ℂ) - star (z : ℂ)).im := by rw [him]; exact add_pos w.im_pos z.im_pos
  exact ⟨him, hpos, fun h0 ↦ hpos.ne' (by rw [h0, Complex.zero_im])⟩
/-- On `ℍ`, $w + \mathrm{i} \neq 0$ and `discreteEigenRepaired k w` has unit modulus everywhere. -/
theorem coe_add_I_ne_zero_and_norm_repaired (k : ℤ) (w : ℍ) :
    (w : ℂ) + Complex.I ≠ 0 ∧ ‖discreteEigenRepaired k w‖ = 1 ∧ discreteEigenRepaired k w ≠ 0 := by
  have hne : (w : ℂ) + Complex.I ≠ 0 := by
    simpa using (im_sub_star_pos_and_ne_zero ⟨Complex.I, by norm_num⟩ w).2.2
  have hn : ‖discreteEigenRepaired k w‖ = 1 := by
    rw [discreteEigenRepaired, norm_div, norm_zpow, norm_zpow,
      Complex.norm_of_nonneg (norm_nonneg _), div_self (zpow_ne_zero k (norm_ne_zero_iff.mpr hne))]
  exact ⟨hne, hn, fun h0 ↦ by simp [h0] at hn⟩
private lemma discreteIndRep_matK_shift (k : ℤ) (t : ℝ) (w : ℍ) (c u : ℂ)
    (hu_norm : ‖u‖ = 1) (hu_ne : u ≠ 0)
    (hshift : (((matK t)⁻¹ • w : ℍ) : ℂ) + c = ((w : ℂ) + c) * u /
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (matK t)⁻¹) (w : ℂ)) :
    discreteIndRep k (matK t) (fun z : ℍ ↦ (‖(z : ℂ) + c‖ : ℂ) ^ k / ((z : ℂ) + c) ^ k) w =
      (u ^ k)⁻¹ * ((‖(w : ℂ) + c‖ : ℂ) ^ k / ((w : ℂ) + c) ^ k) := by
  let G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (matK t)⁻¹
  have hd_ne : UpperHalfPlane.denom G (w : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero G w
  have hnd_ne : (‖UpperHalfPlane.denom G (w : ℂ)‖ : ℂ) ^ k ≠ 0 :=
    zpow_ne_zero k (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd_ne))
  rw [discreteIndRep_def, ← denom_mapGL_eq, hshift]
  change (‖UpperHalfPlane.denom G (w : ℂ)‖ : ℂ) ^ k / UpperHalfPlane.denom G (w : ℂ) ^ k *
    ((‖((w : ℂ) + c) * u / UpperHalfPlane.denom G (w : ℂ)‖ : ℂ) ^ k /
      (((w : ℂ) + c) * u / UpperHalfPlane.denom G (w : ℂ)) ^ k) = _
  rw [norm_div, norm_mul, hu_norm, mul_one, Complex.ofReal_div, div_zpow, div_zpow, mul_zpow]
  field_simp [hnd_ne, zpow_ne_zero k hd_ne, zpow_ne_zero k hu_ne]
private lemma coe_matK_inv_smul_add_sub_I (t : ℝ) (w : ℍ) :
    (((matK t)⁻¹ • w : ℍ) : ℂ) + Complex.I = ((w : ℂ) + Complex.I) * Complex.exp (Complex.I * t) /
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (matK t)⁻¹) (w : ℂ) ∧
    (((matK t)⁻¹ • w : ℍ) : ℂ) - Complex.I = ((w : ℂ) - Complex.I) * Complex.exp (-Complex.I * t) /
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (matK t)⁻¹) (w : ℂ) := by
  let G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (matK t)⁻¹
  have hG : G = Matrix.SpecialLinearGroup.mapGL ℝ (matK (-t)) :=
    congrArg (Matrix.SpecialLinearGroup.mapGL ℝ) (matK_inv t)
  have hsmul : (((matK t)⁻¹ • w : ℍ) : ℂ) = UpperHalfPlane.num G w / UpperHalfPlane.denom G w := by
    rw [← Matrix.SpecialLinearGroup.mapGL_smul, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  have hd_ne : UpperHalfPlane.denom G (w : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero G w
  have hnum : UpperHalfPlane.num G (w : ℂ) = (Real.cos t : ℂ) * (w : ℂ) - Real.sin t := by
    rw [hG]; simp [UpperHalfPlane.num, Matrix.SpecialLinearGroup.mapGL_coe_matrix, coe_matK,
      sub_eq_add_neg]
  have hden : UpperHalfPlane.denom G (w : ℂ) = (Real.sin t : ℂ) * (w : ℂ) + Real.cos t := by
    rw [hG]; simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, coe_matK]
  have he_pos := ellipticExp_eq_cos_add_sin t; rw [ellipticExp_def] at he_pos
  have he_neg : Complex.exp (-Complex.I * t) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    simpa [ellipticExp_def, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using
      ellipticExp_eq_cos_add_sin (-t)
  refine ⟨?_, ?_⟩
  · rw [hsmul, div_add' _ _ _ hd_ne, hnum, hden, he_pos]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  · rw [hsmul, div_sub' hd_ne, hnum, hden, he_neg]; congr 1; ring_nf; rw [Complex.I_sq]; ring

/-- Repaired $K$-eigenvector law $\rho_k(\mathrm{matK}\,t) f_k(w) = e^{-\mathrm{i} k t} f_k(w)$. -/
theorem discreteIndRep_matK_repaired (k : ℤ) (t : ℝ) (w : ℍ) :
    discreteIndRep k (matK t) (discreteEigenRepaired k) w =
      charKParam k t * discreteEigenRepaired k w := by
  rw [← show (Complex.exp (Complex.I * t) ^ k)⁻¹ = charKParam k t by
    rw [← Complex.exp_int_mul, ← Complex.exp_neg, charKParam_def]; congr 1; ring]
  exact discreteIndRep_matK_shift k t w Complex.I (Complex.exp (Complex.I * t)) (by simp)
    (Complex.exp_ne_zero _) (coe_matK_inv_smul_add_sub_I t w).1
/-- Subgroup form of the repaired $K$-eigenvector theorem: $\rho_k(h) f_k = \chi_k(h) f_k$. -/
theorem discreteIndRep_subgroupK_repaired (k : ℤ) {h : SL(2, ℝ)} (hh : h ∈ subgroupK) :
    discreteIndRep k h (discreteEigenRepaired k) =
      (charKHom k ⟨h, hh⟩ : ℂ) • discreteEigenRepaired k := by
  obtain ⟨t, rfl⟩ := mem_subgroupK_iff.mp hh
  funext w; rw [Pi.smul_apply, smul_eq_mul, coe_charKHom_matK, discreteIndRep_matK_repaired]
private lemma discreteIndRep_sl2Section_shift (k : ℤ) (z w : ℍ) (c : ℂ) :
    discreteIndRep k (sl2Section z.re z.im z.im_pos)
        (fun τ : ℍ ↦ (‖(τ : ℂ) + c‖ : ℂ) ^ k / ((τ : ℂ) + c) ^ k) w =
      (‖(w : ℂ) - z.re + c * z.im‖ : ℂ) ^ k / ((w : ℂ) - z.re + c * z.im) ^ k := by
  have hinv := sl2Section_inv_coe z.re z.im z.im_pos
  have hs10 : (sl2Section z.re z.im z.im_pos)⁻¹ 1 0 = 0 := by simp [hinv]
  have hs11 : (sl2Section z.re z.im z.im_pos)⁻¹ 1 1 = Real.sqrt z.im := by simp [hinv]
  have hsqrt_pos : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr z.im_pos
  have hsq : (Real.sqrt z.im : ℂ) ^ 2 = z.im := by exact_mod_cast Real.sq_sqrt z.im_pos.le
  have hsq_ne : (Real.sqrt z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hy_ne : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  have hsmul : (((sl2Section z.re z.im z.im_pos)⁻¹ • w : ℍ) : ℂ) = ((w : ℂ) - z.re) / z.im := by
    rw [UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero hs10,
      show (sl2Section z.re z.im z.im_pos)⁻¹ 0 0 = 1 / Real.sqrt z.im by simp [hinv],
      show (sl2Section z.re z.im z.im_pos)⁻¹ 0 1 = -z.re / Real.sqrt z.im by simp [hinv]]
    push_cast; rw [div_pow, div_mul_div_comm, hsq]; field_simp [hsq_ne, hy_ne]; rw [hsq]; ring
  have hmul : (‖((sl2Section z.re z.im z.im_pos)⁻¹ 1 0 : ℂ) * (w : ℂ) +
        ((sl2Section z.re z.im z.im_pos)⁻¹ 1 1 : ℂ)‖ : ℂ) ^ k /
      (((sl2Section z.re z.im z.im_pos)⁻¹ 1 0 : ℂ) * (w : ℂ) +
        ((sl2Section z.re z.im z.im_pos)⁻¹ 1 1 : ℂ)) ^ k = 1 := by
    rw [hs10, hs11]; simp only [Complex.ofReal_zero, zero_mul, zero_add,
      Complex.norm_of_nonneg hsqrt_pos.le]; exact div_self (zpow_ne_zero k hsq_ne)
  rw [discreteIndRep_def, hmul, one_mul]
  change (‖(((sl2Section z.re z.im z.im_pos)⁻¹ • w : ℍ) : ℂ) + c‖ : ℂ) ^ k /
    ((((sl2Section z.re z.im z.im_pos)⁻¹ • w : ℍ) : ℂ) + c) ^ k = _
  rw [hsmul, div_add' _ _ _ hy_ne, norm_div, Complex.norm_of_nonneg z.im_pos.le,
    Complex.ofReal_div, div_zpow, div_zpow, div_div_div_cancel_right₀ (zpow_ne_zero k hy_ne)]

/-- Repaired Bergman/Cauchy kernel law $\rho_k(s(z)) f_k(w) = |w - \bar{z}|^k/(w - \bar{z})^k$. -/
theorem discreteIndRep_sl2Section_repaired (k : ℤ) (z w : ℍ) :
    discreteIndRep k (sl2Section z.re z.im z.im_pos) (discreteEigenRepaired k) w =
      (‖(w : ℂ) - star (z : ℂ)‖ : ℂ) ^ k / ((w : ℂ) - star (z : ℂ)) ^ k := by
  have hcz : (w : ℂ) - z.re + Complex.I * z.im = (w : ℂ) - star (z : ℂ) := by
    apply Complex.ext <;> simp
  rw [← hcz]; exact discreteIndRep_sl2Section_shift k z w Complex.I
/-- At $k = 1$, $\rho_1(s(z)) f_1(w)$ yields $|w - \bar{z}| (w - \bar{z})^{-1}$. -/
theorem discreteIndRep_sl2Section_repaired_cauchy (z w : ℍ) :
    discreteIndRep 1 (sl2Section z.re z.im z.im_pos) (discreteEigenRepaired 1) w =
      (‖(w : ℂ) - star (z : ℂ)‖ : ℂ) * ((w : ℂ) - star (z : ℂ))⁻¹ := by
  rw [discreteIndRep_sl2Section_repaired, zpow_one, zpow_one, div_eq_mul_inv]
/-- Holomorphicity of $w \mapsto (w - \bar{z})^{-k}$ on the upper half-plane. -/
theorem differentiableOn_bergmanKernelFactor (k : ℤ) (z : ℍ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ (w - star (z : ℂ)) ^ (-k)) {w : ℂ | 0 < w.im} :=
  (differentiableOn_id.sub (differentiableOn_const (star (z : ℂ)))).zpow
    (Or.inl fun w hw ↦ (im_sub_star_pos_and_ne_zero z ⟨w, hw⟩).2.2)

/-- Under $K$, `discreteEigenPrinted k` transforms with conjugate character `charKParam (-k) t`. -/
theorem discreteIndRep_matK_printed (k : ℤ) (t : ℝ) (w : ℍ) :
    discreteIndRep k (matK t) (discreteEigenPrinted k) w =
      charKParam (-k) t * discreteEigenPrinted k w := by
  have hnorm_e : ‖Complex.exp (-Complex.I * t)‖ = 1 := by
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-t)
  rw [show discreteEigenPrinted k = fun z : ℍ ↦
      (‖(z : ℂ) + -Complex.I‖ : ℂ) ^ k / ((z : ℂ) + -Complex.I) ^ k by
      funext z; simp [discreteEigenPrinted, sub_eq_add_neg],
    ← show (Complex.exp (-Complex.I * t) ^ k)⁻¹ = charKParam (-k) t by
      rw [← Complex.exp_int_mul, ← Complex.exp_neg, charKParam_def]; congr 1; push_cast; ring]
  exact discreteIndRep_matK_shift k t w (-Complex.I) (Complex.exp (-Complex.I * t)) hnorm_e
    (Complex.exp_ne_zero _) (by simpa [sub_eq_add_neg] using (coe_matK_inv_smul_add_sub_I t w).2)
/-- Counterexample showing `discreteEigenPrinted 3` lacks eigenvalue `charKParam 3 (π / 2)`. -/
theorem discreteEigenPrinted_matK_counterexample :
    discreteIndRep 3 (matK (Real.pi / 2)) (discreteEigenPrinted 3) ⟨2 * Complex.I, by norm_num⟩ ≠
      charKParam 3 (Real.pi / 2) * discreteEigenPrinted 3 ⟨2 * Complex.I, by norm_num⟩ := by
  rw [discreteIndRep_matK_printed]; set w : ℍ := ⟨2 * Complex.I, by norm_num⟩
  have hfw_ne : discreteEigenPrinted 3 w ≠ 0 := by
    rw [discreteEigenPrinted, show (w : ℂ) - Complex.I = Complex.I by
      change 2 * Complex.I - Complex.I = _; ring, Complex.norm_I, Complex.ofReal_one, one_zpow]
    exact div_ne_zero one_ne_zero (zpow_ne_zero 3 Complex.I_ne_zero)
  have hepos : Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) = Complex.I := by
    simpa [ellipticExp_def] using ellipticExp_eq_cos_add_sin (Real.pi / 2)
  have hc1 : charKParam (-3) (Real.pi / 2) = -Complex.I := by
    rw [charKParam_def, show -Complex.I * ((-3 : ℤ) : ℂ) * (Real.pi / 2 : ℝ) =
      (3 : ℕ) * (Complex.I * (Real.pi / 2 : ℝ)) by push_cast; ring, Complex.exp_nat_mul, hepos]
    norm_num [pow_succ, Complex.I_sq]
  have hc2 : charKParam 3 (Real.pi / 2) = Complex.I := by
    rw [charKParam_def, show -Complex.I * ((3 : ℤ) : ℂ) * (Real.pi / 2 : ℝ) =
      -((3 : ℕ) * (Complex.I * (Real.pi / 2 : ℝ))) by push_cast; ring, Complex.exp_neg,
      Complex.exp_nat_mul, hepos]; norm_num [pow_succ, Complex.I_sq]
  intro h; have hc := mul_right_cancel₀ hfw_ne h; rw [hc1, hc2] at hc
  have him := congrArg Complex.im hc; norm_num at him
/-- Evaluation of $\rho_k(s(z))$ on `discreteEigenPrinted k`, giving $|w - z|^k / (w - z)^k$. -/
theorem discreteIndRep_sl2Section_printed (k : ℤ) (z w : ℍ) :
    discreteIndRep k (sl2Section z.re z.im z.im_pos) (discreteEigenPrinted k) w =
      (‖(w : ℂ) - (z : ℂ)‖ : ℂ) ^ k / ((w : ℂ) - (z : ℂ)) ^ k := by
  rw [show discreteEigenPrinted k =
      fun τ : ℍ ↦ (‖(τ : ℂ) + -Complex.I‖ : ℂ) ^ k / ((τ : ℂ) + -Complex.I) ^ k by
      funext τ; simp [discreteEigenPrinted, sub_eq_add_neg],
    ← show (w : ℂ) - z.re + -Complex.I * z.im = (w : ℂ) - (z : ℂ) by
      apply Complex.ext <;> simp [sub_eq_add_neg]]
  exact discreteIndRep_sl2Section_shift k z w (-Complex.I)
/-- For $k \ge 1$, $\rho_k(s(z)) f_k^{\mathrm{print}}(w)$ vanishes on the diagonal $w = z$. -/
theorem discreteIndRep_sl2Section_printed_diag_eq_zero {k : ℤ} (hk : 1 ≤ k) (z : ℍ) :
    discreteIndRep k (sl2Section z.re z.im z.im_pos) (discreteEigenPrinted k) z = 0 := by
  rw [discreteIndRep_sl2Section_printed, sub_self, zero_zpow k (by omega), div_zero]

/-! ### 3. Three `N'`-induced parabolic representations, Mackey cocycle, and linearity -/

private lemma subgroupNPrime_entry10_mul (x y : subgroupNPrime) :
    (x * y).1 1 0 = x.1 1 0 + y.1 1 0 := by
  obtain ⟨s, hs⟩ := mem_subgroupNPrime_iff.mp x.2; obtain ⟨t, ht⟩ := mem_subgroupNPrime_iff.mp y.2
  have hst : (x * y).1 = matNPrime (s + t) := by rw [Subgroup.coe_mul, ← hs, ← ht, matNPrime_add]
  rw [show (x * y).1 1 0 = s + t by rw [hst, coe_matNPrime]; simp,
    show x.1 1 0 = s by rw [← hs, coe_matNPrime]; simp,
    show y.1 1 0 = t by rw [← ht, coe_matNPrime]; simp]
/-- Complex character $\chi_\tau^{\mathbb{C}} : N' \to \mathbb{T}$ (`matNPrime t ↦ e^{i τ t}`). -/
def charNPrimeComplex (τ : ℝ) : subgroupNPrime →* Circle where
  toFun g := Circle.exp (τ * g.1 1 0)
  map_one' := by simp
  map_mul' x y := by rw [subgroupNPrime_entry10_mul, mul_add, Circle.exp_add]
/-- Evaluation of `charNPrimeComplex τ` on `matNPrime t`. -/
@[simp] theorem coe_charNPrimeComplex_matNPrime (τ t : ℝ) (ht : matNPrime t ∈ subgroupNPrime) :
    (charNPrimeComplex τ ⟨matNPrime t, ht⟩ : ℂ) = Complex.exp (Complex.I * (τ * t)) := by
  rw [show charNPrimeComplex τ ⟨matNPrime t, ht⟩ = Circle.exp (τ * t) from
    congrArg (fun r : ℝ ↦ Circle.exp (τ * r)) (by rw [coe_matNPrime]; simp), Circle.coe_exp]
  congr 1; push_cast; ring
/-- Algebraic dual-number character $\chi_\tau : N' \to \mathbb{R}[\varepsilon]^\times$. -/
def charNPrimeAlg (τ : ℝ) : subgroupNPrime →* (DualNumber ℝ)ˣ where
  toFun g :=
    { val := parabolicAlgExp (τ * g.1 1 0), inv := parabolicAlgExp (-(τ * g.1 1 0))
      val_inv := by rw [← parabolicAlgExp_add, add_neg_cancel]; ext <;> simp
      inv_val := by rw [← parabolicAlgExp_add, neg_add_cancel]; ext <;> simp }
  map_one' := Units.ext (by
    change parabolicAlgExp (τ * (1 : subgroupNPrime).1 1 0) = 1
    rw [show ((1 : subgroupNPrime).1 1 0 : ℝ) = 0 from rfl, mul_zero]; ext <;> simp)
  map_mul' x y := Units.ext (by
    change parabolicAlgExp (τ * (x * y).1 1 0) = _ * _
    rw [subgroupNPrime_entry10_mul, mul_add, parabolicAlgExp_add])
/-- Evaluation of `charNPrimeAlg τ` on `matNPrime t`. -/
@[simp] theorem coe_charNPrimeAlg_matNPrime (τ t : ℝ) (ht : matNPrime t ∈ subgroupNPrime) :
    ((charNPrimeAlg τ ⟨matNPrime t, ht⟩ : (DualNumber ℝ)ˣ) : DualNumber ℝ) =
      parabolicAlgExp (τ * t) :=
  congrArg (fun r : ℝ ↦ parabolicAlgExp (τ * r)) (by rw [coe_matNPrime]; simp)

/-- Explicit $N'$-factor projection $r(M) = \mathrm{matNPrime}(M_{1, 0} / M_{1, 1}) \in N'$. -/
def sl2RMapNPrime (M : SL(2, ℝ)) : SL(2, ℝ) := matNPrime (M 1 0 / M 1 1)
/-- For every $M \in \mathrm{SL}_2(\mathbb{R})$, `sl2RMapNPrime M` lies in `subgroupNPrime`. -/
theorem sl2RMapNPrime_mem_subgroupNPrime (M : SL(2, ℝ)) : sl2RMapNPrime M ∈ subgroupNPrime :=
  mem_subgroupNPrime_iff.mpr ⟨M 1 0 / M 1 1, rfl⟩
/-- When $M_{1, 1} > 0$, $M = s(M_{0, 1} / M_{1, 1}, 1 / M_{1, 1}^2) \, r(M)$. -/
theorem eq_sl2Section_mul_sl2RMapNPrime {M : SL(2, ℝ)} (hd : 0 < M 1 1) :
    M = sl2Section (M 0 1 / M 1 1) (1 / M 1 1 ^ 2) (by positivity) * sl2RMapNPrime M := by
  have hsqrt : Real.sqrt (1 / M 1 1 ^ 2) = 1 / M 1 1 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hd.le]
  have hdet := sl2_det_eq M; apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_sl2Section, sl2RMapNPrime, coe_matNPrime, hsqrt]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> field_simp [hd.ne']
  · linear_combination hdet
  all_goals ring
/-- Evaluation $r(g^{-1} s(u, v)) = \mathrm{matNPrime}(c v / (d + c u))$ when $c u + d > 0$. -/
theorem sl2RMapNPrime_inv_mul_sl2Section (g : SL(2, ℝ)) (u v : ℝ) (hv : 0 < v)
    (hd : 0 < g⁻¹ 1 0 * u + g⁻¹ 1 1) :
    sl2RMapNPrime (g⁻¹ * sl2Section u v hv) =
      matNPrime (g⁻¹ 1 0 * v / (g⁻¹ 1 1 + g⁻¹ 1 0 * u)) := by
  obtain ⟨hM10, hM11⟩ := inv_mul_sl2Section_lower g u v hv
  have hM11_pos : 0 < (g⁻¹ * sl2Section u v hv) 1 1 := by
    rw [hM11]; exact div_pos hd (Real.sqrt_pos.mpr hv)
  rw [sl2RMapNPrime]; congr 1
  rw [div_eq_div_iff hM11_pos.ne' (by linarith : g⁻¹ 1 1 + g⁻¹ 1 0 * u ≠ 0), hM10, hM11]
  field_simp [(Real.sqrt_pos.mpr hv).ne']; rw [Real.sq_sqrt hv.le]; ring

/-- Additive Mackey cocycle $\kappa(g, p) = c v / (c u + d)$ for $p = (u, v)$. -/
def parabolicCocycle (g : SL(2, ℝ)) (p : ℝ × ℝ) : ℝ :=
  g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)
private lemma mul_parabolicCocycle_eq (τ : ℝ) (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) = τ * parabolicCocycle g p := by
  rw [parabolicCocycle]; ring
private lemma parabolicComplexIndRep_eq_cocycle (τ : ℝ) (g : SL(2, ℝ)) (f : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : parabolicComplexIndRep τ g f p =
      Complex.exp (Complex.I * ((τ * parabolicCocycle g p : ℝ) : ℂ)) * f (dualMoebiusInv g p) := by
  rw [parabolicComplexIndRep_def, parabolicCocycle]; congr 2; push_cast; ring
/-- Bridge expressing `parabolicGeomIndRep` via `parabolicRotN` applied to $f(g^{-1} \cdot p)$. -/
theorem parabolicGeomIndRep_eq_parabolicRotN (τ : ℝ) (g : SL(2, ℝ)) (f : ℝ × ℝ → DualNumber ℝ)
    (p : ℝ × ℝ) : parabolicGeomIndRep τ g f p =
      parabolicRotN (τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)) (f (dualMoebiusInv g p)) := by
  rw [parabolicGeomIndRep_def]; set s := τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)
  refine TrivSqZeroExt.ext ?_ ?_
  · change ((1 + (2 * s) • DualNumber.eps) * f (dualMoebiusInv g p)).fst + s = _; simp
  · change ((1 + (2 * s) • DualNumber.eps) * f (dualMoebiusInv g p)).snd + s ^ 2 = _; simp; ring
/-- Character-evaluation bridges for `parabolicComplexIndRep` and `parabolicAlgIndRep`. -/
theorem parabolicIndRep_eq_charNPrime_apply (τ : ℝ) (g : SL(2, ℝ)) (p : ℝ × ℝ) (hp : 0 < p.2)
    (hd : 0 < g⁻¹ 1 0 * p.1 + g⁻¹ 1 1) (fc : ℝ × ℝ → ℂ) (fa : ℝ × ℝ → DualNumber ℝ) :
    parabolicComplexIndRep τ g fc p =
        (charNPrimeComplex τ ⟨sl2RMapNPrime (g⁻¹ * sl2Section p.1 p.2 hp),
          sl2RMapNPrime_mem_subgroupNPrime _⟩ : ℂ) * fc (dualMoebiusInv g p) ∧
      parabolicAlgIndRep τ g fa p =
        ((charNPrimeAlg τ ⟨sl2RMapNPrime (g⁻¹ * sl2Section p.1 p.2 hp),
          sl2RMapNPrime_mem_subgroupNPrime _⟩ : (DualNumber ℝ)ˣ) : DualNumber ℝ) *
          fa (dualMoebiusInv g p) := by
  have hsub : (⟨sl2RMapNPrime (g⁻¹ * sl2Section p.1 p.2 hp),
      sl2RMapNPrime_mem_subgroupNPrime _⟩ : subgroupNPrime) =
      ⟨matNPrime (g⁻¹ 1 0 * p.2 / (g⁻¹ 1 1 + g⁻¹ 1 0 * p.1)),
        mem_subgroupNPrime_iff.mpr ⟨_, rfl⟩⟩ :=
    Subtype.ext (sl2RMapNPrime_inv_mul_sl2Section g p.1 p.2 hp hd)
  refine ⟨?_, ?_⟩
  · rw [parabolicComplexIndRep_eq_cocycle, hsub, coe_charNPrimeComplex_matNPrime,
      parabolicCocycle]; congr 2; push_cast; ring
  · rw [parabolicAlgIndRep_def, hsub, coe_charNPrimeAlg_matNPrime]; congr 2; ring

/-- Identity action `dualMoebiusInv 1 p = p`. -/
@[simp] theorem dualMoebiusInv_one (p : ℝ × ℝ) : dualMoebiusInv 1 p = p := by
  ext <;> simp [dualMoebiusInv_def, sl2BruteAct_def,
    show ((1 : SL(2, ℝ)) 0 0 : ℝ) = 1 from rfl, show ((1 : SL(2, ℝ)) 0 1 : ℝ) = 0 from rfl,
    show ((1 : SL(2, ℝ)) 1 0 : ℝ) = 0 from rfl, show ((1 : SL(2, ℝ)) 1 1 : ℝ) = 1 from rfl]
/-- Vanishing of `parabolicCocycle` at the identity element. -/
@[simp] theorem parabolicCocycle_one (p : ℝ × ℝ) : parabolicCocycle 1 p = 0 := by
  simp [parabolicCocycle, show ((1 : SL(2, ℝ)) 1 0 : ℝ) = 0 from rfl,
    show ((1 : SL(2, ℝ)) 1 1 : ℝ) = 1 from rfl]
private lemma dualMoebiusInv_step {g₁ : SL(2, ℝ)} (g₂ : SL(2, ℝ)) {p : ℝ × ℝ}
    (h₁ : g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1 ≠ 0) :
    (dualMoebiusInv g₁ p).2 = p.2 / (g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1) ^ 2 ∧
      g₂⁻¹ 1 0 * (dualMoebiusInv g₁ p).1 + g₂⁻¹ 1 1 =
        ((g₁ * g₂)⁻¹ 1 0 * p.1 + (g₁ * g₂)⁻¹ 1 1) / (g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1) ∧
      g₂⁻¹ 0 0 * (dualMoebiusInv g₁ p).1 + g₂⁻¹ 0 1 =
        ((g₁ * g₂)⁻¹ 0 0 * p.1 + (g₁ * g₂)⁻¹ 0 1) / (g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1) := by
  have hp1 : (dualMoebiusInv g₁ p).1 =
      (g₁⁻¹ 0 0 * p.1 + g₁⁻¹ 0 1) / (g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1) := by
    rw [dualMoebiusInv_def, sl2BruteAct_def]; simp only [zero_mul, sub_zero, sq]
    exact mul_div_mul_right _ _ h₁
  have hlin (i : Fin 2) : g₂⁻¹ i 0 * (dualMoebiusInv g₁ p).1 + g₂⁻¹ i 1 =
      ((g₁ * g₂)⁻¹ i 0 * p.1 + (g₁ * g₂)⁻¹ i 1) / (g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1) := by
    rw [hp1, mul_div_assoc', div_add' _ _ _ h₁,
      show (g₁ * g₂)⁻¹ i 0 = g₂⁻¹ i 0 * g₁⁻¹ 0 0 + g₂⁻¹ i 1 * g₁⁻¹ 1 0 by
        simp [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two],
      show (g₁ * g₂)⁻¹ i 1 = g₂⁻¹ i 0 * g₁⁻¹ 0 1 + g₂⁻¹ i 1 * g₁⁻¹ 1 1 by
        simp [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]]
    congr 1; ring
  exact ⟨by rw [dualMoebiusInv_def, sl2BruteAct_def]; simp [zero_mul], hlin 1, hlin 0⟩
/-- Right-action composition law for `dualMoebiusInv` away from $c_1 u + d_1 = 0$. -/
theorem dualMoebiusInv_mul {g₁ : SL(2, ℝ)} (g₂ : SL(2, ℝ)) {p : ℝ × ℝ}
    (h₁ : g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1 ≠ 0) :
    dualMoebiusInv (g₁ * g₂) p = dualMoebiusInv g₂ (dualMoebiusInv g₁ p) := by
  obtain ⟨hp2, hD₂, hN₂⟩ := dualMoebiusInv_step g₂ h₁
  have h₁' : p.1 * g₁⁻¹ 1 0 + g₁⁻¹ 1 1 ≠ 0 := fun hc ↦ h₁ (by linarith)
  set D₁₂ := (g₁ * g₂)⁻¹ 1 0 * p.1 + (g₁ * g₂)⁻¹ 1 1; apply Prod.ext
  · change (((g₁ * g₂)⁻¹ 0 0 * p.1 + (g₁ * g₂)⁻¹ 0 1) * D₁₂ - 0 * _ * _ * p.2 ^ 2) /
        (D₁₂ ^ 2 - 0 * _) = ((g₂⁻¹ 0 0 * (dualMoebiusInv g₁ p).1 + g₂⁻¹ 0 1) *
          (g₂⁻¹ 1 0 * (dualMoebiusInv g₁ p).1 + g₂⁻¹ 1 1) - 0 * _ * _ * _) /
        ((g₂⁻¹ 1 0 * (dualMoebiusInv g₁ p).1 + g₂⁻¹ 1 1) ^ 2 - 0 * _)
    rw [hD₂, hN₂]; simp only [zero_mul, sub_zero]
    rcases eq_or_ne D₁₂ 0 with h0 | h0; · rw [h0]; simp
    · field_simp [h₁, h₁', h0]
  · change p.2 / (D₁₂ ^ 2 - 0 * _) =
      (dualMoebiusInv g₁ p).2 / ((g₂⁻¹ 1 0 * (dualMoebiusInv g₁ p).1 + g₂⁻¹ 1 1) ^ 2 - 0 * _)
    rw [hp2, hD₂]; simp only [zero_mul, sub_zero]
    rcases eq_or_ne D₁₂ 0 with h0 | h0; · rw [h0]; simp
    · field_simp [h₁, h0]
/-- Additive cocycle law $\kappa(g_1 g_2, p) = \kappa(g_1, p) + \kappa(g_2, g_1^{-1} \cdot p)$. -/
theorem parabolicCocycle_mul {g₁ g₂ : SL(2, ℝ)} {p : ℝ × ℝ}
    (h₁ : g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1 ≠ 0) (h₁₂ : (g₁ * g₂)⁻¹ 1 0 * p.1 + (g₁ * g₂)⁻¹ 1 1 ≠ 0) :
    parabolicCocycle (g₁ * g₂) p =
      parabolicCocycle g₁ p + parabolicCocycle g₂ (dualMoebiusInv g₁ p) := by
  obtain ⟨hp2, hD₂, -⟩ := dualMoebiusInv_step g₂ h₁; have hdet := sl2_det_eq g₁⁻¹
  rw [parabolicCocycle, parabolicCocycle, parabolicCocycle, hp2, hD₂,
    show g₂⁻¹ 1 0 * (p.2 / (g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1) ^ 2) /
        (((g₁ * g₂)⁻¹ 1 0 * p.1 + (g₁ * g₂)⁻¹ 1 1) / (g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1)) =
      g₂⁻¹ 1 0 * p.2 /
        ((g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1) * ((g₁ * g₂)⁻¹ 1 0 * p.1 + (g₁ * g₂)⁻¹ 1 1)) by
      field_simp [h₁, h₁₂],
    div_add_div _ _ h₁ (mul_ne_zero h₁ h₁₂),
    div_eq_div_iff h₁₂ (mul_ne_zero h₁ (mul_ne_zero h₁ h₁₂)),
    show (g₁ * g₂)⁻¹ 1 0 = g₂⁻¹ 1 0 * g₁⁻¹ 0 0 + g₂⁻¹ 1 1 * g₁⁻¹ 1 0 by
      simp [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two],
    show (g₁ * g₂)⁻¹ 1 1 = g₂⁻¹ 1 0 * g₁⁻¹ 0 1 + g₂⁻¹ 1 1 * g₁⁻¹ 1 1 by
      simp [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]]
  linear_combination (g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1) *
    ((g₂⁻¹ 1 0 * g₁⁻¹ 0 0 + g₂⁻¹ 1 1 * g₁⁻¹ 1 0) * p.1 +
      (g₂⁻¹ 1 0 * g₁⁻¹ 0 1 + g₂⁻¹ 1 1 * g₁⁻¹ 1 1)) * g₂⁻¹ 1 0 * p.2 * hdet

/-- Identity action $\rho_\tau^{\mathbb{C}}(1) f = f$ for `parabolicComplexIndRep`. -/
@[simp] theorem parabolicComplexIndRep_one (τ : ℝ) (f : ℝ × ℝ → ℂ) :
    parabolicComplexIndRep τ 1 f = f := by
  funext p; rw [parabolicComplexIndRep_eq_cocycle, parabolicCocycle_one, dualMoebiusInv_one]; simp
/-- Identity action $\rho_\tau(1) f = f$ for `parabolicAlgIndRep`. -/
@[simp] theorem parabolicAlgIndRep_one (τ : ℝ) (f : ℝ × ℝ → DualNumber ℝ) :
    parabolicAlgIndRep τ 1 f = f := by
  funext p; rw [parabolicAlgIndRep_def, mul_parabolicCocycle_eq, parabolicCocycle_one,
    dualMoebiusInv_one, mul_zero, show parabolicAlgExp 0 = 1 by ext <;> simp, one_mul]
/-- Identity action $\rho_\tau^g(1) f = f$ for `parabolicGeomIndRep`. -/
@[simp] theorem parabolicGeomIndRep_one (τ : ℝ) (f : ℝ × ℝ → DualNumber ℝ) :
    parabolicGeomIndRep τ 1 f = f := by
  funext p; rw [parabolicGeomIndRep_eq_parabolicRotN, mul_parabolicCocycle_eq, parabolicCocycle_one,
    mul_zero, parabolicRotN_zero, dualMoebiusInv_one]
/-- Representation composition law for `parabolicComplexIndRep` away from denominator poles. -/
theorem parabolicComplexIndRep_mul_apply (τ : ℝ) {g₁ g₂ : SL(2, ℝ)} (f : ℝ × ℝ → ℂ) {p : ℝ × ℝ}
    (h₁ : g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1 ≠ 0) (h₁₂ : (g₁ * g₂)⁻¹ 1 0 * p.1 + (g₁ * g₂)⁻¹ 1 1 ≠ 0) :
    parabolicComplexIndRep τ (g₁ * g₂) f p =
      parabolicComplexIndRep τ g₁ (parabolicComplexIndRep τ g₂ f) p := by
  rw [parabolicComplexIndRep_eq_cocycle, parabolicComplexIndRep_eq_cocycle,
    parabolicComplexIndRep_eq_cocycle, parabolicCocycle_mul h₁ h₁₂,
    dualMoebiusInv_mul g₂ h₁, mul_add, show Complex.exp (Complex.I *
        (↑(τ * parabolicCocycle g₁ p + τ * parabolicCocycle g₂ (dualMoebiusInv g₁ p)) : ℂ)) =
      Complex.exp (Complex.I * (τ * parabolicCocycle g₁ p : ℝ)) *
        Complex.exp (Complex.I * (τ * parabolicCocycle g₂ (dualMoebiusInv g₁ p) : ℝ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring, mul_assoc]
/-- Representation composition law for `parabolicAlgIndRep` away from denominator poles. -/
theorem parabolicAlgIndRep_mul_apply (τ : ℝ) {g₁ g₂ : SL(2, ℝ)} (f : ℝ × ℝ → DualNumber ℝ)
    {p : ℝ × ℝ} (h₁ : g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1 ≠ 0)
    (h₁₂ : (g₁ * g₂)⁻¹ 1 0 * p.1 + (g₁ * g₂)⁻¹ 1 1 ≠ 0) :
    parabolicAlgIndRep τ (g₁ * g₂) f p =
      parabolicAlgIndRep τ g₁ (parabolicAlgIndRep τ g₂ f) p := by
  rw [parabolicAlgIndRep_def, parabolicAlgIndRep_def, parabolicAlgIndRep_def,
    mul_parabolicCocycle_eq, mul_parabolicCocycle_eq, mul_parabolicCocycle_eq,
    parabolicCocycle_mul h₁ h₁₂, dualMoebiusInv_mul g₂ h₁, mul_add, parabolicAlgExp_add, mul_assoc]
/-- Representation composition law for `parabolicGeomIndRep` away from denominator poles. -/
theorem parabolicGeomIndRep_mul_apply (τ : ℝ) {g₁ g₂ : SL(2, ℝ)} (f : ℝ × ℝ → DualNumber ℝ)
    {p : ℝ × ℝ} (h₁ : g₁⁻¹ 1 0 * p.1 + g₁⁻¹ 1 1 ≠ 0)
    (h₁₂ : (g₁ * g₂)⁻¹ 1 0 * p.1 + (g₁ * g₂)⁻¹ 1 1 ≠ 0) :
    parabolicGeomIndRep τ (g₁ * g₂) f p =
      parabolicGeomIndRep τ g₁ (parabolicGeomIndRep τ g₂ f) p := by
  rw [parabolicGeomIndRep_eq_parabolicRotN, parabolicGeomIndRep_eq_parabolicRotN,
    parabolicGeomIndRep_eq_parabolicRotN, mul_parabolicCocycle_eq, mul_parabolicCocycle_eq,
    mul_parabolicCocycle_eq, parabolicCocycle_mul h₁ h₁₂, dualMoebiusInv_mul g₂ h₁, mul_add,
    ← parabolicRotN_parabolicRotN]

/-- `parabolicComplexIndRep τ g` bundled as a $\mathbb{C}$-linear endomorphism of `ℝ × ℝ → ℂ`. -/
def parabolicComplexIndRepLinear (τ : ℝ) (g : SL(2, ℝ)) : (ℝ × ℝ → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ) where
  toFun := parabolicComplexIndRep τ g
  map_add' f₁ f₂ := by funext p; simp only [parabolicComplexIndRep_def, Pi.add_apply, mul_add]
  map_smul' a f := by
    funext p; simp only [parabolicComplexIndRep_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- $\mathbb{C}$-linearity of `parabolicComplexIndRep τ g` on `ℝ × ℝ → ℂ`. -/
theorem parabolicComplexIndRep_linear (τ : ℝ) (g : SL(2, ℝ)) (a : ℂ) (f₁ f₂ : ℝ × ℝ → ℂ) :
    parabolicComplexIndRep τ g (a • f₁ + f₂) =
      a • parabolicComplexIndRep τ g f₁ + parabolicComplexIndRep τ g f₂ := by
  funext p; simp only [parabolicComplexIndRep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- `parabolicAlgIndRep τ g` as a `DualNumber ℝ`-linear endomorphism of `ℝ × ℝ → DualNumber ℝ`. -/
def parabolicAlgIndRepLinear (τ : ℝ) (g : SL(2, ℝ)) :
    (ℝ × ℝ → DualNumber ℝ) →ₗ[DualNumber ℝ] (ℝ × ℝ → DualNumber ℝ) where
  toFun := parabolicAlgIndRep τ g
  map_add' f₁ f₂ := by funext p; simp only [parabolicAlgIndRep_def, Pi.add_apply, mul_add]
  map_smul' a f := by
    funext p; simp only [parabolicAlgIndRep_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
/-- `DualNumber ℝ`-linearity of `parabolicAlgIndRep τ g` on `ℝ × ℝ → DualNumber ℝ`. -/
theorem parabolicAlgIndRep_linear (τ : ℝ) (g : SL(2, ℝ)) (a : DualNumber ℝ)
    (f₁ f₂ : ℝ × ℝ → DualNumber ℝ) :
    parabolicAlgIndRep τ g (fun p ↦ a * f₁ p + f₂ p) =
      fun p ↦ a * parabolicAlgIndRep τ g f₁ p + parabolicAlgIndRep τ g f₂ p := by
  funext p; simp only [parabolicAlgIndRep_def]; ring
/-- Exotic linearity of `parabolicGeomIndRep τ g` for `parabolicSMulN` and `parabolicAddN`. -/
theorem parabolicGeomIndRep_linear_exotic (τ : ℝ) (g : SL(2, ℝ)) (a : ℝ)
    (f f₁ f₂ : ℝ × ℝ → DualNumber ℝ) (p : ℝ × ℝ) :
    parabolicGeomIndRep τ g (fun q ↦ parabolicSMulN a (f q)) p =
        parabolicSMulN a (parabolicGeomIndRep τ g f p) ∧
      (parabolicModN (f₁ (dualMoebiusInv g p)) + parabolicModN (f₂ (dualMoebiusInv g p)) ≠ 0 →
        parabolicGeomIndRep τ g (fun q ↦ parabolicAddN (f₁ q) (f₂ q)) p =
          parabolicAddN (parabolicGeomIndRep τ g f₁ p) (parabolicGeomIndRep τ g f₂ p)) :=
  ⟨by rw [parabolicGeomIndRep_eq_parabolicRotN, parabolicGeomIndRep_eq_parabolicRotN,
      parabolicRotN_smul],
   fun hr ↦ by rw [parabolicGeomIndRep_eq_parabolicRotN, parabolicGeomIndRep_eq_parabolicRotN,
      parabolicGeomIndRep_eq_parabolicRotN, parabolicRotN_add _ hr]⟩
/-- Homogeneous-polar lift of `parabolicGeomIndRep τ g` as an $\mathbb{R}$-linear endomorphism. -/
def parabolicHomogIndRep (τ : ℝ) (g : SL(2, ℝ)) :
    (ℝ × ℝ → HomogPolar) →ₗ[ℝ] (ℝ × ℝ → HomogPolar) where
  toFun F p := homogRot (τ * parabolicCocycle g p) (F (dualMoebiusInv g p))
  map_add' F₁ F₂ := funext fun q ↦ (homogPolar_algebraic_properties
    (τ * parabolicCocycle g q) 0 (F₁ (dualMoebiusInv g q)) (F₂ (dualMoebiusInv g q))).2.1
  map_smul' c F := funext fun q ↦ (homogPolar_algebraic_properties
    (τ * parabolicCocycle g q) c (F (dualMoebiusInv g q)) 0).2.2.1
/-- Pointwise evaluation of `parabolicHomogIndRep`. -/
@[simp] theorem parabolicHomogIndRep_apply (τ : ℝ) (g : SL(2, ℝ)) (F : ℝ × ℝ → HomogPolar)
    (p : ℝ × ℝ) : parabolicHomogIndRep τ g F p =
      homogRot (τ * parabolicCocycle g p) (F (dualMoebiusInv g p)) := rfl
/-- `toHomogPolarN` intertwines `parabolicGeomIndRep` with `parabolicHomogIndRep`. -/
theorem toHomogPolarN_parabolicGeomIndRep (τ : ℝ) (g : SL(2, ℝ)) (a : ℝ)
    (f f₁ f₂ : ℝ × ℝ → DualNumber ℝ) (p : ℝ × ℝ) :
    toHomogPolarN (parabolicGeomIndRep τ g f p) =
        parabolicHomogIndRep τ g (toHomogPolarN ∘ f) p ∧
      toHomogPolarN (parabolicGeomIndRep τ g (fun q ↦ parabolicSMulN a (f q)) p) =
        a • toHomogPolarN (parabolicGeomIndRep τ g f p) ∧
      (parabolicModN (f₁ (dualMoebiusInv g p)) + parabolicModN (f₂ (dualMoebiusInv g p)) ≠ 0 →
        toHomogPolarN (parabolicGeomIndRep τ g (fun q ↦ parabolicAddN (f₁ q) (f₂ q)) p) =
          toHomogPolarN (parabolicGeomIndRep τ g f₁ p) +
            toHomogPolarN (parabolicGeomIndRep τ g f₂ p)) := by
  refine ⟨?_, ?_, fun hr ↦ ?_⟩
  · rw [parabolicGeomIndRep_eq_parabolicRotN, mul_parabolicCocycle_eq, parabolicHomogIndRep_apply]
    exact (toHomogPolarN_intertwines (τ * parabolicCocycle g p) 0 _ 0 0).2.2.1
  · rw [(parabolicGeomIndRep_linear_exotic τ g a f f₁ f₂ p).1]
    exact (toHomogPolarN_intertwines 0 a _ 0 0).2.2.2.1
  · rw [(parabolicGeomIndRep_linear_exotic τ g a f f₁ f₂ p).2 hr]
    exact toHomogPolarN_add (by rwa [parabolicGeomIndRep_eq_parabolicRotN,
      parabolicGeomIndRep_eq_parabolicRotN, parabolicModN_rot, parabolicModN_rot])
/-- Unitarity of all three $N'$-characters in their complex, dual-number, and parabolic senses. -/
theorem charNPrime_unitary_properties (τ t : ℝ) (h : subgroupNPrime) (w₁ w₂ : DualNumber ℝ) :
    ‖(charNPrimeComplex τ h : ℂ)‖ = 1 ∧
      ((charNPrimeAlg τ h : (DualNumber ℝ)ˣ) : DualNumber ℝ) *
          dualAlgConj ((charNPrimeAlg τ h : (DualNumber ℝ)ˣ) : DualNumber ℝ) = 1 ∧
      parabolicMulN (parabolicRotN (τ * t) w₁) (parabolicConj (parabolicRotN (τ * t) w₂)) =
        parabolicMulN w₁ (parabolicConj w₂) := by
  refine ⟨Circle.norm_coe _, ?_, parabolicMulN_rot_conj (τ * t) w₁ w₂⟩
  obtain ⟨s, hs⟩ := mem_subgroupNPrime_iff.mp h.2
  rw [show h = ⟨matNPrime s, mem_subgroupNPrime_iff.mpr ⟨s, rfl⟩⟩ from Subtype.ext hs.symm,
    coe_charNPrimeAlg_matNPrime]; ext <;> simp

end Papers.arxiv_0909_4464
end
