module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre J. Chorin and Xuemin Tu, "Interpolation and Iteration for Nonlinear Filters",
arXiv:0910.3241 (v1), https://arxiv.org/abs/0910.3241. Original paper copyright (c) 2009
Alexandre J. Chorin and Xuemin Tu, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Filtering.ImplicitSampling
public import PaperLib.Analysis.Matrix.Cholesky
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sparse Observations for Implicit Particle Filters

Formalization of Section 4 ("Sparse observations") of Alexandre J. Chorin and Xuemin Tu,
"Interpolation and Iteration for Nonlinear Filters" (`arXiv:0910.3241v1`), covering the two-step
joint posterior density, Taylor linearization and Gaussian quadratic-form completion, sequential
Cholesky solving with block-triangular Jacobian determinants, and the fixed-point remainder
equation and literal-vs-repaired exponentiated identity.

## Main declarations

- `Papers.«arxiv-0910.3241».splitLeft`, `Papers.«arxiv-0910.3241».splitRight`,
  `Papers.«arxiv-0910.3241».joinVec`, `Papers.«arxiv-0910.3241».twoStepPotential`,
  `Papers.«arxiv-0910.3241».twoStepUnnormDensity`,
  `Papers.«arxiv-0910.3241».twoStepUnnormDensityProd`,
  `Papers.«arxiv-0910.3241».twoStepUnnormDensityVec`,
  `Papers.«arxiv-0910.3241».integrable_twoStepUnnormDensityProd`,
  `Papers.«arxiv-0910.3241».integrable_twoStepUnnormDensityVec`.
- `Papers.«arxiv-0910.3241».linObsApprox`, `Papers.«arxiv-0910.3241».linObsTarget`,
  `Papers.«arxiv-0910.3241».twoStepLinPotential`,
  `Papers.«arxiv-0910.3241».twoStepCovNext`, `Papers.«arxiv-0910.3241».twoStepInnovCovNext`,
  `Papers.«arxiv-0910.3241».twoStepMeanNext`,
  `Papers.«arxiv-0910.3241».twoStepRemNext`, `Papers.«arxiv-0910.3241».twoStepCovCurr`,
  `Papers.«arxiv-0910.3241».twoStepInnovCovCurr`,
  `Papers.«arxiv-0910.3241».twoStepMeanCurr`, `Papers.«arxiv-0910.3241».twoStepRemCurr`,
  `Papers.«arxiv-0910.3241».quadForm_twoStepLinPotential_eq`.
- `Papers.«arxiv-0910.3241».choleskyFactorOfPosDef`, `Papers.«arxiv-0910.3241».twoStepSimplerSolve`,
  `Papers.«arxiv-0910.3241».seqBlockMatrix`,
  `Papers.«arxiv-0910.3241».det_seqBlockMatrix`, `Papers.«arxiv-0910.3241».seqCholeskyMap`,
  `Papers.«arxiv-0910.3241».hasFDerivAt_seqCholeskyMap`.
- `Papers.«arxiv-0910.3241».twoStepWemiss_of_fixedPoint`, `Papers.«arxiv-0910.3241».bmainLHS`,
  `Papers.«arxiv-0910.3241».literalBmainRHS`,
  `Papers.«arxiv-0910.3241».repairedBmainRHS`, `Papers.«arxiv-0910.3241».twoStep_bmain_repaired`,
  `Papers.«arxiv-0910.3241».exists_bmain_literal_counterexample_fin_two`.

## Source correspondence

- `CT2arxiv.tex` (`arXiv:0910.3241v1`, Section 4, lines 416–566):
  - Eq. (14): `twoStepPotential`, `twoStepUnnormDensity`, `twoStepUnnormDensity_pos`,
    `integrable_twoStepUnnormDensityProd`, `integrable_twoStepUnnormDensityProd_constDiff`,
    `integrable_twoStepUnnormDensityVec`.
  - Eq. (15): `twoStepPotential`, `twoStepWemiss_of_fixedPoint`.
  - Eqs. (16), (17): `linObsApprox`, `linObsTarget`, `linObsApprox_sub_eq`.
  - Eq. (18): `twoStepLinPotential`, `twoStepLinPotential_eq_twoStepPotential`.
  - Eq. (19): `twoStepCovNext`, `twoStepInnovCovNext`, `twoStepMeanNext`, `twoStepRemNext`,
    `quadForm_twoStepNext_completion`, `inv_twoStepCovNext_eq`.
  - Eq. (20): `twoStepCovCurr`, `twoStepInnovCovCurr`, `twoStepMeanCurr`, `twoStepRemCurr`,
    `quadForm_twoStepCurr_completion`, `inv_twoStepCovCurr_eq`, `twoStepRemCurr_eq_paper`.
  - Eq. (21): `quadForm_twoStepLinPotential_eq`.
  - Eq. (22): `twoStepSimplerSolve`, `twoStep_simpler_solve`, `seqBlockMatrix`,
    `det_seqBlockMatrix`, `hasFDerivAt_seqCholeskyMap`.
  - Eq. (23): `twoStepWemiss_of_fixedPoint`.
  - Eq. (24): `bmainLHS`, `literalBmainRHS`, `repairedBmainRHS`, `twoStep_bmain_repaired`,
    `exists_bmain_literal_counterexample_fin_two`.

## Formalization Notes

- `CT2arxiv.tex` (`arXiv:0910.3241v1`, Eq. (24), lines 541–544):
  when multiplying Eq. (23) by `-1` and exponentiating, the minus signs on the three quadratic-form
  terms inside `\exp(...)` on the right-hand side were omitted. For any strictly positive potential
  value the literal right-hand side exceeds `1` while the left-hand side is strictly less than `1`
  (witnessed by `exists_bmain_literal_counterexample_fin_two`); negating the right-hand exponent
  (`repairedBmainRHS`) restores the equality (`twoStep_bmain_repaired`).
- Eq. (14) omits the state-dependent Gaussian normalization factor `|det G_n(X^n)|⁻¹` when `G_n`
  varies with `X^n`; accordingly, `integrable_twoStepUnnormDensityProd` and
  `integrable_twoStepUnnormDensityVec` assume a uniform upper quadratic-form bound `hGCurr_bdd`
  (`G_n(x)ᵀ G_n(x) ≤ M • 1`, automatic for constant diffusion in
  `integrable_twoStepUnnormDensityProd_constDiff`).
- Routine notational slips in `CT2arxiv.tex` (`H_{n+1}`, `z^{n+1}` in Eq. (19) at L475;
  `K_{jj}^{n+1}` in Eq. (20) at L501; missing transpose `^*` on `(h(X^{n+1})-b^{n+1})` in Eq. (23)
  at L535) are resolved directly by context.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_0910_3241

/-! ### 1. Two-step joint posterior potential, density, positivity, and integrability -/

section TwoStepDensity
variable {m k : ℕ}

/-- First `m` coordinates of `EuclideanSpace ℝ (Fin (m + m))` as `Fin m → ℝ`. -/
def splitLeft (x : EuclideanSpace ℝ (Fin (m + m))) : Fin m → ℝ := fun i ↦ x (Fin.castAdd m i)
lemma splitLeft_def : (splitLeft : EuclideanSpace ℝ (Fin (m + m)) → Fin m → ℝ) =
    fun x i ↦ x (Fin.castAdd m i) := rfl
@[simp, grind =] lemma splitLeft_apply (x : EuclideanSpace ℝ (Fin (m + m))) (i : Fin m) :
    splitLeft x i = x (Fin.castAdd m i) := rfl

/-- Second `m` coordinates of `EuclideanSpace ℝ (Fin (m + m))` as `Fin m → ℝ`. -/
def splitRight (x : EuclideanSpace ℝ (Fin (m + m))) : Fin m → ℝ := fun i ↦ x (Fin.natAdd m i)
lemma splitRight_def : (splitRight : EuclideanSpace ℝ (Fin (m + m)) → Fin m → ℝ) =
    fun x i ↦ x (Fin.natAdd m i) := rfl
@[simp, grind =] lemma splitRight_apply (x : EuclideanSpace ℝ (Fin (m + m))) (i : Fin m) :
    splitRight x i = x (Fin.natAdd m i) := rfl

/-- Concatenation of two vectors `u v : Fin m → ℝ` into `EuclideanSpace ℝ (Fin (m + m))`. -/
def joinVec (u v : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + m)) := WithLp.toLp 2 (Fin.addCases u v)
lemma joinVec_def (u v : Fin m → ℝ) : joinVec u v = WithLp.toLp 2 (Fin.addCases u v) := rfl
@[simp, grind =] lemma splitLeft_joinVec (u v : Fin m → ℝ) : splitLeft (joinVec u v) = u := by
  ext i; rw [splitLeft_apply, joinVec_def, WithLp.ofLp_toLp, Fin.addCases_left]
@[simp, grind =] lemma splitRight_joinVec (u v : Fin m → ℝ) : splitRight (joinVec u v) = v := by
  ext i; rw [splitRight_apply, joinVec_def, WithLp.ofLp_toLp, Fin.addCases_right]
@[simp] lemma joinVec_splitLeft_splitRight (x : EuclideanSpace ℝ (Fin (m + m))) :
    joinVec (splitLeft x) (splitRight x) = x := by
  ext i; exact Fin.addCases_castAdd_natAdd (fun j ↦ x j) i
lemma norm_sq_joinVec (u v : Fin m → ℝ) : ‖joinVec u v‖ ^ 2 = u ⬝ᵥ u + v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp only [joinVec_def, WithLp.ofLp_toLp, dotProduct, sq, Fin.addCases_left, Fin.addCases_right]

private lemma posSemidef_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma posDef_gram_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    (Aᵀ * A).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_of_isUnit hA)

section DensityDefs
variable (xPrev fPrev : Fin m → ℝ) (GPrev : Matrix (Fin m) (Fin m) ℝ)
  (fCurr : (Fin m → ℝ) → Fin m → ℝ) (GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
  (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)

/-- Two-step joint posterior negative log-potential on `(xCurr, xNext)`. -/
noncomputable def twoStepPotential (xCurr xNext : Fin m → ℝ) : ℝ :=
  1 / 2 * ((xCurr - xPrev - fPrev) ⬝ᵥ (GPrevᵀ * GPrev)⁻¹ *ᵥ (xCurr - xPrev - fPrev)) +
    1 / 2 * ((xNext - xCurr - fCurr xCurr) ⬝ᵥ
      ((GCurr xCurr)ᵀ * GCurr xCurr)⁻¹ *ᵥ (xNext - xCurr - fCurr xCurr)) +
    1 / 2 * ((h xNext - bNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (h xNext - bNext))
lemma twoStepPotential_def : twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q =
    fun xCurr xNext ↦
      1 / 2 * ((xCurr - xPrev - fPrev) ⬝ᵥ (GPrevᵀ * GPrev)⁻¹ *ᵥ (xCurr - xPrev - fPrev)) +
        1 / 2 * ((xNext - xCurr - fCurr xCurr) ⬝ᵥ
          ((GCurr xCurr)ᵀ * GCurr xCurr)⁻¹ *ᵥ (xNext - xCurr - fCurr xCurr)) +
        1 / 2 * ((h xNext - bNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (h xNext - bNext)) := rfl
@[simp, grind =] lemma twoStepPotential_apply (xCurr xNext : Fin m → ℝ) :
    twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext =
      1 / 2 * ((xCurr - xPrev - fPrev) ⬝ᵥ (GPrevᵀ * GPrev)⁻¹ *ᵥ (xCurr - xPrev - fPrev)) +
        1 / 2 * ((xNext - xCurr - fCurr xCurr) ⬝ᵥ
          ((GCurr xCurr)ᵀ * GCurr xCurr)⁻¹ *ᵥ (xNext - xCurr - fCurr xCurr)) +
        1 / 2 * ((h xNext - bNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (h xNext - bNext)) := rfl

/-- Unnormalized two-step joint posterior density `exp (-twoStepPotential ...)`. -/
noncomputable def twoStepUnnormDensity (xCurr xNext : Fin m → ℝ) : ℝ :=
  Real.exp (-twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext)
lemma twoStepUnnormDensity_def : twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q =
    fun xCurr xNext ↦
      Real.exp (-twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext) := rfl
@[simp, grind =] lemma twoStepUnnormDensity_apply (xCurr xNext : Fin m → ℝ) :
    twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext =
      Real.exp (-twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext) := rfl

/-- Unnormalized two-step density on `EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)`. -/
noncomputable def twoStepUnnormDensityProd
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q p.1.ofLp p.2.ofLp
lemma twoStepUnnormDensityProd_def :
    twoStepUnnormDensityProd xPrev fPrev GPrev fCurr GCurr h bNext Q =
      fun p ↦ twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q p.1.ofLp p.2.ofLp := rfl
@[simp, grind =] lemma twoStepUnnormDensityProd_apply
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    twoStepUnnormDensityProd xPrev fPrev GPrev fCurr GCurr h bNext Q p =
      twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q p.1.ofLp p.2.ofLp := rfl

/-- Unnormalized two-step density on `EuclideanSpace ℝ (Fin (m + m))`. -/
noncomputable def twoStepUnnormDensityVec (x : EuclideanSpace ℝ (Fin (m + m))) : ℝ :=
  twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q (splitLeft x) (splitRight x)
lemma twoStepUnnormDensityVec_def :
    twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q =
      fun x ↦ twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q
        (splitLeft x) (splitRight x) := rfl
@[simp, grind =] lemma twoStepUnnormDensityVec_apply (x : EuclideanSpace ℝ (Fin (m + m))) :
    twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x =
      twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q
        (splitLeft x) (splitRight x) := rfl

/-- Nonnegativity of `twoStepPotential` for arbitrary real matrices `GPrev`, `GCurr`, `Q`. -/
theorem twoStepPotential_nonneg (xCurr xNext : Fin m → ℝ) :
    0 ≤ twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext := by
  have h1 : 0 ≤ (xCurr - xPrev - fPrev) ⬝ᵥ (GPrevᵀ * GPrev)⁻¹ *ᵥ (xCurr - xPrev - fPrev) := by
    simpa only [star_trivial] using (posSemidef_gram GPrev).inv.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ (xNext - xCurr - fCurr xCurr) ⬝ᵥ
      ((GCurr xCurr)ᵀ * GCurr xCurr)⁻¹ *ᵥ (xNext - xCurr - fCurr xCurr) := by
    simpa only [star_trivial] using (posSemidef_gram (GCurr xCurr)).inv.dotProduct_mulVec_nonneg _
  have h3 : 0 ≤ (h xNext - bNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (h xNext - bNext) := by
    simpa only [star_trivial] using (posSemidef_gram Q).inv.dotProduct_mulVec_nonneg _
  rw [twoStepPotential_apply]; linarith

/-- Strict positivity of `twoStepUnnormDensity` at every `(xCurr, xNext)`. -/
theorem twoStepUnnormDensity_pos (xCurr xNext : Fin m → ℝ) :
    0 < twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext := Real.exp_pos _

/-- Upper bound `twoStepUnnormDensity ... ≤ 1`. -/
theorem twoStepUnnormDensity_le_one (xCurr xNext : Fin m → ℝ) :
    twoStepUnnormDensity xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext ≤ 1 := by
  rw [twoStepUnnormDensity_apply, Real.exp_le_one_iff, neg_nonpos]
  exact twoStepPotential_nonneg xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext

end DensityDefs

private lemma dotProduct_eq_inner_toLp {n : ℕ} (u v : Fin n → ℝ) :
    u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_le_norm_mul_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : v ⬝ᵥ A *ᵥ v ≤ ‖A‖ * (v ⬝ᵥ v) := by
  have hcs := real_inner_le_norm (WithLp.toLp 2 v) (A.toEuclideanLin (WithLp.toLp 2 v))
  have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner_toLp]
  have hmul : ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫ = v ⬝ᵥ A *ᵥ v := by
    simpa [Matrix.toLin'_apply] using (dotProduct_eq_inner_toLp v (A *ᵥ v)).symm
  rw [hmul] at hcs
  calc v ⬝ᵥ A *ᵥ v ≤ ‖WithLp.toLp 2 v‖ * ‖A.toEuclideanLin (WithLp.toLp 2 v)‖ := hcs
    _ ≤ ‖WithLp.toLp 2 v‖ * (‖A‖ * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le A _) (norm_nonneg _)
    _ = ‖A‖ * (v ⬝ᵥ v) := by rw [← hnorm]; ring

private lemma le_dotProduct_inv_mulVec_of_posDef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ v : Fin n → ℝ, v ⬝ᵥ C *ᵥ v ≤ M * (v ⬝ᵥ v)) (v : Fin n → ℝ) :
    M⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ C⁻¹ *ᵥ v := by
  by_cases hv : v = 0
  · subst hv; simp
  have hvv : 0 < v ⬝ᵥ v := by
    simpa only [Matrix.one_mulVec, star_trivial] using
      (Matrix.PosDef.one (n := Fin n)).dotProduct_mulVec_pos hv
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt C
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)
  have hSS : S * S = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hS_unit : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show S.det = √C.det by simpa using hC.posSemidef.det_sqrt]
    exact (Real.sqrt_pos.mpr hC.det_pos).ne'
  have hS_symm : Sᵀ = S := hS_psd.isHermitian.isSymm.eq
  have hSinvT : (S⁻¹)ᵀ = S⁻¹ := hS_psd.inv.isHermitian.isSymm.eq
  have huv : ‖WithLp.toLp 2 (S⁻¹ *ᵥ v)‖ ^ 2 = v ⬝ᵥ C⁻¹ *ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner_toLp]
    nth_rw 1 [← Matrix.vecMul_transpose]
    rw [hSinvT, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_inv_rev, hSS]
  have hwv : ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 = v ⬝ᵥ C *ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner_toLp]
    nth_rw 1 [← Matrix.vecMul_transpose]
    rw [hS_symm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hSS]
  have hdot : v ⬝ᵥ v = ⟪WithLp.toLp 2 (S⁻¹ *ᵥ v), WithLp.toLp 2 (S *ᵥ v)⟫ := by
    rw [← dotProduct_eq_inner_toLp, ← Matrix.vecMul_transpose S⁻¹ v, hSinvT,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS_unit), Matrix.one_mulVec]
  have hcs : v ⬝ᵥ v ≤ ‖WithLp.toLp 2 (S⁻¹ *ᵥ v)‖ * ‖WithLp.toLp 2 (S *ᵥ v)‖ :=
    hdot ▸ real_inner_le_norm _ _
  have hsq : (v ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ C⁻¹ *ᵥ v) * (v ⬝ᵥ C *ᵥ v) := by
    rw [← huv, ← hwv, ← mul_pow]; exact pow_le_pow_left₀ hvv.le hcs 2
  have hmul : (v ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ C⁻¹ *ᵥ v) * (M * (v ⬝ᵥ v)) :=
    hsq.trans (mul_le_mul_of_nonneg_left (hbound v) (huv ▸ sq_nonneg _))
  rw [← div_eq_inv_mul, div_le_iff₀ hM]; nlinarith

private lemma lintegral_exp_neg_quadForm_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (μ : Fin n → ℝ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ((x.ofLp - μ) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ))))
          ∂volume = ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) * √S.det) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let c : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) * √S.det
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.sqrt_pos.mpr hS.det_pos)
  have hcongr : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.exp (-(1 / 2 : ℝ) * ((x.ofLp - μ) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ))) =
        c * TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S x := fun x ↦ by
    have hsub : x - WithLp.toLp 2 μ = WithLp.toLp 2 (x.ofLp - μ) := by ext i; rfl
    have hquad : ⟪x - WithLp.toLp 2 μ, S⁻¹.toEuclideanLin (x - WithLp.toLp 2 μ)⟫ =
        (x.ofLp - μ) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ) := by rw [hsub, ← dotProduct_eq_inner_toLp]; rfl
    have hpi : (2 * Real.pi) ^ ((n : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) = 1 := by
      rw [Fintype.card_fin, ← Real.rpow_add h2pi, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have hS_pow : √S.det * S.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hS.det_pos,
        show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only [c]; rw [hquad]
    calc Real.exp (-(1 / 2 : ℝ) * ((x.ofLp - μ) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ)))
        = 1 * 1 * Real.exp (-((x.ofLp - μ) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ)) / 2) := by ring_nf
      _ = ((2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2)) *
          (√S.det * S.det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-((x.ofLp - μ) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ)) / 2) := by rw [hpi, hS_pow]
      _ = _ := by ring
  have hpdf : ∀ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S x) =
        TauCeti.Probability.multivariateGaussianPDF (WithLp.toLp 2 μ) S x := fun x ↦
    congrFun (TauCeti.Probability.multivariateGaussianPDF_def (WithLp.toLp 2 μ) S).symm x
  simp_rw [hcongr, ENNReal.ofReal_mul hc_pos.le, hpdf]
  rw [lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)]
  have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν Set.univ)
    (TauCeti.Probability.multivariateGaussian_eq_withDensity hS (WithLp.toLp 2 μ))
  have hprob : ∫⁻ x : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDF (WithLp.toLp 2 μ) S x ∂volume = 1 := by
    simpa only [IsProbabilityMeasure.measure_univ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] using h1.symm
  rw [hprob, mul_one]

private lemma measurable_matrix_inv {n : ℕ} : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    have hf : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹ i j) =
        fun A ↦ Ring.inverse A.det * A.adjugate i j :=
      funext fun A ↦ by simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    rw [hf]
    exact ((show Measurable (fun r : ℝ ↦ Ring.inverse r) by
        simpa only [Ring.inverse_eq_inv'] using measurable_inv).comp
      (continuous_id.matrix_det (n := Fin n)).measurable).mul
      ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_id.matrix_adjugate)).measurable

private lemma measurable_twoStepUnnormDensityProd (xPrev fPrev : Fin m → ℝ)
    (GPrev : Matrix (Fin m) (Fin m) ℝ) {fCurr : (Fin m → ℝ) → Fin m → ℝ}
    {GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {h : (Fin m → ℝ) → Fin k → ℝ}
    (hf : Measurable fCurr) (hG : Measurable GCurr) (hh : Measurable h) (bNext : Fin k → ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (twoStepUnnormDensityProd xPrev fPrev GPrev fCurr GCurr h bNext Q) := by
  let E := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
  rw [twoStepUnnormDensityProd_def]
  have hL1 : Measurable (fun p : E ↦ p.1.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp measurable_fst
  have hL2 : Measurable (fun p : E ↦ p.2.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp measurable_snd
  have hdot : ∀ {n : ℕ} {u v : E → Fin n → ℝ},
      Measurable u → Measurable v → Measurable (fun p ↦ u p ⬝ᵥ v p) := fun hu hv ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply i).comp hv)
  have hmv : ∀ {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℝ} {v : E → Fin n → ℝ},
      Measurable A → Measurable v → Measurable (fun p ↦ A p *ᵥ v p) := fun hA hv ↦
    measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
        ((measurable_pi_apply j).comp hv)
  have hG_prod : Measurable (fun p : E ↦ ((GCurr p.1.ofLp)ᵀ * GCurr p.1.ofLp)⁻¹) := by
    refine measurable_matrix_inv.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_pi_apply i).comp ((measurable_pi_apply r).comp (hG.comp hL1))).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp (hG.comp hL1)))
  have hv1 : Measurable (fun p : E ↦ p.1.ofLp - xPrev - fPrev) :=
    (hL1.sub measurable_const).sub measurable_const
  have hv2 : Measurable (fun p : E ↦ p.2.ofLp - p.1.ofLp - fCurr p.1.ofLp) :=
    (hL2.sub hL1).sub (hf.comp hL1)
  have hv3 : Measurable (fun p : E ↦ h p.2.ofLp - bNext) := (hh.comp hL2).sub measurable_const
  exact Real.measurable_exp.comp (((measurable_const.mul (hdot hv1 (hmv measurable_const hv1))).add
    (measurable_const.mul (hdot hv2 (hmv hG_prod hv2)))).add
    (measurable_const.mul (hdot hv3 (hmv measurable_const hv3)))).neg

/-- **Joint Lebesgue integrability** of `twoStepUnnormDensityProd` on
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)` under invertible `GPrev`, `GCurr x` and
uniformly upper-bounded diffusion quadratic form. -/
theorem integrable_twoStepUnnormDensityProd (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev)
    {fCurr : (Fin m → ℝ) → Fin m → ℝ} {GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {h : (Fin m → ℝ) → Fin k → ℝ} (hf : Measurable fCurr) (hG : Measurable GCurr)
    (hh : Measurable h) (hGCurr_unit : ∀ x, IsUnit (GCurr x)) {M : ℝ} (hM : 0 < M)
    (hGCurr_bdd : ∀ x v : Fin m → ℝ, v ⬝ᵥ ((GCurr x)ᵀ * GCurr x) *ᵥ v ≤ M * (v ⬝ᵥ v))
    (bNext : Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    Integrable (twoStepUnnormDensityProd xPrev fPrev GPrev fCurr GCurr h bNext Q) volume := by
  have hmeas := measurable_twoStepUnnormDensityProd xPrev fPrev GPrev hf hG hh bNext Q
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p ↦ by
    rw [twoStepUnnormDensityProd_apply]; exact (twoStepUnnormDensity_pos _ _ _ _ _ _ _ _ _ _).le),
    Measure.volume_eq_prod, lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
  let CPrev : Matrix (Fin m) (Fin m) ℝ := GPrevᵀ * GPrev
  have hCPrev : CPrev.PosDef := posDef_gram_of_isUnit hGPrev
  let CMax : Matrix (Fin m) (Fin m) ℝ := M • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hCMax : CMax.PosDef := Matrix.PosDef.one.smul hM
  have hCMax_inv : CMax⁻¹ = M⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    Matrix.inv_eq_right_inv (by simp [CMax, hM.ne'])
  let b₁ (x₁ : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ := ENNReal.ofReal
    (Real.exp (-(1 / 2 : ℝ) *
      ((x₁.ofLp - (xPrev + fPrev)) ⬝ᵥ CPrev⁻¹ *ᵥ (x₁.ofLp - (xPrev + fPrev)))))
  let b₂ (x₁ x₂ : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
    ((x₂.ofLp - (x₁.ofLp + fCurr x₁.ofLp)) ⬝ᵥ CMax⁻¹ *ᵥ (x₂.ofLp - (x₁.ofLp + fCurr x₁.ofLp)))))
  have hbound : ∀ x₁ x₂,
      ENNReal.ofReal (twoStepUnnormDensityProd xPrev fPrev GPrev fCurr GCurr h bNext Q (x₁, x₂)) ≤
        b₁ x₁ * b₂ x₁ x₂ := fun x₁ x₂ ↦ by
    dsimp [b₁, b₂]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← Real.exp_add, Real.exp_le_exp]
    have hobs : 0 ≤ (h x₂.ofLp - bNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (h x₂.ofLp - bNext) := by
      simpa only [star_trivial] using (posSemidef_gram Q).inv.dotProduct_mulVec_nonneg _
    have hlow := le_dotProduct_inv_mulVec_of_posDef (posDef_gram_of_isUnit (hGCurr_unit x₁.ofLp))
      hM (hGCurr_bdd x₁.ofLp) (x₂.ofLp - x₁.ofLp - fCurr x₁.ofLp)
    have hCMax_dot : (x₂.ofLp - (x₁.ofLp + fCurr x₁.ofLp)) ⬝ᵥ
        CMax⁻¹ *ᵥ (x₂.ofLp - (x₁.ofLp + fCurr x₁.ofLp)) =
        M⁻¹ * ((x₂.ofLp - x₁.ofLp - fCurr x₁.ofLp) ⬝ᵥ (x₂.ofLp - x₁.ofLp - fCurr x₁.ofLp)) := by
      rw [show x₂.ofLp - (x₁.ofLp + fCurr x₁.ofLp) = x₂.ofLp - x₁.ofLp - fCurr x₁.ofLp by abel,
        hCMax_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [show x₁.ofLp - (xPrev + fPrev) = x₁.ofLp - xPrev - fPrev by abel, hCMax_dot]; linarith
  let K₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 2) * √CMax.det)
  have hinner : ∀ x₁, ∫⁻ x₂, ENNReal.ofReal
      (twoStepUnnormDensityProd xPrev fPrev GPrev fCurr GCurr h bNext Q (x₁, x₂)) ∂volume ≤
      b₁ x₁ * K₂ := fun x₁ ↦ (lintegral_mono (hbound x₁)).trans_eq (by
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_exp_neg_quadForm_eq hCMax (x₁.ofLp + fCurr x₁.ofLp)])
  calc ∫⁻ x₁, ∫⁻ x₂, ENNReal.ofReal (twoStepUnnormDensityProd
          xPrev fPrev GPrev fCurr GCurr h bNext Q (x₁, x₂)) ∂volume ∂volume
      ≤ ∫⁻ x₁, b₁ x₁ * K₂ ∂volume := lintegral_mono hinner
    _ = (∫⁻ x₁, b₁ x₁ ∂volume) * K₂ := lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 2) * √CPrev.det) * K₂ := by
        rw [lintegral_exp_neg_quadForm_eq hCPrev (xPrev + fPrev)]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Joint Lebesgue integrability of `twoStepUnnormDensityProd` for constant invertible `G₀`. -/
theorem integrable_twoStepUnnormDensityProd_constDiff (xPrev fPrev : Fin m → ℝ)
    {GPrev G₀ : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev) (hG₀ : IsUnit G₀)
    {fCurr : (Fin m → ℝ) → Fin m → ℝ} {h : (Fin m → ℝ) → Fin k → ℝ}
    (hf : Measurable fCurr) (hh : Measurable h) (bNext : Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    Integrable
      (twoStepUnnormDensityProd xPrev fPrev GPrev fCurr (fun _ ↦ G₀) h bNext Q) volume := by
  refine integrable_twoStepUnnormDensityProd xPrev fPrev hGPrev hf measurable_const hh (fun _ ↦ hG₀)
    (by positivity : (0 : ℝ) < ‖G₀ᵀ * G₀‖ + 1) (fun _ v ↦ ?_) bNext Q
  have hvv : 0 ≤ v ⬝ᵥ v := by
    simpa only [Matrix.one_mulVec, star_trivial] using
      (Matrix.PosDef.one (n := Fin m)).posSemidef.dotProduct_mulVec_nonneg v
  nlinarith [dotProduct_le_norm_mul_dotProduct (G₀ᵀ * G₀) v]

private def subtypeLtEquiv (m : ℕ) : {i : Fin (m + m) // i.1 < m} ≃ Fin m where
  toFun i := ⟨i.1.1, i.2⟩
  invFun j := ⟨Fin.castAdd m j, j.2⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

private def subtypeGeEquiv (m : ℕ) : {i : Fin (m + m) // ¬ i.1 < m} ≃ Fin m where
  toFun i := ⟨i.1.1 - m, by omega⟩
  invFun j := ⟨Fin.natAdd m j, by simp⟩
  left_inv i := by ext; simp only [Fin.val_natAdd]; omega
  right_inv j := by ext; simp

private lemma measurePreserving_finAddEquivProd (m : ℕ) :
    MeasurePreserving
      (⇑(EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := m))) volume volume := by
  let e1 := PiLp.volume_preserving_ofLp (Fin (m + m))
  let e2 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (m + m) ↦ ℝ) (fun i ↦ i.1 < m)
  let e3 := (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (subtypeLtEquiv m)).prod
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (subtypeGeEquiv m))
  let e4 := (PiLp.volume_preserving_toLp (Fin m)).prod (PiLp.volume_preserving_toLp (Fin m))
  refine ((e4.comp e3).comp (e2.comp e1)).congr
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := m)).continuous.measurable
    (Filter.Eventually.of_forall fun x ↦ Prod.ext (by ext i; rfl) (by
      ext i
      have h1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) (subtypeGeEquiv m))
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (m + m) ↦ ℝ)
            (fun i ↦ i.1 < m)) x.ofLp).2 ((subtypeGeEquiv m) ⟨Fin.natAdd m i, by simp⟩) =
          x.ofLp (Fin.natAdd m i) := by
        rw [MeasurableEquiv.coe_piCongrLeft]
        exact Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ ℝ) (subtypeGeEquiv m) _ _
      have h1' : (subtypeGeEquiv m) ⟨Fin.natAdd m i, by simp⟩ = i := (subtypeGeEquiv m).right_inv i
      rw [h1'] at h1
      have h2 : (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := m) x).2.ofLp i =
          x.ofLp (Fin.natAdd m i) := by
        change x.ofLp (finSumFinEquiv (Sum.inr i)) = x.ofLp (Fin.natAdd m i)
        rw [finSumFinEquiv_apply_right]
      exact h1.trans h2.symm))

/-- Joint Lebesgue integrability, positivity, and finiteness of the two-step normalizing constant
on `EuclideanSpace ℝ (Fin (m + m))`. -/
theorem integrable_twoStepUnnormDensityVec (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev)
    {fCurr : (Fin m → ℝ) → Fin m → ℝ} {GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {h : (Fin m → ℝ) → Fin k → ℝ} (hf : Measurable fCurr) (hG : Measurable GCurr)
    (hh : Measurable h) (hGCurr_unit : ∀ x, IsUnit (GCurr x)) {M : ℝ} (hM : 0 < M)
    (hGCurr_bdd : ∀ x v : Fin m → ℝ, v ⬝ᵥ ((GCurr x)ᵀ * GCurr x) *ᵥ v ≤ M * (v ⬝ᵥ v))
    (bNext : Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    Integrable (twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q) volume ∧
      0 < ∫⁻ x, ENNReal.ofReal
        (twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x) ∂volume ∧
      ∫⁻ x, ENNReal.ofReal
        (twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x) ∂volume < ⊤ := by
  have hint_prod := integrable_twoStepUnnormDensityProd xPrev fPrev hGPrev hf hG hh hGCurr_unit
    hM hGCurr_bdd bNext Q
  have hcomp : twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q =
      (twoStepUnnormDensityProd xPrev fPrev GPrev fCurr GCurr h bNext Q) ∘
        ⇑(EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := m)) := by funext x; rfl
  have hint : Integrable (twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q) volume :=
    hcomp ▸ (measurePreserving_finAddEquivProd m).integrable_comp_of_integrable hint_prod
  have hmeas_vec :
      Measurable (twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q) :=
    hcomp ▸ (measurable_twoStepUnnormDensityProd xPrev fPrev GPrev hf hG hh bNext Q).comp
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := m)).continuous.measurable
  have hlt : ∫⁻ x, ENNReal.ofReal
      (twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x) ∂volume < ⊤ := by
    have hfin := hint.hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ by
      rw [twoStepUnnormDensityVec_apply]; exact (twoStepUnnormDensity_pos _ _ _ _ _ _ _ _ _ _).le)]
      at hfin
  have hpos : 0 < ∫⁻ x, ENNReal.ofReal
      (twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x) ∂volume := by
    by_contra h0
    have hae := (lintegral_eq_zero_iff hmeas_vec.ennreal_ofReal).mp
      (le_antisymm (not_lt.mp h0) bot_le)
    have huniv : {x : EuclideanSpace ℝ (Fin (m + m)) | ENNReal.ofReal
        (twoStepUnnormDensityVec xPrev fPrev GPrev fCurr GCurr h bNext Q x) ≠ 0} = Set.univ := by
      ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦
        (ENNReal.ofReal_pos.mpr (twoStepUnnormDensity_pos _ _ _ _ _ _ _ _ _ _)).ne'⟩
    exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' (huniv ▸ ae_iff.mp hae)
  exact ⟨hint, hpos, hlt⟩

end TwoStepDensity

/-! ### 2. Two-step Taylor linearization and quadratic completion -/

section TaylorAndCompletion
variable {m k : ℕ}

/-- First-order Taylor linearization of `h` around `xRef`. -/
def linObsApprox (h : (Fin m → ℝ) → Fin k → ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    (xRef xNext : Fin m → ℝ) : Fin k → ℝ := h xRef + HNext *ᵥ (xNext - xRef)
lemma linObsApprox_def (h : (Fin m → ℝ) → Fin k → ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    (xRef : Fin m → ℝ) : linObsApprox h HNext xRef = fun xNext ↦ h xRef + HNext *ᵥ (xNext - xRef) :=
  rfl
@[simp, grind =] lemma linObsApprox_apply (h : (Fin m → ℝ) → Fin k → ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) (xRef xNext : Fin m → ℝ) :
    linObsApprox h HNext xRef xNext = h xRef + HNext *ᵥ (xNext - xRef) := rfl

/-- Effective linear observation vector `bNext - h(xRef) + HNext *ᵥ xRef`. -/
def linObsTarget (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) (xRef : Fin m → ℝ) : Fin k → ℝ :=
  bNext - h xRef + HNext *ᵥ xRef
lemma linObsTarget_def (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) (xRef : Fin m → ℝ) :
    linObsTarget h bNext HNext xRef = bNext - h xRef + HNext *ᵥ xRef := rfl
@[simp, grind =] lemma linObsTarget_apply (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) (xRef : Fin m → ℝ) (i : Fin k) :
    linObsTarget h bNext HNext xRef i = (bNext - h xRef + HNext *ᵥ xRef) i := rfl

/-- Equivalence `linObsApprox h HNext xRef xNext - bNext = HNext *ᵥ xNext - linObsTarget ...`. -/
theorem linObsApprox_sub_eq (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) (xRef xNext : Fin m → ℝ) :
    linObsApprox h HNext xRef xNext - bNext = HNext *ᵥ xNext - linObsTarget h bNext HNext xRef := by
  rw [linObsApprox_apply, linObsTarget_def, Matrix.mulVec_sub]; abel

/-- At a fixed point `xRef = xNext`, `HNext *ᵥ xNext - linObsTarget` equals `h xNext - bNext`. -/
theorem mulVec_sub_linObsTarget_self (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) (xNext : Fin m → ℝ) :
    HNext *ᵥ xNext - linObsTarget h bNext HNext xNext = h xNext - bNext := by
  rw [linObsTarget_def]; abel

section LinPotentialDefs
variable (xPrev fPrev : Fin m → ℝ) (GPrev : Matrix (Fin m) (Fin m) ℝ) (fCurrJ : Fin m → ℝ)
  (GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ) (zNext : Fin k → ℝ)
  (Q : Matrix (Fin k) (Fin k) ℝ)

/-- Two-step linearized quadratic potential. -/
noncomputable def twoStepLinPotential (xCurr xNext : Fin m → ℝ) : ℝ :=
  1 / 2 * ((xCurr - xPrev - fPrev) ⬝ᵥ (GPrevᵀ * GPrev)⁻¹ *ᵥ (xCurr - xPrev - fPrev)) +
    1 / 2 * ((xNext - xCurr - fCurrJ) ⬝ᵥ (GCurrJᵀ * GCurrJ)⁻¹ *ᵥ (xNext - xCurr - fCurrJ)) +
    1 / 2 * ((HNext *ᵥ xNext - zNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (HNext *ᵥ xNext - zNext))
lemma twoStepLinPotential_def : twoStepLinPotential xPrev fPrev GPrev fCurrJ GCurrJ HNext zNext Q =
    fun xCurr xNext ↦
      1 / 2 * ((xCurr - xPrev - fPrev) ⬝ᵥ (GPrevᵀ * GPrev)⁻¹ *ᵥ (xCurr - xPrev - fPrev)) +
        1 / 2 * ((xNext - xCurr - fCurrJ) ⬝ᵥ (GCurrJᵀ * GCurrJ)⁻¹ *ᵥ (xNext - xCurr - fCurrJ)) +
        1 / 2 * ((HNext *ᵥ xNext - zNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (HNext *ᵥ xNext - zNext)) := rfl
@[simp, grind =] lemma twoStepLinPotential_apply (xCurr xNext : Fin m → ℝ) :
    twoStepLinPotential xPrev fPrev GPrev fCurrJ GCurrJ HNext zNext Q xCurr xNext =
      1 / 2 * ((xCurr - xPrev - fPrev) ⬝ᵥ (GPrevᵀ * GPrev)⁻¹ *ᵥ (xCurr - xPrev - fPrev)) +
        1 / 2 * ((xNext - xCurr - fCurrJ) ⬝ᵥ (GCurrJᵀ * GCurrJ)⁻¹ *ᵥ (xNext - xCurr - fCurrJ)) +
        1 / 2 * ((HNext *ᵥ xNext - zNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (HNext *ᵥ xNext - zNext)) := rfl

end LinPotentialDefs

/-- Linearized two-step potential agrees with `twoStepPotential` evaluated at `linObsApprox`. -/
theorem twoStepLinPotential_eq_twoStepPotential (xPrev fPrev : Fin m → ℝ)
    (GPrev : Matrix (Fin m) (Fin m) ℝ) (fCurrJ : Fin m → ℝ) (GCurrJ : Matrix (Fin m) (Fin m) ℝ)
    (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    (xRef : Fin m → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (xCurr xNext : Fin m → ℝ) :
    twoStepLinPotential xPrev fPrev GPrev fCurrJ GCurrJ HNext (linObsTarget h bNext HNext xRef) Q
        xCurr xNext =
      twoStepPotential xPrev fPrev GPrev (fun _ ↦ fCurrJ) (fun _ ↦ GCurrJ)
        (linObsApprox h HNext xRef) bNext Q xCurr xNext := by
  rw [twoStepLinPotential_apply, twoStepPotential_apply, linObsApprox_sub_eq]

section StepNextDefs
variable (GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
  (Q : Matrix (Fin k) (Fin k) ℝ)

/-- Posterior covariance `Σ_j^{n+1}` for step `n + 1`. -/
noncomputable def twoStepCovNext : Matrix (Fin m) (Fin m) ℝ :=
  kalmanMeasUpdateCov HNext (Qᵀ * Q) (GCurrJᵀ * GCurrJ)
lemma twoStepCovNext_def :
    twoStepCovNext GCurrJ HNext Q = kalmanMeasUpdateCov HNext (Qᵀ * Q) (GCurrJᵀ * GCurrJ) := rfl
@[simp, grind =] lemma twoStepCovNext_apply (i j : Fin m) :
    twoStepCovNext GCurrJ HNext Q i j =
      kalmanMeasUpdateCov HNext (Qᵀ * Q) (GCurrJᵀ * GCurrJ) i j := rfl

/-- Innovation covariance `K_j^{n+1}` for step `n + 1`. -/
noncomputable def twoStepInnovCovNext : Matrix (Fin k) (Fin k) ℝ :=
  kalmanInnovCov HNext (Qᵀ * Q) (GCurrJᵀ * GCurrJ)
lemma twoStepInnovCovNext_def :
    twoStepInnovCovNext GCurrJ HNext Q = kalmanInnovCov HNext (Qᵀ * Q) (GCurrJᵀ * GCurrJ) := rfl
@[simp, grind =] lemma twoStepInnovCovNext_apply (i j : Fin k) :
    twoStepInnovCovNext GCurrJ HNext Q i j =
      kalmanInnovCov HNext (Qᵀ * Q) (GCurrJᵀ * GCurrJ) i j := rfl

section StepNextMeanRem
variable (fCurrJ : Fin m → ℝ) (zNext : Fin k → ℝ)

/-- Conditional posterior mean `m̄_j^{n+1}(xCurr)` for step `n + 1`. -/
noncomputable def twoStepMeanNext (xCurr : Fin m → ℝ) : Fin m → ℝ :=
  kalmanPosteriorMean HNext (GCurrJᵀ * GCurrJ) (Qᵀ * Q) (xCurr + fCurrJ) zNext
lemma twoStepMeanNext_def : twoStepMeanNext GCurrJ HNext Q fCurrJ zNext =
    fun xCurr ↦ kalmanPosteriorMean HNext (GCurrJᵀ * GCurrJ) (Qᵀ * Q) (xCurr + fCurrJ) zNext := rfl
@[simp, grind =] lemma twoStepMeanNext_apply (xCurr : Fin m → ℝ) (i : Fin m) :
    twoStepMeanNext GCurrJ HNext Q fCurrJ zNext xCurr i =
      kalmanPosteriorMean HNext (GCurrJᵀ * GCurrJ) (Qᵀ * Q) (xCurr + fCurrJ) zNext i := rfl

/-- Step `n + 1` remainder quadratic form `Φ_j^{n+1}(xCurr)`. -/
noncomputable def twoStepRemNext (xCurr : Fin m → ℝ) : ℝ :=
  kalmanRemainderQuadForm HNext (GCurrJᵀ * GCurrJ) (Qᵀ * Q) (xCurr + fCurrJ) zNext
lemma twoStepRemNext_def : twoStepRemNext GCurrJ HNext Q fCurrJ zNext = fun xCurr ↦
    kalmanRemainderQuadForm HNext (GCurrJᵀ * GCurrJ) (Qᵀ * Q) (xCurr + fCurrJ) zNext := rfl
@[simp, grind =] lemma twoStepRemNext_apply (xCurr : Fin m → ℝ) :
    twoStepRemNext GCurrJ HNext Q fCurrJ zNext xCurr =
      kalmanRemainderQuadForm HNext (GCurrJᵀ * GCurrJ) (Qᵀ * Q) (xCurr + fCurrJ) zNext := rfl

end StepNextMeanRem
end StepNextDefs

section StepCurrDefs
variable (GPrev GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
  (Q : Matrix (Fin k) (Fin k) ℝ)

/-- Posterior covariance `Σ_j^n` for step `n`. -/
noncomputable def twoStepCovCurr : Matrix (Fin m) (Fin m) ℝ :=
  kalmanMeasUpdateCov HNext (twoStepInnovCovNext GCurrJ HNext Q) (GPrevᵀ * GPrev)
lemma twoStepCovCurr_def : twoStepCovCurr GPrev GCurrJ HNext Q =
    kalmanMeasUpdateCov HNext (twoStepInnovCovNext GCurrJ HNext Q) (GPrevᵀ * GPrev) := rfl
@[simp, grind =] lemma twoStepCovCurr_apply (i j : Fin m) :
    twoStepCovCurr GPrev GCurrJ HNext Q i j =
      kalmanMeasUpdateCov HNext (twoStepInnovCovNext GCurrJ HNext Q) (GPrevᵀ * GPrev) i j := rfl

/-- Marginal innovation covariance `K_j^n` for step `n`. -/
noncomputable def twoStepInnovCovCurr : Matrix (Fin k) (Fin k) ℝ :=
  kalmanInnovCov HNext (twoStepInnovCovNext GCurrJ HNext Q) (GPrevᵀ * GPrev)
lemma twoStepInnovCovCurr_def : twoStepInnovCovCurr GPrev GCurrJ HNext Q =
    kalmanInnovCov HNext (twoStepInnovCovNext GCurrJ HNext Q) (GPrevᵀ * GPrev) := rfl
@[simp, grind =] lemma twoStepInnovCovCurr_apply (i j : Fin k) :
    twoStepInnovCovCurr GPrev GCurrJ HNext Q i j =
      kalmanInnovCov HNext (twoStepInnovCovNext GCurrJ HNext Q) (GPrevᵀ * GPrev) i j := rfl

end StepCurrDefs

section StepCurrMeanRem
variable (xPrev fPrev : Fin m → ℝ) (GPrev : Matrix (Fin m) (Fin m) ℝ) (fCurrJ : Fin m → ℝ)
  (GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
  (Q : Matrix (Fin k) (Fin k) ℝ) (zNext : Fin k → ℝ)

/-- Posterior mean `m̄_j^n` for step `n`. -/
noncomputable def twoStepMeanCurr : Fin m → ℝ :=
  kalmanPosteriorMean HNext (GPrevᵀ * GPrev) (twoStepInnovCovNext GCurrJ HNext Q)
    (xPrev + fPrev) (zNext - HNext *ᵥ fCurrJ)
lemma twoStepMeanCurr_def : twoStepMeanCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext =
    kalmanPosteriorMean HNext (GPrevᵀ * GPrev) (twoStepInnovCovNext GCurrJ HNext Q)
      (xPrev + fPrev) (zNext - HNext *ᵥ fCurrJ) := rfl
@[simp, grind =] lemma twoStepMeanCurr_apply (i : Fin m) :
    twoStepMeanCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext i =
      kalmanPosteriorMean HNext (GPrevᵀ * GPrev) (twoStepInnovCovNext GCurrJ HNext Q)
        (xPrev + fPrev) (zNext - HNext *ᵥ fCurrJ) i := rfl

/-- Marginal innovation remainder `Φ_j^n`. -/
noncomputable def twoStepRemCurr : ℝ :=
  kalmanRemainderQuadForm HNext (GPrevᵀ * GPrev) (twoStepInnovCovNext GCurrJ HNext Q)
    (xPrev + fPrev) (zNext - HNext *ᵥ fCurrJ)
lemma twoStepRemCurr_def : twoStepRemCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext =
    kalmanRemainderQuadForm HNext (GPrevᵀ * GPrev) (twoStepInnovCovNext GCurrJ HNext Q)
      (xPrev + fPrev) (zNext - HNext *ᵥ fCurrJ) := rfl
@[simp, grind =] lemma twoStepRemCurr_apply :
    twoStepRemCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext =
      kalmanRemainderQuadForm HNext (GPrevᵀ * GPrev) (twoStepInnovCovNext GCurrJ HNext Q)
        (xPrev + fPrev) (zNext - HNext *ᵥ fCurrJ) := rfl

end StepCurrMeanRem

/-- Positive definiteness of `twoStepInnovCovNext` when `Q` is invertible. -/
theorem posDef_twoStepInnovCovNext (GCurrJ : Matrix (Fin m) (Fin m) ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) :
    (twoStepInnovCovNext GCurrJ HNext Q).PosDef :=
  posDef_kalmanInnovCov HNext (posSemidef_gram GCurrJ) (posDef_gram_of_isUnit hQ)

/-- Positive definiteness of `twoStepCovNext` when `GCurrJ` and `Q` are invertible. -/
theorem posDef_twoStepCovNext {GCurrJ : Matrix (Fin m) (Fin m) ℝ} (hGCurr : IsUnit GCurrJ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) :
    (twoStepCovNext GCurrJ HNext Q).PosDef :=
  posDef_kalmanMeasUpdateCov_of_posDef HNext
    (posDef_gram_of_isUnit hGCurr) (posDef_gram_of_isUnit hQ)

/-- Positive definiteness of `twoStepInnovCovCurr` when `Q` is invertible. -/
theorem posDef_twoStepInnovCovCurr (GPrev GCurrJ : Matrix (Fin m) (Fin m) ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) :
    (twoStepInnovCovCurr GPrev GCurrJ HNext Q).PosDef :=
  posDef_kalmanInnovCov HNext (posSemidef_gram GPrev) (posDef_twoStepInnovCovNext GCurrJ HNext hQ)

/-- Positive definiteness of `twoStepCovCurr` when `GPrev` and `Q` are invertible. -/
theorem posDef_twoStepCovCurr {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev)
    (GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) :
    (twoStepCovCurr GPrev GCurrJ HNext Q).PosDef :=
  posDef_kalmanMeasUpdateCov_of_posDef HNext (posDef_gram_of_isUnit hGPrev)
    (posDef_twoStepInnovCovNext GCurrJ HNext hQ)

/-- Precision-form inverse identity for `twoStepCovNext`. -/
theorem inv_twoStepCovNext_eq {GCurrJ : Matrix (Fin m) (Fin m) ℝ} (hGCurr : IsUnit GCurrJ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) :
    (twoStepCovNext GCurrJ HNext Q)⁻¹ = (GCurrJᵀ * GCurrJ)⁻¹ + HNextᵀ * (Qᵀ * Q)⁻¹ * HNext :=
  inv_kalmanMeasUpdateCov_eq_precision HNext (posDef_gram_of_isUnit hGCurr)
    (posDef_gram_of_isUnit hQ)

/-- Precision-form inverse identity for `twoStepCovCurr`. -/
theorem inv_twoStepCovCurr_eq {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev)
    (GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) : (twoStepCovCurr GPrev GCurrJ HNext Q)⁻¹ =
      (GPrevᵀ * GPrev)⁻¹ + HNextᵀ * (twoStepInnovCovNext GCurrJ HNext Q)⁻¹ * HNext :=
  inv_kalmanMeasUpdateCov_eq_precision HNext (posDef_gram_of_isUnit hGPrev)
    (posDef_twoStepInnovCovNext GCurrJ HNext hQ)

/-- Nonnegativity of `twoStepRemNext` when `Q` is invertible. -/
theorem twoStepRemNext_nonneg (GCurrJ : Matrix (Fin m) (Fin m) ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q)
    (fCurrJ : Fin m → ℝ) (zNext : Fin k → ℝ) (xCurr : Fin m → ℝ) :
    0 ≤ twoStepRemNext GCurrJ HNext Q fCurrJ zNext xCurr :=
  kalmanRemainderQuadForm_nonneg HNext (posSemidef_gram GCurrJ) (posDef_gram_of_isUnit hQ)
    (xCurr + fCurrJ) zNext

/-- Nonnegativity of `twoStepRemCurr` when `Q` is invertible. -/
theorem twoStepRemCurr_nonneg (xPrev fPrev : Fin m → ℝ) (GPrev : Matrix (Fin m) (Fin m) ℝ)
    (fCurrJ : Fin m → ℝ) (GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) (zNext : Fin k → ℝ) :
    0 ≤ twoStepRemCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext :=
  kalmanRemainderQuadForm_nonneg HNext (posSemidef_gram GPrev)
    (posDef_twoStepInnovCovNext GCurrJ HNext hQ) (xPrev + fPrev) (zNext - HNext *ᵥ fCurrJ)

/-- Equivalence of `twoStepRemCurr` with
`(1/2)(z - H(f_n + x_{n-1} + f_{n-1}))ᵀ (K_j^n)⁻¹ (...)`. -/
theorem twoStepRemCurr_eq_paper (xPrev fPrev : Fin m → ℝ) (GPrev : Matrix (Fin m) (Fin m) ℝ)
    (fCurrJ : Fin m → ℝ) (GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (zNext : Fin k → ℝ) :
    twoStepRemCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext =
      1 / 2 * ((zNext - HNext *ᵥ (fCurrJ + xPrev + fPrev)) ⬝ᵥ
        (twoStepInnovCovCurr GPrev GCurrJ HNext Q)⁻¹ *ᵥ
          (zNext - HNext *ᵥ (fCurrJ + xPrev + fPrev))) := by
  rw [twoStepRemCurr_def, kalmanRemainderQuadForm_apply, twoStepInnovCovCurr_def,
    show zNext - HNext *ᵥ fCurrJ - HNext *ᵥ (xPrev + fPrev) =
      zNext - HNext *ᵥ (fCurrJ + xPrev + fPrev) by simp only [Matrix.mulVec_add]; abel]

/-- Quadratic-form completion for step `n + 1`. -/
theorem quadForm_twoStepNext_completion {GCurrJ : Matrix (Fin m) (Fin m) ℝ} (hGCurr : IsUnit GCurrJ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q)
    (fCurrJ : Fin m → ℝ) (zNext : Fin k → ℝ) (xCurr xNext : Fin m → ℝ) :
    1 / 2 * ((xNext - xCurr - fCurrJ) ⬝ᵥ (GCurrJᵀ * GCurrJ)⁻¹ *ᵥ (xNext - xCurr - fCurrJ)) +
        1 / 2 * ((HNext *ᵥ xNext - zNext) ⬝ᵥ (Qᵀ * Q)⁻¹ *ᵥ (HNext *ᵥ xNext - zNext)) =
      1 / 2 * ((xNext - twoStepMeanNext GCurrJ HNext Q fCurrJ zNext xCurr) ⬝ᵥ
          (twoStepCovNext GCurrJ HNext Q)⁻¹ *ᵥ
            (xNext - twoStepMeanNext GCurrJ HNext Q fCurrJ zNext xCurr)) +
        twoStepRemNext GCurrJ HNext Q fCurrJ zNext xCurr := by
  rw [twoStepMeanNext_def, twoStepCovNext_def, twoStepRemNext_apply,
    show xNext - xCurr - fCurrJ = xNext - (xCurr + fCurrJ) by abel]
  exact quadForm_add_meas_eq_posterior_add_remainder HNext (posDef_gram_of_isUnit hGCurr)
    (posDef_gram_of_isUnit hQ) (xCurr + fCurrJ) xNext zNext

/-- Quadratic-form completion for step `n`. -/
theorem quadForm_twoStepCurr_completion (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev) (fCurrJ : Fin m → ℝ)
    (GCurrJ : Matrix (Fin m) (Fin m) ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) (zNext : Fin k → ℝ) (xCurr : Fin m → ℝ) :
    1 / 2 * ((xCurr - xPrev - fPrev) ⬝ᵥ (GPrevᵀ * GPrev)⁻¹ *ᵥ (xCurr - xPrev - fPrev)) +
        twoStepRemNext GCurrJ HNext Q fCurrJ zNext xCurr =
      1 / 2 * ((xCurr - twoStepMeanCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext) ⬝ᵥ
          (twoStepCovCurr GPrev GCurrJ HNext Q)⁻¹ *ᵥ
            (xCurr - twoStepMeanCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext)) +
        twoStepRemCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext := by
  have hrem : twoStepRemNext GCurrJ HNext Q fCurrJ zNext xCurr =
      1 / 2 * ((HNext *ᵥ xCurr - (zNext - HNext *ᵥ fCurrJ)) ⬝ᵥ
        (twoStepInnovCovNext GCurrJ HNext Q)⁻¹ *ᵥ
          (HNext *ᵥ xCurr - (zNext - HNext *ᵥ fCurrJ))) := by
    rw [twoStepRemNext_apply, kalmanRemainderQuadForm_apply, twoStepInnovCovNext_def]
    have hneg : zNext - HNext *ᵥ (xCurr + fCurrJ) =
        -(HNext *ᵥ xCurr - (zNext - HNext *ᵥ fCurrJ)) := by rw [Matrix.mulVec_add]; abel
    rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [hrem, show xCurr - xPrev - fPrev = xCurr - (xPrev + fPrev) by abel,
    twoStepMeanCurr_def, twoStepCovCurr_def, twoStepRemCurr_def]
  exact quadForm_add_meas_eq_posterior_add_remainder HNext (posDef_gram_of_isUnit hGPrev)
    (posDef_twoStepInnovCovNext GCurrJ HNext hQ) (xPrev + fPrev) xCurr (zNext - HNext *ᵥ fCurrJ)

/-- Full two-step quadratic-form completion via `ProbabilityTheory.quadForm_twoStep_bridge`. -/
theorem quadForm_twoStepLinPotential_eq (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev) (fCurrJ : Fin m → ℝ)
    {GCurrJ : Matrix (Fin m) (Fin m) ℝ} (hGCurr : IsUnit GCurrJ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) (zNext : Fin k → ℝ) (xCurr xNext : Fin m → ℝ) :
    twoStepLinPotential xPrev fPrev GPrev fCurrJ GCurrJ HNext zNext Q xCurr xNext =
      1 / 2 * ((xNext - twoStepMeanNext GCurrJ HNext Q fCurrJ zNext xCurr) ⬝ᵥ
          (twoStepCovNext GCurrJ HNext Q)⁻¹ *ᵥ
            (xNext - twoStepMeanNext GCurrJ HNext Q fCurrJ zNext xCurr)) +
        1 / 2 * ((xCurr - twoStepMeanCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext) ⬝ᵥ
            (twoStepCovCurr GPrev GCurrJ HNext Q)⁻¹ *ᵥ
              (xCurr - twoStepMeanCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext)) +
        twoStepRemCurr xPrev fPrev GPrev fCurrJ GCurrJ HNext Q zNext := by
  rw [twoStepLinPotential_apply, twoStepMeanNext_def, twoStepCovNext_def, twoStepMeanCurr_def,
    twoStepCovCurr_def, twoStepRemCurr_def, twoStepInnovCovNext_def,
    show xCurr - xPrev - fPrev = xCurr - (xPrev + fPrev) by abel]
  exact quadForm_twoStep_bridge HNext (posDef_gram_of_isUnit hGPrev) (posDef_gram_of_isUnit hGCurr)
    (posDef_gram_of_isUnit hQ) (xPrev + fPrev) xCurr xNext fCurrJ zNext

end TaylorAndCompletion

/-! ### 3. Sequential Cholesky solve and block-triangular Jacobian determinant -/

section CholeskyAndJacobian
variable {m k : ℕ}

/-- Canonical lower-triangular Cholesky factor with positive diagonal satisfying `L * Lᵀ = M`. -/
noncomputable def choleskyFactorOfPosDef {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    Matrix (Fin m) (Fin m) ℝ := (TauCeti.cholesky ⟨⟨M, hM.isHermitian⟩, hM⟩).1
lemma choleskyFactorOfPosDef_def {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    choleskyFactorOfPosDef hM = (TauCeti.cholesky ⟨⟨M, hM.isHermitian⟩, hM⟩).1 := rfl
/-- Lower triangularity of `choleskyFactorOfPosDef hM`. -/
theorem isLowerTriangular_choleskyFactorOfPosDef {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    (choleskyFactorOfPosDef hM).IsLowerTriangular :=
  (TauCeti.cholesky ⟨⟨M, hM.isHermitian⟩, hM⟩).2.1
/-- Strict positivity of diagonal entries of `choleskyFactorOfPosDef hM`. -/
theorem choleskyFactorOfPosDef_diag_pos {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (i : Fin m) : 0 < choleskyFactorOfPosDef hM i i :=
  (TauCeti.cholesky ⟨⟨M, hM.isHermitian⟩, hM⟩).2.2 i
/-- Factorization identity `L * Lᵀ = M` for `choleskyFactorOfPosDef hM`. -/
@[simp] theorem choleskyFactorOfPosDef_mul_transpose {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) : choleskyFactorOfPosDef hM * (choleskyFactorOfPosDef hM)ᵀ = M :=
  TauCeti.cholesky_mul_transpose ⟨⟨M, hM.isHermitian⟩, hM⟩
/-- Strict positivity of the determinant of `choleskyFactorOfPosDef hM`. -/
theorem det_choleskyFactorOfPosDef_pos {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    0 < (choleskyFactorOfPosDef hM).det := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_choleskyFactorOfPosDef hM)]
  exact Finset.prod_pos fun i _ ↦ choleskyFactorOfPosDef_diag_pos hM i
/-- Invertibility of `choleskyFactorOfPosDef hM`. -/
theorem isUnit_choleskyFactorOfPosDef {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    IsUnit (choleskyFactorOfPosDef hM) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact (det_choleskyFactorOfPosDef_pos hM).ne'

/-- Sequential Cholesky pair `(xCurr, xNext)` given latent Gaussian `(ξCurr, ξNext)`. -/
noncomputable def twoStepSimplerSolve (mBarCurr : Fin m → ℝ) (LCurr : Matrix (Fin m) (Fin m) ℝ)
    (mBarNext : (Fin m → ℝ) → Fin m → ℝ) (LNext : Matrix (Fin m) (Fin m) ℝ)
    (ξCurr ξNext : Fin m → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  let xCurr := mBarCurr + LCurr *ᵥ ξCurr; (xCurr, mBarNext xCurr + LNext *ᵥ ξNext)
lemma twoStepSimplerSolve_def (mBarCurr : Fin m → ℝ) (LCurr : Matrix (Fin m) (Fin m) ℝ)
    (mBarNext : (Fin m → ℝ) → Fin m → ℝ) (LNext : Matrix (Fin m) (Fin m) ℝ)
    (ξCurr ξNext : Fin m → ℝ) : twoStepSimplerSolve mBarCurr LCurr mBarNext LNext ξCurr ξNext =
      (mBarCurr + LCurr *ᵥ ξCurr, mBarNext (mBarCurr + LCurr *ᵥ ξCurr) + LNext *ᵥ ξNext) := rfl

/-- Solving sequentially via Cholesky factors matches both posterior quadratic forms. -/
theorem twoStep_simpler_solve (mBarCurr : Fin m → ℝ) {LCurr SCurr : Matrix (Fin m) (Fin m) ℝ}
    (hLCurr : IsUnit LCurr) (hfacCurr : LCurr * LCurrᵀ = SCurr)
    (mBarNext : (Fin m → ℝ) → Fin m → ℝ) {LNext SNext : Matrix (Fin m) (Fin m) ℝ}
    (hLNext : IsUnit LNext) (hfacNext : LNext * LNextᵀ = SNext) (ξCurr ξNext : Fin m → ℝ) :
    let sol := twoStepSimplerSolve mBarCurr LCurr mBarNext LNext ξCurr ξNext
    1 / 2 * ((sol.1 - mBarCurr) ⬝ᵥ SCurr⁻¹ *ᵥ (sol.1 - mBarCurr)) = 1 / 2 * (ξCurr ⬝ᵥ ξCurr) ∧
      1 / 2 * ((sol.2 - mBarNext sol.1) ⬝ᵥ SNext⁻¹ *ᵥ (sol.2 - mBarNext sol.1)) =
        1 / 2 * (ξNext ⬝ᵥ ξNext) :=
  ⟨quadForm_factor_solve hLCurr hfacCurr rfl, quadForm_factor_solve hLNext hfacNext rfl⟩

/-- Coupling decomposition `twoStepMeanNext ... xCurr = (Σ_j^{n+1} C_{n,j}⁻¹) xCurr + offset`. -/
theorem twoStepMeanNext_eq_add_coupling (GCurrJ : Matrix (Fin m) (Fin m) ℝ)
    (HNext : Matrix (Fin k) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (fCurrJ : Fin m → ℝ)
    (zNext : Fin k → ℝ) (xCurr : Fin m → ℝ) :
    twoStepMeanNext GCurrJ HNext Q fCurrJ zNext xCurr =
      (twoStepCovNext GCurrJ HNext Q * (GCurrJᵀ * GCurrJ)⁻¹) *ᵥ xCurr +
        twoStepCovNext GCurrJ HNext Q *ᵥ
          ((GCurrJᵀ * GCurrJ)⁻¹ *ᵥ fCurrJ + HNextᵀ *ᵥ ((Qᵀ * Q)⁻¹ *ᵥ zNext)) := by
  rw [twoStepMeanNext_def]; dsimp only
  rw [kalmanPosteriorMean_def, twoStepCovNext_def]
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel

/-- Block lower-triangular matrix on `Fin (m + m)` representing
`(ξCurr, ξNext) ↦ (L₁ *ᵥ ξCurr, G *ᵥ (L₁ *ᵥ ξCurr) + L₂ *ᵥ ξNext)`. -/
def seqBlockMatrix (L₁ L₂ G : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  (Matrix.fromBlocks L₁ 0 (G * L₁) L₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
lemma seqBlockMatrix_def (L₁ L₂ G : Matrix (Fin m) (Fin m) ℝ) : seqBlockMatrix L₁ L₂ G =
    (Matrix.fromBlocks L₁ 0 (G * L₁) L₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Determinant factorization `(seqBlockMatrix L₁ L₂ G).det = L₁.det * L₂.det`. -/
@[simp] theorem det_seqBlockMatrix (L₁ L₂ G : Matrix (Fin m) (Fin m) ℝ) :
    (seqBlockMatrix L₁ L₂ G).det = L₁.det * L₂.det := by
  rw [seqBlockMatrix_def, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]

/-- Invertibility of `seqBlockMatrix L₁ L₂ G` whenever `L₁` and `L₂` are invertible. -/
theorem isUnit_seqBlockMatrix {L₁ L₂ : Matrix (Fin m) (Fin m) ℝ}
    (hL₁ : IsUnit L₁) (hL₂ : IsUnit L₂) (G : Matrix (Fin m) (Fin m) ℝ) :
    IsUnit (seqBlockMatrix L₁ L₂ G) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_seqBlockMatrix]
  exact (L₁.isUnit_iff_isUnit_det.mp hL₁).mul (L₂.isUnit_iff_isUnit_det.mp hL₂)

/-- Action of `seqBlockMatrix L₁ L₂ G` on concatenated vectors `joinVec ξ₁ ξ₂`. -/
theorem seqBlockMatrix_mulVec_joinVec (L₁ L₂ G : Matrix (Fin m) (Fin m) ℝ) (ξ₁ ξ₂ : Fin m → ℝ) :
    seqBlockMatrix L₁ L₂ G *ᵥ (joinVec ξ₁ ξ₂).ofLp =
      (joinVec (L₁ *ᵥ ξ₁) (G *ᵥ (L₁ *ᵥ ξ₁) + L₂ *ᵥ ξ₂)).ofLp := by
  ext i; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  simp only [seqBlockMatrix_def, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, joinVec_def, WithLp.ofLp_toLp]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun t ↦
      Matrix.fromBlocks L₁ 0 (G * L₁) L₂ s t * Fin.addCases ξ₁ ξ₂ (finSumFinEquiv t))
    (fun t ↦ by simp), Fintype.sum_sum_type]
  rcases s with a | a
  · simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.mulVec, dotProduct]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, finSumFinEquiv_apply_left,
      Fin.addCases_left, finSumFinEquiv_apply_right, Fin.addCases_right, Pi.add_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [mul_assoc, ← Finset.mul_sum]

/-- Sequential Cholesky affine map on `EuclideanSpace ℝ (Fin (m + m))`. -/
noncomputable def seqCholeskyMap (m₁ m₂ : Fin m → ℝ) (L₁ L₂ G : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (m + m))) : EuclideanSpace ℝ (Fin (m + m)) :=
  joinVec m₁ m₂ + (seqBlockMatrix L₁ L₂ G).toEuclideanLin ξ
lemma seqCholeskyMap_def (m₁ m₂ : Fin m → ℝ) (L₁ L₂ G : Matrix (Fin m) (Fin m) ℝ) :
    seqCholeskyMap m₁ m₂ L₁ L₂ G =
      fun ξ ↦ joinVec m₁ m₂ + (seqBlockMatrix L₁ L₂ G).toEuclideanLin ξ := rfl

/-- Evaluation of `seqCholeskyMap` on `joinVec ξ₁ ξ₂`. -/
theorem seqCholeskyMap_joinVec (m₁ m₂ : Fin m → ℝ) (L₁ L₂ G : Matrix (Fin m) (Fin m) ℝ)
    (ξ₁ ξ₂ : Fin m → ℝ) : seqCholeskyMap m₁ m₂ L₁ L₂ G (joinVec ξ₁ ξ₂) =
      joinVec (m₁ + L₁ *ᵥ ξ₁) (m₂ + G *ᵥ (L₁ *ᵥ ξ₁) + L₂ *ᵥ ξ₂) := by
  ext i
  have hmul : ((seqBlockMatrix L₁ L₂ G).toEuclideanLin (joinVec ξ₁ ξ₂)).ofLp =
      seqBlockMatrix L₁ L₂ G *ᵥ (joinVec ξ₁ ξ₂).ofLp := by simp [Matrix.toLin'_apply]
  dsimp only [seqCholeskyMap]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have h1 := congrFun (hmul.trans (seqBlockMatrix_mulVec_joinVec L₁ L₂ G ξ₁ ξ₂)) (Fin.castAdd m j)
    rw [PiLp.add_apply, h1]
    simp only [joinVec_def, WithLp.ofLp_toLp, Fin.addCases_left, Pi.add_apply]
  · have h2 := congrFun (hmul.trans (seqBlockMatrix_mulVec_joinVec L₁ L₂ G ξ₁ ξ₂)) (Fin.natAdd m j)
    rw [PiLp.add_apply, h2]
    simp only [joinVec_def, WithLp.ofLp_toLp, Fin.addCases_right, Pi.add_apply, add_assoc]

/-- Fréchet differentiability and Jacobian determinant `L₁.det * L₂.det` of `seqCholeskyMap`. -/
theorem hasFDerivAt_seqCholeskyMap (m₁ m₂ : Fin m → ℝ) (L₁ L₂ G : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (m + m))) :
    HasFDerivAt (seqCholeskyMap m₁ m₂ L₁ L₂ G)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (seqBlockMatrix L₁ L₂ G)) ξ ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (seqBlockMatrix L₁ L₂ G)).det = L₁.det * L₂.det := by
  have hfn : seqCholeskyMap m₁ m₂ L₁ L₂ G =
      fun y ↦ joinVec m₁ m₂ + Matrix.toEuclideanCLM (𝕜 := ℝ) (seqBlockMatrix L₁ L₂ G) y :=
    funext fun y ↦ by rw [seqCholeskyMap_def, Matrix.toEuclideanCLM_apply]
  exact ⟨hfn ▸ (Matrix.toEuclideanCLM (𝕜 := ℝ) (seqBlockMatrix L₁ L₂ G)).hasFDerivAt.const_add _,
    by rw [Matrix.det_toEuclideanCLM, det_seqBlockMatrix]⟩

/-- Injectivity of `seqCholeskyMap` when `L₁` and `L₂` are invertible. -/
theorem injective_seqCholeskyMap (m₁ m₂ : Fin m → ℝ) {L₁ L₂ : Matrix (Fin m) (Fin m) ℝ}
    (hL₁ : IsUnit L₁) (hL₂ : IsUnit L₂) (G : Matrix (Fin m) (Fin m) ℝ) :
    Function.Injective (seqCholeskyMap m₁ m₂ L₁ L₂ G) := by
  have hdet : (seqBlockMatrix L₁ L₂ G).det ≠ 0 :=
    ((seqBlockMatrix L₁ L₂ G).isUnit_iff_isUnit_det.mp (isUnit_seqBlockMatrix hL₁ hL₂ G)).ne_zero
  have hfn : seqCholeskyMap m₁ m₂ L₁ L₂ G =
      fun y ↦ joinVec m₁ m₂ + (seqBlockMatrix L₁ L₂ G).toEuclideanCLE hdet y :=
    funext fun y ↦ by simp [seqCholeskyMap_def]
  rw [hfn]
  exact (add_right_injective _).comp ((seqBlockMatrix L₁ L₂ G).toEuclideanCLE hdet).injective

end CholeskyAndJacobian

/-! ### 4. Fixed-point remainder identity and literal-vs-repaired exponentiated equation -/

section FixedPointAndErratum
variable {m k : ℕ}

/-- **Fixed-point remainder identity**: at any fixed point solving the sequential Cholesky system,
`(1/2) ξCurrᵀ ξCurr + (1/2) ξNextᵀ ξNext + ΦCurr = twoStepPotential ...`. -/
theorem twoStepWemiss_of_fixedPoint (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (hGCurr : ∀ x, IsUnit (GCurr x))
    (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) (xCurr xNext ξCurr ξNext : Fin m → ℝ)
    {LCurr LNext : Matrix (Fin m) (Fin m) ℝ} (hLCurr : IsUnit LCurr) (hLNext : IsUnit LNext)
    (hfacCurr : LCurr * LCurrᵀ = twoStepCovCurr GPrev (GCurr xCurr) HNext Q)
    (hfacNext : LNext * LNextᵀ = twoStepCovNext (GCurr xCurr) HNext Q)
    (hxCurr : xCurr = twoStepMeanCurr xPrev fPrev GPrev (fCurr xCurr) (GCurr xCurr) HNext Q
        (linObsTarget h bNext HNext xNext) + LCurr *ᵥ ξCurr)
    (hxNext : xNext = twoStepMeanNext (GCurr xCurr) HNext Q (fCurr xCurr)
        (linObsTarget h bNext HNext xNext) xCurr + LNext *ᵥ ξNext) :
    1 / 2 * (ξCurr ⬝ᵥ ξCurr) + 1 / 2 * (ξNext ⬝ᵥ ξNext) +
        twoStepRemCurr xPrev fPrev GPrev (fCurr xCurr) (GCurr xCurr) HNext Q
          (linObsTarget h bNext HNext xNext) =
      twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext := by
  let zNext := linObsTarget h bNext HNext xNext
  have hq1 := quadForm_factor_solve hLCurr hfacCurr hxCurr
  have hq2 := quadForm_factor_solve hLNext hfacNext hxNext
  have hcomp := quadForm_twoStepLinPotential_eq xPrev fPrev hGPrev (fCurr xCurr) (hGCurr xCurr)
    HNext hQ zNext xCurr xNext
  have hlin : twoStepLinPotential xPrev fPrev GPrev (fCurr xCurr) (GCurr xCurr) HNext zNext Q
      xCurr xNext = twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext := by
    rw [twoStepLinPotential_apply, twoStepPotential_apply, mulVec_sub_linObsTarget_self]
  linarith

/-- Exponentiated left-hand side `exp(-ξCurrᵀ ξCurr / 2) * exp(-ξNextᵀ ξNext / 2) * exp(-ΦCurr)`. -/
noncomputable def bmainLHS (ξCurr ξNext : Fin m → ℝ) (ΦCurr : ℝ) : ℝ :=
  Real.exp (-(ξCurr ⬝ᵥ ξCurr) / 2) * Real.exp (-(ξNext ⬝ᵥ ξNext) / 2) * Real.exp (-ΦCurr)
lemma bmainLHS_def (ξCurr ξNext : Fin m → ℝ) (ΦCurr : ℝ) : bmainLHS ξCurr ξNext ΦCurr =
    Real.exp (-(ξCurr ⬝ᵥ ξCurr) / 2) * Real.exp (-(ξNext ⬝ᵥ ξNext) / 2) * Real.exp (-ΦCurr) := rfl

section BmainDefs
variable (xPrev fPrev : Fin m → ℝ) (GPrev : Matrix (Fin m) (Fin m) ℝ)
  (fCurr : (Fin m → ℝ) → Fin m → ℝ) (GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
  (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)

/-- Literal exponentiated right-hand side (`exp (+twoStepPotential ...)`). -/
noncomputable def literalBmainRHS (xCurr xNext : Fin m → ℝ) : ℝ :=
  Real.exp (twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext)
lemma literalBmainRHS_def : literalBmainRHS xPrev fPrev GPrev fCurr GCurr h bNext Q =
    fun xCurr xNext ↦
      Real.exp (twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext) := rfl

/-- Sign-repaired exponentiated right-hand side (`exp (-twoStepPotential ...)`). -/
noncomputable def repairedBmainRHS (xCurr xNext : Fin m → ℝ) : ℝ :=
  Real.exp (-twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext)
lemma repairedBmainRHS_def : repairedBmainRHS xPrev fPrev GPrev fCurr GCurr h bNext Q =
    fun xCurr xNext ↦
      Real.exp (-twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext) := rfl

end BmainDefs

/-- **Repaired exponentiated fixed-point identity**: `bmainLHS = repairedBmainRHS`. -/
theorem twoStep_bmain_repaired (xPrev fPrev : Fin m → ℝ)
    {GPrev : Matrix (Fin m) (Fin m) ℝ} (hGPrev : IsUnit GPrev) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (GCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (hGCurr : ∀ x, IsUnit (GCurr x))
    (h : (Fin m → ℝ) → Fin k → ℝ) (bNext : Fin k → ℝ) (HNext : Matrix (Fin k) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : IsUnit Q) (xCurr xNext ξCurr ξNext : Fin m → ℝ)
    {LCurr LNext : Matrix (Fin m) (Fin m) ℝ} (hLCurr : IsUnit LCurr) (hLNext : IsUnit LNext)
    (hfacCurr : LCurr * LCurrᵀ = twoStepCovCurr GPrev (GCurr xCurr) HNext Q)
    (hfacNext : LNext * LNextᵀ = twoStepCovNext (GCurr xCurr) HNext Q)
    (hxCurr : xCurr = twoStepMeanCurr xPrev fPrev GPrev (fCurr xCurr) (GCurr xCurr) HNext Q
        (linObsTarget h bNext HNext xNext) + LCurr *ᵥ ξCurr)
    (hxNext : xNext = twoStepMeanNext (GCurr xCurr) HNext Q (fCurr xCurr)
        (linObsTarget h bNext HNext xNext) xCurr + LNext *ᵥ ξNext) :
    bmainLHS ξCurr ξNext (twoStepRemCurr xPrev fPrev GPrev (fCurr xCurr) (GCurr xCurr) HNext Q
        (linObsTarget h bNext HNext xNext)) =
      repairedBmainRHS xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext := by
  have hw := twoStepWemiss_of_fixedPoint xPrev fPrev hGPrev fCurr GCurr hGCurr h bNext HNext hQ
    xCurr xNext ξCurr ξNext hLCurr hLNext hfacCurr hfacNext hxCurr hxNext
  rw [bmainLHS_def, repairedBmainRHS_def, ← Real.exp_add, ← Real.exp_add]; congr 1; linarith

/-- **Counterexample on `Fin 2`** showing `bmainLHS < 1 < literalBmainRHS` while
`bmainLHS = repairedBmainRHS`. -/
theorem exists_bmain_literal_counterexample_fin_two :
    let GPrev : Matrix (Fin 2) (Fin 2) ℝ := 1
    let GCurr : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1; let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ H *ᵥ x
    let xPrev : Fin 2 → ℝ := 0; let fPrev : Fin 2 → ℝ := 0
    let fCurr : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ ↦ 0; let bNext : Fin 2 → ℝ := 0
    let xCurr : Fin 2 → ℝ := ![1, 0]; let xNext : Fin 2 → ℝ := ![1, 0]
    let LCurr := choleskyFactorOfPosDef
      (posDef_twoStepCovCurr isUnit_one (GCurr xCurr) H isUnit_one)
    let LNext := choleskyFactorOfPosDef (posDef_twoStepCovNext isUnit_one H isUnit_one)
    let zNext := linObsTarget h bNext H xNext
    let mBarCurr := twoStepMeanCurr xPrev fPrev GPrev (fCurr xCurr) (GCurr xCurr) H Q zNext
    let mBarNext := twoStepMeanNext (GCurr xCurr) H Q (fCurr xCurr) zNext xCurr
    let ΦCurr := twoStepRemCurr xPrev fPrev GPrev (fCurr xCurr) (GCurr xCurr) H Q zNext
    let ξCurr := LCurr⁻¹ *ᵥ (xCurr - mBarCurr); let ξNext := LNext⁻¹ *ᵥ (xNext - mBarNext)
    xCurr = mBarCurr + LCurr *ᵥ ξCurr ∧ xNext = mBarNext + LNext *ᵥ ξNext ∧
      bmainLHS ξCurr ξNext ΦCurr < 1 ∧
      1 < literalBmainRHS xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext ∧
      bmainLHS ξCurr ξNext ΦCurr ≠
        literalBmainRHS xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext ∧
      bmainLHS ξCurr ξNext ΦCurr =
        repairedBmainRHS xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext := by
  intro GPrev GCurr Q H h xPrev fPrev fCurr bNext xCurr xNext
    LCurr LNext zNext mBarCurr mBarNext ΦCurr ξCurr ξNext
  have hLCurr : IsUnit LCurr := isUnit_choleskyFactorOfPosDef _
  have hLNext : IsUnit LNext := isUnit_choleskyFactorOfPosDef _
  have hxCurr : xCurr = mBarCurr + LCurr *ᵥ ξCurr := by
    rw [show LCurr *ᵥ ξCurr = xCurr - mBarCurr by
      dsimp [ξCurr]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv LCurr
        (LCurr.isUnit_iff_isUnit_det.mp hLCurr), Matrix.one_mulVec]]; abel
  have hxNext : xNext = mBarNext + LNext *ᵥ ξNext := by
    rw [show LNext *ᵥ ξNext = xNext - mBarNext by
      dsimp [ξNext]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv LNext
        (LNext.isUnit_iff_isUnit_det.mp hLNext), Matrix.one_mulVec]]; abel
  have hrep := twoStep_bmain_repaired xPrev fPrev isUnit_one fCurr GCurr (fun _ ↦ isUnit_one)
    h bNext H isUnit_one xCurr xNext ξCurr ξNext hLCurr hLNext
    (choleskyFactorOfPosDef_mul_transpose _) (choleskyFactorOfPosDef_mul_transpose _) hxCurr hxNext
  have hpot : twoStepPotential xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext = 1 := by
    rw [twoStepPotential_apply]
    simp [GPrev, GCurr, Q, H, h, xPrev, fPrev, fCurr, bNext, xCurr, xNext, dotProduct]; norm_num
  have hLHS_lt : bmainLHS ξCurr ξNext ΦCurr < 1 := by
    rw [hrep, repairedBmainRHS_def]; dsimp only; rw [hpot, Real.exp_lt_one_iff]; norm_num
  have hRHS_gt : 1 < literalBmainRHS xPrev fPrev GPrev fCurr GCurr h bNext Q xCurr xNext := by
    rw [literalBmainRHS_def]; dsimp only; rw [hpot, Real.one_lt_exp_iff]; norm_num
  exact ⟨hxCurr, hxNext, hLHS_lt, hRHS_gt, (hLHS_lt.trans hRHS_gt).ne, hrep⟩

end FixedPointAndErratum

end Papers.arxiv_0910_3241
