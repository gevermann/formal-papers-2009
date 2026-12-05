module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre J. Chorin and Xuemin Tu, "Interpolation and Iteration for Nonlinear Filters",
arXiv:0910.3241 (v1), https://arxiv.org/abs/0910.3241. Original paper copyright (c) 2009
Alexandre J. Chorin and Xuemin Tu, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Probability.Filtering.ImplicitSampling
public import TauCeti.Analysis.Matrix.LDL
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Backward Sampling for the Implicit Particle Filter

Formalization of Section 3 ("Backward sampling") of Alexandre J. Chorin and Xuemin Tu,
*Interpolation and Iteration for Nonlinear Filters* (`arXiv:0910.3241v1`,
`CT2arxiv.tex`, lines 360–414):

1. **Literal vs. symmetric 3-leg density (Eq. (13))**: compares `literalBackwardUnnormDensity`
   (`CT2arxiv.tex` lines 394–395) against `backwardUnnormDensity` with a `Fin 2` witness
   (`1 < literalBackwardUnnormDensity` vs. `backwardUnnormDensity ≤ 1`).
2. **Positivity, prior domination, and normalization**: strict positivity, prior-leg Gaussian
   domination, Lebesgue integrability on `EuclideanSpace ℝ (Fin m)`, and `0 < backwardNormConst`.
3. **3-leg completion, Cholesky sampling, weights, and resampling**: `backwardIterCov`,
   `backwardIterMean`, `backwardIterRemainder`, completion via `quadForm_threeTerm_bridge`,
   positive-diagonal Cholesky `L_j * L_jᵀ = Σ_j`, whitening `X_{j+1} = m̄_j + L_j *ᵥ ξ`, limit
   identities, importance-weight ratio, resampling, and a coupled `Fin 2` witness.

## Main declarations

- `Papers.«arxiv-0910.3241».literalBackwardExponent`,
  `Papers.«arxiv-0910.3241».literalBackwardUnnormDensity`,
  `Papers.«arxiv-0910.3241».backwardPotential`, `Papers.«arxiv-0910.3241».backwardUnnormDensity`,
  `Papers.«arxiv-0910.3241».backwardNormConst`,
  `Papers.«arxiv-0910.3241».backwardPosteriorDensity`,
  `Papers.«arxiv-0910.3241».exists_literal_new_eq_counterexample_fin_two`.
- `Papers.«arxiv-0910.3241».backwardUnnormDensity_pos`,
  `Papers.«arxiv-0910.3241».backwardUnnormDensity_le_exp_prior`,
  `Papers.«arxiv-0910.3241».integrable_backwardUnnormDensity`,
  `Papers.«arxiv-0910.3241».backwardNormConst_pos`,
  `Papers.«arxiv-0910.3241».integral_backwardPosteriorDensity_eq_one`.
- `Papers.«arxiv-0910.3241».backwardIterCov`, `Papers.«arxiv-0910.3241».backwardIterMean`,
  `Papers.«arxiv-0910.3241».backwardObsRemainder`,
  `Papers.«arxiv-0910.3241».backwardFwdRemainder`, `Papers.«arxiv-0910.3241».backwardIterRemainder`,
  `Papers.«arxiv-0910.3241».posDef_backwardIterCov`,
  `Papers.«arxiv-0910.3241».inv_backwardIterCov_eq`,
  `Papers.«arxiv-0910.3241».backwardIterRemainder_nonneg`,
  `Papers.«arxiv-0910.3241».backward_quadForm_threeTerm_completion`,
  `Papers.«arxiv-0910.3241».exists_backwardIterCov_cholesky`,
  `Papers.«arxiv-0910.3241».backward_cholesky_solve`,
  `Papers.«arxiv-0910.3241».backward_fixedPoint_potential_eq`,
  `Papers.«arxiv-0910.3241».backward_fixedPoint_unnormDensity_eq`,
  `Papers.«arxiv-0910.3241».backward_integral_pushforward_stdGaussian_ratio_eq`,
  `Papers.«arxiv-0910.3241».backward_resampling_unbiased`,
  `Papers.«arxiv-0910.3241».exists_backwardSampling_coupled_fin_two_witness`.

## Source correspondence

- `CT2arxiv.tex` (`arXiv:0910.3241v1`, Section 3, lines 360–414):
  - Eq. (13) (lines 391–403): `literalBackwardExponent`, `literalBackwardUnnormDensity`,
    `backwardPotential`, `backwardUnnormDensity`, `backwardNormConst`, `backwardPosteriorDensity`,
    `exists_literal_new_eq_counterexample_fin_two`, `backwardUnnormDensity_pos`,
    `backwardUnnormDensity_le_exp_prior`, `integrable_backwardUnnormDensity`,
    `backwardNormConst_pos`, `integral_backwardPosteriorDensity_eq_one`.
  - Linearized iteration, completion of squares, Cholesky solve, weights, resampling
    (lines 405–413): `backwardIterCov`, `backwardIterMean`, `backwardObsRemainder`,
    `backwardFwdRemainder`, `backwardIterRemainder`, `posDef_backwardIterCov`,
    `inv_backwardIterCov_eq`, `backwardIterRemainder_nonneg`,
    `backward_quadForm_threeTerm_completion`, `exists_backwardIterCov_cholesky`,
    `backward_cholesky_solve`, `backward_fixedPoint_potential_eq`,
    `backward_fixedPoint_unnormDensity_eq`,
    `backward_integral_pushforward_stdGaussian_ratio_eq`, `backward_resampling_unbiased`,
    `exists_backwardSampling_coupled_fin_two_witness`.

## Formalization Notes

- `CT2arxiv.tex` (`arXiv:0910.3241v1`, Section 3, Eq. (13),
  line 395): the second factor of the forward leg reads `(X^{n+1} - X^n - F_n)` rather than
  `(X^{n+1} - X^{\mathrm{new}} - F_n)`, making the middle term bilinear in `X^{\mathrm{new}}` and
  `X^n`. `Papers.«arxiv-0910.3241».exists_literal_new_eq_counterexample_fin_two` constructs a `Fin
  2` witness with positive-definite covariances where `literalBackwardUnnormDensity ≠
  backwardUnnormDensity` and `1 < literalBackwardUnnormDensity` (whereas `backwardUnnormDensity ≤ 1`
  everywhere).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_0910_3241

/-! ### 1. Literal vs. symmetric 3-leg backward density (Eq. (13)) -/

section DensityAndErratum

/-- Literal exponent of Eq. (13) in `CT2arxiv.tex` lines 392–398, where the
right factor of the middle leg uses the pre-interpolation iterate `xPrevIter` (`X^n`) rather than
`xNew` (`X^{\mathrm{new}}`). -/
noncomputable def literalBackwardExponent {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xPrevIter xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * dotProduct (xNew - xPrev - fPrev)
      ((gPrevᵀ * gPrev)⁻¹ *ᵥ (xNew - xPrev - fPrev)) -
    (1 / 2 : ℝ) * dotProduct (xNext - xNew - fCurr xNew)
      (((gCurr xNew)ᵀ * gCurr xNew)⁻¹ *ᵥ (xNext - xPrevIter - fCurr xNew)) -
    (1 / 2 : ℝ) * dotProduct (h xNew - b) ((Qᵀ * Q)⁻¹ *ᵥ (h xNew - b))

/-- Definitional unfolding of `literalBackwardExponent`. -/
lemma literalBackwardExponent_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xPrevIter xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    literalBackwardExponent h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b = fun xNew ↦
      -(1 / 2 : ℝ) * dotProduct (xNew - xPrev - fPrev)
          ((gPrevᵀ * gPrev)⁻¹ *ᵥ (xNew - xPrev - fPrev)) -
        (1 / 2 : ℝ) * dotProduct (xNext - xNew - fCurr xNew)
          (((gCurr xNew)ᵀ * gCurr xNew)⁻¹ *ᵥ (xNext - xPrevIter - fCurr xNew)) -
        (1 / 2 : ℝ) * dotProduct (h xNew - b) ((Qᵀ * Q)⁻¹ *ᵥ (h xNew - b)) := rfl

/-- Pointwise evaluation of `literalBackwardExponent`. -/
@[simp, grind =]
lemma literalBackwardExponent_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xPrevIter xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) :
    literalBackwardExponent h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b xNew =
      -(1 / 2 : ℝ) * dotProduct (xNew - xPrev - fPrev)
          ((gPrevᵀ * gPrev)⁻¹ *ᵥ (xNew - xPrev - fPrev)) -
        (1 / 2 : ℝ) * dotProduct (xNext - xNew - fCurr xNew)
          (((gCurr xNew)ᵀ * gCurr xNew)⁻¹ *ᵥ (xNext - xPrevIter - fCurr xNew)) -
        (1 / 2 : ℝ) * dotProduct (h xNew - b) ((Qᵀ * Q)⁻¹ *ᵥ (h xNew - b)) := rfl

/-- Literal unnormalized density obtained by exponentiating `literalBackwardExponent`. -/
noncomputable def literalBackwardUnnormDensity {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xPrevIter xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) : ℝ :=
  Real.exp (literalBackwardExponent h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b xNew)

lemma literalBackwardUnnormDensity_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xPrevIter xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    literalBackwardUnnormDensity h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b = fun xNew ↦
      Real.exp (literalBackwardExponent h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b xNew) :=
  rfl

@[simp, grind =]
lemma literalBackwardUnnormDensity_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xPrevIter xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) :
    literalBackwardUnnormDensity h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b xNew =
      Real.exp (literalBackwardExponent h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b xNew) :=
  rfl

/-- Symmetric repaired 3-leg negative log-posterior potential for backward sampling:
the sum of the prior leg from `xPrev`, the forward leg to `xNext` (with `xNew` in both factors),
and the observation leg `obsQuadraticForm (Qᵀ * Q)⁻¹ h b xNew`. -/
noncomputable def backwardPotential {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (xNew - xPrev - fPrev) ((gPrevᵀ * gPrev)⁻¹ *ᵥ (xNew - xPrev - fPrev)) +
    (1 / 2 : ℝ) * dotProduct (xNext - xNew - fCurr xNew)
      (((gCurr xNew)ᵀ * gCurr xNew)⁻¹ *ᵥ (xNext - xNew - fCurr xNew)) +
    obsQuadraticForm (Qᵀ * Q)⁻¹ h b xNew

lemma backwardPotential_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b = fun xNew ↦
      (1 / 2 : ℝ) * dotProduct (xNew - xPrev - fPrev)
          ((gPrevᵀ * gPrev)⁻¹ *ᵥ (xNew - xPrev - fPrev)) +
        (1 / 2 : ℝ) * dotProduct (xNext - xNew - fCurr xNew)
          (((gCurr xNew)ᵀ * gCurr xNew)⁻¹ *ᵥ (xNext - xNew - fCurr xNew)) +
        obsQuadraticForm (Qᵀ * Q)⁻¹ h b xNew := rfl

@[simp, grind =]
lemma backwardPotential_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) :
    backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew =
      (1 / 2 : ℝ) * dotProduct (xNew - xPrev - fPrev)
          ((gPrevᵀ * gPrev)⁻¹ *ᵥ (xNew - xPrev - fPrev)) +
        (1 / 2 : ℝ) * dotProduct (xNext - xNew - fCurr xNew)
          (((gCurr xNew)ᵀ * gCurr xNew)⁻¹ *ᵥ (xNext - xNew - fCurr xNew)) +
        obsQuadraticForm (Qᵀ * Q)⁻¹ h b xNew := rfl

/-- Symmetric repaired unnormalized 3-leg backward density
$\exp(-\mathrm{backwardPotential}(X^{\mathrm{new}}))$. -/
noncomputable def backwardUnnormDensity {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) : ℝ :=
  Real.exp (-backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew)

lemma backwardUnnormDensity_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b = fun xNew ↦
      Real.exp (-backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew) := rfl

@[simp, grind =]
lemma backwardUnnormDensity_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) :
    backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew =
      Real.exp (-backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew) := rfl

/-- Normalizing constant $Z = \int \mathrm{backwardUnnormDensity}(y)\,dy$ over
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def backwardNormConst {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin m),
    backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp ∂volume

lemma backwardNormConst_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    backwardNormConst h xPrev xNext fPrev fCurr gPrev gCurr Q b =
      ∫ y : EuclideanSpace ℝ (Fin m),
        backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp ∂volume := rfl

/-- Normalized 3-leg backward posterior density
$P_{\mathrm{new}}(y) = Z^{-1}\,\mathrm{backwardUnnormDensity}(y)$. -/
noncomputable def backwardPosteriorDensity {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) : ℝ :=
  (backwardNormConst h xPrev xNext fPrev fCurr gPrev gCurr Q b)⁻¹ *
    backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew

lemma backwardPosteriorDensity_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    backwardPosteriorDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b = fun xNew ↦
      (backwardNormConst h xPrev xNext fPrev fCurr gPrev gCurr Q b)⁻¹ *
        backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew := rfl

@[simp, grind =]
lemma backwardPosteriorDensity_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) :
    backwardPosteriorDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew =
      (backwardNormConst h xPrev xNext fPrev fCurr gPrev gCurr Q b)⁻¹ *
        backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew := rfl

private lemma posDef_transpose_mul_self_of_pos_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    ((c • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ * (c • (1 : Matrix (Fin n) (Fin n) ℝ))).PosDef := by
  have hunit : IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc.ne')
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (c • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Matrix.mulVec_injective_of_isUnit hunit)

private lemma inv_sq_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ((c • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ * (c • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹ =
      (c ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, ← sq]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hc), one_smul]

/-- **Counterexample for the literal Eq. (13) middle-leg typo (`CT2arxiv.tex` line 395)**:
on `Fin 2` with positive-definite covariances `gPrevᵀ * gPrev = 100 • 1`, `gCurrᵀ * gCurr = 1`,
`Qᵀ * Q = 100 • 1`, zero drifts `fPrev = 0`, `fCurr = 0`, `h = id`, `xPrev = 0`, `xPrevIter = 0`,
`xNext = ![10, 0]`, `b = 0`, and `xNew = ![20, 0]`:
1. `literalBackwardUnnormDensity` disagrees with the symmetric density `backwardUnnormDensity`;
2. `literalBackwardExponent = 46 > 0`, so `1 < literalBackwardUnnormDensity`, whereas
   `backwardUnnormDensity ≤ 1` for every `y`. -/
theorem exists_literal_new_eq_counterexample_fin_two :
    ∃ (h : (Fin 2 → ℝ) → Fin 2 → ℝ) (xPrev xPrevIter xNext fPrev : Fin 2 → ℝ)
      (fCurr : (Fin 2 → ℝ) → Fin 2 → ℝ) (gPrev : Matrix (Fin 2) (Fin 2) ℝ)
      (gCurr : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) (Fin 2) ℝ) (b xNew : Fin 2 → ℝ),
      (gPrevᵀ * gPrev).PosDef ∧ (∀ y, ((gCurr y)ᵀ * gCurr y).PosDef) ∧ (Qᵀ * Q).PosDef ∧
      literalBackwardUnnormDensity h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b xNew ≠
        backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew ∧
      1 < literalBackwardUnnormDensity h xPrev xPrevIter xNext fPrev fCurr gPrev gCurr Q b xNew ∧
      ∀ y, backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b y ≤ 1 := by
  let gPrev : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let gCurr : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hgPrev : (gPrevᵀ * gPrev).PosDef := posDef_transpose_mul_self_of_pos_smul_one (by norm_num)
  have hgCurr : ∀ y, ((gCurr y)ᵀ * gCurr y).PosDef := fun _ ↦ by
    simpa [gCurr] using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  have hQ : (Qᵀ * Q).PosDef := posDef_transpose_mul_self_of_pos_smul_one (by norm_num)
  let xNext : Fin 2 → ℝ := ![10, 0]
  let xNew : Fin 2 → ℝ := ![20, 0]
  have h10inv :
      (((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
          ((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))⁻¹ =
        ((10 : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    inv_sq_smul_one (n := 2) (c := (10 : ℝ)) (by norm_num)
  have hlit_exp :
      literalBackwardExponent id 0 0 xNext 0 (fun _ ↦ 0) gPrev gCurr Q 0 xNew = 46 := by
    rw [literalBackwardExponent_apply]
    dsimp only [gPrev, gCurr, Q]
    rw [h10inv]
    simp only [Matrix.transpose_one, Matrix.mul_one, inv_one, Matrix.one_mulVec, Matrix.smul_mulVec,
      sub_zero, id_eq, dotProduct, smul_eq_mul, Pi.smul_apply, Pi.sub_apply, Fin.sum_univ_two,
      xNext, xNew, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlit_gt :
      1 < literalBackwardUnnormDensity id 0 0 xNext 0 (fun _ ↦ 0) gPrev gCurr Q 0 xNew := by
    rw [literalBackwardUnnormDensity_apply, hlit_exp, Real.one_lt_exp_iff]
    norm_num
  have hsym_le : ∀ y,
      backwardUnnormDensity id 0 xNext 0 (fun _ ↦ 0) gPrev gCurr Q 0 y ≤ 1 := by
    intro y
    rw [backwardUnnormDensity_apply, Real.exp_le_one_iff, neg_nonpos, backwardPotential_apply,
      obsQuadraticForm_apply]
    have h1 : 0 ≤ dotProduct (y - 0 - 0) ((gPrevᵀ * gPrev)⁻¹ *ᵥ (y - 0 - 0)) := by
      simpa using hgPrev.inv.posSemidef.dotProduct_mulVec_nonneg (y - 0 - 0)
    have h2 : 0 ≤ dotProduct (xNext - y - 0) (((gCurr y)ᵀ * gCurr y)⁻¹ *ᵥ (xNext - y - 0)) := by
      simpa using (hgCurr y).inv.posSemidef.dotProduct_mulVec_nonneg (xNext - y - 0)
    have h3 : 0 ≤ dotProduct (id y - 0) ((Qᵀ * Q)⁻¹ *ᵥ (id y - 0)) := by
      simpa using hQ.inv.posSemidef.dotProduct_mulVec_nonneg (id y - 0)
    linarith
  exact ⟨id, 0, 0, xNext, 0, (fun _ ↦ 0), gPrev, gCurr, Q, 0, xNew, hgPrev, hgCurr, hQ,
    (lt_of_le_of_lt (hsym_le xNew) hlit_gt).ne', hlit_gt, hsym_le⟩

end DensityAndErratum

/-! ### 2. Positivity, Gaussian domination, and finite normalizing constant -/

section IntegrabilityAndNormalization

/-- Nonnegativity of `backwardPotential` when `gPrevᵀ * gPrev`, `(gCurr y)ᵀ * gCurr y`,
and `Qᵀ * Q` are positive definite. -/
theorem backwardPotential_nonneg {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    {gPrev : Matrix (Fin m) (Fin m) ℝ} {gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ} (hgPrev : (gPrevᵀ * gPrev).PosDef)
    (hgCurr : ∀ y, ((gCurr y)ᵀ * gCurr y).PosDef) (hQ : (Qᵀ * Q).PosDef)
    (b : Fin k → ℝ) (y : Fin m → ℝ) :
    0 ≤ backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b y := by
  rw [backwardPotential_apply]
  have h1 : 0 ≤ dotProduct (y - xPrev - fPrev) ((gPrevᵀ * gPrev)⁻¹ *ᵥ (y - xPrev - fPrev)) := by
    simpa using hgPrev.inv.posSemidef.dotProduct_mulVec_nonneg (y - xPrev - fPrev)
  have h2 : 0 ≤ dotProduct (xNext - y - fCurr y)
      (((gCurr y)ᵀ * gCurr y)⁻¹ *ᵥ (xNext - y - fCurr y)) := by
    simpa using (hgCurr y).inv.posSemidef.dotProduct_mulVec_nonneg (xNext - y - fCurr y)
  have h3 := obsQuadraticForm_nonneg hQ.inv.posSemidef h b y
  linarith

/-- Strict positivity of `backwardUnnormDensity` at every point `xNew`. -/
theorem backwardUnnormDensity_pos {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (xNew : Fin m → ℝ) :
    0 < backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew :=
  Real.exp_pos _

/-- Domination by the prior Gaussian leg: `backwardUnnormDensity ... xNew` is bounded above by
`Real.exp (-(1 / 2) * dotProduct (xNew - xPrev - fPrev) ((gPrevᵀ * gPrev)⁻¹ *ᵥ (xNew - xPrev -
fPrev)))` whenever `(gCurr xNew)ᵀ * gCurr xNew` and `Qᵀ * Q` are positive definite. -/
theorem backwardUnnormDensity_le_exp_prior {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev xNext fPrev : Fin m → ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) {gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgCurr : ∀ y, ((gCurr y)ᵀ * gCurr y).PosDef) (hQ : (Qᵀ * Q).PosDef)
    (b : Fin k → ℝ) (xNew : Fin m → ℝ) :
    backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b xNew ≤
      Real.exp (-(1 / 2 : ℝ) * dotProduct (xNew - xPrev - fPrev)
        ((gPrevᵀ * gPrev)⁻¹ *ᵥ (xNew - xPrev - fPrev))) := by
  rw [backwardUnnormDensity_apply, backwardPotential_apply, Real.exp_le_exp]
  have h2 : 0 ≤ dotProduct (xNext - xNew - fCurr xNew)
      (((gCurr xNew)ᵀ * gCurr xNew)⁻¹ *ᵥ (xNext - xNew - fCurr xNew)) := by
    simpa using (hgCurr xNew).inv.posSemidef.dotProduct_mulVec_nonneg (xNext - xNew - fCurr xNew)
  have h3 := obsQuadraticForm_nonneg hQ.inv.posSemidef h b xNew
  linarith

private lemma integrable_exp_neg_priorQuadForm_bwd {m : ℕ} (xPrev fPrev : Fin m → ℝ)
    {gPrev : Matrix (Fin m) (Fin m) ℝ} (hgPrev : (gPrevᵀ * gPrev).PosDef) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-(1 / 2 : ℝ) * dotProduct (y.ofLp - xPrev - fPrev)
        ((gPrevᵀ * gPrev)⁻¹ *ᵥ (y.ofLp - xPrev - fPrev)))) volume := by
  set S := gPrevᵀ * gPrev
  let μ : EuclideanSpace ℝ (Fin m) := toLp 2 (xPrev + fPrev)
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := by have hdet : 0 < S.det := hgPrev.det_pos; positivity
  have hdens : Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable,
      ?_⟩
    have h1 : (multivariateGaussian μ S) Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hgPrev μ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    have hlt : ∫⁻ y, TauCeti.Probability.multivariateGaussianPDF μ S y ∂volume < ⊤ := by
      rw [h1]; exact ENNReal.one_lt_top
    simpa only [HasFiniteIntegral, TauCeti.Probability.multivariateGaussianPDF_def,
      Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S _)] using hlt
  have heq : (fun y : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-(1 / 2 : ℝ) * dotProduct (y.ofLp - xPrev - fPrev)
        (S⁻¹ *ᵥ (y.ofLp - xPrev - fPrev)))) =
      fun y ↦ c⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal μ S y := by
    ext y
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hq : -(1 / 2 : ℝ) * dotProduct (y.ofLp - xPrev - fPrev)
        (S⁻¹ *ᵥ (y.ofLp - xPrev - fPrev)) = -⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫ / 2 := by
      have hsub : y.ofLp - xPrev - fPrev = y.ofLp - (xPrev + fPrev) := by abel
      rw [hsub, ← toLp_ofLp 2 y, ← toLp_sub]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mulVec,
        toLpLin_apply]
      rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
      ring
    rw [hq, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  rw [heq]
  exact hdens.const_mul c⁻¹

private lemma measurable_matrix_det {m : ℕ} :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.det) := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ Matrix.measurable_apply)

private lemma measurable_matrix_cramer {m : ℕ} (b : Fin m → ℝ) :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.cramer b) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp_rw [Matrix.cramer_apply]
  refine measurable_matrix_det.comp (Matrix.measurable_iff.mpr fun r c ↦ ?_)
  by_cases hc : c = i
  · subst hc; simp only [Matrix.updateCol_self]; exact measurable_const
  · simp only [Matrix.updateCol_ne hc]; exact Matrix.measurable_apply

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have hent : (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹ i j) =
      fun A ↦ (A.det)⁻¹ * A.adjugate i j := by
    funext A; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hent]
  refine measurable_matrix_det.inv.mul ?_
  simp_rw [Matrix.adjugate_def, Matrix.of_apply]
  exact ((measurable_matrix_cramer (Pi.single i 1)).comp
    (Matrix.measurable_iff.mpr fun r c ↦ Matrix.measurable_apply)).eval

private lemma measurable_quadForm_var {m n : ℕ} {v : (Fin m → ℝ) → Fin n → ℝ}
    {M : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hv : Measurable v) (hM : Measurable M) :
    Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      dotProduct (v y.ofLp) (M y.ofLp *ᵥ v y.ofLp)) := by
  have hy := hv.comp (PiLp.continuous_ofLp 2 _).measurable
  have hm := hM.comp (PiLp.continuous_ofLp 2 _).measurable
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (hy.eval (a := i)).mul (Finset.measurable_sum Finset.univ fun j _ ↦
      hm.eval_matrix.mul (hy.eval (a := j)))

/-- Lebesgue integrability of `y ↦ backwardUnnormDensity ... y.ofLp` on
`EuclideanSpace ℝ (Fin m)` when `gPrevᵀ * gPrev`, `(gCurr y)ᵀ * gCurr y`, and `Qᵀ * Q` are
positive definite and `h`, `fCurr`, `gCurr` are measurable. -/
theorem integrable_backwardUnnormDensity {m k : ℕ} {h : (Fin m → ℝ) → Fin k → ℝ}
    {fCurr : (Fin m → ℝ) → Fin m → ℝ} {gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hh : Measurable h) (hfCurr : Measurable fCurr) (hgCurr_meas : Measurable gCurr)
    (xPrev xNext fPrev : Fin m → ℝ) {gPrev : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurr : ∀ y, ((gCurr y)ᵀ * gCurr y).PosDef)
    (hQ : (Qᵀ * Q).PosDef) (b : Fin k → ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
      backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp) volume := by
  have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * dotProduct (y.ofLp - xPrev - fPrev)
        ((gPrevᵀ * gPrev)⁻¹ *ᵥ (y.ofLp - xPrev - fPrev))) := by
    have hv : Measurable (fun y : Fin m → ℝ ↦ y - xPrev - fPrev) :=
      (measurable_id.sub_const xPrev).sub_const fPrev
    exact (measurable_quadForm_var hv measurable_const).const_mul (1 / 2 : ℝ)
  have h2 : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * dotProduct (xNext - y.ofLp - fCurr y.ofLp)
        (((gCurr y.ofLp)ᵀ * gCurr y.ofLp)⁻¹ *ᵥ (xNext - y.ofLp - fCurr y.ofLp))) := by
    have hv : Measurable (fun y : Fin m → ℝ ↦ xNext - y - fCurr y) :=
      (measurable_const.sub measurable_id).sub hfCurr
    have hGinv : Measurable (fun y : Fin m → ℝ ↦ ((gCurr y)ᵀ * gCurr y)⁻¹) := by
      refine measurable_matrix_inv.comp ?_
      refine Matrix.measurable_iff.mpr fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun l _ ↦
        (hgCurr_meas.eval_matrix (i := l) (j := i)).mul
          (hgCurr_meas.eval_matrix (i := l) (j := j))
    exact (measurable_quadForm_var hv hGinv).const_mul (1 / 2 : ℝ)
  have h3 : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      obsQuadraticForm (Qᵀ * Q)⁻¹ h b y.ofLp) := by
    have hv : Measurable (fun y : Fin m → ℝ ↦ h y - b) := hh.sub_const b
    simpa only [obsQuadraticForm_apply] using
      (measurable_quadForm_var hv measurable_const).const_mul (1 / 2 : ℝ)
  have hpot : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp) := by
    simp only [backwardPotential_apply]
    exact (h1.add h2).add h3
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp) :=
    hpot.neg.exp
  refine (integrable_exp_neg_priorQuadForm_bwd xPrev fPrev hgPrev).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos
    (backwardUnnormDensity_pos h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp)]
  exact backwardUnnormDensity_le_exp_prior h xPrev xNext fPrev fCurr gPrev hgCurr hQ b y.ofLp

/-- Strict positivity of the backward normalizing constant `backwardNormConst`. -/
theorem backwardNormConst_pos {m k : ℕ} {h : (Fin m → ℝ) → Fin k → ℝ}
    {fCurr : (Fin m → ℝ) → Fin m → ℝ} {gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hh : Measurable h) (hfCurr : Measurable fCurr) (hgCurr_meas : Measurable gCurr)
    (xPrev xNext fPrev : Fin m → ℝ) {gPrev : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurr : ∀ y, ((gCurr y)ᵀ * gCurr y).PosDef)
    (hQ : (Qᵀ * Q).PosDef) (b : Fin k → ℝ) :
    0 < backwardNormConst h xPrev xNext fPrev fCurr gPrev gCurr Q b := by
  let f : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun y ↦ backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp
  have hint : Integrable f volume :=
    integrable_backwardUnnormDensity hh hfCurr hgCurr_meas xPrev xNext fPrev hgPrev hgCurr hQ b
  have hnn : 0 ≤ f := fun y ↦
    (backwardUnnormDensity_pos h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp).le
  rw [backwardNormConst_def]
  change 0 < ∫ y, f y ∂volume
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp : Function.support f = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦
      (backwardUnnormDensity_pos h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp).ne'
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Total-integral normalization: `backwardPosteriorDensity` integrates to `1` over
`EuclideanSpace ℝ (Fin m)`. -/
theorem integral_backwardPosteriorDensity_eq_one {m k : ℕ} {h : (Fin m → ℝ) → Fin k → ℝ}
    {fCurr : (Fin m → ℝ) → Fin m → ℝ} {gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hh : Measurable h) (hfCurr : Measurable fCurr) (hgCurr_meas : Measurable gCurr)
    (xPrev xNext fPrev : Fin m → ℝ) {gPrev : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurr : ∀ y, ((gCurr y)ᵀ * gCurr y).PosDef)
    (hQ : (Qᵀ * Q).PosDef) (b : Fin k → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin m),
      backwardPosteriorDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b y.ofLp ∂volume = 1 := by
  simp_rw [backwardPosteriorDensity_apply]
  rw [integral_const_mul, ← backwardNormConst_def]
  exact inv_mul_cancel₀
    (backwardNormConst_pos hh hfCurr hgCurr_meas xPrev xNext fPrev hgPrev hgCurr hQ b).ne'

end IntegrabilityAndNormalization

/-! ### 3. 3-leg quadratic completion, Cholesky sampling, weights, and resampling -/

section CompletionCholeskyWeights

/-- Backward-step posterior covariance $\Sigma_j = \mathcal{U}(I_m, G_{n,j}^\top G_{n,j},
\mathcal{U}(H_j, Q^\top Q, G_{n-1}^\top G_{n-1}))$. -/
noncomputable def backwardIterCov {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  kalmanMeasUpdateCov 1 (gCurrjᵀ * gCurrj)
    (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev))

/-- Definitional unfolding of `backwardIterCov`. -/
lemma backwardIterCov_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    backwardIterCov Hj gPrev gCurrj Q =
      kalmanMeasUpdateCov 1 (gCurrjᵀ * gCurrj)
        (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev)) := rfl

/-- Entry `(i, j)` of `backwardIterCov`. -/
@[simp, grind =]
lemma backwardIterCov_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (i j : Fin m) :
    backwardIterCov Hj gPrev gCurrj Q i j =
      kalmanMeasUpdateCov 1 (gCurrjᵀ * gCurrj)
        (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev)) i j := rfl

/-- Backward-step posterior mean $\bar{m}_j$ combining the prior state `xPrev + fPrev`,
the linearized observation `zj`, and the forward transition target `xNext - fCurrj`. -/
noncomputable def backwardIterMean {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) : Fin m → ℝ :=
  kalmanPosteriorMean 1 (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev)) (gCurrjᵀ * gCurrj)
    (kalmanPosteriorMean Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj) (xNext - fCurrj)

/-- Definitional unfolding of `backwardIterMean`. -/
lemma backwardIterMean_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) :
    backwardIterMean Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj =
      kalmanPosteriorMean 1 (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev)) (gCurrjᵀ * gCurrj)
        (kalmanPosteriorMean Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj)
        (xNext - fCurrj) := rfl

/-- Coordinate `i` of `backwardIterMean`. -/
@[simp, grind =]
lemma backwardIterMean_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) (i : Fin m) :
    backwardIterMean Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj i =
      kalmanPosteriorMean 1 (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev)) (gCurrjᵀ * gCurrj)
        (kalmanPosteriorMean Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj)
        (xNext - fCurrj) i := rfl

/-- Observation-update remainder quadratic form in the 3-leg backward completion. -/
noncomputable def backwardObsRemainder {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev fPrev : Fin m → ℝ) (zj : Fin k → ℝ) : ℝ :=
  kalmanRemainderQuadForm Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj

/-- Definitional unfolding of `backwardObsRemainder`. -/
lemma backwardObsRemainder_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev fPrev : Fin m → ℝ) (zj : Fin k → ℝ) :
    backwardObsRemainder Hj gPrev Q xPrev fPrev zj =
      kalmanRemainderQuadForm Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj := rfl

/-- Pointwise evaluation of `backwardObsRemainder`. -/
@[simp, grind =]
lemma backwardObsRemainder_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev fPrev : Fin m → ℝ) (zj : Fin k → ℝ) :
    backwardObsRemainder Hj gPrev Q xPrev fPrev zj =
      kalmanRemainderQuadForm Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj := rfl

/-- Forward-transition remainder quadratic form in the 3-leg backward completion. -/
noncomputable def backwardFwdRemainder {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) : ℝ :=
  kalmanRemainderQuadForm 1 (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev)) (gCurrjᵀ * gCurrj)
    (kalmanPosteriorMean Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj) (xNext - fCurrj)

/-- Definitional unfolding of `backwardFwdRemainder`. -/
lemma backwardFwdRemainder_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) :
    backwardFwdRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj =
      kalmanRemainderQuadForm 1 (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev))
        (gCurrjᵀ * gCurrj) (kalmanPosteriorMean Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj)
        (xNext - fCurrj) := rfl

/-- Pointwise evaluation of `backwardFwdRemainder`. -/
@[simp, grind =]
lemma backwardFwdRemainder_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) :
    backwardFwdRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj =
      kalmanRemainderQuadForm 1 (kalmanMeasUpdateCov Hj (Qᵀ * Q) (gPrevᵀ * gPrev))
        (gCurrjᵀ * gCurrj) (kalmanPosteriorMean Hj (gPrevᵀ * gPrev) (Qᵀ * Q) (xPrev + fPrev) zj)
        (xNext - fCurrj) := rfl

/-- Total backward iteration remainder $\Phi_j = \Phi_j^{\mathrm{fwd}} + \Phi_j^{\mathrm{obs}}$. -/
noncomputable def backwardIterRemainder {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) : ℝ :=
  backwardFwdRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj +
    backwardObsRemainder Hj gPrev Q xPrev fPrev zj

/-- Definitional unfolding of `backwardIterRemainder`. -/
lemma backwardIterRemainder_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) :
    backwardIterRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj =
      backwardFwdRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj +
        backwardObsRemainder Hj gPrev Q xPrev fPrev zj := rfl

/-- Pointwise evaluation of `backwardIterRemainder`. -/
@[simp, grind =]
lemma backwardIterRemainder_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) :
    backwardIterRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj =
      backwardFwdRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj +
        backwardObsRemainder Hj gPrev Q xPrev fPrev zj := rfl

/-- Positive definiteness of `backwardIterCov` when `gPrevᵀ * gPrev`, `gCurrjᵀ * gCurrj`, and
`Qᵀ * Q` are positive definite. -/
theorem posDef_backwardIterCov {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurrj : (gCurrjᵀ * gCurrj).PosDef)
    (hQ : (Qᵀ * Q).PosDef) :
    (backwardIterCov Hj gPrev gCurrj Q).PosDef :=
  posDef_kalmanMeasUpdateCov_of_posDef 1
    (posDef_kalmanMeasUpdateCov_of_posDef Hj hgPrev hQ) hgCurrj

/-- Precision identity for the 3-leg backward covariance:
$\Sigma_j^{-1} = (G_{n-1}^\top G_{n-1})^{-1} + H_j^\top (Q^\top Q)^{-1} H_j +
(G_{n,j}^\top G_{n,j})^{-1}$. -/
theorem inv_backwardIterCov_eq {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurrj : (gCurrjᵀ * gCurrj).PosDef)
    (hQ : (Qᵀ * Q).PosDef) :
    (backwardIterCov Hj gPrev gCurrj Q)⁻¹ =
      (gPrevᵀ * gPrev)⁻¹ + Hjᵀ * (Qᵀ * Q)⁻¹ * Hj + (gCurrjᵀ * gCurrj)⁻¹ := by
  rw [backwardIterCov_def,
    inv_kalmanMeasUpdateCov_eq_precision 1
      (posDef_kalmanMeasUpdateCov_of_posDef Hj hgPrev hQ) hgCurrj,
    inv_kalmanMeasUpdateCov_eq_precision Hj hgPrev hQ,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Nonnegativity of `backwardIterRemainder` when `gPrevᵀ * gPrev` is positive semidefinite and
`gCurrjᵀ * gCurrj`, `Qᵀ * Q` are positive definite. -/
theorem backwardIterRemainder_nonneg {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosSemidef) (hgCurrj : (gCurrjᵀ * gCurrj).PosDef)
    (hQ : (Qᵀ * Q).PosDef) (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ) :
    0 ≤ backwardIterRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj := by
  rw [backwardIterRemainder_apply, backwardFwdRemainder_apply, backwardObsRemainder_apply]
  exact add_nonneg
    (kalmanRemainderQuadForm_nonneg 1
      (posSemidef_kalmanMeasUpdateCov Hj hgPrev hQ) hgCurrj _ _)
    (kalmanRemainderQuadForm_nonneg Hj hgPrev hQ _ _)

/-- **3-leg backward quadratic-form completion**: for positive-definite `gPrevᵀ * gPrev`,
`gCurrjᵀ * gCurrj`, and `Qᵀ * Q`, the sum of the prior leg, forward transition leg, and
linearized observation leg equals the posterior quadratic form at `backwardIterMean` with
covariance `backwardIterCov` plus `backwardIterRemainder`. -/
theorem backward_quadForm_threeTerm_completion {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurrj : (gCurrjᵀ * gCurrj).PosDef)
    (hQ : (Qᵀ * Q).PosDef) (xPrev xNext fPrev fCurrj y : Fin m → ℝ) (zj : Fin k → ℝ) :
    (1 / 2 : ℝ) * dotProduct (y - xPrev - fPrev) ((gPrevᵀ * gPrev)⁻¹ *ᵥ (y - xPrev - fPrev)) +
        (1 / 2 : ℝ) * dotProduct (xNext - y - fCurrj)
          ((gCurrjᵀ * gCurrj)⁻¹ *ᵥ (xNext - y - fCurrj)) +
        (1 / 2 : ℝ) * dotProduct (Hj *ᵥ y - zj) ((Qᵀ * Q)⁻¹ *ᵥ (Hj *ᵥ y - zj)) =
      (1 / 2 : ℝ) * dotProduct (y - backwardIterMean Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj)
          ((backwardIterCov Hj gPrev gCurrj Q)⁻¹ *ᵥ
            (y - backwardIterMean Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj)) +
        backwardIterRemainder Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj := by
  have hsub : y - xPrev - fPrev = y - (xPrev + fPrev) := by abel
  rw [hsub, backwardIterMean_def, backwardIterCov_def, backwardIterRemainder_def,
    backwardFwdRemainder_def, backwardObsRemainder_def]
  linarith [quadForm_threeTerm_bridge Hj hgPrev hgCurrj hQ (xPrev + fPrev) y xNext fCurrj zj]

private lemma exists_cholesky_lower_pos_diag_bwd {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) :
    ∃ L : Matrix (Fin m) (Fin m) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = S := by
  obtain ⟨B, hB_tri, hB_diag, hBB⟩ := hS.exists_isUpperTriangular_conjTranspose_mul_self_eq
  refine ⟨Bᵀ, fun i j hij ↦ hB_tri hij, hB_diag, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular Bᵀ (fun i j hij ↦ hB_tri hij)]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hB_diag i).ne')
  · simpa only [Matrix.transpose_transpose, Matrix.conjTranspose_eq_transpose_of_trivial] using hBB

/-- Existence of a positive-diagonal invertible lower-triangular Cholesky factor `L_j` of
`backwardIterCov Hj gPrev gCurrj Q`. -/
theorem exists_backwardIterCov_cholesky {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurrj : (gCurrjᵀ * gCurrj).PosDef)
    (hQ : (Qᵀ * Q).PosDef) :
    ∃ L : Matrix (Fin m) (Fin m) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧
        L * Lᵀ = backwardIterCov Hj gPrev gCurrj Q :=
  exists_cholesky_lower_pos_diag_bwd (posDef_backwardIterCov Hj hgPrev hgCurrj hQ)

/-- Cholesky solve for the backward iteration: if `L * Lᵀ = backwardIterCov ...` with `IsUnit L`
and `y = backwardIterMean ... + L *ᵥ ξ`, then
`(1/2) (y - m̄_j)ᵀ Σ_j⁻¹ (y - m̄_j) = (1/2) ξᵀ ξ`. -/
theorem backward_cholesky_solve {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (gPrev gCurrj : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev xNext fPrev fCurrj : Fin m → ℝ) (zj : Fin k → ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnit L)
    (hfac : L * Lᵀ = backwardIterCov Hj gPrev gCurrj Q) {y ξ : Fin m → ℝ}
    (hy : y = backwardIterMean Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj + L *ᵥ ξ) :
    (1 / 2 : ℝ) *
        dotProduct (y - backwardIterMean Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj)
          ((backwardIterCov Hj gPrev gCurrj Q)⁻¹ *ᵥ
            (y - backwardIterMean Hj gPrev gCurrj Q xPrev xNext fPrev fCurrj zj)) =
      (1 / 2 : ℝ) * dotProduct ξ ξ :=
  quadForm_factor_solve hL hfac hy

/-- Backward limit potential identity at a fixed point `X = m̄(X) + L *ᵥ ξ` with
`z = b - h X + H *ᵥ X`: `(1/2) ξᵀ ξ + Φ = backwardPotential ... X`. -/
theorem backward_fixedPoint_potential_eq {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    {gPrev : Matrix (Fin m) (Fin m) ℝ} (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurr : ∀ y, ((gCurr y)ᵀ * gCurr y).PosDef)
    (hQ : (Qᵀ * Q).PosDef) (xPrev xNext fPrev : Fin m → ℝ) (b : Fin k → ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {X ξ : Fin m → ℝ}
    (hL : IsUnit L) (hfac : L * Lᵀ = backwardIterCov H gPrev (gCurr X) Q)
    (hX : X = backwardIterMean H gPrev (gCurr X) Q xPrev xNext fPrev (fCurr X)
      (b - h X + H *ᵥ X) + L *ᵥ ξ) :
    (1 / 2 : ℝ) * dotProduct ξ ξ +
        backwardIterRemainder H gPrev (gCurr X) Q xPrev xNext fPrev (fCurr X)
          (b - h X + H *ᵥ X) =
      backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b X := by
  set z : Fin k → ℝ := b - h X + H *ᵥ X
  have hcomp := backward_quadForm_threeTerm_completion H hgPrev (hgCurr X) hQ
    xPrev xNext fPrev (fCurr X) X z
  have hsolve := backward_cholesky_solve H gPrev (gCurr X) Q xPrev xNext fPrev (fCurr X) z
    hL hfac hX
  rw [show H *ᵥ X - z = h X - b by dsimp [z]; abel] at hcomp
  rw [backwardPotential_apply, obsQuadraticForm_apply]
  linarith

/-- Backward limit unnormalized density factorization at a fixed point `X = m̄(X) + L *ᵥ ξ`:
`exp (-(1/2) ξᵀ ξ) * exp (-Φ) = backwardUnnormDensity ... X`. -/
theorem backward_fixedPoint_unnormDensity_eq {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) (fCurr : (Fin m → ℝ) → Fin m → ℝ)
    {gPrev : Matrix (Fin m) (Fin m) ℝ} (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ}
    (hgPrev : (gPrevᵀ * gPrev).PosDef) (hgCurr : ∀ y, ((gCurr y)ᵀ * gCurr y).PosDef)
    (hQ : (Qᵀ * Q).PosDef) (xPrev xNext fPrev : Fin m → ℝ) (b : Fin k → ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {X ξ : Fin m → ℝ}
    (hL : IsUnit L) (hfac : L * Lᵀ = backwardIterCov H gPrev (gCurr X) Q)
    (hX : X = backwardIterMean H gPrev (gCurr X) Q xPrev xNext fPrev (fCurr X)
      (b - h X + H *ᵥ X) + L *ᵥ ξ) :
    Real.exp (-(1 / 2 : ℝ) * dotProduct ξ ξ) *
        Real.exp (-backwardIterRemainder H gPrev (gCurr X) Q xPrev xNext fPrev (fCurr X)
          (b - h X + H *ᵥ X)) =
      backwardUnnormDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b X := by
  rw [← Real.exp_add, backwardUnnormDensity_apply]
  congr 1
  linarith [backward_fixedPoint_potential_eq h H fCurr gCurr hgPrev hgCurr hQ xPrev xNext
    fPrev b hL hfac hX]

/-- Self-normalized implicit importance-weighted ratio identity for backward sampling:
under the potential bridge `(1/2) ‖ξ‖^2 + Φ(ξ) = backwardPotential (ψ ξ)` on `s` with
`ψ '' s = Set.univ`, the ratio of `stdGaussian` expectations weighted by
`implicitWeight Φ (det ∘ ψ')` equals the expectation of `φ` under
`backwardPosteriorDensity`. -/
theorem backward_integral_pushforward_stdGaussian_ratio_eq {m k : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s)
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ψ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ)
    (hsurj : ψ '' s = Set.univ)
    {h : (Fin m → ℝ) → Fin k → ℝ} (xPrev xNext fPrev : Fin m → ℝ)
    (fCurr : (Fin m → ℝ) → Fin m → ℝ) (gPrev : Matrix (Fin m) (Fin m) ℝ)
    (gCurr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ =
      backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b (ψ ξ).ofLp)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    (∫ ξ in s, implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) /
        (∫ ξ in s, implicitWeight Φ (fun y ↦ (ψ' y).det) ξ
          ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) =
      ∫ x, backwardPosteriorDensity h xPrev xNext fPrev fCurr gPrev gCurr Q b x.ofLp * φ x
        ∂volume := by
  let V : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
    backwardPotential h xPrev xNext fPrev fCurr gPrev gCurr Q b x.ofLp
  have hΦV' : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (ψ ξ) := hΦV
  have hrat := integral_pushforward_stdGaussian_ratio_eq hs hψ hψ' hΦV' one_pos φ
  simp only [one_mul, hsurj, setIntegral_univ, V, ← backwardUnnormDensity_apply] at hrat
  rw [hrat, ← backwardNormConst_def, div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [backwardPosteriorDensity_apply, mul_assoc]

/-- Unbiased inverse-CDF resampling for `M` backward particles with weights
`W_i = exp(-Φ_i) * |J_i|`: the normalized weights form a probability distribution with
`1 ≤ ESS ≤ M`, and `M`-draw uniform resampling recovers the weighted empirical expectation. -/
theorem backward_resampling_unbiased {M : ℕ} [NeZero M] {E X : Type*} (Φ : E → ℝ) (J : E → ℝ)
    (ξ : Fin M → E) (hJ : ∃ i₀ : Fin M, J (ξ i₀) ≠ 0) (x : Fin M → X) (φ : X → ℝ) :
    let w := normalizeWeights (fun i ↦ implicitWeight Φ J (ξ i))
    IsProbDist w ∧ 1 ≤ effectiveSampleSize w ∧ effectiveSampleSize w ≤ M ∧
      ∫ θ : Fin M → ℝ, (M : ℝ)⁻¹ * ∑ k : Fin M, φ (x (resamplingIndex w (θ k)))
          ∂(Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) =
        ∑ i : Fin M, w i * φ (x i) := by
  have hres := integral_avg_resampling_implicitWeight_eq (M := M) (N := M)
    (NeZero.pos M) Φ J ξ one_pos hJ x φ
  simp only [one_mul] at hres
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

private def bwdWitnessLPrev : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 2

private def bwdWitnessLCurr : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 2

private def bwdWitnessLQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 1

private def bwdWitnessH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private lemma posDef_transpose_mul_self_fin_two (L : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : L 0 0 * L 1 1 - L 0 1 * L 1 0 ≠ 0) : ((Lᵀ)ᵀ * Lᵀ).PosDef := by
  have hunit : IsUnit L := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
  rw [Matrix.transpose_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self L (Matrix.vecMul_injective_of_isUnit hunit)

/-- **Non-vacuous coupled `Fin 2` backward-sampling witness**: there exist non-diagonal
positive-definite `gPrevᵀ * gPrev`, `gCurrjᵀ * gCurrj`, and `Qᵀ * Q`, a coupled observation matrix
`H` (`H 0 1 ≠ 0`), nonzero state/drift/observation vectors, and a lower-triangular positive-diagonal
Cholesky factor `L` of `Σ = backwardIterCov H gPrev gCurrj Q` such that `Σ` is positive definite
and non-diagonal (`Σ 0 1 ≠ 0`), `L * Lᵀ = Σ`, the 3-leg quadratic completion identity holds, the
Cholesky solve equates `(1/2) (y - m̄)ᵀ Σ⁻¹ (y - m̄)` to `(1/2) ξᵀ ξ`, the backward limit
potential identity holds, and `∫ backwardPosteriorDensity = 1`. -/
theorem exists_backwardSampling_coupled_fin_two_witness :
    ∃ (gPrev gCurrj Q H L : Matrix (Fin 2) (Fin 2) ℝ) (xPrev xNext fPrev fCurr b ξ y : Fin 2 → ℝ),
      (gPrevᵀ * gPrev).PosDef ∧ (gCurrjᵀ * gCurrj).PosDef ∧ (Qᵀ * Q).PosDef ∧
      (backwardIterCov H gPrev gCurrj Q).PosDef ∧
      (gPrevᵀ * gPrev) 0 1 ≠ 0 ∧ (gCurrjᵀ * gCurrj) 0 1 ≠ 0 ∧ (Qᵀ * Q) 0 1 ≠ 0 ∧
      H 0 1 ≠ 0 ∧ backwardIterCov H gPrev gCurrj Q 0 1 ≠ 0 ∧
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧
      L * Lᵀ = backwardIterCov H gPrev gCurrj Q ∧
      y = backwardIterMean H gPrev gCurrj Q xPrev xNext fPrev fCurr (b - H *ᵥ y + H *ᵥ y) +
        L *ᵥ ξ ∧
      (1 / 2 : ℝ) * dotProduct (y - xPrev - fPrev) ((gPrevᵀ * gPrev)⁻¹ *ᵥ (y - xPrev - fPrev)) +
          (1 / 2 : ℝ) * dotProduct (xNext - y - fCurr)
            ((gCurrjᵀ * gCurrj)⁻¹ *ᵥ (xNext - y - fCurr)) +
          (1 / 2 : ℝ) * dotProduct (H *ᵥ y - b) ((Qᵀ * Q)⁻¹ *ᵥ (H *ᵥ y - b)) =
        (1 / 2 : ℝ) * dotProduct (y - backwardIterMean H gPrev gCurrj Q xPrev xNext fPrev fCurr b)
            ((backwardIterCov H gPrev gCurrj Q)⁻¹ *ᵥ
              (y - backwardIterMean H gPrev gCurrj Q xPrev xNext fPrev fCurr b)) +
          backwardIterRemainder H gPrev gCurrj Q xPrev xNext fPrev fCurr b ∧
      (1 / 2 : ℝ) * dotProduct (y - backwardIterMean H gPrev gCurrj Q xPrev xNext fPrev fCurr b)
          ((backwardIterCov H gPrev gCurrj Q)⁻¹ *ᵥ
            (y - backwardIterMean H gPrev gCurrj Q xPrev xNext fPrev fCurr b)) =
        (1 / 2 : ℝ) * dotProduct ξ ξ ∧
      (1 / 2 : ℝ) * dotProduct ξ ξ +
          backwardIterRemainder H gPrev gCurrj Q xPrev xNext fPrev fCurr (b - (H *ᵥ y) + H *ᵥ y) =
        backwardPotential (fun x ↦ H *ᵥ x) xPrev xNext fPrev (fun _ ↦ fCurr) gPrev (fun _ ↦ gCurrj)
          Q b y ∧
      ∫ u : EuclideanSpace ℝ (Fin 2),
        backwardPosteriorDensity (fun x ↦ H *ᵥ x) xPrev xNext fPrev (fun _ ↦ fCurr) gPrev
          (fun _ ↦ gCurrj) Q b u.ofLp ∂volume = 1 := by
  let gPrev : Matrix (Fin 2) (Fin 2) ℝ := bwdWitnessLPrevᵀ
  let gCurrj : Matrix (Fin 2) (Fin 2) ℝ := bwdWitnessLCurrᵀ
  let Q : Matrix (Fin 2) (Fin 2) ℝ := bwdWitnessLQᵀ
  have hgPrev : (gPrevᵀ * gPrev).PosDef :=
    posDef_transpose_mul_self_fin_two bwdWitnessLPrev (by norm_num [bwdWitnessLPrev])
  have hgCurrj : (gCurrjᵀ * gCurrj).PosDef :=
    posDef_transpose_mul_self_fin_two bwdWitnessLCurr (by norm_num [bwdWitnessLCurr])
  have hQ : (Qᵀ * Q).PosDef :=
    posDef_transpose_mul_self_fin_two bwdWitnessLQ (by norm_num [bwdWitnessLQ])
  have hSig : (backwardIterCov bwdWitnessH gPrev gCurrj Q).PosDef :=
    posDef_backwardIterCov bwdWitnessH hgPrev hgCurrj hQ
  obtain ⟨L, hL_tri, hL_diag, hL_unit, hL_fac⟩ :=
    exists_backwardIterCov_cholesky bwdWitnessH hgPrev hgCurrj hQ
  have hG01 : (gPrevᵀ * gPrev) 0 1 ≠ 0 := by
    simp [gPrev, bwdWitnessLPrev, Matrix.mul_apply, Fin.sum_univ_two]
  have hC01 : (gCurrjᵀ * gCurrj) 0 1 ≠ 0 := by
    simp [gCurrj, bwdWitnessLCurr, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ01 : (Qᵀ * Q) 0 1 ≠ 0 := by
    simp [Q, bwdWitnessLQ, Matrix.mul_apply, Fin.sum_univ_two]
  have hSigInv01 : (backwardIterCov bwdWitnessH gPrev gCurrj Q)⁻¹ 0 1 ≠ 0 := by
    have hPinv : (gPrevᵀ * gPrev)⁻¹ = Matrix.of
        (fun | 0, 0 => (5 / 16 : ℝ) | 0, 1 => -1 / 8 | 1, 0 => -1 / 8 | 1, 1 => 1 / 4) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gPrev, bwdWitnessLPrev, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
        norm_num
    have hCinv : (gCurrjᵀ * gCurrj)⁻¹ = Matrix.of
        (fun | 0, 0 => (5 / 4 : ℝ) | 0, 1 => -1 / 4 | 1, 0 => -1 / 4 | 1, 1 => 1 / 4) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gCurrj, bwdWitnessLCurr, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
        norm_num
    have hQinv : (Qᵀ * Q)⁻¹ =
        Matrix.of (fun | 0, 0 => (1 / 2 : ℝ) | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, bwdWitnessLQ, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
        norm_num
    rw [inv_backwardIterCov_eq bwdWitnessH hgPrev hgCurrj hQ, hPinv, hCinv, hQinv]
    simp [bwdWitnessH, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hSig01 : backwardIterCov bwdWitnessH gPrev gCurrj Q 0 1 ≠ 0 := by
    intro h01
    have hmul := Matrix.mul_nonsing_inv (backwardIterCov bwdWitnessH gPrev gCurrj Q)
      ((Matrix.isUnit_iff_isUnit_det _).mp hSig.isUnit)
    have h11 : (backwardIterCov bwdWitnessH gPrev gCurrj Q *
        (backwardIterCov bwdWitnessH gPrev gCurrj Q)⁻¹) 0 1 = 0 := by rw [hmul]; simp
    have h00 : (backwardIterCov bwdWitnessH gPrev gCurrj Q) 0 0 ≠ 0 := hSig.diag_pos.ne'
    rw [Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, add_zero] at h11
    exact hSigInv01 (mul_eq_zero.mp h11 |>.resolve_left h00)
  let xPrev : Fin 2 → ℝ := ![1, -1]
  let xNext : Fin 2 → ℝ := ![2, 3]
  let fPrev : Fin 2 → ℝ := ![1 / 2, 1]
  let fCurr : Fin 2 → ℝ := ![-1, 1 / 2]
  let b : Fin 2 → ℝ := ![2, 1]
  let ξ : Fin 2 → ℝ := ![1, -1]
  let y : Fin 2 → ℝ :=
    backwardIterMean bwdWitnessH gPrev gCurrj Q xPrev xNext fPrev fCurr b + L *ᵥ ξ
  have hy_fix : y = backwardIterMean bwdWitnessH gPrev gCurrj Q xPrev xNext fPrev fCurr
      (b - bwdWitnessH *ᵥ y + bwdWitnessH *ᵥ y) + L *ᵥ ξ := by simp [y]
  have hy_lin :
      y = backwardIterMean bwdWitnessH gPrev gCurrj Q xPrev xNext fPrev fCurr b + L *ᵥ ξ := rfl
  have hh_meas : Measurable (fun x : Fin 2 → ℝ ↦ bwdWitnessH *ᵥ x) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  refine ⟨gPrev, gCurrj, Q, bwdWitnessH, L, xPrev, xNext, fPrev, fCurr, b, ξ, y,
    hgPrev, hgCurrj, hQ, hSig, hG01, hC01, hQ01, by simp [bwdWitnessH], hSig01,
    hL_tri, hL_diag, hL_unit, hL_fac, hy_fix, ?_, ?_, ?_, ?_⟩
  · simpa using backward_quadForm_threeTerm_completion bwdWitnessH hgPrev hgCurrj hQ
      xPrev xNext fPrev fCurr y b
  · exact backward_cholesky_solve bwdWitnessH gPrev gCurrj Q xPrev xNext fPrev fCurr b
      hL_unit hL_fac hy_lin
  · have hpot := backward_fixedPoint_potential_eq (fun x ↦ bwdWitnessH *ᵥ x) bwdWitnessH
      (fun _ ↦ fCurr) (fun _ ↦ gCurrj) hgPrev (fun _ ↦ hgCurrj) hQ xPrev xNext fPrev b
      hL_unit hL_fac hy_fix
    simpa only [sub_add_cancel] using hpot
  · exact integral_backwardPosteriorDensity_eq_one hh_meas measurable_const measurable_const
      xPrev xNext fPrev hgPrev (fun _ ↦ hgCurrj) hQ b

end CompletionCholeskyWeights

end Papers.arxiv_0910_3241
