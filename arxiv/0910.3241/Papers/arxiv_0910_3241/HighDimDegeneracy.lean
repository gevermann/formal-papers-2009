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
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# High-Dimensional Linear-Gaussian Degeneracy (Snyder et al. Benchmark)

Formalization of Section 6 ("Example 2") and Section 7 ("Conclusions") weight-variability remarks
of Chorin and Tu, *Interpolation and Iteration for Nonlinear Filters* (`arXiv:0910.3241v1`,
`CT2arxiv.tex`, lines 652–697):

1. **Snyder et al. isotropic benchmark and implicit-filter one-step collapse**: for prior
   $X^n = V^n \sim \mathcal{N}(0, I_m)$ and observation $b = X^n + W^n$ with $W^n \sim
   \mathcal{N}(0, I_m)$ ($\delta = 1$, $F = 0$, $G = I_m$, $H = I_m$, $Q = I_m$), the Kalman
   posterior covariance is $\Sigma = \frac{1}{2} I_m$, posterior mean is $\bar{m} = \frac{1}{2} b$,
   innovation covariance is $2 I_m$, and remainder quadratic form is $\Phi = \frac{1}{4}\|b\|^2$.
   The lower-triangular Cholesky factor $L = 2^{-1/2} I_m$ defines the affine implicit map
   $\psi(\xi) = \frac{1}{2} b + L \xi$, which pushes `stdGaussian` forward to the exact posterior
   in one step with constant strictly positive weights and optimal effective sample size
   $\mathrm{ESS} = M$ (zero weight variability, Section 7).
2. **Exact SIR moments and exponential high-dimensional collapse**: for sequential importance
   resampling (SIR) proposing from the prior `stdGaussian`, the unnormalized likelihood weight
   $w_{\mathrm{SIR}}(x) = \exp(-\frac{1}{2}\|x - b\|^2)$ has exact first and second moments
   $\mathbb{E}[w_{\mathrm{SIR}}] = 2^{-m/2} \exp(-\|b\|^2/4)$ and
   $\mathbb{E}[w_{\mathrm{SIR}}^2] = 3^{-m/2} \exp(-\|b\|^2/3)$, giving second-moment ratio
   $(4/3)^{m/2} \exp(\|b\|^2/6) \ge (4/3)^{m/2} \to \infty$ as $m \to \infty$ (exceeding $10^6$ at
   $m = 100$), and the maximum normalized particle weight is always at least $1/\mathrm{ESS}(w)$.

Scope note: the empirical 1000-run Monte Carlo simulation and histogram in Figure 4 are not
reproduced.

## Main declarations

- `Papers.«arxiv-0910.3241».snyderCholeskyFactor`,
  `Papers.«arxiv-0910.3241».isLowerTriangular_snyderCholeskyFactor`,
  `Papers.«arxiv-0910.3241».diag_pos_snyderCholeskyFactor`,
  `Papers.«arxiv-0910.3241».snyderCholeskyFactor_mul_transpose`,
  `Papers.«arxiv-0910.3241».det_snyderCholeskyFactor`,
  `Papers.«arxiv-0910.3241».isUnit_snyderCholeskyFactor`: Cholesky factor
  $2^{-1/2} I_m$ for the Snyder et al. posterior covariance.
- `Papers.«arxiv-0910.3241».kalmanInnovCov_snyder`,
  `Papers.«arxiv-0910.3241».kalmanMeasUpdateCov_snyder`,
  `Papers.«arxiv-0910.3241».inv_kalmanMeasUpdateCov_snyder`,
  `Papers.«arxiv-0910.3241».kalmanPosteriorMean_snyder`,
  `Papers.«arxiv-0910.3241».kalmanRemainderQuadForm_snyder`: closed-form Kalman parameters for
  Section 6.
- `Papers.«arxiv-0910.3241».snyderImplicitMap`,
  `Papers.«arxiv-0910.3241».quadForm_snyderImplicitMap`,
  `Papers.«arxiv-0910.3241».integral_snyderImplicitMap_stdGaussian_eq`,
  `Papers.«arxiv-0910.3241».map_snyderImplicitMap_stdGaussian`,
  `Papers.«arxiv-0910.3241».implicitWeight_snyder_eq`,
  `Papers.«arxiv-0910.3241».implicitWeight_snyder_pos`,
  `Papers.«arxiv-0910.3241».normalizeWeights_snyderImplicit`,
  `Papers.«arxiv-0910.3241».effectiveSampleSize_snyderImplicit`: one-step exact posterior
  pushforward and uniform
  weights ($\mathrm{ESS} = M$).
- `Papers.«arxiv-0910.3241».sirWeight`, `Papers.«arxiv-0910.3241».integrable_sirWeight`,
  `Papers.«arxiv-0910.3241».integrable_sirWeight_sq`,
  `Papers.«arxiv-0910.3241».integral_sirWeight_stdGaussian`,
  `Papers.«arxiv-0910.3241».integral_sirWeight_sq_stdGaussian`,
  `Papers.«arxiv-0910.3241».sirSecondMomentRatio_eq`,
  `Papers.«arxiv-0910.3241».le_sirSecondMomentRatio`,
  `Papers.«arxiv-0910.3241».tendsto_sirSecondMomentRatio`,
  `Papers.«arxiv-0910.3241».inv_effectiveSampleSize_le_sup'_weights`,
  `Papers.«arxiv-0910.3241».sirSecondMomentRatio_dim_hundred`: exact SIR moments, exponential
  degeneracy, maximum
  weight lower bound, and $m = 100$ regime.

## Source correspondence

- `CT2arxiv.tex` (`arXiv:0910.3241v1`):
  - Section 6, lines 654–663 (Snyder et al. isotropic linear-Gaussian model $X^n = V^n$,
    $b^n = X^n + W^n$): `snyderCholeskyFactor`, `snyderImplicitMap`, `sirWeight`.
  - Section 6, lines 664–667 (implicit filter one-step convergence and equal weights):
    `kalmanInnovCov_snyder`, `kalmanMeasUpdateCov_snyder`, `inv_kalmanMeasUpdateCov_snyder`,
    `kalmanPosteriorMean_snyder`, `kalmanRemainderQuadForm_snyder`, `quadForm_snyderImplicitMap`,
    `integral_snyderImplicitMap_stdGaussian_eq`, `map_snyderImplicitMap_stdGaussian`,
    `implicitWeight_snyder_eq`, `implicitWeight_snyder_pos`, `normalizeWeights_snyderImplicit`,
    `effectiveSampleSize_snyderImplicit`.
  - Section 6, lines 671–677 and Figure 4 caption (lines 679–682) (SIR weight unevenness,
    $100$-dimensional collapse, single particle hogging probability mass): `integrable_sirWeight`,
    `integrable_sirWeight_sq`, `integral_sirWeight_stdGaussian`,
    `integral_sirWeight_sq_stdGaussian`, `sirSecondMomentRatio_eq`, `le_sirSecondMomentRatio`,
    `tendsto_sirSecondMomentRatio`, `inv_effectiveSampleSize_le_sup'_weights`,
    `sirSecondMomentRatio_dim_hundred`.
  - Section 7, lines 690–691 (optimality remark on minimum weight variability):
    `effectiveSampleSize_snyderImplicit` ($\mathrm{ESS} = M$, achieving the simplex upper bound).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace

namespace Papers.arxiv_0910_3241

/-! ### 1. Snyder et al. isotropic benchmark and implicit-filter one-step collapse -/

section ImplicitBenchmark

/-- Lower-triangular Cholesky factor $L = 2^{-1/2} I_m$ for the isotropic posterior covariance
$\Sigma = \frac{1}{2} I_m$ in the Snyder et al. benchmark. -/
noncomputable def snyderCholeskyFactor (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional unfolding of `snyderCholeskyFactor m`. -/
lemma snyderCholeskyFactor_def (m : ℕ) :
    snyderCholeskyFactor m = (Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := rfl

/-- Entry `(i, j)` of `snyderCholeskyFactor m`. -/
@[simp, grind =]
lemma snyderCholeskyFactor_apply (m : ℕ) (i j : Fin m) :
    snyderCholeskyFactor m i j = ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) i j := rfl

/-- `snyderCholeskyFactor m` is lower triangular. -/
theorem isLowerTriangular_snyderCholeskyFactor (m : ℕ) :
    (snyderCholeskyFactor m).IsLowerTriangular := fun i j hij ↦ by
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  simp [snyderCholeskyFactor_apply, hlt.ne]

/-- Every diagonal entry of `snyderCholeskyFactor m` is strictly positive. -/
theorem diag_pos_snyderCholeskyFactor (m : ℕ) (i : Fin m) :
    0 < snyderCholeskyFactor m i i := by
  simp only [snyderCholeskyFactor_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]
  positivity

/-- Factorization $L L^\top = \frac{1}{2} I_m$ for `snyderCholeskyFactor m`. -/
theorem snyderCholeskyFactor_mul_transpose (m : ℕ) :
    snyderCholeskyFactor m * (snyderCholeskyFactor m)ᵀ =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [snyderCholeskyFactor_def, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]

/-- Determinant formula $\det(2^{-1/2} I_m) = 2^{-m/2}$ for `snyderCholeskyFactor m`. -/
theorem det_snyderCholeskyFactor (m : ℕ) :
    (snyderCholeskyFactor m).det = (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  rw [snyderCholeskyFactor_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
    Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- `snyderCholeskyFactor m` is invertible for every dimension $m$. -/
theorem isUnit_snyderCholeskyFactor (m : ℕ) : IsUnit (snyderCholeskyFactor m) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_snyderCholeskyFactor]
  exact isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'

/-- Innovation covariance $H P H^\top + R = 2 I_m$ for the Snyder et al. benchmark ($H = P = R =
I_m$). -/
theorem kalmanInnovCov_snyder (m : ℕ) :
    kalmanInnovCov (1 : Matrix (Fin m) (Fin m) ℝ) 1 1 =
      (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [kalmanInnovCov_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, two_smul]

private lemma inv_two_smul_one (m : ℕ) :
    ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = (2 : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ (by norm_num),
    one_smul]

private lemma kalmanFilterGain_snyder (m : ℕ) :
    kalmanFilterGain (1 : Matrix (Fin m) (Fin m) ℝ) 1 1 =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, kalmanInnovCov_snyder, inv_two_smul_one,
    Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul]

/-- Posterior covariance $\Sigma = \mathcal{U}(I_m, I_m, I_m) = \frac{1}{2} I_m$ for the Snyder
et al. benchmark. -/
theorem kalmanMeasUpdateCov_snyder (m : ℕ) :
    kalmanMeasUpdateCov (1 : Matrix (Fin m) (Fin m) ℝ) 1 1 =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [kalmanMeasUpdateCov_def, kalmanFilterGain_snyder, Matrix.mul_one, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- Inverse posterior covariance $\Sigma^{-1} = 2 I_m$ for the Snyder et al. benchmark. -/
theorem inv_kalmanMeasUpdateCov_snyder (m : ℕ) :
    (kalmanMeasUpdateCov (1 : Matrix (Fin m) (Fin m) ℝ) 1 1)⁻¹ =
      (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [kalmanMeasUpdateCov_snyder]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ (by norm_num),
    one_smul]

/-- Posterior mean $\bar{m} = \frac{1}{2} b$ for the Snyder et al. benchmark with prior mean $0$
and observation $b$. -/
theorem kalmanPosteriorMean_snyder {m : ℕ} (b : Fin m → ℝ) :
    kalmanPosteriorMean (1 : Matrix (Fin m) (Fin m) ℝ) 1 1 0 b = (2 : ℝ)⁻¹ • b := by
  rw [kalmanPosteriorMean_def, kalmanMeasUpdateCov_snyder, inv_one, Matrix.mulVec_zero,
    zero_add, Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Remainder quadratic form $\Phi = \frac{1}{4} b^\top b$ for the Snyder et al. benchmark with
prior mean $0$ and observation $b$. -/
theorem kalmanRemainderQuadForm_snyder {m : ℕ} (b : Fin m → ℝ) :
    kalmanRemainderQuadForm (1 : Matrix (Fin m) (Fin m) ℝ) 1 1 0 b =
      (4 : ℝ)⁻¹ * dotProduct b b := by
  rw [kalmanRemainderQuadForm_apply, kalmanInnovCov_snyder, inv_two_smul_one, Matrix.one_mulVec,
    sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Affine implicit sampling map $\psi(\xi) = \frac{1}{2} b + 2^{-1/2} \xi$ solving the Snyder
et al. linear-Gaussian benchmark in one step. -/
noncomputable def snyderImplicitMap {m : ℕ} (b : Fin m → ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 ((2 : ℝ)⁻¹ • b) + (snyderCholeskyFactor m).toEuclideanLin ξ

/-- Definitional unfolding of `snyderImplicitMap b`. -/
lemma snyderImplicitMap_def {m : ℕ} (b : Fin m → ℝ) : snyderImplicitMap b =
    fun ξ ↦ WithLp.toLp 2 ((2 : ℝ)⁻¹ • b) + (snyderCholeskyFactor m).toEuclideanLin ξ := rfl

/-- Pointwise evaluation of `snyderImplicitMap b ξ`. -/
@[simp, grind =]
lemma snyderImplicitMap_apply {m : ℕ} (b : Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    snyderImplicitMap b ξ =
      WithLp.toLp 2 ((2 : ℝ)⁻¹ • b) + (snyderCholeskyFactor m).toEuclideanLin ξ := rfl

/-- Exact quadratic-form completion for `snyderImplicitMap`: the standard-Gaussian kinetic term
plus $\Phi = \frac{1}{4}\|b\|^2$ equals the prior-plus-likelihood quadratic potential at
$\psi(\xi)$. -/
theorem quadForm_snyderImplicitMap {m : ℕ} (b : Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + (4 : ℝ)⁻¹ * dotProduct b b =
      (1 / 2 : ℝ) * dotProduct (snyderImplicitMap b ξ).ofLp (snyderImplicitMap b ξ).ofLp +
        (1 / 2 : ℝ) * dotProduct ((snyderImplicitMap b ξ).ofLp - b)
          ((snyderImplicitMap b ξ).ofLp - b) := by
  have hcomp := quadForm_add_meas_eq_posterior_add_remainder (1 : Matrix (Fin m) (Fin m) ℝ)
    Matrix.PosDef.one Matrix.PosDef.one 0 (snyderImplicitMap b ξ).ofLp b
  rw [inv_one, Matrix.one_mulVec, sub_zero, Matrix.one_mulVec, Matrix.one_mulVec,
    kalmanPosteriorMean_snyder, kalmanMeasUpdateCov_snyder,
    kalmanRemainderQuadForm_snyder] at hcomp
  have hx : (snyderImplicitMap b ξ).ofLp =
      (2 : ℝ)⁻¹ • b + snyderCholeskyFactor m *ᵥ ξ.ofLp := by
    simp only [snyderImplicitMap_apply, ofLp_add, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  have hfac := quadForm_factor_solve (isUnit_snyderCholeskyFactor m)
    (snyderCholeskyFactor_mul_transpose m) hx
  have hnorm : (1 / 2 : ℝ) * ‖ξ‖ ^ 2 = (1 / 2 : ℝ) * dotProduct ξ.ofLp ξ.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  rw [hnorm, ← hfac, ← hcomp]

/-- Change-of-variables pushforward for `snyderImplicitMap`: integrating any observable $\varphi$
against the constant implicit weight under `stdGaussian` recovers the exact unnormalized posterior
integral with potential $\frac{1}{2}\|x\|^2 + \frac{1}{2}\|x - b\|^2$. -/
theorem integral_snyderImplicitMap_stdGaussian_eq {m : ℕ} (b : Fin m → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ ξ, implicitExactWeight m (fun _ ↦ (4 : ℝ)⁻¹ * dotProduct b b)
          (fun _ ↦ (snyderCholeskyFactor m).det) ξ * φ (snyderImplicitMap b ξ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ x, Real.exp (-((1 / 2 : ℝ) * dotProduct x.ofLp x.ofLp +
          (1 / 2 : ℝ) * dotProduct (x.ofLp - b) (x.ofLp - b))) * φ x ∂volume := by
  have hbridge := integral_affine_stdGaussian_eq (WithLp.toLp 2 ((2 : ℝ)⁻¹ • b))
    (isUnit_snyderCholeskyFactor m) (snyderCholeskyFactor_mul_transpose m)
    (fun _ ↦ (4 : ℝ)⁻¹ * dotProduct b b) φ
  have hpot : ∀ x : EuclideanSpace ℝ (Fin m),
      (1 / 2 : ℝ) * dotProduct (x.ofLp - (WithLp.toLp 2 ((2 : ℝ)⁻¹ • b)).ofLp)
          (((2 : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ
            (x.ofLp - (WithLp.toLp 2 ((2 : ℝ)⁻¹ • b)).ofLp)) +
        (4 : ℝ)⁻¹ * dotProduct b b =
      (1 / 2 : ℝ) * dotProduct x.ofLp x.ofLp +
        (1 / 2 : ℝ) * dotProduct (x.ofLp - b) (x.ofLp - b) := by
    intro x
    have hcomp := quadForm_add_meas_eq_posterior_add_remainder (1 : Matrix (Fin m) (Fin m) ℝ)
      Matrix.PosDef.one Matrix.PosDef.one 0 x.ofLp b
    rw [inv_one, Matrix.one_mulVec, sub_zero, Matrix.one_mulVec, Matrix.one_mulVec,
      kalmanPosteriorMean_snyder, kalmanMeasUpdateCov_snyder,
      kalmanRemainderQuadForm_snyder] at hcomp
    rw [ofLp_toLp, ← hcomp]
  simpa only [snyderImplicitMap_def, hpot] using hbridge

/-- Pushing `stdGaussian` forward along `snyderImplicitMap b` produces the exact Gaussian posterior
$\mathcal{N}(\frac{1}{2} b, \frac{1}{2} I_m)$ in one step. -/
theorem map_snyderImplicitMap_stdGaussian {m : ℕ} (b : Fin m → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).map (snyderImplicitMap b) =
      multivariateGaussian (WithLp.toLp 2 ((2 : ℝ)⁻¹ • b))
        ((2 : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin m)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ) := by
    simp [multivariateGaussian]
  rw [hstd]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one (snyderCholeskyFactor m)
    (WithLp.toLp 2 ((2 : ℝ)⁻¹ • b))
  have hfn : (fun x : EuclideanSpace ℝ (Fin m) ↦
      (snyderCholeskyFactor m).toEuclideanLin x + WithLp.toLp 2 ((2 : ℝ)⁻¹ • b)) =
      snyderImplicitMap b := by
    funext x
    rw [snyderImplicitMap_apply, add_comm]
  rw [hfn, LinearMap.map_zero, zero_add, Matrix.mul_one, snyderCholeskyFactor_mul_transpose] at hmap
  exact hmap

/-- Closed form for the unnormalized implicit weight on the Snyder et al. benchmark: it equals the
strictly positive constant $\exp(-\frac{1}{4} b^\top b)\,2^{-m/2}$, independent of $\xi$. -/
theorem implicitWeight_snyder_eq {m : ℕ} (b : Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    implicitWeight (fun _ ↦ (4 : ℝ)⁻¹ * dotProduct b b)
        (fun _ ↦ (snyderCholeskyFactor m).det) ξ =
      Real.exp (-((4 : ℝ)⁻¹ * dotProduct b b)) * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  rw [implicitWeight_apply, det_snyderCholeskyFactor,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]

/-- Strict positivity of `implicitWeight` on the Snyder et al. benchmark. -/
theorem implicitWeight_snyder_pos {m : ℕ} (b : Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    0 < implicitWeight (fun _ ↦ (4 : ℝ)⁻¹ * dotProduct b b)
      (fun _ ↦ (snyderCholeskyFactor m).det) ξ := by
  rw [implicitWeight_snyder_eq]
  positivity

/-- For any dimension $m$, observation $b$, and ensemble of $M$ particles
$\xi_0, \dots, \xi_{M-1}$, the normalized implicit weights on the Snyder et al. benchmark equal
the uniform weights $1 / M$. -/
theorem normalizeWeights_snyderImplicit {m M : ℕ} (b : Fin m → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin m)) :
    normalizeWeights (fun i ↦ implicitWeight (fun _ ↦ (4 : ℝ)⁻¹ * dotProduct b b)
      (fun _ ↦ (snyderCholeskyFactor m).det) (ξ i)) = fun _ ↦ (M : ℝ)⁻¹ := by
  ext i
  have hconst : ∀ j : Fin M,
      implicitWeight (fun _ ↦ (4 : ℝ)⁻¹ * dotProduct b b)
        (fun _ ↦ (snyderCholeskyFactor m).det) (ξ j) =
      Real.exp (-((4 : ℝ)⁻¹ * dotProduct b b)) * (2 : ℝ) ^ (-(m : ℝ) / 2) :=
    fun j ↦ implicitWeight_snyder_eq b (ξ j)
  have hcpos : 0 < Real.exp (-((4 : ℝ)⁻¹ * dotProduct b b)) * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    positivity
  rw [normalizeWeights_apply]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_mul_cancel_right₀ hcpos.ne']

/-- For every dimension $m$, observation $b$, and $M \ge 1$ particles, the implicit filter on the
Snyder et al. benchmark achieves the maximal effective sample size $\mathrm{ESS} = M$ (zero weight
variability). -/
theorem effectiveSampleSize_snyderImplicit {m M : ℕ} [NeZero M] (b : Fin m → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin m)) :
    effectiveSampleSize (normalizeWeights (fun i ↦ implicitWeight
      (fun _ ↦ (4 : ℝ)⁻¹ * dotProduct b b) (fun _ ↦ (snyderCholeskyFactor m).det) (ξ i))) =
      (M : ℝ) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [normalizeWeights_snyderImplicit, effectiveSampleSize_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
    show (M : ℝ) * ((M : ℝ) ^ 2)⁻¹ = (M : ℝ)⁻¹ by field_simp [hMne], inv_inv]

end ImplicitBenchmark

/-! ### 2. Exact SIR moments and exponential high-dimensional degeneracy -/

section SIRDegeneracy

/-- Unnormalized SIR likelihood weight $\exp(-\frac{1}{2}\|x - b\|^2)$ for observing $b = x + W$
with unit-covariance Gaussian observation noise. -/
noncomputable def sirWeight {m : ℕ} (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (- (1 / 2 : ℝ) * dotProduct (x.ofLp - b) (x.ofLp - b))

/-- Definitional unfolding of `sirWeight b`. -/
lemma sirWeight_def {m : ℕ} (b : Fin m → ℝ) :
    sirWeight b = fun x ↦ Real.exp (- (1 / 2 : ℝ) * dotProduct (x.ofLp - b) (x.ofLp - b)) := rfl

/-- Pointwise evaluation of `sirWeight b x`. -/
@[simp, grind =]
lemma sirWeight_apply {m : ℕ} (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    sirWeight b x = Real.exp (- (1 / 2 : ℝ) * dotProduct (x.ofLp - b) (x.ofLp - b)) := rfl

private lemma dotProduct_sub_eq_sum_sq {m : ℕ} (u b : Fin m → ℝ) :
    dotProduct (u - b) (u - b) = ∑ i : Fin m, (u i - b i) ^ 2 := by
  simp only [dotProduct, Pi.sub_apply, sq]

private lemma sirWeight_pos {m : ℕ} (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    0 < sirWeight b x := Real.exp_pos _

private lemma sirWeight_le_one {m : ℕ} (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    sirWeight b x ≤ 1 := by
  rw [sirWeight_apply, Real.exp_le_one_iff, dotProduct_sub_eq_sum_sq]
  have hsum : 0 ≤ ∑ i : Fin m, (x.ofLp i - b i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

@[fun_prop]
private lemma measurable_sirWeight {m : ℕ} (b : Fin m → ℝ) : Measurable (sirWeight b) := by
  unfold sirWeight
  simp only [dotProduct_sub_eq_sum_sq]
  fun_prop

/-- Integrability of `sirWeight b` under `stdGaussian (EuclideanSpace ℝ (Fin m))`. -/
theorem integrable_sirWeight {m : ℕ} (b : Fin m → ℝ) :
    Integrable (sirWeight b) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  refine Integrable.of_bound (measurable_sirWeight b).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sirWeight_pos b x).le]
  exact sirWeight_le_one b x

/-- Integrability of `(sirWeight b ·) ^ 2` under `stdGaussian (EuclideanSpace ℝ (Fin m))`. -/
theorem integrable_sirWeight_sq {m : ℕ} (b : Fin m → ℝ) :
    Integrable (fun x ↦ (sirWeight b x) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  refine Integrable.of_bound ((measurable_sirWeight b).pow_const 2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ (sirWeight b x) ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  exact pow_le_one₀ (sirWeight_pos b x).le (sirWeight_le_one b x)

private lemma integral_exp_mul_dotProduct_sub_stdGaussian {m : ℕ} (b : Fin m → ℝ)
    {t : ℝ} (ht : t < 2⁻¹) :
    ∫ x, Real.exp (t * dotProduct (x.ofLp - b) (x.ofLp - b))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      (1 - 2 * t) ^ (-(m : ℝ) / 2) * Real.exp (dotProduct b b * t / (1 - 2 * t)) := by
  have hbpos : 0 < 1 - 2 * t := by linarith
  have hmeas_exp : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (t * dotProduct (x.ofLp - b) (x.ofLp - b))) := by
    simp only [dotProduct_sub_eq_sum_sq]
    fun_prop
  rw [← map_pi_eq_stdGaussian,
    integral_map (Measurable.aemeasurable (by fun_prop)) hmeas_exp.aestronglyMeasurable]
  have hprod : (fun u : Fin m → ℝ ↦ Real.exp (t * dotProduct ((WithLp.toLp 2 u).ofLp - b)
      ((WithLp.toLp 2 u).ofLp - b))) = fun u ↦ ∏ i : Fin m, Real.exp (t * (u i - b i) ^ 2) := by
    funext u
    rw [ofLp_toLp, dotProduct_sub_eq_sum_sq, Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  have hprod_int := integral_fintype_prod_eq_prod (f := fun (i : Fin m) (y : ℝ) ↦
    Real.exp (t * (y - b i) ^ 2)) (μ := fun _ : Fin m ↦ gaussianReal 0 1)
  rw [hprod_int]
  have hcoord : ∀ i : Fin m,
      ∫ y : ℝ, Real.exp (t * (y - b i) ^ 2) ∂gaussianReal 0 1 =
        (1 - 2 * t) ^ (-1 / 2 : ℝ) * Real.exp ((-b i) ^ 2 * t / (1 - 2 * t)) := by
    intro i
    have hlaw : (gaussianReal (0 : ℝ) 1).map (fun y : ℝ ↦ y - b i) = gaussianReal (-b i) 1 := by
      have h := gaussianReal_map_const_add (μ := (0 : ℝ)) (v := (1 : NNReal)) (-b i)
      simpa [sub_eq_add_neg, add_comm, zero_add] using h
    have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one (-b i) ht
    rw [mgf, ← hlaw, integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))] at hmgf
    exact hmgf
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hpow : ((1 - 2 * t) ^ (-1 / 2 : ℝ)) ^ m = (1 - 2 * t) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]
    congr 1
    ring
  have hsum : (∑ i : Fin m, (-b i) ^ 2 * t / (1 - 2 * t)) = dotProduct b b * t / (1 - 2 * t) := by
    simp only [dotProduct, sq, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpow, hsum]

/-- Exact first moment of the SIR importance weight under `stdGaussian`:
$\mathbb{E}[w_{\mathrm{SIR}}(b, X)] = 2^{-m/2} \exp(-\|b\|^2 / 4)$. -/
theorem integral_sirWeight_stdGaussian {m : ℕ} (b : Fin m → ℝ) :
    ∫ x, sirWeight b x ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      (2 : ℝ) ^ (-(m : ℝ) / 2) * Real.exp (-dotProduct b b / 4) := by
  have h := integral_exp_mul_dotProduct_sub_stdGaussian b (t := -(1 / 2 : ℝ)) (by norm_num)
  have hfn : sirWeight b = fun x ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct (x.ofLp - b)
      (x.ofLp - b)) := by
    funext x
    rw [sirWeight_apply]
  rw [hfn, h, show (1 : ℝ) - 2 * -(1 / 2 : ℝ) = 2 by norm_num,
    show dotProduct b b * -(1 / 2 : ℝ) / 2 = -dotProduct b b / 4 by ring]

/-- Exact second moment of the SIR importance weight under `stdGaussian`:
$\mathbb{E}[w_{\mathrm{SIR}}(b, X)^2] = 3^{-m/2} \exp(-\|b\|^2 / 3)$. -/
theorem integral_sirWeight_sq_stdGaussian {m : ℕ} (b : Fin m → ℝ) :
    ∫ x, (sirWeight b x) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      (3 : ℝ) ^ (-(m : ℝ) / 2) * Real.exp (-dotProduct b b / 3) := by
  have h := integral_exp_mul_dotProduct_sub_stdGaussian b (t := (-1 : ℝ)) (by norm_num)
  have hfn : (fun x ↦ (sirWeight b x) ^ 2) =
      fun x ↦ Real.exp ((-1 : ℝ) * dotProduct (x.ofLp - b) (x.ofLp - b)) := by
    funext x
    rw [sirWeight_apply, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hfn, h, show (1 : ℝ) - 2 * (-1 : ℝ) = 3 by norm_num,
    show dotProduct b b * (-1 : ℝ) / 3 = -dotProduct b b / 3 by ring]

/-- **Exact SIR second-moment ratio**:
$\mathbb{E}[w_{\mathrm{SIR}}^2] / (\mathbb{E}[w_{\mathrm{SIR}}])^2 =
(4/3)^{m/2} \exp(\|b\|^2 / 6)$, whereas the implicit filter achieves ratio $1$. -/
theorem sirSecondMomentRatio_eq {m : ℕ} (b : Fin m → ℝ) :
    (∫ x, (sirWeight b x) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) /
        (∫ x, sirWeight b x ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) ^ 2 =
      (4 / 3 : ℝ) ^ ((m : ℝ) / 2) * Real.exp (dotProduct b b / 6) := by
  rw [integral_sirWeight_sq_stdGaussian, integral_sirWeight_stdGaussian, mul_pow]
  have hpow2 : ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = (4 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(m : ℝ) / 2) * ((2 : ℕ) : ℝ) = 2 * (-(m : ℝ) / 2) by push_cast; ring,
      Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hexp2 : (Real.exp (-dotProduct b b / 4)) ^ 2 = Real.exp (-dotProduct b b / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hbase : (3 : ℝ) ^ (-(m : ℝ) / 2) / (4 : ℝ) ^ (-(m : ℝ) / 2) =
      (4 / 3 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num), div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv,
      ← Real.div_rpow (by norm_num) (by norm_num)]
  have hexpratio : Real.exp (-dotProduct b b / 3) / Real.exp (-dotProduct b b / 2) =
      Real.exp (dotProduct b b / 6) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hpow2, hexp2, mul_div_mul_comm, hbase, hexpratio]

/-- Uniform exponential lower bound on the SIR second-moment ratio:
$(4/3)^{m/2} \le \mathbb{E}[w_{\mathrm{SIR}}^2] / (\mathbb{E}[w_{\mathrm{SIR}}])^2$ for every
observation vector $b \in \mathbb{R}^m$. -/
theorem le_sirSecondMomentRatio {m : ℕ} (b : Fin m → ℝ) :
    (4 / 3 : ℝ) ^ ((m : ℝ) / 2) ≤
      (∫ x, (sirWeight b x) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) /
        (∫ x, sirWeight b x ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) ^ 2 := by
  rw [sirSecondMomentRatio_eq]
  have hbb : 0 ≤ dotProduct b b := by
    simpa only [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i)
  have hexp : 1 ≤ Real.exp (dotProduct b b / 6) := by
    rw [Real.one_le_exp_iff]
    linarith
  exact le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _) hexp

/-- Exponential high-dimensional divergence of SIR: for any sequence of observations
$b_m \in \mathbb{R}^m$, the SIR second-moment ratio diverges to $+\infty$ as $m \to \infty$. -/
theorem tendsto_sirSecondMomentRatio (b : (m : ℕ) → Fin m → ℝ) :
    Filter.Tendsto (fun m : ℕ ↦
        (∫ x, (sirWeight (b m) x) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) /
          (∫ x, sirWeight (b m) x ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) ^ 2)
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun m ↦ le_sirSecondMomentRatio (b m)) ?_
  have hsqrt : ∀ m : ℕ, (4 / 3 : ℝ) ^ ((m : ℝ) / 2) = (Real.sqrt (4 / 3)) ^ m := by
    intro m
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  simp_rw [hsqrt]
  refine tendsto_pow_atTop_atTop_of_one_lt ?_
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- For any $M \ge 1$ particles with probability weights $w$, the maximum normalized weight is at
least $1 / \mathrm{ESS}(w)$, linking effective sample size collapse directly to a single particle
dominating the probability mass. -/
theorem inv_effectiveSampleSize_le_sup'_weights {M : ℕ} [NeZero M] {w : Fin M → ℝ}
    (hw : IsProbDist w) :
    1 / effectiveSampleSize w ≤ Finset.univ.sup' Finset.univ_nonempty w := by
  rw [one_div, effectiveSampleSize_apply, inv_inv]
  calc
    ∑ i : Fin M, w i ^ 2 = ∑ i : Fin M, w i * w i := by simp_rw [sq]
    _ ≤ ∑ i : Fin M, (Finset.univ.sup' Finset.univ_nonempty w) * w i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ i)) (hw.nonneg i)
    _ = Finset.univ.sup' Finset.univ_nonempty w := by
      rw [← Finset.mul_sum, hw.sum_eq_one, mul_one]

/-- Explicit $m = 100$ regime (Figure 4 of Chorin–Tu): $(4/3)^{50} > 10^6$, so for every
observation $b \in \mathbb{R}^{100}$, the SIR second-moment ratio exceeds $10^6$. -/
theorem sirSecondMomentRatio_dim_hundred (b : Fin 100 → ℝ) :
    (10 ^ 6 : ℝ) < (4 / 3 : ℝ) ^ (50 : ℝ) ∧
      (4 / 3 : ℝ) ^ (50 : ℝ) ≤
        (∫ x, (sirWeight b x) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 100)))) /
          (∫ x, sirWeight b x ∂(stdGaussian (EuclideanSpace ℝ (Fin 100)))) ^ 2 := by
  have h50 : (10 ^ 6 : ℝ) < (4 / 3 : ℝ) ^ (50 : ℝ) := by
    rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hle := le_sirSecondMomentRatio b
  rw [show ((100 : ℕ) : ℝ) / 2 = (50 : ℝ) by norm_num] at hle
  exact ⟨h50, hle⟩

end SIRDegeneracy

end Papers.arxiv_0910_3241
