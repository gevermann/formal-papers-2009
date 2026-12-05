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
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
public import TauCeti.Analysis.Matrix.LDL
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Forward Step of the Implicit Particle Filter

Formalization of Sections 1–2 of Chorin and Tu, *Interpolation and Iteration for Nonlinear Filters*
(`arXiv:0910.3241v1`): SDE discretization and observation Gaussian laws, posterior density
normalization, 1D argument matching and obstruction, Taylor linearization with quadratic completion
and Cholesky solve, limit identities, Bayes rule, Jacobian, importance weights and resampling,
diagonal sparsity, linear Kalman collapse, and a coupled `Fin 2` witness.

## Main declarations

- `Papers.«arxiv-0910.3241».eulerFilterStep`, `Papers.«arxiv-0910.3241».obsModel`,
  `Papers.«arxiv-0910.3241».hasLaw_eulerFilterStep`,
  `Papers.«arxiv-0910.3241».hasLaw_obsModel`, `Papers.«arxiv-0910.3241».priorQuadForm`,
  `Papers.«arxiv-0910.3241».forwardPotential`,
  `Papers.«arxiv-0910.3241».forwardUnnormDensity`, `Papers.«arxiv-0910.3241».forwardNormConst`,
  `Papers.«arxiv-0910.3241».forwardPosteriorDensity`,
  `Papers.«arxiv-0910.3241».integrable_forwardUnnormDensity`,
  `Papers.«arxiv-0910.3241».integral_forwardPosteriorDensity_eq_one`.
- `Papers.«arxiv-0910.3241».argumentMatching_1d_eq`,
  `Papers.«arxiv-0910.3241».no_args_solution_at_zero_of_ne`,
  `Papers.«arxiv-0910.3241».taylorLinearizedObs`, `Papers.«arxiv-0910.3241».linearizedObsShift`,
  `Papers.«arxiv-0910.3241».iterPosteriorCov`,
  `Papers.«arxiv-0910.3241».iterPosteriorMean`, `Papers.«arxiv-0910.3241».iterInnovCov`,
  `Papers.«arxiv-0910.3241».iterRemainder`,
  `Papers.«arxiv-0910.3241».iter_quadForm_completion`,
  `Papers.«arxiv-0910.3241».exists_cholesky_lower_pos_diag`,
  `Papers.«arxiv-0910.3241».iter_cholesky_solve`,
  `Papers.«arxiv-0910.3241».fixedPoint_potential_eq`,
  `Papers.«arxiv-0910.3241».bayes_gaussian_product_eq`,
  `Papers.«arxiv-0910.3241».implicit_det_fderiv_eq`,
  `Papers.«arxiv-0910.3241».forward_integral_pushforward_stdGaussian_ratio_eq`,
  `Papers.«arxiv-0910.3241».forward_resampling_unbiased`,
  `Papers.«arxiv-0910.3241».iterPosteriorCov_diagonal`,
  `Papers.«arxiv-0910.3241».linearObs_kalman_coincidence`,
  `Papers.«arxiv-0910.3241».exists_forwardStep_coupled_fin_two_witness`.

## Source correspondence (`CT2arxiv.tex`, `arXiv:0910.3241v1`)

- Eqs. (1), (3): `eulerFilterStep`, `eulerFilterStep_diagonal_apply`,
  `diagonal_mul_transpose_eq`, `posDef_transpose_mul_self_of_isUnit`,
  `posDef_transpose_mul_self_diagonal`, `isUnit_sqrt_smul`, `hasLaw_eulerFilterStep`,
  `hasLaw_eulerFilterStep_diagonal`, `hasLaw_eulerFilterStep_of_isStandardBrownianVec`.
- Eq. (2): `obsModel`, `hasLaw_obsModel`.
- Eq. (4): `priorQuadForm`, `forwardPotential`, `forwardUnnormDensity`, `forwardNormConst`,
  `forwardPosteriorDensity`, `priorQuadForm_nonneg`, `forwardPotential_nonneg`,
  `forwardUnnormDensity_pos`, `forwardUnnormDensity_le_exp_neg_priorQuadForm`,
  `integrable_exp_neg_priorQuadForm`, `integrable_forwardUnnormDensity`, `forwardNormConst_pos`,
  `forwardPosteriorDensity_pos`, `integral_forwardPosteriorDensity_eq_one`.
- Eq. (5): `argumentMatching_1d_eq`, `gaussianReal_map_sqrt_mul`,
  `gaussianPDFReal_argumentMatching_1d`, `forwardPotential_eq_zero_impossible_of_pos_bound`,
  `forwardPotential_pos_of_ne`, `no_args_solution_at_zero_of_ne`.
- Eqs. (6), (7): `taylorLinearizedObs`, `linearizedObsShift`,
  `taylorLinearizedObs_sub_eq`.
- Eq. (8): `iterPosteriorCov`, `iterPosteriorMean`, `iterInnovCov`, `iterRemainder`,
  `posDef_iterPosteriorCov`, `posDef_iterInnovCov`, `inv_iterPosteriorCov_eq`,
  `iterRemainder_nonneg`, `iter_quadForm_completion`.
- Eq. (9): `exists_cholesky_lower_pos_diag`, `exists_iterPosteriorCov_cholesky`,
  `iter_cholesky_solve`.
- Eqs. (10), (11): `fixedPoint_potential_eq`, `fixedPoint_unnormDensity_eq`,
  `tendsto_linearizedObsShift_and_iterRemainder`.
- Eq. (12) (Bayes), Jacobian, weights, resampling (lines 276–331): `bayes_gaussian_product_eq`,
  `implicit_fderiv_eq`, `implicit_det_fderiv_eq`, `forward_integral_pushforward_stdGaussian_eq`,
  `forward_integral_pushforward_stdGaussian_ratio_eq`, `forward_resampling_unbiased`,
  `prod_implicitWeight_eq_exp_neg_sum_log`.
- Diagonal sparsity and linear collapse (lines 332–351): `inv_iterPosteriorCov_diagonal`,
  `iterPosteriorCov_diagonal`, `diagonalCholeskyFactor`, `diagonalCholeskyFactor_spec`,
  `linearObs_linearizedObsShift_eq`, `linearObs_oneStep_collapse`, `linearObs_iterate_eq`,
  `linearObs_equal_weights_and_ess`, `linearObs_kalman_coincidence`,
  `exists_forwardStep_coupled_fin_two_witness`.

## Formalization Notes

- `CT2arxiv.tex` (`arXiv:0910.3241v1`, Section 2, line 301): the
  unnormalized sampling-weight prefactor is written `(2π)^{-m/2}` (dropped on lines 302–303)
  whereas exact change of variables against standard Gaussian `ξ` puts `(2π)^{-m/2}` on the
  right-hand side of `forward_integral_pushforward_stdGaussian_eq` (corresponding to `(2π)^{+m/2}`
  on `W` if matching the unnormalized density without prefactor; the constant cancels identically in
  self-normalized ratios `forward_integral_pushforward_stdGaussian_ratio_eq`). See
  `Papers/arxiv-0910.3241/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_0910_3241

/-! ### 1. SDE discretization and observation model -/

/-- Discrete-time Euler difference approximation step $X + F(X, t)\,\delta + G(X, t)\,V$. -/
noncomputable def eulerFilterStep {m : ℕ} (F : (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (G : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (X : Fin m → ℝ) (t δ : ℝ) (V : Fin m → ℝ) : Fin m → ℝ :=
  X + δ • F X t + G X t *ᵥ V
lemma eulerFilterStep_def {m : ℕ} (F : (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (G : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ) :
    eulerFilterStep F G = fun X t δ V ↦ X + δ • F X t + G X t *ᵥ V := rfl
@[simp, grind =] lemma eulerFilterStep_apply {m : ℕ} (F : (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (G : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ) (X : Fin m → ℝ) (t δ : ℝ) (V : Fin m → ℝ)
    (i : Fin m) : eulerFilterStep F G X t δ V i = X i + δ * F X t i + (G X t *ᵥ V) i := rfl

/-- When `G` is diagonal, each coordinate of `eulerFilterStep` matches `eulerMaruyamaStep`. -/
theorem eulerFilterStep_diagonal_apply {m : ℕ} (F : (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (g : (Fin m → ℝ) → ℝ → Fin m → ℝ) (X : Fin m → ℝ) (t δ : ℝ) (V : Fin m → ℝ) (i : Fin m) :
    eulerFilterStep F (fun x s ↦ Matrix.diagonal (g x s)) X t δ V i =
      eulerMaruyamaStep (fun y ↦ F (Function.update X i y) t i)
        (fun y ↦ g (Function.update X i y) t i) (X i) δ (V i) := by
  simp [eulerFilterStep_apply, eulerMaruyamaStep_apply, Matrix.mulVec_diagonal, mul_comm δ]

/-- Discrete-time noisy observation model $h(X) + Q W$. -/
def obsModel {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (X : Fin m → ℝ) (W : Fin k → ℝ) : Fin k → ℝ := h X + Q *ᵥ W
lemma obsModel_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    obsModel h Q = fun X W ↦ h X + Q *ᵥ W := rfl
@[simp, grind =] lemma obsModel_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (X : Fin m → ℝ) (W : Fin k → ℝ) (i : Fin k) :
    obsModel h Q X W i = h X i + (Q *ᵥ W) i := rfl

/-- For any diagonal real matrix `G`, `G * Gᵀ = Gᵀ * G`. -/
theorem diagonal_mul_transpose_eq {m : ℕ} (d : Fin m → ℝ) :
    Matrix.diagonal d * (Matrix.diagonal d)ᵀ = (Matrix.diagonal d)ᵀ * Matrix.diagonal d := by
  rw [Matrix.diagonal_transpose]

/-- If `A` is invertible (`IsUnit A`), then `Aᵀ * A` is symmetric positive definite. -/
theorem posDef_transpose_mul_self_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : (Aᵀ * A).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_of_isUnit hA)

/-- A diagonal matrix with nonzero entries yields a positive definite Gram matrix `Gᵀ * G`. -/
theorem posDef_transpose_mul_self_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    ((Matrix.diagonal d)ᵀ * Matrix.diagonal d).PosDef := by
  refine posDef_transpose_mul_self_of_isUnit ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)

/-- Scaling an invertible matrix by `√δ` (`0 < δ`) preserves invertibility. -/
theorem isUnit_sqrt_smul {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : IsUnit (√δ • A) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Real.sqrt_pos.mpr hδ).ne')).mul
    ((Matrix.isUnit_iff_isUnit_det A).mp hA)

/-- When `V ~ multivariateGaussian 0 (δ • 1)` (`0 ≤ δ`), `eulerFilterStep F G x t δ V` has
Gaussian law `multivariateGaussian (toLp 2 (x + δ • F x t)) (δ • (G x t * (G x t)ᵀ))`. -/
theorem hasLaw_eulerFilterStep {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : (Fin m → ℝ) → ℝ → Fin m → ℝ) (G : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {V : Ω → EuclideanSpace ℝ (Fin m)}
    (hV : HasLaw V (multivariateGaussian 0 (δ • (1 : Matrix (Fin m) (Fin m) ℝ))) P) :
    HasLaw (fun ω ↦ toLp 2 (eulerFilterStep F G x t δ (V ω).ofLp))
      (multivariateGaussian (toLp 2 (x + δ • F x t)) (δ • (G x t * (G x t)ᵀ))) P := by
  let ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun v ↦ (G x t).toEuclideanLin v + toLp 2 (x + δ • F x t)
  have hψ : (fun ω ↦ toLp 2 (eulerFilterStep F G x t δ (V ω).ofLp)) = ψ ∘ V := by
    ext ω i; simp [ψ, eulerFilterStep_apply, add_comm]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
    (Matrix.PosSemidef.one.smul hδ) (G x t) (toLp 2 (x + δ • F x t))
  simp only [map_zero, zero_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at haff
  rw [hψ]; exact ((⟨(by fun_prop : Measurable ψ).aemeasurable, haff⟩ : HasLaw ψ _ _).comp hV)

/-- Specialization of `hasLaw_eulerFilterStep` to diagonal `G(x, t) = Matrix.diagonal (g x t)`. -/
theorem hasLaw_eulerFilterStep_diagonal {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : (Fin m → ℝ) → ℝ → Fin m → ℝ) (g : (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (x : Fin m → ℝ) (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {V : Ω → EuclideanSpace ℝ (Fin m)}
    (hV : HasLaw V (multivariateGaussian 0 (δ • (1 : Matrix (Fin m) (Fin m) ℝ))) P) :
    let G : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ := fun y s ↦ Matrix.diagonal (g y s)
    HasLaw (fun ω ↦ toLp 2 (eulerFilterStep F G x t δ (V ω).ofLp))
      (multivariateGaussian (toLp 2 (x + δ • F x t)) (δ • ((G x t)ᵀ * G x t))) P := by
  intro G; rw [← diagonal_mul_transpose_eq (g x t)]; exact hasLaw_eulerFilterStep F G x t hδ hV

/-- Under standard Brownian `W`, `V = W t - W s` (`0 ≤ s ≤ t`) gives Gaussian transition law. -/
theorem hasLaw_eulerFilterStep_of_isStandardBrownianVec {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW : IsStandardBrownianVec W P)
    (F : (Fin m → ℝ) → ℝ → Fin m → ℝ) (G : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ toLp 2 (eulerFilterStep F G x s (t - s) (W t ω - W s ω).ofLp))
      (multivariateGaussian (toLp 2 (x + (t - s) • F x s)) ((t - s) • (G x s * (G x s)ᵀ))) P :=
  hasLaw_eulerFilterStep F G x s (sub_nonneg.mpr hst) (hW.hasLaw_sub hs hst)

/-- For fixed `x` and `W ~ N(0, 1)`, `obsModel h Q x W` has Gaussian law `N(h x, Q * Qᵀ)`. -/
theorem hasLaw_obsModel {m k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (h : (Fin m → ℝ) → Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (x : Fin m → ℝ)
    {W : Ω → EuclideanSpace ℝ (Fin k)}
    (hW : HasLaw W (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P) :
    HasLaw (fun ω ↦ toLp 2 (obsModel h Q x (W ω).ofLp))
      (multivariateGaussian (toLp 2 (h x)) (Q * Qᵀ)) P := by
  let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun w ↦ Q.toEuclideanLin w + toLp 2 (h x)
  have hψ : (fun ω ↦ toLp 2 (obsModel h Q x (W ω).ofLp)) = ψ ∘ W := by
    ext ω i; simp [ψ, obsModel_apply, add_comm]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin k))
    Matrix.PosSemidef.one Q (toLp 2 (h x))
  simp only [map_zero, zero_add, Matrix.mul_one] at haff; rw [hψ]
  exact ((⟨(by fun_prop : Measurable ψ).aemeasurable, haff⟩ : HasLaw ψ _ _).comp hW)

/-! ### 2. Conditional posterior density -/

/-- Prior quadratic form $\frac{1}{2}(y - x - F_n)^\top (G_n^\top G_n)^{-1}(y - x - F_n)$. -/
noncomputable def priorQuadForm {m : ℕ} (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (y - xPrev - Fn) ((Gnᵀ * Gn)⁻¹ *ᵥ (y - xPrev - Fn))
lemma priorQuadForm_def {m : ℕ} (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) :
    priorQuadForm xPrev Fn Gn = fun y ↦
      (1 / 2 : ℝ) * dotProduct (y - xPrev - Fn) ((Gnᵀ * Gn)⁻¹ *ᵥ (y - xPrev - Fn)) := rfl
@[simp, grind =] lemma priorQuadForm_apply {m : ℕ} (xPrev Fn : Fin m → ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) : priorQuadForm xPrev Fn Gn y =
      (1 / 2 : ℝ) * dotProduct (y - xPrev - Fn) ((Gnᵀ * Gn)⁻¹ *ᵥ (y - xPrev - Fn)) := rfl

/-- Negative log-posterior potential: `priorQuadForm` plus `obsQuadraticForm (Qᵀ * Q)⁻¹ h b y`. -/
noncomputable def forwardPotential {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (y : Fin m → ℝ) : ℝ :=
  priorQuadForm xPrev Fn Gn y + obsQuadraticForm (Qᵀ * Q)⁻¹ h b y
lemma forwardPotential_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ) (xPrev Fn : Fin m → ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    forwardPotential h xPrev Fn Gn Q b =
      fun y ↦ priorQuadForm xPrev Fn Gn y + obsQuadraticForm (Qᵀ * Q)⁻¹ h b y := rfl
@[simp, grind =] lemma forwardPotential_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (y : Fin m → ℝ) : forwardPotential h xPrev Fn Gn Q b y =
      priorQuadForm xPrev Fn Gn y + obsQuadraticForm (Qᵀ * Q)⁻¹ h b y := rfl

/-- Unnormalized conditional posterior density $\exp(-\mathrm{forwardPotential}(y))$. -/
noncomputable def forwardUnnormDensity {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (y : Fin m → ℝ) : ℝ := Real.exp (-forwardPotential h xPrev Fn Gn Q b y)
lemma forwardUnnormDensity_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ) (xPrev Fn : Fin m → ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    forwardUnnormDensity h xPrev Fn Gn Q b =
      fun y ↦ Real.exp (-forwardPotential h xPrev Fn Gn Q b y) := rfl
@[simp, grind =] lemma forwardUnnormDensity_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (y : Fin m → ℝ) :
    forwardUnnormDensity h xPrev Fn Gn Q b y =
      Real.exp (-forwardPotential h xPrev Fn Gn Q b y) := rfl

/-- Normalizing constant $Z = \int \exp(-\mathrm{forwardPotential}(y))\,dy$. -/
noncomputable def forwardNormConst {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin m), forwardUnnormDensity h xPrev Fn Gn Q b y.ofLp ∂volume
lemma forwardNormConst_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ) (xPrev Fn : Fin m → ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    forwardNormConst h xPrev Fn Gn Q b =
      ∫ y : EuclideanSpace ℝ (Fin m), forwardUnnormDensity h xPrev Fn Gn Q b y.ofLp ∂volume := rfl

/-- Normalized conditional posterior density $P_{n+1}(y) = Z^{-1} \exp(-V(y))$. -/
noncomputable def forwardPosteriorDensity {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (y : Fin m → ℝ) : ℝ :=
  (forwardNormConst h xPrev Fn Gn Q b)⁻¹ * forwardUnnormDensity h xPrev Fn Gn Q b y
lemma forwardPosteriorDensity_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ) (xPrev Fn : Fin m → ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    forwardPosteriorDensity h xPrev Fn Gn Q b =
      fun y ↦ (forwardNormConst h xPrev Fn Gn Q b)⁻¹ * forwardUnnormDensity h xPrev Fn Gn Q b y :=
  rfl
@[simp, grind =] lemma forwardPosteriorDensity_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (y : Fin m → ℝ) : forwardPosteriorDensity h xPrev Fn Gn Q b y =
      (forwardNormConst h xPrev Fn Gn Q b)⁻¹ * forwardUnnormDensity h xPrev Fn Gn Q b y := rfl

/-- Nonnegativity of `priorQuadForm` when `Gnᵀ * Gn` is positive definite. -/
theorem priorQuadForm_nonneg {m : ℕ} {Gn : Matrix (Fin m) (Fin m) ℝ} (hGn : (Gnᵀ * Gn).PosDef)
    (xPrev Fn y : Fin m → ℝ) : 0 ≤ priorQuadForm xPrev Fn Gn y :=
  mul_nonneg (by positivity)
    (by simpa using hGn.inv.posSemidef.dotProduct_mulVec_nonneg (y - xPrev - Fn))

/-- Nonnegativity of `forwardPotential` when `Gnᵀ * Gn` and `Qᵀ * Q` are positive definite. -/
theorem forwardPotential_nonneg {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (xPrev Fn : Fin m → ℝ) (b : Fin k → ℝ)
    (y : Fin m → ℝ) : 0 ≤ forwardPotential h xPrev Fn Gn Q b y :=
  add_nonneg (priorQuadForm_nonneg hGn xPrev Fn y) (obsQuadraticForm_nonneg hQ.inv.posSemidef h b y)

/-- Strict positivity of `forwardUnnormDensity` at every point `y`. -/
theorem forwardUnnormDensity_pos {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (y : Fin m → ℝ) : 0 < forwardUnnormDensity h xPrev Fn Gn Q b y := Real.exp_pos _

/-- Gaussian domination when `(Qᵀ * Q).PosDef`: `forwardUnnormDensity ≤ exp (-priorQuadForm)`. -/
theorem forwardUnnormDensity_le_exp_neg_priorQuadForm {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : (Qᵀ * Q).PosDef) (b : Fin k → ℝ) (y : Fin m → ℝ) :
    forwardUnnormDensity h xPrev Fn Gn Q b y ≤ Real.exp (-priorQuadForm xPrev Fn Gn y) := by
  rw [forwardUnnormDensity_apply, forwardPotential_apply, Real.exp_le_exp]
  linarith [obsQuadraticForm_nonneg hQ.inv.posSemidef h b y]

private lemma inner_sub_inv_toLp_prior {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (μ y : Fin m → ℝ) :
    ⟪toLp 2 y - toLp 2 μ, S⁻¹.toEuclideanLin (toLp 2 y - toLp 2 μ)⟫ =
      dotProduct (y - μ) (S⁻¹ *ᵥ (y - μ)) := by
  rw [← toLp_sub]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mulVec, toLpLin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Integrability of `y ↦ exp (-priorQuadForm xPrev Fn Gn y.ofLp)` when `(Gnᵀ * Gn).PosDef`. -/
theorem integrable_exp_neg_priorQuadForm {m : ℕ} (xPrev Fn : Fin m → ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} (hGn : (Gnᵀ * Gn).PosDef) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-priorQuadForm xPrev Fn Gn y.ofLp))
      volume := by
  set S := Gnᵀ * Gn; let μ : EuclideanSpace ℝ (Fin m) := toLp 2 (xPrev + Fn)
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := by have hdet : 0 < S.det := hGn.det_pos; positivity
  have h1 : (multivariateGaussian μ S) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hGn μ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have hdens : Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, TauCeti.Probability.multivariateGaussianPDF_def,
        Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S _)] using
        lt_of_eq_of_lt h1 ENNReal.one_lt_top⟩
  have heq : (fun y : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-priorQuadForm xPrev Fn Gn y.ofLp)) =
      fun y ↦ c⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal μ S y := by
    ext y; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hq : -priorQuadForm xPrev Fn Gn y.ofLp = -⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫ / 2 := by
      rw [priorQuadForm_apply, show y.ofLp - xPrev - Fn = y.ofLp - (xPrev + Fn) by abel,
        ← inner_sub_inv_toLp_prior S (xPrev + Fn) y.ofLp]; simp only [μ, toLp_ofLp]; ring
    rw [hq, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  rw [heq]; exact hdens.const_mul c⁻¹

private lemma measurable_quadForm_ofLp {m n : ℕ} {g : (Fin m → ℝ) → Fin n → ℝ}
    (hg : Measurable g) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      dotProduct (g y.ofLp - v) (A *ᵥ (g y.ofLp - v))) := by
  have hy : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦ g y.ofLp - v) :=
    (hg.comp (PiLp.continuous_ofLp 2 _).measurable).sub_const v
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hy.eval (a := i)).mul
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hy.eval (a := j)))

/-- Integrability of `forwardUnnormDensity` when `Measurable h` and `(Gnᵀ * Gn), (Qᵀ * Q)` PD. -/
theorem integrable_forwardUnnormDensity {m k : ℕ} {h : (Fin m → ℝ) → Fin k → ℝ}
    (hh : Measurable h) (xPrev Fn : Fin m → ℝ) {Gn : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ} (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef)
    (b : Fin k → ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
      forwardUnnormDensity h xPrev Fn Gn Q b y.ofLp) volume := by
  have hid : Measurable (fun y : Fin m → ℝ ↦ y - xPrev) := measurable_id.sub_const xPrev
  have hp : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦ priorQuadForm xPrev Fn Gn y.ofLp) := by
    simpa only [priorQuadForm_apply] using
      (measurable_quadForm_ofLp hid (Gnᵀ * Gn)⁻¹ Fn).const_mul (1 / 2 : ℝ)
  have ho : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      obsQuadraticForm (Qᵀ * Q)⁻¹ h b y.ofLp) := by
    simpa only [obsQuadraticForm_apply] using
      (measurable_quadForm_ofLp hh (Qᵀ * Q)⁻¹ b).const_mul (1 / 2 : ℝ)
  refine (integrable_exp_neg_priorQuadForm xPrev Fn hGn).mono'
    ((hp.add ho).neg.exp.aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (forwardUnnormDensity_pos h xPrev Fn Gn Q b y.ofLp)]
  exact forwardUnnormDensity_le_exp_neg_priorQuadForm h xPrev Fn Gn hQ b y.ofLp

/-- Strict positivity of the normalizing constant `forwardNormConst`. -/
theorem forwardNormConst_pos {m k : ℕ} {h : (Fin m → ℝ) → Fin k → ℝ} (hh : Measurable h)
    (xPrev Fn : Fin m → ℝ) {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (b : Fin k → ℝ) :
    0 < forwardNormConst h xPrev Fn Gn Q b := by
  rw [forwardNormConst_def]; simp_rw [forwardUnnormDensity_apply]
  exact integral_exp_pos (by simpa only [forwardUnnormDensity_apply] using
    integrable_forwardUnnormDensity hh xPrev Fn hGn hQ b)

/-- Strict positivity of the normalized conditional posterior density `forwardPosteriorDensity`. -/
theorem forwardPosteriorDensity_pos {m k : ℕ} {h : (Fin m → ℝ) → Fin k → ℝ} (hh : Measurable h)
    (xPrev Fn : Fin m → ℝ) {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (b : Fin k → ℝ) (y : Fin m → ℝ) :
    0 < forwardPosteriorDensity h xPrev Fn Gn Q b y :=
  mul_pos (inv_pos.mpr (forwardNormConst_pos hh xPrev Fn hGn hQ b))
    (forwardUnnormDensity_pos h xPrev Fn Gn Q b y)

/-- Total-integral normalization: `forwardPosteriorDensity` integrates to `1`. -/
theorem integral_forwardPosteriorDensity_eq_one {m k : ℕ} {h : (Fin m → ℝ) → Fin k → ℝ}
    (hh : Measurable h) (xPrev Fn : Fin m → ℝ) {Gn : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ} (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef)
    (b : Fin k → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin m), forwardPosteriorDensity h xPrev Fn Gn Q b y.ofLp ∂volume =
      1 := by
  simp_rw [forwardPosteriorDensity_apply]; rw [integral_const_mul, ← forwardNormConst_def]
  exact inv_mul_cancel₀ (forwardNormConst_pos hh xPrev Fn hGn hQ b).ne'

/-! ### 3. Argument matching and obstruction -/

/-- Exact 1D Gaussian exponential argument matching: `(√v * ξ)^2 / (2 * v) = ξ^2 / 2`. -/
theorem argumentMatching_1d_eq {v : ℝ} (hv : 0 < v) (ξ : ℝ) :
    (√v * ξ) ^ 2 / (2 * v) = ξ ^ 2 / 2 := by rw [mul_pow, Real.sq_sqrt hv.le]; field_simp [hv.ne']

/-- Pushing 1D `N(0, 1)` forward by `ξ ↦ √v * ξ` (`0 < v`) yields `N(0, v)`. -/
theorem gaussianReal_map_sqrt_mul {v : ℝ} (hv : 0 < v) :
    (gaussianReal 0 1).map (fun ξ ↦ √v * ξ) = gaussianReal 0 (NNReal.mk v hv.le) := by
  rw [gaussianReal_map_const_mul]; congr 1
  · ring
  · exact NNReal.coe_injective (by simp [Real.sq_sqrt hv.le])

/-- 1D Gaussian change-of-variables density identity under `x = √v * ξ` (`0 < v`). -/
theorem gaussianPDFReal_argumentMatching_1d {v : ℝ} (hv : 0 < v) (ξ : ℝ) :
    gaussianPDFReal 0 (NNReal.mk v hv.le) (√v * ξ) * √v = gaussianPDFReal 0 1 ξ := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_mk, NNReal.coe_one, mul_one]
  rw [neg_div, neg_div, argumentMatching_1d_eq hv ξ,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hsqrt : 0 < √v := Real.sqrt_pos.mpr hv; field_simp [hsqrt.ne']

/-- Uniform positive lower bound on `forwardPotential` blocks any `ξ = 0` argument solution. -/
theorem forwardPotential_eq_zero_impossible_of_pos_bound {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ X : Fin m → ℝ, c ≤ forwardPotential h xPrev Fn Gn Q b X) :
    ¬ ∃ X : Fin m → ℝ, (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
      forwardPotential h xPrev Fn Gn Q b X := by
  rintro ⟨X, hX⟩
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hX
  linarith [hbound X]

/-- Strict positivity of `forwardPotential` when `h (xPrev + Fn) ≠ b` and Gram matrices are PD. -/
theorem forwardPotential_pos_of_ne {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (b : Fin k → ℝ)
    (hne : h (xPrev + Fn) ≠ b) (X : Fin m → ℝ) : 0 < forwardPotential h xPrev Fn Gn Q b X := by
  refine lt_of_le_of_ne (forwardPotential_nonneg h hGn hQ xPrev Fn b X) fun h0 ↦ ?_
  rw [forwardPotential_apply] at h0
  have hp0 := priorQuadForm_nonneg hGn xPrev Fn X
  have ho0 := obsQuadraticForm_nonneg hQ.inv.posSemidef h b X
  have hXeq : X = xPrev + Fn := by
    by_contra hXne
    have hpos := hGn.inv.dotProduct_mulVec_pos (x := X - xPrev - Fn)
      (by rw [sub_sub]; exact sub_ne_zero.mpr hXne)
    rw [priorQuadForm_apply] at hp0 h0; simp only [star_trivial] at hpos; linarith
  have hobs : h X = b := by
    by_contra hobsne
    have hpos := hQ.inv.dotProduct_mulVec_pos (sub_ne_zero.mpr hobsne)
    rw [obsQuadraticForm_apply] at ho0 h0; simp only [star_trivial] at hpos; linarith
  exact hne (hXeq ▸ hobs)

/-- Obstruction at `ξ = 0`: no `X` solves `‖ξ‖^2 / 2 = forwardPotential` if `h (xPrev + Fn) ≠ b`. -/
theorem no_args_solution_at_zero_of_ne {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (xPrev Fn : Fin m → ℝ) {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (b : Fin k → ℝ) (hne : h (xPrev + Fn) ≠ b) :
    ¬ ∃ X : Fin m → ℝ, (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
      forwardPotential h xPrev Fn Gn Q b X := by
  rintro ⟨X, hX⟩
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hX
  linarith [forwardPotential_pos_of_ne h xPrev Fn hGn hQ b hne X]

/-! ### 4. Taylor linearization, quadratic completion, and Cholesky solve -/

/-- First-order Taylor linearization of `h` at `X_j` evaluated at `y`: $h(X_j) + H_j(y - X_j)$. -/
def taylorLinearizedObs {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (Hj : Matrix (Fin k) (Fin m) ℝ) (Xj y : Fin m → ℝ) : Fin k → ℝ := h Xj + Hj *ᵥ (y - Xj)
lemma taylorLinearizedObs_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (Hj : Matrix (Fin k) (Fin m) ℝ) (Xj : Fin m → ℝ) :
    taylorLinearizedObs h Hj Xj = fun y ↦ h Xj + Hj *ᵥ (y - Xj) := rfl
@[simp, grind =] lemma taylorLinearizedObs_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (Hj : Matrix (Fin k) (Fin m) ℝ) (Xj y : Fin m → ℝ) (i : Fin k) :
    taylorLinearizedObs h Hj Xj y i = h Xj i + (Hj *ᵥ (y - Xj)) i := rfl

/-- Shifted observation vector $z_j = b - h(X_j) + H_j X_j$. -/
def linearizedObsShift {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (Hj : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ) (Xj : Fin m → ℝ) : Fin k → ℝ :=
  b - h Xj + Hj *ᵥ Xj
lemma linearizedObsShift_def {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (Hj : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ) :
    linearizedObsShift h Hj b = fun Xj ↦ b - h Xj + Hj *ᵥ Xj := rfl
@[simp, grind =] lemma linearizedObsShift_apply {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (Hj : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ) (Xj : Fin m → ℝ) (i : Fin k) :
    linearizedObsShift h Hj b Xj i = b i - h Xj i + (Hj *ᵥ Xj) i := rfl

/-- Equivalence `taylorLinearizedObs h Hj Xj y - b = Hj *ᵥ y - linearizedObsShift h Hj b Xj`. -/
theorem taylorLinearizedObs_sub_eq {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (Hj : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ) (Xj y : Fin m → ℝ) :
    taylorLinearizedObs h Hj Xj y - b = Hj *ᵥ y - linearizedObsShift h Hj b Xj := by
  simp only [taylorLinearizedObs_def, linearizedObsShift_def, Matrix.mulVec_sub]; abel

/-- Iteration posterior covariance $\Sigma_j = \mathcal{U}(H_j, Q^\top Q, G_n^\top G_n)$. -/
noncomputable def iterPosteriorCov {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  kalmanMeasUpdateCov Hj (Qᵀ * Q) (Gnᵀ * Gn)
lemma iterPosteriorCov_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    iterPosteriorCov Hj Gn Q = kalmanMeasUpdateCov Hj (Qᵀ * Q) (Gnᵀ * Gn) := rfl
@[simp, grind =] lemma iterPosteriorCov_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (i j : Fin m) :
    iterPosteriorCov Hj Gn Q i j = kalmanMeasUpdateCov Hj (Qᵀ * Q) (Gnᵀ * Gn) i j := rfl

/-- Iteration posterior mean $\bar{m}_j$ centered at `xPrev + Fn` with measurement `z_j`. -/
noncomputable def iterPosteriorMean {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev Fn : Fin m → ℝ) (zj : Fin k → ℝ) : Fin m → ℝ :=
  kalmanPosteriorMean Hj (Gnᵀ * Gn) (Qᵀ * Q) (xPrev + Fn) zj
lemma iterPosteriorMean_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (xPrev Fn : Fin m → ℝ)
    (zj : Fin k → ℝ) : iterPosteriorMean Hj Gn Q xPrev Fn zj =
      kalmanPosteriorMean Hj (Gnᵀ * Gn) (Qᵀ * Q) (xPrev + Fn) zj := rfl
@[simp, grind =] lemma iterPosteriorMean_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (xPrev Fn : Fin m → ℝ)
    (zj : Fin k → ℝ) (i : Fin m) : iterPosteriorMean Hj Gn Q xPrev Fn zj i =
      kalmanPosteriorMean Hj (Gnᵀ * Gn) (Qᵀ * Q) (xPrev + Fn) zj i := rfl

/-- Iteration innovation covariance $K_j = H_j (G_n^\top G_n) H_j^\top + Q^\top Q$. -/
noncomputable def iterInnovCov {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  kalmanInnovCov Hj (Qᵀ * Q) (Gnᵀ * Gn)
lemma iterInnovCov_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    iterInnovCov Hj Gn Q = kalmanInnovCov Hj (Qᵀ * Q) (Gnᵀ * Gn) := rfl
@[simp, grind =] lemma iterInnovCov_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    iterInnovCov Hj Gn Q i j = kalmanInnovCov Hj (Qᵀ * Q) (Gnᵀ * Gn) i j := rfl

/-- Iteration remainder $\Phi_j$ from quadratic completion. -/
noncomputable def iterRemainder {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev Fn : Fin m → ℝ) (zj : Fin k → ℝ) : ℝ :=
  kalmanRemainderQuadForm Hj (Gnᵀ * Gn) (Qᵀ * Q) (xPrev + Fn) zj
lemma iterRemainder_def {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (xPrev Fn : Fin m → ℝ) :
    iterRemainder Hj Gn Q xPrev Fn =
      kalmanRemainderQuadForm Hj (Gnᵀ * Gn) (Qᵀ * Q) (xPrev + Fn) := rfl
@[simp, grind =] lemma iterRemainder_apply {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (xPrev Fn : Fin m → ℝ)
    (zj : Fin k → ℝ) : iterRemainder Hj Gn Q xPrev Fn zj =
      kalmanRemainderQuadForm Hj (Gnᵀ * Gn) (Qᵀ * Q) (xPrev + Fn) zj := rfl

/-- Positive definiteness of `iterPosteriorCov` when `Gnᵀ * Gn` and `Qᵀ * Q` are PD. -/
theorem posDef_iterPosteriorCov {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) : (iterPosteriorCov Hj Gn Q).PosDef :=
  posDef_kalmanMeasUpdateCov_of_posDef Hj hGn hQ

/-- Positive definiteness of `iterInnovCov` when `Gnᵀ * Gn` is PSD and `Qᵀ * Q` is PD. -/
theorem posDef_iterInnovCov {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosSemidef) (hQ : (Qᵀ * Q).PosDef) : (iterInnovCov Hj Gn Q).PosDef :=
  posDef_kalmanInnovCov Hj hGn hQ

/-- Precision identity $\Sigma_j^{-1} = (G_n^\top G_n)^{-1} + H_j^\top (Q^\top Q)^{-1} H_j$. -/
theorem inv_iterPosteriorCov_eq {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) :
    (iterPosteriorCov Hj Gn Q)⁻¹ = (Gnᵀ * Gn)⁻¹ + Hjᵀ * (Qᵀ * Q)⁻¹ * Hj :=
  inv_kalmanMeasUpdateCov_eq_precision Hj hGn hQ

/-- Nonnegativity of `iterRemainder` when `Gnᵀ * Gn` is PSD and `Qᵀ * Q` is PD. -/
theorem iterRemainder_nonneg {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosSemidef) (hQ : (Qᵀ * Q).PosDef) (xPrev Fn : Fin m → ℝ) (zj : Fin k → ℝ) :
    0 ≤ iterRemainder Hj Gn Q xPrev Fn zj :=
  kalmanRemainderQuadForm_nonneg Hj hGn hQ (xPrev + Fn) zj

/-- Quadratic completion identity for the linearized forward step. -/
theorem iter_quadForm_completion {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (xPrev Fn y : Fin m → ℝ) (zj : Fin k → ℝ) :
    priorQuadForm xPrev Fn Gn y +
        (1 / 2 : ℝ) * dotProduct (Hj *ᵥ y - zj) ((Qᵀ * Q)⁻¹ *ᵥ (Hj *ᵥ y - zj)) =
      (1 / 2 : ℝ) * dotProduct (y - iterPosteriorMean Hj Gn Q xPrev Fn zj)
          ((iterPosteriorCov Hj Gn Q)⁻¹ *ᵥ (y - iterPosteriorMean Hj Gn Q xPrev Fn zj)) +
        iterRemainder Hj Gn Q xPrev Fn zj := by
  rw [priorQuadForm_apply, show y - xPrev - Fn = y - (xPrev + Fn) by abel]
  exact quadForm_add_meas_eq_posterior_add_remainder Hj hGn hQ (xPrev + Fn) y zj

/-- Existence of an invertible positive-diagonal lower-triangular Cholesky factor `L` of PD `S`. -/
theorem exists_cholesky_lower_pos_diag {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    ∃ L : Matrix (Fin m) (Fin m) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = S := by
  obtain ⟨B, hB_tri, hB_diag, hBB⟩ := hS.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have htri : Bᵀ.IsLowerTriangular := fun i j hij ↦ hB_tri hij
  refine ⟨Bᵀ, htri, hB_diag, ?_, by
    simpa only [Matrix.transpose_transpose, Matrix.conjTranspose_eq_transpose_of_trivial] using hBB⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular Bᵀ htri]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hB_diag i).ne')

/-- Existence of a positive-diagonal lower Cholesky factor `L_j` of `iterPosteriorCov`. -/
theorem exists_iterPosteriorCov_cholesky {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) :
    ∃ L : Matrix (Fin m) (Fin m) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = iterPosteriorCov Hj Gn Q :=
  exists_cholesky_lower_pos_diag (posDef_iterPosteriorCov Hj hGn hQ)

/-- Cholesky quadratic-form solve for `y = iterPosteriorMean Hj Gn Q xPrev Fn zj + L *ᵥ ξ`. -/
theorem iter_cholesky_solve {m k : ℕ} (Hj : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev Fn : Fin m → ℝ) (zj : Fin k → ℝ) {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : IsUnit L) (hfac : L * Lᵀ = iterPosteriorCov Hj Gn Q) {y ξ : Fin m → ℝ}
    (hy : y = iterPosteriorMean Hj Gn Q xPrev Fn zj + L *ᵥ ξ) :
    (1 / 2 : ℝ) * dotProduct (y - iterPosteriorMean Hj Gn Q xPrev Fn zj)
        ((iterPosteriorCov Hj Gn Q)⁻¹ *ᵥ (y - iterPosteriorMean Hj Gn Q xPrev Fn zj)) =
      (1 / 2 : ℝ) * dotProduct ξ ξ := quadForm_factor_solve hL hfac hy

/-! ### 5. Limit identities, Bayes rule, Jacobian, importance weights, and resampling -/

/-- Limit potential identity at a fixed point `X = m̄(X) + L *ᵥ ξ`: `(1/2) ξᵀ ξ + Φ = V(X)`. -/
theorem fixedPoint_potential_eq {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (xPrev Fn : Fin m → ℝ) (b : Fin k → ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnit L) (hfac : L * Lᵀ = iterPosteriorCov H Gn Q)
    {X ξ : Fin m → ℝ}
    (hX : X = iterPosteriorMean H Gn Q xPrev Fn (linearizedObsShift h H b X) + L *ᵥ ξ) :
    (1 / 2 : ℝ) * dotProduct ξ ξ +
        iterRemainder H Gn Q xPrev Fn (linearizedObsShift h H b X) =
      forwardPotential h xPrev Fn Gn Q b X := by
  set z := linearizedObsShift h H b X
  have hcomp := iter_quadForm_completion H hGn hQ xPrev Fn X z
  have hsolve := iter_cholesky_solve H Gn Q xPrev Fn z hL hfac hX
  have hres : H *ᵥ X - z = h X - b := by
    dsimp [z]; rw [linearizedObsShift_def]; dsimp only
    rw [add_comm (b - h X), ← sub_sub, sub_self, zero_sub, neg_sub]
  rw [hres] at hcomp; rw [forwardPotential_apply, obsQuadraticForm_apply]; linarith

/-- Limit unnormalized density factorization at a fixed point `X = m̄(X) + L *ᵥ ξ`. -/
theorem fixedPoint_unnormDensity_eq {m k : ℕ} (h : (Fin m → ℝ) → Fin k → ℝ)
    (H : Matrix (Fin k) (Fin m) ℝ) {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (xPrev Fn : Fin m → ℝ) (b : Fin k → ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnit L) (hfac : L * Lᵀ = iterPosteriorCov H Gn Q)
    {X ξ : Fin m → ℝ}
    (hX : X = iterPosteriorMean H Gn Q xPrev Fn (linearizedObsShift h H b X) + L *ᵥ ξ) :
    Real.exp (-(1 / 2 : ℝ) * dotProduct ξ ξ) *
        Real.exp (-iterRemainder H Gn Q xPrev Fn (linearizedObsShift h H b X)) =
      forwardUnnormDensity h xPrev Fn Gn Q b X := by
  rw [← Real.exp_add, forwardUnnormDensity_apply]; congr 1
  linarith [fixedPoint_potential_eq h H hGn hQ xPrev Fn b hL hfac hX]

private lemma tendsto_inv_of_tendsto_isUnit {n : ℕ} {Kj : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : Tendsto Kj atTop (nhds K)) (hUnit : IsUnit K) :
    Tendsto (fun j ↦ (Kj j)⁻¹) atTop (nhds K⁻¹) :=
  (continuousAt_matrix_inv K <| by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det K).mp hUnit).ne_zero).tendsto.comp hK

/-- Convergence of `linearizedObsShift`, `taylorLinearizedObs - b`, and `iterRemainder`. -/
theorem tendsto_linearizedObsShift_and_iterRemainder {m k : ℕ}
    {h : (Fin m → ℝ) → Fin k → ℝ} {X : Fin m → ℝ} (hh : ContinuousAt h X)
    {Hj : ℕ → Matrix (Fin k) (Fin m) ℝ} {H : Matrix (Fin k) (Fin m) ℝ}
    (hHj : Tendsto Hj atTop (nhds H)) {Xj : ℕ → Fin m → ℝ} (hXj : Tendsto Xj atTop (nhds X))
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosSemidef) (hQ : (Qᵀ * Q).PosDef) (xPrev Fn : Fin m → ℝ) (b : Fin k → ℝ) :
    Tendsto (fun j ↦ linearizedObsShift h (Hj j) b (Xj j)) atTop
        (nhds (linearizedObsShift h H b X)) ∧
      Tendsto (fun j ↦ taylorLinearizedObs h (Hj j) (Xj j) (Xj (j + 1)) - b) atTop
        (nhds (h X - b)) ∧
      Tendsto (fun j ↦ iterRemainder (Hj j) Gn Q xPrev Fn (linearizedObsShift h (Hj j) b (Xj j)))
        atTop (nhds (iterRemainder H Gn Q xPrev Fn (linearizedObsShift h H b X))) := by
  have hhX : Tendsto (fun j ↦ h (Xj j)) atTop (nhds (h X)) := hh.tendsto.comp hXj
  have hmulVec {uj : ℕ → Matrix (Fin k) (Fin m) ℝ} {U : Matrix (Fin k) (Fin m) ℝ}
      {vj : ℕ → Fin m → ℝ} {V : Fin m → ℝ} (hu : Tendsto uj atTop (nhds U))
      (hv : Tendsto vj atTop (nhds V)) : Tendsto (fun j ↦ uj j *ᵥ vj j) atTop (nhds (U *ᵥ V)) :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hu.prodMk_nhds hv)
  have hz : Tendsto (fun j ↦ linearizedObsShift h (Hj j) b (Xj j)) atTop
      (nhds (linearizedObsShift h H b X)) := by
    simp only [linearizedObsShift_def]; exact (tendsto_const_nhds.sub hhX).add (hmulVec hHj hXj)
  have htay : Tendsto (fun j ↦ taylorLinearizedObs h (Hj j) (Xj j) (Xj (j + 1)) - b) atTop
      (nhds (h X - b)) := by
    simp only [taylorLinearizedObs_def]
    have hdiff : Tendsto (fun j ↦ Xj (j + 1) - Xj j) atTop (nhds 0) := by
      simpa only [Function.comp_apply, sub_self] using (hXj.comp (tendsto_add_atTop_nat 1)).sub hXj
    simpa only [Matrix.mulVec_zero, add_zero] using
      (hhX.add (hmulVec hHj hdiff)).sub tendsto_const_nhds
  have hK : Tendsto (fun j ↦ iterInnovCov (Hj j) Gn Q) atTop (nhds (iterInnovCov H Gn Q)) := by
    simp only [iterInnovCov_def, kalmanInnovCov_def]
    have hmul1 : Tendsto (fun j ↦ Hj j * (Gnᵀ * Gn)) atTop (nhds (H * (Gnᵀ * Gn))) :=
      (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp
        (hHj.prodMk_nhds tendsto_const_nhds)
    have hT : Tendsto (fun j ↦ (Hj j)ᵀ) atTop (nhds Hᵀ) :=
      continuous_id.matrix_transpose.continuousAt.tendsto.comp hHj
    exact ((continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp
      (hmul1.prodMk_nhds hT)).add tendsto_const_nhds
  have hKinv := tendsto_inv_of_tendsto_isUnit hK (posDef_iterInnovCov H hGn hQ).isUnit
  have hres : Tendsto (fun j ↦ linearizedObsShift h (Hj j) b (Xj j) - Hj j *ᵥ (xPrev + Fn))
      atTop (nhds (linearizedObsShift h H b X - H *ᵥ (xPrev + Fn))) :=
    hz.sub (hmulVec hHj tendsto_const_nhds)
  have hKres : Tendsto (fun j ↦ (iterInnovCov (Hj j) Gn Q)⁻¹ *ᵥ
      (linearizedObsShift h (Hj j) b (Xj j) - Hj j *ᵥ (xPrev + Fn))) atTop
      (nhds ((iterInnovCov H Gn Q)⁻¹ *ᵥ (linearizedObsShift h H b X - H *ᵥ (xPrev + Fn)))) :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
      (hKinv.prodMk_nhds hres)
  refine ⟨hz, htay, ?_⟩
  simp only [iterRemainder_def, kalmanRemainderQuadForm_def, iterInnovCov_def] at hKres ⊢
  exact tendsto_const_nhds.mul
    ((continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp (hres.prodMk_nhds hKres))

/-- Gaussian Bayes product identity: prior times observation equals posterior times innovation. -/
theorem bayes_gaussian_product_eq {m k : ℕ} (H : Matrix (Fin k) (Fin m) ℝ)
    {Gn : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hGn : (Gnᵀ * Gn).PosDef) (hQ : (Qᵀ * Q).PosDef) (xPrev Fn X : Fin m → ℝ) (z : Fin k → ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 (xPrev + Fn)) (Gnᵀ * Gn) (toLp 2 X) *
        TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 (H *ᵥ X)) (Qᵀ * Q) (toLp 2 z) =
      TauCeti.Probability.multivariateGaussianPDFReal
          (toLp 2 (iterPosteriorMean H Gn Q xPrev Fn z)) (iterPosteriorCov H Gn Q) (toLp 2 X) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (toLp 2 (H *ᵥ (xPrev + Fn))) (iterInnovCov H Gn Q) (toLp 2 z) :=
  multivariateGaussianPDFReal_prior_mul_obs_eq H hGn hQ (xPrev + Fn) X z

/-- Implicit-differentiation Fréchet derivative formula `Dψ = -(D₂⁻¹ ∘ D₁)` when `F(ξ, ψ ξ) = 0`. -/
theorem implicit_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → E} {ψ : E → E} {ξ₀ : E} {DF : E × E →L[ℝ] E} {Dψ : E →L[ℝ] E}
    (hzero : ∀ᶠ ξ in nhds ξ₀, F ξ (ψ ξ) = 0)
    (hF : HasFDerivAt (fun p : E × E ↦ F p.1 p.2) DF (ξ₀, ψ ξ₀))
    (hψ : HasFDerivAt ψ Dψ ξ₀) (D₂Equiv : E ≃L[ℝ] E)
    (hD₂ : (D₂Equiv : E →L[ℝ] E) = DF.comp (ContinuousLinearMap.inr ℝ E E)) :
    Dψ = -((D₂Equiv.symm : E →L[ℝ] E).comp (DF.comp (ContinuousLinearMap.inl ℝ E E))) := by
  have heq := (by simpa only [Function.comp_def, id_eq] using
    HasFDerivAt.comp ξ₀ hF ((hasFDerivAt_id ξ₀).prodMk hψ) :
    HasFDerivAt (fun ξ ↦ F ξ (ψ ξ)) (DF.comp ((ContinuousLinearMap.id ℝ E).prod Dψ)) ξ₀).unique
    ((hasFDerivAt_const (0 : E) ξ₀).congr_of_eventuallyEq hzero)
  have hsplit : DF.comp ((ContinuousLinearMap.id ℝ E).prod Dψ) =
      DF.comp (ContinuousLinearMap.inl ℝ E E) +
        (DF.comp (ContinuousLinearMap.inr ℝ E E)).comp Dψ := by
    ext v; have hv : (v, Dψ v) = (v, (0 : E)) + ((0 : E), Dψ v) := by simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, add_apply]; rw [hv, map_add]
  rw [hsplit, ← hD₂] at heq; have hlin := eq_neg_of_add_eq_zero_right heq
  ext v; simpa using congrArg (fun T : E →L[ℝ] E ↦ (D₂Equiv.symm : E →L[ℝ] E) (T v)) hlin

/-- Implicit-differentiation Jacobian determinant identity on `EuclideanSpace ℝ (Fin m)`. -/
theorem implicit_det_fderiv_eq {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {ξ₀ : EuclideanSpace ℝ (Fin m)}
    {DF : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {Dψ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hzero : ∀ᶠ ξ in nhds ξ₀, F ξ (ψ ξ) = 0)
    (hF : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ F p.1 p.2)
      DF (ξ₀, ψ ξ₀))
    (hψ : HasFDerivAt ψ Dψ ξ₀) (D₂Equiv : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hD₂ : (D₂Equiv : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
      DF.comp (ContinuousLinearMap.inr ℝ _ _)) :
    Dψ.det = (-1 : ℝ) ^ m * (D₂Equiv : EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m)).det⁻¹ * (DF.comp (ContinuousLinearMap.inl ℝ _ _)).det := by
  rw [implicit_fderiv_eq hzero hF hψ D₂Equiv hD₂]
  let E := EuclideanSpace ℝ (Fin m)
  have hneg (T : E →L[ℝ] E) : (-T).det = (-1 : ℝ) ^ m * T.det := by
    change ((-T : E →ₗ[ℝ] E)).det = _
    rw [show (-T : E →ₗ[ℝ] E) = (-1 : ℝ) • (T : E →ₗ[ℝ] E) from LinearMap.ext fun v ↦ by simp,
      LinearMap.det_smul, finrank_euclideanSpace_fin]
  have hcomp (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det := LinearMap.det_comp _ _
  have hinv : (D₂Equiv.symm : E →L[ℝ] E).det = (D₂Equiv : E →L[ℝ] E).det⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by
      rw [← hcomp, show (D₂Equiv.symm : E →L[ℝ] E).comp (D₂Equiv : E →L[ℝ] E) = .id ℝ E from
        ContinuousLinearMap.ext fun v ↦ D₂Equiv.symm_apply_apply v]
      change (LinearMap.id : E →ₗ[ℝ] E).det = 1; exact LinearMap.det_id
  rw [hneg, hcomp, hinv, mul_assoc]

/-- Unbiased implicit importance-weighted expectation for the forward step against `stdGaussian`. -/
theorem forward_integral_pushforward_stdGaussian_eq {m k : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s)
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ψ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ)
    {h : (Fin m → ℝ) → Fin k → ℝ} (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ =
      forwardPotential h xPrev Fn Gn Q b (ψ ξ).ofLp) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ ξ in s, implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) *
        ∫ x in ψ '' s, forwardUnnormDensity h xPrev Fn Gn Q b x.ofLp * φ x ∂volume := by
  let V : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ forwardPotential h xPrev Fn Gn Q b x.ofLp
  simpa only [one_mul, V, forwardUnnormDensity_apply] using
    integral_pushforward_stdGaussian_mul_implicitWeight hs hψ hψ' (V := V) hΦV 1 φ

/-- Self-normalized implicit importance-weighted ratio identity for the forward step. -/
theorem forward_integral_pushforward_stdGaussian_ratio_eq {m k : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s)
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ψ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ) (hsurj : ψ '' s = Set.univ)
    {h : (Fin m → ℝ) → Fin k → ℝ} (xPrev Fn : Fin m → ℝ) (Gn : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ =
      forwardPotential h xPrev Fn Gn Q b (ψ ξ).ofLp) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    (∫ ξ in s, implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) /
        (∫ ξ in s, implicitWeight Φ (fun y ↦ (ψ' y).det) ξ
          ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) =
      ∫ x, forwardPosteriorDensity h xPrev Fn Gn Q b x.ofLp * φ x ∂volume := by
  let V : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ forwardPotential h xPrev Fn Gn Q b x.ofLp
  have hrat := integral_pushforward_stdGaussian_ratio_eq hs hψ hψ' (V := V) hΦV one_pos φ
  simp only [one_mul, hsurj, setIntegral_univ, V, ← forwardUnnormDensity_apply] at hrat
  rw [hrat, ← forwardNormConst_def, div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [forwardPosteriorDensity_apply, mul_assoc]

/-- Unbiased inverse-CDF resampling for `M` particles with weights `W_i = exp(-Φ_i) * |J_i|`. -/
theorem forward_resampling_unbiased {M : ℕ} [NeZero M] {E X : Type*} (Φ : E → ℝ) (J : E → ℝ)
    (ξ : Fin M → E) (hJ : ∃ i₀ : Fin M, J (ξ i₀) ≠ 0) (x : Fin M → X) (φ : X → ℝ) :
    let w := normalizeWeights (fun i ↦ implicitWeight Φ J (ξ i))
    IsProbDist w ∧ 1 ≤ effectiveSampleSize w ∧ effectiveSampleSize w ≤ M ∧
      ∫ θ : Fin M → ℝ, (M : ℝ)⁻¹ * ∑ k : Fin M, φ (x (resamplingIndex w (θ k)))
          ∂(Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) =
        ∑ i : Fin M, w i * φ (x i) := by
  have hres := integral_avg_resampling_implicitWeight_eq (M := M) (N := M)
    (NeZero.pos M) Φ J ξ one_pos hJ x φ
  simp only [one_mul] at hres; exact ⟨hres.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- Cumulative log-weight product formula: `∏ exp(-φ_t) * |J_t| = exp(-∑ (φ_t - log |J_t|))`. -/
theorem prod_implicitWeight_eq_exp_neg_sum_log {ι : Type*} (s : Finset ι) (φ J : ι → ℝ)
    (hJ : ∀ t ∈ s, J t ≠ 0) :
    (∏ t ∈ s, implicitWeight φ J t) = Real.exp (-∑ t ∈ s, (φ t - Real.log |J t|)) := by
  have hterm : ∀ t ∈ s, implicitWeight φ J t = Real.exp (-(φ t - Real.log |J t|)) := fun t ht ↦ by
    rw [implicitWeight_apply, show -(φ t - Real.log |J t|) = -φ t + Real.log |J t| by ring,
      Real.exp_add, Real.exp_log (abs_pos.mpr (hJ t ht))]
  rw [Finset.prod_congr rfl hterm, ← Finset.sum_neg_distrib, ← Real.exp_sum]

/-! ### 6. Diagonal sparsity, linear-observation Kalman collapse, and Fin 2 witness -/

private lemma diagonal_inv_eq {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
  exact funext fun i ↦ mul_inv_cancel₀ (hd i)

/-- Diagonal `(iterPosteriorCov)⁻¹` for diagonal `H_j` and invertible diagonal `G_n`, `Q`. -/
theorem inv_iterPosteriorCov_diagonal {m : ℕ} (dH dG dQ : Fin m → ℝ)
    (hdG : ∀ i, dG i ≠ 0) (hdQ : ∀ i, dQ i ≠ 0) :
    (iterPosteriorCov (Matrix.diagonal dH) (Matrix.diagonal dG) (Matrix.diagonal dQ))⁻¹ =
      Matrix.diagonal fun i ↦ (dG i ^ 2)⁻¹ + dH i ^ 2 * (dQ i ^ 2)⁻¹ := by
  rw [inv_iterPosteriorCov_eq _ (posDef_transpose_mul_self_diagonal hdG)
    (posDef_transpose_mul_self_diagonal hdQ)]
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [diagonal_inv_eq (fun i ↦ mul_ne_zero (hdG i) (hdG i)),
    diagonal_inv_eq (fun i ↦ mul_ne_zero (hdQ i) (hdQ i)),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add,
    Matrix.diagonal_eq_diagonal_iff]
  intro i; simp only [sq]; ring

/-- Diagonal `iterPosteriorCov` for diagonal `H_j` and invertible diagonal `G_n`, `Q`. -/
theorem iterPosteriorCov_diagonal {m : ℕ} (dH dG dQ : Fin m → ℝ)
    (hdG : ∀ i, dG i ≠ 0) (hdQ : ∀ i, dQ i ≠ 0) :
    iterPosteriorCov (Matrix.diagonal dH) (Matrix.diagonal dG) (Matrix.diagonal dQ) =
      Matrix.diagonal fun i ↦ ((dG i ^ 2)⁻¹ + dH i ^ 2 * (dQ i ^ 2)⁻¹)⁻¹ := by
  have hPos := posDef_iterPosteriorCov (Matrix.diagonal dH)
    (posDef_transpose_mul_self_diagonal hdG) (posDef_transpose_mul_self_diagonal hdQ)
  have hne : ∀ i, (dG i ^ 2)⁻¹ + dH i ^ 2 * (dQ i ^ 2)⁻¹ ≠ 0 := fun i ↦
    (add_pos_of_pos_of_nonneg (inv_pos.mpr (sq_pos_of_ne_zero (hdG i)))
      (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _)))).ne'
  rw [← Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit),
    inv_iterPosteriorCov_diagonal dH dG dQ hdG hdQ, diagonal_inv_eq hne]

/-- Canonical diagonal Cholesky factor `L_j` in the diagonal-observation regime. -/
noncomputable def diagonalCholeskyFactor {m : ℕ} (dH dG dQ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ √(((dG i ^ 2)⁻¹ + dH i ^ 2 * (dQ i ^ 2)⁻¹)⁻¹)
lemma diagonalCholeskyFactor_def {m : ℕ} (dH dG dQ : Fin m → ℝ) :
    diagonalCholeskyFactor dH dG dQ =
      Matrix.diagonal fun i ↦ √(((dG i ^ 2)⁻¹ + dH i ^ 2 * (dQ i ^ 2)⁻¹)⁻¹) := rfl
@[simp, grind =] lemma diagonalCholeskyFactor_apply {m : ℕ} (dH dG dQ : Fin m → ℝ)
    (i j : Fin m) : diagonalCholeskyFactor dH dG dQ i j =
      if i = j then √(((dG i ^ 2)⁻¹ + dH i ^ 2 * (dQ i ^ 2)⁻¹)⁻¹) else 0 := by
  simp [diagonalCholeskyFactor_def, Matrix.diagonal_apply]

/-- `diagonalCholeskyFactor` is lower-triangular with `0 < L i i`, factoring `iterPosteriorCov`. -/
theorem diagonalCholeskyFactor_spec {m : ℕ} (dH dG dQ : Fin m → ℝ)
    (hdG : ∀ i, dG i ≠ 0) (hdQ : ∀ i, dQ i ≠ 0) :
    let L := diagonalCholeskyFactor dH dG dQ
    L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧
      L * Lᵀ = iterPosteriorCov (Matrix.diagonal dH) (Matrix.diagonal dG) (Matrix.diagonal dQ) ∧
      L.det = ∏ i, L i i := by
  intro L
  have hpos : ∀ i, 0 < ((dG i ^ 2)⁻¹ + dH i ^ 2 * (dQ i ^ 2)⁻¹)⁻¹ := fun i ↦
    inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr (sq_pos_of_ne_zero (hdG i)))
      (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))))
  have hdiag : ∀ i, 0 < L i i := fun i ↦ by
    simp only [L, diagonalCholeskyFactor_apply, ↓reduceIte]; exact Real.sqrt_pos.mpr (hpos i)
  have htri : L.IsLowerTriangular := fun i j (hij : OrderDual.toDual j < OrderDual.toDual i) ↦
    by have hlt : i < j := hij; simp [L, diagonalCholeskyFactor_apply, hlt.ne]
  have hunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L htri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag i).ne')
  refine ⟨htri, hdiag, hunit, ?_, Matrix.det_of_isLowerTriangular L htri⟩
  dsimp [L]; rw [iterPosteriorCov_diagonal dH dG dQ hdG hdQ, diagonalCholeskyFactor_def,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_diagonal_iff]
  exact fun i ↦ Real.mul_self_sqrt (hpos i).le

/-- For linear `h(x) = H *ᵥ x`, `linearizedObsShift` equals `b` for every iterate `X_j`. -/
@[simp] theorem linearObs_linearizedObsShift_eq {m k : ℕ} (H : Matrix (Fin k) (Fin m) ℝ)
    (b : Fin k → ℝ) (Xj : Fin m → ℝ) :
    linearizedObsShift (fun x ↦ H *ᵥ x) H b Xj = b := by simp [linearizedObsShift_def]

/-- Single-step iteration collapse for linear observation `h(x) = H *ᵥ x`. -/
theorem linearObs_oneStep_collapse {m k : ℕ} (H : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev Fn : Fin m → ℝ) (b : Fin k → ℝ) (L : Matrix (Fin m) (Fin m) ℝ) (ξ X₀ : Fin m → ℝ) :
    let T : (Fin m → ℝ) → Fin m → ℝ := fun Xj ↦
      iterPosteriorMean H Gn Q xPrev Fn (linearizedObsShift (fun x ↦ H *ᵥ x) H b Xj) + L *ᵥ ξ
    T X₀ = iterPosteriorMean H Gn Q xPrev Fn b + L *ᵥ ξ ∧ T (T X₀) = T X₀ ∧
      iterRemainder H Gn Q xPrev Fn (linearizedObsShift (fun x ↦ H *ᵥ x) H b (T X₀)) =
        iterRemainder H Gn Q xPrev Fn b := by simp [linearObs_linearizedObsShift_eq]

/-- By induction, all iterates `n ≥ 1` equal the 1-step iterate when `h(x) = H *ᵥ x`. -/
theorem linearObs_iterate_eq {m k : ℕ} (H : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev Fn : Fin m → ℝ) (b : Fin k → ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (ξ X₀ : Fin m → ℝ) (n : ℕ) :
    let T : (Fin m → ℝ) → Fin m → ℝ := fun Xj ↦
      iterPosteriorMean H Gn Q xPrev Fn (linearizedObsShift (fun x ↦ H *ᵥ x) H b Xj) + L *ᵥ ξ
    Nat.iterate T (n + 1) X₀ = iterPosteriorMean H Gn Q xPrev Fn b + L *ᵥ ξ := by
  intro T; rw [Function.iterate_succ_apply']; simp [T]

/-- Constant remainder `Φ₀` and Jacobian `J₀ ≠ 0` yield equal weights `1 / M` and `ESS = M`. -/
theorem linearObs_equal_weights_and_ess {M : ℕ} [NeZero M] (Φ₀ J₀ : ℝ) (hJ₀ : J₀ ≠ 0)
    (ξ : Fin M → ℝ) :
    let w := normalizeWeights (fun i ↦ implicitWeight (fun _ ↦ Φ₀) (fun _ ↦ J₀) (ξ i))
    (∀ i : Fin M, w i = (M : ℝ)⁻¹) ∧ effectiveSampleSize w = M := by
  intro w
  have hw_pos : 0 < Real.exp (-Φ₀) * |J₀| := mul_pos (Real.exp_pos _) (abs_pos.mpr hJ₀)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hw_eq : ∀ i : Fin M, w i = (M : ℝ)⁻¹ := fun i ↦ by
    simp only [w, normalizeWeights_apply, implicitWeight_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hw_pos.ne', hM]
  refine ⟨hw_eq, ?_⟩
  rw [effectiveSampleSize_apply]
  simp only [hw_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (M : ℝ) * (M : ℝ)⁻¹ ^ 2 = (M : ℝ)⁻¹ by field_simp [hM], inv_inv]

/-- Kalman coincidence for linear `h(x) = H *ᵥ x`, matching `filteredCov` and Gaussian posterior. -/
theorem linearObs_kalman_coincidence {m k : ℕ} (H : Matrix (Fin k) (Fin m) ℝ)
    (Gn : Matrix (Fin m) (Fin m) ℝ) (hGnSym : Gn.IsSymm) (Q : Matrix (Fin k) (Fin k) ℝ)
    (xPrev Fn : Fin m → ℝ) (b : Fin k → ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : L * Lᵀ = iterPosteriorCov H Gn Q) :
    iterPosteriorMean H Gn Q xPrev Fn b =
        kalmanPosteriorMean H (Gnᵀ * Gn) (Qᵀ * Q) (xPrev + Fn) b ∧
      iterPosteriorCov H Gn Q =
        filteredCov (0 : Matrix (Fin m) (Fin m) ℝ) (fun _ ↦ 1) (fun _ ↦ Gn) (fun _ ↦ 1)
          (fun _ ↦ H) (fun _ ↦ Qᵀ * Q) 1 ∧
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map
          (fun ξ ↦ toLp 2 (iterPosteriorMean H Gn Q xPrev Fn b) + L.toEuclideanLin ξ) =
        multivariateGaussian (toLp 2 (iterPosteriorMean H Gn Q xPrev Fn b))
          (iterPosteriorCov H Gn Q) := by
  let μ : EuclideanSpace ℝ (Fin m) := toLp 2 (iterPosteriorMean H Gn Q xPrev Fn b)
  have hfilt : filteredCov (0 : Matrix (Fin m) (Fin m) ℝ) (fun _ ↦ 1) (fun _ ↦ Gn) (fun _ ↦ 1)
      (fun _ ↦ H) (fun _ ↦ Qᵀ * Q) 1 = iterPosteriorCov H Gn Q := by
    rw [filteredCov_succ, predictedCov_apply, filteredCov_zero, kalmanTimeUpdateCov_def,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_one, iterPosteriorCov_def, hGnSym.eq]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one L μ
  have hlhs : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).map
      (fun ξ ↦ L.toEuclideanLin ξ + μ) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun ξ ↦ μ + L.toEuclideanLin ξ) := by
    rw [multivariateGaussian_zero_one]; congr 1; ext ξ i; simp [add_comm]
  simp only [map_zero, zero_add, Matrix.mul_one, hL, hlhs] at haff
  exact ⟨rfl, hfilt.symm, haff⟩

private def witnessCoupledH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1

/-- Coupled `Fin 2` witness for `Σ 0 1 ≠ 0`, Cholesky factor, fixed point, and unit integral. -/
theorem exists_forwardStep_coupled_fin_two_witness :
    ∃ (Gn Q H L : Matrix (Fin 2) (Fin 2) ℝ) (xPrev Fn b ξ X : Fin 2 → ℝ),
      (Gnᵀ * Gn).PosDef ∧ (Qᵀ * Q).PosDef ∧ (iterPosteriorCov H Gn Q).PosDef ∧
      H 0 1 ≠ 0 ∧ iterPosteriorCov H Gn Q 0 1 ≠ 0 ∧
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = iterPosteriorCov H Gn Q ∧
      X = iterPosteriorMean H Gn Q xPrev Fn
        (linearizedObsShift (fun x ↦ H *ᵥ x) H b X) + L *ᵥ ξ ∧
      (1 / 2 : ℝ) * dotProduct ξ ξ +
          iterRemainder H Gn Q xPrev Fn (linearizedObsShift (fun x ↦ H *ᵥ x) H b X) =
        forwardPotential (fun x ↦ H *ᵥ x) xPrev Fn Gn Q b X ∧
      0 < forwardNormConst (fun x ↦ H *ᵥ x) xPrev Fn Gn Q b ∧
      ∫ y : EuclideanSpace ℝ (Fin 2),
        forwardPosteriorDensity (fun x ↦ H *ᵥ x) xPrev Fn Gn Q b y.ofLp ∂volume = 1 := by
  let Gn : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hGn := posDef_transpose_mul_self_diagonal (d := ![2, 3]) fun i ↦ by fin_cases i <;> norm_num
  have hQ := posDef_transpose_mul_self_diagonal (d := ![1, 2]) fun i ↦ by fin_cases i <;> norm_num
  have hSig := posDef_iterPosteriorCov witnessCoupledH hGn hQ
  obtain ⟨L, hL_tri, hL_diag, hL_unit, hL_fac⟩ :=
    exists_iterPosteriorCov_cholesky witnessCoupledH hGn hQ
  have hSig01 : iterPosteriorCov witnessCoupledH Gn Q 0 1 ≠ 0 := by
    intro h01
    have hinv01 : (iterPosteriorCov witnessCoupledH Gn Q)⁻¹ 0 1 = 2 := by
      rw [inv_iterPosteriorCov_eq witnessCoupledH hGn hQ]
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      rw [diagonal_inv_eq (fun i ↦ by fin_cases i <;> norm_num),
        diagonal_inv_eq (fun i ↦ by fin_cases i <;> norm_num)]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, Fin.isValue, witnessCoupledH, Matrix.of_apply]; norm_num
    have h11 : (iterPosteriorCov witnessCoupledH Gn Q *
        (iterPosteriorCov witnessCoupledH Gn Q)⁻¹) 0 1 = 0 := by
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSig.isUnit)]; simp
    rw [Matrix.mul_apply, Fin.sum_univ_two, h01, hinv01, zero_mul, add_zero] at h11
    exact hSig.diag_pos.ne' (mul_eq_zero.mp h11 |>.resolve_right (by norm_num))
  let xPrev : Fin 2 → ℝ := ![1, -1]; let Fn : Fin 2 → ℝ := ![1 / 2, 1]
  let b : Fin 2 → ℝ := ![2, 1]; let ξ : Fin 2 → ℝ := ![1, -1]
  let X : Fin 2 → ℝ := iterPosteriorMean witnessCoupledH Gn Q xPrev Fn b + L *ᵥ ξ
  have hX : X = iterPosteriorMean witnessCoupledH Gn Q xPrev Fn
      (linearizedObsShift (fun x ↦ witnessCoupledH *ᵥ x) witnessCoupledH b X) + L *ᵥ ξ := by
    rw [linearObs_linearizedObsShift_eq]
  have hh_meas : Measurable (fun x : Fin 2 → ℝ ↦ witnessCoupledH *ᵥ x) :=
    measurable_pi_iff.mpr fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
  refine ⟨Gn, Q, witnessCoupledH, L, xPrev, Fn, b, ξ, X, hGn, hQ, hSig,
    by simp [witnessCoupledH], hSig01, hL_tri, hL_diag, hL_unit, hL_fac, hX,
    fixedPoint_potential_eq (fun x ↦ witnessCoupledH *ᵥ x) witnessCoupledH hGn hQ xPrev Fn b
      hL_unit hL_fac hX,
    forwardNormConst_pos hh_meas xPrev Fn hGn hQ b,
    integral_forwardPosteriorDensity_eq_one hh_meas xPrev Fn hGn hQ b⟩

end Papers.arxiv_0910_3241
