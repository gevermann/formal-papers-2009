module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmar Diederichs, Anatoli Juditsky,
   Vladimir Spokoiny, Christof Schuette, "Sparse NonGaussian Component Analysis",
   arXiv:0904.0430 (v1), https://arxiv.org/abs/0904.0430. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Target Subspace, NGCA Density Model, and Population Estimation Identities

This module formalizes the semi-parametric Non-Gaussian Component Analysis (NGCA) density model of
`arXiv:0904.0430v1`, the orthogonal projection error criterion, multivariate integration by parts
for NGCA densities, population subspace approximation bounds, empirical convex-projection
estimators, smooth test function families, and a concrete non-Gaussian density witness under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0904.0430».ngcaDensity` — semi-parametric NGCA density
  `ρ(x) = φ_{0, Σ}(x) q(T x)`.
* `Papers.«arxiv-0904.0430».targetSubspace` — the target (effective dimension reduction) subspace
  `ℐ = range(Tᵀ)` in `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-0904.0430».IsNGCADensity` — standing regularity, normalization, and zero-mean
  conditions on `(S, T, q)`, together with `ngcaMeasure`.
* `Papers.«arxiv-0904.0430».orthoProjMatrix` and `Papers.«arxiv-0904.0430».subspaceError` —
  Euclidean orthogonal projector matrix `Π*` and squared Frobenius estimation error
  `‖Π̂ - Π*‖_F^2 = Tr[(Π̂ - Π*)^2]`.
* `Papers.«arxiv-0904.0430».populationBeta` and `Papers.«arxiv-0904.0430».populationGamma` —
  population gradient expectation `β(ψ) = ∫ ρ(x) ∇ψ(x) dx` and moment `γ(ψ) = ∫ x ψ(x) ρ(x) dx`.
* `Papers.«arxiv-0904.0430».exists_mem_targetSubspace_norm_populationBeta_sub_le` — existence of
  `β ∈ ℐ` with `‖β(ψ) - β‖ ≤ ‖S⁻¹ γ(ψ)‖`, and orthogonal residual bound
  `Papers.«arxiv-0904.0430».norm_orthogonalProjection_populationBeta_le`.
* `Papers.«arxiv-0904.0430».comboBeta`, `Papers.«arxiv-0904.0430».comboGamma`,
  `Papers.«arxiv-0904.0430».empiricalBeta`, `Papers.«arxiv-0904.0430».empiricalGamma`, and
  `Papers.«arxiv-0904.0430».feasibleCoeffSet` — linear combinations, empirical counterparts, and
  compact convex feasible set with minimizer existence `exists_isMinOn_convexProjection`.
* `Papers.«arxiv-0904.0430».tanhTestFun` and `Papers.«arxiv-0904.0430».asymmGaussTestFun` —
  hyperbolic tangent and asymmetric Gaussian test families.
* `Papers.«arxiv-0904.0430».isNGCADensity_modelA_fin2` — concrete non-Gaussian symmetric Gaussian
  mixture witness instantiating the population subspace bound.

## Source correspondence

* `arXiv:0904.0430v1`, Section 2.1 (Eq. (2.1), signal-noise decomposition):
  `ngcaDensity`, `targetSubspace`, `IsNGCADensity`, `ngcaMeasure`,
  `eq_starProjection_add_orthogonal`.
* `arXiv:0904.0430v1`, Section 2.2 (Eq. (2.10)): `orthoProjMatrix`, `subspaceError`,
  `subspaceError_eq_trace_sq`.
* `arXiv:0904.0430v1`, Section 2.2, Theorem 1 and Eqs. (2.2)–(2.3): `populationBeta`,
  `populationGamma`, `exists_mem_targetSubspace_norm_populationBeta_sub_le`,
  `populationBeta_mem_targetSubspace_of_populationGamma_eq_zero`,
  `norm_orthogonalProjection_populationBeta_le`.
* `arXiv:0904.0430v1`, Section 2.2 (Eqs. (2.4)–(2.9)) & Section 4.1 Model (A): `comboBeta`,
  `comboGamma`, `empiricalGammaVec`, `empiricalEtaVec`, `empiricalBeta`, `empiricalGamma`,
  `feasibleCoeffSet`, `exists_isMinOn_convexProjection`, `tanhTestFun`, `asymmGaussTestFun`,
  `modelAQ`, `isNGCADensity_modelA_fin2`.

## Formalization notes

* None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Gradient Matrix

namespace Papers.arxiv_0904_0430

/-! ### 1. NGCA Semi-Parametric Density Model and Target Subspace -/

/-- The semi-parametric Non-Gaussian Component Analysis (NGCA) density
`ρ(x) = φ_{0, S}(x) q(T x)` on `EuclideanSpace ℝ (Fin d)`. -/
def ngcaDensity {d m : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin m) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 S x * q (T.toEuclideanLin x)

theorem ngcaDensity_def {d m : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin m) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) :
    ngcaDensity S T q = fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S x * q (T.toEuclideanLin x) :=
  (rfl)

@[simp, grind =]
theorem ngcaDensity_apply {d m : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin m) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ngcaDensity S T q x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 S x * q (T.toEuclideanLin x) :=
  (rfl)

/-- The target (non-Gaussian / effective dimension reduction) subspace `ℐ = range(Tᵀ)` in
`EuclideanSpace ℝ (Fin d)`. Because `x ↦ q(T x)` depends on `x` only through `T x`, its Euclidean
gradient `∇_x [q(T x)] = Tᵀ ∇q(T x)` lies in the row space `range(Tᵀ)` of `T`. -/
def targetSubspace {d m : ℕ} (T : Matrix (Fin m) (Fin d) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.range Tᵀ.toEuclideanLin

theorem targetSubspace_def {d m : ℕ} (T : Matrix (Fin m) (Fin d) ℝ) :
    targetSubspace T = LinearMap.range Tᵀ.toEuclideanLin :=
  (rfl)

@[simp, grind =]
theorem mem_targetSubspace_iff {d m : ℕ} {T : Matrix (Fin m) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ targetSubspace T ↔ ∃ u : EuclideanSpace ℝ (Fin m), Tᵀ.toEuclideanLin u = v :=
  by rfl

/-- Every vector of the form `Tᵀ u` belongs to `targetSubspace T`. -/
theorem toEuclideanLin_transpose_mem_targetSubspace {d m : ℕ} (T : Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    Tᵀ.toEuclideanLin u ∈ targetSubspace T :=
  ⟨u, rfl⟩

/-- Signal-noise orthogonal decomposition `x = Π* x + (I - Π*) x` of any ambient vector `x` into
its orthogonal projections onto a subspace `ℐ` and `ℐᗮ`. -/
theorem eq_starProjection_add_orthogonal {d : ℕ}
    (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    x = ℐ.starProjection x + ℐᗮ.starProjection x :=
  (ℐ.starProjection_add_starProjection_orthogonal x).symm

/-- Adjoint relation `⟪T x, u⟫ = ⟪x, Tᵀ u⟫` for `Matrix.toEuclideanLin`. -/
private theorem inner_toEuclideanLin_left {d m : ℕ} (T : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪T.toEuclideanLin x, u⟫ = ⟪x, Tᵀ.toEuclideanLin u⟫ := by
  have hadj : LinearMap.adjoint T.toEuclideanLin = Tᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hadj, LinearMap.adjoint_inner_right]

/-- Chain rule for the Fréchet derivative of `x ↦ q (T x)`. -/
theorem hasFDerivAt_comp_toEuclideanLin {d m : ℕ} (T : Matrix (Fin m) (Fin d) ℝ)
    {q : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q (T.toEuclideanLin x)) :
    HasFDerivAt (fun y ↦ q (T.toEuclideanLin y))
      ((fderiv ℝ q (T.toEuclideanLin x)).comp T.toEuclideanLin.toContinuousLinearMap) x :=
  hq.hasFDerivAt.comp x T.toEuclideanLin.toContinuousLinearMap.hasFDerivAt

/-- Chain rule for the directional Fréchet derivative of `x ↦ q (T x)`. -/
theorem fderiv_comp_toEuclideanLin_apply {d m : ℕ} (T : Matrix (Fin m) (Fin d) ℝ)
    {q : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q (T.toEuclideanLin x)) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ q (T.toEuclideanLin y)) x v =
      fderiv ℝ q (T.toEuclideanLin x) (T.toEuclideanLin v) := by
  rw [(hasFDerivAt_comp_toEuclideanLin T hq).fderiv, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap']

/-- Chain rule for the Euclidean gradient: `∇_x [q(T x)] = Tᵀ ∇q(T x)`. -/
theorem gradient_comp_toEuclideanLin {d m : ℕ} (T : Matrix (Fin m) (Fin d) ℝ)
    {q : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q (T.toEuclideanLin x)) :
    ∇ (fun y ↦ q (T.toEuclideanLin y)) x = Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)) := by
  have hgrad : HasGradientAt (fun y ↦ q (T.toEuclideanLin y))
      (Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_comp_toEuclideanLin T hq).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      toDual_apply_apply]
    rw [← inner_gradient_left, real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]
  exact hgrad.gradient

/-- Unconditionally (without differentiability of `q`), the Euclidean gradient of `x ↦ q(T x)` at
every point `x` lies in `targetSubspace T`, since `q ∘ T` is constant along `ker T`. -/
theorem gradient_comp_toEuclideanLin_mem_targetSubspace {d m : ℕ}
    (T : Matrix (Fin m) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ q (T.toEuclideanLin y)) x ∈ targetSubspace T := by
  rw [← (targetSubspace T).orthogonal_orthogonal]
  refine (Submodule.mem_orthogonal (targetSubspace T)ᗮ _).mpr fun w hw ↦ ?_
  have hker : T.toEuclideanLin w = 0 := by
    apply ext_inner_right ℝ
    intro u
    rw [inner_zero_left, inner_toEuclideanLin_left]
    exact (Submodule.mem_orthogonal' (targetSubspace T) w).mp hw _
      (toEuclideanLin_transpose_mem_targetSubspace T u)
  have hconst : HasLineDerivAt ℝ (fun y ↦ q (T.toEuclideanLin y)) 0 x w := by
    rw [HasLineDerivAt]
    have hfun : (fun t : ℝ ↦ q (T.toEuclideanLin (x + t • w))) =
        fun _ ↦ q (T.toEuclideanLin x) := by
      ext t
      rw [map_add, map_smul, hker, smul_zero, add_zero]
    rw [hfun]
    exact hasDerivAt_const 0 _
  by_cases hd : DifferentiableAt ℝ (fun y ↦ q (T.toEuclideanLin y)) x
  · rw [real_inner_comm, inner_gradient_left]
    exact hd.hasFDerivAt.hasLineDerivAt w |>.unique hconst
  · rw [gradient_eq_zero_of_not_differentiableAt hd, inner_zero_right]

/-- Standing regularity, normalization, and centeredness conditions for the semi-parametric NGCA
density `ρ(x) = φ_{0, S}(x) q(T x)` on `EuclideanSpace ℝ (Fin d)`. -/
structure IsNGCADensity {d m : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (T : Matrix (Fin m) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin m) → ℝ) : Prop where
  posDef : S.PosDef
  contDiff_q : ContDiff ℝ 1 q
  nonneg_q : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ q (T.toEuclideanLin x)
  integrable_density : Integrable (ngcaDensity S T q) volume
  integral_density_eq_one : ∫ x, ngcaDensity S T q x = 1
  integrable_moment : Integrable (fun x ↦ ngcaDensity S T q x • x) volume
  centered : ∫ x, ngcaDensity S T q x • x = 0

/-- Equivalence characterization of `IsNGCADensity`. -/
theorem isNGCADensity_iff {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Matrix (Fin m) (Fin d) ℝ} {q : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsNGCADensity S T q ↔
      S.PosDef ∧ ContDiff ℝ 1 q ∧ (∀ x, 0 ≤ q (T.toEuclideanLin x)) ∧
        Integrable (ngcaDensity S T q) volume ∧ (∫ x, ngcaDensity S T q x = 1) ∧
        Integrable (fun x ↦ ngcaDensity S T q x • x) volume ∧
        (∫ x, ngcaDensity S T q x • x = 0) :=
  ⟨fun h ↦ ⟨h.posDef, h.contDiff_q, h.nonneg_q, h.integrable_density, h.integral_density_eq_one,
      h.integrable_moment, h.centered⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Nonnegativity of `ngcaDensity` under `IsNGCADensity`. -/
theorem IsNGCADensity.ngcaDensity_nonneg {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Matrix (Fin m) (Fin d) ℝ} {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsNGCADensity S T q) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ngcaDensity S T q x :=
  mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S x) (h.nonneg_q x)

/-- Continuity of `ngcaDensity` under `IsNGCADensity`. -/
theorem IsNGCADensity.continuous_ngcaDensity {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Matrix (Fin m) (Fin d) ℝ} {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsNGCADensity S T q) :
    Continuous (ngcaDensity S T q) := by
  have hpdf : Continuous (TauCeti.Probability.multivariateGaussianPDFReal 0 S) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hlin : Continuous S⁻¹.toEuclideanLin := S⁻¹.toEuclideanLin.continuous_of_finiteDimensional
    fun_prop
  have hq : Continuous (fun x ↦ q (T.toEuclideanLin x)) :=
    h.contDiff_q.continuous.comp T.toEuclideanLin.continuous_of_finiteDimensional
  exact hpdf.mul hq

/-- The probability measure on `EuclideanSpace ℝ (Fin d)` weighted by `ngcaDensity S T q` with
respect to Lebesgue measure. -/
def ngcaMeasure {d m : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin m) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ngcaDensity S T q x)

theorem ngcaMeasure_def {d m : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin m) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) :
    ngcaMeasure S T q = volume.withDensity fun x ↦ ENNReal.ofReal (ngcaDensity S T q x) :=
  (rfl)

@[simp, grind =]
theorem ngcaMeasure_apply {d m : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin m) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    ngcaMeasure S T q s = ∫⁻ x in s, ENNReal.ofReal (ngcaDensity S T q x) :=
  withDensity_apply _ hs

/-- Under `IsNGCADensity`, `ngcaMeasure S T q` is a probability measure. -/
theorem IsNGCADensity.isProbabilityMeasure {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Matrix (Fin m) (Fin d) ℝ} {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsNGCADensity S T q) :
    IsProbabilityMeasure (ngcaMeasure S T q) := by
  refine ⟨?_⟩
  rw [ngcaMeasure_apply S T q MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable_density
      (ae_of_all _ h.ngcaDensity_nonneg),
    h.integral_density_eq_one, ENNReal.ofReal_one]

/-- Expectation against `ngcaMeasure S T q` equals Lebesgue integration weighted by
`ngcaDensity S T q`. -/
theorem IsNGCADensity.integral_ngcaMeasure {d m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Matrix (Fin m) (Fin d) ℝ} {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsNGCADensity S T q) (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, g x ∂(ngcaMeasure S T q) = ∫ x, ngcaDensity S T q x • g x :=
  TauCeti.Probability.integral_withDensity_ofReal
    h.continuous_ngcaDensity.measurable.aemeasurable
    (ae_of_all _ h.ngcaDensity_nonneg) g

/-- Under `IsNGCADensity`, the identity random vector has zero expectation under `ngcaMeasure`. -/
theorem IsNGCADensity.integral_id_ngcaMeasure {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Matrix (Fin m) (Fin d) ℝ} {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsNGCADensity S T q) :
    ∫ x, x ∂(ngcaMeasure S T q) = 0 := by
  rw [h.integral_ngcaMeasure, h.centered]

/-! ### 2. Orthogonal Projector Matrix and Subspace Estimation Error Criterion -/

/-- The `d × d` matrix representing the Euclidean orthogonal projector `Π*` onto a subspace
`ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))` with respect to the standard orthonormal basis. -/
def orthoProjMatrix {d : ℕ} (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis ℐ.starProjection.toLinearMap

theorem orthoProjMatrix_def {d : ℕ} (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthoProjMatrix ℐ = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis ℐ.starProjection.toLinearMap :=
  (rfl)

/-- Action of `orthoProjMatrix ℐ` on `EuclideanSpace ℝ (Fin d)` recovers `ℐ.starProjection`. -/
@[simp, grind =]
theorem toEuclideanLin_orthoProjMatrix {d : ℕ}
    (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (orthoProjMatrix ℐ).toEuclideanLin x = ℐ.starProjection x := by
  rw [orthoProjMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_toMatrix, ContinuousLinearMap.coe_coe]

/-- Entrywise inner-product formula for `orthoProjMatrix ℐ`. -/
theorem orthoProjMatrix_apply {d : ℕ}
    (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    orthoProjMatrix ℐ i j =
      ⟪(EuclideanSpace.basisFun (Fin d) ℝ) i,
        ℐ.starProjection ((EuclideanSpace.basisFun (Fin d) ℝ) j)⟫ := by
  rw [orthoProjMatrix_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.coe_coe]

/-- Symmetry of the orthogonal projection matrix `Π*`. -/
theorem isSymm_orthoProjMatrix {d : ℕ} (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (orthoProjMatrix ℐ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, orthoProjMatrix_apply, orthoProjMatrix_apply,
    real_inner_comm, ℐ.inner_starProjection_left_eq_right]

/-- Hermitianness (symmetry over `ℝ`) of `orthoProjMatrix ℐ`. -/
theorem isHermitian_orthoProjMatrix {d : ℕ} (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (orthoProjMatrix ℐ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_orthoProjMatrix ℐ)

/-- Idempotence `(Π*)^2 = Π*` of `orthoProjMatrix ℐ`. -/
@[simp, grind =]
theorem orthoProjMatrix_mul_self {d : ℕ} (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthoProjMatrix ℐ * orthoProjMatrix ℐ = orthoProjMatrix ℐ := by
  rw [orthoProjMatrix_def, ← LinearMap.toMatrix_comp]
  congr 1
  ext x
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem ℐ x)]

/-- Matrix of the orthogonal complement projector `I - Π*`. -/
@[simp, grind =]
theorem orthoProjMatrix_orthogonal {d : ℕ} (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthoProjMatrix ℐᗮ = 1 - orthoProjMatrix ℐ := by
  rw [orthoProjMatrix_def, orthoProjMatrix_def, Submodule.starProjection_orthogonal,
    ContinuousLinearMap.toLinearMap_sub, map_sub]
  congr 1
  exact LinearMap.toMatrix_id _

/-- The trace of the orthogonal projection matrix `orthoProjMatrix ℐ` equals `finrank ℝ ℐ`. -/
@[simp, grind =]
theorem trace_orthoProjMatrix {d : ℕ} (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (orthoProjMatrix ℐ).trace = (Module.finrank ℝ ℐ : ℝ) := by
  rw [orthoProjMatrix_def, ← LinearMap.trace_eq_matrix_trace]
  let bℐ := stdOrthonormalBasis ℝ ℐ
  rw [bℐ.starProjection_eq_sum_rankOne, ContinuousLinearMap.toLinearMap_sum, map_sum]
  simp_rw [InnerProductSpace.trace_rankOne]
  have hterm : ∀ i : Fin (Module.finrank ℝ ℐ),
      ⟪(bℐ i : EuclideanSpace ℝ (Fin d)), (bℐ i : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, bℐ.orthonormal.1 i, one_pow]
  simp_rw [hterm]
  simp

section SubspaceError

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius projection error `ε(ℐ, ℐ_hat) = ‖Π̂ - Π*‖_F^2` between two subspaces of
`EuclideanSpace ℝ (Fin d)`. -/
def subspaceError {d : ℕ} (ℐ ℐ_hat : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ‖orthoProjMatrix ℐ_hat - orthoProjMatrix ℐ‖ ^ 2

theorem subspaceError_def {d : ℕ} (ℐ ℐ_hat : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceError ℐ ℐ_hat = ‖orthoProjMatrix ℐ_hat - orthoProjMatrix ℐ‖ ^ 2 :=
  (rfl)

@[simp, grind =]
theorem subspaceError_self {d : ℕ} (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceError ℐ ℐ = 0 := by
  rw [subspaceError_def, sub_self, norm_zero, sq, mul_zero]

theorem subspaceError_nonneg {d : ℕ} (ℐ ℐ_hat : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    0 ≤ subspaceError ℐ ℐ_hat :=
  sq_nonneg _

theorem subspaceError_comm {d : ℕ} (ℐ ℐ_hat : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceError ℐ ℐ_hat = subspaceError ℐ_hat ℐ := by
  rw [subspaceError_def, subspaceError_def, norm_sub_rev]

/-- Squared Frobenius norm of any symmetric real matrix equals the trace of its square. -/
private theorem frobenius_norm_sq_eq_trace_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) :
    ‖A‖ ^ 2 = (A ^ 2).trace := by
  have hsum : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : A j i = A i j := hA.apply i j
  rw [hsym, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]

/-- Trace representation `ε(ℐ, ℐ_hat) = Tr[(Π̂ - Π*)^2]` of the subspace estimation error. -/
theorem subspaceError_eq_trace_sq {d : ℕ}
    (ℐ ℐ_hat : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceError ℐ ℐ_hat = ((orthoProjMatrix ℐ_hat - orthoProjMatrix ℐ) ^ 2).trace :=
  frobenius_norm_sq_eq_trace_sq ((isSymm_orthoProjMatrix ℐ_hat).sub (isSymm_orthoProjMatrix ℐ))

end SubspaceError

/-! ### 3. Multivariate Integration by Parts and Population Subspace Approximation -/

/-- Population gradient vector `β(ψ) = ∫ ρ(x) ∇ψ(x) dx` in `EuclideanSpace ℝ (Fin d)`. -/
def populationBeta {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, ρ x • ∇ ψ x

theorem populationBeta_def {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    populationBeta ρ ψ = ∫ x, ρ x • ∇ ψ x :=
  (rfl)

/-- Population first-moment vector `γ(ψ) = ∫ (ρ(x) ψ(x)) x dx` in `EuclideanSpace ℝ (Fin d)`. -/
def populationGamma {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, (ρ x * ψ x) • x

theorem populationGamma_def {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    populationGamma ρ ψ = ∫ x, (ρ x * ψ x) • x :=
  (rfl)

/-- Under `IsNGCADensity`, `populationBeta` equals the `ngcaMeasure`-expectation `𝔼[∇ψ(X)]`. -/
theorem IsNGCADensity.populationBeta_eq_integral {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Matrix (Fin m) (Fin d) ℝ} {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsNGCADensity S T q) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    populationBeta (ngcaDensity S T q) ψ = ∫ x, ∇ ψ x ∂(ngcaMeasure S T q) :=
  (h.integral_ngcaMeasure (∇ ψ)).symm

/-- Under `IsNGCADensity`, `populationGamma` equals the `ngcaMeasure`-expectation `𝔼[ψ(X) X]`. -/
theorem IsNGCADensity.populationGamma_eq_integral {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Matrix (Fin m) (Fin d) ℝ} {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsNGCADensity S T q) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    populationGamma (ngcaDensity S T q) ψ = ∫ x, ψ x • x ∂(ngcaMeasure S T q) := by
  rw [h.integral_ngcaMeasure, populationGamma_def]
  simp_rw [smul_smul]

/-- Fréchet derivative of the centered multivariate normal density `φ_{0, S}` with symmetric `S`:
`fderiv ℝ φ_{0, S} x v = -⟪S⁻¹ x, v⟫ φ_{0, S}(x)`. -/
private theorem hasFDerivAt_multivariateGaussianPDFReal_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (TauCeti.Probability.multivariateGaussianPDFReal 0 S)
      ((-TauCeti.Probability.multivariateGaussianPDFReal 0 S x) •
        toDual ℝ (EuclideanSpace ℝ (Fin d)) (S⁻¹.toEuclideanLin x)) x := by
  have hSinvSymm : S⁻¹.IsSymm := hS.isHermitian.inv.isSymm
  have hSinvAdj : ∀ u w : EuclideanSpace ℝ (Fin d),
      ⟪u, S⁻¹.toEuclideanLin w⟫ = ⟪S⁻¹.toEuclideanLin u, w⟫ := by
    intro u w
    rw [real_inner_comm, inner_toEuclideanLin_left, hSinvSymm.eq, real_inner_comm]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, S⁻¹.toEuclideanLin y⟫)
      ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d)) (S⁻¹.toEuclideanLin x)) x := by
    have hraw := (hasFDerivAt_id x).inner ℝ L.hasFDerivAt
    refine hraw.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, L,
      LinearMap.coe_toContinuousLinearMap', smul_apply, toDual_apply_apply, smul_eq_mul]
    rw [hSinvAdj x v, real_inner_comm v]
    ring
  have hexp_arg : HasFDerivAt (fun y ↦ -⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ / 2)
      (-toDual ℝ (EuclideanSpace ℝ (Fin d)) (S⁻¹.toEuclideanLin x)) x := by
    have hsub : (fun y : EuclideanSpace ℝ (Fin d) ↦ -⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ / 2) =
        fun y ↦ -(1 / 2 : ℝ) * ⟪y, S⁻¹.toEuclideanLin y⟫ := by
      ext y
      simp only [sub_zero]
      ring
    rw [hsub]
    refine (hquad.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, toDual_apply_apply, smul_eq_mul]
    ring
  let C : ℝ := (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hpdf_eq : TauCeti.Probability.multivariateGaussianPDFReal 0 S =
      fun y ↦ C * Real.exp (-⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ / 2) := by
    ext y
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hmain := hexp_arg.exp.const_mul C
  refine (hpdf_eq.symm ▸ hmain).congr_fderiv ?_
  ext v
  simp only [smul_apply, neg_apply, toDual_apply_apply, smul_eq_mul]
  rw [hpdf_eq]
  ring

/-- Fréchet derivative of `ngcaDensity S T q` along any direction `v`. -/
theorem fderiv_ngcaDensity_apply {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (T : Matrix (Fin m) (Fin d) ℝ) {q : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q (T.toEuclideanLin x))
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (ngcaDensity S T q) x v =
      -⟪S⁻¹.toEuclideanLin x, v⟫ * ngcaDensity S T q x +
        TauCeti.Probability.multivariateGaussianPDFReal 0 S x *
          ⟪Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)), v⟫ := by
  have h1 := hasFDerivAt_multivariateGaussianPDFReal_zero hS x
  have h2 := hasFDerivAt_comp_toEuclideanLin T hq
  have hprod : HasFDerivAt (ngcaDensity S T q) _ x := h1.mul h2
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', toDual_apply_apply, smul_eq_mul, ngcaDensity_apply]
  have hgrad_inner : fderiv ℝ q (T.toEuclideanLin x) (T.toEuclideanLin v) =
      ⟪Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)), v⟫ := by
    rw [← inner_gradient_left, real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]
  rw [hgrad_inner]
  ring

/-- A Bochner integral of an integrable vector-valued function taking values in a submodule of
`EuclideanSpace ℝ (Fin d)` belongs to that submodule. -/
private theorem integral_mem_submodule {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {f : α → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x, f x ∈ U) :
    ∫ x, f x ∂μ ∈ U := by
  rw [← U.starProjection_eq_self_iff]
  by_cases hint : Integrable f μ
  · rw [← U.starProjection.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact U.starProjection_eq_self_iff.mpr (hf x)
  · rw [integral_undef hint, map_zero]

/-- Automatic integrability of `x ↦ ngcaDensity S T q x * ψ x` from continuity of `ψ` and
integrability of the first moment `x ↦ (ngcaDensity S T q x * ψ x) • x`. -/
private theorem integrable_ngcaDensity_mul_of_moment {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (h : IsNGCADensity S T q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ)
    (hint_gamma : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume) :
    Integrable (fun x ↦ ngcaDensity S T q x * ψ x) volume := by
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
      hψ.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  refine ((h.integrable_density.mul_const M₀).add hint_gamma.norm).mono'
    (h.continuous_ngcaDensity.aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hρ_nn : 0 ≤ ngcaDensity S T q x := h.ngcaDensity_nonneg x
  by_cases hx : ‖x‖ ≤ 1
  · have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      mem_closedBall_zero_iff.mpr hx
    have hψx : |ψ x| ≤ M₀ := (Real.norm_eq_abs (ψ x) ▸ hM x hx_mem).trans (le_max_left M 0)
    have h1 : ‖ngcaDensity S T q x * ψ x‖ ≤ ngcaDensity S T q x * M₀ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ_nn]
      exact mul_le_mul_of_nonneg_left hψx hρ_nn
    exact h1.trans (le_add_of_nonneg_right (norm_nonneg _))
  · have h2 : ‖ngcaDensity S T q x * ψ x‖ ≤ ‖(ngcaDensity S T q x * ψ x) • x‖ := by
      rw [norm_smul]
      exact le_mul_of_one_le_right (norm_nonneg _) (not_le.mp hx).le
    exact h2.trans (le_add_of_nonneg_left (mul_nonneg hρ_nn hM₀))

/-- Exact multivariate integration-by-parts decomposition for `populationBeta` under an NGCA
density:
`β(ψ) + ∫ (φ_{0, S}(x) ψ(x)) Tᵀ ∇q(T x) dx = S⁻¹ γ(ψ)`. -/
theorem populationBeta_add_integral_eq_inv_populationGamma {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (h : IsNGCADensity S T q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Differentiable ℝ ψ)
    (hint_gamma : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume)
    (hint_beta : Integrable (fun x ↦ ngcaDensity S T q x • ∇ ψ x) volume)
    (hint_qgrad : Integrable (fun x ↦
      (TauCeti.Probability.multivariateGaussianPDFReal 0 S x * ψ x) •
        Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x))) volume) :
    populationBeta (ngcaDensity S T q) ψ +
      ∫ x, (TauCeti.Probability.multivariateGaussianPDFReal 0 S x * ψ x) •
        Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)) =
      S⁻¹.toEuclideanLin (populationGamma (ngcaDensity S T q) ψ) := by
  have hint_prod : Integrable (fun x ↦ ngcaDensity S T q x * ψ x) volume :=
    integrable_ngcaDensity_mul_of_moment h hψ.continuous hint_gamma
  have hqdiff : Differentiable ℝ q := h.contDiff_q.differentiable one_ne_zero
  have hρdiff : Differentiable ℝ (ngcaDensity S T q) := fun x ↦
    (hasFDerivAt_multivariateGaussianPDFReal_zero h.posDef x).differentiableAt.mul
      (hasFDerivAt_comp_toEuclideanLin T (hqdiff (T.toEuclideanLin x))).differentiableAt
  let L_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hSinv_int : S⁻¹.toEuclideanLin (populationGamma (ngcaDensity S T q) ψ) =
      ∫ x, (ngcaDensity S T q x * ψ x) • S⁻¹.toEuclideanLin x := by
    change L_inv (∫ x, (ngcaDensity S T q x * ψ x) • x) = _
    rw [← L_inv.integral_comp_comm hint_gamma]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [L_inv, LinearMap.coe_toContinuousLinearMap', map_smul]
  rw [hSinv_int]
  apply ext_inner_right ℝ
  intro v
  let lv : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ v
  have hadd_int : ⟪populationBeta (ngcaDensity S T q) ψ +
      ∫ x, (TauCeti.Probability.multivariateGaussianPDFReal 0 S x * ψ x) •
        Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)), v⟫ =
      (∫ x, ngcaDensity S T q x * fderiv ℝ ψ x v) +
        ∫ x, (TauCeti.Probability.multivariateGaussianPDFReal 0 S x * ψ x) *
          ⟪Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)), v⟫ := by
    rw [real_inner_comm, inner_add_right]
    congr 1
    · change lv (∫ x, ngcaDensity S T q x • ∇ ψ x) = _
      rw [← lv.integral_comp_comm hint_beta]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [lv, innerSL_apply_apply, real_inner_smul_right, inner_gradient_right,
        RCLike.conj_to_real]
    · change lv (∫ x, (TauCeti.Probability.multivariateGaussianPDFReal 0 S x * ψ x) •
          Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x))) = _
      rw [← lv.integral_comp_comm hint_qgrad]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [lv, innerSL_apply_apply, real_inner_smul_right, real_inner_comm v]
  rw [hadd_int]
  have hint_Sinv : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • S⁻¹.toEuclideanLin x)
      volume := by
    refine (L_inv.integrable_comp hint_gamma).congr (ae_of_all _ fun x ↦ ?_)
    simp only [L_inv, LinearMap.coe_toContinuousLinearMap', map_smul]
  have hrhs_int : ⟪∫ x, (ngcaDensity S T q x * ψ x) • S⁻¹.toEuclideanLin x, v⟫ =
      ∫ x, (ngcaDensity S T q x * ψ x) * ⟪S⁻¹.toEuclideanLin x, v⟫ := by
    rw [real_inner_comm]
    change lv (∫ x, (ngcaDensity S T q x * ψ x) • S⁻¹.toEuclideanLin x) = _
    rw [← lv.integral_comp_comm hint_Sinv]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [lv, innerSL_apply_apply, real_inner_smul_right, real_inner_comm v]
  rw [hrhs_int]
  have hint_fg' : Integrable (fun x ↦ ngcaDensity S T q x * fderiv ℝ ψ x v) volume := by
    refine (lv.integrable_comp hint_beta).congr (ae_of_all _ fun x ↦ ?_)
    simp only [lv, innerSL_apply_apply, real_inner_smul_right, inner_gradient_right,
      RCLike.conj_to_real]
  have hint_term1 : Integrable
      (fun x ↦ (ngcaDensity S T q x * ψ x) * ⟪S⁻¹.toEuclideanLin x, v⟫) volume := by
    refine (lv.integrable_comp hint_Sinv).congr (ae_of_all _ fun x ↦ ?_)
    simp only [lv, innerSL_apply_apply, real_inner_smul_right, real_inner_comm v]
  have hint_term2 : Integrable
      (fun x ↦ (TauCeti.Probability.multivariateGaussianPDFReal 0 S x * ψ x) *
        ⟪Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)), v⟫) volume := by
    refine (lv.integrable_comp hint_qgrad).congr (ae_of_all _ fun x ↦ ?_)
    simp only [lv, innerSL_apply_apply, real_inner_smul_right, real_inner_comm v]
  have hf'g_eq : (fun x ↦ fderiv ℝ (ngcaDensity S T q) x v * ψ x) = fun x ↦
      (TauCeti.Probability.multivariateGaussianPDFReal 0 S x * ψ x) *
        ⟪Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)), v⟫ -
        (ngcaDensity S T q x * ψ x) * ⟪S⁻¹.toEuclideanLin x, v⟫ := by
    ext x
    rw [fderiv_ngcaDensity_apply h.posDef T (hqdiff (T.toEuclideanLin x)) v]
    ring
  have hint_f'g : Integrable (fun x ↦ fderiv ℝ (ngcaDensity S T q) x v * ψ x) volume := by
    rw [hf'g_eq]
    exact hint_term2.sub hint_term1
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hint_f'g hint_fg' hint_prod (fun x _ ↦ hρdiff x) (fun x _ ↦ hψ x)
  rw [hibp, hf'g_eq, integral_sub hint_term2 hint_term1]
  ring

/-- Orthogonal-complement integration-by-parts identity: along every direction orthogonal to
`targetSubspace T`, the unknown `∇q(T x)` term vanishes identically, yielding
`(I - Π*) β(ψ) = (I - Π*) (S⁻¹ γ(ψ))` without any integrability condition on `∇q`. -/
theorem starProjection_orthogonal_populationBeta_eq {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (h : IsNGCADensity S T q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Differentiable ℝ ψ)
    (hint_gamma : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume)
    (hint_beta : Integrable (fun x ↦ ngcaDensity S T q x • ∇ ψ x) volume) :
    (targetSubspace T)ᗮ.starProjection (populationBeta (ngcaDensity S T q) ψ) =
      (targetSubspace T)ᗮ.starProjection
        (S⁻¹.toEuclideanLin (populationGamma (ngcaDensity S T q) ψ)) := by
  have hint_prod : Integrable (fun x ↦ ngcaDensity S T q x * ψ x) volume :=
    integrable_ngcaDensity_mul_of_moment h hψ.continuous hint_gamma
  have hqdiff : Differentiable ℝ q := h.contDiff_q.differentiable one_ne_zero
  have hρdiff : Differentiable ℝ (ngcaDensity S T q) := fun x ↦
    (hasFDerivAt_multivariateGaussianPDFReal_zero h.posDef x).differentiableAt.mul
      (hasFDerivAt_comp_toEuclideanLin T (hqdiff (T.toEuclideanLin x))).differentiableAt
  let L_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hSinv_int : S⁻¹.toEuclideanLin (populationGamma (ngcaDensity S T q) ψ) =
      ∫ x, (ngcaDensity S T q x * ψ x) • S⁻¹.toEuclideanLin x := by
    change L_inv (∫ x, (ngcaDensity S T q x * ψ x) • x) = _
    rw [← L_inv.integral_comp_comm hint_gamma]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [L_inv, LinearMap.coe_toContinuousLinearMap', map_smul]
  have hint_Sinv : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • S⁻¹.toEuclideanLin x)
      volume := by
    refine (L_inv.integrable_comp hint_gamma).congr (ae_of_all _ fun x ↦ ?_)
    simp only [L_inv, LinearMap.coe_toContinuousLinearMap', map_smul]
  apply ext_inner_right ℝ
  intro w
  rw [(targetSubspace T)ᗮ.inner_starProjection_left_eq_right,
    (targetSubspace T)ᗮ.inner_starProjection_left_eq_right, hSinv_int]
  set v : EuclideanSpace ℝ (Fin d) := (targetSubspace T)ᗮ.starProjection w
  have hv_mem : v ∈ (targetSubspace T)ᗮ := Submodule.starProjection_apply_mem _ w
  let lv : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ v
  have hlhs_int : ⟪populationBeta (ngcaDensity S T q) ψ, v⟫ =
      ∫ x, ngcaDensity S T q x * fderiv ℝ ψ x v := by
    rw [real_inner_comm]
    change lv (∫ x, ngcaDensity S T q x • ∇ ψ x) = _
    rw [← lv.integral_comp_comm hint_beta]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [lv, innerSL_apply_apply, real_inner_smul_right, inner_gradient_right,
      RCLike.conj_to_real]
  have hrhs_int : ⟪∫ x, (ngcaDensity S T q x * ψ x) • S⁻¹.toEuclideanLin x, v⟫ =
      ∫ x, (ngcaDensity S T q x * ψ x) * ⟪S⁻¹.toEuclideanLin x, v⟫ := by
    rw [real_inner_comm]
    change lv (∫ x, (ngcaDensity S T q x * ψ x) • S⁻¹.toEuclideanLin x) = _
    rw [← lv.integral_comp_comm hint_Sinv]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [lv, innerSL_apply_apply, real_inner_smul_right, real_inner_comm v]
  rw [hlhs_int, hrhs_int]
  have hint_fg' : Integrable (fun x ↦ ngcaDensity S T q x * fderiv ℝ ψ x v) volume := by
    refine (lv.integrable_comp hint_beta).congr (ae_of_all _ fun x ↦ ?_)
    simp only [lv, innerSL_apply_apply, real_inner_smul_right, inner_gradient_right,
      RCLike.conj_to_real]
  have hint_term1 : Integrable
      (fun x ↦ (ngcaDensity S T q x * ψ x) * ⟪S⁻¹.toEuclideanLin x, v⟫) volume := by
    refine (lv.integrable_comp hint_Sinv).congr (ae_of_all _ fun x ↦ ?_)
    simp only [lv, innerSL_apply_apply, real_inner_smul_right, real_inner_comm v]
  have hf'g_eq : (fun x ↦ fderiv ℝ (ngcaDensity S T q) x v * ψ x) = fun x ↦
      -((ngcaDensity S T q x * ψ x) * ⟪S⁻¹.toEuclideanLin x, v⟫) := by
    ext x
    have horth : ⟪Tᵀ.toEuclideanLin (∇ q (T.toEuclideanLin x)), v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' (targetSubspace T) v).mp hv_mem _
        (toEuclideanLin_transpose_mem_targetSubspace T _)
    rw [fderiv_ngcaDensity_apply h.posDef T (hqdiff (T.toEuclideanLin x)) v, horth]
    ring
  have hint_f'g : Integrable (fun x ↦ fderiv ℝ (ngcaDensity S T q) x v * ψ x) volume := by
    rw [hf'g_eq]
    exact hint_term1.neg
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hint_f'g hint_fg' hint_prod (fun x _ ↦ hρdiff x) (fun x _ ↦ hψ x)
  rw [hibp, hf'g_eq, integral_neg, neg_neg]

/-- **Population target-subspace approximation**: for any continuously differentiable test function
`ψ` with integrable `β(ψ)` and `γ(ψ)` under an NGCA density, there exists a vector
`β ∈ targetSubspace T` such that
`‖populationBeta (ngcaDensity S T q) ψ - β‖ ≤ ‖S⁻¹ (populationGamma (ngcaDensity S T q) ψ)‖`. -/
theorem exists_mem_targetSubspace_norm_populationBeta_sub_le {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (h : IsNGCADensity S T q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hint_gamma : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume)
    (hint_beta : Integrable (fun x ↦ ngcaDensity S T q x • ∇ ψ x) volume) :
    ∃ β ∈ targetSubspace T,
      ‖populationBeta (ngcaDensity S T q) ψ - β‖ ≤
        ‖S⁻¹.toEuclideanLin (populationGamma (ngcaDensity S T q) ψ)‖ := by
  refine ⟨(targetSubspace T).starProjection (populationBeta (ngcaDensity S T q) ψ),
    Submodule.starProjection_apply_mem _ _, ?_⟩
  have hsub : populationBeta (ngcaDensity S T q) ψ -
      (targetSubspace T).starProjection (populationBeta (ngcaDensity S T q) ψ) =
      (targetSubspace T)ᗮ.starProjection (populationBeta (ngcaDensity S T q) ψ) := by
    rw [sub_eq_iff_eq_add', ← eq_starProjection_add_orthogonal]
  rw [hsub, starProjection_orthogonal_populationBeta_eq h (hψ.differentiable one_ne_zero)
    hint_gamma hint_beta]
  exact (targetSubspace T)ᗮ.norm_starProjection_apply_le _

/-- If `populationGamma (ngcaDensity S T q) ψ = 0` (`𝔼[X ψ(X)] = 0`), then
`populationBeta (ngcaDensity S T q) ψ = 𝔼[∇ψ(X)]` belongs directly to `targetSubspace T`. -/
theorem populationBeta_mem_targetSubspace_of_populationGamma_eq_zero {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (h : IsNGCADensity S T q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hint_gamma : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume)
    (hint_beta : Integrable (fun x ↦ ngcaDensity S T q x • ∇ ψ x) volume)
    (hγ : populationGamma (ngcaDensity S T q) ψ = 0) :
    populationBeta (ngcaDensity S T q) ψ ∈ targetSubspace T := by
  obtain ⟨β, hβ_mem, hβ_le⟩ := exists_mem_targetSubspace_norm_populationBeta_sub_le h hψ
    hint_gamma hint_beta
  rw [hγ, map_zero, norm_zero, norm_le_zero_iff, sub_eq_zero] at hβ_le
  rwa [hβ_le]

/-- Orthogonal residual bound `‖(I - Π*) β(ψ)‖ ≤ ‖S⁻¹ γ(ψ)‖` onto the orthogonal complement of
`targetSubspace T`. -/
theorem norm_orthogonalProjection_populationBeta_le {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (h : IsNGCADensity S T q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hint_gamma : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume)
    (hint_beta : Integrable (fun x ↦ ngcaDensity S T q x • ∇ ψ x) volume) :
    ‖(targetSubspace T)ᗮ.starProjection (populationBeta (ngcaDensity S T q) ψ)‖ ≤
      ‖S⁻¹.toEuclideanLin (populationGamma (ngcaDensity S T q) ψ)‖ := by
  rw [starProjection_orthogonal_populationBeta_eq h (hψ.differentiable one_ne_zero)
    hint_gamma hint_beta]
  exact (targetSubspace T)ᗮ.norm_starProjection_apply_le _

/-- Operator-norm form `‖(I - Π*) β(ψ)‖ ≤ ‖S⁻¹.toEuclideanCLM‖ * ‖γ(ψ)‖` of the orthogonal
residual bound. -/
theorem norm_orthogonalProjection_populationBeta_le_opNorm_mul {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (h : IsNGCADensity S T q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hint_gamma : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume)
    (hint_beta : Integrable (fun x ↦ ngcaDensity S T q x • ∇ ψ x) volume) :
    ‖(targetSubspace T)ᗮ.starProjection (populationBeta (ngcaDensity S T q) ψ)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ *
        ‖populationGamma (ngcaDensity S T q) ψ‖ := by
  refine (norm_orthogonalProjection_populationBeta_le h hψ hint_gamma hint_beta).trans ?_
  have heq : S⁻¹.toEuclideanLin (populationGamma (ngcaDensity S T q) ψ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (populationGamma (ngcaDensity S T q) ψ) := rfl
  rw [heq]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Continuous gradient of any `C¹` scalar function on `EuclideanSpace ℝ (Fin d)`. -/
private theorem continuous_gradient_of_contDiff {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    Continuous (∇ f) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin k))).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- Automatic population target-subspace approximation for bounded `C¹` test functions `ψ` with
bounded gradient. -/
theorem exists_mem_targetSubspace_of_bounded_contDiff {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (h : IsNGCADensity S T q)
    {Cψ Cgψ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_bdd : ∀ x, |ψ x| ≤ Cψ) (hgψ_bdd : ∀ x, ‖∇ ψ x‖ ≤ Cgψ) :
    ∃ β ∈ targetSubspace T,
      ‖populationBeta (ngcaDensity S T q) ψ - β‖ ≤
        ‖S⁻¹.toEuclideanLin (populationGamma (ngcaDensity S T q) ψ)‖ := by
  have hρ_m : AEStronglyMeasurable (ngcaDensity S T q) volume :=
    h.continuous_ngcaDensity.aestronglyMeasurable
  have hψ_m : AEStronglyMeasurable ψ volume := hψ.continuous.aestronglyMeasurable
  have hgψ_m : AEStronglyMeasurable (∇ ψ) volume :=
    (continuous_gradient_of_contDiff hψ).aestronglyMeasurable
  have hint_gamma : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume := by
    refine (h.integrable_moment.norm.mul_const Cψ).mono'
      ((hρ_m.mul hψ_m).smul measurable_id.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |ngcaDensity S T q x| * |ψ x| * ‖x‖
        ≤ |ngcaDensity S T q x| * Cψ * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hψ_bdd x) (abs_nonneg _)) (norm_nonneg x)
      _ = |ngcaDensity S T q x| * ‖x‖ * Cψ := by ring
  have hint_beta : Integrable (fun x ↦ ngcaDensity S T q x • ∇ ψ x) volume := by
    refine (h.integrable_density.mul_const Cgψ).mono' (hρ_m.smul hgψ_m) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.ngcaDensity_nonneg x)]
    exact mul_le_mul_of_nonneg_left (hgψ_bdd x) (h.ngcaDensity_nonneg x)
  exact exists_mem_targetSubspace_norm_populationBeta_sub_le h hψ hint_gamma hint_beta

/-! ### 4. Linear Combinations, Empirical Estimators, Test Families, and Convex Projection -/

/-- Population linear-combination vector `β(c) = ∑ l, c_l η_l` with
`η_l = populationBeta ρ (h l)`. -/
def comboBeta {d L : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin L, c l • populationBeta ρ (h l)

theorem comboBeta_def {d L : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ) :
    comboBeta ρ h c = ∑ l : Fin L, c l • populationBeta ρ (h l) :=
  (rfl)

@[simp, grind =]
theorem comboBeta_zero {d L : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    comboBeta ρ h 0 = 0 := by
  simp [comboBeta_def]

/-- Population linear-combination moment `γ(c) = ∑ l, c_l γ_l` with
`γ_l = populationGamma ρ (h l)`. -/
def comboGamma {d L : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin L, c l • populationGamma ρ (h l)

theorem comboGamma_def {d L : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ) :
    comboGamma ρ h c = ∑ l : Fin L, c l • populationGamma ρ (h l) :=
  (rfl)

@[simp, grind =]
theorem comboGamma_zero {d L : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    comboGamma ρ h 0 = 0 := by
  simp [comboGamma_def]

/-- Gradient of a finite linear combination of differentiable scalar functions. -/
private theorem gradient_sum_mul {d L : ℕ} {h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ∀ l, Differentiable ℝ (h l)) (c : Fin L → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ ∑ l : Fin L, c l * h l y) x = ∑ l : Fin L, c l • ∇ (h l) x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, sum_inner]
  have hfderiv : HasFDerivAt (fun y ↦ ∑ l : Fin L, c l * h l y)
      (∑ l : Fin L, c l • fderiv ℝ (h l) x) x := by
    have hfn : (fun y ↦ ∑ l : Fin L, c l * h l y) = ∑ l : Fin L, fun y ↦ c l * h l y := by
      ext y; simp
    rw [hfn]
    exact HasFDerivAt.sum fun l _ ↦ (hh l x).hasFDerivAt.const_mul (c l)
  rw [hfderiv.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]

/-- Linearity of `populationGamma` for integrable moments:
`comboGamma ρ h c = populationGamma ρ (∑ l, c_l h_l)`. -/
theorem comboGamma_eq_populationGamma_sum {d L : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ)
    (hint : ∀ l, Integrable (fun x ↦ (ρ x * h l x) • x) volume) :
    comboGamma ρ h c = populationGamma ρ (fun x ↦ ∑ l : Fin L, c l * h l x) := by
  rw [comboGamma_def, populationGamma_def]
  simp_rw [populationGamma_def, ← integral_smul]
  rw [← integral_finsetSum Finset.univ (f := fun l a ↦ c l • (ρ a * h l a) • a)
    (fun l _ ↦ (hint l).smul (c l))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

/-- Linearity of `populationBeta` for differentiable test functions:
`comboBeta ρ h c = populationBeta ρ (∑ l, c_l h_l)`. -/
theorem comboBeta_eq_populationBeta_sum {d L : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ)
    (hh : ∀ l, Differentiable ℝ (h l))
    (hint : ∀ l, Integrable (fun x ↦ ρ x • ∇ (h l) x) volume) :
    comboBeta ρ h c = populationBeta ρ (fun x ↦ ∑ l : Fin L, c l * h l x) := by
  rw [comboBeta_def, populationBeta_def]
  simp_rw [populationBeta_def, ← integral_smul]
  rw [← integral_finsetSum Finset.univ (f := fun l a ↦ c l • ρ a • ∇ (h l) a)
    (fun l _ ↦ (hint l).smul (c l))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gradient_sum_mul hh c x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_comm]

/-- If `comboGamma (ngcaDensity S T q) h c = 0`, then `comboBeta (ngcaDensity S T q) h c` lies in
`targetSubspace T` for bounded `C¹` test functions `h_l` with bounded gradients. -/
theorem comboBeta_mem_targetSubspace_of_comboGamma_eq_zero {d m L : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (hngca : IsNGCADensity S T q)
    {Ch Cgh : ℝ} {h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ l, ContDiff ℝ 1 (h l))
    (hh_bdd : ∀ l x, |h l x| ≤ Ch) (hgh_bdd : ∀ l x, ‖∇ (h l) x‖ ≤ Cgh)
    {c : Fin L → ℝ} (hγ : comboGamma (ngcaDensity S T q) h c = 0) :
    comboBeta (ngcaDensity S T q) h c ∈ targetSubspace T := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ l : Fin L, c l * h l x
  have hψ : ContDiff ℝ 1 ψ := ContDiff.sum fun l _ ↦ contDiff_const.mul (hh l)
  have hhd : ∀ l, Differentiable ℝ (h l) := fun l ↦ (hh l).differentiable one_ne_zero
  have hψ_bdd : ∀ x, |ψ x| ≤ ∑ l : Fin L, |c l| * max Ch 0 := fun x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hh_bdd l x).trans (le_max_left _ _)) (abs_nonneg _)
  have hgψ_bdd : ∀ x, ‖∇ ψ x‖ ≤ ∑ l : Fin L, |c l| * max Cgh 0 := fun x ↦ by
    rw [show ψ = (fun y ↦ ∑ l : Fin L, c l * h l y) from rfl, gradient_sum_mul hhd c x]
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hgh_bdd l x).trans (le_max_left _ _)) (abs_nonneg _)
  have hρ_m : AEStronglyMeasurable (ngcaDensity S T q) volume :=
    hngca.continuous_ngcaDensity.aestronglyMeasurable
  have hint_gamma_l : ∀ l, Integrable (fun x ↦ (ngcaDensity S T q x * h l x) • x) volume :=
    fun l ↦ (hngca.integrable_moment.norm.mul_const (max Ch 0)).mono'
      ((hρ_m.mul (hh l).continuous.aestronglyMeasurable).smul measurable_id.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        calc |ngcaDensity S T q x| * |h l x| * ‖x‖
            ≤ |ngcaDensity S T q x| * max Ch 0 * ‖x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ((hh_bdd l x).trans (le_max_left _ _)) (abs_nonneg _))
                (norm_nonneg x)
          _ = |ngcaDensity S T q x| * ‖x‖ * max Ch 0 := by ring)
  have hint_beta_l : ∀ l, Integrable (fun x ↦ ngcaDensity S T q x • ∇ (h l) x) volume :=
    fun l ↦ (hngca.integrable_density.mul_const (max Cgh 0)).mono'
      (hρ_m.smul (continuous_gradient_of_contDiff (hh l)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hngca.ngcaDensity_nonneg x)]
        exact mul_le_mul_of_nonneg_left ((hgh_bdd l x).trans (le_max_left _ _))
          (hngca.ngcaDensity_nonneg x))
  rw [comboBeta_eq_populationBeta_sum _ h c hhd hint_beta_l]
  have hγψ : populationGamma (ngcaDensity S T q) ψ = 0 := by
    rw [← comboGamma_eq_populationGamma_sum _ h c hint_gamma_l, hγ]
  obtain ⟨β, hβ_mem, hβ_le⟩ := exists_mem_targetSubspace_of_bounded_contDiff
    hngca hψ hψ_bdd hgψ_bdd
  rw [hγψ, map_zero, norm_zero, norm_le_zero_iff, sub_eq_zero] at hβ_le
  rwa [hβ_le]

/-- Empirical moment vector `γ̂_l = N⁻¹ ∑ i, h(X_i) X_i`. -/
def empiricalGammaVec {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, h (X i) • X i

theorem empiricalGammaVec_def {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalGammaVec X h = (N : ℝ)⁻¹ • ∑ i : Fin N, h (X i) • X i :=
  (rfl)

/-- Empirical gradient average `η̂_l = N⁻¹ ∑ i, ∇h(X_i)`. -/
def empiricalEtaVec {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, ∇ h (X i)

theorem empiricalEtaVec_def {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalEtaVec X h = (N : ℝ)⁻¹ • ∑ i : Fin N, ∇ h (X i) :=
  (rfl)

/-- Empirical combination estimator `β̂(c) = ∑ l, c_l η̂_l`. -/
def empiricalBeta {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin L, c l • empiricalEtaVec X (h l)

theorem empiricalBeta_def {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ) :
    empiricalBeta X h c = ∑ l : Fin L, c l • empiricalEtaVec X (h l) :=
  (rfl)

@[simp, grind =]
theorem empiricalBeta_zero {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalBeta X h 0 = 0 := by
  simp [empiricalBeta_def]

theorem empiricalBeta_add {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c₁ c₂ : Fin L → ℝ) :
    empiricalBeta X h (c₁ + c₂) = empiricalBeta X h c₁ + empiricalBeta X h c₂ := by
  simp only [empiricalBeta_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem empiricalBeta_smul {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ) (c : Fin L → ℝ) :
    empiricalBeta X h (a • c) = a • empiricalBeta X h c := by
  simp only [empiricalBeta_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Empirical moment combination `γ̂(c) = ∑ l, c_l γ̂_l`. -/
def empiricalGamma {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin L, c l • empiricalGammaVec X (h l)

theorem empiricalGamma_def {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin L → ℝ) :
    empiricalGamma X h c = ∑ l : Fin L, c l • empiricalGammaVec X (h l) :=
  (rfl)

@[simp, grind =]
theorem empiricalGamma_zero {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalGamma X h 0 = 0 := by
  simp [empiricalGamma_def]

theorem empiricalGamma_add {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (c₁ c₂ : Fin L → ℝ) :
    empiricalGamma X h (c₁ + c₂) = empiricalGamma X h c₁ + empiricalGamma X h c₂ := by
  simp only [empiricalGamma_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem empiricalGamma_smul {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ) (c : Fin L → ℝ) :
    empiricalGamma X h (a • c) = a • empiricalGamma X h c := by
  simp only [empiricalGamma_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The `ℓ₁`-constrained feasible set `𝒞 = {c ∈ ℝ^L : ∑ l, |c_l| ≤ 1 ∧ γ̂(c) = 0}` for convex
projection. -/
def feasibleCoeffSet {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) : Set (Fin L → ℝ) :=
  {c | (∑ l : Fin L, |c l|) ≤ 1 ∧ empiricalGamma X h c = 0}

theorem feasibleCoeffSet_def {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    feasibleCoeffSet X h = {c | (∑ l : Fin L, |c l|) ≤ 1 ∧ empiricalGamma X h c = 0} :=
  (rfl)

@[simp, grind =]
theorem mem_feasibleCoeffSet_iff {d N L : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ} {c : Fin L → ℝ} :
    c ∈ feasibleCoeffSet X h ↔ (∑ l : Fin L, |c l|) ≤ 1 ∧ empiricalGamma X h c = 0 :=
  by rfl

/-- The zero coefficient vector always belongs to `feasibleCoeffSet X h`. -/
theorem zero_mem_feasibleCoeffSet {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    (0 : Fin L → ℝ) ∈ feasibleCoeffSet X h := by
  simp [mem_feasibleCoeffSet_iff]

/-- Nonemptiness of `feasibleCoeffSet X h`. -/
theorem nonempty_feasibleCoeffSet {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    (feasibleCoeffSet X h).Nonempty :=
  ⟨0, zero_mem_feasibleCoeffSet X h⟩

/-- Convexity of `feasibleCoeffSet X h`. -/
theorem convex_feasibleCoeffSet {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ (feasibleCoeffSet X h) := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab
  rw [mem_feasibleCoeffSet_iff] at hc₁ hc₂ ⊢
  refine ⟨?_, ?_⟩
  · calc ∑ l : Fin L, |(a • c₁ + b • c₂) l|
        ≤ ∑ l : Fin L, (a * |c₁ l| + b * |c₂ l|) :=
          Finset.sum_le_sum fun l _ ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact (abs_add_le _ _).trans_eq
              (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ = a * (∑ l : Fin L, |c₁ l|) + b * (∑ l : Fin L, |c₂ l|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hc₁.1 ha) (mul_le_mul_of_nonneg_left hc₂.1 hb)
      _ = 1 := by linarith
  · rw [empiricalGamma_add, empiricalGamma_smul, empiricalGamma_smul, hc₁.2, hc₂.2,
      smul_zero, smul_zero, add_zero]

/-- Compactness of `feasibleCoeffSet X h` in `Fin L → ℝ`. -/
theorem isCompact_feasibleCoeffSet {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCompact (feasibleCoeffSet X h) := by
  have hclosed : IsClosed (feasibleCoeffSet X h) := by
    have hcont1 : Continuous (fun c : Fin L → ℝ ↦ ∑ l : Fin L, |c l|) := by fun_prop
    have hcont2 : Continuous (empiricalGamma X h) := by
      rw [funext (empiricalGamma_def X h)]
      fun_prop
    exact (isClosed_le hcont1 continuous_const).inter (isClosed_eq hcont2 continuous_const)
  refine (isCompact_closedBall (0 : Fin L → ℝ) 1).of_isClosed_subset hclosed fun c hc ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ l)).trans hc.1

/-- Existence of an optimal coefficient vector `c_hat ∈ feasibleCoeffSet X h` solving the convex
projection problem `\argmin_{c ∈ 𝒞} ‖ξ - β̂(c)‖`. -/
theorem exists_isMinOn_convexProjection {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ c_hat ∈ feasibleCoeffSet X h,
      IsMinOn (fun c ↦ ‖ξ - empiricalBeta X h c‖) (feasibleCoeffSet X h) c_hat := by
  have hbeta : Continuous (empiricalBeta X h) := by
    rw [funext (empiricalBeta_def X h)]
    fun_prop
  have hcont : Continuous (fun c : Fin L → ℝ ↦ ‖ξ - empiricalBeta X h c‖) :=
    continuous_norm.comp (continuous_const.sub hbeta)
  exact (isCompact_feasibleCoeffSet X h).exists_isMinOn (nonempty_feasibleCoeffSet X h)
    hcont.continuousOn

/-- Hyperbolic tangent Gaussian-damped test function
`f(x, w) = tanh(⟪w, x⟫) exp(-α ‖x‖^2 / 2)`. -/
def tanhTestFun {d : ℕ} (α : ℝ) (w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.tanh ⟪w, x⟫ * Real.exp (-α * ‖x‖ ^ 2 / 2)

theorem tanhTestFun_def {d : ℕ} (α : ℝ) (w x : EuclideanSpace ℝ (Fin d)) :
    tanhTestFun α w x = Real.tanh ⟪w, x⟫ * Real.exp (-α * ‖x‖ ^ 2 / 2) :=
  (rfl)

@[simp, grind =]
theorem tanhTestFun_apply {d : ℕ} (α : ℝ) (w x : EuclideanSpace ℝ (Fin d)) :
    tanhTestFun α w x = Real.tanh ⟪w, x⟫ * Real.exp (-α * ‖x‖ ^ 2 / 2) :=
  (rfl)

/-- Joint `C^∞` smoothness of `tanhTestFun α` in `(w, x)`. -/
theorem contDiff_tanhTestFun {d : ℕ} (α : ℝ) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tanhTestFun α p.1 p.2) := by
  have h1 : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Real.tanh ⟪p.1, p.2⟫) :=
    Real.contDiff_tanh.comp (contDiff_fst.inner ℝ contDiff_snd)
  have h2 : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-α * ‖p.2‖ ^ 2 / 2)) :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).div_const 2)
  exact h1.mul h2

/-- Smoothness of `x ↦ tanhTestFun α w x` for fixed direction `w`. -/
theorem contDiff_tanhTestFun_right {d : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (tanhTestFun α w) := by
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.tanh ⟪w, x⟫) :=
    Real.contDiff_tanh.comp (contDiff_const.inner ℝ contDiff_id)
  have h2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-α * ‖x‖ ^ 2 / 2)) :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).div_const 2)
  exact h1.mul h2

/-- Asymmetric Gaussian-damped test function
`f(x, w) = (1 + ⟪w, x⟫^2)⁻¹ exp(⟪w, x⟫ - α ‖x‖^2 / 2)`. -/
def asymmGaussTestFun {d : ℕ} (α : ℝ) (w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ⟪w, x⟫ ^ 2)⁻¹ * Real.exp (⟪w, x⟫ - α * ‖x‖ ^ 2 / 2)

theorem asymmGaussTestFun_def {d : ℕ} (α : ℝ) (w x : EuclideanSpace ℝ (Fin d)) :
    asymmGaussTestFun α w x = (1 + ⟪w, x⟫ ^ 2)⁻¹ * Real.exp (⟪w, x⟫ - α * ‖x‖ ^ 2 / 2) :=
  (rfl)

@[simp, grind =]
theorem asymmGaussTestFun_apply {d : ℕ} (α : ℝ) (w x : EuclideanSpace ℝ (Fin d)) :
    asymmGaussTestFun α w x = (1 + ⟪w, x⟫ ^ 2)⁻¹ * Real.exp (⟪w, x⟫ - α * ‖x‖ ^ 2 / 2) :=
  (rfl)

/-- Joint `C^∞` smoothness of `asymmGaussTestFun α` in `(w, x)`. -/
theorem contDiff_asymmGaussTestFun {d : ℕ} (α : ℝ) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      asymmGaussTestFun α p.1 p.2) := by
  have hinner : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ⟪p.1, p.2⟫) :=
    contDiff_fst.inner ℝ contDiff_snd
  have h1 : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (1 + ⟪p.1, p.2⟫ ^ 2)⁻¹) :=
    (contDiff_const.add (hinner.pow 2)).inv fun p ↦ by positivity
  have h2 : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (⟪p.1, p.2⟫ - α * ‖p.2‖ ^ 2 / 2)) :=
    Real.contDiff_exp.comp
      (hinner.sub ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).div_const 2))
  exact h1.mul h2

/-- Smoothness of `x ↦ asymmGaussTestFun α w x` for fixed direction `w`. -/
theorem contDiff_asymmGaussTestFun_right {d : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (asymmGaussTestFun α w) := by
  have hinner : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫) :=
    contDiff_const.inner ℝ contDiff_id
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ⟪w, x⟫ ^ 2)⁻¹) :=
    (contDiff_const.add (hinner.pow 2)).inv fun x ↦ by positivity
  have h2 : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (⟪w, x⟫ - α * ‖x‖ ^ 2 / 2)) :=
    Real.contDiff_exp.comp
      (hinner.sub ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).div_const 2))
  exact h1.mul h2

/-! ### 5. Concrete Non-Gaussian Symmetric Mixture Witness (Model A on `ℝ²`) -/

/-- Projection matrix `T : Matrix (Fin 1) (Fin 2) ℝ` onto coordinate `0`: `T = [1, 0]`. -/
def modelAT : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

theorem modelAT_def : modelAT = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 :=
  (rfl)

@[simp, grind =]
theorem modelAT_apply (i : Fin 1) (j : Fin 2) :
    modelAT i j = if j = 0 then 1 else 0 :=
  (rfl)

/-- Non-Gaussian modulation factor `q(y) = exp(-9/2) cosh(3 y_0)` for the symmetric two-component
Gaussian mixture `0.5 φ_{-3, 1}(x_0) + 0.5 φ_{3, 1}(x_0)`. -/
def modelAQ (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-9 / 2) * Real.cosh (3 * y 0)

theorem modelAQ_def : modelAQ = fun y : EuclideanSpace ℝ (Fin 1) ↦
    Real.exp (-9 / 2) * Real.cosh (3 * y 0) :=
  (rfl)

@[simp, grind =]
theorem modelAQ_apply (y : EuclideanSpace ℝ (Fin 1)) :
    modelAQ y = Real.exp (-9 / 2) * Real.cosh (3 * y 0) :=
  (rfl)

/-- `modelAQ` is smooth of class `C^∞`. -/
theorem contDiff_modelAQ : ContDiff ℝ ⊤ modelAQ := by
  have heval : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul heval))

/-- `modelAQ` is strictly non-constant (`modelAQ 0 ≠ modelAQ e_0`). -/
theorem modelAQ_nonconstant :
    modelAQ 0 ≠ modelAQ (EuclideanSpace.single 0 1) := by
  rw [modelAQ_apply, modelAQ_apply]
  intro heq
  have hcosh := mul_left_cancel₀ (Real.exp_pos _).ne' heq
  have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  rw [PiLp.zero_apply, mul_zero, Real.cosh_zero, hs0, mul_one] at hcosh
  have hgt : (1 : ℝ) < Real.cosh 3 := by
    rw [Real.cosh_eq]
    have hp : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; norm_num
    have hne : Real.exp 3 - 1 ≠ 0 := sub_ne_zero.mpr (by simp)
    have hpos : 0 < (Real.exp 3 - 1) ^ 2 * Real.exp (-3) :=
      mul_pos (sq_pos_of_ne_zero hne) (Real.exp_pos (-3))
    have hexpand : (Real.exp 3 - 1) ^ 2 * Real.exp (-3) =
        Real.exp 3 * (Real.exp 3 * Real.exp (-3)) - 2 * (Real.exp 3 * Real.exp (-3)) +
          Real.exp (-3) := by ring
    rw [hp] at hexpand
    linarith
  linarith

/-- Evaluation `(modelAT.toEuclideanLin x) 0 = x 0`. -/
private theorem modelAT_toEuclideanLin_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (modelAT.toEuclideanLin x) 0 = x 0 := by
  have hlp : (modelAT.toEuclideanLin x).ofLp = modelAT.mulVec x.ofLp :=
    Matrix.ofLp_toLpLin 2 2 modelAT x
  change (modelAT.toEuclideanLin x).ofLp 0 = x.ofLp 0
  rw [hlp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [modelAT_apply]

/-- Pointwise identity identifying `ngcaDensity 1 modelAT modelAQ x` with the symmetric mixture
`0.5 φ_{(-3, 0), I}(x) + 0.5 φ_{(3, 0), I}(x)`. -/
private theorem ngcaDensity_modelA_eq_half_sum (x : EuclideanSpace ℝ (Fin 2)) :
    ngcaDensity (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ x =
      (1 / 2 : ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (EuclideanSpace.single 0 (-3)) 1 x +
      (1 / 2 : ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (EuclideanSpace.single 0 3) 1 x := by
  rw [ngcaDensity_apply, modelAQ_apply, modelAT_toEuclideanLin_zero]
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin,
    Matrix.det_one, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, sub_zero]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnorm0 : ⟪x, x⟫ = x 0 ^ 2 + x 1 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
  have hnorm_neg : ⟪x - EuclideanSpace.single 0 (-3), x - EuclideanSpace.single 0 (-3)⟫ =
      (x 0 + 3) ^ 2 + x 1 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.ofLp_single, Fin.isValue,
      RCLike.inner_apply, conj_trivial, Pi.single_eq_same, Pi.single_eq_of_ne h10, sub_zero]
    ring
  have hnorm_pos : ⟪x - EuclideanSpace.single 0 3, x - EuclideanSpace.single 0 3⟫ =
      (x 0 - 3) ^ 2 + x 1 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.ofLp_single, Fin.isValue,
      RCLike.inner_apply, conj_trivial, Pi.single_eq_same, Pi.single_eq_of_ne h10, sub_zero]
    ring
  rw [hnorm0, hnorm_neg, hnorm_pos, Real.cosh_eq]
  have hexp1 : Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) * Real.exp (-9 / 2) * Real.exp (3 * x 0) =
      Real.exp (-((x 0 - 3) ^ 2 + x 1 ^ 2) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) * Real.exp (-9 / 2) * Real.exp (-(3 * x 0)) =
      Real.exp (-((x 0 + 3) ^ 2 + x 1 ^ 2) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  set K : ℝ := (2 * π) ^ (-(2 : ℕ) / (2 : ℝ)) * (1 : ℝ) ^ (-(1 : ℝ) / 2)
  calc K * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) *
        (Real.exp (-9 / 2) * ((Real.exp (3 * x 0) + Real.exp (-(3 * x 0))) / 2))
      = (1 / 2) * K *
          (Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) * Real.exp (-9 / 2) * Real.exp (-(3 * x 0)) +
           Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) * Real.exp (-9 / 2) * Real.exp (3 * x 0)) := by ring
    _ = 1 / 2 * (K * Real.exp (-((x 0 + 3) ^ 2 + x 1 ^ 2) / 2)) +
          1 / 2 * (K * Real.exp (-((x 0 - 3) ^ 2 + x 1 ^ 2) / 2)) := by
        rw [hexp1, hexp2]; ring

/-- Helper: Lebesgue integral of `φ_{m, 1}` is `1` and its first moment is `m`. -/
private theorem integral_and_moment_multivariateGaussianPDFReal_one {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m 1) volume ∧
      (∫ x, TauCeti.Probability.multivariateGaussianPDFReal m 1 x = 1) ∧
      Integrable (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal m 1 x • x) volume ∧
      (∫ x, TauCeti.Probability.multivariateGaussianPDFReal m 1 x • x = m) := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hd_eq : multivariateGaussian m 1 = volume.withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m 1 x)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity h1 m,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hmeas : AEMeasurable (TauCeti.Probability.multivariateGaussianPDFReal m 1) volume :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m 1).aemeasurable
  have hnn := ae_of_all volume (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m 1)
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m 1) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hd_eq hmeas hnn
  have hint1 : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m 1 x = 1 := by
    have hprob : (multivariateGaussian m 1).real Set.univ = 1 := probReal_univ
    rw [hd_eq, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m 1))
      MeasurableSet.univ hmeas.restrict, Measure.restrict_univ] at hprob
    exact hprob
  have hid_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (multivariateGaussian m 1) :=
    IsGaussian.integrable_id
  rw [hd_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn] at hid_int
  have hmean : ∫ x, x ∂(multivariateGaussian m 1) = m := integral_id_multivariateGaussian
  rw [hd_eq, TauCeti.Probability.integral_withDensity_ofReal hmeas hnn] at hmean
  exact ⟨hint, hint1, hid_int, hmean⟩

/-- **Intended-domain non-vacuity witness**: the 2D symmetric Gaussian mixture (Model A,
`ρ(x) = φ_{0, I}(x) exp(-9/2) cosh(3 x_0)`) satisfies all axioms of `IsNGCADensity`. -/
theorem isNGCADensity_modelA_fin2 :
    IsNGCADensity (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ := by
  let m₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-3)
  let m₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
  obtain ⟨hi₁, h1₁, hm₁, hmean₁⟩ := integral_and_moment_multivariateGaussianPDFReal_one m₁
  obtain ⟨hi₂, h1₂, hm₂, hmean₂⟩ := integral_and_moment_multivariateGaussianPDFReal_one m₂
  have hρ_eq : ngcaDensity (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ = fun x ↦
      (1 / 2 : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 x +
        (1 / 2 : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 x :=
    funext ngcaDensity_modelA_eq_half_sum
  have hmom_eq : (fun x ↦ ngcaDensity (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ x • x) =
      fun x ↦ (1 / 2 : ℝ) • (TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 x • x) +
        (1 / 2 : ℝ) • (TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 x • x) := by
    ext x i; rw [hρ_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨Matrix.PosDef.one, contDiff_modelAQ.of_le (by exact_mod_cast le_top), ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [modelAQ_apply]; positivity
  · rw [hρ_eq]; exact (hi₁.const_mul (1 / 2)).add (hi₂.const_mul (1 / 2))
  · rw [hρ_eq, integral_add (hi₁.const_mul (1 / 2)) (hi₂.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, h1₁, h1₂]; norm_num
  · rw [hmom_eq]
    exact (hm₁.smul (1 / 2 : ℝ)).add (hm₂.smul (1 / 2 : ℝ))
  · have hm₁' : Integrable (fun x ↦ (1 / 2 : ℝ) •
        (TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 x • x)) volume := hm₁.smul (1 / 2 : ℝ)
    have hm₂' : Integrable (fun x ↦ (1 / 2 : ℝ) •
        (TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 x • x)) volume := hm₂.smul (1 / 2 : ℝ)
    rw [hmom_eq, integral_add hm₁' hm₂', integral_smul, integral_smul, hmean₁, hmean₂]
    ext i
    simp only [m₁, m₂, PiLp.add_apply, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_apply,
      smul_eq_mul, PiLp.zero_apply]
    split_ifs <;> ring

/-- Non-vacuous instantiation of the population subspace bound on the non-Gaussian Model (A)
mixture density with `tanhTestFun 1 w` for any measurement direction `w ∈ ℝ²`. -/
theorem modelA_tanhTestFun_subspace_bound (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ β ∈ targetSubspace modelAT,
      ‖populationBeta (ngcaDensity 1 modelAT modelAQ) (tanhTestFun 1 w) - β‖ ≤
        ‖populationGamma (ngcaDensity 1 modelAT modelAQ) (tanhTestFun 1 w)‖ := by
  have hngca := isNGCADensity_modelA_fin2
  have hψ : ContDiff ℝ 1 (tanhTestFun 1 w) :=
    (contDiff_tanhTestFun_right 1 w).of_le (by exact_mod_cast le_top)
  have hψ_bdd : ∀ x : EuclideanSpace ℝ (Fin 2), |tanhTestFun 1 w x| ≤ 1 := fun x ↦ by
    rw [tanhTestFun_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    have ht : |Real.tanh ⟪w, x⟫| ≤ 1 :=
      abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    have he : Real.exp (-1 * ‖x‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans ht
  have hgψ_bdd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖∇ (tanhTestFun 1 w) x‖ ≤ ‖w‖ + 1 := by
    intro x
    have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.tanh ⟪w, y⟫)
        ((1 / Real.cosh ⟪w, x⟫ ^ 2) • toDual ℝ (EuclideanSpace ℝ (Fin 2)) w) x :=
      (Real.hasDerivAt_tanh ⟪w, x⟫).comp_hasFDerivAt x
        (toDual ℝ (EuclideanSpace ℝ (Fin 2)) w).hasFDerivAt
    have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
      rw [hfn]
      refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
        toDual_apply_apply, smul_eq_mul]
      rw [real_inner_comm v x]; ring
    have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -1 * ‖y‖ ^ 2 / 2)
        (-toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -1 * ‖y‖ ^ 2 / 2) =
          fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2 := by ext y; ring
      rw [hfn]
      refine (hnsq.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
      ext v; simp only [smul_apply, neg_apply, toDual_apply_apply, smul_eq_mul]; ring
    have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-1 * ‖y‖ ^ 2 / 2))
        ((-Real.exp (-1 * ‖x‖ ^ 2 / 2)) • toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
      refine harg.exp.congr_fderiv ?_
      ext v; simp only [smul_apply, neg_apply, toDual_apply_apply, smul_eq_mul]; ring
    have hgrad : HasGradientAt (tanhTestFun 1 w)
        ((Real.exp (-1 * ‖x‖ ^ 2 / 2) * (1 / Real.cosh ⟪w, x⟫ ^ 2)) • w +
          (Real.tanh ⟪w, x⟫ * (-Real.exp (-1 * ‖x‖ ^ 2 / 2))) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hf1.mul hf2).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, toDual_apply_apply, map_add, map_smul, smul_eq_mul]; ring
    rw [hgrad.gradient]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have he : Real.exp (-1 * ‖x‖ ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      have hch : 1 / Real.cosh ⟪w, x⟫ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [Real.one_le_cosh ⟪w, x⟫]
      exact mul_le_of_le_one_left (norm_nonneg w)
        ((mul_le_of_le_one_right (Real.exp_nonneg _) hch).trans he)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), mul_assoc]
      have ht : |Real.tanh ⟪w, x⟫| ≤ 1 :=
        abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
      have hxexp : Real.exp (-1 * ‖x‖ ^ 2 / 2) * ‖x‖ ≤ 1 := by
        have hle : ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 2) := by
          calc ‖x‖ ≤ ‖x‖ ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1)]
            _ ≤ Real.exp (‖x‖ ^ 2 / 2) := Real.add_one_le_exp _
        calc Real.exp (-1 * ‖x‖ ^ 2 / 2) * ‖x‖
            ≤ Real.exp (-1 * ‖x‖ ^ 2 / 2) * Real.exp (‖x‖ ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      exact (mul_le_of_le_one_right (abs_nonneg _) hxexp).trans ht
  obtain ⟨β, hβ_mem, hβ_le⟩ := exists_mem_targetSubspace_of_bounded_contDiff
    hngca hψ hψ_bdd hgψ_bdd
  refine ⟨β, hβ_mem, hβ_le.trans_eq ?_⟩
  simp only [inv_one, Matrix.toLpLin_one, LinearMap.id_apply]

end Papers.arxiv_0904_0430
