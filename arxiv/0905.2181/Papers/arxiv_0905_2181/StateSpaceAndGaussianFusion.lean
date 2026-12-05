module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre J. Chorin, Xuemin Tu,
   "Non-Bayesian particle filters", arXiv:0905.2181v1, https://arxiv.org/abs/0905.2181. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Filtering.BoltzmannGibbs
public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.InfinitePi

/-!
# State-Space SDE Observation Model and Conjugate Gaussian Fusion

Formalization of the state-space stochastic differential equation and discrete-time noisy
observation framework, single-step Bayesian / Boltzmann–Gibbs posterior measure disintegration,
two-dimensional constant-drift ship azimuth benchmark, and exact one-dimensional conjugate
Gaussian product calculus from Chorin and Tu, *"Non-Bayesian particle filters"*
(`arXiv:0905.2181v1`, `CT09regular.tex`).

## Main declarations

- `Papers.«arxiv-0905.2181».StateSpaceDiffusion`,
  `Papers.«arxiv-0905.2181».obsDim_le_stateDim`,
  `Papers.«arxiv-0905.2181».obsNoiseCov_eq_diagonal`: state-space SDE
  $d\mathbf{x} = \mathbf{f}(\mathbf{x}, t)\,dt + g(\mathbf{x}, t)\,d\mathbf{w}$ paired with
  discrete-time observation map $\mathbf{h}$, diagonal observation noise scale $G$, and step
  size $\delta > 0$ with $k \le m$.
- `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization`,
  `Papers.«arxiv-0905.2181».isStateSpaceObservationRealization_iff`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.state_indep_obsNoise`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.indepFun_brownian_nonneg_obsNoise`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.indepFun_brownian_obsNoise`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.hasLaw_obsNoise_mulVec`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.hasLaw_sub_obsMap`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.indepFun_state_sub_obsMap`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.iIndepFun_sub_obsMap_coord`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.hasLaw_sub_obsMap_coord`:
  filtration-adapted Itô SDE realization predicate, independence from the Brownian filtration,
  multivariate Gaussian law $\mathcal{N}(0, G G^\top)$, and coordinatewise residual laws.
- `Papers.«arxiv-0905.2181».obsLikelihoodWeight`,
  `Papers.«arxiv-0905.2181».obsLikelihoodWeight_eq_prod`,
  `Papers.«arxiv-0905.2181».predictiveStateMeasure`,
  `Papers.«arxiv-0905.2181».stepPosteriorMeasure`,
  `Papers.«arxiv-0905.2181».isProbabilityMeasure_stepPosteriorMeasure`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.joint_state_obs_apply`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.map_obs_eq_withDensity_measureEval`,
  `Papers.«arxiv-0905.2181».IsStateSpaceObservationRealization.bayes_posterior_disintegration`:
  diagonal product Gaussian likelihood, predictive state measure, Boltzmann–Gibbs posterior
  update, and exact single-step Bayesian posterior disintegration.
- `Papers.«arxiv-0905.2181».shipAzimuthDiffusion`,
  `Papers.«arxiv-0905.2181».exists_isStateSpaceObservationRealization_shipAzimuth`,
  `Papers.«arxiv-0905.2181».not_isStateSpaceObservationRealization_zero_shipAzimuth`: concrete
  two-dimensional constant-drift ship azimuth diffusion with noisy $\arctan(x_1 / x_0)$
  observations, explicit filtered Wiener-space Itô realization, and negative non-vacuity witness.
- `Papers.«arxiv-0905.2181».gaussianFusionVar`,
  `Papers.«arxiv-0905.2181».gaussianFusionMean`,
  `Papers.«arxiv-0905.2181».gaussianFusionPhase`,
  `Papers.«arxiv-0905.2181».gaussian_product_exponent_eq`,
  `Papers.«arxiv-0905.2181».exp_neg_gaussian_product`,
  `Papers.«arxiv-0905.2181».gaussianPDFReal_mul_eq`,
  `Papers.«arxiv-0905.2181».integral_exp_neg_gaussian_product`: conjugate Gaussian fusion
  parameters, completion-of-squares exponent identity, product PDF factorization, and exact
  Gaussian product integral.

## Source correspondence

- `CT09regular.tex` (compiled text before `\end{document}`):
  - Section 1 (Eqs. (1)–(2)): `StateSpaceDiffusion`,
    `obsDim_le_stateDim`, `obsNoiseCov_eq_diagonal`, `IsStateSpaceObservationRealization`,
    `state_indep_obsNoise`, `indepFun_brownian_nonneg_obsNoise`, `hasLaw_obsNoise_mulVec`,
    `hasLaw_sub_obsMap`, `indepFun_state_sub_obsMap`, `iIndepFun_sub_obsMap_coord`,
    `hasLaw_sub_obsMap_coord`, `obsLikelihoodWeight`, `obsLikelihoodWeight_eq_prod`,
    `predictiveStateMeasure`, `stepPosteriorMeasure`, `joint_state_obs_apply`,
    `map_obs_eq_withDensity_measureEval`, and `bayes_posterior_disintegration`.
  - Section 1 (Eqs. (1)–(2)) and Section 3 azimuth observation
    (Eq. (6)): `shipAzimuthDiffusion`,
    `exists_isStateSpaceObservationRealization_shipAzimuth`, and
    `not_isStateSpaceObservationRealization_zero_shipAzimuth` (a 2D constant-drift,
    constant-diffusion benchmark instantiation of `StateSpaceDiffusion 2 1` using Section 3's
    azimuth observation Eq. (6); see `ShipAzimuthProblem.lean` for Section 3's
    second-order 4D position-velocity random walk Eq. (5)).
  - Sections 2, 4, and 5 (Eq. (8)): `gaussianFusionVar`, `gaussianFusionMean`,
    `gaussianFusionPhase`, `gaussian_product_exponent_eq`, `exp_neg_gaussian_product`,
    `gaussianPDFReal_mul_eq`, and `integral_exp_neg_gaussian_product`.

## Formalization notes

- In Sections 4 and 5 of `CT09regular.tex`, the displayed summary formulas for the fused Gaussian
  mean write $\bar{a} = (a_1 v_1 + a_2 v_2) / (v_1 + v_2)$ and
  $\bar{a}_x = (a_1 v_1 + a_2 v_2) / (v_1 + v_2)$, transposing the variance weights $v_1$ and
  $v_2$ relative to the precision-weighted mean $(a_1 v_2 + a_2 v_1) / (v_1 + v_2)$ obtained by
  completing the square on $(x - a_1)^2 / (2 v_1) + (x - a_2)^2 / (2 v_2)$ (the two expressions
  agree in Section 2 where $V_1 = V_2$). Section 5 also omits the factor of $1/2$ in
  $\phi_x = (a_1 - a_2)^2 / (v_1 + v_2)$. Here `gaussianFusionMean` and `gaussianFusionPhase`
  implement the exact completion-of-squares formulas $(a_1 v_2 + a_2 v_1) / (v_1 + v_2)$ and
  $(a_1 - a_2)^2 / (2(v_1 + v_2))$.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_0905_2181

/-! ### Part A: State-space SDE and discrete-time noisy observation model -/

/-- State-space stochastic differential equation
$d\mathbf{x} = \mathbf{f}(\mathbf{x}, t)\,dt + g(\mathbf{x}, t)\,d\mathbf{w}$ paired with
discrete-time noisy observations $\mathbf{b}^n = \mathbf{h}(\mathbf{x}^n) + G\mathbf{W}^n$ at
regular time steps $t^n = n\,\delta$. -/
@[ext]
structure StateSpaceDiffusion (m k : ℕ) where
  /-- Drift vector field $\mathbf{f}(\mathbf{x}, t)$ on $\mathbb{R}^m$. -/
  drift : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)
  /-- Scalar diffusion coefficient $g(\mathbf{x}, t)$. -/
  diffusion : EuclideanSpace ℝ (Fin m) → ℝ → ℝ
  /-- Nonlinear observation map $\mathbf{h} : \mathbb{R}^m \to \mathbb{R}^k$. -/
  obsMap : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)
  /-- Diagonal observation noise scale matrix $G \in \mathbb{R}^{k \times k}$. -/
  obsNoiseScale : Matrix (Fin k) (Fin k) ℝ
  /-- Diagonality of the observation noise scale matrix $G$. -/
  obsNoiseScale_diag : obsNoiseScale.IsDiag
  /-- Fixed observation sampling interval $\delta > 0$. -/
  dt : ℝ
  /-- Strict positivity of the sampling interval $\delta$. -/
  dt_pos : 0 < dt
  /-- Dimension constraint $k \le m$ between observation and state spaces. -/
  dim_le : k ≤ m

/-- Observation dimension does not exceed state dimension ($k \le m$). -/
lemma obsDim_le_stateDim {m k : ℕ} (S : StateSpaceDiffusion m k) : k ≤ m :=
  S.dim_le

/-- Diagonal factorization of the observation noise covariance matrix
$G G^\top = \mathrm{diag}(G_{00}^2, \dots, G_{k-1,k-1}^2)$. -/
theorem obsNoiseCov_eq_diagonal {m k : ℕ} (S : StateSpaceDiffusion m k) :
    S.obsNoiseScale * S.obsNoiseScaleᵀ = Matrix.diagonal fun i ↦ S.obsNoiseScale i i ^ 2 := by
  have hdiag : S.obsNoiseScale = Matrix.diagonal fun i ↦ S.obsNoiseScale i i :=
    S.obsNoiseScale_diag.diagonal_diag.symm
  conv_lhs => rw [hdiag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact (sq _).symm

/-- Predicate expressing that processes `(x, w, W, b)` on `(Ω, ℱ, P)` realize the state-space
observation model `S`: `P` is a probability measure, `w` is a standard `m`-dimensional Brownian
motion whose coordinates form a filtered independent pre-Brownian family wrt `ℱ`, each coordinate
`x · ω i` solves the Itô SDE driven by `w · ω i` with drift `S.drift (x s ω) s i` and diffusion
`S.diffusion (x s ω) s`, `(W n)` are i.i.d. standard `k`-dimensional Gaussians jointly independent
of the filtration `⨆ t : ℝ≥0, ℱ t`, and `b n = S.obsMap (x (n * S.dt)) + G W n`. -/
structure IsStateSpaceObservationRealization {m k : ℕ} (S : StateSpaceDiffusion m k)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℝ → Ω → EuclideanSpace ℝ (Fin m))
    (W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)) : Prop where
  /-- Underlying measure `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Driving state noise `w` is a standard `m`-dimensional Brownian motion under `P`. -/
  brownian : ProbabilityTheory.IsStandardBrownianVec w P
  /-- Driving coordinates `w · · i` form a filtered independent pre-Brownian family wrt `ℱ`. -/
  brownian_filtered :
    ProbabilityTheory.IsFilteredIndepPreBrownian ℱ (fun (i : Fin m) (t : ℝ≥0) ω ↦ w t ω i) P
  /-- Each state coordinate solves the Itô SDE with drift `S.drift` and scalar diffusion
  `S.diffusion`. -/
  state_sde :
    ∀ i : Fin m,
      ProbabilityTheory.IsBrownianItoProcess
        (brownian_filtered.coord_isFilteredPreBrownianReal i)
        (fun ω ↦ x 0 ω i)
        (fun (s : ℝ≥0) ω ↦ S.drift (x s ω) s i)
        (fun (s : ℝ≥0) ω ↦ S.diffusion (x s ω) s)
        (fun (t : ℝ≥0) ω ↦ x t ω i)
  /-- Each discrete observation noise vector `W n` has the standard `k`-dimensional Gaussian
  law. -/
  obsNoise_hasLaw :
    ∀ n : ℕ, ProbabilityTheory.HasLaw (W n)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) P
  /-- Discrete observation noise vectors `W n` are mutually independent across time steps. -/
  obsNoise_iIndep : ProbabilityTheory.iIndepFun W P
  /-- Entire observation noise sequence `W` is independent of the filtration `⨆ t : ℝ≥0, ℱ t`. -/
  obsNoise_indep_filtration :
    ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω n ↦ W n ω) inferInstance)
      (⨆ t : ℝ≥0, ℱ t) P
  /-- Discrete-time noisy observation equation at step `n`. -/
  obs_eq :
    ∀ n : ℕ, ∀ ω,
      b n ω = S.obsMap (x (n * S.dt) ω) + S.obsNoiseScale.toEuclideanLin (W n ω)

/-- Expanded characterization of `IsStateSpaceObservationRealization`. -/
@[grind =]
theorem isStateSpaceObservationRealization_iff {m k : ℕ} (S : StateSpaceDiffusion m k)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℝ → Ω → EuclideanSpace ℝ (Fin m))
    (W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)) :
    IsStateSpaceObservationRealization S ℱ P x w W b ↔
      IsProbabilityMeasure P ∧
      ProbabilityTheory.IsStandardBrownianVec w P ∧
      (∃ hWF : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ
          (fun (i : Fin m) (t : ℝ≥0) ω ↦ w t ω i) P,
        ∀ i : Fin m, ProbabilityTheory.IsBrownianItoProcess
          (hWF.coord_isFilteredPreBrownianReal i)
          (fun ω ↦ x 0 ω i)
          (fun (s : ℝ≥0) ω ↦ S.drift (x s ω) s i)
          (fun (s : ℝ≥0) ω ↦ S.diffusion (x s ω) s)
          (fun (t : ℝ≥0) ω ↦ x t ω i)) ∧
      (∀ n : ℕ, ProbabilityTheory.HasLaw (W n)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) P) ∧
      ProbabilityTheory.iIndepFun W P ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω n ↦ W n ω) inferInstance)
        (⨆ t : ℝ≥0, ℱ t) P ∧
      (∀ n : ℕ, ∀ ω, b n ω = S.obsMap (x (n * S.dt) ω) +
        S.obsNoiseScale.toEuclideanLin (W n ω)) :=
  ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.brownian, ⟨h.brownian_filtered, h.state_sde⟩,
    h.obsNoise_hasLaw, h.obsNoise_iIndep, h.obsNoise_indep_filtration, h.obs_eq⟩,
   fun ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

private lemma measurable_pi_of_eval {α : Type*} {m : MeasurableSpace α} {ι : Type*}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i}
    (hf : ∀ i, Measurable[m] fun a ↦ f a i) : @Measurable α (∀ i, β i) m _ f :=
  @measurable_pi_iff α ι β m _ f |>.mpr hf

private lemma IsStateSpaceObservationRealization.measurable_state_adapted {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ x t ω) := by
  have heq : (fun ω ↦ x (t : ℝ) ω) =
      (WithLp.toLp 2) ∘ fun ω (i : Fin m) ↦ x (t : ℝ) ω i := by
    ext ω i; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_of_eval fun i ↦ ((h.state_sde i).stronglyAdapted t).measurable)

/-- At every nonnegative time $t \ge 0$, the state $\mathbf{x}(t)$ is measurable. -/
lemma IsStateSpaceObservationRealization.measurable_state {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω ↦ x t ω) :=
  (h.measurable_state_adapted ⟨t, ht⟩).mono (ℱ.le ⟨t, ht⟩) le_rfl

/-- At each step `n`, the state $\mathbf{x}(n\delta)$ and the observation noise $\mathbf{W}^n$
are independent. -/
theorem IsStateSpaceObservationRealization.state_indep_obsNoise {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (n : ℕ) :
    ProbabilityTheory.IndepFun (fun ω ↦ x (n * S.dt) ω) (W n) P := by
  let t : ℝ≥0 := ⟨n * S.dt, mul_nonneg (Nat.cast_nonneg n) S.dt_pos.le⟩
  have hx_le : MeasurableSpace.comap (fun ω ↦ x (n * S.dt) ω) inferInstance ≤ ⨆ s : ℝ≥0, ℱ s :=
    (h.measurable_state_adapted t).comap_le.trans (le_iSup (fun s : ℝ≥0 ↦ ℱ s) t)
  have hW_le : MeasurableSpace.comap (W n) inferInstance ≤
      MeasurableSpace.comap (fun ω j ↦ W j ω) inferInstance := by
    rw [show W n = (Function.eval n) ∘ fun ω j ↦ W j ω from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply n).comap_le
  exact (IndepFun_iff_Indep _ _ P).mpr
    (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right h.obsNoise_indep_filtration.symm hW_le) hx_le)

/-- The driving Brownian motion `w` restricted to nonnegative times $\mathbb{R}_{\ge 0}$ is
jointly independent of the entire observation noise sequence `W`. -/
theorem IsStateSpaceObservationRealization.indepFun_brownian_nonneg_obsNoise {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) :
    ProbabilityTheory.IndepFun (fun ω (t : ℝ≥0) ↦ w t ω) (fun ω n ↦ W n ω) P := by
  have hw_meas : ∀ t : ℝ≥0, Measurable[⨆ s : ℝ≥0, ℱ s] (fun ω ↦ w t ω) := fun t ↦ by
    have heq : (fun ω ↦ w (t : ℝ) ω) =
        (WithLp.toLp 2) ∘ fun ω (i : Fin m) ↦ w (t : ℝ) ω i := by
      ext ω i; rfl
    rw [heq]
    have ht : Measurable[ℱ t] (fun ω (i : Fin m) ↦ w (t : ℝ) ω i) :=
      measurable_pi_of_eval fun i ↦
        (h.brownian_filtered.coord_isFilteredPreBrownianReal i).adapted t
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp ht).mono
      (le_iSup (fun s : ℝ≥0 ↦ ℱ s) t) le_rfl
  exact (IndepFun_iff_Indep _ _ P).mpr
    (indep_of_indep_of_le_left h.obsNoise_indep_filtration.symm
      (measurable_pi_of_eval hw_meas).comap_le)

/-- At any observation step `n : ℕ` and nonnegative time `t : ℝ≥0`, the Brownian motion value
`w t` and the observation noise `W n` are independent. -/
theorem IsStateSpaceObservationRealization.indepFun_brownian_obsNoise {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (n : ℕ) (t : ℝ≥0) :
    ProbabilityTheory.IndepFun (fun ω ↦ w t ω) (W n) P :=
  h.indepFun_brownian_nonneg_obsNoise.comp (measurable_pi_apply t) (measurable_pi_apply n)

private lemma posSemidef_mul_transpose {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) :
    (G * Gᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose G

private lemma map_stdGaussian_toEuclideanCLM {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) G) =
      ProbabilityTheory.multivariateGaussian 0 (G * Gᵀ) := by
  apply ProbabilityTheory.IsGaussian.ext
  · simp only [id_eq, ProbabilityTheory.integral_id_multivariateGaussian]
    rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) G).integral_id_map
      ProbabilityTheory.IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_stdGaussian, map_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    ext x y
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      ProbabilityTheory.covarianceBilin_map _ (Matrix.toEuclideanCLM (𝕜 := ℝ) G),
      ProbabilityTheory.covarianceBilin_stdGaussian, innerSL_apply_apply ℝ,
      ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul,
      ProbabilityTheory.covarianceBilin_multivariateGaussian (posSemidef_mul_transpose G)]
    · simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    · exact ProbabilityTheory.IsGaussian.memLp_two_id

/-- In any state-space observation realization, the linearly transformed observation noise
$G \mathbf{W}^n$ has centered multivariate Gaussian law $\mathcal{N}(0, G G^\top)$. -/
theorem IsStateSpaceObservationRealization.hasLaw_obsNoise_mulVec {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (n : ℕ) :
    ProbabilityTheory.HasLaw (fun ω ↦ S.obsNoiseScale.toEuclideanLin (W n ω))
      (ProbabilityTheory.multivariateGaussian 0 (S.obsNoiseScale * S.obsNoiseScaleᵀ)) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) S.obsNoiseScale
  have hmp : MeasurePreserving L (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k)))
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))).map L) :=
    ⟨L.continuous.measurable, rfl⟩
  have hmap := hmp.fun_comp_hasLaw (h.obsNoise_hasLaw n)
  rw [map_stdGaussian_toEuclideanCLM] at hmap
  simpa only [L, Matrix.toEuclideanCLM_apply] using hmap

/-- In any state-space observation realization, the observation residual
$\mathbf{b}^n - \mathbf{h}(\mathbf{x}^n)$ has centered multivariate Gaussian law
$\mathcal{N}(0, G G^\top)$. -/
theorem IsStateSpaceObservationRealization.hasLaw_sub_obsMap {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (n : ℕ) :
    ProbabilityTheory.HasLaw (fun ω ↦ b n ω - S.obsMap (x (n * S.dt) ω))
      (ProbabilityTheory.multivariateGaussian 0 (S.obsNoiseScale * S.obsNoiseScaleᵀ)) P := by
  have hsub : (fun ω ↦ b n ω - S.obsMap (x (n * S.dt) ω)) =
      fun ω ↦ S.obsNoiseScale.toEuclideanLin (W n ω) := by
    ext ω; rw [h.obs_eq n ω, add_sub_cancel_left]
  rw [hsub]
  exact h.hasLaw_obsNoise_mulVec n

/-- In any state-space observation realization with measurable observation map $\mathbf{h}$, the
state $\mathbf{x}^n$ and the observation residual $\mathbf{b}^n - \mathbf{h}(\mathbf{x}^n)$ are
independent. -/
theorem IsStateSpaceObservationRealization.indepFun_state_sub_obsMap {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (hh : Measurable S.obsMap) (n : ℕ) :
    ProbabilityTheory.IndepFun (fun ω ↦ S.obsMap (x (n * S.dt) ω))
      (fun ω ↦ b n ω - S.obsMap (x (n * S.dt) ω)) P := by
  have hsub : (fun ω ↦ b n ω - S.obsMap (x (n * S.dt) ω)) =
      fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) S.obsNoiseScale (W n ω) := by
    ext ω; rw [h.obs_eq n ω, add_sub_cancel_left, Matrix.toEuclideanCLM_apply]
  rw [hsub]
  exact (h.state_indep_obsNoise n).comp hh
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S.obsNoiseScale).continuous.measurable

private lemma hasLaw_ofLp_stdGaussian {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin k)}
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k))) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (Z ω).ofLp)
      (Measure.pi fun _ : Fin k ↦ ProbabilityTheory.gaussianReal 0 1) P := by
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)).measurable
  have hto : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable
  refine ⟨hof.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change P.map (WithLp.ofLp ∘ Z) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hof.aemeasurable hZ.aemeasurable, hZ.map_eq,
    ← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map hof hto]
  simp only [Function.comp_def, Measure.map_id']

private lemma sub_obsMap_coord_eq {m k : ℕ} {S : StateSpaceDiffusion m k} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (n : ℕ) (i : Fin k) :
    (fun ω ↦ (b n ω - S.obsMap (x (n * S.dt) ω)) i) =
      fun ω ↦ S.obsNoiseScale i i * W n ω i := by
  have hdiag : S.obsNoiseScale = Matrix.diagonal fun j ↦ S.obsNoiseScale j j :=
    S.obsNoiseScale_diag.diagonal_diag.symm
  ext ω
  rw [h.obs_eq n ω, add_sub_cancel_left]
  conv_lhs => rw [hdiag]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Each coordinate `(b n ω - S.obsMap (x (n * S.dt) ω)) i` of the observation residual has
centered univariate Gaussian law $\mathcal{N}(0, G_{ii}^2)$ (using diagonality of $G$). -/
theorem IsStateSpaceObservationRealization.hasLaw_sub_obsMap_coord {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (n : ℕ) (i : Fin k) :
    ProbabilityTheory.HasLaw (fun ω ↦ (b n ω - S.obsMap (x (n * S.dt) ω)) i)
      (ProbabilityTheory.gaussianReal 0 ((S.obsNoiseScale i i) ^ 2).toNNReal) P := by
  have hof := hasLaw_ofLp_stdGaussian (h.obsNoise_hasLaw n)
  have hWi : ProbabilityTheory.HasLaw (fun ω ↦ W n ω i)
      (ProbabilityTheory.gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin k ↦ ProbabilityTheory.gaussianReal 0 1) i).hasLaw.comp hof
  have hmp : MeasurePreserving (fun r : ℝ ↦ S.obsNoiseScale i i * r)
      (ProbabilityTheory.gaussianReal 0 1)
      ((ProbabilityTheory.gaussianReal 0 1).map (fun r : ℝ ↦ S.obsNoiseScale i i * r)) :=
    ⟨measurable_const_mul _, rfl⟩
  have hcomp := hmp.fun_comp_hasLaw hWi
  rw [gaussianReal_map_const_mul, mul_zero, mul_one] at hcomp
  rw [sub_obsMap_coord_eq h n i]
  convert hcomp using 2
  ext
  simp [Real.coe_toNNReal _ (sq_nonneg _)]

/-- Because $G$ is diagonal and `W n` is standard Gaussian, the coordinates of the observation
residual `(b n ω - S.obsMap (x (n * S.dt) ω)) i` ($i \in \mathrm{Fin}\,k$) are mutually
independent. -/
theorem IsStateSpaceObservationRealization.iIndepFun_sub_obsMap_coord {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (n : ℕ) :
    ProbabilityTheory.iIndepFun
      (fun (i : Fin k) ω ↦ (b n ω - S.obsMap (x (n * S.dt) ω)) i) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hof := hasLaw_ofLp_stdGaussian (h.obsNoise_hasLaw n)
  have hmeas_i : ∀ i : Fin k, AEMeasurable (fun ω ↦ W n ω i) P := fun i ↦
    (measurable_pi_apply i).comp_aemeasurable hof.aemeasurable
  have hind_W : ProbabilityTheory.iIndepFun (fun (i : Fin k) ω ↦ W n ω i) P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hmeas_i]
    have hmap_i : ∀ i : Fin k, P.map (fun ω ↦ W n ω i) = ProbabilityTheory.gaussianReal 0 1 :=
      fun i ↦ ((measurePreserving_eval (fun _ : Fin k ↦ ProbabilityTheory.gaussianReal 0 1)
        i).hasLaw.comp hof).map_eq
    simp_rw [hmap_i]
    exact hof.map_eq
  have hcomp := hind_W.comp (fun i r ↦ S.obsNoiseScale i i * r) (fun _ ↦ measurable_const_mul _)
  convert hcomp using 2 with i ω
  exact sub_obsMap_coord_eq h n i

/-! ### Single-step Boltzmann–Gibbs posterior measure update and Bayesian disintegration -/

/-- Single-step Gaussian observation likelihood weight
$\mathcal{N}(\mathbf{b} \mid \mathbf{h}(\mathbf{x}), G G^\top)$ evaluating the multivariate
Gaussian density at observation $\mathbf{b}$ with mean $\mathbf{h}(\mathbf{x})$ and
covariance $G G^\top$. -/
noncomputable def obsLikelihoodWeight {m k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (h x) (G * Gᵀ) b

/-- Definitional unfolding of `obsLikelihoodWeight`. -/
lemma obsLikelihoodWeight_def {m k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin m)) :
    obsLikelihoodWeight G h b x =
      TauCeti.Probability.multivariateGaussianPDFReal (h x) (G * Gᵀ) b := rfl

/-- Evaluation of `obsLikelihoodWeight` as `TauCeti.Probability.multivariateGaussianPDFReal`. -/
@[simp, grind =]
lemma obsLikelihoodWeight_apply {m k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin m)) :
    obsLikelihoodWeight G h b x =
      TauCeti.Probability.multivariateGaussianPDFReal (h x) (G * Gᵀ) b := rfl

/-- Nonnegativity of the single-step observation likelihood weight. -/
lemma obsLikelihoodWeight_nonneg {m k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ obsLikelihoodWeight G h b x :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg (h x) (G * Gᵀ) b

private lemma det_mul_transpose_pos {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.det ≠ 0) :
    0 < (G * Gᵀ).det := by
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact sq_pos_iff.mpr hG

/-- Strict positivity of the single-step observation likelihood weight when $\det G \ne 0$. -/
lemma obsLikelihoodWeight_pos {m k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.det ≠ 0)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin m)) :
    0 < obsLikelihoodWeight G h b x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos (det_mul_transpose_pos hG) (h x) b

/-- Product factorization of `obsLikelihoodWeight` for diagonal invertible noise scale $G$:
$\mathcal{L}_{\mathbf{b}}(x) = \prod_{i=0}^{k-1} p_{\mathcal{N}(h_i(x), G_{ii}^2)}(b_i)$. -/
theorem obsLikelihoodWeight_eq_prod {m k : ℕ} (S : StateSpaceDiffusion m k)
    (hG : S.obsNoiseScale.det ≠ 0) (b : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin m)) :
    obsLikelihoodWeight S.obsNoiseScale S.obsMap b x =
      ∏ i : Fin k, ProbabilityTheory.gaussianPDFReal (S.obsMap x i)
        ((S.obsNoiseScale i i) ^ 2).toNNReal (b i) := by
  let d : Fin k → ℝ := fun i ↦ S.obsNoiseScale i i
  have hdiag : S.obsNoiseScale = Matrix.diagonal d := S.obsNoiseScale_diag.diagonal_diag.symm
  have hd_ne : ∀ i : Fin k, d i ≠ 0 := by
    have hdet : S.obsNoiseScale.det = ∏ i : Fin k, d i := by
      conv_lhs => rw [hdiag]
      exact Matrix.det_diagonal
    rw [hdet] at hG
    exact fun i hi ↦ hG (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hcov : S.obsNoiseScale * S.obsNoiseScaleᵀ = Matrix.diagonal fun i ↦ d i ^ 2 :=
    obsNoiseCov_eq_diagonal S
  have hdet : (S.obsNoiseScale * S.obsNoiseScaleᵀ).det = ∏ i : Fin k, d i ^ 2 := by
    rw [hcov, Matrix.det_diagonal]
  have hinv : (S.obsNoiseScale * S.obsNoiseScaleᵀ)⁻¹ = Matrix.diagonal fun i ↦ (d i ^ 2)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hcov, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (pow_ne_zero 2 (hd_ne i))]
    · simp [hij]
  have hquad : ⟪b - S.obsMap x, (S.obsNoiseScale * S.obsNoiseScaleᵀ)⁻¹.toEuclideanLin
      (b - S.obsMap x)⟫ = ∑ i : Fin k, (b i - S.obsMap x i) ^ 2 / d i ^ 2 := by
    rw [hinv, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      RCLike.inner_apply, conj_trivial]
    ring
  have hdet_rpow : (∏ i : Fin k, d i ^ 2) ^ (-(1 : ℝ) / 2) =
      ∏ i : Fin k, (Real.sqrt (d i ^ 2))⁻¹ := by
    have hlhs_pos : 0 < (∏ i : Fin k, d i ^ 2) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ sq_pos_of_ne_zero (hd_ne i)) _
    have hrhs_pos : 0 < ∏ i : Fin k, (Real.sqrt (d i ^ 2))⁻¹ :=
      Finset.prod_pos fun i _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hd_ne i)))
    refine (sq_eq_sq₀ hlhs_pos.le hrhs_pos.le).mp ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _),
      show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      Finset.prod_inv_distrib, inv_pow, ← Finset.prod_pow]
    exact congrArg (·⁻¹) (Finset.prod_congr rfl fun i _ ↦ (Real.sq_sqrt (sq_nonneg _)).symm)
  have hconst_pi : (2 * Real.pi) ^ (-(k : ℝ) / 2) =
      ∏ _i : Fin k, (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [obsLikelihoodWeight_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hdet, hquad, hdet_rpow, hconst_pi, ← Finset.prod_mul_distrib]
  have hexp : Real.exp (-(∑ i : Fin k, (b i - S.obsMap x i) ^ 2 / d i ^ 2) / 2) =
      ∏ i : Fin k, Real.exp (-(b i - S.obsMap x i) ^ 2 / (2 * d i ^ 2)) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg Real.exp (by ring)
  rw [hexp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg _)]
  dsimp only [d]
  rw [show 2 * Real.pi * S.obsNoiseScale i i ^ 2 = (2 * Real.pi) * S.obsNoiseScale i i ^ 2 from rfl,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv]

private lemma inner_inv_mul_transpose_nonneg {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) :
    0 ≤ ⟪z, (G * Gᵀ)⁻¹.toEuclideanLin z⟫ := by
  by_cases hG : G.det = 0
  · have hdet : (G * Gᵀ).det = 0 := by rw [Matrix.det_mul, hG, zero_mul]
    have hinv : (G * Gᵀ)⁻¹ = 0 := by rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
    simp [hinv]
  · have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
    have hGt_unit : IsUnit Gᵀ.det := by simpa only [Matrix.det_transpose] using hG_unit
    have hinv : (G * Gᵀ)⁻¹ = (G⁻¹)ᵀ * G⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
    rw [hinv, ← Matrix.toEuclideanCLM_apply]
    have hquad : ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) ((G⁻¹)ᵀ * 1 * (G⁻¹)ᵀᵀ) z⟫ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (G⁻¹)ᵀᵀ z,
          Matrix.toEuclideanCLM (𝕜 := ℝ) 1 (Matrix.toEuclideanCLM (𝕜 := ℝ) (G⁻¹)ᵀᵀ z)⟫ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose (G⁻¹)ᵀ 1 z z
    rw [Matrix.mul_one, Matrix.transpose_transpose] at hquad
    rw [hquad, map_one, one_apply_eq_self, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- Uniform pointwise upper bound on the single-step observation likelihood weight. -/
lemma obsLikelihoodWeight_le {m k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin m)) :
    obsLikelihoodWeight G h b x ≤
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * (G * Gᵀ).det ^ (-(1 : ℝ) / 2) := by
  rw [obsLikelihoodWeight_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  have hpref : 0 ≤ (2 * Real.pi) ^ (-(k : ℝ) / 2) * (G * Gᵀ).det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (posSemidef_mul_transpose G).det_nonneg _)
  have hexp_le : Real.exp (-⟪b - h x, (G * Gᵀ)⁻¹.toEuclideanLin (b - h x)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [inner_inv_mul_transpose_nonneg G (b - h x)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le hpref

private lemma measurable_uncurry_obsLikelihoodWeight {m k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)} (hh : Measurable h) :
    Measurable fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) ↦
      obsLikelihoodWeight G h p.1 p.2 := by
  have hformula : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) ↦
      obsLikelihoodWeight G h p.1 p.2) = fun p ↦
        (2 * Real.pi) ^ (-(k : ℝ) / 2) * (G * Gᵀ).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.1 - h p.2, Matrix.toEuclideanCLM (𝕜 := ℝ) (G * Gᵀ)⁻¹ (p.1 - h p.2)⟫ /
            2) := by
    ext ⟨b, x⟩
    rw [obsLikelihoodWeight_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp [Matrix.toEuclideanCLM_apply]
  rw [hformula]; fun_prop

/-- Measurability of the single-step observation likelihood weight when $\mathbf{h}$ is
measurable. -/
@[fun_prop]
lemma measurable_obsLikelihoodWeight {m k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)} (hh : Measurable h)
    (b : EuclideanSpace ℝ (Fin k)) :
    Measurable (obsLikelihoodWeight G h b) :=
  (measurable_uncurry_obsLikelihoodWeight G hh).comp (measurable_const.prodMk measurable_id)

/-- Bounded measurability of the single-step observation likelihood weight when $\mathbf{h}$ is
measurable. -/
lemma isBoundedMeasurable_obsLikelihoodWeight {m k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)} (hh : Measurable h)
    (b : EuclideanSpace ℝ (Fin k)) :
    MeasureTheory.IsBoundedMeasurable (obsLikelihoodWeight G h b) := by
  refine ⟨measurable_obsLikelihoodWeight G hh b,
    (2 * Real.pi) ^ (-(k : ℝ) / 2) * (G * Gᵀ).det ^ (-(1 : ℝ) / 2), fun x ↦ ?_⟩
  rw [abs_of_nonneg (obsLikelihoodWeight_nonneg G h b x)]
  exact obsLikelihoodWeight_le G h b x

/-- Positivity of the normalizing integral $\nu(\mathcal{L}_{\mathbf{b}})$ for any probability
measure $\nu$ when $\det G \ne 0$ and $\mathbf{h}$ is measurable. -/
lemma measureEval_obsLikelihoodWeight_pos {m k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ}
    (hG : G.det ≠ 0) {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    (hh : Measurable h) (b : EuclideanSpace ℝ (Fin k))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν] :
    0 < ProbabilityTheory.measureEval ν (obsLikelihoodWeight G h b) := by
  rw [ProbabilityTheory.measureEval_apply,
    MeasureTheory.integral_pos_iff_support_of_nonneg (obsLikelihoodWeight_nonneg G h b)
      (isBoundedMeasurable_obsLikelihoodWeight G hh b).integrable_finite]
  have hsupp : Function.support (obsLikelihoodWeight G h b) = Set.univ := by
    ext x; simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (obsLikelihoodWeight_pos hG h b x).ne'
  simp [hsupp]

/-- Single-step predictive state distribution $\nu_{n+1} = \mathrm{Law}(\mathbf{x}((n+1)\delta))$
under `P`. -/
noncomputable def predictiveStateMeasure {m k : ℕ} (S : StateSpaceDiffusion m k) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (x : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  P.map (fun ω ↦ x ((n + 1) * S.dt) ω)

/-- Definitional unfolding of `predictiveStateMeasure`. -/
lemma predictiveStateMeasure_def {m k : ℕ} (S : StateSpaceDiffusion m k) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (x : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    predictiveStateMeasure S P x n = P.map (fun ω ↦ x ((n + 1) * S.dt) ω) := rfl

/-- Evaluation of `predictiveStateMeasure`. -/
@[simp, grind =]
lemma predictiveStateMeasure_apply {m k : ℕ} (S : StateSpaceDiffusion m k) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (x : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    predictiveStateMeasure S P x n = P.map (fun ω ↦ x ((n + 1) * S.dt) ω) := rfl

/-- Under any `IsStateSpaceObservationRealization`, `predictiveStateMeasure S P x n` is a
probability measure. -/
theorem isProbabilityMeasure_predictiveStateMeasure {m k : ℕ} (S : StateSpaceDiffusion m k)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b) (n : ℕ) :
    IsProbabilityMeasure (predictiveStateMeasure S P x n) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have ht : 0 ≤ ((n : ℝ) + 1) * S.dt := mul_nonneg (by positivity) S.dt_pos.le
  exact ⟨by rw [predictiveStateMeasure_apply,
    Measure.map_apply (h.measurable_state ht) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Single-step non-Bayesian / Boltzmann–Gibbs posterior measure update
$\Psi_{\mathcal{L}_{\mathbf{b}}}(\nu)$ tilting a prior/predictive state measure $\nu$ by the
Gaussian observation likelihood weight $\mathcal{L}_{\mathbf{b}}(x) =
\mathcal{N}(\mathbf{b} \mid \mathbf{h}(x), G G^\top)$. -/
noncomputable def stepPosteriorMeasure {m k : ℕ} (S : StateSpaceDiffusion m k)
    (b : EuclideanSpace ℝ (Fin k)) (ν : Measure (EuclideanSpace ℝ (Fin m))) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  ProbabilityTheory.boltzmannGibbs (obsLikelihoodWeight S.obsNoiseScale S.obsMap b) ν

/-- Definitional unfolding of `stepPosteriorMeasure`. -/
lemma stepPosteriorMeasure_def {m k : ℕ} (S : StateSpaceDiffusion m k)
    (b : EuclideanSpace ℝ (Fin k)) (ν : Measure (EuclideanSpace ℝ (Fin m))) :
    stepPosteriorMeasure S b ν =
      ProbabilityTheory.boltzmannGibbs (obsLikelihoodWeight S.obsNoiseScale S.obsMap b) ν := rfl

/-- Evaluation of `stepPosteriorMeasure` as `ProbabilityTheory.boltzmannGibbs`. -/
@[simp, grind =]
lemma stepPosteriorMeasure_apply {m k : ℕ} (S : StateSpaceDiffusion m k)
    (b : EuclideanSpace ℝ (Fin k)) (ν : Measure (EuclideanSpace ℝ (Fin m))) :
    stepPosteriorMeasure S b ν =
      ProbabilityTheory.boltzmannGibbs (obsLikelihoodWeight S.obsNoiseScale S.obsMap b) ν := rfl

/-- The single-step posterior update `stepPosteriorMeasure S b ν` is a probability measure whenever
$\mathbf{h}$ is measurable, $\nu$ is finite, and the normalizing integral is positive. -/
theorem isProbabilityMeasure_stepPosteriorMeasure {m k : ℕ} (S : StateSpaceDiffusion m k)
    (b : EuclideanSpace ℝ (Fin k)) (ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure ν] (hh : Measurable S.obsMap)
    (hpos : 0 < ProbabilityTheory.measureEval ν
      (obsLikelihoodWeight S.obsNoiseScale S.obsMap b)) :
    IsProbabilityMeasure (stepPosteriorMeasure S b ν) :=
  ProbabilityTheory.isProbabilityMeasure_boltzmannGibbs
    (obsLikelihoodWeight_nonneg S.obsNoiseScale S.obsMap b)
    (isBoundedMeasurable_obsLikelihoodWeight S.obsNoiseScale hh b).integrable_finite
    hpos

/-- For any probability measure $\nu$, measurable observation map $\mathbf{h}$, and invertible
observation noise scale $G$, `stepPosteriorMeasure S b ν` is a probability measure. -/
theorem isProbabilityMeasure_stepPosteriorMeasure_of_det_ne_zero {m k : ℕ}
    (S : StateSpaceDiffusion m k) (b : EuclideanSpace ℝ (Fin k))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν]
    (hh : Measurable S.obsMap) (hG : S.obsNoiseScale.det ≠ 0) :
    IsProbabilityMeasure (stepPosteriorMeasure S b ν) :=
  isProbabilityMeasure_stepPosteriorMeasure S b ν hh
    (measureEval_obsLikelihoodWeight_pos hG hh b ν)

/-- Exact joint state-observation rectangle measure formula: for measurable sets $B, C$,
$\mathbb{P}(\mathbf{x}^{n+1} \in B, \mathbf{b}^{n+1} \in C)
= \int_C \int_B \mathcal{L}_{\mathbf{y}}(x_0)\,\nu_{n+1}(\mathrm{d}x_0)\,\mathrm{d}\mathbf{y}$. -/
theorem IsStateSpaceObservationRealization.joint_state_obs_apply {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b)
    (hh : Measurable S.obsMap) (hG : S.obsNoiseScale.det ≠ 0) (n : ℕ)
    {B : Set (EuclideanSpace ℝ (Fin m))} {C : Set (EuclideanSpace ℝ (Fin k))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (P.map (fun ω ↦ (x ((n + 1) * S.dt) ω, b (n + 1) ω))) (B ×ˢ C) =
      ∫⁻ y in C,
        (∫⁻ x₀ in B, ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap y x₀)
          ∂(predictiveStateMeasure S P x n))
        ∂volume := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let X : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ x ((n + 1) * S.dt) ω
  let ε : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ S.obsNoiseScale.toEuclideanLin (W (n + 1) ω)
  let ν : Measure (EuclideanSpace ℝ (Fin m)) := predictiveStateMeasure S P x n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_predictiveStateMeasure S h n
  let μ_ε : Measure (EuclideanSpace ℝ (Fin k)) :=
    ProbabilityTheory.multivariateGaussian 0 (S.obsNoiseScale * S.obsNoiseScaleᵀ)
  have ht_nonneg : 0 ≤ ((n : ℝ) + 1) * S.dt := mul_nonneg (by positivity) S.dt_pos.le
  have hX_meas : Measurable X := h.measurable_state ht_nonneg
  have hL_meas : Measurable (Matrix.toEuclideanCLM (𝕜 := ℝ) S.obsNoiseScale) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S.obsNoiseScale).continuous.measurable
  have hε_aem : AEMeasurable ε P :=
    hL_meas.comp_aemeasurable (h.obsNoise_hasLaw (n + 1)).aemeasurable
  have hind_XW : ProbabilityTheory.IndepFun X (W (n + 1)) P := by
    simpa only [X, Nat.cast_add, Nat.cast_one] using h.state_indep_obsNoise (n + 1)
  have hprod : P.map (fun ω ↦ (X ω, ε ω)) = ν.prod μ_ε := by
    rw [(hind_XW.comp measurable_id hL_meas).map_prod_eq_prod_map_map
      hX_meas.aemeasurable hε_aem, (h.hasLaw_obsNoise_mulVec (n + 1)).map_eq]
    rfl
  let φ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) :=
    fun p ↦ (p.1, S.obsMap p.1 + p.2)
  have hφ_meas : Measurable φ := measurable_fst.prodMk ((hh.comp measurable_fst).add measurable_snd)
  have hcomp_eq : (fun ω ↦ (X ω, b (n + 1) ω)) = φ ∘ fun ω ↦ (X ω, ε ω) := by
    funext ω; simp [φ, X, ε, h.obs_eq (n + 1) ω, Nat.cast_add, Nat.cast_one]
  have hmap_joint : P.map (fun ω ↦ (X ω, b (n + 1) ω)) = (ν.prod μ_ε).map φ := by
    rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable
      (hX_meas.aemeasurable.prodMk hε_aem), hprod]
  have hPD : (S.obsNoiseScale * S.obsNoiseScaleᵀ).PosDef :=
    (posSemidef_mul_transpose S.obsNoiseScale).posDef_iff_det_ne_zero.mpr
      (det_mul_transpose_pos hG).ne'
  rw [hmap_joint, Measure.map_apply hφ_meas (hB.prod hC),
    Measure.prod_apply (hφ_meas (hB.prod hC))]
  have hslice : (fun x₀ ↦ μ_ε (Prod.mk x₀ ⁻¹' (φ ⁻¹' (B ×ˢ C)))) =
      B.indicator fun x₀ ↦
        ∫⁻ y in C, ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap y x₀)
          ∂volume := by
    ext x₀
    by_cases hx₀ : x₀ ∈ B
    · have hpre : Prod.mk x₀ ⁻¹' (φ ⁻¹' (B ×ˢ C)) = (fun z ↦ S.obsMap x₀ + z) ⁻¹' C := by
        ext z; simp [φ, hx₀]
      rw [Set.indicator_of_mem hx₀, hpre,
        ← Measure.map_apply (measurable_const_add (S.obsMap x₀)) hC]
      have hshift : μ_ε.map (fun z ↦ S.obsMap x₀ + z) =
          volume.withDensity
            (TauCeti.Probability.multivariateGaussianPDF (S.obsMap x₀)
              (S.obsNoiseScale * S.obsNoiseScaleᵀ)) := by
        have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin k)) (posSemidef_mul_transpose S.obsNoiseScale)
          (S.obsMap x₀) (1 : ℝ)
        simp only [one_smul, smul_zero, add_zero, one_pow] at haff
        change μ_ε.map (fun z ↦ S.obsMap x₀ + z) = _
        rw [haff, TauCeti.Probability.multivariateGaussian_eq_withDensity hPD]
      rw [hshift, withDensity_apply _ hC]
      simp only [TauCeti.Probability.multivariateGaussianPDF_def, obsLikelihoodWeight_apply]
    · have hpre : Prod.mk x₀ ⁻¹' (φ ⁻¹' (B ×ˢ C)) = ∅ := by ext z; simp [φ, hx₀]
      rw [Set.indicator_of_notMem hx₀, hpre, measure_empty]
  rw [hslice, lintegral_indicator hB]
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun x₀ y ↦
    ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap y x₀)
  have hf_meas : Measurable (Function.uncurry f) :=
    ((measurable_uncurry_obsLikelihoodWeight S.obsNoiseScale hh).comp
      measurable_swap).ennreal_ofReal
  exact MeasureTheory.lintegral_lintegral_swap hf_meas.aemeasurable

/-- Marginal observation law under the state-space model equals Lebesgue measure weighted by the
normalizing predictive integral $\nu_{n+1}(\mathcal{L}_{\mathbf{y}})$. -/
theorem IsStateSpaceObservationRealization.map_obs_eq_withDensity_measureEval {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b)
    (hh : Measurable S.obsMap) (hG : S.obsNoiseScale.det ≠ 0) (n : ℕ) :
    P.map (b (n + 1)) =
      volume.withDensity fun y ↦
        ENNReal.ofReal
          (ProbabilityTheory.measureEval (predictiveStateMeasure S P x n)
            (obsLikelihoodWeight S.obsNoiseScale S.obsMap y)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let ν : Measure (EuclideanSpace ℝ (Fin m)) := predictiveStateMeasure S P x n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_predictiveStateMeasure S h n
  have ht_nonneg : 0 ≤ ((n : ℝ) + 1) * S.dt := mul_nonneg (by positivity) S.dt_pos.le
  have hX_meas : Measurable (fun ω ↦ x ((n + 1) * S.dt) ω) := h.measurable_state ht_nonneg
  have hL_meas : Measurable (Matrix.toEuclideanCLM (𝕜 := ℝ) S.obsNoiseScale) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S.obsNoiseScale).continuous.measurable
  have hb_aem : AEMeasurable (b (n + 1)) P := by
    have heq : b (n + 1) = fun ω ↦
        S.obsMap (x ((n + 1) * S.dt) ω) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) S.obsNoiseScale (W (n + 1) ω) := by
      funext ω
      simpa only [Nat.cast_add, Nat.cast_one, Matrix.toEuclideanCLM_apply] using h.obs_eq (n + 1) ω
    rw [heq]
    exact (hh.comp hX_meas).aemeasurable.add
      (hL_meas.comp_aemeasurable (h.obsNoise_hasLaw (n + 1)).aemeasurable)
  have hZ_eq : ∀ y : EuclideanSpace ℝ (Fin k),
      ENNReal.ofReal (ProbabilityTheory.measureEval ν
        (obsLikelihoodWeight S.obsNoiseScale S.obsMap y)) =
        ∫⁻ x₀, ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap y x₀) ∂ν := fun y ↦ by
    rw [ProbabilityTheory.measureEval_apply,
      ofReal_integral_eq_lintegral_ofReal
        (isBoundedMeasurable_obsLikelihoodWeight S.obsNoiseScale hh y).integrable_finite
        (Filter.Eventually.of_forall (obsLikelihoodWeight_nonneg S.obsNoiseScale S.obsMap y))]
  ext C hC
  have hjoint := h.joint_state_obs_apply hh hG n MeasurableSet.univ hC
  have hmap_snd : (P.map (fun ω ↦ (x ((n + 1) * S.dt) ω, b (n + 1) ω))) (Set.univ ×ˢ C) =
      (P.map (b (n + 1))) C := by
    rw [Set.univ_prod, ← Measure.map_apply measurable_snd hC,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hX_meas.aemeasurable.prodMk hb_aem)]
    rfl
  rw [hmap_snd] at hjoint
  rw [withDensity_apply _ hC]
  simp_rw [Measure.restrict_univ] at hjoint
  exact hjoint.trans (setLIntegral_congr_fun hC fun y _ ↦ (hZ_eq y).symm)

/-- Exact Bayesian posterior disintegration of the single-step joint state-observation law:
$\mathbb{P}(\mathbf{x}^{n+1} \in B, \mathbf{b}^{n+1} \in C) = \int_C
\Psi_{\mathcal{L}_{\mathbf{y}}}(\nu_{n+1})(B)\,
(\mathrm{Law}\,\mathbf{b}^{n+1})(\mathrm{d}\mathbf{y})$. -/
theorem IsStateSpaceObservationRealization.bayes_posterior_disintegration {m k : ℕ}
    {S : StateSpaceDiffusion m k} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {W b : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : IsStateSpaceObservationRealization S ℱ P x w W b)
    (hh : Measurable S.obsMap) (hG : S.obsNoiseScale.det ≠ 0) (n : ℕ)
    {B : Set (EuclideanSpace ℝ (Fin m))} {C : Set (EuclideanSpace ℝ (Fin k))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (P.map (fun ω ↦ (x ((n + 1) * S.dt) ω, b (n + 1) ω))) (B ×ˢ C) =
      ∫⁻ y in C, stepPosteriorMeasure S y (predictiveStateMeasure S P x n) B
        ∂(P.map (b (n + 1))) := by
  let ν : Measure (EuclideanSpace ℝ (Fin m)) := predictiveStateMeasure S P x n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_predictiveStateMeasure S h n
  let Z : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (ProbabilityTheory.measureEval ν
      (obsLikelihoodWeight S.obsNoiseScale S.obsMap y))
  have hZ_eq : ∀ y, Z y =
      ∫⁻ x₀, ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap y x₀) ∂ν := fun y ↦ by
    simp only [Z, ProbabilityTheory.measureEval_apply]
    exact ofReal_integral_eq_lintegral_ofReal
      (isBoundedMeasurable_obsLikelihoodWeight S.obsNoiseScale hh y).integrable_finite
      (Filter.Eventually.of_forall (obsLikelihoodWeight_nonneg S.obsNoiseScale S.obsMap y))
  have hf_meas : Measurable fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap p.1 p.2) :=
    (measurable_uncurry_obsLikelihoodWeight S.obsNoiseScale hh).ennreal_ofReal
  have hZ_meas : Measurable Z := by
    simp_rw [show Z = fun y ↦ ∫⁻ x₀,
        ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap y x₀) ∂ν from funext hZ_eq]
    exact hf_meas.lintegral_prod_right
  have hnum_meas : Measurable fun y ↦
      ∫⁻ x₀ in B, ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap y x₀) ∂ν :=
    hf_meas.lintegral_prod_right
  have hpost_eq : ∀ y, stepPosteriorMeasure S y ν B =
      (Z y)⁻¹ * ∫⁻ x₀ in B,
        ENNReal.ofReal (obsLikelihoodWeight S.obsNoiseScale S.obsMap y x₀) ∂ν := fun y ↦ by
    rw [stepPosteriorMeasure_apply,
      ProbabilityTheory.boltzmannGibbs_of_pos (measureEval_obsLikelihoodWeight_pos hG hh y ν),
      smul_apply, withDensity_apply _ hB, smul_eq_mul]
  have hpost_meas : Measurable fun y ↦ stepPosteriorMeasure S y ν B := by
    simp_rw [hpost_eq]
    exact hZ_meas.inv.mul hnum_meas
  rw [h.joint_state_obs_apply hh hG n hB hC, h.map_obs_eq_withDensity_measureEval hh hG n,
    MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul _ hZ_meas hpost_meas hC]
  refine setLIntegral_congr_fun hC fun y _ ↦ ?_
  have hZ_ne0 : Z y ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (measureEval_obsLikelihoodWeight_pos hG hh y ν)).ne'
  simp only [ν, Pi.mul_apply, hpost_eq y, ← mul_assoc,
    ENNReal.mul_inv_cancel hZ_ne0 ENNReal.ofReal_ne_top, one_mul]

/-! ### Non-degenerate intended-domain benchmark: ship azimuth tracking -/

/-- Two-dimensional constant-drift, constant-diffusion ship azimuth benchmark ($m = 2$, $k = 1$)
with drift $\mathbf{f}(\mathbf{x}, t) = (0.002, -0.06)$, scalar diffusion coefficient
$g(\mathbf{x}, t) = \sqrt{10^{-6}}$, Section 3 nonlinear azimuth observation
$h(x_0, x_1) = \arctan(x_1 / x_0)$, observation noise scale $G = \sqrt{25 \cdot 10^{-6}} I_1$,
and step size $\delta = 1$ (see `ShipAzimuthProblem.lean` for Section 3's 4D second-order
velocity random walk). -/
noncomputable def shipAzimuthDiffusion : StateSpaceDiffusion 2 1 where
  drift := fun _ _ ↦ WithLp.toLp 2 ![0.002, -0.06]
  diffusion := fun _ _ ↦ Real.sqrt ((10 : ℝ) ^ (-6 : ℤ))
  obsMap := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.arctan (x 1 / x 0)
  obsNoiseScale := Real.sqrt (25 * (10 : ℝ) ^ (-6 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  obsNoiseScale_diag := Matrix.isDiag_smul_one (Fin 1) _
  dt := 1
  dt_pos := zero_lt_one
  dim_le := by omega

/-- Definitional unfolding of `shipAzimuthDiffusion`. -/
lemma shipAzimuthDiffusion_def :
    shipAzimuthDiffusion =
      { drift := fun _ _ ↦ WithLp.toLp 2 ![0.002, -0.06]
        diffusion := fun _ _ ↦ Real.sqrt ((10 : ℝ) ^ (-6 : ℤ))
        obsMap := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.arctan (x 1 / x 0)
        obsNoiseScale := Real.sqrt (25 * (10 : ℝ) ^ (-6 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        obsNoiseScale_diag := Matrix.isDiag_smul_one (Fin 1) _
        dt := 1
        dt_pos := zero_lt_one
        dim_le := by omega } := rfl

/-- Evaluation of `shipAzimuthDiffusion.drift`. -/
@[simp, grind =]
lemma shipAzimuthDiffusion_drift (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    shipAzimuthDiffusion.drift x t = WithLp.toLp 2 ![0.002, -0.06] := rfl

/-- Evaluation of `shipAzimuthDiffusion.diffusion`. -/
@[simp, grind =]
lemma shipAzimuthDiffusion_diffusion (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    shipAzimuthDiffusion.diffusion x t = Real.sqrt ((10 : ℝ) ^ (-6 : ℤ)) := rfl

/-- Evaluation of `shipAzimuthDiffusion.obsMap`. -/
@[simp, grind =]
lemma shipAzimuthDiffusion_obsMap (x : EuclideanSpace ℝ (Fin 2)) :
    shipAzimuthDiffusion.obsMap x =
      WithLp.toLp 2 fun _ : Fin 1 ↦ Real.arctan (x 1 / x 0) := rfl

/-- Evaluation of `shipAzimuthDiffusion.obsNoiseScale`. -/
@[simp, grind =]
lemma shipAzimuthDiffusion_obsNoiseScale :
    shipAzimuthDiffusion.obsNoiseScale =
      Real.sqrt (25 * (10 : ℝ) ^ (-6 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Evaluation of `shipAzimuthDiffusion.dt`. -/
@[simp, grind =]
lemma shipAzimuthDiffusion_dt : shipAzimuthDiffusion.dt = 1 := rfl

/-- Measurability of the ship azimuth observation map $x \mapsto \arctan(x_1 / x_0)$. -/
lemma measurable_shipAzimuthDiffusion_obsMap : Measurable shipAzimuthDiffusion.obsMap := by
  have hfn : shipAzimuthDiffusion.obsMap = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ Real.arctan (x 1 / x 0) := rfl
  rw [hfn]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr ?_)
  intro _
  exact Real.continuous_arctan.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.div
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable)

/-- Non-singularity of the ship azimuth observation noise scale
$G = \sqrt{25 \cdot 10^{-6}} I_1$. -/
lemma det_shipAzimuthDiffusion_obsNoiseScale_ne_zero :
    shipAzimuthDiffusion.obsNoiseScale.det ≠ 0 := by
  rw [shipAzimuthDiffusion_obsNoiseScale, Matrix.det_smul, Fintype.card_fin, pow_one,
    Matrix.det_one, mul_one]
  positivity

/-- Intended-domain inhabitation witness: there exist an explicit product Wiener probability space
`(Ω, mΩ, ℱ, P)` and processes `(x, w, W, b)` satisfying
`IsStateSpaceObservationRealization shipAzimuthDiffusion ℱ P x w W b`. -/
theorem exists_isStateSpaceObservationRealization_shipAzimuth :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (x : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (w : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (W b : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      IsStateSpaceObservationRealization shipAzimuthDiffusion ℱ P x w W b := by
  let Ω₀ : Type := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := ProbabilityTheory.piGluedWienerMeasure (Fin 2)
  let w₀ : Fin 2 → ℝ≥0 → Ω₀ → ℝ := ProbabilityTheory.piGluedWienerProcess (Fin 2)
  have hm₀ : ∀ u : ℝ≥0, StronglyMeasurable (fun ω₀ (i : Fin 2) ↦ w₀ i u ω₀) := fun u ↦
    (measurable_pi_iff.mpr fun i ↦ by
      have heq : (fun ω₀ : Ω₀ ↦ w₀ i u ω₀) =
          (ProbabilityTheory.gluedWienerProcess u) ∘ fun ω₀ : Ω₀ ↦ ω₀ i := by
        ext ω₀; exact ProbabilityTheory.piGluedWienerProcess_apply (Fin 2) i u ω₀
      rw [heq]
      exact (ProbabilityTheory.measurable_gluedWienerProcess u).comp
        (measurable_pi_apply i)).stronglyMeasurable
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    Filtration.natural (fun u ω₀ (i : Fin 2) ↦ w₀ i u ω₀) hm₀
  have hWF₀ : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ₀ w₀ P₀ :=
    ProbabilityTheory.isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  let Ω₁ : Type := ℕ → EuclideanSpace ℝ (Fin 1)
  let P₁ : Measure Ω₁ :=
    Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))
  let Ω : Type := Ω₀ × Ω₁
  let P : Measure Ω := P₀.prod P₁
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ (ℱ₀ t).comap Prod.fst
      mono' := fun _ _ hst ↦ MeasurableSpace.comap_mono (ℱ₀.mono hst)
      le' := fun t ↦ (MeasurableSpace.comap_mono (ℱ₀.le t)).trans measurable_fst.comap_le }
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0.01, 20]
  let driftVec : EuclideanSpace ℝ (Fin 2) := !₂[0.002, -0.06]
  let g : ℝ := Real.sqrt ((10 : ℝ) ^ (-6 : ℤ))
  let w : ℝ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
    WithLp.toLp 2 fun i : Fin 2 ↦ w₀ i t.toNNReal ω.1
  let x : ℝ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ x₀ + t • driftVec + g • w t ω
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun n ω ↦ ω.2 n
  let b : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun n ω ↦
    shipAzimuthDiffusion.obsMap (x (n * shipAzimuthDiffusion.dt) ω) +
      shipAzimuthDiffusion.obsNoiseScale.toEuclideanLin (W n ω)
  have hbrownian : ProbabilityTheory.IsStandardBrownianVec w P := by
    rw [ProbabilityTheory.isStandardBrownianVec_iff]
    refine ⟨fun ω ↦ by ext i; simp [w, w₀], fun ω ↦ ?_, fun t ↦ ?_, fun i ↦ ⟨fun I ↦ ?_⟩, ?_⟩
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦
        (ProbabilityTheory.continuous_gluedWienerProcess (ω.1 i)).comp continuous_real_toNNReal
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ ?_)
      have heq : (fun ω : Ω ↦ w₀ i t.toNNReal ω.1) =
          (ProbabilityTheory.gluedWienerProcess t.toNNReal) ∘ (fun ω₀ : Ω₀ ↦ ω₀ i) ∘ Prod.fst := by
        ext ω; exact ProbabilityTheory.piGluedWienerProcess_apply (Fin 2) i t.toNNReal ω.1
      rw [heq]
      exact (ProbabilityTheory.measurable_gluedWienerProcess t.toNNReal).comp
        ((measurable_pi_apply i).comp measurable_fst)
    · have hmp : MeasurePreserving (fun ω : Ω ↦ ω.1 i) P ProbabilityTheory.stdWienerInfinitePi :=
        (measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.stdWienerInfinitePi) i).comp
          measurePreserving_fst
      convert (ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.hasLaw I).comp
        hmp.hasLaw using 1
      ext ω t; simp [w, w₀]
    · have hmeas : ∀ _ : Fin 2, Measurable (fun (η : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) ↦
          ProbabilityTheory.gluedWienerProcess t η) := fun _ ↦
        measurable_pi_iff.mpr fun t ↦ ProbabilityTheory.measurable_gluedWienerProcess t
      have hindep : ProbabilityTheory.iIndepFun (fun (i : Fin 2) (ω : Ω) ↦ ω.1 i) P := by
        have hm_i : ∀ i : Fin 2, AEMeasurable (fun ω : Ω ↦ ω.1 i) P := fun i ↦ by
          change AEMeasurable (((fun ω₀ : Ω₀ ↦ ω₀ i) ∘ Prod.fst)) P
          exact ((measurable_pi_apply i).comp measurable_fst).aemeasurable
        rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hm_i]
        have hmap0 : P.map (fun (ω : Ω) (i : Fin 2) ↦ ω.1 i) = P₀ := measurePreserving_fst.map_eq
        have hrhs : ∀ i : Fin 2, P.map (fun ω : Ω ↦ ω.1 i) =
            ProbabilityTheory.stdWienerInfinitePi := fun i ↦
          ((measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.stdWienerInfinitePi) i).comp
            measurePreserving_fst).map_eq
        rw [hmap0]
        simp_rw [hrhs]
        rfl
      convert hindep.comp
        (fun _ η (t : ℝ≥0) ↦ ProbabilityTheory.gluedWienerProcess t η) hmeas using 1
      ext i ω t; simp [w, w₀]
  have hbrownian_filtered : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ
      (fun (i : Fin 2) (t : ℝ≥0) ω ↦ w t ω i) P := by
    refine ⟨inferInstance, hbrownian.coord_preBrownian, fun i t ↦ ?_, fun s t hst ↦ ⟨?_, ?_⟩⟩
    · have had₀ : Measurable[ℱ₀ t] (fun ω₀ ↦ w₀ i t ω₀) := hWF₀.2.2.1 i t
      have hsub : Measurable[ℱ t] ((fun ω₀ ↦ w₀ i t ω₀) ∘ Prod.fst) :=
        had₀.comp (comap_measurable Prod.fst)
      convert hsub using 1
      ext ω; simp [w, Real.toNNReal_coe]
    · exact hbrownian.iIndepFun_coord_sub s.coe_nonneg (by exact_mod_cast hst)
    · let f₀ : Ω₀ → (Fin 2 → ℝ) := fun ω₀ i ↦ w₀ i t ω₀ - w₀ i s ω₀
      have hind₀ : ProbabilityTheory.Indep (MeasurableSpace.comap f₀ inferInstance) (ℱ₀ s) P₀ :=
        (hWF₀.2.2.2 hst).2
      have hf₀_meas : Measurable f₀ := measurable_pi_iff.mpr fun i ↦
        ((hWF₀.2.2.1 i t).mono (ℱ₀.le t) le_rfl).sub ((hWF₀.2.2.1 i s).mono (ℱ₀.le s) le_rfl)
      have heq_sub : (fun ω : Ω ↦ fun i : Fin 2 ↦ (w (t : ℝ) ω).ofLp i - (w (s : ℝ) ω).ofLp i) =
          f₀ ∘ Prod.fst := by
        ext ω i; simp [f₀, w, Real.toNNReal_coe]
      rw [heq_sub, ← MeasurableSpace.comap_comp, ProbabilityTheory.Indep_iff]
      rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
      rw [← Set.preimage_inter,
        measurePreserving_fst.measure_preimage
          ((hf₀_meas.comap_le A₁ hA₁).inter (ℱ₀.le s A₂ hA₂)).nullMeasurableSet,
        measurePreserving_fst.measure_preimage (hf₀_meas.comap_le A₁ hA₁).nullMeasurableSet,
        measurePreserving_fst.measure_preimage (ℱ₀.le s A₂ hA₂).nullMeasurableSet]
      exact (ProbabilityTheory.Indep_iff _ _ _).1 hind₀ A₁ A₂ hA₁ hA₂
  have hstate_sde : ∀ i : Fin 2,
      ProbabilityTheory.IsBrownianItoProcess
        (hbrownian_filtered.coord_isFilteredPreBrownianReal i)
        (fun ω ↦ x 0 ω i)
        (fun (s : ℝ≥0) ω ↦ shipAzimuthDiffusion.drift (x s ω) s i)
        (fun (s : ℝ≥0) ω ↦ shipAzimuthDiffusion.diffusion (x s ω) s)
        (fun (t : ℝ≥0) ω ↦ x t ω i) := by
    intro i
    let hW := hbrownian_filtered.coord_isFilteredPreBrownianReal i
    have hc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ w (t : ℝ) ω i) :=
      (hbrownian.coord_isBrownianReal i).cont
    have hb_int : TauCeti.BrownianIntegrable ℱ P (fun _ _ ↦ driftVec i) :=
      (TauCeti.brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
    have hσ_int : TauCeti.BrownianIntegrable ℱ P (fun _ _ ↦ g) :=
      (TauCeti.brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
    have hX0_eq : (fun ω ↦ x 0 ω i) = fun _ ↦ x₀ i := by
      ext ω; simp [x, hbrownian.init_zero ω]
    have hb_eq : (fun (s : ℝ≥0) ω ↦ shipAzimuthDiffusion.drift (x s ω) s i) =
        fun _ _ ↦ driftVec i := rfl
    have hσ_eq : (fun (s : ℝ≥0) ω ↦ shipAzimuthDiffusion.diffusion (x s ω) s) =
        fun _ _ ↦ g := rfl
    rw [hX0_eq, hb_eq, hσ_eq, ProbabilityTheory.isBrownianItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const _, hb_int, hσ_int, fun t ↦ ?_, ?_, fun t ↦ ?_⟩
    · have hwt : StronglyMeasurable[ℱ t] (fun ω ↦ w (t : ℝ) ω i) :=
        (hW.adapted t).stronglyMeasurable
      have heq : (fun ω ↦ (x (t : ℝ) ω).ofLp i) =
          fun ω ↦ x₀.ofLp i + (t : ℝ) * driftVec.ofLp i + g * (w (t : ℝ) ω).ofLp i := by
        ext ω; simp [x]
      change StronglyMeasurable[ℱ t] (fun ω ↦ (x (t : ℝ) ω).ofLp i)
      rw [heq]
      exact stronglyMeasurable_const.add (hwt.const_mul g)
    · filter_upwards with ω
      have hw_cont : Continuous (fun t : ℝ≥0 ↦ w (t : ℝ) ω i) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp (hbrownian.continuous_path ω)).comp
          continuous_subtype_val
      have heq : (fun t : ℝ≥0 ↦ x (t : ℝ) ω i) =
          fun t : ℝ≥0 ↦ x₀ i + (t : ℝ) * driftVec i + g * w (t : ℝ) ω i := by ext t; simp [x]
      rw [heq]
      exact (continuous_const.add (continuous_subtype_val.mul continuous_const)).add
        (continuous_const.mul hw_cont)
    · have hito := (hW.itoIntegral_const_indist hc (ξ := fun _ ↦ g)
        stronglyMeasurable_const (memLp_const g)).ae_eq_eval t
      filter_upwards [hito] with ω hω
      have hω' : hW.itoIntegral (fun _ _ ↦ g) t ω = g * (w (t : ℝ) ω i - w (0 : ℝ≥0) ω i) := hω
      have hw0 : w (0 : ℝ≥0) ω i = 0 := by simp [hbrownian.init_zero ω]
      have hdrift_int : ∫ _s, driftVec i ∂(TauCeti.Probability.timeMeasure t) =
          (t : ℝ) * driftVec i := by
        rw [integral_const, Measure.real, TauCeti.Probability.timeMeasure_univ,
          ENNReal.coe_toReal, smul_eq_mul, mul_comm]
      rw [hdrift_int, hω', hw0, sub_zero]
      simp [x]
  have hobs_hasLaw : ∀ n : ℕ, ProbabilityTheory.HasLaw (W n)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) P := fun n ↦
    ((measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) n).comp
      measurePreserving_snd).hasLaw
  have hobs_iIndep : ProbabilityTheory.iIndepFun W P := by
    have hmW : ∀ n : ℕ, Measurable (W n) := fun n ↦
      (measurable_pi_apply n).comp measurable_snd
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hmW]
    have hmap1 : P.map (fun ω n ↦ W n ω) = P₁ := measurePreserving_snd.map_eq
    rw [hmap1]
    simp_rw [(hobs_hasLaw _).map_eq]
    rfl
  have hobs_indep_filt : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω n ↦ W n ω) inferInstance) (⨆ t : ℝ≥0, ℱ t) P := by
    have hprod_ind : ProbabilityTheory.IndepFun (Prod.snd : Ω → Ω₁) (Prod.fst : Ω → Ω₀) P :=
      (ProbabilityTheory.indepFun_prod measurable_id measurable_id).symm
    have hfilt_le : ⨆ t : ℝ≥0, ℱ t ≤ MeasurableSpace.comap (Prod.fst : Ω → Ω₀) inferInstance :=
      iSup_le fun t ↦ MeasurableSpace.comap_mono (ℱ₀.le t)
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ P).mp hprod_ind) hfilt_le
  exact ⟨Ω, inferInstance, ℱ, P, x, w, W, b,
    ⟨inferInstance, hbrownian, hbrownian_filtered, hstate_sde, hobs_hasLaw, hobs_iIndep,
      hobs_indep_filt, fun _ _ ↦ rfl⟩⟩

/-- Negative non-vacuity witness: the identically zero process `x ≡ 0` cannot satisfy
`IsStateSpaceObservationRealization shipAzimuthDiffusion ℱ P` on any filtered probability space
`(Ω, mΩ, ℱ, P)` (contradicting the nonzero benchmark drift `(0.002, -0.06)`). -/
theorem not_isStateSpaceObservationRealization_zero_shipAzimuth
    (Ω : Type*) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (w : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (W b : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) :
    ¬ IsStateSpaceObservationRealization shipAzimuthDiffusion ℱ P (fun _ _ ↦ 0) w W b := by
  intro h
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : IsProbabilityMeasure (TauCeti.Probability.timeMeasure 1) :=
    ⟨by rw [TauCeti.Probability.timeMeasure_univ]; rfl⟩
  have hint := (h.state_sde 0).integral_eq (h.brownian.coord_isBrownianReal 0).cont 1
  dsimp only at hint
  have hlhs : ∫ _ω : Ω, (0 : EuclideanSpace ℝ (Fin 2)) 0 ∂P = 0 := by simp
  have hfn : (fun _p : ℝ≥0 × Ω ↦ shipAzimuthDiffusion.drift 0 _p.1 0) = fun _ ↦ (0.002 : ℝ) := rfl
  have hrhs : ∫ _p : ℝ≥0 × Ω,
      shipAzimuthDiffusion.drift 0 _p.1 0 ∂((TauCeti.Probability.timeMeasure 1).prod P) =
      (0.002 : ℝ) := by
    rw [hfn, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hlhs, hrhs, zero_add] at hint
  norm_num at hint

/-! ### Part B: Conjugate Gaussian product fusion calculus -/

/-- Harmonic-sum fused variance $\bar{v} = \frac{v_1 v_2}{v_1 + v_2}$ of two one-dimensional
Gaussians with variances $v_1, v_2$. -/
noncomputable def gaussianFusionVar (v₁ v₂ : ℝ) : ℝ := (v₁ * v₂) / (v₁ + v₂)

/-- Definitional unfolding of `gaussianFusionVar`. -/
lemma gaussianFusionVar_def (v₁ v₂ : ℝ) :
    gaussianFusionVar v₁ v₂ = (v₁ * v₂) / (v₁ + v₂) := rfl

/-- Evaluation of `gaussianFusionVar`. -/
@[simp, grind =]
lemma gaussianFusionVar_apply (v₁ v₂ : ℝ) :
    gaussianFusionVar v₁ v₂ = (v₁ * v₂) / (v₁ + v₂) := rfl

/-- Precision-weighted fused mean $\bar{a} = \frac{a_1 v_2 + a_2 v_1}{v_1 + v_2}$ of two
one-dimensional Gaussians $\mathcal{N}(a_1, v_1)$ and $\mathcal{N}(a_2, v_2)$. -/
noncomputable def gaussianFusionMean (a₁ v₁ a₂ v₂ : ℝ) : ℝ :=
  (a₁ * v₂ + a₂ * v₁) / (v₁ + v₂)

/-- Definitional unfolding of `gaussianFusionMean`. -/
lemma gaussianFusionMean_def (a₁ v₁ a₂ v₂ : ℝ) :
    gaussianFusionMean a₁ v₁ a₂ v₂ = (a₁ * v₂ + a₂ * v₁) / (v₁ + v₂) := rfl

/-- Evaluation of `gaussianFusionMean`. -/
@[simp, grind =]
lemma gaussianFusionMean_apply (a₁ v₁ a₂ v₂ : ℝ) :
    gaussianFusionMean a₁ v₁ a₂ v₂ = (a₁ * v₂ + a₂ * v₁) / (v₁ + v₂) := rfl

/-- Quadratic mismatch phase $\phi = \frac{(a_1 - a_2)^2}{2 (v_1 + v_2)}$ arising from the
product of two one-dimensional Gaussians $\mathcal{N}(a_1, v_1)$ and $\mathcal{N}(a_2, v_2)$. -/
noncomputable def gaussianFusionPhase (a₁ v₁ a₂ v₂ : ℝ) : ℝ :=
  (a₁ - a₂) ^ 2 / (2 * (v₁ + v₂))

/-- Definitional unfolding of `gaussianFusionPhase`. -/
lemma gaussianFusionPhase_def (a₁ v₁ a₂ v₂ : ℝ) :
    gaussianFusionPhase a₁ v₁ a₂ v₂ = (a₁ - a₂) ^ 2 / (2 * (v₁ + v₂)) := rfl

/-- Evaluation of `gaussianFusionPhase`. -/
@[simp, grind =]
lemma gaussianFusionPhase_apply (a₁ v₁ a₂ v₂ : ℝ) :
    gaussianFusionPhase a₁ v₁ a₂ v₂ = (a₁ - a₂) ^ 2 / (2 * (v₁ + v₂)) := rfl

/-- Strict positivity of the fused Gaussian variance for $v_1 > 0$ and $v_2 > 0$. -/
theorem gaussianFusionVar_pos {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    0 < gaussianFusionVar v₁ v₂ := by
  rw [gaussianFusionVar_apply]
  positivity

/-- Nonnegativity of the Gaussian fusion phase whenever $v_1 + v_2 \ge 0$. -/
theorem gaussianFusionPhase_nonneg (a₁ v₁ a₂ v₂ : ℝ) (hv : 0 ≤ v₁ + v₂) :
    0 ≤ gaussianFusionPhase a₁ v₁ a₂ v₂ := by
  rw [gaussianFusionPhase_apply]
  positivity

/-- Symmetry of the fused Gaussian variance: $\bar{v}(v_1, v_2) = \bar{v}(v_2, v_1)$. -/
theorem gaussianFusionVar_comm (v₁ v₂ : ℝ) :
    gaussianFusionVar v₁ v₂ = gaussianFusionVar v₂ v₁ := by
  simp only [gaussianFusionVar_apply, mul_comm, add_comm]

/-- Symmetry of the fused Gaussian mean:
$\bar{a}(a_1, v_1, a_2, v_2) = \bar{a}(a_2, v_2, a_1, v_1)$. -/
theorem gaussianFusionMean_comm (a₁ v₁ a₂ v₂ : ℝ) :
    gaussianFusionMean a₁ v₁ a₂ v₂ = gaussianFusionMean a₂ v₂ a₁ v₁ := by
  simp only [gaussianFusionMean_apply, add_comm]

/-- Symmetry of the Gaussian fusion phase:
$\phi(a_1, v_1, a_2, v_2) = \phi(a_2, v_2, a_1, v_1)$. -/
theorem gaussianFusionPhase_comm (a₁ v₁ a₂ v₂ : ℝ) :
    gaussianFusionPhase a₁ v₁ a₂ v₂ = gaussianFusionPhase a₂ v₂ a₁ v₁ := by
  simp only [gaussianFusionPhase_apply, sub_sq_comm, add_comm]

/-- When the two variances are equal ($v_1 = v_2 = v \ne 0$), the fused Gaussian mean reduces to
the arithmetic midpoint $(a_1 + a_2) / 2$. -/
theorem gaussianFusionMean_self_var (a₁ a₂ v : ℝ) (hv : v ≠ 0) :
    gaussianFusionMean a₁ v a₂ v = (a₁ + a₂) / 2 := by
  rw [gaussianFusionMean_apply]
  field_simp
  ring

/-- Exact quadratic completion-of-squares identity for the sum of two Gaussian exponents:
$\frac{(x - a_1)^2}{2 v_1} + \frac{(x - a_2)^2}{2 v_2} =
\frac{(x - \bar{a})^2}{2 \bar{v}} + \phi$. -/
theorem gaussian_product_exponent_eq (x a₁ v₁ a₂ v₂ : ℝ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₁₂ : v₁ + v₂ ≠ 0) :
    (x - a₁) ^ 2 / (2 * v₁) + (x - a₂) ^ 2 / (2 * v₂) =
      (x - gaussianFusionMean a₁ v₁ a₂ v₂) ^ 2 / (2 * gaussianFusionVar v₁ v₂) +
        gaussianFusionPhase a₁ v₁ a₂ v₂ := by
  rw [gaussianFusionMean_apply, gaussianFusionVar_apply, gaussianFusionPhase_apply]
  field_simp
  ring

/-- Exact product factorization of two unnormalized one-dimensional Gaussian kernels:
$\exp\!\left(-\frac{(x - a_1)^2}{2 v_1}\right) \exp\!\left(-\frac{(x - a_2)^2}{2 v_2}\right)
= \exp\!\left(-\frac{(x - \bar{a})^2}{2 \bar{v}}\right) \exp(-\phi)$. -/
theorem exp_neg_gaussian_product (x a₁ v₁ a₂ v₂ : ℝ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₁₂ : v₁ + v₂ ≠ 0) :
    Real.exp (-(x - a₁) ^ 2 / (2 * v₁)) * Real.exp (-(x - a₂) ^ 2 / (2 * v₂)) =
      Real.exp (-(x - gaussianFusionMean a₁ v₁ a₂ v₂) ^ 2 / (2 * gaussianFusionVar v₁ v₂)) *
        Real.exp (-gaussianFusionPhase a₁ v₁ a₂ v₂) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hexp := gaussian_product_exponent_eq x a₁ v₁ a₂ v₂ hv₁ hv₂ hv₁₂
  simp only [neg_div]
  linarith

/-- Conjugate product identity for normalized one-dimensional Gaussian probability density
functions:
$p_{\mathcal{N}(a_1, v_1)}(x)\,p_{\mathcal{N}(a_2, v_2)}(x)
= p_{\mathcal{N}(\bar{a}, \bar{v})}(x)\,p_{\mathcal{N}(a_1, v_1 + v_2)}(a_2)$. -/
theorem gaussianPDFReal_mul_eq (a₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : 0 < v₁)
    (a₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : 0 < v₂) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal a₁ v₁ x * ProbabilityTheory.gaussianPDFReal a₂ v₂ x =
      ProbabilityTheory.gaussianPDFReal (gaussianFusionMean a₁ v₁ a₂ v₂)
        (gaussianFusionVar v₁ v₂).toNNReal x *
        ProbabilityTheory.gaussianPDFReal a₁ (v₁ + v₂) a₂ := by
  have hv₁_pos : (0 : ℝ) < v₁ := hv₁
  have hv₂_pos : (0 : ℝ) < v₂ := hv₂
  have hv_pos : 0 < gaussianFusionVar v₁ v₂ := gaussianFusionVar_pos hv₁_pos hv₂_pos
  have hv_coe : ((gaussianFusionVar v₁ v₂).toNNReal : ℝ) = gaussianFusionVar v₁ v₂ :=
    Real.coe_toNNReal _ hv_pos.le
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
    ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [hv_coe, NNReal.coe_add]
  have hsqrt :
      (Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ =
        (Real.sqrt (2 * Real.pi * gaussianFusionVar v₁ v₂))⁻¹ *
          (Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    rw [gaussianFusionVar_apply]
    have hv₁₂ : (v₁ : ℝ) + v₂ ≠ 0 := by positivity
    field_simp
  have hexp :
      Real.exp (-(x - a₁) ^ 2 / (2 * v₁)) * Real.exp (-(x - a₂) ^ 2 / (2 * v₂)) =
        Real.exp (-(x - gaussianFusionMean a₁ v₁ a₂ v₂) ^ 2 / (2 * gaussianFusionVar v₁ v₂)) *
          Real.exp (-(a₂ - a₁) ^ 2 / (2 * ((v₁ : ℝ) + v₂))) := by
    rw [exp_neg_gaussian_product x a₁ v₁ a₂ v₂ hv₁_pos.ne' hv₂_pos.ne' (by positivity),
      gaussianFusionPhase_apply, sub_sq_comm a₁ a₂]
    congr 2
    ring
  calc
    (Real.sqrt (2 * Real.pi * v₁))⁻¹ * Real.exp (-(x - a₁) ^ 2 / (2 * v₁)) *
        ((Real.sqrt (2 * Real.pi * v₂))⁻¹ * Real.exp (-(x - a₂) ^ 2 / (2 * v₂)))
      = ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹) *
          (Real.exp (-(x - a₁) ^ 2 / (2 * v₁)) * Real.exp (-(x - a₂) ^ 2 / (2 * v₂))) := by ring
    _ = ((Real.sqrt (2 * Real.pi * gaussianFusionVar v₁ v₂))⁻¹ *
          (Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹) *
          (Real.exp (-(x - gaussianFusionMean a₁ v₁ a₂ v₂) ^ 2 /
              (2 * gaussianFusionVar v₁ v₂)) *
            Real.exp (-(a₂ - a₁) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))) := by rw [hsqrt, hexp]
    _ = (Real.sqrt (2 * Real.pi * gaussianFusionVar v₁ v₂))⁻¹ *
          Real.exp (-(x - gaussianFusionMean a₁ v₁ a₂ v₂) ^ 2 /
            (2 * gaussianFusionVar v₁ v₂)) *
          ((Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ *
            Real.exp (-(a₂ - a₁) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))) := by ring

/-- Exact Lebesgue integral of the product of two unnormalized one-dimensional Gaussian kernels:
$\int_{\mathbb{R}} \exp\!\left(-\frac{(x - a_1)^2}{2 v_1} - \frac{(x - a_2)^2}{2 v_2}\right)
\,\mathrm{d}x = \sqrt{2\pi \bar{v}}\,\exp(-\phi)$. -/
theorem integral_exp_neg_gaussian_product (a₁ v₁ a₂ v₂ : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ∫ x : ℝ, Real.exp (-(x - a₁) ^ 2 / (2 * v₁) - (x - a₂) ^ 2 / (2 * v₂)) =
      Real.sqrt (2 * Real.pi * gaussianFusionVar v₁ v₂) *
        Real.exp (-gaussianFusionPhase a₁ v₁ a₂ v₂) := by
  have hv_pos : 0 < gaussianFusionVar v₁ v₂ := gaussianFusionVar_pos hv₁ hv₂
  let v : ℝ≥0 := (gaussianFusionVar v₁ v₂).toNNReal
  have hv_coe : (v : ℝ) = gaussianFusionVar v₁ v₂ := Real.coe_toNNReal _ hv_pos.le
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv_coe
    linarith
  let μ : ℝ := gaussianFusionMean a₁ v₁ a₂ v₂
  have hpoint : ∀ x : ℝ,
      Real.exp (-(x - a₁) ^ 2 / (2 * v₁) - (x - a₂) ^ 2 / (2 * v₂)) =
        (Real.sqrt (2 * Real.pi * gaussianFusionVar v₁ v₂) *
          Real.exp (-gaussianFusionPhase a₁ v₁ a₂ v₂)) *
          ProbabilityTheory.gaussianPDFReal μ v x := by
    intro x
    have hsub : -(x - a₁) ^ 2 / (2 * v₁) - (x - a₂) ^ 2 / (2 * v₂) =
        -(x - a₁) ^ 2 / (2 * v₁) + -(x - a₂) ^ 2 / (2 * v₂) := by ring
    rw [hsub, Real.exp_add,
      exp_neg_gaussian_product x a₁ v₁ a₂ v₂ hv₁.ne' hv₂.ne' (by positivity),
      ProbabilityTheory.gaussianPDFReal_def]
    dsimp only [μ]
    rw [hv_coe]
    have hsqrt_ne : Real.sqrt (2 * Real.pi * gaussianFusionVar v₁ v₂) ≠ 0 := by positivity
    rw [mul_comm (Real.sqrt _) (Real.exp (-gaussianFusionPhase a₁ v₁ a₂ v₂)), mul_assoc,
      ← mul_assoc (Real.sqrt _), mul_inv_cancel₀ hsqrt_ne, one_mul, mul_comm]
  simp_rw [hpoint, integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv_ne,
    mul_one]

end Papers.arxiv_0905_2181
end
