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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ship Azimuth Tracking Problem

Formalization of the two-dimensional ship azimuth random-walk tracking problem, nonlinear
azimuth observation calculus, Gaussian transition and observation laws, and joint product-space
probabilistic realization from Section 3 of Chorin and Tu, *"Non-Bayesian particle filters"*
(`arXiv:0905.2181v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0905.2181».shipBenchmarkX₀`, `Papers.«arxiv-0905.2181».shipBenchmarkY₀`,
  `Papers.«arxiv-0905.2181».shipBenchmarkDX₁`, `Papers.«arxiv-0905.2181».shipBenchmarkDY₁`,
  `Papers.«arxiv-0905.2181».shipBenchmarkSigma`, and `Papers.«arxiv-0905.2181».shipBenchmarkS`:
  standard numerical benchmark parameters $x_0 = 0.01$, $y_0 = 20$, $dx^1 = 0.002$,
  $dy^1 = -0.06$, $\sigma = 10^{-6} > 0$, and $s = 25 \cdot 10^{-6} > 0$.
* `Papers.«arxiv-0905.2181».azimuth`, `Papers.«arxiv-0905.2181».azimuthGrad`,
  `Papers.«arxiv-0905.2181».hasFDerivAt_azimuth`, and
  `Papers.«arxiv-0905.2181».norm_sq_azimuthGrad`: nonlinear azimuth observation function
  $\arctan(p_1 / p_0)$, its Euclidean gradient $(-p_1, p_0) / (p_0^2 + p_1^2)$, Fréchet
  differentiability on $p_0 \ne 0$, and exact inverse-norm-squared identity.
* `Papers.«arxiv-0905.2181».shipTrajectoryStep`,
  `Papers.«arxiv-0905.2181».shipTrajectory`, `Papers.«arxiv-0905.2181».shipObservation`,
  `Papers.«arxiv-0905.2181».hasLaw_shipTrajectoryStep_increment`, and
  `Papers.«arxiv-0905.2181».hasLaw_shipObservation`: recursive state-increment dynamics with
  $\mathcal{N}(dx^n, \sigma) \times \mathcal{N}(dy^n, \sigma)$ Gaussian transition law and noisy
  $\mathcal{N}(0, s)$ azimuth observations.
* `Papers.«arxiv-0905.2181».exists_shipTrajectory_realization` and
  `Papers.«arxiv-0905.2181».exists_shipTrajectory_realization_benchmark`: joint product-space
  probabilistic realization of the state trajectory and observation sequences `(ζ, ζb, b)` with
  mutual `iIndepFun` and step/observation `HasLaw` guarantees.

## Source correspondence

* `CT09regular.tex` (compiled text before `\end{document}`):
  * Section 3 (lines 235–270, Eqs. (5)–(6)): benchmark parameters,
    `shipTrajectoryStep`, `shipTrajectory`, `shipObservation`,
    `hasLaw_shipTrajectoryStep_increment`, `hasLaw_shipObservation`,
    `exists_shipTrajectory_realization`, and `exists_shipTrajectory_realization_benchmark`.
  * Section 4 (lines 291–334): `azimuth`, `azimuthGrad`, `hasFDerivAt_azimuth`, and
    `norm_sq_azimuthGrad`.

## Formalization notes

* In Section 3 of `CT09regular.tex` (line 248), the initial state condition is printed as
  $x^0 = y^0$ given rather than $x^0, y^0$ given, whereas the benchmark values specify
  $x_0 = 0.01 \ne 20 = y_0$ and initial displacement $(dx^1, dy^1) = (0.002, -0.06)$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_0905_2181

/-! ### 1. Benchmark Parameters for the Ship Azimuth Problem -/

/-- Benchmark initial horizontal ship position $x_0 = 0.01$. -/
noncomputable def shipBenchmarkX₀ : ℝ := 0.01

/-- Value of `shipBenchmarkX₀`. -/
@[simp, grind =]
lemma shipBenchmarkX₀_eq : shipBenchmarkX₀ = 0.01 := rfl

/-- Benchmark initial vertical ship position $y_0 = 20$. -/
noncomputable def shipBenchmarkY₀ : ℝ := 20

/-- Value of `shipBenchmarkY₀`. -/
@[simp, grind =]
lemma shipBenchmarkY₀_eq : shipBenchmarkY₀ = 20 := rfl

/-- Benchmark initial horizontal ship displacement $dx^1 = 0.002$. -/
noncomputable def shipBenchmarkDX₁ : ℝ := 0.002

/-- Value of `shipBenchmarkDX₁`. -/
@[simp, grind =]
lemma shipBenchmarkDX₁_eq : shipBenchmarkDX₁ = 0.002 := rfl

/-- Benchmark initial vertical ship displacement $dy^1 = -0.06$. -/
noncomputable def shipBenchmarkDY₁ : ℝ := -0.06

/-- Value of `shipBenchmarkDY₁`. -/
@[simp, grind =]
lemma shipBenchmarkDY₁_eq : shipBenchmarkDY₁ = -0.06 := rfl

/-- Benchmark step-to-step displacement innovation variance $\sigma = 10^{-6}$. -/
noncomputable def shipBenchmarkSigma : ℝ := (10 : ℝ) ^ (-6 : ℤ)

/-- Value of `shipBenchmarkSigma`. -/
@[simp, grind =]
lemma shipBenchmarkSigma_eq : shipBenchmarkSigma = (10 : ℝ) ^ (-6 : ℤ) := rfl

/-- Strict positivity $\sigma > 0$ of the benchmark displacement innovation variance. -/
lemma shipBenchmarkSigma_pos : 0 < shipBenchmarkSigma := by
  rw [shipBenchmarkSigma_eq]
  positivity

/-- Benchmark scalar azimuth observation noise variance $s = 25 \cdot 10^{-6}$. -/
noncomputable def shipBenchmarkS : ℝ := 25 * (10 : ℝ) ^ (-6 : ℤ)

/-- Value of `shipBenchmarkS`. -/
@[simp, grind =]
lemma shipBenchmarkS_eq : shipBenchmarkS = 25 * (10 : ℝ) ^ (-6 : ℤ) := rfl

/-- Strict positivity $s > 0$ of the benchmark observation noise variance. -/
lemma shipBenchmarkS_pos : 0 < shipBenchmarkS := by
  rw [shipBenchmarkS_eq]
  positivity

/-! ### 2. Azimuth Observation Map and Euclidean Gradient Calculus -/

/-- Planar azimuth observation function $f(p_0, p_1) = \arctan(p_1 / p_0)$. -/
noncomputable def azimuth (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan (p 1 / p 0)

/-- Definitional unfolding of `azimuth`. -/
lemma azimuth_def (p : EuclideanSpace ℝ (Fin 2)) :
    azimuth p = Real.arctan (p 1 / p 0) := rfl

/-- Evaluation of `azimuth`. -/
@[simp, grind =]
lemma azimuth_apply (p : EuclideanSpace ℝ (Fin 2)) :
    azimuth p = Real.arctan (p 1 / p 0) := rfl

/-- Euclidean gradient $\nabla f(p) = (-p_1 / (p_0^2 + p_1^2),\, p_0 / (p_0^2 + p_1^2))$ of the
planar azimuth observation map. -/
noncomputable def azimuthGrad (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2)]

/-- Definitional unfolding of `azimuthGrad`. -/
lemma azimuthGrad_def (p : EuclideanSpace ℝ (Fin 2)) :
    azimuthGrad p =
      WithLp.toLp 2 ![-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2)] := rfl

/-- Evaluation of `azimuthGrad`. -/
@[simp, grind =]
lemma azimuthGrad_apply (p : EuclideanSpace ℝ (Fin 2)) :
    azimuthGrad p =
      WithLp.toLp 2 ![-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2)] := rfl

/-- First partial derivative $\partial_x \arctan(y / x) = -y / (x^2 + y^2)$. -/
lemma azimuthGrad_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    azimuthGrad p 0 = -p 1 / (p 0 ^ 2 + p 1 ^ 2) := rfl

/-- Second partial derivative $\partial_y \arctan(y / x) = x / (x^2 + y^2)$. -/
lemma azimuthGrad_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    azimuthGrad p 1 = p 0 / (p 0 ^ 2 + p 1 ^ 2) := rfl

/-- Fréchet differentiability of the planar azimuth map $p \mapsto \arctan(p_1 / p_0)$ at any
point $p \in \mathbb{R}^2$ with $p_0 \ne 0$, with derivative dual to `azimuthGrad p`. -/
theorem hasFDerivAt_azimuth (p : EuclideanSpace ℝ (Fin 2)) (hp : p 0 ≠ 0) :
    HasFDerivAt azimuth
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (azimuthGrad p)) p := by
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(p 0 ^ 2)⁻¹)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) 0)) p :=
    (hasFDerivAt_inv hp).comp p h0
  have hdiv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 / q 0)
      (p 1 • ((ContinuousLinearMap.toSpanSingleton ℝ (-(p 0 ^ 2)⁻¹)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) 0)) +
        (p 0)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    simpa only [div_eq_mul_inv] using h1.fun_mul hinv
  have harctan : HasFDerivAt azimuth
      ((1 / (1 + (p 1 / p 0) ^ 2)) •
        (p 1 • ((ContinuousLinearMap.toSpanSingleton ℝ (-(p 0 ^ 2)⁻¹)).comp
            (EuclideanSpace.proj (𝕜 := ℝ) 0)) +
          (p 0)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 1)) p :=
    (Real.hasDerivAt_arctan (p 1 / p 0)).comp_hasFDerivAt p hdiv
  refine harctan.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, Pi.smul_apply, Pi.add_apply,
    Function.comp_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, azimuthGrad_apply_zero,
    azimuthGrad_apply_one]
  have hsum_ne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by positivity
  have hone_ne : 1 + (p 1 / p 0) ^ 2 ≠ 0 := by positivity
  field_simp

/-- Exact squared-norm identity for the azimuth gradient:
$f_x^2 + f_y^2 = (p_0^2 + p_1^2)^{-1}$ for all $p \in \mathbb{R}^2$. -/
theorem norm_sq_azimuthGrad (p : EuclideanSpace ℝ (Fin 2)) :
    azimuthGrad p 0 ^ 2 + azimuthGrad p 1 ^ 2 = (p 0 ^ 2 + p 1 ^ 2)⁻¹ := by
  rw [azimuthGrad_apply_zero, azimuthGrad_apply_one]
  by_cases h : p 0 ^ 2 + p 1 ^ 2 = 0
  · have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    simp [hp0, hp1]
  · field_simp
    ring

/-- Strict positivity of $f_x^2 + f_y^2$ whenever $(p_0, p_1) \ne (0, 0)$. -/
lemma norm_sq_azimuthGrad_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ≠ 0 ∨ p 1 ≠ 0) :
    0 < azimuthGrad p 0 ^ 2 + azimuthGrad p 1 ^ 2 := by
  rw [norm_sq_azimuthGrad]
  rcases hp with h0 | h1 <;> positivity

/-- Non-vanishing of at least one azimuth partial derivative whenever $(p_0, p_1) \ne (0, 0)$. -/
lemma azimuthGrad_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ≠ 0 ∨ p 1 ≠ 0) :
    azimuthGrad p 0 ≠ 0 ∨ azimuthGrad p 1 ≠ 0 := by
  have hpos := norm_sq_azimuthGrad_pos hp
  by_contra h
  push Not at h
  rw [h.1, h.2] at hpos
  linarith

/-! ### 3. Markov State-Increment Trajectory, Azimuth Observations, and Joint Realization -/

/-- Single recursive step of the ship position-velocity random walk: updates position by
$x^{n+1} = x^n + dx^{n+1}$, $y^{n+1} = y^n + dy^{n+1}$ and advances the velocity increment
to $(dx^{n+1} + \sqrt{\sigma}\,\zeta_1,\, dy^{n+1} + \sqrt{\sigma}\,\zeta_2)$. -/
noncomputable def shipTrajectoryStep (state : (ℝ × ℝ) × (ℝ × ℝ)) (σ : ℝ) (ζ : ℝ × ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((state.1.1 + state.2.1, state.1.2 + state.2.2),
    (state.2.1 + Real.sqrt σ * ζ.1, state.2.2 + Real.sqrt σ * ζ.2))

/-- Definitional unfolding of `shipTrajectoryStep`. -/
lemma shipTrajectoryStep_def (state : (ℝ × ℝ) × (ℝ × ℝ)) (σ : ℝ) (ζ : ℝ × ℝ) :
    shipTrajectoryStep state σ ζ =
      ((state.1.1 + state.2.1, state.1.2 + state.2.2),
        (state.2.1 + Real.sqrt σ * ζ.1, state.2.2 + Real.sqrt σ * ζ.2)) := rfl

/-- Evaluation of `shipTrajectoryStep`. -/
@[simp, grind =]
lemma shipTrajectoryStep_apply (x y dx dy σ ζ₁ ζ₂ : ℝ) :
    shipTrajectoryStep ((x, y), (dx, dy)) σ (ζ₁, ζ₂) =
      ((x + dx, y + dy), (dx + Real.sqrt σ * ζ₁, dy + Real.sqrt σ * ζ₂)) := rfl

/-- Recursive trajectory $n \mapsto ((x^n, y^n), (dx^{n+1}, dy^{n+1}))$ generated by iterating
`shipTrajectoryStep` from initial state $((x_0, y_0), (dx_1, dy_1))$, innovation variance $\sigma$,
and standard Gaussian innovations `ζ`. -/
noncomputable def shipTrajectory (x₀ y₀ dx₁ dy₁ σ : ℝ) (ζ : ℕ → ℝ × ℝ) :
    ℕ → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => ((x₀, y₀), (dx₁, dy₁))
  | n + 1 => shipTrajectoryStep (shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ n) σ (ζ n)

/-- Initial state and first displacement of `shipTrajectory`. -/
@[simp, grind =]
lemma shipTrajectory_zero (x₀ y₀ dx₁ dy₁ σ : ℝ) (ζ : ℕ → ℝ × ℝ) :
    shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ 0 = ((x₀, y₀), (dx₁, dy₁)) := rfl

/-- Recursive step relation of `shipTrajectory`. -/
@[simp, grind =]
lemma shipTrajectory_succ (x₀ y₀ dx₁ dy₁ σ : ℝ) (ζ : ℕ → ℝ × ℝ) (n : ℕ) :
    shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ (n + 1) =
      shipTrajectoryStep (shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ n) σ (ζ n) := rfl

/-- Position recursion $x^{n+1} = x^n + dx^{n+1}$ and $y^{n+1} = y^n + dy^{n+1}$ along
`shipTrajectory`. -/
theorem shipTrajectory_pos_succ (x₀ y₀ dx₁ dy₁ σ : ℝ) (ζ : ℕ → ℝ × ℝ) (n : ℕ) :
    (shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ (n + 1)).1 =
      ((shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ n).1.1 + (shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ n).2.1,
        (shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ n).1.2 + (shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ n).2.2) :=
  rfl

/-- Noisy scalar azimuth observation $b^n = \arctan(y^n / x^n) + \sqrt{s}\,\zeta_b^n$. -/
noncomputable def shipObservation (s x y ζb : ℝ) : ℝ :=
  azimuth !₂[x, y] + Real.sqrt s * ζb

/-- Definitional unfolding of `shipObservation`. -/
lemma shipObservation_def (s x y ζb : ℝ) :
    shipObservation s x y ζb = azimuth !₂[x, y] + Real.sqrt s * ζb := rfl

/-- Evaluation of `shipObservation`. -/
@[simp, grind =]
lemma shipObservation_apply (s x y ζb : ℝ) :
    shipObservation s x y ζb = azimuth !₂[x, y] + Real.sqrt s * ζb := rfl

/-- Given current state `(x, y, dx, dy)` and standard normal innovations
`ζ ~ N(0, 1) × N(0, 1)`, the updated increment `(dxNext, dyNext)` produced by
`shipTrajectoryStep` has product Gaussian law `N(dx, σ) × N(dy, σ)`. -/
theorem hasLaw_shipTrajectoryStep_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x y dx dy : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) {ζ : Ω → ℝ × ℝ}
    (hζ : ProbabilityTheory.HasLaw ζ
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (shipTrajectoryStep ((x, y), (dx, dy)) σ (ζ ω)).2)
      ((ProbabilityTheory.gaussianReal dx σ.toNNReal).prod
        (ProbabilityTheory.gaussianReal dy σ.toNNReal)) P := by
  let f₁ : ℝ → ℝ := fun u ↦ dx + Real.sqrt σ * u
  let f₂ : ℝ → ℝ := fun v ↦ dy + Real.sqrt σ * v
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  have hmap₁ : (ProbabilityTheory.gaussianReal 0 1).map f₁ =
      ProbabilityTheory.gaussianReal dx σ.toNNReal := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1
    ext
    simp [Real.sq_sqrt hσ, Real.coe_toNNReal _ hσ]
  have hmap₂ : (ProbabilityTheory.gaussianReal 0 1).map f₂ =
      ProbabilityTheory.gaussianReal dy σ.toNNReal := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1
    ext
    simp [Real.sq_sqrt hσ, Real.coe_toNNReal _ hσ]
  have hmp : MeasurePreserving (Prod.map f₁ f₂)
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
      ((ProbabilityTheory.gaussianReal dx σ.toNNReal).prod
        (ProbabilityTheory.gaussianReal dy σ.toNNReal)) := by
    refine ⟨hf₁.prodMap hf₂, ?_⟩
    rw [← Measure.map_prod_map _ _ hf₁ hf₂, hmap₁, hmap₂]
  exact hmp.fun_comp_hasLaw hζ

/-- Given position `(x, y)` and standard normal noise `ζb ~ N(0, 1)`, the observation noise
`W = √s * ζb` has law `N(0, s)` and `shipObservation s x y ζb` has law
`N(azimuth !₂[x, y], s)`. -/
theorem hasLaw_shipObservation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x y : ℝ) {s : ℝ} (hs : 0 ≤ s) {ζb : Ω → ℝ}
    (hζ : ProbabilityTheory.HasLaw ζb (ProbabilityTheory.gaussianReal 0 1) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ Real.sqrt s * ζb ω)
        (ProbabilityTheory.gaussianReal 0 s.toNNReal) P ∧
      ProbabilityTheory.HasLaw (fun ω ↦ shipObservation s x y (ζb ω))
        (ProbabilityTheory.gaussianReal (azimuth !₂[x, y]) s.toNNReal) P := by
  have hmW : Measurable (fun u : ℝ ↦ Real.sqrt s * u) := by fun_prop
  have hmObs : Measurable (fun u : ℝ ↦ shipObservation s x y u) := by
    simp only [shipObservation_apply]
    fun_prop
  have hW_map : (ProbabilityTheory.gaussianReal 0 1).map (fun u ↦ Real.sqrt s * u) =
      ProbabilityTheory.gaussianReal 0 s.toNNReal := by
    have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 (Real.sqrt s)
    simp only [mul_zero, add_zero, zero_add] at h
    rw [h]
    congr 1
    ext
    simp [Real.sq_sqrt hs, Real.coe_toNNReal _ hs]
  have hb_map : (ProbabilityTheory.gaussianReal 0 1).map
      (fun u ↦ shipObservation s x y u) =
      ProbabilityTheory.gaussianReal (azimuth !₂[x, y]) s.toNNReal := by
    simp only [shipObservation_apply]
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1
    ext
    simp [Real.sq_sqrt hs, Real.coe_toNNReal _ hs]
  have mpW : MeasurePreserving (fun u : ℝ ↦ Real.sqrt s * u)
      (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 s.toNNReal) :=
    ⟨hmW, hW_map⟩
  have mpObs : MeasurePreserving (fun u : ℝ ↦ shipObservation s x y u)
      (ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.gaussianReal (azimuth !₂[x, y]) s.toNNReal) :=
    ⟨hmObs, hb_map⟩
  exact ⟨mpW.fun_comp_hasLaw hζ, mpObs.fun_comp_hasLaw hζ⟩

private lemma measurable_shipTrajectory_prefix (x₀ y₀ dx₁ dy₁ σ : ℝ) (n : ℕ) :
    ∃ g : ({k : ℕ | k < n} → ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ),
      Measurable g ∧
      ∀ ζ : ℕ → ℝ × ℝ,
        shipTrajectory x₀ y₀ dx₁ dy₁ σ ζ n = g ({k : ℕ | k < n}.domRestrict ζ) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ((x₀, y₀), (dx₁, dy₁)), measurable_const, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨g, hg_meas, hg_eq⟩ := ih
    let restrictSub : ({k : ℕ | k < n + 1} → ℝ × ℝ) → ({k : ℕ | k < n} → ℝ × ℝ) :=
      fun x k ↦ x (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : {k : ℕ | k < n + 1})
    have hsub_meas : Measurable restrictSub :=
      Measurable.of_eval fun k ↦
        measurable_pi_apply (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : {k : ℕ | k < n + 1})
    let evalLast : ({k : ℕ | k < n + 1} → ℝ × ℝ) → ℝ × ℝ :=
      fun x ↦ x (⟨n, Nat.lt_succ_self n⟩ : {k : ℕ | k < n + 1})
    have hlast_meas : Measurable evalLast :=
      measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : {k : ℕ | k < n + 1})
    have hstep_meas : Measurable
        (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ shipTrajectoryStep q.1 σ q.2) := by
      simp only [shipTrajectoryStep_def]
      fun_prop
    refine ⟨fun x ↦ shipTrajectoryStep (g (restrictSub x)) σ (evalLast x),
      hstep_meas.comp ((hg_meas.comp hsub_meas).prodMk hlast_meas), fun ζ ↦ ?_⟩
    rw [shipTrajectory_succ, hg_eq ζ]
    rfl

private lemma measurable_shipTrajectory (x₀ y₀ dx₁ dy₁ σ : ℝ) (n : ℕ) :
    Measurable (fun x : ℕ → ℝ × ℝ ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ x n) := by
  obtain ⟨g, hg_meas, hg_eq⟩ := measurable_shipTrajectory_prefix x₀ y₀ dx₁ dy₁ σ n
  have heq : (fun x : ℕ → ℝ × ℝ ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ x n) =
      fun x ↦ g ({k : ℕ | k < n}.domRestrict x) := funext hg_eq
  rw [heq]
  exact hg_meas.comp (Set.measurable_restrict _)

/-- Joint product-space probabilistic realization of the recursive ship azimuth tracking model:
for any initial state `(x₀, y₀, dx₁, dy₁)` and variances `0 ≤ σ`, `0 ≤ s`, there exist a
probability space `(Ω, mΩ, P)`, innovation sequences `(ζ, ζb)`, and observation process `b` such
that:
1. `(x^{n+1}, y^{n+1}) = (x^n + dx^{n+1}, y^n + dy^{n+1})` for all `n`;
2. `b n = shipObservation s x^n y^n (ζb n)` for all `n`;
3. `ζ` is mutually independent (`iIndepFun ζ P`), `ζb` is mutually independent
   (`iIndepFun ζb P`), and the two entire sequences `ζ` and `ζb` are independent;
4. for each `n`, `ζ n ~ N(0, 1) × N(0, 1)` is independent of the trajectory state up to `n`, and
   at `n = 0` the updated velocity `(dx^2, dy^2)` has law `N(dx₁, σ) × N(dy₁, σ)`;
5. for each `n`, `W n = √s * ζb n ~ N(0, s)` is independent of the trajectory state up to `n`,
   and `b 0 ~ N(azimuth !₂[x₀, y₀], s)`. -/
theorem exists_shipTrajectory_realization (x₀ y₀ dx₁ dy₁ σ s : ℝ) (hσ : 0 ≤ σ) (hs : 0 ≤ s) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ζ : ℕ → Ω → ℝ × ℝ) (ζb : ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ n ω,
        (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) (n + 1)).1 =
          ((shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n).1.1 +
              (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n).2.1,
            (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n).1.2 +
              (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n).2.2)) ∧
      (∀ n ω,
        b n ω = shipObservation s
          (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n).1.1
          (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n).1.2
          (ζb n ω)) ∧
      ProbabilityTheory.iIndepFun ζ P ∧
      ProbabilityTheory.iIndepFun ζb P ∧
      ProbabilityTheory.IndepFun (fun ω k ↦ ζ k ω) (fun ω k ↦ ζb k ω) P ∧
      (∀ n,
        ProbabilityTheory.HasLaw (ζ n)
          ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) P ∧
        ProbabilityTheory.IndepFun
          (fun ω ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n) (ζ n) P) ∧
      ProbabilityTheory.HasLaw
        (fun ω ↦ (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) 1).2)
        ((ProbabilityTheory.gaussianReal dx₁ σ.toNNReal).prod
          (ProbabilityTheory.gaussianReal dy₁ σ.toNNReal)) P ∧
      ProbabilityTheory.HasLaw (b 0)
        (ProbabilityTheory.gaussianReal (azimuth !₂[x₀, y₀]) s.toNNReal) P ∧
      (∀ n,
        ProbabilityTheory.HasLaw (fun ω ↦ Real.sqrt s * ζb n ω)
          (ProbabilityTheory.gaussianReal 0 s.toNNReal) P ∧
        ProbabilityTheory.IndepFun
          (fun ω ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n)
          (fun ω ↦ Real.sqrt s * ζb n ω) P) := by
  let μStep : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
  let μObs : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let Ω₁ : Type := ℕ → ℝ × ℝ
  let Ω₂ : Type := ℕ → ℝ
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℕ ↦ μStep
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ : ℕ ↦ μObs
  let Ω : Type := Ω₁ × Ω₂
  let P : Measure Ω := P₁.prod P₂
  let ζ : ℕ → Ω → ℝ × ℝ := fun n ω ↦ ω.1 n
  let ζb : ℕ → Ω → ℝ := fun n ω ↦ ω.2 n
  let b : ℕ → Ω → ℝ := fun n ω ↦ shipObservation s
    (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n).1.1
    (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n).1.2
    (ζb n ω)
  have hmζ : ∀ n, Measurable (ζ n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hmζb : ∀ n, Measurable (ζb n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
  have hζ_law : ∀ n, ProbabilityTheory.HasLaw (ζ n) μStep P := fun n ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μStep) n).hasLaw).comp
      measurePreserving_fst.hasLaw
  have hζb_law : ∀ n, ProbabilityTheory.HasLaw (ζb n) μObs P := fun n ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μObs) n).hasLaw).comp
      measurePreserving_snd.hasLaw
  have hiζ : ProbabilityTheory.iIndepFun ζ P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hmζ]
    have hmap : P.map (fun ω n ↦ ζ n ω) = P₁ := measurePreserving_fst.map_eq
    rw [hmap]
    congrm Measure.infinitePi fun n ↦ ?_
    exact (hζ_law n).map_eq.symm
  have hiζb : ProbabilityTheory.iIndepFun ζb P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hmζb]
    have hmap : P.map (fun ω n ↦ ζb n ω) = P₂ := measurePreserving_snd.map_eq
    rw [hmap]
    congrm Measure.infinitePi fun n ↦ ?_
    exact (hζb_law n).map_eq.symm
  have hind_seq : ProbabilityTheory.IndepFun (fun ω k ↦ ζ k ω) (fun ω k ↦ ζb k ω) P :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hstep : ∀ n, ProbabilityTheory.HasLaw (ζ n) μStep P ∧
      ProbabilityTheory.IndepFun
        (fun ω ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n) (ζ n) P := by
    intro n
    have htraj_meas : Measurable (fun x : Ω₁ ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ x n) :=
      measurable_shipTrajectory x₀ y₀ dx₁ dy₁ σ n
    obtain ⟨g, hg_meas, hg_eq⟩ := measurable_shipTrajectory_prefix x₀ y₀ dx₁ dy₁ σ n
    have hdisj : Disjoint {k : ℕ | k < n} ({n} : Set ℕ) :=
      Set.disjoint_singleton_right.mpr (lt_irrefl n)
    have hind_dom : ProbabilityTheory.IndepFun
        (fun x : Ω₁ ↦ {k : ℕ | k < n}.domRestrict x)
        (fun x : Ω₁ ↦ ({n} : Set ℕ).domRestrict x) P₁ :=
      TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μStep) hdisj
    have heval_meas :
        Measurable (fun y : ({n} : Set ℕ) → ℝ × ℝ ↦ y (⟨n, rfl⟩ : ({n} : Set ℕ))) :=
      measurable_pi_apply (⟨n, rfl⟩ : ({n} : Set ℕ))
    have hind₁ : ProbabilityTheory.IndepFun
        (fun x : Ω₁ ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ x n) (fun x : Ω₁ ↦ x n) P₁ := by
      refine (hind_dom.comp hg_meas heval_meas).congr ?_ ?_
      · exact Filter.EventuallyEq.of_eq (funext fun x ↦ (hg_eq x).symm)
      · exact Filter.EventuallyEq.of_eq rfl
    have hind : ProbabilityTheory.IndepFun
        (fun ω : Ω ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n) (ζ n) P := by
      change ((fun x : Ω₁ ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ x n) ∘ Prod.fst) ⟂ᵢ[P]
        ((fun x : Ω₁ ↦ x n) ∘ Prod.fst)
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (htraj_meas.comp measurable_fst).aemeasurable
        ((measurable_pi_apply n).comp measurable_fst).aemeasurable]
      have hfst : P.map Prod.fst = P₁ := measurePreserving_fst.map_eq
      change Measure.map ((fun a : Ω₁ ↦ (shipTrajectory x₀ y₀ dx₁ dy₁ σ a n, a n)) ∘ Prod.fst) P =
        (Measure.map ((fun x : Ω₁ ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ x n) ∘ Prod.fst) P).prod
          (Measure.map ((fun x : Ω₁ ↦ x n) ∘ Prod.fst) P)
      rw [← Measure.map_map (htraj_meas.prodMk (measurable_pi_apply n)) measurable_fst, hfst,
        hind₁.map_prod_eq_prod_map_map htraj_meas.aemeasurable
          (measurable_pi_apply n).aemeasurable,
        ← Measure.map_map htraj_meas measurable_fst,
        ← Measure.map_map (measurable_pi_apply n) measurable_fst, hfst]
    exact ⟨hζ_law n, hind⟩
  have hvel1 : ProbabilityTheory.HasLaw
      (fun ω ↦ (shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) 1).2)
      ((ProbabilityTheory.gaussianReal dx₁ σ.toNNReal).prod
        (ProbabilityTheory.gaussianReal dy₁ σ.toNNReal)) P :=
    hasLaw_shipTrajectoryStep_increment x₀ y₀ dx₁ dy₁ hσ (hζ_law 0)
  have hb0 : ProbabilityTheory.HasLaw (b 0)
      (ProbabilityTheory.gaussianReal (azimuth !₂[x₀, y₀]) s.toNNReal) P :=
    (hasLaw_shipObservation x₀ y₀ hs (hζb_law 0)).2
  have hobs : ∀ n, ProbabilityTheory.HasLaw (fun ω ↦ Real.sqrt s * ζb n ω)
        (ProbabilityTheory.gaussianReal 0 s.toNNReal) P ∧
      ProbabilityTheory.IndepFun
        (fun ω ↦ shipTrajectory x₀ y₀ dx₁ dy₁ σ (fun k ↦ ζ k ω) n)
        (fun ω ↦ Real.sqrt s * ζb n ω) P := by
    intro n
    have hW_law : ProbabilityTheory.HasLaw (fun ω ↦ Real.sqrt s * ζb n ω)
        (ProbabilityTheory.gaussianReal 0 s.toNNReal) P :=
      (hasLaw_shipObservation x₀ y₀ hs (hζb_law n)).1
    have hW_meas : Measurable (fun y : Ω₂ ↦ Real.sqrt s * y n) :=
      measurable_const.mul (measurable_pi_apply n)
    exact ⟨hW_law, ProbabilityTheory.indepFun_prod (measurable_shipTrajectory x₀ y₀ dx₁ dy₁ σ n)
      hW_meas⟩
  exact ⟨Ω, inferInstance, P, ζ, ζb, b, inferInstance, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hiζ,
    hiζb, hind_seq, hstep, hvel1, hb0, hobs⟩

/-- Benchmark instantiation of `exists_shipTrajectory_realization` at
$(x_0, y_0, dx^1, dy^1, \sigma, s) = (0.01, 20, 0.002, -0.06, 10^{-6}, 25 \cdot 10^{-6})$. -/
theorem exists_shipTrajectory_realization_benchmark :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ζ : ℕ → Ω → ℝ × ℝ) (ζb : ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ n ω,
        (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
            shipBenchmarkSigma (fun k ↦ ζ k ω) (n + 1)).1 =
          ((shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
              shipBenchmarkSigma (fun k ↦ ζ k ω) n).1.1 +
              (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
                shipBenchmarkSigma (fun k ↦ ζ k ω) n).2.1,
            (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
                shipBenchmarkSigma (fun k ↦ ζ k ω) n).1.2 +
              (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
                shipBenchmarkSigma (fun k ↦ ζ k ω) n).2.2)) ∧
      (∀ n ω,
        b n ω = shipObservation shipBenchmarkS
          (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
            shipBenchmarkSigma (fun k ↦ ζ k ω) n).1.1
          (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
            shipBenchmarkSigma (fun k ↦ ζ k ω) n).1.2
          (ζb n ω)) ∧
      ProbabilityTheory.iIndepFun ζ P ∧
      ProbabilityTheory.iIndepFun ζb P ∧
      ProbabilityTheory.IndepFun (fun ω k ↦ ζ k ω) (fun ω k ↦ ζb k ω) P ∧
      (∀ n,
        ProbabilityTheory.HasLaw (ζ n)
          ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) P ∧
        ProbabilityTheory.IndepFun
          (fun ω ↦ shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁
            shipBenchmarkDY₁ shipBenchmarkSigma (fun k ↦ ζ k ω) n)
          (ζ n) P) ∧
      ProbabilityTheory.HasLaw
        (fun ω ↦ (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁
          shipBenchmarkDY₁ shipBenchmarkSigma (fun k ↦ ζ k ω) 1).2)
        ((ProbabilityTheory.gaussianReal shipBenchmarkDX₁ shipBenchmarkSigma.toNNReal).prod
          (ProbabilityTheory.gaussianReal shipBenchmarkDY₁ shipBenchmarkSigma.toNNReal)) P ∧
      ProbabilityTheory.HasLaw (b 0)
        (ProbabilityTheory.gaussianReal
          (azimuth !₂[shipBenchmarkX₀, shipBenchmarkY₀]) shipBenchmarkS.toNNReal) P ∧
      (∀ n,
        ProbabilityTheory.HasLaw (fun ω ↦ Real.sqrt shipBenchmarkS * ζb n ω)
          (ProbabilityTheory.gaussianReal 0 shipBenchmarkS.toNNReal) P ∧
        ProbabilityTheory.IndepFun
          (fun ω ↦ shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁
            shipBenchmarkDY₁ shipBenchmarkSigma (fun k ↦ ζ k ω) n)
          (fun ω ↦ Real.sqrt shipBenchmarkS * ζb n ω) P) :=
  exists_shipTrajectory_realization shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁
    shipBenchmarkDY₁ shipBenchmarkSigma shipBenchmarkS shipBenchmarkSigma_pos.le
    shipBenchmarkS_pos.le

end Papers.arxiv_0905_2181
end
