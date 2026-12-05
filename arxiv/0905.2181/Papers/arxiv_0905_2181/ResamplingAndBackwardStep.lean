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

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_0905_2181.StateSpaceAndGaussianFusion
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Normalization-Factor Resampling and Chainless Backward Smoothing

Formalization of normalization-factor particle resampling and two-step chainless backward
smoothing from Chorin and Tu, *"Non-Bayesian particle filters"* (`arXiv:0905.2181v1`,
`CT09regular.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0905.2181».phaseWeights`, `Papers.«arxiv-0905.2181».phasePartition`,
  `Papers.«arxiv-0905.2181».normalizedPhaseWeights`,
  `Papers.«arxiv-0905.2181».normalizedPhaseSimplex`: exponential weights $\exp(-\phi_i)$,
  partition sum, normalized simplex weights, shift invariance, and $1 \le \mathrm{ESS} \le M$.
- `Papers.«arxiv-0905.2181».cumPhaseWeight`, `Papers.«arxiv-0905.2181».resampleIndex`,
  `Papers.«arxiv-0905.2181».resampleParticles`, `Papers.«arxiv-0905.2181».cumulativePhaseSum`,
  `Papers.«arxiv-0905.2181».maxMinPhaseWeightRatio`,
  `Papers.«arxiv-0905.2181».phaseWeightRatio_exceeds_iff`: cumulative weights, inverse-CDF
  resampling, categorical law, unbiasedness, and shift-invariant weight-ratio trigger.
- `Papers.«arxiv-0905.2181».twoStepMarkov_exponent_eq`,
  `Papers.«arxiv-0905.2181».backwardPrior_exponent_eq`,
  `Papers.«arxiv-0905.2181».backwardStageOneParams`,
  `Papers.«arxiv-0905.2181».backwardStageOne_exponent_eq`: two-step Markov bridge fusion, rotated
  coordinates $(\eta, \eta_+)$, and Stage 1 intermediate-observation Gaussian fusion.
- `Papers.«arxiv-0905.2181».backwardStageTwoParams`, `Papers.«arxiv-0905.2181».backwardIterStep`,
  `Papers.«arxiv-0905.2181».backwardIterStep_stage_decomp`,
  `Papers.«arxiv-0905.2181».backwardIterStep_hasLaw_marginals`,
  `Papers.«arxiv-0905.2181».backwardStep_fixedPoint_decoupled_eq`,
  `Papers.«arxiv-0905.2181».exists_backwardStep_fixedPoint_shipAzimuth_zero`,
  `Papers.«arxiv-0905.2181».exists_backwardStep_fixedPoint_shipAzimuth_nonzero`: Stage 2 fusion,
  two-stage decomposition, product-Gaussian marginal laws, decoupled fixed-point reference-density
  identity, and benchmark fixed-point witnesses on `shipAzimuthScalarObs`.

## Source correspondence

- `CT09regular.tex` (compiled text before `\end{document}`):
  - Section 4 (lines 384–413): `phaseWeights`, `normalizedPhaseWeights`, `cumPhaseWeight`,
    `resampleIndex`, `resampleParticles`, `map_resampleIndex_volume_Ioc`, `cumulativePhaseSum`,
    `cumulativePhaseWeight_eq_prod`, `maxMinPhaseWeightRatio`, `phaseWeightRatio_exceeds_iff`.
  - Section 5 (lines 414–515): `twoStepMarkov_exponent_eq`, `backwardPrior_exponent_eq`,
    `backwardStageOneParams`, `backwardStageOne_exponent_eq`, `backwardStageTwoParams`,
    `backwardIterStep`, `backwardIterStep_stage_decomp`, `backwardIterStep_hasLaw_marginals`,
    `backwardStep_fixedPoint_decoupled_eq`, and `exists_backwardStep_fixedPoint_shipAzimuth_*`.

## Formalization notes

- Section 4 (line 359) and Section 5 (lines 487–493) print $\eta_+$ as
  $(-f_y\,dY + f_x\,dX)/\sqrt{f_x^2 + f_y^2}$; we use $(-f_y\,u + f_x\,w)/\sqrt{f_x^2 + f_y^2}$
  so $\eta^2 + \eta_+^2 = u^2 + w^2$ holds for all $(f_x, f_y) \ne (0, 0)$.
- Section 5 (lines 453–462): the full unrotated two-leg quadratic has cross-term $f_x f_y / (4 s)$
  when $f_x \ne 0 \land f_y \ne 0$, so Stage 2 (lines 496–506) decouples the Stage 1 marginals
  $(2 a_x^1, 4 v_x^1)$ and $(2 a_y^1, 4 v_y^1)$ (`backwardStep_fixedPoint_decoupled_eq`). Line 459
  also writes $dX^{\mathrm{tot}}$ for $dY^{\mathrm{tot}}$, lines 501–502 carry Stage 2 weight and
  missing-$1/2$ phase typos, and line 504 omits $1/2$ on $\sqrt{v_x^{\mathrm{new}}}\,\xi_x$ (see
  `Papers/arxiv-0905.2181/Errata.lean`).
-/

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_0905_2181

/-! ### Part A: Normalization-factor resampling and cumulative phase weights -/

/-- Unnormalized Boltzmann phase weights $w_i = \exp(-\phi_i)$. -/
noncomputable def phaseWeights {M : ℕ} (φ : Fin M → ℝ) : Fin M → ℝ := fun i ↦ Real.exp (-φ i)

/-- Definitional unfolding of `phaseWeights`. -/
lemma phaseWeights_def {M : ℕ} (φ : Fin M → ℝ) : phaseWeights φ = fun i ↦ Real.exp (-φ i) := rfl

/-- Pointwise evaluation of `phaseWeights`. -/
@[simp, grind =] lemma phaseWeights_apply {M : ℕ} (φ : Fin M → ℝ) (i : Fin M) :
    phaseWeights φ i = Real.exp (-φ i) := rfl

/-- Normalization partition sum $Z = \sum_{j=1}^M \exp(-\phi_j)$. -/
noncomputable def phasePartition {M : ℕ} (φ : Fin M → ℝ) : ℝ := ∑ j : Fin M, phaseWeights φ j

/-- Definitional unfolding of `phasePartition`. -/
lemma phasePartition_def {M : ℕ} (φ : Fin M → ℝ) :
    phasePartition φ = ∑ j : Fin M, phaseWeights φ j := rfl

/-- Evaluation of `phasePartition` as a finite sum of exponential phase weights. -/
@[simp, grind =] lemma phasePartition_apply {M : ℕ} (φ : Fin M → ℝ) :
    phasePartition φ = ∑ j : Fin M, Real.exp (-φ j) := rfl

/-- Normalized phase weights $\tilde{w}_i = \exp(-\phi_i) / \sum_{j=1}^M \exp(-\phi_j)$. -/
noncomputable def normalizedPhaseWeights {M : ℕ} (φ : Fin M → ℝ) : Fin M → ℝ :=
  ProbabilityTheory.normalizeWeights (phaseWeights φ)

/-- Definitional unfolding of `normalizedPhaseWeights`. -/
lemma normalizedPhaseWeights_def {M : ℕ} (φ : Fin M → ℝ) :
    normalizedPhaseWeights φ = ProbabilityTheory.normalizeWeights (phaseWeights φ) := rfl

/-- Pointwise evaluation of `normalizedPhaseWeights`. -/
@[simp, grind =] lemma normalizedPhaseWeights_apply {M : ℕ} (φ : Fin M → ℝ) (i : Fin M) :
    normalizedPhaseWeights φ i = Real.exp (-φ i) / ∑ j : Fin M, Real.exp (-φ j) := rfl

/-- Every unnormalized phase weight $\exp(-\phi_i)$ is strictly positive. -/
theorem phaseWeights_pos {M : ℕ} (φ : Fin M → ℝ) (i : Fin M) : 0 < phaseWeights φ i :=
  Real.exp_pos (-φ i)

/-- The phase partition sum $Z = \sum_{j=1}^M \exp(-\phi_j)$ is strictly positive when $M > 0$. -/
theorem phasePartition_pos {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) : 0 < phasePartition φ :=
  Finset.sum_pos (fun j _ ↦ phaseWeights_pos φ j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩

/-- Every normalized phase weight is strictly positive. -/
theorem normalizedPhaseWeights_pos {M : ℕ} (φ : Fin M → ℝ) (i : Fin M) :
    0 < normalizedPhaseWeights φ i :=
  ProbabilityTheory.normalizeWeights_pos (phaseWeights_pos φ) i

/-- Every normalized phase weight is nonnegative. -/
theorem normalizedPhaseWeights_nonneg {M : ℕ} (φ : Fin M → ℝ) (i : Fin M) :
    0 ≤ normalizedPhaseWeights φ i := (normalizedPhaseWeights_pos φ i).le

/-- The normalized phase weights sum to $1$ whenever $M > 0$. -/
theorem sum_normalizedPhaseWeights_eq_one {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    ∑ i : Fin M, normalizedPhaseWeights φ i = 1 :=
  ProbabilityTheory.sum_normalizeWeights_eq_one (phasePartition_pos hM φ).ne'

/-- The normalized phase weights form a finite probability distribution when $M > 0$. -/
theorem isProbDist_normalizedPhaseWeights {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    ProbabilityTheory.IsProbDist (normalizedPhaseWeights φ) :=
  ProbabilityTheory.isProbDist_normalizeWeights
    (fun i ↦ (phaseWeights_pos φ i).le) ⟨⟨0, hM⟩, phaseWeights_pos φ ⟨0, hM⟩⟩

/-- Lower bound $1 \le \mathrm{ESS}(\tilde{w})$ on Kong's effective sample size. -/
theorem one_le_effectiveSampleSize_normalizedPhaseWeights {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    1 ≤ ProbabilityTheory.effectiveSampleSize (normalizedPhaseWeights φ) :=
  (isProbDist_normalizedPhaseWeights hM φ).one_le_effectiveSampleSize

/-- Upper bound $\mathrm{ESS}(\tilde{w}) \le M$ on Kong's effective sample size. -/
theorem effectiveSampleSize_normalizedPhaseWeights_le {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    ProbabilityTheory.effectiveSampleSize (normalizedPhaseWeights φ) ≤ M := by
  simpa using (isProbDist_normalizedPhaseWeights hM φ).effectiveSampleSize_le_card

/-- Sharp interval bound $1 \le \mathrm{ESS}(\tilde{w}) \le M$ for normalized phase weights. -/
theorem effectiveSampleSize_normalizedPhaseWeights_mem_Icc {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    ProbabilityTheory.effectiveSampleSize (normalizedPhaseWeights φ) ∈ Set.Icc (1 : ℝ) M :=
  ⟨one_le_effectiveSampleSize_normalizedPhaseWeights hM φ,
    effectiveSampleSize_normalizedPhaseWeights_le hM φ⟩

/-- Adding a uniform constant $c$ to all phases leaves `normalizedPhaseWeights` invariant. -/
theorem normalizedPhaseWeights_add_const {M : ℕ} (φ : Fin M → ℝ) (c : ℝ) :
    normalizedPhaseWeights (fun i ↦ φ i + c) = normalizedPhaseWeights φ := by
  ext i; simp only [normalizedPhaseWeights_apply, neg_add, Real.exp_add, ← Finset.sum_mul]
  have := Real.exp_ne_zero (-c); field_simp

/-- Standard simplex vector associated with `normalizedPhaseWeights φ` when $M > 0$. -/
noncomputable def normalizedPhaseSimplex {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    Convexity.StdSimplex ℝ≥0 (Fin M) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ (normalizedPhaseWeights φ i).toNNReal
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective; push_cast
    simp_rw [Real.coe_toNNReal _ (normalizedPhaseWeights_nonneg φ _)]
    exact sum_normalizedPhaseWeights_eq_one hM φ

/-- Definitional unfolding of `normalizedPhaseSimplex`. -/
lemma normalizedPhaseSimplex_def {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    normalizedPhaseSimplex hM φ =
      { weights := Finsupp.equivFunOnFinite.symm fun i ↦ (normalizedPhaseWeights φ i).toNNReal
        nonneg := fun _ ↦ bot_le, total := (normalizedPhaseSimplex hM φ).total } := rfl

/-- Coordinate evaluation of `normalizedPhaseSimplex`. -/
@[simp, grind =] lemma normalizedPhaseSimplex_apply {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ)
    (i : Fin M) : (normalizedPhaseSimplex hM φ).weights i =
      (Real.exp (-φ i) / ∑ j : Fin M, Real.exp (-φ j)).toNNReal := rfl

/-- Cumulative normalized phase weight $Z^{-1} \sum_{j < k} \exp(-\phi_j)$ up to index $k$. -/
noncomputable def cumPhaseWeight {M : ℕ} (φ : Fin M → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k), phaseWeights φ j) / phasePartition φ

/-- Definitional unfolding of `cumPhaseWeight`. -/
lemma cumPhaseWeight_def {M : ℕ} (φ : Fin M → ℝ) (k : ℕ) : cumPhaseWeight φ k =
    (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k), phaseWeights φ j) / phasePartition φ :=
  rfl

/-- Evaluation of `cumPhaseWeight` as a normalized partial sum of exponential weights. -/
@[simp, grind =] lemma cumPhaseWeight_apply {M : ℕ} (φ : Fin M → ℝ) (k : ℕ) :
    cumPhaseWeight φ k = (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k), Real.exp (-φ j)) /
      ∑ j : Fin M, Real.exp (-φ j) := rfl

private lemma cumPhaseWeight_eq_sum_normalized {M : ℕ} (φ : Fin M → ℝ) (k : ℕ) :
    cumPhaseWeight φ k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k), normalizedPhaseWeights φ j := by
  rw [cumPhaseWeight_def, Finset.sum_div]; rfl

/-- At $k = 0$, the cumulative normalized phase weight vanishes. -/
theorem cumPhaseWeight_zero {M : ℕ} (φ : Fin M → ℝ) : cumPhaseWeight φ 0 = 0 := by
  have hempty : Finset.univ.filter (fun j : Fin M ↦ j.1 < 0) = ∅ := by ext j; simp
  rw [cumPhaseWeight_def, hempty, Finset.sum_empty, zero_div]

/-- At $k = M$ with $M > 0$, the cumulative normalized phase weight equals $1$. -/
theorem cumPhaseWeight_eq_one {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) : cumPhaseWeight φ M = 1 := by
  have huniv : Finset.univ.filter (fun j : Fin M ↦ j.1 < M) = Finset.univ := by ext j; simp
  rw [cumPhaseWeight_def, huniv, ← phasePartition_def, div_self (phasePartition_pos hM φ).ne']

private lemma filter_lt_succ {M : ℕ} (k : ℕ) (hk : k < M) :
    Finset.univ.filter (fun j : Fin M ↦ j.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin M ↦ j.1 < k)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Step increment identity `cumPhaseWeight φ (k + 1) = cumPhaseWeight φ k + w_k` for $k < M$. -/
theorem cumPhaseWeight_succ {M : ℕ} (φ : Fin M → ℝ) {k : ℕ} (hk : k < M) :
    cumPhaseWeight φ (k + 1) = cumPhaseWeight φ k + normalizedPhaseWeights φ ⟨k, hk⟩ := by
  have hnot : (⟨k, hk⟩ : Fin M) ∉ Finset.univ.filter (fun j : Fin M ↦ j.1 < k) := by simp
  rw [cumPhaseWeight_eq_sum_normalized, cumPhaseWeight_eq_sum_normalized,
    filter_lt_succ k hk, Finset.sum_insert hnot, add_comm]

/-- Global monotonicity of `cumPhaseWeight φ` on `ℕ`. -/
theorem monotone_cumPhaseWeight {M : ℕ} (φ : Fin M → ℝ) : Monotone (cumPhaseWeight φ) := by
  intro a b hab; rw [cumPhaseWeight_eq_sum_normalized, cumPhaseWeight_eq_sum_normalized]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
    (fun j _ _ ↦ normalizedPhaseWeights_nonneg φ j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact lt_of_lt_of_le hj hab

/-- Strict monotonicity of `cumPhaseWeight φ` on $\{k \in \mathbb{N} \mid k \le M\}$. -/
theorem strictMonoOn_cumPhaseWeight {M : ℕ} (φ : Fin M → ℝ) :
    StrictMonoOn (cumPhaseWeight φ) {k | k ≤ M} := by
  intro a _ b hb hab; rw [cumPhaseWeight_eq_sum_normalized, cumPhaseWeight_eq_sum_normalized]
  let i₀ : Fin M := ⟨a, lt_of_lt_of_le hab hb⟩
  refine Finset.sum_lt_sum_of_subset (fun j hj ↦ ?_) (by simp [i₀, hab]) (by simp [i₀])
    (normalizedPhaseWeights_pos φ i₀) (fun j _ _ ↦ normalizedPhaseWeights_nonneg φ j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact lt_trans hj hab

/-- For $M > 0$ and $\theta \in (0, 1]$, a unique index $i \in \mathrm{Fin}\,M$ satisfies
`cumPhaseWeight φ i.1 < θ ∧ θ ≤ cumPhaseWeight φ (i.1 + 1)`. -/
theorem existsUnique_resampling_interval {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃! i : Fin M, cumPhaseWeight φ i.1 < θ ∧ θ ≤ cumPhaseWeight φ (i.1 + 1) := by
  let S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ θ ≤ cumPhaseWeight φ (i.1 + 1))
  have hlast : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).1 + 1 = M from Nat.sub_add_cancel hM,
      cumPhaseWeight_eq_one hM φ]; exact hθ1
  have hS : S.Nonempty := ⟨_, hlast⟩; let i₀ : Fin M := S.min' hS
  have hi₀_upper : θ ≤ cumPhaseWeight φ (i₀.1 + 1) := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hi₀_lower : cumPhaseWeight φ i₀.1 < θ := by
    by_cases hzero : i₀.1 = 0
    · rw [hzero, cumPhaseWeight_zero]; exact hθ0
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, i₀.1 = k + 1 :=
        ⟨i₀.1 - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero)).symm⟩
      have hj : (⟨k, lt_of_lt_of_le (by omega) i₀.isLt⟩ : Fin M) ∉ S :=
        fun hj ↦ not_lt_of_ge (S.min'_le _ hj) (show k < i₀.1 by omega)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj; rwa [hk]
  refine ⟨i₀, ⟨hi₀_lower, hi₀_upper⟩, fun i ⟨hi_lower, hi_upper⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    linarith [monotone_cumPhaseWeight φ (by assumption)]

/-- Inverse-CDF particle index selector mapping $\theta \in \mathbb{R}$ to the first index
$i \in \mathrm{Fin}\,M$ with $\theta \le \mathrm{cumPhaseWeight}\,\phi\,(i + 1)$ (default $0$). -/
noncomputable def resampleIndex {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) (θ : ℝ) : Fin M :=
  @dite (Fin M) (∃ i : Fin M, θ ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < i.1 + 1),
      Real.exp (-φ j)) / ∑ j : Fin M, Real.exp (-φ j)) (Classical.propDecidable _)
    (fun h ↦ @Fin.find M (fun i ↦ θ ≤ (∑ j ∈ Finset.univ.filter
      (fun j : Fin M ↦ j.1 < i.1 + 1), Real.exp (-φ j)) / ∑ j : Fin M, Real.exp (-φ j))
      (Classical.decPred _) h) (fun _ ↦ ⟨0, hM⟩)

/-- Definitional unfolding of `resampleIndex` in terms of `cumPhaseWeight`. -/
lemma resampleIndex_def {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) (θ : ℝ) :
    resampleIndex hM φ θ =
      @dite (Fin M) (∃ i : Fin M, θ ≤ cumPhaseWeight φ (i.1 + 1)) (Classical.propDecidable _)
        (fun h ↦ @Fin.find M (fun i ↦ θ ≤ cumPhaseWeight φ (i.1 + 1)) (Classical.decPred _) h)
        (fun _ ↦ ⟨0, hM⟩) := rfl

/-- Pointwise evaluation of `resampleIndex`. -/
@[simp, grind =] lemma resampleIndex_apply {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) (θ : ℝ) :
    resampleIndex hM φ θ =
      @dite (Fin M) (∃ i : Fin M, θ ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < i.1 + 1),
          Real.exp (-φ j)) / ∑ j : Fin M, Real.exp (-φ j)) (Classical.propDecidable _)
        (fun h ↦ @Fin.find M (fun i ↦ θ ≤ (∑ j ∈ Finset.univ.filter
          (fun j : Fin M ↦ j.1 < i.1 + 1), Real.exp (-φ j)) / ∑ j : Fin M, Real.exp (-φ j))
          (Classical.decPred _) h) (fun _ ↦ ⟨0, hM⟩) := rfl

/-- Inverse-CDF particle resampler selecting $X_{\mathrm{resampleIndex}(h_M, \phi, \theta)}$. -/
noncomputable def resampleParticles {M : ℕ} {E : Type*} (hM : 0 < M) (φ : Fin M → ℝ)
    (X : Fin M → E) (θ : ℝ) : E := X (resampleIndex hM φ θ)

/-- Definitional unfolding of `resampleParticles`. -/
lemma resampleParticles_def {M : ℕ} {E : Type*} (hM : 0 < M) (φ : Fin M → ℝ) (X : Fin M → E) :
    resampleParticles hM φ X = fun θ ↦ X (resampleIndex hM φ θ) := rfl

/-- Pointwise evaluation of `resampleParticles`. -/
@[simp, grind =] lemma resampleParticles_apply {M : ℕ} {E : Type*} (hM : 0 < M) (φ : Fin M → ℝ)
    (X : Fin M → E) (θ : ℝ) : resampleParticles hM φ X θ =
      X (@dite (Fin M) (∃ i : Fin M, θ ≤ (∑ j ∈ Finset.univ.filter
          (fun j : Fin M ↦ j.1 < i.1 + 1), Real.exp (-φ j)) / ∑ j : Fin M, Real.exp (-φ j))
          (Classical.propDecidable _)
        (fun h ↦ @Fin.find M (fun i ↦ θ ≤ (∑ j ∈ Finset.univ.filter
          (fun j : Fin M ↦ j.1 < i.1 + 1), Real.exp (-φ j)) / ∑ j : Fin M, Real.exp (-φ j))
          (Classical.decPred _) h) (fun _ ↦ ⟨0, hM⟩)) := rfl

/-- Characterization of `resampleIndex hM φ θ = i` for $\theta \in (0, 1]$ by the cumulative
weight half-open interval `(cumPhaseWeight φ i.1, cumPhaseWeight φ (i.1 + 1)]`. -/
theorem resampleIndex_eq_iff {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (i : Fin M) :
    resampleIndex hM φ θ = i ↔ cumPhaseWeight φ i.1 < θ ∧ θ ≤ cumPhaseWeight φ (i.1 + 1) := by
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := existsUnique_resampling_interval hM φ hθ0 hθ1
  let p : Fin M → Prop := fun j ↦ θ ≤ cumPhaseWeight φ (j.1 + 1)
  have hex : ∃ j : Fin M, p j := ⟨i₀, hi₀.2⟩
  have hres : resampleIndex hM φ θ = @Fin.find M p (Classical.decPred p) hex := by
    rw [resampleIndex_def]; split_ifs with h <;> [rfl; exact False.elim (h hex)]
  set k : Fin M := @Fin.find M p (Classical.decPred p) hex
  have hk_spec : p k := @Fin.find_spec M p (Classical.decPred p) hex
  have hk_min : ∀ j < k, ¬ p j := fun j hj ↦ @Fin.find_min M p (Classical.decPred p) hex j hj
  have hk_lower : cumPhaseWeight φ k.1 < θ := by
    by_cases hzero : k.1 = 0
    · rw [hzero, cumPhaseWeight_zero]; exact hθ0
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k.1 = m + 1 :=
        ⟨k.1 - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero)).symm⟩
      have hnot := hk_min ⟨m, lt_of_lt_of_le (by omega) k.isLt⟩ (show m < k.1 by omega)
      simp only [p, not_le] at hnot; rwa [hm]
  rw [hres, hi₀_uniq k ⟨hk_lower, hk_spec⟩]
  exact ⟨fun h ↦ h ▸ hi₀, fun hi ↦ (hi₀_uniq i hi).symm⟩

/-- Exact preimage of `{i}` under `resampleIndex hM φ` intersected with `Set.Ioc (0 : ℝ) 1`. -/
lemma preimage_resampleIndex_singleton_inter_Ioc {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ)
    (i : Fin M) : (resampleIndex hM φ) ⁻¹' {i} ∩ Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (cumPhaseWeight φ i.1) (cumPhaseWeight φ (i.1 + 1)) := by
  ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
  refine ⟨fun ⟨hidx, hθ0, hθ1⟩ ↦ (resampleIndex_eq_iff hM φ hθ0 hθ1 i).mp hidx,
    fun ⟨hlower, hupper⟩ ↦ ?_⟩
  have hθ0 : 0 < θ := lt_of_le_of_lt
    (by rw [← cumPhaseWeight_zero φ]; exact monotone_cumPhaseWeight φ (Nat.zero_le i.1)) hlower
  have hθ1 : θ ≤ 1 := le_trans hupper
    (by rw [← cumPhaseWeight_eq_one hM φ]; exact monotone_cumPhaseWeight φ i.isLt)
  exact ⟨(resampleIndex_eq_iff hM φ hθ0 hθ1 i).mpr ⟨hlower, hupper⟩, hθ0, hθ1⟩

/-- Measurability of `resampleIndex hM φ : ℝ → Fin M`. -/
@[fun_prop] lemma measurable_resampleIndex {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    Measurable (resampleIndex hM φ) := by
  let p : Fin M → ℝ → Prop := fun i θ ↦ θ ≤ cumPhaseWeight φ (i.1 + 1)
  have hp_meas : ∀ i : Fin M, MeasurableSet {θ : ℝ | p i θ} := fun _ ↦ measurableSet_Iic
  have hsingle : ∀ i : Fin M, MeasurableSet ((resampleIndex hM φ) ⁻¹' {i}) := fun i ↦ by
    by_cases hzero : i.1 = 0
    · have hi0 : i = ⟨0, hM⟩ := Fin.ext hzero
      have hset : (resampleIndex hM φ) ⁻¹' {i} =
          {θ : ℝ | p ⟨0, hM⟩ θ} ∪ ⋂ j : Fin M, {θ : ℝ | ¬ p j θ} := by
        ext θ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_ofPred_eq, Set.mem_iInter, hi0]
        rw [resampleIndex_def]; split_ifs with hex
        · set k := @Fin.find M (fun j ↦ p j θ) (Classical.decPred _) hex
          refine ⟨fun hk ↦
              Or.inl (hk ▸ @Fin.find_spec M (fun j ↦ p j θ) (Classical.decPred _) hex),
            fun h ↦ h.elim (fun h0 ↦ ?_) (fun hall ↦ False.elim
              (hall k (@Fin.find_spec M (fun j ↦ p j θ) (Classical.decPred _) hex)))⟩
          by_contra hne; exact @Fin.find_min M (fun j ↦ p j θ) (Classical.decPred _) hex ⟨0, hM⟩
            (Nat.pos_of_ne_zero fun h0k ↦ hne (Fin.ext h0k)) h0
        · exact iff_of_true rfl (Or.inr (not_exists.mp hex))
      rw [hset]; exact (hp_meas ⟨0, hM⟩).union (MeasurableSet.iInter fun j ↦ (hp_meas j).compl)
    · have hset : (resampleIndex hM φ) ⁻¹' {i} =
          {θ : ℝ | p i θ} ∩ ⋂ j : {j : Fin M // j < i}, {θ : ℝ | ¬ p j.1 θ} := by
        ext θ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
        rw [resampleIndex_def]; split_ifs with hex
        · set k := @Fin.find M (fun j ↦ p j θ) (Classical.decPred _) hex
          refine ⟨fun hk ↦ ⟨hk ▸ @Fin.find_spec M (fun j ↦ p j θ) (Classical.decPred _) hex,
              fun j hj ↦ @Fin.find_min M (fun j ↦ p j θ) (Classical.decPred _) hex j
                (by simpa only [← hk] using hj)⟩, fun ⟨hi, hmin⟩ ↦ ?_⟩
          rcases lt_trichotomy k i with hlt | rfl | hgt
          · exact False.elim
              (hmin k hlt (@Fin.find_spec M (fun j ↦ p j θ) (Classical.decPred _) hex))
          · rfl
          · exact False.elim (@Fin.find_min M (fun j ↦ p j θ) (Classical.decPred _) hex i hgt hi)
        · exact ⟨fun h0 ↦ False.elim (hzero (congrArg Fin.val h0.symm)),
            fun ⟨hi, _⟩ ↦ False.elim (hex ⟨i, hi⟩)⟩
      rw [hset]; exact (hp_meas i).inter (MeasurableSet.iInter fun j ↦ (hp_meas j.1).compl)
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion s.toFinite.countable fun i _ ↦ hsingle i

private lemma uniformMeasure_zero_one_eq : TauCeti.Probability.uniformMeasure 0 1 =
    MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

/-- Pushing forward `volume.restrict (Set.Ioc 0 1)` along `resampleIndex hM φ` yields the exact
categorical distribution with weights `normalizedPhaseWeights φ`. -/
theorem map_resampleIndex_volume_Ioc {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).map (resampleIndex hM φ) =
      ∑ i : Fin M,
        ENNReal.ofReal (normalizedPhaseWeights φ i) • MeasureTheory.Measure.dirac i := by
  classical
  apply MeasureTheory.Measure.ext_of_singleton; intro i
  rw [MeasureTheory.Measure.map_apply (measurable_resampleIndex hM φ) (measurableSet_singleton i),
    MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    preimage_resampleIndex_singleton_inter_Ioc hM φ i,
    Real.volume_Ioc, cumPhaseWeight_succ φ i.isLt, add_sub_cancel_left, _root_.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply,
    MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton i), smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp

/-- Pushing forward `TauCeti.Probability.uniformMeasure 0 1` along `resampleIndex hM φ` yields
`TauCeti.Probability.categoricalMeasure (normalizedPhaseSimplex hM φ)`. -/
theorem map_resampleIndex_uniformMeasure {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (resampleIndex hM φ) =
      TauCeti.Probability.categoricalMeasure (normalizedPhaseSimplex hM φ) := by
  rw [uniformMeasure_zero_one_eq, map_resampleIndex_volume_Ioc hM φ,
    TauCeti.Probability.categoricalMeasure_def]; rfl

/-- Under `TauCeti.Probability.uniformMeasure 0 1`, `resampleIndex hM φ` has the categorical
distribution `TauCeti.Probability.categoricalMeasure (normalizedPhaseSimplex hM φ)`. -/
theorem hasLaw_resampleIndex_uniformMeasure {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    ProbabilityTheory.HasLaw (resampleIndex hM φ)
      (TauCeti.Probability.categoricalMeasure (normalizedPhaseSimplex hM φ))
      (TauCeti.Probability.uniformMeasure 0 1) :=
  ⟨(measurable_resampleIndex hM φ).aemeasurable, map_resampleIndex_uniformMeasure hM φ⟩

/-- Unbiasedness of inverse-CDF resampling: for any particle ensemble `X : Fin M → E` and
observable `g : E → ℝ`, the integral of `g (resampleParticles hM φ X θ)` on `(0, 1]` equals
$\sum_{i=1}^M \tilde{w}_i\,g(X_i)$. -/
theorem integral_resampleParticles_volume_Ioc {M : ℕ} {E : Type*} (hM : 0 < M) (φ : Fin M → ℝ)
    (X : Fin M → E) (g : E → ℝ) :
    ∫ θ, g (resampleParticles hM φ X θ) ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      ∑ i : Fin M, normalizedPhaseWeights φ i * g (X i) := by
  let f : Fin M → ℝ := fun i ↦ g (X i)
  have hcomp : (fun θ ↦ g (resampleParticles hM φ X θ)) = fun θ ↦ f (resampleIndex hM φ θ) := rfl
  rw [hcomp, ← MeasureTheory.integral_map (measurable_resampleIndex hM φ).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable,
    ← uniformMeasure_zero_one_eq, map_resampleIndex_uniformMeasure hM φ,
    TauCeti.Probability.integral_categoricalMeasure f (normalizedPhaseSimplex hM φ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [normalizedPhaseSimplex_apply, f, smul_eq_mul]
  rw [← normalizedPhaseWeights_apply, Real.coe_toNNReal _ (normalizedPhaseWeights_nonneg φ i)]

/-- Unbiasedness of inverse-CDF resampling under `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem integral_resampleParticles_uniformMeasure {M : ℕ} {E : Type*} (hM : 0 < M)
    (φ : Fin M → ℝ) (X : Fin M → E) (g : E → ℝ) :
    ∫ θ, g (resampleParticles hM φ X θ) ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ∑ i : Fin M, normalizedPhaseWeights φ i * g (X i) := by
  rw [uniformMeasure_zero_one_eq]; exact integral_resampleParticles_volume_Ioc hM φ X g

/-- Cumulative phase sum $\Phi_i = \sum_{t=0}^{T-1} \phi_{t, i}$ accrued by particle $i$ across
$T$ steps since the previous resampling. -/
def cumulativePhaseSum {T M : ℕ} (φSeq : Fin T → Fin M → ℝ) (i : Fin M) : ℝ :=
  ∑ t : Fin T, φSeq t i

/-- Definitional unfolding of `cumulativePhaseSum`. -/
lemma cumulativePhaseSum_def {T M : ℕ} (φSeq : Fin T → Fin M → ℝ) :
    cumulativePhaseSum φSeq = fun i ↦ ∑ t : Fin T, φSeq t i := rfl

/-- Pointwise evaluation of `cumulativePhaseSum`. -/
@[simp, grind =] lemma cumulativePhaseSum_apply {T M : ℕ} (φSeq : Fin T → Fin M → ℝ) (i : Fin M) :
    cumulativePhaseSum φSeq i = ∑ t : Fin T, φSeq t i := rfl

/-- Multi-step cumulative phase factorization: accumulating phases across $T$ steps satisfies
$\exp\!\left(-\sum_{t=1}^T \phi_{t, i}\right) = \prod_{t=1}^T \exp(-\phi_{t, i})$. -/
theorem cumulativePhaseWeight_eq_prod {T M : ℕ} (φSeq : Fin T → Fin M → ℝ) (i : Fin M) :
    Real.exp (-∑ t : Fin T, φSeq t i) = ∏ t : Fin T, Real.exp (-φSeq t i) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

/-- Cumulative exponential weight `phaseWeights (cumulativePhaseSum φSeq) i` equals the product of
single-step exponential weights across $T$ steps. -/
theorem phaseWeights_cumulativePhaseSum_eq_prod {T M : ℕ} (φSeq : Fin T → Fin M → ℝ) (i : Fin M) :
    phaseWeights (cumulativePhaseSum φSeq) i = ∏ t : Fin T, phaseWeights (φSeq t) i :=
  cumulativePhaseWeight_eq_prod φSeq i

/-- Ratio $\frac{\max_i \exp(-\phi_i)}{\min_j \exp(-\phi_j)}$ of the largest particle phase weight
to the smallest particle phase weight for $M > 0$. -/
noncomputable def maxMinPhaseWeightRatio {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) : ℝ :=
  (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun i ↦ phaseWeights φ i) /
    (Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun i ↦ phaseWeights φ i)

/-- Definitional unfolding of `maxMinPhaseWeightRatio`. -/
lemma maxMinPhaseWeightRatio_def {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    maxMinPhaseWeightRatio hM φ =
      (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun i ↦ phaseWeights φ i) /
        (Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun i ↦ phaseWeights φ i) := rfl

/-- Evaluation of `maxMinPhaseWeightRatio` in terms of `Real.exp (-φ i)`. -/
@[simp, grind =] lemma maxMinPhaseWeightRatio_apply {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    maxMinPhaseWeightRatio hM φ =
      (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun i ↦ Real.exp (-φ i)) /
        (Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun i ↦ Real.exp (-φ i)) := rfl

/-- The max-to-min particle weight ratio is always at least $1$ when $M > 0$. -/
theorem one_le_maxMinPhaseWeightRatio {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    1 ≤ maxMinPhaseWeightRatio hM φ := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rw [maxMinPhaseWeightRatio_def,
    one_le_div ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ phaseWeights_pos φ i)]
  exact le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hM⟩))
    (Finset.le_sup' (fun i ↦ phaseWeights φ i) (Finset.mem_univ ⟨0, hM⟩))

/-- Pairwise weight-ratio equivalence: $L < w_i / w_j$ for some $(i, j)$ iff
$L < \exp(\phi_j - \phi_i)$ for some $(i, j)$. -/
theorem exists_phaseWeight_ratio_exceeds_iff {M : ℕ} (φ : Fin M → ℝ) (L : ℝ) :
    (∃ i j : Fin M, L < phaseWeights φ i / phaseWeights φ j) ↔
      ∃ i j : Fin M, L < Real.exp (φ j - φ i) := by
  refine exists_congr fun i ↦ exists_congr fun j ↦ ?_
  rw [phaseWeights_apply, phaseWeights_apply, ← Real.exp_sub, show -φ i - -φ j = φ j - φ i by ring]

/-- The max-to-min particle weight ratio exceeds $L$ iff some pairwise ratio $w_i / w_j > L$. -/
theorem lt_maxMinPhaseWeightRatio_iff {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) (L : ℝ) :
    L < maxMinPhaseWeightRatio hM φ ↔
      ∃ i j : Fin M, L < phaseWeights φ i / phaseWeights φ j := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let wMax := Finset.univ.sup' hne fun i ↦ phaseWeights φ i
  let wMin := Finset.univ.inf' hne fun i ↦ phaseWeights φ i
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ phaseWeights_pos φ i
  rw [maxMinPhaseWeightRatio_def]; change L < wMax / wMin ↔ _
  refine ⟨fun hL ↦ ?_, fun ⟨i, j, hij⟩ ↦ ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne fun k ↦ phaseWeights φ k
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne fun k ↦ phaseWeights φ k
    exact ⟨i, j, by simpa only [wMax, wMin, hi, hj] using hL⟩
  · have hi := Finset.le_sup' (fun k ↦ phaseWeights φ k) (Finset.mem_univ i)
    have hj := Finset.inf'_le (fun k ↦ phaseWeights φ k) (Finset.mem_univ j)
    exact lt_of_lt_of_le hij (le_trans (div_le_div_of_nonneg_right hi (phaseWeights_pos φ j).le)
      (div_le_div_of_nonneg_left (le_trans (phaseWeights_pos φ i).le hi) hwMin_pos hj))

/-- Adaptive resampling trigger characterization: for $M > 0$, `maxMinPhaseWeightRatio hM φ > L`
iff $\exp(\phi_j - \phi_i) > L$ for some pair of particles $(i, j)$. -/
theorem phaseWeightRatio_exceeds_iff {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) (L : ℝ) :
    L < maxMinPhaseWeightRatio hM φ ↔ ∃ i j : Fin M, L < Real.exp (φ j - φ i) :=
  (lt_maxMinPhaseWeightRatio_iff hM φ L).trans (exists_phaseWeight_ratio_exceeds_iff φ L)

/-- Closed-form identity $\frac{\max_i \exp(-\phi_i)}{\min_j \exp(-\phi_j)} =
\exp(\max_j \phi_j - \min_i \phi_i)$ for $M > 0$. -/
theorem maxMinPhaseWeightRatio_eq_exp_phase_spread {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) :
    maxMinPhaseWeightRatio hM φ =
      Real.exp (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ φ -
        Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ φ) := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  set rhs := Real.exp (Finset.univ.sup' hne φ - Finset.univ.inf' hne φ)
  have hiff : ∀ L : ℝ, L < maxMinPhaseWeightRatio hM φ ↔ L < rhs := fun L ↦ by
    rw [phaseWeightRatio_exceeds_iff hM φ L]
    refine ⟨fun ⟨i, j, hij⟩ ↦ lt_of_lt_of_le hij (Real.exp_le_exp.mpr
      (sub_le_sub (Finset.le_sup' φ (Finset.mem_univ j))
        (Finset.inf'_le φ (Finset.mem_univ i)))), fun hL ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne φ
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne φ
    exact ⟨i, j, by simpa only [rhs, hj, hi] using hL⟩
  exact le_antisymm (not_lt.mp fun h ↦ (lt_irrefl _) ((hiff _).mp h))
    (not_lt.mp fun h ↦ (lt_irrefl _) ((hiff _).mpr h))

/-- Adding a uniform constant $c$ to every particle's phase leaves `maxMinPhaseWeightRatio`
invariant. -/
theorem maxMinPhaseWeightRatio_add_const {M : ℕ} (hM : 0 < M) (φ : Fin M → ℝ) (c : ℝ) :
    maxMinPhaseWeightRatio hM (fun i ↦ φ i + c) = maxMinPhaseWeightRatio hM φ := by
  have hiff : ∀ L : ℝ,
      L < maxMinPhaseWeightRatio hM (fun i ↦ φ i + c) ↔ L < maxMinPhaseWeightRatio hM φ :=
    fun L ↦ by
      rw [phaseWeightRatio_exceeds_iff, phaseWeightRatio_exceeds_iff]
      exact exists_congr fun i ↦ exists_congr fun j ↦ by rw [add_sub_add_right_eq_sub]
  exact le_antisymm (not_lt.mp fun h ↦ (lt_irrefl _) ((hiff _).mp h))
    (not_lt.mp fun h ↦ (lt_irrefl _) ((hiff _).mpr h))

/-- Adding a step-dependent uniform constant $c_t$ across all particles at each step $t$ leaves
the cumulative weight ratio invariant. -/
theorem maxMinPhaseWeightRatio_cumulativePhaseSum_add_const {T M : ℕ} (hM : 0 < M)
    (φSeq : Fin T → Fin M → ℝ) (cSeq : Fin T → ℝ) :
    maxMinPhaseWeightRatio hM (cumulativePhaseSum fun t i ↦ φSeq t i + cSeq t) =
      maxMinPhaseWeightRatio hM (cumulativePhaseSum φSeq) := by
  have hsum : (cumulativePhaseSum fun t i ↦ φSeq t i + cSeq t) =
      fun i ↦ cumulativePhaseSum φSeq i + ∑ t : Fin T, cSeq t := by
    ext i; simp [Finset.sum_add_distrib]
  rw [hsum, maxMinPhaseWeightRatio_add_const]

/-! ### Part B: Chainless backward sampling and two-step smoothing -/

/-- Two-step Markov increment exponent identity: decomposing $dX^n = u/2$ and
$dX^{n+1} = dX^{\mathrm{tot}} - u/2$ rewrites the sum of single-step transition exponents into
the $\mathcal{N}(2\,dX^{n-1}, 4\sigma)$ and $\mathcal{N}(dX^{\mathrm{tot}}, \sigma)$ prior
exponents. -/
theorem twoStepMarkov_exponent_eq (dXPrev dXTot σ u : ℝ) :
    (u / 2 - dXPrev) ^ 2 / (2 * σ) + ((dXTot - u / 2) - u / 2) ^ 2 / (2 * σ) =
      (u - 2 * dXPrev) ^ 2 / (8 * σ) + (u - dXTot) ^ 2 / (2 * σ) := by ring

/-- Two-step prior bridge exponent identity combining $\mathcal{N}(2\,dX^{n-1}, 4\sigma)$ and
$\mathcal{N}(dX^{\mathrm{tot}}, \sigma)$ via `gaussianFusionMean`, `gaussianFusionVar`, and
`gaussianFusionPhase`. -/
theorem backwardPrior_exponent_eq (dXPrev dXTot : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (u - 2 * dXPrev) ^ 2 / (8 * σ) + (u - dXTot) ^ 2 / (2 * σ) =
      (u - gaussianFusionMean (2 * dXPrev) (4 * σ) dXTot σ) ^ 2 /
        (2 * gaussianFusionVar (4 * σ) σ) +
      gaussianFusionPhase (2 * dXPrev) (4 * σ) dXTot σ :=
  (by ring : 2 * (4 * σ) = 8 * σ) ▸ gaussian_product_exponent_eq u (2 * dXPrev) (4 * σ) dXTot σ
    (by positivity) hσ.ne' (by positivity)

/-- Closed-form variance `gaussianFusionVar (4 * σ) σ = 4 * σ / 5`. -/
theorem backwardPrior_fusionVar (σ : ℝ) : gaussianFusionVar (4 * σ) σ = 4 * σ / 5 := by
  rw [gaussianFusionVar_apply]; by_cases hσ : σ = 0 <;> [simp [hσ]; (field_simp; ring)]

/-- Closed-form mean `gaussianFusionMean (2 * dXPrev) (4 * σ) dXTot σ` when $\sigma > 0$. -/
theorem backwardPrior_fusionMean (dXPrev dXTot : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianFusionMean (2 * dXPrev) (4 * σ) dXTot σ = (2 * dXPrev + 4 * dXTot) / 5 := by
  rw [gaussianFusionMean_apply]; have hσne : σ ≠ 0 := hσ.ne'; field_simp; ring

/-- Closed-form phase `gaussianFusionPhase (2 * dXPrev) (4 * σ) dXTot σ`. -/
theorem backwardPrior_fusionPhase (dXPrev dXTot σ : ℝ) :
    gaussianFusionPhase (2 * dXPrev) (4 * σ) dXTot σ = (dXTot - 2 * dXPrev) ^ 2 / (10 * σ) := by
  rw [gaussianFusionPhase_apply]; ring

/-- Rotated constraint coordinate $\eta(u, w) = (f_x u + f_y w) / \sqrt{f_x^2 + f_y^2}$. -/
noncomputable def backwardConstraintCoord (fx fy u w : ℝ) : ℝ :=
  (fx * u + fy * w) / Real.sqrt (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `backwardConstraintCoord`. -/
lemma backwardConstraintCoord_def (fx fy u w : ℝ) :
    backwardConstraintCoord fx fy u w = (fx * u + fy * w) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Pointwise evaluation of `backwardConstraintCoord`. -/
@[simp, grind =] lemma backwardConstraintCoord_apply (fx fy u w : ℝ) :
    backwardConstraintCoord fx fy u w = (fx * u + fy * w) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Rotated orthogonal coordinate $\eta_+(u, w) = (-f_y u + f_x w) / \sqrt{f_x^2 + f_y^2}$. -/
noncomputable def backwardOrthoCoord (fx fy u w : ℝ) : ℝ :=
  (-fy * u + fx * w) / Real.sqrt (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `backwardOrthoCoord`. -/
lemma backwardOrthoCoord_def (fx fy u w : ℝ) :
    backwardOrthoCoord fx fy u w = (-fy * u + fx * w) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Pointwise evaluation of `backwardOrthoCoord`. -/
@[simp, grind =] lemma backwardOrthoCoord_apply (fx fy u w : ℝ) :
    backwardOrthoCoord fx fy u w = (-fy * u + fx * w) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Orthogonality $\eta(u, w)^2 + \eta_+(u, w)^2 = u^2 + w^2$ when $f_x^2 + f_y^2 \ne 0$. -/
theorem backwardConstraintCoord_sq_add_backwardOrthoCoord_sq {fx fy : ℝ}
    (hf : fx ^ 2 + fy ^ 2 ≠ 0) (u w : ℝ) :
    backwardConstraintCoord fx fy u w ^ 2 + backwardOrthoCoord fx fy u w ^ 2 = u ^ 2 + w ^ 2 := by
  rw [backwardConstraintCoord_apply, backwardOrthoCoord_apply]
  have hsq : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg fx) (sq_nonneg fy))
  calc ((fx * u + fy * w) / Real.sqrt (fx ^ 2 + fy ^ 2)) ^ 2 +
        ((-fy * u + fx * w) / Real.sqrt (fx ^ 2 + fy ^ 2)) ^ 2
      = ((fx * u + fy * w) ^ 2 + (-fy * u + fx * w) ^ 2) /
          Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 := by ring
    _ = ((fx ^ 2 + fy ^ 2) * (u ^ 2 + w ^ 2)) / (fx ^ 2 + fy ^ 2) := by rw [hsq]; ring
    _ = u ^ 2 + w ^ 2 := mul_div_cancel_left₀ _ hf

/-- Stage 1 posterior mean $a_{1,\eta}$ along the constraint direction $\eta$. -/
noncomputable def backwardStageOneEtaMean
    (dXPrev dYPrev dXj dYj fMid fx fy bn σ s : ℝ) : ℝ :=
  gaussianFusionMean ((2 * (bn - fMid) + fx * dXj + fy * dYj) / Real.sqrt (fx ^ 2 + fy ^ 2))
    ((4 * s) / (fx ^ 2 + fy ^ 2))
    (backwardConstraintCoord fx fy (2 * dXPrev) (2 * dYPrev)) (4 * σ)

/-- Definitional unfolding of `backwardStageOneEtaMean`. -/
lemma backwardStageOneEtaMean_def (dXPrev dYPrev dXj dYj fMid fx fy bn σ s : ℝ) :
    backwardStageOneEtaMean dXPrev dYPrev dXj dYj fMid fx fy bn σ s =
      gaussianFusionMean ((2 * (bn - fMid) + fx * dXj + fy * dYj) / Real.sqrt (fx ^ 2 + fy ^ 2))
        ((4 * s) / (fx ^ 2 + fy ^ 2))
        (backwardConstraintCoord fx fy (2 * dXPrev) (2 * dYPrev)) (4 * σ) := rfl

/-- Evaluation of `backwardStageOneEtaMean`. -/
@[simp, grind =] lemma backwardStageOneEtaMean_apply
    (dXPrev dYPrev dXj dYj fMid fx fy bn σ s : ℝ) :
    backwardStageOneEtaMean dXPrev dYPrev dXj dYj fMid fx fy bn σ s =
      ((2 * (bn - fMid) + fx * dXj + fy * dYj) / Real.sqrt (fx ^ 2 + fy ^ 2) * (4 * σ) +
        (fx * (2 * dXPrev) + fy * (2 * dYPrev)) / Real.sqrt (fx ^ 2 + fy ^ 2) *
          (4 * s / (fx ^ 2 + fy ^ 2))) /
        (4 * s / (fx ^ 2 + fy ^ 2) + 4 * σ) := rfl

/-- Stage 1 posterior variance $v_{1,\eta}$ along the constraint direction $\eta$. -/
noncomputable def backwardStageOneEtaVar (fx fy σ s : ℝ) : ℝ :=
  gaussianFusionVar ((4 * s) / (fx ^ 2 + fy ^ 2)) (4 * σ)

/-- Definitional unfolding of `backwardStageOneEtaVar`. -/
lemma backwardStageOneEtaVar_def (fx fy σ s : ℝ) :
    backwardStageOneEtaVar fx fy σ s = gaussianFusionVar ((4 * s) / (fx ^ 2 + fy ^ 2)) (4 * σ) :=
  rfl

/-- Evaluation of `backwardStageOneEtaVar`. -/
@[simp, grind =] lemma backwardStageOneEtaVar_apply (fx fy σ s : ℝ) :
    backwardStageOneEtaVar fx fy σ s =
      (4 * s / (fx ^ 2 + fy ^ 2) * (4 * σ)) / (4 * s / (fx ^ 2 + fy ^ 2) + 4 * σ) := rfl

/-- Stage 1 mean $a_{1,+}$ along the unconstrained orthogonal direction $\eta_+$. -/
noncomputable def backwardStageOneOrthoMean (dXPrev dYPrev fx fy : ℝ) : ℝ :=
  backwardOrthoCoord fx fy (2 * dXPrev) (2 * dYPrev)

/-- Definitional unfolding of `backwardStageOneOrthoMean`. -/
lemma backwardStageOneOrthoMean_def (dXPrev dYPrev fx fy : ℝ) :
    backwardStageOneOrthoMean dXPrev dYPrev fx fy =
      backwardOrthoCoord fx fy (2 * dXPrev) (2 * dYPrev) := rfl

/-- Evaluation of `backwardStageOneOrthoMean`. -/
@[simp, grind =] lemma backwardStageOneOrthoMean_apply (dXPrev dYPrev fx fy : ℝ) :
    backwardStageOneOrthoMean dXPrev dYPrev fx fy =
      (-fy * (2 * dXPrev) + fx * (2 * dYPrev)) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Stage 1 backward update parameters `(a1x, v1x, a1y, v1y, φ₀)` in Cartesian coordinates for
$(dX^n, dY^n)$ together with the intermediate observation phase $\phi_0$. -/
noncomputable def backwardStageOneParams
    (dXPrev dYPrev dXj dYj fMid fx fy bn σ s : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let r := Real.sqrt (fx ^ 2 + fy ^ 2)
  let aObs := (2 * (bn - fMid) + fx * dXj + fy * dYj) / r; let vObs := (4 * s) / (fx ^ 2 + fy ^ 2)
  let a2 := (2 * (fx * dXPrev + fy * dYPrev)) / r
  let a1Plus := (2 * (-fy * dXPrev + fx * dYPrev)) / r
  let a1Eta := gaussianFusionMean aObs vObs a2 (4 * σ)
  let v1Eta := gaussianFusionVar vObs (4 * σ)
  ((fx * a1Eta - fy * a1Plus) / (2 * r),
   (fx ^ 2 * v1Eta + fy ^ 2 * (4 * σ)) / (4 * (fx ^ 2 + fy ^ 2)),
   (fy * a1Eta + fx * a1Plus) / (2 * r),
   (fy ^ 2 * v1Eta + fx ^ 2 * (4 * σ)) / (4 * (fx ^ 2 + fy ^ 2)),
   gaussianFusionPhase aObs vObs a2 (4 * σ))

/-- Definitional unfolding of `backwardStageOneParams`. -/
lemma backwardStageOneParams_def (dXPrev dYPrev dXj dYj fMid fx fy bn σ s : ℝ) :
    backwardStageOneParams dXPrev dYPrev dXj dYj fMid fx fy bn σ s =
      let r := Real.sqrt (fx ^ 2 + fy ^ 2)
      let a1Eta := backwardStageOneEtaMean dXPrev dYPrev dXj dYj fMid fx fy bn σ s
      let v1Eta := backwardStageOneEtaVar fx fy σ s
      let a1Plus := backwardStageOneOrthoMean dXPrev dYPrev fx fy
      let phi0 := gaussianFusionPhase ((2 * (bn - fMid) + fx * dXj + fy * dYj) / r)
        ((4 * s) / (fx ^ 2 + fy ^ 2))
        (backwardConstraintCoord fx fy (2 * dXPrev) (2 * dYPrev)) (4 * σ)
      ((fx * a1Eta - fy * a1Plus) / (2 * r),
       (fx ^ 2 * v1Eta + fy ^ 2 * (4 * σ)) / (4 * (fx ^ 2 + fy ^ 2)),
       (fy * a1Eta + fx * a1Plus) / (2 * r),
       (fy ^ 2 * v1Eta + fx ^ 2 * (4 * σ)) / (4 * (fx ^ 2 + fy ^ 2)), phi0) := by
  simp only [backwardStageOneParams, backwardStageOneEtaMean, backwardStageOneEtaVar,
    backwardStageOneOrthoMean, backwardConstraintCoord, backwardOrthoCoord]; ring_nf

/-- Coordinate evaluation of `backwardStageOneParams`. -/
@[simp, grind =] lemma backwardStageOneParams_apply (dXPrev dYPrev dXj dYj fMid fx fy bn σ s : ℝ) :
    backwardStageOneParams dXPrev dYPrev dXj dYj fMid fx fy bn σ s =
      let r := Real.sqrt (fx ^ 2 + fy ^ 2); let vObs := (4 * s) / (fx ^ 2 + fy ^ 2)
      let aObs := (2 * (bn - fMid) + fx * dXj + fy * dYj) / r
      let a2 := (2 * (fx * dXPrev + fy * dYPrev)) / r
      let a1Plus := (2 * (-fy * dXPrev + fx * dYPrev)) / r
      let a1Eta := (aObs * (4 * σ) + a2 * vObs) / (vObs + 4 * σ)
      let v1Eta := (vObs * (4 * σ)) / (vObs + 4 * σ)
      ((fx * a1Eta - fy * a1Plus) / (2 * r),
       (fx ^ 2 * v1Eta + fy ^ 2 * (4 * σ)) / (4 * (fx ^ 2 + fy ^ 2)),
       (fy * a1Eta + fx * a1Plus) / (2 * r),
       (fy ^ 2 * v1Eta + fx ^ 2 * (4 * σ)) / (4 * (fx ^ 2 + fy ^ 2)),
       (aObs - a2) ^ 2 / (2 * (vObs + 4 * σ))) := rfl

/-- Strict positivity of `backwardStageOneEtaVar fx fy σ s` when $\sigma, s > 0$ and
$f_x^2 + f_y^2 \ne 0$. -/
theorem backwardStageOneEtaVar_pos {fx fy σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (hf : fx ^ 2 + fy ^ 2 ≠ 0) : 0 < backwardStageOneEtaVar fx fy σ s := by
  rw [backwardStageOneEtaVar_def]
  have hsum : 0 < fx ^ 2 + fy ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg fx) (sq_nonneg fy)) hf.symm
  exact gaussianFusionVar_pos (by positivity) (by positivity)

/-- Strict positivity of the Stage 1 Cartesian variances `v1x` and `v1y` when $\sigma, s > 0$ and
$f_x^2 + f_y^2 \ne 0$. -/
theorem backwardStageOne_variances_pos (dXPrev dYPrev dXj dYj fMid fx fy bn : ℝ)
    {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hf : fx ^ 2 + fy ^ 2 ≠ 0) :
    let params := backwardStageOneParams dXPrev dYPrev dXj dYj fMid fx fy bn σ s
    0 < params.2.1 ∧ 0 < params.2.2.2.1 := by
  dsimp only; rw [backwardStageOneParams_def]; dsimp only
  set v1Eta := backwardStageOneEtaVar fx fy σ s
  have hv1 : 0 < v1Eta := backwardStageOneEtaVar_pos hσ hs hf
  have hsum : 0 < fx ^ 2 + fy ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg fx) (sq_nonneg fy)) hf.symm
  have hpos : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 < a * v1Eta + b * (4 * σ) :=
    fun a b ha hb hab ↦ (lt_or_eq_of_le ha).elim
      (fun ha' ↦ add_pos_of_pos_of_nonneg (mul_pos ha' hv1) (mul_nonneg hb (by positivity)))
      (fun h0 ↦ add_pos_of_nonneg_of_pos (mul_nonneg ha hv1.le)
        (mul_pos (by linarith) (by positivity)))
  exact ⟨div_pos (hpos _ _ (sq_nonneg fx) (sq_nonneg fy) hsum) (by positivity),
    div_pos (hpos _ _ (sq_nonneg fy) (sq_nonneg fx) (by linarith)) (by positivity)⟩

/-- Applying $(\eta, \eta_+)$ to $(2 a^1_x, 2 a^1_y)$ recovers $(a_{1,\eta}, a_{1,+})$ whenever
$f_x^2 + f_y^2 \ne 0$. -/
theorem backwardStageOne_rotated_means (dXPrev dYPrev dXj dYj fMid fx fy bn σ s : ℝ)
    (hf : fx ^ 2 + fy ^ 2 ≠ 0) :
    let p := backwardStageOneParams dXPrev dYPrev dXj dYj fMid fx fy bn σ s
    backwardConstraintCoord fx fy (2 * p.1) (2 * p.2.2.1) =
        backwardStageOneEtaMean dXPrev dYPrev dXj dYj fMid fx fy bn σ s ∧
      backwardOrthoCoord fx fy (2 * p.1) (2 * p.2.2.1) =
        backwardStageOneOrthoMean dXPrev dYPrev fx fy := by
  dsimp only; rw [backwardStageOneParams_def, backwardConstraintCoord_apply,
    backwardOrthoCoord_apply]; dsimp only
  have hnonneg : 0 ≤ fx ^ 2 + fy ^ 2 := add_nonneg (sq_nonneg fx) (sq_nonneg fy)
  have hsq : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := Real.sq_sqrt hnonneg
  have hr : Real.sqrt (fx ^ 2 + fy ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hnonneg hf.symm)
  constructor <;> · field_simp; rw [hsq]; ring

/-- Exact Stage 1 rotated Gaussian exponent decomposition for all $(u, w) \in \mathbb{R}^2$:
the sum of the two-step prior quadratic and the midpoint linearized observation quadratic equals
the diagonalized $(\eta, \eta_+)$ quadratic plus the Stage 1 phase $\phi_0$. -/
theorem backwardStageOne_exponent_eq (dXPrev dYPrev dXj dYj fMid fx fy bn : ℝ)
    {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hf : fx ^ 2 + fy ^ 2 ≠ 0) (u w : ℝ) :
    (u - 2 * dXPrev) ^ 2 / (8 * σ) + (w - 2 * dYPrev) ^ 2 / (8 * σ) +
        (fMid + fx * (u / 2 - dXj / 2) + fy * (w / 2 - dYj / 2) - bn) ^ 2 / (2 * s) =
      (backwardConstraintCoord fx fy u w -
          backwardStageOneEtaMean dXPrev dYPrev dXj dYj fMid fx fy bn σ s) ^ 2 /
          (2 * backwardStageOneEtaVar fx fy σ s) +
        (backwardOrthoCoord fx fy u w -
          backwardStageOneOrthoMean dXPrev dYPrev fx fy) ^ 2 / (2 * (4 * σ)) +
        (backwardStageOneParams dXPrev dYPrev dXj dYj fMid fx fy bn σ s).2.2.2.2 := by
  have hnonneg : 0 ≤ fx ^ 2 + fy ^ 2 := add_nonneg (sq_nonneg fx) (sq_nonneg fy)
  have hsum_pos : 0 < fx ^ 2 + fy ^ 2 := lt_of_le_of_ne hnonneg hf.symm
  have hsq : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := Real.sq_sqrt hnonneg
  set aObs := (2 * (bn - fMid) + fx * dXj + fy * dYj) / Real.sqrt (fx ^ 2 + fy ^ 2)
  set vObs := (4 * s) / (fx ^ 2 + fy ^ 2)
  have hprior : (u - 2 * dXPrev) ^ 2 / (8 * σ) + (w - 2 * dYPrev) ^ 2 / (8 * σ) =
      (backwardConstraintCoord fx fy u w -
          backwardConstraintCoord fx fy (2 * dXPrev) (2 * dYPrev)) ^ 2 / (2 * (4 * σ)) +
        (backwardOrthoCoord fx fy u w -
          backwardStageOneOrthoMean dXPrev dYPrev fx fy) ^ 2 / (2 * (4 * σ)) := by
    have hrot := backwardConstraintCoord_sq_add_backwardOrthoCoord_sq hf
      (u - 2 * dXPrev) (w - 2 * dYPrev)
    have hlin1 : backwardConstraintCoord fx fy (u - 2 * dXPrev) (w - 2 * dYPrev) =
        backwardConstraintCoord fx fy u w -
          backwardConstraintCoord fx fy (2 * dXPrev) (2 * dYPrev) := by
      simp only [backwardConstraintCoord_apply]; ring
    have hlin2 : backwardOrthoCoord fx fy (u - 2 * dXPrev) (w - 2 * dYPrev) =
        backwardOrthoCoord fx fy u w - backwardStageOneOrthoMean dXPrev dYPrev fx fy := by
      simp only [backwardOrthoCoord_apply, backwardStageOneOrthoMean_def]; ring
    rw [hlin1, hlin2] at hrot
    calc (u - 2 * dXPrev) ^ 2 / (8 * σ) + (w - 2 * dYPrev) ^ 2 / (8 * σ)
        = ((u - 2 * dXPrev) ^ 2 + (w - 2 * dYPrev) ^ 2) / (2 * (4 * σ)) := by ring
      _ = _ := by rw [← hrot]; ring
  have hobs : (fMid + fx * (u / 2 - dXj / 2) + fy * (w / 2 - dYj / 2) - bn) ^ 2 / (2 * s) =
      (backwardConstraintCoord fx fy u w - aObs) ^ 2 / (2 * vObs) := by
    rw [backwardConstraintCoord_apply]
    have hdiff : (fx * u + fy * w) / Real.sqrt (fx ^ 2 + fy ^ 2) - aObs =
        2 * (fMid + fx * (u / 2 - dXj / 2) + fy * (w / 2 - dYj / 2) - bn) /
          Real.sqrt (fx ^ 2 + fy ^ 2) := by dsimp only [aObs]; ring
    rw [hdiff, div_pow, mul_pow, hsq]; dsimp only [vObs]; have := hs.ne'; field_simp; ring
  have hv1_pos : 0 < vObs := by dsimp only [vObs]; positivity
  have hfuse := gaussian_product_exponent_eq (backwardConstraintCoord fx fy u w) aObs vObs
    (backwardConstraintCoord fx fy (2 * dXPrev) (2 * dYPrev)) (4 * σ)
    hv1_pos.ne' (by positivity) (by positivity)
  rw [hprior, hobs]; rw [← backwardStageOneEtaMean_def, ← backwardStageOneEtaVar_def] at hfuse
  simp only [backwardConstraintCoord_apply] at hfuse ⊢
  have h2 : fx * (2 * dXPrev) + fy * (2 * dYPrev) = 2 * (fx * dXPrev + fy * dYPrev) := by ring
  rw [h2] at hfuse ⊢; dsimp only [backwardStageOneParams]; linarith

/-- Stage 2 fused variance $\bar{v} = \mathrm{gaussianFusionVar}(4 v^1, \sigma)$. -/
noncomputable def backwardStageTwoVar (v1 σ : ℝ) : ℝ := gaussianFusionVar (4 * v1) σ

/-- Definitional unfolding of `backwardStageTwoVar`. -/
lemma backwardStageTwoVar_def (v1 σ : ℝ) :
    backwardStageTwoVar v1 σ = gaussianFusionVar (4 * v1) σ := rfl

/-- Evaluation of `backwardStageTwoVar`. -/
@[simp, grind =] lemma backwardStageTwoVar_apply (v1 σ : ℝ) :
    backwardStageTwoVar v1 σ = (4 * v1 * σ) / (4 * v1 + σ) := rfl

/-- Stage 2 fused mean $\bar{a} = \mathrm{gaussianFusionMean}(2 a^1, 4 v^1, d^{\mathrm{tot}},
\sigma)$. -/
noncomputable def backwardStageTwoMean (a1 v1 dTot σ : ℝ) : ℝ :=
  gaussianFusionMean (2 * a1) (4 * v1) dTot σ

/-- Definitional unfolding of `backwardStageTwoMean`. -/
lemma backwardStageTwoMean_def (a1 v1 dTot σ : ℝ) :
    backwardStageTwoMean a1 v1 dTot σ = gaussianFusionMean (2 * a1) (4 * v1) dTot σ := rfl

/-- Evaluation of `backwardStageTwoMean`. -/
@[simp, grind =] lemma backwardStageTwoMean_apply (a1 v1 dTot σ : ℝ) :
    backwardStageTwoMean a1 v1 dTot σ = (2 * a1 * σ + dTot * (4 * v1)) / (4 * v1 + σ) := rfl

/-- Stage 2 mismatch phase $\phi = \mathrm{gaussianFusionPhase}(2 a^1, 4 v^1, d^{\mathrm{tot}},
\sigma)$. -/
noncomputable def backwardStageTwoPhase (a1 v1 dTot σ : ℝ) : ℝ :=
  gaussianFusionPhase (2 * a1) (4 * v1) dTot σ

/-- Definitional unfolding of `backwardStageTwoPhase`. -/
lemma backwardStageTwoPhase_def (a1 v1 dTot σ : ℝ) :
    backwardStageTwoPhase a1 v1 dTot σ = gaussianFusionPhase (2 * a1) (4 * v1) dTot σ := rfl

/-- Evaluation of `backwardStageTwoPhase`. -/
@[simp, grind =] lemma backwardStageTwoPhase_apply (a1 v1 dTot σ : ℝ) :
    backwardStageTwoPhase a1 v1 dTot σ = (2 * a1 - dTot) ^ 2 / (2 * (4 * v1 + σ)) := rfl

/-- Stage 2 backward update parameters `(axNew, vxNew, ayNew, vyNew, φx, φy)`. -/
noncomputable def backwardStageTwoParams (ax1 vx1 ay1 vy1 dXTot dYTot σ : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (backwardStageTwoMean ax1 vx1 dXTot σ, backwardStageTwoVar vx1 σ,
   backwardStageTwoMean ay1 vy1 dYTot σ, backwardStageTwoVar vy1 σ,
   backwardStageTwoPhase ax1 vx1 dXTot σ, backwardStageTwoPhase ay1 vy1 dYTot σ)

/-- Definitional unfolding of `backwardStageTwoParams`. -/
lemma backwardStageTwoParams_def (ax1 vx1 ay1 vy1 dXTot dYTot σ : ℝ) :
    backwardStageTwoParams ax1 vx1 ay1 vy1 dXTot dYTot σ =
      (backwardStageTwoMean ax1 vx1 dXTot σ, backwardStageTwoVar vx1 σ,
       backwardStageTwoMean ay1 vy1 dYTot σ, backwardStageTwoVar vy1 σ,
       backwardStageTwoPhase ax1 vx1 dXTot σ, backwardStageTwoPhase ay1 vy1 dYTot σ) := rfl

/-- Evaluation of `backwardStageTwoParams`. -/
@[simp, grind =] lemma backwardStageTwoParams_apply (ax1 vx1 ay1 vy1 dXTot dYTot σ : ℝ) :
    backwardStageTwoParams ax1 vx1 ay1 vy1 dXTot dYTot σ =
      ((2 * ax1 * σ + dXTot * (4 * vx1)) / (4 * vx1 + σ), (4 * vx1 * σ) / (4 * vx1 + σ),
       (2 * ay1 * σ + dYTot * (4 * vy1)) / (4 * vy1 + σ), (4 * vy1 * σ) / (4 * vy1 + σ),
       (2 * ax1 - dXTot) ^ 2 / (2 * (4 * vx1 + σ)),
       (2 * ay1 - dYTot) ^ 2 / (2 * (4 * vy1 + σ))) := rfl

/-- Total backward sampling phase $\phi = \phi_0 + \phi_x + \phi_y$. -/
def backwardTotalPhase (φ₀ φx φy : ℝ) : ℝ := φ₀ + φx + φy

/-- Definitional unfolding of `backwardTotalPhase`. -/
lemma backwardTotalPhase_def (φ₀ φx φy : ℝ) : backwardTotalPhase φ₀ φx φy = φ₀ + φx + φy := rfl

/-- Evaluation of `backwardTotalPhase`. -/
@[simp, grind =] lemma backwardTotalPhase_apply (φ₀ φx φy : ℝ) :
    backwardTotalPhase φ₀ φx φy = φ₀ + φx + φy := rfl

/-- Updated two-leg displacement $(a_x^{\mathrm{new}} + \sqrt{v_x^{\mathrm{new}}}\,\xi_x,
a_y^{\mathrm{new}} + \sqrt{v_y^{\mathrm{new}}}\,\xi_y)$. -/
noncomputable def backwardNewTotalStep (axNew vxNew ayNew vyNew ξx ξy : ℝ) : ℝ × ℝ :=
  (axNew + Real.sqrt vxNew * ξx, ayNew + Real.sqrt vyNew * ξy)

/-- Definitional unfolding of `backwardNewTotalStep`. -/
lemma backwardNewTotalStep_def (axNew vxNew ayNew vyNew ξx ξy : ℝ) :
    backwardNewTotalStep axNew vxNew ayNew vyNew ξx ξy =
      (axNew + Real.sqrt vxNew * ξx, ayNew + Real.sqrt vyNew * ξy) := rfl

/-- Evaluation of `backwardNewTotalStep`. -/
@[simp, grind =] lemma backwardNewTotalStep_apply (axNew vxNew ayNew vyNew ξx ξy : ℝ) :
    backwardNewTotalStep axNew vxNew ayNew vyNew ξx ξy =
      (axNew + Real.sqrt vxNew * ξx, ayNew + Real.sqrt vyNew * ξy) := rfl

/-- Updated intermediate step replacement $(dX^{\mathrm{new}}/2, dY^{\mathrm{new}}/2)$. -/
noncomputable def backwardMidpointReplacement (axNew vxNew ayNew vyNew ξx ξy : ℝ) : ℝ × ℝ :=
  ((axNew + Real.sqrt vxNew * ξx) / 2, (ayNew + Real.sqrt vyNew * ξy) / 2)

/-- Definitional unfolding of `backwardMidpointReplacement`. -/
lemma backwardMidpointReplacement_def (axNew vxNew ayNew vyNew ξx ξy : ℝ) :
    backwardMidpointReplacement axNew vxNew ayNew vyNew ξx ξy =
      ((axNew + Real.sqrt vxNew * ξx) / 2, (ayNew + Real.sqrt vyNew * ξy) / 2) := rfl

/-- Evaluation of `backwardMidpointReplacement`. -/
@[simp, grind =] lemma backwardMidpointReplacement_apply (axNew vxNew ayNew vyNew ξx ξy : ℝ) :
    backwardMidpointReplacement axNew vxNew ayNew vyNew ξx ξy =
      ((axNew + Real.sqrt vxNew * ξx) / 2, (ayNew + Real.sqrt vyNew * ξy) / 2) := rfl

/-- Exact Stage 2 quadratic completion-of-squares identity for $v^1_x > 0$ and $\sigma > 0$. -/
theorem backwardStageTwo_exponent_eq (ax1 : ℝ) {vx1 : ℝ} (hvx1 : 0 < vx1) (dXTot : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (u - 2 * ax1) ^ 2 / (8 * vx1) + (u - dXTot) ^ 2 / (2 * σ) =
      (u - backwardStageTwoMean ax1 vx1 dXTot σ) ^ 2 / (2 * backwardStageTwoVar vx1 σ) +
        backwardStageTwoPhase ax1 vx1 dXTot σ := by
  have h := gaussian_product_exponent_eq u (2 * ax1) (4 * vx1) dXTot σ (by positivity) hσ.ne'
    (by positivity)
  have h8 : 2 * (4 * vx1) = 8 * vx1 := by ring
  rw [backwardStageTwoMean_def, backwardStageTwoVar_def, backwardStageTwoPhase_def]; rwa [h8] at h

/-- Reference-normal exponent reduction $((a_x^{\mathrm{new}} + \sqrt{v_x^{\mathrm{new}}}\,\xi_x)
- a_x^{\mathrm{new}})^2 / (2 v_x^{\mathrm{new}}) = \xi_x^2 / 2$ for $v_x^{\mathrm{new}} > 0$. -/
theorem backwardStageTwo_reference_exponent_eq (axNew : ℝ) {vxNew : ℝ} (hvxNew : 0 < vxNew)
    (ξx : ℝ) : ((axNew + Real.sqrt vxNew * ξx) - axNew) ^ 2 / (2 * vxNew) = ξx ^ 2 / 2 := by
  have hsq : Real.sqrt vxNew ^ 2 = vxNew := Real.sq_sqrt hvxNew.le
  have hvne : vxNew ≠ 0 := hvxNew.ne'
  calc ((axNew + Real.sqrt vxNew * ξx) - axNew) ^ 2 / (2 * vxNew)
      = (Real.sqrt vxNew ^ 2 * ξx ^ 2) / (2 * vxNew) := by ring
    _ = ξx ^ 2 / 2 := by rw [hsq]; field_simp

/-- Combined Stage 2 exponent identity at $dX^{\mathrm{new}} = a_x^{\mathrm{new}} +
\sqrt{v_x^{\mathrm{new}}}\,\xi_x$. -/
theorem backwardStageTwo_step_exponent_eq (ax1 : ℝ) {vx1 : ℝ} (hvx1 : 0 < vx1) (dXTot : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (ξx : ℝ) :
    let axNew := backwardStageTwoMean ax1 vx1 dXTot σ; let vxNew := backwardStageTwoVar vx1 σ
    let dXNew := axNew + Real.sqrt vxNew * ξx
    (dXNew - 2 * ax1) ^ 2 / (8 * vx1) + (dXNew - dXTot) ^ 2 / (2 * σ) =
      ξx ^ 2 / 2 + backwardStageTwoPhase ax1 vx1 dXTot σ := by
  have hv : 0 < backwardStageTwoVar vx1 σ := gaussianFusionVar_pos (by positivity) hσ
  dsimp only; rw [backwardStageTwo_exponent_eq ax1 hvx1 dXTot hσ,
    backwardStageTwo_reference_exponent_eq _ hv ξx]

/-- Planar Stage 2 exponent identity at `(dXNew, dYNew) = backwardNewTotalStep ...`. -/
theorem backwardStageTwo_plane_exponent_eq (ax1 ay1 : ℝ) {vx1 vy1 : ℝ}
    (hvx1 : 0 < vx1) (hvy1 : 0 < vy1) (dXTot dYTot : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξx ξy : ℝ) :
    let st := backwardStageTwoParams ax1 vx1 ay1 vy1 dXTot dYTot σ
    let step := backwardNewTotalStep st.1 st.2.1 st.2.2.1 st.2.2.2.1 ξx ξy
    (step.1 - 2 * ax1) ^ 2 / (8 * vx1) + (step.1 - dXTot) ^ 2 / (2 * σ) +
        ((step.2 - 2 * ay1) ^ 2 / (8 * vy1) + (step.2 - dYTot) ^ 2 / (2 * σ)) =
      (ξx ^ 2 + ξy ^ 2) / 2 + (st.2.2.2.2.1 + st.2.2.2.2.2) := by
  dsimp only [backwardStageTwoParams, backwardNewTotalStep]
  have hx := backwardStageTwo_step_exponent_eq ax1 hvx1 dXTot hσ ξx
  have hy := backwardStageTwo_step_exponent_eq ay1 hvy1 dYTot hσ ξy
  dsimp only at hx hy; linarith

/-- Coordinate expansion of `(dXNew / 2, dYNew / 2)`. -/
theorem backwardMidpointReplacement_eq (axNew vxNew ayNew vyNew ξx ξy : ℝ) :
    (backwardMidpointReplacement axNew vxNew ayNew vyNew ξx ξy).1 =
        axNew / 2 + (Real.sqrt vxNew / 2) * ξx ∧
      (backwardMidpointReplacement axNew vxNew ayNew vyNew ξx ξy).2 =
        ayNew / 2 + (Real.sqrt vyNew / 2) * ξy := by
  rw [backwardMidpointReplacement_def]; constructor <;> ring

/-- Relation `backwardMidpointReplacement = (dXNew / 2, dYNew / 2)` between the midpoint
replacement and `backwardNewTotalStep`. -/
theorem backwardMidpointReplacement_eq_half_step (axNew vxNew ayNew vyNew ξx ξy : ℝ) :
    backwardMidpointReplacement axNew vxNew ayNew vyNew ξx ξy =
      ((backwardNewTotalStep axNew vxNew ayNew vyNew ξx ξy).1 / 2,
       (backwardNewTotalStep axNew vxNew ayNew vyNew ξx ξy).2 / 2) := rfl

/-- Linearized observation map around $(X^{n-1} + dX_j/2, Y^{n-1} + dY_j/2)$ at $(u, w)$. -/
noncomputable def backwardLinearizedObs (F fx fy : ℝ → ℝ → ℝ) (XPrev YPrev dXj dYj u w : ℝ) : ℝ :=
  let xM := XPrev + dXj / 2; let yM := YPrev + dYj / 2
  F xM yM + fx xM yM * (u / 2 - dXj / 2) + fy xM yM * (w / 2 - dYj / 2)

/-- Definitional unfolding of `backwardLinearizedObs`. -/
lemma backwardLinearizedObs_def (F fx fy : ℝ → ℝ → ℝ) (XPrev YPrev dXj dYj u w : ℝ) :
    backwardLinearizedObs F fx fy XPrev YPrev dXj dYj u w =
      let xM := XPrev + dXj / 2; let yM := YPrev + dYj / 2
      F xM yM + fx xM yM * (u / 2 - dXj / 2) + fy xM yM * (w / 2 - dYj / 2) := rfl

/-- Evaluation of `backwardLinearizedObs`. -/
@[simp, grind =] lemma backwardLinearizedObs_apply (F fx fy : ℝ → ℝ → ℝ)
    (XPrev YPrev dXj dYj u w : ℝ) :
    backwardLinearizedObs F fx fy XPrev YPrev dXj dYj u w =
      F (XPrev + dXj / 2) (YPrev + dYj / 2) + fx (XPrev + dXj / 2) (YPrev + dYj / 2) *
        (u / 2 - dXj / 2) + fy (XPrev + dXj / 2) (YPrev + dYj / 2) * (w / 2 - dYj / 2) := rfl

/-- One fixed-point iteration step $(dX^j, dY^j) \mapsto (dX^{j+1}, dY^{j+1})$ of the two-stage
backward smoother. -/
noncomputable def backwardIterStep (F fx fy : ℝ → ℝ → ℝ)
    (XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy : ℝ) (dX : ℝ × ℝ) : ℝ × ℝ :=
  let xM := XPrev + dX.1 / 2; let yM := YPrev + dX.2 / 2
  let s1 := backwardStageOneParams dXPrev dYPrev dX.1 dX.2 (F xM yM) (fx xM yM) (fy xM yM) bn σ s
  let s2 := backwardStageTwoParams s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 dXTot dYTot σ
  backwardNewTotalStep s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 ξx ξy

/-- Definitional unfolding of `backwardIterStep`. -/
lemma backwardIterStep_def (F fx fy : ℝ → ℝ → ℝ)
    (XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy : ℝ) (dX : ℝ × ℝ) :
    backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy dX =
      let xM := XPrev + dX.1 / 2; let yM := YPrev + dX.2 / 2
      let s1 := backwardStageOneParams dXPrev dYPrev dX.1 dX.2
        (F xM yM) (fx xM yM) (fy xM yM) bn σ s
      let s2 := backwardStageTwoParams s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 dXTot dYTot σ
      backwardNewTotalStep s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 ξx ξy := rfl

/-- Pointwise evaluation of `backwardIterStep`. -/
@[simp, grind =] lemma backwardIterStep_apply (F fx fy : ℝ → ℝ → ℝ)
    (XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy : ℝ) (dX : ℝ × ℝ) :
    backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy dX =
      let xM := XPrev + dX.1 / 2; let yM := YPrev + dX.2 / 2
      let s1 := backwardStageOneParams dXPrev dYPrev dX.1 dX.2
        (F xM yM) (fx xM yM) (fy xM yM) bn σ s
      let s2 := backwardStageTwoParams s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 dXTot dYTot σ
      backwardNewTotalStep s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 ξx ξy := rfl

/-- Explicit two-stage decomposition of `backwardIterStep` into Stage 1 fusion `s1`, Stage 2
fusion `s2`, `backwardNewTotalStep`, `backwardMidpointReplacement`, and `backwardTotalPhase`. -/
theorem backwardIterStep_stage_decomp (F fx fy : ℝ → ℝ → ℝ)
    (XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy : ℝ) (dX : ℝ × ℝ) :
    let xM := XPrev + dX.1 / 2; let yM := YPrev + dX.2 / 2
    let s1 := backwardStageOneParams dXPrev dYPrev dX.1 dX.2
      (F xM yM) (fx xM yM) (fy xM yM) bn σ s
    let s2 := backwardStageTwoParams s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 dXTot dYTot σ
    let step := backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy dX
    step = backwardNewTotalStep s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 ξx ξy ∧
      backwardMidpointReplacement s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 ξx ξy =
        (step.1 / 2, step.2 / 2) ∧
      backwardTotalPhase s1.2.2.2.2 s2.2.2.2.2.1 s2.2.2.2.2.2 =
        s1.2.2.2.2 + backwardStageTwoPhase s1.1 s1.2.1 dXTot σ +
          backwardStageTwoPhase s1.2.2.1 s1.2.2.2.1 dYTot σ :=
  ⟨rfl, rfl, by rw [backwardTotalPhase_apply, backwardStageTwoParams_def]⟩

private lemma hasLaw_affine_prod_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a₁ v₁ : ℝ) (hv₁ : 0 ≤ v₁) (a₂ v₂ : ℝ) (hv₂ : 0 ≤ v₂) {ξx ξy : Ω → ℝ}
    (hξ : ProbabilityTheory.HasLaw (fun ω ↦ (ξx ω, ξy ω))
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (a₁ + Real.sqrt v₁ * ξx ω, a₂ + Real.sqrt v₂ * ξy ω))
      ((ProbabilityTheory.gaussianReal a₁ v₁.toNNReal).prod
        (ProbabilityTheory.gaussianReal a₂ v₂.toNNReal)) P := by
  let g₁ : ℝ → ℝ := fun u ↦ a₁ + Real.sqrt v₁ * u; let g₂ : ℝ → ℝ := fun v ↦ a₂ + Real.sqrt v₂ * v
  have hg₁ : Measurable g₁ := by fun_prop
  have hg₂ : Measurable g₂ := by fun_prop
  have hmap₁ : (ProbabilityTheory.gaussianReal 0 1).map g₁ =
      ProbabilityTheory.gaussianReal a₁ v₁.toNNReal := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1; ext; simp [Real.sq_sqrt hv₁, Real.coe_toNNReal _ hv₁]
  have hmap₂ : (ProbabilityTheory.gaussianReal 0 1).map g₂ =
      ProbabilityTheory.gaussianReal a₂ v₂.toNNReal := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1; ext; simp [Real.sq_sqrt hv₂, Real.coe_toNNReal _ hv₂]
  have hmp : MeasurePreserving (Prod.map g₁ g₂)
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
      ((ProbabilityTheory.gaussianReal a₁ v₁.toNNReal).prod
        (ProbabilityTheory.gaussianReal a₂ v₂.toNNReal)) :=
    ⟨hg₁.prodMap hg₂, by rw [← Measure.map_prod_map _ _ hg₁ hg₂, hmap₁, hmap₂]⟩
  exact hmp.fun_comp_hasLaw hξ

/-- Product-Gaussian law of `backwardIterStep` and its half-step midpoint replacement for fixed
conditioning state and iterate `dX` under standard normal draws `(ξx, ξy) ~ N(0, 1) × N(0, 1)`. -/
theorem backwardIterStep_hasLaw_marginals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F fx fy : ℝ → ℝ → ℝ) (XPrev YPrev dXPrev dYPrev dXTot dYTot bn : ℝ)
    {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (dX : ℝ × ℝ)
    (hf : fx (XPrev + dX.1 / 2) (YPrev + dX.2 / 2) ^ 2 +
      fy (XPrev + dX.1 / 2) (YPrev + dX.2 / 2) ^ 2 ≠ 0) {ξx ξy : Ω → ℝ}
    (hξ : ProbabilityTheory.HasLaw (fun ω ↦ (ξx ω, ξy ω))
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) P) :
    let xM := XPrev + dX.1 / 2; let yM := YPrev + dX.2 / 2
    let s1 := backwardStageOneParams dXPrev dYPrev dX.1 dX.2
      (F xM yM) (fx xM yM) (fy xM yM) bn σ s
    let s2 := backwardStageTwoParams s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 dXTot dYTot σ
    (0 < s2.2.1 ∧ 0 < s2.2.2.2.1) ∧
      ProbabilityTheory.HasLaw
        (fun ω ↦ backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s
          (ξx ω) (ξy ω) dX)
        ((ProbabilityTheory.gaussianReal s2.1 s2.2.1.toNNReal).prod
          (ProbabilityTheory.gaussianReal s2.2.2.1 s2.2.2.2.1.toNNReal)) P ∧
      ProbabilityTheory.HasLaw
        (fun ω ↦
          let step := backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s
            (ξx ω) (ξy ω) dX
          (step.1 / 2, step.2 / 2))
        ((ProbabilityTheory.gaussianReal (s2.1 / 2) (s2.2.1 / 4).toNNReal).prod
          (ProbabilityTheory.gaussianReal (s2.2.2.1 / 2) (s2.2.2.2.1 / 4).toNNReal)) P := by
  dsimp only
  set xM := XPrev + dX.1 / 2; set yM := YPrev + dX.2 / 2
  set s1 := backwardStageOneParams dXPrev dYPrev dX.1 dX.2 (F xM yM) (fx xM yM) (fy xM yM) bn σ s
  set s2 := backwardStageTwoParams s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 dXTot dYTot σ
  obtain ⟨hvx1, hvy1⟩ := backwardStageOne_variances_pos dXPrev dYPrev dX.1 dX.2
    (F xM yM) (fx xM yM) (fy xM yM) bn hσ hs hf
  have hvxNew : 0 < s2.2.1 := gaussianFusionVar_pos (by positivity) hσ
  have hvyNew : 0 < s2.2.2.2.1 := gaussianFusionVar_pos (by positivity) hσ
  have hlaw_step := hasLaw_affine_prod_gaussianReal s2.1 s2.2.1 hvxNew.le s2.2.2.1 s2.2.2.2.1
    hvyNew.le hξ
  have hlaw_mid := hasLaw_affine_prod_gaussianReal (s2.1 / 2) (s2.2.1 / 4)
    (div_nonneg hvxNew.le (by positivity)) (s2.2.2.1 / 2) (s2.2.2.2.1 / 4)
    (div_nonneg hvyNew.le (by positivity)) hξ
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by norm_num)
  have hmid_eq : (fun ω ↦
      let step := backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s
        (ξx ω) (ξy ω) dX
      (step.1 / 2, step.2 / 2)) =
      fun ω ↦ (s2.1 / 2 + Real.sqrt (s2.2.1 / 4) * ξx ω,
        s2.2.2.1 / 2 + Real.sqrt (s2.2.2.2.1 / 4) * ξy ω) := by
    ext ω
    · change (s2.1 + Real.sqrt s2.2.1 * ξx ω) / 2 = s2.1 / 2 + Real.sqrt (s2.2.1 / 4) * ξx ω
      rw [Real.sqrt_div hvxNew.le, hsqrt4]; ring
    · change (s2.2.2.1 + Real.sqrt s2.2.2.2.1 * ξy ω) / 2 =
        s2.2.2.1 / 2 + Real.sqrt (s2.2.2.2.1 / 4) * ξy ω
      rw [Real.sqrt_div hvyNew.le, hsqrt4]; ring
  rw [hmid_eq]; exact ⟨⟨hvxNew, hvyNew⟩, hlaw_step, hlaw_mid⟩

/-- Fixed-point nonlinear residual identity: at any fixed point `(dXStar, dYStar)` of
`backwardIterStep`, the linearized observation at `next` equals `F xM yM`. -/
theorem backwardStep_fixedPoint_nonlinear_residual (F fx fy : ℝ → ℝ → ℝ)
    (XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy dXStar dYStar : ℝ)
    (hfix : backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy
      (dXStar, dYStar) = (dXStar, dYStar)) :
    let next := backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy
      (dXStar, dYStar)
    backwardLinearizedObs F fx fy XPrev YPrev dXStar dYStar next.1 next.2 =
        F (XPrev + dXStar / 2) (YPrev + dYStar / 2) ∧
      (backwardLinearizedObs F fx fy XPrev YPrev dXStar dYStar next.1 next.2 - bn) ^ 2 / (2 * s) =
        (F (XPrev + dXStar / 2) (YPrev + dYStar / 2) - bn) ^ 2 / (2 * s) := by
  dsimp only; rw [hfix, backwardLinearizedObs_def]
  have hobs : F (XPrev + dXStar / 2) (YPrev + dYStar / 2) + fx (XPrev + dXStar / 2)
      (YPrev + dYStar / 2) * (dXStar / 2 - dXStar / 2) + fy (XPrev + dXStar / 2)
      (YPrev + dYStar / 2) * (dYStar / 2 - dYStar / 2) =
      F (XPrev + dXStar / 2) (YPrev + dYStar / 2) := by ring
  exact ⟨hobs, by rw [hobs]⟩

/-- Decoupled Stage 2 fixed-point reference-density identity: at any fixed point `(dXStar, dYStar)`
of `backwardIterStep`, `exp(-(ξx^2 + ξy^2) / 2)` equals both the decoupled Stage 1 marginal /
two-step bridge product weighted by `exp(φx + φy)` and the Stage 2 Gaussian kernel, while the
linearized observation quadratic equals `(F xM yM - bn)^2 / (2 s)`. -/
theorem backwardStep_fixedPoint_decoupled_eq (F fx fy : ℝ → ℝ → ℝ)
    (XPrev YPrev dXPrev dYPrev dXTot dYTot bn : ℝ) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (ξx ξy dXStar dYStar : ℝ)
    (hf : fx (XPrev + dXStar / 2) (YPrev + dYStar / 2) ^ 2 +
      fy (XPrev + dXStar / 2) (YPrev + dYStar / 2) ^ 2 ≠ 0)
    (hfix : backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy
      (dXStar, dYStar) = (dXStar, dYStar)) :
    let xM := XPrev + dXStar / 2; let yM := YPrev + dYStar / 2
    let s1 := backwardStageOneParams dXPrev dYPrev dXStar dYStar (F xM yM) (fx xM yM) (fy xM yM)
      bn σ s
    let s2 := backwardStageTwoParams s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 dXTot dYTot σ
    Real.exp (-(ξx ^ 2 + ξy ^ 2) / 2) =
        Real.exp (-(dXStar - 2 * s1.1) ^ 2 / (8 * s1.2.1) - (dXStar - dXTot) ^ 2 / (2 * σ) -
          (dYStar - 2 * s1.2.2.1) ^ 2 / (8 * s1.2.2.2.1) - (dYStar - dYTot) ^ 2 / (2 * σ)) *
          Real.exp (s2.2.2.2.2.1 + s2.2.2.2.2.2) ∧
      Real.exp (-(ξx ^ 2 + ξy ^ 2) / 2) =
        Real.exp (-(dXStar - s2.1) ^ 2 / (2 * s2.2.1) -
          (dYStar - s2.2.2.1) ^ 2 / (2 * s2.2.2.2.1)) ∧
      (backwardLinearizedObs F fx fy XPrev YPrev dXStar dYStar dXStar dYStar - bn) ^ 2 / (2 * s) =
        (F xM yM - bn) ^ 2 / (2 * s) := by
  dsimp only
  set xM := XPrev + dXStar / 2; set yM := YPrev + dYStar / 2
  set s1 := backwardStageOneParams dXPrev dYPrev dXStar dYStar (F xM yM) (fx xM yM) (fy xM yM)
    bn σ s
  set s2 := backwardStageTwoParams s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 dXTot dYTot σ
  obtain ⟨hvx1, hvy1⟩ := backwardStageOne_variances_pos dXPrev dYPrev dXStar dYStar
    (F xM yM) (fx xM yM) (fy xM yM) bn hσ hs hf
  have hplane := backwardStageTwo_plane_exponent_eq s1.1 s1.2.2.1 hvx1 hvy1 dXTot dYTot hσ ξx ξy
  have hstep : backwardNewTotalStep s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 ξx ξy = (dXStar, dYStar) :=
    hfix
  dsimp only at hplane; rw [hstep] at hplane; dsimp only at hplane
  have hvxNew : 0 < s2.2.1 := gaussianFusionVar_pos (by positivity) hσ
  have hvyNew : 0 < s2.2.2.2.1 := gaussianFusionVar_pos (by positivity) hσ
  have href_x := backwardStageTwo_reference_exponent_eq s2.1 hvxNew ξx
  have href_y := backwardStageTwo_reference_exponent_eq s2.2.2.1 hvyNew ξy
  have hxStar : s2.1 + Real.sqrt s2.2.1 * ξx = dXStar := congrArg Prod.fst hstep
  have hyStar : s2.2.2.1 + Real.sqrt s2.2.2.2.1 * ξy = dYStar := congrArg Prod.snd hstep
  rw [hxStar] at href_x; rw [hyStar] at href_y
  have hres := backwardStep_fixedPoint_nonlinear_residual F fx fy XPrev YPrev dXPrev dYPrev
    dXTot dYTot bn σ s ξx ξy dXStar dYStar hfix
  dsimp only at hres; rw [hfix] at hres
  refine ⟨?_, ?_, hres.2⟩
  · rw [← Real.exp_add]; congr 1; simp only [neg_div] at hplane ⊢; linarith
  · congr 1; simp only [neg_div] at href_x href_y ⊢; linarith

/-! ### Benchmark instantiation: ship azimuth tracking -/

/-- Scalar ship azimuth observation $F(x, y) = \arctan(y / x)$ matching `shipAzimuthDiffusion`. -/
noncomputable def shipAzimuthScalarObs (x y : ℝ) : ℝ := Real.arctan (y / x)

/-- Definitional unfolding of `shipAzimuthScalarObs`. -/
lemma shipAzimuthScalarObs_def (x y : ℝ) : shipAzimuthScalarObs x y = Real.arctan (y / x) := rfl

/-- Evaluation of `shipAzimuthScalarObs`. -/
@[simp, grind =] lemma shipAzimuthScalarObs_apply (x y : ℝ) :
    shipAzimuthScalarObs x y = Real.arctan (y / x) := rfl

/-- Agreement between `shipAzimuthDiffusion.obsMap` and `shipAzimuthScalarObs`. -/
theorem shipAzimuthScalarObs_eq_shipAzimuthDiffusion (x y : ℝ) :
    shipAzimuthDiffusion.obsMap !₂[x, y] 0 = shipAzimuthScalarObs x y := rfl

/-- Exact partial derivative $\frac{\partial}{\partial x}\arctan(y / x) = -\frac{y}{x^2 + y^2}$
for $x \ne 0$. -/
theorem hasDerivAt_shipAzimuthScalarObs_fst {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (fun t ↦ shipAzimuthScalarObs t y) (-y / (x ^ 2 + y ^ 2)) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ y / t) ((0 * x - y * 1) / x ^ 2) x :=
    (hasDerivAt_const x y).div (hasDerivAt_id x) hx
  have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  exact ((Real.hasDerivAt_arctan (y / x)).comp x hdiv).congr_deriv (by field_simp; ring)

/-- Exact partial derivative $\frac{\partial}{\partial y}\arctan(y / x) = \frac{x}{x^2 + y^2}$
for $x \ne 0$. -/
theorem hasDerivAt_shipAzimuthScalarObs_snd {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (fun t ↦ shipAzimuthScalarObs x t) (x / (x ^ 2 + y ^ 2)) y := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / x) (1 / x) y := (hasDerivAt_id y).div_const x
  have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  exact ((Real.hasDerivAt_arctan (y / x)).comp y hdiv).congr_deriv (by field_simp)

/-- Non-vanishing gradient squared norm $f_x^2 + f_y^2 \ne 0$ for $x \ne 0$. -/
theorem shipAzimuthGradSq_ne_zero {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (-y / (x ^ 2 + y ^ 2)) ^ 2 + (x / (x ^ 2 + y ^ 2)) ^ 2 ≠ 0 := by
  have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have heq : (-y / (x ^ 2 + y ^ 2)) ^ 2 + (x / (x ^ 2 + y ^ 2)) ^ 2 = 1 / (x ^ 2 + y ^ 2) := by
    field_simp; ring
  rw [heq]; positivity

private lemma backwardIterStep_fixedPoint_of_solved_dTot (F fx fy : ℝ → ℝ → ℝ)
    (XPrev YPrev dXPrev dYPrev bn σ s : ℝ) (hσ : 0 < σ) (hs : 0 < s) (ξx ξy dXStar dYStar : ℝ)
    (hf : fx (XPrev + dXStar / 2) (YPrev + dYStar / 2) ^ 2 +
      fy (XPrev + dXStar / 2) (YPrev + dYStar / 2) ^ 2 ≠ 0) :
    let xM := XPrev + dXStar / 2; let yM := YPrev + dYStar / 2
    let s1 := backwardStageOneParams dXPrev dYPrev dXStar dYStar (F xM yM) (fx xM yM) (fy xM yM)
      bn σ s
    let vxNew := backwardStageTwoVar s1.2.1 σ; let vyNew := backwardStageTwoVar s1.2.2.2.1 σ
    let dXTot :=
      ((dXStar - Real.sqrt vxNew * ξx) * (4 * s1.2.1 + σ) - 2 * s1.1 * σ) / (4 * s1.2.1)
    let dYTot := ((dYStar - Real.sqrt vyNew * ξy) * (4 * s1.2.2.2.1 + σ) - 2 * s1.2.2.1 * σ) /
      (4 * s1.2.2.2.1)
    backwardIterStep F fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot bn σ s ξx ξy
      (dXStar, dYStar) = (dXStar, dYStar) := by
  dsimp only
  set xM := XPrev + dXStar / 2; set yM := YPrev + dYStar / 2
  set s1 := backwardStageOneParams dXPrev dYPrev dXStar dYStar (F xM yM) (fx xM yM) (fy xM yM)
    bn σ s
  set vxNew := backwardStageTwoVar s1.2.1 σ; set vyNew := backwardStageTwoVar s1.2.2.2.1 σ
  set dXTot :=
    ((dXStar - Real.sqrt vxNew * ξx) * (4 * s1.2.1 + σ) - 2 * s1.1 * σ) / (4 * s1.2.1)
  set dYTot := ((dYStar - Real.sqrt vyNew * ξy) * (4 * s1.2.2.2.1 + σ) - 2 * s1.2.2.1 * σ) /
    (4 * s1.2.2.2.1)
  obtain ⟨hvx1, hvy1⟩ := backwardStageOne_variances_pos dXPrev dYPrev dXStar dYStar
    (F xM yM) (fx xM yM) (fy xM yM) bn hσ hs hf
  have hx1_ne : s1.2.1 ≠ 0 := hvx1.ne'; have hy1_ne : s1.2.2.2.1 ≠ 0 := hvy1.ne'
  have hx_den : 4 * s1.2.1 + σ ≠ 0 := by positivity
  have hy_den : 4 * s1.2.2.2.1 + σ ≠ 0 := by positivity
  apply Prod.ext
  · change (2 * s1.1 * σ + dXTot * (4 * s1.2.1)) / (4 * s1.2.1 + σ) + Real.sqrt vxNew * ξx =
      dXStar
    dsimp only [dXTot]; field_simp; ring
  · change (2 * s1.2.2.1 * σ + dYTot * (4 * s1.2.2.2.1)) / (4 * s1.2.2.2.1 + σ) +
      Real.sqrt vyNew * ξy = dYStar
    dsimp only [dYTot]; field_simp; ring

/-- Benchmark fixed-point witness for `backwardIterStep` on `shipAzimuthScalarObs` at
`(XPrev, YPrev) = (0.01, 20)`, `(dXPrev, dYPrev) = (0.002, -0.06)`, `σ = 10⁻⁶`, `s = 25 · 10⁻⁶`,
and zero reference draw `ξ = (0, 0)`. -/
theorem exists_backwardStep_fixedPoint_shipAzimuth_zero :
    let XPrev : ℝ := 0.01; let YPrev : ℝ := 20; let dXPrev : ℝ := 0.002; let dYPrev : ℝ := -0.06
    let σ : ℝ := (10 : ℝ) ^ (-6 : ℤ); let s : ℝ := 25 * (10 : ℝ) ^ (-6 : ℤ)
    let fx : ℝ → ℝ → ℝ := fun x y ↦ -y / (x ^ 2 + y ^ 2)
    let fy : ℝ → ℝ → ℝ := fun x y ↦ x / (x ^ 2 + y ^ 2)
    ∃ bn dXTot dYTot dXStar dYStar : ℝ, 0 < XPrev + dXStar / 2 ∧
      fx (XPrev + dXStar / 2) (YPrev + dYStar / 2) ^ 2 +
        fy (XPrev + dXStar / 2) (YPrev + dYStar / 2) ^ 2 ≠ 0 ∧ dXStar ≠ 0 ∧ dYStar ≠ 0 ∧
      backwardIterStep shipAzimuthScalarObs fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot
        bn σ s 0 0 (dXStar, dYStar) = (dXStar, dYStar) := by
  dsimp only
  let fx : ℝ → ℝ → ℝ := fun x y ↦ -y / (x ^ 2 + y ^ 2)
  let fy : ℝ → ℝ → ℝ := fun x y ↦ x / (x ^ 2 + y ^ 2)
  let dXStar : ℝ := 0.004; let dYStar : ℝ := -0.12
  let xM : ℝ := 0.01 + dXStar / 2; let yM : ℝ := 20 + dYStar / 2
  let bn : ℝ := shipAzimuthScalarObs xM yM
  have hxM : 0 < xM := by norm_num [xM, dXStar]
  have hf : fx xM yM ^ 2 + fy xM yM ^ 2 ≠ 0 := shipAzimuthGradSq_ne_zero hxM.ne' yM
  exact ⟨bn, _, _, dXStar, dYStar, hxM, hf, by norm_num [dXStar], by norm_num [dYStar],
    backwardIterStep_fixedPoint_of_solved_dTot shipAzimuthScalarObs fx fy
      0.01 20 0.002 (-0.06) bn ((10 : ℝ) ^ (-6 : ℤ)) (25 * (10 : ℝ) ^ (-6 : ℤ))
      (by positivity) (by positivity) 0 0 dXStar dYStar hf⟩

/-- Non-degenerate benchmark fixed-point witness for `backwardIterStep` on `shipAzimuthScalarObs`
at `(XPrev, YPrev) = (0.01, 20)`, `(dXPrev, dYPrev) = (0.002, -0.06)`, `σ = 10⁻⁶`, `s = 25 · 10⁻⁶`
with nonzero reference draw `(ξx, ξy) = (1, -1)`, nonzero partial derivatives, and nonzero
observation mismatch `bn ≠ shipAzimuthScalarObs (XPrev + dXStar / 2) (YPrev + dYStar / 2)`. -/
theorem exists_backwardStep_fixedPoint_shipAzimuth_nonzero :
    let XPrev : ℝ := 0.01; let YPrev : ℝ := 20; let dXPrev : ℝ := 0.002; let dYPrev : ℝ := -0.06
    let σ : ℝ := (10 : ℝ) ^ (-6 : ℤ); let s : ℝ := 25 * (10 : ℝ) ^ (-6 : ℤ)
    let fx : ℝ → ℝ → ℝ := fun x y ↦ -y / (x ^ 2 + y ^ 2)
    let fy : ℝ → ℝ → ℝ := fun x y ↦ x / (x ^ 2 + y ^ 2)
    ∃ bn dXTot dYTot dXStar dYStar : ℝ, 0 < XPrev + dXStar / 2 ∧
      fx (XPrev + dXStar / 2) (YPrev + dYStar / 2) ≠ 0 ∧
      fy (XPrev + dXStar / 2) (YPrev + dYStar / 2) ≠ 0 ∧
      fx (XPrev + dXStar / 2) (YPrev + dYStar / 2) ^ 2 +
        fy (XPrev + dXStar / 2) (YPrev + dYStar / 2) ^ 2 ≠ 0 ∧
      bn ≠ shipAzimuthScalarObs (XPrev + dXStar / 2) (YPrev + dYStar / 2) ∧
      dXStar ≠ 0 ∧ dYStar ≠ 0 ∧
      backwardIterStep shipAzimuthScalarObs fx fy XPrev YPrev dXPrev dYPrev dXTot dYTot
        bn σ s 1 (-1) (dXStar, dYStar) = (dXStar, dYStar) := by
  dsimp only
  let fx : ℝ → ℝ → ℝ := fun x y ↦ -y / (x ^ 2 + y ^ 2)
  let fy : ℝ → ℝ → ℝ := fun x y ↦ x / (x ^ 2 + y ^ 2)
  let dXStar : ℝ := 0.004; let dYStar : ℝ := -0.12
  let xM : ℝ := 0.01 + dXStar / 2; let yM : ℝ := 20 + dYStar / 2
  let bn : ℝ := shipAzimuthScalarObs xM yM + 0.001
  have hxM : 0 < xM := by norm_num [xM, dXStar]
  have hf : fx xM yM ^ 2 + fy xM yM ^ 2 ≠ 0 := shipAzimuthGradSq_ne_zero hxM.ne' yM
  exact ⟨bn, _, _, dXStar, dYStar, hxM, by norm_num [fx, xM, yM, dXStar, dYStar],
    by norm_num [fy, xM, yM, dXStar, dYStar], hf, by norm_num [bn], by norm_num [dXStar],
    by norm_num [dYStar], backwardIterStep_fixedPoint_of_solved_dTot shipAzimuthScalarObs fx fy
      0.01 20 0.002 (-0.06) bn ((10 : ℝ) ^ (-6 : ℤ)) (25 * (10 : ℝ) ^ (-6 : ℤ))
      (by positivity) (by positivity) 1 (-1) dXStar dYStar hf⟩

/-- Non-degenerate 2-particle resampling witness: for distinct particle phases $\phi = (0, 1)$,
$0 < \tilde{w}_1 < \tilde{w}_0$ and $\mathrm{ESS}(\tilde{w}) < 2$. -/
theorem shipAzimuth_resampling_witness :
    let φ : Fin 2 → ℝ := ![0, 1]
    0 < normalizedPhaseWeights φ 1 ∧ normalizedPhaseWeights φ 1 < normalizedPhaseWeights φ 0 ∧
      ProbabilityTheory.effectiveSampleSize (normalizedPhaseWeights φ) < 2 := by
  intro φ; have hZ : 0 < phasePartition φ := phasePartition_pos (by omega) φ
  have hw_lt : normalizedPhaseWeights φ 1 < normalizedPhaseWeights φ 0 :=
    div_lt_div_of_pos_right (by simp [φ]) hZ
  have hsum : normalizedPhaseWeights φ 0 + normalizedPhaseWeights φ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_normalizedPhaseWeights_eq_one (by omega : 0 < 2) φ
  have hsq_gt :
      (1 / 2 : ℝ) < normalizedPhaseWeights φ 0 ^ 2 + normalizedPhaseWeights φ 1 ^ 2 := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hw_lt.ne'); nlinarith
  refine ⟨normalizedPhaseWeights_pos φ 1, hw_lt, ?_⟩
  rw [ProbabilityTheory.effectiveSampleSize_apply, Fin.sum_univ_two]
  exact (inv_lt_iff_one_lt_mul₀ (by linarith)).mpr (by linarith)

end Papers.arxiv_0905_2181
