module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmar Diederichs, Anatoli Juditsky,
   Vladimir Spokoiny, Christof Schuette, "Sparse NonGaussian Component Analysis",
   arXiv:0904.0430 (v1), https://arxiv.org/abs/0904.0430. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Papers.arxiv_0904_0430.TargetSubspace
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# SNGCA Algorithms, Convex-Projection SOCP, MVEE Update, and Normality Tests

This module formalizes the algorithmic components of Sparse Non-Gaussian Component Analysis (SNGCA)
(`arXiv:0904.0430v1`) under standard Lean axioms: componentwise empirical pre-normalization, the
second-order cone programming (SOCP) reformulation of the `ℓ₁`-constrained convex projection
problem using `ProperCone.secondOrderCone` and Mathlib's `PosPart.posPart` (`c⁺`) /
`NegPart.negPart` (`c⁻`), Nesterov's rank-one update for the minimum-volume enclosing ellipsoid
(MVEE), the three one-dimensional normality test statistics used for dimension reduction
(D'Agostino–Pearson built on `ProbabilityTheory.sampleSkewness` / `sampleCentralMoment` /
`sampleExcessKurtosis`, Stephens-modified Anderson–Darling, and Royston/Shapiro–Wilk built on
`TauCeti.orderStatistic`), the principal-angle subspace stopping criterion, and the structural
adaptation scheme.

## Main declarations

* `Papers.«arxiv-0904.0430».componentwiseNormalize` — coordinatewise inverse-standard-deviation
  scaling `Y_i = diag(σ⁻¹) X_i` (`componentwiseNormalize_eq_diagonal_toEuclideanLin`,
  `componentwiseNormalize_second_moment_eq_one`).
* `Papers.«arxiv-0904.0430».IsSOCPFeasible`,
  `Papers.«arxiv-0904.0430».isSOCPFeasible_posPart_negPart`, and
  `Papers.«arxiv-0904.0430».exists_socp_minimizer` — second-order cone split formulation on
  `ProperCone.secondOrderCone` using `c⁺` and `c⁻` and exact primal equivalence with
  `feasibleCoeffSet`.
* `Papers.«arxiv-0904.0430».mveeMaxQuad`, `Papers.«arxiv-0904.0430».mveeStepMatrix`, and
  `Papers.«arxiv-0904.0430».mveeStepDelta` — Nesterov MVEE rank-one update, quadratic identity
  (`inner_mveeStepMatrix_self_eq_mveeStepDelta`), positive-definiteness preservation
  (`posDef_mveeStepMatrix`), and step-sign disproof (`not_posDef_mveeStepMatrix_of_alg2_step`).
* `Papers.«arxiv-0904.0430».empiricalKurtosis`, `Papers.«arxiv-0904.0430».dagostinoPearsonStat`,
  `Papers.«arxiv-0904.0430».andersonDarlingStat`,
  `Papers.«arxiv-0904.0430».andersonDarlingNormalityStat`, `Papers.«arxiv-0904.0430».shapiroWilkB`,
  `Papers.«arxiv-0904.0430».shapiroWilkRatio`, and `Papers.«arxiv-0904.0430».shapiroWilkStat` —
  D'Agostino–Pearson, Stephens-modified Anderson–Darling, and Royston/Shapiro–Wilk normality
  statistics built on `ProbabilityTheory.sampleSkewness`, `sampleExcessKurtosis`,
  `TauCeti.orderStatistic`, and `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`.
* `Papers.«arxiv-0904.0430».subspaceCosMax`, `Papers.«arxiv-0904.0430».meetsStoppingCriterion`,
  `Papers.«arxiv-0904.0430».adaptationCount`, and `Papers.«arxiv-0904.0430».adaptedDirection` —
  principal-angle cosine similarity, stopping rule, and structural adaptation.

## Source correspondence

* `arXiv:0904.0430v1`, §3.1 & Appendix C, Algorithm 5: `componentwiseNormalize`,
  `sum_componentwiseNormalize_sub_sampleMeanVec`, `componentwiseNormalize_second_moment_eq_one`.
* `arXiv:0904.0430v1`, §3.2 & Appendix C, Algorithms 1 & 5 (Eq. (2.8)): `IsSOCPFeasible`,
  `half_norm_le_iff_mem_secondOrderCone`, `isSOCPFeasible_posPart_negPart`, `exists_socp_minimizer`.
* `arXiv:0904.0430v1`, §3.3 & Appendix C, Algorithm 2: `mveeMaxQuad`, `mveeStepMatrix`,
  `mveeStepDelta`, `posDef_mveeStepMatrix`, `not_posDef_mveeStepMatrix_of_alg2_step`.
* `arXiv:0904.0430v1`, §3.4, Appendix A, & Appendix C, Algorithm 3: `projectedSample`,
  `dimensionReductionSubspace`, `empiricalKurtosis`, `dagostinoPearsonStat`,
  `andersonDarlingStat`, `andersonDarlingNormalityStat`, `shapiroWilkWeights`, `shapiroWilkB`,
  `shapiroWilkRatio`, `shapiroWilkStat`.
* `arXiv:0904.0430v1`, §3.5–3.6 & Appendix C, Algorithm 4: `subspaceCosSet`, `subspaceCosMax`,
  `meetsStoppingCriterion`, `adaptationCount`, `adaptedDirection`, `normalizeDirection`.

## Formalization notes

* Appendix C, Algorithm 5 (line 1957): the `ℓ₁` split constraint for Eq. (2.8) (`‖c‖₁ ≤ 1`) is
  printed with a minus sign `∑_{l=1}^L (c_l⁺ - c_l⁻) ≤ 1` instead of `∑_{l=1}^L (c_l⁺ + c_l⁻) ≤ 1`
  (`minus_split_not_mem_feasibleCoeffSet`).
* Appendix C, Algorithm 2 (lines 1841–1843): `ν_i = δ_i^{k*} d⁻¹` and
  `t_i = ν_i (δ_i^{k*} d⁻¹ - 1)⁻¹` force `t_i > 1` whenever `δ_i^{k*} > d`, breaking positive
  definiteness of `mveeStepMatrix` for all `d ≥ 2` (`not_posDef_mveeStepMatrix_of_alg2_step`).
-/

public section

noncomputable section

open Real InnerProductSpace
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_0904_0430

/-! ### 1. Componentwise Pre-Normalization -/

/-- Componentwise pre-normalization `Y = diag(σ⁻¹) X` scaling coordinate `j` of `x` by `(σ j)⁻¹`. -/
def componentwiseNormalize {d : ℕ} (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (σ j)⁻¹ * x j)

theorem componentwiseNormalize_def {d : ℕ} (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    componentwiseNormalize σ x = WithLp.toLp 2 (fun j ↦ (σ j)⁻¹ * x j) := (rfl)

@[simp, grind =]
theorem componentwiseNormalize_apply {d : ℕ} (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : componentwiseNormalize σ x j = (σ j)⁻¹ * x j := (rfl)

/-- Matrix representation `componentwiseNormalize σ x = diag(σ⁻¹) x` via `toEuclideanLin`. -/
theorem componentwiseNormalize_eq_diagonal_toEuclideanLin {d : ℕ} (σ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    componentwiseNormalize σ x = (Matrix.diagonal fun j ↦ (σ j)⁻¹).toEuclideanLin x := by
  ext j
  change (σ j)⁻¹ * x j = ((Matrix.diagonal fun k ↦ (σ k)⁻¹).toEuclideanLin x).ofLp j
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

@[simp, grind =]
theorem componentwiseNormalize_zero {d : ℕ} (σ : Fin d → ℝ) :
    componentwiseNormalize σ 0 = 0 := by ext j; simp [componentwiseNormalize_apply]

theorem componentwiseNormalize_add {d : ℕ} (σ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    componentwiseNormalize σ (x + y) =
      componentwiseNormalize σ x + componentwiseNormalize σ y := by
  ext j; simp only [componentwiseNormalize_apply, PiLp.add_apply]; ring

theorem componentwiseNormalize_sub {d : ℕ} (σ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    componentwiseNormalize σ (x - y) =
      componentwiseNormalize σ x - componentwiseNormalize σ y := by
  ext j; simp only [componentwiseNormalize_apply, PiLp.sub_apply]; ring

theorem componentwiseNormalize_smul {d : ℕ} (σ : Fin d → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    componentwiseNormalize σ (c • x) = c • componentwiseNormalize σ x := by
  ext j; simp only [componentwiseNormalize_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Empirical vector sample mean `μ̂ = N⁻¹ ∑ i, X_i`. -/
def sampleMeanVec {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, X i

theorem sampleMeanVec_def {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleMeanVec X = (N : ℝ)⁻¹ • ∑ i : Fin N, X i := (rfl)

/-- Recentered and componentwise pre-normalized data has zero empirical mean. -/
theorem sum_componentwiseNormalize_sub_sampleMeanVec {d N : ℕ} (hN : 1 ≤ N)
    (σ : Fin d → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (N : ℝ)⁻¹ • (∑ i : Fin N, componentwiseNormalize σ (X i - sampleMeanVec X)) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j
  change (N : ℝ)⁻¹ * (∑ i : Fin N, componentwiseNormalize σ (X i - sampleMeanVec X)).ofLp j = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin N, (componentwiseNormalize σ (X i - sampleMeanVec X)).ofLp j =
      (σ j)⁻¹ * (X i j - (N : ℝ)⁻¹ * ∑ k : Fin N, X k j) := fun i ↦ by
    change (σ j)⁻¹ * (X i - sampleMeanVec X) j = _
    rw [PiLp.sub_apply, sampleMeanVec_def, PiLp.smul_apply, smul_eq_mul]; congr 3
    change (∑ k : Fin N, X k).ofLp j = ∑ k : Fin N, (X k).ofLp j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]; ring

/-- Unit empirical second moment of componentwise normalized coordinates: if coordinate `j` has
empirical variance `(σ j)²` with `0 < σ j`, then the normalized coordinate has empirical second
moment `1`. -/
theorem componentwiseNormalize_second_moment_eq_one {d N : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    {σ : Fin d → ℝ} {j : Fin d} (hσ : 0 < σ j)
    (hvar : (N : ℝ)⁻¹ * (∑ i : Fin N, (X i j - μ j) ^ 2) = (σ j) ^ 2) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, (componentwiseNormalize σ (X i - μ) j) ^ 2) = 1 := by
  have hterm : ∀ i : Fin N,
      (componentwiseNormalize σ (X i - μ) j) ^ 2 = (σ j)⁻¹ ^ 2 * (X i j - μ j) ^ 2 := fun i ↦ by
    simp only [componentwiseNormalize_apply, PiLp.sub_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  calc (N : ℝ)⁻¹ * ((σ j)⁻¹ ^ 2 * ∑ i : Fin N, (X i j - μ j) ^ 2)
      = (σ j)⁻¹ ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, (X i j - μ j) ^ 2) := by ring
    _ = (σ j)⁻¹ ^ 2 * (σ j) ^ 2 := by rw [hvar]
    _ = 1 := by field_simp [hσ.ne']

/-! ### 2. Second-Order Cone Reformulation of Convex Projection -/

/-- Bridge between the half-norm epigraph inequality `(1/2) ‖z‖ ≤ q` and membership in the
canonical second-order cone `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem half_norm_le_iff_mem_secondOrderCone {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} {q : ℝ} :
    (1 / 2 : ℝ) * ‖z‖ ≤ q ↔
      WithLp.toLp 2 (q, (1 / 2 : ℝ) • z) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) := by
  rw [ProperCone.mem_secondOrderCone_iff]
  change (1 / 2 : ℝ) * ‖z‖ ≤ q ↔ ‖(1 / 2 : ℝ) • z‖ ≤ q
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Feasibility predicate for the second-order cone programming (SOCP) split formulation of the
`ℓ₁`-constrained convex projection problem:
`WithLp.toLp 2 (q, (1/2) • z) ∈ ProperCone.secondOrderCone` (i.e. `(1/2) ‖z‖ ≤ q`),
`β̂(c⁺ - c⁻) - z = ξ`, `γ̂(c⁺ - c⁻) = 0`, `∑_l (c⁺_l + c⁻_l) ≤ 1`, and `0 ≤ c⁺_l, c⁻_l` for all `l`.
-/
def IsSOCPFeasible {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (c_pos c_neg : Fin L → ℝ) (z : EuclideanSpace ℝ (Fin d)) (q : ℝ) : Prop :=
  WithLp.toLp 2 (q, (1 / 2 : ℝ) • z) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) ∧
    empiricalBeta X h (c_pos - c_neg) - z = ξ ∧ empiricalGamma X h (c_pos - c_neg) = 0 ∧
    (∑ l : Fin L, (c_pos l + c_neg l)) ≤ 1 ∧ ∀ l : Fin L, 0 ≤ c_pos l ∧ 0 ≤ c_neg l

theorem isSOCPFeasible_def {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (c_pos c_neg : Fin L → ℝ) (z : EuclideanSpace ℝ (Fin d)) (q : ℝ) :
    IsSOCPFeasible X h ξ c_pos c_neg z q =
      (WithLp.toLp 2 (q, (1 / 2 : ℝ) • z) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) ∧
        empiricalBeta X h (c_pos - c_neg) - z = ξ ∧
        empiricalGamma X h (c_pos - c_neg) = 0 ∧ (∑ l : Fin L, (c_pos l + c_neg l)) ≤ 1 ∧
        ∀ l : Fin L, 0 ≤ c_pos l ∧ 0 ≤ c_neg l) := (rfl)

@[simp, grind =]
theorem isSOCPFeasible_iff {d N L : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ} {ξ z : EuclideanSpace ℝ (Fin d)}
    {c_pos c_neg : Fin L → ℝ} {q : ℝ} :
    IsSOCPFeasible X h ξ c_pos c_neg z q ↔
      (1 / 2 : ℝ) * ‖z‖ ≤ q ∧ empiricalBeta X h (c_pos - c_neg) - z = ξ ∧
        empiricalGamma X h (c_pos - c_neg) = 0 ∧ (∑ l : Fin L, (c_pos l + c_neg l)) ≤ 1 ∧
        ∀ l : Fin L, 0 ≤ c_pos l ∧ 0 ≤ c_neg l := by
  rw [isSOCPFeasible_def, half_norm_le_iff_mem_secondOrderCone]

theorem IsSOCPFeasible.nonneg_q {d N L : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ} {ξ z : EuclideanSpace ℝ (Fin d)}
    {c_pos c_neg : Fin L → ℝ} {q : ℝ} (hfeas : IsSOCPFeasible X h ξ c_pos c_neg z q) : 0 ≤ q :=
  ProperCone.fst_nonneg_of_mem_secondOrderCone hfeas.1

/-- **Forward primal-to-SOCP equivalence**: every `c ∈ feasibleCoeffSet X h` induces an SOCP
feasible point `(c⁺, c⁻, β̂(c) - ξ, (1/2) ‖ξ - β̂(c)‖)` using Mathlib's `PosPart.posPart` (`c⁺`) and
`NegPart.negPart` (`c⁻`), attaining objective `(1/2) ‖ξ - β̂(c)‖`. -/
theorem isSOCPFeasible_posPart_negPart {d N L : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin d)) {c : Fin L → ℝ} (hc : c ∈ feasibleCoeffSet X h) :
    IsSOCPFeasible X h ξ c⁺ c⁻
      (empiricalBeta X h c - ξ) ((1 / 2 : ℝ) * ‖ξ - empiricalBeta X h c‖) := by
  rw [mem_feasibleCoeffSet_iff] at hc; rw [isSOCPFeasible_iff]
  refine ⟨by rw [norm_sub_rev], ?_, ?_, ?_, fun l ↦ ⟨posPart_nonneg c l, negPart_nonneg c l⟩⟩
  · rw [posPart_sub_negPart]; abel
  · rw [posPart_sub_negPart]; exact hc.2
  · have hmod : ∀ l : Fin L, c⁺ l + c⁻ l = |c l| := fun l ↦ congr_fun (posPart_add_negPart c) l
    simp_rw [hmod]; exact hc.1

/-- **Converse SOCP-to-primal feasibility**: for any `(c_pos, c_neg, z, q)` satisfying
`IsSOCPFeasible X h ξ c_pos c_neg z q`, the difference `c_pos - c_neg` belongs to
`feasibleCoeffSet X h`. -/
theorem IsSOCPFeasible.sub_mem_feasibleCoeffSet {d N L : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ z : EuclideanSpace ℝ (Fin d)} {c_pos c_neg : Fin L → ℝ} {q : ℝ}
    (hfeas : IsSOCPFeasible X h ξ c_pos c_neg z q) : c_pos - c_neg ∈ feasibleCoeffSet X h := by
  rcases hfeas with ⟨_, _, hγ, hsum, hnn⟩
  rw [mem_feasibleCoeffSet_iff]
  refine ⟨(Finset.sum_le_sum fun l _ ↦ ?_).trans hsum, hγ⟩
  simpa only [Pi.sub_apply, abs_of_nonneg (hnn l).1, abs_of_nonneg (hnn l).2] using
    abs_sub (c_pos l) (c_neg l)

/-- **Converse SOCP objective bound**: for any `(c_pos, c_neg, z, q)` satisfying
`IsSOCPFeasible X h ξ c_pos c_neg z q`, `(1/2) ‖ξ - β̂(c_pos - c_neg)‖ ≤ q`. -/
theorem IsSOCPFeasible.half_norm_sub_le {d N L : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ z : EuclideanSpace ℝ (Fin d)} {c_pos c_neg : Fin L → ℝ} {q : ℝ}
    (hfeas : IsSOCPFeasible X h ξ c_pos c_neg z q) :
    (1 / 2 : ℝ) * ‖ξ - empiricalBeta X h (c_pos - c_neg)‖ ≤ q := by
  rcases isSOCPFeasible_iff.mp hfeas with ⟨hq, hz, _, _, _⟩
  rwa [show ξ - empiricalBeta X h (c_pos - c_neg) = -z by rw [← hz]; abel, norm_neg]

/-- **Existence and exactness of an SOCP optimal solution**: there exists an SOCP-feasible tuple
`(c_pos, c_neg, z, q)` attaining the global minimum of `q` over all SOCP-feasible tuples, and
`c_pos - c_neg` simultaneously minimizes `c ↦ ‖ξ - β̂(c)‖` over `feasibleCoeffSet X h`. -/
theorem exists_socp_minimizer {d N L : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ (c_pos c_neg : Fin L → ℝ) (z : EuclideanSpace ℝ (Fin d)) (q : ℝ),
      IsSOCPFeasible X h ξ c_pos c_neg z q ∧ c_pos - c_neg ∈ feasibleCoeffSet X h ∧
      IsMinOn (fun c ↦ ‖ξ - empiricalBeta X h c‖) (feasibleCoeffSet X h) (c_pos - c_neg) ∧
      q = (1 / 2 : ℝ) * ‖ξ - empiricalBeta X h (c_pos - c_neg)‖ ∧
      ∀ c_pos' c_neg' z' q', IsSOCPFeasible X h ξ c_pos' c_neg' z' q' → q ≤ q' := by
  obtain ⟨c_hat, hc_mem, hc_min⟩ := exists_isMinOn_convexProjection X h ξ
  refine ⟨c_hat⁺, c_hat⁻, empiricalBeta X h c_hat - ξ,
    (1 / 2 : ℝ) * ‖ξ - empiricalBeta X h c_hat‖, isSOCPFeasible_posPart_negPart ξ hc_mem,
    by rwa [posPart_sub_negPart], by rwa [posPart_sub_negPart], by rw [posPart_sub_negPart], ?_⟩
  intro c_pos' c_neg' z' q' hfeas'
  exact (mul_le_mul_of_nonneg_left (hc_min hfeas'.sub_mem_feasibleCoeffSet)
    (by positivity)).trans hfeas'.half_norm_sub_le

/-- Concrete witness demonstrating that replacing `∑_l (c⁺_l + c⁻_l) ≤ 1` by `∑_l (c⁺_l - c⁻_l) ≤ 1`
allows nonnegative vectors `(c⁺, c⁻) = (0, 2)` satisfying `∑_l (c⁺_l - c⁻_l) = -2 ≤ 1` whose
difference `c⁺ - c⁻` violates `‖c⁺ - c⁻‖₁ ≤ 1` and thus lies outside `feasibleCoeffSet`. -/
theorem minus_split_not_mem_feasibleCoeffSet {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    let c_pos : Fin 1 → ℝ := fun _ ↦ 0
    let c_neg : Fin 1 → ℝ := fun _ ↦ 2
    (∀ l, 0 ≤ c_pos l ∧ 0 ≤ c_neg l) ∧ (∑ l : Fin 1, (c_pos l - c_neg l)) ≤ 1 ∧
      c_pos - c_neg ∉ feasibleCoeffSet X (fun _ _ ↦ 0) := by
  refine ⟨fun _ ↦ ⟨le_rfl, by norm_num⟩, by norm_num, fun hmem ↦ ?_⟩
  have h1 := (mem_feasibleCoeffSet_iff.mp hmem).1
  simp only [Fin.sum_univ_one, Pi.sub_apply, zero_sub, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith

/-! ### 3. Nesterov MVEE Rank-One Ellipsoid Update -/

/-- Maximum quadratic form value `δ_i^{k*} = max_{1 ≤ j ≤ J} ⟪β̂_j, B β̂_j⟫` over a nonempty
collection of candidate vectors `β_hat : Fin J → EuclideanSpace ℝ (Fin d)`. -/
def mveeMaxQuad {d J : ℕ} [Nonempty (Fin J)] (B : Matrix (Fin d) (Fin d) ℝ)
    (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪β_hat j, B.toEuclideanLin (β_hat j)⟫)

theorem mveeMaxQuad_def {d J : ℕ} [Nonempty (Fin J)] (B : Matrix (Fin d) (Fin d) ℝ)
    (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) :
    mveeMaxQuad B β_hat =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪β_hat j, B.toEuclideanLin (β_hat j)⟫) :=
  (rfl)

theorem le_mveeMaxQuad {d J : ℕ} [Nonempty (Fin J)] (B : Matrix (Fin d) (Fin d) ℝ)
    (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) (j : Fin J) :
    ⟪β_hat j, B.toEuclideanLin (β_hat j)⟫ ≤ mveeMaxQuad B β_hat :=
  Finset.le_sup' (fun k ↦ ⟪β_hat k, B.toEuclideanLin (β_hat k)⟫) (Finset.mem_univ j)

theorem exists_eq_mveeMaxQuad {d J : ℕ} [Nonempty (Fin J)] (B : Matrix (Fin d) (Fin d) ℝ)
    (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) :
    ∃ k_star : Fin J, ⟪β_hat k_star, B.toEuclideanLin (β_hat k_star)⟫ = mveeMaxQuad B β_hat := by
  obtain ⟨k_star, _, hk⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ⟪β_hat j, B.toEuclideanLin (β_hat j)⟫)
  exact ⟨k_star, hk.symm⟩

/-- Nesterov rank-one MVEE precision-matrix update
`B_{i+1} = (1 - t)⁻¹ (B - t (1 + ν)⁻¹ (B β_star)(B β_star)ᵀ)`. -/
def mveeStepMatrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (β_star : EuclideanSpace ℝ (Fin d)) (t ν : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - t)⁻¹ •
    (B - (t * (1 + ν)⁻¹) •
      Matrix.of (fun r s ↦ (B.toEuclideanLin β_star) r * (B.toEuclideanLin β_star) s))

theorem mveeStepMatrix_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (β_star : EuclideanSpace ℝ (Fin d)) (t ν : ℝ) :
    mveeStepMatrix B β_star t ν =
      (1 - t)⁻¹ • (B - (t * (1 + ν)⁻¹) •
        Matrix.of (fun r s ↦ (B.toEuclideanLin β_star) r * (B.toEuclideanLin β_star) s)) := (rfl)

/-- Scalar update `δ_{i+1}^{k*} = (1 - t)⁻¹ (δ - t (1 + ν)⁻¹ δ²)` for the extreme quadratic value
along `β_star`. -/
def mveeStepDelta (δ t ν : ℝ) : ℝ :=
  (1 - t)⁻¹ * (δ - t * (1 + ν)⁻¹ * δ ^ 2)

theorem mveeStepDelta_def (δ t ν : ℝ) :
    mveeStepDelta δ t ν = (1 - t)⁻¹ * (δ - t * (1 + ν)⁻¹ * δ ^ 2) := (rfl)

@[simp, grind =]
theorem mveeStepDelta_apply (δ t ν : ℝ) :
    mveeStepDelta δ t ν = (1 - t)⁻¹ * (δ - t * (1 + ν)⁻¹ * δ ^ 2) := (rfl)

/-- Symmetry preservation of `mveeStepMatrix`: if `B` is symmetric, then so is
`mveeStepMatrix B β_star t ν`. -/
theorem isSymm_mveeStepMatrix {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (β_star : EuclideanSpace ℝ (Fin d)) (t ν : ℝ) :
    (mveeStepMatrix B β_star t ν).IsSymm := by
  ext r s
  simp only [mveeStepMatrix_def, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, smul_eq_mul, hB.apply r s]
  ring

/-- Action of the outer-product matrix `x xᵀ` on `EuclideanSpace ℝ (Fin d)`:
`(x xᵀ) y = ⟪x, y⟫ • x`. -/
private theorem toEuclideanLin_outer_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (Matrix.of (fun r s ↦ x r * x s)).toEuclideanLin y = ⟪x, y⟫ • x := by
  ext r
  change ((Matrix.of (fun i j ↦ x i * x j)).toEuclideanLin y).ofLp r = ⟪x, y⟫ * x r
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  simp only [Matrix.of_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- General quadratic-form update identity for `mveeStepMatrix` evaluated at any vector `y`:
`⟪y, B_{i+1} y⟫ = (1 - t)⁻¹ (⟪y, B y⟫ - t (1 + ν)⁻¹ ⟪y, B β_star⟫²)`. -/
theorem inner_mveeStepMatrix_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (β_star y : EuclideanSpace ℝ (Fin d)) (t ν : ℝ) :
    ⟪y, (mveeStepMatrix B β_star t ν).toEuclideanLin y⟫ =
      (1 - t)⁻¹ * (⟪y, B.toEuclideanLin y⟫ -
        t * (1 + ν)⁻¹ * ⟪y, B.toEuclideanLin β_star⟫ ^ 2) := by
  rw [mveeStepMatrix_def, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, toEuclideanLin_outer_apply, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (B.toEuclideanLin β_star) y, sq]

/-- **Extreme quadratic update identity**: if `δ = ⟪β_star, B β_star⟫`, then evaluating the
updated matrix `mveeStepMatrix B β_star t ν` at `β_star` yields `mveeStepDelta δ t ν`. -/
theorem inner_mveeStepMatrix_self_eq_mveeStepDelta {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (β_star : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (t ν : ℝ)
    (hδ : δ = ⟪β_star, B.toEuclideanLin β_star⟫) :
    ⟪β_star, (mveeStepMatrix B β_star t ν).toEuclideanLin β_star⟫ = mveeStepDelta δ t ν := by
  rw [inner_mveeStepMatrix_eq, ← hδ, mveeStepDelta_def]

/-- Bridge between Euclidean inner products of `M.toEuclideanLin` and matrix `dotProduct` /
`mulVec` over `ℝ`. -/
private theorem inner_toEuclideanLin_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp :=
  Matrix.inner_toEuclideanCLM M x y

/-- **Positive-definiteness preservation of Nesterov's MVEE rank-one update**: if `B` is positive
definite, `0 ≤ t < 1`, `-1 < ν`, and `(t * (1 + ν)⁻¹) * ⟪β_star, B β_star⟫ < 1`, then
`mveeStepMatrix B β_star t ν` is positive definite. -/
theorem posDef_mveeStepMatrix {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (β_star : EuclideanSpace ℝ (Fin d)) {t ν : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hν : -1 < ν)
    (hstep : (t * (1 + ν)⁻¹) * ⟪β_star, B.toEuclideanLin β_star⟫ < 1) :
    (mveeStepMatrix B β_star t ν).PosDef := by
  have hsymm : (mveeStepMatrix B β_star t ν).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_mveeStepMatrix hB.isHermitian.isSymm β_star t ν)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hy_pos : 0 < ⟪y, B.toEuclideanLin y⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa [y] using hB.dotProduct_mulVec_pos hv
  have hcs : ⟪y, B.toEuclideanLin β_star⟫ ^ 2 ≤
      ⟪y, B.toEuclideanLin y⟫ * ⟪β_star, B.toEuclideanLin β_star⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      inner_toEuclideanLin_eq_dotProduct, sq]
    simpa [y] using hB.star_dotProduct_mulVec_mul_le v β_star.ofLp
  have hc_nonneg : 0 ≤ t * (1 + ν)⁻¹ := mul_nonneg ht0 (inv_nonneg.mpr (by linarith))
  have hlt : t * (1 + ν)⁻¹ * ⟪y, B.toEuclideanLin β_star⟫ ^ 2 < ⟪y, B.toEuclideanLin y⟫ := by
    calc t * (1 + ν)⁻¹ * ⟪y, B.toEuclideanLin β_star⟫ ^ 2
        ≤ t * (1 + ν)⁻¹ * (⟪y, B.toEuclideanLin y⟫ * ⟪β_star, B.toEuclideanLin β_star⟫) :=
          mul_le_mul_of_nonneg_left hcs hc_nonneg
      _ = ((t * (1 + ν)⁻¹) * ⟪β_star, B.toEuclideanLin β_star⟫) * ⟪y, B.toEuclideanLin y⟫ := by
          ring
      _ < 1 * ⟪y, B.toEuclideanLin y⟫ := mul_lt_mul_of_pos_right hstep hy_pos
      _ = ⟪y, B.toEuclideanLin y⟫ := one_mul _
  have hquad : star v ⬝ᵥ (mveeStepMatrix B β_star t ν) *ᵥ v =
      ⟪y, (mveeStepMatrix B β_star t ν).toEuclideanLin y⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]; simp [y]
  rw [hquad, inner_mveeStepMatrix_eq]
  exact mul_pos (inv_pos.mpr (by linarith)) (sub_pos.mpr hlt)

/-- Non-vacuous dimension-general instantiation of `posDef_mveeStepMatrix`: for every ambient
dimension `1 ≤ d`, every positive-definite matrix `B`, and every vector `β_star`, setting
`ν = ⟪β_star, B β_star⟫ / d` and `t = (2 * d)⁻¹` satisfies all conditions of `posDef_mveeStepMatrix`
and yields a positive-definite updated matrix. -/
theorem posDef_mveeStepMatrix_half_inv_dim {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (β_star : EuclideanSpace ℝ (Fin d)) :
    let δ := ⟪β_star, B.toEuclideanLin β_star⟫
    (mveeStepMatrix B β_star (2 * (d : ℝ))⁻¹ (δ * (d : ℝ)⁻¹)).PosDef := by
  intro δ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hδ_nonneg : 0 ≤ δ := by
    change 0 ≤ ⟪β_star, B.toEuclideanLin β_star⟫
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa using hB.posSemidef.dotProduct_mulVec_nonneg β_star.ofLp
  have hν_nonneg : 0 ≤ δ * (d : ℝ)⁻¹ := mul_nonneg hδ_nonneg (inv_nonneg.mpr hd_pos.le)
  refine posDef_mveeStepMatrix hB β_star (by positivity) ?_ (by linarith) ?_
  · rw [inv_lt_one_iff₀]; right; linarith
  · have hden_pos : 0 < 1 + δ * (d : ℝ)⁻¹ := by linarith
    have hnum_lt : (2 * (d : ℝ))⁻¹ * δ < 1 + δ * (d : ℝ)⁻¹ := by
      have heq : (2 * (d : ℝ))⁻¹ * δ = (1 / 2 : ℝ) * (δ * (d : ℝ)⁻¹) := by ring
      linarith
    calc (2 * (d : ℝ))⁻¹ * (1 + δ * (d : ℝ)⁻¹)⁻¹ * δ
        = ((2 * (d : ℝ))⁻¹ * δ) * (1 + δ * (d : ℝ)⁻¹)⁻¹ := by ring
      _ < (1 + δ * (d : ℝ)⁻¹) * (1 + δ * (d : ℝ)⁻¹)⁻¹ :=
          mul_lt_mul_of_pos_right hnum_lt (inv_pos.mpr hden_pos)
      _ = 1 := mul_inv_cancel₀ hden_pos.ne'

/-- With the step formulas `ν = δ * d⁻¹` and `t = ν * (δ * d⁻¹ - 1)⁻¹`, whenever `2 ≤ d`, `B` is
positive definite, and `d < δ` where `δ = ⟪β_star, B.toEuclideanLin β_star⟫` (which holds whenever
`C * d < δ` with `1 ≤ C`), one has `1 < t`, hence `(1 - t)⁻¹ < 0`, so
`mveeStepMatrix B β_star t ν` fails positive definiteness along any nonzero vector orthogonal to
`B.toEuclideanLin β_star`. -/
theorem not_posDef_mveeStepMatrix_of_alg2_step {d : ℕ} (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (β_star : EuclideanSpace ℝ (Fin d))
    (hδ : (d : ℝ) < ⟪β_star, B.toEuclideanLin β_star⟫) :
    let δ := ⟪β_star, B.toEuclideanLin β_star⟫
    let ν := δ * (d : ℝ)⁻¹
    let t := ν * (δ * (d : ℝ)⁻¹ - 1)⁻¹
    ¬ (mveeStepMatrix B β_star t ν).PosDef := by
  intro δ ν t hpos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hν : 1 < ν := by
    dsimp only [ν, δ]
    rw [← div_eq_mul_inv, one_lt_div hd_pos]
    exact hδ
  have ht : 1 < t := by
    dsimp only [t]
    change 1 < ν * (ν - 1)⁻¹
    rw [← div_eq_mul_inv, one_lt_div (sub_pos.mpr hν)]
    linarith
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ({B.toEuclideanLin β_star} : Set (EuclideanSpace ℝ (Fin d)))
  have hfin_S : Module.finrank ℝ S ≤ 1 := by
    by_cases hv : B.toEuclideanLin β_star = 0
    · have hS_bot : S = ⊥ := by simp [S, hv]
      rw [hS_bot, finrank_bot]; decide
    · rw [show S = Submodule.span ℝ {B.toEuclideanLin β_star} from rfl,
        finrank_span_singleton hv]
  have hsum := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  have hfin_orth : 0 < Module.finrank ℝ Sᗮ := by omega
  have hne_bot : Sᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin_orth
    exact lt_irrefl 0 hfin_orth
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hy_orth : ⟪y, B.toEuclideanLin β_star⟫ = 0 :=
    (Submodule.mem_orthogonal' S y).mp hy_mem _ (Submodule.subset_span rfl)
  have hy_ofLp_ne : y.ofLp ≠ 0 := fun h ↦ hy_ne (by ext i; exact congr_fun h i)
  have hpos_mvee := hpos.dotProduct_mulVec_pos hy_ofLp_ne
  have hy_B : 0 < ⟪y, B.toEuclideanLin y⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa using hB.dotProduct_mulVec_pos hy_ofLp_ne
  have hquad : star y.ofLp ⬝ᵥ (mveeStepMatrix B β_star t ν) *ᵥ y.ofLp =
      (1 - t)⁻¹ * ⟪y, B.toEuclideanLin y⟫ := by
    rw [star_trivial, ← inner_toEuclideanLin_eq_dotProduct, inner_mveeStepMatrix_eq, hy_orth,
      zero_pow two_ne_zero, mul_zero, sub_zero]
  rw [hquad] at hpos_mvee
  have hneg : (1 - t)⁻¹ * ⟪y, B.toEuclideanLin y⟫ < 0 :=
    mul_neg_of_neg_of_pos (inv_lt_zero.mpr (sub_neg.mpr ht)) hy_B
  linarith

/-- Concrete non-vacuous two-dimensional witness (`d = 2, B = I, β_star = 3 e₀`) where the active
threshold `2 d < δ` (`4 < 9`) holds and the step parameters `ν = δ * 2⁻¹`,
`t = ν * (δ * 2⁻¹ - 1)⁻¹` violate positive definiteness of `mveeStepMatrix B β_star t ν`. -/
theorem not_posDef_mveeStepMatrix_of_alg2_step_fin2 :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let β_star : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
    let δ := ⟪β_star, B.toEuclideanLin β_star⟫
    let ν := δ * (2 : ℝ)⁻¹
    let t := ν * (δ * (2 : ℝ)⁻¹ - 1)⁻¹
    4 < δ ∧ ¬ (mveeStepMatrix B β_star t ν).PosDef := by
  intro B β_star δ ν t
  have hδ : (4 : ℝ) < δ := by
    simp only [δ, B, β_star, Matrix.toLpLin_one, LinearMap.id_apply,
      EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_eq_same]
    norm_num
  exact ⟨hδ, not_posDef_mveeStepMatrix_of_alg2_step (by decide) Matrix.PosDef.one β_star
    (by dsimp only [δ, B] at hδ ⊢; push_cast; linarith)⟩

/-! ### 4. Statistical Normality Tests for Dimension Reduction -/

/-- One-dimensional orthogonal projection `i ↦ ⟪v, X_i⟫` of a sample `X` onto a direction `v`. -/
def projectedSample {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : Fin N → ℝ := fun i ↦ ⟪v, X i⟫

theorem projectedSample_def {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : projectedSample X v = fun i ↦ ⟪v, X i⟫ := (rfl)

@[simp, grind =]
theorem projectedSample_apply {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin N) : projectedSample X v i = ⟪v, X i⟫ := (rfl)

/-- Reduced subspace spanned by those candidate eigenvectors `v_hat i` whose projected data
`projectedSample X (v_hat i)` is flagged as non-Gaussian by a normality rejection predicate. -/
def dimensionReductionSubspace {d N : ℕ} (v_hat : Fin d → EuclideanSpace ℝ (Fin d))
    (rejectNormality : (Fin N → ℝ) → Prop)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ {u | ∃ i : Fin d, rejectNormality (projectedSample X (v_hat i)) ∧ u = v_hat i}

theorem dimensionReductionSubspace_def {d N : ℕ} (v_hat : Fin d → EuclideanSpace ℝ (Fin d))
    (rejectNormality : (Fin N → ℝ) → Prop) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    dimensionReductionSubspace v_hat rejectNormality X = Submodule.span ℝ
      {u | ∃ i : Fin d, rejectNormality (projectedSample X (v_hat i)) ∧ u = v_hat i} := (rfl)

/-- Empirical raw kurtosis `b₂ = m₄(X) / m₂(X)² = N⁻¹ ∑ i, [σ⁻¹ (X_i - μ)]⁴` of a 1D sample. -/
def empiricalKurtosis {N : ℕ} (X : Fin N → ℝ) : ℝ :=
  ProbabilityTheory.sampleCentralMoment 4 X / ProbabilityTheory.sampleVariance X ^ 2

theorem empiricalKurtosis_def {N : ℕ} (X : Fin N → ℝ) :
    empiricalKurtosis X =
      ProbabilityTheory.sampleCentralMoment 4 X / ProbabilityTheory.sampleVariance X ^ 2 := (rfl)

/-- Exact identity relating raw kurtosis `b₂` to `ProbabilityTheory.sampleExcessKurtosis`:
`empiricalKurtosis X = ProbabilityTheory.sampleExcessKurtosis X + 3`. -/
theorem empiricalKurtosis_eq_sampleExcessKurtosis_add_three {N : ℕ} (X : Fin N → ℝ) :
    empiricalKurtosis X = ProbabilityTheory.sampleExcessKurtosis X + 3 := by
  rw [empiricalKurtosis_def, ProbabilityTheory.sampleExcessKurtosis_def]; ring

/-- Coordinatewise standardized fourth-moment sum representation
`b₂ = N⁻¹ ∑ i, [σ⁻¹ (X_i - μ)]⁴` of empirical kurtosis. -/
theorem empiricalKurtosis_eq_sum_std {N : ℕ} (X : Fin N → ℝ) :
    empiricalKurtosis X = (N : ℝ)⁻¹ *
      ∑ i : Fin N, ((ProbabilityTheory.sampleStdDev X)⁻¹ *
        (X i - ProbabilityTheory.sampleMean X)) ^ 4 := by
  rw [empiricalKurtosis_def, ProbabilityTheory.sampleCentralMoment_def, Fintype.card_fin]
  have hσ4 : ProbabilityTheory.sampleStdDev X ^ 4 = ProbabilityTheory.sampleVariance X ^ 2 := by
    calc ProbabilityTheory.sampleStdDev X ^ 4
        = (ProbabilityTheory.sampleStdDev X ^ 2) ^ 2 := by ring
      _ = ProbabilityTheory.sampleVariance X ^ 2 := by rw [ProbabilityTheory.sampleStdDev_sq]
  simp_rw [mul_pow, ← Finset.mul_sum, ← hσ4, inv_pow]
  rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- D'Agostino–Pearson omnibus normality test statistic
`K̂² = Z₁(sampleSkewness X)² + Z₂(empiricalKurtosis X)²`. -/
def dagostinoPearsonStat {N : ℕ} (Z₁ Z₂ : ℝ → ℝ) (X : Fin N → ℝ) : ℝ :=
  Z₁ (ProbabilityTheory.sampleSkewness X) ^ 2 + Z₂ (empiricalKurtosis X) ^ 2

theorem dagostinoPearsonStat_def {N : ℕ} (Z₁ Z₂ : ℝ → ℝ) (X : Fin N → ℝ) :
    dagostinoPearsonStat Z₁ Z₂ X =
      Z₁ (ProbabilityTheory.sampleSkewness X) ^ 2 + Z₂ (empiricalKurtosis X) ^ 2 := (rfl)

theorem empiricalKurtosis_nonneg {N : ℕ} (X : Fin N → ℝ) : 0 ≤ empiricalKurtosis X := by
  rw [empiricalKurtosis_def]
  exact div_nonneg (ProbabilityTheory.sampleCentralMoment_even_nonneg (by decide) X) (sq_nonneg _)

/-- Pearson's lower bound `1 ≤ b₂` on empirical kurtosis for any sample with positive empirical
standard deviation `0 < ProbabilityTheory.sampleStdDev X`. -/
theorem one_le_empiricalKurtosis {N : ℕ} {X : Fin N → ℝ}
    (hσ : 0 < ProbabilityTheory.sampleStdDev X) : 1 ≤ empiricalKurtosis X := by
  rw [empiricalKurtosis_eq_sampleExcessKurtosis_add_three]
  have hvar : 0 < ProbabilityTheory.sampleVariance X :=
    (ProbabilityTheory.sampleStdDev_pos_iff_sampleVariance_pos X).mp hσ
  linarith [ProbabilityTheory.neg_two_le_sampleExcessKurtosis hvar]

theorem dagostinoPearsonStat_nonneg {N : ℕ} (Z₁ Z₂ : ℝ → ℝ) (X : Fin N → ℝ) :
    0 ≤ dagostinoPearsonStat Z₁ Z₂ X :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- If a sample `X : Fin N → ℝ` is symmetric around `μ` under index reversal
(`X (Fin.rev i) - μ = -(X i - μ)`), then for `1 ≤ N` its `ProbabilityTheory.sampleMean`
equals `μ`. -/
theorem sampleMean_eq_of_rev_symm {N : ℕ} (hN : 1 ≤ N) {X : Fin N → ℝ} {μ : ℝ}
    (hsym : ∀ i : Fin N, X (Fin.rev i) - μ = -(X i - μ)) :
    ProbabilityTheory.sampleMean X = μ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev : (∑ i : Fin N, X (Fin.rev i)) = ∑ i : Fin N, X i := Equiv.sum_comp Fin.revPerm X
  have hpair : ∀ i : Fin N, X i + X (Fin.rev i) = 2 * μ := fun i ↦ by linarith [hsym i]
  have hsum2 : 2 * (∑ i : Fin N, X i) = (N : ℝ) * (2 * μ) := by
    calc 2 * (∑ i : Fin N, X i)
        = (∑ i : Fin N, X i) + ∑ i : Fin N, X (Fin.rev i) := by rw [hrev]; ring
      _ = ∑ i : Fin N, (X i + X (Fin.rev i)) := Finset.sum_add_distrib.symm
      _ = ∑ _i : Fin N, (2 * μ) := Finset.sum_congr rfl fun i _ ↦ hpair i
      _ = (N : ℝ) * (2 * μ) := by simp
  rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  calc (∑ i : Fin N, X i) / (N : ℝ)
      = ((1 / 2 : ℝ) * (2 * ∑ i : Fin N, X i)) / (N : ℝ) := by ring
    _ = ((1 / 2 : ℝ) * ((N : ℝ) * (2 * μ))) / (N : ℝ) := by rw [hsum2]
    _ = μ := by field_simp [hN_ne]

/-- Vanishing of `ProbabilityTheory.sampleSkewness` for data symmetric around `μ`
(`X (Fin.rev i) - μ = -(X i - μ)`). -/
theorem sampleSkewness_eq_zero_of_rev_symm {N : ℕ} {X : Fin N → ℝ} {μ : ℝ}
    (hsym : ∀ i : Fin N, X (Fin.rev i) - μ = -(X i - μ)) :
    ProbabilityTheory.sampleSkewness X = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ProbabilityTheory.sampleSkewness_def]
  · have hmean : ProbabilityTheory.sampleMean X = μ := sampleMean_eq_of_rev_symm hN hsym
    let f : Fin N → ℝ := fun i ↦ (X i - ProbabilityTheory.sampleMean X) ^ 3
    have hf_rev : ∀ i : Fin N, f (Fin.rev i) = -f i := fun i ↦ by
      simp only [f, hmean, hsym i]; ring
    have hsum_rev : (∑ i : Fin N, f (Fin.rev i)) = ∑ i : Fin N, f i :=
      Equiv.sum_comp Fin.revPerm f
    have hsum_neg : (∑ i : Fin N, f (Fin.rev i)) = -∑ i : Fin N, f i := by
      simp_rw [hf_rev, Finset.sum_neg_distrib]
    have hsum_zero : (∑ i : Fin N, f i) = 0 := by linarith
    rw [ProbabilityTheory.sampleSkewness_def, ProbabilityTheory.sampleCentralMoment_def]
    change ((∑ i : Fin N, f i) / (Fintype.card (Fin N) : ℝ)) /
        ProbabilityTheory.sampleStdDev X ^ 3 = 0
    rw [hsum_zero, zero_div, zero_div]

/-- Positive affine location-scale invariance of `ProbabilityTheory.sampleSkewness`. -/
theorem sampleSkewness_affine {N : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) (X : Fin N → ℝ) :
    ProbabilityTheory.sampleSkewness (fun i ↦ a * X i + b) =
      ProbabilityTheory.sampleSkewness X := by
  rw [ProbabilityTheory.sampleSkewness_add_const, ProbabilityTheory.sampleSkewness_const_mul_pos ha]

/-- Nonzero affine location-scale invariance of `empiricalKurtosis`. -/
theorem empiricalKurtosis_affine_of_ne_zero {N : ℕ} {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (X : Fin N → ℝ) :
    empiricalKurtosis (fun i ↦ a * X i + b) = empiricalKurtosis X := by
  rw [empiricalKurtosis_eq_sampleExcessKurtosis_add_three,
    empiricalKurtosis_eq_sampleExcessKurtosis_add_three,
    ProbabilityTheory.sampleExcessKurtosis_add_const,
    ProbabilityTheory.sampleExcessKurtosis_const_mul ha]

/-- Positive affine location-scale invariance of `empiricalKurtosis` (`0 < a`). -/
theorem empiricalKurtosis_affine {N : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) (X : Fin N → ℝ) :
    empiricalKurtosis (fun i ↦ a * X i + b) = empiricalKurtosis X :=
  empiricalKurtosis_affine_of_ne_zero ha.ne' b X

/-- Positive affine location-scale invariance of `dagostinoPearsonStat` (`0 < a`). -/
theorem dagostinoPearsonStat_affine {N : ℕ} (Z₁ Z₂ : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (X : Fin N → ℝ) :
    dagostinoPearsonStat Z₁ Z₂ (fun i ↦ a * X i + b) = dagostinoPearsonStat Z₁ Z₂ X := by
  rw [dagostinoPearsonStat_def, sampleSkewness_affine ha b X,
    empiricalKurtosis_affine ha b X, ← dagostinoPearsonStat_def]

/-! #### Anderson–Darling Empirical Distribution Test with Stephens' Correction -/

/-- Stephens' finite-sample correction factor `c_N = 1 + 0.75 N⁻¹ + 2.25 N⁻²` for the
Anderson–Darling normality test with estimated mean and standard deviation. -/
def andersonDarlingCorrection (N : ℕ) : ℝ :=
  1 + 0.75 * (N : ℝ)⁻¹ + 2.25 * ((N : ℝ) ^ 2)⁻¹

theorem andersonDarlingCorrection_def (N : ℕ) :
    andersonDarlingCorrection N = 1 + 0.75 * (N : ℝ)⁻¹ + 2.25 * ((N : ℝ) ^ 2)⁻¹ := (rfl)

@[simp, grind =]
theorem andersonDarlingCorrection_apply (N : ℕ) :
    andersonDarlingCorrection N = 1 + 0.75 * (N : ℝ)⁻¹ + 2.25 * ((N : ℝ) ^ 2)⁻¹ := (rfl)

/-- For every `1 ≤ N`, Stephens' correction factor satisfies `1 < andersonDarlingCorrection N`. -/
theorem one_lt_andersonDarlingCorrection {N : ℕ} (hN : 1 ≤ N) :
    1 < andersonDarlingCorrection N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [andersonDarlingCorrection_def]
  have hextra : 0 < 0.75 * (N : ℝ)⁻¹ + 2.25 * ((N : ℝ) ^ 2)⁻¹ := by positivity
  linarith

theorem andersonDarlingCorrection_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < andersonDarlingCorrection N :=
  zero_lt_one.trans (one_lt_andersonDarlingCorrection hN)

/-- Uncorrected Anderson–Darling empirical statistic
`A² = -N - N⁻¹ ∑_{i=0}^{N-1} (2i + 1) [log u_i + log(1 - u_{N - 1 - i})]` on probability-integral
transformed values `u : Fin N → ℝ`. -/
def andersonDarlingRaw {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  -(N : ℝ) - (N : ℝ)⁻¹ *
    ∑ i : Fin N, (2 * ((i : ℕ) : ℝ) + 1) * (Real.log (u i) + Real.log (1 - u (Fin.rev i)))

theorem andersonDarlingRaw_def {N : ℕ} (u : Fin N → ℝ) :
    andersonDarlingRaw u = -(N : ℝ) - (N : ℝ)⁻¹ *
      ∑ i : Fin N, (2 * ((i : ℕ) : ℝ) + 1) * (Real.log (u i) + Real.log (1 - u (Fin.rev i))) :=
  (rfl)

/-- Stephens-modified Anderson–Darling statistic `T̂ = c_N · A²`. -/
def andersonDarlingStat {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  andersonDarlingCorrection N * andersonDarlingRaw u

theorem andersonDarlingStat_def {N : ℕ} (u : Fin N → ℝ) :
    andersonDarlingStat u = andersonDarlingCorrection N * andersonDarlingRaw u := (rfl)

/-- Antiderivative `G(x) = x² log x / 2 - x² / 4` of `x ↦ x log x` on `(0, ∞)`. -/
private def xLogAntideriv (x : ℝ) : ℝ := x ^ 2 * Real.log x / 2 - x ^ 2 / 4

/-- Tangent-line lower bound `p log p + (1 + log p)(x - p) ≤ x log x` for `x > 0, p > 0`. -/
private theorem tangent_le_mul_log {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    p * Real.log p + (1 + Real.log p) * (x - p) ≤ x * Real.log x := by
  have hlog : Real.log (p / x) ≤ p / x - 1 := Real.log_le_sub_one_of_pos (div_pos hp hx)
  have hmul : x * Real.log (p / x) ≤ x * (p / x - 1) := mul_le_mul_of_nonneg_left hlog hx.le
  rw [Real.log_div hp.ne' hx.ne'] at hmul
  have hrhs : x * (p / x - 1) = p - x := by field_simp [hx.ne']
  rw [hrhs] at hmul
  linarith

/-- Midpoint rule bound on `[a, b] ⊂ (0, ∞)`: with `p = (a + b) / 2`,
`(b - a) * (p log p) ≤ G(b) - G(a)`. -/
private theorem midpoint_mul_log_le_antideriv_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * (((a + b) / 2) * Real.log ((a + b) / 2)) ≤
      xLogAntideriv b - xLogAntideriv a := by
  let p : ℝ := (a + b) / 2
  have hp : 0 < p := by dsimp [p]; linarith
  let h : ℝ → ℝ := fun x ↦
    xLogAntideriv x - p * Real.log p * x - (1 + Real.log p) * (x - p) ^ 2 / 2
  let h' : ℝ → ℝ := fun x ↦ x * Real.log x - (p * Real.log p + (1 + Real.log p) * (x - p))
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt h (h' x) x := by
    intro x hx
    have hx_pos : 0 < x := ha.trans_le hx.1
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.log y / 2)
        ((2 * x * Real.log x + x ^ 2 * x⁻¹) / 2) x :=
      (hsq.mul (Real.hasDerivAt_log hx_pos.ne')).div_const 2
    have hdG : HasDerivAt xLogAntideriv (x * Real.log x) x :=
      (hd1.sub (hsq.div_const 4)).congr_deriv (by field_simp [hx_pos.ne']; ring)
    have hdlin : HasDerivAt (fun y : ℝ ↦ p * Real.log p * y) (p * Real.log p) x := by
      simpa using (hasDerivAt_id x).const_mul (p * Real.log p)
    have hdquad : HasDerivAt (fun y : ℝ ↦ (1 + Real.log p) * (y - p) ^ 2 / 2)
        ((1 + Real.log p) * (x - p)) x := by
      have hdlin2 : HasDerivAt (fun y : ℝ ↦ 2 * p * y) (2 * p) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * p)
      have hsub : HasDerivAt (fun y : ℝ ↦ (y - p) ^ 2) (2 * x - 2 * p) x := by
        have hfn : (fun y : ℝ ↦ (y - p) ^ 2) = fun y ↦ y ^ 2 - 2 * p * y + p ^ 2 :=
          funext fun y ↦ by ring
        rw [hfn]
        exact (hsq.sub hdlin2).add_const (p ^ 2)
      exact ((hsub.const_mul (1 + Real.log p)).div_const 2).congr_deriv (by ring)
    exact ((hdG.sub hdlin).sub hdquad).congr_deriv (by dsimp [h']; ring)
  have hmono : MonotoneOn h (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact sub_nonneg.mpr (tangent_le_mul_log hp (ha.trans hx.1)))
  have hle : h a ≤ h b := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hdiff : h b - h a = xLogAntideriv b - xLogAntideriv a - (b - a) * (p * Real.log p) := by
    dsimp only [h, p]; ring
  change (b - a) * (p * Real.log p) ≤ xLogAntideriv b - xLogAntideriv a
  linarith

/-- Strict midpoint inequality on the first subinterval `[0, 1/N]` for `1 ≤ N`. -/
private theorem first_interval_midpoint_lt {N : ℕ} (hN : 1 ≤ N) :
    (1 / (N : ℝ)) * ((1 / (2 * (N : ℝ))) * Real.log (1 / (2 * (N : ℝ)))) <
      xLogAntideriv (1 / (N : ℝ)) - xLogAntideriv 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hb_pos : 0 < 1 / (N : ℝ) := div_pos one_pos hN_pos
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hpad := Real.sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1) 1
    simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one,
      show (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 by norm_num] at hpad
    linarith
  have hG0 : xLogAntideriv 0 = 0 := by simp [xLogAntideriv]
  have hlog_half : Real.log (1 / (2 * (N : ℝ))) = Real.log (1 / (N : ℝ)) - Real.log 2 := by
    rw [show (1 / (2 * (N : ℝ))) = (1 / (N : ℝ)) / 2 by ring,
      Real.log_div hb_pos.ne' two_ne_zero]
  rw [hG0, sub_zero, xLogAntideriv, hlog_half]
  have hdiff : (1 / (N : ℝ)) ^ 2 * Real.log (1 / (N : ℝ)) / 2 - (1 / (N : ℝ)) ^ 2 / 4 -
      (1 / (N : ℝ)) * ((1 / (2 * (N : ℝ))) * (Real.log (1 / (N : ℝ)) - Real.log 2)) =
      (1 / (N : ℝ)) ^ 2 / 2 * (Real.log 2 - 1 / 2) := by ring
  have hpos : 0 < (1 / (N : ℝ)) ^ 2 / 2 * (Real.log 2 - 1 / 2) :=
    mul_pos (by positivity) (by linarith)
  linarith

/-- Strict upper bound `∑_{i=0}^{N-1} p_i log p_i < -N / 4` on the midpoint entropy sum
`p_i = (2i + 1) / (2N)` for every `1 ≤ N`. -/
private theorem sum_midpoint_mul_log_lt {N : ℕ} (hN : 1 ≤ N) :
    (∑ i : Fin N,
      ((2 * ((i : ℕ) : ℝ) + 1) / (2 * (N : ℝ))) *
        Real.log ((2 * ((i : ℕ) : ℝ) + 1) / (2 * (N : ℝ)))) < -(N : ℝ) / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hN_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let p : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) / (2 * ((m + 1 : ℕ) : ℝ))
  let g : ℕ → ℝ := fun k ↦ xLogAntideriv ((k : ℝ) / ((m + 1 : ℕ) : ℝ))
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ p k * Real.log (p k)) (m + 1)]
  have hstep_succ : ∀ k : ℕ,
      (1 / ((m + 1 : ℕ) : ℝ)) * (p (k + 1) * Real.log (p (k + 1))) ≤
        g (k + 2) - g (k + 1) := by
    intro k
    let a : ℝ := ((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    let b : ℝ := ((k + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    have ha : 0 < a := div_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hN_pos
    have hab : a ≤ b := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    have hba : b - a = 1 / ((m + 1 : ℕ) : ℝ) := by dsimp only [a, b]; push_cast; ring
    have hmid : (a + b) / 2 = p (k + 1) := by
      dsimp only [a, b, p]; field_simp [hN_pos.ne']; push_cast; ring
    have hm := midpoint_mul_log_le_antideriv_sub ha hab
    rwa [hba, hmid] at hm
  have hstep0 : (1 / ((m + 1 : ℕ) : ℝ)) * (p 0 * Real.log (p 0)) < g 1 - g 0 := by
    have hp0 : p 0 = 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by dsimp only [p]; norm_num
    have hg1 : g 1 = xLogAntideriv (1 / ((m + 1 : ℕ) : ℝ)) := by simp [g]
    have hg0 : g 0 = xLogAntideriv 0 := by simp [g]
    rw [hp0, hg1, hg0]
    exact first_interval_midpoint_lt (Nat.succ_pos m)
  have hsum_lt : (1 / ((m + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.range (m + 1), p k * Real.log (p k)) <
      g (m + 1) - g 0 := by
    rw [Finset.sum_range_succ', mul_add, add_comm]
    have htail : (1 / ((m + 1 : ℕ) : ℝ)) *
        (∑ k ∈ Finset.range m, p (k + 1) * Real.log (p (k + 1))) ≤ g (m + 1) - g 1 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ hstep_succ k).trans_eq ?_
      simpa [Nat.add_assoc] using Finset.sum_range_sub (fun k ↦ g (k + 1)) m
    linarith
  have hg_end : g (m + 1) - g 0 = -1 / 4 := by
    simp only [g, div_self hN_pos.ne', Nat.cast_zero, zero_div, xLogAntideriv, one_pow,
      Real.log_one, mul_zero, zero_sub]
    norm_num
  rw [hg_end] at hsum_lt
  have hmul := mul_lt_mul_of_pos_left hsum_lt hN_pos
  have hcancel : ((m + 1 : ℕ) : ℝ) *
      ((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), p k * Real.log (p k)) =
      ∑ k ∈ Finset.range (m + 1), p k * Real.log (p k) := by field_simp [hN_pos.ne']
  rw [hcancel] at hmul
  linarith

/-- **Strict positivity of the uncorrected Anderson–Darling statistic**: for every `1 ≤ N` and
every `u : Fin N → ℝ` with `u i ∈ (0, 1)` for all `i`, `0 < andersonDarlingRaw u`. -/
theorem andersonDarlingRaw_pos {N : ℕ} (hN : 1 ≤ N) {u : Fin N → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1) :
    0 < andersonDarlingRaw u := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let p : Fin N → ℝ := fun i ↦ (2 * ((i : ℕ) : ℝ) + 1) / (2 * (N : ℝ))
  have hp_mem : ∀ i : Fin N, p i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hi_real : ((i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    refine ⟨div_pos (by positivity) (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  have hrev_val : ∀ i : Fin N, ((Fin.rev i : ℕ) : ℝ) = (N : ℝ) - 1 - ((i : ℕ) : ℝ) := fun i ↦ by
    rw [Fin.val_rev]
    have hcast : ((N - ((i : ℕ) + 1) : ℕ) : ℝ) = (N : ℝ) - (((i : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.cast_sub i.2
    rw [hcast]; ring
  have hp_rev : ∀ i : Fin N, p (Fin.rev i) = 1 - p i := fun i ↦ by
    dsimp only [p]; rw [hrev_val i]; field_simp [hN_pos.ne']; ring
  have hrev_sum : (∑ i : Fin N, (2 * ((i : ℕ) : ℝ) + 1) * Real.log (1 - u (Fin.rev i))) =
      ∑ i : Fin N, (2 * (N : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) * Real.log (1 - u i) := by
    let f : Fin N → ℝ := fun j ↦ (2 * (N : ℝ) - 1 - 2 * ((j : ℕ) : ℝ)) * Real.log (1 - u j)
    rw [← Equiv.sum_comp Fin.revPerm f]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (2 * ((i : ℕ) : ℝ) + 1) * Real.log (1 - u (Fin.rev i)) =
      (2 * (N : ℝ) - 1 - 2 * ((Fin.rev i : ℕ) : ℝ)) * Real.log (1 - u (Fin.rev i))
    rw [hrev_val i]; ring
  have hsplit : (∑ i : Fin N,
      (2 * ((i : ℕ) : ℝ) + 1) * (Real.log (u i) + Real.log (1 - u (Fin.rev i)))) =
      ∑ i : Fin N, ((2 * ((i : ℕ) : ℝ) + 1) * Real.log (u i) +
        (2 * (N : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) * Real.log (1 - u i)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]; rw [hrev_sum]
  have hkl : ∀ i : Fin N,
      (2 * ((i : ℕ) : ℝ) + 1) * Real.log (u i) +
        (2 * (N : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) * Real.log (1 - u i) ≤
      2 * (N : ℝ) * (p i * Real.log (p i) + (1 - p i) * Real.log (1 - p i)) := by
    intro i
    have hui0 : 0 < u i := (hu i).1
    have hui1 : 0 < 1 - u i := sub_pos.mpr (hu i).2
    have hpi0 : 0 < p i := (hp_mem i).1
    have hpi1 : 0 < 1 - p i := sub_pos.mpr (hp_mem i).2
    have hm1 : p i * (Real.log (u i) - Real.log (p i)) ≤ u i - p i := by
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hui0 hpi0)) hpi0.le
      rw [Real.log_div hui0.ne' hpi0.ne'] at h
      exact h.trans_eq (by field_simp [hpi0.ne'])
    have hm2 : (1 - p i) * (Real.log (1 - u i) - Real.log (1 - p i)) ≤ (1 - u i) - (1 - p i) := by
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hui1 hpi1)) hpi1.le
      rw [Real.log_div hui1.ne' hpi1.ne'] at h
      exact h.trans_eq (by field_simp [hpi1.ne'])
    have hsum_le : p i * Real.log (u i) + (1 - p i) * Real.log (1 - u i) ≤
        p i * Real.log (p i) + (1 - p i) * Real.log (1 - p i) := by linarith
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    dsimp only [p]; field_simp [hN_pos.ne']; ring
  have hp_symm : (∑ i : Fin N, (1 - p i) * Real.log (1 - p i)) =
      ∑ i : Fin N, p i * Real.log (p i) := by
    simp_rw [← hp_rev]
    exact Equiv.sum_comp Fin.revPerm (fun j ↦ p j * Real.log (p j))
  have htot_lt : (∑ i : Fin N,
      (2 * ((i : ℕ) : ℝ) + 1) * (Real.log (u i) + Real.log (1 - u (Fin.rev i)))) <
      -(N : ℝ) ^ 2 := by
    rw [hsplit]
    calc ∑ i : Fin N, ((2 * ((i : ℕ) : ℝ) + 1) * Real.log (u i) +
            (2 * (N : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) * Real.log (1 - u i))
        ≤ ∑ i : Fin N,
            2 * (N : ℝ) * (p i * Real.log (p i) + (1 - p i) * Real.log (1 - p i)) :=
          Finset.sum_le_sum fun i _ ↦ hkl i
      _ = 2 * (N : ℝ) * ((∑ i : Fin N, p i * Real.log (p i)) +
            ∑ i : Fin N, (1 - p i) * Real.log (1 - p i)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 4 * (N : ℝ) * ∑ i : Fin N, p i * Real.log (p i) := by rw [hp_symm]; ring
      _ < 4 * (N : ℝ) * (-(N : ℝ) / 4) :=
          mul_lt_mul_of_pos_left (sum_midpoint_mul_log_lt hN) (by positivity)
      _ = -(N : ℝ) ^ 2 := by ring
  rw [andersonDarlingRaw_def]
  have hinv_lt : (N : ℝ)⁻¹ * (∑ i : Fin N,
      (2 * ((i : ℕ) : ℝ) + 1) * (Real.log (u i) + Real.log (1 - u (Fin.rev i)))) < -(N : ℝ) := by
    calc (N : ℝ)⁻¹ * (∑ i : Fin N,
            (2 * ((i : ℕ) : ℝ) + 1) * (Real.log (u i) + Real.log (1 - u (Fin.rev i))))
        < (N : ℝ)⁻¹ * (-(N : ℝ) ^ 2) := mul_lt_mul_of_pos_left htot_lt (inv_pos.mpr hN_pos)
      _ = -(N : ℝ) := by field_simp [hN_pos.ne']
  linarith

/-- **Nonnegativity of the uncorrected Anderson–Darling statistic** for `1 ≤ N` and
`u i ∈ (0, 1)`. -/
theorem andersonDarlingRaw_nonneg {N : ℕ} (hN : 1 ≤ N) {u : Fin N → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ andersonDarlingRaw u :=
  (andersonDarlingRaw_pos hN hu).le

/-- **Strict positivity of the Stephens-modified Anderson–Darling statistic** for `1 ≤ N` and
`u i ∈ (0, 1)`. -/
theorem andersonDarlingStat_pos {N : ℕ} (hN : 1 ≤ N) {u : Fin N → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1) : 0 < andersonDarlingStat u :=
  mul_pos (andersonDarlingCorrection_pos hN) (andersonDarlingRaw_pos hN hu)

/-- **Nonnegativity of the Stephens-modified Anderson–Darling statistic** for `1 ≤ N` and
`u i ∈ (0, 1)`. -/
theorem andersonDarlingStat_nonneg {N : ℕ} (hN : 1 ≤ N) {u : Fin N → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ andersonDarlingStat u :=
  (andersonDarlingStat_pos hN hu).le

/-- Reversal of order statistics under negation:
`TauCeti.orderStatistic k (-X) = -TauCeti.orderStatistic (Fin.rev k) X`. -/
theorem orderStatistic_neg {N : ℕ} (k : Fin N) (X : Fin N → ℝ) :
    TauCeti.orderStatistic k (-X) = -TauCeti.orderStatistic (Fin.rev k) X := by
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  let σ : Equiv.Perm (Fin N) := Fin.revPerm.trans (Tuple.sort X)
  have hmono : Monotone ((-X) ∘ σ) := fun i j hij ↦
    neg_le_neg (Tuple.monotone_sort X (Fin.rev_le_rev.mpr hij))
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort (-X)) hmono) k

private theorem orderStatistic_affine_nonneg {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (d : ℝ) (k : Fin N)
    (X : Fin N → ℝ) :
    TauCeti.orderStatistic k (fun i ↦ c * X i + d) = c * TauCeti.orderStatistic k X + d :=
  TauCeti.orderStatistic_comp_of_monotone (fun t ↦ c * t + d)
    (fun _ _ hxy ↦ add_le_add_left (mul_le_mul_of_nonneg_left hxy hc) d) k X

private theorem orderStatistic_affine_nonpos {N : ℕ} {c : ℝ} (hc : c ≤ 0) (d : ℝ) (k : Fin N)
    (X : Fin N → ℝ) :
    TauCeti.orderStatistic k (fun i ↦ c * X i + d) =
      c * TauCeti.orderStatistic (Fin.rev k) X + d := by
  have heq : (fun i ↦ c * X i + d) = (fun t ↦ (-c) * t + d) ∘ (-X) := by
    ext i; simp only [Function.comp_apply, Pi.neg_apply]; ring
  have hmono : Monotone (fun t : ℝ ↦ (-c) * t + d) := fun _ _ hxy ↦
    add_le_add_left (mul_le_mul_of_nonneg_left hxy (neg_nonneg.mpr hc)) d
  rw [heq, TauCeti.orderStatistic_comp_of_monotone (fun t ↦ (-c) * t + d) hmono k (-X),
    orderStatistic_neg]
  ring

/-- Standard-normal probability-integral transform on standardized sample order statistics:
`u_i = Φ((sampleStdDev X)⁻¹ * (X_{(i)} - sampleMean X))` where `Φ = cdf (gaussianReal 0 1)`. -/
def andersonDarlingNormalPIT {N : ℕ} (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    ((ProbabilityTheory.sampleStdDev X)⁻¹ *
      (TauCeti.orderStatistic i X - ProbabilityTheory.sampleMean X))

theorem andersonDarlingNormalPIT_def {N : ℕ} (X : Fin N → ℝ) :
    andersonDarlingNormalPIT X = fun i ↦
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((ProbabilityTheory.sampleStdDev X)⁻¹ *
          (TauCeti.orderStatistic i X - ProbabilityTheory.sampleMean X)) := (rfl)

@[simp, grind =]
theorem andersonDarlingNormalPIT_apply {N : ℕ} (X : Fin N → ℝ) (i : Fin N) :
    andersonDarlingNormalPIT X i =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((ProbabilityTheory.sampleStdDev X)⁻¹ *
          (TauCeti.orderStatistic i X - ProbabilityTheory.sampleMean X)) := (rfl)

/-- Every standardized normal probability-integral transform value lies strictly in `(0, 1)`. -/
theorem andersonDarlingNormalPIT_mem_Ioo {N : ℕ} (X : Fin N → ℝ) (i : Fin N) :
    andersonDarlingNormalPIT X i ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- Sample-level Stephens-modified Anderson–Darling normality statistic on `X : Fin N → ℝ`:
`T̂(X) = andersonDarlingStat (andersonDarlingNormalPIT X)`. -/
def andersonDarlingNormalityStat {N : ℕ} (X : Fin N → ℝ) : ℝ :=
  andersonDarlingStat (andersonDarlingNormalPIT X)

theorem andersonDarlingNormalityStat_def {N : ℕ} (X : Fin N → ℝ) :
    andersonDarlingNormalityStat X = andersonDarlingStat (andersonDarlingNormalPIT X) := (rfl)

/-- Permutation invariance of `andersonDarlingNormalityStat` on unsorted samples. -/
@[simp, grind =]
theorem andersonDarlingNormalityStat_comp_perm {N : ℕ} (X : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    andersonDarlingNormalityStat (X ∘ σ) = andersonDarlingNormalityStat X := by
  have hpit : andersonDarlingNormalPIT (X ∘ σ) = andersonDarlingNormalPIT X := by
    ext i
    rw [andersonDarlingNormalPIT_apply, andersonDarlingNormalPIT_apply,
      TauCeti.orderStatistic_comp_perm, ProbabilityTheory.sampleStdDev_comp_equiv,
      ProbabilityTheory.sampleMean_comp_equiv]
  rw [andersonDarlingNormalityStat_def, andersonDarlingNormalityStat_def, hpit]

/-- Strict positivity of `andersonDarlingNormalityStat X` for every `1 ≤ N`. -/
theorem andersonDarlingNormalityStat_pos {N : ℕ} (hN : 1 ≤ N) (X : Fin N → ℝ) :
    0 < andersonDarlingNormalityStat X :=
  andersonDarlingStat_pos hN (andersonDarlingNormalPIT_mem_Ioo X)

/-- Nonnegativity of `andersonDarlingNormalityStat X` for every `1 ≤ N`. -/
theorem andersonDarlingNormalityStat_nonneg {N : ℕ} (hN : 1 ≤ N) (X : Fin N → ℝ) :
    0 ≤ andersonDarlingNormalityStat X := (andersonDarlingNormalityStat_pos hN X).le

/-- Location-scale invariance of `andersonDarlingNormalityStat` under any nonzero affine
transformation `X_i ↦ c * X_i + d` (`c ≠ 0`). -/
theorem andersonDarlingNormalityStat_affine {N : ℕ} {c : ℝ} (hc : c ≠ 0) (d : ℝ) (X : Fin N → ℝ) :
    andersonDarlingNormalityStat (fun i ↦ c * X i + d) = andersonDarlingNormalityStat X := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [andersonDarlingNormalityStat_def, andersonDarlingStat_def, andersonDarlingRaw_def]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hmean : ProbabilityTheory.sampleMean (fun i ↦ c * X i + d) =
      c * ProbabilityTheory.sampleMean X + d := by
    rw [ProbabilityTheory.sampleMean_add_const (fun i ↦ c * X i) d,
      ProbabilityTheory.sampleMean_const_mul c X]
  have hsd : ProbabilityTheory.sampleStdDev (fun i ↦ c * X i + d) =
      |c| * ProbabilityTheory.sampleStdDev X := by
    rw [ProbabilityTheory.sampleStdDev_add_const (fun i ↦ c * X i) d,
      ProbabilityTheory.sampleStdDev_const_mul c X]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpit : andersonDarlingNormalPIT (fun i ↦ c * X i + d) =
        fun i ↦ 1 - andersonDarlingNormalPIT X (Fin.rev i) := by
      ext i
      rw [andersonDarlingNormalPIT_apply, hmean, hsd, abs_of_neg hc_neg,
        orderStatistic_affine_nonpos hc_neg.le d i X]
      have hcinv : (-c)⁻¹ * c = -1 := by field_simp [hc, neg_ne_zero.mpr hc]
      have harg : (-c * ProbabilityTheory.sampleStdDev X)⁻¹ *
          (c * TauCeti.orderStatistic (Fin.rev i) X + d -
            (c * ProbabilityTheory.sampleMean X + d)) =
          -((ProbabilityTheory.sampleStdDev X)⁻¹ *
            (TauCeti.orderStatistic (Fin.rev i) X - ProbabilityTheory.sampleMean X)) := by
        rw [mul_inv_rev]
        linear_combination (ProbabilityTheory.sampleStdDev X)⁻¹ *
          (TauCeti.orderStatistic (Fin.rev i) X - ProbabilityTheory.sampleMean X) * hcinv
      rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, andersonDarlingNormalPIT_apply]
    rw [andersonDarlingNormalityStat_def, andersonDarlingNormalityStat_def, hpit,
      andersonDarlingStat_def, andersonDarlingStat_def, andersonDarlingRaw_def,
      andersonDarlingRaw_def]
    congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.rev_rev, sub_sub_cancel, add_comm (Real.log _)]
  · have hpit : andersonDarlingNormalPIT (fun i ↦ c * X i + d) = andersonDarlingNormalPIT X := by
      ext i
      rw [andersonDarlingNormalPIT_apply, hmean, hsd, abs_of_pos hc_pos,
        orderStatistic_affine_nonneg hc_pos.le d i X, andersonDarlingNormalPIT_apply]
      congr 1; rw [mul_inv_rev]
      linear_combination (ProbabilityTheory.sampleStdDev X)⁻¹ *
        (TauCeti.orderStatistic i X - ProbabilityTheory.sampleMean X) * inv_mul_cancel₀ hc
    rw [andersonDarlingNormalityStat_def, andersonDarlingNormalityStat_def, hpit]

/-! #### Shapiro–Wilk / Royston Normality Test Weight Vector and Statistic -/

/-- Shapiro–Wilk generalized least-squares weight vector
`a = ‖Σ⁻¹ m‖⁻¹ (Σ⁻¹ m)` in `EuclideanSpace ℝ (Fin N)`. -/
def shapiroWilkWeights {N : ℕ} (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (m : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ‖S_cov⁻¹.toEuclideanLin m‖⁻¹ • (S_cov⁻¹.toEuclideanLin m)

theorem shapiroWilkWeights_def {N : ℕ} (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (m : EuclideanSpace ℝ (Fin N)) :
    shapiroWilkWeights S_cov m = ‖S_cov⁻¹.toEuclideanLin m‖⁻¹ • (S_cov⁻¹.toEuclideanLin m) :=
  (rfl)

/-- Quadratic-form expression `‖Σ⁻¹ m‖ = √⟪m, (Σ⁻¹ᵀ Σ⁻¹) m⟫` matching `(mᵀ Σ⁻¹ᵀ Σ⁻¹ m)^{1/2}`. -/
theorem norm_inv_toEuclideanLin_eq_sqrt {N : ℕ} (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (m : EuclideanSpace ℝ (Fin N)) :
    ‖S_cov⁻¹.toEuclideanLin m‖ = Real.sqrt ⟪m, (S_cov⁻¹ᵀ * S_cov⁻¹).toEuclideanLin m⟫ := by
  have hadj : LinearMap.adjoint S_cov⁻¹.toEuclideanLin = S_cov⁻¹ᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmul : (S_cov⁻¹ᵀ * S_cov⁻¹).toEuclideanLin m =
      S_cov⁻¹ᵀ.toEuclideanLin (S_cov⁻¹.toEuclideanLin m) := by
    ext i
    change ((S_cov⁻¹ᵀ * S_cov⁻¹).toEuclideanLin m).ofLp i =
      (S_cov⁻¹ᵀ.toEuclideanLin (S_cov⁻¹.toEuclideanLin m)).ofLp i
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  rw [hmul, ← hadj, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- For positive-definite `S_cov` and nonzero `m`, `shapiroWilkWeights S_cov m` has unit Euclidean
norm `‖shapiroWilkWeights S_cov m‖ = 1`. -/
theorem norm_shapiroWilkWeights {N : ℕ} {S_cov : Matrix (Fin N) (Fin N) ℝ}
    {m : EuclideanSpace ℝ (Fin N)} (hS : S_cov.PosDef) (hm : m ≠ 0) :
    ‖shapiroWilkWeights S_cov m‖ = 1 := by
  have hv_ne : S_cov⁻¹.toEuclideanLin m ≠ 0 := by
    intro hzero
    have hmul : S_cov⁻¹.mulVec m.ofLp = 0 := by
      have hlp : (S_cov⁻¹.toEuclideanLin m).ofLp = S_cov⁻¹.mulVec m.ofLp := by
        simp [Matrix.ofLp_toLpLin]
      rw [← hlp, hzero]; rfl
    have hm_ofLp : m.ofLp = 0 := hS.inv.mulVec_injective (hmul.trans (Matrix.mulVec_zero _).symm)
    exact hm (by ext i; exact congr_fun hm_ofLp i)
  rw [shapiroWilkWeights_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

/-- Shapiro–Wilk linear order-statistic contrast
`b = ∑_{k=0}^{⌊N/2⌋ - 1} a_{N - 1 - k} (X_{(N - 1 - k)} - X_{(k)})` built on canonical
`TauCeti.orderStatistic`. -/
def shapiroWilkB {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ) : ℝ :=
  ∑ k : Fin (N / 2),
    let idx : Fin N := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self N 2)⟩
    a (Fin.rev idx) * (TauCeti.orderStatistic (Fin.rev idx) X - TauCeti.orderStatistic idx X)

theorem shapiroWilkB_def {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ) :
    shapiroWilkB a X = ∑ k : Fin (N / 2),
      let idx : Fin N := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self N 2)⟩
      a (Fin.rev idx) *
        (TauCeti.orderStatistic (Fin.rev idx) X - TauCeti.orderStatistic idx X) := (rfl)

/-- Permutation invariance of `shapiroWilkB` on unsorted samples. -/
@[simp, grind =]
theorem shapiroWilkB_comp_perm {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : shapiroWilkB a (X ∘ σ) = shapiroWilkB a X := by
  simp [shapiroWilkB_def, TauCeti.orderStatistic_comp_perm]

/-- Modulus scale-equivariance and location-invariance of `shapiroWilkB`:
`shapiroWilkB a (fun i ↦ c * X i + d) = |c| * shapiroWilkB a X` for all `c, d : ℝ`. -/
theorem shapiroWilkB_affine_abs {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (c d : ℝ) (X : Fin N → ℝ) :
    shapiroWilkB a (fun i ↦ c * X i + d) = |c| * shapiroWilkB a X := by
  rw [shapiroWilkB_def, shapiroWilkB_def, Finset.mul_sum]
  rcases le_total 0 c with hc | hc
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only
    rw [abs_of_nonneg hc, orderStatistic_affine_nonneg hc, orderStatistic_affine_nonneg hc]; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only
    rw [abs_of_nonpos hc, orderStatistic_affine_nonpos hc, orderStatistic_affine_nonpos hc,
      Fin.rev_rev]; ring

/-- Positive-scale equivariance and location-invariance of `shapiroWilkB`: for `0 ≤ c`,
`shapiroWilkB a (fun i ↦ c * X i + d) = c * shapiroWilkB a X`. -/
theorem shapiroWilkB_affine {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) {c : ℝ} (hc : 0 ≤ c) (d : ℝ)
    (X : Fin N → ℝ) : shapiroWilkB a (fun i ↦ c * X i + d) = c * shapiroWilkB a X := by
  rw [shapiroWilkB_affine_abs, abs_of_nonneg hc]

/-- Nonnegativity of `shapiroWilkB a X` for any (possibly unsorted) sample `X : Fin N → ℝ` whenever
the upper-half weights `a (Fin.rev idx)` are nonnegative. -/
theorem shapiroWilkB_nonneg {N : ℕ} {a : EuclideanSpace ℝ (Fin N)} (X : Fin N → ℝ)
    (ha : ∀ k : Fin (N / 2),
      0 ≤ a (Fin.rev ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self N 2)⟩)) :
    0 ≤ shapiroWilkB a X := by
  rw [shapiroWilkB_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hle : (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self N 2)⟩ : Fin N) ≤
      Fin.rev ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self N 2)⟩ := by
    rw [Fin.le_def, Fin.val_rev]; change k.1 ≤ N - (k.1 + 1); have hk := k.2; omega
  dsimp only; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact mul_nonneg (ha k) (sub_nonneg.mpr (Tuple.monotone_sort X hle))

/-- Royston-transformed Shapiro–Wilk statistic `W = σ⁻¹ [1 - b² (σ² (N - 1))⁻¹]^lam`. -/
def shapiroWilkStat {N : ℕ} (σ lam : ℝ) (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ) : ℝ :=
  σ⁻¹ * (1 - shapiroWilkB a X ^ 2 * (σ ^ 2 * ((N : ℝ) - 1))⁻¹) ^ lam

theorem shapiroWilkStat_def {N : ℕ} (σ lam : ℝ) (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ) :
    shapiroWilkStat σ lam a X =
      σ⁻¹ * (1 - shapiroWilkB a X ^ 2 * (σ ^ 2 * ((N : ℝ) - 1))⁻¹) ^ lam := (rfl)

/-- Permutation invariance of `shapiroWilkStat` on unsorted samples. -/
@[simp, grind =]
theorem shapiroWilkStat_comp_perm {N : ℕ} (σ_scale lam : ℝ) (a : EuclideanSpace ℝ (Fin N))
    (X : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    shapiroWilkStat σ_scale lam a (X ∘ σ) = shapiroWilkStat σ_scale lam a X := by
  rw [shapiroWilkStat_def, shapiroWilkStat_def, shapiroWilkB_comp_perm]

/-- Dimensionless Shapiro–Wilk regression ratio `b² / ∑_i (X_i - X̄)²`. -/
def shapiroWilkRatio {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ) : ℝ :=
  shapiroWilkB a X ^ 2 / ∑ i : Fin N, (X i - ProbabilityTheory.sampleMean X) ^ 2

theorem shapiroWilkRatio_def {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ) :
    shapiroWilkRatio a X =
      shapiroWilkB a X ^ 2 / ∑ i : Fin N, (X i - ProbabilityTheory.sampleMean X) ^ 2 := (rfl)

/-- Permutation invariance of `shapiroWilkRatio` on unsorted samples. -/
@[simp, grind =]
theorem shapiroWilkRatio_comp_perm {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : shapiroWilkRatio a (X ∘ σ) = shapiroWilkRatio a X := by
  rw [shapiroWilkRatio_def, shapiroWilkRatio_def, shapiroWilkB_comp_perm,
    ProbabilityTheory.sampleMean_comp_equiv]
  exact congrArg _ (Equiv.sum_comp σ fun i ↦ (X i - ProbabilityTheory.sampleMean X) ^ 2)

theorem shapiroWilkRatio_nonneg {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (X : Fin N → ℝ) :
    0 ≤ shapiroWilkRatio a X := div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Location-scale invariance of `shapiroWilkRatio` under any nonzero affine transformation
`X_i ↦ c * X_i + d` (`c ≠ 0`). -/
theorem shapiroWilkRatio_affine {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) {c : ℝ} (hc : c ≠ 0)
    (d : ℝ) (X : Fin N → ℝ) : shapiroWilkRatio a (fun i ↦ c * X i + d) = shapiroWilkRatio a X := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [shapiroWilkRatio_def, shapiroWilkB_def]
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [shapiroWilkRatio_def, shapiroWilkB_affine_abs,
      ProbabilityTheory.sampleMean_add_const (fun i ↦ c * X i) d,
      ProbabilityTheory.sampleMean_const_mul c X, shapiroWilkRatio_def]
    have hden : (∑ i : Fin N, (c * X i + d - (c * ProbabilityTheory.sampleMean X + d)) ^ 2) =
        c ^ 2 * ∑ i : Fin N, (X i - ProbabilityTheory.sampleMean X) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hden, mul_pow, sq_abs, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-! ### 5. Subspace Angle Stopping Criterion and Structural Adaptation -/

/-- Set of normalized inner products `|⟪V x, W y⟫| / (‖V x‖ ‖W y‖)` between nonzero vectors in the
column spaces of `V : Matrix (Fin d) (Fin r₁) ℝ` and `W : Matrix (Fin d) (Fin r₂) ℝ`. -/
def subspaceCosSet {d r₁ r₂ : ℕ} (V : Matrix (Fin d) (Fin r₁) ℝ)
    (W : Matrix (Fin d) (Fin r₂) ℝ) : Set ℝ :=
  {c | ∃ (x : EuclideanSpace ℝ (Fin r₁)) (y : EuclideanSpace ℝ (Fin r₂)),
    V.toEuclideanLin x ≠ 0 ∧ W.toEuclideanLin y ≠ 0 ∧
    c = |⟪V.toEuclideanLin x, W.toEuclideanLin y⟫| /
      (‖V.toEuclideanLin x‖ * ‖W.toEuclideanLin y‖)}

theorem subspaceCosSet_def {d r₁ r₂ : ℕ} (V : Matrix (Fin d) (Fin r₁) ℝ)
    (W : Matrix (Fin d) (Fin r₂) ℝ) :
    subspaceCosSet V W =
      {c | ∃ (x : EuclideanSpace ℝ (Fin r₁)) (y : EuclideanSpace ℝ (Fin r₂)),
        V.toEuclideanLin x ≠ 0 ∧ W.toEuclideanLin y ≠ 0 ∧
        c = |⟪V.toEuclideanLin x, W.toEuclideanLin y⟫| /
          (‖V.toEuclideanLin x‖ * ‖W.toEuclideanLin y‖)} := (rfl)

/-- Supremum cosine `cos(θ) = sup (subspaceCosSet V W)` between the subspaces spanned by the
columns of `V` and `W`. -/
def subspaceCosMax {d r₁ r₂ : ℕ} (V : Matrix (Fin d) (Fin r₁) ℝ)
    (W : Matrix (Fin d) (Fin r₂) ℝ) : ℝ := sSup (subspaceCosSet V W)

theorem subspaceCosMax_def {d r₁ r₂ : ℕ} (V : Matrix (Fin d) (Fin r₁) ℝ)
    (W : Matrix (Fin d) (Fin r₂) ℝ) : subspaceCosMax V W = sSup (subspaceCosSet V W) := (rfl)

/-- Matrix bilinear form identity `⟪V x, W y⟫ = xᵀ (Vᵀ W) y`. -/
theorem inner_toEuclideanLin_eq_dotProduct_transpose_mul {d r₁ r₂ : ℕ}
    (V : Matrix (Fin d) (Fin r₁) ℝ) (W : Matrix (Fin d) (Fin r₂) ℝ)
    (x : EuclideanSpace ℝ (Fin r₁)) (y : EuclideanSpace ℝ (Fin r₂)) :
    ⟪V.toEuclideanLin x, W.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (Vᵀ * W) *ᵥ y.ofLp := by
  have hadj : LinearMap.adjoint V.toEuclideanLin = Vᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.adjoint_inner_right, hadj, PiLp.inner_apply]
  have hmul : (Vᵀ.toEuclideanLin (W.toEuclideanLin y)).ofLp = (Vᵀ * W) *ᵥ y.ofLp := by
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  simp only [RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin r₁, (Vᵀ.toEuclideanLin (W.toEuclideanLin y)).ofLp i * x.ofLp i) = _
  rw [hmul, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Every element of `subspaceCosSet V W` lies in `[0, 1]` by Cauchy–Schwarz. -/
theorem mem_Icc_of_mem_subspaceCosSet {d r₁ r₂ : ℕ} {V : Matrix (Fin d) (Fin r₁) ℝ}
    {W : Matrix (Fin d) (Fin r₂) ℝ} {c : ℝ} (hc : c ∈ subspaceCosSet V W) :
    c ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hc with ⟨x, y, hx, hy, rfl⟩
  have hnx : 0 < ‖V.toEuclideanLin x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖W.toEuclideanLin y‖ := norm_pos_iff.mpr hy
  refine ⟨div_nonneg (abs_nonneg _) (mul_nonneg hnx.le hny.le), ?_⟩
  rw [div_le_one (mul_pos hnx hny)]
  exact abs_real_inner_le_norm (V.toEuclideanLin x) (W.toEuclideanLin y)

theorem bddAbove_subspaceCosSet {d r₁ r₂ : ℕ} (V : Matrix (Fin d) (Fin r₁) ℝ)
    (W : Matrix (Fin d) (Fin r₂) ℝ) : BddAbove (subspaceCosSet V W) :=
  ⟨1, fun _ hc ↦ (mem_Icc_of_mem_subspaceCosSet hc).2⟩

/-- Nonnegativity `0 ≤ subspaceCosMax V W`. -/
theorem subspaceCosMax_nonneg {d r₁ r₂ : ℕ} (V : Matrix (Fin d) (Fin r₁) ℝ)
    (W : Matrix (Fin d) (Fin r₂) ℝ) : 0 ≤ subspaceCosMax V W := by
  rw [subspaceCosMax_def]
  rcases (subspaceCosSet V W).eq_empty_or_nonempty with hemp | ⟨c, hc⟩
  · rw [hemp, Real.sSup_empty]
  · exact (mem_Icc_of_mem_subspaceCosSet hc).1.trans (le_csSup (bddAbove_subspaceCosSet V W) hc)

/-- Cauchy–Schwarz upper bound `subspaceCosMax V W ≤ 1`. -/
theorem subspaceCosMax_le_one {d r₁ r₂ : ℕ} (V : Matrix (Fin d) (Fin r₁) ℝ)
    (W : Matrix (Fin d) (Fin r₂) ℝ) : subspaceCosMax V W ≤ 1 := by
  rw [subspaceCosMax_def]
  exact Real.sSup_le (fun _ hc ↦ (mem_Icc_of_mem_subspaceCosSet hc).2) zero_le_one

/-- Symmetry `subspaceCosMax V W = subspaceCosMax W V`. -/
theorem subspaceCosMax_comm {d r₁ r₂ : ℕ} (V : Matrix (Fin d) (Fin r₁) ℝ)
    (W : Matrix (Fin d) (Fin r₂) ℝ) : subspaceCosMax V W = subspaceCosMax W V := by
  rw [subspaceCosMax_def, subspaceCosMax_def]; congr 1; ext c
  exact ⟨fun ⟨x, y, hx, hy, hc⟩ ↦ ⟨y, x, hy, hx, by rw [hc, real_inner_comm, mul_comm ‖_‖]⟩,
    fun ⟨y, x, hy, hx, hc⟩ ↦ ⟨x, y, hx, hy, by rw [hc, real_inner_comm, mul_comm ‖_‖]⟩⟩

/-- Whenever the column spaces of `V` and `W` have nontrivial intersection, their maximum cosine
equals `1`. -/
theorem subspaceCosMax_eq_one_of_inf_ne_bot {d r₁ r₂ : ℕ}
    {V : Matrix (Fin d) (Fin r₁) ℝ} {W : Matrix (Fin d) (Fin r₂) ℝ}
    (hinter : (LinearMap.range V.toEuclideanLin) ⊓ (LinearMap.range W.toEuclideanLin) ≠ ⊥) :
    subspaceCosMax V W = 1 := by
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter
  rcases Submodule.mem_inf.mp hu_mem with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have h1_mem : (1 : ℝ) ∈ subspaceCosSet V W := by
    refine ⟨x, y, by rwa [hx], by rwa [hy], ?_⟩
    rw [hx, hy, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖u‖), ← sq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne))]
  exact le_antisymm (subspaceCosMax_le_one V W) (le_csSup (bddAbove_subspaceCosSet V W) h1_mem)

/-- Whenever the column spaces of `V` and `W` are mutually orthogonal, `subspaceCosMax V W = 0`. -/
theorem subspaceCosMax_eq_zero_of_orthogonal {d r₁ r₂ : ℕ}
    {V : Matrix (Fin d) (Fin r₁) ℝ} {W : Matrix (Fin d) (Fin r₂) ℝ}
    (horth : ∀ x y, ⟪V.toEuclideanLin x, W.toEuclideanLin y⟫ = 0) : subspaceCosMax V W = 0 := by
  refine le_antisymm ?_ (subspaceCosMax_nonneg V W)
  rw [subspaceCosMax_def]
  refine Real.sSup_le (fun c ⟨x, y, _, _, hc⟩ ↦ ?_) le_rfl
  rw [hc, horth x y, abs_zero, zero_div]

/-- Relative error improvement `(err_prev - err_next) / err_prev` between consecutive iterations. -/
def stoppingRelativeImprovement (err_prev err_next : ℝ) : ℝ := (err_prev - err_next) / err_prev

theorem stoppingRelativeImprovement_def (err_prev err_next : ℝ) :
    stoppingRelativeImprovement err_prev err_next = (err_prev - err_next) / err_prev := (rfl)

@[simp, grind =]
theorem stoppingRelativeImprovement_apply (err_prev err_next : ℝ) :
    stoppingRelativeImprovement err_prev err_next = (err_prev - err_next) / err_prev := (rfl)

/-- Iterative stopping criterion: `0 < err_prev` and relative improvement is strictly below `δ`,
written multiplicatively as `err_prev - err_next < δ * err_prev`. -/
def meetsStoppingCriterion (err_prev err_next δ : ℝ) : Prop :=
  0 < err_prev ∧ err_prev - err_next < δ * err_prev

theorem meetsStoppingCriterion_def (err_prev err_next δ : ℝ) :
    meetsStoppingCriterion err_prev err_next δ =
      (0 < err_prev ∧ err_prev - err_next < δ * err_prev) := (rfl)

@[simp, grind =]
theorem meetsStoppingCriterion_iff {err_prev err_next δ : ℝ} :
    meetsStoppingCriterion err_prev err_next δ ↔
      0 < err_prev ∧ err_prev - err_next < δ * err_prev := Iff.rfl

/-- Equivalence between `meetsStoppingCriterion` and `stoppingRelativeImprovement < δ` under
`0 < err_prev`. -/
theorem meetsStoppingCriterion_iff_stoppingRelativeImprovement {err_prev err_next δ : ℝ} :
    meetsStoppingCriterion err_prev err_next δ ↔
      0 < err_prev ∧ stoppingRelativeImprovement err_prev err_next < δ := by
  rw [meetsStoppingCriterion_iff, stoppingRelativeImprovement_def]
  exact and_congr_right fun hpos ↦ (div_lt_iff₀ hpos).symm

/-- Number `n = min(k * d, M - d)` of structurally adapted measurement directions used after `k`
completed iterations when `M` total directions are allocated in ambient dimension `d`. -/
def adaptationCount (k d M : ℕ) : ℕ := min (k * d) (M - d)

theorem adaptationCount_def (k d M : ℕ) : adaptationCount k d M = min (k * d) (M - d) := (rfl)

@[simp, grind =]
theorem adaptationCount_apply (k d M : ℕ) : adaptationCount k d M = min (k * d) (M - d) := (rfl)

theorem adaptationCount_le_sub (k d M : ℕ) : adaptationCount k d M ≤ M - d := Nat.min_le_right _ _

theorem adaptationCount_le_mul (k d M : ℕ) : adaptationCount k d M ≤ k * d := Nat.min_le_left _ _

theorem adaptationCount_le_total (k d M : ℕ) : adaptationCount k d M ≤ M :=
  (adaptationCount_le_sub k d M).trans (Nat.sub_le M d)

theorem adaptationCount_eq_mul_of_le {k d M : ℕ} (h : k * d ≤ M - d) :
    adaptationCount k d M = k * d := min_eq_left h

theorem adaptationCount_eq_sub_of_lt {k d M : ℕ} (h : M - d < k * d) :
    adaptationCount k d M = M - d := min_eq_right h.le

/-- Monotonicity of `adaptationCount k d M` in the iteration index `k`. -/
theorem adaptationCount_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (d M : ℕ) :
    adaptationCount k₁ d M ≤ adaptationCount k₂ d M :=
  min_le_min_right (M - d) (Nat.mul_le_mul_right d hk)

/-- Structurally adapted unnormalized measurement direction `∑_{s=1}^m z_s v̂_s` formed as a linear
combination of estimated reduced basis vectors `v_hat : Fin m → EuclideanSpace ℝ (Fin d)`. -/
def adaptedDirection {d m : ℕ} (v_hat : Fin m → EuclideanSpace ℝ (Fin d))
    (z : Fin m → ℝ) : EuclideanSpace ℝ (Fin d) := ∑ s : Fin m, z s • v_hat s

theorem adaptedDirection_def {d m : ℕ} (v_hat : Fin m → EuclideanSpace ℝ (Fin d))
    (z : Fin m → ℝ) : adaptedDirection v_hat z = ∑ s : Fin m, z s • v_hat s := (rfl)

@[simp, grind =]
theorem adaptedDirection_zero {d m : ℕ} (v_hat : Fin m → EuclideanSpace ℝ (Fin d)) :
    adaptedDirection v_hat 0 = 0 := by simp [adaptedDirection_def]

theorem adaptedDirection_add {d m : ℕ} (v_hat : Fin m → EuclideanSpace ℝ (Fin d))
    (z₁ z₂ : Fin m → ℝ) :
    adaptedDirection v_hat (z₁ + z₂) =
      adaptedDirection v_hat z₁ + adaptedDirection v_hat z₂ := by
  simp only [adaptedDirection_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem adaptedDirection_smul {d m : ℕ} (v_hat : Fin m → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (z : Fin m → ℝ) :
    adaptedDirection v_hat (c • z) = c • adaptedDirection v_hat z := by
  simp only [adaptedDirection_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Every structurally adapted direction `adaptedDirection v_hat z` belongs to the estimated
subspace `Submodule.span ℝ (Set.range v_hat)`. -/
theorem adaptedDirection_mem_span {d m : ℕ} (v_hat : Fin m → EuclideanSpace ℝ (Fin d))
    (z : Fin m → ℝ) : adaptedDirection v_hat z ∈ Submodule.span ℝ (Set.range v_hat) :=
  Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ (z s) (Submodule.subset_span ⟨s, rfl⟩)

/-- Unit-sphere normalization `v ↦ ‖v‖⁻¹ • v` applied to sampled and adapted directions. -/
def normalizeDirection {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖v‖⁻¹ • v

theorem normalizeDirection_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    normalizeDirection v = ‖v‖⁻¹ • v := (rfl)

theorem norm_normalizeDirection {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ‖normalizeDirection v‖ = 1 := by
  rw [normalizeDirection_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem normalizeDirection_adaptedDirection_mem_span {d m : ℕ}
    (v_hat : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) :
    normalizeDirection (adaptedDirection v_hat z) ∈ Submodule.span ℝ (Set.range v_hat) :=
  Submodule.smul_mem _ _ (adaptedDirection_mem_span v_hat z)

end Papers.arxiv_0904_0430
