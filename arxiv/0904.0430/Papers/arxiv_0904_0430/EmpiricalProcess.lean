module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmar Diederichs, Anatoli Juditsky,
   Vladimir Spokoiny, Christof Schuette, "Sparse NonGaussian Component Analysis",
   arXiv:0904.0430 (v1), https://arxiv.org/abs/0904.0430. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_0904_0430.TargetSubspace
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Empirical Process Concentration and Dyadic Chaining

This module formalizes the scalar empirical process concentration theory from Appendix B.1
(Lemma 1) of `arXiv:0904.0430v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0904.0430».unitBall`, `Papers.«arxiv-0904.0430».chainingEntropyConst`,
  `Papers.«arxiv-0904.0430».empiricalZetaDiff`, `Papers.«arxiv-0904.0430».vecEmpiricalZeta`, and
  `Papers.«arxiv-0904.0430».empiricalZetaBound` — empirical process increment and vector
  definitions built on `ProbabilityTheory.empiricalExpectation` and
  `ProbabilityTheory.empiricalProcessOfFintype`, dyadic chaining entropy constant `4 d log 2`,
  and covariance bounds using the canonical `TauCeti.covMatrix` carrier.
* `Papers.«arxiv-0904.0430».exp_sub_one_sub_le_quad` and
  `Papers.«arxiv-0904.0430».bernsteinLambdaStar` — pointwise Bennett–Bernstein exponential bound
  and explicit sub-Gaussian scale `λ*_1(n₀, M)`.
* `Papers.«arxiv-0904.0430».log_mgf_empiricalZeta_le`,
  `Papers.«arxiv-0904.0430».log_mgf_sup_empiricalZetaDiff_le`, and
  `Papers.«arxiv-0904.0430».prob_sup_empiricalZeta_ge_le` — point cumulant bound, dyadic chaining
  supremum cumulant bound with exact constant `4 d log 2`, and scalar tail bound.

## Source correspondence

* Appendix B.1, Lemma 1 and Eqs. (B.12)–(B.14): `unitBall`, `chainingEntropyConst`,
  `empiricalZetaDiff`, `vecEmpiricalZeta`, `empiricalZetaBound`, `log_mgf_empiricalZeta_le`,
  `log_mgf_sup_empiricalZetaDiff_le`, `prob_sup_empiricalZeta_ge_le`.

## Formalization notes

* In Appendix B.1, Lemma 1 of `arXiv:0904.0430v1`, second-moment `Var`/`Cov` bounds alone do not
  guarantee finite exponential moments or a uniform sub-Gaussian scale without a uniform
  boundedness / sub-exponential envelope, and the range `λ ≤ λ*_1 √N` requires positivity
  `0 < λ ≤ λ*_1 √N`. Counterexamples are formalized in
  `Papers/arxiv-0904.0430/EmpiricalCounterexamples.lean` (see
  `Papers/arxiv-0904.0430/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Gradient Matrix

namespace Papers.arxiv_0904_0430

/-! ### 1. Empirical Process Definitions and Euclidean Covariance Matrix -/

/-- Closed Euclidean unit ball `ℬ_d = {w ∈ ℝ^d : ‖w‖ ≤ 1}`. -/
def unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1

theorem unitBall_def (d : ℕ) :
    unitBall d = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := (rfl)

@[simp, grind =]
theorem mem_unitBall_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ unitBall d ↔ ‖w‖ ≤ 1 := by
  rw [unitBall_def, Metric.mem_closedBall, dist_zero_right]

theorem zero_mem_unitBall (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitBall d := by simp
theorem convex_unitBall (d : ℕ) : Convex ℝ (unitBall d) := convex_closedBall 0 1
theorem isCompact_unitBall (d : ℕ) : IsCompact (unitBall d) := isCompact_closedBall 0 1

/-- Local ball `B(r, w₀) ∩ ℬ_d` inside the Euclidean unit ball. -/
def localBall (d : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall w₀ r ∩ unitBall d

theorem localBall_def (d : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    localBall d w₀ r = Metric.closedBall w₀ r ∩ unitBall d := (rfl)

@[simp, grind =]
theorem mem_localBall_iff {d : ℕ} {w₀ w : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    w ∈ localBall d w₀ r ↔ ‖w - w₀‖ ≤ r ∧ ‖w‖ ≤ 1 := by
  rw [localBall_def, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, mem_unitBall_iff]

@[simp, grind =]
theorem localBall_zero_one (d : ℕ) : localBall d 0 1 = unitBall d := Set.inter_self _

/-- Dyadic chaining entropy constant `𝔢_d = 4 d log 2`. -/
def chainingEntropyConst (d : ℕ) : ℝ := 4 * (d : ℝ) * Real.log 2

theorem chainingEntropyConst_def (d : ℕ) :
    chainingEntropyConst d = 4 * (d : ℝ) * Real.log 2 := (rfl)

theorem chainingEntropyConst_nonneg (d : ℕ) : 0 ≤ chainingEntropyConst d := by
  rw [chainingEntropyConst_def]; positivity

/-- Increment `ζ(w, w') = ζ(w) - ζ(w')` of the normalized empirical process
`ProbabilityTheory.empiricalProcessOfFintype`. -/
def empiricalZetaDiff {d N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (w w' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalProcessOfFintype μ X (q w) - empiricalProcessOfFintype μ X (q w')

theorem empiricalZetaDiff_def {d N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (w w' : EuclideanSpace ℝ (Fin d)) :
    empiricalZetaDiff μ q X w w' =
      empiricalProcessOfFintype μ X (q w) - empiricalProcessOfFintype μ X (q w') := (rfl)

@[simp, grind =]
theorem empiricalZetaDiff_self {d N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    empiricalZetaDiff μ q X w w = 0 := sub_self _

/-- Vector-valued normalized empirical process `ζ(w) ∈ ℝ^d` for `q : ℝ^d → ℝ^d → ℝ^d`. -/
def vecEmpiricalZeta {d N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Real.sqrt N • ((N : ℝ)⁻¹ • (∑ i : Fin N, q w (X i)) - ∫ x, q w x ∂μ)

theorem vecEmpiricalZeta_def {d N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    vecEmpiricalZeta μ q X w =
      Real.sqrt N • ((N : ℝ)⁻¹ • (∑ i : Fin N, q w (X i)) - ∫ x, q w x ∂μ) := (rfl)

/-- Coordinate evaluation of `vecEmpiricalZeta` when `q w` is `μ`-integrable. -/
theorem vecEmpiricalZeta_apply {d N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (q w) μ) (j : Fin d) :
    vecEmpiricalZeta μ q X w j =
      empiricalProcessOfFintype μ X (fun x ↦ q w x j) := by
  have hj : (∫ x, q w x ∂μ) j = ∫ x, q w x j ∂μ :=
    ((EuclideanSpace.proj j).integral_comp_comm hint).symm
  rw [vecEmpiricalZeta_def, empiricalProcessOfFintype_def, empiricalExpectation_def,
    Fintype.card_fin]
  simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, hj]

/-- Combined cumulant-entropy bound `𝔷(λ) = n₀ (q*/2 + 2 q*) λ^2 + 𝔢_d`. -/
def empiricalZetaBound (n₀ q_star : ℝ) (d : ℕ) (lam : ℝ) : ℝ :=
  n₀ * (q_star / 2 + 2 * q_star) * lam ^ 2 + chainingEntropyConst d

theorem empiricalZetaBound_def (n₀ q_star : ℝ) (d : ℕ) (lam : ℝ) :
    empiricalZetaBound n₀ q_star d lam =
      n₀ * (q_star / 2 + 2 * q_star) * lam ^ 2 + chainingEntropyConst d := (rfl)

@[simp, grind =]
theorem empiricalZetaBound_apply (n₀ q_star : ℝ) (d : ℕ) (lam : ℝ) :
    empiricalZetaBound n₀ q_star d lam =
      n₀ * (q_star / 2 + 2 * q_star) * lam ^ 2 + chainingEntropyConst d := (rfl)

/-- Dot-product expansion of `xᵀ (c I - A) x` as `c ‖x‖^2 - ⟪x, A x⟫`. -/
private theorem dotProduct_sub_smul_one_eq {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    star u.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin d) (Fin d) ℝ) - A) *ᵥ u.ofLp) =
      c * ‖u‖ ^ 2 - ⟪u, A.toEuclideanLin u⟫ := by
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h1 : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, sq]
  have h2 : u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = ⟪u, A.toEuclideanLin u⟫ := by
    rw [PiLp.inner_apply]
    simp only [Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2]

/-- Quadratic-form characterization `⟪u, (TauCeti.covMatrix (μ.map V)) u⟫ = Var_μ[⟪u, V⟫]`. -/
theorem inner_covMatrix_map_toEuclideanLin {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : MemLp V 2 μ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (TauCeti.covMatrix (μ.map V)).toEuclideanLin u⟫ =
      ProbabilityTheory.variance (fun x ↦ ⟪u, V x⟫) μ := by
  have hVm : AEMeasurable V μ := hV.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (μ.map V) := (memLp_map_measure_iff aestronglyMeasurable_id hVm).2 hV
  have hu_map : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫) (μ.map V) :=
    (innerSL ℝ u).continuous.measurable.aemeasurable
  rw [← TauCeti.covarianceBilin_eq_covMatrix (μ.map V) hmap u u,
    ProbabilityTheory.covarianceBilin_apply_eq_cov hmap u u,
    ProbabilityTheory.covariance_self hu_map,
    ProbabilityTheory.variance_map hu_map hVm]
  rfl

/-- Matrix Loewner domination `TauCeti.covMatrix (μ.map V) ≼ q* I` implies
`Var_μ[⟪u, V(X)⟫] ≤ q* ‖u‖^2`. -/
theorem variance_inner_le_of_posSemidef_sub_covMatrix {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_star : ℝ}
    (hV : MemLp V 2 μ)
    (hcov : (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) - TauCeti.covMatrix (μ.map V)).PosSemidef)
    (u : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.variance (fun x ↦ ⟪u, V x⟫) μ ≤ q_star * ‖u‖ ^ 2 := by
  rw [← inner_covMatrix_map_toEuclideanLin hV u]
  have hpsd := hcov.dotProduct_mulVec_nonneg u.ofLp
  rw [dotProduct_sub_smul_one_eq] at hpsd; linarith

theorem nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h
  have h1 : μ Set.univ = 1 := measure_univ
  have hu : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ h ⟨x⟩
  rw [hu, measure_empty] at h1
  exact zero_ne_one h1

/-- Uniform boundedness `|g(x)| ≤ M` on a probability space yields `g ∈ L²(μ)` and
`Var_μ[g] ≤ M^2`. -/
theorem variance_le_sq_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {M : ℝ} (hg : AEStronglyMeasurable g μ)
    (hbdd : ∀ x, |g x| ≤ M) :
    MemLp g 2 μ ∧ ProbabilityTheory.variance g μ ≤ M ^ 2 := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbdd x₀)
  have hmem : MemLp g 2 μ := MemLp.of_bound hg M (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]; exact hbdd x)
  refine ⟨hmem, (ProbabilityTheory.variance_le_expectation_sq hmem.aestronglyMeasurable).trans ?_⟩
  calc ∫ x, (g ^ 2) x ∂μ ≤ ∫ _ : Ω, M ^ 2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg (g x)) (integrable_const (M ^ 2))
          (ae_of_all _ fun x ↦ by
            simpa [Pi.pow_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg (g x)) (hbdd x) 2)
    _ = M ^ 2 := by simp

/-- Uniform norm bound `‖V(x)‖ ≤ M` on a probability space yields `V ∈ L²(μ)` and
`TauCeti.covMatrix (μ.map V) ≼ M^2 I`. -/
theorem posSemidef_sub_covMatrix_of_norm_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hV : AEStronglyMeasurable V μ) (hbdd : ∀ x, ‖V x‖ ≤ M) :
    MemLp V 2 μ ∧
      ((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) - TauCeti.covMatrix (μ.map V)).PosSemidef := by
  have hmem : MemLp V 2 μ := MemLp.of_bound hV M (ae_of_all _ hbdd)
  refine ⟨hmem, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
    ((Matrix.isSymm_one.smul (M ^ 2)).sub (TauCeti.isHermitian_covMatrix (μ.map V)).isSymm),
    fun v ↦ ?_⟩⟩
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  change 0 ≤ star u.ofLp ⬝ᵥ
    (((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) - TauCeti.covMatrix (μ.map V)) *ᵥ u.ofLp)
  rw [dotProduct_sub_smul_one_eq, inner_covMatrix_map_toEuclideanLin hmem u]
  have hmeas_u : AEStronglyMeasurable (fun x ↦ ⟪u, V x⟫) μ :=
    (innerSL ℝ u).continuous.comp_aestronglyMeasurable hV
  have hvar_le := (variance_le_sq_of_abs_le hmeas_u fun x ↦
    (abs_real_inner_le_norm u (V x)).trans (mul_le_mul_of_nonneg_left (hbdd x) (norm_nonneg u))).2
  nlinarith

/-! ### 2. Pointwise Bennett–Bernstein MGF Bound and Chord Increment Inequality -/

/-- Pointwise Bennett–Bernstein exponential bound: for `n₀ > 1` and `u ≤ 3 (1 - n₀⁻¹)`,
`exp u - 1 - u ≤ (n₀ / 2) u^2`. -/
theorem exp_sub_one_sub_le_quad {n₀ u : ℝ} (hn₀ : 1 < n₀) (hu : u ≤ 3 * (1 - n₀⁻¹)) :
    Real.exp u - 1 - u ≤ (n₀ / 2) * u ^ 2 := by
  have hn₀_pos : 0 < n₀ := zero_lt_one.trans hn₀
  have hinv_lt : n₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn₀
  set c : ℝ := 3 * (1 - n₀⁻¹)
  have h := Real.exp_le_one_add_add_sq_div_of_le hu (by positivity)
    (by linarith [inv_pos.mpr hn₀_pos] : c < 3)
  rw [show 2 * (1 - c / 3) = 2 * n₀⁻¹ by simp only [c]; ring, div_eq_mul_inv, mul_inv, inv_inv] at h
  linarith

/-- Explicit Bernstein scale `λ*_1(n₀, M) = 3 (n₀ - 1) / (4 max(M, 1) n₀)`. -/
def bernsteinLambdaStar (n₀ M : ℝ) : ℝ := 3 * (n₀ - 1) / (4 * max M 1 * n₀)

theorem bernsteinLambdaStar_def (n₀ M : ℝ) :
    bernsteinLambdaStar n₀ M = 3 * (n₀ - 1) / (4 * max M 1 * n₀) := (rfl)

theorem bernsteinLambdaStar_pos {n₀ : ℝ} (hn₀ : 1 < n₀) (M : ℝ) :
    0 < bernsteinLambdaStar n₀ M := by
  rw [bernsteinLambdaStar_def]
  have : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have : 0 < n₀ - 1 := sub_pos.mpr hn₀
  have : 0 < n₀ := zero_lt_one.trans hn₀
  positivity

private theorem abs_empiricalZeta_le {d N : ℕ} (hN : 1 ≤ N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : AEStronglyMeasurable g μ)
    {M : ℝ} (hbdd : ∀ x, |g x| ≤ M) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (|∫ y, g y ∂μ| ≤ max M 1) ∧
      |empiricalProcessOfFintype μ X g| ≤ Real.sqrt N * (2 * max M 1) := by
  have hN_pos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN))
  have hM_le : ∀ x, |g x| ≤ max M 1 := fun x ↦ (hbdd x).trans (le_max_left M 1)
  have hgi : Integrable g μ := (variance_le_sq_of_abs_le hg_meas hM_le).1.integrable one_le_two
  have hmean_le : |∫ y, g y ∂μ| ≤ max M 1 :=
    abs_integral_le_integral_abs.trans
      ((integral_mono hgi.abs (integrable_const _) hM_le).trans_eq (by simp))
  have havg_le : |empiricalExpectation X g| ≤ max M 1 := by
    rw [empiricalExpectation_def, Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, g (X i)|
        ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, max M 1 := mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ hM_le _))
          (by positivity)
      _ = max M 1 := by simp [inv_mul_cancel_left₀ hN_pos.ne']
  refine ⟨hmean_le, ?_⟩
  rw [empiricalProcessOfFintype_def, Fintype.card_fin, abs_mul, abs_of_nonneg (Real.sqrt_nonneg N)]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans ((add_le_add havg_le hmean_le).trans_eq (by ring))) (Real.sqrt_nonneg N)

/-- Single-observation centered MGF bound under variance `≤ q*` and centered range `≤ B`. -/
theorem integral_exp_centered_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {n₀ q_star B t : ℝ}
    (hg : MemLp g 2 μ) (hvar : ProbabilityTheory.variance g μ ≤ q_star)
    (hn₀ : 1 < n₀) (hB : 0 < B) (hbdd : ∀ x, |g x - ∫ y, g y ∂μ| ≤ B)
    (ht0 : 0 ≤ t) (ht : t ≤ 3 * (n₀ - 1) / (B * n₀)) :
    ∫ x, Real.exp (t * (g x - ∫ y, g y ∂μ)) ∂μ ≤ Real.exp (n₀ * q_star * t ^ 2 / 2) := by
  set m := ∫ y, g y ∂μ
  have hn₀_pos : 0 < n₀ := zero_lt_one.trans hn₀
  have hgi : Integrable g μ := hg.integrable one_le_two
  have hexp_int : Integrable (fun x ↦ Real.exp (t * (g x - m))) μ :=
    ProbabilityTheory.integrable_exp_mul_of_le t B ht0
      (hg.aestronglyMeasurable.aemeasurable.sub_const m)
      (ae_of_all _ fun x ↦ (le_abs_self _).trans (hbdd x))
  have hsq_int : Integrable (fun x ↦ (g x - m) ^ 2) μ := (hg.sub (memLp_const m)).integrable_sq
  have hlin_int : Integrable (fun x ↦ t * (g x - m)) μ := (hgi.sub (integrable_const m)).const_mul t
  have hpt : ∀ x, Real.exp (t * (g x - m)) ≤
      1 + t * (g x - m) + (n₀ * t ^ 2 / 2) * (g x - m) ^ 2 := fun x ↦ by
    have hu : t * (g x - m) ≤ 3 * (1 - n₀⁻¹) := by
      calc t * (g x - m) ≤ t * |g x - m| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0
        _ ≤ (3 * (n₀ - 1) / (B * n₀)) * B :=
            mul_le_mul ht (hbdd x) (abs_nonneg _) (by positivity)
        _ = 3 * (1 - n₀⁻¹) := by field_simp
    linarith [exp_sub_one_sub_le_quad hn₀ hu,
      show (n₀ / 2) * (t * (g x - m)) ^ 2 = (n₀ * t ^ 2 / 2) * (g x - m) ^ 2 by ring]
  have h1_lin : Integrable (fun x ↦ (1 : ℝ) + t * (g x - m)) μ :=
    (integrable_const (1 : ℝ)).add hlin_int
  have hquad_int : Integrable (fun x ↦ (n₀ * t ^ 2 / 2) * (g x - m) ^ 2) μ :=
    hsq_int.const_mul (n₀ * t ^ 2 / 2)
  have hmean0 : ∫ x, (g x - m) ∂μ = 0 := by
    rw [integral_sub hgi (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hvar_eq : ∫ x, (g x - m) ^ 2 ∂μ = ProbabilityTheory.variance g μ :=
    (ProbabilityTheory.variance_eq_integral hg.aestronglyMeasurable.aemeasurable).symm
  calc ∫ x, Real.exp (t * (g x - m)) ∂μ
      ≤ ∫ x, (1 + t * (g x - m) + (n₀ * t ^ 2 / 2) * (g x - m) ^ 2) ∂μ :=
        integral_mono hexp_int (h1_lin.add hquad_int) hpt
    _ = 1 + (n₀ * t ^ 2 / 2) * ProbabilityTheory.variance g μ := by
        rw [integral_add h1_lin hquad_int, integral_add (integrable_const (1 : ℝ)) hlin_int,
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hmean0,
          mul_zero, add_zero, integral_const_mul, hvar_eq]
    _ ≤ 1 + n₀ * q_star * t ^ 2 / 2 := by nlinarith [show 0 ≤ n₀ * t ^ 2 / 2 by positivity]
    _ ≤ Real.exp (n₀ * q_star * t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (n₀ * q_star * t ^ 2 / 2)]

section IIDProcess
variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]

/-- Multi-observation i.i.d. MGF bound for `ProbabilityTheory.empiricalProcessOfFintype` up to
`2 * bernsteinLambdaStar n₀ M * √N` (covering both point evaluations at `λ` and dyadic chaining
edges at `2 λ`). -/
theorem mgf_empiricalZeta_le_of_le_two_mul
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M t : ℝ} (hn₀ : 1 < n₀)
    (hg_meas : Measurable g)
    (hvar : ProbabilityTheory.variance g μ ≤ q_star) (hbdd : ∀ x, |g x| ≤ M)
    (ht0 : 0 ≤ t) (ht : t ≤ 2 * bernsteinLambdaStar n₀ M * Real.sqrt N) :
    Integrable (fun a ↦ Real.exp (t * empiricalProcessOfFintype μ (fun i ↦ X i a) g)) P ∧
      (∫ a, Real.exp (t * empiricalProcessOfFintype μ (fun i ↦ X i a) g) ∂P) ≤
        Real.exp (n₀ * q_star * t ^ 2 / 2) := by
  have hN_pos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN))
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  set B : ℝ := 2 * max M 1
  have hM_le : ∀ x, |g x| ≤ max M 1 := fun x ↦ (hbdd x).trans (le_max_left M 1)
  have hq_mem : MemLp g 2 μ := (variance_le_sq_of_abs_le hg_meas.aestronglyMeasurable hM_le).1
  have hmean_le : |∫ y, g y ∂μ| ≤ max M 1 :=
    (abs_empiricalZeta_le hN hg_meas.aestronglyMeasurable hbdd (fun _ ↦ 0)).1
  have hcent_bdd : ∀ x, |g x - ∫ y, g y ∂μ| ≤ B := fun x ↦
    (abs_sub _ _).trans ((add_le_add (hM_le x) hmean_le).trans_eq (by ring))
  set s : ℝ := t / Real.sqrt N
  have hs0 : 0 ≤ s := div_nonneg ht0 hsqrtN_pos.le
  have hs_le : s ≤ 3 * (n₀ - 1) / (B * n₀) :=
    ((div_le_iff₀ hsqrtN_pos).mpr ht).trans_eq (by
      rw [bernsteinLambdaStar_def]; simp only [B]; ring)
  let g_cent : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g x - ∫ y, g y ∂μ
  have hg_cent_meas : Measurable g_cent := hg_meas.sub measurable_const
  let Y : Fin N → Ω → ℝ := fun i a ↦ g_cent (X i a)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hg_cent_meas.comp (hX_meas i)
  have hY_indep : ProbabilityTheory.iIndepFun Y P :=
    hX_indep.comp (fun _ ↦ g_cent) (fun _ ↦ hg_cent_meas)
  have hsum_eq :
      ∀ a, t * empiricalProcessOfFintype μ (fun i ↦ X i a) g = s * ∑ i : Fin N, Y i a :=
    fun a ↦ by
      rw [empiricalProcessOfFintype_def, empiricalExpectation_def, Fintype.card_fin]
      have hcard : ∑ i : Fin N, g_cent (X i a) =
          (∑ i : Fin N, g (X i a)) - (N : ℝ) * ∫ x, g x ∂μ := by
        simp [g_cent, Finset.sum_sub_distrib]
      simp only [Y, s]; rw [hcard]
      field_simp [hN_pos.ne', hsqrtN_pos.ne']; rw [Real.sq_sqrt hN_pos.le]
  have h_int_sum :
      Integrable (fun a ↦ Real.exp (t * empiricalProcessOfFintype μ (fun i ↦ X i a) g)) P := by
    refine ProbabilityTheory.integrable_exp_mul_of_le t (Real.sqrt N * B) ht0 ?_
      (ae_of_all _ fun a ↦ (le_abs_self _).trans
        (abs_empiricalZeta_le hN hg_meas.aestronglyMeasurable hbdd (fun i ↦ X i a)).2)
    exact ((measurable_empiricalProcessOfFintype μ hg_meas).comp
      (measurable_pi_iff.mpr hX_meas)).aemeasurable
  refine ⟨h_int_sum, ?_⟩
  have hmgf_eq :
      (∫ a, Real.exp (t * empiricalProcessOfFintype μ (fun i ↦ X i a) g) ∂P) =
        ProbabilityTheory.mgf (∑ i ∈ Finset.univ, Y i) P s := by
    rw [ProbabilityTheory.mgf]
    exact integral_congr_ae (ae_of_all _ fun a ↦ by dsimp only; rw [Finset.sum_apply, hsum_eq a])
  rw [hmgf_eq, hY_indep.mgf_sum hY_meas Finset.univ]
  have hfactor : ∀ i : Fin N, ProbabilityTheory.mgf (Y i) P s ≤
      Real.exp (n₀ * q_star * s ^ 2 / 2) := fun i ↦ by
    have hmap : ProbabilityTheory.mgf (Y i) P s = ∫ x, Real.exp (s * g_cent x) ∂μ := by
      rw [ProbabilityTheory.mgf, ← hX_law i, integral_map (hX_meas i).aemeasurable
        ((hg_cent_meas.const_mul s).exp).aestronglyMeasurable]
    rw [hmap]
    exact integral_exp_centered_le hq_mem hvar hn₀ (by positivity) hcent_bdd hs0 hs_le
  calc ∏ i ∈ Finset.univ, ProbabilityTheory.mgf (Y i) P s
      ≤ ∏ _ ∈ (Finset.univ : Finset (Fin N)), Real.exp (n₀ * q_star * s ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ ProbabilityTheory.mgf_nonneg) fun i _ ↦ hfactor i
    _ = Real.exp ((N : ℝ) * (n₀ * q_star * s ^ 2 / 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    _ = Real.exp (n₀ * q_star * t ^ 2 / 2) := by
        congr 1; simp only [s, div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']

/-- Pointwise cumulant bound `log 𝔼[exp(λ ζ(w₀))] ≤ n₀ q* λ^2 / 2` for
`0 ≤ λ ≤ bernsteinLambdaStar n₀ M * √N`. -/
theorem log_mgf_empiricalZeta_le
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam : ℝ} (hn₀ : 1 < n₀)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hq_meas : Measurable (q w₀))
    (hvar : ProbabilityTheory.variance (q w₀) μ ≤ q_star) (hbdd : ∀ x, |q w₀ x| ≤ M)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N) :
    Real.log (∫ a, Real.exp (lam * empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₀)) ∂P) ≤
      n₀ * q_star * lam ^ 2 / 2 := by
  have hlam2 : lam ≤ 2 * bernsteinLambdaStar n₀ M * Real.sqrt N := by
    nlinarith [mul_nonneg (bernsteinLambdaStar_pos hn₀ M).le (Real.sqrt_nonneg N)]
  obtain ⟨hint, hle⟩ := mgf_empiricalZeta_le_of_le_two_mul hN hX_meas hX_indep hX_law hn₀
    hq_meas hvar hbdd hlam0 hlam2
  exact (Real.log_le_iff_le_exp (ProbabilityTheory.mgf_pos hint)).mpr hle

private theorem isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- Chord/segment increment MGF bound: for `w₁, w₂ ∈ unitBall d` and
`0 ≤ t ≤ 2 * bernsteinLambdaStar n₀ M * √N`,
`𝔼[exp(t * (ζ(w₂) - ζ(w₁)) / ‖w₂ - w₁‖)] ≤ exp(n₀ q* t^2 / 2)`. -/
theorem mgf_chord_empiricalZeta_le
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M t : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq_int : ∀ w ∈ unitBall d, Integrable (q w) μ)
    (hq_diff : ∀ x, ContDiff ℝ 1 (fun w ↦ q w x))
    (hgrad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun w ↦ q w p.2) p.1))
    (hcov : ∀ w ∈ unitBall d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x, ‖∇ (fun w' ↦ q w' x) w‖ ≤ M)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ unitBall d) (hw₂ : w₂ ∈ unitBall d)
    (ht0 : 0 ≤ t) (ht : t ≤ 2 * bernsteinLambdaStar n₀ M * Real.sqrt N) :
    Integrable (fun a ↦ Real.exp (t *
      ((empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
        empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖))) P ∧
    (∫ a, Real.exp (t *
      ((empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
        empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖)) ∂P) ≤
      Real.exp (n₀ * q_star * t ^ 2 / 2) := by
  by_cases hne : w₂ = w₁
  · subst hne
    simp only [sub_self, zero_div, mul_zero, Real.exp_zero, integrable_const, integral_const,
      probReal_univ, smul_eq_mul, one_mul, true_and]
    exact Real.one_le_exp (by positivity)
  have hdist_pos : 0 < ‖w₂ - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u : EuclideanSpace ℝ (Fin d) := (‖w₂ - w₁‖)⁻¹ • (w₂ - w₁)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdist_pos),
      inv_mul_cancel₀ hdist_pos.ne']
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ w₁ + s • (w₂ - w₁)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ unitBall d := fun s hs ↦ by
    have hconv : γ s = (1 - s) • w₁ + s • w₂ := by simp only [γ, sub_smul, one_smul, smul_sub]; abel
    exact hconv ▸ convex_unitBall d hw₁ hw₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_restrict_Icc_zero_one
  let q_dir : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w x ↦ ⟪u, ∇ (fun w' ↦ q w' x) w⟫
  let K_dir : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ q_dir (γ s) x
  have hK_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ K_dir p.1 p.2) :=
    continuous_const.inner (hgrad_cont.comp ((hγ_cont.comp continuous_fst).prodMk continuous_snd))
  have hK_bdd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, |K_dir s x| ≤ M := fun s hs x ↦ by
    calc |⟪u, ∇ (fun w' ↦ q w' x) (γ s)⟫|
        ≤ ‖u‖ * ‖∇ (fun w' ↦ q w' x) (γ s)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * M := by
          rw [hu_norm]; exact mul_le_mul_of_nonneg_left (hgrad_bdd _ (hγ_mem _ hs) _) zero_le_one
      _ = M := one_mul M
  have hftc : ∀ x, (q w₂ x - q w₁ x) / ‖w₂ - w₁‖ = ∫ s, K_dir s x ∂ν := fun x ↦ by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r ↦ q (γ r) x) ⟪w₂ - w₁, ∇ (fun w' ↦ q w' x) (γ s)⟫ s := fun s _ ↦ by
      have hγd : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ (w₂ - w₁)) s := by
        simpa [γ] using (((hasDerivAt_id s).smul_const (w₂ - w₁)).const_add w₁).hasFDerivAt
      refine ((((hq_diff x).differentiable one_ne_zero (γ s)).hasFDerivAt.comp s hγd).hasDerivAt
        ).congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, ← inner_gradient_left]
      exact real_inner_comm _ _
    have hcont_line : Continuous (fun s ↦ ⟪w₂ - w₁, ∇ (fun w' ↦ q w' x) (γ s)⟫) :=
      continuous_const.inner (hgrad_cont.comp (hγ_cont.prodMk continuous_const))
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_line.intervalIntegrable 0 1)
    simp only [γ, zero_smul, add_zero, one_smul, add_sub_cancel] at hsub
    rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    change (∫ s, ⟪w₂ - w₁, ∇ (fun w' ↦ q w' x) (γ s)⟫ ∂ν) / ‖w₂ - w₁‖ = ∫ s, K_dir s x ∂ν
    rw [div_eq_inv_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only [u, K_dir, q_dir]; rw [real_inner_smul_left])
  have hK_prod_int : Integrable (Function.uncurry K_dir) (ν.prod μ) := by
    refine Integrable.of_mem_Icc (-M) M hK_cont.measurable.aemeasurable ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Icc)] with p hp using abs_le.mp (hK_bdd p.1 hp p.2)
  let G : ℝ → Ω → ℝ := fun s a ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q_dir (γ s))
  have hmean_int : Integrable (fun s ↦ ∫ x, K_dir s x ∂μ) ν := hK_prod_int.integral_prod_left
  have hsample_int : ∀ a (i : Fin N), Integrable (fun s ↦ K_dir s (X i a)) ν := fun a i ↦
    (hK_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hG_s_int : ∀ a, Integrable (fun s ↦ G s a) ν := fun a ↦ by
    simpa only [G, q_dir, K_dir, empiricalProcessOfFintype_def, empiricalExpectation_def,
      Fintype.card_fin, Pi.sub_apply] using
      (((integrable_finsetSum Finset.univ fun i _ ↦ hsample_int a i).const_mul (N : ℝ)⁻¹).sub
        hmean_int).const_mul (Real.sqrt N)
  have hzeta_eq : ∀ a,
      (empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
        empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖ =
        ∫ s, G s a ∂ν := fun a ↦ by
    have hmean_swap : ((∫ x, q w₂ x ∂μ) - ∫ x, q w₁ x ∂μ) / ‖w₂ - w₁‖ =
        ∫ s, (∫ x, K_dir s x ∂μ) ∂ν := by
      rw [← integral_sub (hq_int w₂ hw₂) (hq_int w₁ hw₁), ← integral_div]
      simp_rw [hftc]; exact (integral_integral_swap hK_prod_int).symm
    have havg_swap : (empiricalExpectation (fun i ↦ X i a) (q w₂) -
        empiricalExpectation (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖ =
        ∫ s, ((N : ℝ)⁻¹ * ∑ i : Fin N, K_dir s (X i a)) ∂ν := by
      rw [empiricalExpectation_def, empiricalExpectation_def, Fintype.card_fin, ← mul_sub,
        mul_div_assoc, ← Finset.sum_sub_distrib, Finset.sum_div]
      simp_rw [hftc]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hsample_int a i, ← integral_const_mul]
    have hdiff : (empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
        empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖ =
        Real.sqrt N * (((empiricalExpectation (fun i ↦ X i a) (q w₂) -
          empiricalExpectation (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖) -
          (((∫ x, q w₂ x ∂μ) - ∫ x, q w₁ x ∂μ) / ‖w₂ - w₁‖)) := by
      rw [empiricalProcessOfFintype_def, empiricalProcessOfFintype_def, Fintype.card_fin]; ring
    rw [hdiff, havg_swap, hmean_swap, ← integral_sub
      ((integrable_finsetSum Finset.univ fun i _ ↦ hsample_int a i).const_mul _) hmean_int,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      simp [G, K_dir, empiricalProcessOfFintype_def, empiricalExpectation_def])
  have hmean_meas : Measurable (fun s ↦ ∫ x, K_dir s x ∂μ) :=
    (hK_cont.measurable.stronglyMeasurable.integral_prod_right').measurable
  have hG_meas : Measurable (Function.uncurry G) := by
    have heq : Function.uncurry G = fun p : ℝ × Ω ↦ Real.sqrt N *
        (((N : ℝ)⁻¹ * ∑ i : Fin N, K_dir p.1 (X i p.2)) - ∫ x, K_dir p.1 x ∂μ) := by
      ext ⟨s, a⟩
      simp [G, K_dir, empiricalProcessOfFintype_def, empiricalExpectation_def]
    rw [heq]
    exact (((Finset.measurable_sum Finset.univ fun i _ ↦
      hK_cont.measurable.comp (measurable_fst.prodMk ((hX_meas i).comp measurable_snd))).const_mul _
      ).sub (hmean_meas.comp measurable_fst)).const_mul (Real.sqrt N)
  have hG_upper : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a, G s a ≤ Real.sqrt N * (2 * max M 1) :=
    fun s hs a ↦ (le_abs_self _).trans (abs_empiricalZeta_le hN
      (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (hK_bdd s hs) (fun i ↦ X i a)).2
  have hexpG_prod_int : Integrable (fun p : ℝ × Ω ↦ Real.exp (t * G p.1 p.2)) (ν.prod P) := by
    refine ProbabilityTheory.integrable_exp_mul_of_le t (Real.sqrt N * (2 * max M 1)) ht0
      hG_meas.aemeasurable ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Icc)] with p hp using hG_upper p.1 hp p.2
  have hjensen : ∀ a, Real.exp (t * ((empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
      empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖)) ≤
      ∫ s, Real.exp (t * G s a) ∂ν := fun a ↦ by
    rw [hzeta_eq a, ← integral_const_mul]
    have hexp_s_int : Integrable (fun s ↦ Real.exp (t * G s a)) ν := by
      refine ProbabilityTheory.integrable_exp_mul_of_le t (Real.sqrt N * (2 * max M 1)) ht0
        (hG_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hG_upper s hs a
    exact convexOn_exp.map_integral_le continuousOn_exp isClosed_univ (by simp)
      ((hG_s_int a).const_mul t) hexp_s_int
  have hlhs_meas : Measurable (fun a ↦ Real.exp (t *
      ((empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
        empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖))) := by
    have heq : (fun a ↦ Real.exp (t *
        ((empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
          empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖))) =
        fun a ↦ Real.exp (t * ∫ s, G s a ∂ν) :=
      funext fun a ↦ by rw [hzeta_eq a]
    rw [heq]
    exact ((hG_meas.stronglyMeasurable.integral_prod_left').measurable.const_mul t).exp
  have hrhs_int : Integrable (fun a ↦ ∫ s, Real.exp (t * G s a) ∂ν) P :=
    hexpG_prod_int.integral_prod_right
  have hlhs_int : Integrable (fun a ↦ Real.exp (t *
      ((empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
        empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖))) P :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hjensen a)
  refine ⟨hlhs_int, ?_⟩
  have hslice_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∫ a, Real.exp (t * G s a) ∂P) ≤ Real.exp (n₀ * q_star * t ^ 2 / 2) := fun s hs ↦ by
    have hV_mem : MemLp (fun x ↦ ∇ (fun w' ↦ q w' x) (γ s)) 2 μ :=
      (posSemidef_sub_covMatrix_of_norm_le
        (hgrad_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (hgrad_bdd (γ s) (hγ_mem s hs))).1
    have hvar_dir : ProbabilityTheory.variance (q_dir (γ s)) μ ≤ q_star := by
      have hv := variance_inner_le_of_posSemidef_sub_covMatrix hV_mem
        (hcov (γ s) (hγ_mem s hs)) u
      rwa [hu_norm, one_pow, mul_one] at hv
    have hqd_meas : Measurable (q_dir (γ s)) :=
      (continuous_const.inner (hgrad_cont.comp (continuous_const.prodMk continuous_id))).measurable
    exact (mgf_empiricalZeta_le_of_le_two_mul hN hX_meas hX_indep hX_law hn₀ hqd_meas hvar_dir
      (hK_bdd s hs) ht0 ht).2
  calc ∫ a, Real.exp (t *
        ((empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₂) -
          empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₁)) / ‖w₂ - w₁‖)) ∂P
      ≤ ∫ a, (∫ s, Real.exp (t * G s a) ∂ν) ∂P := integral_mono hlhs_int hrhs_int hjensen
    _ = ∫ s, (∫ a, Real.exp (t * G s a) ∂P) ∂ν := (integral_integral_swap hexpG_prod_int).symm
    _ ≤ ∫ _, Real.exp (n₀ * q_star * t ^ 2 / 2) ∂ν := by
        refine integral_mono_ae hexpG_prod_int.integral_prod_left (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hslice_le s hs
    _ = Real.exp (n₀ * q_star * t ^ 2 / 2) := by simp

end IIDProcess

/-! ### 3. Dyadic Chaining Concentration and Vector `ℓ_∞` Extension -/

private theorem measurable_finset_sup' {ι Ω : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simpa using hf x (Finset.mem_singleton_self x)
  | cons x t _ ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf x (Finset.mem_cons_self x t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} (hA0 : ∀ a, 0 ≤ A a) (hB0 : ∀ a, 0 ≤ B a)
    (hAi : Integrable A P) (hBi : Integrable B P) :
    Integrable (fun a ↦ Real.sqrt (A a * B a)) P ∧
      (∫ a, Real.sqrt (A a * B a) ∂P) ≤
        Real.sqrt (∫ a, A a ∂P) * Real.sqrt (∫ a, B a ∂P) := by
  have hint : Integrable (fun a ↦ Real.sqrt (A a * B a)) P :=
    ((hAi.add hBi).div_const 2).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hAi.aestronglyMeasurable.mul hBi.aestronglyMeasurable)) (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (hA0 a)]
        have hsq := sq_nonneg (Real.sqrt (A a) - Real.sqrt (B a))
        rw [sub_sq, Real.sq_sqrt (hA0 a), Real.sq_sqrt (hB0 a)] at hsq
        change Real.sqrt (A a) * Real.sqrt (B a) ≤ (A a + B a) / 2; linarith)
  refine ⟨hint, ?_⟩
  have hscale : ∀ c > (0 : ℝ),
      2 * (∫ a, Real.sqrt (A a * B a) ∂P) ≤ (∫ a, A a ∂P) / c + c * (∫ a, B a ∂P) := fun c hc ↦ by
    have hpt : ∀ a, 2 * Real.sqrt (A a * B a) ≤ A a / c + c * B a := fun a ↦ by
      have ha_c : 0 ≤ A a / c := div_nonneg (hA0 a) hc.le
      have hb_c : 0 ≤ c * B a := mul_nonneg hc.le (hB0 a)
      have hsq := sq_nonneg (Real.sqrt (A a / c) - Real.sqrt (c * B a))
      have hmul : Real.sqrt (A a / c) * Real.sqrt (c * B a) = Real.sqrt (A a * B a) := by
        rw [← Real.sqrt_mul ha_c]; congr 1; field_simp [hc.ne']
      rw [sub_sq, Real.sq_sqrt ha_c, Real.sq_sqrt hb_c] at hsq; linarith
    calc 2 * (∫ a, Real.sqrt (A a * B a) ∂P) = ∫ a, 2 * Real.sqrt (A a * B a) ∂P :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ a, (A a / c + c * B a) ∂P :=
          integral_mono (hint.const_mul 2) ((hAi.div_const c).add (hBi.const_mul c)) hpt
      _ = (∫ a, A a ∂P) / c + c * (∫ a, B a ∂P) := by
          rw [integral_add (hAi.div_const c) (hBi.const_mul c), integral_div, integral_const_mul]
  set IA := ∫ a, A a ∂P; set IB := ∫ a, B a ∂P; set IS := ∫ a, Real.sqrt (A a * B a) ∂P
  have hIA0 : 0 ≤ IA := integral_nonneg hA0
  have hIB0 : 0 ≤ IB := integral_nonneg hB0
  rcases hIA0.eq_or_lt with hIA | hIA
  · rw [← hIA, Real.sqrt_zero, zero_mul]; by_contra! hpos
    have h := hscale (IS / (IB + 1)) (by positivity)
    rw [← hIA, zero_div, zero_add] at h
    have hle : IS / (IB + 1) * IB ≤ IS := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rcases hIB0.eq_or_lt with hIB | hIB
  · rw [← hIB, Real.sqrt_zero, mul_zero]; by_contra! hpos
    have h := hscale ((IA + 1) / IS) (by positivity)
    rw [← hIB, mul_zero, add_zero] at h
    have hle : IA / ((IA + 1) / IS) ≤ IS := by
      rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h := hscale (Real.sqrt IA / Real.sqrt IB) (by positivity)
  have hsA : Real.sqrt IA ≠ 0 := (Real.sqrt_pos.mpr hIA).ne'
  have hsB : Real.sqrt IB ≠ 0 := (Real.sqrt_pos.mpr hIB).ne'
  have hsimp : IA / (Real.sqrt IA / Real.sqrt IB) + (Real.sqrt IA / Real.sqrt IB) * IB =
      2 * (Real.sqrt IA * Real.sqrt IB) := by
    field_simp [hsA, hsB]; rw [Real.sq_sqrt hIA0, Real.sq_sqrt hIB0]; ring
  linarith

private theorem card_separated_le {d k : ℕ} {w₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (_hk : 1 ≤ k) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS_ball : ∀ x ∈ S, x ∈ Metric.closedBall w₀ r)
    (hS_sep : (↑S : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦
      r * (2⁻¹ : ℝ) ^ k ≤ dist x y) :
    S.card ≤ 2 ^ ((k + 2) * d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [mul_zero, pow_zero]; exact Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y
  set ε : ℝ := r * (2⁻¹ : ℝ) ^ k
  have hε2 : 0 < ε / 2 := by positivity
  have hR : 0 < r + ε / 2 := by positivity
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdisj : (↑S : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun x ↦
      Metric.ball x (ε / 2) := fun _ hx _ hy hxy ↦
    Metric.ball_disjoint_ball (by linarith [hS_sep hx hy hxy])
  have hsub : (⋃ x ∈ S, Metric.ball x (ε / 2)) ⊆ Metric.ball w₀ (r + ε / 2) :=
    Set.iUnion₂_subset fun x hx z hz ↦ Metric.mem_ball.mpr
      (by linarith [Metric.mem_ball.mp hz, Metric.mem_closedBall.mp (hS_ball x hx),
        dist_triangle z x w₀])
  have hvol : ∑ x ∈ S, volume (Metric.ball x (ε / 2)) ≤ volume (Metric.ball w₀ (r + ε / 2)) :=
    (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm.trans_le (measure_mono hsub)
  let V0 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hball_x : ∀ x : EuclideanSpace ℝ (Fin d),
      volume (Metric.ball x (ε / 2)) = ENNReal.ofReal ((ε / 2) ^ d) * V0 := fun x ↦ by
    rw [Measure.addHaar_ball_of_pos volume x hε2, hfr]
  have hball_R : volume (Metric.ball w₀ (r + ε / 2)) = ENNReal.ofReal ((r + ε / 2) ^ d) * V0 := by
    rw [Measure.addHaar_ball_of_pos volume w₀ hR, hfr]
  simp_rw [hball_x, hball_R, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)] at hvol
  have hreal : (S.card : ℝ) * (ε / 2) ^ d ≤ (r + ε / 2) ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne).mp hvol)
  have hratio : r + ε / 2 ≤ (2 : ℝ) ^ (k + 2) * (ε / 2) := by
    have hr_eq : r = (2 : ℝ) ^ (k + 1) * (ε / 2) := by
      have h2k : (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc r = r * ((2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) := by rw [h2k, mul_one]
        _ = (2 : ℝ) ^ (k + 1) * (ε / 2) := by simp only [ε, pow_succ]; ring
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    calc r + ε / 2 = ((2 : ℝ) ^ (k + 1) + 1) * (ε / 2) := by rw [hr_eq]; ring
      _ ≤ ((2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1)) * (ε / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hε2.le
      _ = (2 : ℝ) ^ (k + 2) * (ε / 2) := by rw [pow_succ]; ring
  have hpow : (r + ε / 2) ^ d ≤ ((2 ^ ((k + 2) * d) : ℕ) : ℝ) * (ε / 2) ^ d :=
    (pow_le_pow_left₀ hR.le hratio d).trans_eq (by rw [mul_pow, ← pow_mul]; push_cast; rfl)
  exact_mod_cast le_of_mul_le_mul_right (hreal.trans hpow) (pow_pos hε2 d)

private def extendNetAux {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (hε : 0 < ε)
    (B : ℕ) (hcard : ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ T →
      ((↑S : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦ ε ≤ dist x y) → S.card ≤ B) :
    ∀ (fuel : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
      (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ T →
      ((↑S : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦ ε ≤ dist x y) →
      B - S.card ≤ fuel →
      {S' : Finset (EuclideanSpace ℝ (Fin d)) //
        S ⊆ S' ∧ (↑S' : Set (EuclideanSpace ℝ (Fin d))) ⊆ T ∧
        ((↑S' : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦ ε ≤ dist x y) ∧
        ∀ w ∈ T, ∃ x ∈ S', dist w x ≤ ε}
  | 0, S, hST, hSsep, hfuel => ⟨S, Finset.Subset.refl S, hST, hSsep, by
      intro w hw; by_contra! hfar
      have hw_notin : w ∉ S := fun hmem ↦ by linarith [hfar w hmem, dist_self w]
      classical
      have hc := hcard (insert w S) (by rw [Finset.coe_insert]; exact Set.insert_subset hw hST)
        (by rw [Finset.coe_insert]; exact hSsep.insert fun x hx _ ↦
          ⟨(hfar x hx).le, dist_comm w x ▸ (hfar x hx).le⟩)
      rw [Finset.card_insert_of_notMem hw_notin] at hc; omega⟩
  | n + 1, S, hST, hSsep, hfuel => by
      classical
      by_cases hex : ∃ w ∈ T, ∀ x ∈ S, ε ≤ dist w x
      · let w := Classical.choose hex
        have hwT : w ∈ T := (Classical.choose_spec hex).1
        have hfar : ∀ x ∈ S, ε ≤ dist w x := (Classical.choose_spec hex).2
        have hw_notin : w ∉ S := fun hmem ↦ by linarith [hfar w hmem, dist_self w]
        obtain ⟨S', hsub, hS'T, hS'sep, hcov⟩ := extendNetAux T ε hε B hcard n (insert w S)
          (by rw [Finset.coe_insert]; exact Set.insert_subset hwT hST)
          (by rw [Finset.coe_insert]; exact hSsep.insert fun x hx _ ↦
            ⟨hfar x hx, dist_comm w x ▸ hfar x hx⟩)
          (by rw [Finset.card_insert_of_notMem hw_notin]; omega)
        exact ⟨S', (Finset.subset_insert w S).trans hsub, hS'T, hS'sep, hcov⟩
      · refine ⟨S, Finset.Subset.refl S, hST, hSsep, fun w hw ↦ ?_⟩
        push Not at hex; obtain ⟨x, hx, hlt⟩ := hex w hw; exact ⟨x, hx, hlt.le⟩

private theorem exists_nested_dyadic_nets {d : ℕ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ unitBall d) {r : ℝ} (hr : 0 < r) :
    ∃ T_seq : ℕ → Finset (EuclideanSpace ℝ (Fin d)),
      T_seq 0 = {w₀} ∧ (∀ k, T_seq k ⊆ T_seq (k + 1)) ∧
      (∀ k, (↑(T_seq k) : Set (EuclideanSpace ℝ (Fin d))) ⊆ localBall d w₀ r) ∧
      (∀ k, 1 ≤ k → (T_seq k).card ≤ 2 ^ ((k + 2) * d)) ∧
      (∀ k, ∀ w ∈ localBall d w₀ r, ∃ x ∈ T_seq k, dist w x ≤ r * (2⁻¹ : ℝ) ^ k) := by
  classical
  set T := localBall d w₀ r
  have hw₀T : w₀ ∈ T := mem_localBall_iff.mpr ⟨by simp [hr.le], mem_unitBall_iff.mp hw₀⟩
  let step : ∀ k : ℕ,
      {S : Finset (EuclideanSpace ℝ (Fin d)) //
        (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ T ∧
        ((↑S : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦ r * (2⁻¹ : ℝ) ^ k ≤ dist x y) ∧
        ∀ w ∈ T, ∃ x ∈ S, dist w x ≤ r * (2⁻¹ : ℝ) ^ k} →
      {S' : Finset (EuclideanSpace ℝ (Fin d)) //
        (↑S' : Set (EuclideanSpace ℝ (Fin d))) ⊆ T ∧
        ((↑S' : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦
          r * (2⁻¹ : ℝ) ^ (k + 1) ≤ dist x y) ∧
        ∀ w ∈ T, ∃ x ∈ S', dist w x ≤ r * (2⁻¹ : ℝ) ^ (k + 1)} := fun k pkg ↦ by
    have hcard : ∀ S'' : Finset (EuclideanSpace ℝ (Fin d)),
        (↑S'' : Set (EuclideanSpace ℝ (Fin d))) ⊆ T →
        ((↑S'' : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦
          r * (2⁻¹ : ℝ) ^ (k + 1) ≤ dist x y) →
        S''.card ≤ 2 ^ ((k + 3) * d) := fun S'' hsub hsep ↦
      card_separated_le hr (Nat.le_add_left 1 k) (fun x hx ↦ (hsub hx).1) hsep
    have hSsep' : (↑pkg.1 : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦
        r * (2⁻¹ : ℝ) ^ (k + 1) ≤ dist x y := fun x hx y hy hxy ↦
      (by rw [pow_succ]; nlinarith [show 0 < r * (2⁻¹ : ℝ) ^ k by positivity] :
        r * (2⁻¹ : ℝ) ^ (k + 1) ≤ r * (2⁻¹ : ℝ) ^ k).trans (pkg.2.2.1 hx hy hxy)
    let res := extendNetAux T (r * (2⁻¹ : ℝ) ^ (k + 1)) (by positivity) (2 ^ ((k + 3) * d)) hcard
      (2 ^ ((k + 3) * d) - pkg.1.card) pkg.1 pkg.2.1 hSsep' le_rfl
    exact ⟨res.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩
  let seqPkg : ∀ k : ℕ, {S : Finset (EuclideanSpace ℝ (Fin d)) //
      (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ T ∧
      ((↑S : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y ↦ r * (2⁻¹ : ℝ) ^ k ≤ dist x y) ∧
      ∀ w ∈ T, ∃ x ∈ S, dist w x ≤ r * (2⁻¹ : ℝ) ^ k} :=
    Nat.rec ⟨{w₀}, by simp [Set.singleton_subset_iff, hw₀T], by simp,
      fun w hw ↦ ⟨w₀, Finset.mem_singleton_self w₀,
        by simpa [dist_eq_norm] using (mem_localBall_iff.mp hw).1⟩⟩ step
  refine ⟨fun k ↦ (seqPkg k).1, rfl, fun k ↦ ?_, fun k ↦ (seqPkg k).2.1,
    fun k hk ↦ card_separated_le hr hk (fun x hx ↦ ((seqPkg k).2.1 hx).1) (seqPkg k).2.2.1,
    fun k ↦ (seqPkg k).2.2.2⟩
  dsimp only [seqPkg, step]
  exact (extendNetAux T (r * (2⁻¹ : ℝ) ^ (k + 1)) (by positivity) _ _ _ _ _ _ le_rfl).2.1

theorem continuousOn_empiricalZeta {d N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : ∀ w ∈ unitBall d, AEStronglyMeasurable (q w) μ)
    (hq_cont : ∀ x, Continuous (fun w ↦ q w x))
    {M : ℝ} (hbdd : ∀ w ∈ unitBall d, ∀ x, |q w x| ≤ M)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun w ↦ empiricalProcessOfFintype μ X (q w)) (unitBall d) := by
  have hmean_cont : ContinuousOn (fun w ↦ ∫ x, q w x ∂μ) (unitBall d) :=
    continuousOn_of_dominated hq_meas
      (fun w hw ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hbdd w hw x)
      (integrable_const M) (ae_of_all _ fun x ↦ (hq_cont x).continuousOn)
  have havg_cont : Continuous (fun w ↦ empiricalExpectation X (q w)) := by
    rw [funext fun w ↦ empiricalExpectation_def X (q w)]; fun_prop
  rw [funext fun w ↦ empiricalProcessOfFintype_def μ X (q w)]
  exact continuousOn_const.mul (havg_cont.continuousOn.sub hmean_cont)

section Chaining
variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]

private theorem mgf_finset_sup_empiricalZetaDiff_le
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam r_mu : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq_meas : ∀ w ∈ unitBall d, Measurable (q w))
    (hq_int : ∀ w ∈ unitBall d, Integrable (q w) μ)
    (hq_diff : ∀ x, ContDiff ℝ 1 (fun w ↦ q w x))
    (hgrad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun w ↦ q w p.2) p.1))
    (hcov : ∀ w ∈ unitBall d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x, ‖∇ (fun w' ↦ q w' x) w‖ ≤ M)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ unitBall d) (hrmu0 : 0 < r_mu)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N)
    {T_seq : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    (hT0 : T_seq 0 = {w₀}) (hT_ne : ∀ k, (T_seq k).Nonempty)
    (hT_in : ∀ k, (↑(T_seq k) : Set (EuclideanSpace ℝ (Fin d))) ⊆ localBall d w₀ r_mu)
    (hT_card : ∀ k, 1 ≤ k → (T_seq k).card ≤ 2 ^ ((k + 2) * d))
    (hT_net : ∀ k, ∀ w ∈ localBall d w₀ r_mu, ∃ x ∈ T_seq k, dist w x ≤ r_mu * (2⁻¹ : ℝ) ^ k)
    (K : ℕ) :
    Integrable (fun a ↦ Real.exp ((lam / r_mu) *
      (T_seq K).sup' (hT_ne K) (fun u ↦ empiricalZetaDiff μ q (fun i ↦ X i a) u w₀))) P ∧
    (∫ a, Real.exp ((lam / r_mu) *
      (T_seq K).sup' (hT_ne K) (fun u ↦ empiricalZetaDiff μ q (fun i ↦ X i a) u w₀)) ∂P) ≤
      Real.exp (2 * n₀ * q_star * lam ^ 2 + chainingEntropyConst d) := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | _
  · have h0 : ∀ a, (T_seq 0).sup' (hT_ne 0)
        (fun u ↦ empiricalZetaDiff μ q (fun i ↦ X i a) u w₀) = 0 := fun a ↦ by simp [hT0]
    simp_rw [h0, mul_zero, Real.exp_zero]
    exact ⟨integrable_const 1, by
      rw [integral_const, probReal_univ, one_smul]
      exact Real.one_le_exp (add_nonneg (by positivity) (chainingEntropyConst_nonneg d))⟩
  set T := localBall d w₀ r_mu
  have hT_sub : T ⊆ unitBall d := Set.inter_subset_right
  obtain ⟨parent, hparent_mem, hparent_dist⟩ :
      ∃ parent : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ k v, v ∈ T → parent k v ∈ T_seq (k - 1)) ∧
        (∀ k v, v ∈ T → ‖v - parent k v‖ ≤ r_mu * (2⁻¹ : ℝ) ^ (k - 1)) := by
    refine ⟨fun k v ↦ if hv : v ∈ T then Classical.choose (hT_net (k - 1) v hv) else w₀,
      fun k v hv ↦ ?_, fun k v hv ↦ ?_⟩
    · dsimp only; split_ifs; exact (Classical.choose_spec (hT_net (k - 1) v hv)).1
    · dsimp only; split_ifs; rw [← dist_eq_norm]
      exact (Classical.choose_spec (hT_net (k - 1) v hv)).2
  set α : ℝ := 2 * n₀ * q_star * lam ^ 2
  have hα0 : 0 ≤ α := by positivity
  let edgeExp : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun k v a ↦
    Real.exp ((lam / ((2⁻¹ : ℝ) ^ k * r_mu)) *
      (empiricalProcessOfFintype μ (fun i ↦ X i a) (q v) -
        empiricalProcessOfFintype μ (fun i ↦ X i a) (q (parent k v))))
  let Z : ℕ → Ω → ℝ := fun k a ↦ ∑ v ∈ T_seq k, edgeExp k v a
  have hZ_bound : ∀ k, 1 ≤ k → (∀ a, 0 ≤ Z k a) ∧ Integrable (Z k) P ∧
      (∫ a, Z k a ∂P) ≤ Real.exp (α + ((k + 2 : ℕ) : ℝ) * (d : ℝ) * Real.log 2) := fun k hk ↦ by
    have hedge_i : ∀ v ∈ T_seq k,
        Integrable (edgeExp k v) P ∧ (∫ a, edgeExp k v a ∂P) ≤ Real.exp α := fun v hv ↦ by
      have hvT : v ∈ T := hT_in k hv
      have hpT : parent k v ∈ T := hT_in (k - 1) (hparent_mem k v hvT)
      by_cases heqv : v = parent k v
      · have h1 : edgeExp k v = fun _ ↦ 1 := funext fun a ↦ by simp [edgeExp, ← heqv]
        rw [h1]; exact ⟨integrable_const 1, by simp [Real.one_le_exp hα0]⟩
      · have hdist_pos : 0 < ‖v - parent k v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heqv)
        set tk := (lam / ((2⁻¹ : ℝ) ^ k * r_mu)) * ‖v - parent k v‖
        have htk0 : 0 ≤ tk := by positivity
        have htk_le : tk ≤ 2 * lam := by
          have hpow_eq : (2⁻¹ : ℝ) ^ (k - 1) = 2 * (2⁻¹ : ℝ) ^ k := by
            have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
            conv_rhs => rw [hk1, pow_succ]
            ring
          calc tk ≤ (lam / ((2⁻¹ : ℝ) ^ k * r_mu)) * (r_mu * (2⁻¹ : ℝ) ^ (k - 1)) :=
                mul_le_mul_of_nonneg_left (hparent_dist k v hvT) (by positivity)
            _ = 2 * lam := by
                rw [hpow_eq]
                field_simp [hrmu0.ne', (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k).ne']
        have hchord := mgf_chord_empiricalZeta_le hN hX_meas hX_indep hX_law hn₀ hq_star hq_int
          hq_diff hgrad_cont hcov hgrad_bdd (hT_sub hpT) (hT_sub hvT) htk0
          (htk_le.trans (by linarith))
        have hfun_eq : edgeExp k v = fun a ↦ Real.exp (tk *
            ((empiricalProcessOfFintype μ (fun i ↦ X i a) (q v) -
              empiricalProcessOfFintype μ (fun i ↦ X i a) (q (parent k v))) /
              ‖v - parent k v‖)) := by
          ext a; simp only [edgeExp, tk]; congr 1; field_simp [hdist_pos.ne']
        rw [hfun_eq]
        refine ⟨hchord.1, hchord.2.trans (Real.exp_le_exp.mpr ?_)⟩
        have hsq_le : tk ^ 2 ≤ (2 * lam) ^ 2 := sq_le_sq' (by linarith) htk_le
        nlinarith [mul_nonneg (zero_lt_one.trans hn₀).le hq_star.le]
    refine ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le,
      integrable_finsetSum (T_seq k) fun v hv ↦ (hedge_i v hv).1, ?_⟩
    have hcard_exp : ((T_seq k).card : ℝ) ≤
        Real.exp (((k + 2 : ℕ) : ℝ) * (d : ℝ) * Real.log 2) := by
      refine (show ((T_seq k).card : ℝ) ≤ ((2 ^ ((k + 2) * d) : ℕ) : ℝ) from
        by exact_mod_cast hT_card k hk).trans_eq ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]
      push_cast; ring_nf
    calc (∫ a, Z k a ∂P)
        = ∑ v ∈ T_seq k, ∫ a, edgeExp k v a ∂P :=
          integral_finsetSum (T_seq k) fun v hv ↦ (hedge_i v hv).1
      _ ≤ ∑ _ ∈ T_seq k, Real.exp α := Finset.sum_le_sum fun v hv ↦ (hedge_i v hv).2
      _ = ((T_seq k).card : ℝ) * Real.exp α := by simp
      _ ≤ Real.exp (((k + 2 : ℕ) : ℝ) * (d : ℝ) * Real.log 2) * Real.exp α :=
          mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos α).le
      _ = Real.exp (α + ((k + 2 : ℕ) : ℝ) * (d : ℝ) * Real.log 2) := by
          rw [← Real.exp_add, add_comm]
  let W_rev : ℕ → Ω → ℝ := Nat.rec (fun _ ↦ 1) (fun m Wm a ↦ Real.sqrt (Z (K - m) a * Wm a))
  let S_ent : ℕ → ℝ := Nat.rec 0 (fun m Sm ↦ (((K - m : ℕ) : ℝ) + 2 + Sm) / 2)
  have hSent_le : ∀ m ≤ K, S_ent m ≤ ((K - m : ℕ) : ℝ) + 4 := by
    intro m; induction m with
    | zero => intro _; dsimp only [S_ent]; positivity
    | succ m ihm =>
      intro hm1
      have hsub : ((K - m : ℕ) : ℝ) = ((K - (m + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show K - m = K - (m + 1) + 1 by omega)
      calc S_ent (m + 1) = (((K - m : ℕ) : ℝ) + 2 + S_ent m) / 2 := rfl
        _ ≤ (((K - m : ℕ) : ℝ) + 2 + (((K - m : ℕ) : ℝ) + 4)) / 2 :=
            by linarith [ihm (Nat.le_of_succ_le hm1)]
        _ = ((K - (m + 1) : ℕ) : ℝ) + 4 := by linarith
  have hW_ind : ∀ m ≤ K, (∀ a, 0 ≤ W_rev m a) ∧ Integrable (W_rev m) P ∧
      (∫ a, W_rev m a ∂P) ≤ Real.exp (α + S_ent m * (d : ℝ) * Real.log 2) := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨fun _ ↦ zero_le_one, integrable_const 1, ?_⟩
      change (∫ _, (1 : ℝ) ∂P) ≤ Real.exp (α + 0 * (d : ℝ) * Real.log 2)
      simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul]
      exact Real.one_le_exp hα0
    | succ m ihm =>
      intro hm1
      obtain ⟨hW0, hWi, hWint⟩ := ihm (Nat.le_of_succ_le hm1)
      obtain ⟨hZ0, hZi, hZint⟩ := hZ_bound (K - m) (by omega)
      obtain ⟨hcs_i, hcs_le⟩ := integral_sqrt_mul_le hZ0 hW0 hZi hWi
      refine ⟨fun _ ↦ Real.sqrt_nonneg _, hcs_i, hcs_le.trans ?_⟩
      calc Real.sqrt (∫ a, Z (K - m) a ∂P) * Real.sqrt (∫ a, W_rev m a ∂P)
          ≤ Real.sqrt (Real.exp (α + ((K - m + 2 : ℕ) : ℝ) * (d : ℝ) * Real.log 2)) *
              Real.sqrt (Real.exp (α + S_ent m * (d : ℝ) * Real.log 2)) :=
            mul_le_mul (Real.sqrt_le_sqrt hZint) (Real.sqrt_le_sqrt hWint)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.exp (α + S_ent (m + 1) * (d : ℝ) * Real.log 2) := by
            rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add, Real.sqrt_eq_rpow,
              ← Real.exp_mul]
            congr 1; simp only [S_ent, Nat.cast_add, Nat.cast_ofNat]; ring
  have hpt_W : ∀ u ∈ T_seq K, ∀ a,
      Real.exp ((lam / r_mu) * empiricalZetaDiff μ q (fun i ↦ X i a) u w₀) ≤ W_rev K a := by
    intro u huK a
    let anc : ℕ → EuclideanSpace ℝ (Fin d) := Nat.rec u (fun m v ↦ parent (K - m) v)
    have hanc_mem : ∀ m ≤ K, anc m ∈ T_seq (K - m) := by
      intro m; induction m with
      | zero => intro _; simpa [anc] using huK
      | succ m ihm =>
        intro hm1
        have hv := ihm (Nat.le_of_succ_le hm1)
        simpa [anc, show K - m - 1 = K - (m + 1) by omega] using
          hparent_mem (K - m) (anc m) (hT_in (K - m) hv)
    have hanc_step : ∀ m ≤ K, Real.exp ((lam / ((2⁻¹ : ℝ) ^ (K - m) * r_mu)) *
        (empiricalProcessOfFintype μ (fun i ↦ X i a) (q u) -
          empiricalProcessOfFintype μ (fun i ↦ X i a) (q (anc m)))) ≤ W_rev m a := by
      intro m; induction m with
      | zero => intro _; simp [anc, W_rev]
      | succ m ihm =>
        intro hm1
        have hm : m ≤ K := Nat.le_of_succ_le hm1
        have h2 : edgeExp (K - m) (anc m) a ≤ Z (K - m) a :=
          Finset.single_le_sum (f := fun v ↦ edgeExp (K - m) v a)
            (fun _ _ ↦ (Real.exp_pos _).le) (hanc_mem m hm)
        have hprod := mul_le_mul h2 (ihm hm) (Real.exp_pos _).le
          ((hZ_bound (K - m) (by omega)).1 a)
        have hlhs_sq : edgeExp (K - m) (anc m) a *
            Real.exp ((lam / ((2⁻¹ : ℝ) ^ (K - m) * r_mu)) *
              (empiricalProcessOfFintype μ (fun i ↦ X i a) (q u) -
                empiricalProcessOfFintype μ (fun i ↦ X i a) (q (anc m)))) =
            (Real.exp ((lam / ((2⁻¹ : ℝ) ^ (K - (m + 1)) * r_mu)) *
              (empiricalProcessOfFintype μ (fun i ↦ X i a) (q u) -
                empiricalProcessOfFintype μ (fun i ↦ X i a) (q (anc (m + 1)))))) ^ 2 := by
          simp only [edgeExp, anc]; rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1
          have hk1 : K - m = (K - (m + 1)) + 1 := by omega
          rw [hk1, pow_succ]
          field_simp [hrmu0.ne', (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (K - (m + 1))).ne']; ring
        rw [hlhs_sq] at hprod
        exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans_le (Real.sqrt_le_sqrt hprod)
    have hancK : anc K = w₀ := by simpa [Nat.sub_self, hT0] using hanc_mem K le_rfl
    simpa [Nat.sub_self, pow_zero, one_mul, hancK, empiricalZetaDiff_def] using hanc_step K le_rfl
  have hX_pi : Measurable (fun a ↦ (fun i ↦ X i a)) := measurable_pi_iff.mpr hX_meas
  have hMK_meas : Measurable (fun a ↦ (T_seq K).sup' (hT_ne K)
      (fun u ↦ empiricalZetaDiff μ q (fun i ↦ X i a) u w₀)) := by
    refine measurable_finset_sup' (hT_ne K) fun u hu ↦ ?_
    have huB : u ∈ unitBall d := hT_sub (hT_in K hu)
    simp only [empiricalZetaDiff_def]
    exact ((measurable_empiricalProcessOfFintype μ (hq_meas u huB)).comp hX_pi).sub
      ((measurable_empiricalProcessOfFintype μ (hq_meas w₀ hw₀)).comp hX_pi)
  have hMK_le_W : ∀ a, Real.exp ((lam / r_mu) * (T_seq K).sup' (hT_ne K)
      (fun u ↦ empiricalZetaDiff μ q (fun i ↦ X i a) u w₀)) ≤ W_rev K a := fun a ↦ by
    obtain ⟨u, huK, hu_eq⟩ := Finset.exists_mem_eq_sup' (hT_ne K)
      (fun v ↦ empiricalZetaDiff μ q (fun i ↦ X i a) v w₀)
    rw [hu_eq]; exact hpt_W u huK a
  obtain ⟨_, hWK_i, hWK_int⟩ := hW_ind K le_rfl
  have hMK_exp_i : Integrable (fun a ↦ Real.exp ((lam / r_mu) * (T_seq K).sup' (hT_ne K)
      (fun u ↦ empiricalZetaDiff μ q (fun i ↦ X i a) u w₀))) P :=
    hWK_i.mono' ((hMK_meas.const_mul (lam / r_mu)).exp.aestronglyMeasurable)
      (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hMK_le_W a)
  refine ⟨hMK_exp_i, (integral_mono hMK_exp_i hWK_i hMK_le_W).trans (hWK_int.trans ?_)⟩
  refine Real.exp_le_exp.mpr ?_
  have hSK := hSent_le K le_rfl
  rw [Nat.sub_self, Nat.cast_zero, zero_add] at hSK
  rw [chainingEntropyConst_def]
  nlinarith [mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg one_le_two)]

/-- Dyadic chaining MGF bound on `localBall d w₀ r_mu` with exact entropy constant
`chainingEntropyConst d = 4 d log 2`. -/
theorem mgf_sup_empiricalZetaDiff_le
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam r_mu : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq_meas : ∀ w ∈ unitBall d, Measurable (q w))
    (hbdd : ∀ w ∈ unitBall d, ∀ x, |q w x| ≤ M)
    (hq_diff : ∀ x, ContDiff ℝ 1 (fun w ↦ q w x))
    (hgrad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun w ↦ q w p.2) p.1))
    (hcov : ∀ w ∈ unitBall d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x, ‖∇ (fun w' ↦ q w' x) w‖ ≤ M)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ unitBall d)
    (hrmu0 : 0 < r_mu) (_hrmu1 : r_mu ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N) :
    Measurable (fun a ↦ sSup ((fun w ↦ empiricalZetaDiff μ q (fun i ↦ X i a) w w₀) ''
      localBall d w₀ r_mu)) ∧
    Integrable (fun a ↦ Real.exp ((lam / r_mu) *
      sSup ((fun w ↦ empiricalZetaDiff μ q (fun i ↦ X i a) w w₀) '' localBall d w₀ r_mu))) P ∧
    (∫ a, Real.exp ((lam / r_mu) *
      sSup ((fun w ↦ empiricalZetaDiff μ q (fun i ↦ X i a) w w₀) '' localBall d w₀ r_mu)) ∂P) ≤
      Real.exp (2 * n₀ * q_star * lam ^ 2 + chainingEntropyConst d) := by
  set T := localBall d w₀ r_mu
  have hw₀T : w₀ ∈ T := mem_localBall_iff.mpr ⟨by simp [hrmu0.le], mem_unitBall_iff.mp hw₀⟩
  have hT_sub : T ⊆ unitBall d := Set.inter_subset_right
  have hT_comp : IsCompact T := (isCompact_closedBall w₀ r_mu).inter (isCompact_unitBall d)
  have hq_int : ∀ w ∈ unitBall d, Integrable (q w) μ := fun w hw ↦
    (variance_le_sq_of_abs_le (hq_meas w hw).aestronglyMeasurable
      (fun x ↦ (hbdd w hw x).trans (le_max_left M 1))).1.integrable one_le_two
  obtain ⟨T_seq, hT0, hT_mono, hT_in, hT_card, hT_net⟩ := exists_nested_dyadic_nets hw₀ hrmu0
  have hw₀K : ∀ k, w₀ ∈ T_seq k := by
    intro k
    have h0sub : T_seq 0 ⊆ T_seq k := by
      induction k with
      | zero => exact Finset.Subset.refl _
      | succ m ihm => exact ihm.trans (hT_mono m)
    exact h0sub (by simp [hT0])
  have hT_ne : ∀ k, (T_seq k).Nonempty := fun k ↦ ⟨w₀, hw₀K k⟩
  let g_diff : Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun a w ↦ empiricalZetaDiff μ q (fun i ↦ X i a) w w₀
  let M_K : ℕ → Ω → ℝ := fun K a ↦ (T_seq K).sup' (hT_ne K) (fun u ↦ g_diff a u)
  have hX_pi : Measurable (fun a ↦ (fun i ↦ X i a)) := measurable_pi_iff.mpr hX_meas
  have hMK_meas : ∀ K, Measurable (M_K K) := fun K ↦
    measurable_finset_sup' (hT_ne K) fun u hu ↦ by
      have huB := hT_sub (hT_in K hu)
      simp only [g_diff, empiricalZetaDiff_def]
      exact ((measurable_empiricalProcessOfFintype μ (hq_meas u huB)).comp hX_pi).sub
        ((measurable_empiricalProcessOfFintype μ (hq_meas w₀ hw₀)).comp hX_pi)
  have hMK_nonneg : ∀ K a, 0 ≤ M_K K a := fun K a ↦
    (empiricalZetaDiff_self μ q (fun i ↦ X i a) w₀) ▸ Finset.le_sup' (fun u ↦ g_diff a u) (hw₀K K)
  have hMK_mono : ∀ a, Monotone (fun K ↦ M_K K a) := fun a K₁ K₂ hle ↦ by
    have hsub : T_seq K₁ ⊆ T_seq K₂ :=
      Nat.le_induction (Finset.Subset.refl _) (fun m _ ihm ↦ ihm.trans (hT_mono m)) K₂ hle
    exact Finset.sup'_mono (fun u ↦ g_diff a u) hsub (hT_ne K₁)
  have hcont_a : ∀ a, ContinuousOn (g_diff a) T := fun a ↦
    ((continuousOn_empiricalZeta (μ := μ) (fun w hw ↦ (hq_meas w hw).aestronglyMeasurable)
      (fun x ↦ (hq_diff x).continuous) hbdd (fun i ↦ X i a)).mono hT_sub).sub continuousOn_const
  have himg_bdd : ∀ a, BddAbove (g_diff a '' T) := fun a ↦
    (hT_comp.image_of_continuousOn (hcont_a a)).bddAbove
  have hMK_le_sup : ∀ a K, M_K K a ≤ sSup (g_diff a '' T) := fun a K ↦
    Finset.sup'_le (hT_ne K) _ fun u hu ↦ le_csSup (himg_bdd a) ⟨u, hT_in K hu, rfl⟩
  have h_bdd_iSup : ∀ a, BddAbove (Set.range fun K ↦ M_K K a) := fun a ↦
    ⟨sSup (g_diff a '' T), by rintro _ ⟨K, rfl⟩; exact hMK_le_sup a K⟩
  have hsup_eq_iSup : ∀ a, sSup (g_diff a '' T) = ⨆ K : ℕ, M_K K a := fun a ↦ by
    apply le_antisymm
    · obtain ⟨w_max, hw_maxT, hmax⟩ := hT_comp.exists_isMaxOn ⟨w₀, hw₀T⟩ (hcont_a a)
      have hsup_val : sSup (g_diff a '' T) = g_diff a w_max :=
        le_antisymm (csSup_le ⟨g_diff a w₀, ⟨w₀, hw₀T, rfl⟩⟩
          (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw)) (le_csSup (himg_bdd a) ⟨w_max, hw_maxT, rfl⟩)
      rw [hsup_val]; by_contra! hlt
      set δ := g_diff a w_max - ⨆ K : ℕ, M_K K a
      have hδ : 0 < δ := sub_pos.mpr hlt
      obtain ⟨η, hη, hclose⟩ := Metric.continuousOn_iff.mp (hcont_a a) w_max hw_maxT
        (δ / 2) (half_pos hδ)
      have htend : Filter.Tendsto (fun K : ℕ ↦ r_mu * (2⁻¹ : ℝ) ^ K) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul r_mu
      obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hη)).exists
      obtain ⟨u, huK, hdist⟩ := hT_net K w_max hw_maxT
      have hclose_u := Real.dist_eq _ _ ▸ hclose u (hT_in K huK)
        (dist_comm u w_max ▸ hdist.trans_lt hK)
      have hu_le := (Finset.le_sup' (fun v ↦ g_diff a v) huK).trans (le_ciSup (h_bdd_iSup a) K)
      linarith [abs_lt.mp hclose_u]
    · exact ciSup_le (hMK_le_sup a)
  have hMK_tend : ∀ a,
      Filter.Tendsto (fun K ↦ M_K K a) Filter.atTop (nhds (sSup (g_diff a '' T))) :=
    fun a ↦ hsup_eq_iSup a ▸ tendsto_atTop_ciSup (hMK_mono a) (h_bdd_iSup a)
  have hsup_meas : Measurable (fun a ↦ sSup (g_diff a '' T)) :=
    measurable_of_tendsto_metrizable hMK_meas (tendsto_pi_nhds.mpr hMK_tend)
  have hMK_mgf := mgf_finset_sup_empiricalZetaDiff_le hN hX_meas hX_indep hX_law hn₀ hq_star
    hq_meas hq_int hq_diff hgrad_cont hcov hgrad_bdd hw₀ hrmu0 hlam0 hlam hT0 hT_ne hT_in hT_card
    hT_net
  set D_max : ℝ := Real.exp ((lam / r_mu) * (4 * Real.sqrt N * max M 1))
  have hMK_dom : ∀ K a, ‖Real.exp ((lam / r_mu) * M_K K a)‖ ≤ D_max := fun K a ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sup'_le (hT_ne K) _ fun u hu ↦ ?_
    have huB := hT_sub (hT_in K hu)
    have h1 := (abs_empiricalZeta_le (μ := μ) hN (hq_meas u huB).aestronglyMeasurable (hbdd u huB)
      (fun i ↦ X i a)).2
    have h2 := (abs_empiricalZeta_le (μ := μ) hN (hq_meas w₀ hw₀).aestronglyMeasurable (hbdd w₀ hw₀)
      (fun i ↦ X i a)).2
    dsimp only [g_diff]; rw [empiricalZetaDiff_def]
    linarith [le_abs_self (empiricalProcessOfFintype μ (fun i ↦ X i a) (q u) -
      empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₀)),
      abs_sub (empiricalProcessOfFintype μ (fun i ↦ X i a) (q u))
        (empiricalProcessOfFintype μ (fun i ↦ X i a) (q w₀))]
  have hexp_tend : ∀ a, Filter.Tendsto (fun K ↦ Real.exp ((lam / r_mu) * M_K K a)) Filter.atTop
      (nhds (Real.exp ((lam / r_mu) * sSup (g_diff a '' T)))) := fun a ↦
    (Real.continuous_exp.tendsto _).comp ((hMK_tend a).const_mul (lam / r_mu))
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ D_max)
    (fun K ↦ (hMK_mgf K).1.aestronglyMeasurable) (integrable_const D_max)
    (fun K ↦ ae_of_all _ (hMK_dom K)) (ae_of_all _ hexp_tend)
  have hexp_sup_int : Integrable (fun a ↦ Real.exp ((lam / r_mu) * sSup (g_diff a '' T))) P :=
    (integrable_const D_max).mono' ((hsup_meas.const_mul (lam / r_mu)).exp.aestronglyMeasurable)
      (ae_of_all _ fun a ↦ le_of_tendsto' ((hexp_tend a).norm) (fun K ↦ hMK_dom K a))
  exact ⟨hsup_meas, hexp_sup_int, le_of_tendsto' hdct fun K ↦ (hMK_mgf K).2⟩

/-- Dyadic chaining cumulant bound `log 𝔼[exp((λ / r) sup_{w ∈ B(r, w₀) ∩ ℬ_d} ζ(w, w₀))] ≤
2 n₀ q* λ^2 + 𝔢_d`. -/
theorem log_mgf_sup_empiricalZetaDiff_le
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam r_mu : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq_meas : ∀ w ∈ unitBall d, Measurable (q w))
    (hbdd : ∀ w ∈ unitBall d, ∀ x, |q w x| ≤ M)
    (hq_diff : ∀ x, ContDiff ℝ 1 (fun w ↦ q w x))
    (hgrad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun w ↦ q w p.2) p.1))
    (hcov : ∀ w ∈ unitBall d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x, ‖∇ (fun w' ↦ q w' x) w‖ ≤ M)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ unitBall d)
    (hrmu0 : 0 < r_mu) (hrmu1 : r_mu ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N) :
    Real.log (∫ a, Real.exp ((lam / r_mu) *
      sSup ((fun w ↦ empiricalZetaDiff μ q (fun i ↦ X i a) w w₀) '' localBall d w₀ r_mu)) ∂P) ≤
      2 * n₀ * q_star * lam ^ 2 + chainingEntropyConst d := by
  obtain ⟨_, hint, hle⟩ := mgf_sup_empiricalZetaDiff_le hN hX_meas hX_indep hX_law hn₀ hq_star
    hq_meas hbdd hq_diff hgrad_cont hcov hgrad_bdd hw₀ hrmu0 hrmu1 hlam0 hlam
  exact (Real.log_le_iff_le_exp (ProbabilityTheory.mgf_pos hint)).mpr hle

theorem prob_sup_empiricalZeta_ge_le_mul_exp
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam eps : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq_meas : ∀ w ∈ unitBall d, Measurable (q w))
    (hvar : ∀ w ∈ unitBall d, ProbabilityTheory.variance (q w) μ ≤ q_star)
    (hbdd : ∀ w ∈ unitBall d, ∀ x, |q w x| ≤ M)
    (hq_diff : ∀ x, ContDiff ℝ 1 (fun w ↦ q w x))
    (hgrad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun w ↦ q w p.2) p.1))
    (hcov : ∀ w ∈ unitBall d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x, ‖∇ (fun w' ↦ q w' x) w‖ ≤ M)
    (hlam0 : 0 < lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N) (heps : 0 < eps) :
    Measurable (fun a ↦
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d)) ∧
    P.real {a | 2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log eps⁻¹) ≤
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d)} ≤
      eps * Real.exp (-empiricalZetaBound n₀ q_star d lam / 2) := by
  have hw0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitBall d := zero_mem_unitBall d
  have hlam2 : lam ≤ 2 * bernsteinLambdaStar n₀ M * Real.sqrt N := by
    nlinarith [mul_nonneg (bernsteinLambdaStar_pos hn₀ M).le (Real.sqrt_nonneg N)]
  obtain ⟨hint0, hle0⟩ := mgf_empiricalZeta_le_of_le_two_mul hN hX_meas hX_indep hX_law hn₀
    (hq_meas 0 hw0) (hvar 0 hw0) (hbdd 0 hw0) hlam0.le hlam2
  obtain ⟨hd_meas, hintD, hleD⟩ := mgf_sup_empiricalZetaDiff_le hN hX_meas hX_indep hX_law hn₀
    hq_star hq_meas hbdd hq_diff hgrad_cont hcov hgrad_bdd hw0 zero_lt_one le_rfl hlam0.le hlam
  simp only [localBall_zero_one, div_one] at hd_meas hintD hleD
  have hdecomp : ∀ a,
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d) =
        empiricalProcessOfFintype μ (fun i ↦ X i a) (q 0) +
          sSup ((fun w ↦ empiricalZetaDiff μ q (fun i ↦ X i a) w 0) '' unitBall d) := fun a ↦ by
    have hc_on := continuousOn_empiricalZeta (μ := μ)
      (fun w hw ↦ (hq_meas w hw).aestronglyMeasurable)
      (fun x ↦ (hq_diff x).continuous) hbdd (fun i ↦ X i a)
    have hbdd1 := ((isCompact_unitBall d).image_of_continuousOn hc_on).bddAbove
    have hbdd2 : BddAbove ((fun w ↦ empiricalZetaDiff μ q (fun i ↦ X i a) w 0) '' unitBall d) :=
      ((isCompact_unitBall d).image_of_continuousOn
        (hc_on.sub
          (continuousOn_const (c := empiricalProcessOfFintype μ (fun i ↦ X i a) (q 0))))).bddAbove
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨0, hw0, rfl⟩⟩ ?_; rintro _ ⟨w, hw, rfl⟩
      have hle_d := le_csSup hbdd2 ⟨w, hw, rfl⟩
      dsimp only at hle_d ⊢; rw [empiricalZetaDiff_def] at hle_d; linarith
    · rw [add_comm, ← le_sub_iff_add_le]
      refine csSup_le ⟨0, ⟨0, hw0, empiricalZetaDiff_self _ _ _ _⟩⟩ ?_; rintro _ ⟨w, hw, rfl⟩
      have hle_z := le_csSup hbdd1 ⟨w, hw, rfl⟩
      dsimp only at hle_z ⊢; rw [empiricalZetaDiff_def]; linarith
  have hz0_meas : Measurable (fun a ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q 0)) :=
    (measurable_empiricalProcessOfFintype μ (hq_meas 0 hw0)).comp (measurable_pi_iff.mpr hX_meas)
  have hsup_meas : Measurable (fun a ↦
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d)) := by
    rw [funext hdecomp]; exact hz0_meas.add hd_meas
  have hcs := integral_sqrt_mul_le (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    hint0 hintD
  have hfun_eq : (fun a ↦ Real.exp ((lam / 2) *
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d))) =
      fun a ↦ Real.sqrt (Real.exp (lam * empiricalProcessOfFintype μ (fun i ↦ X i a) (q 0)) *
        Real.exp (lam *
          sSup ((fun w ↦ empiricalZetaDiff μ q (fun i ↦ X i a) w 0) '' unitBall d))) := by
    ext a; rw [hdecomp a, ← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have hint_half : Integrable (fun a ↦ Real.exp ((lam / 2) *
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d))) P :=
    hfun_eq ▸ hcs.1
  have hmgf_half : ProbabilityTheory.mgf
      (fun a ↦ sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d))
      P (lam / 2) ≤ Real.exp (empiricalZetaBound n₀ q_star d lam / 2) := by
    rw [ProbabilityTheory.mgf]
    change (∫ a, Real.exp ((lam / 2) *
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d)) ∂P) ≤ _
    rw [hfun_eq]
    refine hcs.2.trans ((mul_le_mul (Real.sqrt_le_sqrt hle0) (Real.sqrt_le_sqrt hleD)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add, Real.sqrt_eq_rpow,
      ← Real.exp_mul, empiricalZetaBound_def]
    congr 1; ring
  set θ := 2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log eps⁻¹)
  refine ⟨hsup_meas, (ProbabilityTheory.measure_ge_le_exp_mul_mgf θ (half_pos hlam0).le
    hint_half).trans ?_⟩
  calc Real.exp (-(lam / 2) * θ) * ProbabilityTheory.mgf _ P (lam / 2)
      ≤ Real.exp (-(lam / 2) * θ) * Real.exp (empiricalZetaBound n₀ q_star d lam / 2) :=
        mul_le_mul_of_nonneg_left hmgf_half (Real.exp_pos _).le
    _ = eps * Real.exp (-empiricalZetaBound n₀ q_star d lam / 2) := by
        have hθ_eq : -(lam / 2) * θ = -empiricalZetaBound n₀ q_star d lam + Real.log eps := by
          simp only [θ, Real.log_inv]; field_simp [hlam0.ne']; ring
        rw [hθ_eq, Real.exp_add, Real.exp_log heps, mul_comm (Real.exp _), mul_assoc,
          ← Real.exp_add]
        congr 2; ring

/-- Scalar supremum tail bound over `unitBall d`:
`P(sup_{w ∈ ℬ_d} ζ(w) ≥ 2 λ⁻¹ [𝔷(λ) + log ε⁻¹]) ≤ ε`. -/
theorem prob_sup_empiricalZeta_ge_le
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam eps : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq_meas : ∀ w ∈ unitBall d, Measurable (q w))
    (hvar : ∀ w ∈ unitBall d, ProbabilityTheory.variance (q w) μ ≤ q_star)
    (hbdd : ∀ w ∈ unitBall d, ∀ x, |q w x| ≤ M)
    (hq_diff : ∀ x, ContDiff ℝ 1 (fun w ↦ q w x))
    (hgrad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun w ↦ q w p.2) p.1))
    (hcov : ∀ w ∈ unitBall d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x, ‖∇ (fun w' ↦ q w' x) w‖ ≤ M)
    (hlam0 : 0 < lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N) (heps : 0 < eps) :
    P.real {a | 2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log eps⁻¹) ≤
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d)} ≤ eps := by
  have h := (prob_sup_empiricalZeta_ge_le_mul_exp hN hX_meas hX_indep hX_law hn₀ hq_star
    hq_meas hvar hbdd hq_diff hgrad_cont hcov hgrad_bdd hlam0 hlam heps).2
  have hz_nn : 0 ≤ empiricalZetaBound n₀ q_star d lam := by
    rw [empiricalZetaBound_def]
    exact add_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans hn₀).le (by linarith))
      (sq_nonneg lam)) (chainingEntropyConst_nonneg d)
  exact h.trans (mul_le_of_le_one_right heps.le (Real.exp_le_one_iff.mpr (by linarith)))

end Chaining

end Papers.arxiv_0904_0430
