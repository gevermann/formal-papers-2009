module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Cinquemani, Mayank Agarwal,
   Debasish Chatterjee, and John Lygeros, "On convex problems in chance-constrained stochastic
   model predictive control", arXiv:0905.3447v1 (2009-05-21; DOI: 10.1016/j.automatica.2011.01.023),
   https://arxiv.org/abs/0905.3447v1. Original paper copyright (c) 2009 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_0905_3447.ChanceConstraints

import PaperLib.Probability.LinearQuadraticGaussian.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Stochastic Model Predictive Control: Integrated Chance Constraints

Formalization of Section 4, Section 4.1 (Proposition 12, Examples 13--14,
Remark 15), and Section 4.2 (Lemma 16, Proposition 17, Corollary 18) of Cinquemani, Agarwal,
Chatterjee, and Lygeros, *On convex problems in chance-constrained stochastic model predictive
control* (`arXiv:0905.3447v1`).

## Main declarations

- **Section 4 (`\label{sec:icc}`, Eqs. `\eqref{eq:ramp}`--`\eqref{eq:Ficc}`)**:
  `rampPenalty`, `iccConstraintSet`, `lintegral_rampPenalty_eq_lintegral_meas_lt`,
  `integral_rampPenalty_eq_integral_meas_lt`, `iccConstraint_rampPenalty_iff_integral_meas_lt`.
- **Section 4.1 (Proposition 12 `\label{thm:etaphiconditions}`, Examples 13--14, Remark 15)**:
  `convexOn_iccFunctional`, `convex_iccConstraintSet`,
  `convexOn_expectedCost_iccConstraintSet`, `convex_effectiveDomain_icc_erealPos`,
  `convex_sublevel_icc_erealPos`, `erealExpectationNeg_icc_le_convex_comb`,
  `convex_iccConstraintSet_rampPenalty`, `convexOn_expectedCost_iccConstraintSet_rampPenalty`,
  `convex_effectiveDomain_icc_erealPos_rampPenalty`, `convex_sublevel_icc_erealPos_rampPenalty`,
  `convex_iccConstraintSet_polytopic`, `ellipsoidConstraint`,
  `convexOn_ellipsoidConstraint_of_posSemidef`, `convex_iccConstraintSet_ellipsoid`,
  `convex_iccConstraintSet_expected`.
- **Section 4.2 (Lemma 16, Proposition 17, Corollary 18)**:
  `gaussianRampG`, `integral_rampPenalty_gaussianReal_of_pos`,
  `integral_rampPenalty_gaussianReal`, `iccPolyMean`, `iccPolyStd`, `iccJointNoiseMat`,
  `iccQuadMeanCost`, `iccQuadNoiseCost`, `integral_quadForm_closedLoopJoint_eq_iccQuadCost`,
  `integral_rampPenalty_polytopic_eq_of_pos`, `integral_rampPenalty_polytopic_eq`,
  `mem_iccConstraintSet_polytopic_rampPenalty_iff`, `IccFlatIndex`, `policyFlattenEquiv`,
  `iccFlatCausalMat`, `iccFlatCausalMat_mulVec_eq_zero_iff`, `iccFlatSelectMeanMat`,
  `iccFlatSelectNoiseColMat`, `iccFlatMeanQuadTerm`, `iccFlatNoiseColQuadTerm`, `iccFlatQuadObj`,
  `iccFlatQuadObj_eq`, `iccFlatMeanOffset`, `iccFlatMeanGrad`, `iccFlatNoiseOffset`,
  `iccFlatNoiseMat`, `iccFlatConstraint`, `iccFlatConstraintExt`, `casestudy_icc_equiv`,
  `casestudy_icc_equiv_of_ne_zero`, `iccFlatConstraintGrad`, `iccFlatConstraintHessianMat`,
  `iccFlatConstraintHessian`, `hasGradientAt_iccFlatConstraint`,
  `hasFDerivAt_iccFlatConstraintGrad`, `exists_icc_nontrivial_witness`.

## Source correspondence

Anchored to `ConvexSMPC.tex` (Section 4, lines 1263--1583:
Eqs. `\eqref{eq:ramp}`--`\eqref{eq:Ficc}`, Proposition 12 `\label{thm:etaphiconditions}`,
Examples 13--14 `\label{ex:followon1}`, Remark 15, Lemma 16, Proposition 17, Corollary 18).
Eq. `\eqref{eq:casestudy}` omits the outer `\mathbb{E}[\cdot]` restored in Proposition 17; the
quotient $\sigma g(\mu / \sigma)$ requires $\sigma = \|v + L\bar{\theta}\| > 0$ (continuous
extension at $\sigma = 0$ is $\max(\mu, 0)$).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_0905_3447
open Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology
/-! ### Private Euclidean and matrix helpers -/
section Helpers

private lemma inner_toEuclideanLin_eq_transpose {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪Mᵀ.toEuclideanLin u, v⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [← LinearMap.adjoint_inner_left, ← hadj]
private lemma toEuclideanLin_eval {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    M.toEuclideanLin x i = ∑ j, M i j * x j := rfl
private lemma toEuclideanLin_add_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M N : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (M + N).toEuclideanLin x = M.toEuclideanLin x + N.toEuclideanLin x := by
  ext i; simp [toEuclideanLin_eval]
private lemma toEuclideanLin_mul_apply {ι κ ν : Type*}
    [Finite ι] [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (M : Matrix ι κ ℝ) (N : Matrix κ ν ℝ) (x : EuclideanSpace ℝ ν) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  have := Fintype.ofFinite ι
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
private lemma euclidean_real_inner_eq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ i, x i * y i := by simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
private lemma toEuclideanCLM_vecMulVec {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ κ) (v h : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin h = ⟪v, h⟫ • u := by
  ext i; simp only [toEuclideanLin_eval, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    euclidean_real_inner_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma fromRows_toEuclideanLin {ι₁ ι₂ κ : Type*} [Fintype κ] [DecidableEq κ]
    (M₁ : Matrix ι₁ κ ℝ) (M₂ : Matrix ι₂ κ ℝ) (x : EuclideanSpace ℝ κ) :
    (Matrix.fromRows M₁ M₂).toEuclideanLin x =
      WithLp.toLp 2 (Sum.elim (M₁.toEuclideanLin x).ofLp (M₂.toEuclideanLin x).ofLp) := by
  ext (i | j) <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
private lemma polytopic_coord_inner_eq {N m n r : ℕ}
    (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ) (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin r) (w : EuclideanSpace ℝ (Fin N × Fin n)) :
    (polytopicNoiseMat A B Tx Tu G).toEuclideanLin w i = ⟪polytopicNoiseRow A B Tx Tu G i, w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polytopicNoiseRow_apply,
    toEuclideanLin_eval]; exact Finset.sum_congr rfl fun j _ ↦ by ring
end Helpers

/-! ### Section 4: Ramp penalty, integrated chance constraint set, and Tonelli identity -/

section IntegratedChanceFormulation

/-- Positive-part (ramp) penalty $\varphi(z) = \max(z, 0)$. -/
def rampPenalty (z : ℝ) : ℝ := max z 0
/-- Definitional formula for `rampPenalty`. -/
theorem rampPenalty_def (z : ℝ) : rampPenalty z = max z 0 := rfl
/-- On nonpositive inputs, `rampPenalty` vanishes. -/
@[simp, grind =] theorem rampPenalty_of_nonpos {z : ℝ} (hz : z ≤ 0) : rampPenalty z = 0 :=
  max_eq_right hz
/-- On positive inputs, `rampPenalty` is the identity. -/
@[simp, grind =] theorem rampPenalty_of_pos {z : ℝ} (hz : 0 < z) : rampPenalty z = z :=
  max_eq_left hz.le
/-- `rampPenalty` is everywhere nonnegative. -/
theorem rampPenalty_nonneg (z : ℝ) : 0 ≤ rampPenalty z := le_max_right z 0
/-- `rampPenalty` is monotone nondecreasing on `ℝ`. -/
theorem monotone_rampPenalty : Monotone rampPenalty := fun _ _ h ↦ max_le_max_right 0 h
/-- `rampPenalty` is globally convex on `ℝ`. -/
theorem convexOn_rampPenalty : ConvexOn ℝ Set.univ rampPenalty := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [rampPenalty_def, smul_eq_mul]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
    (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
    (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
/-- Continuity of `rampPenalty`. -/
theorem continuous_rampPenalty : Continuous rampPenalty := by
  rw [funext rampPenalty_def]; exact continuous_id.max continuous_const
/-- Measurability of `rampPenalty`. -/
@[fun_prop] theorem measurable_rampPenalty : Measurable rampPenalty :=
  continuous_rampPenalty.measurable

section IccSetDefs

variable {N m n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
  (ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ)
  (φᵢ : Fin r → ℝ → ℝ) (βᵢ : Fin r → ℝ)

/-- Integrated chance constraint feasible set
$\mathcal{F}_{\mathrm{ICC}} = \{\theta \in \Theta \mid \forall i,\,
\mathbb{E}[\varphi_i(\eta_i(\bar{x}_\theta, \bar{u}_\theta))] \le \beta_i\}$. -/
def iccConstraintSet :
    Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :=
  {θ ∈ causalPolicySubspace N m n |
    ∀ i : Fin r, ∫ ω, φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω))) ∂P ≤ βᵢ i}
/-- Membership characterization of `iccConstraintSet`. -/
@[simp, grind =] theorem mem_iccConstraintSet
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    θ ∈ iccConstraintSet P A B x₀ wBar ηᵢ φᵢ βᵢ ↔ θ ∈ causalPolicySubspace N m n ∧
      ∀ i : Fin r, ∫ ω, φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω))) ∂P ≤ βᵢ i := Iff.rfl

end IccSetDefs

private lemma lt_rampPenalty_iff_of_pos {s z : ℝ} (hs : 0 < s) : s < rampPenalty z ↔ s < z :=
  ⟨fun h ↦ (lt_max_iff.mp h).resolve_right (not_lt.mpr hs.le), fun h ↦ lt_max_iff.mpr (Or.inl h)⟩

/-- Extended-real (`ENNReal`) Tonelli identity for `rampPenalty`. -/
theorem lintegral_rampPenalty_eq_lintegral_meas_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {η : Ω → ℝ} (hη : AEMeasurable η P) :
    ∫⁻ ω, ENNReal.ofReal (rampPenalty (η ω)) ∂P = ∫⁻ s in Set.Ioi (0 : ℝ), P {ω | s < η ω} := by
  have hm := measurable_rampPenalty.comp_aemeasurable hη
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt P (ae_of_all P fun _ ↦ rampPenalty_nonneg _) hm]
  exact setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
    congr 1; ext ω; exact lt_rampPenalty_iff_of_pos hs

/-- Tonelli tail-integral identity for `rampPenalty`:
$\mathbb{E}[\max(\eta, 0)] = \int_0^{+\infty} \mathbb{P}(\eta > s)\,ds$. -/
theorem integral_rampPenalty_eq_integral_meas_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℝ} (hη : Integrable (fun ω ↦ rampPenalty (η ω)) P) :
    ∫ ω, rampPenalty (η ω) ∂P = ∫ s in Set.Ioi (0 : ℝ), P.real {ω | s < η ω} := by
  rw [hη.integral_eq_integral_meas_lt (ae_of_all P fun ω ↦ rampPenalty_nonneg (η ω))]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
    congr 1; ext ω; exact lt_rampPenalty_iff_of_pos hs

/-- Equivalence between the ramp expectation constraint and the tail-probability integral bound. -/
theorem iccConstraint_rampPenalty_iff_integral_meas_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℝ} (hη : Integrable (fun ω ↦ rampPenalty (η ω)) P) (β : ℝ) :
    (∫ ω, rampPenalty (η ω) ∂P ≤ β) ↔ (∫ s in Set.Ioi (0 : ℝ), P.real {ω | s < η ω} ≤ β) := by
  rw [integral_rampPenalty_eq_integral_meas_lt hη]

end IntegratedChanceFormulation

/-! ### Section 4.1: Convexity of integrated chance constraints (Prop. 12, Exs. 13--14, Rem. 15) -/

section ConvexityOfICC

private lemma convexOn_comp_closedLoopJoint_of_convex {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin N × Fin n))
    {η : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hη : ConvexOn ℝ Set.univ η) : ConvexOn ℝ (causalPolicySubspace N m n :
      Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)))
      (fun θ ↦ η (closedLoopJoint A B x₀ θ w)) :=
  (hη.comp_affineMap (closedLoopJointAffineParam A B x₀ w)).subset (Set.subset_univ _)
    (convex_causalPolicySubspace N m n)

private lemma integrable_neg_rampPenalty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) : Integrable (fun ω ↦ max (-(rampPenalty (f ω))) 0) P := by
  rw [show (fun ω ↦ max (-(rampPenalty (f ω))) 0) = 0 from funext fun ω ↦
    max_eq_right (neg_nonpos.mpr (rampPenalty_nonneg (f ω)))]
  exact integrable_zero _ _ _

private lemma convex_subspace_iInter {N m n r : ℕ}
    (p : Fin r → (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ ×
      EuclideanSpace ℝ (Fin N × Fin m)) → Prop)
    (hp : ∀ i, Convex ℝ {θ ∈ causalPolicySubspace N m n | p i θ}) :
    Convex ℝ {θ ∈ causalPolicySubspace N m n | ∀ i, p i θ} := by
  have hset : {θ ∈ causalPolicySubspace N m n | ∀ i, p i θ} = (causalPolicySubspace N m n :
      Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))) ∩
      ⋂ i, {θ ∈ causalPolicySubspace N m n | p i θ} := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iInter]
    exact ⟨fun ⟨hθ, h⟩ ↦ ⟨hθ, fun i ↦ ⟨hθ, h i⟩⟩, fun ⟨hθ, h⟩ ↦ ⟨hθ, fun i ↦ (h i).2⟩⟩
  rw [hset]; exact (convex_causalPolicySubspace N m n).inter (convex_iInter hp)

/-- Each scalar component of a polytopic constraint `T^x x̄ + T^u ū - y` is convex. -/
theorem convexOn_polytopicConstraint_coord {N m n r : ℕ}
    (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ)
    (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    ConvexOn ℝ Set.univ (fun z ↦ polytopicConstraint Tx Tu y z i) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ hab ↦ ?_⟩
  dsimp only
  rw [polytopicConstraint_def, polytopicConstraint_def, polytopicConstraint_def]
  have hx : (WithLp.toLp 2 fun p ↦ (a • z₁ + b • z₂) (Sum.inl p)) =
      a • (WithLp.toLp 2 fun p ↦ z₁ (Sum.inl p)) +
        b • (WithLp.toLp 2 fun p ↦ z₂ (Sum.inl p)) := by ext p; simp
  have hu : (WithLp.toLp 2 fun q ↦ (a • z₁ + b • z₂) (Sum.inr q)) =
      a • (WithLp.toLp 2 fun q ↦ z₁ (Sum.inr q)) +
        b • (WithLp.toLp 2 fun q ↦ z₂ (Sum.inr q)) := by ext q; simp
  rw [hx, hu, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc _ = (a * (Tx.toEuclideanLin (WithLp.toLp 2 fun p ↦ z₁ (Sum.inl p)) i +
          Tu.toEuclideanLin (WithLp.toLp 2 fun q ↦ z₁ (Sum.inr q)) i) +
        b * (Tx.toEuclideanLin (WithLp.toLp 2 fun p ↦ z₂ (Sum.inl p)) i +
          Tu.toEuclideanLin (WithLp.toLp 2 fun q ↦ z₂ (Sum.inr q)) i)) -
        (a + b) * y i := by rw [hab, one_mul]; ring
    _ ≤ _ := by linarith

section EllipsoidSec

variable {N m n : ℕ} (Xi : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
  ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ)
  (delta : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)))

/-- Ellipsoidal constraint function $\eta(z) = (z - \delta)^\top \Xi (z - \delta) - 1$. -/
def ellipsoidConstraint (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) : ℝ :=
  ⟪z - delta, Xi.toEuclideanLin (z - delta)⟫ - 1
/-- Definitional formula for `ellipsoidConstraint`. -/
theorem ellipsoidConstraint_def
    (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) :
    ellipsoidConstraint Xi delta z = ⟪z - delta, Xi.toEuclideanLin (z - delta)⟫ - 1 := rfl
/-- Continuity of `ellipsoidConstraint`. -/
theorem continuous_ellipsoidConstraint : Continuous (ellipsoidConstraint Xi delta) := by
  rw [funext (ellipsoidConstraint_def Xi delta)]
  exact ((continuous_id.sub continuous_const).inner
    (Xi.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const))).sub continuous_const
/-- Measurability of `ellipsoidConstraint`. -/
@[fun_prop] theorem measurable_ellipsoidConstraint : Measurable (ellipsoidConstraint Xi delta) :=
  (continuous_ellipsoidConstraint Xi delta).measurable
/-- For positive-semidefinite `Xi`, `z ↦ ellipsoidConstraint Xi delta z` is globally convex. -/
theorem convexOn_ellipsoidConstraint_of_posSemidef (hXi : Xi.PosSemidef) :
    ConvexOn ℝ Set.univ (ellipsoidConstraint Xi delta) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • z₁ + b • z₂ - delta = a • (z₁ - delta) + b • (z₂ - delta) := by
    ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * z₁ k + b * z₂ k - delta k = a * z₁ k + b * z₂ k - (a + b) * delta k := by
          rw [hab, one_mul]
      _ = _ := by ring
  have hq := (convexOn_univ_quadForm_of_posSemidef hXi).2 (Set.mem_univ (z₁ - delta))
    (Set.mem_univ (z₂ - delta)) ha hb hab
  simp only [ellipsoidConstraint_def, smul_eq_mul] at hq ⊢; rw [hcomb]
  linarith [show a * (⟪z₁ - delta, Xi.toEuclideanLin (z₁ - delta)⟫ - 1) +
      b * (⟪z₂ - delta, Xi.toEuclideanLin (z₂ - delta)⟫ - 1) =
    (a * ⟪z₁ - delta, Xi.toEuclideanLin (z₁ - delta)⟫ +
      b * ⟪z₂ - delta, Xi.toEuclideanLin (z₂ - delta)⟫) - (a + b) by ring, hab]

end EllipsoidSec

section Prop12Context

variable {N m n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))

/-- For convex `η`, monotone nondecreasing convex `φ`, and integrable compositions on
`causalPolicySubspace N m n`, the expected penalty is convex on `causalPolicySubspace N m n`. -/
theorem convexOn_iccFunctional {η : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    {φ : ℝ → ℝ} (hη_conv : ConvexOn ℝ Set.univ η) (hφ_mono : Monotone φ)
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hJ_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ φ (η (closedLoopJoint A B x₀ θ (wBar ω)))) P) :
    ConvexOn ℝ (causalPolicySubspace N m n :
        Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)))
      (fun θ ↦ ∫ ω, φ (η (closedLoopJoint A B x₀ θ (wBar ω))) ∂P) :=
  convexOn_integral_comp P (ae_of_all P fun _ _ _ ↦ Set.mem_univ _)
    (ae_of_all P fun ω ↦ convexOn_comp_closedLoopJoint_of_convex A B x₀ (wBar ω) hη_conv)
    (hφ_mono.monotoneOn Set.univ) hφ_conv hJ_int

/-- Convexity of the integrated chance constraint feasible set `iccConstraintSet`. -/
theorem convex_iccConstraintSet
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    {φᵢ : Fin r → ℝ → ℝ} (βᵢ : Fin r → ℝ) (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i))
    (hφ_mono : ∀ i, Monotone (φᵢ i)) (hφ_conv : ∀ i, ConvexOn ℝ Set.univ (φᵢ i))
    (hJ_int : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) P) :
    Convex ℝ (iccConstraintSet P A B x₀ wBar ηᵢ φᵢ βᵢ) :=
  convex_subspace_iInter (fun i θ ↦ ∫ ω, φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω))) ∂P ≤ βᵢ i)
    fun i ↦ (convexOn_iccFunctional P A B x₀ wBar (hη_conv i) (hφ_mono i) (hφ_conv i)
      (hJ_int i)).convex_le (βᵢ i)

/-- Convexity of the expected cost over the integrated chance constraint feasible set. -/
theorem convexOn_expectedCost_iccConstraintSet
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    {φᵢ : Fin r → ℝ → ℝ} (βᵢ : Fin r → ℝ) (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i))
    (hφ_mono : ∀ i, Monotone (φᵢ i)) (hφ_conv : ∀ i, ConvexOn ℝ Set.univ (φᵢ i))
    (hJ_int : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) P)
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V) (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ (iccConstraintSet P A B x₀ wBar ηᵢ φᵢ βᵢ)
      (fun θ ↦ ∫ ω, V (closedLoopJoint A B x₀ θ (wBar ω)) ∂P) :=
  (convexOn_expectedCost_of_convex P A B x₀ wBar hV_conv hV_int).subset (fun _ hθ ↦ hθ.1)
    (convex_iccConstraintSet P A B x₀ wBar βᵢ hη_conv hφ_mono hφ_conv hJ_int)

/-- When negative parts are integrable, the joint finite `erealExpectationPos` effective domain
in `causalPolicySubspace N m n` is convex. -/
theorem convex_effectiveDomain_icc_erealPos
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    {φᵢ : Fin r → ℝ → ℝ} (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i))
    (hφ_mono : ∀ i, Monotone (φᵢ i)) (hφ_conv : ∀ i, ConvexOn ℝ Set.univ (φᵢ i))
    (hJ_meas : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      AEStronglyMeasurable (fun ω ↦ φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) P)
    (hJ_neg : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ max (-(φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω))))) 0) P) :
    Convex ℝ {θ ∈ causalPolicySubspace N m n | ∀ i : Fin r, erealExpectationPos P
        (fun ω ↦ φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) ≠ ⊤} :=
  convex_subspace_iInter (fun i θ ↦ erealExpectationPos P
      (fun ω ↦ φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) ≠ ⊤) fun i ↦
    convex_effectiveDomain_erealExpectationPos_comp P (ae_of_all P fun _ _ _ ↦ Set.mem_univ _)
      (ae_of_all P fun ω ↦ convexOn_comp_closedLoopJoint_of_convex A B x₀ (wBar ω) (hη_conv i))
      ((hφ_mono i).monotoneOn Set.univ) (hφ_conv i) (hJ_meas i) (hJ_neg i)

/-- When negative parts are integrable, the extended-real integrated chance constraint
sublevel set in `causalPolicySubspace N m n` is convex. -/
theorem convex_sublevel_icc_erealPos
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    {φᵢ : Fin r → ℝ → ℝ} (βᵢ : Fin r → ℝ) (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i))
    (hφ_mono : ∀ i, Monotone (φᵢ i)) (hφ_conv : ∀ i, ConvexOn ℝ Set.univ (φᵢ i))
    (hJ_meas : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      AEStronglyMeasurable (fun ω ↦ φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) P)
    (hJ_neg : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ max (-(φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω))))) 0) P) :
    Convex ℝ {θ ∈ causalPolicySubspace N m n | ∀ i : Fin r, erealExpectationPos P
        (fun ω ↦ φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) ≤ (βᵢ i : EReal)} := by
  refine convex_subspace_iInter (fun i θ ↦ erealExpectationPos P
      (fun ω ↦ φᵢ i (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) ≤ (βᵢ i : EReal)) fun i ↦ ?_
  have hep := convex_epigraph_erealExpectationPos_comp P (ae_of_all P fun _ _ _ ↦ Set.mem_univ _)
    (ae_of_all P fun ω ↦ convexOn_comp_closedLoopJoint_of_convex A B x₀ (wBar ω) (hη_conv i))
    ((hφ_mono i).monotoneOn Set.univ) (hφ_conv i) (hJ_meas i) (hJ_neg i)
  rintro θ₁ ⟨h₁, hp₁⟩ θ₂ ⟨h₂, hp₂⟩ a b ha hb hab
  have hres := hep (x := (θ₁, βᵢ i)) ⟨h₁, hp₁⟩ (y := (θ₂, βᵢ i)) ⟨h₂, hp₂⟩ ha hb hab
  have h2 : (a • (θ₁, βᵢ i) + b • (θ₂, βᵢ i)).2 = βᵢ i := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc a * βᵢ i + b * βᵢ i = (a + b) * βᵢ i := by ring
      _ = βᵢ i := by rw [hab, one_mul]
  exact ⟨hres.1, by simpa only [h2, Prod.fst_add, Prod.smul_fst] using hres.2⟩

/-- When positive parts are integrable, `erealExpectationNeg` satisfies the extended-real
convexity inequality on `causalPolicySubspace N m n`. -/
theorem erealExpectationNeg_icc_le_convex_comb
    {η : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ} {φ : ℝ → ℝ}
    (hη_conv : ConvexOn ℝ Set.univ η) (hφ_mono : Monotone φ) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hJ_meas : ∀ θ ∈ causalPolicySubspace N m n,
      AEStronglyMeasurable (fun ω ↦ φ (η (closedLoopJoint A B x₀ θ (wBar ω)))) P)
    (hJ_pos : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ max (φ (η (closedLoopJoint A B x₀ θ (wBar ω)))) 0) P)
    {θ₁ θ₂ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)}
    (h₁ : θ₁ ∈ causalPolicySubspace N m n) (h₂ : θ₂ ∈ causalPolicySubspace N m n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    erealExpectationNeg P (fun ω ↦ φ (η (closedLoopJoint A B x₀ (a • θ₁ + b • θ₂) (wBar ω)))) ≤
      (a : EReal) * erealExpectationNeg P (fun ω ↦ φ (η (closedLoopJoint A B x₀ θ₁ (wBar ω)))) +
        (b : EReal) * erealExpectationNeg P (fun ω ↦ φ (η (closedLoopJoint A B x₀ θ₂ (wBar ω)))) :=
  erealExpectationNeg_comp_le_convex_comb P (ae_of_all P fun _ _ _ ↦ Set.mem_univ _)
    (ae_of_all P fun ω ↦ convexOn_comp_closedLoopJoint_of_convex A B x₀ (wBar ω) hη_conv)
    (hφ_mono.monotoneOn Set.univ) hφ_conv hJ_meas hJ_pos h₁ h₂ ha hb hab

/-- Specialization of `convex_iccConstraintSet` to `rampPenalty`. -/
theorem convex_iccConstraintSet_rampPenalty
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (βᵢ : Fin r → ℝ) (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i))
    (hJ_int : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ rampPenalty (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) P) :
    Convex ℝ (iccConstraintSet P A B x₀ wBar ηᵢ (fun _ ↦ rampPenalty) βᵢ) :=
  convex_iccConstraintSet P A B x₀ wBar βᵢ hη_conv (fun _ ↦ monotone_rampPenalty)
    (fun _ ↦ convexOn_rampPenalty) hJ_int

/-- Specialization of `convexOn_expectedCost_iccConstraintSet` to `rampPenalty`. -/
theorem convexOn_expectedCost_iccConstraintSet_rampPenalty
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (βᵢ : Fin r → ℝ) (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i))
    (hJ_int : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ rampPenalty (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) P)
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V) (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ (iccConstraintSet P A B x₀ wBar ηᵢ (fun _ ↦ rampPenalty) βᵢ)
      (fun θ ↦ ∫ ω, V (closedLoopJoint A B x₀ θ (wBar ω)) ∂P) :=
  convexOn_expectedCost_iccConstraintSet P A B x₀ wBar βᵢ hη_conv (fun _ ↦ monotone_rampPenalty)
    (fun _ ↦ convexOn_rampPenalty) hJ_int hV_conv hV_int

/-- Because `rampPenalty ≥ 0`, extended-real effective-domain convexity holds unconditionally. -/
theorem convex_effectiveDomain_icc_erealPos_rampPenalty (hw_meas : AEMeasurable wBar P)
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hη_meas : ∀ i, Measurable (ηᵢ i)) (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i)) :
    Convex ℝ {θ ∈ causalPolicySubspace N m n | ∀ i : Fin r, erealExpectationPos P
        (fun ω ↦ rampPenalty (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) ≠ ⊤} :=
  convex_effectiveDomain_icc_erealPos P A B x₀ wBar hη_conv (fun _ ↦ monotone_rampPenalty)
    (fun _ ↦ convexOn_rampPenalty) (fun i θ _ ↦ (measurable_rampPenalty.comp ((hη_meas i).comp
      (measurable_closedLoopJoint_noise A B x₀ θ))).comp_aemeasurable
      hw_meas |>.aestronglyMeasurable) (fun _ _ _ ↦ integrable_neg_rampPenalty P _)

/-- Because `rampPenalty ≥ 0`, extended-real sublevel convexity holds unconditionally. -/
theorem convex_sublevel_icc_erealPos_rampPenalty (hw_meas : AEMeasurable wBar P)
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (βᵢ : Fin r → ℝ) (hη_meas : ∀ i, Measurable (ηᵢ i))
    (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i)) :
    Convex ℝ {θ ∈ causalPolicySubspace N m n | ∀ i : Fin r, erealExpectationPos P
        (fun ω ↦ rampPenalty (ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω)))) ≤ (βᵢ i : EReal)} :=
  convex_sublevel_icc_erealPos P A B x₀ wBar βᵢ hη_conv (fun _ ↦ monotone_rampPenalty)
    (fun _ ↦ convexOn_rampPenalty) (fun i θ _ ↦ (measurable_rampPenalty.comp ((hη_meas i).comp
      (measurable_closedLoopJoint_noise A B x₀ θ))).comp_aemeasurable
      hw_meas |>.aestronglyMeasurable) (fun _ _ _ ↦ integrable_neg_rampPenalty P _)

/-- For polytopic constraints with integrable `wBar` and `rampPenalty`, `iccConstraintSet` is
convex. -/
theorem convex_iccConstraintSet_polytopic (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ)
    (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin r))
    (hw_int : Integrable wBar P) (βᵢ : Fin r → ℝ) :
    Convex ℝ (iccConstraintSet P A B x₀ wBar
      (fun i z ↦ polytopicConstraint Tx Tu y z i) (fun _ ↦ rampPenalty) βᵢ) := by
  refine convex_iccConstraintSet_rampPenalty P A B x₀ wBar βᵢ
    (fun i ↦ convexOn_polytopicConstraint_coord Tx Tu y i) fun i θ _ ↦ ?_
  have hint_lin : Integrable (fun ω ↦ polytopicOffset A B x₀ Tx Tu y θ.2 i +
      ⟪polytopicNoiseRow A B Tx Tu θ.1 i, wBar ω⟫) P := (integrable_const _).add
    ((innerSL ℝ (polytopicNoiseRow A B Tx Tu θ.1 i)).integrable_comp hw_int)
  have heq' : (fun ω ↦ rampPenalty (polytopicConstraint Tx Tu y
      (closedLoopJoint A B x₀ θ (wBar ω)) i)) = fun ω ↦ max
        (polytopicOffset A B x₀ Tx Tu y θ.2 i + ⟪polytopicNoiseRow A B Tx Tu θ.1 i, wBar ω⟫)
        0 := funext fun ω ↦ by
    rw [rampPenalty_def, polytopicConstraint_closedLoopJoint, PiLp.add_apply,
      polytopic_coord_inner_eq Tx Tu θ.1 A B i (wBar ω)]
  rw [heq']; exact hint_lin.pos_part

/-- For positive-semidefinite ellipsoidal constraints and monotone convex penalties `φᵢ`,
`iccConstraintSet` is convex. -/
theorem convex_iccConstraintSet_ellipsoid
    {Xi : Fin r → Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
      ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ} (hXi : ∀ i, (Xi i).PosSemidef)
    (delta : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)))
    {φᵢ : Fin r → ℝ → ℝ} (βᵢ : Fin r → ℝ) (hφ_mono : ∀ i, Monotone (φᵢ i))
    (hφ_conv : ∀ i, ConvexOn ℝ Set.univ (φᵢ i)) (hJ_int : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ φᵢ i (ellipsoidConstraint (Xi i) (delta i)
        (closedLoopJoint A B x₀ θ (wBar ω)))) P) :
    Convex ℝ (iccConstraintSet P A B x₀ wBar
      (fun i z ↦ ellipsoidConstraint (Xi i) (delta i) z) φᵢ βᵢ) :=
  convex_iccConstraintSet P A B x₀ wBar βᵢ
    (fun i ↦ convexOn_ellipsoidConstraint_of_posSemidef (Xi i) (delta i) (hXi i))
    hφ_mono hφ_conv hJ_int

/-- Expected-value constraints `𝔼[ηᵢ(x̄_θ, ū_θ)] ≤ βᵢ` arise as `φᵢ _ z = z` and yield a
convex feasible set. -/
theorem convex_iccConstraintSet_expected
    {ηᵢ : Fin r → EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (βᵢ : Fin r → ℝ) (hη_conv : ∀ i, ConvexOn ℝ Set.univ (ηᵢ i))
    (hJ_int : ∀ i, ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ ηᵢ i (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    Convex ℝ (iccConstraintSet P A B x₀ wBar ηᵢ (fun _ z ↦ z) βᵢ) :=
  convex_iccConstraintSet P A B x₀ wBar βᵢ hη_conv (fun _ ↦ monotone_id)
    (fun _ ↦ convexOn_id convex_univ) hJ_int

end Prop12Context
end ConvexityOfICC

/-! ### Section 4.2: Gaussian ramp (Lemma 16), quadratic split, NLP, gradient & Hessian -/

section GaussianRampAndReformulation

/-- Standard Gaussian ramp expectation function $g(x) = \frac{x}{2}\mathrm{erfc}(-x/\sqrt{2}) +
\frac{1}{\sqrt{2\pi}}\exp(-x^2/2)$. -/
def gaussianRampG (x : ℝ) : ℝ :=
  (x / 2) * TauCeti.Real.erfc (-x / √2) + (1 / √(2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)
/-- Definitional formula for `gaussianRampG`. -/
theorem gaussianRampG_def (x : ℝ) : gaussianRampG x = (x / 2) * TauCeti.Real.erfc (-x / √2) +
    (1 / √(2 * Real.pi)) * Real.exp (-(x ^ 2) / 2) := rfl
/-- Evaluation of `gaussianRampG` at `0`: $g(0) = \frac{1}{\sqrt{2\pi}}$. -/
@[simp] theorem gaussianRampG_zero : gaussianRampG 0 = 1 / √(2 * Real.pi) := by
  simp [gaussianRampG_def]

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) volume := by
  have h1 := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
    (integrable_abs_gaussianReal 0 1)
  have hcont : Continuous (gaussianPDFReal 0 1) := by rw [funext gaussianPDFReal_zero_one]; fun_prop
  refine h1.mono' (continuous_id.mul hcont).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
  rw [mul_comm]

private lemma integral_Ioi_mul_gaussianPDFReal_zero_one (a : ℝ) :
    ∫ u in Set.Ioi a, u * gaussianPDFReal 0 1 u = gaussianPDFReal 0 1 a := by
  have hderiv : ∀ u ∈ Set.Ici a,
      HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t) (u * gaussianPDFReal 0 1 u) u := fun u _ ↦ by
    convert (hasDerivAt_gaussianPDFReal 0 1 u).neg using 1
    simp only [sub_zero, NNReal.coe_one, div_one, neg_mul, neg_neg]
  have htend : Filter.Tendsto (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) Filter.atTop (𝓝 0) := by
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
        ((Filter.tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).atTop_div_const
          (by norm_num : (0 : ℝ) < 2))
    have hmul := hexp.const_mul (-(1 / √(2 * Real.pi)))
    rw [mul_zero] at hmul
    exact hmul.congr fun t ↦ by rw [gaussianPDFReal_zero_one, one_div]; ring
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_gaussianPDFReal_zero_one.integrableOn htend

private lemma integral_rampPenalty_add_gaussianReal_zero_one (x : ℝ) :
    ∫ u, rampPenalty (x + u) ∂(gaussianReal 0 1) = gaussianRampG x := by
  have hrhs : ∫ u, rampPenalty (x + u) ∂(gaussianReal 0 1) =
      ∫ u, gaussianPDFReal 0 1 u * rampPenalty (x + u) := by
    simpa only [smul_eq_mul] using integral_gaussianReal_eq_integral_smul
      (μ := 0) (v := (1 : ℝ≥0)) one_ne_zero (f := fun u ↦ rampPenalty (x + u))
  have hint_full : Integrable (fun u ↦ gaussianPDFReal 0 1 u * rampPenalty (x + u)) volume := by
    have hint_g : Integrable (fun u ↦ rampPenalty (x + u)) (gaussianReal 0 1) := by
      refine ((integrable_const |x|).add (integrable_abs_gaussianReal 0 1)).mono'
        (continuous_rampPenalty.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (rampPenalty_nonneg _)]
      exact max_le ((le_abs_self (x + u)).trans (abs_add_le x u))
        (add_nonneg (abs_nonneg x) (abs_nonneg u))
    simpa only [smul_eq_mul] using
      (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp hint_g
  have hcompl : ∫ u in (Set.Ioi (-x))ᶜ, gaussianPDFReal 0 1 u * rampPenalty (x + u) = 0 := by
    rw [Set.compl_Ioi]; exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      rw [rampPenalty_of_nonpos (by linarith [Set.mem_Iic.mp hu]), mul_zero]
  have hpos_int : ∫ u in Set.Ioi (-x), gaussianPDFReal 0 1 u * rampPenalty (x + u) =
      ∫ u in Set.Ioi (-x), (x * gaussianPDFReal 0 1 u + u * gaussianPDFReal 0 1 u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [rampPenalty_of_pos (by linarith [Set.mem_Ioi.mp hu])]; ring
  have hterm1 : ∫ u in Set.Ioi (-x), x * gaussianPDFReal 0 1 u =
      (x / 2) * TauCeti.Real.erfc (-x / √2) := by
    rw [integral_const_mul, show ∫ u in Set.Ioi (-x), gaussianPDFReal 0 1 u =
        (gaussianReal 0 1).real (Set.Ioi (-x)) by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ gaussianPDFReal_nonneg 0 1 u)],
      measureReal_Ioi_gaussianReal 0 one_ne_zero (-x)]
    simp only [sub_zero, NNReal.coe_one, mul_one]; ring
  have hterm2 : ∫ u in Set.Ioi (-x), u * gaussianPDFReal 0 1 u =
      (1 / √(2 * Real.pi)) * Real.exp (-(x ^ 2) / 2) := by
    rw [integral_Ioi_mul_gaussianPDFReal_zero_one (-x), gaussianPDFReal_zero_one]
    simp only [even_two, Even.neg_pow, neg_div, one_div]
  rw [hrhs, ← integral_add_compl (measurableSet_Ioi (a := -x)) hint_full, hcompl, add_zero,
    hpos_int, integral_add ((integrable_gaussianPDFReal 0 1).const_mul x).integrableOn
      integrable_mul_gaussianPDFReal_zero_one.integrableOn, hterm1, hterm2, gaussianRampG_def]

/-- Closed-form ramp expectation for `z ~ N(μ, v)` with `0 < v`:
$\mathbb{E}[\max(z, 0)] = \sqrt{v}\, g(\mu / \sqrt{v})$. -/
theorem integral_rampPenalty_gaussianReal_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (hz : HasLaw z (gaussianReal μ v) P) :
    ∫ ω, rampPenalty (z ω) ∂P = √(v : ℝ) * gaussianRampG (μ / √(v : ℝ)) := by
  set σ : ℝ := √(v : ℝ); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  have hlaw_aff : (gaussianReal 0 1).map (fun u ↦ μ + σ * u) = gaussianReal μ v := by
    rw [gaussianReal_map_const_add_const_mul 0 1 μ σ, mul_zero, add_zero, mul_one]
    exact congrArg (gaussianReal μ) (NNReal.coe_injective (Real.sq_sqrt hv.le))
  have h3 : (fun u ↦ rampPenalty (μ + σ * u)) = fun u ↦ σ * rampPenalty (μ / σ + u) :=
    funext fun u ↦ by simp only [rampPenalty_def]; rw [mul_max_of_nonneg _ _ hσ_pos.le,
      mul_zero, mul_add, mul_div_cancel₀ _ hσ_pos.ne']
  change ∫ ω, (rampPenalty ∘ z) ω ∂P = _
  rw [hz.integral_comp continuous_rampPenalty.aestronglyMeasurable, ← hlaw_aff,
    integral_map (by fun_prop) continuous_rampPenalty.aestronglyMeasurable, h3,
    integral_const_mul, integral_rampPenalty_add_gaussianReal_zero_one]

/-- Closed-form ramp expectation for `z ~ N(μ, v)`, extended continuously to `v = 0`. -/
theorem integral_rampPenalty_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → ℝ} (μ : ℝ) (v : ℝ≥0) (hz : HasLaw z (gaussianReal μ v) P) :
    ∫ ω, rampPenalty (z ω) ∂P =
      if (v : ℝ) = 0 then rampPenalty μ else √(v : ℝ) * gaussianRampG (μ / √(v : ℝ)) := by
  by_cases hv : (v : ℝ) = 0
  · have hv0 : v = 0 := NNReal.coe_eq_zero.mp hv; subst hv0; simp only [NNReal.coe_zero, ↓reduceIte]
    change ∫ ω, (rampPenalty ∘ z) ω ∂P = _
    rw [hz.integral_comp continuous_rampPenalty.aestronglyMeasurable, gaussianReal_zero_var,
      integral_dirac' _ _ continuous_rampPenalty.stronglyMeasurable]
  · simp only [hv, ↓reduceIte]
    exact integral_rampPenalty_gaussianReal_of_pos (lt_of_le_of_ne v.2 (Ne.symm hv)) hz

/-- Nonnegativity of `gaussianRampG`. -/
theorem gaussianRampG_nonneg (x : ℝ) : 0 ≤ gaussianRampG x := by
  have h := integral_rampPenalty_gaussianReal_of_pos (P := gaussianReal x 1) (z := id)
    (μ := x) (v := 1) zero_lt_one HasLaw.id
  simp only [NNReal.coe_one, Real.sqrt_one, one_mul, div_one, id_eq] at h
  rw [← h]; exact integral_nonneg fun t ↦ rampPenalty_nonneg t

/-! #### Proposition 17: Quadratic expectation split and scalar ICC reformulation -/

section Sec42PropDefs

variable {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin 1) (Fin (N + 1) × Fin n) ℝ)
  (Tu : Matrix (Fin 1) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin 1))

/-- Closed-loop polytopic mean offset $\mu(\bar{d})$ for `r = 1`. -/
def iccPolyMean (dBar : EuclideanSpace ℝ (Fin N × Fin m)) : ℝ :=
  polytopicOffset A B x₀ Tx Tu y dBar 0
/-- Definitional formula for `iccPolyMean`. -/
theorem iccPolyMean_def (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    iccPolyMean A B x₀ Tx Tu y dBar = polytopicOffset A B x₀ Tx Tu y dBar 0 := rfl
/-- Closed-loop polytopic standard deviation $\sigma(\bar{G})$ for `r = 1`. -/
def iccPolyStd (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) : ℝ :=
  ‖polytopicNoiseRow A B Tx Tu G 0‖
/-- Definitional formula for `iccPolyStd`. -/
theorem iccPolyStd_def (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    iccPolyStd A B Tx Tu G = ‖polytopicNoiseRow A B Tx Tu G 0‖ := rfl
/-- Nonnegativity of `iccPolyStd`. -/
theorem iccPolyStd_nonneg (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    0 ≤ iccPolyStd A B Tx Tu G := norm_nonneg _

end Sec42PropDefs

section Sec42QuadSplit

variable {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- Joint noise response matrix `[B̄ Ḡ + D̄; Ḡ]`. -/
def iccJointNoiseMat (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) (Fin N × Fin n) ℝ :=
  Matrix.fromRows (stackControlMat A B N * G + stackNoiseMat A N) G
/-- Definitional formula for `iccJointNoiseMat`. -/
theorem iccJointNoiseMat_def (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    iccJointNoiseMat A B G =
      Matrix.fromRows (stackControlMat A B N * G + stackNoiseMat A N) G := rfl

variable (x₀ : EuclideanSpace ℝ (Fin n))
  (M : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
    ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ)

/-- Deterministic mean quadratic cost $h_1(\bar{d})$ of the affine closed-loop trajectory. -/
def iccQuadMeanCost (dBar : EuclideanSpace ℝ (Fin N × Fin m)) : ℝ :=
  let z₀ := stackJoint
    ((stackStateInitMat A N).toEuclideanLin x₀ + (stackControlMat A B N).toEuclideanLin dBar) dBar
  ⟪z₀, M.toEuclideanLin z₀⟫
/-- Definitional formula for `iccQuadMeanCost`. -/
theorem iccQuadMeanCost_def (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    iccQuadMeanCost A B x₀ M dBar =
      let z₀ := stackJoint ((stackStateInitMat A N).toEuclideanLin x₀ +
        (stackControlMat A B N).toEuclideanLin dBar) dBar
      ⟪z₀, M.toEuclideanLin z₀⟫ := rfl

/-- Noise-covariance quadratic trace cost $h_2(\bar{G})$ under standard Gaussian noise. -/
def iccQuadNoiseCost (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) : ℝ :=
  ((iccJointNoiseMat A B G)ᵀ * M * iccJointNoiseMat A B G).trace
/-- Definitional formula for `iccQuadNoiseCost`. -/
theorem iccQuadNoiseCost_def (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    iccQuadNoiseCost A B M G =
      ((iccJointNoiseMat A B G)ᵀ * M * iccJointNoiseMat A B G).trace := rfl

private lemma closedLoopJoint_eq_affine
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (w : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopJoint A B x₀ θ w = (iccJointNoiseMat A B θ.1).toEuclideanLin w + stackJoint
        ((stackStateInitMat A N).toEuclideanLin x₀ + (stackControlMat A B N).toEuclideanLin θ.2)
        θ.2 := by
  ext (p | q)
  · simp only [closedLoopJoint_inl, closedLoopState_def, closedLoopControl_def, PiLp.add_apply,
      iccJointNoiseMat_def, fromRows_toEuclideanLin, stackJoint_inl, Sum.elim_inl]
    rw [map_add, toEuclideanLin_add_apply, toEuclideanLin_mul_apply, PiLp.add_apply, PiLp.add_apply]
    ring
  · simp only [closedLoopJoint_inr, closedLoopControl_def, PiLp.add_apply, iccJointNoiseMat_def,
      fromRows_toEuclideanLin, stackJoint_inr, Sum.elim_inr]

private lemma quadForm_split_of_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 1) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    ∫ ω, ⟪closedLoopJoint A B x₀ θ (wBar ω),
        M.toEuclideanLin (closedLoopJoint A B x₀ θ (wBar ω))⟫ ∂P =
      iccQuadMeanCost A B x₀ M θ.2 + iccQuadNoiseCost A B M θ.1 := by
  let L := iccJointNoiseMat A B θ.1
  let c := stackJoint
    ((stackStateInitMat A N).toEuclideanLin x₀ + (stackControlMat A B N).toEuclideanLin θ.2) θ.2
  let W : Ω → (Fin N × Fin n) → ℝ := fun ω ↦ (wBar ω).ofLp
  let X : Ω → ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ :=
    fun ω ↦ (closedLoopJoint A B x₀ θ (wBar ω)).ofLp
  have hW_memLp : ∀ j, MemLp (fun ω ↦ W ω j) 2 P := fun j ↦
    hw.memLp_comp ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' IsGaussian.memLp_two_id)
  have hW_mean : vecMean P W = 0 := by
    ext j; rw [vecMean_apply]
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, Pi.zero_apply,
      integral_eval_multivariateGaussian, PiLp.zero_apply] using
      hw.integral_comp (f := EuclideanSpace.proj (𝕜 := ℝ) j) (by fun_prop)
  have hW_cov : vecCov P W = 1 := by
    ext i j; rw [vecCov_apply]
    have hm : ∀ k, AEMeasurable (fun x : EuclideanSpace ℝ (Fin N × Fin n) ↦ x k)
        (multivariateGaussian 0 1) := fun k ↦ (PiLp.continuous_apply 2 _ k).measurable.aemeasurable
    rw [hw.covariance_fun_comp (hm i) (hm j)]
    exact covariance_eval_multivariateGaussian (μ := 0) Matrix.PosSemidef.one i j
  have hX_eq : X = fun ω ↦ L *ᵥ W ω + c.ofLp := by
    ext ω k; change (closedLoopJoint A B x₀ θ (wBar ω)).ofLp k = (L *ᵥ (wBar ω).ofLp + c.ofLp) k
    rw [closedLoopJoint_eq_affine A B x₀ θ (wBar ω), PiLp.add_apply]; rfl
  have hLX_memLp : ∀ k, MemLp (fun ω ↦ (L *ᵥ W ω) k) 2 P := fun k ↦ memLp_mulVec L hW_memLp k
  have hX_memLp : ∀ k, MemLp (fun ω ↦ X ω k) 2 P := fun k ↦ by
    rw [hX_eq]; exact (hLX_memLp k).add (memLp_const (c.ofLp k))
  have hX_mean : vecMean P X = c.ofLp := by
    rw [hX_eq, vecMean_add (X := fun ω ↦ L *ᵥ W ω) (Y := fun _ ↦ c.ofLp)
        (fun k ↦ (hLX_memLp k).integrable one_le_two) (fun _ ↦ integrable_const _),
      vecMean_mulVec L (fun j ↦ (hW_memLp j).integrable one_le_two), hW_mean, Matrix.mulVec_zero,
      zero_add, vecMean_const]
  have hX_cov : vecCov P X = L * Lᵀ := by
    rw [hX_eq, vecCov_add_const (fun k ↦ (hLX_memLp k).integrable one_le_two) c.ofLp,
      vecCov_mulVec L hW_memLp, hW_cov, Matrix.mul_one]
  have hinner_eq : ∀ ω, ⟪closedLoopJoint A B x₀ θ (wBar ω),
      M.toEuclideanLin (closedLoopJoint A B x₀ θ (wBar ω))⟫ = X ω ⬝ᵥ (M *ᵥ X ω) := fun ω ↦ by
    simp only [X, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm]
  simp_rw [hinner_eq]; rw [integral_dotProduct_mulVec_eq_trace_add M hX_memLp, hX_mean, hX_cov]
  have hc_inner : c.ofLp ⬝ᵥ (M *ᵥ c.ofLp) = iccQuadMeanCost A B x₀ M θ.2 := by
    rw [iccQuadMeanCost_def]; simp only [c, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
  have htr : (M * (L * Lᵀ)).trace = iccQuadNoiseCost A B M θ.1 := by
    rw [iccQuadNoiseCost_def, ← Matrix.mul_assoc, Matrix.trace_mul_comm (M * L) Lᵀ,
      Matrix.mul_assoc]
  rw [hc_inner, htr, add_comm]

/-- For `wBar` with law `multivariateGaussian 0 1`, the expected quadratic cost splits into
`iccQuadMeanCost A B x₀ M θ.2 + iccQuadNoiseCost A B M θ.1`. -/
theorem integral_quadForm_closedLoopJoint_eq_iccQuadCost {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 1) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    ∫ ω, ⟪closedLoopJoint A B x₀ θ (wBar ω),
        M.toEuclideanLin (closedLoopJoint A B x₀ θ (wBar ω))⟫ ∂P =
      iccQuadMeanCost A B x₀ M θ.2 + iccQuadNoiseCost A B M θ.1 :=
  @quadForm_split_of_prob N m n A B x₀ M Ω _ P hw.isProbabilityMeasure wBar hw θ

end Sec42QuadSplit

section Sec42PropTheorems

variable {N m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin 1) (Fin (N + 1) × Fin n) ℝ)
  (Tu : Matrix (Fin 1) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin 1))
  {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}

private lemma hasLaw_polytopic_coord_of_stdGaussian
    (hw : HasLaw wBar (multivariateGaussian 0 1) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    HasLaw (fun ω ↦ polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) 0)
      (gaussianReal (iccPolyMean A B x₀ Tx Tu y θ.2)
        (NNReal.mk (iccPolyStd A B Tx Tu θ.1 ^ 2) (sq_nonneg _))) P := by
  let μ := iccPolyMean A B x₀ Tx Tu y θ.2; let p := polytopicNoiseRow A B Tx Tu θ.1 0
  let v : ℝ≥0 := NNReal.mk (‖p‖ ^ 2) (sq_nonneg ‖p‖)
  have heq : (fun ω ↦ polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) 0) =
      fun ω ↦ μ + ⟪p, wBar ω⟫ := funext fun ω ↦ by
    rw [polytopicConstraint_closedLoopJoint, PiLp.add_apply,
      polytopic_coord_inner_eq Tx Tu θ.1 A B 0 (wBar ω)]; rfl
  have hinner : HasLaw (fun w : EuclideanSpace ℝ (Fin N × Fin n) ↦ ⟪p, w⟫)
      (gaussianReal 0 v) (multivariateGaussian 0 1) := by
    refine ⟨(continuous_const.inner continuous_id).measurable.aemeasurable, ?_⟩
    rw [map_inner_multivariateGaussian 0 p Matrix.PosSemidef.one, inner_zero_right]
    congr 1; apply NNReal.coe_injective
    have h1 : (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ).toEuclideanLin p = p := by ext j; simp
    rw [h1, real_inner_self_eq_norm_sq, Real.coe_toNNReal _ (sq_nonneg _)]; rfl
  have hshift : HasLaw (fun w : EuclideanSpace ℝ (Fin N × Fin n) ↦ μ + ⟪p, w⟫)
      (gaussianReal μ v) (multivariateGaussian 0 1) := by
    refine ⟨(continuous_const.add (continuous_const.inner continuous_id)).measurable.aemeasurable,
      ?_⟩
    rw [show (fun w : EuclideanSpace ℝ (Fin N × Fin n) ↦ μ + ⟪p, w⟫) =
        (fun t : ℝ ↦ μ + t) ∘ fun w ↦ ⟪p, w⟫ from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hinner.map_eq, gaussianReal_map_const_add,
      zero_add]
  rw [heq]; exact hshift.comp hw

/-- Scalar polytopic ramp expectation equals `iccPolyStd A B Tx Tu θ.1 * gaussianRampG (μ / σ)`
when `0 < iccPolyStd A B Tx Tu θ.1`. -/
theorem integral_rampPenalty_polytopic_eq_of_pos (hw : HasLaw wBar (multivariateGaussian 0 1) P)
    {θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)}
    (hσ : 0 < iccPolyStd A B Tx Tu θ.1) :
    ∫ ω, rampPenalty (polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) 0) ∂P =
      iccPolyStd A B Tx Tu θ.1 *
        gaussianRampG (iccPolyMean A B x₀ Tx Tu y θ.2 / iccPolyStd A B Tx Tu θ.1) := by
  have hv : 0 < ((NNReal.mk (iccPolyStd A B Tx Tu θ.1 ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ) :=
    sq_pos_of_pos hσ
  have hsq : √(iccPolyStd A B Tx Tu θ.1 ^ 2) = iccPolyStd A B Tx Tu θ.1 :=
    Real.sqrt_sq (iccPolyStd_nonneg A B Tx Tu θ.1)
  simpa only [NNReal.coe_mk, hsq] using integral_rampPenalty_gaussianReal_of_pos hv
    (hasLaw_polytopic_coord_of_stdGaussian A B x₀ Tx Tu y hw θ)

/-- Unconditional scalar polytopic ramp expectation formula (including `iccPolyStd = 0`). -/
theorem integral_rampPenalty_polytopic_eq (hw : HasLaw wBar (multivariateGaussian 0 1) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    ∫ ω, rampPenalty (polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) 0) ∂P =
      if iccPolyStd A B Tx Tu θ.1 = 0 then rampPenalty (iccPolyMean A B x₀ Tx Tu y θ.2)
      else iccPolyStd A B Tx Tu θ.1 *
        gaussianRampG (iccPolyMean A B x₀ Tx Tu y θ.2 / iccPolyStd A B Tx Tu θ.1) := by
  have hsq : √(iccPolyStd A B Tx Tu θ.1 ^ 2) = iccPolyStd A B Tx Tu θ.1 :=
    Real.sqrt_sq (iccPolyStd_nonneg A B Tx Tu θ.1)
  simpa only [NNReal.coe_mk, sq_eq_zero_iff, hsq] using integral_rampPenalty_gaussianReal
    (iccPolyMean A B x₀ Tx Tu y θ.2) (NNReal.mk (iccPolyStd A B Tx Tu θ.1 ^ 2) (sq_nonneg _))
    (hasLaw_polytopic_coord_of_stdGaussian A B x₀ Tx Tu y hw θ)

/-- Scalar polytopic integrated chance constraint equivalence (including `σ = 0`). -/
theorem mem_iccConstraintSet_polytopic_rampPenalty_iff
    (hw : HasLaw wBar (multivariateGaussian 0 1) P) (β : ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    θ ∈ iccConstraintSet P A B x₀ wBar
        (fun (_ : Fin 1) z ↦ polytopicConstraint Tx Tu y z 0) (fun _ ↦ rampPenalty) (fun _ ↦ β) ↔
      θ ∈ causalPolicySubspace N m n ∧
        (if iccPolyStd A B Tx Tu θ.1 = 0 then rampPenalty (iccPolyMean A B x₀ Tx Tu y θ.2)
         else iccPolyStd A B Tx Tu θ.1 *
           gaussianRampG (iccPolyMean A B x₀ Tx Tu y θ.2 / iccPolyStd A B Tx Tu θ.1)) ≤ β := by
  rw [mem_iccConstraintSet, Fin.forall_fin_one,
    integral_rampPenalty_polytopic_eq A B x₀ Tx Tu y hw θ]

/-- Scalar polytopic ICC equivalence when `0 < iccPolyStd A B Tx Tu θ.1`. -/
theorem mem_iccConstraintSet_polytopic_rampPenalty_iff_of_pos
    (hw : HasLaw wBar (multivariateGaussian 0 1) P) (β : ℝ)
    {θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)}
    (hσ : 0 < iccPolyStd A B Tx Tu θ.1) :
    θ ∈ iccConstraintSet P A B x₀ wBar
        (fun (_ : Fin 1) z ↦ polytopicConstraint Tx Tu y z 0) (fun _ ↦ rampPenalty) (fun _ ↦ β) ↔
      θ ∈ causalPolicySubspace N m n ∧ iccPolyStd A B Tx Tu θ.1 *
        gaussianRampG (iccPolyMean A B x₀ Tx Tu y θ.2 / iccPolyStd A B Tx Tu θ.1) ≤ β := by
  rw [mem_iccConstraintSet_polytopic_rampPenalty_iff A B x₀ Tx Tu y hw β θ,
    ite_eq_right hσ.ne']

end Sec42PropTheorems

/-! #### Corollary 18: Flattened parameter vector and NLP reformulation -/

/-- Index type for $\bar{\theta} = [\bar{d}^T, \bar{G}_1^T, \dots, \bar{G}_{Nn}^T]^T$. -/
abbrev IccFlatIndex (N m n : ℕ) := (Fin N × Fin m) ⊕ ((Fin N × Fin n) × (Fin N × Fin m))

/-- Linear equivalence flattening `(G, dBar)` into $\bar{\theta}$. -/
def policyFlattenEquiv (N m n : ℕ) :
    (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (IccFlatIndex N m n) where
  toFun θ := WithLp.toLp 2 (Sum.elim θ.2.ofLp fun (i, q) ↦ θ.1 q i)
  invFun θBar :=
    (Matrix.of fun q i ↦ θBar (Sum.inr (i, q)), WithLp.toLp 2 fun q ↦ θBar (Sum.inl q))
  left_inv _ := by ext <;> rfl
  right_inv θBar := by ext (q | ⟨i, q⟩) <;> rfl
  map_add' _ _ := by ext (q | ⟨i, q⟩) <;> simp
  map_smul' _ _ := by ext (q | ⟨i, q⟩) <;> simp
/-- Forward evaluation of `policyFlattenEquiv`. -/
@[simp] theorem policyFlattenEquiv_apply (N m n : ℕ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    policyFlattenEquiv N m n θ = WithLp.toLp 2 (Sum.elim θ.2.ofLp fun (i, q) ↦ θ.1 q i) := rfl
/-- Inverse evaluation of `policyFlattenEquiv`. -/
@[simp] theorem policyFlattenEquiv_symm_apply (N m n : ℕ)
    (θBar : EuclideanSpace ℝ (IccFlatIndex N m n)) : (policyFlattenEquiv N m n).symm θBar =
      (Matrix.of fun q i ↦ θBar (Sum.inr (i, q)), WithLp.toLp 2 fun q ↦ θBar (Sum.inl q)) := rfl

/-- Causality equality matrix $H$ in $H \bar{\theta} = 0$. -/
def iccFlatCausalMat (N m n : ℕ) :
    Matrix ((Fin N × Fin n) × (Fin N × Fin m)) (IccFlatIndex N m n) ℝ :=
  Matrix.of fun ((i, j₂), (t, j₁)) ↦ Sum.elim (fun _ ↦ 0) fun (i', (t', j₁')) ↦
    if t.val ≤ i.val ∧ i' = (i, j₂) ∧ (t', j₁') = (t, j₁) then 1 else 0
/-- Definitional formula for `iccFlatCausalMat`. -/
theorem iccFlatCausalMat_def (N m n : ℕ) : iccFlatCausalMat N m n =
    Matrix.of fun ((i, j₂), (t, j₁)) ↦ Sum.elim (fun _ ↦ 0) fun (i', (t', j₁')) ↦
      if t.val ≤ i.val ∧ i' = (i, j₂) ∧ (t', j₁') = (t, j₁) then 1 else 0 := rfl

/-- Exact equivalence $H \bar{\theta} = 0 \iff \bar{G}$ is strictly block lower-triangular. -/
theorem iccFlatCausalMat_mulVec_eq_zero_iff {N m n : ℕ}
    (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    iccFlatCausalMat N m n *ᵥ (policyFlattenEquiv N m n (G, dBar)).ofLp = 0 ↔
      IsStrictlyBlockLowerTriangular G := by
  classical
  have hval (i : Fin N) (j₂ : Fin n) (t : Fin N) (j₁ : Fin m) :
      (iccFlatCausalMat N m n *ᵥ (policyFlattenEquiv N m n (G, dBar)).ofLp) ((i, j₂), (t, j₁)) =
        if t.val ≤ i.val then G (t, j₁) (i, j₂) else 0 := by
    simp only [Matrix.mulVec, dotProduct, iccFlatCausalMat_def, Matrix.of_apply,
      policyFlattenEquiv_apply, ofLp_toLp, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, zero_add]
    by_cases hti : t.val ≤ i.val
    · have hprod : ∀ p : (Fin N × Fin n) × (Fin N × Fin m),
          (if t.val ≤ i.val ∧ p.1 = (i, j₂) ∧ p.2 = (t, j₁) then (1 : ℝ) else 0) *
            G p.2 p.1 = if p = ((i, j₂), (t, j₁)) then G (t, j₁) (i, j₂) else 0 := fun ⟨p₁, p₂⟩ ↦
        by by_cases h1 : p₁ = (i, j₂) <;> by_cases h2 : p₂ = (t, j₁) <;>
          simp [hti, h1, h2, Prod.ext_iff]
      simp_rw [hprod, Finset.sum_ite_eq']; simp [hti]
    · simp [hti]
  rw [isStrictlyBlockLowerTriangular_def]; refine ⟨fun h t i hti j₁ j₂ ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun h ((i, j₂), (t, j₁)); rwa [hval, ite_eq_left hti, Pi.zero_apply] at hv
  · ext ⟨⟨i, j₂⟩, ⟨t, j₁⟩⟩; rw [hval, Pi.zero_apply]
    split_ifs with hti <;> [exact h t i hti j₁ j₂; rfl]
/-- Euclidean-linear-map version of `iccFlatCausalMat_mulVec_eq_zero_iff`. -/
theorem iccFlatCausalMat_toEuclideanLin_eq_zero_iff {N m n : ℕ}
    (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    (iccFlatCausalMat N m n).toEuclideanLin (policyFlattenEquiv N m n (G, dBar)) = 0 ↔
      IsStrictlyBlockLowerTriangular G := by
  rw [← iccFlatCausalMat_mulVec_eq_zero_iff G dBar]
  exact ⟨fun h ↦ funext fun r ↦ congrArg (fun v : EuclideanSpace ℝ _ ↦ v r) h,
    fun h ↦ by ext r; exact congrFun h r⟩
/-- Selection matrix $H_0$ extracting $\bar{d}$ from $\bar{\theta}$. -/
def iccFlatSelectMeanMat (N m n : ℕ) : Matrix (Fin N × Fin m) (IccFlatIndex N m n) ℝ :=
  Matrix.of fun q ↦ Sum.elim (fun q' ↦ if q' = q then 1 else 0) (fun _ ↦ 0)
/-- Definitional formula for `iccFlatSelectMeanMat`. -/
theorem iccFlatSelectMeanMat_def (N m n : ℕ) : iccFlatSelectMeanMat N m n =
    Matrix.of fun q ↦ Sum.elim (fun q' ↦ if q' = q then 1 else 0) (fun _ ↦ 0) := rfl
/-- Selection identity $H_0 \bar{\theta} = \bar{d}$. -/
theorem iccFlatSelectMeanMat_toEuclideanLin {N m n : ℕ}
    (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    (iccFlatSelectMeanMat N m n).toEuclideanLin (policyFlattenEquiv N m n (G, dBar)) = dBar := by
  classical
  ext q; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    iccFlatSelectMeanMat_def, Fintype.sum_sum_type]

/-- Selection matrix $H_i$ extracting the `i`-th column $\bar{G}_i$ from $\bar{\theta}$. -/
def iccFlatSelectNoiseColMat (N m n : ℕ) (i : Fin N × Fin n) :
    Matrix (Fin N × Fin m) (IccFlatIndex N m n) ℝ :=
  Matrix.of fun q ↦ Sum.elim (fun _ ↦ 0) (fun (i', q') ↦ if i' = i ∧ q' = q then 1 else 0)
/-- Definitional formula for `iccFlatSelectNoiseColMat`. -/
theorem iccFlatSelectNoiseColMat_def (N m n : ℕ) (i : Fin N × Fin n) :
    iccFlatSelectNoiseColMat N m n i = Matrix.of fun q ↦
      Sum.elim (fun _ ↦ 0) (fun (i', q') ↦ if i' = i ∧ q' = q then 1 else 0) := rfl
/-- Selection identity $H_i \bar{\theta} = \bar{G}_i$. -/
theorem iccFlatSelectNoiseColMat_toEuclideanLin {N m n : ℕ} (i : Fin N × Fin n)
    (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    (iccFlatSelectNoiseColMat N m n i).toEuclideanLin (policyFlattenEquiv N m n (G, dBar)) =
      WithLp.toLp 2 (fun q ↦ G q i) := by
  classical
  ext q
  simp only [toEuclideanLin_eval, iccFlatSelectNoiseColMat_def, Matrix.of_apply,
    policyFlattenEquiv_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, zero_add]
  have hprod : ∀ p : (Fin N × Fin n) × (Fin N × Fin m),
      (if p.1 = i ∧ p.2 = q then (1 : ℝ) else 0) * G p.2 p.1 =
        if p = (i, q) then G q i else 0 := fun ⟨p₁, p₂⟩ ↦ by
    by_cases h1 : p₁ = i <;> by_cases h2 : p₂ = q <;> simp [h1, h2, Prod.ext_iff]
  simp_rw [hprod, Finset.sum_ite_eq']; simp

section Sec42FlatObj

variable {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (M : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
    ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ)

/-- Flattened deterministic mean quadratic term $g_0(\bar{\theta})$. -/
def iccFlatMeanQuadTerm (θBar : EuclideanSpace ℝ (IccFlatIndex N m n)) : ℝ :=
  let z := stackJoint ((stackStateInitMat A N).toEuclideanLin x₀) 0 +
    (Matrix.fromRows (stackControlMat A B N) 1).toEuclideanLin
      ((iccFlatSelectMeanMat N m n).toEuclideanLin θBar)
  ⟪z, M.toEuclideanLin z⟫
/-- Definitional formula for `iccFlatMeanQuadTerm`. -/
theorem iccFlatMeanQuadTerm_def (θBar : EuclideanSpace ℝ (IccFlatIndex N m n)) :
    iccFlatMeanQuadTerm A B x₀ M θBar =
      let z := stackJoint ((stackStateInitMat A N).toEuclideanLin x₀) 0 +
        (Matrix.fromRows (stackControlMat A B N) 1).toEuclideanLin
          ((iccFlatSelectMeanMat N m n).toEuclideanLin θBar)
      ⟪z, M.toEuclideanLin z⟫ := rfl
/-- Flattened noise-column quadratic term $g_i(\bar{\theta})$ for noise coordinate `i`. -/
def iccFlatNoiseColQuadTerm (i : Fin N × Fin n)
    (θBar : EuclideanSpace ℝ (IccFlatIndex N m n)) : ℝ :=
  let z := stackJoint (WithLp.toLp 2 fun p ↦ stackNoiseMat A N p i) 0 +
    (Matrix.fromRows (stackControlMat A B N) 1).toEuclideanLin
      ((iccFlatSelectNoiseColMat N m n i).toEuclideanLin θBar)
  ⟪z, M.toEuclideanLin z⟫
/-- Definitional formula for `iccFlatNoiseColQuadTerm`. -/
theorem iccFlatNoiseColQuadTerm_def (i : Fin N × Fin n)
    (θBar : EuclideanSpace ℝ (IccFlatIndex N m n)) :
    iccFlatNoiseColQuadTerm A B M i θBar =
      let z := stackJoint (WithLp.toLp 2 fun p ↦ stackNoiseMat A N p i) 0 +
        (Matrix.fromRows (stackControlMat A B N) 1).toEuclideanLin
          ((iccFlatSelectNoiseColMat N m n i).toEuclideanLin θBar)
      ⟪z, M.toEuclideanLin z⟫ := rfl
/-- Flattened quadratic objective
$f_0(\bar{\theta}) = g_0(\bar{\theta}) + \sum_i g_i(\bar{\theta})$. -/
def iccFlatQuadObj (θBar : EuclideanSpace ℝ (IccFlatIndex N m n)) : ℝ :=
  iccFlatMeanQuadTerm A B x₀ M θBar + ∑ i : Fin N × Fin n, iccFlatNoiseColQuadTerm A B M i θBar
/-- Definitional formula for `iccFlatQuadObj`. -/
theorem iccFlatQuadObj_def (θBar : EuclideanSpace ℝ (IccFlatIndex N m n)) :
    iccFlatQuadObj A B x₀ M θBar = iccFlatMeanQuadTerm A B x₀ M θBar +
      ∑ i : Fin N × Fin n, iccFlatNoiseColQuadTerm A B M i θBar := rfl

/-- Exact equality `f₀ (policyFlattenEquiv θ) = h₁(θ.2) + h₂(θ.1)`. -/
theorem iccFlatQuadObj_eq
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    iccFlatQuadObj A B x₀ M (policyFlattenEquiv N m n θ) =
      iccQuadMeanCost A B x₀ M θ.2 + iccQuadNoiseCost A B M θ.1 := by
  rw [iccFlatQuadObj_def, iccFlatMeanQuadTerm_def, iccQuadMeanCost_def, iccQuadNoiseCost_def]
  have hz0 : stackJoint ((stackStateInitMat A N).toEuclideanLin x₀) 0 +
      (Matrix.fromRows (stackControlMat A B N) 1).toEuclideanLin
        ((iccFlatSelectMeanMat N m n).toEuclideanLin (policyFlattenEquiv N m n θ)) =
      stackJoint ((stackStateInitMat A N).toEuclideanLin x₀ +
        (stackControlMat A B N).toEuclideanLin θ.2) θ.2 := by
    rw [iccFlatSelectMeanMat_toEuclideanLin θ.1 θ.2]; ext (p | q) <;> simp [fromRows_toEuclideanLin]
  congr 1
  · rw [hz0]
  · have hcol (i : Fin N × Fin n) : stackJoint (WithLp.toLp 2 fun p ↦ stackNoiseMat A N p i) 0 +
        (Matrix.fromRows (stackControlMat A B N) 1).toEuclideanLin
          (WithLp.toLp 2 fun q ↦ θ.1 q i) =
        WithLp.toLp 2 (fun r ↦ iccJointNoiseMat A B θ.1 r i) := by
      ext (p | q)
      · simp only [PiLp.add_apply, stackJoint_inl, fromRows_toEuclideanLin, Sum.elim_inl,
          toEuclideanLin_eval, iccJointNoiseMat_def, Matrix.fromRows_apply_inl,
          Matrix.add_apply, Matrix.mul_apply]; ring
      · simp [iccJointNoiseMat_def]
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iccFlatNoiseColQuadTerm_def, iccFlatSelectNoiseColMat_toEuclideanLin i θ.1 θ.2, hcol i]
    simp only [Matrix.diag_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
end Sec42FlatObj

section Sec42FlatData

variable {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin 1) (Fin (N + 1) × Fin n) ℝ)
  (Tu : Matrix (Fin 1) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin 1))

/-- Scalar constant offset $e = (T^x \bar{A} x_0 - y)_0$ in the flattened constraint. -/
def iccFlatMeanOffset : ℝ := (Tx.toEuclideanLin ((stackStateInitMat A N).toEuclideanLin x₀) - y) 0
/-- Definitional formula for `iccFlatMeanOffset`. -/
theorem iccFlatMeanOffset_def : iccFlatMeanOffset A x₀ Tx y =
    (Tx.toEuclideanLin ((stackStateInitMat A N).toEuclideanLin x₀) - y) 0 := rfl
/-- Flattened linear-mean vector $f$ satisfying $\mu = e + f^T \bar{\theta}$. -/
def iccFlatMeanGrad : EuclideanSpace ℝ (IccFlatIndex N m n) :=
  WithLp.toLp 2 (Sum.elim (fun q ↦ (Tx * stackControlMat A B N + Tu) 0 q) (fun _ ↦ 0))
/-- Definitional formula for `iccFlatMeanGrad`. -/
theorem iccFlatMeanGrad_def : iccFlatMeanGrad (m := m) A B Tx Tu =
    WithLp.toLp 2 (Sum.elim (fun q ↦ (Tx * stackControlMat A B N + Tu) 0 q) (fun _ ↦ 0)) := rfl
/-- Constant noise sensitivity vector $v = (T^x \bar{D})^T$ in the flattened constraint. -/
def iccFlatNoiseOffset : EuclideanSpace ℝ (Fin N × Fin n) :=
  WithLp.toLp 2 fun i ↦ (Tx * stackNoiseMat A N) 0 i
/-- Definitional formula for `iccFlatNoiseOffset`. -/
theorem iccFlatNoiseOffset_def :
    iccFlatNoiseOffset A Tx = WithLp.toLp 2 fun i ↦ (Tx * stackNoiseMat A N) 0 i := rfl
/-- Linear noise sensitivity matrix $L$ satisfying $v + L\bar{\theta} = P_{0,\theta}$. -/
def iccFlatNoiseMat : Matrix (Fin N × Fin n) (IccFlatIndex N m n) ℝ := Matrix.of fun i ↦
  Sum.elim (fun _ ↦ 0) (fun (i', q) ↦ if i' = i then (Tx * stackControlMat A B N + Tu) 0 q else 0)
/-- Definitional formula for `iccFlatNoiseMat`. -/
theorem iccFlatNoiseMat_def : iccFlatNoiseMat A B Tx Tu = Matrix.of fun i ↦ Sum.elim (fun _ ↦ 0)
    (fun (i', q) ↦ if i' = i then (Tx * stackControlMat A B N + Tu) 0 q else 0) := rfl

/-- Identity $e + \langle f, \bar{\theta} \rangle = \mu(\bar{d})$. -/
theorem iccFlatMeanOffset_add_inner_eq
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    iccFlatMeanOffset A x₀ Tx y + ⟪iccFlatMeanGrad A B Tx Tu, policyFlattenEquiv N m n θ⟫ =
      iccPolyMean A B x₀ Tx Tu y θ.2 := by
  rw [iccFlatMeanOffset_def, iccFlatMeanGrad_def, iccPolyMean_def, polytopicOffset_def,
    PiLp.add_apply, euclidean_real_inner_eq]
  simp only [policyFlattenEquiv_apply, ofLp_toLp, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, toEuclideanLin_eval]

/-- Identity $v + L \bar{\theta} = P_{0, \theta}$. -/
theorem iccFlatNoiseOffset_add_mul_eq
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    iccFlatNoiseOffset A Tx +
        (iccFlatNoiseMat A B Tx Tu).toEuclideanLin (policyFlattenEquiv N m n θ) =
      polytopicNoiseRow A B Tx Tu θ.1 0 := by
  classical
  ext i
  simp only [PiLp.add_apply, iccFlatNoiseOffset_def, iccFlatNoiseMat_def, toEuclideanLin_eval,
    Matrix.of_apply, policyFlattenEquiv_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  have hsum : (∑ x : (Fin N × Fin n) × (Fin N × Fin m),
      (if x.1 = i then (Tx * stackControlMat A B N + Tu) 0 x.2 else 0) * θ.1 x.2 x.1) =
      ∑ q : Fin N × Fin m, (Tx * stackControlMat A B N + Tu) 0 q * θ.1 q i := by
    rw [Fintype.sum_prod_type]
    have hinner (i' : Fin N × Fin n) : (∑ q : Fin N × Fin m, (if i' = i then
        (Tx * stackControlMat A B N + Tu) 0 q else 0) * θ.1 q i') = if i' = i then
        ∑ q : Fin N × Fin m, (Tx * stackControlMat A B N + Tu) 0 q * θ.1 q i else 0 := by
      split_ifs with hi
      · subst hi; rfl
      · simp
    simp_rw [hinner, Finset.sum_ite_eq']; simp
  rw [hsum, polytopicNoiseRow_apply, polytopicNoiseMat_def]
  simp [Matrix.add_apply, Matrix.mul_apply]
end Sec42FlatData

section Sec42FlatConstraint

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  (v : EuclideanSpace ℝ κ) (L : Matrix κ ι ℝ) (e : ℝ) (f : EuclideanSpace ℝ ι) (β : ℝ)

/-- Flattened scalar ICC constraint function
$f_1(\bar{\theta}) = \|v + L\bar{\theta}\| g((e + f^T\bar{\theta}) / \|v + L\bar{\theta}\|) -
\beta$. -/
def iccFlatConstraint (θBar : EuclideanSpace ℝ ι) : ℝ :=
  ‖v + L.toEuclideanLin θBar‖ *
    gaussianRampG ((e + ⟪f, θBar⟫) / ‖v + L.toEuclideanLin θBar‖) - β
/-- Definitional formula for `iccFlatConstraint`. -/
theorem iccFlatConstraint_def (θBar : EuclideanSpace ℝ ι) :
    iccFlatConstraint v L e f β θBar = ‖v + L.toEuclideanLin θBar‖ *
      gaussianRampG ((e + ⟪f, θBar⟫) / ‖v + L.toEuclideanLin θBar‖) - β := rfl
/-- Continuous extension of `iccFlatConstraint` to `v + L θ̄ = 0`. -/
def iccFlatConstraintExt (θBar : EuclideanSpace ℝ ι) : ℝ :=
  if v + L.toEuclideanLin θBar = 0 then rampPenalty (e + ⟪f, θBar⟫) - β
  else iccFlatConstraint v L e f β θBar
/-- Definitional formula for `iccFlatConstraintExt`. -/
theorem iccFlatConstraintExt_def (θBar : EuclideanSpace ℝ ι) :
    iccFlatConstraintExt v L e f β θBar =
      if v + L.toEuclideanLin θBar = 0 then rampPenalty (e + ⟪f, θBar⟫) - β
      else iccFlatConstraint v L e f β θBar := rfl
/-- Off `v + L θ̄ = 0`, `iccFlatConstraintExt` agrees with `iccFlatConstraint`. -/
theorem iccFlatConstraintExt_eq_of_ne {θBar : EuclideanSpace ℝ ι}
    (h : v + L.toEuclideanLin θBar ≠ 0) :
    iccFlatConstraintExt v L e f β θBar = iccFlatConstraint v L e f β θBar := ite_eq_right h

end Sec42FlatConstraint

section CasestudyEquiv

variable {N m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin 1) (Fin (N + 1) × Fin n) ℝ)
  (Tu : Matrix (Fin 1) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin 1))
  {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}

/-- Expected quadratic cost and scalar polytopic ICC membership agree with the flattened NLP
objective `iccFlatQuadObj`, causality constraint `H θ̄ = 0`, and `iccFlatConstraintExt ≤ 0`. -/
theorem casestudy_icc_equiv (M : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
      ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ)
    (hw : HasLaw wBar (multivariateGaussian 0 1) P) (β : ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    (∫ ω, ⟪closedLoopJoint A B x₀ θ (wBar ω),
        M.toEuclideanLin (closedLoopJoint A B x₀ θ (wBar ω))⟫ ∂P =
      iccFlatQuadObj A B x₀ M (policyFlattenEquiv N m n θ)) ∧
    (θ ∈ iccConstraintSet P A B x₀ wBar (fun (_ : Fin 1) z ↦ polytopicConstraint Tx Tu y z 0)
        (fun _ ↦ rampPenalty) (fun _ ↦ β) ↔
      iccFlatCausalMat N m n *ᵥ (policyFlattenEquiv N m n θ).ofLp = 0 ∧
        iccFlatConstraintExt (iccFlatNoiseOffset A Tx) (iccFlatNoiseMat A B Tx Tu)
          (iccFlatMeanOffset A x₀ Tx y) (iccFlatMeanGrad A B Tx Tu) β
          (policyFlattenEquiv N m n θ) ≤ 0) := by
  refine ⟨?_, ?_⟩
  · rw [integral_quadForm_closedLoopJoint_eq_iccQuadCost A B x₀ M hw θ, iccFlatQuadObj_eq]
  · rw [mem_iccConstraintSet_polytopic_rampPenalty_iff A B x₀ Tx Tu y hw β θ,
      mem_causalPolicySubspace, ← iccFlatCausalMat_mulVec_eq_zero_iff θ.1 θ.2,
      iccFlatConstraintExt_def, iccFlatConstraint_def,
      iccFlatNoiseOffset_add_mul_eq A B Tx Tu θ, iccFlatMeanOffset_add_inner_eq A B x₀ Tx Tu y θ]
    have hnorm : ‖polytopicNoiseRow A B Tx Tu θ.1 0‖ = iccPolyStd A B Tx Tu θ.1 := rfl
    have hzero : (polytopicNoiseRow A B Tx Tu θ.1 0 = 0) ↔ iccPolyStd A B Tx Tu θ.1 = 0 := by
      rw [← hnorm, norm_eq_zero]
    simp_rw [hzero, hnorm]; by_cases hσ : iccPolyStd A B Tx Tu θ.1 = 0 <;> simp [hσ]
/-- Flattened scalar polytopic ICC equivalence when `v + L θ̄ ≠ 0`. -/
theorem casestudy_icc_equiv_of_ne_zero (hw : HasLaw wBar (multivariateGaussian 0 1) P) (β : ℝ)
    {θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)}
    (hne : iccFlatNoiseOffset A Tx +
      (iccFlatNoiseMat A B Tx Tu).toEuclideanLin (policyFlattenEquiv N m n θ) ≠ 0) :
    θ ∈ iccConstraintSet P A B x₀ wBar (fun (_ : Fin 1) z ↦ polytopicConstraint Tx Tu y z 0)
        (fun _ ↦ rampPenalty) (fun _ ↦ β) ↔
      iccFlatCausalMat N m n *ᵥ (policyFlattenEquiv N m n θ).ofLp = 0 ∧
        iccFlatConstraint (iccFlatNoiseOffset A Tx) (iccFlatNoiseMat A B Tx Tu)
          (iccFlatMeanOffset A x₀ Tx y) (iccFlatMeanGrad A B Tx Tu) β
          (policyFlattenEquiv N m n θ) ≤ 0 := by
  have h0 := (casestudy_icc_equiv A B x₀ Tx Tu y 0 hw β θ).2
  rwa [iccFlatConstraintExt_eq_of_ne _ _ _ _ β hne] at h0
end CasestudyEquiv

/-! #### Section 4.2 Gradient and Hessian of `f₁` -/

section Sec42HessianDefs
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  (v : EuclideanSpace ℝ κ) (L : Matrix κ ι ℝ) (e : ℝ) (f : EuclideanSpace ℝ ι)
/-- Explicit Hessian matrix $\nabla^2 f_1(\bar{\theta})$ of `iccFlatConstraint v L e f`. -/
def iccFlatConstraintHessianMat (θBar : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let w := v + L.toEuclideanLin θBar; let u := e + ⟪f, θBar⟫; let r := ‖w‖
  let J₁ : Matrix ι ι ℝ := r⁻¹ • (Lᵀ * L + Matrix.vecMulVec f.ofLp f.ofLp)
  let J₂ : Matrix ι ι ℝ := ((u ^ 2 - r ^ 2) / r ^ 5) • (Lᵀ * Matrix.vecMulVec w.ofLp w.ofLp * L)
  let J₃ : Matrix ι ι ℝ :=
    (u / r ^ 3) • (Lᵀ * Matrix.vecMulVec w.ofLp f.ofLp + Matrix.vecMulVec f.ofLp w.ofLp * L)
  ((1 / √(2 * Real.pi)) * Real.exp (-(u ^ 2) / (2 * r ^ 2))) • (J₁ + J₂ - J₃)
/-- Definitional formula for `iccFlatConstraintHessianMat`. -/
theorem iccFlatConstraintHessianMat_def (θBar : EuclideanSpace ℝ ι) :
    iccFlatConstraintHessianMat v L e f θBar =
      let w := v + L.toEuclideanLin θBar; let u := e + ⟪f, θBar⟫; let r := ‖w‖
      ((1 / √(2 * Real.pi)) * Real.exp (-(u ^ 2) / (2 * r ^ 2))) •
        (r⁻¹ • (Lᵀ * L + Matrix.vecMulVec f.ofLp f.ofLp) +
          ((u ^ 2 - r ^ 2) / r ^ 5) • (Lᵀ * Matrix.vecMulVec w.ofLp w.ofLp * L) -
          (u / r ^ 3) • (Lᵀ * Matrix.vecMulVec w.ofLp f.ofLp +
            Matrix.vecMulVec f.ofLp w.ofLp * L)) := rfl
/-- Hessian operator $\nabla^2 f_1(\bar{\theta})$ associated with `iccFlatConstraintHessianMat`. -/
def iccFlatConstraintHessian (θBar : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (iccFlatConstraintHessianMat v L e f θBar)
/-- Definitional formula for `iccFlatConstraintHessian`. -/
theorem iccFlatConstraintHessian_def (θBar : EuclideanSpace ℝ ι) :
    iccFlatConstraintHessian v L e f θBar =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (iccFlatConstraintHessianMat v L e f θBar) := rfl
end Sec42HessianDefs

section Sec42Derivatives
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  (v : EuclideanSpace ℝ κ) (L : Matrix κ ι ℝ) (e : ℝ) (f : EuclideanSpace ℝ ι)
/-- Explicit gradient $\nabla f_1(\bar{\theta})$ of `iccFlatConstraint v L e f`. -/
def iccFlatConstraintGrad (θBar : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let w := v + L.toEuclideanLin θBar; let u := e + ⟪f, θBar⟫; let r := ‖w‖
  ((1 / √(2 * Real.pi)) * Real.exp (-(u ^ 2) / (2 * r ^ 2))) • (Lᵀ.toEuclideanLin (r⁻¹ • w)) +
    ((1 / 2) * TauCeti.Real.erfc (-u / (√2 * r))) • f
/-- Definitional formula for `iccFlatConstraintGrad`. -/
theorem iccFlatConstraintGrad_def (θBar : EuclideanSpace ℝ ι) :
    iccFlatConstraintGrad v L e f θBar =
      let w := v + L.toEuclideanLin θBar; let u := e + ⟪f, θBar⟫; let r := ‖w‖
      ((1 / √(2 * Real.pi)) * Real.exp (-(u ^ 2) / (2 * r ^ 2))) • (Lᵀ.toEuclideanLin (r⁻¹ • w)) +
        ((1 / 2) * TauCeti.Real.erfc (-u / (√2 * r))) • f := rfl
private noncomputable def stdGaussPdf (t : ℝ) : ℝ :=
  (1 / √(2 * Real.pi)) * Real.exp (-(t ^ 2) / 2)
private noncomputable def stdGaussCdf (t : ℝ) : ℝ := (1 / 2) * TauCeti.Real.erfc (-t / √2)
private lemma hasDerivAt_stdGaussPdf (t : ℝ) : HasDerivAt stdGaussPdf (-t * stdGaussPdf t) t := by
  have harg : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-t) t := by
    convert (((hasDerivAt_pow 2 t).neg).div_const 2) using 1; norm_num; ring
  refine ((harg.exp).const_mul (1 / √(2 * Real.pi))).congr_deriv ?_
  rw [stdGaussPdf]; ring

private lemma hasDerivAt_stdGaussCdf (t : ℝ) : HasDerivAt stdGaussCdf (stdGaussPdf t) t := by
  have harg : HasDerivAt (fun x : ℝ ↦ -x / √2) (-1 / √2) t :=
    (hasDerivAt_id' t).neg.div_const √2
  have hcomp := ((TauCeti.Real.hasDerivAt_erfc (-t / √2)).comp t harg).const_mul (1 / 2 : ℝ)
  have hsqrt : √2 * √Real.pi = √(2 * Real.pi) := (Real.sqrt_mul zero_le_two Real.pi).symm
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp only [stdGaussCdf, Function.comp_apply, neg_div])).congr_deriv ?_
  simp only [stdGaussPdf, neg_div, even_two, Even.neg_pow, div_pow, Real.sq_sqrt zero_le_two]
  rw [← hsqrt]; have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have hp : √Real.pi ≠ 0 := by positivity
  field_simp [h2, hp]

private lemma hasDerivAt_gaussianRampG (t : ℝ) : HasDerivAt gaussianRampG (stdGaussCdf t) t := by
  have hfun : gaussianRampG = fun x ↦ x * stdGaussCdf x + stdGaussPdf x := funext fun x ↦ by
    simp only [gaussianRampG_def, stdGaussCdf, stdGaussPdf]; ring
  rw [hfun]
  convert ((hasDerivAt_id' t).mul (hasDerivAt_stdGaussCdf t)).add (hasDerivAt_stdGaussPdf t) using 1
  ring
private lemma hasFDerivAt_norm_affine {θBar : EuclideanSpace ℝ ι}
    (hne : v + L.toEuclideanLin θBar ≠ 0) : HasFDerivAt (fun θ ↦ ‖v + L.toEuclideanLin θ‖)
      (‖v + L.toEuclideanLin θBar‖⁻¹ •
        innerSL ℝ (Lᵀ.toEuclideanLin (v + L.toEuclideanLin θBar))) θBar := by
  let Lc := L.toEuclideanLin.toContinuousLinearMap
  have hw : HasFDerivAt (fun θ ↦ v + L.toEuclideanLin θ) Lc θBar := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 : (fun h ↦ v + L.toEuclideanLin (θBar + h) - (v + L.toEuclideanLin θBar) -
        Lc h) = 0 := funext fun h ↦ by
      simp only [map_add, Pi.zero_apply]; change _ - _ - L.toEuclideanLin h = 0; abel
    rw [h0]; exact Asymptotics.isLittleO_zero _ _
  have hsqrt := hw.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  have hnorm_eq : (fun θ ↦ √(‖v + L.toEuclideanLin θ‖ ^ 2)) =
      fun θ ↦ ‖v + L.toEuclideanLin θ‖ := funext fun θ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hnorm_eq] at hsqrt; refine hsqrt.congr_fderiv ?_; ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Lc, LinearMap.coe_toContinuousLinearMap']
  rw [inner_toEuclideanLin_eq_transpose, Real.sqrt_sq (norm_nonneg _)]
  have hr : ‖v + L.toEuclideanLin θBar‖ ≠ 0 := norm_ne_zero_iff.mpr hne; field_simp [hr]

private lemma hasFDerivAt_quot_affine {θBar : EuclideanSpace ℝ ι}
    (hne : v + L.toEuclideanLin θBar ≠ 0) :
    let w := v + L.toEuclideanLin θBar; let r := ‖w‖; let u := e + ⟪f, θBar⟫
    HasFDerivAt (fun θ ↦ (e + ⟪f, θ⟫) / ‖v + L.toEuclideanLin θ‖)
      (r⁻¹ • innerSL ℝ f + (-(u / r ^ 2)) • (r⁻¹ • innerSL ℝ (Lᵀ.toEuclideanLin w))) θBar := by
  have hr_ne : ‖v + L.toEuclideanLin θBar‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hr := hasFDerivAt_norm_affine v L hne
  have hu : HasFDerivAt (fun θ ↦ e + ⟪f, θ⟫) (innerSL ℝ f) θBar := by
    have hu0 : HasFDerivAt (fun θ ↦ e + (innerSL ℝ f) θ) (0 + innerSL ℝ f) θBar :=
      (hasFDerivAt_const e θBar).add (innerSL ℝ f).hasFDerivAt
    simpa only [zero_add, innerSL_apply_apply] using hu0
  refine (hu.mul ((hasDerivAt_inv hr_ne).comp_hasFDerivAt θBar hr)).congr_fderiv ?_; ext h
  simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul]; ring

/-- For `v + L θ̄ ≠ 0`, `iccFlatConstraint v L e f β` has gradient
`iccFlatConstraintGrad v L e f θ̄` at `θ̄`. -/
theorem hasGradientAt_iccFlatConstraint (β : ℝ) {θBar : EuclideanSpace ℝ ι}
    (hne : v + L.toEuclideanLin θBar ≠ 0) :
    HasGradientAt (iccFlatConstraint v L e f β) (iccFlatConstraintGrad v L e f θBar) θBar := by
  let w := v + L.toEuclideanLin θBar; let r := ‖w‖; let u := e + ⟪f, θBar⟫; let q := u / r
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr hne
  have hG := (hasDerivAt_gaussianRampG q).comp_hasFDerivAt θBar
    (hasFDerivAt_quot_affine v L e f hne)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_norm_affine v L hne).mul hG).sub_const β).congr_fderiv ?_; ext h
  have hG_eq : gaussianRampG q = q * stdGaussCdf q + stdGaussPdf q := by
    simp only [gaussianRampG_def, stdGaussCdf, stdGaussPdf]; ring
  have hc_eq : stdGaussCdf q = (1 / 2) * TauCeti.Real.erfc (-u / (√2 * r)) := by
    simp only [stdGaussCdf, q, neg_div, div_div, mul_comm √2]
  have hp_eq : stdGaussPdf q = (1 / √(2 * Real.pi)) * Real.exp (-(u ^ 2) / (2 * r ^ 2)) := by
    simp only [stdGaussPdf, q, div_pow]; congr 2; ring
  simp only [InnerProductSpace.toDual_apply_apply, iccFlatConstraintGrad_def, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    map_smul]
  change r * (stdGaussCdf q * (r⁻¹ * ⟪f, h⟫ + -(u / r ^ 2) * (r⁻¹ * ⟪Lᵀ.toEuclideanLin w, h⟫))) +
      gaussianRampG q * (r⁻¹ * ⟪Lᵀ.toEuclideanLin w, h⟫) =
    ((1 / √(2 * Real.pi)) * Real.exp (-(u ^ 2) / (2 * r ^ 2))) *
        (r⁻¹ * ⟪Lᵀ.toEuclideanLin w, h⟫) +
      ((1 / 2) * TauCeti.Real.erfc (-u / (√2 * r))) * ⟪f, h⟫
  rw [hG_eq, hc_eq, hp_eq]; generalize TauCeti.Real.erfc (-u / (√2 * r)) = E
  generalize Real.exp (-(u ^ 2) / (2 * r ^ 2)) = P; simp only [q]; field_simp [hr_ne]; ring

/-- For `v + L θ̄ ≠ 0`, `iccFlatConstraintGrad v L e f` has Fréchet derivative
`iccFlatConstraintHessian v L e f θ̄` at `θ̄`. -/
theorem hasFDerivAt_iccFlatConstraintGrad {θBar : EuclideanSpace ℝ ι}
    (hne : v + L.toEuclideanLin θBar ≠ 0) :
    HasFDerivAt (iccFlatConstraintGrad v L e f) (iccFlatConstraintHessian v L e f θBar) θBar := by
  let Lc := L.toEuclideanLin.toContinuousLinearMap
  let LTc := Lᵀ.toEuclideanLin.toContinuousLinearMap
  let w : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := fun θ ↦ v + L.toEuclideanLin θ
  let r : EuclideanSpace ℝ ι → ℝ := fun θ ↦ ‖w θ‖
  let u : EuclideanSpace ℝ ι → ℝ := fun θ ↦ e + ⟪f, θ⟫
  let q : EuclideanSpace ℝ ι → ℝ := fun θ ↦ u θ / r θ
  have hr_ne : r θBar ≠ 0 := norm_ne_zero_iff.mpr hne
  have hr := hasFDerivAt_norm_affine v L hne
  have hrinv := (hasDerivAt_inv hr_ne).comp_hasFDerivAt θBar hr
  have hq := hasFDerivAt_quot_affine v L e f hne
  have hpdf := (hasDerivAt_stdGaussPdf (q θBar)).comp_hasFDerivAt θBar hq
  have hcdf := (hasDerivAt_stdGaussCdf (q θBar)).comp_hasFDerivAt θBar hq
  have hw_der : HasFDerivAt w Lc θBar := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 : (fun h ↦ w (θBar + h) - w θBar - Lc h) = 0 := funext fun h ↦ by
      simp only [w, map_add, Pi.zero_apply]; change _ - _ - L.toEuclideanLin h = 0; abel
    rw [h0]; exact Asymptotics.isLittleO_zero _ _
  have hLT_w := LTc.hasFDerivAt.comp θBar hw_der
  have hfun : iccFlatConstraintGrad v L e f =
      fun θ ↦ (stdGaussPdf (q θ) * (r θ)⁻¹) • LTc (w θ) + stdGaussCdf (q θ) • f :=
    funext fun θ ↦ by
      have h1 : stdGaussPdf (q θ) =
          (1 / √(2 * Real.pi)) * Real.exp (-(u θ ^ 2) / (2 * r θ ^ 2)) := by
        simp only [stdGaussPdf, q, div_pow]; congr 2; ring
      have h2 : stdGaussCdf (q θ) = (1 / 2) * TauCeti.Real.erfc (-u θ / (√2 * r θ)) := by
        simp only [stdGaussCdf, q, neg_div, div_div, mul_comm √2]
      simp only [iccFlatConstraintGrad_def, h1, h2, w, u, r, LTc,
        LinearMap.coe_toContinuousLinearMap', map_smul, smul_smul]
  rw [hfun]; refine (((hpdf.mul hrinv).smul hLT_w).add (hcdf.smul_const f)).congr_fderiv ?_
  ext h i
  have hLTc_Lc : LTc (Lc h) = (Lᵀ * L).toEuclideanLin h := (toEuclideanLin_mul_apply Lᵀ L h).symm
  have hwL : ⟪w θBar, L.toEuclideanLin h⟫ = ⟪LTc (w θBar), h⟫ :=
    inner_toEuclideanLin_eq_transpose L (w θBar) h
  have hhess_apply : iccFlatConstraintHessian v L e f θBar h = stdGaussPdf (q θBar) •
      ((r θBar)⁻¹ • ((Lᵀ * L).toEuclideanLin h + ⟪f, h⟫ • f) +
        ((u θBar ^ 2 - r θBar ^ 2) / r θBar ^ 5) • (⟪LTc (w θBar), h⟫ • LTc (w θBar)) -
        (u θBar / r θBar ^ 3) • (⟪f, h⟫ • LTc (w θBar) + ⟪LTc (w θBar), h⟫ • f)) := by
    rw [iccFlatConstraintHessian_def]
    change (iccFlatConstraintHessianMat v L e f θBar).toEuclideanLin h = _
    rw [iccFlatConstraintHessianMat_def]
    simp only [map_smul, map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply]
    have hq_exp : -(u θBar ^ 2) / (2 * r θBar ^ 2) = -(q θBar ^ 2) / 2 := by
      simp only [q, div_pow]; ring
    rw [show (1 / √(2 * Real.pi)) * Real.exp (-(u θBar ^ 2) / (2 * r θBar ^ 2)) =
        stdGaussPdf (q θBar) by simp only [stdGaussPdf, hq_exp]]; congr 1
    have hmul_w : (Lᵀ * Matrix.vecMulVec (v + L.toEuclideanLin θBar).ofLp
        (v + L.toEuclideanLin θBar).ofLp * L).toEuclideanLin h =
        ⟪LTc (w θBar), h⟫ • LTc (w θBar) := by
      rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        toEuclideanCLM_vecMulVec, hwL, map_smul]; rfl
    have hmul_wf : (Lᵀ * Matrix.vecMulVec (v + L.toEuclideanLin θBar).ofLp
        f.ofLp).toEuclideanLin h = ⟪f, h⟫ • LTc (w θBar) := by
      rw [toEuclideanLin_mul_apply, toEuclideanCLM_vecMulVec, map_smul]; rfl
    have hmul_fw : (Matrix.vecMulVec f.ofLp (v + L.toEuclideanLin θBar).ofLp * L).toEuclideanLin h =
        ⟪LTc (w θBar), h⟫ • f := by rw [toEuclideanLin_mul_apply, toEuclideanCLM_vecMulVec, hwL]
    rw [hmul_w, hmul_wf, hmul_fw, toEuclideanCLM_vecMulVec f f h]
  have hi := congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) hhess_apply; rw [hi]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Function.comp_apply, Pi.mul_apply,
    smul_eq_mul, hLTc_Lc, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  dsimp only [q, u, r, w, LTc, LinearMap.coe_toContinuousLinearMap']
  generalize stdGaussPdf ((e + ⟪f, θBar⟫) / ‖v + L.toEuclideanLin θBar‖) = P
  generalize ‖v + L.toEuclideanLin θBar‖ = R at hr_ne ⊢
  generalize e + ⟪f, θBar⟫ = U; field_simp [hr_ne]; ring

end Sec42Derivatives
end GaussianRampAndReformulation

/-! ### Non-vacuity witness (`N = 2, n = 1, m = 1`) -/
section Witness
/-- Nontrivial two-stage witness (`N = 2, n = 1, m = 1, r = 1`) jointly inhabiting the
convexity, Gaussian ramp, flattened NLP, gradient, and Hessian conditions with `0 < σ`, `G ≠ 0`,
and `H θ̄ = 0`. -/
theorem exists_icc_nontrivial_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 1))) (_ : IsProbabilityMeasure P)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (Q : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ)
      (R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (Tx : Matrix (Fin 1) (Fin 3 × Fin 1) ℝ)
      (Tu : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ) (y : EuclideanSpace ℝ (Fin 1)) (β : ℝ)
      (θ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ × EuclideanSpace ℝ (Fin 2 × Fin 1)),
      HasLaw id (multivariateGaussian 0 1) P ∧ θ.1 ≠ 0 ∧ θ ∈ causalPolicySubspace 2 1 1 ∧
        0 < iccPolyStd A B Tx Tu θ.1 ∧
        iccFlatCausalMat 2 1 1 *ᵥ (policyFlattenEquiv 2 1 1 θ).ofLp = 0 ∧
        θ ∈ iccConstraintSet P A B x₀ id (fun (_ : Fin 1) z ↦ polytopicConstraint Tx Tu y z 0)
          (fun _ ↦ rampPenalty) (fun _ ↦ β) ∧
        iccFlatConstraint (iccFlatNoiseOffset A Tx) (iccFlatNoiseMat A B Tx Tu)
          (iccFlatMeanOffset A x₀ Tx y) (iccFlatMeanGrad A B Tx Tu) β
          (policyFlattenEquiv 2 1 1 θ) ≤ 0 ∧
        ConvexOn ℝ (iccConstraintSet P A B x₀ id
          (fun (_ : Fin 1) z ↦ polytopicConstraint Tx Tu y z 0)
          (fun _ ↦ rampPenalty) (fun _ ↦ β))
          (fun θ' ↦ ∫ w, ⟪closedLoopJoint A B x₀ θ' w,
            (blockDiagQuadraticCost Q R).toEuclideanLin (closedLoopJoint A B x₀ θ' w)⟫ ∂P) ∧
        HasGradientAt (iccFlatConstraint (iccFlatNoiseOffset A Tx) (iccFlatNoiseMat A B Tx Tu)
            (iccFlatMeanOffset A x₀ Tx y) (iccFlatMeanGrad A B Tx Tu) β)
          (iccFlatConstraintGrad (iccFlatNoiseOffset A Tx) (iccFlatNoiseMat A B Tx Tu)
            (iccFlatMeanOffset A x₀ Tx y) (iccFlatMeanGrad A B Tx Tu)
            (policyFlattenEquiv 2 1 1 θ)) (policyFlattenEquiv 2 1 1 θ) ∧
        HasFDerivAt (iccFlatConstraintGrad (iccFlatNoiseOffset A Tx) (iccFlatNoiseMat A B Tx Tu)
            (iccFlatMeanOffset A x₀ Tx y) (iccFlatMeanGrad A B Tx Tu))
          (iccFlatConstraintHessian (iccFlatNoiseOffset A Tx) (iccFlatNoiseMat A B Tx Tu)
            (iccFlatMeanOffset A x₀ Tx y) (iccFlatMeanGrad A B Tx Tu)
            (policyFlattenEquiv 2 1 1 θ)) (policyFlattenEquiv 2 1 1 θ) := by
  let P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 1)) := multivariateGaussian 0 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let Q : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Tx : Matrix (Fin 1) (Fin 3 × Fin 1) ℝ := Matrix.of fun _ (t, _) ↦ if t.val = 2 then 1 else 0
  let Tu : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ := 0
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1; let β : ℝ := 1 / 2
  let G : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1.val = 1 ∧ q.1.val = 0 then -1 else 0
  let θ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ × EuclideanSpace ℝ (Fin 2 × Fin 1) := (G, 0)
  have hG_ne : θ.1 ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrFun h0 ((1 : Fin 2), (0 : Fin 1))) ((0 : Fin 2), (0 : Fin 1))
    simp [θ, G] at hv
  have hG_causal : θ ∈ causalPolicySubspace 2 1 1 := by
    rw [mem_causalPolicySubspace, isStrictlyBlockLowerTriangular_def]
    intro t i _ j₁ j₂; have hnot : ¬ (t.val = 1 ∧ i.val = 0) := by omega
    dsimp only [θ, G]; rw [Matrix.of_apply, ite_eq_right hnot]
  have hH := (iccFlatCausalMat_mulVec_eq_zero_iff θ.1 θ.2).mpr
    (mem_causalPolicySubspace.mp hG_causal)
  have hrow : ∀ k : Fin 2, ∀ j : Fin 1, polytopicNoiseRow A B Tx Tu θ.1 0 (k, j) =
      if k.val = 1 then 1 else 0 := fun k j ↦ by
    fin_cases j; fin_cases k <;> simp [polytopicNoiseRow_apply, polytopicNoiseMat_def, θ, G, A, B,
      Tx, Tu, Matrix.mul_apply, Fintype.sum_prod_type, stackNoiseMat_apply, stackControlMat_apply,
      Fin.sum_univ_three, Fin.sum_univ_two]
  have hσ_eq : iccPolyStd A B Tx Tu θ.1 = 1 := by
    rw [iccPolyStd_def]; have hsq : ‖polytopicNoiseRow A B Tx Tu θ.1 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      simp only [hrow, Fin.sum_univ_two, Fin.sum_univ_one]; norm_num
    nlinarith [norm_nonneg (polytopicNoiseRow A B Tx Tu θ.1 0)]
  have hσ_pos : 0 < iccPolyStd A B Tx Tu θ.1 := by linarith
  have hμ_eq : iccPolyMean A B x₀ Tx Tu y θ.2 = 0 := by
    rw [iccPolyMean_def, polytopicOffset_def]; simp [θ, A, Tx, y, x₀, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
      stackStateInitMat_apply, Fin.sum_univ_three]
  have hne_vec : iccFlatNoiseOffset A Tx +
      (iccFlatNoiseMat A B Tx Tu).toEuclideanLin (policyFlattenEquiv 2 1 1 θ) ≠ 0 := by
    rw [iccFlatNoiseOffset_add_mul_eq A B Tx Tu θ]; intro h0
    have hn : ‖polytopicNoiseRow A B Tx Tu θ.1 0‖ = 0 := by rw [h0, norm_zero]
    rw [← iccPolyStd_def, hσ_eq] at hn; exact one_ne_zero hn
  have hle_val : iccPolyStd A B Tx Tu θ.1 *
      gaussianRampG (iccPolyMean A B x₀ Tx Tu y θ.2 / iccPolyStd A B Tx Tu θ.1) ≤ β := by
    rw [hσ_eq, hμ_eq, zero_div, one_mul, gaussianRampG_zero]
    have hsqrt : (2 : ℝ) < √(2 * Real.pi) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three]))
    simpa [β] using one_div_le_one_div_of_le (by norm_num) hsqrt.le
  have hmem := (mem_iccConstraintSet_polytopic_rampPenalty_iff_of_pos A B x₀ Tx Tu y HasLaw.id β
    hσ_pos).mpr ⟨hG_causal, hle_val⟩
  have hf1_le := ((casestudy_icc_equiv_of_ne_zero A B x₀ Tx Tu y HasLaw.id β hne_vec).mp hmem).2
  have hw_sq : Integrable (fun w : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ ‖w‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  have hcost := convexOn_expectedQuadraticCost_of_posSemidef P A B x₀ id
    aemeasurable_id.aestronglyMeasurable hw_sq (fun _ ↦ Matrix.PosSemidef.one)
    (fun _ ↦ Matrix.PosSemidef.one)
  exact ⟨P, inferInstance, A, B, x₀, Q, R, Tx, Tu, y, β, θ, HasLaw.id, hG_ne, hG_causal,
    hσ_pos, hH, hmem, hf1_le, hcost.subset (Set.sep_subset _ _) (convex_iccConstraintSet_polytopic P
      A B x₀ id Tx Tu y (IsGaussian.integrable_id (μ := P)) (fun (_ : Fin 1) ↦ β)),
    hasGradientAt_iccFlatConstraint _ _ _ _ β hne_vec,
    hasFDerivAt_iccFlatConstraintGrad _ _ _ _ hne_vec⟩
end Witness
end Papers.arxiv_0905_3447
