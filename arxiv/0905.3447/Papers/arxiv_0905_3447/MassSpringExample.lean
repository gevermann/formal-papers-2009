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

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_0905_3447.ChanceConstraints
public import Papers.arxiv_0905_3447.ConcentrationAndExp
public import Papers.arxiv_0905_3447.FeedbackEquivalence

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Stochastic Model Predictive Control: Four-Mass Spring Numerical Example

Formalization of Section 5 (`\label{sec:num}`, lines 1584--1814) of Eugenio Cinquemani, Mayank
Agarwal, Debasish Chatterjee, and John Lygeros, *On convex problems in chance-constrained stochastic
model predictive control* (`arXiv:0905.3447v1`):

1. **Continuous-time four-mass spring ODE and zero-order-hold discretization**:
   `massSpringAc21`, `massSpringAc`, `massSpringBc21`, `massSpringBc`, invertibility of
   `massSpringAc` (`det_massSpringAc21`, `det_massSpringAc`, `isUnit_massSpringAc`), and
   `h = 1` zero-order-hold discrete matrices `massSpringA = exp(massSpringAc)`
   (`isUnit_massSpringA`) and
   `massSpringB = massSpringAc⁻¹ * (exp(massSpringAc) - 1) * massSpringBc`
   (`massSpringAc_mul_massSpringB`).
2. **Horizon-$5$ LQG setup, cost convexity, and unconstrained Riccati solution**:
   Gaussian i.i.d. noise covariance `massSpringNoiseCov = 0.05² • 1`, state and input weights
   `massSpringQ = diag(I₄, 0₄)` and `massSpringR = I₃`, initial state
   `massSpringX0 = [0, 0, 0, 1, 0, 0, 0, 0]ᵀ`, objective convexity
   `convexOn_massSpringExpectedCost`, backward Riccati recursion `massSpringRiccati`, LQR feedback
   gains `massSpringLQRGain`, global deterministic LQR optimality `massSpringLQR_optimal_le`,
   Goulart--Kerrigan--Maciejowski disturbance-feedback realization
   `massSpringLQRDisturbancePolicy`, and the expected LQG quadratic-cost decomposition and lower
   bound via `ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add`.
3. **Section 5.1 Polytopic constraints**:
   `massSpringTx`, `massSpringTu`, `massSpringY`, exact equivalence with componentwise bounds
   `|dᵢ(t)| ≤ d` ($t = 1, \dots, 5$, $i = 1, \dots, 4$) and
   `|u₁(t)| ≤ 0.10, |u₂(t)| ≤ 0.30, |u₃(t)| ≤ 0.15` ($t = 0, \dots, 4$), and concrete
   instantiations of Proposition 6 (constraint separation at `α = 0.1`, `αᵢ = 0.1 / 70`) and
   Proposition 7 (confidence ellipsoid with `N * n = 40` at `α = 0.1`).
4. **Section 5.2 Ellipsoidal energy-budget constraint**:
   `massSpringEllipBudget = 4.1225`, `massSpringEllipMat`, `massSpringEllipConstraint`,
   equivalence with the total displacement-plus-input energy bound `≤ 5 * 4.1225`, convexity of the
   expected ellipsoidal constraint, and concrete instantiations of Proposition 11 (LMI soundness and
   convexity for `N = 5`, `α = 0.1`, `N * n = 40`).

## Main declarations

- **System model and discretization**:
  `Papers.arxiv_0905_3447.massSpringAc21`, `Papers.arxiv_0905_3447.massSpringAc`,
  `Papers.arxiv_0905_3447.massSpringBc21`, `Papers.arxiv_0905_3447.massSpringBc`,
  `Papers.arxiv_0905_3447.det_massSpringAc21`, `Papers.arxiv_0905_3447.det_massSpringAc`,
  `Papers.arxiv_0905_3447.isUnit_massSpringAc`, `Papers.arxiv_0905_3447.massSpringA`,
  `Papers.arxiv_0905_3447.isUnit_massSpringA`, `Papers.arxiv_0905_3447.massSpringB`,
  `Papers.arxiv_0905_3447.massSpringAc_mul_massSpringB`.
- **LQG setup, Riccati recursion, and stochastic optimality bounds**:
  `Papers.arxiv_0905_3447.massSpringSigma`, `Papers.arxiv_0905_3447.massSpringNoiseCov`,
  `Papers.arxiv_0905_3447.posDef_massSpringNoiseCov`, `Papers.arxiv_0905_3447.massSpringQ`,
  `Papers.arxiv_0905_3447.massSpringR`, `Papers.arxiv_0905_3447.massSpringX0`,
  `Papers.arxiv_0905_3447.convexOn_massSpringExpectedCost`,
  `Papers.arxiv_0905_3447.massSpringRiccati`, `Papers.arxiv_0905_3447.massSpringLQRGain`,
  `Papers.arxiv_0905_3447.massSpringLQR_optimal_le`,
  `Papers.arxiv_0905_3447.massSpringLQRDisturbancePolicy`,
  `Papers.arxiv_0905_3447.expectedCost_massSpring_eq_trace_add`,
  `Papers.arxiv_0905_3447.expectedCost_massSpring_ge_lqr`.
- **Polytopic constraints (Section 5.1)**:
  `Papers.arxiv_0905_3447.massSpringTx`, `Papers.arxiv_0905_3447.massSpringTu`,
  `Papers.arxiv_0905_3447.massSpringY`,
  `Papers.arxiv_0905_3447.forall_polytopicConstraint_massSpring_le_zero_iff`,
  `Papers.arxiv_0905_3447.massSpring_sep_chanceConstraint`,
  `Papers.arxiv_0905_3447.convexOn_massSpring_sep`,
  `Papers.arxiv_0905_3447.massSpring_ellipsoid_chanceConstraint`,
  `Papers.arxiv_0905_3447.convexOn_massSpring_ellipsoid`.
- **Ellipsoidal constraints (Section 5.2)**:
  `Papers.arxiv_0905_3447.massSpringEllipBudget`,
  `Papers.arxiv_0905_3447.massSpringEllipMat`,
  `Papers.arxiv_0905_3447.massSpringEllipConstraint`,
  `Papers.arxiv_0905_3447.massSpringEllipConstraint_le_zero_iff`,
  `Papers.arxiv_0905_3447.convexOn_expected_massSpringEllipConstraint`,
  `Papers.arxiv_0905_3447.massSpringEllipConstraint_eq_ellipsoidalConstraint`,
  `Papers.arxiv_0905_3447.massSpring_ellipsoidal_chanceConstraint_of_lmi`,
  `Papers.arxiv_0905_3447.convexOn_massSpring_ellipLMIFeasibleSet`,
  `Papers.arxiv_0905_3447.convexOn_massSpring_ellipLMIPairFeasibleSet`.

## Source correspondence

Anchored to `ConvexSMPC.tex` (Section 5, lines
1584--1814):
- Continuous ODE and ZOH discretization (lines 1606--1638): `massSpringAc21`, `massSpringAc`,
  `massSpringBc21`, `massSpringBc`, `massSpringA`, `massSpringB`.
- Finite-horizon LQG objective, initial state, and Riccati DP (lines 1640--1656):
  `massSpringSigma`, `massSpringNoiseCov`, `massSpringQ`, `massSpringR`, `massSpringX0`,
  `massSpringRiccati`, `massSpringLQRGain`, `massSpringLQR_optimal_le`,
  `expectedCost_massSpring_eq_trace_add`, `expectedCost_massSpring_ge_lqr`.
- Section 5.1 polytopic constraints (lines 1677--1747): `massSpringTx`, `massSpringTu`,
  `massSpringY`, `forall_polytopicConstraint_massSpring_le_zero_iff`,
  `massSpring_sep_chanceConstraint`, `convexOn_massSpring_sep`,
  `massSpring_ellipsoid_chanceConstraint`, `convexOn_massSpring_ellipsoid`.
- Section 5.2 ellipsoidal constraints (lines 1762--1799): `massSpringEllipBudget`,
  `massSpringEllipMat`, `massSpringEllipConstraint`, `massSpringEllipConstraint_le_zero_iff`,
  `convexOn_expected_massSpringEllipConstraint`,
  `massSpringEllipConstraint_eq_ellipsoidalConstraint`,
  `massSpring_ellipsoidal_chanceConstraint_of_lmi`,
  `convexOn_massSpring_ellipLMIFeasibleSet`, `convexOn_massSpring_ellipLMIPairFeasibleSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0905_3447

open Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Continuous-Time Four-Mass Spring ODE and ZOH Discretization -/

section ContinuousAndDiscretization

/-- Lower-left `4 × 4` stiffness-to-mass coupling block $A_{c,21}$ for the 4-mass spring chain
with unit masses and spring constants (`mᵢ = kᵢ = 1`). -/
def massSpringAc21 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -2 | 0, 1 => 1
    | 1, 0 => 1  | 1, 1 => -2 | 1, 2 => 1
    | 2, 1 => 1  | 2, 2 => -2 | 2, 3 => 1
    | 3, 2 => 1  | 3, 3 => -1
    | _, _ => 0

/-- Definitional formula for `massSpringAc21`. -/
theorem massSpringAc21_def :
    massSpringAc21 = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => -2 | 0, 1 => 1
      | 1, 0 => 1  | 1, 1 => -2 | 1, 2 => 1
      | 2, 1 => 1  | 2, 2 => -2 | 2, 3 => 1
      | 3, 2 => 1  | 3, 3 => -1
      | _, _ => 0 := rfl

/-- Continuous-time `8 × 8` state matrix $A_c = \begin{bmatrix} 0 & I_4 \\ A_{c,21} & 0
\end{bmatrix}$ of the 4-mass spring system (`x = [d₁, d₂, d₃, d₄, ḋ₁, ḋ₂, ḋ₃, ḋ₄]ᵀ`). -/
def massSpringAc : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 4 then
      if 4 ≤ j.val then if i.val + 4 = j.val then 1 else 0 else 0
    else
      if hj : j.val < 4 then
        massSpringAc21 ⟨i.val - 4, by omega⟩ ⟨j.val, hj⟩
      else 0

/-- Definitional formula for `massSpringAc`. -/
theorem massSpringAc_def :
    massSpringAc = Matrix.of fun i j ↦
      if hi : i.val < 4 then
        if 4 ≤ j.val then if i.val + 4 = j.val then 1 else 0 else 0
      else
        if hj : j.val < 4 then
          massSpringAc21 ⟨i.val - 4, by omega⟩ ⟨j.val, hj⟩
        else 0 := rfl

/-- Lower `4 × 3` input coupling block $B_{c,21}$ mapping `[u₁, u₂, u₃]` to mass
accelerations. -/
def massSpringBc21 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => -1 | 1, 2 => -1
    | 2, 1 => 1
    | 3, 1 => -1
    | _, _ => 0

/-- Definitional formula for `massSpringBc21`. -/
theorem massSpringBc21_def :
    massSpringBc21 = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 0 => -1 | 1, 2 => -1
      | 2, 1 => 1
      | 3, 1 => -1
      | _, _ => 0 := rfl

/-- Continuous-time `8 × 3` input matrix $B_c = \begin{bmatrix} 0_{4\times 3} \\ B_{c,21}
\end{bmatrix}$ of the 4-mass spring system. -/
def massSpringBc : Matrix (Fin 8) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if hi : 4 ≤ i.val then
      massSpringBc21 ⟨i.val - 4, by omega⟩ j
    else 0

/-- Definitional formula for `massSpringBc`. -/
theorem massSpringBc_def :
    massSpringBc = Matrix.of fun i j ↦
      if hi : 4 ≤ i.val then
        massSpringBc21 ⟨i.val - 4, by omega⟩ j
      else 0 := rfl

/-- Exact determinant $\det(A_{c,21}) = 1$. -/
theorem det_massSpringAc21 : massSpringAc21.det = 1 := by
  rw [massSpringAc21_def, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.isValue, Matrix.of_apply, Fin.val_one,
    Fin.val_two, pow_zero, one_mul, pow_one, neg_mul, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succAbove]
  norm_num

private def fin8EquivFin4SumFin4 : Fin 8 ≃ Fin 4 ⊕ Fin 4 where
  toFun i := if hi : i.val < 4 then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - 4, by omega⟩
  invFun x := match x with
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨i.val + 4, by omega⟩
  left_inv i := by
    by_cases hi : i.val < 4
    · simp [hi]
    · dsimp only; split_ifs; exact Fin.ext (by simp; omega)
  right_inv x := by
    rcases x with i | i
    · simp [i.isLt]
    · have hnot : ¬ i.val + 4 < 4 := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by simp))

private lemma Equiv.Perm.sign_sumComm_fin4 :
    Equiv.Perm.sign (Equiv.sumComm (Fin 4) (Fin 4)) = (1 : ℤˣ) := by
  let s (k : Fin 4) : Equiv.Perm (Fin 4 ⊕ Fin 4) :=
    Equiv.swap (Sum.inl k) (Sum.inr k)
  have hprod : (Equiv.sumComm (Fin 4) (Fin 4)) = s 0 * s 1 * s 2 * s 3 := by
    ext (i | i) <;> fin_cases i <;> decide
  rw [hprod, map_mul, map_mul, map_mul]
  have hs (k : Fin 4) : Equiv.Perm.sign (s k) = -1 :=
    Equiv.Perm.sign_swap (by simp)
  simp [hs]

/-- Exact determinant $\det(A_c) = 1$, establishing invertibility of the continuous-time
state matrix $A_c$. -/
theorem det_massSpringAc : massSpringAc.det = 1 := by
  have hre : massSpringAc.det =
      (massSpringAc.reindex fin8EquivFin4SumFin4 fin8EquivFin4SumFin4).det :=
    (Matrix.det_reindex_self fin8EquivFin4SumFin4 massSpringAc).symm
  have hblk : massSpringAc.reindex fin8EquivFin4SumFin4 fin8EquivFin4SumFin4 =
      Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℝ) 1 massSpringAc21 0 := by
    ext (i | i) (j | j)
    · simp [Matrix.reindex_apply, fin8EquivFin4SumFin4, massSpringAc_def, i.isLt, j.isLt]
    · change massSpringAc ⟨i.val, by omega⟩ ⟨j.val + 4, by omega⟩ = (if i = j then 1 else 0)
      rw [massSpringAc_def]
      simp [i.isLt, show 4 ≤ j.val + 4 by omega, Fin.ext_iff]
    · change massSpringAc ⟨i.val + 4, by omega⟩ ⟨j.val, by omega⟩ = massSpringAc21 i j
      rw [massSpringAc_def]
      simp [show ¬ i.val + 4 < 4 by omega, j.isLt]
    · change massSpringAc ⟨i.val + 4, by omega⟩ ⟨j.val + 4, by omega⟩ = 0
      rw [massSpringAc_def]
      simp [show ¬ i.val + 4 < 4 by omega, show ¬ j.val + 4 < 4 by omega]
  have hswap :
      (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℝ) 1 massSpringAc21 0).submatrix
          (Equiv.sumComm (Fin 4) (Fin 4)) id =
        Matrix.fromBlocks massSpringAc21 0 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext (i | i) (j | j) <;> simp
  rw [hre, hblk]
  have hperm := Matrix.det_permute (Equiv.sumComm (Fin 4) (Fin 4))
    (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℝ) 1 massSpringAc21 0)
  rw [Equiv.Perm.sign_sumComm_fin4, Units.val_one, Int.cast_one, one_mul] at hperm
  rw [← hperm, hswap, Matrix.det_fromBlocks_zero₂₁, det_massSpringAc21, Matrix.det_one, mul_one]

/-- Invertibility of $A_c$. -/
theorem isUnit_massSpringAc : IsUnit massSpringAc :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_massSpringAc]; exact isUnit_one)

/-- Zero-order-hold discrete-time state matrix $A = e^{h A_c}$ at sampling step $h = 1$. -/
def massSpringA : Matrix (Fin 8) (Fin 8) ℝ :=
  NormedSpace.exp massSpringAc

/-- Definitional formula for `massSpringA`. -/
theorem massSpringA_def : massSpringA = NormedSpace.exp massSpringAc := rfl

/-- Invertibility of the discrete-time state transition matrix $A = e^{A_c}$. -/
theorem isUnit_massSpringA : IsUnit massSpringA :=
  Matrix.isUnit_exp massSpringAc

/-- Zero-order-hold discrete-time input matrix $B = A_c^{-1}(e^{h A_c} - I) B_c$ at $h = 1$. -/
def massSpringB : Matrix (Fin 8) (Fin 3) ℝ :=
  massSpringAc⁻¹ * (NormedSpace.exp massSpringAc - 1) * massSpringBc

/-- Definitional formula for `massSpringB`. -/
theorem massSpringB_def :
    massSpringB = massSpringAc⁻¹ * (NormedSpace.exp massSpringAc - 1) * massSpringBc := rfl

/-- Zero-order-hold characterizing relation $A_c B = (A - I) B_c$. -/
theorem massSpringAc_mul_massSpringB :
    massSpringAc * massSpringB = (massSpringA - 1) * massSpringBc := by
  rw [massSpringB_def, massSpringA_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv massSpringAc
      ((Matrix.isUnit_iff_isUnit_det _).mp isUnit_massSpringAc), Matrix.one_mul]

end ContinuousAndDiscretization

/-! ### 2. Horizon-$5$ LQG Objective, Convexity, and Unconstrained Riccati Solution -/

section LQGAndRiccati

/-- Process-noise standard deviation $\sigma = 0.05$ (`w(t) ~ N(0, σ² I)`). -/
def massSpringSigma : ℝ := 0.05

/-- Definitional formula for `massSpringSigma`. -/
theorem massSpringSigma_def : massSpringSigma = 0.05 := rfl

/-- Stacked noise covariance $\bar{\Sigma} = \sigma^2 I_{40}$ over horizon $N = 5$ and
state dimension $n = 8$. -/
def massSpringNoiseCov : Matrix (Fin 5 × Fin 8) (Fin 5 × Fin 8) ℝ :=
  (massSpringSigma ^ 2) • 1

/-- Definitional formula for `massSpringNoiseCov`. -/
theorem massSpringNoiseCov_def :
    massSpringNoiseCov = (massSpringSigma ^ 2) • 1 := rfl

/-- Strict positive definiteness of the stacked Gaussian noise covariance `massSpringNoiseCov`. -/
theorem posDef_massSpringNoiseCov : massSpringNoiseCov.PosDef := by
  rw [massSpringNoiseCov_def]
  exact Matrix.PosDef.one.smul (by norm_num [massSpringSigma_def])

/-- State quadratic weight $Q = \mathrm{diag}(I_4, 0_4)$ penalizing displacements $d_1, \dots, d_4$
and leaving velocities $\dot{d}_1, \dots, \dot{d}_4$ unpenalized. -/
def massSpringQ : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal fun i : Fin 8 ↦ if i.val < 4 then (1 : ℝ) else 0

/-- Definitional formula for `massSpringQ`. -/
theorem massSpringQ_def :
    massSpringQ = Matrix.diagonal fun i : Fin 8 ↦ if i.val < 4 then (1 : ℝ) else 0 := rfl

/-- Positive semidefiniteness of `massSpringQ`. -/
theorem posSemidef_massSpringQ : massSpringQ.PosSemidef := by
  rw [massSpringQ_def]
  exact Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num

/-- Control quadratic weight $R = I_3$. -/
def massSpringR : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Definitional formula for `massSpringR`. -/
theorem massSpringR_def : massSpringR = 1 := rfl

/-- Positive definiteness of `massSpringR`. -/
theorem posDef_massSpringR : massSpringR.PosDef := by
  rw [massSpringR_def]; exact Matrix.PosDef.one

/-- Initial state $x_0 = [0, 0, 0, 1, 0, 0, 0, 0]^\top \in \mathbb{R}^8$ (unit displacement of
mass $4$ at $t = 0$). -/
def massSpringX0 : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦ if i.val = 3 then 1 else 0

/-- Definitional formula for `massSpringX0`. -/
theorem massSpringX0_def :
    massSpringX0 = WithLp.toLp 2 fun i : Fin 8 ↦ if i.val = 3 then 1 else 0 := rfl

private lemma massSpringNoise_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    MemLp wBar 2 P :=
  hw.hasGaussianLaw.memLp_two

private lemma massSpringNoise_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    Integrable (fun ω ↦ ‖wBar ω‖ ^ 2) P :=
  (massSpringNoise_memLp_two hw).norm.integrable_sq

/-- Convexity of the horizon-$5$ expected LQG objective on `causalPolicySubspace 5 3 8` for
the 4-mass spring system under Gaussian noise `wBar ~ N(0, massSpringNoiseCov)`. -/
theorem convexOn_massSpringExpectedCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8))
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    ConvexOn ℝ (causalPolicySubspace 5 3 8 :
        Set (Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3)))
      (fun θ ↦ ∫ ω, ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
        (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
          (fun _ : Fin 5 ↦ massSpringR)).toEuclideanLin
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫ ∂P) := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  exact convexOn_expectedQuadraticCost_of_posSemidef P massSpringA massSpringB massSpringX0 wBar
    hw.aemeasurable.aestronglyMeasurable (massSpringNoise_integrable_norm_sq hw)
    (fun _ ↦ posSemidef_massSpringQ) (fun _ ↦ posDef_massSpringR.posSemidef)

/-- Backward Riccati cost-to-go matrix $P(t)$ for $t \in \{0, \dots, 5\}$ with $P(5) = Q$. -/
def massSpringRiccati (t : ℕ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.riccatiIter massSpringA massSpringB massSpringQ massSpringR massSpringQ (5 - t)

/-- Definitional formula for `massSpringRiccati`. -/
theorem massSpringRiccati_def (t : ℕ) :
    massSpringRiccati t =
      Matrix.riccatiIter massSpringA massSpringB massSpringQ massSpringR massSpringQ (5 - t) := rfl

/-- Terminal Riccati boundary condition $P(5) = Q$. -/
theorem massSpringRiccati_five : massSpringRiccati 5 = massSpringQ := by
  rw [massSpringRiccati_def, Nat.sub_self, Matrix.riccatiIter_zero]

/-- Backward dynamic programming recursion
$P(t) = Q + A^\top P(t+1) A - A^\top P(t+1) B (B^\top P(t+1) B + R)^{-1} B^\top P(t+1) A$
for $t < 5$. -/
theorem massSpringRiccati_step {t : ℕ} (ht : t < 5) :
    massSpringRiccati t =
      massSpringQ + massSpringAᵀ * massSpringRiccati (t + 1) * massSpringA -
        massSpringAᵀ * massSpringRiccati (t + 1) * massSpringB *
          (massSpringBᵀ * massSpringRiccati (t + 1) * massSpringB + massSpringR)⁻¹ *
            (massSpringBᵀ * massSpringRiccati (t + 1) * massSpringA) := by
  rw [massSpringRiccati_def, massSpringRiccati_def,
    show 5 - t = (5 - (t + 1)) + 1 by omega, Matrix.riccatiIter_succ, Matrix.riccatiStep_def,
    Matrix.lqrControlHessian_def, add_comm massSpringR]

/-- Positive semidefiniteness of every Riccati matrix $P(t)$. -/
theorem posSemidef_massSpringRiccati (t : ℕ) : (massSpringRiccati t).PosSemidef := by
  rw [massSpringRiccati_def]
  exact Matrix.posSemidef_riccatiIter massSpringA massSpringB posSemidef_massSpringQ
    posDef_massSpringR posSemidef_massSpringQ (5 - t)

/-- Invertibility of $B^\top P(t+1) B + R$ at every stage. -/
theorem isUnit_massSpringControlHessian (t : ℕ) :
    IsUnit (massSpringBᵀ * massSpringRiccati (t + 1) * massSpringB + massSpringR) := by
  rw [add_comm, ← Matrix.lqrControlHessian_def]
  exact Matrix.isUnit_lqrControlHessian massSpringB posDef_massSpringR
    (posSemidef_massSpringRiccati (t + 1))

/-- Time-varying LQR feedback gain $(B^\top P(t+1) B + R)^{-1} B^\top P(t+1) A$ at stage `t`. -/
def massSpringLQRGain (t : Fin 5) : Matrix (Fin 3) (Fin 8) ℝ :=
  Matrix.lqrGain massSpringA massSpringB massSpringR (massSpringRiccati (t.val + 1))

/-- Definitional formula for `massSpringLQRGain`, matching the finite-horizon unconstrained LQG law
$u(t) = -(B^\top P(t+1) B + R)^{-1} B^\top P(t+1) A x(t)$. -/
theorem massSpringLQRGain_def (t : Fin 5) :
    massSpringLQRGain t =
      (massSpringBᵀ * massSpringRiccati (t.val + 1) * massSpringB + massSpringR)⁻¹ *
        (massSpringBᵀ * massSpringRiccati (t.val + 1) * massSpringA) := by
  rw [massSpringLQRGain, Matrix.lqrGain_def, Matrix.lqrControlHessian_def, add_comm]

/-- Stage-$t$ evaluation of `Matrix.lqrOptimalControl` using `massSpringLQRGain t`. -/
theorem massSpringLQR_optimalControl_eq (t : Fin 5) :
    Matrix.lqrOptimalControl massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
        massSpringX0.ofLp t.val =
      -(massSpringLQRGain t *ᵥ
        Matrix.lqrOptimalTrajectory massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
          massSpringX0.ofLp t.val) := by
  rw [Matrix.lqrOptimalControl_of_lt _ _ _ _ _ _ _ t.isLt, massSpringLQRGain, massSpringRiccati_def,
    show 5 - 1 - t.val = 5 - (t.val + 1) by omega]

/-- Optimal finite-horizon deterministic LQR cost equals $x_0^\top P(0) x_0$. -/
theorem massSpringLQR_optimal_cost :
    Matrix.lqrFiniteCost massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
        massSpringX0.ofLp
        (Matrix.lqrOptimalControl massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
          massSpringX0.ofLp) =
      massSpringX0.ofLp ⬝ᵥ (massSpringRiccati 0 *ᵥ massSpringX0.ofLp) := by
  rw [Matrix.lqrFiniteCost_lqrOptimalControl massSpringA massSpringB posSemidef_massSpringQ
    posDef_massSpringR posSemidef_massSpringQ 5 massSpringX0.ofLp, massSpringRiccati_def,
    Nat.sub_zero]

/-- Global deterministic LQR optimality on the 4-mass spring system: `lqrOptimalControl`
minimizes `Matrix.lqrFiniteCost` over all control sequences `u : ℕ → Fin 3 → ℝ`. -/
theorem massSpringLQR_optimal_le (u : ℕ → Fin 3 → ℝ) :
    Matrix.lqrFiniteCost massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
        massSpringX0.ofLp
        (Matrix.lqrOptimalControl massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
          massSpringX0.ofLp) ≤
      Matrix.lqrFiniteCost massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
        massSpringX0.ofLp u :=
  Matrix.lqrFiniteCost_lqrOptimalControl_le massSpringA massSpringB posSemidef_massSpringQ
    posDef_massSpringR posSemidef_massSpringQ 5 massSpringX0.ofLp u

/-- Stacked causal state-feedback gain matrix placing `-massSpringLQRGain t` on state `x(t)` at
every stage `t : Fin 5`. -/
def massSpringLQRStateGain : Matrix (Fin 5 × Fin 3) (Fin 6 × Fin 8) ℝ :=
  Matrix.of fun (t, r) (j, s) ↦ if j = t.castSucc then -(massSpringLQRGain t r s) else 0

/-- Definitional formula for `massSpringLQRStateGain`. -/
theorem massSpringLQRStateGain_def :
    massSpringLQRStateGain =
      Matrix.of fun (t, r) (j, s) ↦ if j = t.castSucc then -(massSpringLQRGain t r s) else 0 :=
  rfl

/-- Causality of `massSpringLQRStateGain`: $u(t)$ depends only on $x(t)$ (hence on states up to
time $t$). -/
theorem isCausalStateGain_massSpringLQRStateGain : IsCausalStateGain massSpringLQRStateGain := by
  rw [isCausalStateGain_def]
  intro t j htj r s
  have hne : j ≠ t.castSucc := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_castSucc] at hv
    omega
  simp [massSpringLQRStateGain, hne]

/-- Goulart--Kerrigan--Maciejowski disturbance-feedback policy in `causalPolicySubspace 5 3 8`
realizing the unconstrained Riccati feedback law `u(t) = -massSpringLQRGain t * x(t)`. -/
def massSpringLQRDisturbancePolicy : causalPolicySubspace 5 3 8 :=
  stateToDisturbancePolicy massSpringA massSpringB massSpringX0
    ⟨(massSpringLQRStateGain, 0),
      mem_causalStateFeedbackSubspace.mpr isCausalStateGain_massSpringLQRStateGain⟩

/-- Definitional formula for `massSpringLQRDisturbancePolicy`. -/
theorem massSpringLQRDisturbancePolicy_def :
    massSpringLQRDisturbancePolicy =
      stateToDisturbancePolicy massSpringA massSpringB massSpringX0
        ⟨(massSpringLQRStateGain, 0),
          mem_causalStateFeedbackSubspace.mpr isCausalStateGain_massSpringLQRStateGain⟩ := rfl

/-- At zero disturbance (`wBar = 0`), `massSpringLQRDisturbancePolicy` reproduces the exact
optimal finite-horizon LQR state trajectory and control sequence. -/
theorem massSpringLQRDisturbancePolicy_zero_noise :
    (∀ t : Fin 6,
      (blockSlice (closedLoopState massSpringA massSpringB massSpringX0
        massSpringLQRDisturbancePolicy.1 0) t).ofLp =
        Matrix.lqrOptimalTrajectory massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
          massSpringX0.ofLp t.val) ∧
    (∀ t : Fin 5,
      (blockSlice (closedLoopControl massSpringLQRDisturbancePolicy.1 0) t).ofLp =
        Matrix.lqrOptimalControl massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
          massSpringX0.ofLp t.val) := by
  let κ : causalStateFeedbackSubspace 5 3 8 :=
    ⟨(massSpringLQRStateGain, 0),
      mem_causalStateFeedbackSubspace.mpr isCausalStateGain_massSpringLQRStateGain⟩
  have hctrl_rec (t : Fin 5) :
      (blockSlice (closedLoopControl massSpringLQRDisturbancePolicy.1 0) t).ofLp =
        -(massSpringLQRGain t *ᵥ
          (blockSlice (closedLoopState massSpringA massSpringB massSpringX0
            massSpringLQRDisturbancePolicy.1 0) t.castSucc).ofLp) := by
    have hsf := (eq_stateFeedbackClosedLoop_iff massSpringA massSpringB
      massSpringX0 isCausalStateGain_massSpringLQRStateGain 0 0
      (closedLoopState massSpringA massSpringB massSpringX0 massSpringLQRDisturbancePolicy.1 0)
      (closedLoopControl massSpringLQRDisturbancePolicy.1 0)).mpr
      ⟨stateToDisturbancePolicy_closedLoopControl massSpringA massSpringB massSpringX0 κ 0,
        stateToDisturbancePolicy_closedLoopState massSpringA massSpringB massSpringX0 κ 0⟩
    have h1 := hsf.1
    have h1t := fun r : Fin 3 ↦ congrFun (congrArg WithLp.ofLp h1) (t, r)
    ext r
    have h1r := h1t r
    simp only [add_zero] at h1r
    change (blockSlice (closedLoopControl massSpringLQRDisturbancePolicy.1 0) t).ofLp r = _
    rw [blockSlice_apply, h1r]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, ofLp_toLp, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, massSpringLQRStateGain, Matrix.of_apply]
    rw [Finset.sum_eq_single t.castSucc]
    · simp [Matrix.mulVec, dotProduct, blockSlice_apply, stackState_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    · intro j _ hj; simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hstate : ∀ t : Fin 6,
      (blockSlice (closedLoopState massSpringA massSpringB massSpringX0
        massSpringLQRDisturbancePolicy.1 0) t).ofLp =
        Matrix.lqrOptimalTrajectory massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
          massSpringX0.ofLp t.val := by
    intro t
    induction t using Fin.induction with
    | zero =>
      have h0 := closedLoopState_eq_stateTrajectory massSpringA massSpringB massSpringX0
        massSpringLQRDisturbancePolicy.1 (fun _ ↦ 0) 0 (fun _ ↦ rfl) 0
      rw [h0, Fin.val_zero, stateTrajectory_zero]
      rfl
    | succ t ih =>
      have ht := closedLoopState_eq_stateTrajectory massSpringA massSpringB massSpringX0
        massSpringLQRDisturbancePolicy.1 (fun _ ↦ 0) 0 (fun _ ↦ rfl) t.succ
      have ht0 := closedLoopState_eq_stateTrajectory massSpringA massSpringB massSpringX0
        massSpringLQRDisturbancePolicy.1 (fun _ ↦ 0) 0 (fun _ ↦ rfl) t.castSucc
      rw [Fin.val_castSucc] at ht0
      have hrec := congrArg WithLp.ofLp ht
      rw [Fin.val_succ, stateTrajectory_succ] at hrec
      have hih : (stateTrajectory massSpringA massSpringB massSpringX0
          (fun k ↦ if hk : k < 5 then
            blockSlice (closedLoopControl massSpringLQRDisturbancePolicy.1 0) ⟨k, hk⟩ else 0)
          (fun _ ↦ 0) t.val).ofLp =
          Matrix.lqrOptimalTrajectory massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
            massSpringX0.ofLp t.val := by
        rw [← congrArg WithLp.ofLp ht0]; exact ih
      have hct := hctrl_rec t
      rw [ih, Fin.val_castSucc] at hct
      rw [hrec, Fin.val_succ, Matrix.lqrOptimalTrajectory_succ, ite_eq_left t.isLt]
      ext s
      simp only [PiLp.add_apply, add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hih,
        t.isLt, ↓reduceDIte]
      rw [show (⟨t.val, t.isLt⟩ : Fin 5) = t from Fin.ext rfl, hct, massSpringLQRGain,
        massSpringRiccati_def, show 5 - (t.val + 1) = 5 - 1 - t.val by omega, Pi.add_apply]
  refine ⟨hstate, fun t ↦ ?_⟩
  rw [hctrl_rec t, hstate t.castSucc, Fin.val_castSucc, massSpringLQR_optimalControl_eq t]

private lemma memLp_two_closedLoopJoint_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3))
    {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    MemLp (fun ω ↦ closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)) 2 P := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  let A_aff := closedLoopJointAffineNoise massSpringA massSpringB massSpringX0 θ
  let L := A_aff.linear.toContinuousLinearMap
  let c := closedLoopJoint massSpringA massSpringB massSpringX0 θ 0
  have heq : (fun ω ↦ closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)) =
      fun ω ↦ L (wBar ω) + c := funext fun ω ↦ by
    simpa [A_aff, L, c, vadd_eq_add] using A_aff.map_vadd 0 (wBar ω)
  rw [heq]
  exact (L.comp_memLp' (massSpringNoise_memLp_two hw)).add (memLp_const c)

private lemma vecMean_closedLoopJoint_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3))
    {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    vecMean P (fun ω ↦ (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)).ofLp) =
      (closedLoopJoint massSpringA massSpringB massSpringX0 θ 0).ofLp := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  let A_aff := closedLoopJointAffineNoise massSpringA massSpringB massSpringX0 θ
  let L := A_aff.linear.toContinuousLinearMap
  let c := closedLoopJoint massSpringA massSpringB massSpringX0 θ 0
  have hw_int : Integrable wBar P := hw.hasGaussianLaw.integrable
  have hw_mean : ∫ ω, wBar ω ∂P = 0 := by
    rw [hw.integral_eq, integral_id_multivariateGaussian]
  ext idx
  rw [vecMean_apply]
  have hpt (ω : Ω) : (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)) idx =
      (L (wBar ω)) idx + c idx := by
    have hv := A_aff.map_vadd 0 (wBar ω)
    simpa [A_aff, L, c, vadd_eq_add] using congrArg (fun z ↦ z idx) hv
  simp_rw [hpt]
  have hL_int : Integrable (fun ω ↦ (L (wBar ω)) idx) P :=
    ((EuclideanSpace.proj idx).comp L).integrable_comp hw_int
  rw [integral_add hL_int (integrable_const _)]
  have hL_mean : ∫ ω, (L (wBar ω)) idx ∂P = 0 := by
    change ∫ ω, ((EuclideanSpace.proj idx).comp L) (wBar ω) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hw_int, hw_mean, map_zero]
  simp [hL_mean, c]

private lemma quadForm_closedLoopJoint_zero_eq_lqrFiniteCost
    (θ : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3)) :
    (closedLoopJoint massSpringA massSpringB massSpringX0 θ 0).ofLp ⬝ᵥ
        ((blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
          (fun _ : Fin 5 ↦ massSpringR)) *ᵥ
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ 0).ofLp) =
      Matrix.lqrFiniteCost massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
        massSpringX0.ofLp (fun k ↦ if hk : k < 5 then (blockSlice θ.2 ⟨k, hk⟩).ofLp else 0) := by
  let M := blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ) (fun _ : Fin 5 ↦ massSpringR)
  have hinner :
      (closedLoopJoint massSpringA massSpringB massSpringX0 θ 0).ofLp ⬝ᵥ
          (M *ᵥ (closedLoopJoint massSpringA massSpringB massSpringX0 θ 0).ofLp) =
        ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ 0,
          M.toEuclideanLin (closedLoopJoint massSpringA massSpringB massSpringX0 θ 0)⟫ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
  rw [hinner, closedLoopJoint_def, quadForm_blockDiagQuadraticCost_eq]
  have hctrl0 : closedLoopControl θ 0 = θ.2 := by
    rw [closedLoopControl_def, map_zero, zero_add]
  let u : ℕ → Fin 3 → ℝ := fun k ↦ if hk : k < 5 then (blockSlice θ.2 ⟨k, hk⟩).ofLp else 0
  have htraj : ∀ t : Fin 6,
      (blockSlice (closedLoopState massSpringA massSpringB massSpringX0 θ 0) t).ofLp =
        Matrix.controlTrajectory massSpringA massSpringB massSpringX0.ofLp u t.val := by
    intro t
    have hs := closedLoopState_eq_stateTrajectory massSpringA massSpringB massSpringX0 θ
      (fun _ ↦ 0) 0 (fun _ ↦ rfl) t
    rw [hs]
    clear hs
    induction t using Fin.induction with
    | zero => simp [stateTrajectory_zero, Matrix.controlTrajectory_zero]
    | succ t ih =>
      have hsucc := congrArg WithLp.ofLp
        (stateTrajectory_succ massSpringA massSpringB massSpringX0
          (fun k ↦ if hk : k < 5 then blockSlice (closedLoopControl θ 0) ⟨k, hk⟩ else 0)
          (fun _ ↦ 0) t.val)
      rw [Fin.val_succ, Matrix.controlTrajectory_succ]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] at hsucc ⊢
      have ih' : (stateTrajectory massSpringA massSpringB massSpringX0
          (fun k ↦ if hk : k < 5 then blockSlice (closedLoopControl θ 0) ⟨k, hk⟩ else 0)
          (fun _ ↦ 0) t.val).ofLp =
          Matrix.controlTrajectory massSpringA massSpringB massSpringX0.ofLp u t.val := by
        simpa [Fin.val_castSucc] using ih
      have hu_t :
          (if h : t.val < 5 then blockSlice (closedLoopControl θ 0) ⟨t.val, h⟩ else 0).ofLp =
            u t.val := by
        simp [t.isLt, hctrl0, u]
      rw [hsucc, ih', hu_t]
      simp
  rw [Matrix.lqrFiniteCost_def]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (f := fun k ↦
      Matrix.controlTrajectory massSpringA massSpringB massSpringX0.ofLp u k ⬝ᵥ
        (massSpringQ *ᵥ Matrix.controlTrajectory massSpringA massSpringB massSpringX0.ofLp u k) +
      u k ⬝ᵥ (massSpringR *ᵥ u k))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hxt := htraj t.castSucc
    rw [Fin.val_castSucc] at hxt
    have hut : (blockSlice (closedLoopControl θ 0) t).ofLp = u t.val := by
      rw [hctrl0]; simp [u, t.isLt]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm, hxt, hut]
  · have hxN := htraj (Fin.last 5)
    rw [Fin.val_last] at hxN
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm, hxN]
    rfl

/-- Expected LQG cost decomposition on the 4-mass spring system via
`ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add`: for any policy `θ` and Gaussian noise
`wBar ~ N(0, massSpringNoiseCov)`, the expected quadratic cost splits into the trace of
`M * Cov(Z)` plus the deterministic finite-horizon LQR cost of the nominal open-loop control
`d = θ.2`. -/
theorem expectedCost_massSpring_eq_trace_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3))
    {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    (∫ ω, ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
        (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
          (fun _ : Fin 5 ↦ massSpringR)).toEuclideanLin
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫ ∂P) =
      (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ) (fun _ : Fin 5 ↦ massSpringR) *
          vecCov P (fun ω ↦
            (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)).ofLp)).trace +
        Matrix.lqrFiniteCost massSpringA massSpringB massSpringQ massSpringR massSpringQ 5
          massSpringX0.ofLp (fun k ↦ if hk : k < 5 then (blockSlice θ.2 ⟨k, hk⟩).ofLp else 0) := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  let M := blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ) (fun _ : Fin 5 ↦ massSpringR)
  let Z : Ω → ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3)) → ℝ :=
    fun ω ↦ (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)).ofLp
  have hZ_memLp := memLp_two_closedLoopJoint_of_hasLaw θ hw
  have hZ_coord : ∀ idx, MemLp (fun ω ↦ Z ω idx) 2 P := fun idx ↦
    (EuclideanSpace.proj (𝕜 := ℝ) idx :
      EuclideanSpace ℝ ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3)) →L[ℝ] ℝ).comp_memLp' hZ_memLp
  have hquad_eq (ω : Ω) :
      ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
          (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
            (fun _ : Fin 5 ↦ massSpringR)).toEuclideanLin
            (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫ =
        Z ω ⬝ᵥ (M *ᵥ Z ω) := by
    simp [Z, M, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm]
  simp_rw [hquad_eq]
  rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add M hZ_coord,
    vecMean_closedLoopJoint_eq θ hw, quadForm_closedLoopJoint_zero_eq_lqrFiniteCost θ]

/-- Lower bound on the expected LQG cost for every policy `θ` via
`ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add` and
`Matrix.lqrFiniteCost_lqrOptimalControl_le`: the expected cost is at least the optimal
deterministic LQR cost $x_0^\top P(0) x_0$ plus the non-negative covariance-trace penalty
$\mathrm{tr}(M\,\mathrm{Cov}(Z))$. -/
theorem expectedCost_massSpring_ge_lqr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3))
    {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    massSpringX0.ofLp ⬝ᵥ (massSpringRiccati 0 *ᵥ massSpringX0.ofLp) +
        (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ) (fun _ : Fin 5 ↦ massSpringR) *
          vecCov P (fun ω ↦
            (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)).ofLp)).trace ≤
      ∫ ω, ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
        (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
          (fun _ : Fin 5 ↦ massSpringR)).toEuclideanLin
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫ ∂P := by
  rw [expectedCost_massSpring_eq_trace_add θ hw, ← massSpringLQR_optimal_cost, add_comm]
  exact add_le_add_right (massSpringLQR_optimal_le _) _

end LQGAndRiccati

/-! ### 3. Section 5.1: Polytopic Constraints and Chance-Constraint Approximations -/

section PolytopicExample

/-- Upper-left state-constraint block $M_1 = \begin{bmatrix} I_4 & 0_4 \\ -I_4 & 0_4
\end{bmatrix}$ extracting positive and negative displacement bounds $\pm d_i(t)$. -/
def massSpringM1 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r s ↦
    if s.val < 4 then
      if r.val < 4 then (if r.val = s.val then 1 else 0)
      else (if r.val - 4 = s.val then -1 else 0)
    else 0

/-- Definitional formula for `massSpringM1`. -/
theorem massSpringM1_def :
    massSpringM1 = Matrix.of fun r s ↦
      if s.val < 4 then
        if r.val < 4 then (if r.val = s.val then 1 else 0)
        else (if r.val - 4 = s.val then -1 else 0)
      else 0 := rfl

/-- State constraint matrix $T^x = \begin{bmatrix} M^\top & 0 \end{bmatrix}^\top \in
\mathbb{R}^{70 \times 48}$ imposing $|d_i(t)| \le d$ for $t = 1, \dots, 5$ and $i = 1, \dots, 4$
(rows `0..39`). -/
def massSpringTx : Matrix (Fin 70) (Fin 6 × Fin 8) ℝ :=
  Matrix.of fun r (t, s) ↦
    if r.val < 40 ∧ t.val = r.val / 8 + 1 then
      massSpringM1 ⟨r.val % 8, Nat.mod_lt _ (by decide)⟩ s
    else 0

/-- Definitional formula for `massSpringTx`. -/
theorem massSpringTx_def :
    massSpringTx = Matrix.of fun r (t, s) ↦
      if r.val < 40 ∧ t.val = r.val / 8 + 1 then
        massSpringM1 ⟨r.val % 8, Nat.mod_lt _ (by decide)⟩ s
      else 0 := rfl

/-- Control constraint matrix $T^u = \begin{bmatrix} 0 & H^\top \end{bmatrix}^\top \in
\mathbb{R}^{70 \times 15}$ imposing $+u(t)$ on rows `40..54` and $-u(t)$ on rows `55..69`. -/
def massSpringTu : Matrix (Fin 70) (Fin 5 × Fin 3) ℝ :=
  Matrix.of fun r (t, j) ↦
    if 40 ≤ r.val ∧ r.val < 55 then
      if t.val = (r.val - 40) / 3 ∧ j.val = (r.val - 40) % 3 then 1 else 0
    else if 55 ≤ r.val then
      if t.val = (r.val - 55) / 3 ∧ j.val = (r.val - 55) % 3 then -1 else 0
    else 0

/-- Definitional formula for `massSpringTu`. -/
theorem massSpringTu_def :
    massSpringTu = Matrix.of fun r (t, j) ↦
      if 40 ≤ r.val ∧ r.val < 55 then
        if t.val = (r.val - 40) / 3 ∧ j.val = (r.val - 40) % 3 then 1 else 0
      else if 55 ≤ r.val then
        if t.val = (r.val - 55) / 3 ∧ j.val = (r.val - 55) % 3 then -1 else 0
      else 0 := rfl

/-- Stagewise input-bound vector $y' = [0.10, 0.30, 0.15]^\top$. -/
def massSpringControlBound (j : Fin 3) : ℝ :=
  match j.val with
  | 0 => 0.10
  | 1 => 0.30
  | _ => 0.15

/-- Definitional formula for `massSpringControlBound`. -/
theorem massSpringControlBound_def (j : Fin 3) :
    massSpringControlBound j =
      match j.val with
      | 0 => 0.10
      | 1 => 0.30
      | _ => 0.15 := rfl

/-- Polytopic right-hand side $y = [y_1; y_2] \in \mathbb{R}^{70}$ with displacement bound
`dispBound` on rows `0..39` and repeated input bounds `[0.10, 0.30, 0.15]` on rows `40..69`. -/
def massSpringY (dispBound : ℝ) : EuclideanSpace ℝ (Fin 70) :=
  WithLp.toLp 2 fun r : Fin 70 ↦
    if r.val < 40 then dispBound
    else massSpringControlBound ⟨(r.val - 40) % 3, Nat.mod_lt _ (by decide)⟩

/-- Definitional formula for `massSpringY`. -/
theorem massSpringY_def (dispBound : ℝ) :
    massSpringY dispBound = WithLp.toLp 2 fun r : Fin 70 ↦
      if r.val < 40 then dispBound
      else massSpringControlBound ⟨(r.val - 40) % 3, Nat.mod_lt _ (by decide)⟩ := rfl

private lemma polytopic_massSpring_row_disp (dispBound : ℝ)
    (xBar : EuclideanSpace ℝ (Fin 6 × Fin 8)) (uBar : EuclideanSpace ℝ (Fin 5 × Fin 3))
    (t : Fin 5) (i : Fin 4) :
    (polytopicConstraint massSpringTx massSpringTu (massSpringY dispBound) (stackJoint xBar uBar)
        ⟨t.val * 8 + i.val, by omega⟩ = xBar (t.succ, i.castAdd 4) - dispBound) ∧
    (polytopicConstraint massSpringTx massSpringTu (massSpringY dispBound) (stackJoint xBar uBar)
        ⟨t.val * 8 + (i.val + 4), by omega⟩ = -xBar (t.succ, i.castAdd 4) - dispBound) := by
  have hi4 : i.val < 4 := i.isLt
  have ht5 : t.val < 5 := t.isLt
  constructor
  · rw [polytopicConstraint_stackJoint]
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hTx : (∑ x : Fin 6, ∑ y : Fin 8,
        massSpringTx ⟨t.val * 8 + i.val, by omega⟩ (x, y) * xBar (x, y)) =
        xBar (t.succ, i.castAdd 4) := by
      have hdiv : (t.val * 8 + i.val) / 8 + 1 = t.val + 1 := by omega
      have hmod : (t.val * 8 + i.val) % 8 = i.val := by omega
      rw [Finset.sum_eq_single t.succ]
      · simp only [massSpringTx, Matrix.of_apply, show t.val * 8 + i.val < 40 by omega,
          Fin.val_succ, hdiv, and_self, ↓reduceIte, massSpringM1, hmod, hi4]
        rw [Finset.sum_eq_single (i.castAdd 4)]
        · simp [i.isLt]
        · intro s _ hs
          have hne : i.val ≠ s.val := fun h ↦ hs (Fin.ext (by simpa using h.symm))
          by_cases hs4 : s.val < 4 <;> simp [hs4, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro t' _ ht'
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : t'.val ≠ t.val + 1 := fun h ↦ ht' (Fin.ext (by simpa using h))
        simp [massSpringTx, hdiv, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hTu : (∑ x : Fin 5, ∑ y : Fin 3,
        massSpringTu ⟨t.val * 8 + i.val, by omega⟩ (x, y) * uBar (x, y)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hnot1 : ¬ (40 ≤ t.val * 8 + i.val ∧ t.val * 8 + i.val < 55) := by omega
      have hnot2 : ¬ 55 ≤ t.val * 8 + i.val := by omega
      simp [massSpringTu, hnot1, hnot2]
    have hY : massSpringY dispBound ⟨t.val * 8 + i.val, by omega⟩ = dispBound := by
      simp [massSpringY, show t.val * 8 + i.val < 40 by omega]
    rw [hTx, hTu, hY, add_zero]
  · rw [polytopicConstraint_stackJoint]
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hTx : (∑ x : Fin 6, ∑ y : Fin 8,
        massSpringTx ⟨t.val * 8 + (i.val + 4), by omega⟩ (x, y) * xBar (x, y)) =
        -xBar (t.succ, i.castAdd 4) := by
      have hdiv : (t.val * 8 + (i.val + 4)) / 8 + 1 = t.val + 1 := by omega
      have hmod : (t.val * 8 + (i.val + 4)) % 8 = i.val + 4 := by omega
      have hnot : ¬ i.val + 4 < 4 := by omega
      rw [Finset.sum_eq_single t.succ]
      · simp only [massSpringTx, Matrix.of_apply, show t.val * 8 + (i.val + 4) < 40 by omega,
          Fin.val_succ, hdiv, and_self, ↓reduceIte, massSpringM1, hmod, hnot]
        rw [Finset.sum_eq_single (i.castAdd 4)]
        · simp [i.isLt]
        · intro s _ hs
          have hne : i.val ≠ s.val := fun h ↦ hs (Fin.ext (by simpa using h.symm))
          by_cases hs4 : s.val < 4 <;> simp [hs4, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro t' _ ht'
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : t'.val ≠ t.val + 1 := fun h ↦ ht' (Fin.ext (by simpa using h))
        simp [massSpringTx, hdiv, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hTu : (∑ x : Fin 5, ∑ y : Fin 3,
        massSpringTu ⟨t.val * 8 + (i.val + 4), by omega⟩ (x, y) * uBar (x, y)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hnot1 : ¬ (40 ≤ t.val * 8 + (i.val + 4) ∧ t.val * 8 + (i.val + 4) < 55) := by omega
      have hnot2 : ¬ 55 ≤ t.val * 8 + (i.val + 4) := by omega
      simp [massSpringTu, hnot1, hnot2]
    have hY : massSpringY dispBound ⟨t.val * 8 + (i.val + 4), by omega⟩ = dispBound := by
      simp [massSpringY, show t.val * 8 + (i.val + 4) < 40 by omega]
    rw [hTx, hTu, hY, add_zero]

private lemma polytopic_massSpring_row_ctrl (dispBound : ℝ)
    (xBar : EuclideanSpace ℝ (Fin 6 × Fin 8)) (uBar : EuclideanSpace ℝ (Fin 5 × Fin 3))
    (t : Fin 5) (j : Fin 3) :
    (polytopicConstraint massSpringTx massSpringTu (massSpringY dispBound) (stackJoint xBar uBar)
        ⟨40 + t.val * 3 + j.val, by omega⟩ = uBar (t, j) - massSpringControlBound j) ∧
    (polytopicConstraint massSpringTx massSpringTu (massSpringY dispBound) (stackJoint xBar uBar)
        ⟨55 + t.val * 3 + j.val, by omega⟩ = -uBar (t, j) - massSpringControlBound j) := by
  have hj3 : j.val < 3 := j.isLt
  have ht5 : t.val < 5 := t.isLt
  constructor
  · rw [polytopicConstraint_stackJoint]
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hTx : (∑ x : Fin 6, ∑ y : Fin 8,
        massSpringTx ⟨40 + t.val * 3 + j.val, by omega⟩ (x, y) * xBar (x, y)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hnot : ¬ (40 + t.val * 3 + j.val < 40) := by omega
      simp [massSpringTx, hnot]
    have hTu : (∑ x : Fin 5, ∑ y : Fin 3,
        massSpringTu ⟨40 + t.val * 3 + j.val, by omega⟩ (x, y) * uBar (x, y)) = uBar (t, j) := by
      have hdiv : (40 + t.val * 3 + j.val - 40) / 3 = t.val := by omega
      have hmod : (40 + t.val * 3 + j.val - 40) % 3 = j.val := by omega
      rw [Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single j]
        · simp [massSpringTu, show 40 ≤ 40 + t.val * 3 + j.val by omega,
            show 40 + t.val * 3 + j.val < 55 by omega, hdiv, hmod]
        · intro y _ hy
          have hne : y.val ≠ j.val := fun h ↦ hy (Fin.ext h)
          simp [massSpringTu, show 40 ≤ 40 + t.val * 3 + j.val by omega,
            show 40 + t.val * 3 + j.val < 55 by omega, hmod, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : x.val ≠ t.val := fun h ↦ hx (Fin.ext h)
        simp [massSpringTu, show 40 ≤ 40 + t.val * 3 + j.val by omega,
          show 40 + t.val * 3 + j.val < 55 by omega, hdiv, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hY : massSpringY dispBound ⟨40 + t.val * 3 + j.val, by omega⟩ =
        massSpringControlBound j := by
      have hnot : ¬ (40 + t.val * 3 + j.val < 40) := by omega
      have hmod : (40 + t.val * 3 + j.val - 40) % 3 = j.val := by omega
      simp [massSpringY, hnot, hmod]
    rw [hTx, hTu, hY, zero_add]
  · rw [polytopicConstraint_stackJoint]
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hTx : (∑ x : Fin 6, ∑ y : Fin 8,
        massSpringTx ⟨55 + t.val * 3 + j.val, by omega⟩ (x, y) * xBar (x, y)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hnot : ¬ (55 + t.val * 3 + j.val < 40) := by omega
      simp [massSpringTx, hnot]
    have hTu : (∑ x : Fin 5, ∑ y : Fin 3,
        massSpringTu ⟨55 + t.val * 3 + j.val, by omega⟩ (x, y) * uBar (x, y)) =
        -uBar (t, j) := by
      have hdiv : (55 + t.val * 3 + j.val - 55) / 3 = t.val := by omega
      have hmod : (55 + t.val * 3 + j.val - 55) % 3 = j.val := by omega
      have hnot1 : ¬ (40 ≤ 55 + t.val * 3 + j.val ∧ 55 + t.val * 3 + j.val < 55) := by omega
      rw [Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single j]
        · simp [massSpringTu, hnot1, show 55 ≤ 55 + t.val * 3 + j.val by omega, hdiv, hmod]
        · intro y _ hy
          have hne : y.val ≠ j.val := fun h ↦ hy (Fin.ext h)
          simp [massSpringTu, hnot1, show 55 ≤ 55 + t.val * 3 + j.val by omega, hmod, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : x.val ≠ t.val := fun h ↦ hx (Fin.ext h)
        simp [massSpringTu, hnot1, show 55 ≤ 55 + t.val * 3 + j.val by omega, hdiv, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hY : massSpringY dispBound ⟨55 + t.val * 3 + j.val, by omega⟩ =
        massSpringControlBound j := by
      have hnot : ¬ (55 + t.val * 3 + j.val < 40) := by omega
      have hmod : (55 + t.val * 3 + j.val - 40) % 3 = j.val := by omega
      simp [massSpringY, hnot, hmod]
    rw [hTx, hTu, hY, zero_add]

/-- Exact equivalence between the `70`-row polytopic inequality
`polytopicConstraint massSpringTx massSpringTu (massSpringY dispBound) (stackJoint xBar uBar) ≤ 0`
and the stagewise physical displacement bounds $|d_i(t)| \le \mathrm{dispBound}$ ($t = 1, \dots, 5$,
$i = 1, \dots, 4$) together with the control bounds $|u_1(t)| \le 0.10$, $|u_2(t)| \le 0.30$,
$|u_3(t)| \le 0.15$ ($t = 0, \dots, 4$). -/
theorem forall_polytopicConstraint_massSpring_le_zero_iff (dispBound : ℝ)
    (xBar : EuclideanSpace ℝ (Fin 6 × Fin 8)) (uBar : EuclideanSpace ℝ (Fin 5 × Fin 3)) :
    (∀ r : Fin 70,
      polytopicConstraint massSpringTx massSpringTu (massSpringY dispBound)
        (stackJoint xBar uBar) r ≤ 0) ↔
      (∀ (t : Fin 5) (i : Fin 4), |xBar (t.succ, i.castAdd 4)| ≤ dispBound) ∧
        (∀ t : Fin 5,
          |uBar (t, 0)| ≤ 0.10 ∧ |uBar (t, 1)| ≤ 0.30 ∧ |uBar (t, 2)| ≤ 0.15) := by
  constructor
  · intro h
    refine ⟨fun t i ↦ ?_, fun t ↦ ?_⟩
    · have hrow := polytopic_massSpring_row_disp dispBound xBar uBar t i
      have h1 := h ⟨t.val * 8 + i.val, by omega⟩
      have h2 := h ⟨t.val * 8 + (i.val + 4), by omega⟩
      rw [hrow.1] at h1
      rw [hrow.2] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h0 := polytopic_massSpring_row_ctrl dispBound xBar uBar t 0
      have h1 := polytopic_massSpring_row_ctrl dispBound xBar uBar t 1
      have h2 := polytopic_massSpring_row_ctrl dispBound xBar uBar t 2
      have h0p := h ⟨40 + t.val * 3 + 0, by omega⟩
      have h0n := h ⟨55 + t.val * 3 + 0, by omega⟩
      have h1p := h ⟨40 + t.val * 3 + 1, by omega⟩
      have h1n := h ⟨55 + t.val * 3 + 1, by omega⟩
      have h2p := h ⟨40 + t.val * 3 + 2, by omega⟩
      have h2n := h ⟨55 + t.val * 3 + 2, by omega⟩
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      rw [h0.1] at h0p; rw [h0.2] at h0n
      rw [h1.1] at h1p; rw [h1.2] at h1n
      rw [h2.1] at h2p; rw [h2.2] at h2n
      simp only [massSpringControlBound, Fin.val_zero, Fin.val_one, Fin.val_two] at *
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hdisp, hctrl⟩ r
    by_cases hr40 : r.val < 40
    · let t : Fin 5 := ⟨r.val / 8, by omega⟩
      by_cases hrem : r.val % 8 < 4
      · let i : Fin 4 := ⟨r.val % 8, hrem⟩
        have hr_eq : r = ⟨t.val * 8 + i.val, by omega⟩ := Fin.ext (by simp [t, i]; omega)
        rw [hr_eq, (polytopic_massSpring_row_disp dispBound xBar uBar t i).1]
        linarith [(abs_le.mp (hdisp t i)).2]
      · let i : Fin 4 := ⟨r.val % 8 - 4, by omega⟩
        have hr_eq : r = ⟨t.val * 8 + (i.val + 4), by omega⟩ := Fin.ext (by simp [t, i]; omega)
        rw [hr_eq, (polytopic_massSpring_row_disp dispBound xBar uBar t i).2]
        linarith [(abs_le.mp (hdisp t i)).1]
    · by_cases hr55 : r.val < 55
      · let t : Fin 5 := ⟨(r.val - 40) / 3, by omega⟩
        let j : Fin 3 := ⟨(r.val - 40) % 3, Nat.mod_lt _ (by decide)⟩
        have hr_eq : r = ⟨40 + t.val * 3 + j.val, by omega⟩ := Fin.ext (by simp [t, j]; omega)
        rw [hr_eq, (polytopic_massSpring_row_ctrl dispBound xBar uBar t j).1]
        have hj012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj012 with hj0 | hj1 | hj2
        · have hcb : massSpringControlBound j = 0.10 := by simp [massSpringControlBound, hj0]
          have hu : uBar (t, j) = uBar (t, 0) := congrArg (fun k ↦ uBar (t, k)) (Fin.ext hj0)
          rw [hcb, hu]; linarith [(abs_le.mp (hctrl t).1).2]
        · have hcb : massSpringControlBound j = 0.30 := by simp [massSpringControlBound, hj1]
          have hu : uBar (t, j) = uBar (t, 1) := congrArg (fun k ↦ uBar (t, k)) (Fin.ext hj1)
          rw [hcb, hu]; linarith [(abs_le.mp (hctrl t).2.1).2]
        · have hcb : massSpringControlBound j = 0.15 := by simp [massSpringControlBound, hj2]
          have hu : uBar (t, j) = uBar (t, 2) := congrArg (fun k ↦ uBar (t, k)) (Fin.ext hj2)
          rw [hcb, hu]; linarith [(abs_le.mp (hctrl t).2.2).2]
      · let t : Fin 5 := ⟨(r.val - 55) / 3, by omega⟩
        let j : Fin 3 := ⟨(r.val - 55) % 3, Nat.mod_lt _ (by decide)⟩
        have hr_eq : r = ⟨55 + t.val * 3 + j.val, by omega⟩ := Fin.ext (by simp [t, j]; omega)
        rw [hr_eq, (polytopic_massSpring_row_ctrl dispBound xBar uBar t j).2]
        have hj012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj012 with hj0 | hj1 | hj2
        · have hcb : massSpringControlBound j = 0.10 := by simp [massSpringControlBound, hj0]
          have hu : uBar (t, j) = uBar (t, 0) := congrArg (fun k ↦ uBar (t, k)) (Fin.ext hj0)
          rw [hcb, hu]; linarith [(abs_le.mp (hctrl t).1).1]
        · have hcb : massSpringControlBound j = 0.30 := by simp [massSpringControlBound, hj1]
          have hu : uBar (t, j) = uBar (t, 1) := congrArg (fun k ↦ uBar (t, k)) (Fin.ext hj1)
          rw [hcb, hu]; linarith [(abs_le.mp (hctrl t).2.1).1]
        · have hcb : massSpringControlBound j = 0.15 := by simp [massSpringControlBound, hj2]
          have hu : uBar (t, j) = uBar (t, 2) := congrArg (fun k ↦ uBar (t, k)) (Fin.ext hj2)
          rw [hcb, hu]; linarith [(abs_le.mp (hctrl t).2.2).1]

/-- For the four-mass spring model (`α = 0.1`, `αᵢ = 0.1 / 70`), any policy `θ` feasible for the
separated SOCP approximation guarantees joint chance-constraint satisfaction
`0.9 ≤ P(∀ t i, |dᵢ(t)| ≤ dispBound ∧ |u(t)| ≤ [0.10, 0.30, 0.15])`. -/
theorem massSpring_sep_chanceConstraint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (dispBound : ℝ) {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P)
    {θ : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3)}
    (hθ : θ ∈ polytopicSepFeasibleSet massSpringA massSpringB massSpringX0 massSpringTx
      massSpringTu (massSpringY dispBound) massSpringNoiseCov (fun _ : Fin 70 ↦ (0.1 : ℝ) / 70)) :
    (0.9 : ℝ) ≤ P.real {ω |
      (∀ (t : Fin 5) (i : Fin 4),
        |closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω) (t.succ, i.castAdd 4)| ≤
          dispBound) ∧
      (∀ t : Fin 5,
        |closedLoopControl θ (wBar ω) (t, 0)| ≤ 0.10 ∧
        |closedLoopControl θ (wBar ω) (t, 1)| ≤ 0.30 ∧
        |closedLoopControl θ (wBar ω) (t, 2)| ≤ 0.15)} := by
  have hcc := chanceConstraint_polytopic_of_sepSOCP massSpringA massSpringB massSpringX0
    massSpringTx massSpringTu (massSpringY dispBound) massSpringNoiseCov
    posDef_massSpringNoiseCov hw θ (α := (0.1 : ℝ))
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by simp; norm_num) hθ.2
  have hevent :
      {ω | ∀ r : Fin 70, polytopicConstraint massSpringTx massSpringTu (massSpringY dispBound)
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)) r ≤ 0} =
        {ω | (∀ (t : Fin 5) (i : Fin 4),
            |closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω)
              (t.succ, i.castAdd 4)| ≤ dispBound) ∧
          (∀ t : Fin 5,
            |closedLoopControl θ (wBar ω) (t, 0)| ≤ 0.10 ∧
            |closedLoopControl θ (wBar ω) (t, 1)| ≤ 0.30 ∧
            |closedLoopControl θ (wBar ω) (t, 2)| ≤ 0.15)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, closedLoopJoint_def]
    exact forall_polytopicConstraint_massSpring_le_zero_iff dispBound
      (closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω))
      (closedLoopControl θ (wBar ω))
  rw [← hevent]
  linarith

/-- Convexity of the expected quadratic cost over the four-mass spring separated-SOCP feasible
set (`αᵢ = 0.1 / 70 ≤ 1/2`), covering arbitrary `dispBound : ℝ` (including `dispBound = 10`). -/
theorem convexOn_massSpring_sep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (dispBound : ℝ) (wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8))
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    ConvexOn ℝ (polytopicSepFeasibleSet massSpringA massSpringB massSpringX0 massSpringTx
        massSpringTu (massSpringY dispBound) massSpringNoiseCov (fun _ : Fin 70 ↦ (0.1 : ℝ) / 70))
      (fun θ ↦ ∫ ω, ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
        (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
          (fun _ : Fin 5 ↦ massSpringR)).toEuclideanLin
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫ ∂P) := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  exact (convexOn_massSpringExpectedCost wBar hw).subset
    (fun _ hθ ↦ hθ.1)
    (convex_polytopicSepFeasibleSet massSpringA massSpringB massSpringX0 massSpringTx
      massSpringTu (massSpringY dispBound) massSpringNoiseCov (fun _ ↦ by norm_num))

/-- For the four-mass spring model (`α = 0.1`, `N * n = 40`), any policy `θ` feasible for the
confidence-ellipsoid SOCP approximation with radius `chiSqConfidenceRadius 40 0.1` guarantees
joint chance-constraint satisfaction
`0.9 ≤ P(∀ t i, |dᵢ(t)| ≤ dispBound ∧ |u(t)| ≤ [0.10, 0.30, 0.15])` (covering `dispBound = 10`
and `dispBound = 100`). -/
theorem massSpring_ellipsoid_chanceConstraint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (dispBound : ℝ) {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P)
    {θ : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3)}
    (hθ : θ ∈ polytopicSOCPFeasibleSet massSpringA massSpringB massSpringX0 massSpringTx
      massSpringTu (massSpringY dispBound) massSpringNoiseCov
      (fun _ : Fin 70 ↦ chiSqConfidenceRadius (5 * 8) 0.1)) :
    (0.9 : ℝ) ≤ P.real {ω |
      (∀ (t : Fin 5) (i : Fin 4),
        |closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω) (t.succ, i.castAdd 4)| ≤
          dispBound) ∧
      (∀ t : Fin 5,
        |closedLoopControl θ (wBar ω) (t, 0)| ≤ 0.10 ∧
        |closedLoopControl θ (wBar ω) (t, 1)| ≤ 0.30 ∧
        |closedLoopControl θ (wBar ω) (t, 2)| ≤ 0.15)} := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hcc := chanceConstraint_polytopic_of_noiseEllipsoidSOCP massSpringA massSpringB massSpringX0
    massSpringTx massSpringTu (massSpringY dispBound) massSpringNoiseCov
    posDef_massSpringNoiseCov hw θ (by norm_num) ⟨by norm_num, by norm_num⟩ hθ.2
  have hevent :
      {ω | ∀ r : Fin 70, polytopicConstraint massSpringTx massSpringTu (massSpringY dispBound)
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)) r ≤ 0} =
        {ω | (∀ (t : Fin 5) (i : Fin 4),
            |closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω)
              (t.succ, i.castAdd 4)| ≤ dispBound) ∧
          (∀ t : Fin 5,
            |closedLoopControl θ (wBar ω) (t, 0)| ≤ 0.10 ∧
            |closedLoopControl θ (wBar ω) (t, 1)| ≤ 0.30 ∧
            |closedLoopControl θ (wBar ω) (t, 2)| ≤ 0.15)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, closedLoopJoint_def]
    exact forall_polytopicConstraint_massSpring_le_zero_iff dispBound
      (closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω))
      (closedLoopControl θ (wBar ω))
  rw [← hevent]
  linarith

/-- Convexity of the expected quadratic cost over the four-mass spring confidence-ellipsoid SOCP
feasible set (`α = 0.1`, `N * n = 40`), covering `dispBound = 10` and `dispBound = 100`. -/
theorem convexOn_massSpring_ellipsoid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (dispBound : ℝ) (wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8))
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    ConvexOn ℝ (polytopicSOCPFeasibleSet massSpringA massSpringB massSpringX0 massSpringTx
        massSpringTu (massSpringY dispBound) massSpringNoiseCov
        (fun _ : Fin 70 ↦ chiSqConfidenceRadius (5 * 8) 0.1))
      (fun θ ↦ ∫ ω, ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
        (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
          (fun _ : Fin 5 ↦ massSpringR)).toEuclideanLin
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫ ∂P) := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  exact (convexOn_massSpringExpectedCost wBar hw).subset (fun _ hθ ↦ hθ.1)
    (convex_polytopicSOCPFeasibleSet massSpringA massSpringB massSpringX0 massSpringTx
      massSpringTu (massSpringY dispBound) massSpringNoiseCov
      (fun _ ↦ chiSqConfidenceRadius_nonneg (5 * 8) 0.1))

end PolytopicExample

/-! ### 4. Section 5.2: Ellipsoidal Energy-Budget Constraint -/

section EllipsoidalExample

/-- Stagewise ellipsoidal budget constant
$c = 1^2 + 1^2 + 1^2 + 1^2 + 0.1^2 + 0.15^2 + 0.3^2 = 4.1225$. -/
def massSpringEllipBudget : ℝ := 4.1225

/-- Definitional formula for `massSpringEllipBudget`. -/
theorem massSpringEllipBudget_def : massSpringEllipBudget = 4.1225 := rfl

/-- Exact sum-of-squares expansion of `massSpringEllipBudget`. -/
theorem massSpringEllipBudget_eq :
    massSpringEllipBudget = 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 0.1 ^ 2 + 0.15 ^ 2 + 0.3 ^ 2 := by
  rw [massSpringEllipBudget]; norm_num

/-- Block matrix $L_1 = \mathrm{diag}(I_4, 0_4)$ extracting mass displacements from `x(k)`. -/
def massSpringEllipL1 : Matrix (Fin 8) (Fin 8) ℝ := massSpringQ

/-- Definitional formula for `massSpringEllipL1`. -/
theorem massSpringEllipL1_def : massSpringEllipL1 = massSpringQ := rfl

/-- Normalized ellipsoidal shape matrix
$\Xi = \frac{1}{N c} \mathrm{diag}(0_8, L_1, \dots, L_1, I_{15})$ acting on `[\bar{x}; \bar{u}]`
(zero weight on $x(0)$ and $L_1$ on $x(1), \dots, x(5)$). -/
def massSpringEllipMat :
    Matrix ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3)) ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3)) ℝ :=
  (1 / (5 * massSpringEllipBudget)) •
    blockDiagQuadraticCost (fun t : Fin 6 ↦ if t.val = 0 then 0 else massSpringEllipL1)
      (fun _ : Fin 5 ↦ 1)

/-- Definitional formula for `massSpringEllipMat`. -/
theorem massSpringEllipMat_def :
    massSpringEllipMat =
      (1 / (5 * massSpringEllipBudget)) •
        blockDiagQuadraticCost (fun t : Fin 6 ↦ if t.val = 0 then 0 else massSpringEllipL1)
          (fun _ : Fin 5 ↦ 1) := rfl

/-- Positive semidefiniteness of `massSpringEllipMat`. -/
theorem posSemidef_massSpringEllipMat : massSpringEllipMat.PosSemidef := by
  have hQ : ∀ t : Fin 6, (if t.val = 0 then (0 : Matrix (Fin 8) (Fin 8) ℝ) else
      massSpringEllipL1).PosSemidef := fun t ↦ by
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact posSemidef_massSpringQ
  exact (posSemidef_blockDiagQuadraticCost hQ (fun _ ↦ Matrix.PosDef.one.posSemidef)).smul
    (by norm_num [massSpringEllipBudget])

/-- Four-mass spring ellipsoidal energy-budget constraint function
$\eta(\bar{x}, \bar{u}) = z^\top \Xi z - 1$. -/
def massSpringEllipConstraint
    (z : EuclideanSpace ℝ ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3))) : ℝ :=
  ⟪z, massSpringEllipMat.toEuclideanLin z⟫ - 1

/-- Definitional formula for `massSpringEllipConstraint`. -/
theorem massSpringEllipConstraint_def
    (z : EuclideanSpace ℝ ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3))) :
    massSpringEllipConstraint z = ⟪z, massSpringEllipMat.toEuclideanLin z⟫ - 1 := rfl

/-- Equivalence between `massSpringEllipConstraint (stackJoint xBar uBar) ≤ 0` and the horizon-5
energy budget inequality
$\sum_{k=1}^{5} \sum_{i=1}^{4} d_i(k)^2 + \|\bar{u}\|^2 \le 5 \cdot 4.1225$. -/
theorem massSpringEllipConstraint_le_zero_iff
    (xBar : EuclideanSpace ℝ (Fin 6 × Fin 8)) (uBar : EuclideanSpace ℝ (Fin 5 × Fin 3)) :
    massSpringEllipConstraint (stackJoint xBar uBar) ≤ 0 ↔
      (∑ k : Fin 5, ∑ i : Fin 4, xBar (k.succ, i.castAdd 4) ^ 2) + ‖uBar‖ ^ 2 ≤
        5 * massSpringEllipBudget := by
  let c : ℝ := 1 / (5 * massSpringEllipBudget)
  have hc_pos : 0 < c := by norm_num [c, massSpringEllipBudget]
  have hc_mul : c * (5 * massSpringEllipBudget) = 1 := by
    norm_num [c, massSpringEllipBudget]
  have hQ_quad (t : Fin 5) :
      ⟪blockSlice xBar t.succ, massSpringEllipL1.toEuclideanLin (blockSlice xBar t.succ)⟫ =
        ∑ i : Fin 4, xBar (t.succ, i.castAdd 4) ^ 2 := by
    rw [massSpringEllipL1, massSpringQ_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, ofLp_toLp,
      dotProduct, Matrix.mulVec_diagonal, blockSlice_apply]
    have hsplit (j : Fin 8) :
        (if j.val < 4 then (1 : ℝ) else 0) * xBar (t.succ, j) * xBar (t.succ, j) =
          if j.val < 4 then xBar (t.succ, j) ^ 2 else 0 := by
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Fin.sum_univ_add (a := 4) (b := 4)
      (f := fun j : Fin 8 ↦ if j.val < 4 then xBar (t.succ, j) ^ 2 else 0)]
    have h1 : (∑ i : Fin 4, if (i.castAdd 4 : Fin 8).val < 4 then
        xBar (t.succ, i.castAdd 4) ^ 2 else 0) =
        ∑ i : Fin 4, xBar (t.succ, i.castAdd 4) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [i.isLt]
    have h2 : (∑ i : Fin 4, if (i.natAdd 4 : Fin 8).val < 4 then
        xBar (t.succ, i.natAdd 4) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right (by simp)]
    rw [h1, h2, add_zero]
  have hR_quad :
      (∑ t : Fin 5, ⟪blockSlice uBar t,
        (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (blockSlice uBar t)⟫) = ‖uBar‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (blockSlice uBar t) =
        blockSlice uBar t := by
      ext j; simp [Matrix.toEuclideanLin]
    rw [h1, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp [blockSlice_apply]
  have hquad :
      ⟪stackJoint xBar uBar, massSpringEllipMat.toEuclideanLin (stackJoint xBar uBar)⟫ =
        c * ((∑ k : Fin 5, ∑ i : Fin 4, xBar (k.succ, i.castAdd 4) ^ 2) + ‖uBar‖ ^ 2) := by
    rw [massSpringEllipMat, Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply,
      real_inner_smul_right, quadForm_blockDiagQuadraticCost_eq]
    have hsucc :
        (∑ t : Fin 5,
            (⟪blockSlice xBar t.castSucc,
              (if t.castSucc.val = 0 then (0 : Matrix (Fin 8) (Fin 8) ℝ) else
                massSpringEllipL1).toEuclideanLin (blockSlice xBar t.castSucc)⟫ +
            ⟪blockSlice uBar t,
              (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (blockSlice uBar t)⟫)) +
          ⟪blockSlice xBar (Fin.last 5),
            (if (Fin.last 5 : Fin 6).val = 0 then (0 : Matrix (Fin 8) (Fin 8) ℝ) else
              massSpringEllipL1).toEuclideanLin (blockSlice xBar (Fin.last 5))⟫ =
        ((∑ t : Fin 5, ⟪blockSlice xBar t.succ,
            massSpringEllipL1.toEuclideanLin (blockSlice xBar t.succ)⟫) +
          ∑ t : Fin 5, ⟪blockSlice uBar t,
            (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (blockSlice uBar t)⟫) := by
      rw [Finset.sum_add_distrib, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceIte, map_zero, LinearMap.zero_apply,
        inner_zero_right, zero_add, Fin.val_succ, Nat.succ_ne_zero, Fin.val_last,
        OfNat.ofNat_ne_zero]
      have hshift :
          (∑ i : Fin 4, ⟪blockSlice xBar i.succ.castSucc,
              massSpringEllipL1.toEuclideanLin (blockSlice xBar i.succ.castSucc)⟫) +
            ⟪blockSlice xBar (Fin.last 5),
              massSpringEllipL1.toEuclideanLin (blockSlice xBar (Fin.last 5))⟫ =
          ∑ t : Fin 5, ⟪blockSlice xBar t.succ,
            massSpringEllipL1.toEuclideanLin (blockSlice xBar t.succ)⟫ := by
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hlast : (Fin.last 4).succ = Fin.last 5 := rfl
        rw [hlast]
        rfl
      linarith
    rw [hsucc]
    simp_rw [hQ_quad]
    rw [hR_quad]
  rw [massSpringEllipConstraint_def, hquad]
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- Global convexity of the ellipsoidal constraint `massSpringEllipConstraint` on the joint
state-input space. -/
theorem convexOn_massSpringEllipConstraint :
    ConvexOn ℝ Set.univ massSpringEllipConstraint := by
  have h1 := convexOn_univ_quadForm_of_posSemidef posSemidef_massSpringEllipMat
  exact h1.sub (concaveOn_const 1 convex_univ)

/-- Convexity of the expected ellipsoidal budget constraint
$\theta \mapsto \mathbb{E}[\eta(\bar{x}_\theta, \bar{u}_\theta)]$ on `causalPolicySubspace 5 3 8`
under Gaussian disturbance `wBar ~ N(0, massSpringNoiseCov)`. -/
theorem convexOn_expected_massSpringEllipConstraint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8))
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    ConvexOn ℝ (causalPolicySubspace 5 3 8 :
        Set (Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3)))
      (fun θ ↦ ∫ ω,
        massSpringEllipConstraint (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))
        ∂P) := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  refine convexOn_expectedCost_of_convex P massSpringA massSpringB massSpringX0 wBar
    convexOn_massSpringEllipConstraint fun θ _ ↦ ?_
  have hZ_memLp := memLp_two_closedLoopJoint_of_hasLaw θ hw
  have hZ_coord : ∀ idx, MemLp
      (fun ω ↦ (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)) idx) 2 P :=
    fun idx ↦ (EuclideanSpace.proj (𝕜 := ℝ) idx :
      EuclideanSpace ℝ ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3)) →L[ℝ] ℝ).comp_memLp' hZ_memLp
  have hMZ_coord : ∀ idx, MemLp
      (fun ω ↦ (massSpringEllipMat.toEuclideanLin
        (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))) idx) 2 P :=
    fun idx ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) idx :
        EuclideanSpace ℝ ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3)) →L[ℝ] ℝ).comp
        massSpringEllipMat.toEuclideanLin.toContinuousLinearMap)).comp_memLp' hZ_memLp
  have hq : Integrable (fun ω ↦
      ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
        massSpringEllipMat.toEuclideanLin
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫) P := by
    have hpt (ω : Ω) :
        ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
            massSpringEllipMat.toEuclideanLin
              (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫ =
          ∑ p : (Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3),
            (massSpringEllipMat.toEuclideanLin
              (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)) p) *
              (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω) p) := by
      simp [PiLp.inner_apply, RCLike.inner_apply]
    simp_rw [hpt]
    exact (integrable_finsetSum'
      (Finset.univ : Finset ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3)))
      fun p _ ↦ (hMZ_coord p).integrable_mul (hZ_coord p)).congr
      (ae_of_all P fun ω ↦ by simp only [Finset.sum_apply, Pi.mul_apply])
  exact hq.sub (integrable_const 1)

/-- Exact identification of `massSpringEllipConstraint z` with
`ellipsoidalConstraint massSpringEllipMat 0 z`. -/
theorem massSpringEllipConstraint_eq_ellipsoidalConstraint
    (z : EuclideanSpace ℝ ((Fin 6 × Fin 8) ⊕ (Fin 5 × Fin 3))) :
    massSpringEllipConstraint z = ellipsoidalConstraint massSpringEllipMat 0 z := by
  rw [massSpringEllipConstraint_def, ellipsoidalConstraint_def, sub_zero]

/-- For the four-mass spring model (`α = 0.1`, `N = 5`, `N * n = 40`), any policy `(θ, lam)` with
`0 ≤ lam` feasible for `ellipConstraintLMI massSpringA massSpringB massSpringX0 massSpringEllipMat 0
massSpringNoiseCov (chiSqConfidenceRadius (5 * 8) 0.1) θ lam` guarantees probabilistic satisfaction
`0.9 ≤ P(∑ k i dᵢ(k)^2 + ‖ū‖^2 ≤ 5 * 4.1225)`. -/
theorem massSpring_ellipsoidal_chanceConstraint_of_lmi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8)}
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P)
    {θ : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ × EuclideanSpace ℝ (Fin 5 × Fin 3)}
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hlmi : 0 ≤ ellipConstraintLMI massSpringA massSpringB massSpringX0 massSpringEllipMat 0
      massSpringNoiseCov (chiSqConfidenceRadius (5 * 8) 0.1) θ lam) :
    (0.9 : ℝ) ≤ P.real {ω |
      (∑ k : Fin 5, ∑ i : Fin 4,
        closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω)
          (k.succ, i.castAdd 4) ^ 2) +
        ‖closedLoopControl θ (wBar ω)‖ ^ 2 ≤ 5 * massSpringEllipBudget} := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hcc := chanceConstraint_ellipsoidal_of_lmi massSpringA massSpringB massSpringX0
    massSpringEllipMat 0 massSpringNoiseCov posDef_massSpringNoiseCov
    posSemidef_massSpringEllipMat hw θ ⟨by norm_num, by norm_num⟩ hlam hlmi
  have hevent :
      {ω | ellipsoidalConstraint massSpringEllipMat 0
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω)) ≤ 0} =
        {ω | (∑ k : Fin 5, ∑ i : Fin 4,
            closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω)
              (k.succ, i.castAdd 4) ^ 2) +
            ‖closedLoopControl θ (wBar ω)‖ ^ 2 ≤ 5 * massSpringEllipBudget} := by
    ext ω
    simp only [Set.mem_ofPred_eq, closedLoopJoint_def,
      ← massSpringEllipConstraint_eq_ellipsoidalConstraint]
    exact massSpringEllipConstraint_le_zero_iff
      (closedLoopState massSpringA massSpringB massSpringX0 θ (wBar ω))
      (closedLoopControl θ (wBar ω))
  rw [← hevent]
  linarith

/-- Convexity of the expected quadratic cost over the projected ellipsoidal LMI feasible set for
the four-mass spring model (`α = 0.1`, `N * n = 40`). -/
theorem convexOn_massSpring_ellipLMIFeasibleSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8))
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    ConvexOn ℝ {θ ∈ causalPolicySubspace 5 3 8 |
        ∃ lam > 0, 0 ≤ ellipConstraintLMI massSpringA massSpringB massSpringX0
          massSpringEllipMat 0 massSpringNoiseCov (chiSqConfidenceRadius (5 * 8) 0.1) θ lam}
      (fun θ ↦ ∫ ω, ⟪closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω),
        (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
          (fun _ : Fin 5 ↦ massSpringR)).toEuclideanLin
          (closedLoopJoint massSpringA massSpringB massSpringX0 θ (wBar ω))⟫ ∂P) := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  exact (convexOn_massSpringExpectedCost wBar hw).subset (fun _ hθ ↦ hθ.1)
    (convex_ellipLMIFeasibleSet massSpringA massSpringB massSpringX0 massSpringEllipMat 0
      massSpringNoiseCov (chiSqConfidenceRadius (5 * 8) 0.1))

/-- Convexity of the expected quadratic cost over the joint `(θ, lam)` ellipsoidal LMI feasible
set for the four-mass spring model (`α = 0.1`, `N * n = 40`). -/
theorem convexOn_massSpring_ellipLMIPairFeasibleSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (wBar : Ω → EuclideanSpace ℝ (Fin 5 × Fin 8))
    (hw : HasLaw wBar (multivariateGaussian 0 massSpringNoiseCov) P) :
    ConvexOn ℝ {p : (Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 8) ℝ ×
          EuclideanSpace ℝ (Fin 5 × Fin 3)) × ℝ |
        p.1 ∈ causalPolicySubspace 5 3 8 ∧ 0 < p.2 ∧
          0 ≤ ellipConstraintLMI massSpringA massSpringB massSpringX0 massSpringEllipMat 0
            massSpringNoiseCov (chiSqConfidenceRadius (5 * 8) 0.1) p.1 p.2}
      (fun p ↦ ∫ ω, ⟪closedLoopJoint massSpringA massSpringB massSpringX0 p.1 (wBar ω),
        (blockDiagQuadraticCost (fun _ : Fin 6 ↦ massSpringQ)
          (fun _ : Fin 5 ↦ massSpringR)).toEuclideanLin
          (closedLoopJoint massSpringA massSpringB massSpringX0 p.1 (wBar ω))⟫ ∂P) := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  exact ⟨convex_ellipLMIPairFeasibleSet massSpringA massSpringB massSpringX0 massSpringEllipMat 0
      massSpringNoiseCov (chiSqConfidenceRadius (5 * 8) 0.1),
    fun ⟨_, _⟩ ⟨hθ₁, _, _⟩ ⟨_, _⟩ ⟨hθ₂, _, _⟩ _ _ ha hb hab ↦
      (convexOn_massSpringExpectedCost wBar hw).2 hθ₁ hθ₂ ha hb hab⟩

end EllipsoidalExample

end Papers.arxiv_0905_3447
