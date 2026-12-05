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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Stochastic Model Predictive Control: System Model and Causal Policies

Formalization of Section 2, Example 1, Section 2.1, and Remark 2 of Eugenio Cinquemani, Mayank
Agarwal, Debasish Chatterjee, and
John Lygeros, *On convex problems in chance-constrained stochastic model predictive control*
(`arXiv:0905.3447v1`).

## Main declarations

- **Linear stochastic system and compact dynamics**: `Papers.arxiv_0905_3447.stateTrajectory`,
  `Papers.arxiv_0905_3447.stackStateInitMat`, `Papers.arxiv_0905_3447.stackControlMat`,
  `Papers.arxiv_0905_3447.stackNoiseMat`, `Papers.arxiv_0905_3447.blockSlice`,
  `Papers.arxiv_0905_3447.stackState`,
  `Papers.arxiv_0905_3447.stackState_eq_stateTrajectory`.
- **Quadratic costs and sequential ellipsoidal constraints**:
  `Papers.arxiv_0905_3447.stackJoint`,
  `Papers.arxiv_0905_3447.blockDiagQuadraticCost`,
  `Papers.arxiv_0905_3447.quadForm_blockDiagQuadraticCost_eq`,
  `Papers.arxiv_0905_3447.posDef_blockDiagQuadraticCost`,
  `Papers.arxiv_0905_3447.posSemidef_blockDiagQuadraticCost`,
  `Papers.arxiv_0905_3447.seqEllipsoidMatStage`,
  `Papers.arxiv_0905_3447.quadForm_seqEllipsoidMatStage_eq`,
  `Papers.arxiv_0905_3447.posSemidef_seqEllipsoidMatStage`,
  `Papers.arxiv_0905_3447.seqEllipsoidMatTerminal`,
  `Papers.arxiv_0905_3447.quadForm_seqEllipsoidMatTerminal_eq`,
  `Papers.arxiv_0905_3447.posSemidef_seqEllipsoidMatTerminal`,
  `Papers.arxiv_0905_3447.seqEllipsoidConstraintStage`,
  `Papers.arxiv_0905_3447.seqEllipsoidConstraintTerminal`.
- **Causal disturbance feedback and affine parametrizations**:
  `Papers.arxiv_0905_3447.reconstructNoise`,
  `Papers.arxiv_0905_3447.reconstructNoise_stateTrajectory`,
  `Papers.arxiv_0905_3447.IsStrictlyBlockLowerTriangular`,
  `Papers.arxiv_0905_3447.causalGainSubmodule`,
  `Papers.arxiv_0905_3447.causalPolicySubspace`,
  `Papers.arxiv_0905_3447.closedLoopControl`,
  `Papers.arxiv_0905_3447.closedLoopState`,
  `Papers.arxiv_0905_3447.closedLoopJoint`,
  `Papers.arxiv_0905_3447.closedLoopControlAffineParam`,
  `Papers.arxiv_0905_3447.closedLoopStateAffineParam`,
  `Papers.arxiv_0905_3447.closedLoopJointAffineParam`,
  `Papers.arxiv_0905_3447.closedLoopJointAffineNoise`,
  `Papers.arxiv_0905_3447.continuous_closedLoopJoint_noise`,
  `Papers.arxiv_0905_3447.measurable_closedLoopJoint_noise`.

## Source correspondence

Anchored to `ConvexSMPC.tex` (lines 223--449):
- Eq. (1): `stateTrajectory`.
- Eq. (2): `stackStateInitMat`, `stackControlMat`, `stackNoiseMat`,
  `stackState`, `stackState_eq_stateTrajectory`.
- Example 1 (`\label{thm:examples}`, Eq. (4) `\label{eq:quadratic}`):
  `blockDiagQuadraticCost`, `quadForm_blockDiagQuadraticCost_eq`,
  `posDef_blockDiagQuadraticCost`, `posSemidef_blockDiagQuadraticCost`,
  `seqEllipsoidMatStage`, `seqEllipsoidMatTerminal`, `seqEllipsoidConstraintStage`,
  `seqEllipsoidConstraintTerminal`.
- Section 2.1 (`\label{sec:if}`, Remark 2, Eqs. (5)--(9)): `reconstructNoise`,
  `IsStrictlyBlockLowerTriangular`, `causalGainSubmodule`, `causalPolicySubspace`,
  `closedLoopControl`, `closedLoopState`, `closedLoopJoint`, and affine parametrizations.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0905_3447

open Matrix Set WithLp
open scoped RealInnerProductSpace

/-! ### Helper lemmas for Euclidean inner products and block matrices -/

section Helpers

private lemma euclidean_real_inner_eq {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma euclidean_real_inner_toEuclideanLin_eq {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (x : EuclideanSpace ℝ ι) (M : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) :
    ⟪x, M.toEuclideanLin y⟫ = ∑ i, ∑ j, M i j * (x i * y j) := by
  rw [euclidean_real_inner_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, ofLp_toLp, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_eval {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    M.toEuclideanLin x i = ∑ j, M i j * x j := rfl

private lemma toEuclideanLin_mul_apply {ι κ ν : Type*}
    [Finite ι] [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (M : Matrix ι κ ℝ) (N : Matrix κ ν ℝ) (x : EuclideanSpace ℝ ν) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  have := Fintype.ofFinite ι
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma dotProduct_blockDiagonal_mulVec {o m : Type*} [Fintype o] [Fintype m] [DecidableEq o]
    (M : o → Matrix m m ℝ) (x : m × o → ℝ) :
    x ⬝ᵥ (Matrix.blockDiagonal M *ᵥ x) =
      ∑ k : o, (fun i ↦ x (i, k)) ⬝ᵥ (M k *ᵥ (fun i ↦ x (i, k))) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ k]
  simp

private lemma posSemidef_blockDiagonal_real {o m : Type*} [Finite o] [Finite m] [DecidableEq o]
    {M : o → Matrix m m ℝ} (hM : ∀ k, (M k).PosSemidef) :
    (Matrix.blockDiagonal M).PosSemidef := by
  have := Fintype.ofFinite o
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_blockDiagonal_iff.mpr fun k ↦ (hM k).isHermitian) fun x ↦ ?_
  rw [star_trivial]
  change 0 ≤ x ⬝ᵥ (Matrix.blockDiagonal M *ᵥ x)
  rw [dotProduct_blockDiagonal_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ by
    simpa [star_trivial] using (hM k).dotProduct_mulVec_nonneg (fun i ↦ x (i, k))

private lemma posDef_blockDiagonal_real {o m : Type*} [Finite o] [Finite m] [DecidableEq o]
    {M : o → Matrix m m ℝ} (hM : ∀ k, (M k).PosDef) :
    (Matrix.blockDiagonal M).PosDef := by
  have := Fintype.ofFinite o
  have := Fintype.ofFinite m
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_blockDiagonal_iff.mpr fun k ↦ (hM k).isHermitian) fun x hx ↦ ?_
  obtain ⟨⟨i₀, k₀⟩, hik⟩ := Function.ne_iff.mp hx
  have hxk₀ : (fun i ↦ x (i, k₀)) ≠ 0 := fun h0 ↦ hik (congrFun h0 i₀)
  rw [star_trivial]
  change 0 < x ⬝ᵥ (Matrix.blockDiagonal M *ᵥ x)
  rw [dotProduct_blockDiagonal_mulVec]
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · simpa [star_trivial] using (hM k).posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (i, k))
  · simpa [star_trivial] using (hM k₀).dotProduct_mulVec_pos hxk₀

private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian) fun x ↦ ?_
  rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simpa [star_trivial] using hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  simpa [Matrix.zero_mulVec, Function.comp_def] using add_nonneg h1 h2

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian) fun x hx ↦ ?_
  rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simpa [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  by_cases hl : x ∘ Sum.inl = 0
  · have hr : x ∘ Sum.inr ≠ 0 := fun hr0 ↦ hx <| by
      ext (i | j)
      · exact congrFun hl i
      · exact congrFun hr0 j
    have h2pos : 0 < (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simpa [star_trivial] using hD.dotProduct_mulVec_pos hr
    exact add_pos_of_nonneg_of_pos h1 h2pos
  · have h1pos : 0 < (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos hl
    exact add_pos_of_pos_of_nonneg h1pos h2

/-- Block lower-triangular input convolution matrix for state matrix `A` and input matrix `M`. -/
def stackInputMat {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × Fin n) (Fin N × Fin p) ℝ :=
  Matrix.of fun (t, i) (k, j) ↦
    if k.val < t.val then (A ^ (t.val - 1 - k.val) * M) i j else 0

private lemma stackInputMat_succ {n p N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (vBar : EuclideanSpace ℝ (Fin N × Fin p))
    (t : Fin N) (i : Fin n) :
    (stackInputMat A M N).toEuclideanLin vBar (t.succ, i) =
      (∑ r : Fin n, A i r * (stackInputMat A M N).toEuclideanLin vBar (t.castSucc, r)) +
        ∑ j : Fin p, M i j * vBar (t, j) := by
  simp only [toEuclideanLin_eval, stackInputMat, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc,
    Fintype.sum_prod_type]
  have hsplit (k : Fin N) :
      (∑ j : Fin p,
          (if k.val < t.val + 1 then (A ^ (t.val + 1 - 1 - k.val) * M) i j else 0) *
            vBar (k, j)) =
        (if k = t then ∑ j : Fin p, M i j * vBar (t, j) else 0) +
          (∑ r : Fin n, A i r * ∑ j : Fin p,
            (if k.val < t.val then (A ^ (t.val - 1 - k.val) * M) r j else 0) * vBar (k, j)) := by
    by_cases hkt : k = t
    · subst hkt
      simp
    · rw [ite_eq_right hkt, zero_add]
      have hne : k.val ≠ t.val := fun h ↦ hkt (Fin.ext h)
      have hstep (j : Fin p) :
          (if k.val < t.val + 1 then (A ^ (t.val + 1 - 1 - k.val) * M) i j else 0) =
            ∑ r : Fin n, A i r *
              if k.val < t.val then (A ^ (t.val - 1 - k.val) * M) r j else 0 := by
        by_cases hlt : k.val < t.val
        · have hlt1 : k.val < t.val + 1 := Nat.lt_succ_of_lt hlt
          have hexp : t.val + 1 - 1 - k.val = (t.val - 1 - k.val) + 1 := by omega
          simp only [hlt1, ↓reduceIte, hlt, hexp, pow_succ', Matrix.mul_assoc]
          rw [Matrix.mul_apply]
        · have hnot : ¬ k.val < t.val + 1 := by omega
          simp [hlt, hnot]
      simp_rw [hstep, Finset.sum_mul, mul_assoc, Finset.mul_sum]
      exact Finset.sum_comm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t, ite_eq_left (Finset.mem_univ t),
    Finset.sum_comm, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]

end Helpers

/-! ### Section 2: Linear stochastic dynamics and compact stacked model -/

section Dynamics

/-- State trajectory `x : ℕ → EuclideanSpace ℝ (Fin n)` generated recursively by
`x(0) = x₀` and `x(t + 1) = A x(t) + B u(t) + w(t)`. -/
def stateTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 =>
    A.toEuclideanLin (stateTrajectory A B x₀ u w t) + B.toEuclideanLin (u t) + w t

/-- Definitional `Nat.rec` characterization of `stateTrajectory`. -/
theorem stateTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    stateTrajectory A B x₀ u w =
      Nat.rec x₀ (fun t xt ↦ A.toEuclideanLin xt + B.toEuclideanLin (u t) + w t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [stateTrajectory, ih]

/-- Initial condition `x(0) = x₀` for `stateTrajectory`. -/
@[simp, grind =]
lemma stateTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    stateTrajectory A B x₀ u w 0 = x₀ := rfl

/-- One-step linear state transition for `stateTrajectory`. -/
@[simp, grind =]
lemma stateTrajectory_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    stateTrajectory A B x₀ u w (t + 1) =
      A.toEuclideanLin (stateTrajectory A B x₀ u w t) + B.toEuclideanLin (u t) + w t := rfl

/-- Finite-horizon uniqueness of trajectories satisfying the linear state recurrence. -/
theorem eq_stateTrajectory_of_recurrence {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (hx₀ : x 0 = x₀)
    (hstep : ∀ t < N, x (t + 1) = A.toEuclideanLin (x t) + B.toEuclideanLin (u t) + w t) :
    ∀ t ≤ N, x t = stateTrajectory A B x₀ u w t := by
  intro t ht
  induction t with
  | zero => exact hx₀
  | succ t ih => rw [hstep t ht, ih (Nat.le_of_succ_le ht), stateTrajectory_succ]

/-- Block matrix $\bar{A} = [I_n; A; \dots; A^N]$ mapping initial state `x₀` to stacked states. -/
def stackStateInitMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × Fin n) (Fin n) ℝ :=
  Matrix.of fun (t, i) j ↦ (A ^ t.val) i j

/-- Definitional formula for `stackStateInitMat`. -/
theorem stackStateInitMat_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    stackStateInitMat A N = Matrix.of fun (t, i) j ↦ (A ^ t.val) i j := rfl

/-- Entry evaluation of `stackStateInitMat`. -/
@[simp, grind =]
lemma stackStateInitMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
    (t : Fin (N + 1)) (i j : Fin n) :
    stackStateInitMat A N (t, i) j = (A ^ t.val) i j := rfl

/-- Block matrix $\bar{B}$ mapping stacked controls $\bar{u}$ to stacked states: block $(t, k)$
is $A^{t - 1 - k} B$ for $k < t$ and $0$ for $t \le k$. -/
def stackControlMat {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × Fin n) (Fin N × Fin m) ℝ :=
  stackInputMat A B N

/-- Definitional formula for `stackControlMat`. -/
theorem stackControlMat_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    stackControlMat A B N =
      Matrix.of fun (t, i) (k, j) ↦
        if k.val < t.val then (A ^ (t.val - 1 - k.val) * B) i j else 0 := rfl

/-- Entry evaluation of `stackControlMat`. -/
@[simp, grind =]
lemma stackControlMat_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (t : Fin (N + 1)) (i : Fin n)
    (k : Fin N) (j : Fin m) :
    stackControlMat A B N (t, i) (k, j) =
      if k.val < t.val then (A ^ (t.val - 1 - k.val) * B) i j else 0 := rfl

/-- Block matrix $\bar{D}$ mapping stacked noise $\bar{w}$ to stacked states: block $(t, k)$ is
$A^{t - 1 - k}$ for $k < t$ and $0$ for $t \le k$. -/
def stackNoiseMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × Fin n) (Fin N × Fin n) ℝ :=
  stackInputMat A 1 N

/-- Definitional formula for `stackNoiseMat`. -/
theorem stackNoiseMat_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    stackNoiseMat A N =
      Matrix.of fun (t, i) (k, j) ↦
        if k.val < t.val then (A ^ (t.val - 1 - k.val)) i j else 0 := by
  ext ⟨t, i⟩ ⟨k, j⟩
  simp [stackNoiseMat, stackInputMat]

/-- Entry evaluation of `stackNoiseMat`. -/
@[simp, grind =]
lemma stackNoiseMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
    (t : Fin (N + 1)) (i : Fin n) (k : Fin N) (j : Fin n) :
    stackNoiseMat A N (t, i) (k, j) =
      if k.val < t.val then (A ^ (t.val - 1 - k.val)) i j else 0 := by
  simp [stackNoiseMat, stackInputMat]

/-- Extract the `t`-th stage slice `EuclideanSpace ℝ (Fin d)` from a stacked vector in
`EuclideanSpace ℝ (Fin K × Fin d)`. -/
def blockSlice {K d : ℕ} (v : EuclideanSpace ℝ (Fin K × Fin d)) (t : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ v (t, i)

/-- Definitional formula for `blockSlice`. -/
theorem blockSlice_def {K d : ℕ} (v : EuclideanSpace ℝ (Fin K × Fin d)) (t : Fin K) :
    blockSlice v t = WithLp.toLp 2 fun i ↦ v (t, i) := rfl

/-- Coordinate evaluation of `blockSlice`. -/
@[simp, grind =]
lemma blockSlice_apply {K d : ℕ} (v : EuclideanSpace ℝ (Fin K × Fin d)) (t : Fin K) (i : Fin d) :
    blockSlice v t i = v (t, i) := rfl

/-- Compact stacked state vector $\bar{x} = \bar{A} x_0 + \bar{B} \bar{u} + \bar{D} \bar{w}$. -/
def stackState {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    EuclideanSpace ℝ (Fin (N + 1) × Fin n) :=
  (stackStateInitMat A N).toEuclideanLin x₀ +
    (stackControlMat A B N).toEuclideanLin uBar +
    (stackNoiseMat A N).toEuclideanLin wBar

/-- Definitional formula for `stackState`. -/
theorem stackState_def {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    stackState A B x₀ uBar wBar =
      (stackStateInitMat A N).toEuclideanLin x₀ +
        (stackControlMat A B N).toEuclideanLin uBar +
        (stackNoiseMat A N).toEuclideanLin wBar := rfl

/-- Coordinate formula for `stackState`. -/
@[simp, grind =]
lemma stackState_apply {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) (t : Fin (N + 1)) (i : Fin n) :
    stackState A B x₀ uBar wBar (t, i) =
      ((stackStateInitMat A N).toEuclideanLin x₀) (t, i) +
        ((stackControlMat A B N).toEuclideanLin uBar) (t, i) +
        ((stackNoiseMat A N).toEuclideanLin wBar) (t, i) := rfl

/-- Equivalence between `stateTrajectory` and the compact stacked vector `stackState` at every
time `t : Fin (N + 1)`. -/
theorem stackState_eq_stateTrajectory {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n))
    (hu : ∀ k : Fin N, blockSlice uBar k = u k.val)
    (hw : ∀ k : Fin N, blockSlice wBar k = w k.val) (t : Fin (N + 1)) :
    blockSlice (stackState A B x₀ uBar wBar) t = stateTrajectory A B x₀ u w t.val := by
  induction t using Fin.induction with
  | zero =>
    ext i
    simp [blockSlice_apply, stackState_apply, toEuclideanLin_eval, stackStateInitMat_apply,
      stackControlMat_apply, stackNoiseMat_apply, Matrix.one_apply, Fintype.sum_prod_type]
  | succ t ih =>
    ext i
    have hA_term :
        ((stackStateInitMat A N).toEuclideanLin x₀) (t.succ, i) =
          ∑ r : Fin n, A i r * ((stackStateInitMat A N).toEuclideanLin x₀) (t.castSucc, r) := by
      simp only [toEuclideanLin_eval, stackStateInitMat_apply, Fin.val_succ, Fin.val_castSucc,
        pow_succ', Matrix.mul_apply, Finset.sum_mul, mul_assoc, Finset.mul_sum]
      exact Finset.sum_comm
    have hB_term :
        ((stackControlMat A B N).toEuclideanLin uBar) (t.succ, i) =
          (∑ r : Fin n, A i r * ((stackControlMat A B N).toEuclideanLin uBar) (t.castSucc, r)) +
            ∑ j : Fin m, B i j * uBar (t, j) :=
      stackInputMat_succ A B uBar t i
    have hD_term :
        ((stackNoiseMat A N).toEuclideanLin wBar) (t.succ, i) =
          (∑ r : Fin n, A i r * ((stackNoiseMat A N).toEuclideanLin wBar) (t.castSucc, r)) +
            wBar (t, i) := by
      simpa [stackNoiseMat, Matrix.one_apply] using stackInputMat_succ A 1 wBar t i
    have hsum_ih (r : Fin n) :
        ((stackStateInitMat A N).toEuclideanLin x₀) (t.castSucc, r) +
          ((stackControlMat A B N).toEuclideanLin uBar) (t.castSucc, r) +
          ((stackNoiseMat A N).toEuclideanLin wBar) (t.castSucc, r) =
          stateTrajectory A B x₀ u w t.val r := by
      simpa [blockSlice_apply, stackState_apply, Fin.val_castSucc] using
        congrFun (congrArg WithLp.ofLp ih) r
    have hu_coord (j : Fin m) : uBar (t, j) = u t.val j :=
      congrFun (congrArg WithLp.ofLp (hu t)) j
    have hw_coord : wBar (t, i) = w t.val i :=
      congrFun (congrArg WithLp.ofLp (hw t)) i
    have hA_sum :
        (∑ r : Fin n, A i r * ((stackStateInitMat A N).toEuclideanLin x₀) (t.castSucc, r)) +
          (∑ r : Fin n, A i r * ((stackControlMat A B N).toEuclideanLin uBar) (t.castSucc, r)) +
          (∑ r : Fin n, A i r * ((stackNoiseMat A N).toEuclideanLin wBar) (t.castSucc, r)) =
          (A.toEuclideanLin (stateTrajectory A B x₀ u w t.val)) i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, toEuclideanLin_eval]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_add, ← mul_add, hsum_ih r]
    change stackState A B x₀ uBar wBar (t.succ, i) = stateTrajectory A B x₀ u w (t.val + 1) i
    rw [stackState_apply, stateTrajectory_succ, PiLp.add_apply, PiLp.add_apply, hA_term, hB_term,
      hD_term]
    simp_rw [hu_coord, hw_coord]
    rw [← toEuclideanLin_eval B (u t.val) i]
    linarith [hA_sum]

end Dynamics

/-! ### Example 1: Quadratic objective and sequential ellipsoidal constraints -/

section Examples

/-- Joint stacked vector $[\bar{x}; \bar{u}] \in \mathbb{R}^{(N+1)n + Nm}$ in
`EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))`. -/
def stackJoint {n m N : ℕ} (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) :=
  WithLp.toLp 2 (Sum.elim xBar.ofLp uBar.ofLp)

/-- Definitional formula for `stackJoint`. -/
theorem stackJoint_def {n m N : ℕ} (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    stackJoint xBar uBar = WithLp.toLp 2 (Sum.elim xBar.ofLp uBar.ofLp) := rfl

/-- Left-block coordinate evaluation of `stackJoint`. -/
@[simp, grind =]
lemma stackJoint_inl {n m N : ℕ} (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (p : Fin (N + 1) × Fin n) :
    stackJoint xBar uBar (Sum.inl p) = xBar p := rfl

/-- Right-block coordinate evaluation of `stackJoint`. -/
@[simp, grind =]
lemma stackJoint_inr {n m N : ℕ} (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (q : Fin N × Fin m) :
    stackJoint xBar uBar (Sum.inr q) = uBar q := rfl

/-- Block-diagonal quadratic cost matrix
$M = \mathrm{diag}(Q(0), \dots, Q(N), R(0), \dots, R(N-1))$ on `[x̄; ū]`. -/
def blockDiagQuadraticCost {n m N : ℕ}
    (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin m) (Fin m) ℝ) :
    Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
      ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.fromBlocks
    ((Matrix.blockDiagonal Q).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) 0 0
    ((Matrix.blockDiagonal R).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _))

/-- Definitional block-matrix form of `blockDiagQuadraticCost`. -/
theorem blockDiagQuadraticCost_def {n m N : ℕ}
    (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin m) (Fin m) ℝ) :
    blockDiagQuadraticCost Q R =
      Matrix.fromBlocks
        ((Matrix.blockDiagonal Q).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) 0 0
        ((Matrix.blockDiagonal R).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := rfl

private lemma sum_blockDiag_reindex {K d : ℕ}
    (M : Fin K → Matrix (Fin d) (Fin d) ℝ) (vBar : EuclideanSpace ℝ (Fin K × Fin d)) :
    (∑ p : Fin K × Fin d, ∑ q : Fin K × Fin d,
        ((Matrix.blockDiagonal M).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) p q *
          (vBar p * vBar q)) =
      ∑ t : Fin K, ⟪blockSlice vBar t, (M t).toEuclideanLin (blockSlice vBar t)⟫ := by
  simp_rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Fintype.sum_prod_type, Prod.swap_prod_mk, Matrix.blockDiagonal_apply,
    euclidean_real_inner_toEuclideanLin_eq, blockSlice_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit :
      (∑ t' : Fin K, ∑ j : Fin d,
          (if t = t' then M t i j else 0) * (vBar (t, i) * vBar (t', j))) =
        ∑ t' : Fin K, if t' = t then
          ∑ j : Fin d, M t i j * (vBar (t, i) * vBar (t, j)) else 0 := by
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    by_cases htt' : t' = t
    · subst htt'; simp
    · simp [htt', ne_comm.mp htt']
  rw [hsplit]
  simp

/-- Equivalence between the stacked quadratic form `⟪z, M z⟫` and the finite-horizon stage sum
$\sum_{t=0}^{N-1} (x(t)^\top Q(t) x(t) + u(t)^\top R(t) u(t)) + x(N)^\top Q(N) x(N)$. -/
theorem quadForm_blockDiagQuadraticCost_eq {n m N : ℕ}
    (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    ⟪stackJoint xBar uBar, (blockDiagQuadraticCost Q R).toEuclideanLin (stackJoint xBar uBar)⟫ =
      (∑ t : Fin N,
        (⟪blockSlice xBar t.castSucc, (Q t.castSucc).toEuclideanLin (blockSlice xBar t.castSucc)⟫ +
          ⟪blockSlice uBar t, (R t).toEuclideanLin (blockSlice uBar t)⟫)) +
        ⟪blockSlice xBar (Fin.last N),
          (Q (Fin.last N)).toEuclideanLin (blockSlice xBar (Fin.last N))⟫ := by
  rw [euclidean_real_inner_toEuclideanLin_eq, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, blockDiagQuadraticCost, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    stackJoint_inl, stackJoint_inr]
  rw [sum_blockDiag_reindex Q xBar, sum_blockDiag_reindex R uBar, Fin.sum_univ_castSucc,
    Finset.sum_add_distrib]
  ring

/-- `blockDiagQuadraticCost Q R` is positive definite whenever every `Q t` and `R t` is positive
definite. -/
theorem posDef_blockDiagQuadraticCost {n m N : ℕ}
    {Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ t, (Q t).PosDef) (hR : ∀ t, (R t).PosDef) :
    (blockDiagQuadraticCost Q R).PosDef := by
  refine posDef_fromBlocks_diag ?_ ?_
  · exact (posDef_blockDiagonal_real hQ).submatrix (Equiv.prodComm _ _).symm.injective
  · exact (posDef_blockDiagonal_real hR).submatrix (Equiv.prodComm _ _).symm.injective

/-- `blockDiagQuadraticCost Q R` is positive semidefinite whenever every `Q t` and `R t` is
positive semidefinite. -/
theorem posSemidef_blockDiagQuadraticCost {n m N : ℕ}
    {Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef) :
    (blockDiagQuadraticCost Q R).PosSemidef := by
  refine posSemidef_fromBlocks_diag ?_ ?_
  · exact (posSemidef_blockDiagonal_real hQ).submatrix _
  · exact (posSemidef_blockDiagonal_real hR).submatrix _

/-- Stage selection matrix extracting `[x(t); u(t)]` from stacked `[x̄; ū]`. -/
def stageSelectMat (n m N : ℕ) (t : Fin N) :
    Matrix (Fin n ⊕ Fin m) ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl (t', i') => if t' = t.castSucc ∧ i' = i then 1 else 0
    | Sum.inr j, Sum.inr (t', j') => if t' = t ∧ j' = j then 1 else 0
    | _, _ => 0

private lemma stageSelectMat_toEuclideanLin {n m N : ℕ} (t : Fin N)
    (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    (stageSelectMat n m N t).toEuclideanLin (stackJoint xBar uBar) =
      WithLp.toLp 2 (Sum.elim (blockSlice xBar t.castSucc).ofLp (blockSlice uBar t).ofLp) := by
  ext (i | j)
  · simp [toEuclideanLin_eval, stageSelectMat, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and]
  · simp [toEuclideanLin_eval, stageSelectMat, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and]

/-- Stagewise ellipsoidal constraint matrix $\Xi_t$ embedding
$S \in \mathbb{R}^{(n+m)\times (n+m)}$ into the joint space of $(\bar{x}, \bar{u})$ at stage
`t`. -/
def seqEllipsoidMatStage {n m N : ℕ} (t : Fin N)
    (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
      ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ :=
  (stageSelectMat n m N t)ᵀ * S * stageSelectMat n m N t

/-- Definitional formula for `seqEllipsoidMatStage`. -/
theorem seqEllipsoidMatStage_def {n m N : ℕ} (t : Fin N)
    (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    seqEllipsoidMatStage t S = (stageSelectMat n m N t)ᵀ * S * stageSelectMat n m N t := rfl

/-- Quadratic form of `seqEllipsoidMatStage t S` on `(x̄, ū)` equals the stagewise quadratic form
$[x(t)^\top\; u(t)^\top] S [x(t); u(t)]$. -/
theorem quadForm_seqEllipsoidMatStage_eq {n m N : ℕ} (t : Fin N)
    (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    ⟪stackJoint xBar uBar, (seqEllipsoidMatStage t S).toEuclideanLin (stackJoint xBar uBar)⟫ =
      ⟪WithLp.toLp 2 (Sum.elim (blockSlice xBar t.castSucc).ofLp (blockSlice uBar t).ofLp),
        S.toEuclideanLin
          (WithLp.toLp 2
            (Sum.elim (blockSlice xBar t.castSucc).ofLp (blockSlice uBar t).ofLp))⟫ := by
  let P := stageSelectMat n m N t
  have h1 : (seqEllipsoidMatStage t S).toEuclideanLin (stackJoint xBar uBar) =
      Pᵀ.toEuclideanLin (S.toEuclideanLin (P.toEuclideanLin (stackJoint xBar uBar))) := by
    rw [seqEllipsoidMatStage, Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [h1, hadj, LinearMap.adjoint_inner_right, stageSelectMat_toEuclideanLin]

/-- Positive semidefiniteness of `S` is preserved by `seqEllipsoidMatStage t`. -/
theorem posSemidef_seqEllipsoidMatStage {n m N : ℕ} (t : Fin N)
    {S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} (hS : S.PosSemidef) :
    (seqEllipsoidMatStage t S).PosSemidef := by
  rw [seqEllipsoidMatStage_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same (stageSelectMat n m N t)

/-- Terminal selection matrix extracting `x(N)` from stacked `[x̄; ū]`. -/
def terminalSelectMat (n m N : ℕ) :
    Matrix (Fin n) ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.of fun i c ↦
    match c with
    | Sum.inl (t', i') => if t' = Fin.last N ∧ i' = i then 1 else 0
    | Sum.inr _ => 0

private lemma terminalSelectMat_toEuclideanLin {n m N : ℕ}
    (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    (terminalSelectMat n m N).toEuclideanLin (stackJoint xBar uBar) =
      blockSlice xBar (Fin.last N) := by
  ext i
  simp [toEuclideanLin_eval, terminalSelectMat, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ite_and]

/-- Terminal ellipsoidal constraint matrix $\Xi_N$ embedding $S \in \mathbb{R}^{n \times n}$ into
the joint space of $(\bar{x}, \bar{u})$. -/
def seqEllipsoidMatTerminal {n m N : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
      ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ :=
  (terminalSelectMat n m N)ᵀ * S * terminalSelectMat n m N

/-- Definitional formula for `seqEllipsoidMatTerminal`. -/
theorem seqEllipsoidMatTerminal_def {n m N : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    seqEllipsoidMatTerminal (m := m) (N := N) S =
      (terminalSelectMat n m N)ᵀ * S * terminalSelectMat n m N := rfl

/-- Quadratic form of `seqEllipsoidMatTerminal S` on `(x̄, ū)` equals $x(N)^\top S x(N)$. -/
theorem quadForm_seqEllipsoidMatTerminal_eq {n m N : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    ⟪stackJoint xBar uBar,
        (seqEllipsoidMatTerminal (m := m) (N := N) S).toEuclideanLin (stackJoint xBar uBar)⟫ =
      ⟪blockSlice xBar (Fin.last N), S.toEuclideanLin (blockSlice xBar (Fin.last N))⟫ := by
  let P := terminalSelectMat n m N
  have h1 : (seqEllipsoidMatTerminal (m := m) (N := N) S).toEuclideanLin (stackJoint xBar uBar) =
      Pᵀ.toEuclideanLin (S.toEuclideanLin (P.toEuclideanLin (stackJoint xBar uBar))) := by
    rw [seqEllipsoidMatTerminal, Matrix.mul_assoc, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [h1, hadj, LinearMap.adjoint_inner_right, terminalSelectMat_toEuclideanLin]

/-- Positive semidefiniteness of `S` is preserved by `seqEllipsoidMatTerminal`. -/
theorem posSemidef_seqEllipsoidMatTerminal {n m N : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (seqEllipsoidMatTerminal (m := m) (N := N) S).PosSemidef := by
  rw [seqEllipsoidMatTerminal_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same (terminalSelectMat n m N)

/-- Stagewise ellipsoidal constraint function $\eta_t(\bar{x}, \bar{u}) = z^\top \Xi_t z - 1$ for
stage `t : Fin N`. -/
def seqEllipsoidConstraintStage {n m N : ℕ} (t : Fin N)
    (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) : ℝ :=
  ⟪z, (seqEllipsoidMatStage t S).toEuclideanLin z⟫ - 1

/-- Definitional formula for `seqEllipsoidConstraintStage`. -/
theorem seqEllipsoidConstraintStage_def {n m N : ℕ} (t : Fin N)
    (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) :
    seqEllipsoidConstraintStage t S z =
      ⟪z, (seqEllipsoidMatStage t S).toEuclideanLin z⟫ - 1 := rfl

/-- Terminal ellipsoidal constraint function $\eta_N(\bar{x}, \bar{u}) = z^\top \Xi_N z - 1$. -/
def seqEllipsoidConstraintTerminal {n m N : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) : ℝ :=
  ⟪z, (seqEllipsoidMatTerminal (m := m) (N := N) S).toEuclideanLin z⟫ - 1

/-- Definitional formula for `seqEllipsoidConstraintTerminal`. -/
theorem seqEllipsoidConstraintTerminal_def {n m N : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) :
    seqEllipsoidConstraintTerminal (m := m) (N := N) S z =
      ⟪z, (seqEllipsoidMatTerminal (m := m) (N := N) S).toEuclideanLin z⟫ - 1 := rfl

end Examples

/-! ### Section 2.1: Noise reconstruction, causal policies, and Remark 2 affine maps -/

section InternalFeedback

/-- Reconstructed noise sequence $w(t) = x(t+1) - A x(t) - B u(t)$. -/
def reconstructNoise {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  x (t + 1) - A.toEuclideanLin (x t) - B.toEuclideanLin (u t)

/-- Definitional formula for `reconstructNoise`. -/
theorem reconstructNoise_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    reconstructNoise A B x u t =
      x (t + 1) - A.toEuclideanLin (x t) - B.toEuclideanLin (u t) := rfl

/-- Exact noise recovery along a trajectory generated by `stateTrajectory`. -/
@[simp, grind =]
theorem reconstructNoise_stateTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    reconstructNoise A B (stateTrajectory A B x₀ u w) u t = w t := by
  rw [reconstructNoise_def, stateTrajectory_succ]
  abel

/-- Conversely, a trajectory starting at `x₀` is reproduced by `stateTrajectory` driven by
`reconstructNoise A B x u`. -/
theorem stateTrajectory_reconstructNoise {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    stateTrajectory A B (x 0) u (reconstructNoise A B x u) t = x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stateTrajectory_succ, ih, reconstructNoise_def]
    abel

/-- Strict block lower-triangularity condition enforcing causality of a disturbance-feedback
gain matrix $\bar{G}$. -/
def IsStrictlyBlockLowerTriangular {N m n : ℕ}
    (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) : Prop :=
  ∀ t i : Fin N, t.val ≤ i.val → ∀ j₁ j₂, G (t, j₁) (i, j₂) = 0

/-- Definitional formula for `IsStrictlyBlockLowerTriangular`. -/
theorem isStrictlyBlockLowerTriangular_def {N m n : ℕ}
    (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    IsStrictlyBlockLowerTriangular G =
      ∀ t i : Fin N, t.val ≤ i.val → ∀ j₁ j₂, G (t, j₁) (i, j₂) = 0 := rfl

/-- Linear subspace of strictly block lower-triangular disturbance-feedback gains $\bar{G}$. -/
def causalGainSubmodule (N m n : ℕ) :
    Submodule ℝ (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) where
  carrier := {G | IsStrictlyBlockLowerTriangular G}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' h₁ h₂ t i hti j₁ j₂ := by simp [h₁ t i hti j₁ j₂, h₂ t i hti j₁ j₂]
  smul_mem' c _ h t i hti j₁ j₂ := by simp [h t i hti j₁ j₂]

/-- Membership characterization of `causalGainSubmodule`. -/
@[simp, grind =]
theorem mem_causalGainSubmodule {N m n : ℕ}
    {G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ} :
    G ∈ causalGainSubmodule N m n ↔ IsStrictlyBlockLowerTriangular G := Iff.rfl

/-- Linear parameter subspace $\Theta$ of causal affine disturbance-feedback policies
$\theta = (\bar{G}, \bar{d})$. -/
def causalPolicySubspace (N m n : ℕ) :
    Submodule ℝ
      (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :=
  (causalGainSubmodule N m n).prod ⊤

/-- Membership characterization of `causalPolicySubspace`. -/
@[simp, grind =]
theorem mem_causalPolicySubspace {N m n : ℕ}
    {θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)} :
    θ ∈ causalPolicySubspace N m n ↔ IsStrictlyBlockLowerTriangular θ.1 := by
  simp [causalPolicySubspace]

/-- Convexity of the causal policy subspace `causalPolicySubspace N m n`. -/
theorem convex_causalPolicySubspace (N m n : ℕ) :
    Convex ℝ (causalPolicySubspace N m n :
      Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))) :=
  (causalPolicySubspace N m n).convex

/-- Closed-loop control vector $\bar{u}_\theta = \bar{G} \bar{w} + \bar{d}$. -/
def closedLoopControl {N m n : ℕ}
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    EuclideanSpace ℝ (Fin N × Fin m) :=
  θ.1.toEuclideanLin wBar + θ.2

/-- Definitional formula for `closedLoopControl`. -/
theorem closedLoopControl_def {N m n : ℕ}
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopControl θ wBar = θ.1.toEuclideanLin wBar + θ.2 := rfl

/-- Coordinate evaluation of `closedLoopControl`. -/
@[simp, grind =]
lemma closedLoopControl_apply {N m n : ℕ}
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) (q : Fin N × Fin m) :
    closedLoopControl θ wBar q = θ.1.toEuclideanLin wBar q + θ.2 q := rfl

/-- Stagewise sum representation of closed-loop controls for causal `θ`:
$u_\theta(t) = \sum_{i < t} G_{t, i} w(i) + d_t$. -/
theorem closedLoopControl_eq_sum_of_isStrictlyBlockLowerTriangular {N m n : ℕ}
    {θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)}
    (hθ : IsStrictlyBlockLowerTriangular θ.1)
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) (t : Fin N) (j₁ : Fin m) :
    closedLoopControl θ wBar (t, j₁) =
      (∑ i : Fin N, if i.val < t.val then ∑ j₂ : Fin n, θ.1 (t, j₁) (i, j₂) * wBar (i, j₂)
        else 0) + θ.2 (t, j₁) := by
  rw [closedLoopControl_apply, toEuclideanLin_eval, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hit : i.val < t.val
  · simp [hit]
  · simp [hit, hθ t i (Nat.le_of_not_lt hit)]

/-- Closed-loop state vector
$\bar{x}_\theta = \bar{A} x_0 + \bar{B}(\bar{G}\bar{w} + \bar{d}) + \bar{D}\bar{w}$. -/
def closedLoopState {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    EuclideanSpace ℝ (Fin (N + 1) × Fin n) :=
  (stackStateInitMat A N).toEuclideanLin x₀ +
    (stackControlMat A B N).toEuclideanLin (closedLoopControl θ wBar) +
    (stackNoiseMat A N).toEuclideanLin wBar

/-- Definitional formula for `closedLoopState`. -/
theorem closedLoopState_def {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopState A B x₀ θ wBar =
      (stackStateInitMat A N).toEuclideanLin x₀ +
        (stackControlMat A B N).toEuclideanLin (closedLoopControl θ wBar) +
        (stackNoiseMat A N).toEuclideanLin wBar := rfl

/-- `closedLoopState` coincides with `stackState` evaluated at `closedLoopControl θ wBar`. -/
@[simp, grind =]
theorem closedLoopState_eq_stackState {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopState A B x₀ θ wBar = stackState A B x₀ (closedLoopControl θ wBar) wBar := rfl

/-- Stagewise trajectory correspondence for `closedLoopState`. -/
theorem closedLoopState_eq_stateTrajectory {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (wBar : EuclideanSpace ℝ (Fin N × Fin n))
    (hw : ∀ k : Fin N, blockSlice wBar k = w k.val) (t : Fin (N + 1)) :
    blockSlice (closedLoopState A B x₀ θ wBar) t =
      stateTrajectory A B x₀ (fun k ↦ if hk : k < N then
        blockSlice (closedLoopControl θ wBar) ⟨k, hk⟩ else 0) w t.val := by
  rw [closedLoopState_eq_stackState]
  refine stackState_eq_stateTrajectory A B x₀ _ w (closedLoopControl θ wBar) wBar ?_ hw t
  intro k
  simp [k.isLt]

/-- Combined closed-loop trajectory vector $[\bar{x}_\theta; \bar{u}_\theta]$ in
`EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))`. -/
def closedLoopJoint {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) :=
  stackJoint (closedLoopState A B x₀ θ wBar) (closedLoopControl θ wBar)

/-- Definitional formula for `closedLoopJoint`. -/
theorem closedLoopJoint_def {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopJoint A B x₀ θ wBar =
      stackJoint (closedLoopState A B x₀ θ wBar) (closedLoopControl θ wBar) := rfl

/-- State-block coordinate evaluation of `closedLoopJoint`. -/
@[simp, grind =]
lemma closedLoopJoint_inl {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) (p : Fin (N + 1) × Fin n) :
    closedLoopJoint A B x₀ θ wBar (Sum.inl p) = closedLoopState A B x₀ θ wBar p := rfl

/-- Control-block coordinate evaluation of `closedLoopJoint`. -/
@[simp, grind =]
lemma closedLoopJoint_inr {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) (q : Fin N × Fin m) :
    closedLoopJoint A B x₀ θ wBar (Sum.inr q) = closedLoopControl θ wBar q := rfl

/-- Linear part `θ ↦ G w̄ + d` of the disturbance-feedback control parametrization. -/
def closedLoopControlLinearParam {N m n : ℕ}
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin N × Fin m) where
  toFun θ := closedLoopControl θ wBar
  map_add' θ₁ θ₂ := by
    change (θ₁.1 + θ₂.1).toEuclideanLin wBar + (θ₁.2 + θ₂.2) =
      (θ₁.1.toEuclideanLin wBar + θ₁.2) + (θ₂.1.toEuclideanLin wBar + θ₂.2)
    rw [map_add, LinearMap.add_apply]
    abel
  map_smul' c θ := by
    change (c • θ.1).toEuclideanLin wBar + c • θ.2 =
      c • (θ.1.toEuclideanLin wBar + θ.2)
    rw [map_smul, LinearMap.smul_apply, smul_add]

/-- Affine map `θ ↦ closedLoopControl θ wBar` for fixed disturbance `wBar`. -/
def closedLoopControlAffineParam {N m n : ℕ} (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin N × Fin m) :=
  (closedLoopControlLinearParam wBar).toAffineMap

/-- Application formula for `closedLoopControlAffineParam`. -/
@[simp, grind =]
lemma closedLoopControlAffineParam_apply {N m n : ℕ}
    (wBar : EuclideanSpace ℝ (Fin N × Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    closedLoopControlAffineParam wBar θ = closedLoopControl θ wBar := rfl

/-- Affine map `θ ↦ closedLoopState A B x₀ θ wBar` for fixed disturbance `wBar`. -/
def closedLoopStateAffineParam {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (N + 1) × Fin n) where
  toFun θ := closedLoopState A B x₀ θ wBar
  linear := (stackControlMat A B N).toEuclideanLin.comp (closedLoopControlLinearParam wBar)
  map_vadd' p v := by
    change closedLoopState A B x₀ (v + p) wBar =
      (stackControlMat A B N).toEuclideanLin (closedLoopControlLinearParam wBar v) +
        closedLoopState A B x₀ p wBar
    have hctrl : closedLoopControl (v + p) wBar =
        closedLoopControlLinearParam wBar v + closedLoopControl p wBar :=
      (closedLoopControlLinearParam wBar).map_add v p
    rw [closedLoopState_def, closedLoopState_def, hctrl, map_add]
    abel

/-- Application formula for `closedLoopStateAffineParam`. -/
@[simp, grind =]
lemma closedLoopStateAffineParam_apply {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    closedLoopStateAffineParam A B x₀ wBar θ = closedLoopState A B x₀ θ wBar := rfl

/-- Affine map `θ ↦ closedLoopJoint A B x₀ θ wBar` for fixed disturbance `wBar`. -/
def closedLoopJointAffineParam {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) →ᵃ[ℝ]
      EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) where
  toFun θ := closedLoopJoint A B x₀ θ wBar
  linear :=
    { toFun := fun v ↦
        stackJoint
          ((stackControlMat A B N).toEuclideanLin (closedLoopControlLinearParam wBar v))
          (closedLoopControlLinearParam wBar v)
      map_add' := fun v₁ v₂ ↦ by
        ext (p | q)
        · simp [PiLp.add_apply]
        · simp [PiLp.add_apply]
      map_smul' := fun c v ↦ by
        ext (p | q)
        · simp [PiLp.smul_apply]
        · simp [PiLp.smul_apply] }
  map_vadd' p v := by
    ext (i | j)
    · change (closedLoopState A B x₀ (v + p) wBar).ofLp i =
        ((stackControlMat A B N).toEuclideanLin (closedLoopControlLinearParam wBar v)).ofLp i +
          (closedLoopState A B x₀ p wBar).ofLp i
      rw [← PiLp.add_apply]
      exact congrFun (congrArg WithLp.ofLp
        ((closedLoopStateAffineParam A B x₀ wBar).map_vadd p v)) i
    · change (closedLoopControl (v + p) wBar).ofLp j =
        (closedLoopControlLinearParam wBar v).ofLp j + (closedLoopControl p wBar).ofLp j
      rw [← PiLp.add_apply]
      exact congrFun (congrArg WithLp.ofLp
        ((closedLoopControlAffineParam wBar).map_vadd p v)) j

/-- Application formula for `closedLoopJointAffineParam`. -/
@[simp, grind =]
lemma closedLoopJointAffineParam_apply {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    closedLoopJointAffineParam A B x₀ wBar θ = closedLoopJoint A B x₀ θ wBar := rfl

/-- Affine map `wBar ↦ closedLoopJoint A B x₀ θ wBar` for fixed policy `θ`. -/
def closedLoopJointAffineNoise {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    EuclideanSpace ℝ (Fin N × Fin n) →ᵃ[ℝ]
      EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) where
  toFun wBar := closedLoopJoint A B x₀ θ wBar
  linear :=
    { toFun := fun v ↦
        stackJoint
          ((stackControlMat A B N).toEuclideanLin (θ.1.toEuclideanLin v) +
            (stackNoiseMat A N).toEuclideanLin v)
          (θ.1.toEuclideanLin v)
      map_add' := fun v₁ v₂ ↦ by
        ext (p | q)
        · simp only [stackJoint_inl, map_add, PiLp.add_apply]; ring
        · simp only [stackJoint_inr, map_add, PiLp.add_apply]
      map_smul' := fun c v ↦ by
        ext (p | q)
        · simp only [stackJoint_inl, map_smul, PiLp.smul_apply, PiLp.add_apply,
            RingHom.id_apply, smul_eq_mul]; ring
        · simp only [stackJoint_inr, map_smul, PiLp.smul_apply, RingHom.id_apply] }
  map_vadd' wBar v := by
    ext (p | q)
    · have hx : closedLoopState A B x₀ θ (v + wBar) =
          ((stackControlMat A B N).toEuclideanLin (θ.1.toEuclideanLin v) +
            (stackNoiseMat A N).toEuclideanLin v) + closedLoopState A B x₀ θ wBar := by
        rw [closedLoopState_def, closedLoopState_def, closedLoopControl_def, closedLoopControl_def]
        simp_rw [map_add]
        abel
      have hx' := congrFun (congrArg WithLp.ofLp hx) p
      simpa [vadd_eq_add, PiLp.add_apply] using hx'
    · have hu : closedLoopControl θ (v + wBar) =
          θ.1.toEuclideanLin v + closedLoopControl θ wBar := by
        rw [closedLoopControl_def, closedLoopControl_def, map_add]
        abel
      have hu' := congrFun (congrArg WithLp.ofLp hu) q
      simpa [vadd_eq_add, PiLp.add_apply] using hu'

/-- Application formula for `closedLoopJointAffineNoise`. -/
@[simp, grind =]
lemma closedLoopJointAffineNoise_apply {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopJointAffineNoise A B x₀ θ wBar = closedLoopJoint A B x₀ θ wBar := rfl

/-- Continuity of `wBar ↦ closedLoopJoint A B x₀ θ wBar`. -/
theorem continuous_closedLoopJoint_noise {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    Continuous (fun wBar ↦ closedLoopJoint A B x₀ θ wBar) := by
  have heq : (fun wBar ↦ closedLoopJoint A B x₀ θ wBar) =
      fun wBar ↦ (closedLoopJointAffineNoise A B x₀ θ).linear wBar +
        closedLoopJoint A B x₀ θ 0 := by
    funext wBar
    simpa [vadd_eq_add] using (closedLoopJointAffineNoise A B x₀ θ).map_vadd 0 wBar
  rw [heq]
  exact ((closedLoopJointAffineNoise A B x₀ θ).linear.continuous_of_finiteDimensional).add
    continuous_const

/-- Measurability of `wBar ↦ closedLoopJoint A B x₀ θ wBar`. -/
theorem measurable_closedLoopJoint_noise {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    Measurable (fun wBar ↦ closedLoopJoint A B x₀ θ wBar) :=
  (continuous_closedLoopJoint_noise A B x₀ θ).measurable

end InternalFeedback

end Papers.arxiv_0905_3447
