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

public import Papers.arxiv_0905_3447.SystemModel

/-!
# Stochastic Model Predictive Control: State-Feedback and Disturbance-Feedback Equivalence

Formalization of the Goulart--Kerrigan--Maciejowski nonlinear bijection in Section 2.1
(`\label{sec:if}`, citing `[goulart]`) of Eugenio Cinquemani, Mayank Agarwal, Debasish Chatterjee,
and John Lygeros, *On convex problems in chance-constrained stochastic model predictive control*
(`arXiv:0905.3447v1`).

## Main declarations

- **Causal affine state-feedback policies and closed-loop fixed points**:
  `Papers.arxiv_0905_3447.IsCausalStateGain`,
  `Papers.arxiv_0905_3447.causalStateFeedbackSubspace`,
  `Papers.arxiv_0905_3447.stateFeedbackSubspace`,
  `Papers.arxiv_0905_3447.stateFeedbackClosedLoopControl`,
  `Papers.arxiv_0905_3447.stateFeedbackClosedLoopState`,
  `Papers.arxiv_0905_3447.eq_stateFeedbackClosedLoop_iff`.
- **Goulart--Kerrigan--Maciejowski bijection**:
  `Papers.arxiv_0905_3447.stateToDisturbancePolicy`,
  `Papers.arxiv_0905_3447.stateToDisturbancePolicy_closedLoopControl`,
  `Papers.arxiv_0905_3447.stateToDisturbancePolicy_closedLoopState`,
  `Papers.arxiv_0905_3447.disturbanceToStatePolicy`,
  `Papers.arxiv_0905_3447.disturbanceToStatePolicy_stateToDisturbancePolicy`,
  `Papers.arxiv_0905_3447.stateToDisturbancePolicy_disturbanceToStatePolicy`,
  `Papers.arxiv_0905_3447.disturbanceToStatePolicy_closedLoopControl`,
  `Papers.arxiv_0905_3447.disturbanceToStatePolicy_closedLoopState`,
  `Papers.arxiv_0905_3447.goulartEquiv`,
  `Papers.arxiv_0905_3447.exists_causalPolicy_goulartEquiv_nontrivial_witness`.

## Source correspondence

Anchored to `ConvexSMPC.tex` (Section 2.1 `\label{sec:if}`,
lines 385--422).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0905_3447

open Matrix WithLp

/-! ### Private Euclidean and nilpotent-block-matrix helpers -/

section Helpers

private lemma toEuclideanLin_eval {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    M.toEuclideanLin x i = ∑ j, M i j * x j := rfl

private lemma toEuclideanLin_mul_apply {ι κ ν : Type*}
    [Finite ι] [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (M : Matrix ι κ ℝ) (N : Matrix κ ν ℝ) (x : EuclideanSpace ℝ ν) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  have := Fintype.ofFinite ι
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i
  simp

private lemma pow_eq_zero_of_isStrictlyBlockLowerTriangular {N p : ℕ}
    {M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ}
    (hM : IsStrictlyBlockLowerTriangular M) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ t i : Fin N, t.val < i.val + k → ∀ r s, (M ^ k) (t, r) (i, s) = 0 := by
  rw [isStrictlyBlockLowerTriangular_def] at hM
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro t i hti r s
    simpa [pow_one] using hM t i (Nat.lt_succ_iff.mp hti) r s
  | succ k hk ih =>
    intro t i hti r s
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hqi : q.val ≤ i.val
    · rw [hM q i hqi u s, mul_zero]
    · have hiq : i.val + 1 ≤ q.val := Nat.lt_of_not_ge hqi
      rw [ih t q (by omega) r u, zero_mul]

private lemma isStrictlyBlockLowerTriangular_pow_N {N p : ℕ}
    {M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ}
    (hM : IsStrictlyBlockLowerTriangular M) :
    M ^ N = 0 := by
  ext ⟨t, r⟩ ⟨i, s⟩
  by_cases hN : N = 0
  · subst hN
    exact Fin.elim0 t
  · exact pow_eq_zero_of_isStrictlyBlockLowerTriangular hM N (Nat.pos_of_ne_zero hN) t i
      (Nat.lt_of_lt_of_le t.isLt (Nat.le_add_left N i.val)) r s

private lemma one_sub_mul_geom_sum_of_nilpotent {N p : ℕ}
    {M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ}
    (hM : IsStrictlyBlockLowerTriangular M) :
    (1 - M) * (∑ k ∈ Finset.range N, M ^ k) = 1 := by
  rw [Finset.mul_sum]
  have hterm : ∀ k : ℕ, (1 - M) * M ^ k = M ^ k - M ^ (k + 1) := fun k ↦ by
    rw [sub_mul, one_mul, ← pow_succ']
  simp_rw [hterm, Finset.sum_range_sub' (fun k ↦ M ^ k) N, pow_zero,
    isStrictlyBlockLowerTriangular_pow_N hM, sub_zero]

private lemma geom_sum_mul_one_sub_of_nilpotent {N p : ℕ}
    {M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ}
    (hM : IsStrictlyBlockLowerTriangular M) :
    (∑ k ∈ Finset.range N, M ^ k) * (1 - M) = 1 := by
  rw [Finset.sum_mul]
  have hterm : ∀ k : ℕ, M ^ k * (1 - M) = M ^ k - M ^ (k + 1) := fun k ↦ by
    rw [mul_sub, mul_one, ← pow_succ]
  simp_rw [hterm, Finset.sum_range_sub' (fun k ↦ M ^ k) N, pow_zero,
    isStrictlyBlockLowerTriangular_pow_N hM, sub_zero]

private lemma isUnit_one_sub_of_isStrictlyBlockLowerTriangular {N p : ℕ}
    {M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ}
    (hM : IsStrictlyBlockLowerTriangular M) :
    IsUnit (1 - M) :=
  ⟨⟨1 - M, ∑ k ∈ Finset.range N, M ^ k,
      one_sub_mul_geom_sum_of_nilpotent hM, geom_sum_mul_one_sub_of_nilpotent hM⟩, rfl⟩

private lemma inv_one_sub_eq_geom_sum {N p : ℕ}
    {M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ}
    (hM : IsStrictlyBlockLowerTriangular M) :
    (1 - M)⁻¹ = ∑ k ∈ Finset.range N, M ^ k :=
  Matrix.inv_eq_right_inv (one_sub_mul_geom_sum_of_nilpotent hM)

private lemma isBlockLowerTriangular_inv_one_sub {N p : ℕ}
    {M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ}
    (hM : IsStrictlyBlockLowerTriangular M) :
    ∀ t i : Fin N, t.val < i.val → ∀ r s, (1 - M)⁻¹ (t, r) (i, s) = 0 := by
  intro t i hti r s
  rw [inv_one_sub_eq_geom_sum hM, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hne : (t, r) ≠ (i, s) := fun h ↦
      (Nat.ne_of_lt hti) (congrArg Fin.val (Prod.ext_iff.mp h).1)
    simp [pow_zero, Matrix.one_apply_ne hne]
  · exact pow_eq_zero_of_isStrictlyBlockLowerTriangular hM k hk t i (by omega) r s

private lemma isStrictlyBlockLowerTriangular_mul_left_lower {N m n : ℕ}
    {P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ}
    {Q : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ}
    (hP : ∀ t i : Fin N, t.val < i.val → ∀ r s, P (t, r) (i, s) = 0)
    (hQ : IsStrictlyBlockLowerTriangular Q) :
    IsStrictlyBlockLowerTriangular (P * Q) := by
  rw [isStrictlyBlockLowerTriangular_def] at hQ ⊢
  intro t i hti j₁ j₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hlt : t.val < q.val
  · rw [hP t q hlt j₁ u, zero_mul]
  · rw [hQ q i (Nat.le_trans (Nat.le_of_not_lt hlt) hti) u j₂, mul_zero]

end Helpers

/-! ### Causal affine state-feedback policies and closed-loop uniqueness -/

section StateFeedback

/-- Causality condition for affine state-feedback gains $K \in \mathbb{R}^{Nm \times (N+1)n}$:
block $K_{t, j}$ vanishes for $j > t$, so $u(t)$ depends only on observed states
$x(0), \dots, x(t)$. -/
def IsCausalStateGain {N m n : ℕ}
    (K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ) : Prop :=
  ∀ (t : Fin N) (j : Fin (N + 1)), t.val < j.val → ∀ r s, K (t, r) (j, s) = 0

/-- Definitional formula for `IsCausalStateGain`. -/
theorem isCausalStateGain_def {N m n : ℕ}
    (K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ) :
    IsCausalStateGain K =
      ∀ (t : Fin N) (j : Fin (N + 1)), t.val < j.val → ∀ r s, K (t, r) (j, s) = 0 := rfl

/-- Linear subspace of all causal affine state-feedback parameters $(K, c)$ with
`IsCausalStateGain K`. -/
def causalStateFeedbackSubspace (N m n : ℕ) :
    Submodule ℝ
      (Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) where
  carrier := {κ | IsCausalStateGain κ.1}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' h₁ h₂ t j htj r s := by simp [h₁ t j htj r s, h₂ t j htj r s]
  smul_mem' c _ h t j htj r s := by simp [h t j htj r s]

/-- Membership characterization of `causalStateFeedbackSubspace`. -/
@[simp, grind =]
theorem mem_causalStateFeedbackSubspace {N m n : ℕ}
    {κ : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)} :
    κ ∈ causalStateFeedbackSubspace N m n ↔ IsCausalStateGain κ.1 := Iff.rfl

/-- Canonical normalized linear subspace of causal affine state-feedback parameters $(K, c)$ with
`IsCausalStateGain K` and $K_{t, 0} = 0$ (absorbing the deterministic initial-state action
$K_{t, 0} x_0$ into the affine term $c_t$). -/
def stateFeedbackSubspace (N m n : ℕ) :
    Submodule ℝ
      (Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) where
  carrier := {κ | IsCausalStateGain κ.1 ∧ ∀ (t : Fin N) r s, κ.1 (t, r) (0, s) = 0}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨fun t j htj r s ↦ by simp [h₁.1 t j htj r s, h₂.1 t j htj r s],
    fun t r s ↦ by simp [h₁.2 t r s, h₂.2 t r s]⟩
  smul_mem' c _ h := ⟨fun t j htj r s ↦ by simp [h.1 t j htj r s],
    fun t r s ↦ by simp [h.2 t r s]⟩

/-- Membership characterization of `stateFeedbackSubspace`. -/
@[simp, grind =]
theorem mem_stateFeedbackSubspace {N m n : ℕ}
    {κ : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)} :
    κ ∈ stateFeedbackSubspace N m n ↔
      IsCausalStateGain κ.1 ∧ ∀ (t : Fin N) r s, κ.1 (t, r) (0, s) = 0 := Iff.rfl

private lemma isStrictlyBlockLowerTriangular_stateGain_mul_stackControlMat {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ} (hK : IsCausalStateGain K) :
    IsStrictlyBlockLowerTriangular (K * stackControlMat A B N) := by
  rw [isStrictlyBlockLowerTriangular_def]
  intro t i hti r s
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hlt : t.val < j.val
  · rw [hK t j hlt r u, zero_mul]
  · have hnot : ¬ i.val < j.val := by omega
    rw [stackControlMat_apply, ite_eq_right hnot, mul_zero]

private lemma isStrictlyBlockLowerTriangular_stateGain_mul_stackNoiseMat {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ} (hK : IsCausalStateGain K) :
    IsStrictlyBlockLowerTriangular (K * stackNoiseMat A N) := by
  rw [isStrictlyBlockLowerTriangular_def]
  intro t i hti r s
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hlt : t.val < j.val
  · rw [hK t j hlt r u, zero_mul]
  · have hnot : ¬ i.val < j.val := by omega
    rw [stackNoiseMat_apply, ite_eq_right hnot, mul_zero]

/-- Closed-loop control vector
$\bar{u} = (I - K \bar{B})^{-1}(K \bar{A} x_0 + K \bar{D} \bar{w} + c)$
induced by a causal affine state-feedback policy $(K, c)$. -/
def stateFeedbackClosedLoopControl {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    EuclideanSpace ℝ (Fin N × Fin m) :=
  (1 - K * stackControlMat A B N)⁻¹.toEuclideanLin
    ((K * stackStateInitMat A N).toEuclideanLin x₀ +
      (K * stackNoiseMat A N).toEuclideanLin wBar + c)

/-- Definitional formula for `stateFeedbackClosedLoopControl`. -/
theorem stateFeedbackClosedLoopControl_def {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    stateFeedbackClosedLoopControl A B x₀ K c wBar =
      (1 - K * stackControlMat A B N)⁻¹.toEuclideanLin
        ((K * stackStateInitMat A N).toEuclideanLin x₀ +
          (K * stackNoiseMat A N).toEuclideanLin wBar + c) := rfl

/-- Closed-loop state vector $\bar{x} = \bar{A} x_0 + \bar{B} \bar{u} + \bar{D} \bar{w}$
induced by a causal affine state-feedback policy $(K, c)$. -/
def stateFeedbackClosedLoopState {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    EuclideanSpace ℝ (Fin (N + 1) × Fin n) :=
  stackState A B x₀ (stateFeedbackClosedLoopControl A B x₀ K c wBar) wBar

/-- Definitional formula for `stateFeedbackClosedLoopState`. -/
theorem stateFeedbackClosedLoopState_def {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    stateFeedbackClosedLoopState A B x₀ K c wBar =
      stackState A B x₀ (stateFeedbackClosedLoopControl A B x₀ K c wBar) wBar := rfl

/-- Characterization and uniqueness of the closed-loop fixed point `ū = K x̄ + c`,
`x̄ = stackState A B x₀ ū w̄` for any causal state-feedback gain `K`. -/
theorem eq_stateFeedbackClosedLoop_iff {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ} (hK : IsCausalStateGain K)
    (c : EuclideanSpace ℝ (Fin N × Fin m)) (wBar : EuclideanSpace ℝ (Fin N × Fin n))
    (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    (uBar = K.toEuclideanLin xBar + c ∧ xBar = stackState A B x₀ uBar wBar) ↔
      (uBar = stateFeedbackClosedLoopControl A B x₀ K c wBar ∧
        xBar = stateFeedbackClosedLoopState A B x₀ K c wBar) := by
  have hunit : IsUnit (1 - K * stackControlMat A B N) :=
    isUnit_one_sub_of_isStrictlyBlockLowerTriangular
      (isStrictlyBlockLowerTriangular_stateGain_mul_stackControlMat A B hK)
  have hmul_inv :
      (1 - K * stackControlMat A B N) * (1 - K * stackControlMat A B N)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by simpa [Matrix.isUnit_iff_isUnit_det] using hunit)
  have hinv_mul :
      (1 - K * stackControlMat A B N)⁻¹ * (1 - K * stackControlMat A B N) = 1 :=
    Matrix.nonsing_inv_mul _ (by simpa [Matrix.isUnit_iff_isUnit_det] using hunit)
  have hfixed (u : EuclideanSpace ℝ (Fin N × Fin m)) :
      u = K.toEuclideanLin (stackState A B x₀ u wBar) + c ↔
        u = stateFeedbackClosedLoopControl A B x₀ K c wBar := by
    have heq1 :
        (1 - K * stackControlMat A B N).toEuclideanLin u =
          u - K.toEuclideanLin ((stackControlMat A B N).toEuclideanLin u) := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
    have heq2 :
        K.toEuclideanLin (stackState A B x₀ u wBar) + c -
            K.toEuclideanLin ((stackControlMat A B N).toEuclideanLin u) =
          (K * stackStateInitMat A N).toEuclideanLin x₀ +
            (K * stackNoiseMat A N).toEuclideanLin wBar + c := by
      rw [stackState_def, map_add, map_add, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
      abel
    constructor
    · intro hu
      have hlin :
          (1 - K * stackControlMat A B N).toEuclideanLin u =
            (K * stackStateInitMat A N).toEuclideanLin x₀ +
              (K * stackNoiseMat A N).toEuclideanLin wBar + c := by
        calc (1 - K * stackControlMat A B N).toEuclideanLin u
            = u - K.toEuclideanLin ((stackControlMat A B N).toEuclideanLin u) := heq1
          _ = K.toEuclideanLin (stackState A B x₀ u wBar) + c -
                K.toEuclideanLin ((stackControlMat A B N).toEuclideanLin u) := by rw [← hu]
          _ = _ := heq2
      have happ := congrArg (1 - K * stackControlMat A B N)⁻¹.toEuclideanLin hlin
      rwa [← toEuclideanLin_mul_apply, hinv_mul, toEuclideanLin_one_apply] at happ
    · intro hu
      have happ :
          (1 - K * stackControlMat A B N).toEuclideanLin
              ((1 - K * stackControlMat A B N)⁻¹.toEuclideanLin
                ((K * stackStateInitMat A N).toEuclideanLin x₀ +
                  (K * stackNoiseMat A N).toEuclideanLin wBar + c)) =
            (K * stackStateInitMat A N).toEuclideanLin x₀ +
              (K * stackNoiseMat A N).toEuclideanLin wBar + c := by
        rw [← toEuclideanLin_mul_apply, hmul_inv, toEuclideanLin_one_apply]
      rw [← stateFeedbackClosedLoopControl_def, ← hu, heq1, ← heq2] at happ
      exact sub_left_inj.mp happ
  constructor
  · rintro ⟨hu, hx⟩
    rw [hx] at hu
    have hu' := (hfixed uBar).mp hu
    exact ⟨hu', by rw [hx, hu', stateFeedbackClosedLoopState_def]⟩
  · rintro ⟨hu, hx⟩
    have hu' := (hfixed uBar).mpr hu
    rw [hx, stateFeedbackClosedLoopState_def, ← hu]
    exact ⟨hu', rfl⟩

end StateFeedback

/-! ### Goulart--Kerrigan--Maciejowski bijection between state and disturbance feedback -/

section GoulartBijection

/-- Map from any causal affine state-feedback policy `(K, c)` to its equivalent causal
disturbance-feedback parameter `(G, d)` in `causalPolicySubspace N m n`. -/
def stateToDisturbancePolicy {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (κ : causalStateFeedbackSubspace N m n) : causalPolicySubspace N m n :=
  ⟨((1 - κ.1.1 * stackControlMat A B N)⁻¹ * (κ.1.1 * stackNoiseMat A N),
      (1 - κ.1.1 * stackControlMat A B N)⁻¹.toEuclideanLin
        ((κ.1.1 * stackStateInitMat A N).toEuclideanLin x₀ + κ.1.2)), by
    rw [mem_causalPolicySubspace]
    exact isStrictlyBlockLowerTriangular_mul_left_lower
      (isBlockLowerTriangular_inv_one_sub
        (isStrictlyBlockLowerTriangular_stateGain_mul_stackControlMat A B κ.2))
      (isStrictlyBlockLowerTriangular_stateGain_mul_stackNoiseMat A κ.2)⟩

/-- `stateToDisturbancePolicy` produces the identical closed-loop control vector for every noise
vector `wBar`. -/
theorem stateToDisturbancePolicy_closedLoopControl {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (κ : causalStateFeedbackSubspace N m n) (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopControl (stateToDisturbancePolicy A B x₀ κ).1 wBar =
      stateFeedbackClosedLoopControl A B x₀ κ.1.1 κ.1.2 wBar := by
  simp only [stateToDisturbancePolicy, closedLoopControl_def,
    stateFeedbackClosedLoopControl_def, toEuclideanLin_mul_apply, map_add]
  abel

/-- `stateToDisturbancePolicy` produces the identical closed-loop state vector for every noise
vector `wBar`. -/
theorem stateToDisturbancePolicy_closedLoopState {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (κ : causalStateFeedbackSubspace N m n) (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopState A B x₀ (stateToDisturbancePolicy A B x₀ κ).1 wBar =
      stateFeedbackClosedLoopState A B x₀ κ.1.1 κ.1.2 wBar := by
  rw [closedLoopState_eq_stackState, stateToDisturbancePolicy_closedLoopControl,
    stateFeedbackClosedLoopState_def]

/-- Stacked one-step state difference matrix annihilating `x(0)` and extracting `w(t)`. -/
def diffStateMatPos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.of fun p q ↦
    if q.1 = p.1.succ then (if p.2 = q.2 then 1 else 0)
    else if (0 < q.1.val ∧ q.1 = p.1.castSucc) then -A p.2 q.2 else 0

/-- Block selector placing `A` in row `0` to capture the initial-state term `A x₀`. -/
def initStateMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin n) ℝ :=
  Matrix.of fun p s ↦ if p.1.val = 0 then A p.2 s else 0

/-- Block-diagonal stacked matrix with copies of `M` along the `Fin N` diagonal. -/
def diagInputMat {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin p) ℝ :=
  Matrix.of fun x y ↦ if x.1 = y.1 then M x.2 y.2 else 0

private lemma diffStateMatPos_mul_gen {n p N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin (N + 1) × Fin n) (Fin N × Fin p) ℝ)
    (hM : ∀ (t : Fin (N + 1)) (i : Fin n) (k : Fin N) (j : Fin p),
      M (t, i) (k, j) = if k.val < t.val then (A ^ (t.val - 1 - k.val) * C) i j else 0) :
    diffStateMatPos A N * M = diagInputMat C N := by
  ext ⟨i, r⟩ ⟨k, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hne_succ : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have hj (j : Fin (N + 1)) :
      (∑ u : Fin n, diffStateMatPos A N (i, r) (j, u) * M (j, u) (k, s)) =
        (if j = i.succ then M (i.succ, r) (k, s) else 0) +
          (if j = i.castSucc then
            if 0 < i.val then -∑ u : Fin n, A r u * M (i.castSucc, u) (k, s) else 0
          else 0) := by
    by_cases h1 : j = i.succ
    · subst h1
      simp [diffStateMatPos, hne_succ]
    · by_cases h2 : j = i.castSucc
      · subst h2
        have hpos_cs : 0 < i.castSucc.val ↔ 0 < i.val := by rw [Fin.val_castSucc]
        by_cases hpos : 0 < i.val
        · have hcond : 0 < i.castSucc.val ∧ i.castSucc = i.castSucc := ⟨hpos_cs.mpr hpos, rfl⟩
          have hd (u : Fin n) : diffStateMatPos A N (i, r) (i.castSucc, u) = -A r u := by
            rw [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_left hcond]
          simp [hd, hpos, h1, Finset.sum_neg_distrib]
        · have hcond : ¬ (0 < i.castSucc.val ∧ i.castSucc = i.castSucc) :=
            fun h ↦ hpos (hpos_cs.mp h.1)
          have hd (u : Fin n) : diffStateMatPos A N (i, r) (i.castSucc, u) = 0 := by
            rw [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_right hcond]
          simp [hd, hpos, h1]
      · simp [diffStateMatPos, h1, h2]
  rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, diagInputMat, Matrix.of_apply]
  simp_rw [hM]
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hik : i = k
  · subst hik
    simp
  · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    by_cases hki : k.val < i.val
    · have hlt1 : k.val < i.val + 1 := Nat.lt_succ_of_lt hki
      have hexp : i.val + 1 - 1 - k.val = (i.val - 1 - k.val) + 1 := by omega
      have hpos : 0 < i.val := by omega
      simp only [hik, ↓reduceIte, hlt1, hki, hpos, hexp, pow_succ', Matrix.mul_assoc]
      rw [Matrix.mul_apply]
      ring
    · have hnot : ¬ k.val < i.val + 1 := by omega
      simp [hik, hki, hnot]

private lemma diffStateMatPos_mul_stackNoiseMat {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    diffStateMatPos A N * stackNoiseMat A N = 1 := by
  have h1 := diffStateMatPos_mul_gen A (1 : Matrix (Fin n) (Fin n) ℝ) (stackNoiseMat A N)
    fun t i k j ↦ by simp [stackNoiseMat_apply]
  rw [h1]
  ext ⟨i, r⟩ ⟨k, s⟩
  simp only [diagInputMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hrs : r = s <;> simp [hik, hrs]

private lemma diffStateMatPos_mul_stackControlMat {n m N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    diffStateMatPos A N * stackControlMat A B N = diagInputMat B N :=
  diffStateMatPos_mul_gen A B (stackControlMat A B N)
    (fun t i k j ↦ stackControlMat_apply A B N t i k j)

private lemma diffStateMatPos_mul_stackStateInitMat {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    diffStateMatPos A N * stackStateInitMat A N = initStateMat A N := by
  ext ⟨i, r⟩ s
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hne_succ : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have hj (j : Fin (N + 1)) :
      (∑ u : Fin n, diffStateMatPos A N (i, r) (j, u) * stackStateInitMat A N (j, u) s) =
        (if j = i.succ then (A ^ (i.val + 1)) r s else 0) +
          (if j = i.castSucc then
            if 0 < i.val then -(A ^ (i.val + 1)) r s else 0 else 0) := by
    by_cases h1 : j = i.succ
    · subst h1
      simp [diffStateMatPos, hne_succ]
    · by_cases h2 : j = i.castSucc
      · subst h2
        have hpos_cs : 0 < i.castSucc.val ↔ 0 < i.val := by rw [Fin.val_castSucc]
        by_cases hpos : 0 < i.val
        · have hcond : 0 < i.castSucc.val ∧ i.castSucc = i.castSucc := ⟨hpos_cs.mpr hpos, rfl⟩
          have hd (u : Fin n) : diffStateMatPos A N (i, r) (i.castSucc, u) = -A r u := by
            rw [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_left hcond]
          simp only [hd, stackStateInitMat_apply, Fin.val_castSucc, neg_mul,
            Finset.sum_neg_distrib, h1, ↓reduceIte, hpos, zero_add]
          rw [pow_succ', Matrix.mul_apply]
        · have hcond : ¬ (0 < i.castSucc.val ∧ i.castSucc = i.castSucc) :=
            fun h ↦ hpos (hpos_cs.mp h.1)
          have hd (u : Fin n) : diffStateMatPos A N (i, r) (i.castSucc, u) = 0 := by
            rw [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_right hcond]
          simp [hd, h1, hpos]
      · simp [diffStateMatPos, h1, h2]
  rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, initStateMat, Matrix.of_apply]
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · simp [hi0, Nat.pos_of_ne_zero hi0]

private lemma stackNoiseMat_mul_diagInputMat {n m N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    stackNoiseMat A N * diagInputMat B N = stackControlMat A B N := by
  ext ⟨t, i⟩ ⟨k, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hq (q : Fin N) :
      (∑ r : Fin n, stackNoiseMat A N (t, i) (q, r) * diagInputMat B N (q, r) (k, s)) =
        if q = k then ∑ r : Fin n, stackNoiseMat A N (t, i) (k, r) * B r s else 0 := by
    by_cases hqk : q = k
    · subst hqk; simp [diagInputMat]
    · simp [diagInputMat, hqk]
  rw [Finset.sum_congr rfl fun q _ ↦ hq q, Finset.sum_ite_eq' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte, stackControlMat_apply, stackNoiseMat_apply]
  split_ifs
  · rw [← Matrix.mul_apply]
  · simp

private lemma stackNoiseMat_mul_diffStateMatPos {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin (N + 1)) (i : Fin n) (j : Fin (N + 1)) (s : Fin n) :
    (stackNoiseMat A N * diffStateMatPos A N) (t, i) (j, s) =
      if j.val = 0 then 0 else if (t, i) = (j, s) then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left hj0]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    have h1 : j ≠ k.succ := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
    have h2 : ¬ (0 < j.val ∧ j = k.castSucc) := fun h ↦ by omega
    rw [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right hj0]
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    let p : Fin N := ⟨j.val - 1, by omega⟩
    have hpsucc : p.succ = j := Fin.ext (by simp [p]; omega)
    have hpj : p.val + 1 = j.val := by simpa [Fin.val_succ] using congrArg Fin.val hpsucc
    have hk (k : Fin N) :
        (∑ r : Fin n, stackNoiseMat A N (t, i) (k, r) * diffStateMatPos A N (k, r) (j, s)) =
          (if k = p then stackNoiseMat A N (t, i) (p, s) else 0) +
            (if k.val = j.val then
              -∑ r : Fin n, stackNoiseMat A N (t, i) (k, r) * A r s else 0) := by
      by_cases h1 : j = k.succ
      · have hkp : k = p := Fin.ext (by
          have := congrArg Fin.val h1; simp only [Fin.val_succ] at this; omega)
        subst hkp
        have hne_pj : ¬ p.val = j.val := by omega
        have hd (r : Fin n) : diffStateMatPos A N (p, r) (j, s) = if r = s then 1 else 0 := by
          rw [diffStateMatPos, Matrix.of_apply, ite_eq_left h1]
        simp [hd, hne_pj]
      · have hkp : k ≠ p := fun h ↦ h1 (by rw [h, hpsucc])
        by_cases h2 : j = k.castSucc
        · have hkj : k.val = j.val := (congrArg Fin.val h2).symm
          have hd (r : Fin n) : diffStateMatPos A N (k, r) (j, s) = -A r s := by
            rw [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_left ⟨hjpos, h2⟩]
          simp [hd, hkp, hkj, Finset.sum_neg_distrib]
        · have hkj : k.val ≠ j.val := fun h ↦ h2 (Fin.ext h.symm)
          have h2' : ¬ (0 < j.val ∧ j = k.castSucc) := fun h ↦ h2 h.2
          simp only [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_right h2',
            mul_zero, Finset.sum_const_zero, ite_eq_right hkp, ite_eq_right hkj, add_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ p, ite_eq_left (Finset.mem_univ p)]
    by_cases hjt : j.val < t.val
    · have hjN : j.val < N := lt_of_lt_of_le hjt (Nat.lt_succ_iff.mp t.isLt)
      let k₀ : Fin N := ⟨j.val, hjN⟩
      have hsecond :
          (∑ k : Fin N, if k.val = j.val then -∑ r : Fin n, stackNoiseMat A N (t, i) (k, r) * A r s
            else 0) = -∑ r : Fin n, stackNoiseMat A N (t, i) (k₀, r) * A r s := by
        have hk' (k : Fin N) :
            (if k.val = j.val then -∑ r : Fin n, stackNoiseMat A N (t, i) (k, r) * A r s else 0) =
              if k = k₀ then -∑ r : Fin n, stackNoiseMat A N (t, i) (k₀, r) * A r s else 0 := by
          by_cases heq : k = k₀
          · subst heq; simp [k₀]
          · have hne : k.val ≠ j.val := fun h ↦ heq (Fin.ext h)
            simp [heq, hne]
        rw [Finset.sum_congr rfl fun k _ ↦ hk' k, Finset.sum_ite_eq' Finset.univ k₀,
          ite_eq_left (Finset.mem_univ k₀)]
      have hne_ti : ¬ (t, i) = (j, s) := fun h ↦
        (Nat.ne_of_lt hjt) (congrArg Fin.val (Prod.ext_iff.mp h).1).symm
      have hp_lt : p.val < t.val := by omega
      have hk₀_lt : k₀.val < t.val := hjt
      have hexp : t.val - 1 - p.val = (t.val - 1 - j.val) + 1 := by omega
      have hp_val : stackNoiseMat A N (t, i) (p, s) = (A ^ (t.val - 1 - p.val)) i s := by
        rw [stackNoiseMat_apply, ite_eq_left hp_lt]
      have hk₀_val (r : Fin n) :
          stackNoiseMat A N (t, i) (k₀, r) = (A ^ (t.val - 1 - j.val)) i r := by
        rw [stackNoiseMat_apply, ite_eq_left hk₀_lt]
      rw [hsecond, ite_eq_right hne_ti, hp_val]
      simp_rw [hk₀_val]
      rw [hexp, pow_succ, ← Matrix.mul_apply]
      ring
    · have hzero2 :
          (∑ k : Fin N, if k.val = j.val then -∑ r : Fin n, stackNoiseMat A N (t, i) (k, r) * A r s
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hkj
        · have hnot : ¬ k.val < t.val := by omega
          simp [stackNoiseMat_apply, hnot]
        · rfl
      rw [hzero2, add_zero]
      by_cases heq : j = t
      · subst heq
        have hp_lt : p.val < j.val := by omega
        have hexp : j.val - 1 - p.val = 0 := by omega
        simp [stackNoiseMat_apply, hp_lt, hexp, Matrix.one_apply]
      · have hne_val : j.val ≠ t.val := fun h ↦ heq (Fin.ext h)
        have hnot_p : ¬ p.val < t.val := by omega
        have hne_ti : ¬ (t, i) = (j, s) := fun h ↦ heq (Prod.ext_iff.mp h).1.symm
        simp [stackNoiseMat_apply, hnot_p, hne_ti]

private lemma mul_stackNoiseMat_mul_diffStateMatPos {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hK₀ : ∀ (t : Fin N) r s, K (t, r) (0, s) = 0) :
    K * (stackNoiseMat A N * diffStateMatPos A N) = K := by
  ext ⟨t, r⟩ ⟨j, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm (j' : Fin (N + 1)) (u : Fin n) :
      K (t, r) (j', u) * (stackNoiseMat A N * diffStateMatPos A N) (j', u) (j, s) =
        if j.val = 0 then 0 else if (j', u) = (j, s) then K (t, r) (j, s) else 0 := by
    rw [stackNoiseMat_mul_diffStateMatPos]
    split_ifs <;> simp_all
  simp_rw [hterm]
  by_cases hj0 : j.val = 0
  · have hj_zero : j = 0 := Fin.ext hj0
    subst hj_zero
    simp only [Fin.val_zero, ↓reduceIte, Finset.sum_const_zero]
    exact (hK₀ t r s).symm
  · simp only [hj0, ↓reduceIte, Prod.mk.injEq]
    have hj' (j' : Fin (N + 1)) :
        (∑ u : Fin n, if j' = j ∧ u = s then K (t, r) (j, s) else 0) =
          if j' = j then K (t, r) (j, s) else 0 := by
      by_cases hjj : j' = j <;> simp [hjj]
    simp [hj']

private lemma mul_stackNoiseMat_mul_initStateMat {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin N × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hK₀ : ∀ (t : Fin N) r s, K (t, r) (0, s) = 0) :
    K * (stackNoiseMat A N * initStateMat A N) = K * stackStateInitMat A N := by
  ext ⟨t, r⟩ s
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hj0 : j.val = 0
  · have hj_zero : j = 0 := Fin.ext hj0
    subst hj_zero
    simp [hK₀ t r u]
  · congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    have hk (k : Fin N) :
        (∑ v : Fin n, stackNoiseMat A N (j, u) (k, v) * initStateMat A N (k, v) s) =
          if k.val = 0 then ∑ v : Fin n, (A ^ (j.val - 1)) u v * A v s else 0 := by
      by_cases hk0 : k.val = 0
      · simp [initStateMat, hk0, stackNoiseMat_apply, hpos]
      · simp [initStateMat, hk0]
    have hN : 0 < N := by omega
    let k₀ : Fin N := ⟨0, hN⟩
    have hk' (k : Fin N) :
        (if k.val = 0 then ∑ v : Fin n, (A ^ (j.val - 1)) u v * A v s else 0) =
          if k = k₀ then ∑ v : Fin n, (A ^ (j.val - 1)) u v * A v s else 0 := by
      by_cases heq : k = k₀
      · subst heq; simp [k₀]
      · have hne : k.val ≠ 0 := fun h ↦ heq (Fin.ext h)
        simp [heq, hne]
    rw [Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_congr rfl fun k _ ↦ hk' k,
      Finset.sum_ite_eq' Finset.univ k₀, ite_eq_left (Finset.mem_univ k₀), ← Matrix.mul_apply,
      ← pow_succ, Nat.sub_add_cancel hpos, stackStateInitMat_apply]

private lemma isStrictlyBlockLowerTriangular_neg {N m n : ℕ}
    {M : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ}
    (hM : IsStrictlyBlockLowerTriangular M) :
    IsStrictlyBlockLowerTriangular (-M) := by
  rw [isStrictlyBlockLowerTriangular_def] at hM ⊢
  intro t i hti j₁ j₂
  simp [hM t i hti j₁ j₂]

private lemma isStrictlyBlockLowerTriangular_mul_diagInputMat {N m n p : ℕ}
    {G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ}
    (hG : IsStrictlyBlockLowerTriangular G) (M : Matrix (Fin n) (Fin p) ℝ) :
    IsStrictlyBlockLowerTriangular (G * diagInputMat M N) := by
  rw [isStrictlyBlockLowerTriangular_def] at hG ⊢
  intro t i hti j₁ j₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hqi : q = i
  · subst hqi; rw [hG t q hti j₁ u, zero_mul]
  · simp [diagInputMat, hqi]

private lemma isUnit_one_add_mul_diagInputMat {N m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ)
    {G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ}
    (hG : IsStrictlyBlockLowerTriangular G) :
    IsUnit (1 + G * diagInputMat B N) := by
  rw [show (1 + G * diagInputMat B N) = 1 - (-(G * diagInputMat B N)) by abel]
  exact isUnit_one_sub_of_isStrictlyBlockLowerTriangular
    (isStrictlyBlockLowerTriangular_neg (isStrictlyBlockLowerTriangular_mul_diagInputMat hG B))

private lemma isCausalStateGain_mul_diffStateMatPos {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ}
    (hP : IsStrictlyBlockLowerTriangular P) :
    IsCausalStateGain (P * diffStateMatPos A N) := by
  rw [isStrictlyBlockLowerTriangular_def] at hP
  rw [isCausalStateGain_def]
  intro t j htj r s
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases htk : t.val ≤ k.val
  · rw [hP t k htk r u, zero_mul]
  · have h1 : j ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have h2 : ¬ (0 < j.val ∧ j = k.castSucc) := fun h ↦ by
      have := congrArg Fin.val h.2; simp at this; omega
    rw [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_right h2, mul_zero]

private lemma mul_diffStateMatPos_zero_init {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ)
    (t : Fin N) (r : Fin m) (s : Fin n) :
    (P * diffStateMatPos A N) (t, r) (0, s) = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  have h1 : (0 : Fin (N + 1)) ≠ k.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have h2 : ¬ (0 < (0 : Fin (N + 1)).val ∧ (0 : Fin (N + 1)) = k.castSucc) := by simp
  rw [diffStateMatPos, Matrix.of_apply, ite_eq_right h1, ite_eq_right h2, mul_zero]

/-- Inverse Goulart--Kerrigan--Maciejowski map sending a causal disturbance-feedback policy
`(G, d)` in `causalPolicySubspace N m n` to its canonical normalized affine state-feedback policy
`(K, c)` in `stateFeedbackSubspace N m n`. -/
def disturbanceToStatePolicy {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : causalPolicySubspace N m n) : stateFeedbackSubspace N m n :=
  let Uinv := (1 + θ.1.1 * diagInputMat B N)⁻¹
  let P := Uinv * θ.1.1
  ⟨(P * diffStateMatPos A N,
      Uinv.toEuclideanLin (θ.1.2 - (θ.1.1 * initStateMat A N).toEuclideanLin x₀)), by
    rw [mem_stateFeedbackSubspace]
    have hG : IsStrictlyBlockLowerTriangular θ.1.1 := mem_causalPolicySubspace.mp θ.2
    have hinv : ∀ t i : Fin N, t.val < i.val → ∀ r s, Uinv (t, r) (i, s) = 0 := by
      have heq :
          (1 + θ.1.1 * diagInputMat B N)⁻¹ = (1 - (-(θ.1.1 * diagInputMat B N)))⁻¹ := by
        rw [sub_neg_eq_add]
      dsimp only [Uinv]
      rw [heq]
      exact isBlockLowerTriangular_inv_one_sub
        (isStrictlyBlockLowerTriangular_neg
          (isStrictlyBlockLowerTriangular_mul_diagInputMat hG B))
    have hP : IsStrictlyBlockLowerTriangular P :=
      isStrictlyBlockLowerTriangular_mul_left_lower hinv hG
    exact ⟨isCausalStateGain_mul_diffStateMatPos A hP,
      mul_diffStateMatPos_zero_init A P⟩⟩

/-- Left inverse identity of the Goulart--Kerrigan--Maciejowski correspondence:
`disturbanceToStatePolicy` recovers any normalized causal state-feedback policy `(K, c)`. -/
theorem disturbanceToStatePolicy_stateToDisturbancePolicy {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (κ : stateFeedbackSubspace N m n) :
    disturbanceToStatePolicy A B x₀ (stateToDisturbancePolicy A B x₀
        ⟨κ.1, mem_causalStateFeedbackSubspace.mpr (mem_stateFeedbackSubspace.mp κ.2).1⟩) =
      κ := by
  rcases κ with ⟨⟨K, c⟩, hκ⟩
  obtain ⟨hK, hK₀⟩ := mem_stateFeedbackSubspace.mp hκ
  set V := 1 - K * stackControlMat A B N
  have hV_unit : IsUnit V := isUnit_one_sub_of_isStrictlyBlockLowerTriangular
    (isStrictlyBlockLowerTriangular_stateGain_mul_stackControlMat A B hK)
  have hV_mul : V * V⁻¹ = 1 :=
    Matrix.mul_nonsing_inv V (by simpa [Matrix.isUnit_iff_isUnit_det] using hV_unit)
  have hV_inv : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul V (by simpa [Matrix.isUnit_iff_isUnit_det] using hV_unit)
  set G := V⁻¹ * (K * stackNoiseMat A N)
  set d := V⁻¹.toEuclideanLin ((K * stackStateInitMat A N).toEuclideanLin x₀ + c)
  have hU_eq : 1 + G * diagInputMat B N = V⁻¹ := by
    calc 1 + G * diagInputMat B N
        = 1 + V⁻¹ * (K * (stackNoiseMat A N * diagInputMat B N)) := by
          simp only [G, Matrix.mul_assoc]
      _ = 1 + V⁻¹ * (K * stackControlMat A B N) := by
          rw [stackNoiseMat_mul_diagInputMat]
      _ = V⁻¹ * V + V⁻¹ * (K * stackControlMat A B N) := by
          rw [hV_inv]
      _ = V⁻¹ * (V + K * stackControlMat A B N) := by rw [← Matrix.mul_add]
      _ = V⁻¹ * 1 := by rw [show V + K * stackControlMat A B N = 1 by dsimp only [V]; abel]
      _ = V⁻¹ := Matrix.mul_one _
  have hUinv_eq : (1 + G * diagInputMat B N)⁻¹ = V := by
    rw [hU_eq]
    exact Matrix.inv_eq_right_inv hV_inv
  have hP_eq : (1 + G * diagInputMat B N)⁻¹ * G = K * stackNoiseMat A N := by
    rw [hUinv_eq, show G = V⁻¹ * (K * stackNoiseMat A N) from rfl, ← Matrix.mul_assoc, hV_mul,
      Matrix.one_mul]
  apply Subtype.ext
  apply Prod.ext
  · change ((1 + G * diagInputMat B N)⁻¹ * G) * diffStateMatPos A N = K
    rw [hP_eq, Matrix.mul_assoc, mul_stackNoiseMat_mul_diffStateMatPos A hK₀]
  · change (1 + G * diagInputMat B N)⁻¹.toEuclideanLin
        (d - (G * initStateMat A N).toEuclideanLin x₀) = c
    rw [hUinv_eq, map_sub, ← toEuclideanLin_mul_apply, hV_mul, toEuclideanLin_one_apply,
      ← toEuclideanLin_mul_apply]
    have hV_G : V * (G * initStateMat A N) = K * stackStateInitMat A N := by
      calc V * (G * initStateMat A N)
          = (V * G) * initStateMat A N := (Matrix.mul_assoc _ _ _).symm
        _ = (K * stackNoiseMat A N) * initStateMat A N := by
          rw [show V * G = K * stackNoiseMat A N by
            rw [show G = V⁻¹ * (K * stackNoiseMat A N) from rfl, ← Matrix.mul_assoc, hV_mul,
              Matrix.one_mul]]
        _ = K * (stackNoiseMat A N * initStateMat A N) := Matrix.mul_assoc _ _ _
        _ = K * stackStateInitMat A N := mul_stackNoiseMat_mul_initStateMat A hK₀
    rw [hV_G]
    abel

/-- Right inverse identity of the Goulart--Kerrigan--Maciejowski correspondence:
`stateToDisturbancePolicy` recovers any causal disturbance-feedback policy `(G, d)`. -/
theorem stateToDisturbancePolicy_disturbanceToStatePolicy {N m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (θ : causalPolicySubspace N m n) :
    stateToDisturbancePolicy A B x₀
        ⟨(disturbanceToStatePolicy A B x₀ θ).1,
          mem_causalStateFeedbackSubspace.mpr
            (mem_stateFeedbackSubspace.mp (disturbanceToStatePolicy A B x₀ θ).2).1⟩ =
      θ := by
  rcases θ with ⟨⟨G, d⟩, hθ⟩
  have hG : IsStrictlyBlockLowerTriangular G := mem_causalPolicySubspace.mp hθ
  set U := 1 + G * diagInputMat B N
  have hU_unit : IsUnit U := isUnit_one_add_mul_diagInputMat B hG
  have hU_mul : U * U⁻¹ = 1 :=
    Matrix.mul_nonsing_inv U (by simpa [Matrix.isUnit_iff_isUnit_det] using hU_unit)
  have hU_inv : U⁻¹ * U = 1 :=
    Matrix.nonsing_inv_mul U (by simpa [Matrix.isUnit_iff_isUnit_det] using hU_unit)
  set P := U⁻¹ * G
  set K := P * diffStateMatPos A N
  set c := U⁻¹.toEuclideanLin (d - (G * initStateMat A N).toEuclideanLin x₀)
  have hV_eq : 1 - K * stackControlMat A B N = U⁻¹ := by
    have hKB : K * stackControlMat A B N = P * diagInputMat B N := by
      rw [show K = P * diffStateMatPos A N from rfl, Matrix.mul_assoc,
        diffStateMatPos_mul_stackControlMat]
    rw [hKB]
    calc 1 - P * diagInputMat B N
        = U⁻¹ * U - U⁻¹ * (G * diagInputMat B N) := by
          rw [hU_inv, show P = U⁻¹ * G from rfl, Matrix.mul_assoc]
      _ = U⁻¹ * (U - G * diagInputMat B N) := (Matrix.mul_sub _ _ _).symm
      _ = U⁻¹ * 1 := by rw [show U - G * diagInputMat B N = 1 by dsimp only [U]; abel]
      _ = U⁻¹ := Matrix.mul_one _
  have hVinv_eq : (1 - K * stackControlMat A B N)⁻¹ = U := by
    rw [hV_eq]
    exact Matrix.inv_eq_right_inv hU_inv
  apply Subtype.ext
  apply Prod.ext
  · change (1 - K * stackControlMat A B N)⁻¹ * (K * stackNoiseMat A N) = G
    rw [hVinv_eq, show K = P * diffStateMatPos A N from rfl, Matrix.mul_assoc,
      diffStateMatPos_mul_stackNoiseMat, Matrix.mul_one, show P = U⁻¹ * G from rfl,
      ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  · change (1 - K * stackControlMat A B N)⁻¹.toEuclideanLin
        ((K * stackStateInitMat A N).toEuclideanLin x₀ + c) = d
    rw [hVinv_eq, show K = P * diffStateMatPos A N from rfl, Matrix.mul_assoc,
      diffStateMatPos_mul_stackStateInitMat, show P = U⁻¹ * G from rfl, Matrix.mul_assoc,
      toEuclideanLin_mul_apply,
      show c = U⁻¹.toEuclideanLin (d - (G * initStateMat A N).toEuclideanLin x₀) from rfl,
      ← map_add, ← toEuclideanLin_mul_apply, hU_mul, toEuclideanLin_one_apply]
    abel

/-- Explicit Goulart--Kerrigan--Maciejowski nonlinear bijection between the canonical normalized
affine state-feedback subspace `stateFeedbackSubspace N m n` and the causal disturbance-feedback
subspace `causalPolicySubspace N m n`. -/
def goulartEquiv {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    stateFeedbackSubspace N m n ≃ causalPolicySubspace N m n where
  toFun κ := stateToDisturbancePolicy A B x₀
    ⟨κ.1, mem_causalStateFeedbackSubspace.mpr (mem_stateFeedbackSubspace.mp κ.2).1⟩
  invFun := disturbanceToStatePolicy A B x₀
  left_inv := disturbanceToStatePolicy_stateToDisturbancePolicy A B x₀
  right_inv := stateToDisturbancePolicy_disturbanceToStatePolicy A B x₀

/-- Forward application formula for `goulartEquiv`. -/
@[simp, grind =]
theorem goulartEquiv_apply {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (κ : stateFeedbackSubspace N m n) :
    goulartEquiv A B x₀ κ =
      stateToDisturbancePolicy A B x₀
        ⟨κ.1, mem_causalStateFeedbackSubspace.mpr (mem_stateFeedbackSubspace.mp κ.2).1⟩ := rfl

/-- Inverse application formula for `goulartEquiv`. -/
@[simp, grind =]
theorem goulartEquiv_symm_apply {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : causalPolicySubspace N m n) :
    (goulartEquiv A B x₀).symm θ = disturbanceToStatePolicy A B x₀ θ := rfl

/-- `disturbanceToStatePolicy` produces the identical closed-loop control vector for every noise
vector `wBar`. -/
theorem disturbanceToStatePolicy_closedLoopControl {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : causalPolicySubspace N m n) (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    stateFeedbackClosedLoopControl A B x₀
        (disturbanceToStatePolicy A B x₀ θ).1.1 (disturbanceToStatePolicy A B x₀ θ).1.2 wBar =
      closedLoopControl θ.1 wBar := by
  let κ' : causalStateFeedbackSubspace N m n :=
    ⟨(disturbanceToStatePolicy A B x₀ θ).1,
      mem_causalStateFeedbackSubspace.mpr
        (mem_stateFeedbackSubspace.mp (disturbanceToStatePolicy A B x₀ θ).2).1⟩
  have h1 := stateToDisturbancePolicy_closedLoopControl A B x₀ κ' wBar
  have hinv : stateToDisturbancePolicy A B x₀ κ' = θ :=
    stateToDisturbancePolicy_disturbanceToStatePolicy A B x₀ θ
  rw [hinv] at h1
  exact h1.symm

/-- `disturbanceToStatePolicy` produces the identical closed-loop state vector for every noise
vector `wBar`. -/
theorem disturbanceToStatePolicy_closedLoopState {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (θ : causalPolicySubspace N m n) (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    stateFeedbackClosedLoopState A B x₀
        (disturbanceToStatePolicy A B x₀ θ).1.1 (disturbanceToStatePolicy A B x₀ θ).1.2 wBar =
      closedLoopState A B x₀ θ.1 wBar := by
  rw [stateFeedbackClosedLoopState_def, disturbanceToStatePolicy_closedLoopControl,
    closedLoopState_eq_stackState]

/-- Nontrivial two-stage witness establishing joint inhabitation of `causalPolicySubspace`,
`stateFeedbackSubspace`, and exact trajectory preservation under `goulartEquiv` with nonzero
feedback gains and nontrivial noise response. -/
theorem exists_causalPolicy_goulartEquiv_nontrivial_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (θ : causalPolicySubspace 2 1 1)
      (κ : stateFeedbackSubspace 2 1 1) (wBar : EuclideanSpace ℝ (Fin 2 × Fin 1)),
      goulartEquiv A B x₀ κ = θ ∧ θ.1.1 ≠ 0 ∧ κ.1.1 ≠ 0 ∧
        stateFeedbackClosedLoopControl A B x₀ κ.1.1 κ.1.2 wBar = closedLoopControl θ.1 wBar ∧
        stateFeedbackClosedLoopState A B x₀ κ.1.1 κ.1.2 wBar = closedLoopState A B x₀ θ.1 wBar ∧
        closedLoopControl θ.1 wBar (1, 0) ≠ closedLoopControl θ.1 0 (1, 0) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let G : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1.val = 1 ∧ q.1.val = 0 then 2 else 0
  have hG : IsStrictlyBlockLowerTriangular G := by
    rw [isStrictlyBlockLowerTriangular_def]
    intro t i hti j₁ j₂
    have hnot : ¬ (t.val = 1 ∧ i.val = 0) := by omega
    dsimp only [G]
    rw [Matrix.of_apply, ite_eq_right hnot]
  let d : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    WithLp.toLp 2 fun p ↦ if p.1.val = 0 then 1 else 0
  let θ : causalPolicySubspace 2 1 1 := ⟨(G, d), mem_causalPolicySubspace.mpr hG⟩
  let κ := (goulartEquiv A B x₀).symm θ
  let wBar : EuclideanSpace ℝ (Fin 2 × Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  have hbij : goulartEquiv A B x₀ κ = θ := (goulartEquiv A B x₀).apply_symm_apply θ
  have hG_ne : θ.1.1 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ ↦ M (1, 0) (0, 0)) h0
    simp [θ, G] at hv
  have hK_ne : κ.1.1 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun p : causalPolicySubspace 2 1 1 ↦ p.1.1 (1, 0) (0, 0)) hbij
    rw [goulartEquiv_apply] at hv
    simp [stateToDisturbancePolicy, h0, θ, G] at hv
  have hctrl_ne : closedLoopControl θ.1 wBar (1, 0) ≠ closedLoopControl θ.1 0 (1, 0) := by
    have hw1 : closedLoopControl θ.1 wBar (1, 0) = 2 := by
      rw [closedLoopControl_apply, toEuclideanLin_eval]
      simp [θ, G, d, wBar, Fintype.sum_prod_type]
    have hw0 : closedLoopControl θ.1 0 (1, 0) = 0 := by
      rw [closedLoopControl_apply]
      simp [θ, d]
    linarith
  exact ⟨A, B, x₀, θ, κ, wBar, hbij, hG_ne, hK_ne,
    disturbanceToStatePolicy_closedLoopControl A B x₀ θ wBar,
    disturbanceToStatePolicy_closedLoopState A B x₀ θ wBar, hctrl_ne⟩

end GoulartBijection

end Papers.arxiv_0905_3447
