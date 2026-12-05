module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikraman Arvind, Srikanth Srinivasan, "The
   Remote Point Problem, Small Bias Space, and Expanding Generator Sets", arXiv:0909.5313,
   https://arxiv.org/abs/0909.5313. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0909_5313.ZModMatrixNC2

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel `NC^2` Berkowitz Characteristic Polynomial over `(ZMod p)[t]/(t^D)`

This module implements `berkowitzCharpolyStage`: computing `berkowitzVec` (all coefficients of
`charpoly`) of an `N n × N n` matrix over `TruncPoly p (D n)` in `NC^2`, using
`truncPolyMatProdStage` both for the quadratic forms
`r_s · M_s ^ t · c_s = (A * I_{>s} * M_s ^ t * A)_{s, s}` and for the product of padded Berkowitz
Toeplitz matrices, together with algebraic identities (`berkowitz_quad_eq_prod_entry`,
`cayley_hamilton_inv_eq`) and `NC^2` depth helpers reused by `MatrixInvRankNC2`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix
open scoped Polynomial

/-! ### Algebraic Identities and `NC^2` Depth Helpers -/

section AlgebraicHelpers

/-- 1-bit Boolean NOT truth-table stage. -/
def boolNotStage : StageSpec :=
  StageSpec.ofTruthTable (wIn := 1) (wOut := 1) fun v _ ↦ !v ⟨0, by omega⟩

theorem inLen_boolNotStage : boolNotStage.inLen = fun _ ↦ 1 := StageSpec.inLen_ofTruthTable _
theorem outLen_boolNotStage : boolNotStage.outLen = fun _ ↦ 1 := StageSpec.outLen_ofTruthTable _
theorem depthBound_boolNotStage : ∃ C : ℕ, ∀ n, boolNotStage.depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem eval_boolNotStage (n : ℕ) (x : ℕ → Bool) :
    boolNotStage.eval n x 0 = !x 0 := by
  unfold boolNotStage
  rw [StageSpec.eval_ofTruthTable _ n x (by omega)]

/-- Every `Nat.clog 2 (max 2 (P n))` with `P n ≤ (n + 2) ^ d` is bounded by `C * (Nat.log 2 n + 1)`.
-/
theorem clog2_max2_le_of_poly {P : ℕ → ℕ} (hP : ∃ d, ∀ n, P n ≤ (n + 2) ^ d) :
    ∃ C : ℕ, ∀ n, Nat.clog 2 (max 2 (P n)) ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨d, hd⟩ := hP
  refine ⟨3 * d + 2, fun n ↦ ?_⟩
  have hn2 : n + 2 ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have h2 : 2 ≤ 2 ^ (Nat.log 2 n + 1) :=
      le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow : 2 ^ (2 * (Nat.log 2 n + 1)) = 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := by
      rw [two_mul, pow_add]
    nlinarith
  have hmax_le : max 2 (P n) ≤ 2 ^ ((3 * d + 2) * (Nat.log 2 n + 1)) := by
    have h1 : 2 ≤ 2 ^ ((3 * d + 2) * (Nat.log 2 n + 1)) :=
      le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have h2 : P n ≤ 2 ^ ((3 * d + 2) * (Nat.log 2 n + 1)) := by
      calc P n ≤ (n + 2) ^ d := hd n
        _ ≤ (2 ^ (2 * (Nat.log 2 n + 1))) ^ d := Nat.pow_le_pow_left hn2 d
        _ = 2 ^ (2 * d * (Nat.log 2 n + 1)) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ ((3 * d + 2) * (Nat.log 2 n + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    exact max_le h1 h2
  exact (Nat.clog_le_iff_le_pow one_lt_two).mpr hmax_le

/-- Depth of `zmodSumStage` is `O(log n + 1)`. -/
theorem depth_zmodSumStage_le (q : ℕ) (M : ℕ → ℕ) (hM_poly hM_space) :
    ∃ C : ℕ, ∀ n, (zmodSumStage q M hM_poly hM_space).depthBound n ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨C1, hC1⟩ := clog2_max2_le_of_poly hM_poly
  obtain ⟨Ca, hCa⟩ := depthBound_zmodAddStage q
  refine ⟨2 + C1 * (Ca + 1), fun n ↦ ?_⟩
  rw [depthBound_zmodSumStage]
  have hA : (zmodAddStage q).depthBound n = Ca := hCa n
  rw [hA]
  have h1 := hC1 n
  have hmul : Nat.clog 2 (max 2 (M n)) * (Ca + 1) ≤ C1 * (Nat.log 2 n + 1) * (Ca + 1) :=
    Nat.mul_le_mul_right _ h1
  nlinarith

/-- Depth of `boolTreeStage` is `O(log n + 1)`. -/
theorem depth_boolTreeStage_le (isOr : Bool) (M : ℕ → ℕ) (hM_poly hM_space) :
    ∃ C : ℕ, ∀ n, (boolTreeStage isOr M hM_poly hM_space).depthBound n ≤
      C * (Nat.log 2 n + 1) := by
  obtain ⟨C1, hC1⟩ := clog2_max2_le_of_poly hM_poly
  obtain ⟨Co, hCo⟩ := depthBound_boolOrStage
  obtain ⟨Ca, hCa⟩ := depthBound_boolAndStage
  refine ⟨2 + C1 * (max Co Ca + 1), fun n ↦ ?_⟩
  rw [depthBound_boolTreeStage]
  have hcomb : (if isOr then boolOrStage else boolAndStage).depthBound n ≤ max Co Ca := by
    cases isOr
    · simp only [Bool.false_eq_true, ↓reduceIte, hCa n]; exact le_max_right _ _
    · simp only [↓reduceIte, hCo n]; exact le_max_left _ _
  have h1 := hC1 n
  have hmul : Nat.clog 2 (max 2 (M n)) *
      ((if isOr then boolOrStage else boolAndStage).depthBound n + 1) ≤
      C1 * (Nat.log 2 n + 1) * (max Co Ca + 1) :=
    Nat.mul_le_mul h1 (Nat.add_le_add_right hcomb 1)
  nlinarith

/-- Depth of `zmodMatMulStage` is `O(log n + 1)`. -/
theorem depth_zmodMatMulStage_le (q : ℕ) (R K C : ℕ → ℕ)
    (hR_poly hR_space hK_poly hK_space hC_poly hC_space) :
    ∃ D0 : ℕ, ∀ n,
      (zmodMatMulStage q R K C hR_poly hR_space hK_poly hK_space hC_poly hC_space).depthBound n ≤
        D0 * (Nat.log 2 n + 1) := by
  obtain ⟨Cm, hCm⟩ := depthBound_zmodMulStage q
  obtain ⟨Cs, hCs⟩ := depth_zmodSumStage_le q K hK_poly hK_space
  refine ⟨1 + Cm + Cs, fun n ↦ ?_⟩
  rw [depthBound_zmodMatMulStage]
  have hm : (zmodMulStage q).depthBound n = Cm := hCm n
  have hs := hCs n
  rw [hm]; nlinarith

/-- Depth of `truncPolyMatMulStage` is `O(log n + 1)`. -/
theorem depth_truncPolyMatMulStage_le (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    ∃ C0 : ℕ, ∀ n,
      (truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space).depthBound n ≤
        C0 * (Nat.log 2 n + 1) := by
  obtain ⟨Cm, hCm⟩ := depthBound_zmodMulStage p
  obtain ⟨Cs, hCs⟩ := depth_zmodSumStage_le p (fun m ↦ N m * D m) (poly_mul hN_poly hD_poly)
    (budget_natMul hN_space hD_space)
  refine ⟨1 + Cm + Cs, fun n ↦ ?_⟩
  rw [depthBound_truncPolyMatMulStage]
  have hm : (zmodMulStage p).depthBound n = Cm := hCm n
  have hs := hCs n
  rw [hm]; nlinarith

/-- Depth of `truncPolyMatProdStage` is `O((log n + 1) ^ 2)`. -/
theorem depth_truncPolyMatProdStage_le (p : ℕ) (N D L : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space hL_poly hL_space) :
    ∃ C0 : ℕ, ∀ n,
      (truncPolyMatProdStage p N D L hN_poly hN_space hD_poly hD_space hL_poly hL_space).depthBound
        n ≤ C0 * (Nat.log 2 n + 1) ^ 2 := by
  obtain ⟨C1, hC1⟩ := clog2_max2_le_of_poly hL_poly
  obtain ⟨C2, hC2⟩ := depth_truncPolyMatMulStage_le p N D hN_poly hN_space hD_poly hD_space
  refine ⟨2 + C1 * (C2 + 1), fun n ↦ ?_⟩
  rw [depthBound_truncPolyMatProdStage]
  have h1 := hC1 n
  have h2 := hC2 n
  have hmul : Nat.clog 2 (max 2 (L n)) *
      ((truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space).depthBound n + 1) ≤
      (C1 * (Nat.log 2 n + 1)) * ((C2 + 1) * (Nat.log 2 n + 1)) :=
    Nat.mul_le_mul h1 (by nlinarith)
  have hsq : (C1 * (Nat.log 2 n + 1)) * ((C2 + 1) * (Nat.log 2 n + 1)) =
      C1 * (C2 + 1) * (Nat.log 2 n + 1) ^ 2 := by ring
  have hpos : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  nlinarith

/-- **Quadratic-form product identity**: for any `N × N` matrix `A` over a `CommRing`, `s : Fin N`,
and `t : ℕ`, the `(s, s)` entry of `A * (I_{>s} * M_s ^ t) * A` equals the Berkowitz quadratic form
`r_s ⬝ᵥ (subM_s ^ t *ᵥ c_s)`. -/
theorem berkowitz_quad_eq_prod_entry {R : Type*} [CommRing R] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (s : Fin N) (t : ℕ) :
    let Igt : Matrix (Fin N) (Fin N) R := fun i j ↦ if i = j ∧ s.val < i.val then 1 else 0
    let Ms : Matrix (Fin N) (Fin N) R :=
      fun i j ↦ if s.val < i.val ∧ s.val < j.val then A i j else 0
    let m : ℕ := N - 1 - s.val
    let subA : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      fun a b ↦ A ⟨s.val + a.val, by omega⟩ ⟨s.val + b.val, by omega⟩
    (A * (Igt * Ms ^ t) * A) s s =
      (fun a : Fin m ↦ subA 0 a.succ) ⬝ᵥ
        ((subA.submatrix Fin.succ Fin.succ) ^ t *ᵥ fun a : Fin m ↦ subA a.succ 0) := by
  intro Igt Ms m subA
  let subM : Matrix (Fin m) (Fin m) R := subA.submatrix Fin.succ Fin.succ
  have hMs_zero : ∀ x b : Fin N, ¬(s.val < x.val ∧ s.val < b.val) → Ms x b = 0 := by
    intro x b h
    change (if s.val < x.val ∧ s.val < b.val then A x b else 0) = 0
    simp only [h, ↓reduceIte]
  have hpow : ∀ (k : ℕ) (a b : Fin N),
      (Igt * Ms ^ k) a b =
        if ha : s.val < a.val then
          if hb : s.val < b.val then
            (subM ^ k) ⟨a.val - s.val - 1, by omega⟩ ⟨b.val - s.val - 1, by omega⟩
          else 0
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [pow_zero, mul_one]
      dsimp only [Igt]
      by_cases ha : s.val < a.val
      · by_cases hb : s.val < b.val
        · simp only [ha, hb, ↓reduceDIte, and_true]
          by_cases hab : a = b
          · subst hab; simp [Matrix.one_apply_eq]
          · have hne : (⟨a.val - s.val - 1, by omega⟩ : Fin m) ≠ ⟨b.val - s.val - 1, by omega⟩ := by
              intro h; apply hab; apply Fin.ext; have :=
                congrArg Fin.val h; dsimp only at this; omega
            simp [hab, Matrix.one_apply_ne hne]
        · simp only [ha, hb, ↓reduceDIte, and_true]
          have hne : a ≠ b := by intro h; subst h; exact hb ha
          simp [hne]
      · simp [ha]
    | succ k ih =>
      intro a b
      rw [pow_succ, ← mul_assoc, Matrix.mul_apply]
      by_cases ha : s.val < a.val
      · by_cases hb : s.val < b.val
        · simp only [ha, hb, ↓reduceDIte]
          conv_rhs => rw [pow_succ, Matrix.mul_apply]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N ↦ s.val < x.val)]
          have hnot : ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ¬s.val < x.val),
              (Igt * Ms ^ k) a x * Ms x b = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hle : ¬s.val < x.val := (Finset.mem_filter.mp hx).2
              rw [hMs_zero x b (fun h ↦ hle h.1), mul_zero]
          rw [hnot, add_zero]
          refine Finset.sum_bij
            (fun (x : Fin N) hx ↦ (⟨x.val - s.val - 1, by
              have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin m))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ h ↦ Fin.ext (by
              have h1 := (Finset.mem_filter.mp hx₁).2
              have h2 := (Finset.mem_filter.mp hx₂).2
              have hv := congrArg Fin.val h; dsimp only at hv; omega))
            (fun y _ ↦ ⟨⟨s.val + 1 + y.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by dsimp only; omega)⟩)
            fun x hx ↦ ?_
          have hxs : s.val < x.val := (Finset.mem_filter.mp hx).2
          rw [ih a x]
          simp only [ha, hxs, ↓reduceDIte]
          congr 1
          change (if s.val < x.val ∧ s.val < b.val then A x b else 0) =
            A ⟨s.val + (x.val - s.val - 1 + 1), _⟩ ⟨s.val + (b.val - s.val - 1 + 1), _⟩
          simp only [hxs, hb, and_self, ↓reduceIte]
          congr 1 <;> (ext; dsimp only; omega)
        · simp only [ha, hb, ↓reduceDIte]
          exact Finset.sum_eq_zero fun x _ ↦ by rw [hMs_zero x b (fun h ↦ hb h.2), mul_zero]
      · simp only [ha, ↓reduceDIte]
        exact Finset.sum_eq_zero fun x _ ↦ by rw [ih a x]; simp [ha]
  rw [Matrix.mul_apply]
  have hexp : ∀ b : Fin N, (A * (Igt * Ms ^ t)) s b * A b s =
      ∑ a : Fin N, A s a * (Igt * Ms ^ t) a b * A b s := fun b ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ s.val < a.val)]
  have hnotA : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬s.val < a.val),
      ∑ b : Fin N, A s a * (Igt * Ms ^ t) a b * A b s = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [hpow t a b]; simp [(Finset.mem_filter.mp ha).2]
  rw [hnotA, add_zero]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_bij
    (fun (a : Fin N) ha ↦ (⟨a.val - s.val - 1, by
      have := (Finset.mem_filter.mp ha).2; omega⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ h ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; omega))
    (fun y _ ↦ ⟨⟨s.val + 1 + y.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)
    fun a ha ↦ ?_
  have has : s.val < a.val := (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N ↦ s.val < b.val)]
  have hnotB : ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ ¬s.val < b.val),
      A s a * (Igt * Ms ^ t) a b * A b s = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by
      rw [hpow t a b]; simp [has, (Finset.mem_filter.mp hb).2]
  rw [hnotB, add_zero]
  refine Finset.sum_bij
    (fun (b : Fin N) hb ↦ (⟨b.val - s.val - 1, by
      have := (Finset.mem_filter.mp hb).2; omega⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun b₁ hb₁ b₂ hb₂ h ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hb₁).2
      have h2 := (Finset.mem_filter.mp hb₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; omega))
    (fun y _ ↦ ⟨⟨s.val + 1 + y.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)
    fun b hb ↦ ?_
  have hbs : s.val < b.val := (Finset.mem_filter.mp hb).2
  rw [hpow t a b]
  simp only [has, hbs, ↓reduceDIte, mul_assoc]
  congr 1
  · change A s a = A ⟨s.val + 0, _⟩ ⟨s.val + (a.val - s.val - 1 + 1), _⟩
    congr 1; ext; dsimp only; omega
  · congr 1
    change A b s = A ⟨s.val + (b.val - s.val - 1 + 1), _⟩ ⟨s.val + 0, _⟩
    congr 1; ext; dsimp only; omega

/-- **Cayley–Hamilton explicit inverse via Berkowitz coefficients**: over any field `K`, for any
nonsingular `N × N` matrix `M`, the linear combination
`-(c_N)⁻¹ • ∑ k : Fin N, c_k • M ^ (N - 1 - k)` equals `(M.det)⁻¹ • M.adjugate`. -/
theorem cayley_hamilton_inv_eq {K : Type*} [Field K] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) K) (hdet : M.det ≠ 0) :
    let c := berkowitzVec N M;
    (-(c ⟨N, Nat.lt_succ_self N⟩)⁻¹) •
        (∑ k : Fin N, c ⟨k.val, by omega⟩ • M ^ (N - 1 - k.val)) =
      (M.det)⁻¹ • M.adjugate := by
  intro c
  have hcN_eq : c ⟨N, Nat.lt_succ_self N⟩ = M.charpoly.coeff 0 := by
    simpa [c] using berkowitzVec_eq_charpoly_coeff N M ⟨N, Nat.lt_succ_self N⟩
  have hcN_ne : c ⟨N, Nat.lt_succ_self N⟩ ≠ 0 := by
    have hbd := berkowitzDet_eq_det N M
    intro h0
    have hdet0 : M.det = 0 := by
      rw [← hbd]
      change (-1 : K) ^ N * c ⟨N, Nat.lt_succ_self N⟩ = 0
      rw [h0, mul_zero]
    exact hdet hdet0
  let S : Matrix (Fin N) (Fin N) K := ∑ k : Fin N, c ⟨k.val, by omega⟩ • M ^ (N - 1 - k.val)
  let invM : Matrix (Fin N) (Fin N) K := (-(c ⟨N, Nat.lt_succ_self N⟩)⁻¹) • S
  have hM_mul : M * invM = 1 := by
    have hae : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
    have hdeg : M.charpoly.natDegree < N + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
    rw [Polynomial.aeval_eq_sum_range' hdeg M, Finset.sum_range_succ'] at hae
    simp only [pow_zero] at hae
    have hsum_eq : ∑ d ∈ Finset.range N, M.charpoly.coeff (d + 1) • M ^ (d + 1) = M * S := by
      rw [Matrix.mul_sum]
      refine Finset.sum_bij (fun d hd ↦ (⟨N - 1 - d, by
          have := Finset.mem_range.mp hd; omega⟩ : Fin N))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun d₁ hd₁ d₂ hd₂ h ↦ by
          have h1 := Finset.mem_range.mp hd₁
          have h2 := Finset.mem_range.mp hd₂
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (fun k _ ↦ ⟨N - 1 - k.val, Finset.mem_range.mpr (by omega),
          Fin.ext (by dsimp only; omega)⟩)
        fun d hd ↦ ?_
      have hdlt : d < N := Finset.mem_range.mp hd
      have hck : c ⟨N - 1 - d, by omega⟩ = M.charpoly.coeff (d + 1) := by
        have h := berkowitzVec_eq_charpoly_coeff N M ⟨N - 1 - d, by omega⟩
        have hsub : N - (N - 1 - d) = d + 1 := by omega
        simpa [c, hsub] using h
      have hexp : N - 1 - (N - 1 - d) = d := by omega
      rw [hck, hexp, Matrix.mul_smul, ← pow_succ']
    rw [hsum_eq, ← hcN_eq] at hae
    have hMS : M * S = -(c ⟨N, Nat.lt_succ_self N⟩) • (1 : Matrix (Fin N) (Fin N) K) := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hae
    dsimp only [invM]
    rw [Matrix.mul_smul, hMS, smul_smul, neg_mul_neg, inv_mul_cancel₀ hcN_ne, one_smul]
  calc invM = 1 * invM := (Matrix.one_mul invM).symm
    _ = (((M.det)⁻¹ • M.adjugate) * M) * invM := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    _ = ((M.det)⁻¹ • M.adjugate) * (M * invM) := Matrix.mul_assoc _ _ _
    _ = (M.det)⁻¹ • M.adjugate := by rw [hM_mul, Matrix.mul_one]

end AlgebraicHelpers

/-! ### Private Rewire Sub-Stages for `berkowitzCharpolyStage` -/

section BerkowitzSubStages

private def berkQuadPrepStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length)
    (hD_poly : ∃ d, ∀ n, D n ≤ (n + 2) ^ d)
    (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let W (n : ℕ) : ℕ := N n * N n * D n * B
  let Lq (n : ℕ) : ℕ := N n + 3
  have hNN_poly := poly_mul hN_poly hN_poly
  have hNN_space := budget_natMul hN_space hN_space
  have hW_poly := poly_mul (poly_mul hNN_poly hD_poly) (poly_const B)
  have hW_space := budget_natMul (budget_natMul hNN_space hD_space) (budget_const B)
  have hLq_poly := poly_add hN_poly (poly_const 3)
  have hLq_space := budget_natAdd hN_space (budget_const 3)
  StageSpec.rewireConst W (fun n ↦ N n * N n * (Lq n * W n))
    (fun q ↦
      let n := q.1
      let idx := q.2
      if W n = 0 then W n
      else
        let blk := idx / W n
        let loc := idx % W n
        let st := blk / Lq n
        let k := blk % Lq n
        let s := st / N n
        let t := st % N n
        let ijd := loc / B
        let b := loc % B
        let ij := ijd / D n
        let d := ijd % D n
        let i := ij / N n
        let j := ij % N n
        if k = 0 then loc
        else if k = 1 then
          if i = j ∧ s < i ∧ d = 0 ∧ b = 0 ∧ (1 : ZMod p).val = 1 then W n + 1 else W n
        else if k < 2 + t then
          if s < i ∧ s < j then loc else W n
        else if k = 2 + t then loc
        else
          if i = j ∧ d = 0 ∧ b = 0 ∧ (1 : ZMod p).val = 1 then W n + 1 else W n)
    (fun n idx _ ↦ by
      dsimp only
      by_cases hW0 : W n = 0
      · simp only [hW0, ↓reduceIte]; omega
      · simp only [hW0, ↓reduceIte]
        have hloc : idx % W n < W n := Nat.mod_lt _ (by omega)
        split_ifs <;> omega)
    hW_poly (poly_mul hNN_poly (poly_mul hLq_poly hW_poly))
    hW_space (budget_natMul hNN_space (budget_natMul hLq_space hW_space))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hDp := budget_comp_linear hD_space hn
      have hWp := budget_comp_linear hW_space hn
      have hLqp := budget_comp_linear hLq_space hn
      have hblk := budget_natDiv hidx hWp
      have hloc := budget_natMod hidx hWp
      have hst := budget_natDiv hblk hLqp
      have hk := budget_natMod hblk hLqp
      have hs := budget_natDiv hst hNp
      have ht := budget_natMod hst hNp
      have hijd := budget_natDiv hloc (budget_const B)
      have hb := budget_natMod hloc (budget_const B)
      have hij := budget_natDiv hijd hDp
      have hd := budget_natMod hijd hDp
      have hi := budget_natDiv hij hNp
      have hj := budget_natMod hij hNp
      have hW1 := budget_natAdd hWp (budget_const 1)
      have h2t := budget_natAdd (budget_const 2) ht
      have hIgt := budget_boolAnd' (budget_natEq hi hj)
        (budget_boolAnd' (budget_natLt hs hi)
          (budget_boolAnd' (budget_natIsZero hd)
            (budget_boolAnd' (budget_natIsZero hb)
              (budget_const (decide ((1 : ZMod p).val = 1))))))
      have hMs := budget_boolAnd' (budget_natLt hs hi) (budget_natLt hs hj)
      have hId := budget_boolAnd' (budget_natEq hi hj)
        (budget_boolAnd' (budget_natIsZero hd)
          (budget_boolAnd' (budget_natIsZero hb)
            (budget_const (decide ((1 : ZMod p).val = 1)))))
      exact (budget_ite (budget_natIsZero hWp) hWp
        (budget_ite (budget_natIsZero hk) hloc
          (budget_ite (budget_natEq hk (budget_const 1)) (budget_ite hIgt hW1 hWp)
            (budget_ite (budget_natLt hk h2t) (budget_ite hMs hloc hWp)
              (budget_ite (budget_natEq hk h2t) hloc
                (budget_ite hId hW1 hWp)))))).of_enc_eq fun _ ↦ by
        dsimp only [W, Lq]; simp only [decide_eq_true_eq, Bool.and_eq_true])

private theorem inLen_berkQuadPrepStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkQuadPrepStage p N D hN_poly hN_space hD_poly hD_space).inLen =
      fun n ↦ N n * N n * D n * zmodWidth p := StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_berkQuadPrepStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkQuadPrepStage p N D hN_poly hN_space hD_poly hD_space).outLen =
      fun n ↦ N n * N n * ((N n + 3) * (N n * N n * D n * zmodWidth p)) :=
  StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_berkQuadPrepStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) (n : ℕ) :
    (berkQuadPrepStage p N D hN_poly hN_space hD_poly hD_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def berkQuadExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length)
    (hD_poly : ∃ d, ∀ n, D n ≤ (n + 2) ^ d)
    (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let W (n : ℕ) : ℕ := N n * N n * D n * B
  have hB_pos : 0 < B := zmodWidth_pos p
  have hNN_poly := poly_mul hN_poly hN_poly
  have hNN_space := budget_natMul hN_space hN_space
  have hW_poly := poly_mul (poly_mul hNN_poly hD_poly) (poly_const B)
  have hW_space := budget_natMul (budget_natMul hNN_space hD_space) (budget_const B)
  StageSpec.rewireConst (fun n ↦ N n * N n * W n) (fun n ↦ N n * N n * D n * B)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if W n = 0 then N n * N n * W n
      else
        let std := idx / B
        let b := idx % B
        let st := std / D n
        let d := std % D n
        let s := st / N n
        st * W n + ((s * N n + s) * D n + d) * B + b)
    (fun n idx hidx ↦ by
      dsimp only
      by_cases hW0 : W n = 0
      · simp only [hW0, ↓reduceIte]; omega
      · simp only [hW0, ↓reduceIte]
        have hN_pos : 0 < N n := Nat.pos_of_ne_zero fun h ↦ by simp [W, h] at hW0
        have hD_pos : 0 < D n := Nat.pos_of_ne_zero fun h ↦ by simp [W, h] at hW0
        set std := idx / B
        set b := idx % B
        have hb : b < B := Nat.mod_lt _ hB_pos
        have hstd : std < N n * N n * D n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        set st := std / D n
        set d := std % D n
        have hst : st < N n * N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hd : d < D n := Nat.mod_lt _ hD_pos
        have hs : st / N n < N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have h1 : (st / N n + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ hs
        rw [Nat.succ_mul] at h1
        have h2 : (st / N n * N n + st / N n + 1) * D n ≤ N n * N n * D n :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2
        have h3 : (((st / N n * N n + st / N n) * D n + d) + 1) * B ≤ W n :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h3
        have h4 : (st + 1) * W n ≤ N n * N n * W n := Nat.mul_le_mul_right _ hst
        rw [Nat.succ_mul] at h4; omega)
    (poly_mul hNN_poly hW_poly) hW_poly
    (budget_natMul hNN_space hW_space) hW_space
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hDp := budget_comp_linear hD_space hn
      have hWp := budget_comp_linear hW_space hn
      have hNNW := budget_natMul (budget_natMul hNp hNp) hWp
      have hstd := budget_natDiv hidx (budget_const B)
      have hb := budget_natMod hidx (budget_const B)
      have hst := budget_natDiv hstd hDp
      have hd := budget_natMod hstd hDp
      have hs := budget_natDiv hst hNp
      have hloc := budget_natAdd (budget_natMul (budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hs hNp) hs) hDp) hd) (budget_const B)) hb
      exact (budget_ite (budget_natIsZero hWp) hNNW
        (budget_natAdd (budget_natMul hst hWp) hloc)).of_enc_eq fun _ ↦ by
        dsimp only [W]; simp only [decide_eq_true_eq, Nat.add_assoc])

private theorem inLen_berkQuadExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkQuadExtractStage p N D hN_poly hN_space hD_poly hD_space).inLen =
      fun n ↦ N n * N n * (N n * N n * D n * zmodWidth p) :=
  StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_berkQuadExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkQuadExtractStage p N D hN_poly hN_space hD_poly hD_space).outLen =
      fun n ↦ N n * N n * D n * zmodWidth p := StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_berkQuadExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) (n : ℕ) :
    (berkQuadExtractStage p N D hN_poly hN_space hD_poly hD_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def berkDiagExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length)
    (hD_poly : ∃ d, ∀ n, D n ≤ (n + 2) ^ d)
    (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let W (n : ℕ) : ℕ := N n * N n * D n * B
  have hB_pos : 0 < B := zmodWidth_pos p
  have hW_poly := poly_mul (poly_mul (poly_mul hN_poly hN_poly) hD_poly) (poly_const B)
  have hW_space := budget_natMul (budget_natMul (budget_natMul hN_space hN_space) hD_space)
    (budget_const B)
  StageSpec.rewireConst W (fun n ↦ N n * D n * B)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if W n = 0 then W n
      else
        let sd := idx / B
        let b := idx % B
        let s := sd / D n
        let d := sd % D n
        ((s * N n + s) * D n + d) * B + b)
    (fun n idx hidx ↦ by
      dsimp only
      by_cases hW0 : W n = 0
      · simp only [hW0, ↓reduceIte]; omega
      · simp only [hW0, ↓reduceIte]
        have hN_pos : 0 < N n := Nat.pos_of_ne_zero fun h ↦ by simp [W, h] at hW0
        have hD_pos : 0 < D n := Nat.pos_of_ne_zero fun h ↦ by simp [W, h] at hW0
        set sd := idx / B
        set b := idx % B
        have hb : b < B := Nat.mod_lt _ hB_pos
        have hsd : sd < N n * D n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hs : sd / D n < N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hd : sd % D n < D n := Nat.mod_lt _ hD_pos
        have h1 : (sd / D n + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ hs
        rw [Nat.succ_mul] at h1
        have h2 : (sd / D n * N n + sd / D n + 1) * D n ≤ N n * N n * D n :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2
        have h3 : (((sd / D n * N n + sd / D n) * D n + sd % D n) + 1) * B ≤ W n :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h3; omega)
    hW_poly (poly_mul (poly_mul hN_poly hD_poly) (poly_const B))
    hW_space (budget_natMul (budget_natMul hN_space hD_space) (budget_const B))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hDp := budget_comp_linear hD_space hn
      have hWp := budget_comp_linear hW_space hn
      have hsd := budget_natDiv hidx (budget_const B)
      have hb := budget_natMod hidx (budget_const B)
      have hs := budget_natDiv hsd hDp
      have hd := budget_natMod hsd hDp
      have hloc := budget_natAdd (budget_natMul (budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hs hNp) hs) hDp) hd) (budget_const B)) hb
      exact (budget_ite (budget_natIsZero hWp) hWp hloc).of_enc_eq fun _ ↦ by
        dsimp only [W]; simp only [decide_eq_true_eq])

private theorem inLen_berkDiagExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkDiagExtractStage p N D hN_poly hN_space hD_poly hD_space).inLen =
      fun n ↦ N n * N n * D n * zmodWidth p := StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_berkDiagExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkDiagExtractStage p N D hN_poly hN_space hD_poly hD_space).outLen =
      fun n ↦ N n * D n * zmodWidth p := StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_berkDiagExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) (n : ℕ) :
    (berkDiagExtractStage p N D hN_poly hN_space hD_poly hD_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def berkAssembleStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length)
    (hD_poly : ∃ d, ∀ n, D n ≤ (n + 2) ^ d)
    (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let W1 (n : ℕ) : ℕ := (N n + 1) * (N n + 1) * D n * B
  let inNeg (n : ℕ) : ℕ := (N n * D n + N n * N n * D n) * B
  have hB_pos : 0 < B := zmodWidth_pos p
  have hN1_poly := poly_add hN_poly (poly_const 1)
  have hN1_space := budget_natAdd hN_space (budget_const 1)
  have hNND_poly := poly_mul (poly_mul hN_poly hN_poly) hD_poly
  have hNND_space := budget_natMul (budget_natMul hN_space hN_space) hD_space
  have hW1_poly := poly_mul (poly_mul (poly_mul hN1_poly hN1_poly) hD_poly) (poly_const B)
  have hW1_space := budget_natMul (budget_natMul (budget_natMul hN1_space hN1_space) hD_space)
    (budget_const B)
  have hinNeg_poly := poly_mul (poly_add (poly_mul hN_poly hD_poly) hNND_poly) (poly_const B)
  have hinNeg_space := budget_natMul (budget_natAdd (budget_natMul hN_space hD_space) hNND_space)
    (budget_const B)
  StageSpec.rewireConst inNeg (fun n ↦ N n * W1 n)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if W1 n = 0 ∨ N n = 0 then inNeg n
      else
        let s := idx / W1 n
        let loc := idx % W1 n
        let ijd := loc / B
        let b := loc % B
        let ij := ijd / D n
        let d := ijd % D n
        let i := ij / (N n + 1)
        let j := ij % (N n + 1)
        let m := N n - 1 - s
        if i < m + 2 ∧ j < m + 1 then
          if i < j then inNeg n
          else if i = j then
            if d = 0 ∧ b = 0 ∧ (1 : ZMod p).val = 1 then inNeg n + 1 else inNeg n
          else if i = j + 1 then (s * D n + d) * B + b
          else (N n * D n + (s * N n + (i - j - 2)) * D n + d) * B + b
        else inNeg n)
    (fun n idx hidx ↦ by
      dsimp only
      by_cases h0 : W1 n = 0 ∨ N n = 0
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h0, ↓reduceIte]
        have hW1_pos : 0 < W1 n := by omega
        have hN_pos : 0 < N n := by omega
        have hD_pos : 0 < D n := Nat.pos_of_ne_zero fun h ↦ by simp [W1, h] at h0
        set s := idx / W1 n
        set loc := idx % W1 n
        have hs : s < N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hloc : loc < W1 n := Nat.mod_lt _ hW1_pos
        set ijd := loc / B
        set b := loc % B
        have hb : b < B := Nat.mod_lt _ hB_pos
        have hd : ijd % D n < D n := Nat.mod_lt _ hD_pos
        set ij := ijd / D n
        set i := ij / (N n + 1)
        set j := ij % (N n + 1)
        set m := N n - 1 - s
        have hm_le : m ≤ N n - 1 := Nat.sub_le _ _
        split_ifs with h1 h2 h3 h4 h5
        · omega
        · omega
        · omega
        · have hsd : (s + 1) * D n ≤ N n * D n := Nat.mul_le_mul_right _ hs
          rw [Nat.succ_mul] at hsd
          have hmul : (s * D n + ijd % D n + 1) * B ≤ inNeg n :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hmul; omega
        · have ht_lt : i - j - 2 < N n := by omega
          have hst : s * N n + (i - j - 2) < N n * N n := by
            have h1' : (s + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ hs
            rw [Nat.succ_mul] at h1'; omega
          have hstd : (s * N n + (i - j - 2) + 1) * D n ≤ N n * N n * D n :=
            Nat.mul_le_mul_right _ hst
          rw [Nat.succ_mul] at hstd
          have hmul : (N n * D n + (s * N n + (i - j - 2)) * D n + ijd % D n + 1) * B ≤ inNeg n :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hmul; omega
        · omega)
    hinNeg_poly (poly_mul hN_poly hW1_poly) hinNeg_space (budget_natMul hN_space hW1_space)
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hN1p := budget_natAdd hNp (budget_const 1)
      have hDp := budget_comp_linear hD_space hn
      have hW1p := budget_comp_linear hW1_space hn
      have hinp := budget_comp_linear hinNeg_space hn
      have hin1 := budget_natAdd hinp (budget_const 1)
      have hs := budget_natDiv hidx hW1p
      have hloc := budget_natMod hidx hW1p
      have hijd := budget_natDiv hloc (budget_const B)
      have hb := budget_natMod hloc (budget_const B)
      have hij := budget_natDiv hijd hDp
      have hd := budget_natMod hijd hDp
      have hi := budget_natDiv hij hN1p
      have hj := budget_natMod hij hN1p
      have hm := budget_natSub (budget_natSub hNp (budget_const 1)) hs
      have hbound := budget_boolAnd'
        (budget_natLt hi (budget_natAdd hm (budget_const 2)))
        (budget_natLt hj (budget_natAdd hm (budget_const 1)))
      have hone := budget_boolAnd' (budget_natIsZero hd)
        (budget_boolAnd' (budget_natIsZero hb)
          (budget_const (decide ((1 : ZMod p).val = 1))))
      have hdiag := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hs hDp) hd)
        (budget_const B)) hb
      have ht := budget_natSub (budget_natSub hi hj) (budget_const 2)
      have hquad := budget_natAdd (budget_natMul (budget_natAdd (budget_natAdd
        (budget_natMul hNp hDp)
        (budget_natMul (budget_natAdd (budget_natMul hs hNp) ht) hDp)) hd) (budget_const B)) hb
      exact (budget_ite (budget_boolOr' (budget_natIsZero hW1p) (budget_natIsZero hNp)) hinp
        (budget_ite hbound
          (budget_ite (budget_natLt hi hj) hinp
            (budget_ite (budget_natEq hi hj) (budget_ite hone hin1 hinp)
              (budget_ite (budget_natEq hi (budget_natAdd hj (budget_const 1))) hdiag hquad)))
          hinp)).of_enc_eq fun _ ↦ by
        dsimp only [W1, inNeg]; simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true])

private theorem inLen_berkAssembleStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkAssembleStage p N D hN_poly hN_space hD_poly hD_space).inLen =
      fun n ↦ (N n * D n + N n * N n * D n) * zmodWidth p :=
  StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_berkAssembleStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkAssembleStage p N D hN_poly hN_space hD_poly hD_space).outLen =
      fun n ↦ N n * ((N n + 1) * (N n + 1) * D n * zmodWidth p) :=
  StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_berkAssembleStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) (n : ℕ) :
    (berkAssembleStage p N D hN_poly hN_space hD_poly hD_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def berkCol0ExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length)
    (hD_poly : ∃ d, ∀ n, D n ≤ (n + 2) ^ d)
    (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let W1 (n : ℕ) : ℕ := (N n + 1) * (N n + 1) * D n * B
  have hB_pos : 0 < B := zmodWidth_pos p
  have hN1_poly := poly_add hN_poly (poly_const 1)
  have hN1_space := budget_natAdd hN_space (budget_const 1)
  have hW1_poly := poly_mul (poly_mul (poly_mul hN1_poly hN1_poly) hD_poly) (poly_const B)
  have hW1_space := budget_natMul (budget_natMul (budget_natMul hN1_space hN1_space) hD_space)
    (budget_const B)
  StageSpec.rewireConst W1 (fun n ↦ (N n + 1) * D n * B)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if W1 n = 0 then W1 n
      else
        let kd := idx / B
        let b := idx % B
        let k := kd / D n
        let d := kd % D n
        ((k * (N n + 1)) * D n + d) * B + b)
    (fun n idx hidx ↦ by
      dsimp only
      by_cases hW0 : W1 n = 0
      · simp only [hW0, ↓reduceIte]; omega
      · simp only [hW0, ↓reduceIte]
        have hD_pos : 0 < D n := Nat.pos_of_ne_zero fun h ↦ by simp [W1, h] at hW0
        set kd := idx / B
        set b := idx % B
        have hb : b < B := Nat.mod_lt _ hB_pos
        have hkd : kd < (N n + 1) * D n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hk : kd / D n < N n + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hd : kd % D n < D n := Nat.mod_lt _ hD_pos
        have h1 : (kd / D n + 1) * (N n + 1) ≤ (N n + 1) * (N n + 1) :=
          Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at h1
        have h2 : (kd / D n * (N n + 1) + 1) * D n ≤ (N n + 1) * (N n + 1) * D n :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2
        have h3 : (((kd / D n * (N n + 1)) * D n + kd % D n) + 1) * B ≤ W1 n :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h3; omega)
    hW1_poly (poly_mul (poly_mul hN1_poly hD_poly) (poly_const B))
    hW1_space (budget_natMul (budget_natMul hN1_space hD_space) (budget_const B))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hN1p := budget_natAdd (budget_comp_linear hN_space hn) (budget_const 1)
      have hDp := budget_comp_linear hD_space hn
      have hW1p := budget_comp_linear hW1_space hn
      have hkd := budget_natDiv hidx (budget_const B)
      have hb := budget_natMod hidx (budget_const B)
      have hk := budget_natDiv hkd hDp
      have hd := budget_natMod hkd hDp
      have hloc := budget_natAdd (budget_natMul (budget_natAdd
        (budget_natMul (budget_natMul hk hN1p) hDp) hd) (budget_const B)) hb
      exact (budget_ite (budget_natIsZero hW1p) hW1p hloc).of_enc_eq fun _ ↦ by
        dsimp only [W1]; simp only [decide_eq_true_eq])

private theorem inLen_berkCol0ExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkCol0ExtractStage p N D hN_poly hN_space hD_poly hD_space).inLen =
      fun n ↦ (N n + 1) * (N n + 1) * D n * zmodWidth p :=
  StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_berkCol0ExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkCol0ExtractStage p N D hN_poly hN_space hD_poly hD_space).outLen =
      fun n ↦ (N n + 1) * D n * zmodWidth p := StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_berkCol0ExtractStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) (n : ℕ) :
    (berkCol0ExtractStage p N D hN_poly hN_space hD_poly hD_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

end BerkowitzSubStages

/-! ### `NC^2` Berkowitz Characteristic Polynomial Stage (`berkowitzCharpolyStage`) -/

section BerkowitzNC2

private theorem mul_add_div_eq {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  rw [show a * m + b = b + m * a by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mul_add_mod_eq {a b m : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [show a * m + b = b + m * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- `NC^2` Berkowitz characteristic-polynomial stage over `TruncPoly p (D n)`:
takes an `N n × N n` matrix `A` (`N * N * D * B_p` bits) and outputs `berkowitzVec (N n) A`
(`(N + 1) * D * B_p` bits). Depth is `O((log (N * D) + 1) ^ 2)`. -/
def berkowitzCharpolyStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length)
    (hD_poly : ∃ d, ∀ n, D n ≤ (n + 2) ^ d)
    (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let hNN_poly := poly_mul hN_poly hN_poly
  let hNN_space := budget_natMul hN_space hN_space
  let hNND_poly := poly_mul hNN_poly hD_poly
  let hNND_space := budget_natMul hNN_space hD_space
  let hLq_poly := poly_add hN_poly (poly_const 3)
  let hLq_space := budget_natAdd hN_space (budget_const 3)
  let hN1_poly := poly_add hN_poly (poly_const 1)
  let hN1_space := budget_natAdd hN_space (budget_const 1)
  let quadPrep := berkQuadPrepStage p N D hN_poly hN_space hD_poly hD_space
  let quadProds :=
    (truncPolyMatProdStage p N D (fun n ↦ N n + 3)
      hN_poly hN_space hD_poly hD_space hLq_poly hLq_space).fanout
      (fun n ↦ N n * N n) hNN_poly hNN_space
  let quadExtract := berkQuadExtractStage p N D hN_poly hN_space hD_poly hD_space
  let quadStage : StageSpec :=
    (quadPrep.seq quadProds (by
      rw [StageSpec.inLen_fanout, inLen_truncPolyMatProdStage, outLen_berkQuadPrepStage])).seq
      quadExtract (by
        rw [inLen_berkQuadExtractStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
          outLen_truncPolyMatProdStage])
  let diagExtract := berkDiagExtractStage p N D hN_poly hN_space hD_poly hD_space
  let rawVals : StageSpec := diagExtract.par quadStage (by
    rw [inLen_berkDiagExtractStage, StageSpec.inLen_seq, StageSpec.inLen_seq,
      inLen_berkQuadPrepStage])
  let negAll : StageSpec := (zmodNegStage p).fanout
    (fun n ↦ N n * D n + N n * N n * D n)
    (poly_add (poly_mul hN_poly hD_poly) hNND_poly)
    (budget_natAdd (budget_natMul hN_space hD_space) hNND_space)
  let assembleBerk := berkAssembleStage p N D hN_poly hN_space hD_poly hD_space
  let berkProd : StageSpec := truncPolyMatProdStage p (fun n ↦ N n + 1) D N
    hN1_poly hN1_space hD_poly hD_space hN_poly hN_space
  let col0Extract := berkCol0ExtractStage p N D hN_poly hN_space hD_poly hD_space
  ((((rawVals.seq negAll (by
    rw [StageSpec.inLen_fanout, inLen_zmodNegStage, StageSpec.outLen_par,
      outLen_berkDiagExtractStage, StageSpec.outLen_seq, outLen_berkQuadExtractStage]
    funext _; ring)).seq assembleBerk (by
      rw [inLen_berkAssembleStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_zmodNegStage])).seq berkProd (by
          rw [inLen_truncPolyMatProdStage, StageSpec.outLen_seq,
            outLen_berkAssembleStage])).seq col0Extract (by
              rw [inLen_berkCol0ExtractStage, StageSpec.outLen_seq,
                outLen_truncPolyMatProdStage]))

theorem inLen_berkowitzCharpolyStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkowitzCharpolyStage p N D hN_poly hN_space hD_poly hD_space).inLen =
      fun n ↦ N n * N n * D n * zmodWidth p := by
  unfold berkowitzCharpolyStage
  simp only [StageSpec.inLen_seq, StageSpec.inLen_par, inLen_berkDiagExtractStage]

theorem outLen_berkowitzCharpolyStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (berkowitzCharpolyStage p N D hN_poly hN_space hD_poly hD_space).outLen =
      fun n ↦ (N n + 1) * D n * zmodWidth p := by
  unfold berkowitzCharpolyStage
  simp only [StageSpec.outLen_seq, outLen_berkCol0ExtractStage]

theorem depth_berkowitzCharpolyStage_le (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    ∃ C : ℕ, ∀ n,
      (berkowitzCharpolyStage p N D hN_poly hN_space hD_poly hD_space).depthBound n ≤
        C * (Nat.log 2 n + 1) ^ 2 := by
  obtain ⟨C1, hC1⟩ := depth_truncPolyMatProdStage_le p N D (fun n ↦ N n + 3)
    hN_poly hN_space hD_poly hD_space (poly_add hN_poly (poly_const 3))
    (budget_natAdd hN_space (budget_const 3))
  obtain ⟨C2, hC2⟩ := depth_truncPolyMatProdStage_le p (fun n ↦ N n + 1) D N
    (poly_add hN_poly (poly_const 1)) (budget_natAdd hN_space (budget_const 1))
    hD_poly hD_space hN_poly hN_space
  obtain ⟨Cn, hCn⟩ := depthBound_zmodNegStage p
  refine ⟨C1 + C2 + Cn + 6, fun n ↦ ?_⟩
  unfold berkowitzCharpolyStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, StageSpec.depthBound_fanout,
    depthBound_berkQuadPrepStage, depthBound_berkQuadExtractStage, depthBound_berkDiagExtractStage,
    depthBound_berkAssembleStage, depthBound_berkCol0ExtractStage]
  have h1 := hC1 n
  have h2 := hC2 n
  have h3 : (zmodNegStage p).depthBound n = Cn := hCn n
  have hpos : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hmax : max 1 (1 + (truncPolyMatProdStage p N D (fun n ↦ N n + 3)
      hN_poly hN_space hD_poly hD_space (poly_add hN_poly (poly_const 3))
      (budget_natAdd hN_space (budget_const 3))).depthBound n + 1) ≤
      C1 * (Nat.log 2 n + 1) ^ 2 + 2 := by
    apply max_le <;> omega
  rw [h3]
  nlinarith

/-- `berkowitzCharpolyStage` computes the exact Berkowitz characteristic-polynomial coefficient
vector `berkowitzVec (N n) A` over `TruncPoly p (D n)`. -/
theorem eval_berkowitzCharpolyStage {p : ℕ} [Fact p.Prime] (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space)
    (n : ℕ) (x : ℕ → Bool) (A : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)))
    (hA : ∀ (i j : Fin (N n)) (d : Fin (D n)) (b : ℕ), b < zmodWidth p →
      x (((i.val * N n + j.val) * D n + d.val) * zmodWidth p + b) =
        zmodToBits p ((A i j).coeff d) b)
    (k : Fin (N n + 1)) (d : Fin (D n)) {b : ℕ} (hb : b < zmodWidth p) :
    (berkowitzCharpolyStage p N D hN_poly hN_space hD_poly hD_space).eval n x
      ((k.val * D n + d.val) * zmodWidth p + b) =
        zmodToBits p ((berkowitzVec (N n) A k).coeff d) b := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hB_pos : 0 < zmodWidth p := zmodWidth_pos p
  have hD_pos : 0 < D n := by have := d.isLt; omega
  have hW1_pos : 0 < (N n + 1) * (N n + 1) * D n * zmodWidth p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hD_pos) hB_pos
  have hkd_lt : k.val * D n + d.val < (N n + 1) * D n := by
    have h1 : (k.val + 1) * D n ≤ (N n + 1) * D n := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.succ_mul] at h1; omega
  have hout_lt : (k.val * D n + d.val) * zmodWidth p + b < (N n + 1) * D n * zmodWidth p := by
    have h1 : (k.val * D n + d.val + 1) * zmodWidth p ≤ (N n + 1) * D n * zmodWidth p :=
      Nat.mul_le_mul_right _ hkd_lt
    rw [Nat.succ_mul] at h1; omega
  unfold berkowitzCharpolyStage
  rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_berkCol0ExtractStage]; exact hout_lt)]
  unfold berkCol0ExtractStage
  rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hout_lt]
  have hdivB := mul_add_div_eq (a := k.val * D n + d.val) hb
  have hmodB := mul_add_mod_eq (a := k.val * D n + d.val) hb
  have hdivD := mul_add_div_eq (a := k.val) d.isLt
  have hmodD := mul_add_mod_eq (a := k.val) d.isLt
  have hcol0_lt : (k.val * (N n + 1) * D n + d.val) * zmodWidth p + b <
      (N n + 1) * (N n + 1) * D n * zmodWidth p := by
    have h1 : (k.val + 1) * (N n + 1) ≤ (N n + 1) * (N n + 1) := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.succ_mul] at h1
    have h2 : (k.val * (N n + 1) + 1) * D n ≤ (N n + 1) * (N n + 1) * D n :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h2
    have h3 : (k.val * (N n + 1) * D n + d.val + 1) * zmodWidth p ≤
        (N n + 1) * (N n + 1) * D n * zmodWidth p := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h3; omega
  simp only [show (N n + 1) * (N n + 1) * D n * zmodWidth p ≠ 0 by omega, ↓reduceIte,
    hdivB, hmodB, hdivD, hmodD, hcol0_lt]
  have hcol0_eq : (k.val * (N n + 1) * D n + d.val) * zmodWidth p + b =
      ((k.val * (N n + 1) + (0 : Fin (N n + 1)).val) * D n + d.val) * zmodWidth p + b := by simp
  rw [hcol0_eq, ← berkowitzPadded_listProd_col0 (N n) A k]
  rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_truncPolyMatProdStage]; simpa using hcol0_lt)]
  refine eval_truncPolyMatProdStage (fun m ↦ N m + 1) D N _ _ _ _ _ _ n _
    (berkowitzPadded (N n) A) (fun s i j e r hr ↦ ?_) k 0 d hb
  -- Verify that `berkAssembleStage` feeds `berkowitzPadded (N n) A s` to `berkProd`.
  have hN_pos : 0 < N n := by have := s.isLt; omega
  have hW_pos : 0 < N n * N n * D n * zmodWidth p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN_pos hN_pos) hD_pos) hB_pos
  have hij_lt : i.val * (N n + 1) + j.val < (N n + 1) * (N n + 1) := by
    have h1 : (i.val + 1) * (N n + 1) ≤ (N n + 1) * (N n + 1) := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at h1; omega
  have hije_lt : (i.val * (N n + 1) + j.val) * D n + e.val < (N n + 1) * (N n + 1) * D n := by
    have h1 : (i.val * (N n + 1) + j.val + 1) * D n ≤ (N n + 1) * (N n + 1) * D n :=
      Nat.mul_le_mul_right _ hij_lt
    rw [Nat.succ_mul] at h1; omega
  have hloc_lt : ((i.val * (N n + 1) + j.val) * D n + e.val) * zmodWidth p + r <
      (N n + 1) * (N n + 1) * D n * zmodWidth p := by
    have h1 : (((i.val * (N n + 1) + j.val) * D n + e.val) + 1) * zmodWidth p ≤
        (N n + 1) * (N n + 1) * D n * zmodWidth p := Nat.mul_le_mul_right _ hije_lt
    rw [Nat.succ_mul] at h1; omega
  have hidx_lt : s.val * ((N n + 1) * (N n + 1) * D n * zmodWidth p) +
      ((i.val * (N n + 1) + j.val) * D n + e.val) * zmodWidth p + r <
      N n * ((N n + 1) * (N n + 1) * D n * zmodWidth p) := by
    have h1 : (s.val + 1) * ((N n + 1) * (N n + 1) * D n * zmodWidth p) ≤
        N n * ((N n + 1) * (N n + 1) * D n * zmodWidth p) := Nat.mul_le_mul_right _ s.isLt
    rw [Nat.succ_mul] at h1; omega
  rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_berkAssembleStage]; exact hidx_lt)]
  unfold berkAssembleStage
  rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hidx_lt]
  have hidx_eq : s.val * ((N n + 1) * (N n + 1) * D n * zmodWidth p) +
      ((i.val * (N n + 1) + j.val) * D n + e.val) * zmodWidth p + r =
      s.val * ((N n + 1) * (N n + 1) * D n * zmodWidth p) +
        (((i.val * (N n + 1) + j.val) * D n + e.val) * zmodWidth p + r) := by ring
  rw [hidx_eq]
  have hdivW1 := mul_add_div_eq (a := s.val) hloc_lt
  have hmodW1 := mul_add_mod_eq (a := s.val) hloc_lt
  have hdivBl := mul_add_div_eq (a := (i.val * (N n + 1) + j.val) * D n + e.val) hr
  have hmodBl := mul_add_mod_eq (a := (i.val * (N n + 1) + j.val) * D n + e.val) hr
  have hdivDl := mul_add_div_eq (a := i.val * (N n + 1) + j.val) e.isLt
  have hmodDl := mul_add_mod_eq (a := i.val * (N n + 1) + j.val) e.isLt
  have hdivN1 := mul_add_div_eq (a := i.val) j.isLt
  have hmodN1 := mul_add_mod_eq (a := i.val) j.isLt
  simp only [show ¬((N n + 1) * (N n + 1) * D n * zmodWidth p = 0 ∨ N n = 0) by omega, ↓reduceIte,
    hdivW1, hmodW1, hdivBl, hmodBl, hdivDl, hmodDl, hdivN1, hmodN1, h1val, and_true]
  rw [berkowitzPadded_apply]
  by_cases hi : i.val < N n - 1 - s.val + 2
  · by_cases hj : j.val < N n - 1 - s.val + 1
    · simp only [hi, hj, and_self, ↓reduceIte, ↓reduceDIte]
      let subA : Matrix (Fin (N n - 1 - s.val + 1)) (Fin (N n - 1 - s.val + 1))
          (TruncPoly p (D n)) :=
        fun a b ↦ A ⟨s.val + a.val, by omega⟩ ⟨s.val + b.val, by omega⟩
      have htoep : berkowitzToeplitz (N n - 1 - s.val) subA ⟨i.val, hi⟩ ⟨j.val, hj⟩ =
          if i.val < j.val then 0
          else if i.val = j.val then 1
          else if i.val = j.val + 1 then -subA 0 0
          else -((fun t : Fin (N n - 1 - s.val) ↦ subA 0 t.succ) ⬝ᵥ
            ((subA.submatrix Fin.succ Fin.succ) ^ (i.val - j.val - 2) *ᵥ
              fun t : Fin (N n - 1 - s.val) ↦ subA t.succ 0)) :=
        berkowitzToeplitz_apply (N n - 1 - s.val) subA ⟨i.val, hi⟩ ⟨j.val, hj⟩
      change _ = zmodToBits p ((berkowitzToeplitz (N n - 1 - s.val) subA ⟨i.val, hi⟩
        ⟨j.val, hj⟩).coeff e) r
      rw [htoep]
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte, lt_self_iff_false,
          show ¬((N n * D n + N n * N n * D n) * zmodWidth p =
            (N n * D n + N n * N n * D n) * zmodWidth p + 1) by omega,
          decide_false, TruncPoly.coeff_zero, zmodToBits_zero]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : i.val = j.val
        · simp only [heq, ↓reduceIte, TruncPoly.coeff_one]
          by_cases he0 : e.val = 0 ∧ r = 0
          · rcases he0 with ⟨he0, hr0⟩
            simp [he0, hr0, show ¬((N n * D n + N n * N n * D n) * zmodWidth p + 1 <
              (N n * D n + N n * N n * D n) * zmodWidth p) by omega, zmodToBits_one]
          · simp only [he0, ↓reduceIte, lt_self_iff_false,
              show ¬((N n * D n + N n * N n * D n) * zmodWidth p =
                (N n * D n + N n * N n * D n) * zmodWidth p + 1) by omega, decide_false]
            by_cases he0' : e.val = 0
            · have hrne : r ≠ 0 := fun h ↦ he0 ⟨he0', h⟩
              simp [he0', zmodToBits_one, hrne]
            · simp [he0', zmodToBits_zero]
        · simp only [heq, ↓reduceIte]
          by_cases hsucc : i.val = j.val + 1
          · simp only [hsucc, ↓reduceIte, TruncPoly.coeff_neg]
            have hsd_lt : s.val * D n + e.val < N n * D n + N n * N n * D n := by
              have h1 : (s.val + 1) * D n ≤ N n * D n := Nat.mul_le_mul_right _ s.isLt
              rw [Nat.succ_mul] at h1; omega
            have hpos : (s.val * D n + e.val) * zmodWidth p + r <
                (N n * D n + N n * N n * D n) * zmodWidth p := by
              have h1 : (s.val * D n + e.val + 1) * zmodWidth p ≤
                  (N n * D n + N n * N n * D n) * zmodWidth p := Nat.mul_le_mul_right _ hsd_lt
              rw [Nat.succ_mul] at h1; omega
            simp only [hpos, ↓reduceIte]
            rw [StageSpec.eval_seq _ _ _ n x
              (by rw [StageSpec.outLen_fanout, outLen_zmodNegStage]; exact hpos)]
            have hfan : (s.val * D n + e.val) * zmodWidth p + r =
                (s.val * D n + e.val) * (zmodNegStage p).outLen n + r := by
              rw [outLen_zmodNegStage]
            rw [hfan, StageSpec.eval_fanout (fun m ↦ N m * D m + N m * N m * D m) _ _ _ n _
              hsd_lt (by rw [outLen_zmodNegStage]; exact hr)]
            have hA0 : subA 0 0 = A s s := by
              dsimp only [subA]; congr 1
            rw [hA0]
            refine eval_zmodNegStage n _ ((A s s).coeff e) (fun u hu ↦ ?_) hr
            rw [inLen_zmodNegStage]
            have hsd_lt' : (s.val * D n + e.val) * zmodWidth p + u < N n * D n * zmodWidth p := by
              have h1 : (s.val + 1) * D n ≤ N n * D n := Nat.mul_le_mul_right _ s.isLt
              rw [Nat.succ_mul] at h1
              have h2 : (s.val * D n + e.val + 1) * zmodWidth p ≤ N n * D n * zmodWidth p :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at h2; omega
            rw [StageSpec.eval_par _ _ _ n x
              (by rw [outLen_berkDiagExtractStage, StageSpec.outLen_seq,
                outLen_berkQuadExtractStage]; dsimp only; omega)]
            simp only [outLen_berkDiagExtractStage, hsd_lt', ↓reduceIte]
            unfold berkDiagExtractStage
            rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hsd_lt']
            have hdivBu := mul_add_div_eq (a := s.val * D n + e.val) hu
            have hmodBu := mul_add_mod_eq (a := s.val * D n + e.val) hu
            have hdivDu := mul_add_div_eq (a := s.val) e.isLt
            have hmodDu := mul_add_mod_eq (a := s.val) e.isLt
            have hlocW : ((s.val * N n + s.val) * D n + e.val) * zmodWidth p + u <
                N n * N n * D n * zmodWidth p := by
              have h1 : (s.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ s.isLt
              rw [Nat.succ_mul] at h1
              have h2 : (s.val * N n + s.val + 1) * D n ≤ N n * N n * D n :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at h2
              have h3 : (((s.val * N n + s.val) * D n + e.val) + 1) * zmodWidth p ≤
                  N n * N n * D n * zmodWidth p := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at h3; omega
            simp only [show N n * N n * D n * zmodWidth p ≠ 0 by omega, ↓reduceIte,
              hdivBu, hmodBu, hdivDu, hmodDu, hlocW]
            exact hA s s e u hu
          · -- Quadratic form entry `-(r_s · M_s ^ t · c_s)` where `t = i - j - 2 < N n`.
            simp only [hsucc, ↓reduceIte, TruncPoly.coeff_neg]
            set t := i.val - j.val - 2
            have ht_lt : t < N n := by omega
            have hst_lt : s.val * N n + t < N n * N n := by
              have h1 : (s.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ s.isLt
              rw [Nat.succ_mul] at h1; omega
            have hstd_lt : (s.val * N n + t) * D n + e.val < N n * N n * D n := by
              have h1 : (s.val * N n + t + 1) * D n ≤ N n * N n * D n :=
                Nat.mul_le_mul_right _ hst_lt
              rw [Nat.succ_mul] at h1; omega
            have hidx_neg : N n * D n + (s.val * N n + t) * D n + e.val <
                N n * D n + N n * N n * D n := by omega
            have hpos : (N n * D n + (s.val * N n + t) * D n + e.val) * zmodWidth p + r <
                (N n * D n + N n * N n * D n) * zmodWidth p := by
              have h1 : (N n * D n + (s.val * N n + t) * D n + e.val + 1) * zmodWidth p ≤
                  (N n * D n + N n * N n * D n) * zmodWidth p :=
                Nat.mul_le_mul_right _ hidx_neg
              rw [Nat.succ_mul] at h1; omega
            simp only [hpos, ↓reduceIte]
            rw [StageSpec.eval_seq _ _ _ n x
              (by rw [StageSpec.outLen_fanout, outLen_zmodNegStage]; exact hpos)]
            have hfan : (N n * D n + (s.val * N n + t) * D n + e.val) * zmodWidth p + r =
                (N n * D n + (s.val * N n + t) * D n + e.val) * (zmodNegStage p).outLen n + r := by
              rw [outLen_zmodNegStage]
            rw [hfan, StageSpec.eval_fanout (fun m ↦ N m * D m + N m * N m * D m) _ _ _ n _
              hidx_neg (by rw [outLen_zmodNegStage]; exact hr)]
            rw [← berkowitz_quad_eq_prod_entry A s t]
            let Igt : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)) :=
              fun a c ↦ if a = c ∧ s.val < a.val then 1 else 0
            let Ms : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)) :=
              fun a c ↦ if s.val < a.val ∧ s.val < c.val then A a c else 0
            refine eval_zmodNegStage n _ (((A * (Igt * Ms ^ t) * A) s s).coeff e)
              (fun u hu ↦ ?_) hr
            rw [inLen_zmodNegStage]
            have hpar_lt : (N n * D n + (s.val * N n + t) * D n + e.val) * zmodWidth p + u <
                N n * D n * zmodWidth p + N n * N n * D n * zmodWidth p := by
              have h1 : ((s.val * N n + t) * D n + e.val + 1) * zmodWidth p ≤
                  N n * N n * D n * zmodWidth p := Nat.mul_le_mul_right _ hstd_lt
              rw [Nat.succ_mul] at h1
              have h2 : (N n * D n + (s.val * N n + t) * D n + e.val) * zmodWidth p =
                  N n * D n * zmodWidth p + ((s.val * N n + t) * D n + e.val) * zmodWidth p := by
                ring
              omega
            rw [StageSpec.eval_par _ _ _ n x
              (by rw [outLen_berkDiagExtractStage, StageSpec.outLen_seq,
                outLen_berkQuadExtractStage]; exact hpar_lt)]
            have hge : ¬((N n * D n + (s.val * N n + t) * D n + e.val) * zmodWidth p +
              u < N n * D n * zmodWidth p) := by
              have h2 : (N n * D n + (s.val * N n + t) * D n + e.val) * zmodWidth p =
                  N n * D n * zmodWidth p + ((s.val * N n + t) * D n + e.val) * zmodWidth p := by
                ring
              omega
            have hsub : (N n * D n + (s.val * N n + t) * D n + e.val) * zmodWidth p + u -
                N n * D n * zmodWidth p =
                ((s.val * N n + t) * D n + e.val) * zmodWidth p + u := by
              have h2 : (N n * D n + (s.val * N n + t) * D n + e.val) * zmodWidth p =
                  N n * D n * zmodWidth p + ((s.val * N n + t) * D n + e.val) * zmodWidth p := by
                ring
              omega
            simp only [outLen_berkDiagExtractStage, hge, ↓reduceIte, hsub]
            have hq_lt : ((s.val * N n + t) * D n + e.val) * zmodWidth p + u <
                N n * N n * D n * zmodWidth p := by
              have h1 : ((s.val * N n + t) * D n + e.val + 1) * zmodWidth p ≤
                  N n * N n * D n * zmodWidth p := Nat.mul_le_mul_right _ hstd_lt
              rw [Nat.succ_mul] at h1; omega
            rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_berkQuadExtractStage]; exact hq_lt)]
            unfold berkQuadExtractStage
            rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hq_lt]
            have hdivBu := mul_add_div_eq (a := (s.val * N n + t) * D n + e.val) hu
            have hmodBu := mul_add_mod_eq (a := (s.val * N n + t) * D n + e.val) hu
            have hdivDu := mul_add_div_eq (a := s.val * N n + t) e.isLt
            have hmodDu := mul_add_mod_eq (a := s.val * N n + t) e.isLt
            have hdivNu := mul_add_div_eq (a := s.val) ht_lt
            have hssW : ((s.val * N n + s.val) * D n + e.val) * zmodWidth p + u <
                N n * N n * D n * zmodWidth p := by
              have h1 : (s.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ s.isLt
              rw [Nat.succ_mul] at h1
              have h2 : (s.val * N n + s.val + 1) * D n ≤ N n * N n * D n :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at h2
              have h3 : (((s.val * N n + s.val) * D n + e.val) + 1) * zmodWidth p ≤
                  N n * N n * D n * zmodWidth p := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at h3; omega
            have hstW_lt : (s.val * N n + t) * (N n * N n * D n * zmodWidth p) +
                ((s.val * N n + s.val) * D n + e.val) * zmodWidth p + u <
                N n * N n * (N n * N n * D n * zmodWidth p) := by
              have h1 : (s.val * N n + t + 1) * (N n * N n * D n * zmodWidth p) ≤
                  N n * N n * (N n * N n * D n * zmodWidth p) := Nat.mul_le_mul_right _ hst_lt
              rw [Nat.succ_mul] at h1; omega
            simp only [show N n * N n * D n * zmodWidth p ≠ 0 by omega, ↓reduceIte,
              hdivBu, hmodBu, hdivDu, hmodDu, hdivNu, hstW_lt]
            rw [StageSpec.eval_seq _ _ _ n x
              (by rw [StageSpec.outLen_fanout, outLen_truncPolyMatProdStage]; exact hstW_lt)]
            have hfanQ : (s.val * N n + t) * (N n * N n * D n * zmodWidth p) +
                ((s.val * N n + s.val) * D n + e.val) * zmodWidth p + u =
                (s.val * N n + t) * (truncPolyMatProdStage p N D (fun m ↦ N m + 3)
                  hN_poly hN_space hD_poly hD_space (poly_add hN_poly (poly_const 3))
                  (budget_natAdd hN_space (budget_const 3))).outLen n +
                  (((s.val * N n + s.val) * D n + e.val) * zmodWidth p + u) := by
              rw [outLen_truncPolyMatProdStage]; ring
            rw [hfanQ, StageSpec.eval_fanout (fun m ↦ N m * N m) _ _ _ n _ hst_lt
              (by rw [outLen_truncPolyMatProdStage]; exact hssW)]
            -- Define the length `N + 3` matrix list whose product equals `A * (Igt * Ms ^ t) * A`.
            let chain : Fin (N n + 3) → Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)) :=
              fun idx ↦
                if idx.val = 0 then A
                else if idx.val = 1 then Igt
                else if idx.val < 2 + t then Ms
                else if idx.val = 2 + t then A
                else 1
            have hchain_prod : (List.ofFn chain).prod = A * (Igt * Ms ^ t) * A := by
              have hrange : List.ofFn chain = (List.range (N n + 3)).map
                  (fun k ↦ if k = 0 then A else if k = 1 then Igt
                    else if k < 2 + t then Ms else if k = 2 + t then A else 1) := by
                apply List.ext_getElem (by simp)
                intro idx h1 h2
                simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, chain]
              rw [hrange]
              have hsplit : List.range (N n + 3) =
                  [0, 1] ++ (List.range t).map (2 + ·) ++ [2 + t] ++
                    (List.range (N n - t)).map (3 + t + ·) := by
                apply List.ext_getElem
                · simp; omega
                · intro idx h1 h2
                  simp only [List.getElem_range]
                  rcases idx with _ | _ | idx
                  · simp
                  · simp
                  · by_cases hlt' : idx < t
                    · rw [List.getElem_append_left (by simp; omega),
                        List.getElem_append_left (by simp; omega),
                        List.getElem_append_right (by simp)]
                      simp; omega
                    · by_cases heq' : idx = t
                      · rw [List.getElem_append_left (by simp; omega),
                          List.getElem_append_right (by simp; omega)]
                        simp [heq']; omega
                      · rw [List.getElem_append_right (by simp; omega)]
                        simp; omega
              rw [hsplit, List.map_append, List.map_append, List.map_append,
                List.prod_append, List.prod_append, List.prod_append]
              have h01 : ([0, 1].map fun k ↦ if k = 0 then A else if k = 1 then Igt
                  else if k < 2 + t then Ms else if k = 2 + t then A else 1).prod = A * Igt := by
                simp
              have hMs_pow : (((List.range t).map (2 + ·)).map fun k ↦
                  if k = 0 then A else if k = 1 then Igt
                  else if k < 2 + t then Ms else if k = 2 + t then A else 1).prod = Ms ^ t := by
                have hrep : (((List.range t).map (2 + ·)).map fun k ↦
                    if k = 0 then A else if k = 1 then Igt
                    else if k < 2 + t then Ms else if k = 2 + t then A else 1) =
                    List.replicate t Ms := by
                  apply List.ext_getElem (by simp)
                  intro idx h1 h2
                  have hlt' : idx < t := by simpa using h2
                  simp [show 2 + idx ≠ 1 by omega, show 2 + idx < 2 + t by omega]
                rw [hrep, List.prod_replicate]
              have h2t : ([2 + t].map fun k ↦ if k = 0 then A else if k = 1 then Igt
                  else if k < 2 + t then Ms else if k = 2 + t then A else 1).prod = A := by
                simp [show 2 + t ≠ 1 by omega]
              have htail : (((List.range (N n - t)).map (3 + t + ·)).map fun k ↦
                  if k = 0 then A else if k = 1 then Igt
                  else if k < 2 + t then Ms else if k = 2 + t then A else 1).prod = 1 := by
                apply List.prod_eq_one
                intro X hX
                simp only [List.mem_map, List.mem_range] at hX
                rcases hX with ⟨_, ⟨y, -, rfl⟩, rfl⟩
                simp [show 3 + t + y ≠ 1 by omega, show ¬(3 + t + y < 2 + t) by omega,
                  show 3 + t + y ≠ 2 + t by omega]
              rw [h01, hMs_pow, h2t, htail, mul_one]
              simp only [mul_assoc]
            rw [← hchain_prod]
            refine eval_truncPolyMatProdStage N D (fun m ↦ N m + 3) _ _ _ _ _ _ n _ chain
              (fun k' a c e' b' hb' ↦ ?_) s s e hu
            rw [inLen_truncPolyMatProdStage]
            have hloc' : ((a.val * N n + c.val) * D n + e'.val) * zmodWidth p + b' <
                N n * N n * D n * zmodWidth p := by
              have h1 : (a.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ a.isLt
              rw [Nat.succ_mul] at h1
              have h2 : (a.val * N n + c.val + 1) * D n ≤ N n * N n * D n :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at h2
              have h3 : (((a.val * N n + c.val) * D n + e'.val) + 1) * zmodWidth p ≤
                  N n * N n * D n * zmodWidth p := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at h3; omega
            have hp_lt : (s.val * N n + t) * ((N n + 3) * (N n * N n * D n * zmodWidth p)) +
                (k'.val * (N n * N n * D n * zmodWidth p) +
                  ((a.val * N n + c.val) * D n + e'.val) * zmodWidth p + b') <
                N n * N n * ((N n + 3) * (N n * N n * D n * zmodWidth p)) := by
              have h1 : (s.val * N n + t + 1) * ((N n + 3) * (N n * N n * D n * zmodWidth p)) ≤
                  N n * N n * ((N n + 3) * (N n * N n * D n * zmodWidth p)) :=
                Nat.mul_le_mul_right _ hst_lt
              have h2 : (k'.val + 1) * (N n * N n * D n * zmodWidth p) ≤
                  (N n + 3) * (N n * N n * D n * zmodWidth p) := Nat.mul_le_mul_right _ k'.isLt
              rw [Nat.succ_mul] at h1 h2; omega
            unfold berkQuadPrepStage
            rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hp_lt]
            have hp_eq : (s.val * N n + t) * ((N n + 3) * (N n * N n * D n * zmodWidth p)) +
                (k'.val * (N n * N n * D n * zmodWidth p) +
                  ((a.val * N n + c.val) * D n + e'.val) * zmodWidth p + b') =
                ((s.val * N n + t) * (N n + 3) + k'.val) * (N n * N n * D n * zmodWidth p) +
                  (((a.val * N n + c.val) * D n + e'.val) * zmodWidth p + b') := by ring
            rw [hp_eq]
            have hdivW' := mul_add_div_eq (a := (s.val * N n + t) * (N n + 3) + k'.val) hloc'
            have hmodW' := mul_add_mod_eq (a := (s.val * N n + t) * (N n + 3) + k'.val) hloc'
            have hdivL := mul_add_div_eq (a := s.val * N n + t) k'.isLt
            have hmodL := mul_add_mod_eq (a := s.val * N n + t) k'.isLt
            have hdivNs := mul_add_div_eq (a := s.val) ht_lt
            have hmodNs := mul_add_mod_eq (a := s.val) ht_lt
            have hdivB' := mul_add_div_eq (a := (a.val * N n + c.val) * D n + e'.val) hb'
            have hmodB' := mul_add_mod_eq (a := (a.val * N n + c.val) * D n + e'.val) hb'
            have hdivD' := mul_add_div_eq (a := a.val * N n + c.val) e'.isLt
            have hmodD' := mul_add_mod_eq (a := a.val * N n + c.val) e'.isLt
            have hdivN' := mul_add_div_eq (a := a.val) c.isLt
            have hmodN' := mul_add_mod_eq (a := a.val) c.isLt
            simp only [show N n * N n * D n * zmodWidth p ≠ 0 by omega, ↓reduceIte,
              hdivW', hmodW', hdivL, hmodL, hdivNs, hmodNs, hdivB', hmodB', hdivD', hmodD',
              hdivN', hmodN', h1val, and_true, chain]
            by_cases hk0 : k'.val = 0
            · simp only [hk0, ↓reduceIte, hloc']; exact hA a c e' b' hb'
            · simp only [hk0, ↓reduceIte]
              by_cases hk1 : k'.val = 1
              · simp only [hk1, ↓reduceIte, Igt]
                by_cases hcond : a.val = c.val ∧ s.val < a.val ∧ e'.val = 0 ∧ b' = 0
                · rcases hcond with ⟨hac, hsa, he0, hb0⟩
                  have hace : a = c := Fin.ext hac
                  subst hace
                  simp [hsa, he0, hb0, show ¬(N n * N n * D n * zmodWidth p + 1 <
                    N n * N n * D n * zmodWidth p) by omega, TruncPoly.coeff_one, zmodToBits_one]
                · simp only [hcond, ↓reduceIte, lt_self_iff_false,
                    show ¬(N n * N n * D n * zmodWidth p = N n * N n * D n * zmodWidth p + 1)
                      by omega, decide_false]
                  by_cases hac : a = c ∧ s.val < a.val
                  · rcases hac with ⟨rfl, hsa⟩
                    simp only [true_and, hsa, ↓reduceIte, TruncPoly.coeff_one]
                    by_cases he0 : e'.val = 0
                    · have hbne : b' ≠ 0 := fun h ↦ hcond ⟨rfl, hsa, he0, h⟩
                      simp [he0, zmodToBits_one, hbne]
                    · simp [he0, zmodToBits_zero]
                  · simp only [hac, ↓reduceIte, TruncPoly.coeff_zero, zmodToBits_zero]
              · simp only [hk1, ↓reduceIte]
                by_cases hklt : k'.val < 2 + t
                · simp only [hklt, ↓reduceIte, Ms]
                  by_cases hsc : s.val < a.val ∧ s.val < c.val
                  · simp only [hsc.1, hsc.2, and_self, ↓reduceIte, hloc']; exact hA a c e' b' hb'
                  · simp only [hsc, ↓reduceIte, lt_self_iff_false,
                      show ¬(N n * N n * D n * zmodWidth p = N n * N n * D n * zmodWidth p + 1)
                        by omega, decide_false, TruncPoly.coeff_zero, zmodToBits_zero]
                · simp only [hklt, ↓reduceIte]
                  by_cases hkeq : k'.val = 2 + t
                  · simp only [hkeq, ↓reduceIte, hloc']; exact hA a c e' b' hb'
                  · simp only [hkeq, ↓reduceIte]
                    by_cases hcond : a.val = c.val ∧ e'.val = 0 ∧ b' = 0
                    · rcases hcond with ⟨hac, he0, hb0⟩
                      have hace : a = c := Fin.ext hac
                      subst hace
                      simp [he0, hb0, show ¬(N n * N n * D n * zmodWidth p + 1 <
                        N n * N n * D n * zmodWidth p) by omega, Matrix.one_apply_eq,
                        TruncPoly.coeff_one, zmodToBits_one]
                    · simp only [hcond, ↓reduceIte, lt_self_iff_false,
                        show ¬(N n * N n * D n * zmodWidth p = N n * N n * D n * zmodWidth p + 1)
                          by omega, decide_false]
                      by_cases hac : a = c
                      · subst hac
                        rw [Matrix.one_apply_eq, TruncPoly.coeff_one]
                        by_cases he0 : e'.val = 0
                        · have hbne : b' ≠ 0 := fun h ↦ hcond ⟨rfl, he0, h⟩
                          simp [he0, zmodToBits_one, hbne]
                        · simp [he0, zmodToBits_zero]
                      · rw [Matrix.one_apply_ne hac, TruncPoly.coeff_zero, zmodToBits_zero]
    · simp only [hi, hj, and_false, ↓reduceIte, ↓reduceDIte, lt_self_iff_false,
        show ¬((N n * D n + N n * N n * D n) * zmodWidth p =
          (N n * D n + N n * N n * D n) * zmodWidth p + 1) by omega,
        decide_false, TruncPoly.coeff_zero, zmodToBits_zero]
  · simp only [hi, false_and, ↓reduceIte, ↓reduceDIte, lt_self_iff_false,
      show ¬((N n * D n + N n * N n * D n) * zmodWidth p =
        (N n * D n + N n * N n * D n) * zmodWidth p + 1) by omega,
      decide_false, TruncPoly.coeff_zero, zmodToBits_zero]

end BerkowitzNC2

end Papers.arxiv_0909_5313
