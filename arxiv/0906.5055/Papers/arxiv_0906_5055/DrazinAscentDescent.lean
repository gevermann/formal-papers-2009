module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Shifang, Zhong Huaijie, Wu Junde,
   "Spectra of Upper-triangular Operator Matrix", arXiv:0906.5055,
   https://arxiv.org/abs/0906.5055. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0906_5055.Defs

import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
import PaperLib.RingTheory.GeneralizedInverse.Drazin
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Drazin Invertibility, Ascent, and Descent of Upper-Triangular Operator Matrices

Block power formulas, Banach-transpose Drazin invertibility characterizations, and ascent/descent
stability theorems for $2 \times 2$ upper-triangular operator matrices
$$M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix} \in \mathcal{B}(X \oplus Y),$$
formalized under standard Lean axioms.

## Source correspondence (`main.tex` §2)

* Iterated block powers $M_C^n$ (`main.tex:462-464, 504, 556`): `upperBlockCorner`,
  `pow_upperTriangularBlock`, `upperBlockCorner_add`.
* Lemma 2.1 (`main.tex:408-414`): `isDrazinInvertible_precomp_iff`, `lemma2_1_tfae`,
  `drazinSpec_precomp`.
* Lemma 2.5 (`main.tex:441-444`): `lemma2_5_ascent`, `lemma2_5_descent`,
  `hasFiniteAscent_left_of_upperTriangularBlock`,
  `hasFiniteDescent_right_of_upperTriangularBlock`,
  `ascentSpec_left_subset_upperTriangularBlock`,
  `descentSpec_right_subset_upperTriangularBlock`.
* Lemma 2.2 (`main.tex:416-421`): `lemma2_2`, `lemma2_2_exists`.
* Lemma 2.6 (`main.tex:448-578`): `hasFiniteDescent_upperTriangularBlock`,
  `hasFiniteAscent_upperTriangularBlock`, `lemma2_6_i`, `lemma2_6_ii`, `lemma2_6_iii`,
  `lemma2_6_iv`.
* Lemma 2.7(i)–(ii) (`main.tex:586-624`): `lemma2_7_i`, `lemma2_7_ii`.
* Lemma 2.4(iv) (`main.tex:438`): `isDrazinInvertible_upperTriangularBlock_of_left_right`,
  `isDrazinInvertible_right_of_upperTriangularBlock`,
  `isDrazinInvertible_left_of_upperTriangularBlock`, `lemma2_4_iv`,
  `drazinSpec_upperTriangularBlock_subset_union`.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End

public noncomputable section

/-! ### 1. Block Power Formula and Power Ascent/Descent Stabilization -/

section BlockPowers

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma toLinearMap_pow {𝕜 Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (T : Z →L[𝕜] Z) (n : ℕ) :
    (T ^ n).toLinearMap = (T.toLinearMap : Module.End 𝕜 Z) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ContinuousLinearMap.toLinearMap_mul, ih]

private lemma pow_apply_eq_toLinearMap_pow {𝕜 Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (T : Z →L[𝕜] Z) (n : ℕ) (z : Z) :
    (T ^ n) z = ((T.toLinearMap : Module.End 𝕜 Z) ^ n) z := by
  rw [← toLinearMap_pow]; rfl

private lemma hasFiniteAscent_pow_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {f : Module.End R M} {k : ℕ} (hk : 1 ≤ k) :
    HasFiniteAscent (f ^ k) ↔ HasFiniteAscent f := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩
  · let n := max m 1
    have hkn : LinearMap.ker ((f ^ k) ^ (n + 1)) = LinearMap.ker ((f ^ k) ^ n) :=
      (hm.mono (le_max_left m 1)).symm
    rw [← pow_mul, ← pow_mul] at hkn
    refine ⟨k * n, le_antisymm (LinearMap.ker_pow_le_succ f (k * n)) (le_trans ?_ hkn.le)⟩
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
      ((Nat.add_le_add_left hk (k * n)).trans_eq (Nat.mul_succ k n).symm)
    rw [hd, add_comm, pow_add, _root_.mul_apply_eq_comp, hx, map_zero]
  · rw [hasAscentAt_iff, ← pow_mul, ← pow_mul]
    have h1 : p ≤ k * p := Nat.le_mul_of_pos_left p hk
    rw [hp.ker_pow_eq_of_le h1,
      hp.ker_pow_eq_of_le (h1.trans (Nat.mul_le_mul_left k p.le_succ))]

private lemma hasFiniteDescent_pow_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {f : Module.End R M} {k : ℕ} (hk : 1 ≤ k) :
    HasFiniteDescent (f ^ k) ↔ HasFiniteDescent f := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩⟩
  · let n := max m 1
    have hkn : LinearMap.range ((f ^ k) ^ n) = LinearMap.range ((f ^ k) ^ (n + 1)) :=
      hm.mono (le_max_left m 1)
    rw [← pow_mul, ← pow_mul] at hkn
    refine ⟨k * n, le_antisymm (hkn.le.trans ?_) (LinearMap.range_pow_succ_le f (k * n))⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
      ((Nat.add_le_add_left hk (k * n)).trans_eq (Nat.mul_succ k n).symm)
    exact ⟨(f ^ d) x, by symm; rw [hd, pow_add, _root_.mul_apply_eq_comp]⟩
  · rw [hasDescentAt_iff, ← pow_mul, ← pow_mul]
    have h1 : q ≤ k * q := Nat.le_mul_of_pos_left q hk
    rw [hq.range_pow_eq_of_le h1,
      hq.range_pow_eq_of_le (h1.trans (Nat.mul_le_mul_left k q.le_succ))]

/-- The upper-right corner entry $\sum_{i=0}^{n-1} A^{n-1-i} C B^i$ of the $n$-th power of
$M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix}$. -/
def upperBlockCorner (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (n : ℕ) : Y →L[ℂ] X :=
  ∑ i ∈ Finset.range n, (A ^ (n - 1 - i)).comp (C.comp (B ^ i))

theorem upperBlockCorner_def (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (n : ℕ) :
    upperBlockCorner A B C n =
      ∑ i ∈ Finset.range n, (A ^ (n - 1 - i)).comp (C.comp (B ^ i)) := (rfl)

@[simp, grind =] theorem upperBlockCorner_apply (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X)
    (n : ℕ) (y : Y) :
    upperBlockCorner A B C n y =
      ∑ i ∈ Finset.range n, (A ^ (n - 1 - i)) (C ((B ^ i) y)) := by
  rw [upperBlockCorner_def, FunLike.coe_sum, Finset.sum_apply]; rfl

theorem upperBlockCorner_zero (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperBlockCorner A B C 0 = 0 := by
  rw [upperBlockCorner_def, Finset.range_zero, Finset.sum_empty]

theorem upperBlockCorner_one (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperBlockCorner A B C 1 = C := by
  ext y; simp

theorem upperBlockCorner_succ (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (n : ℕ) :
    upperBlockCorner A B C (n + 1) = A.comp (upperBlockCorner A B C n) + C.comp (B ^ n) := by
  ext y
  rw [upperBlockCorner_apply, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    one_apply_eq_self, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, upperBlockCorner_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i < n := Finset.mem_range.mp hi
  rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ', _root_.mul_apply_eq_comp]

/-- Closed-form $n$-th power of an upper-triangular block operator matrix:
$M_C^n = \begin{pmatrix} A^n & \sum_{i=0}^{n-1} A^{n-1-i} C B^i \\ 0 & B^n \end{pmatrix}$. -/
theorem pow_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (n : ℕ) :
    upperTriangularBlock A B C ^ n =
      upperTriangularBlock (A ^ n) (B ^ n) (upperBlockCorner A B C n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, upperBlockCorner_zero]
    exact upperTriangularBlock_id_id_zero.symm
  | succ n ih =>
    rw [pow_succ', ih, upperTriangularBlock_mul, ← pow_succ', ← pow_succ', upperBlockCorner_succ]

/-- Cocycle addition law for the upper-right corner of $M_C^{m+k}$. -/
theorem upperBlockCorner_add (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (m k : ℕ) :
    upperBlockCorner A B C (m + k) =
      (A ^ m).comp (upperBlockCorner A B C k) + (upperBlockCorner A B C m).comp (B ^ k) := by
  have h := pow_add (upperTriangularBlock A B C) m k
  rw [pow_upperTriangularBlock, pow_upperTriangularBlock, pow_upperTriangularBlock,
    upperTriangularBlock_mul] at h
  ext y
  simpa using congrArg Prod.fst (DFunLike.congr_fun h (0, y))

end BlockPowers

/-! ### 2. Lemma 2.1 (`main.tex:408-414`): Drazin Invertibility and Banach Transpose -/

section Lemma2_1

private lemma precomp_pow {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ^ n =
      (precomp 𝕜 (T ^ n) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.one_def, precomp_id]
  | succ n ih =>
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ih,
      ← precomp_comp]

private lemma isDrazinInverseOf_precomp {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T S : E →L[𝕜] E} {k : ℕ}
    (h : IsDrazinInverseOf T S k) :
    IsDrazinInverseOf (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)
      (precomp 𝕜 S : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) k := by
  let P : (E →L[𝕜] E) → (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := precomp 𝕜
  have hmul (U V : E →L[𝕜] E) : P (U * V) = P V * P U := precomp_comp V U
  have hpow (n : ℕ) : P T ^ n = P (T ^ n) := precomp_pow T n
  refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
  · change Commute (P T) (P S)
    rw [Commute, SemiconjBy, ← hmul, ← hmul, h.commute.symm.eq]
  · change P S * P T * P S = P S
    rw [← hmul, ← hmul, ← mul_assoc, h.mul_self]
  · have hTSk : T * (S * T ^ k) = T ^ k := by
      calc T * (S * T ^ k) = T * (T ^ k * S) := by rw [(h.commute.pow_left k).symm.eq]
        _ = T ^ k * T * S := by rw [← mul_assoc, ← pow_succ', pow_succ]
        _ = T ^ k * S * T := by rw [mul_assoc, h.commute.eq, ← mul_assoc]
        _ = T ^ k := h.pow_mul_self
    change P T ^ k * P S * P T = P T ^ k
    rw [hpow, ← hmul, ← hmul, hTSk, ← hpow]

private lemma isDrazinInvertible_precomp_iff_aux {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (T : E →L[𝕜] E) :
    IsDrazinInvertible (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ↔
      IsDrazinInvertible T := by
  let S : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 T
  change IsDrazinInvertible S ↔ IsDrazinInvertible T
  constructor
  · rw [isDrazinInvertible_iff]
    rintro ⟨U, k, hU⟩
    have hU1 : IsDrazinInverseOf S U (k + 1) := hU.mono (Nat.le_succ k)
    have hSL : IsDrazinInverseOf
        (S.toLinearMap : Module.End 𝕜 (StrongDual 𝕜 E)) U.toLinearMap k :=
      ⟨by rw [Commute, SemiconjBy, ← toLinearMap_mul, ← toLinearMap_mul, hU.commute.eq],
       by rw [← toLinearMap_mul, ← toLinearMap_mul, hU.mul_self],
       by rw [← toLinearMap_pow, ← toLinearMap_mul, ← toLinearMap_mul, hU.pow_mul_self]⟩
    have hascS : HasAscentAt S.toLinearMap k := hasAscentAt_of_isDrazinInverseOf hSL
    have hdscS : HasDescentAt S.toLinearMap k := hasDescentAt_of_isDrazinInverseOf hSL
    let P : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := S * U
    have hP_idem : IsIdempotentElem P := isIdempotentElem_mul_of_mul_self hU.mul_self
    have hran_eq : (precomp 𝕜 (T ^ (k + 1)) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E).range =
        P.range := by
      rw [← precomp_pow]
      change (S ^ (k + 1)).range = P.range
      ext φ
      refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(S ^ (k + 1)) ψ, ?_⟩, fun ⟨ψ, hψ⟩ ↦ ?_⟩
      · subst hψ
        have h1 : P * S ^ (k + 1) = S ^ (k + 1) := by
          calc S * U * S ^ (k + 1) = S * (U * S ^ (k + 1)) := mul_assoc _ _ _
            _ = S * (S ^ (k + 1) * U) := by rw [(hU.commute.pow_left (k + 1)).symm.eq]
            _ = S ^ (k + 1) * S * U := by rw [← mul_assoc, ← pow_succ', pow_succ]
            _ = S ^ (k + 1) * U * S := by rw [mul_assoc, hU.commute.eq, ← mul_assoc]
            _ = S ^ (k + 1) := hU1.pow_mul_self
        exact DFunLike.congr_fun h1 ψ
      · subst hψ
        have h1 : S ^ (k + 1) * U ^ (k + 1) = P :=
          pow_mul_pow_eq_mul_of_commute_of_mul_self hU.commute hU.mul_self (Nat.succ_pos k)
        exact ⟨(U ^ (k + 1)) ψ, DFunLike.congr_fun h1 ψ⟩
    have hP_closed : IsClosed (P.range : Set (StrongDual 𝕜 E)) :=
      (Submodule.isTopCompl_iff_isCompl_isClosed.mp hP_idem.isTopCompl).2.1
    have hTk1_closed : IsClosed ((T ^ (k + 1)).range : Set E) :=
      (isClosed_range_precomp_iff (T ^ (k + 1))).mp (hran_eq ▸ hP_closed)
    have hascT : HasAscentAt T.toLinearMap k := by
      refine le_antisymm (LinearMap.ker_pow_le_succ T.toLinearMap k) fun x hx ↦ ?_
      rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow] at hx ⊢
      refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := 𝕜) ((T ^ k) x)).mpr fun f ↦ ?_
      obtain ⟨g, hg⟩ : (S.toLinearMap ^ k) f ∈ LinearMap.range (S.toLinearMap ^ (k + 1)) :=
        hdscS ▸ ⟨f, rfl⟩
      rw [← pow_apply_eq_toLinearMap_pow, ← pow_apply_eq_toLinearMap_pow] at hg
      have hg' : (precomp 𝕜 (T ^ (k + 1)) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) g =
          (precomp 𝕜 (T ^ k) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) f := by
        rwa [← precomp_pow, ← precomp_pow]
      have heval : f ((T ^ k) x) = g ((T ^ (k + 1)) x) := DFunLike.congr_fun hg'.symm x
      rw [heval, hx, map_zero]
    have hdscT : HasDescentAt T.toLinearMap k := by
      refine le_antisymm ?_ (LinearMap.range_pow_succ_le T.toLinearMap k)
      rintro y ⟨x, rfl⟩
      have hy_mem : ((T.toLinearMap ^ k) x : E) ∈ (T ^ (k + 1)).range := by
        by_contra hnot
        obtain ⟨f, hf0, hf1⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one hTk1_closed hnot
        have hf_ker1 : f ∈ LinearMap.ker (S.toLinearMap ^ (k + 1)) := by
          rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow, precomp_pow T (k + 1)]
          ext w
          exact hf0 ((T ^ (k + 1)) w) ⟨w, rfl⟩
        have hf_ker0 : f ∈ LinearMap.ker (S.toLinearMap ^ k) := hascS.symm ▸ hf_ker1
        rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow] at hf_ker0
        have hf_ker0' : (precomp 𝕜 (T ^ k) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) f = 0 := by
          rwa [← precomp_pow]
        have hzero : f ((T ^ k) x) = 0 := DFunLike.congr_fun hf_ker0' x
        rw [pow_apply_eq_toLinearMap_pow] at hzero
        exact zero_ne_one (hzero.symm.trans hf1)
      rwa [toLinearMap_pow] at hy_mem
    exact ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
      ⟨⟨k, hascT⟩, ⟨k, hdscT⟩⟩
  · rw [isDrazinInvertible_iff]
    rintro ⟨U, k, hU⟩
    exact isDrazinInvertible_iff.mpr
      ⟨(precomp 𝕜 U : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E), k, isDrazinInverseOf_precomp hU⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- On a complex Banach space, $T^*$ (`ContinuousLinearMap.precomp ℂ T`) is Drazin invertible if
and only if $T$ is Drazin invertible. -/
theorem isDrazinInvertible_precomp_iff [CompleteSpace X] (T : X →L[ℂ] X) :
    IsDrazinInvertible (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ↔
      IsDrazinInvertible T :=
  isDrazinInvertible_precomp_iff_aux (𝕜 := ℂ) T

/-- Four-way equivalence characterizing Drazin-invertible bounded linear operators on a complex
Banach space via core-nilpotent topological direct-sum decomposition, simultaneous finite equal
descent and ascent, and Drazin invertibility of the Banach transpose. -/
theorem lemma2_1_tfae [CompleteSpace X] (T : X →L[ℂ] X) :
    List.TFAE [
      IsDrazinInvertible T,
      ∃ M N : Submodule ℂ X, M.IsTopCompl N ∧
        ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
          IsUnit (T.restrict hM) ∧ IsNilpotent (T.restrict hN),
      ∃ k : ℕ, descent T.toLinearMap = k ∧ ascent T.toLinearMap = k,
      IsDrazinInvertible (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)] := by
  tfae_have 1 ↔ 2 :=
    ContinuousLinearMap.isDrazinInvertible_iff_exists_isTopCompl_isUnit_isNilpotent
  tfae_have 1 ↔ 3 := by
    rw [ContinuousLinearMap.isDrazinInvertible_iff_toLinearMap]
    refine ⟨fun hT ↦ ⟨drazinIndex T.toLinearMap, (natCast_drazinIndex_eq_descent hT).symm,
      (natCast_drazinIndex_eq_ascent hT).symm⟩, fun ⟨k, hd, ha⟩ ↦ ?_⟩
    rw [Module.End.isDrazinInvertible_iff_ascent_lt_top_and_descent_lt_top, ha, hd]
    exact ⟨ENat.natCast_lt_top k, ENat.natCast_lt_top k⟩
  tfae_have 1 ↔ 4 := (isDrazinInvertible_precomp_iff T).symm
  tfae_finish

/-- The Drazin spectrum is invariant under taking the Banach transpose. -/
@[simp] theorem drazinSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    drazinSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = drazinSpec T := by
  ext μ
  rw [mem_drazinSpec_iff, mem_drazinSpec_iff, ← precomp_sub_smul_id,
    isDrazinInvertible_precomp_iff]

end Lemma2_1

/-! ### 3. Lemmas 2.5 and 2.2 (`main.tex:416-421, 441-444`): Ascent/Descent Inheritance -/

section Lemma2_5_and_2_2

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The ascent of $A$ is bounded above by the ascent of $M_C$. -/
theorem ascent_left_le_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    ascent A.toLinearMap ≤ ascent (upperTriangularBlock A B C).toLinearMap := by
  by_cases hM : HasFiniteAscent (upperTriangularBlock A B C).toLinearMap
  · rw [← HasFiniteAscent.natCast_toNat_ascent hM, ascent_le_natCast_iff]
    have hp_M := HasFiniteAscent.hasAscentAt_toNat_ascent hM
    set p := (ascent (upperTriangularBlock A B C).toLinearMap).toNat
    refine le_antisymm (LinearMap.ker_pow_le_succ A.toLinearMap p) fun x hx ↦ ?_
    rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow] at hx ⊢
    have hxM : (x, (0 : Y)) ∈
        LinearMap.ker ((upperTriangularBlock A B C).toLinearMap ^ (p + 1)) := by
      rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow, pow_upperTriangularBlock,
        upperTriangularBlock_apply]
      simp [hx]
    have hxM' := hp_M.symm ▸ hxM
    rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow, pow_upperTriangularBlock,
      upperTriangularBlock_apply] at hxM'
    simpa using (Prod.mk.inj hxM').1
  · rw [(ascent_eq_top_iff _).mpr hM]; exact le_top

/-- The descent of $B$ is bounded above by the descent of $M_C$. -/
theorem descent_right_le_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    descent B.toLinearMap ≤ descent (upperTriangularBlock A B C).toLinearMap := by
  by_cases hM : HasFiniteDescent (upperTriangularBlock A B C).toLinearMap
  · rw [← HasFiniteDescent.natCast_toNat_descent hM, descent_le_natCast_iff]
    have hq_M := HasFiniteDescent.hasDescentAt_toNat_descent hM
    set q := (descent (upperTriangularBlock A B C).toLinearMap).toNat
    refine le_antisymm ?_ (LinearMap.range_pow_succ_le B.toLinearMap q)
    rintro _ ⟨y₀, rfl⟩
    have hmem : (upperBlockCorner A B C q y₀, (B.toLinearMap ^ q) y₀) ∈
        LinearMap.range ((upperTriangularBlock A B C).toLinearMap ^ q) :=
      ⟨(0, y₀), by
        rw [← pow_apply_eq_toLinearMap_pow, pow_upperTriangularBlock,
          ← pow_apply_eq_toLinearMap_pow, upperTriangularBlock_apply]; simp⟩
    obtain ⟨⟨x₁, y₁⟩, hxy⟩ := hq_M ▸ hmem
    refine ⟨y₁, ?_⟩
    rw [← pow_apply_eq_toLinearMap_pow, pow_upperTriangularBlock,
      upperTriangularBlock_apply] at hxy
    have hy := (Prod.mk.inj hxy).2
    rwa [pow_apply_eq_toLinearMap_pow] at hy
  · rw [(descent_eq_top_iff _).mpr hM]; exact le_top

/-- Finite ascent of $M_C$ implies finite ascent of $A$. -/
theorem hasFiniteAscent_left_of_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    {C : Y →L[ℂ] X} (h : HasFiniteAscent (upperTriangularBlock A B C).toLinearMap) :
    HasFiniteAscent A.toLinearMap :=
  (ascent_lt_top_iff _).mp
    ((ascent_left_le_upperTriangularBlock A B C).trans_lt ((ascent_lt_top_iff _).mpr h))

/-- Finite descent of $M_C$ implies finite descent of $B$. -/
theorem hasFiniteDescent_right_of_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    {C : Y →L[ℂ] X} (h : HasFiniteDescent (upperTriangularBlock A B C).toLinearMap) :
    HasFiniteDescent B.toLinearMap :=
  (descent_lt_top_iff _).mp
    ((descent_right_le_upperTriangularBlock A B C).trans_lt ((descent_lt_top_iff _).mpr h))

/-- If $A$ has infinite ascent, then $M_C$ has infinite ascent. -/
theorem lemma2_5_ascent (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X)
    (hA : ¬ HasFiniteAscent A.toLinearMap) :
    ¬ HasFiniteAscent (upperTriangularBlock A B C).toLinearMap :=
  fun hM ↦ hA (hasFiniteAscent_left_of_upperTriangularBlock hM)

/-- If $B$ has infinite descent, then $M_C$ has infinite descent. -/
theorem lemma2_5_descent (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X)
    (hB : ¬ HasFiniteDescent B.toLinearMap) :
    ¬ HasFiniteDescent (upperTriangularBlock A B C).toLinearMap :=
  fun hM ↦ hB (hasFiniteDescent_right_of_upperTriangularBlock hM)

/-- The ascent spectrum of $A$ is contained in the ascent spectrum of $M_C$. -/
theorem ascentSpec_left_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) : ascentSpec A ⊆ ascentSpec (upperTriangularBlock A B C) := fun μ hμ ↦ by
  rw [mem_ascentSpec_iff] at hμ ⊢
  exact upperTriangularBlock_sub_smul_id A B C μ ▸ lemma2_5_ascent _ _ _ hμ

/-- The descent spectrum of $B$ is contained in the descent spectrum of $M_C$. -/
theorem descentSpec_right_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) : descentSpec B ⊆ descentSpec (upperTriangularBlock A B C) := fun μ hμ ↦ by
  rw [mem_descentSpec_iff] at hμ ⊢
  exact upperTriangularBlock_sub_smul_id A B C μ ▸ lemma2_5_descent _ _ _ hμ

/-- If $M_C$ is Drazin invertible on $X \times Y$, then $B$ has finite descent, $A$ has finite
ascent, $A^*$ has finite descent, and $B^*$ has finite ascent. -/
theorem lemma2_2 [CompleteSpace X] [CompleteSpace Y] {A : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    {C : Y →L[ℂ] X} (hM : IsDrazinInvertible (upperTriangularBlock A B C)) :
    (HasFiniteDescent B.toLinearMap ∧ HasFiniteAscent A.toLinearMap) ∧
      (HasFiniteDescent (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap ∧
        HasFiniteAscent (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).toLinearMap) := by
  obtain ⟨hascM, hdscM⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hM
  obtain ⟨U, m, hUm⟩ := isDrazinInvertible_iff.mp
    ((isDrazinInvertible_precomp_iff (upperTriangularBlock A B C)).mpr hM)
  have hconj : IsDrazinInvertible ((prodSwapDualEquiv X Y).conjContinuousAlgEquiv
      (precomp ℂ (upperTriangularBlock A B C))) :=
    isDrazinInvertible_iff.mpr ⟨(prodSwapDualEquiv X Y).conjContinuousAlgEquiv U, m,
      hUm.map (prodSwapDualEquiv X Y).conjContinuousAlgEquiv⟩
  rw [conj_precomp_upperTriangularBlock] at hconj
  obtain ⟨hascM', hdscM'⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hconj
  exact ⟨⟨hasFiniteDescent_right_of_upperTriangularBlock hdscM,
      hasFiniteAscent_left_of_upperTriangularBlock hascM⟩,
    ⟨hasFiniteDescent_right_of_upperTriangularBlock hdscM',
      hasFiniteAscent_left_of_upperTriangularBlock hascM'⟩⟩

/-- Existential-corner formulation: if $M_C$ is Drazin invertible for some
$C \in \mathcal{B}(Y, X)$, then $\mathrm{des}(B) < \infty$, $\mathrm{asc}(A) < \infty$,
$\mathrm{des}(A^*) < \infty$, and $\mathrm{asc}(B^*) < \infty$. -/
theorem lemma2_2_exists [CompleteSpace X] [CompleteSpace Y] {A : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (h : ∃ C : Y →L[ℂ] X, IsDrazinInvertible (upperTriangularBlock A B C)) :
    (HasFiniteDescent B.toLinearMap ∧ HasFiniteAscent A.toLinearMap) ∧
      (HasFiniteDescent (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap ∧
        HasFiniteAscent (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).toLinearMap) :=
  let ⟨_, hC⟩ := h; lemma2_2 hC

end Lemma2_5_and_2_2

/-! ### 4. Lemma 2.6 (`main.tex:448-578`): Ascent and Descent under Invertible or Zero Blocks -/

section Lemma2_6

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- If both $A$ and $B$ have finite descent, then $M_C$ has finite descent for every $C$. -/
theorem hasFiniteDescent_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X)
    (hA : HasFiniteDescent A.toLinearMap) (hB : HasFiniteDescent B.toLinearMap) :
    HasFiniteDescent (upperTriangularBlock A B C).toLinearMap := by
  obtain ⟨p, hp⟩ := hA; obtain ⟨q, hq⟩ := hB
  let n := max p q
  have hAn : HasDescentAt A.toLinearMap n := hp.mono (le_max_left p q)
  have hBn : HasDescentAt B.toLinearMap n := hq.mono (le_max_right p q)
  refine ⟨2 * n, le_antisymm ?_
    (LinearMap.range_pow_succ_le (upperTriangularBlock A B C).toLinearMap (2 * n))⟩
  rintro _ ⟨⟨x₀, y₀⟩, rfl⟩
  obtain ⟨y₁, hy₁⟩ : (B ^ n) y₀ ∈ LinearMap.range ((B.toLinearMap : Module.End ℂ Y) ^ (n + 1)) :=
    hBn ▸ ⟨y₀, (pow_apply_eq_toLinearMap_pow B n y₀).symm⟩
  rw [← pow_apply_eq_toLinearMap_pow] at hy₁
  have hArange : LinearMap.range ((A.toLinearMap : Module.End ℂ X) ^ (2 * n + 1)) =
      LinearMap.range ((A.toLinearMap : Module.End ℂ X) ^ n) :=
    hAn.range_pow_eq_of_le (by omega : n ≤ 2 * n + 1)
  obtain ⟨x₁, hx₁⟩ : (A ^ n) ((A ^ n) x₀ + upperBlockCorner A B C n y₀ -
      upperBlockCorner A B C (n + 1) y₁) ∈
      LinearMap.range ((A.toLinearMap : Module.End ℂ X) ^ (2 * n + 1)) := by
    rw [hArange]; exact ⟨_, (pow_apply_eq_toLinearMap_pow A n _).symm⟩
  rw [← pow_apply_eq_toLinearMap_pow] at hx₁
  refine ⟨(x₁, y₁), ?_⟩
  rw [← pow_apply_eq_toLinearMap_pow, ← pow_apply_eq_toLinearMap_pow, pow_upperTriangularBlock,
    pow_upperTriangularBlock, upperTriangularBlock_apply, upperTriangularBlock_apply]
  refine Prod.ext ?_ ?_
  · calc (A ^ (2 * n + 1)) x₁ + upperBlockCorner A B C (2 * n + 1) y₁
        = (A ^ n) ((A ^ n) x₀ + upperBlockCorner A B C n y₀ -
            upperBlockCorner A B C (n + 1) y₁) +
            ((A ^ n) (upperBlockCorner A B C (n + 1) y₁) +
              upperBlockCorner A B C n ((B ^ (n + 1)) y₁)) := by
          rw [hx₁, show 2 * n + 1 = n + (n + 1) by omega, upperBlockCorner_add A B C n (n + 1),
            add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      _ = (A ^ n) ((A ^ n) x₀) + ((A ^ n) (upperBlockCorner A B C n y₀) +
            upperBlockCorner A B C n ((B ^ n) y₀)) := by rw [hy₁, map_sub, map_add]; abel
      _ = (A ^ (2 * n)) x₀ + upperBlockCorner A B C (2 * n) y₀ := by
          rw [Nat.two_mul n, pow_add, _root_.mul_apply_eq_comp, upperBlockCorner_add A B C n n,
            add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  · dsimp only
    rw [show 2 * n + 1 = n + (n + 1) by omega, pow_add, _root_.mul_apply_eq_comp, hy₁,
      Nat.two_mul, pow_add, _root_.mul_apply_eq_comp]

/-- If both $A$ and $B$ have finite ascent, then $M_C$ has finite ascent for every $C$. -/
theorem hasFiniteAscent_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X)
    (hA : HasFiniteAscent A.toLinearMap) (hB : HasFiniteAscent B.toLinearMap) :
    HasFiniteAscent (upperTriangularBlock A B C).toLinearMap := by
  obtain ⟨p, hp⟩ := hA; obtain ⟨q, hq⟩ := hB
  let n := max p q
  have hAn : HasAscentAt A.toLinearMap n := hp.mono (le_max_left p q)
  have hBn : HasAscentAt B.toLinearMap n := hq.mono (le_max_right p q)
  refine ⟨2 * n, le_antisymm
    (LinearMap.ker_pow_le_succ (upperTriangularBlock A B C).toLinearMap (2 * n)) ?_⟩
  rintro ⟨x₀, y₀⟩ hxy
  rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow, pow_upperTriangularBlock,
    upperTriangularBlock_apply] at hxy ⊢
  obtain ⟨hx2n1, hy2n1⟩ := Prod.mk.inj hxy
  have hy_ker : y₀ ∈ LinearMap.ker ((B.toLinearMap : Module.End ℂ Y) ^ n) := by
    rw [← hBn.ker_pow_eq_of_le (by omega : n ≤ 2 * n + 1), LinearMap.mem_ker,
      ← pow_apply_eq_toLinearMap_pow]
    exact hy2n1
  have hyn : (B ^ n) y₀ = 0 := by
    rwa [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow] at hy_ker
  have hU2n1 : upperBlockCorner A B C (2 * n + 1) y₀ =
      (A ^ (n + 1)) (upperBlockCorner A B C n y₀) := by
    rw [show 2 * n + 1 = (n + 1) + n by omega, upperBlockCorner_add A B C (n + 1) n,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hyn, map_zero, add_zero]
  have hz_ker1 : (A ^ n) x₀ + upperBlockCorner A B C n y₀ ∈
      LinearMap.ker ((A.toLinearMap : Module.End ℂ X) ^ (n + 1)) := by
    rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow, map_add,
      ← _root_.mul_apply_eq_comp, ← pow_add, show n + 1 + n = 2 * n + 1 by omega, ← hU2n1]
    exact hx2n1
  have hz_ker : (A ^ n) x₀ + upperBlockCorner A B C n y₀ ∈
      LinearMap.ker ((A.toLinearMap : Module.End ℂ X) ^ n) := hAn.symm ▸ hz_ker1
  rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow, map_add,
    ← _root_.mul_apply_eq_comp, ← pow_add, ← Nat.two_mul] at hz_ker
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [Nat.two_mul n, upperBlockCorner_add A B C n n, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hyn, map_zero, add_zero,
      ← Nat.two_mul]
    exact hz_ker
  · dsimp only
    rw [Prod.snd_zero, Nat.two_mul, pow_add, _root_.mul_apply_eq_comp, hyn, map_zero]

/-- The descent spectrum of $M_C$ is contained in $\sigma_{des}(A) \cup \sigma_{des}(B)$. -/
theorem descentSpec_upperTriangularBlock_subset_union (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    descentSpec (upperTriangularBlock A B C) ⊆ descentSpec A ∪ descentSpec B := by
  intro μ hμ
  by_contra hnot
  rw [Set.mem_union, not_or, mem_descentSpec_iff, mem_descentSpec_iff, not_not, not_not] at hnot
  rw [mem_descentSpec_iff, upperTriangularBlock_sub_smul_id] at hμ
  exact hμ (hasFiniteDescent_upperTriangularBlock C hnot.1 hnot.2)

/-- The ascent spectrum of $M_C$ is contained in $\sigma_{asc}(A) \cup \sigma_{asc}(B)$. -/
theorem ascentSpec_upperTriangularBlock_subset_union (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    ascentSpec (upperTriangularBlock A B C) ⊆ ascentSpec A ∪ ascentSpec B := by
  intro μ hμ
  by_contra hnot
  rw [Set.mem_union, not_or, mem_ascentSpec_iff, mem_ascentSpec_iff, not_not, not_not] at hnot
  rw [mem_ascentSpec_iff, upperTriangularBlock_sub_smul_id] at hμ
  exact hμ (hasFiniteAscent_upperTriangularBlock C hnot.1 hnot.2)

private lemma isUnit_bijective {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Z →L[ℂ] Z} (hT : IsUnit T) : Function.Bijective T := by
  obtain ⟨u, rfl⟩ := hT
  have h1 : (↑u⁻¹ : Z →L[ℂ] Z).comp (↑u : Z →L[ℂ] Z) = ContinuousLinearMap.id ℂ Z := by
    rw [← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def]
  have h2 : (↑u : Z →L[ℂ] Z).comp (↑u⁻¹ : Z →L[ℂ] Z) = ContinuousLinearMap.id ℂ Z := by
    rw [← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def]
  exact ⟨fun x y hxy ↦ (DFunLike.congr_fun h1 x).symm.trans
    ((congrArg (↑u⁻¹ : Z →L[ℂ] Z) hxy).trans (DFunLike.congr_fun h1 y)),
    fun y ↦ ⟨(↑u⁻¹ : Z →L[ℂ] Z) y, DFunLike.congr_fun h2 y⟩⟩

private lemma exists_pow_hasDescentAt_one {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Z →L[ℂ] Z} (hT : HasFiniteDescent T.toLinearMap) :
    ∃ p : ℕ, 1 ≤ p ∧ HasDescentAt (T ^ p).toLinearMap 1 := by
  obtain ⟨q, hq⟩ := hT
  refine ⟨max q 1, le_max_right q 1, ?_⟩
  have hp : HasDescentAt T.toLinearMap (max q 1) := hq.mono (le_max_left q 1)
  rw [hasDescentAt_iff, toLinearMap_pow, pow_one, ← pow_mul, mul_comm]
  exact (hp.range_pow_eq_of_le (Nat.le_mul_of_pos_left _ (by omega : 0 < 1 + 1))).symm

private lemma exists_pow_hasAscentAt_one {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Z →L[ℂ] Z} (hT : HasFiniteAscent T.toLinearMap) :
    ∃ p : ℕ, 1 ≤ p ∧ HasAscentAt (T ^ p).toLinearMap 1 := by
  obtain ⟨q, hq⟩ := hT
  refine ⟨max q 1, le_max_right q 1, ?_⟩
  have hp : HasAscentAt T.toLinearMap (max q 1) := hq.mono (le_max_left q 1)
  rw [hasAscentAt_iff, toLinearMap_pow, pow_one, ← pow_mul, mul_comm]
  exact (hp.ker_pow_eq_of_le (Nat.le_mul_of_pos_left _ (by omega : 0 < 1 + 1))).symm

private lemma hasDescentAt_one_of_isUnit_right {A' : X →L[ℂ] X} {B' : Y →L[ℂ] Y}
    {C' : Y →L[ℂ] X} (hB' : IsUnit B')
    (hM : HasDescentAt (upperTriangularBlock A' B' C').toLinearMap 1) :
    HasDescentAt A'.toLinearMap 1 := by
  refine le_antisymm ?_ (LinearMap.range_pow_succ_le A'.toLinearMap 1)
  rintro _ ⟨x, rfl⟩
  have hmem : (A' x, (0 : Y)) ∈
      LinearMap.range ((upperTriangularBlock A' B' C').toLinearMap ^ 1) :=
    ⟨(x, 0), by simp [pow_one]⟩
  obtain ⟨⟨x₁, y₁⟩, hxy⟩ := hM ▸ hmem
  rw [← pow_apply_eq_toLinearMap_pow, pow_upperTriangularBlock,
    upperTriangularBlock_apply] at hxy
  obtain ⟨hx₁, hy₁⟩ := Prod.mk.inj hxy
  have hy0 : y₁ = 0 := (isUnit_bijective (hB'.pow 2)).1 (hy₁.trans (map_zero (B' ^ 2)).symm)
  rw [hy0, map_zero, add_zero] at hx₁
  exact ⟨x₁, by simpa [pow_one, pow_apply_eq_toLinearMap_pow] using hx₁⟩

/-- If $B$ is invertible, then $M_C$ has finite descent if and only if $A$ has finite descent. -/
theorem lemma2_6_i {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X) (hB : IsUnit B) :
    HasFiniteDescent (upperTriangularBlock A B C).toLinearMap ↔
      HasFiniteDescent A.toLinearMap := by
  refine ⟨fun hM ↦ ?_, fun hA ↦ hasFiniteDescent_upperTriangularBlock C hA
    (HasFiniteDescent.of_surjective (isUnit_bijective hB).2)⟩
  obtain ⟨p, hp1, hpM⟩ := exists_pow_hasDescentAt_one hM
  rw [pow_upperTriangularBlock] at hpM
  have hAp := hasDescentAt_one_of_isUnit_right (hB.pow p) hpM
  rw [toLinearMap_pow] at hAp
  exact (hasFiniteDescent_pow_iff hp1).mp ⟨1, hAp⟩

private lemma hasDescentAt_one_of_zero_right {A' : X →L[ℂ] X} {C' : Y →L[ℂ] X}
    (hM : HasDescentAt (upperTriangularBlock A' (0 : Y →L[ℂ] Y) C').toLinearMap 1) :
    HasDescentAt A'.toLinearMap 1 := by
  refine le_antisymm ?_ (LinearMap.range_pow_succ_le A'.toLinearMap 1)
  rintro _ ⟨x, rfl⟩
  have hmem : (A' x, (0 : Y)) ∈
      LinearMap.range ((upperTriangularBlock A' (0 : Y →L[ℂ] Y) C').toLinearMap ^ 3) := by
    rw [hM.range_pow_eq_of_le (by omega : 1 ≤ 3)]
    exact ⟨(x, 0), by simp [pow_one]⟩
  obtain ⟨⟨x₁, y₁⟩, hxy⟩ := hmem
  rw [← pow_apply_eq_toLinearMap_pow] at hxy
  have hcube : (upperTriangularBlock A' (0 : Y →L[ℂ] Y) C' ^ 3) (x₁, y₁) =
      ((A' ^ 2) (A' x₁ + C' y₁), 0) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', show (2 : ℕ) = 1 + 1 from rfl, pow_succ',
      pow_one, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    simp [sq]
  rw [hcube] at hxy
  exact ⟨A' x₁ + C' y₁, by
    simpa [pow_one, pow_apply_eq_toLinearMap_pow] using (Prod.mk.inj hxy).1⟩

/-- If $B = 0$, then $M_C$ has finite descent if and only if $A$ has finite descent. -/
theorem lemma2_6_ii {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X) (hB : B = 0) :
    HasFiniteDescent (upperTriangularBlock A B C).toLinearMap ↔
      HasFiniteDescent A.toLinearMap := by
  subst hB
  refine ⟨fun hM ↦ ?_, fun hA ↦ hasFiniteDescent_upperTriangularBlock C hA
    ⟨1, by rw [hasDescentAt_iff]; simp⟩⟩
  obtain ⟨p, hp1, hpM⟩ := exists_pow_hasDescentAt_one hM
  rw [pow_upperTriangularBlock, zero_pow (by omega : p ≠ 0)] at hpM
  have hAp := hasDescentAt_one_of_zero_right hpM
  rw [toLinearMap_pow] at hAp
  exact (hasFiniteDescent_pow_iff hp1).mp ⟨1, hAp⟩

private lemma hasAscentAt_one_of_isUnit_left {A' : X →L[ℂ] X} {B' : Y →L[ℂ] Y}
    {C' : Y →L[ℂ] X} (hA' : IsUnit A')
    (hM : HasAscentAt (upperTriangularBlock A' B' C').toLinearMap 1) :
    HasAscentAt B'.toLinearMap 1 := by
  refine le_antisymm (LinearMap.ker_pow_le_succ B'.toLinearMap 1) fun y hy ↦ ?_
  rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow] at hy ⊢
  obtain ⟨u, rfl⟩ := hA'
  let invA : X →L[ℂ] X := ↑u⁻¹
  have hmul_inv (z : X) : (u : X →L[ℂ] X) (invA z) = z := by
    change ((u : X →L[ℂ] X) * invA) z = z; rw [Units.mul_inv]; rfl
  let x : X := -invA (invA ((u : X →L[ℂ] X) (C' y) + C' (B' y)))
  have hsq : (upperTriangularBlock (u : X →L[ℂ] X) B' C' ^ 2) (x, y) = 0 := by
    rw [sq, _root_.mul_apply_eq_comp, upperTriangularBlock_apply, upperTriangularBlock_apply]
    refine Prod.ext (by simp only [x, map_add, map_neg, hmul_inv, Prod.fst_zero]; abel) ?_
    change (B' * B') y = 0; rwa [← sq]
  have hker2 : (x, y) ∈
      LinearMap.ker ((upperTriangularBlock (u : X →L[ℂ] X) B' C').toLinearMap ^ 2) := by
    rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow]; exact hsq
  have hker1 := hM.symm ▸ hker2
  rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow, pow_one,
    upperTriangularBlock_apply] at hker1
  simpa [pow_one] using (Prod.mk.inj hker1).2

/-- If $A$ is invertible, then $M_C$ has finite ascent if and only if $B$ has finite ascent. -/
theorem lemma2_6_iii {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X) (hA : IsUnit A) :
    HasFiniteAscent (upperTriangularBlock A B C).toLinearMap ↔
      HasFiniteAscent B.toLinearMap := by
  refine ⟨fun hM ↦ ?_, fun hB ↦ hasFiniteAscent_upperTriangularBlock C
    (HasFiniteAscent.of_injective (isUnit_bijective hA).1) hB⟩
  obtain ⟨p, hp1, hpM⟩ := exists_pow_hasAscentAt_one hM
  rw [pow_upperTriangularBlock] at hpM
  have hBp := hasAscentAt_one_of_isUnit_left (hA.pow p) hpM
  rw [toLinearMap_pow] at hBp
  exact (hasFiniteAscent_pow_iff hp1).mp ⟨1, hBp⟩

private lemma hasAscentAt_one_of_zero_left {B' : Y →L[ℂ] Y} {C' : Y →L[ℂ] X}
    (hM : HasAscentAt (upperTriangularBlock (0 : X →L[ℂ] X) B' C').toLinearMap 1) :
    HasAscentAt B'.toLinearMap 1 := by
  refine le_antisymm (LinearMap.ker_pow_le_succ B'.toLinearMap 1) fun y hy ↦ ?_
  rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow] at hy ⊢
  have hB2 : B' (B' y) = 0 := by rwa [sq, _root_.mul_apply_eq_comp] at hy
  have hcube : (upperTriangularBlock (0 : X →L[ℂ] X) B' C' ^ 3) (0, y) = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', show (2 : ℕ) = 1 + 1 from rfl, pow_succ',
      pow_one, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    simp [hB2]
  have hker1 : ((0 : X), y) ∈
      LinearMap.ker ((upperTriangularBlock (0 : X →L[ℂ] X) B' C').toLinearMap ^ 1) := by
    rw [← hM.ker_pow_eq_of_le (by omega : 1 ≤ 3), LinearMap.mem_ker,
      ← pow_apply_eq_toLinearMap_pow]
    exact hcube
  rw [LinearMap.mem_ker, ← pow_apply_eq_toLinearMap_pow, pow_one,
    upperTriangularBlock_apply] at hker1
  simpa [pow_one] using (Prod.mk.inj hker1).2

/-- If $A = 0$, then $M_C$ has finite ascent if and only if $B$ has finite ascent. -/
theorem lemma2_6_iv {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X) (hA : A = 0) :
    HasFiniteAscent (upperTriangularBlock A B C).toLinearMap ↔
      HasFiniteAscent B.toLinearMap := by
  subst hA
  refine ⟨fun hM ↦ ?_, fun hB ↦ hasFiniteAscent_upperTriangularBlock C
    ⟨1, by rw [hasAscentAt_iff]; simp⟩ hB⟩
  obtain ⟨p, hp1, hpM⟩ := exists_pow_hasAscentAt_one hM
  rw [pow_upperTriangularBlock, zero_pow (by omega : p ≠ 0)] at hpM
  have hBp := hasAscentAt_one_of_zero_left hpM
  rw [toLinearMap_pow] at hBp
  exact (hasFiniteAscent_pow_iff hp1).mp ⟨1, hBp⟩

end Lemma2_6

/-! ### 5. Lemma 2.7(i)–(ii) and Lemma 2.4(iv) (`main.tex:438, 586-624`) -/

section Lemma2_7_and_2_4

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma hasFiniteAscent_conj_iff {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : Z ≃L[ℂ] W) (T : Z →L[ℂ] Z) :
    HasFiniteAscent (e.conjContinuousAlgEquiv T).toLinearMap ↔ HasFiniteAscent T.toLinearMap := by
  rw [← ascent_lt_top_iff, ← ascent_lt_top_iff]
  exact Iff.of_eq (congrArg (· < ⊤) (ascent_conj e.toLinearEquiv T.toLinearMap))

private lemma hasFiniteDescent_conj_iff {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : Z ≃L[ℂ] W) (T : Z →L[ℂ] Z) :
    HasFiniteDescent (e.conjContinuousAlgEquiv T).toLinearMap ↔
      HasFiniteDescent T.toLinearMap := by
  rw [← descent_lt_top_iff, ← descent_lt_top_iff]
  exact Iff.of_eq (congrArg (· < ⊤) (descent_conj e.toLinearEquiv T.toLinearMap))

private lemma isDrazinInvertible_toLinearMap_of_clm {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] {T : Z →L[ℂ] Z} (hT : IsDrazinInvertible T) :
    IsDrazinInvertible T.toLinearMap :=
  let ⟨S, k, hc, hSTS, hpow⟩ := hT
  ⟨S.toLinearMap, k,
    by rw [Commute, SemiconjBy, ← toLinearMap_mul, ← toLinearMap_mul, hc.eq],
    by rw [← toLinearMap_mul, ← toLinearMap_mul, hSTS],
    by rw [← toLinearMap_pow, ← toLinearMap_mul, ← toLinearMap_mul, hpow]⟩

/-- If $A$ is Drazin invertible, then $M_C$ has finite ascent (respectively, finite descent) if
and only if $B$ has finite ascent (respectively, finite descent). -/
theorem lemma2_7_i {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X) (hA : IsDrazinInvertible A) :
    (HasFiniteAscent (upperTriangularBlock A B C).toLinearMap ↔ HasFiniteAscent B.toLinearMap) ∧
      (HasFiniteDescent (upperTriangularBlock A B C).toLinearMap ↔
        HasFiniteDescent B.toLinearMap) := by
  refine ⟨?_, hasFiniteDescent_right_of_upperTriangularBlock, fun hB ↦
    hasFiniteDescent_upperTriangularBlock C
      (hasFiniteDescent_of_isDrazinInvertible (isDrazinInvertible_toLinearMap_of_clm hA)) hB⟩
  obtain ⟨M, N, hMN, hM, hN, hA₁, k₀, hk₀⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_exists_isTopCompl_isUnit_isNilpotent.mp hA
  let k := max k₀ 1; have hk1 : 1 ≤ k := le_max_right k₀ 1
  let A₁ : M →L[ℂ] M := A.restrict hM; let A₂ : N →L[ℂ] N := A.restrict hN
  have hA₂k : A₂ ^ k = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k₀ 1 : k₀ ≤ k)
    change A₂ ^ max k₀ 1 = 0; rw [hd, pow_add, hk₀, zero_mul]
  let eX : (M × N) ≃L[ℂ] X := M.prodEquivOfIsTopCompl N hMN
  let E : (M × (N × Y)) ≃L[ℂ] (X × Y) :=
    (ContinuousLinearEquiv.prodAssoc ℂ M N Y).symm.trans
      (eX.prodCongr (ContinuousLinearEquiv.refl ℂ Y))
  let C' : Y →L[ℂ] M × N := (eX.symm : X →L[ℂ] M × N).comp C
  let C₁ : Y →L[ℂ] M := (ContinuousLinearMap.fst ℂ M N).comp C'
  let C₂ : Y →L[ℂ] N := (ContinuousLinearMap.snd ℂ M N).comp C'
  let D : (N × Y) →L[ℂ] (N × Y) := upperTriangularBlock A₂ B C₂
  let Mtilde : (M × (N × Y)) →L[ℂ] (M × (N × Y)) :=
    upperTriangularBlock A₁ D (C₁.comp (ContinuousLinearMap.snd ℂ N Y))
  have hconj : E.conjContinuousAlgEquiv Mtilde = upperTriangularBlock A B C := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    obtain ⟨m, n, rfl⟩ : ∃ m n, eX (m, n) = x :=
      ⟨(eX.symm x).1, (eX.symm x).2, by simp [Prod.mk.eta]⟩
    have hCy : (C₁ y : X) + (C₂ y : X) = C y := by
      have h1 : eX (C₁ y, C₂ y) = C y := eX.apply_symm_apply (C y)
      rwa [Submodule.prodEquivOfIsTopCompl_apply] at h1
    have hE_symm : E.symm (eX (m, n), y) = (m, (n, y)) := E.symm_apply_eq.mpr rfl
    have hMtilde : Mtilde (m, (n, y)) = (A₁ m + C₁ y, (A₂ n + C₂ y, B y)) := by
      simp [Mtilde, D, upperTriangularBlock_apply]
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, hE_symm, hMtilde, upperTriangularBlock_apply]
    refine Prod.ext ?_ rfl
    change eX (A₁ m + C₁ y, A₂ n + C₂ y) = A (eX (m, n)) + C y
    rw [Submodule.prodEquivOfIsTopCompl_apply, Submodule.prodEquivOfIsTopCompl_apply,
      Submodule.coe_add, Submodule.coe_add, map_add]
    change A (m : X) + (C₁ y : X) + (A (n : X) + (C₂ y : X)) = A (m : X) + A (n : X) + C y
    rw [← hCy]; abel
  rw [← hconj, hasFiniteAscent_conj_iff E Mtilde, lemma2_6_iii _ hA₁,
    ← hasFiniteAscent_pow_iff hk1 (f := D.toLinearMap), ← toLinearMap_pow,
    pow_upperTriangularBlock, lemma2_6_iv _ hA₂k, toLinearMap_pow, hasFiniteAscent_pow_iff hk1]

/-- If $B$ is Drazin invertible, then $M_C$ has finite descent (respectively, finite ascent) if
and only if $A$ has finite descent (respectively, finite ascent). -/
theorem lemma2_7_ii {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X) (hB : IsDrazinInvertible B) :
    (HasFiniteDescent (upperTriangularBlock A B C).toLinearMap ↔ HasFiniteDescent A.toLinearMap) ∧
      (HasFiniteAscent (upperTriangularBlock A B C).toLinearMap ↔
        HasFiniteAscent A.toLinearMap) := by
  refine ⟨?_, hasFiniteAscent_left_of_upperTriangularBlock, fun hA ↦
    hasFiniteAscent_upperTriangularBlock C hA
      (hasFiniteAscent_of_isDrazinInvertible (isDrazinInvertible_toLinearMap_of_clm hB))⟩
  obtain ⟨M, N, hMN, hM, hN, hB₁, k₀, hk₀⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_exists_isTopCompl_isUnit_isNilpotent.mp hB
  let k := max k₀ 1; have hk1 : 1 ≤ k := le_max_right k₀ 1
  let B₁ : M →L[ℂ] M := B.restrict hM; let B₂ : N →L[ℂ] N := B.restrict hN
  have hB₂k : B₂ ^ k = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k₀ 1 : k₀ ≤ k)
    change B₂ ^ max k₀ 1 = 0; rw [hd, pow_add, hk₀, zero_mul]
  let eY : (N × M) ≃L[ℂ] Y := N.prodEquivOfIsTopCompl M (Submodule.isTopCompl_comm.mp hMN)
  let F : ((X × N) × M) ≃L[ℂ] (X × Y) :=
    (ContinuousLinearEquiv.prodAssoc ℂ X N M).trans
      ((ContinuousLinearEquiv.refl ℂ X).prodCongr eY)
  let CN : N →L[ℂ] X := C.comp N.subtypeL; let CM : M →L[ℂ] X := C.comp M.subtypeL
  let D' : (X × N) →L[ℂ] (X × N) := upperTriangularBlock A B₂ CN
  let Mhat : ((X × N) × M) →L[ℂ] ((X × N) × M) :=
    upperTriangularBlock D' B₁ ((ContinuousLinearMap.inl ℂ X N).comp CM)
  have hconj : F.conjContinuousAlgEquiv Mhat = upperTriangularBlock A B C := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    obtain ⟨n, m, rfl⟩ : ∃ n m, eY (n, m) = y :=
      ⟨(eY.symm y).1, (eY.symm y).2, by simp [Prod.mk.eta]⟩
    have hF_symm : F.symm (x, eY (n, m)) = ((x, n), m) := F.symm_apply_eq.mpr rfl
    have hMhat : Mhat ((x, n), m) = ((A x + CN n + CM m, B₂ n), B₁ m) := by
      simp [Mhat, D', upperTriangularBlock_apply, add_assoc]
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, hF_symm, hMhat, upperTriangularBlock_apply]
    refine Prod.ext ?_ ?_
    · change A x + C (n : Y) + C (m : Y) = A x + C (eY (n, m))
      rw [Submodule.prodEquivOfIsTopCompl_apply, map_add, add_assoc]
    · change eY (B₂ n, B₁ m) = B (eY (n, m))
      rw [Submodule.prodEquivOfIsTopCompl_apply, Submodule.prodEquivOfIsTopCompl_apply, map_add]
      rfl
  rw [← hconj, hasFiniteDescent_conj_iff F Mhat, lemma2_6_i _ hB₁,
    ← hasFiniteDescent_pow_iff hk1 (f := D'.toLinearMap), ← toLinearMap_pow,
    pow_upperTriangularBlock, lemma2_6_ii _ hB₂k, toLinearMap_pow, hasFiniteDescent_pow_iff hk1]

/-- If $A$ and $B$ are Drazin invertible on Banach spaces, then $M_C$ is Drazin invertible. -/
theorem isDrazinInvertible_upperTriangularBlock_of_left_right [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (C : Y →L[ℂ] X)
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) :
    IsDrazinInvertible (upperTriangularBlock A B C) :=
  let ⟨hascB, hdscB⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hB
  let ⟨h1, h2⟩ := lemma2_7_i C hA
  ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨h1.mpr hascB, h2.mpr hdscB⟩

/-- If $A$ and $M_C$ are Drazin invertible on Banach spaces, then $B$ is Drazin invertible. -/
theorem isDrazinInvertible_right_of_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (hA : IsDrazinInvertible A) (hM : IsDrazinInvertible (upperTriangularBlock A B C)) :
    IsDrazinInvertible B :=
  let ⟨hascM, hdscM⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hM
  let ⟨h1, h2⟩ := lemma2_7_i C hA
  ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨h1.mp hascM, h2.mp hdscM⟩

/-- If $B$ and $M_C$ are Drazin invertible on Banach spaces, then $A$ is Drazin invertible. -/
theorem isDrazinInvertible_left_of_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (hB : IsDrazinInvertible B) (hM : IsDrazinInvertible (upperTriangularBlock A B C)) :
    IsDrazinInvertible A :=
  let ⟨hascM, hdscM⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hM
  let ⟨h1, h2⟩ := lemma2_7_ii C hB
  ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨h2.mp hascM, h1.mp hdscM⟩

/-- Two-out-of-three Drazin invertibility for upper-triangular operator matrices: if any two of
$A$, $B$, and $M_C$ are Drazin invertible on complex Banach spaces, then so is the third. -/
theorem lemma2_4_iv [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (IsDrazinInvertible A → IsDrazinInvertible B →
        IsDrazinInvertible (upperTriangularBlock A B C)) ∧
      (IsDrazinInvertible A → IsDrazinInvertible (upperTriangularBlock A B C) →
        IsDrazinInvertible B) ∧
      (IsDrazinInvertible B → IsDrazinInvertible (upperTriangularBlock A B C) →
        IsDrazinInvertible A) :=
  ⟨isDrazinInvertible_upperTriangularBlock_of_left_right C,
    isDrazinInvertible_right_of_upperTriangularBlock,
    isDrazinInvertible_left_of_upperTriangularBlock⟩

/-- The Drazin spectrum of $M_C$ is contained in $\sigma_D(A) \cup \sigma_D(B)$. -/
theorem drazinSpec_upperTriangularBlock_subset_union [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    drazinSpec (upperTriangularBlock A B C) ⊆ drazinSpec A ∪ drazinSpec B := by
  intro μ hμ; by_contra hnot
  rw [Set.mem_union, not_or, mem_drazinSpec_iff, mem_drazinSpec_iff, not_not, not_not] at hnot
  rw [mem_drazinSpec_iff, upperTriangularBlock_sub_smul_id] at hμ
  exact hμ (isDrazinInvertible_upperTriangularBlock_of_left_right C hnot.1 hnot.2)

end Lemma2_7_and_2_4

end

end Papers.arxiv_0906_5055
