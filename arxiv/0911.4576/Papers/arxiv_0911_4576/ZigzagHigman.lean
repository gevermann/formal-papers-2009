module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Centers of symmetric cellular
   algebras", arXiv:0911.4576 (v1), https://arxiv.org/abs/0911.4576. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_4576.CenterDimension
public import Papers.arxiv_0911_4576.ZigzagDualBasis
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Higman Ideal, Tridiagonal Determinant, and Strict Containment $H(A) \subsetneq L(A)$

Completion of Section 3, Example 1 for the linear-quiver zigzag algebra ($n \ge 2$) from Yanbo Li,
*Centers of symmetric cellular algebras* (`arXiv:0911.4576v1`, `main.tex` lines 550–581):

* **Rank of the $(n+1) \times n$ cell-center matrix**: `rank_pathCellCenterMatrix` proves
  $\mathrm{rank}(\mathrm{pathCellCenterMatrix}) = n$.
* **Higman transfer map**: `pathHigmanLinearMap_idempotent`, `pathHigmanLinearMap_arrow`,
  `pathHigmanLinearMap_volume`, `pathHigmanLinearMap_idempotent_zero`,
  `pathHigmanLinearMap_idempotent_mid`, `pathHigmanLinearMap_idempotent_last`, and
  `pathHigmanSubmodule_eq_map_higmanIdeal`.
* **Higman-generator discrepancy witness**: `paperStatedHigmanSpan_not_contains_higman` shows the
  truncated span of $\mathrm{vol}_0, \dots, \mathrm{vol}_{n-2}$ misses $H(e_{n-2})$ for all
  $n \ge 2$ and every field $K$.
* **Tridiagonal determinant and strict containment**: `det_pathHigmanTridiagonal` computes
  $\det T_n = n + 1$, giving `finrank_pathHigmanSubmodule_eq_iff`,
  `finrank_pathHigmanSubmodule_lt_iff_dvd`, `pathHigmanSubmodule_lt_cellCenterSubmodule_iff_dvd`,
  and the ideal-level characterizations `higmanIdeal_lt_cellCenterIdeal_iff` and
  `higmanIdeal_eq_cellCenterIdeal_iff`.
* **Joint non-vacuity witness**: `zigzag_center_higman_witness` instantiates Section 3 on
  $(K, n) = (\mathbb{F}_3, 2)$.

## Main declarations

* `Papers.«arxiv-0911.4576».rank_pathCellCenterMatrix`: $\mathrm{rank} = n$ (`main.tex` line 558).
* `Papers.«arxiv-0911.4576».pathHigmanLinearMap_idempotent`,
  `Papers.«arxiv-0911.4576».pathHigmanLinearMap_arrow`,
  `Papers.«arxiv-0911.4576».pathHigmanLinearMap_volume`,
  `Papers.«arxiv-0911.4576».pathHigmanLinearMap_idempotent_zero`,
  `Papers.«arxiv-0911.4576».pathHigmanLinearMap_idempotent_mid`,
  `Papers.«arxiv-0911.4576».pathHigmanLinearMap_idempotent_last`: explicit Higman transfer values.
* `Papers.«arxiv-0911.4576».paperStatedHigmanSpan_not_contains_higman`: formal witness for the
  index discrepancy in `main.tex` lines 550–556.
* `Papers.«arxiv-0911.4576».det_pathHigmanTridiagonal`: $\det T_n = n + 1$.
* `Papers.«arxiv-0911.4576».finrank_pathHigmanSubmodule_eq_iff`,
  `Papers.«arxiv-0911.4576».finrank_pathHigmanSubmodule_lt_iff_dvd`,
  `Papers.«arxiv-0911.4576».pathHigmanSubmodule_lt_cellCenterSubmodule_iff_dvd`,
  `Papers.«arxiv-0911.4576».higmanIdeal_lt_cellCenterIdeal_iff`,
  `Papers.«arxiv-0911.4576».higmanIdeal_eq_cellCenterIdeal_iff`: exact characteristic criterion
  $\mathrm{char}(K) \mid n + 1$ for $H(A) \subsetneq L(A)$.
* `Papers.«arxiv-0911.4576».zigzag_center_higman_witness`: joint non-vacuity witness for
  Theorems 3.2(2)–(3), Theorems 3.3(1)–(3), Proposition 3.4, and Example 1.

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`, Section 3, Example 1,
  lines 550–581):
  * Matrix rank $\dim_K L(A) = n$ (lines 558–566): `rank_pathCellCenterMatrix`.
  * Higman ideal generators (lines 550–556): `pathHigmanLinearMap_idempotent`,
    `pathHigmanLinearMap_idempotent_zero`, `pathHigmanLinearMap_idempotent_mid`,
    `pathHigmanLinearMap_idempotent_last`, `pathHigmanLinearMap_arrow`,
    `pathHigmanLinearMap_volume`, `pathHigmanSubmodule_eq_map_higmanIdeal`,
    `paperStatedHigmanSpan_not_contains_higman`.
  * Tridiagonal determinant $n + 1$ and $H(A) \subsetneq L(A) \iff \mathrm{char}(K) \mid n + 1$
    (lines 568–581): `det_pathHigmanTridiagonal`, `finrank_pathHigmanSubmodule_eq_iff`,
    `finrank_pathHigmanSubmodule_lt_iff`, `finrank_pathHigmanSubmodule_lt_iff_dvd`,
    `pathHigmanSubmodule_lt_cellCenterSubmodule_iff`,
    `pathHigmanSubmodule_lt_cellCenterSubmodule_iff_dvd`,
    `pathHigmanSubmodule_eq_cellCenterSubmodule_iff`, `higmanIdeal_lt_cellCenterIdeal_iff`,
    `higmanIdeal_eq_cellCenterIdeal_iff`.

## Formalization notes

* Example 1, Higman generators (lines 550–556): the paper omits $+\alpha_{n-1}' \alpha_{n-1}$ from
  $H(e_{n-1})$ (0-based `e (n - 2)`) and omits $H(e_n)$ (0-based `e (n - 1)`) entirely. Verified by
  `paperStatedHigmanSpan_not_contains_higman`, `pathHigmanLinearMap_idempotent_mid`, and
  `pathHigmanLinearMap_idempotent_last`.
-/

public section

namespace Papers.arxiv_0911_4576

open Module Submodule TauCeti
open scoped Matrix

/-! ### 1. Rank of the Cell-Center Generator Matrix -/

/-- **Rank of the $(n + 1) \times n$ generator matrix (`main.tex` lines 558–566)**: over every
field $K$ and every $n \in \mathbb{N}$, `pathCellCenterMatrix K n` has rank $n$. -/
theorem rank_pathCellCenterMatrix (K : Type*) [Field K] (n : ℕ) :
    (pathCellCenterMatrix K n).rank = n := by
  let M := pathCellCenterMatrix K n
  have hli : LinearIndependent K Mᵀ.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hstrong : ∀ m : ℕ, ∀ hm : m < n, c ⟨m, hm⟩ = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        have hrow := congrFun hc ⟨m, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row_apply,
          Matrix.transpose_apply, smul_eq_mul, M, pathCellCenterMatrix_apply] at hrow
        rw [Finset.sum_eq_single ⟨m, hm⟩] at hrow
        · simpa using hrow
        · intro j _ hjm
          have hj_ne : m ≠ j.1 := fun h ↦ hjm (Fin.ext h.symm)
          by_cases h1 : m = j.1 + 1
          · rw [ih j.1 (by omega) j.isLt, zero_mul]
          · simp [hj_ne, h1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    intro j
    exact hstrong j.1 j.2
  rw [← Matrix.rank_transpose, LinearIndependent.rank_matrix hli, Fintype.card_fin]

/-! ### 2. Higman Transfer Map and Discrepancy Witness -/

private lemma pathZigzagTrace_dual_zigzagBasis (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (b : ZigzagBasisIndex (SimpleGraph.pathGraph n)) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).dualBasis
      (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)) b =
      match b with
      | .inl j => pathVolume K n j
      | .inr (.inl d) => zigzagMk K (SimpleGraph.pathGraph n)
          (PathAlgebra.ofArrow (DoubledQuiver.arrow (SimpleGraph.pathGraph n) d.symm.adj))
      | .inr (.inr j) => pathIdempotent K n j - pathVolume K n j := by
  let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
  let D : ZigzagBasisIndex (SimpleGraph.pathGraph n) →
      nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) := fun c ↦
    match c with
    | .inl j => pathVolume K n j
    | .inr (.inl d) => zigzagMk K (SimpleGraph.pathGraph n)
        (PathAlgebra.ofArrow (DoubledQuiver.arrow (SimpleGraph.pathGraph n) d.symm.adj))
    | .inr (.inr j) => pathIdempotent K n j - pathVolume K n j
  refine (congrFun ((isSymmetrizingTrace_pathZigzagTrace K hn).eq_dualBasis_of_apply_mul Z
    (D := D) fun i j ↦ ?_) b).symm
  have hD : D j = pathTraceTwistInv K n *
      Z (zigzagDualIndex (SimpleGraph.pathGraph n) j) := by
    rcases j with r | d | r
    · simp only [D, Z, zigzagDualIndex_inl, zigzagBasis_apply, zigzagBasisFun_inr_inr,
        ← pathVolume_def, pathTraceTwistInv_mul_pathVolume]
    · simp only [D, Z, zigzagDualIndex_inr_inl, zigzagBasis_apply, zigzagBasisFun_inr_inl,
        pathTraceTwistInv_mul_ofArrow]
    · simp only [D, Z, zigzagDualIndex_inr_inr, zigzagBasis_apply, zigzagBasisFun_inl,
        ← pathIdempotent_def, pathTraceTwistInv_mul_pathIdempotent]
  rw [hD, pathZigzagTrace_eq_zigzagTrace_mul, mul_assoc, ← mul_assoc (pathTraceTwist K n),
    pathTraceTwist_mul_inv, one_mul, ← zigzagTracePairing_apply, zigzagBasis_apply,
    zigzagBasis_apply, zigzagTracePairing_zigzagBasisFun, zigzagDualIndex_zigzagDualIndex]
  by_cases hij : i = j <;> simp [hij]

/-- The Higman transfer map applied to a vertex idempotent $e_k$ gives the $k$-th row of the
$n \times n$ tridiagonal matrix $(1, 2, 1)$ in the volume basis. -/
theorem pathHigmanLinearMap_idempotent (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap (pathCellularBasis K hn).basis
      (pathIdempotent K n k) =
      ∑ j : Fin n, Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n k j •
        pathVolume K n j := by
  let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
  let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
  rw [hτ.higmanLinearMap_eq_of_basis (pathCellularBasis K hn).basis Z, hτ.higmanLinearMap_apply]
  have hsum_idx : ∀ f : ZigzagBasisIndex (SimpleGraph.pathGraph n) →
      nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n),
      (∑ b, f b) = (∑ j : Fin n, f (.inl j)) +
        (∑ d : (SimpleGraph.pathGraph n).Dart, f (.inr (.inl d))) +
        (∑ j : Fin n, f (.inr (.inr j))) := fun f ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rw [hsum_idx]
  have h1 : (∑ j : Fin n, hτ.dualBasis Z (.inl j) * pathIdempotent K n k * Z (.inl j)) =
      pathVolume K n k := by
    rw [Finset.sum_eq_single k]
    · rw [pathZigzagTrace_dual_zigzagBasis]
      dsimp only
      rw [zigzagBasis_apply, zigzagBasisFun_inl, pathVolume_def, pathIdempotent_def,
        zigzagVolume_mul_zigzagMk_vertexIdempotent, zigzagVolume_mul_zigzagMk_vertexIdempotent]
    · intro j _ hjk
      rw [pathZigzagTrace_dual_zigzagBasis]
      dsimp only
      rw [zigzagBasis_apply, zigzagBasisFun_inl, pathVolume_def, pathIdempotent_def,
        zigzagVolume_mul_zigzagMk_vertexIdempotent_of_ne K _ hjk.symm, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h2 : (∑ d : (SimpleGraph.pathGraph n).Dart,
      hτ.dualBasis Z (.inr (.inl d)) * pathIdempotent K n k * Z (.inr (.inl d))) =
      ∑ j : Fin n, (if (k : ℕ) + 1 = j ∨ (k : ℕ) = j + 1 then (1 : K) else 0) •
        pathVolume K n j := by
    have hterm : ∀ d : (SimpleGraph.pathGraph n).Dart,
        hτ.dualBasis Z (.inr (.inl d)) * pathIdempotent K n k * Z (.inr (.inl d)) =
          if d.snd = k then pathVolume K n d.fst else 0 := fun d ↦ by
      rcases d with ⟨⟨u, v⟩, huv⟩
      rw [pathZigzagTrace_dual_zigzagBasis]
      dsimp only
      rw [zigzagBasis_apply, zigzagBasisFun_inr_inl, pathIdempotent_def, mul_assoc]
      by_cases hdk : v = k
      · subst hdk
        rw [ite_eq_left rfl, zigzagMk_vertexIdempotent_mul_ofArrow K _ ⟨(u, v), huv⟩,
          pathVolume_def]
        exact zigzagMk_ofArrow_mul_ofArrow_symm K (SimpleGraph.pathGraph n) ⟨(v, u), huv.symm⟩
      · rw [ite_eq_right hdk,
          zigzagMk_vertexIdempotent_mul_ofArrow_of_ne K _ ⟨(u, v), huv⟩ (Ne.symm hdk), mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter (p := fun d : (SimpleGraph.pathGraph n).Dart ↦ d.snd = k)]
    have hsum_bij : (∑ d ∈ Finset.univ.filter (fun d : (SimpleGraph.pathGraph n).Dart ↦
          d.snd = k), pathVolume K n d.fst) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (SimpleGraph.pathGraph n).Adj j k),
          pathVolume K n j := by
      refine Finset.sum_bij (fun d _ ↦ d.fst) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [← hd]; exact d.adj
      · rintro ⟨⟨u₁, v₁⟩, h₁⟩ hd₁ ⟨⟨u₂, v₂⟩, h₂⟩ hd₂ hfst
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
        dsimp only at hfst hd₁ hd₂
        subst hfst hd₁ hd₂
        rfl
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨(j, k), hj⟩, by simp, rfl⟩
    rw [hsum_bij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : (SimpleGraph.pathGraph n).Adj j k
    · rw [ite_eq_left hadj]
      have h' : (k : ℕ) + 1 = j ∨ (k : ℕ) = j + 1 := by
        rw [SimpleGraph.pathGraph_adj] at hadj; omega
      simp [h']
    · rw [ite_eq_right hadj]
      have h' : ¬ ((k : ℕ) + 1 = j ∨ (k : ℕ) = j + 1) := by
        rw [SimpleGraph.pathGraph_adj] at hadj; omega
      simp [h']
  have h3 : (∑ j : Fin n, hτ.dualBasis Z (.inr (.inr j)) * pathIdempotent K n k *
      Z (.inr (.inr j))) = pathVolume K n k := by
    rw [Finset.sum_eq_single k]
    · rw [pathZigzagTrace_dual_zigzagBasis]
      dsimp only
      simp only [Z, zigzagBasis_apply, zigzagBasisFun_inr_inr, pathIdempotent_def, pathVolume_def]
      rw [sub_mul, zigzagMk_vertexIdempotent_mul_self,
        zigzagVolume_mul_zigzagMk_vertexIdempotent, sub_mul,
        zigzagMk_vertexIdempotent_mul_zigzagVolume, zigzagVolume_mul_zigzagVolume, sub_zero]
    · intro j _ hjk
      rw [pathZigzagTrace_dual_zigzagBasis]
      dsimp only
      simp only [Z, zigzagBasis_apply, zigzagBasisFun_inr_inr, pathIdempotent_def, pathVolume_def]
      rw [sub_mul, zigzagMk_vertexIdempotent_mul_vertexIdempotent_of_ne K _ hjk,
        zigzagVolume_mul_zigzagMk_vertexIdempotent_of_ne K _ hjk.symm, sub_self, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [h1, h2, h3]
  calc
    pathVolume K n k +
        (∑ j : Fin n, (if (k : ℕ) + 1 = j ∨ (k : ℕ) = j + 1 then (1 : K) else 0) •
          pathVolume K n j) +
        pathVolume K n k
      = (2 : K) • pathVolume K n k +
          ∑ j : Fin n, (if (k : ℕ) + 1 = j ∨ (k : ℕ) = j + 1 then (1 : K) else 0) •
            pathVolume K n j := by rw [two_smul]; abel
    _ = ∑ j : Fin n, (if (k : ℕ) = j then (2 : K) else
          if (k : ℕ) + 1 = j then 1 else if (k : ℕ) = j + 1 then 1 else 0) •
            pathVolume K n j := by
        have hdiag : (2 : K) • pathVolume K n k =
            ∑ j : Fin n, (if (k : ℕ) = j then (2 : K) else 0) • pathVolume K n j := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            have hne : (k : ℕ) ≠ j := fun h ↦ hjk (Fin.ext h).symm
            simp [hne]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hdiag, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← add_smul]
        congr 1
        by_cases hkj : (k : ℕ) = j <;> by_cases hk1 : (k : ℕ) + 1 = j <;>
          by_cases hj1 : (k : ℕ) = j + 1 <;> simp [hkj, hk1, hj1]
    _ = ∑ j : Fin n, Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n k j •
          pathVolume K n j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.tridiagonalMatrix_apply]

theorem pathHigmanLinearMap_arrow (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (e : (SimpleGraph.pathGraph n).Dart) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap (pathCellularBasis K hn).basis
      (zigzagMk K (SimpleGraph.pathGraph n)
        (PathAlgebra.ofArrow (DoubledQuiver.arrow (SimpleGraph.pathGraph n) e.adj))) = 0 := by
  let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
  let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
  rw [hτ.higmanLinearMap_eq_of_basis (pathCellularBasis K hn).basis Z, hτ.higmanLinearMap_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rcases b with j | d | j
  · rw [pathZigzagTrace_dual_zigzagBasis]
    dsimp only
    rw [show Z (.inl j) = zigzagBasis K _ (pathGraph_noIsolated hn) (.inl j) from rfl,
      zigzagBasis_apply, pathVolume_def, zigzagBasisFun_inl, zigzagVolume_mul_zigzagMk_ofArrow,
      zero_mul]
  · rcases d with ⟨⟨u, v⟩, huv⟩
    rw [pathZigzagTrace_dual_zigzagBasis]
    dsimp only
    rw [show Z (.inr (.inl ⟨(u, v), huv⟩)) =
        zigzagBasis K _ (pathGraph_noIsolated hn) (.inr (.inl ⟨(u, v), huv⟩)) from rfl,
      zigzagBasis_apply, zigzagBasisFun_inr_inl]
    by_cases he : (⟨(u, v), huv⟩ : (SimpleGraph.pathGraph n).Dart) = e
    · subst he
      have h12 : zigzagMk K (SimpleGraph.pathGraph n) (PathAlgebra.ofArrow
            (DoubledQuiver.arrow (SimpleGraph.pathGraph n)
              (⟨(u, v), huv⟩ : (SimpleGraph.pathGraph n).Dart).symm.adj)) *
          zigzagMk K (SimpleGraph.pathGraph n) (PathAlgebra.ofArrow
            (DoubledQuiver.arrow (SimpleGraph.pathGraph n)
              (⟨(u, v), huv⟩ : (SimpleGraph.pathGraph n).Dart).adj)) =
          zigzagVolume K (SimpleGraph.pathGraph n) u :=
        zigzagMk_ofArrow_mul_ofArrow_symm K (SimpleGraph.pathGraph n) ⟨(v, u), huv.symm⟩
      rw [h12, zigzagVolume_mul_zigzagMk_ofArrow]
    · rw [zigzagMk_ofArrow_mul_ofArrow_of_ne K (SimpleGraph.pathGraph n)
        (d := (⟨(u, v), huv⟩ : (SimpleGraph.pathGraph n).Dart).symm) (e := e)
        (by simpa using Ne.symm he), zero_mul]
  · rw [pathZigzagTrace_dual_zigzagBasis]
    dsimp only
    rw [show Z (.inr (.inr j)) = zigzagBasis K _ (pathGraph_noIsolated hn) (.inr (.inr j)) from rfl,
      zigzagBasis_apply, pathIdempotent_def, pathVolume_def, zigzagBasisFun_inr_inr, mul_assoc,
      zigzagMk_ofArrow_mul_zigzagVolume, mul_zero]

theorem pathHigmanLinearMap_volume (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap (pathCellularBasis K hn).basis
      (pathVolume K n k) = 0 := by
  let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
  let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
  rw [hτ.higmanLinearMap_eq_of_basis (pathCellularBasis K hn).basis Z, hτ.higmanLinearMap_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rcases b with j | d | j
  · rw [pathZigzagTrace_dual_zigzagBasis]
    dsimp only
    rw [show Z (.inl j) = zigzagBasis K _ (pathGraph_noIsolated hn) (.inl j) from rfl,
      zigzagBasis_apply, pathVolume_def, zigzagBasisFun_inl, pathVolume_def,
      zigzagVolume_mul_zigzagVolume, zero_mul]
  · rw [pathZigzagTrace_dual_zigzagBasis]
    dsimp only
    rw [show Z (.inr (.inl d)) = zigzagBasis K _ (pathGraph_noIsolated hn) (.inr (.inl d)) from rfl,
      zigzagBasis_apply, zigzagBasisFun_inr_inl, pathVolume_def,
      zigzagMk_ofArrow_mul_zigzagVolume, zero_mul]
  · rw [pathZigzagTrace_dual_zigzagBasis]
    dsimp only
    rw [show Z (.inr (.inr j)) = zigzagBasis K _ (pathGraph_noIsolated hn) (.inr (.inr j)) from rfl,
      zigzagBasis_apply, pathIdempotent_def, pathVolume_def, pathVolume_def, zigzagBasisFun_inr_inr,
      mul_assoc, zigzagVolume_mul_zigzagVolume, mul_zero]

/-- Explicit boundary formula for $H(e_0)$. -/
theorem pathHigmanLinearMap_idempotent_zero (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap (pathCellularBasis K hn).basis
      (pathIdempotent K n ⟨0, by omega⟩) =
      (2 : K) • pathVolume K n ⟨0, by omega⟩ + pathVolume K n ⟨1, by omega⟩ := by
  rw [pathHigmanLinearMap_idempotent]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
  · simp [Matrix.tridiagonalMatrix_apply]
  · intro j _ ⟨hj0, hj1⟩
    have h1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have h2 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    have h0j : ¬ (0 : ℕ) = j.1 := h1.symm
    have h1j : ¬ (0 : ℕ) + 1 = j.1 := h2.symm
    have h0j1 : ¬ (0 : ℕ) = j.1 + 1 := Nat.zero_ne_add_one j.1
    rw [Matrix.tridiagonalMatrix_apply]
    change (if (0 : ℕ) = j.1 then (2 : K) else if 0 + 1 = j.1 then 1 else if 0 = j.1 + 1 then 1
      else 0) • pathVolume K n j = 0
    rw [ite_eq_right h0j, ite_eq_right h1j, ite_eq_right h0j1, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit interior formula for $H(e_k)$ ($0 < k < n - 1$, `main.tex` lines 552–555). -/
theorem pathHigmanLinearMap_idempotent_mid (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    (hk0 : 0 < k.1) (hkn : k.1 + 1 < n) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap (pathCellularBasis K hn).basis
      (pathIdempotent K n k) =
      pathVolume K n ⟨k.1 - 1, by omega⟩ + (2 : K) • pathVolume K n k +
        pathVolume K n ⟨k.1 + 1, hkn⟩ := by
  rw [pathHigmanLinearMap_idempotent]
  let k0 : Fin n := ⟨k.1 - 1, by omega⟩
  let k2 : Fin n := ⟨k.1 + 1, hkn⟩
  have h0k : k0 ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [k0] at this; omega
  have hk2 : k ≠ k2 := fun h ↦ by have := congrArg Fin.val h; dsimp [k2] at this; omega
  have h02 : k0 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; dsimp [k0, k2] at this; omega
  have ha : Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n k k0 = 1 := by
    simp only [Matrix.tridiagonalMatrix_apply, k0]
    split_ifs <;> first | rfl | omega
  have hb : Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n k k = 2 := by
    simp [Matrix.tridiagonalMatrix_apply]
  have hc : Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n k k2 = 1 := by
    simp only [Matrix.tridiagonalMatrix_apply, k2]
    split_ifs <;> first | rfl | omega
  have hsplit : (∑ j : Fin n, Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2)
        (fun _ ↦ 1) n k j • pathVolume K n j) =
      (∑ j ∈ ({k0, k, k2} : Finset (Fin n)), Matrix.tridiagonalMatrix (fun _ ↦ (1 : K))
        (fun _ ↦ 2) (fun _ ↦ 1) n k j • pathVolume K n j) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : j.1 ≠ k.1 - 1 := fun h ↦ hj.1 (Fin.ext h)
    have h2 : j.1 ≠ k.1 := fun h ↦ hj.2.1 (Fin.ext h)
    have h3 : j.1 ≠ k.1 + 1 := fun h ↦ hj.2.2 (Fin.ext h)
    simp only [Matrix.tridiagonalMatrix_apply]
    split_ifs <;> first | (rw [zero_smul]) | omega
  rw [hsplit, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ha, hb, hc, one_smul,
    one_smul, add_assoc]
  · simp [hk2]
  · simp [h0k, h02]

/-- Explicit boundary formula for $H(e_{n-1})$. -/
theorem pathHigmanLinearMap_idempotent_last (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap (pathCellularBasis K hn).basis
      (pathIdempotent K n ⟨n - 1, by omega⟩) =
      pathVolume K n ⟨n - 2, by omega⟩ + (2 : K) • pathVolume K n ⟨n - 1, by omega⟩ := by
  rw [pathHigmanLinearMap_idempotent]
  have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [Finset.sum_eq_add ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ hne]
  · simp [Matrix.tridiagonalMatrix_apply, show n - 2 + 1 = n - 1 by omega,
      show ¬ (n - 1 = n - 2) by omega]
  · intro j _ ⟨hj1, hj2⟩
    have h1 : j.1 ≠ n - 2 := fun h ↦ hj1 (Fin.ext h)
    have h2 : j.1 ≠ n - 1 := fun h ↦ hj2 (Fin.ext h)
    have h1j : ¬ (n - 1 : ℕ) = j.1 := h2.symm
    have h2j : ¬ (n - 1 : ℕ) + 1 = j.1 := by have := j.isLt; omega
    have h3j : ¬ (n - 1 : ℕ) = j.1 + 1 := fun h ↦ h1 (by omega)
    rw [Matrix.tridiagonalMatrix_apply]
    change (if (n - 1 : ℕ) = j.1 then (2 : K) else if (n - 1) + 1 = j.1 then 1
      else if n - 1 = j.1 + 1 then 1 else 0) • pathVolume K n j = 0
    rw [ite_eq_right h1j, ite_eq_right h2j, ite_eq_right h3j, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The image of the Higman map as a $K$-submodule equals the image of `higmanIdeal` in $A$.
-/
theorem pathHigmanSubmodule_eq_map_higmanIdeal (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis) =
      Submodule.map
        (Subalgebra.center K
          (nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n))).val.toLinearMap
        (((isSymmetrizingTrace_pathZigzagTrace K hn).higmanIdeal
          (pathCellularBasis K hn).basis).restrictScalars K) := by
  let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
  let c := pathCellularBasis K hn
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map, Submodule.restrictScalars_mem,
    AlgHom.toLinearMap_apply, Subalgebra.coe_val]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨hτ.higmanMap c.basis a, ?_, ?_⟩, fun ⟨z, hz, hy⟩ ↦ ?_⟩
  · exact (hτ.mem_higmanIdeal_iff c.basis).mpr ⟨a, (hτ.coe_higmanMap_apply c.basis a).symm⟩
  · rw [hτ.higmanMap_def, ha]
  · obtain ⟨a, ha⟩ := (hτ.mem_higmanIdeal_iff c.basis).mp hz
    exact ⟨a, by rw [hτ.higmanLinearMap_apply, ha, hy]⟩

theorem pathHigmanSubmodule_eq_span_idempotent (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis) =
      Submodule.span K (Set.range fun k : Fin n ↦
        (isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
          (pathCellularBasis K hn).basis (pathIdempotent K n k)) := by
  let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
  let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    have ha : a ∈ Submodule.span K (Set.range Z) := by rw [Z.span_eq]; exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rcases b with j | d | j
      · rw [zigzagBasis_apply, zigzagBasisFun_inl, ← pathIdempotent_def]
        exact subset_span ⟨j, rfl⟩
      · rw [zigzagBasis_apply, zigzagBasisFun_inr_inl, pathHigmanLinearMap_arrow]
        exact Submodule.zero_mem _
      · rw [zigzagBasis_apply, zigzagBasisFun_inr_inr, ← pathVolume_def, pathHigmanLinearMap_volume]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact LinearMap.mem_range_self _ _

/-- **Higman-generator index discrepancy (`main.tex` lines 550–556)**: every generator listed on
lines 551–556 lies in the span of the first $n - 1$ volume classes $\mathrm{vol}_0, \dots,
\mathrm{vol}_{n-2}$ (omitting $\mathrm{vol}_{n-1} = \alpha_{n-1}' \alpha_{n-1}$ and omitting
$H(e_n)$). Over every field $K$ and for every $n \ge 2$, that truncated span fails to contain
$H(e_{n-2})$ and therefore cannot equal $H(A)$. -/
theorem paperStatedHigmanSpan_not_contains_higman (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    let truncSpan := Submodule.span K (Set.range fun i : Fin (n - 1) ↦
      pathVolume K n ⟨i.1, by omega⟩)
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap (pathCellularBasis K hn).basis
      (pathIdempotent K n ⟨n - 2, by omega⟩) ∉ truncSpan ∧
    truncSpan ≠ LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
      (pathCellularBasis K hn).basis) := by
  intro truncSpan
  let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
  let c := pathCellularBasis K hn
  have hnot : hτ.higmanLinearMap c.basis (pathIdempotent K n ⟨n - 2, by omega⟩) ∉ truncSpan := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨f, hf⟩ := hmem
    rw [pathHigmanLinearMap_idempotent] at hf
    have hli : LinearIndependent K (pathVolume K n) := by
      rw [funext (pathVolume_def K n)]
      exact linearIndependent_zigzagVolume (pathGraph_noIsolated hn)
    let g : Fin n → K := fun j ↦
      if h : j.1 < n - 1 then f ⟨j.1, h⟩ else 0
    have hf' : ∑ j : Fin n, g j • pathVolume K n j =
        ∑ j : Fin n, Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n
          ⟨n - 2, by omega⟩ j • pathVolume K n j := by
      have hg : ∑ j : Fin n, g j • pathVolume K n j =
          ∑ i : Fin (n - 1), f i • pathVolume K n ⟨i.1, by omega⟩ := by
        let iEmb : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1, by omega⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image iEmb Finset.univ))]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi : (iEmb i).1 < n - 1 := i.isLt
            simp [g, iEmb, hi]
          · intro a _ b _ hab; exact Fin.ext (congrArg (@Fin.val n) hab)
        · intro j _ hj
          have hge : ¬ j.1 < n - 1 := fun hlt ↦ hj (Finset.mem_image.mpr
            ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [g, hge]
      rw [hg, hf]
    have hcoeff := (linearIndependent_iff'.mp hli) Finset.univ (fun j ↦ g j -
      Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n ⟨n - 2, by omega⟩ j)
      (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hf')
      ⟨n - 1, by omega⟩ (Finset.mem_univ _)
    have hg_last : g ⟨n - 1, by omega⟩ = 0 := by simp [g]
    have hT_last : Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n
        ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = 1 := by
      rw [Matrix.tridiagonalMatrix_apply]
      have h1 : n - 2 ≠ n - 1 := by omega
      have h2 : n - 2 + 1 = n - 1 := by omega
      simp [h1, h2]
    rw [hg_last, hT_last, zero_sub, neg_eq_zero] at hcoeff
    exact one_ne_zero hcoeff
  refine ⟨hnot, fun heq ↦ hnot ?_⟩
  rw [heq]
  exact LinearMap.mem_range_self _ _

/-! ### 3. Tridiagonal Determinant and Characteristic Criterion for $H(A) \subsetneq L(A)$ -/

/-- **Tridiagonal $(2, 1, 1)$ determinant formula (`main.tex` lines 570–578)**: over any commutative
ring $K$ and any $n \in \mathbb{N}$, the determinant of the $n \times n$ tridiagonal matrix with
diagonal $2$ and off-diagonals $1$ equals $n + 1$. -/
theorem det_pathHigmanTridiagonal (K : Type*) [CommRing K] (n : ℕ) :
    (Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n).det = (n + 1 : K) := by
  let u : ℕ → K := fun m ↦ (m + 1 : K)
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm (u := u) (by simp [u])
    (fun _ ↦ by simp [u]; norm_num) (fun k _ ↦ ?_)
  simp only [u]
  push_cast
  ring

theorem pathHigmanSubmodule_le_cellCenterSubmodule (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis) ≤
      cellCenterSubmodule (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) := by
  rw [pathHigmanSubmodule_eq_span_idempotent, pathCellCenterSubmodule_eq_span_volume,
    Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [pathHigmanLinearMap_idempotent]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)

private lemma pathHigmanSubmodule_eq_map_tridiagonal (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
    let c := pathCellularBasis K hn
    let T := Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n
    let volSpan := Submodule.span K (Set.range (pathVolume K n))
    let volBasis : Basis (Fin n) K volSpan :=
      Basis.span (show LinearIndependent K (pathVolume K n) by
        rw [funext (pathVolume_def K n)]
        exact linearIndependent_zigzagVolume (pathGraph_noIsolated hn))
    let φ : (Fin n → K) →ₗ[K] nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
      volSpan.subtype.comp volBasis.equivFun.symm.toLinearMap
    Function.Injective φ ∧
      LinearMap.range φ = cellCenterSubmodule c hτ ∧
      Submodule.map φ (LinearMap.range T.mulVecLin) =
        LinearMap.range (hτ.higmanLinearMap c.basis) := by
  intro hτ c T volSpan volBasis φ
  have hinj : Function.Injective φ :=
    volSpan.injective_subtype.comp volBasis.equivFun.symm.injective
  have hrange : LinearMap.range φ = cellCenterSubmodule c hτ := by
    rw [pathCellCenterSubmodule_eq_span_volume]
    ext x
    simp only [φ, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.coe_subtype]
    refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ (volBasis.equivFun.symm v).2, fun hx ↦ ?_⟩
    exact ⟨volBasis.equivFun ⟨x, hx⟩, by simp⟩
  have hT_symm : Tᵀ = T := Matrix.tridiagonalMatrix_transpose _ _ _ _
  have hφ_mulVec : ∀ k : Fin n, φ (T.mulVec (Pi.single k (1 : K))) =
      hτ.higmanLinearMap c.basis (pathIdempotent K n k) := fun k ↦ by
    have hmul : T.mulVec (Pi.single k (1 : K)) = fun j ↦ T k j := by
      ext j
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        ← Matrix.transpose_apply T k j, hT_symm]
    rw [hmul, pathHigmanLinearMap_idempotent]
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
      Basis.equivFun_symm_apply, Submodule.coe_sum, SetLike.val_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    exact congrArg Subtype.val (Basis.span_apply _ j)
  have hmap : Submodule.map φ (LinearMap.range T.mulVecLin) =
      LinearMap.range (hτ.higmanLinearMap c.basis) := by
    rw [pathHigmanSubmodule_eq_span_idempotent]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      rintro _ ⟨v, rfl⟩
      have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [map_smul, Submodule.mem_comap, Matrix.mulVecLin_apply, map_smul, hφ_mulVec]
      exact Submodule.smul_mem _ _ (subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨T.mulVec (Pi.single k 1), LinearMap.mem_range_self _ _, hφ_mulVec k⟩
  exact ⟨hinj, hrange, hmap⟩

private lemma range_tridiagonal_eq_top_iff (K : Type*) [Field K] (n : ℕ) :
    LinearMap.range
        (Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n).mulVecLin =
      ⊤ ↔ (n + 1 : K) ≠ 0 := by
  let T := Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n
  have hmat : LinearMap.toMatrix' T.mulVecLin = T := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply]
  calc
    LinearMap.range T.mulVecLin = ⊤
      ↔ Function.Surjective T.mulVecLin := LinearMap.range_eq_top
    _ ↔ Function.Bijective T.mulVecLin :=
      ⟨fun h ↦ ⟨LinearMap.injective_iff_surjective.mpr h, h⟩, And.right⟩
    _ ↔ IsUnit T.mulVecLin := (Module.End.isUnit_iff T.mulVecLin).symm
    _ ↔ IsUnit (LinearMap.toMatrix' T.mulVecLin) := LinearMap.isUnit_toMatrix'_iff.symm
    _ ↔ IsUnit T := by rw [hmat]
    _ ↔ IsUnit T.det := Matrix.isUnit_iff_isUnit_det T
    _ ↔ T.det ≠ 0 := isUnit_iff_ne_zero
    _ ↔ (n + 1 : K) ≠ 0 := by rw [det_pathHigmanTridiagonal]

/-- $\dim_K H(A) = n$ if and only if $(n + 1 : K) \ne 0$ (equivalently
$\mathrm{char}(K) \nmid n + 1$). -/
theorem finrank_pathHigmanSubmodule_eq_iff (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis)) = n ↔ (n + 1 : K) ≠ 0 := by
  obtain ⟨hinj, _, hmap⟩ := pathHigmanSubmodule_eq_map_tridiagonal K hn
  let T := Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n
  have hfin : Module.finrank K
        (LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
          (pathCellularBasis K hn).basis)) =
      Module.finrank K (LinearMap.range T.mulVecLin) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective _ hinj (LinearMap.range T.mulVecLin)).finrank_eq.symm
  rw [hfin]
  constructor
  · intro h
    have htop : LinearMap.range T.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])
    exact (range_tridiagonal_eq_top_iff K n).mp htop
  · intro hne
    have htop := (range_tridiagonal_eq_top_iff K n).mpr hne
    rw [htop, finrank_top, Module.finrank_fin_fun]

/-- Characteristic-divisibility version (`main.tex` lines 569–570):
$\dim_K H(A) = n \iff \neg (\mathrm{ringChar}\, K \mid n + 1)$. -/
theorem finrank_pathHigmanSubmodule_eq_iff_not_dvd (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis)) = n ↔ ¬ ringChar K ∣ n + 1 := by
  rw [finrank_pathHigmanSubmodule_eq_iff, ne_eq, ← Nat.cast_succ, ringChar.spec]

/-- $H(A) \subsetneq L(A)$ if and only if $(n + 1 : K) = 0$ (`main.tex` lines 580–581). -/
theorem pathHigmanSubmodule_lt_cellCenterSubmodule_iff (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis) <
      cellCenterSubmodule (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) ↔
      (n + 1 : K) = 0 := by
  obtain ⟨hinj, hrange, hmap⟩ := pathHigmanSubmodule_eq_map_tridiagonal K hn
  let T := Matrix.tridiagonalMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (fun _ ↦ 1) n
  have hlt : LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis) <
      cellCenterSubmodule (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) ↔
      LinearMap.range T.mulVecLin ≠ ⊤ := by
    rw [lt_iff_le_and_ne]
    refine ⟨fun ⟨_, hne⟩ htop ↦ hne ?_, fun hne ↦ ⟨pathHigmanSubmodule_le_cellCenterSubmodule K hn,
      fun heq ↦ hne ?_⟩⟩
    · rw [← hmap, htop, Submodule.map_top, hrange]
    · rw [← hmap, ← hrange] at heq
      conv_rhs at heq => rw [← Submodule.map_top]
      exact Submodule.map_injective_of_injective hinj heq
  rw [hlt, ne_eq, range_tridiagonal_eq_top_iff, not_not]

/-- Characteristic-divisibility version:
$H(A) \subsetneq L(A) \iff \mathrm{ringChar}\, K \mid n + 1$. -/
theorem pathHigmanSubmodule_lt_cellCenterSubmodule_iff_dvd (K : Type*) [Field K] {n : ℕ}
    (hn : 2 ≤ n) :
    LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis) <
      cellCenterSubmodule (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) ↔
      ringChar K ∣ n + 1 := by
  rw [pathHigmanSubmodule_lt_cellCenterSubmodule_iff, ← Nat.cast_succ, ringChar.spec]

/-- $H(A) = L(A)$ if and only if $(n + 1 : K) \ne 0$ (`main.tex` line 581). -/
theorem pathHigmanSubmodule_eq_cellCenterSubmodule_iff (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis) =
      cellCenterSubmodule (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) ↔
      (n + 1 : K) ≠ 0 := by
  have hle := pathHigmanSubmodule_le_cellCenterSubmodule K hn
  have hlt := pathHigmanSubmodule_lt_cellCenterSubmodule_iff K hn
  constructor
  · intro heq h0
    have := hlt.mpr h0
    rw [heq] at this
    exact lt_irrefl _ this
  · intro hne
    by_contra hneq
    exact hne (hlt.mp (lt_of_le_of_ne hle hneq))

/-- $\dim_K H(A) < n$ if and only if $(n + 1 : K) = 0$. -/
theorem finrank_pathHigmanSubmodule_lt_iff (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis)) < n ↔ (n + 1 : K) = 0 := by
  have hdim := finrank_pathCellCenterSubmodule K hn
  have : Module.Finite K (cellCenterSubmodule
      (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)) := by
    rw [pathCellCenterSubmodule_eq_span_volume]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  rw [← pathHigmanSubmodule_lt_cellCenterSubmodule_iff K hn]
  refine ⟨fun h ↦ lt_of_le_of_ne (pathHigmanSubmodule_le_cellCenterSubmodule K hn) fun heq ↦ ?_,
    fun h ↦ ?_⟩
  · rw [heq, hdim] at h; exact lt_irrefl _ h
  · exact lt_of_lt_of_eq (Submodule.finrank_lt_finrank_of_lt h) hdim

/-- Characteristic-divisibility version: $\dim_K H(A) < n \iff \mathrm{ringChar}\, K \mid n + 1$
(`main.tex` lines 568–569). -/
theorem finrank_pathHigmanSubmodule_lt_iff_dvd (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (LinearMap.range ((isSymmetrizingTrace_pathZigzagTrace K hn).higmanLinearMap
        (pathCellularBasis K hn).basis)) < n ↔ ringChar K ∣ n + 1 := by
  rw [finrank_pathHigmanSubmodule_lt_iff, ← Nat.cast_succ, ringChar.spec]

/-- Ideal-level strict containment (`main.tex` lines 580–581):
$H(A) \subsetneq L(A)$ in $Z(A)$ if and only if $\mathrm{ringChar}\, K \mid n + 1$. -/
theorem higmanIdeal_lt_cellCenterIdeal_iff (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanIdeal (pathCellularBasis K hn).basis <
      cellCenterIdeal (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) ↔
      ringChar K ∣ n + 1 := by
  let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
  let c := pathCellularBasis K hn
  have hle : hτ.higmanIdeal c.basis ≤ cellCenterIdeal c hτ :=
    higmanIdeal_le_cellCenterIdeal c hτ
  have heq : hτ.higmanIdeal c.basis = cellCenterIdeal c hτ ↔
      LinearMap.range (hτ.higmanLinearMap c.basis) = cellCenterSubmodule c hτ := by
    rw [pathHigmanSubmodule_eq_map_higmanIdeal, ← map_val_cellCenterIdeal c hτ]
    constructor
    · intro h; rw [h]
    · intro h
      have hres : (hτ.higmanIdeal c.basis).restrictScalars K =
          (cellCenterIdeal c hτ).restrictScalars K :=
        Submodule.map_injective_of_injective Subtype.val_injective h
      ext z
      exact SetLike.ext_iff.mp hres z
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, heq,
    pathHigmanSubmodule_eq_cellCenterSubmodule_iff, not_not, ← Nat.cast_succ, ringChar.spec]

/-- Ideal-level equality (`main.tex` line 581):
$H(A) = L(A)$ in $Z(A)$ if and only if $\neg (\mathrm{ringChar}\, K \mid n + 1)$. -/
theorem higmanIdeal_eq_cellCenterIdeal_iff (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (isSymmetrizingTrace_pathZigzagTrace K hn).higmanIdeal (pathCellularBasis K hn).basis =
      cellCenterIdeal (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) ↔
      ¬ ringChar K ∣ n + 1 := by
  have hle : (isSymmetrizingTrace_pathZigzagTrace K hn).higmanIdeal
      (pathCellularBasis K hn).basis ≤
      cellCenterIdeal (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) :=
    higmanIdeal_le_cellCenterIdeal _ _
  have hlt := higmanIdeal_lt_cellCenterIdeal_iff K hn
  rw [← hlt, lt_iff_le_and_ne, and_iff_right hle, not_not]

/-- **Joint non-vacuity witness** on $(K, n) = (\mathbb{F}_3, 2)$: the linear-quiver zigzag
algebra $A$ admits two distinct symmetrizing traces yielding identical cellular central ideals
$L(A)$ and $L(A)'$ (Theorems 3.2(2) and 3.3(2)), strict containment $H(A) \subsetneq L(A)$ in
$Z(A)$ since $\mathrm{char}(\mathbb{F}_3) = 3 \mid 2 + 1$, containment $H(A) \le L(A)'$
(Theorem 3.3(1)), the simple-module dimension lower bounds on $L(A)$ and $L(A)'$
(Theorems 3.2(3) and 3.3(3)), and orthogonal nonzero cellular central generators
$x_0 \ne 0$, $x_2 \ne 0$ with $x_0 x_2 = 0$ (Proposition 3.4). -/
theorem zigzag_center_higman_witness :
    let hn : 2 ≤ 2 := le_refl 2
    let c := pathCellularBasis (ZMod 3) hn
    let hτ₁ := isSymmetrizingTrace_pathZigzagTrace (ZMod 3) hn
    let hτ₂ := isSymmetrizingTrace_pathStandardZigzagTrace (ZMod 3) hn
    pathZigzagTrace (ZMod 3) hn ≠
        zigzagTrace (ZMod 3) (SimpleGraph.pathGraph 2) (pathGraph_noIsolated hn) ∧
      cellCenterIdeal c hτ₁ = cellCenterIdeal c hτ₂ ∧
      dualCellCenterIdeal c hτ₁ = dualCellCenterIdeal c hτ₂ ∧
      hτ₁.higmanIdeal c.basis < cellCenterIdeal c hτ₁ ∧
      hτ₁.higmanIdeal c.basis ≤ dualCellCenterIdeal c hτ₁ ∧
      Nat.card
          (Ring.SimpleModuleIsoClass
            (nonisolatedZigzagQuotient (ZMod 3) (SimpleGraph.pathGraph 2))) ≤
        Module.finrank (ZMod 3) (cellCenterSubmodule c hτ₁) ∧
      Nat.card
          (Ring.SimpleModuleIsoClass
            (nonisolatedZigzagQuotient (ZMod 3) (SimpleGraph.pathGraph 2))) ≤
        Module.finrank (ZMod 3) (dualCellCenterSubmodule c hτ₁) ∧
      (cellCenterElem c hτ₁ (OrderDual.toDual 0) ≠ 0 ∧
        cellCenterElem c hτ₁ (OrderDual.toDual (Fin.last 2)) ≠ 0 ∧
        cellCenterElem c hτ₁ (OrderDual.toDual 0) *
          cellCenterElem c hτ₁ (OrderDual.toDual (Fin.last 2)) = 0) := by
  let hn : 2 ≤ 2 := le_refl 2
  let c := pathCellularBasis (ZMod 3) hn
  let hτ₁ := isSymmetrizingTrace_pathZigzagTrace (ZMod 3) hn
  let hτ₂ := isSymmetrizingTrace_pathStandardZigzagTrace (ZMod 3) hn
  have htrace_ne : pathZigzagTrace (ZMod 3) hn ≠
      zigzagTrace (ZMod 3) (SimpleGraph.pathGraph 2) (pathGraph_noIsolated hn) := by
    intro h
    have h0 := congrArg (fun f ↦ f (pathIdempotent (ZMod 3) 2 ⟨0, by omega⟩)) h
    rw [pathZigzagTrace_idempotent, pathIdempotent_def,
      zigzagTrace_zigzagMk_vertexIdempotent] at h0
    exact one_ne_zero h0
  have hvol_ne : ∀ k : Fin 2, pathVolume (ZMod 3) 2 k ≠ 0 := fun k hk ↦ by
    have h1 := congrArg (pathZigzagTrace (ZMod 3) hn) hk
    rw [pathZigzagTrace_volume, map_zero] at h1
    exact one_ne_zero h1
  have hx0 : cellCenterElem c hτ₁ (OrderDual.toDual 0) ≠ 0 := by
    rw [pathCellCenterElem_zero]
    exact hvol_ne ⟨0, by omega⟩
  have hx2 : cellCenterElem c hτ₁ (OrderDual.toDual (Fin.last 2)) ≠ 0 := by
    rw [pathCellCenterElem_last]
    exact hvol_ne ⟨1, by omega⟩
  have hx02 : cellCenterElem c hτ₁ (OrderDual.toDual 0) *
      cellCenterElem c hτ₁ (OrderDual.toDual (Fin.last 2)) = 0 :=
    cellCenterElem_mul_cellCenterElem_eq_zero_of_ne c hτ₁ (by decide)
  exact ⟨htrace_ne,
    cellCenterIdeal_eq_of_isSymmetrizingTrace c hτ₁ hτ₂,
    dualCellCenterIdeal_eq_of_isSymmetrizingTrace c hτ₁ hτ₂,
    (higmanIdeal_lt_cellCenterIdeal_iff (ZMod 3) hn).mpr (by rw [ZMod.ringChar_zmod_n]),
    higmanIdeal_le_dualCellCenterIdeal c hτ₁,
    finrank_cellCenterSubmodule_ge c hτ₁,
    finrank_dualCellCenterSubmodule_ge c hτ₁,
    ⟨hx0, hx2, hx02⟩⟩

end Papers.arxiv_0911_4576
