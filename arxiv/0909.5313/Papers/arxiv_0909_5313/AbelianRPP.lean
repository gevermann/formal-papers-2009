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

public import Papers.arxiv_0909_5313.AbelianRPPBlock

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logspace-Uniform `FNC^2` Algorithms for the Remote Point Problem over Finite Abelian Groups

This module proves the two main parallel algorithmic theorems for finite Abelian groups `G`
(`|G| ≥ 2`) in Section 5 of V. Arvind and S. Srinivasan, *"The Remote Point Problem, Small Bias
Spaces, and Expanding Generator Sets"* (`arXiv:0909.5313`):

## Main definitions
* `encSubgroupKInput`: canonical bitstring encoding of `((n, k), gens)` for arbitrary-dimension RPP.

## Main results
* `thm_rpp_abelian`: Theorem `thm_rpp_abelian` (`Arvind.tex:808-811`) — for any fixed finite
  Abelian group `G` (`|G| ≥ 2`) and constant `c > 0`, the RPP over `G` admits a logspace-uniform
  `FNC^2` `(n / 2, c log₂ n)`-algorithm (for all sufficiently large `n`).
* `thm_arb_k_abelian`: Theorem `thm_arb_k_abelian` (`Arvind.tex:839-843`) — for any fixed finite
  Abelian group `G` (`|G| ≥ 2`) and constant `c > 0`, the RPP over `G` admits a logspace-uniform
  `FNC^2` `(k, c n log₂ k / k)`-algorithm for all `k ≥ K₀` with `2 * k ≤ n`.
* `not_rpp_small_k_counterexample`: explicit counterexample (`G = Multiplicative (ZMod 2)`,
  `c = 2`, `k = 2`, any `n ≥ 4`) showing why the threshold `k ≥ K₀` is mathematically necessary.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-- Canonical encoding of the arbitrary-dimension RPP input `((n, k), gens)` with `n, k` in unary.
-/
noncomputable abbrev encSubgroupKInput (G : Type) [Fintype G] :
    ((ℕ × ℕ) × List (List G)) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encList (encList (encGroup G)))


/-! ### Main Abelian RPP Theorems and Small-`k` Counterexample -/

section MainAbelianRPP

private theorem length_encSubgroupInput_ge_n (G : Type) [Fintype G] (inp : ℕ × List (List G)) :
    inp.1 ≤ (encSubgroupInput G inp).length := by
  change inp.1 ≤ (frame (List.replicate inp.1 true) ++ _).length
  rw [List.length_append, length_frame, List.length_replicate]; omega

private theorem length_encSubgroupInput_ge_gens (G : Type) [Fintype G] (inp : ℕ × List (List G)) :
    inp.2.length ≤ (encSubgroupInput G inp).length := by
  have hlen : ∀ l : List (List G), l.length ≤ (encList (encList (encGroup G)) l).length := by
    intro l
    induction l with
    | nil => simp
    | cons v tl ih =>
      have hc : encList (encList (encGroup G)) (v :: tl) =
          frame (encList (encGroup G) v) ++ encList (encList (encGroup G)) tl := rfl
      rw [hc, List.length_append, length_frame, List.length_cons]; omega
  change inp.2.length ≤ (frame (List.replicate inp.1 true) ++
    encList (encList (encGroup G)) inp.2).length
  rw [List.length_append]
  exact (hlen inp.2).trans (Nat.le_add_left _ _)

private theorem length_encSubgroupKInput_ge_n (G : Type) [Fintype G]
    (inp : (ℕ × ℕ) × List (List G)) : inp.1.1 ≤ (encSubgroupKInput G inp).length := by
  change inp.1.1 ≤ (frame (frame (List.replicate inp.1.1 true) ++
    List.replicate inp.1.2 true) ++ _).length
  simp only [List.length_append, length_frame, List.length_replicate]; omega

private theorem length_encSubgroupKInput_ge_gens (G : Type) [Fintype G]
    (inp : (ℕ × ℕ) × List (List G)) : inp.2.length ≤ (encSubgroupKInput G inp).length := by
  have hlen : ∀ l : List (List G), l.length ≤ (encList (encList (encGroup G)) l).length := by
    intro l
    induction l with
    | nil => simp
    | cons v tl ih =>
      have hc : encList (encList (encGroup G)) (v :: tl) =
          frame (encList (encGroup G) v) ++ encList (encList (encGroup G)) tl := rfl
      rw [hc, List.length_append, length_frame, List.length_cons]; omega
  change inp.2.length ≤ (MultiTapeTM.frame _ ++ encList (encList (encGroup G)) inp.2).length
  rw [List.length_append]
  exact (hlen inp.2).trans (Nat.le_add_left _ _)

/-- **Theorem `thm_rpp_abelian` (`Arvind.tex:808-811`)**:
For any fixed finite Abelian group `G` with `|G| ≥ 2` and any constant `c > 0`, the Remote Point
Problem over `G` has a logspace-uniform `FNC^2` `(n / 2, c log₂ n)`-algorithm: for all
sufficiently large `n` and every subgroup `H ≤ G ^ n` with `δ(H) ≤ n / 2`, the algorithm outputs a
point `x ∈ G ^ n` that is `c log₂ n`-far from `H`. -/
theorem thm_rpp_abelian (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c) :
    ∃ alg : ℕ × List (List G) → List G,
      LogSpaceUniformFNC 2 alg (encSubgroupInput G) (encList (encGroup G)) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ gens : List (List G),
        let H := subgroupOfGens G n gens
        subgroupDim H ≤ (n : ℝ) / 2 →
          (alg (n, gens)).length = n ∧
          IsRFar (vecOfList G n (alg (n, gens))) (H : Set (Fin n → G)) (c * Real.logb 2 n) := by
  let encIn := encSubgroupInput G
  let blkGen : (ℕ × List (List G)) × (ℕ × (ℕ × ℕ)) → G := fun p ↦
    ((p.1.2)[p.2.2.2]?.getD [])[p.2.2.1]?.getD 1
  have hblkGen_ls : ComputableInLogSpace blkGen
      (encPair encIn (encPair encUnary (encPair encUnary encUnary))) (encGroup G) := by
    have hp1 := ComputableInLogSpace.fst encIn (encPair encUnary (encPair encUnary encUnary))
    have hp2 := ComputableInLogSpace.snd encIn (encPair encUnary (encPair encUnary encUnary))
    have hgens := (ComputableInLogSpace.snd encUnary _).comp hp1
    have hcc := (ComputableInLogSpace.snd encUnary _).comp hp2
    have hcoord := (ComputableInLogSpace.fst encUnary encUnary).comp hcc
    have hcol := (ComputableInLogSpace.snd encUnary encUnary).comp hcc
    have hrow := (ComputableInLogSpace.optionGetD (encOut := encList (encGroup G)) []).comp
      (ComputableInLogSpace.getElem?' hgens hcol)
    exact ((ComputableInLogSpace.optionGetD (encOut := encGroup G) (1 : G)).comp
      (ComputableInLogSpace.getElem?' hrow hcoord)).congr_fun fun _ ↦ rfl
  obtain ⟨alg, N₀, hFNC, hspec⟩ := exists_abelianBlockFinderFNC2 G hG hc encIn
    (fun _ ↦ 1) (poly_const 1) (budget_const 1) (ComputableInLogSpace.const 1)
    (fun inp ↦ inp.1) (ComputableInLogSpace.fst encUnary _) (length_encSubgroupInput_ge_n G)
    (fun p ↦ p.1.1) ((ComputableInLogSpace.fst encUnary _).comp
      (ComputableInLogSpace.fst encIn encUnary)) (fun a _ ↦ length_encSubgroupInput_ge_n G a)
    blkGen hblkGen_ls
    (fun p ↦ p.1.2.length) (fun a _ ↦ length_encSubgroupInput_ge_gens G a)
    (fun a _ coord j hj ↦ by
      simp [blkGen, List.getElem?_eq_none hj])
    (fun _ ↦ 0) (ComputableInLogSpace.const 0) (fun _ _ _ ↦ Nat.zero_lt_one)
    (fun p ↦ p.2) (ComputableInLogSpace.snd encIn encUnary)
  refine ⟨alg, hFNC, max N₀ 1, fun n hn gens hdim ↦ ?_⟩
  have hgens_eq :
      ((List.range gens.length).map fun col ↦
        (List.range n).map fun coord ↦ blkGen ((n, gens), (0, (coord, col)))) =
      gens.map fun v ↦ (List.range n).map fun coord ↦ v[coord]?.getD 1 := by
    apply List.ext_getElem (by simp)
    intro col hcol _
    simp only [List.getElem_map, List.getElem_range, blkGen,
      List.getElem?_eq_getElem (by simpa using hcol), Option.getD_some]
  have hsub_eq : subgroupOfGens G n
      ((List.range gens.length).map fun col ↦
        (List.range n).map fun coord ↦ blkGen ((n, gens), (0, (coord, col)))) =
      subgroupOfGens G n gens := by
    rw [hgens_eq, subgroupOfGens_eq, subgroupOfGens_eq]
    congr 1; ext x
    simp only [Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨v, hv, ?_⟩
      funext i; simp [vecOfList_apply, List.getD_eq_getElem?_getD, i.isLt]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
      funext i; simp [vecOfList_apply, List.getD_eq_getElem?_getD, i.isLt]
  obtain ⟨hlen, vecs, hcoord, hfar⟩ := hspec (n, gens) fun j _ ↦ by
    dsimp only
    rw [hsub_eq]
    exact ⟨le_trans (le_max_left _ _) hn, hdim⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
  have hvec_eq : vecOfList G n (alg (n, gens)) = vecOfList G n (vecs 0) := by
    funext i
    rw [vecOfList_apply, vecOfList_apply, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    exact hcoord i.val i.isLt
  refine ⟨hlen, ?_⟩
  rw [hvec_eq]
  simpa [hsub_eq] using hfar 0 hn_pos

/-- **Theorem `thm_arb_k_abelian` (`Arvind.tex:839-843`)**:
For any fixed finite Abelian group `G` with `|G| ≥ 2` and any constant `c > 0`, the Remote Point
Problem over `G` has a logspace-uniform `FNC^2` `(k, c n log₂ k / k)`-algorithm for all
sufficiently large `k ≥ K₀` with `2 * k ≤ n`. -/
theorem thm_arb_k_abelian (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c) :
    ∃ alg : (ℕ × ℕ) × List (List G) → List G,
      LogSpaceUniformFNC 2 alg (encSubgroupKInput G) (encList (encGroup G)) ∧
      ∃ K₀ : ℕ, ∀ n k : ℕ, K₀ ≤ k → 2 * k ≤ n → ∀ gens : List (List G),
        let H := subgroupOfGens G n gens
        subgroupDim H ≤ (k : ℝ) →
          (alg ((n, k), gens)).length = n ∧
          IsRFar (vecOfList G n (alg ((n, k), gens))) (H : Set (Fin n → G))
            (c * (n : ℝ) * Real.logb 2 k / (k : ℝ)) := by
  let encIn := encSubgroupKInput G
  let blkLen : ((ℕ × ℕ) × List (List G)) × ℕ → ℕ := fun p ↦
    let n := p.1.1.1; let k := p.1.1.2; let i := p.2
    let m := n / (2 * k)
    if 0 < k ∧ 2 * k ≤ n ∧ i < m then
      if i + 1 < m then 2 * k else n - i * (2 * k)
    else 0
  let blkGen : ((ℕ × ℕ) × List (List G)) × (ℕ × (ℕ × ℕ)) → G := fun p ↦
    let k := p.1.1.2; let gens := p.1.2
    let i := p.2.1; let coord := p.2.2.1; let col := p.2.2.2
    (gens[col]?.getD [])[i * (2 * k) + coord]?.getD 1
  let ownerBlk : ((ℕ × ℕ) × List (List G)) × ℕ → ℕ := fun p ↦
    let n := p.1.1.1; let k := p.1.1.2; let j := p.2
    if 0 < k ∧ 2 * k ≤ n then min (j / (2 * k)) (n / (2 * k) - 1) else 0
  let ownerLoc : ((ℕ × ℕ) × List (List G)) × ℕ → ℕ := fun p ↦
    let n := p.1.1.1; let k := p.1.1.2; let j := p.2
    if 0 < k ∧ 2 * k ≤ n then j - min (j / (2 * k)) (n / (2 * k) - 1) * (2 * k) else 0
  have hId_poly : ∃ d, ∀ N, N ≤ (N + 2) ^ d := ⟨1, fun _ ↦ by simp⟩
  have hId_space : ComputableInSpace id encNat encNat fun N ↦ (encNat N).length :=
    ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
  have hN_ls : ComputableInLogSpace (fun a : (ℕ × ℕ) × List (List G) ↦ (encIn a).length)
      encIn encUnary :=
    ComputableInLogSpace.bitsLength.comp
      (ComputableInLogSpace.of_eq (f := encIn) (encIn := encIn) (encMid := encBits) fun _ ↦ rfl)
  have hlenOut_ls : ComputableInLogSpace (fun a : (ℕ × ℕ) × List (List G) ↦ a.1.1) encIn encUnary :=
    (ComputableInLogSpace.fst encUnary encUnary).comp (ComputableInLogSpace.fst _ _)
  have hblkLen_ls : ComputableInLogSpace blkLen (encPair encIn encUnary) encUnary := by
    have ha := ComputableInLogSpace.fst encIn encUnary
    have hi := ComputableInLogSpace.snd encIn encUnary
    have hnk := (ComputableInLogSpace.fst (encPair encUnary encUnary) _).comp ha
    have hn := (ComputableInLogSpace.fst encUnary encUnary).comp hnk
    have hk := (ComputableInLogSpace.snd encUnary encUnary).comp hnk
    have h2k := ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 2) hk
    have hm := ComputableInLogSpace.unaryDiv hn h2k
    have hcond := ComputableInLogSpace.bool_and
      (ComputableInLogSpace.unaryLt (ComputableInLogSpace.const 0) hk)
      (ComputableInLogSpace.bool_and (ComputableInLogSpace.unaryLe h2k hn)
        (ComputableInLogSpace.unaryLt hi hm))
    have hinner := ComputableInLogSpace.ite
      (ComputableInLogSpace.unaryLt
        (ComputableInLogSpace.unaryAdd hi (ComputableInLogSpace.const 1)) hm)
      h2k (ComputableInLogSpace.unarySub hn (ComputableInLogSpace.unaryMul hi h2k))
    exact (ComputableInLogSpace.ite hcond hinner (ComputableInLogSpace.const 0)).congr_fun
      fun p ↦ by
      simp only [blkLen, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  have hblkGen_ls : ComputableInLogSpace blkGen
      (encPair encIn (encPair encUnary (encPair encUnary encUnary))) (encGroup G) := by
    have ha := ComputableInLogSpace.fst encIn (encPair encUnary (encPair encUnary encUnary))
    have hp2 := ComputableInLogSpace.snd encIn (encPair encUnary (encPair encUnary encUnary))
    have hnk := (ComputableInLogSpace.fst (encPair encUnary encUnary) _).comp ha
    have hk := (ComputableInLogSpace.snd encUnary encUnary).comp hnk
    have hgens := (ComputableInLogSpace.snd (encPair encUnary encUnary) _).comp ha
    have hi := (ComputableInLogSpace.fst encUnary _).comp hp2
    have hcc := (ComputableInLogSpace.snd encUnary _).comp hp2
    have hcoord := (ComputableInLogSpace.fst encUnary encUnary).comp hcc
    have hcol := (ComputableInLogSpace.snd encUnary encUnary).comp hcc
    have hpos := ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryMul hi
        (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 2) hk)) hcoord
    have hrow := (ComputableInLogSpace.optionGetD (encOut := encList (encGroup G)) []).comp
      (ComputableInLogSpace.getElem?' hgens hcol)
    exact ((ComputableInLogSpace.optionGetD (encOut := encGroup G) (1 : G)).comp
      (ComputableInLogSpace.getElem?' hrow hpos)).congr_fun fun _ ↦ rfl
  have hownerBlk_ls : ComputableInLogSpace ownerBlk (encPair encIn encUnary) encUnary := by
    have ha := ComputableInLogSpace.fst encIn encUnary
    have hj := ComputableInLogSpace.snd encIn encUnary
    have hnk := (ComputableInLogSpace.fst (encPair encUnary encUnary) _).comp ha
    have hn := (ComputableInLogSpace.fst encUnary encUnary).comp hnk
    have hk := (ComputableInLogSpace.snd encUnary encUnary).comp hnk
    have h2k := ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 2) hk
    have hm := ComputableInLogSpace.unaryDiv hn h2k
    have hcond := ComputableInLogSpace.bool_and
      (ComputableInLogSpace.unaryLt (ComputableInLogSpace.const 0) hk)
      (ComputableInLogSpace.unaryLe h2k hn)
    have hmin := ComputableInLogSpace.unaryMin (ComputableInLogSpace.unaryDiv hj h2k)
      (ComputableInLogSpace.unarySub hm (ComputableInLogSpace.const 1))
    exact (ComputableInLogSpace.ite hcond hmin (ComputableInLogSpace.const 0)).congr_fun fun p ↦ by
      simp only [ownerBlk, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  have hownerLoc_ls : ComputableInLogSpace ownerLoc (encPair encIn encUnary) encUnary := by
    have ha := ComputableInLogSpace.fst encIn encUnary
    have hj := ComputableInLogSpace.snd encIn encUnary
    have hnk := (ComputableInLogSpace.fst (encPair encUnary encUnary) _).comp ha
    have hn := (ComputableInLogSpace.fst encUnary encUnary).comp hnk
    have hk := (ComputableInLogSpace.snd encUnary encUnary).comp hnk
    have h2k := ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 2) hk
    have hcond := ComputableInLogSpace.bool_and
      (ComputableInLogSpace.unaryLt (ComputableInLogSpace.const 0) hk)
      (ComputableInLogSpace.unaryLe h2k hn)
    have hsub := ComputableInLogSpace.unarySub hj (ComputableInLogSpace.unaryMul hownerBlk_ls h2k)
    exact (ComputableInLogSpace.ite hcond hsub (ComputableInLogSpace.const 0)).congr_fun fun p ↦ by
      simp only [ownerLoc, ownerBlk, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs <;> rfl
  obtain ⟨alg, N₀, hFNC, hspec⟩ := exists_abelianBlockFinderFNC2 G hG
    (c := 4 * c) (by positivity) encIn
    id hId_poly hId_space hN_ls
    (fun a ↦ a.1.1) hlenOut_ls (length_encSubgroupKInput_ge_n G)
    blkLen hblkLen_ls (fun a i ↦ by
      have hnN : a.1.1 ≤ (encIn a).length := length_encSubgroupKInput_ge_n G a
      dsimp only [blkLen]; split_ifs <;> omega)
    blkGen hblkGen_ls
    (fun p ↦ p.1.2.length) (fun a _ ↦ length_encSubgroupKInput_ge_gens G a)
    (fun a i coord col hcol ↦ by simp [blkGen, List.getElem?_eq_none hcol])
    ownerBlk hownerBlk_ls (fun a j hj ↦ by
      have hnN : a.1.1 ≤ (encIn a).length := length_encSubgroupKInput_ge_n G a
      dsimp only [ownerBlk, id]
      split_ifs with hcond
      · have hm_pos : 0 < a.1.1 / (2 * a.1.2) := Nat.div_pos hcond.2 (by omega)
        have hm_le : a.1.1 / (2 * a.1.2) ≤ a.1.1 := Nat.div_le_self _ _
        have : min (j / (2 * a.1.2)) (a.1.1 / (2 * a.1.2) - 1) ≤ a.1.1 / (2 * a.1.2) - 1 :=
          min_le_right _ _
        omega
      · omega)
    ownerLoc hownerLoc_ls
  refine ⟨alg, hFNC, max (N₀ / 2 + 1) 2, fun n k hk h2kn gens hdim ↦ ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have h2k_ge : N₀ ≤ 2 * k := by have := le_trans (le_max_left _ _) hk; omega
  set m := n / (2 * k)
  have hm_pos : 1 ≤ m := Nat.div_pos h2kn (by omega)
  have hm_mul : m * (2 * k) ≤ n := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le n (2 * k)
  have hm_rem : n - m * (2 * k) < 2 * k := by
    have h1 := Nat.div_add_mod n (2 * k)
    have h2 := Nat.mod_lt n (show 0 < 2 * k by omega)
    rw [Nat.mul_comm] at h1
    change n - (n / (2 * k)) * (2 * k) < 2 * k
    omega
  -- Per-block length and coordinate projection properties.
  have hLi_bounds (i : Fin m) :
      2 * k ≤ blkLen (((n, k), gens), i.val) ∧
      i.val * (2 * k) + blkLen (((n, k), gens), i.val) ≤ n := by
    dsimp only [blkLen]
    have hi_lt : i.val < n / (2 * k) := i.isLt
    simp only [show 0 < k by omega, h2kn, hi_lt, and_self, ↓reduceIte]
    split_ifs with hlast
    · refine ⟨le_rfl, ?_⟩
      have h1 : (i.val + 1) * (2 * k) ≤ m * (2 * k) := Nat.mul_le_mul_right _ (le_of_lt hlast)
      rw [Nat.succ_mul] at h1; omega
    · have hi_last : i.val = m - 1 := by omega
      have h1 : (m - 1) * (2 * k) + 2 * k = m * (2 * k) := by
        cases hm_eq : m with
        | zero => omega
        | succ m' => simp only [Nat.add_sub_cancel]; ring
      rw [hi_last]; omega
  -- Projection homomorphism `π_i : G^n →* G^{L_i}` maps `H` onto `H_i`.
  have hproj_sub (i : Fin m) :
      let L := blkLen (((n, k), gens), i.val)
      let gens_i : List (List G) :=
        (List.range gens.length).map fun col ↦
          (List.range L).map fun coord ↦ blkGen (((n, k), gens), (i.val, (coord, col)))
      let πi : (Fin n → G) →* (Fin L → G) :=
        { toFun := fun f t ↦ f ⟨i.val * (2 * k) + t.val,
            lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (hLi_bounds i).2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      subgroupOfGens G L gens_i = (subgroupOfGens G n gens).map πi := by
    intro L gens_i πi
    rw [subgroupOfGens_eq, subgroupOfGens_eq, MonoidHom.map_closure]
    congr 1; ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, hv, rfl⟩
      obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_range] at hcol
      refine ⟨vecOfList G n gens[col], ⟨gens[col], List.getElem_mem hcol, rfl⟩, ?_⟩
      funext t
      simp [πi, vecOfList_apply, blkGen, List.getD_eq_getElem?_getD, hcol, t.isLt]
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨col, hcol, rfl⟩ := List.getElem_of_mem hv
      refine ⟨(List.range L).map fun coord ↦ blkGen (((n, k), gens), (i.val, (coord, col))),
        List.mem_map.mpr ⟨col, List.mem_range.mpr hcol, rfl⟩, ?_⟩
      funext t
      simp [πi, vecOfList_apply, blkGen, List.getD_eq_getElem?_getD, hcol, t.isLt]
  have hdim_blk (i : Fin m) :
      let L := blkLen (((n, k), gens), i.val)
      let gens_i : List (List G) :=
        (List.range gens.length).map fun col ↦
          (List.range L).map fun coord ↦ blkGen (((n, k), gens), (i.val, (coord, col)))
      subgroupDim (subgroupOfGens G L gens_i) ≤ (L : ℝ) / 2 := by
    intro L gens_i
    let πi : (Fin n → G) →* (Fin L → G) :=
      { toFun := fun f t ↦ f ⟨i.val * (2 * k) + t.val,
          lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (hLi_bounds i).2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hmap : subgroupOfGens G L gens_i = (subgroupOfGens G n gens).map πi := hproj_sub i
    have hcard_le : Nat.card (subgroupOfGens G L gens_i) ≤ Nat.card (subgroupOfGens G n gens) := by
      rw [hmap]
      exact Nat.card_le_card_of_surjective (fun x : subgroupOfGens G n gens ↦
        (⟨πi x.1, ⟨x.1, x.2, rfl⟩⟩ : (subgroupOfGens G n gens).map πi))
        (fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)
    have hdim_le : subgroupDim (subgroupOfGens G L gens_i) ≤
        subgroupDim (subgroupOfGens G n gens) := by
      have hG1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
      have hpos : (0 : ℝ) < Nat.card (subgroupOfGens G L gens_i) :=
        by exact_mod_cast Nat.card_pos (α := subgroupOfGens G L gens_i)
      rw [subgroupDim_eq, subgroupDim_eq]
      exact Real.logb_le_logb_of_le hG1 hpos (by exact_mod_cast hcard_le)
    have hk_le_L2 : (k : ℝ) ≤ (L : ℝ) / 2 := by
      have h1 : (2 * k : ℝ) ≤ (L : ℝ) := by exact_mod_cast (hLi_bounds i).1
      linarith
    exact hdim_le.trans (hdim.trans hk_le_L2)
  have howner_lt_m (j : ℕ) : ownerBlk (((n, k), gens), j) < m := by
    dsimp only [ownerBlk]
    simp only [show 0 < k by omega, h2kn, and_self, ↓reduceIte]
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  obtain ⟨hlen, vecs, hcoord, hfar⟩ := hspec ((n, k), gens) fun j hj ↦ by
    let i : Fin m := ⟨ownerBlk (((n, k), gens), j), howner_lt_m j⟩
    exact ⟨h2k_ge.trans (hLi_bounds i).1, hdim_blk i⟩
  refine ⟨hlen, ?_⟩
  rw [isRFar_iff]
  intro h hh
  -- Partition `Fin n` into the `m` disjoint blocks `i : Fin m`, `t : Fin (blkLen i)`.
  let L_of (i : Fin m) : ℕ := blkLen (((n, k), gens), i.val)
  let blockToFin (p : Σ i : Fin m, Fin (L_of i)) : Fin n :=
    ⟨p.1.val * (2 * k) + p.2.val,
      lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (hLi_bounds p.1).2⟩
  have hblock_owner (i : Fin m) (t : Fin (L_of i)) :
      ownerBlk (((n, k), gens), (blockToFin ⟨i, t⟩).val) = i.val ∧
      ownerLoc (((n, k), gens), (blockToFin ⟨i, t⟩).val) = t.val := by
    dsimp only [blockToFin, ownerBlk, ownerLoc]
    simp only [show 0 < k by omega, h2kn, and_self, ↓reduceIte]
    by_cases hlast : i.val + 1 < m
    · have ht : t.val < 2 * k := by
        have hlt := t.isLt
        have hi_lt : i.val < n / (2 * k) := i.isLt
        have hlast' : i.val + 1 < n / (2 * k) := hlast
        dsimp only [L_of, blkLen] at hlt
        simpa [show 0 < k by omega, h2kn, hi_lt, hlast'] using hlt
      have hdiv : (i.val * (2 * k) + t.val) / (2 * k) = i.val := rpp_mul_add_div ht
      rw [hdiv, min_eq_left (by omega)]
      exact ⟨rfl, by omega⟩
    · have hi_last : i.val = m - 1 := by omega
      have hdiv_ge : m - 1 ≤ (i.val * (2 * k) + t.val) / (2 * k) := by
        have h1 : (m - 1) * (2 * k) ≤ i.val * (2 * k) + t.val := by rw [hi_last]; omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
      rw [min_eq_right hdiv_ge, hi_last]
      exact ⟨rfl, by omega⟩
  let ePart : (Σ i : Fin m, Fin (L_of i)) ≃ Fin n :=
    { toFun := blockToFin
      invFun := fun j ↦
        let i : Fin m := ⟨ownerBlk (((n, k), gens), j.val), howner_lt_m j.val⟩
        ⟨i, ⟨ownerLoc (((n, k), gens), j.val), by
          dsimp only [L_of, i, ownerBlk, ownerLoc, blkLen]
          have hmin_lt : min (j.val / (2 * k)) (n / (2 * k) - 1) < n / (2 * k) :=
            lt_of_le_of_lt (min_le_right _ _) (by omega)
          simp only [show 0 < k by omega, h2kn, hmin_lt, and_self, ↓reduceIte]
          split_ifs with hlt
          · have hmin : min (j.val / (2 * k)) (n / (2 * k) - 1) = j.val / (2 * k) := by
              by_cases hle : j.val / (2 * k) ≤ n / (2 * k) - 1
              · exact min_eq_left hle
              · rw [min_eq_right (by omega)] at hlt; omega
            rw [hmin]
            have h1 := Nat.div_add_mod j.val (2 * k)
            have h2 := Nat.mod_lt j.val (show 0 < 2 * k by omega)
            rw [Nat.mul_comm] at h1; omega
          · have hmin : min (j.val / (2 * k)) (n / (2 * k) - 1) = n / (2 * k) - 1 := by omega
            rw [hmin]
            have hge : (n / (2 * k) - 1) * (2 * k) ≤ j.val := by
              by_contra hlt2
              have hdiv_lt : j.val / (2 * k) < n / (2 * k) - 1 :=
                Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              rw [min_eq_left hdiv_lt.le] at hmin; omega
            have := j.isLt; omega⟩⟩
      left_inv := fun ⟨i, t⟩ ↦ by
        obtain ⟨hb, hl⟩ := hblock_owner i t
        exact Sigma.ext (Fin.ext hb) ((Fin.heq_ext_iff (congrArg L_of (Fin.ext hb))).mpr hl)
      right_inv := fun j ↦ by
        apply Fin.ext
        dsimp only [blockToFin, ownerBlk, ownerLoc]
        simp only [show 0 < k by omega, h2kn, and_self, ↓reduceIte]
        have hle : min (j.val / (2 * k)) (n / (2 * k) - 1) * (2 * k) ≤ j.val := by
          calc min (j.val / (2 * k)) (n / (2 * k) - 1) * (2 * k)
              ≤ (j.val / (2 * k)) * (2 * k) := Nat.mul_le_mul_right _ (min_le_left _ _)
            _ ≤ j.val := by rw [Nat.mul_comm]; exact Nat.mul_div_le j.val (2 * k)
        omega }
  -- Sum Hamming distance over the `m` blocks.
  let x := vecOfList G n (alg ((n, k), gens))
  have hdist_sum : (hammingDist x h : ℝ) =
      ∑ i : Fin m, (hammingDist (vecOfList G (L_of i) (vecs i.val))
        (fun t : Fin (L_of i) ↦ h (blockToFin ⟨i, t⟩)) : ℝ) := by
    have hnat : hammingDist x h =
        ∑ i : Fin m, hammingDist (vecOfList G (L_of i) (vecs i.val))
          (fun t : Fin (L_of i) ↦ h (blockToFin ⟨i, t⟩)) := by
      simp only [hammingDist, Finset.card_filter]
      rw [← Fintype.sum_equiv ePart (fun p ↦ if x (ePart p) ≠ h (ePart p) then 1 else 0)
        (fun j ↦ if x j ≠ h j then 1 else 0) (fun _ ↦ rfl), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have hx_eq : x (ePart ⟨i, t⟩) = vecOfList G (L_of i) (vecs i.val) t := by
        obtain ⟨hb, hl⟩ := hblock_owner i t
        dsimp only [x, ePart, Equiv.coe_fn_mk]
        rw [vecOfList_apply, vecOfList_apply, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, hcoord (blockToFin ⟨i, t⟩).val (blockToFin ⟨i, t⟩).isLt,
          hb, hl]
      rw [hx_eq]; rfl
    rw [hnat]; push_cast; rfl
  -- Each block contributes strictly more than `4 * c * log₂ k`.
  have hblk_gt (i : Fin m) :
      4 * c * Real.logb 2 (k : ℝ) <
        (hammingDist (vecOfList G (L_of i) (vecs i.val))
          (fun t : Fin (L_of i) ↦ h (blockToFin ⟨i, t⟩)) : ℝ) := by
    have hLpos : 0 < L_of i := by have := (hLi_bounds i).1; dsimp only [L_of]; omega
    let j0 : Fin n := blockToFin ⟨i, ⟨0, hLpos⟩⟩
    obtain ⟨hb0, _⟩ := hblock_owner i ⟨0, hLpos⟩
    have hfar_i := hfar j0.val j0.isLt
    rw [hb0] at hfar_i
    have hproj_mem : (fun t : Fin (L_of i) ↦ h (blockToFin ⟨i, t⟩)) ∈
        subgroupOfGens G (L_of i)
          ((List.range gens.length).map fun col ↦
            (List.range (L_of i)).map fun coord ↦
              blkGen (((n, k), gens), (i.val, (coord, col)))) := by
      rw [hproj_sub i]
      exact ⟨h, hh, rfl⟩
    have hgt_L := isRFar_iff.mp hfar_i _ hproj_mem
    have hlog_le : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (L_of i : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk_le : (k : ℝ) ≤ (L_of i : ℝ) := by
        have := (hLi_bounds i).1
        dsimp only [L_of]
        exact_mod_cast (by omega : k ≤ blkLen (((n, k), gens), i.val))
      exact Real.logb_le_logb_of_le one_lt_two hk_pos hk_le
    have hmul_le : 4 * c * Real.logb 2 (k : ℝ) ≤ 4 * c * Real.logb 2 (L_of i : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    exact lt_of_le_of_lt hmul_le hgt_L
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hsum_gt : (m : ℝ) * (4 * c * Real.logb 2 (k : ℝ)) < (hammingDist x h : ℝ) := by
    rw [hdist_sum]
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
      Finset.univ_nonempty fun i _ ↦ hblk_gt i
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have hm_gt_ratio : (n : ℝ) / (4 * (k : ℝ)) < (m : ℝ) := by
    have hnat : n < 4 * k * m := by
      have h1 : n < m * (2 * k) + 2 * k := by omega
      have h2 : 2 * k ≤ m * (2 * k) := Nat.le_mul_of_pos_left _ hm_pos
      nlinarith
    have hreal : (n : ℝ) < (4 * (k : ℝ)) * (m : ℝ) := by
      have : (n : ℝ) < ((4 * k * m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this; linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hlog_pos : 0 < Real.logb 2 (k : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < k))
  have hfinal : c * (n : ℝ) * Real.logb 2 (k : ℝ) / (k : ℝ) <
      (m : ℝ) * (4 * c * Real.logb 2 (k : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hm_gt_ratio (show 0 < 4 * c * Real.logb 2 (k : ℝ) by
      positivity)
    have hne : (k : ℝ) ≠ 0 := by positivity
    have heq : (n : ℝ) / (4 * (k : ℝ)) * (4 * c * Real.logb 2 (k : ℝ)) =
        c * (n : ℝ) * Real.logb 2 (k : ℝ) / (k : ℝ) := by field_simp [hne]
    linarith
  exact hfinal.trans hsum_gt

/-- **Small-`k` threshold counterexample** for `thm_arb_k_abelian` (`Arvind.tex:839-843`) and
`thm_arb_k` (`Arvind.tex:918-922`): over `G = Multiplicative (ZMod 2)` with `c = 2` and `k = 2`,
for every `n ≥ 4` (so `k ≤ n / 2`), `c * n * log₂ k / k = n`, so no `x ∈ G ^ n` can be strictly
`n`-far from any subgroup `H ≤ G ^ n` (even `H = ⊥`, which has `δ(⊥) = 0 ≤ 2`). Thus a constant
lower bound `k ≥ K₀(c, G)` is mathematically necessary in both arbitrary-`k` RPP theorems. -/
theorem not_rpp_small_k_counterexample (n : ℕ) (_hn : 4 ≤ n)
    (H : Subgroup (Fin n → Multiplicative (ZMod 2)))
    (x : Fin n → Multiplicative (ZMod 2)) :
    ¬ IsRFar x (H : Set (Fin n → Multiplicative (ZMod 2)))
      ((2 : ℝ) * (n : ℝ) * Real.logb 2 (2 : ℕ) / ((2 : ℕ) : ℝ)) := by
  rw [isRFar_iff]
  push Not
  refine ⟨1, H.one_mem, ?_⟩
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    norm_num [Real.logb_self_eq_one one_lt_two]
  rw [hlog]
  have hle : hammingDist x 1 ≤ n := by
    calc hammingDist x 1 ≤ Fintype.card (Fin n) := hammingDist_le_card_fintype
      _ = n := Fintype.card_fin n
  have hleR : (hammingDist x 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  linarith

end MainAbelianRPP

end Papers.arxiv_0909_5313
