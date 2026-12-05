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

public import Papers.arxiv_0909_5313.AbelianRPPStages

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Multi-Block Parallel Abelian Remote Point Engine in `FNC^2`

This module constructs `exists_abelianBlockFinderFNC2`, a unified logspace-uniform `FNC^2`
parallel block-finding engine over any fixed finite Abelian group `G` (`|G| ≥ 2`). Given a
logspace-computable partition of coordinates into `B N` blocks with subgroup generator matrices,
it evaluates candidate small-bias vectors (`corollary_exp_groups`), tests membership against all
covering subgroups (`lemma_cover_subgroups`) via `primePowAllSolvableStage`, selects the first
winning candidate per block, and streams out the assembled `List G` via `slotStripStage`.

## Main results
* `exists_abelianBlockFinderFNC2`: unified parallel multi-block Abelian RPP finder in
  `LogSpaceUniformFNC 2`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace
open scoped Matrix

/-! ### Unified Parallel Block-Finder Engine in `FNC^2` -/

section BlockFinderEngine

/-- Pure mathematical correctness core of the multi-block Abelian RPP finder: given a family of
blocks satisfying the dimension bound `δ(H_i) ≤ L_i / 2` and `L_i ≥ N₀`, every active block admits
a valid small-bias candidate escaping every covering subgroup, and every such candidate is
`c * log₂ L_i`-far from `H_i`. -/
private theorem abelianBlockFinder_correct (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c)
    (algS : ℕ × ℕ → List (List G)) (CS : ℕ)
    (hS_spec : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (∀ v ∈ algS (n, m), v.length = n) ∧
      ∃ S : SymmetricMultiset (Fin n → G),
        S.card = (algS (n, m)).length ∧
        (∃ e : S.Index ≃ Fin (algS (n, m)).length,
          ∀ idx : S.Index, S.val idx = vecOfList G n ((algS (n, m))[e idx])) ∧
        S.card ≤ CS * (n * m) ^ 2 ∧
        IsExpanderGraph S.cayleyGraph (Fintype.card G ^ n) S.card (1 / (m : ℝ))) :
    ∃ N₀ : ℕ, ∀ (N lenOut : ℕ) (blkLen : ℕ → ℕ) (blkGen : ℕ → ℕ → ℕ → G)
      (blkGenLen ownerBlk ownerLoc : ℕ → ℕ),
      (∀ i, blkLen i ≤ N) → (∀ i, blkGenLen i ≤ N) →
      (∀ i coord j, blkGenLen i ≤ j → blkGen i coord j = 1) →
      let b := Fintype.card G
      let aCov := coverSlopeNum c
      let bCov := coverSlopeDen c
      let pCov := coverTargetNum c
      let qCov := coverTargetDen c
      let dM := Nat.ceil (10 * c) + 1
      let dE := Nat.ceil (20 * c)
      let M_max := (N + 1) ^ dM
      let mS (L : ℕ) := 2 * L ^ dE + 1
      let S_max := CS * (N * (2 * N ^ dE + 1)) ^ 2 + 1
      let R := N * b
      let C := N * (b + 1)
      let ℓOf (i : ℕ) := coverNumBlocks aCov bCov (blkLen i)
      let sOf (i : ℕ) := coverTargetSize pCov qCov (blkLen i)
      let validMask (i mask : ℕ) : Bool :=
        decide (0 < ℓOf i ∧ mask.size ≤ ℓOf i ∧ popcountUpTo (ℓOf i) mask = sOf i)
      let candList (i : ℕ) : List (List G) := algS (blkLen i, mS (blkLen i))
      let validCand (i s : ℕ) : Bool := decide (0 < blkLen i ∧ s < (candList i).length)
      let candVec (i s : ℕ) : List G := (candList i)[s]?.getD []
      let getA (i mask coord col : ℕ) : G :=
        if coord < blkLen i then
          if col < N then blkGen i coord col
          else
            let r := col - N
            if r / b = coord ∧ 0 < ℓOf i ∧ (mask / 2 ^ (coord % ℓOf i)) % 2 = 1 then
              (Fintype.equivFin G).symm ⟨r % b, Nat.mod_lt _ Fintype.card_pos⟩
            else 1
        else 1
      let getB (i s coord : ℕ) : G := if coord < blkLen i then (candVec i s)[coord]?.getD 1 else 1
      let memFn (i s mask : ℕ) : Prop :=
        ∀ p ∈ primesLe b,
          ∃ v : Fin C → ZMod (p ^ Nat.log p b),
            (fun (it : Fin R) (col : Fin C) ↦
              abelianGroupCoord G p (getA i mask (it.val / b) col.val)
                ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩) *ᵥ v =
            fun it : Fin R ↦
              abelianGroupCoord G p (getB i s (it.val / b))
                ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩
      let goodBlkFn (i s : ℕ) : Bool :=
        validCand i s &&
          !@decide (∃ mask < M_max, validMask i mask = true ∧ memFn i s mask)
            (Classical.propDecidable _)
      let algRes : List G :=
        (List.range lenOut).filterMap fun j ↦
          let i := ownerBlk j
          if h : ∃ s < S_max, goodBlkFn i s = true then
            some ((candVec i (Nat.find h))[ownerLoc j]?.getD 1)
          else none
      (∀ j < lenOut,
        let i := ownerBlk j
        let L := blkLen i
        let gens_i : List (List G) :=
          (List.range (blkGenLen i)).map fun col ↦
            (List.range L).map fun coord ↦ blkGen i coord col
        N₀ ≤ L ∧ subgroupDim (subgroupOfGens G L gens_i) ≤ (L : ℝ) / 2) →
      algRes.length = lenOut ∧
      ∃ vecs : ℕ → List G,
        (∀ j < lenOut, algRes[j]?.getD 1 = (vecs (ownerBlk j))[ownerLoc j]?.getD 1) ∧
        ∀ j < lenOut,
          let i := ownerBlk j
          let L := blkLen i
          let gens_i : List (List G) :=
            (List.range (blkGenLen i)).map fun col ↦
              (List.range L).map fun coord ↦ blkGen i coord col
          IsRFar (vecOfList G L (vecs i)) (subgroupOfGens G L gens_i : Set (Fin L → G))
            (c * Real.logb 2 L) := by
  classical
  obtain ⟨N₁, hN₁⟩ := exists_threshold_cover_subgroups_alg hc
  obtain ⟨N₂, hN₂⟩ := lemma_exp_hitting_set G hG hc
  refine ⟨max (max N₁ N₂) 2, fun N lenOut blkLen blkGen blkGenLen ownerBlk ownerLoc
      hblkLen_le hblkGenLen_le hblkGen_zero ↦ ?_⟩
  intro b aCov bCov pCov qCov dM dE M_max mS S_max R C ℓOf sOf validMask candList validCand
    candVec getA getB memFn goodBlkFn algRes hall
  have hblk_good (j : ℕ) (hj : j < lenOut) :
      ∃ s < S_max, goodBlkFn (ownerBlk j) s = true := by
    let i := ownerBlk j
    let L := blkLen i
    let gens_i : List (List G) :=
      (List.range (blkGenLen i)).map fun col ↦
        (List.range L).map fun coord ↦ blkGen i coord col
    have ⟨hL_ge, hdim⟩ := hall j hj
    have hL1 : N₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
    have hL2 : N₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
    have hL_ge2 : 2 ≤ L := le_trans (le_max_right _ _) hL_ge
    have hL_leN : L ≤ N := hblkLen_le i
    obtain ⟨_, hℓ_pos, hs_le_ℓ, hs_ge_cL, hpow2_le, hdim_lt⟩ := hN₁ L hL1
    let ℓ := ℓOf i
    let sT := sOf i
    obtain ⟨hS_vlen, S, hS_card, ⟨eS, heS⟩, hS_bd, hS_exp⟩ :=
      hS_spec L (mS L) (by omega) (by dsimp only [mS]; omega)
    have hS_pos_card : 0 < S.card := (isExpanderGraph_iff.mp hS_exp).2.2.1
    have hS_spec_lt : S.cayleyGraph.spectralExpansion < 1 / (L : ℝ) ^ (20 * c) := by
      have h1 : S.cayleyGraph.spectralExpansion ≤ (1 : ℝ) / (mS L : ℝ) :=
        (isExpanderGraph_iff.mp hS_exp).2.2.2
      have hL_posR : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have hL_ge1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
      have hrpow_le : (L : ℝ) ^ (20 * c) ≤ (L : ℝ) ^ dE := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1R (Nat.le_ceil _)
      have hmS_gt : (L : ℝ) ^ (20 * c) < (mS L : ℝ) := by
        have hnat : L ^ dE < mS L := by
          dsimp only [mS]
          have : 1 ≤ L ^ dE := Nat.one_le_pow _ _ (by omega)
          omega
        have hcast : ((L : ℝ) ^ dE) < (mS L : ℝ) := by exact_mod_cast hnat
        linarith
      exact h1.trans_lt (one_div_lt_one_div_of_lt (by positivity) hmS_gt)
    let masks := (List.range (2 ^ ℓ)).filter fun mask ↦ decide (popcountUpTo ℓ mask = sT)
    let Hs : Fin masks.length → Subgroup (Fin L → G) := fun idx ↦
      coverSubgroup (subgroupOfGens G L gens_i) ℓ hℓ_pos (maskSet ℓ masks[idx.val])
    have hm_le : (masks.length : ℝ) ≤ (L : ℝ) ^ (10 * c) := by
      have h1 : masks.length ≤ 2 ^ ℓ :=
        (List.length_filter_le _ _).trans (by rw [List.length_range])
      exact (Nat.cast_le.mpr h1).trans hpow2_le
    have hHs_dim (idx : Fin masks.length) : subgroupDim (Hs idx) ≤ 2 * (L : ℝ) / 3 := by
      have hmem : masks[idx.val] ∈ masks := List.getElem_mem idx.isLt
      have hpop : popcountUpTo ℓ masks[idx.val] = sT := by
        simpa [masks] using (List.mem_filter.mp hmem).2
      have hcardA : (maskSet ℓ masks[idx.val]).card = sT := by
        rw [← popcountUpTo_eq_card_maskSet, hpop]
      have : (coordSubgroup G (coverCoordSet L ℓ hℓ_pos (maskSet ℓ masks[idx.val]))).Normal :=
        coordSubgroup_normal _
      have hK_dim : subgroupDim
          (coordSubgroup G (coverCoordSet L ℓ hℓ_pos (maskSet ℓ masks[idx.val]))) <
          (L : ℝ) / 9 := by
        rw [subgroupDim_coordSubgroup hG]
        have hle : ((coverCoordSet L ℓ hℓ_pos (maskSet ℓ masks[idx.val])).card : ℝ) ≤
            ((sT * (L / ℓ + 1) : ℕ) : ℝ) := by
          have hnat := card_coverCoordSet_le L ℓ hℓ_pos (maskSet ℓ masks[idx.val])
          rw [hcardA] at hnat
          exact_mod_cast hnat
        exact hle.trans_lt hdim_lt
      have hsup := subgroupDim_sup_normal_le hG (subgroupOfGens G L gens_i)
        (coordSubgroup G (coverCoordSet L ℓ hℓ_pos (maskSet ℓ masks[idx.val])))
      rw [show Hs idx = subgroupOfGens G L gens_i ⊔
          coordSubgroup G (coverCoordSet L ℓ hℓ_pos (maskSet ℓ masks[idx.val])) from
        coverSubgroup_eq ..]
      linarith
    obtain ⟨jS, hjS⟩ := hN₂ L hL2 S hS_pos_card hS_spec_lt masks.length Hs hm_le hHs_dim
    let s := (eS jS).val
    have hs_lt_len : s < (candList i).length := (eS jS).isLt
    have hs_lt_Smax : s < S_max := by
      have hcard_eq : (candList i).length = S.card := hS_card.symm
      have h1 : (candList i).length ≤ CS * (L * mS L) ^ 2 := hcard_eq ▸ hS_bd
      have hmS_le : mS L ≤ 2 * N ^ dE + 1 := by
        dsimp only [mS]
        have := Nat.pow_le_pow_left hL_leN dE; omega
      have h2 : CS * (L * mS L) ^ 2 ≤ CS * (N * (2 * N ^ dE + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hL_leN hmS_le) 2)
      dsimp only [S_max]; omega
    refine ⟨s, hs_lt_Smax, ?_⟩
    have hvc : validCand i s = true := by
      change decide (0 < L ∧ s < (candList i).length) = true
      rw [decide_eq_true_eq]
      exact ⟨by omega, hs_lt_len⟩
    have hnotMem : ¬ ∃ mask < M_max, validMask i mask = true ∧ memFn i s mask := by
      rintro ⟨mask, _, hvm, hmem⟩
      have hvm' : 0 < ℓ ∧ mask.size ≤ ℓ ∧ popcountUpTo ℓ mask = sT := by
        simpa [validMask, ℓ, sT] using hvm
      have hmask_lt : mask < 2 ^ ℓ := Nat.size_le.mp hvm'.2.1
      have hmask_mem : mask ∈ masks := by
        rw [List.mem_filter, List.mem_range]
        exact ⟨hmask_lt, by simp [hvm'.2.2]⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmask_mem
      have hnot_in : S.val jS ∉ Hs ⟨idx, hidx_lt⟩ := hjS ⟨idx, hidx_lt⟩
      apply hnot_in
      have hSval : S.val jS = vecOfList G L (candVec i s) := by
        rw [heS jS]
        simp [candVec, candList, L, s, hs_lt_len]
      rw [hSval]
      dsimp only [Hs]
      rw [hidx_eq, ← subgroupOfGens_coverGenVecs G L ℓ mask hℓ_pos gens_i N hL_leN
        (by simp [gens_i, hblkGenLen_le i])]
      rw [mem_subgroupOfGens_iff_primePow_linear G L N C hL_leN
        (coverGenVecs G L ℓ mask gens_i N) (by rw [length_coverGenVecs])
        (candVec i s)]
      intro p hp
      obtain ⟨v, hv⟩ := hmem p hp
      refine ⟨v, ?_⟩
      have hA :
          (fun (it : Fin R) (col : Fin C) ↦
            if it.val / b < L then
              abelianGroupCoord G p
                (((coverGenVecs G L ℓ mask gens_i N).getD col.val []).getD (it.val / b) 1)
                ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩
            else 0) =
          (fun (it : Fin R) (col : Fin C) ↦
            abelianGroupCoord G p (getA i mask (it.val / b) col.val)
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩) := by
        funext it col
        dsimp only [getA]
        by_cases hci : it.val / b < L
        · have hci' : it.val / b < blkLen i := hci
          simp only [hci, hci', ↓reduceIte]
          rw [coverGenVecs_getD G L ℓ mask gens_i N (it.val / b) col.val hci col.isLt,
            coverGenEntry_eq]
          congr 1
          simp only [hci, ↓reduceIte]
          by_cases hcolN : col.val < N
          · simp only [hcolN, ↓reduceIte]
            by_cases hcolG : col.val < blkGenLen i
            · simp [gens_i, List.getD_eq_getElem?_getD, hcolG, hci]
            · simp [gens_i, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by simp; omega :
                  (List.range (blkGenLen i)).length ≤ col.val),
                hblkGen_zero i (it.val / b) col.val (by omega)]
          · simp only [hcolN, ↓reduceIte, ℓ, ℓOf, b]
        · have hci' : ¬ it.val / b < blkLen i := hci
          simp [hci, hci', abelianGroupCoord_one]
      have hB :
          (fun it : Fin R ↦
            if it.val / b < L then
              abelianGroupCoord G p ((candVec i s).getD (it.val / b) 1)
                ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩
            else 0) =
          (fun it : Fin R ↦
            abelianGroupCoord G p (getB i s (it.val / b))
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩) := by
        ext it
        dsimp only [getB]
        by_cases hci : it.val / b < L
        · have hci' : it.val / b < blkLen i := hci
          simp [hci, hci', List.getD_eq_getElem?_getD]
        · have hci' : ¬ it.val / b < blkLen i := hci
          simp [hci, hci', abelianGroupCoord_one]
      exact (congrArg (fun M : Matrix (Fin R) (Fin C) _ ↦ M *ᵥ v) hA).trans (hv.trans hB.symm)
    dsimp only [goodBlkFn]
    rw [hvc, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
    exact hnotMem
  have hgood_far (j : ℕ) (hj : j < lenOut) {s : ℕ} (hs : s < S_max)
      (hgood : goodBlkFn (ownerBlk j) s = true) :
      let i := ownerBlk j
      let L := blkLen i
      let gens_i : List (List G) :=
        (List.range (blkGenLen i)).map fun col ↦
          (List.range L).map fun coord ↦ blkGen i coord col
      IsRFar (vecOfList G L (candVec i s)) (subgroupOfGens G L gens_i : Set (Fin L → G))
        (c * Real.logb 2 L) := by
    let i := ownerBlk j
    let L := blkLen i
    let gens_i : List (List G) :=
      (List.range (blkGenLen i)).map fun col ↦
        (List.range L).map fun coord ↦ blkGen i coord col
    have ⟨hL_ge, _⟩ := hall j hj
    have hL1 : N₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
    have hL_leN : L ≤ N := hblkLen_le i
    obtain ⟨_, hℓ_pos, hs_le_ℓ, hs_ge_cL, _, _⟩ := hN₁ L hL1
    let ℓ := ℓOf i
    let sT := sOf i
    have h2pow_le_M : 2 ^ ℓ ≤ M_max := by
      have ha_le : aCov ≤ dM * bCov := by
        obtain ⟨hb_pos, _, hslope_le⟩ := coverSlope_bounds hc
        have hdM_ge : 10 * c ≤ (dM : ℝ) := by
          dsimp only [dM]; push_cast; linarith [Nat.le_ceil (10 * c)]
        have hbR : (0 : ℝ) < bCov := Nat.cast_pos.mpr hb_pos
        have h1 : (aCov : ℝ) ≤ (dM : ℝ) * (bCov : ℝ) :=
          (div_le_iff₀ hbR).mp (hslope_le.trans hdM_ge)
        exact_mod_cast h1
      have hℓ_le : ℓ ≤ dM * Nat.log 2 L := by
        dsimp only [ℓ, ℓOf]
        rw [coverNumBlocks_eq]
        obtain ⟨hb_pos, _, _⟩ := coverSlope_bounds hc
        have h1 : aCov * Nat.log 2 L ≤ bCov * (dM * Nat.log 2 L) := by
          calc aCov * Nat.log 2 L ≤ (dM * bCov) * Nat.log 2 L :=
                Nat.mul_le_mul_right _ ha_le
            _ = bCov * (dM * Nat.log 2 L) := by ring
        exact Nat.div_le_of_le_mul h1
      have hpow_L : 2 ^ Nat.log 2 L ≤ N + 1 := by
        rcases Nat.eq_zero_or_pos L with h0 | hpos
        · simp [h0]
        · exact (Nat.pow_log_le_self 2 hpos.ne').trans (by omega)
      calc 2 ^ ℓ ≤ 2 ^ (dM * Nat.log 2 L) := Nat.pow_le_pow_right (by omega) hℓ_le
        _ = (2 ^ Nat.log 2 L) ^ dM := by rw [Nat.mul_comm, pow_mul]
        _ ≤ (N + 1) ^ dM := Nat.pow_le_pow_left hpow_L dM
    rw [isRFar_iff_notMem_subsetBall]
    intro hxBall
    obtain ⟨A, hAF, hxA⟩ :=
      mem_coverSubgroup_of_mem_subsetBall (subgroupOfGens G L gens_i) hℓ_pos hs_le_ℓ hs_ge_cL hxBall
    obtain ⟨mask, hmask_lt, hmask_eq⟩ := exists_mask_eq_finset ℓ A
    have hpop : popcountUpTo ℓ mask = sT := by
      rw [popcountUpTo_eq_card_maskSet, hmask_eq, (Finset.mem_powersetCard.mp hAF).2]
    have hvm : validMask i mask = true := by
      change decide (0 < ℓ ∧ mask.size ≤ ℓ ∧ popcountUpTo ℓ mask = sT) = true
      rw [decide_eq_true_eq]
      exact ⟨hℓ_pos, Nat.size_le.mpr hmask_lt, hpop⟩
    have hmem_sub : vecOfList G L (candVec i s) ∈
        subgroupOfGens G L (coverGenVecs G L ℓ mask gens_i N) := by
      rw [subgroupOfGens_coverGenVecs G L ℓ mask hℓ_pos gens_i N hL_leN
        (by simp [gens_i, hblkGenLen_le i]), hmask_eq]
      exact hxA
    have hmem_lin : memFn i s mask := by
      rw [mem_subgroupOfGens_iff_primePow_linear G L N C hL_leN
        (coverGenVecs G L ℓ mask gens_i N) (by rw [length_coverGenVecs])
        (candVec i s)] at hmem_sub
      intro p hp
      obtain ⟨v, hv⟩ := hmem_sub p hp
      refine ⟨v, ?_⟩
      have hA :
          (fun (it : Fin R) (col : Fin C) ↦
            abelianGroupCoord G p (getA i mask (it.val / b) col.val)
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩) =
          (fun (it : Fin R) (col : Fin C) ↦
            if it.val / b < L then
              abelianGroupCoord G p
                (((coverGenVecs G L ℓ mask gens_i N).getD col.val []).getD (it.val / b) 1)
                ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩
            else 0) := by
        funext it col
        dsimp only [getA]
        by_cases hci : it.val / b < L
        · have hci' : it.val / b < blkLen i := hci
          simp only [hci, hci', ↓reduceIte]
          rw [coverGenVecs_getD G L ℓ mask gens_i N (it.val / b) col.val hci col.isLt,
            coverGenEntry_eq]
          congr 1
          simp only [hci, ↓reduceIte]
          by_cases hcolN : col.val < N
          · simp only [hcolN, ↓reduceIte]
            by_cases hcolG : col.val < blkGenLen i
            · simp [gens_i, List.getD_eq_getElem?_getD, hcolG, hci]
            · simp [gens_i, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by simp; omega :
                  (List.range (blkGenLen i)).length ≤ col.val),
                hblkGen_zero i (it.val / b) col.val (by omega)]
          · simp only [hcolN, ↓reduceIte, ℓ, ℓOf, b]
        · have hci' : ¬ it.val / b < blkLen i := hci
          simp [hci, hci', abelianGroupCoord_one]
      have hB :
          (fun it : Fin R ↦
            if it.val / b < L then
              abelianGroupCoord G p ((candVec i s).getD (it.val / b) 1)
                ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩
            else 0) =
          (fun it : Fin R ↦
            abelianGroupCoord G p (getB i s (it.val / b))
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩) := by
        ext it
        dsimp only [getB]
        by_cases hci : it.val / b < L
        · have hci' : it.val / b < blkLen i := hci
          simp [hci, hci', List.getD_eq_getElem?_getD]
        · have hci' : ¬ it.val / b < blkLen i := hci
          simp [hci, hci', abelianGroupCoord_one]
      exact (congrArg (fun M : Matrix (Fin R) (Fin C) _ ↦ M *ᵥ v) hA).trans (hv.trans hB)
    have hnot : ¬ ∃ m < M_max, validMask i m = true ∧ memFn i s m := by
      dsimp only [goodBlkFn] at hgood
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hgood
      exact hgood.2
    exact hnot ⟨mask, lt_of_lt_of_le hmask_lt h2pow_le_M, hvm, hmem_lin⟩
  let vecs : ℕ → List G := fun i ↦
    if h : ∃ s < S_max, goodBlkFn i s = true then candVec i (Nat.find h) else []
  have halg_eq : algRes = (List.range lenOut).map fun j ↦
      (vecs (ownerBlk j))[ownerLoc j]?.getD 1 := by
    have hfm : ∀ l : List ℕ, (∀ j ∈ l, j < lenOut) →
        (l.filterMap fun j ↦
          if h : ∃ s < S_max, goodBlkFn (ownerBlk j) s = true then
            some ((candVec (ownerBlk j) (Nat.find h))[ownerLoc j]?.getD 1)
          else none) =
        l.map fun j ↦ (vecs (ownerBlk j))[ownerLoc j]?.getD 1 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons j ls ih =>
        intro hl
        have hj := hl j List.mem_cons_self
        have hex := hblk_good j hj
        simp only [List.filterMap_cons, List.map_cons, hex, ↓reduceDIte, vecs]
        exact congrArg _ (ih fun u hu ↦ hl u (List.mem_cons_of_mem j hu))
    exact hfm (List.range lenOut) fun j hj ↦ List.mem_range.mp hj
  refine ⟨by rw [halg_eq, List.length_map, List.length_range], vecs, ?_, ?_⟩
  · intro j hj
    rw [halg_eq, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  · intro j hj
    have hex := hblk_good j hj
    dsimp only [vecs]
    simp only [hex, ↓reduceDIte]
    exact hgood_far j hj (Nat.find_spec hex).1 (Nat.find_spec hex).2

/-- Unified logspace-uniform `FNC^2` multi-block Abelian RPP finder: given a family of `B N`
blocks with logspace-computable block lengths, subgroup generator matrices, and coordinate
ownership maps, solves every block in parallel via `corollary_exp_groups`, covering subgroups,
and `primePowAllSolvableStage`, returning the assembled `List G` of length `lenOut a`. -/
theorem exists_abelianBlockFinderFNC2 (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c)
    {α : Type} (encIn : α ↪ List Bool)
    (B : ℕ → ℕ)
    (hB_poly : ∃ d, ∀ n, B n ≤ (n + 2) ^ d)
    (hB_space : ComputableInSpace B encNat encNat fun n ↦ (encNat n).length)
    (hB_ls : ComputableInLogSpace (fun a : α ↦ B (encIn a).length) encIn encUnary)
    (lenOut : α → ℕ)
    (hlenOut_ls : ComputableInLogSpace lenOut encIn encUnary)
    (hlenOut_le : ∀ a, lenOut a ≤ (encIn a).length)
    (blkLen : α × ℕ → ℕ)
    (hblkLen_ls : ComputableInLogSpace blkLen (encPair encIn encUnary) encUnary)
    (hblkLen_le : ∀ a i, blkLen (a, i) ≤ (encIn a).length)
    (blkGen : α × (ℕ × (ℕ × ℕ)) → G)
    (hblkGen_ls : ComputableInLogSpace blkGen
      (encPair encIn (encPair encUnary (encPair encUnary encUnary))) (encGroup G))
    (blkGenLen : α × ℕ → ℕ)
    (hblkGenLen_le : ∀ a i, blkGenLen (a, i) ≤ (encIn a).length)
    (hblkGen_zero : ∀ a i coord j, blkGenLen (a, i) ≤ j → blkGen (a, (i, (coord, j))) = 1)
    (ownerBlk : α × ℕ → ℕ)
    (hownerBlk_ls : ComputableInLogSpace ownerBlk (encPair encIn encUnary) encUnary)
    (hownerBlk_lt : ∀ a j, j < lenOut a → ownerBlk (a, j) < B (encIn a).length)
    (ownerLoc : α × ℕ → ℕ)
    (hownerLoc_ls : ComputableInLogSpace ownerLoc (encPair encIn encUnary) encUnary) :
    ∃ (alg : α → List G) (N₀ : ℕ),
      LogSpaceUniformFNC 2 alg encIn (encList (encGroup G)) ∧
      ∀ a : α,
        (∀ j < lenOut a,
          let i := ownerBlk (a, j)
          let L := blkLen (a, i)
          let gens_i : List (List G) :=
            (List.range (blkGenLen (a, i))).map fun col ↦
              (List.range L).map fun coord ↦ blkGen (a, (i, (coord, col)))
          N₀ ≤ L ∧ subgroupDim (subgroupOfGens G L gens_i) ≤ (L : ℝ) / 2) →
        (alg a).length = lenOut a ∧
        ∃ vecs : ℕ → List G,
          (∀ j < lenOut a, (alg a)[j]?.getD 1 = (vecs (ownerBlk (a, j)))[ownerLoc (a, j)]?.getD 1) ∧
          ∀ j < lenOut a,
            let i := ownerBlk (a, j)
            let L := blkLen (a, i)
            let gens_i : List (List G) :=
              (List.range (blkGenLen (a, i))).map fun col ↦
                (List.range L).map fun coord ↦ blkGen (a, (i, (coord, col)))
            IsRFar (vecOfList G L (vecs i)) (subgroupOfGens G L gens_i : Set (Fin L → G))
              (c * Real.logb 2 L) := by
  classical
  let b := Fintype.card G
  let wSlot := groupSlotWidth G
  obtain ⟨algS, CS, hS_ls, _, hS_spec⟩ := corollary_exp_groups G
  let aCov := coverSlopeNum c
  let bCov := coverSlopeDen c
  let pCov := coverTargetNum c
  let qCov := coverTargetDen c
  let dM := Nat.ceil (10 * c) + 1
  let dE := Nat.ceil (20 * c)
  let M_max (N : ℕ) : ℕ := (N + 1) ^ dM
  let mS (L : ℕ) : ℕ := 2 * L ^ dE + 1
  let S_max (N : ℕ) : ℕ := CS * (N * (2 * N ^ dE + 1)) ^ 2 + 1
  let R (N : ℕ) : ℕ := N * b
  let C (N : ℕ) : ℕ := N * (b + 1)
  let sysW (N : ℕ) : ℕ := primePowSysWidth b R C (primesLe b) N
  let Nfn (a : α) : ℕ := (encIn a).length
  -- Polynomial and linear-space certificates for dimension functions.
  have hId_poly : ∃ d, ∀ N, N ≤ (N + 2) ^ d := ⟨1, fun _ ↦ by simp⟩
  have hId_space : ComputableInSpace id encNat encNat fun N ↦ (encNat N).length :=
    ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
  have hM_poly : ∃ d, ∀ N, M_max N ≤ (N + 2) ^ d :=
    poly_natPow_const (poly_add hId_poly (poly_const 1)) dM
  have hM_space : ComputableInSpace M_max encNat encNat fun N ↦ (encNat N).length :=
    budget_natPow_const (budget_natAdd hId_space (budget_const 1)) dM
  have hS_poly : ∃ d, ∀ N, S_max N ≤ (N + 2) ^ d :=
    poly_add (poly_mul (poly_const CS) (poly_natPow_const
      (poly_mul hId_poly (poly_add (poly_mul (poly_const 2) (poly_natPow_const hId_poly dE))
        (poly_const 1))) 2)) (poly_const 1)
  have hS_space : ComputableInSpace S_max encNat encNat fun N ↦ (encNat N).length :=
    budget_natAdd (budget_natMul (budget_const CS) (budget_natPow_const
      (budget_natMul hId_space (budget_natAdd (budget_natMul (budget_const 2)
        (budget_natPow_const hId_space dE)) (budget_const 1))) 2)) (budget_const 1)
  have hR_poly : ∃ d, ∀ N, R N ≤ (N + 2) ^ d := poly_mul hId_poly (poly_const b)
  have hR_space : ComputableInSpace R encNat encNat fun N ↦ (encNat N).length :=
    budget_natMul hId_space (budget_const b)
  have hC_poly : ∃ d, ∀ N, C N ≤ (N + 2) ^ d := poly_mul hId_poly (poly_const (b + 1))
  have hC_space : ComputableInSpace C encNat encNat fun N ↦ (encNat N).length :=
    budget_natMul hId_space (budget_const (b + 1))
  have hSysW_poly := poly_primePowSysWidth b R C hR_poly hC_poly (primesLe b)
  have hSysW_space := budget_primePowSysWidth b R C hR_space hC_space (primesLe b)
  have hBS_poly := poly_mul hB_poly hS_poly
  have hBS_space := budget_natMul hB_space hS_space
  have hBSM_poly := poly_mul hBS_poly hM_poly
  have hBSM_space := budget_natMul hBS_space hM_space
  -- Logspace dimension functions on `a : α`.
  have hN_ls : ComputableInLogSpace Nfn encIn encUnary :=
    ComputableInLogSpace.bitsLength.comp
      (ComputableInLogSpace.of_eq (f := encIn) (encIn := encIn) (encMid := encBits) fun _ ↦ rfl)
  have hM_ls : ComputableInLogSpace (fun a ↦ M_max (Nfn a)) encIn encUnary :=
    ComputableInLogSpace.unaryPowConst dM
      (ComputableInLogSpace.unaryAdd hN_ls (ComputableInLogSpace.const 1))
  have hS_ls_dim : ComputableInLogSpace (fun a ↦ S_max (Nfn a)) encIn encUnary :=
    ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const CS)
        (ComputableInLogSpace.unaryPowConst 2
          (ComputableInLogSpace.unaryMul hN_ls
            (ComputableInLogSpace.unaryAdd
              (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 2)
                (ComputableInLogSpace.unaryPowConst dE hN_ls))
              (ComputableInLogSpace.const 1)))))
      (ComputableInLogSpace.const 1)
  have hSysW_ls : ComputableInLogSpace (fun a ↦ sysW (Nfn a)) encIn encUnary := by
    have hR' := ComputableInLogSpace.unaryMul hN_ls (ComputableInLogSpace.const b)
    have hC' := ComputableInLogSpace.unaryMul hN_ls (ComputableInLogSpace.const (b + 1))
    exact (ComputableInLogSpace.unaryMul
      (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMul hR' hC') hR')
      (ComputableInLogSpace.const (primePowWidthSum b (primesLe b)))).congr_fun fun a ↦ by
        simp only [sysW, primePowSysWidth_eq_mul, R, C]
  -- Semantic per-block helper functions.
  let ℓOf (a : α) (i : ℕ) : ℕ := coverNumBlocks aCov bCov (blkLen (a, i))
  let sOf (a : α) (i : ℕ) : ℕ := coverTargetSize pCov qCov (blkLen (a, i))
  let validMask (a : α) (i mask : ℕ) : Bool :=
    decide (0 < ℓOf a i ∧ mask.size ≤ ℓOf a i ∧ popcountUpTo (ℓOf a i) mask = sOf a i)
  let candList (a : α) (i : ℕ) : List (List G) := algS (blkLen (a, i), mS (blkLen (a, i)))
  let validCand (a : α) (i s : ℕ) : Bool :=
    decide (0 < blkLen (a, i) ∧ s < (candList a i).length)
  let candVec (a : α) (i s : ℕ) : List G := (candList a i)[s]?.getD []
  -- Logspace helpers for `ℓOf`, `sOf`, `candList`, `validMask`, `validCand`.
  have hℓOf_ls : ComputableInLogSpace (fun p : α × ℕ ↦ ℓOf p.1 p.2)
      (encPair encIn encUnary) encUnary := by
    have hlog := ComputableInLogSpace.unaryLog2 hblkLen_ls
    exact (ComputableInLogSpace.unaryDiv
      (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const aCov) hlog)
      (ComputableInLogSpace.const bCov)).congr_fun fun p ↦ by
        simp only [ℓOf, coverNumBlocks_eq, Nat.log2_eq_log_two]
  have hsOf_ls : ComputableInLogSpace (fun p : α × ℕ ↦ sOf p.1 p.2)
      (encPair encIn encUnary) encUnary := by
    have hlog := ComputableInLogSpace.unaryLog2 hblkLen_ls
    exact (ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryDiv
        (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const pCov)
          (ComputableInLogSpace.unaryAdd hlog (ComputableInLogSpace.const 1)))
        (ComputableInLogSpace.const qCov))
      (ComputableInLogSpace.const 1)).congr_fun fun p ↦ by
        simp only [sOf, coverTargetSize_eq, Nat.log2_eq_log_two]
  have hcandList_ls : ComputableInLogSpace (fun p : α × ℕ ↦ candList p.1 p.2)
      (encPair encIn encUnary) (encList (encList (encGroup G))) := by
    have hmS := ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 2)
        (ComputableInLogSpace.unaryPowConst dE hblkLen_ls))
      (ComputableInLogSpace.const 1)
    exact hS_ls.comp (ComputableInLogSpace.pair hblkLen_ls hmS)
  -- Stage 0a: prime-power linear system bits for every `(i, s, mask)`.
  let α4 := α × (ℕ × (ℕ × ℕ))
  let enc4 : α4 ↪ List Bool := encPair encIn (encPair encUnary (encPair encUnary encUnary))
  let getA4 : α4 × (ℕ × ℕ) → G := fun p ↦
    let a := p.1.1; let i := p.1.2.1; let mask := p.1.2.2.2
    let coord := p.2.1; let col := p.2.2
    if coord < blkLen (a, i) then
      if col < Nfn a then blkGen (a, (i, (coord, col)))
      else
        let r := col - Nfn a
        if r / b = coord ∧ 0 < ℓOf a i ∧ (mask / 2 ^ (coord % ℓOf a i)) % 2 = 1 then
          (Fintype.equivFin G).symm ⟨r % b, Nat.mod_lt _ Fintype.card_pos⟩
        else 1
    else 1
  let getB4 : α4 × ℕ → G := fun p ↦
    let a := p.1.1; let i := p.1.2.1; let s := p.1.2.2.1; let coord := p.2
    if coord < blkLen (a, i) then (candVec a i s)[coord]?.getD 1 else 1
  have hgetA4_ls : ComputableInLogSpace getA4 (encPair enc4 (encPair encUnary encUnary))
      (encGroup G) := by
    have hp1 := ComputableInLogSpace.fst enc4 (encPair encUnary encUnary)
    have hp2 := ComputableInLogSpace.snd enc4 (encPair encUnary encUnary)
    have ha := (ComputableInLogSpace.fst encIn _).comp hp1
    have hrest := (ComputableInLogSpace.snd encIn _).comp hp1
    have hi := (ComputableInLogSpace.fst encUnary _).comp hrest
    have hmask := (ComputableInLogSpace.snd encUnary encUnary).comp
      ((ComputableInLogSpace.snd encUnary _).comp hrest)
    have hcoord := (ComputableInLogSpace.fst encUnary encUnary).comp hp2
    have hcol := (ComputableInLogSpace.snd encUnary encUnary).comp hp2
    have hL := hblkLen_ls.comp (ComputableInLogSpace.pair ha hi)
    have hℓ := hℓOf_ls.comp (ComputableInLogSpace.pair ha hi)
    have hN := hN_ls.comp ha
    have hgen := hblkGen_ls.comp
      (ComputableInLogSpace.pair ha (ComputableInLogSpace.pair hi
        (ComputableInLogSpace.pair hcoord hcol)))
    have hr := ComputableInLogSpace.unarySub hcol hN
    have hc' := ComputableInLogSpace.unaryDiv hr (ComputableInLogSpace.const b)
    have hgIdx := ComputableInLogSpace.unaryMod hr (ComputableInLogSpace.const b)
    have hgElem : ComputableInLogSpace
        (fun p : α4 × (ℕ × ℕ) ↦
          (Fintype.equivFin G).symm ⟨((p.2.2 - Nfn p.1.1) % b), Nat.mod_lt _ Fintype.card_pos⟩)
        (encPair enc4 (encPair encUnary encUnary)) (encGroup G) := by
      have hfin : ComputableInLogSpace
          (fun p : α4 × (ℕ × ℕ) ↦ (⟨(p.2.2 - Nfn p.1.1) % b, Nat.mod_lt _ Fintype.card_pos⟩ :
            Fin b)) (encPair enc4 (encPair encUnary encUnary))
          (Fin.valEmbedding.trans encUnary) := hgIdx.congr fun _ ↦ rfl
      exact (computableInLogSpace_of_fintype (encA := Fin.valEmbedding.trans encUnary)
        (encB := encGroup G) (Fintype.equivFin G).symm).comp hfin
    have hcond1 := ComputableInLogSpace.unaryEq hc' hcoord
    have hcond2 := ComputableInLogSpace.unaryLt (ComputableInLogSpace.const 0) hℓ
    have hcond3 := computableInLogSpace_testBit_unary hmask
      (ComputableInLogSpace.unaryMod hcoord hℓ)
    have hcond := ComputableInLogSpace.bool_and hcond1
      (ComputableInLogSpace.bool_and hcond2 hcond3)
    have hbasis := ComputableInLogSpace.ite hcond hgElem (ComputableInLogSpace.const (1 : G))
    have hinner := ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hcol hN) hgen hbasis
    exact (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hcoord hL)
      hinner (ComputableInLogSpace.const (1 : G))).congr_fun fun p ↦ by
        simp only [getA4, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply]
  have hgetB4_ls : ComputableInLogSpace getB4 (encPair enc4 encUnary) (encGroup G) := by
    have hp1 := ComputableInLogSpace.fst enc4 encUnary
    have hcoord := ComputableInLogSpace.snd enc4 encUnary
    have ha := (ComputableInLogSpace.fst encIn _).comp hp1
    have hrest := (ComputableInLogSpace.snd encIn _).comp hp1
    have hi := (ComputableInLogSpace.fst encUnary _).comp hrest
    have hs := (ComputableInLogSpace.fst encUnary encUnary).comp
      ((ComputableInLogSpace.snd encUnary _).comp hrest)
    have hL := hblkLen_ls.comp (ComputableInLogSpace.pair ha hi)
    have hcl := hcandList_ls.comp (ComputableInLogSpace.pair ha hi)
    have hvec := (ComputableInLogSpace.optionGetD (encOut := encList (encGroup G)) []).comp
      (ComputableInLogSpace.getElem?' hcl hs)
    have hval := (ComputableInLogSpace.optionGetD (encOut := encGroup G) (1 : G)).comp
      (ComputableInLogSpace.getElem?' hvec hcoord)
    exact (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hcoord hL)
      hval (ComputableInLogSpace.const (1 : G))).congr_fun fun p ↦ by
        simp only [getB4, candVec, decide_eq_true_eq, Function.comp_apply]
  have hN4_ls : ComputableInLogSpace (fun q : α4 ↦ Nfn q.1) enc4 encUnary :=
    hN_ls.comp (ComputableInLogSpace.fst encIn _)
  have hsysBit4 := computableInLogSpace_primePowListBit G (fun q : α4 ↦ Nfn q.1)
    (fun q : α4 ↦ Nfn q.1 * b) (fun q : α4 ↦ Nfn q.1 * (b + 1)) hN4_ls
    (ComputableInLogSpace.unaryMul hN4_ls (ComputableInLogSpace.const b))
    (ComputableInLogSpace.unaryMul hN4_ls (ComputableInLogSpace.const (b + 1)))
    getA4 getB4 hgetA4_ls hgetB4_ls (primesLe b) R C (fun _ ↦ rfl) (fun _ ↦ rfl)
  let sysBitFn : α × ℕ → Bool := fun p ↦
    let N := Nfn p.1
    let q := p.2 / sysW N
    let k := p.2 % sysW N
    let bs := q / M_max N
    let mask := q % M_max N
    let i := bs / S_max N
    let s := bs % S_max N
    primePowListBit G R C
      (fun coord col _ isRhs ↦
        if isRhs then getB4 ((p.1, (i, (s, mask))), coord)
        else getA4 ((p.1, (i, (s, mask))), (coord, col)))
      (primesLe b) N k
  have hsysBit_ls : ComputableInLogSpace sysBitFn (encPair encIn encUnary) encBool := by
    have ha := ComputableInLogSpace.fst encIn encUnary
    have hidx := ComputableInLogSpace.snd encIn encUnary
    have hW := hSysW_ls.comp ha
    have hM := hM_ls.comp ha
    have hS := hS_ls_dim.comp ha
    have hq := ComputableInLogSpace.unaryDiv hidx hW
    have hk := ComputableInLogSpace.unaryMod hidx hW
    have hbs := ComputableInLogSpace.unaryDiv hq hM
    have hmask := ComputableInLogSpace.unaryMod hq hM
    have hi := ComputableInLogSpace.unaryDiv hbs hS
    have hs := ComputableInLogSpace.unaryMod hbs hS
    exact hsysBit4.comp (ComputableInLogSpace.pair
      (ComputableInLogSpace.pair ha (ComputableInLogSpace.pair hi
        (ComputableInLogSpace.pair hs hmask))) hk)
  obtain ⟨S_sys, hSys_in, hSys_out, ⟨K_sys, hSys_dep⟩, hSys_eval⟩ :=
    exists_stageSpec_of_logSpaceBits (fun N ↦ B N * S_max N * M_max N * sysW N)
      (poly_mul hBSM_poly hSysW_poly) (budget_natMul hBSM_space hSysW_space) sysBitFn hsysBit_ls
  -- Stage 0b: validMask bits for `(i, s, mask)`.
  let vmaskBitFn : α × ℕ → Bool := fun p ↦
    let N := Nfn p.1
    let bs := p.2 / M_max N
    let mask := p.2 % M_max N
    let i := bs / S_max N
    validMask p.1 i mask
  have hvmask_ls : ComputableInLogSpace vmaskBitFn (encPair encIn encUnary) encBool := by
    have ha := ComputableInLogSpace.fst encIn encUnary
    have hidx := ComputableInLogSpace.snd encIn encUnary
    have hM := hM_ls.comp ha
    have hS := hS_ls_dim.comp ha
    have hbs := ComputableInLogSpace.unaryDiv hidx hM
    have hmask := ComputableInLogSpace.unaryMod hidx hM
    have hi := ComputableInLogSpace.unaryDiv hbs hS
    have hℓ := hℓOf_ls.comp (ComputableInLogSpace.pair ha hi)
    have hsT := hsOf_ls.comp (ComputableInLogSpace.pair ha hi)
    have h1 := ComputableInLogSpace.unaryLt (ComputableInLogSpace.const 0) hℓ
    have h2 := ComputableInLogSpace.unaryLe (ComputableInLogSpace.unarySize hmask) hℓ
    have h3 := ComputableInLogSpace.unaryEq (computableInLogSpace_popcountUpTo hℓ hmask) hsT
    exact (ComputableInLogSpace.bool_and h1 (ComputableInLogSpace.bool_and h2 h3)).congr_fun
      fun p ↦ Bool.eq_iff_iff.mpr (by
        simp only [vmaskBitFn, validMask, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply])
  obtain ⟨S_vmask, hVmask_in, hVmask_out, ⟨K_vmask, hVmask_dep⟩, hVmask_eval⟩ :=
    exists_stageSpec_of_logSpaceBits (fun N ↦ B N * S_max N * M_max N) hBSM_poly hBSM_space
      vmaskBitFn hvmask_ls
  -- Stage 0c: validCand bits for `(i, s)`.
  let vcandBitFn : α × ℕ → Bool := fun p ↦
    let N := Nfn p.1
    let i := p.2 / S_max N
    let s := p.2 % S_max N
    validCand p.1 i s
  have hvcand_ls : ComputableInLogSpace vcandBitFn (encPair encIn encUnary) encBool := by
    have ha := ComputableInLogSpace.fst encIn encUnary
    have hidx := ComputableInLogSpace.snd encIn encUnary
    have hS := hS_ls_dim.comp ha
    have hi := ComputableInLogSpace.unaryDiv hidx hS
    have hs := ComputableInLogSpace.unaryMod hidx hS
    have hL := hblkLen_ls.comp (ComputableInLogSpace.pair ha hi)
    have hcl := hcandList_ls.comp (ComputableInLogSpace.pair ha hi)
    have hlen := (ComputableInLogSpace.listLength (encOut := encList (encGroup G))).comp hcl
    exact (ComputableInLogSpace.bool_and
      (ComputableInLogSpace.unaryLt (ComputableInLogSpace.const 0) hL)
      (ComputableInLogSpace.unaryLt hs hlen)).congr_fun fun p ↦ Bool.eq_iff_iff.mpr (by
        simp only [vcandBitFn, validCand, Bool.and_eq_true, decide_eq_true_eq,
          Function.comp_apply])
  obtain ⟨S_vcand, hVcand_in, hVcand_out, ⟨K_vcand, hVcand_dep⟩, hVcand_eval⟩ :=
    exists_stageSpec_of_logSpaceBits (fun N ↦ B N * S_max N) hBS_poly hBS_space
      vcandBitFn hvcand_ls
  -- Stage 0d: owner indicator bits `isOwner[j, i]`.
  let ownerBitFn : α × ℕ → Bool := fun p ↦
    let N := Nfn p.1
    let j := p.2 / B N
    let i := p.2 % B N
    decide (j < lenOut p.1 ∧ i = ownerBlk (p.1, j))
  have howner_ls : ComputableInLogSpace ownerBitFn (encPair encIn encUnary) encBool := by
    have ha := ComputableInLogSpace.fst encIn encUnary
    have hidx := ComputableInLogSpace.snd encIn encUnary
    have hBp := hB_ls.comp ha
    have hj := ComputableInLogSpace.unaryDiv hidx hBp
    have hi := ComputableInLogSpace.unaryMod hidx hBp
    have hlen := hlenOut_ls.comp ha
    have hob := hownerBlk_ls.comp (ComputableInLogSpace.pair ha hj)
    exact (ComputableInLogSpace.bool_and (ComputableInLogSpace.unaryLt hj hlen)
      (ComputableInLogSpace.unaryEq hi hob)).congr_fun fun p ↦ Bool.eq_iff_iff.mpr (by
        simp only [ownerBitFn, Nfn, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply])
  obtain ⟨S_owner, hOwner_in, hOwner_out, ⟨K_owner, hOwner_dep⟩, hOwner_eval⟩ :=
    exists_stageSpec_of_logSpaceBits (fun N ↦ N * B N) (poly_mul hId_poly hB_poly)
      (budget_natMul hId_space hB_space) ownerBitFn howner_ls
  -- Stage 0e: payload slot bits for `(j, s, bit)`.
  let payBitFn : α × ℕ → Bool := fun p ↦
    let N := Nfn p.1
    let js := p.2 / wSlot
    let bit := p.2 % wSlot
    let j := js / S_max N
    let s := js % S_max N
    let g := (candVec p.1 (ownerBlk (p.1, j)) s)[ownerLoc (p.1, j)]?.getD 1
    (groupSlotBits G (decide (j < lenOut p.1)) g).getD bit false
  have hpay_ls : ComputableInLogSpace payBitFn (encPair encIn encUnary) encBool := by
    have ha := ComputableInLogSpace.fst encIn encUnary
    have hidx := ComputableInLogSpace.snd encIn encUnary
    have hS := hS_ls_dim.comp ha
    have hjs := ComputableInLogSpace.unaryDiv hidx (ComputableInLogSpace.const wSlot)
    have hbit := ComputableInLogSpace.unaryMod hidx (ComputableInLogSpace.const wSlot)
    have hj := ComputableInLogSpace.unaryDiv hjs hS
    have hs := ComputableInLogSpace.unaryMod hjs hS
    have hact := ComputableInLogSpace.unaryLt hj (hlenOut_ls.comp ha)
    have hob := hownerBlk_ls.comp (ComputableInLogSpace.pair ha hj)
    have hol := hownerLoc_ls.comp (ComputableInLogSpace.pair ha hj)
    have hcl := hcandList_ls.comp (ComputableInLogSpace.pair ha hob)
    have hvec := (ComputableInLogSpace.optionGetD (encOut := encList (encGroup G)) []).comp
      (ComputableInLogSpace.getElem?' hcl hs)
    have hg := (ComputableInLogSpace.optionGetD (encOut := encGroup G) (1 : G)).comp
      (ComputableInLogSpace.getElem?' hvec hol)
    have hwSlot_pos : 0 < wSlot := by dsimp only [wSlot]; rw [groupSlotWidth_eq]; omega
    let encFinW : Fin wSlot ↪ List Bool := Fin.valEmbedding.trans encUnary
    have hbitFin : ComputableInLogSpace
        (fun p : α × ℕ ↦ (⟨p.2 % wSlot, Nat.mod_lt _ hwSlot_pos⟩ : Fin wSlot))
        (encPair encIn encUnary) encFinW := hbit.congr fun _ ↦ rfl
    let evalSlot : (Bool × (G × Fin wSlot)) → Bool := fun q ↦
      (groupSlotBits G q.1 q.2.1).getD q.2.2.val false
    have hevalSlot : ComputableInLogSpace evalSlot
        (encPair encBool (encPair (encGroup G) encFinW)) encBool :=
      computableInLogSpace_of_fintype evalSlot
    exact (hevalSlot.comp (ComputableInLogSpace.pair hact
      (ComputableInLogSpace.pair hg hbitFin))).congr_fun fun p ↦ rfl
  obtain ⟨S_pay, hPay_in, hPay_out, ⟨K_pay, hPay_dep⟩, hPay_eval⟩ :=
    exists_stageSpec_of_logSpaceBits (fun N ↦ N * S_max N * wSlot)
      (poly_mul (poly_mul hId_poly hS_poly) (poly_const wSlot))
      (budget_natMul (budget_natMul hId_space hS_space) (budget_const wSlot))
      payBitFn hpay_ls
  -- Stage 1: membership testing via `primePowAllSolvableStage`.
  let S_solv := primePowAllSolvableStage b R C hR_poly hR_space hC_poly hC_space
  let S_mem := S_sys.seq (S_solv.fanout (fun N ↦ B N * S_max N * M_max N) hBSM_poly hBSM_space) (by
    rw [StageSpec.inLen_fanout, inLen_primePowAllSolvableStage, hSys_out])
  have hMem_in : S_mem.inLen = id := by dsimp only [S_mem]; rw [StageSpec.inLen_seq, hSys_in]
  have hMem_out : S_mem.outLen = fun N ↦ B N * S_max N * M_max N := by
    dsimp only [S_mem]
    rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_primePowAllSolvableStage]
    funext N; simp
  -- Stage 2: OR over covering subgroups `mask < M_max N`.
  let S_inAny := (S_mem.par S_vmask (by rw [hMem_in, hVmask_in])).seq
    (rppPairAndOrStage (fun N ↦ B N * S_max N) M_max hBS_poly hBS_space hM_poly hM_space) (by
      rw [inLen_rppPairAndOrStage, StageSpec.outLen_par, hMem_out, hVmask_out])
  have hInAny_in : S_inAny.inLen = id := by
    dsimp only [S_inAny]; rw [StageSpec.inLen_seq, StageSpec.inLen_par, hMem_in]
  have hInAny_out : S_inAny.outLen = fun N ↦ B N * S_max N := by
    dsimp only [S_inAny]; rw [StageSpec.outLen_seq, outLen_rppPairAndOrStage]
  -- Stage 3: `goodBlk[i, s] = validCand[i, s] && !inAny[i, s]`.
  let S_goodBlk := (S_vcand.par S_inAny (by rw [hVcand_in, hInAny_in])).seq
    (rppPairAndNotStage (fun N ↦ B N * S_max N) hBS_poly hBS_space) (by
      rw [inLen_rppPairAndNotStage, StageSpec.outLen_par, hVcand_out, hInAny_out])
  have hGoodBlk_in : S_goodBlk.inLen = id := by
    dsimp only [S_goodBlk]; rw [StageSpec.inLen_seq, StageSpec.inLen_par, hVcand_in]
  have hGoodBlk_out : S_goodBlk.outLen = fun N ↦ B N * S_max N := by
    dsimp only [S_goodBlk]; rw [StageSpec.outLen_seq, outLen_rppPairAndNotStage]
  -- Stage 4: broadcast `goodBlk` to coordinates `j < N`.
  let S_goodJ := (S_owner.par S_goodBlk (by rw [hOwner_in, hGoodBlk_in])).seq
    (rppOwnerBroadcastStage B S_max hB_poly hB_space hS_poly hS_space) (by
      rw [inLen_rppOwnerBroadcastStage, StageSpec.outLen_par, hOwner_out, hGoodBlk_out])
  have hGoodJ_in : S_goodJ.inLen = id := by
    dsimp only [S_goodJ]; rw [StageSpec.inLen_seq, StageSpec.inLen_par, hOwner_in]
  have hGoodJ_out : S_goodJ.outLen = fun N ↦ N * S_max N := by
    dsimp only [S_goodJ]; rw [StageSpec.outLen_seq, outLen_rppOwnerBroadcastStage]
  -- Stage 5: select first good candidate slot per coordinate `j < N`.
  let S_slots := (S_goodJ.par S_pay (by rw [hGoodJ_in, hPay_in])).seq
    (rppInterleaveMuxStage wSlot S_max hS_poly hS_space) (by
      rw [inLen_rppInterleaveMuxStage, StageSpec.outLen_par, hGoodJ_out, hPay_out])
  have hSlots_in : S_slots.inLen = id := by
    dsimp only [S_slots]; rw [StageSpec.inLen_seq, StageSpec.inLen_par, hGoodJ_in]
  have hSlots_out : S_slots.outLen = fun N ↦ N * wSlot := by
    dsimp only [S_slots]; rw [StageSpec.outLen_seq, outLen_rppInterleaveMuxStage]
  -- Stage 6: strip fixed-width slots to framed `encList (encGroup G)`.
  obtain ⟨S_strip, hStrip_in, hStrip_out, ⟨K_strip, hStrip_dep⟩, hStrip_eval⟩ :=
    exists_slotStripStage G
  let S_stripR := S_strip.reindex (fun N ↦ N * wSlot) (poly_mul hId_poly (poly_const wSlot))
    (budget_natMul hId_space (budget_const wSlot))
  let S_final := S_slots.seq S_stripR (by
    rw [StageSpec.inLen_reindex, hStrip_in, hSlots_out]; rfl)
  -- Semantic predicate `goodBlkFn a i s` matching `S_goodBlk`.
  let memFn (a : α) (i s mask : ℕ) : Prop :=
    ∀ p ∈ primesLe b,
      ∃ v : Fin (C (Nfn a)) → ZMod (p ^ Nat.log p b),
        (fun (it : Fin (R (Nfn a))) (col : Fin (C (Nfn a))) ↦
          abelianGroupCoord G p (getA4 ((a, (i, (s, mask))), (it.val / b, col.val)))
            ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩) *ᵥ v =
        fun it : Fin (R (Nfn a)) ↦
          abelianGroupCoord G p (getB4 ((a, (i, (s, mask))), it.val / b))
            ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩
  let goodBlkFn (a : α) (i s : ℕ) : Bool :=
    validCand a i s &&
      !@decide (∃ mask < M_max (Nfn a), validMask a i mask = true ∧ memFn a i s mask)
        (Classical.propDecidable _)
  let alg : α → List G := fun a ↦
    (List.range (lenOut a)).filterMap fun j ↦
      let i := ownerBlk (a, j)
      if h : ∃ s < S_max (Nfn a), goodBlkFn a i s = true then
        some ((candVec a i (Nat.find h))[ownerLoc (a, j)]?.getD 1)
      else none
  -- Depth bound `O((log₂ N + 1)^2)` for `S_final`.
  obtain ⟨K_solv, hSolv_dep⟩ :=
    depth_primePowAllSolvableStage_le b R C hR_poly hR_space hC_poly hC_space
  obtain ⟨K_ao, hAo_dep⟩ :=
    depth_rppPairAndOrStage_le (fun N ↦ B N * S_max N) M_max hBS_poly hBS_space hM_poly hM_space
  obtain ⟨K_an, hAn_dep⟩ := depth_rppPairAndNotStage_le (fun N ↦ B N * S_max N) hBS_poly hBS_space
  obtain ⟨K_ob, hOb_dep⟩ :=
    depth_rppOwnerBroadcastStage_le B S_max hB_poly hB_space hS_poly hS_space
  obtain ⟨K_im, hIm_dep⟩ := depth_rppInterleaveMuxStage_le wSlot S_max hS_poly hS_space
  obtain ⟨K_logW, hLogW⟩ := log2_le_const_mul_log (poly_mul hId_poly (poly_const wSlot))
  let K_tot := K_sys + K_solv + K_vmask + K_ao + K_vcand + K_an + K_owner + K_ob + K_pay + K_im +
    K_strip * K_logW ^ 2
  have hS_final_depth : ∀ N, S_final.depthBound N ≤ K_tot * (Nat.log 2 N + 1) ^ 2 := by
    intro N
    have hsq : 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hlin : Nat.log 2 N + 1 ≤ (Nat.log 2 N + 1) ^ 2 := by
      calc Nat.log 2 N + 1 = (Nat.log 2 N + 1) ^ 1 := (pow_one _).symm
        _ ≤ (Nat.log 2 N + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 := hSys_dep N
    have h2 := hSolv_dep N
    have h3 := hVmask_dep N
    have h4 := (hAo_dep N).trans (Nat.mul_le_mul_left K_ao hlin)
    have h5 := hVcand_dep N
    have h6 : K_an ≤ K_an * (Nat.log 2 N + 1) ^ 2 := Nat.le_mul_of_pos_right _ hsq
    have h7 := hOwner_dep N
    have h8 := (hOb_dep N).trans (Nat.mul_le_mul_left K_ob hlin)
    have h9 := hPay_dep N
    have h10 := (hIm_dep N).trans (Nat.mul_le_mul_left K_im hlin)
    have h11 : S_strip.depthBound (N * wSlot) ≤
        (K_strip * K_logW ^ 2) * (Nat.log 2 N + 1) ^ 2 := by
      calc S_strip.depthBound (N * wSlot)
          ≤ K_strip * (Nat.log 2 (N * wSlot) + 1) ^ 2 := hStrip_dep (N * wSlot)
        _ ≤ K_strip * (K_logW * (Nat.log 2 N + 1)) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hLogW N) 2)
        _ = (K_strip * K_logW ^ 2) * (Nat.log 2 N + 1) ^ 2 := by ring
    dsimp only [S_final, S_slots, S_goodJ, S_goodBlk, S_inAny, S_mem, S_solv, S_stripR]
    simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, StageSpec.depthBound_fanout,
      StageSpec.depthBound_reindex, hAn_dep N, K_tot, Nat.add_mul]
    omega
  -- Exact evaluation of `S_final` on every input `a : α`.
  have hFNC : LogSpaceUniformFNC 2 alg encIn (encList (encGroup G)) := by
    refine S_final.toLogSpaceUniformFNC (by
      dsimp only [S_final]; rw [StageSpec.inLen_seq, hSlots_in]) K_tot hS_final_depth fun a ↦ ?_
    set N := Nfn a
    let xIn : ℕ → Bool := fun i ↦ (encIn a).getD i false
    have hM_pos : 0 < M_max N := Nat.pow_pos (Nat.succ_pos N)
    have hS_pos : 0 < S_max N := by dsimp only [S_max]; omega
    have hwSlot_pos : 0 < wSlot := by dsimp only [wSlot]; rw [groupSlotWidth_eq]; omega
    have hsysW_pos_of : ∀ {i s mask : ℕ}, i < B N → s < S_max N → mask < M_max N →
        0 < sysW N ∨ sysW N = 0 := fun _ _ _ ↦ by omega
    -- Step 1: `S_mem` evaluates to `memFn a i s mask`.
    have hmem_eval (i s mask : ℕ) (hi : i < B N) (hs : s < S_max N) (hm : mask < M_max N) :
        S_mem.eval N xIn ((i * S_max N + s) * M_max N + mask) = true ↔ memFn a i s mask := by
      have hbs : i * S_max N + s < B N * S_max N := rpp_pair_lt hi hs
      have hq : (i * S_max N + s) * M_max N + mask < B N * S_max N * M_max N := rpp_pair_lt hbs hm
      dsimp only [S_mem]
      rw [StageSpec.eval_seq _ _ _ N xIn (by
        rw [StageSpec.outLen_fanout, outLen_primePowAllSolvableStage]; dsimp only; omega)]
      have hf : (i * S_max N + s) * M_max N + mask =
          ((i * S_max N + s) * M_max N + mask) * S_solv.outLen N + 0 := by
        rw [outLen_primePowAllSolvableStage]; ring
      conv_lhs => rw [hf]
      rw [StageSpec.eval_fanout (fun t ↦ B t * S_max t * M_max t) _ _ _ N _ hq
        (by rw [outLen_primePowAllSolvableStage]; exact Nat.zero_lt_one),
        inLen_primePowAllSolvableStage]
      have hcongr : S_solv.eval N
          (fun k ↦ S_sys.eval N xIn (((i * S_max N + s) * M_max N + mask) * sysW N + k)) 0 =
          S_solv.eval N (fun k ↦ primePowListBit G R C
            (fun coord col _ isRhs ↦
              if isRhs then getB4 ((a, (i, (s, mask))), coord)
              else getA4 ((a, (i, (s, mask))), (coord, col)))
            (primesLe b) N k) 0 := by
        refine StageSpec.eval_congr S_solv N (fun k hk ↦ ?_) 0
        rw [inLen_primePowAllSolvableStage] at hk
        have hk' : k < sysW N := hk
        have hidx : ((i * S_max N + s) * M_max N + mask) * sysW N + k <
            B N * S_max N * M_max N * sysW N := rpp_pair_lt hq hk'
        rw [hSys_eval a _ hidx]
        dsimp only [sysBitFn]
        simp only [show Nfn a = N from rfl, rpp_mul_add_div hk', rpp_mul_add_mod hk',
          rpp_mul_add_div hm, rpp_mul_add_mod hm, rpp_mul_add_div hs, rpp_mul_add_mod hs]
      rw [hcongr]
      exact eval_primePowAllSolvableStage b R C hR_poly hR_space hC_poly hC_space N _ _ _
        (encodesPrimePowList_of_primePowListBit G R C N
          (fun coord col ↦ getA4 ((a, (i, (s, mask))), (coord, col)))
          (fun coord ↦ getB4 ((a, (i, (s, mask))), coord)) (primesLe b))
    -- Step 2: `S_inAny` evaluates to `∃ mask < M_max N, validMask a i mask ∧ memFn a i s mask`.
    have hinAny_eval (i s : ℕ) (hi : i < B N) (hs : s < S_max N) :
        S_inAny.eval N xIn (i * S_max N + s) = true ↔
          ∃ mask < M_max N, validMask a i mask = true ∧ memFn a i s mask := by
      have hbs : i * S_max N + s < B N * S_max N := rpp_pair_lt hi hs
      dsimp only [S_inAny]
      rw [StageSpec.eval_seq _ _ _ N xIn (by rw [outLen_rppPairAndOrStage]; exact hbs),
        eval_rppPairAndOrStage (fun t ↦ B t * S_max t) M_max hBS_poly hBS_space hM_poly hM_space
          N _ hbs]
      refine exists_congr fun mask ↦ and_congr_right fun hm ↦ ?_
      have hq : (i * S_max N + s) * M_max N + mask < B N * S_max N * M_max N := rpp_pair_lt hbs hm
      have hpar_len : S_mem.outLen N = B N * S_max N * M_max N := by
        dsimp only [S_mem]
        rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_primePowAllSolvableStage]
        simp
      rw [StageSpec.eval_par _ _ _ N xIn (by rw [hpar_len, hVmask_out]; dsimp only; omega),
        StageSpec.eval_par _ _ _ N xIn (by rw [hpar_len, hVmask_out]; dsimp only; omega)]
      simp only [hpar_len, hq, ↓reduceIte, show ¬(B N * S_max N * M_max N +
        ((i * S_max N + s) * M_max N + mask) < B N * S_max N * M_max N) by omega,
        Nat.add_sub_cancel_left]
      rw [hmem_eval i s mask hi hs hm, hVmask_eval a _ hq]
      dsimp only [vmaskBitFn]
      simp only [show Nfn a = N from rfl, rpp_mul_add_div hm, rpp_mul_add_mod hm,
        rpp_mul_add_div hs, and_comm]
    -- Step 3: `S_goodBlk` evaluates to `goodBlkFn a i s`.
    have hgoodBlk_eval (i s : ℕ) (hi : i < B N) (hs : s < S_max N) :
        S_goodBlk.eval N xIn (i * S_max N + s) = goodBlkFn a i s := by
      have hbs : i * S_max N + s < B N * S_max N := rpp_pair_lt hi hs
      dsimp only [S_goodBlk]
      rw [StageSpec.eval_seq _ _ _ N xIn (by rw [outLen_rppPairAndNotStage]; exact hbs),
        eval_rppPairAndNotStage (fun t ↦ B t * S_max t) hBS_poly hBS_space N _ hbs]
      rw [StageSpec.eval_par _ _ _ N xIn (by
          rw [hVcand_out, hInAny_out]; dsimp only; omega),
        StageSpec.eval_par _ _ _ N xIn (by
          rw [hVcand_out, hInAny_out]; dsimp only; omega)]
      simp only [hVcand_out, hbs, ↓reduceIte,
        show ¬(B N * S_max N + (i * S_max N + s) < B N * S_max N) by omega,
        Nat.add_sub_cancel_left]
      rw [hVcand_eval a _ hbs]
      dsimp only [vcandBitFn, goodBlkFn]
      simp only [show Nfn a = N from rfl, rpp_mul_add_div hs, rpp_mul_add_mod hs]
      congr 2
      exact Bool.eq_iff_iff.mpr
        (by rw [hinAny_eval i s hi hs, @decide_eq_true_eq _ (Classical.propDecidable _)])
    -- Step 4: `S_goodJ` evaluates to `j < lenOut a ∧ goodBlkFn a (ownerBlk (a, j)) s`.
    have hgoodJ_eval (j s : ℕ) (hj : j < N) (hs : s < S_max N) :
        S_goodJ.eval N xIn (j * S_max N + s) = true ↔
          j < lenOut a ∧ goodBlkFn a (ownerBlk (a, j)) s = true := by
      dsimp only [S_goodJ]
      rw [StageSpec.eval_seq _ _ _ N xIn (by
          rw [outLen_rppOwnerBroadcastStage]; exact rpp_pair_lt hj hs),
        eval_rppOwnerBroadcastStage B S_max hB_poly hB_space hS_poly hS_space N _ hj hs]
      constructor
      · rintro ⟨i, hi, h1, h2⟩
        have hji : j * B N + i < N * B N := rpp_pair_lt hj hi
        have his : i * S_max N + s < B N * S_max N := rpp_pair_lt hi hs
        rw [StageSpec.eval_par _ _ _ N xIn (by
            rw [hOwner_out, hGoodBlk_out]; dsimp only; omega)] at h1
        rw [StageSpec.eval_par _ _ _ N xIn (by
            rw [hOwner_out, hGoodBlk_out]; dsimp only; omega)] at h2
        simp only [hOwner_out, hji, ↓reduceIte, show ¬(N * B N + (i * S_max N + s) < N * B N) by
          omega, Nat.add_sub_cancel_left] at h1 h2
        rw [hOwner_eval a _ hji] at h1
        dsimp only [ownerBitFn] at h1
        simp only [show Nfn a = N from rfl, rpp_mul_add_div hi, rpp_mul_add_mod hi,
          decide_eq_true_eq] at h1
        rw [hgoodBlk_eval i s hi hs] at h2
        exact ⟨h1.1, h1.2 ▸ h2⟩
      · rintro ⟨hjL, hgb⟩
        have hi : ownerBlk (a, j) < B N := hownerBlk_lt a j hjL
        have hji : j * B N + ownerBlk (a, j) < N * B N := rpp_pair_lt hj hi
        have his : ownerBlk (a, j) * S_max N + s < B N * S_max N := rpp_pair_lt hi hs
        refine ⟨ownerBlk (a, j), hi, ?_, ?_⟩
        · rw [StageSpec.eval_par _ _ _ N xIn (by
            rw [hOwner_out, hGoodBlk_out]; dsimp only; omega)]
          simp only [hOwner_out, hji, ↓reduceIte]
          rw [hOwner_eval a _ hji]
          dsimp only [ownerBitFn]
          simp [show Nfn a = N from rfl, rpp_mul_add_div hi, rpp_mul_add_mod hi, hjL]
        · rw [StageSpec.eval_par _ _ _ N xIn (by
            rw [hOwner_out, hGoodBlk_out]; dsimp only; omega)]
          simp only [hOwner_out, show ¬(N * B N + (ownerBlk (a, j) * S_max N + s) < N * B N) by
            omega, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hgoodBlk_eval _ s hi hs]
          exact hgb
    -- Step 5: `S_slots` produces the slot stream whose strip is `encList (encGroup G) (alg a)`.
    let slotsList : List (Bool × G × List Bool) :=
      (List.range N).map fun j ↦
        if h : j < lenOut a ∧ ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true then
          let g := (candVec a (ownerBlk (a, j)) (Nat.find h.2))[ownerLoc (a, j)]?.getD 1
          (true, g, (List.range (2 * groupCodeWidth G + 1)).map fun t ↦
            (frame (encGroup G g)).getD t false)
        else
          (false, 1, List.replicate (2 * groupCodeWidth G + 1) false)
    let wSlots : List Bool := slotsList.flatMap fun s ↦ s.1 :: s.2.2
    have hwSlots_len : wSlots.length = N * wSlot := by
      dsimp only [wSlots]
      rw [List.length_flatMap]
      have hmap_eq : (List.map (fun s : Bool × G × List Bool ↦ (s.1 :: s.2.2).length)
          slotsList) = List.replicate N wSlot := by
        dsimp only [slotsList]
        rw [List.map_map]
        apply List.ext_getElem (by simp)
        intro j hj1 _
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
          Function.comp_apply]
        split_ifs <;> simp [wSlot, groupSlotWidth_eq]
      rw [hmap_eq, List.sum_replicate, smul_eq_mul]
    have hslots_eval (k : ℕ) (hk : k < N * wSlot) :
        S_slots.eval N xIn k = wSlots.getD k false := by
      let j := k / wSlot
      let bit := k % wSlot
      have hj : j < N := rpp_div_lt_left hk
      have hbit : bit < wSlot := Nat.mod_lt _ hwSlot_pos
      have hk_eq : k = j * wSlot + bit := by
        dsimp only [j, bit]; rw [Nat.mul_comm]; exact (Nat.div_add_mod k wSlot).symm
      -- Evaluate `S_slots.eval N xIn (j * wSlot + bit)`.
      rw [hk_eq]
      dsimp only [S_slots]
      rw [StageSpec.eval_seq _ _ _ N xIn (by
          rw [outLen_rppInterleaveMuxStage]; exact rpp_pair_lt hj hbit),
        eval_rppInterleaveMuxStage wSlot S_max hS_poly hS_space N _ hj hbit]
      have hpar_flag (s : ℕ) (hs : s < S_max N) :
          (S_goodJ.par S_pay (hGoodJ_in.trans hPay_in.symm)).eval N xIn (j * S_max N + s) = true ↔
            j < lenOut a ∧ goodBlkFn a (ownerBlk (a, j)) s = true := by
        have hjs : j * S_max N + s < N * S_max N := rpp_pair_lt hj hs
        rw [StageSpec.eval_par _ _ _ N xIn (by
          rw [hGoodJ_out, hPay_out]; dsimp only; omega)]
        simp only [hGoodJ_out, hjs, ↓reduceIte]
        exact hgoodJ_eval j s hj hs
      have hpar_pay (s : ℕ) (hs : s < S_max N) :
          (S_goodJ.par S_pay (hGoodJ_in.trans hPay_in.symm)).eval N xIn
              (N * S_max N + ((j * S_max N + s) * wSlot + bit)) =
            (groupSlotBits G (decide (j < lenOut a))
              ((candVec a (ownerBlk (a, j)) s)[ownerLoc (a, j)]?.getD 1)).getD bit false := by
        have hjs : j * S_max N + s < N * S_max N := rpp_pair_lt hj hs
        have hjsb : (j * S_max N + s) * wSlot + bit < N * S_max N * wSlot := rpp_pair_lt hjs hbit
        rw [StageSpec.eval_par _ _ _ N xIn (by
          rw [hGoodJ_out, hPay_out]; dsimp only; omega)]
        simp only [hGoodJ_out,
          show ¬(N * S_max N + ((j * S_max N + s) * wSlot + bit) < N * S_max N) by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
        rw [hPay_eval a _ hjsb]
        dsimp only [payBitFn]
        simp only [show Nfn a = N from rfl, rpp_mul_add_div hbit, rpp_mul_add_mod hbit,
          rpp_mul_add_div hs, rpp_mul_add_mod hs]
      -- Compute `wSlots.getD (j * wSlot + bit) false`.
      have hwSlots_get : wSlots.getD (j * wSlot + bit) false =
          let s := slotsList[j]'(by simp [slotsList, hj])
          (s.1 :: s.2.2).getD bit false := by
        have hflat_get : ∀ (L : List (Bool × G × List Bool)) (idx r : ℕ),
            (∀ u ∈ L, (u.1 :: u.2.2).length = wSlot) → (hidx : idx < L.length) → r < wSlot →
            (L.flatMap fun u ↦ u.1 :: u.2.2).getD (idx * wSlot + r) false =
              ((L[idx]'hidx).1 :: (L[idx]'hidx).2.2).getD r false := by
          intro L
          induction L with
          | nil => intro idx _ _ h; simp at h
          | cons u us ih =>
            intro idx r hu hidx hr
            have hu_len : (u.1 :: u.2.2).length = wSlot := hu u List.mem_cons_self
            rw [List.flatMap_cons]
            cases idx with
            | zero =>
              simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero,
                List.getD_eq_getElem?_getD, List.getElem?_append_left (hu_len.symm ▸ hr)]
            | succ idx =>
              have hge : (u.1 :: u.2.2).length ≤ (idx + 1) * wSlot + r := by
                rw [hu_len, Nat.succ_mul]; omega
              simp only [List.getElem_cons_succ, List.getD_eq_getElem?_getD,
                List.getElem?_append_right hge, hu_len,
                show (idx + 1) * wSlot + r - wSlot = idx * wSlot + r by
                  rw [Nat.succ_mul]; omega]
              have hrec := ih idx r (fun v hv ↦ hu v (List.mem_cons_of_mem u hv))
                (by simpa using hidx) hr
              simpa only [List.getD_eq_getElem?_getD] using hrec
        exact hflat_get slotsList j bit (fun u hu ↦ by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
          split_ifs <;> simp [wSlot, groupSlotWidth_eq]) (by simp [slotsList, hj]) hbit
      rw [hwSlots_get]
      have hex_eq :
          (∃ s < S_max N,
            (S_goodJ.par S_pay (hGoodJ_in.trans hPay_in.symm)).eval N xIn
              (j * S_max N + s) = true) ↔
            j < lenOut a ∧ ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true := by
        constructor
        · rintro ⟨s, hs, hval⟩
          obtain ⟨hjL, hgb⟩ := (hpar_flag s hs).mp hval
          exact ⟨hjL, s, hs, hgb⟩
        · rintro ⟨hjL, s, hs, hgb⟩
          exact ⟨s, hs, (hpar_flag s hs).mpr ⟨hjL, hgb⟩⟩
      by_cases hcond : j < lenOut a ∧ ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true
      · have h1 : ∃ s < S_max N,
            (S_goodJ.par S_pay (hGoodJ_in.trans hPay_in.symm)).eval N xIn
              (j * S_max N + s) = true :=
          hex_eq.mpr hcond
        simp only [h1, ↓reduceDIte]
        have hfind : Nat.find h1 = Nat.find hcond.2 := by
          apply le_antisymm
          · exact Nat.find_min' h1 ⟨(Nat.find_spec hcond.2).1,
              (hpar_flag _ (Nat.find_spec hcond.2).1).mpr ⟨hcond.1, (Nat.find_spec hcond.2).2⟩⟩
          · exact Nat.find_min' hcond.2 ⟨(Nat.find_spec h1).1,
              ((hpar_flag _ (Nat.find_spec h1).1).mp (Nat.find_spec h1).2).2⟩
        rw [hpar_pay _ (Nat.find_spec h1).1, hfind, groupSlotBits_getD G _ _ bit hbit]
        simp only [slotsList, List.getElem_map, List.getElem_range, hcond, decide_true]
        cases hbit_eq : bit with
        | zero => simp
        | succ t =>
          have ht : t < 2 * groupCodeWidth G + 1 := by
            rw [hbit_eq] at hbit; simp only [wSlot, groupSlotWidth_eq] at hbit; omega
          simp [List.getD_eq_getElem?_getD, ht]
      · have h1 : ¬ ∃ s < S_max N,
            (S_goodJ.par S_pay (hGoodJ_in.trans hPay_in.symm)).eval N xIn
              (j * S_max N + s) = true :=
          fun h0 ↦ hcond (hex_eq.mp h0)
        simp only [h1, ↓reduceDIte, slotsList, List.getElem_map, List.getElem_range, hcond]
        cases hbit_eq : bit with
        | zero => simp
        | succ t =>
          have ht : t < 2 * groupCodeWidth G + 1 := by
            rw [hbit_eq] at hbit; simp only [wSlot, groupSlotWidth_eq] at hbit; omega
          simp [List.getD_eq_getElem?_getD, ht]
    -- Step 6: `S_final` strips `wSlots` and unframes to `encList (encGroup G) (alg a)`.
    have hfinal_out : S_final.outLen N = 2 * (N * wSlot) + 1 := by
      dsimp only [S_final, S_stripR]
      rw [StageSpec.outLen_seq, StageSpec.outLen_reindex, hStrip_out]
    have hlist_eq :
        (List.ofFn fun j : Fin (S_final.outLen N) ↦ S_final.eval N xIn j.val) =
        List.ofFn fun j : Fin (2 * (N * wSlot) + 1) ↦
          S_strip.eval (N * wSlot) (fun i ↦ wSlots.getD i false) j.val := by
      apply List.ext_getElem (by simp [hfinal_out])
      intro j hj1 hj2
      simp only [List.getElem_ofFn]
      have hj_lt : j < 2 * (N * wSlot) + 1 := by simpa [List.length_ofFn] using hj2
      dsimp only [S_final, S_stripR]
      rw [StageSpec.eval_seq _ _ _ N xIn (by
          rw [StageSpec.outLen_reindex, hStrip_out]; exact hj_lt),
        StageSpec.eval_reindex _ _ _ _ N _ (by rw [hStrip_out]; exact hj_lt)]
      exact StageSpec.eval_congr S_strip (N * wSlot) (fun i hi ↦ by
        rw [hStrip_in] at hi; exact hslots_eval i hi) j
    change unframe (List.ofFn fun j : Fin (S_final.outLen N) ↦ S_final.eval N xIn j.val) =
      encList (encGroup G) (alg a)
    rw [hlist_eq, hStrip_eval (N * wSlot) wSlots hwSlots_len]
    rw [slotStripFn_slots G slotsList (fun s hs ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      split_ifs with hcond
      · refine ⟨by simp, fun _ t ht ↦ by simp [List.getD_eq_getElem?_getD, ht]⟩
      · exact ⟨by simp, fun hf ↦ by cases hf⟩)]
    congr 1
    -- Match `((slotsList.filter Prod.fst).map (fun s ↦ s.2.1))` with `alg a`.
    have hsplit_range : List.range N =
        List.range (lenOut a) ++ (List.range (N - lenOut a)).map (lenOut a + ·) := by
      rw [← List.range_add, show lenOut a + (N - lenOut a) = N by
        have := hlenOut_le a; dsimp only [N, Nfn] at *; omega]
    dsimp only [slotsList, alg]
    rw [hsplit_range, List.map_append, List.filter_append, List.map_append]
    have htail_nil :
        (((List.range (N - lenOut a)).map (lenOut a + ·)).map fun j ↦
          if h : j < lenOut a ∧ ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true then
            let g := (candVec a (ownerBlk (a, j)) (Nat.find h.2))[ownerLoc (a, j)]?.getD 1
            (true, g, (List.range (2 * groupCodeWidth G + 1)).map fun t ↦
              (frame (encGroup G g)).getD t false)
          else (false, 1, List.replicate (2 * groupCodeWidth G + 1) false)).filter
          Prod.fst = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hj
      have hnot : ¬(lenOut a + t < lenOut a ∧
          ∃ s < S_max N, goodBlkFn a (ownerBlk (a, lenOut a + t)) s = true) := by omega
      simp
    rw [htail_nil, List.map_nil, List.append_nil]
    have hfm : ∀ (l : List ℕ), (∀ j ∈ l, j < lenOut a) →
        ((l.map fun j ↦
          if h : j < lenOut a ∧ ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true then
            let g := (candVec a (ownerBlk (a, j)) (Nat.find h.2))[ownerLoc (a, j)]?.getD 1
            (true, g, (List.range (2 * groupCodeWidth G + 1)).map fun t ↦
              (frame (encGroup G g)).getD t false)
          else (false, 1, List.replicate (2 * groupCodeWidth G + 1) false)).filter Prod.fst).map
          (fun s ↦ s.2.1) =
        l.filterMap fun j ↦
          if h : ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true then
            some ((candVec a (ownerBlk (a, j)) (Nat.find h))[ownerLoc (a, j)]?.getD 1)
          else none := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons j ls ih =>
        intro hl
        have hjL : j < lenOut a := hl j List.mem_cons_self
        have hrec := ih fun u hu ↦ hl u (List.mem_cons_of_mem j hu)
        by_cases hex : ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true
        · have hcond : j < lenOut a ∧ ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true :=
            ⟨hjL, hex⟩
          rw [List.map_cons, dite_eq_left_of_eq_true (eq_true hcond), List.filter_cons_of_pos rfl,
            List.map_cons, List.filterMap_cons, dite_eq_left_of_eq_true (eq_true hex)]
          exact congrArg _ hrec
        · have hcond : ¬(j < lenOut a ∧ ∃ s < S_max N, goodBlkFn a (ownerBlk (a, j)) s = true) :=
            fun h ↦ hex h.2
          rw [List.map_cons, dite_eq_right_of_eq_false (eq_false hcond),
            List.filter_cons_of_neg (by simp), List.filterMap_cons,
            dite_eq_right_of_eq_false (eq_false hex)]
          exact hrec
    exact hfm (List.range (lenOut a)) fun j hj ↦ List.mem_range.mp hj
  -- Mathematical correctness threshold `N₀` from `abelianBlockFinder_correct`.
  obtain ⟨N₀, hN₀⟩ := abelianBlockFinder_correct G hG hc algS CS hS_spec
  refine ⟨alg, N₀, hFNC, fun a hall ↦ ?_⟩
  exact hN₀ (Nfn a) (lenOut a) (fun i ↦ blkLen (a, i))
    (fun i coord col ↦ blkGen (a, (i, (coord, col))))
    (fun i ↦ blkGenLen (a, i)) (fun j ↦ ownerBlk (a, j)) (fun j ↦ ownerLoc (a, j))
    (hblkLen_le a) (hblkGenLen_le a) (hblkGen_zero a) hall

end BlockFinderEngine

end Papers.arxiv_0909_5313
