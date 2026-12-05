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

public import Papers.arxiv_0909_5313.ZModGadgetsNC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel `NC^1`/`NC^2` Matrix Products over `ZMod q` and `(ZMod p)[t]/(t^D)`

This module implements parallel matrix multiplication over `ZMod q` (`zmodMatMulStage`, `NC^1`),
matrix multiplication over `TruncPoly p D` (`truncPolyMatMulStage`, `NC^1`), and iterated matrix
products over `TruncPoly p D` (`truncPolyMatProdStage`, `NC^2`).
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix

section ParallelMatrixProducts

/-- `NC^1` matrix multiplication `(A, B) ↦ A * B` of `R n × K n` by `K n × C n` matrices over
`ZMod q`. Input layout: `A` (`R * K * B_q` bits) followed by `B` (`K * C * B_q` bits), row-major.
Output layout: `A * B` (`R * C * B_q` bits), row-major. Depth is `O(log (K n) + 1)`. -/
def zmodMatMulStage (q : ℕ) (R K C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤
      (n + 2) ^ d) (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hK_poly : ∃ d, ∀ n, K n ≤
      (n + 2) ^ d) (hK_space : ComputableInSpace K encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤
      (n + 2) ^ d) (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) :
    StageSpec :=
  let B := zmodWidth q
  let inL (n : ℕ) : ℕ := (R n * K n + K n * C n) * B
  let pairsOut (n : ℕ) : ℕ := R n * C n * K n * (2 * B)
  have hIn_poly :=
    poly_mul (poly_add (poly_mul hR_poly hK_poly) (poly_mul hK_poly hC_poly)) (poly_const B)
  have hIn_space := budget_natMul (budget_natAdd (budget_natMul hR_space hK_space)
    (budget_natMul hK_space hC_space)) (budget_const B)
  have hRC_poly := poly_mul hR_poly hC_poly
  have hRC_space := budget_natMul hR_space hC_space
  have hRCK_poly := poly_mul hRC_poly hK_poly
  have hRCK_space := budget_natMul hRC_space hK_space
  have hB_pos : 0 < B := zmodWidth_pos q
  -- Stage 1: wire every `(i, j, k)` to the pair `(A[i, k], B[k, j])`.
  let pairWire : StageSpec := StageSpec.rewireConst inL pairsOut
    (fun p ↦
      let n := p.1
      let idx := p.2
      if R n * C n * K n = 0 then inL n
      else
        let blk := idx / (2 * B)
        let off := idx % (2 * B)
        let ij := blk / K n
        let k := blk % K n
        let i := ij / C n
        let j := ij % C n
        if off < B then (i * K n + k) * B + off
        else (R n * K n + k * C n + j) * B + (off - B))
    (fun n idx hidx ↦ by
      dsimp only
      split_ifs with h0 h1
      · omega
      · have hR_pos : 0 < R n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0
        have hC_pos : 0 < C n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0
        have hK_pos : 0 < K n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0
        set blk := idx / (2 * B)
        set off := idx % (2 * B)
        have hblk : blk < R n * C n * K n := Nat.div_lt_of_lt_mul (by
          dsimp only [pairsOut] at hidx; rwa [Nat.mul_comm])
        have hij : blk / K n < R n * C n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : (blk / K n) / C n < R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hk : blk % K n < K n := Nat.mod_lt _ hK_pos
        have h1' : ((blk / K n) / C n + 1) * K n ≤ R n * K n := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at h1'
        have h2' : ((blk / K n) / C n * K n + blk % K n + 1) * B ≤ R n * K n * B :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2'
        have h3' : R n * K n * B ≤ (R n * K n + K n * C n) * B :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        dsimp only [inL]; omega
      · have hR_pos : 0 < R n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0
        have hC_pos : 0 < C n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0
        have hK_pos : 0 < K n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0
        set blk := idx / (2 * B)
        set off := idx % (2 * B)
        have hoff : off < 2 * B := Nat.mod_lt _ (by omega)
        have hblk : blk < R n * C n * K n := Nat.div_lt_of_lt_mul (by
          dsimp only [pairsOut] at hidx; rwa [Nat.mul_comm])
        have hj : (blk / K n) % C n < C n := Nat.mod_lt _ hC_pos
        have hk : blk % K n < K n := Nat.mod_lt _ hK_pos
        have h1' : (blk % K n + 1) * C n ≤ K n * C n := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at h1'
        have h2' : (R n * K n + blk % K n * C n + (blk / K n) % C n + 1) * B ≤
            (R n * K n + K n * C n) * B := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2'
        dsimp only [inL]; omega)
    hIn_poly (poly_mul hRCK_poly (poly_const (2 * B))) hIn_space
    (budget_natMul hRCK_space (budget_const (2 * B)))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hKp := budget_comp_linear hK_space hn
      have hCp := budget_comp_linear hC_space hn
      have hRK := budget_natMul hRp hKp
      have hRCK := budget_natMul (budget_natMul hRp hCp) hKp
      have hIn := budget_comp_linear hIn_space hn
      have hblk := budget_natDiv hidx (budget_const (2 * B))
      have hoff := budget_natMod hidx (budget_const (2 * B))
      have hij := budget_natDiv hblk hKp
      have hk := budget_natMod hblk hKp
      have hi := budget_natDiv hij hCp
      have hj := budget_natMod hij hCp
      have hA := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hi hKp) hk)
        (budget_const B)) hoff
      have hB := budget_natAdd (budget_natMul (budget_natAdd (budget_natAdd hRK
        (budget_natMul hk hCp)) hj) (budget_const B)) (budget_natSub hoff (budget_const B))
      exact (budget_ite (budget_natIsZero hRCK) hIn
        (budget_ite (budget_natLt hoff (budget_const B)) hA hB)).of_enc_eq fun _ ↦ by
          dsimp only [inL]; simp only [decide_eq_true_eq])
  -- Stage 2: fanout `R * C * K` multiplications.
  let muls : StageSpec := (zmodMulStage q).fanout (fun n ↦ R n * C n * K n) hRCK_poly hRCK_space
  -- Stage 3: fanout `R * C` sums of length `K`.
  let sums : StageSpec :=
    (zmodSumStage q K hK_poly hK_space).fanout (fun n ↦ R n * C n) hRC_poly hRC_space
  (pairWire.seq muls (by
    dsimp only [pairWire, muls]
    rw [StageSpec.inLen_fanout, inLen_zmodMulStage, StageSpec.outLen_rewireConst])).seq
    sums (by
      dsimp only [sums, muls]
      rw [StageSpec.inLen_fanout, inLen_zmodSumStage, StageSpec.outLen_seq,
        StageSpec.outLen_fanout, outLen_zmodMulStage]
      funext _; ring)

/-- Input width of `zmodMatMulStage`. -/
theorem inLen_zmodMatMulStage (q : ℕ) (R K C : ℕ → ℕ)
    (hR_poly hR_space hK_poly hK_space hC_poly hC_space) :
    (zmodMatMulStage q R K C hR_poly hR_space hK_poly hK_space hC_poly hC_space).inLen =
      fun n ↦ (R n * K n + K n * C n) * zmodWidth q := by
  unfold zmodMatMulStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

/-- Output width of `zmodMatMulStage`. -/
theorem outLen_zmodMatMulStage (q : ℕ) (R K C : ℕ → ℕ)
    (hR_poly hR_space hK_poly hK_space hC_poly hC_space) :
    (zmodMatMulStage q R K C hR_poly hR_space hK_poly hK_space hC_poly hC_space).outLen =
      fun n ↦ R n * C n * zmodWidth q := by
  unfold zmodMatMulStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodSumStage]

/-- Depth bound of `zmodMatMulStage`. -/
theorem depthBound_zmodMatMulStage (q : ℕ) (R K C : ℕ → ℕ)
    (hR_poly hR_space hK_poly hK_space hC_poly hC_space) (n : ℕ) :
    (zmodMatMulStage q R K C hR_poly hR_space hK_poly hK_space hC_poly hC_space).depthBound n =
      1 + (zmodMulStage q).depthBound n + (zmodSumStage q K hK_poly hK_space).depthBound n := by
  unfold zmodMatMulStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst,
    StageSpec.depthBound_fanout, StageSpec.depthBound_fanout]

/-- `zmodMatMulStage` computes the exact matrix product `A * B` over `ZMod q`. -/
theorem eval_zmodMatMulStage {q : ℕ} [NeZero q] (R K C : ℕ → ℕ)
    (hR_poly hR_space hK_poly hK_space hC_poly hC_space)
    (n : ℕ) (x : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (K n)) (ZMod q)) (Bmat : Matrix (Fin (K n)) (Fin (C n)) (ZMod q))
    (hA : ∀ (i : Fin (R n)) (k : Fin (K n)) (b : ℕ), b < zmodWidth q →
      x ((i.val * K n + k.val) * zmodWidth q + b) = zmodToBits q (A i k) b)
    (hB : ∀ (k : Fin (K n)) (j : Fin (C n)) (b : ℕ), b < zmodWidth q →
      x ((R n * K n + k.val * C n + j.val) * zmodWidth q + b) = zmodToBits q (Bmat k j) b)
    (i : Fin (R n)) (j : Fin (C n)) {b : ℕ} (hb : b < zmodWidth q) :
    (zmodMatMulStage q R K C hR_poly hR_space hK_poly hK_space hC_poly hC_space).eval n x
      ((i.val * C n + j.val) * zmodWidth q + b) = zmodToBits q ((A * Bmat) i j) b := by
  unfold zmodMatMulStage
  set B := zmodWidth q
  have hB_pos : 0 < B := zmodWidth_pos q
  have hij_lt : i.val * C n + j.val < R n * C n := by
    have h1 : (i.val + 1) * C n ≤ R n * C n := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at h1; omega
  have hout_lt : (i.val * C n + j.val) * B + b < R n * C n * B := by
    have h1 : (i.val * C n + j.val + 1) * B ≤ R n * C n * B := Nat.mul_le_mul_right _ hij_lt
    rw [Nat.succ_mul] at h1; omega
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_zmodSumStage]; exact hout_lt)]
  have hfan_out : (i.val * C n + j.val) * B + b =
      (i.val * C n + j.val) * (zmodSumStage q K hK_poly hK_space).outLen n + b := by
    rw [outLen_zmodSumStage]
  rw [hfan_out, StageSpec.eval_fanout (fun m ↦ R m * C m) _ _ _ n _ hij_lt
    (by rw [outLen_zmodSumStage]; exact hb)]
  rw [eval_zmodSumStage K hK_poly hK_space n _ (fun k ↦ A i k * Bmat k j) (fun k r hr ↦ ?_) hb]
  · rfl
  · have hblk_lt : (i.val * C n + j.val) * K n + k.val < R n * C n * K n := by
      have h1 : (i.val * C n + j.val + 1) * K n ≤ R n * C n * K n := Nat.mul_le_mul_right _ hij_lt
      rw [Nat.succ_mul] at h1; omega
    have hmul_out : ((i.val * C n + j.val) * K n + k.val) * B + r < R n * C n * K n * B := by
      have h1 : ((i.val * C n + j.val) * K n + k.val + 1) * B ≤ R n * C n * K n * B :=
        Nat.mul_le_mul_right _ hblk_lt
      rw [Nat.succ_mul] at h1; omega
    have hidx_eq : (i.val * C n + j.val) * (zmodSumStage q K hK_poly hK_space).inLen n +
        (k.val * B + r) =
          ((i.val * C n + j.val) * K n + k.val) * (zmodMulStage q).outLen n + r := by
      rw [inLen_zmodSumStage, outLen_zmodMulStage]; ring
    rw [hidx_eq, StageSpec.eval_seq _ _ _ n x
        (by rw [StageSpec.outLen_fanout, outLen_zmodMulStage]; exact hmul_out),
      StageSpec.eval_fanout (fun m ↦ R m * C m * K m) _ _ _ n _ hblk_lt
        (by rw [outLen_zmodMulStage]; exact hr)]
    refine eval_zmodMulStage n _ (A i k) (Bmat k j) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hr
    · have hne0 : R n * C n * K n ≠ 0 := by omega
      rw [inLen_zmodMulStage]
      have hpos_idx : ((i.val * C n + j.val) * K n + k.val) * (2 * B) + t <
          R n * C n * K n * (2 * B) := by
        have h1 : ((i.val * C n + j.val) * K n + k.val + 1) * (2 * B) ≤
            R n * C n * K n * (2 * B) := Nat.mul_le_mul_right _ hblk_lt
        rw [Nat.succ_mul] at h1; omega
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hpos_idx]
      have hdiv : (((i.val * C n + j.val) * K n + k.val) * (2 * B) + t) / (2 * B) =
          (i.val * C n + j.val) * K n + k.val := by
        rw [show ((i.val * C n + j.val) * K n + k.val) * (2 * B) + t =
            t + (2 * B) * ((i.val * C n + j.val) * K n + k.val) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (((i.val * C n + j.val) * K n + k.val) * (2 * B) + t) % (2 * B) = t := by
        rw [show ((i.val * C n + j.val) * K n + k.val) * (2 * B) + t =
            t + (2 * B) * ((i.val * C n + j.val) * K n + k.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdivK : ((i.val * C n + j.val) * K n + k.val) / K n = i.val * C n + j.val := by
        rw [show (i.val * C n + j.val) * K n + k.val = k.val + K n * (i.val * C n + j.val) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.isLt, Nat.zero_add]
      have hmodK : ((i.val * C n + j.val) * K n + k.val) % K n = k.val := by
        rw [show (i.val * C n + j.val) * K n + k.val = k.val + K n * (i.val * C n + j.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
      have hdivC : (i.val * C n + j.val) / C n = i.val := by
        rw [show i.val * C n + j.val = j.val + C n * i.val by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hsrc_lt : (i.val * K n + k.val) * B + t < (R n * K n + K n * C n) * B := by
        have h1 : (i.val + 1) * K n ≤ R n * K n := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.succ_mul] at h1
        have h2 : (i.val * K n + k.val + 1) * B ≤ (R n * K n + K n * C n) * B :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2; omega
      dsimp only [B] at hdiv hmod ht hsrc_lt ⊢
      simp only [hne0, ↓reduceIte, hdiv, hmod, hdivK, hmodK, hdivC, ht, hsrc_lt]
      exact hA i k t ht
    · have hne0 : R n * C n * K n ≠ 0 := by omega
      rw [inLen_zmodMulStage]
      have hpos_idx : ((i.val * C n + j.val) * K n + k.val) * (2 * B) + (B + t) <
          R n * C n * K n * (2 * B) := by
        have h1 : ((i.val * C n + j.val) * K n + k.val + 1) * (2 * B) ≤
            R n * C n * K n * (2 * B) := Nat.mul_le_mul_right _ hblk_lt
        rw [Nat.succ_mul] at h1; omega
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hpos_idx]
      have hdiv : (((i.val * C n + j.val) * K n + k.val) * (2 * B) + (B + t)) / (2 * B) =
          (i.val * C n + j.val) * K n + k.val := by
        rw [show ((i.val * C n + j.val) * K n + k.val) * (2 * B) + (B + t) =
            (B + t) + (2 * B) * ((i.val * C n + j.val) * K n + k.val) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (((i.val * C n + j.val) * K n + k.val) * (2 * B) + (B + t)) % (2 * B) =
          B + t := by
        rw [show ((i.val * C n + j.val) * K n + k.val) * (2 * B) + (B + t) =
            (B + t) + (2 * B) * ((i.val * C n + j.val) * K n + k.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdivK : ((i.val * C n + j.val) * K n + k.val) / K n = i.val * C n + j.val := by
        rw [show (i.val * C n + j.val) * K n + k.val = k.val + K n * (i.val * C n + j.val) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.isLt, Nat.zero_add]
      have hmodK : ((i.val * C n + j.val) * K n + k.val) % K n = k.val := by
        rw [show (i.val * C n + j.val) * K n + k.val = k.val + K n * (i.val * C n + j.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
      have hmodC : (i.val * C n + j.val) % C n = j.val := by
        rw [show i.val * C n + j.val = j.val + C n * i.val by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hsrc_lt : (R n * K n + k.val * C n + j.val) * B + t < (R n * K n + K n * C n) * B := by
        have h1 : (k.val + 1) * C n ≤ K n * C n := Nat.mul_le_mul_right _ k.isLt
        rw [Nat.succ_mul] at h1
        have h2 : (R n * K n + k.val * C n + j.val + 1) * B ≤ (R n * K n + K n * C n) * B :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2; omega
      have hnot_lt : ¬(B + t < B) := by omega
      dsimp only [B] at hdiv hmod hnot_lt hsrc_lt ⊢
      simp only [hne0, ↓reduceIte, hdiv, hmod, hdivK, hmodK, hmodC,
        hnot_lt, Nat.add_sub_cancel_left, hsrc_lt]
      exact hB k j t ht

/-- `NC^1` matrix multiplication of two `N n × N n` matrices over `TruncPoly p (D n)`.
Layout of a single `N × N` matrix over `TruncPoly p D`: `((i * N + j) * D + d) * B_p + b`.
Depth is `O(log (N n * D n) + 1)`. -/
def truncPolyMatMulStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤
      (n + 2) ^ d) (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length)
    (hD_poly : ∃ d, ∀ n, D n ≤
      (n + 2) ^ d) (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length) :
    StageSpec :=
  let B := zmodWidth p
  let matBits (n : ℕ) : ℕ := N n * N n * D n * B
  let inL (n : ℕ) : ℕ := 2 * matBits n
  let outEntries (n : ℕ) : ℕ := N n * N n * D n
  let innerLen (n : ℕ) : ℕ := N n * D n
  have hNN_poly := poly_mul hN_poly hN_poly
  have hNN_space := budget_natMul hN_space hN_space
  have hNND_poly := poly_mul hNN_poly hD_poly
  have hNND_space := budget_natMul hNN_space hD_space
  have hND_poly := poly_mul hN_poly hD_poly
  have hND_space := budget_natMul hN_space hD_space
  have hTot_poly := poly_mul hNND_poly hND_poly
  have hTot_space := budget_natMul hNND_space hND_space
  have hIn_poly := poly_mul (poly_const 2) (poly_mul hNND_poly (poly_const B))
  have hIn_space := budget_natMul (budget_const 2) (budget_natMul hNND_space (budget_const B))
  have hB_pos : 0 < B := zmodWidth_pos p
  -- Stage 1: wire every `((i, j, d), (r, a))` to `(A[i, r]_a, B[r, j]_{d - a})` if `a ≤ d`,
  -- else `(0, 0)` (constant `false` wire `inL n`).
  let pairWire : StageSpec :=
    StageSpec.rewireConst inL (fun n ↦ outEntries n * innerLen n * (2 * B))
    (fun q ↦
      let n := q.1
      let idx := q.2
      if outEntries n * innerLen n = 0 then inL n
      else
        let blk := idx / (2 * B)
        let off := idx % (2 * B)
        let ijd := blk / innerLen n
        let ra := blk % innerLen n
        let ij := ijd / D n
        let d := ijd % D n
        let i := ij / N n
        let j := ij % N n
        let r := ra / D n
        let a := ra % D n
        if a ≤ d then
          if off < B then ((i * N n + r) * D n + a) * B + off
          else matBits n + ((r * N n + j) * D n + (d - a)) * B + (off - B)
        else inL n)
    (fun n idx hidx ↦ by
      dsimp only
      split_ifs with h0 h1 h2
      · omega
      · have hN_pos : 0 < N n := Nat.pos_of_ne_zero fun h ↦ by simp [outEntries, h] at h0
        have hD_pos : 0 < D n := Nat.pos_of_ne_zero fun h ↦ by simp [outEntries, h] at h0
        set blk := idx / (2 * B)
        set off := idx % (2 * B)
        have hblk : blk < outEntries n * innerLen n :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hijd : blk / innerLen n < outEntries n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hij : (blk / innerLen n) / D n < N n * N n :=
          Nat.div_lt_of_lt_mul (by dsimp only [outEntries] at hijd; rwa [Nat.mul_comm])
        have hi : ((blk / innerLen n) / D n) / N n < N n :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hra : blk % innerLen n < N n * D n := Nat.mod_lt _ (Nat.mul_pos hN_pos hD_pos)
        have hr : (blk % innerLen n) / D n < N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have ha : (blk % innerLen n) % D n < D n := Nat.mod_lt _ hD_pos
        have h1' : (((blk / innerLen n) / D n) / N n + 1) * N n ≤ N n * N n :=
          Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at h1'
        have h2' : ((((blk / innerLen n) / D n) / N n * N n + (blk % innerLen n) / D n) + 1) * D n ≤
            N n * N n * D n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2'
        have h3' : (((((blk / innerLen n) / D n) / N n * N n + (blk % innerLen n) / D n) * D n +
            (blk % innerLen n) % D n) + 1) * B ≤ matBits n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h3'
        dsimp only [inL]; omega
      · have hN_pos : 0 < N n := Nat.pos_of_ne_zero fun h ↦ by simp [outEntries, h] at h0
        have hD_pos : 0 < D n := Nat.pos_of_ne_zero fun h ↦ by simp [outEntries, h] at h0
        set blk := idx / (2 * B)
        set off := idx % (2 * B)
        have hoff : off < 2 * B := Nat.mod_lt _ (by omega)
        have hblk : blk < outEntries n * innerLen n :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hijd : blk / innerLen n < outEntries n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hd : (blk / innerLen n) % D n < D n := Nat.mod_lt _ hD_pos
        have hj : ((blk / innerLen n) / D n) % N n < N n := Nat.mod_lt _ hN_pos
        have hra : blk % innerLen n < N n * D n := Nat.mod_lt _ (Nat.mul_pos hN_pos hD_pos)
        have hr : (blk % innerLen n) / D n < N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have h1' : ((blk % innerLen n) / D n + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ hr
        rw [Nat.succ_mul] at h1'
        have h2' : (((blk % innerLen n) / D n * N n + ((blk / innerLen n) / D n) % N n) + 1) * D n ≤
            N n * N n * D n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2'
        have h3' : (((((blk % innerLen n) / D n * N n + ((blk / innerLen n) / D n) % N n) * D n +
            ((blk / innerLen n) % D n - (blk % innerLen n) % D n)) + 1) * B) ≤ matBits n :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h3'
        dsimp only [inL]; omega
      · omega)
    hIn_poly (poly_mul hTot_poly (poly_const (2 * B))) hIn_space
    (budget_natMul hTot_space (budget_const (2 * B)))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hDp := budget_comp_linear hD_space hn
      have hNND := budget_comp_linear hNND_space hn
      have hND := budget_comp_linear hND_space hn
      have hTot := budget_comp_linear hTot_space hn
      have hMat := budget_natMul hNND (budget_const B)
      have hIn := budget_comp_linear hIn_space hn
      have hblk := budget_natDiv hidx (budget_const (2 * B))
      have hoff := budget_natMod hidx (budget_const (2 * B))
      have hijd := budget_natDiv hblk hND
      have hra := budget_natMod hblk hND
      have hij := budget_natDiv hijd hDp
      have hd := budget_natMod hijd hDp
      have hi := budget_natDiv hij hNp
      have hj := budget_natMod hij hNp
      have hr := budget_natDiv hra hDp
      have ha := budget_natMod hra hDp
      have hA := budget_natAdd (budget_natMul (budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hi hNp) hr) hDp) ha) (budget_const B)) hoff
      have hB := budget_natAdd (budget_natAdd hMat (budget_natMul (budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hr hNp) hj) hDp) (budget_natSub hd ha))
        (budget_const B))) (budget_natSub hoff (budget_const B))
      exact (budget_ite (budget_natIsZero hTot) hIn
        (budget_ite (budget_natLe ha hd)
          (budget_ite (budget_natLt hoff (budget_const B)) hA hB) hIn)).of_enc_eq fun _ ↦ by
            dsimp only [outEntries, innerLen, matBits, inL]; simp only [decide_eq_true_eq])
  let muls : StageSpec := (zmodMulStage p).fanout (fun n ↦ outEntries n * innerLen n)
    hTot_poly hTot_space
  let sums : StageSpec := (zmodSumStage p innerLen hND_poly hND_space).fanout outEntries
    hNND_poly hNND_space
  (pairWire.seq muls (by
    dsimp only [pairWire, muls]
    rw [StageSpec.inLen_fanout, inLen_zmodMulStage, StageSpec.outLen_rewireConst])).seq
    sums (by
      dsimp only [sums, muls]
      rw [StageSpec.inLen_fanout, inLen_zmodSumStage, StageSpec.outLen_seq,
        StageSpec.outLen_fanout, outLen_zmodMulStage]
      funext _; ring)

/-- Input width of `truncPolyMatMulStage`. -/
theorem inLen_truncPolyMatMulStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space).inLen =
      fun n ↦ 2 * (N n * N n * D n * zmodWidth p) := by
  unfold truncPolyMatMulStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

/-- Output width of `truncPolyMatMulStage`. -/
theorem outLen_truncPolyMatMulStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) :
    (truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space).outLen =
      fun n ↦ N n * N n * D n * zmodWidth p := by
  unfold truncPolyMatMulStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodSumStage]

/-- Depth bound of `truncPolyMatMulStage`. -/
theorem depthBound_truncPolyMatMulStage (p : ℕ) (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space) (n : ℕ) :
    (truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space).depthBound n =
      1 + (zmodMulStage p).depthBound n +
        (zmodSumStage p (fun m ↦ N m * D m) (poly_mul hN_poly hD_poly)
          (budget_natMul hN_space hD_space)).depthBound n := by
  unfold truncPolyMatMulStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst,
    StageSpec.depthBound_fanout, StageSpec.depthBound_fanout]

/-- `truncPolyMatMulStage` computes the exact matrix product `A * B` over `TruncPoly p (D n)`. -/
theorem eval_truncPolyMatMulStage {p : ℕ} [NeZero p] (N D : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space)
    (n : ℕ) (x : ℕ → Bool)
    (A Bmat : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)))
    (hA : ∀ (i j : Fin (N n)) (d : Fin (D n)) (b : ℕ), b < zmodWidth p →
      x (((i.val * N n + j.val) * D n + d.val) * zmodWidth p + b) =
        zmodToBits p ((A i j).coeff d) b)
    (hB : ∀ (i j : Fin (N n)) (d : Fin (D n)) (b : ℕ), b < zmodWidth p →
      x (N n * N n * D n * zmodWidth p + ((i.val * N n + j.val) * D n + d.val) * zmodWidth p + b) =
        zmodToBits p ((Bmat i j).coeff d) b)
    (i j : Fin (N n)) (d : Fin (D n)) {b : ℕ} (hb : b < zmodWidth p) :
    (truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space).eval n x
      (((i.val * N n + j.val) * D n + d.val) * zmodWidth p + b) =
        zmodToBits p (((A * Bmat) i j).coeff d) b := by
  unfold truncPolyMatMulStage
  set B := zmodWidth p
  have hB_pos : 0 < B := zmodWidth_pos p
  have hij_lt : i.val * N n + j.val < N n * N n := by
    have h1 : (i.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at h1; omega
  have hijd_lt : (i.val * N n + j.val) * D n + d.val < N n * N n * D n := by
    have h1 : (i.val * N n + j.val + 1) * D n ≤ N n * N n * D n := Nat.mul_le_mul_right _ hij_lt
    rw [Nat.succ_mul] at h1; omega
  have hout_lt : ((i.val * N n + j.val) * D n + d.val) * B + b < N n * N n * D n * B := by
    have h1 : ((i.val * N n + j.val) * D n + d.val + 1) * B ≤ N n * N n * D n * B :=
      Nat.mul_le_mul_right _ hijd_lt
    rw [Nat.succ_mul] at h1; omega
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_zmodSumStage]; exact hout_lt)]
  have hfan_out : ((i.val * N n + j.val) * D n + d.val) * B + b =
      ((i.val * N n + j.val) * D n + d.val) *
        (zmodSumStage p (fun m ↦ N m * D m) (poly_mul hN_poly hD_poly)
          (budget_natMul hN_space hD_space)).outLen n + b := by
    rw [outLen_zmodSumStage]
  rw [hfan_out, StageSpec.eval_fanout (fun m ↦ N m * N m * D m) _ _ _ n _ hijd_lt
    (by rw [outLen_zmodSumStage]; exact hb)]
  let e : Fin (N n) × Fin (D n) ≃ Fin (N n * D n) :=
    { toFun := fun p ↦ ⟨p.1.val * D n + p.2.val, by
        have h1 : (p.1.val + 1) * D n ≤ N n * D n := Nat.mul_le_mul_right _ p.1.isLt
        rw [Nat.succ_mul] at h1; omega⟩
      invFun := fun ra ↦ (⟨ra.val / D n,
        Nat.div_lt_of_lt_mul (Nat.mul_comm (N n) (D n) ▸ ra.isLt)⟩,
        ⟨ra.val % D n, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨r, a⟩ ↦ by
        ext <;> dsimp only
        · rw [show r.val * D n + a.val = a.val + D n * r.val by ring,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt a.isLt, Nat.zero_add]
        · rw [show r.val * D n + a.val = a.val + D n * r.val by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
      right_inv := fun ra ↦ by
        ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod ra.val (D n) }
  let termPair (p' : Fin (N n) × Fin (D n)) : ZMod p :=
    if h : p'.2.val ≤ d.val then
      (A i p'.1).coeff p'.2 * (Bmat p'.1 j).coeff ⟨d.val - p'.2.val, by omega⟩
    else 0
  let term (ra : Fin (N n * D n)) : ZMod p := termPair (e.symm ra)
  rw [eval_zmodSumStage (fun m ↦ N m * D m) _ _ n _ term (fun ra s hs ↦ ?_) hb]
  · congr 1
    -- Show `∑ ra : Fin (N n * D n), term ra = ((A * Bmat) i j).coeff d`.
    rw [Matrix.mul_apply]
    have hsum_coeff : ∀ (s : Finset (Fin (N n))) (g : Fin (N n) → TruncPoly p (D n)),
        (∑ r ∈ s, g r).coeff d = ∑ r ∈ s, (g r).coeff d := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [TruncPoly.coeff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TruncPoly.coeff_add, ih]
    rw [hsum_coeff]
    simp_rw [TruncPoly.coeff_mul]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hterm_eq : ∀ a : Fin (D n), term (e (r, a)) =
        if h : a.val ≤ d.val then (A i r).coeff a * (Bmat r j).coeff ⟨d.val - a.val, by omega⟩
        else 0 := fun a ↦ congrArg termPair (e.symm_apply_apply (r, a))
    simp_rw [hterm_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (D n) ↦ a.val ≤ d.val)]
    have hnot : ∑ a ∈ Finset.univ.filter (fun a : Fin (D n) ↦ ¬a.val ≤ d.val),
        (if h : a.val ≤ d.val then (A i r).coeff a * (Bmat r j).coeff ⟨d.val - a.val, by omega⟩
          else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
    rw [hnot, add_zero]
    refine Finset.sum_bij (fun (a : Fin (D n)) ha ↦ (⟨a.val, by
        have := (Finset.mem_filter.mp ha).2; omega⟩ : Fin (d.val + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := d.val + 1)) h))
      (fun a _ ↦ ⟨⟨a.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp a.isLt⟩, Fin.ext rfl⟩)
      fun a ha ↦ ?_
    have hle : a.val ≤ d.val := (Finset.mem_filter.mp ha).2
    simp only [hle, ↓reduceDIte, Fin.eta]
  · set ijd := (i.val * N n + j.val) * D n + d.val
    set blk := ijd * (N n * D n) + ra.val
    have hblk_lt : blk < N n * N n * D n * (N n * D n) := by
      have h1 : (ijd + 1) * (N n * D n) ≤ N n * N n * D n * (N n * D n) :=
        Nat.mul_le_mul_right _ hijd_lt
      rw [Nat.succ_mul] at h1; omega
    have hmul_out : blk * B + s < N n * N n * D n * (N n * D n) * B := by
      have h1 : (blk + 1) * B ≤ N n * N n * D n * (N n * D n) * B := Nat.mul_le_mul_right _ hblk_lt
      rw [Nat.succ_mul] at h1; omega
    have hidx_eq : ijd * (zmodSumStage p (fun m ↦ N m * D m) (poly_mul hN_poly hD_poly)
        (budget_natMul hN_space hD_space)).inLen n + (ra.val * B + s) =
        blk * (zmodMulStage p).outLen n + s := by
      rw [inLen_zmodSumStage, outLen_zmodMulStage]; ring
    rw [hidx_eq, StageSpec.eval_seq _ _ _ n x
        (by rw [StageSpec.outLen_fanout, outLen_zmodMulStage]; exact hmul_out),
      StageSpec.eval_fanout (fun m ↦ N m * N m * D m * (N m * D m)) _ _ _ n _ hblk_lt
        (by rw [outLen_zmodMulStage]; exact hs)]
    set r : Fin (N n) := ⟨ra.val / D n, Nat.div_lt_of_lt_mul (Nat.mul_comm (N n) (D n) ▸ ra.isLt)⟩
    set a : Fin (D n) := ⟨ra.val % D n, Nat.mod_lt _ (by omega)⟩
    have hne0 : N n * N n * D n * (N n * D n) ≠ 0 := by omega
    have hdiv_blk (off : ℕ) (hoff : off < 2 * B) : (blk * (2 * B) + off) / (2 * B) = blk := by
      rw [show blk * (2 * B) + off = off + (2 * B) * blk by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hoff, Nat.zero_add]
    have hmod_blk (off : ℕ) (hoff : off < 2 * B) : (blk * (2 * B) + off) % (2 * B) = off := by
      rw [show blk * (2 * B) + off = off + (2 * B) * blk by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
    have hdiv_ND : blk / (N n * D n) = ijd := by
      rw [show blk = ra.val + (N n * D n) * ijd by dsimp only [blk]; ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ra.isLt, Nat.zero_add]
    have hmod_ND : blk % (N n * D n) = ra.val := by
      rw [show blk = ra.val + (N n * D n) * ijd by dsimp only [blk]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ra.isLt]
    have hdiv_D : ijd / D n = i.val * N n + j.val := by
      rw [show ijd = d.val + D n * (i.val * N n + j.val) by dsimp only [ijd]; ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt d.isLt, Nat.zero_add]
    have hmod_D : ijd % D n = d.val := by
      rw [show ijd = d.val + D n * (i.val * N n + j.val) by dsimp only [ijd]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    have hdiv_N : (i.val * N n + j.val) / N n = i.val := by
      rw [show i.val * N n + j.val = j.val + N n * i.val by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod_N : (i.val * N n + j.val) % N n = j.val := by
      rw [show i.val * N n + j.val = j.val + N n * i.val by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    by_cases had : a.val ≤ d.val
    · have hterm : term ra = (A i r).coeff a * (Bmat r j).coeff ⟨d.val - a.val, by omega⟩ := by
        change (if h : a.val ≤ d.val then _ else 0) = _
        split_ifs
        rfl
      rw [hterm]
      refine eval_zmodMulStage n _ ((A i r).coeff a)
        ((Bmat r j).coeff ⟨d.val - a.val, by omega⟩) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hs
      · rw [inLen_zmodMulStage]
        have hpos : blk * (2 * B) + t < N n * N n * D n * (N n * D n) * (2 * B) := by
          have h1 : (blk + 1) * (2 * B) ≤ N n * N n * D n * (N n * D n) * (2 * B) :=
            Nat.mul_le_mul_right _ hblk_lt
          rw [Nat.succ_mul] at h1; omega
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hpos]
        have hsrc_lt : ((i.val * N n + r.val) * D n + a.val) * B + t <
            2 * (N n * N n * D n * B) := by
          have h1 : (i.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ i.isLt
          rw [Nat.succ_mul] at h1
          have h2 : (i.val * N n + r.val + 1) * D n ≤ N n * N n * D n :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2
          have h3 : ((i.val * N n + r.val) * D n + a.val + 1) * B ≤ N n * N n * D n * B :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h3; omega
        have hdb := hdiv_blk t (by omega)
        have hmb := hmod_blk t (by omega)
        have had' : ra.val % D n ≤ d.val := had
        dsimp only [r, a, B] at hdb hmb ht hsrc_lt ⊢
        simp only [hne0, ↓reduceIte, hdb, hmb,
          hdiv_ND, hmod_ND, hdiv_D, hmod_D, hdiv_N, had', ht, hsrc_lt]
        exact hA i r a t ht
      · rw [inLen_zmodMulStage]
        have hpos : blk * (2 * B) + (B + t) < N n * N n * D n * (N n * D n) * (2 * B) := by
          have h1 : (blk + 1) * (2 * B) ≤ N n * N n * D n * (N n * D n) * (2 * B) :=
            Nat.mul_le_mul_right _ hblk_lt
          rw [Nat.succ_mul] at h1; omega
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hpos]
        have hsrc_lt : N n * N n * D n * B + ((r.val * N n + j.val) * D n + (d.val - a.val)) * B +
            t < 2 * (N n * N n * D n * B) := by
          have h1 : (r.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ r.isLt
          rw [Nat.succ_mul] at h1
          have h2 : (r.val * N n + j.val + 1) * D n ≤ N n * N n * D n :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2
          have h3 : ((r.val * N n + j.val) * D n + (d.val - a.val) + 1) * B ≤ N n * N n * D n * B :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h3; omega
        have hdb := hdiv_blk (B + t) (by omega)
        have hmb := hmod_blk (B + t) (by omega)
        have hnot_lt : ¬(B + t < B) := by omega
        have had' : ra.val % D n ≤ d.val := had
        dsimp only [r, a, B] at hdb hmb hnot_lt hsrc_lt ⊢
        simp only [hne0, ↓reduceIte, hdb, hmb,
          hdiv_ND, hmod_ND, hdiv_D, hmod_D, hmod_N, had',
          hnot_lt, Nat.add_sub_cancel_left, hsrc_lt]
        exact hB r j ⟨d.val - a.val, by omega⟩ t ht
    · have hterm : term ra = 0 := by
        change (if h : a.val ≤ d.val then _ else 0) = 0
        split_ifs
        rfl
      rw [hterm, ← zero_mul (0 : ZMod p)]
      refine eval_zmodMulStage n _ 0 0 (fun t ht ↦ ?_) (fun t ht ↦ ?_) hs
      · rw [inLen_zmodMulStage]
        have hpos : blk * (2 * B) + t < N n * N n * D n * (N n * D n) * (2 * B) := by
          have h1 : (blk + 1) * (2 * B) ≤ N n * N n * D n * (N n * D n) * (2 * B) :=
            Nat.mul_le_mul_right _ hblk_lt
          rw [Nat.succ_mul] at h1; omega
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hpos]
        have hdb := hdiv_blk t (by omega)
        have had' : ¬(ra.val % D n ≤ d.val) := had
        have hne1 : ¬(2 * (N n * N n * D n * B) = 2 * (N n * N n * D n * B) + 1) := by omega
        dsimp only [B] at hdb hne1 ⊢
        simp only [hne0, ↓reduceIte, hdb,
          hdiv_ND, hmod_ND, hmod_D, had', lt_self_iff_false, hne1,
          decide_false, zmodToBits_zero]
      · rw [inLen_zmodMulStage]
        have hpos : blk * (2 * B) + (B + t) < N n * N n * D n * (N n * D n) * (2 * B) := by
          have h1 : (blk + 1) * (2 * B) ≤ N n * N n * D n * (N n * D n) * (2 * B) :=
            Nat.mul_le_mul_right _ hblk_lt
          rw [Nat.succ_mul] at h1; omega
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hpos]
        have hdb := hdiv_blk (B + t) (by omega)
        have had' : ¬(ra.val % D n ≤ d.val) := had
        have hne1 : ¬(2 * (N n * N n * D n * B) = 2 * (N n * N n * D n * B) + 1) := by omega
        dsimp only [B] at hdb hne1 ⊢
        simp only [hne0, ↓reduceIte, hdb,
          hdiv_ND, hmod_ND, hmod_D, had', lt_self_iff_false, hne1,
          decide_false, zmodToBits_zero]

/-- `NC^2` iterated product of `L n` matrices of size `N n × N n` over `TruncPoly p (D n)`.
Pads slots `k ≥ L n` with the identity matrix `1` and folds via `StageSpec.treeFold` over
`truncPolyMatMulStage`. Depth is `O(log (L n) * log (N n * D n)) = O((log n + 1)^2)`. -/
def truncPolyMatProdStage (p : ℕ) (N D L : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤
      (n + 2) ^ d) (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length)
    (hD_poly : ∃ d, ∀ n, D n ≤
      (n + 2) ^ d) (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length)
    (hL_poly : ∃ d, ∀ n, L n ≤
      (n + 2) ^ d) (hL_space : ComputableInSpace L encNat encNat fun n ↦ (encNat n).length) :
    StageSpec :=
  let B := zmodWidth p
  let W (n : ℕ) : ℕ := N n * N n * D n * B
  let H (n : ℕ) : ℕ := Nat.clog 2 (max 2 (L n))
  have hW_poly := poly_mul (poly_mul (poly_mul hN_poly hN_poly) hD_poly) (poly_const B)
  have hW_space := budget_natMul (budget_natMul (budget_natMul hN_space hN_space) hD_space)
    (budget_const B)
  have hmax := budget_max2 hL_space
  have hH_pos : ∀ n, 1 ≤ H n := fun n ↦ Nat.clog_pos one_lt_two (by omega : 1 < max 2 (L n))
  have hH_space := budget_clog2 hmax
  have hP_poly := poly_pow2Clog2_max2 hL_poly
  have hP_space := budget_powClog2 hmax
  -- Pad `L n` matrices to `2 ^ H n` matrices with `1 : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p
  -- (D n))`.
  -- Note `(1 : ZMod p).val.testBit b` is `decide (b = 0)` when `1 < p` (and `false` when `p = 1`).
  let pad : StageSpec := StageSpec.rewireConst (fun n ↦ L n * W n) (fun n ↦ 2 ^ H n * W n)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if idx < L n * W n then idx
      else if W n = 0 then L n * W n
      else
        let loc := idx % W n
        let ijd := loc / B
        let b := loc % B
        let ij := ijd / D n
        let d := ijd % D n
        let i := ij / N n
        let j := ij % N n
        if i = j ∧ d = 0 ∧ b = 0 ∧ (1 : ZMod p).val = 1 then L n * W n + 1 else L n * W n)
    (fun n idx _ ↦ by dsimp only; split_ifs <;> omega)
    (poly_mul hL_poly hW_poly) (poly_mul hP_poly hW_poly)
    (budget_natMul hL_space hW_space) (budget_natMul hP_space hW_space)
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hDp := budget_comp_linear hD_space hn
      have hLp := budget_comp_linear hL_space hn
      have hWp := budget_comp_linear hW_space hn
      have hLW := budget_natMul hLp hWp
      have hloc := budget_natMod hidx hWp
      have hijd := budget_natDiv hloc (budget_const B)
      have hb := budget_natMod hloc (budget_const B)
      have hij := budget_natDiv hijd hDp
      have hd := budget_natMod hijd hDp
      have hi := budget_natDiv hij hNp
      have hj := budget_natMod hij hNp
      have hcond := budget_boolAnd' (budget_natEq hi hj)
        (budget_boolAnd' (budget_natIsZero hd)
          (budget_boolAnd' (budget_natIsZero hb) (budget_const (decide ((1 : ZMod p).val = 1)))))
      exact (budget_ite (budget_natLt hidx hLW) hidx
        (budget_ite (budget_natIsZero hWp) hLW
          (budget_ite hcond (budget_natAdd hLW (budget_const 1)) hLW))).of_enc_eq fun _ ↦ by
            dsimp only [W]; simp only [decide_eq_true_eq, Bool.and_eq_true])
  let comb := truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space
  let fold := StageSpec.treeFold W H comb hW_poly hW_space hH_pos hH_space hP_poly hP_space
    (inLen_truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space)
    (outLen_truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space)
  pad.seq fold (by rw [StageSpec.inLen_treeFold, StageSpec.outLen_rewireConst])

/-- Input width of `truncPolyMatProdStage`. -/
theorem inLen_truncPolyMatProdStage (p : ℕ) (N D L : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space hL_poly hL_space) :
    (truncPolyMatProdStage p N D L hN_poly hN_space hD_poly hD_space hL_poly hL_space).inLen =
      fun n ↦ L n * (N n * N n * D n * zmodWidth p) := by
  unfold truncPolyMatProdStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

/-- Output width of `truncPolyMatProdStage`. -/
theorem outLen_truncPolyMatProdStage (p : ℕ) (N D L : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space hL_poly hL_space) :
    (truncPolyMatProdStage p N D L hN_poly hN_space hD_poly hD_space hL_poly hL_space).outLen =
      fun n ↦ N n * N n * D n * zmodWidth p := by
  unfold truncPolyMatProdStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_treeFold]

/-- Depth bound of `truncPolyMatProdStage`. -/
theorem depthBound_truncPolyMatProdStage (p : ℕ) (N D L : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space hL_poly hL_space) (n : ℕ) :
    (truncPolyMatProdStage p N D L hN_poly hN_space hD_poly hD_space hL_poly hL_space).depthBound
      n = 1 + (1 + Nat.clog 2 (max 2 (L n)) *
        ((truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space).depthBound n + 1)) := by
  unfold truncPolyMatProdStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst, StageSpec.depthBound_treeFold]

/-- `truncPolyMatProdStage` computes the exact ordered product `(List.ofFn Ms).prod` over
`TruncPoly p (D n)`. -/
theorem eval_truncPolyMatProdStage {p : ℕ} [Fact p.Prime] (N D L : ℕ → ℕ)
    (hN_poly hN_space hD_poly hD_space hL_poly hL_space)
    (n : ℕ) (x : ℕ → Bool)
    (Ms : Fin (L n) → Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)))
    (hMs : ∀ (k : Fin (L n)) (i j : Fin (N n)) (d : Fin (D n)) (b : ℕ), b < zmodWidth p →
      x (k.val * (N n * N n * D n * zmodWidth p) +
        ((i.val * N n + j.val) * D n + d.val) * zmodWidth p + b) =
        zmodToBits p ((Ms k i j).coeff d) b)
    (i j : Fin (N n)) (d : Fin (D n)) {b : ℕ} (hb : b < zmodWidth p) :
    (truncPolyMatProdStage p N D L hN_poly hN_space hD_poly hD_space hL_poly hL_space).eval n x
      (((i.val * N n + j.val) * D n + d.val) * zmodWidth p + b) =
        zmodToBits p (((List.ofFn Ms).prod i j).coeff d) b := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  unfold truncPolyMatProdStage
  set B := zmodWidth p
  set W := N n * N n * D n * B
  set H := Nat.clog 2 (max 2 (L n))
  have hB_pos : 0 < B := zmodWidth_pos p
  have hij_lt : i.val * N n + j.val < N n * N n := by
    have h1 : (i.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at h1; omega
  have hijd_lt : (i.val * N n + j.val) * D n + d.val < N n * N n * D n := by
    have h1 : (i.val * N n + j.val + 1) * D n ≤ N n * N n * D n := Nat.mul_le_mul_right _ hij_lt
    rw [Nat.succ_mul] at h1; omega
  have hout_lt : ((i.val * N n + j.val) * D n + d.val) * B + b < W := by
    have h1 : ((i.val * N n + j.val) * D n + d.val + 1) * B ≤ W := Nat.mul_le_mul_right _ hijd_lt
    rw [Nat.succ_mul] at h1; omega
  rw [StageSpec.eval_seq _ _ _ n x (by rw [StageSpec.outLen_treeFold]; exact hout_lt)]
  let encMat (M : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n))) (loc : ℕ) : Bool :=
    if hW : W = 0 then false
    else
      let ijd := loc / B
      let b' := loc % B
      if hijd' : ijd < N n * N n * D n then
        let ij := ijd / D n
        let d' : Fin (D n) := ⟨ijd % D n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by
          simp [W, h] at hW)⟩
        let i' : Fin (N n) := ⟨ij / N n, Nat.div_lt_of_lt_mul (by
          have : ij < N n * N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          rwa [Nat.mul_comm])⟩
        let j' : Fin (N n) := ⟨ij % N n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by
          simp [W, h] at hW)⟩
        zmodToBits p ((M i' j').coeff d') b'
      else false
  have hencMat_at (M : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)))
      (i' j' : Fin (N n)) (d' : Fin (D n)) (b' : ℕ) (hb' : b' < B) :
      encMat M (((i'.val * N n + j'.val) * D n + d'.val) * B + b') =
        zmodToBits p ((M i' j').coeff d') b' := by
    have hij' : i'.val * N n + j'.val < N n * N n := by
      have h1 : (i'.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ i'.isLt
      rw [Nat.succ_mul] at h1; omega
    have hijd' : (i'.val * N n + j'.val) * D n + d'.val < N n * N n * D n := by
      have h1 : (i'.val * N n + j'.val + 1) * D n ≤ N n * N n * D n := Nat.mul_le_mul_right _ hij'
      rw [Nat.succ_mul] at h1; omega
    have hWne : W ≠ 0 := by dsimp only [W]; omega
    have hdivB : (((i'.val * N n + j'.val) * D n + d'.val) * B + b') / B =
        (i'.val * N n + j'.val) * D n + d'.val := by
      rw [show ((i'.val * N n + j'.val) * D n + d'.val) * B + b' =
          b' + B * ((i'.val * N n + j'.val) * D n + d'.val) by ring,
        Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_of_lt hb', Nat.zero_add]
    have hmodB : (((i'.val * N n + j'.val) * D n + d'.val) * B + b') % B = b' := by
      rw [show ((i'.val * N n + j'.val) * D n + d'.val) * B + b' =
          b' + B * ((i'.val * N n + j'.val) * D n + d'.val) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
    have hdivD : ((i'.val * N n + j'.val) * D n + d'.val) / D n = i'.val * N n + j'.val := by
      rw [show (i'.val * N n + j'.val) * D n + d'.val =
          d'.val + D n * (i'.val * N n + j'.val) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt d'.isLt, Nat.zero_add]
    have hmodD : ((i'.val * N n + j'.val) * D n + d'.val) % D n = d'.val := by
      rw [show (i'.val * N n + j'.val) * D n + d'.val =
          d'.val + D n * (i'.val * N n + j'.val) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d'.isLt]
    have hdivN : (i'.val * N n + j'.val) / N n = i'.val := by
      rw [show i'.val * N n + j'.val = j'.val + N n * i'.val by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j'.isLt, Nat.zero_add]
    have hmodN : (i'.val * N n + j'.val) % N n = j'.val := by
      rw [show i'.val * N n + j'.val = j'.val + N n * i'.val by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j'.isLt]
    dsimp only [encMat]
    simp only [hWne, ↓reduceDIte, hdivB, hmodB, hijd', hdivD, hmodD, hdivN, hmodN, Fin.eta]
  let comb := truncPolyMatMulStage p N D hN_poly hN_space hD_poly hD_space
  let f : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun y₁ y₂ loc ↦
    comb.eval n (fun t ↦ if t < W then y₁ t else y₂ (t - W)) loc
  rw [StageSpec.eval_treeFold (fun m ↦ N m * N m * D m * B) (fun m ↦ Nat.clog 2 (max 2 (L m))) comb
    _ _ _ _ _ _ _ _ n _ f (fun _ _ _ _ ↦ rfl) hout_lt]
  let extMs : ℕ → Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)) :=
    fun k ↦ if h : k < L n then Ms ⟨k, h⟩ else 1
  rw [treeReduce_eq_foldl (· * ·) (1 : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)))
    mul_assoc one_mul mul_one W H encMat f
    (fun x₁ x₂ M₁ M₂ h1 h2 loc hloc ↦ by
      have hWne : W ≠ 0 := by omega
      have hN_pos : 0 < N n := Nat.pos_of_ne_zero fun h ↦ by simp [W, h] at hWne
      have hD_pos : 0 < D n := Nat.pos_of_ne_zero fun h ↦ by simp [W, h] at hWne
      set ijd := loc / B
      set b' := loc % B
      have hb' : b' < B := Nat.mod_lt _ hB_pos
      have hijd' : ijd < N n * N n * D n := Nat.div_lt_of_lt_mul (by
        dsimp only [W] at hloc; rwa [Nat.mul_comm])
      set ij := ijd / D n
      set d' : Fin (D n) := ⟨ijd % D n, Nat.mod_lt _ hD_pos⟩
      have hij' : ij < N n * N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      set i' : Fin (N n) := ⟨ij / N n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      set j' : Fin (N n) := ⟨ij % N n, Nat.mod_lt _ hN_pos⟩
      have hloc_eq : loc = ((i'.val * N n + j'.val) * D n + d'.val) * B + b' := by
        have h1' : i'.val * N n + j'.val = ij := by
          dsimp only [i', j']; rw [Nat.mul_comm]; exact Nat.div_add_mod ij (N n)
        have h2' : ij * D n + d'.val = ijd := by
          dsimp only [ij, d']; rw [Nat.mul_comm]; exact Nat.div_add_mod ijd (D n)
        have h3' : ijd * B + b' = loc := by
          dsimp only [ijd, b']; rw [Nat.mul_comm]; exact Nat.div_add_mod loc B
        rw [h1', h2', h3']
      rw [hloc_eq, hencMat_at _ i' j' d' b' hb']
      dsimp only [f, comb]
      refine eval_truncPolyMatMulStage N D hN_poly hN_space hD_poly hD_space n _ M₁ M₂
        (fun a c e t ht ↦ ?_) (fun a c e t ht ↦ ?_) i' j' d' hb'
      · have hltW : ((a.val * N n + c.val) * D n + e.val) * B + t < W := by
          have h1' : (a.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ a.isLt
          rw [Nat.succ_mul] at h1'
          have h2' : (a.val * N n + c.val + 1) * D n ≤ N n * N n * D n :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2'
          have h3' : ((a.val * N n + c.val) * D n + e.val + 1) * B ≤ W :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h3'; omega
        change (if ((a.val * N n + c.val) * D n + e.val) * B + t < W then
          x₁ (((a.val * N n + c.val) * D n + e.val) * B + t)
          else x₂ (((a.val * N n + c.val) * D n + e.val) * B + t - W)) = _
        split_ifs
        rw [h1 _ hltW, hencMat_at M₁ a c e t ht]
      · have hltW : ((a.val * N n + c.val) * D n + e.val) * B + t < W := by
          have h1' : (a.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ a.isLt
          rw [Nat.succ_mul] at h1'
          have h2' : (a.val * N n + c.val + 1) * D n ≤ N n * N n * D n :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2'
          have h3' : ((a.val * N n + c.val) * D n + e.val + 1) * B ≤ W :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h3'; omega
        have hsub : W + ((a.val * N n + c.val) * D n + e.val) * B + t - W =
            ((a.val * N n + c.val) * D n + e.val) * B + t := by omega
        change (if W + ((a.val * N n + c.val) * D n + e.val) * B + t < W then _ else _) = _
        split_ifs
        · omega
        · rw [hsub, h2 _ hltW, hencMat_at M₂ a c e t ht])
    extMs _ (fun k hkP loc hloc ↦ by
      have hWne : W ≠ 0 := by omega
      have hidx : k * W + loc < 2 ^ H * W := by
        have h1 : (k + 1) * W ≤ 2 ^ H * W := Nat.mul_le_mul_right _ hkP
        rw [Nat.succ_mul] at h1; omega
      have hN_pos : 0 < N n := Nat.pos_of_ne_zero fun h ↦ by simp [W, h] at hWne
      have hD_pos : 0 < D n := Nat.pos_of_ne_zero fun h ↦ by simp [W, h] at hWne
      set ijd := loc / B
      set b' := loc % B
      have hb' : b' < B := Nat.mod_lt _ hB_pos
      have hijd' : ijd < N n * N n * D n := Nat.div_lt_of_lt_mul (by
        dsimp only [W] at hloc; rwa [Nat.mul_comm])
      set ij := ijd / D n
      set d' : Fin (D n) := ⟨ijd % D n, Nat.mod_lt _ hD_pos⟩
      have hij' : ij < N n * N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      set i' : Fin (N n) := ⟨ij / N n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      set j' : Fin (N n) := ⟨ij % N n, Nat.mod_lt _ hN_pos⟩
      have hloc_eq : loc = ((i'.val * N n + j'.val) * D n + d'.val) * B + b' := by
        have h1 : i'.val * N n + j'.val = ij := by
          dsimp only [i', j']; rw [Nat.mul_comm]; exact Nat.div_add_mod ij (N n)
        have h2 : ij * D n + d'.val = ijd := by
          dsimp only [ij, d']; rw [Nat.mul_comm]; exact Nat.div_add_mod ijd (D n)
        have h3 : ijd * B + b' = loc := by
          dsimp only [ijd, b']; rw [Nat.mul_comm]; exact Nat.div_add_mod loc B
        rw [h1, h2, h3]
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hidx]
      by_cases hk : k < L n
      · have hidxL : k * W + loc < L n * W := by
          have h1 : (k + 1) * W ≤ L n * W := Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at h1; omega
        dsimp only [W, B] at hidxL ⊢
        simp only [hidxL, ↓reduceIte, extMs, hk, ↓reduceDIte]
        rw [hloc_eq, hencMat_at _ i' j' d' b' hb', ← Nat.add_assoc]
        exact hMs ⟨k, hk⟩ i' j' d' b' hb'
      · have hnot : ¬(k * W + loc < L n * W) := by
          have h1 : L n * W ≤ k * W := Nat.mul_le_mul_right _ (by omega)
          omega
        have hmodW : (k * W + loc) % W = loc := by
          rw [show k * W + loc = loc + W * k by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hloc]
        have hdivB' : loc / B = ijd := rfl
        have hmodB' : loc % B = b' := rfl
        have hdivD' : ijd / D n = ij := rfl
        have hmodD' : ijd % D n = d'.val := rfl
        have hdivN' : ij / N n = i'.val := rfl
        have hmodN' : ij % N n = j'.val := rfl
        dsimp only [W, B] at hnot hWne hmodW ⊢
        simp only [hnot, ↓reduceIte, hWne, hmodW, h1val, and_true, extMs, hk, ↓reduceDIte]
        rw [show loc / zmodWidth p = ijd from hdivB', show loc % zmodWidth p = b' from hmodB',
          hdivD', hmodD', hdivN', hmodN', hloc_eq,
          hencMat_at (1 : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n))) i' j' d' b' hb']
        by_cases hcond : i'.val = j'.val ∧ d'.val = 0 ∧ b' = 0
        · rcases hcond with ⟨hij_eq, hd0, hb0⟩
          have hije : i' = j' := Fin.ext hij_eq
          simp only [hij_eq, hd0, hb0, and_self, ↓reduceIte,
            show ¬(L n * (N n * N n * D n * zmodWidth p) + 1 <
              L n * (N n * N n * D n * zmodWidth p)) by omega, decide_true]
          rw [hije, Matrix.one_apply_eq, TruncPoly.coeff_one]
          simp [hd0, zmodToBits_one]
        · simp only [hcond, ↓reduceIte, lt_self_iff_false,
            show ¬(L n * (N n * N n * D n * zmodWidth p) =
              L n * (N n * N n * D n * zmodWidth p) + 1) by omega, decide_false]
          by_cases hije : i' = j'
          · rw [hije, Matrix.one_apply_eq, TruncPoly.coeff_one]
            by_cases hd0 : d'.val = 0
            · have hbne : b' ≠ 0 := fun h ↦ hcond ⟨congrArg Fin.val hije, hd0, h⟩
              simp [hd0, zmodToBits_one, hbne]
            · simp [hd0, zmodToBits_zero]
          · rw [Matrix.one_apply_ne hije, TruncPoly.coeff_zero, zmodToBits_zero])
    H le_rfl 0 (by simp) _ hout_lt]
  rw [hencMat_at _ i j d b hb]
  congr 1
  have hprod_eq : ((List.range (2 ^ H)).map extMs).foldl (· * ·) 1 = (List.ofFn Ms).prod := by
    have hfold_prod : ∀ (l : List (Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n)))),
        l.foldl (· * ·) 1 = l.prod := by
      intro l
      have hgen : ∀ (a : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p (D n))) (l : List _),
          l.foldl (· * ·) a = a * l.prod := by
        intro a l
        induction l generalizing a with
        | nil => simp
        | cons x xs ih => rw [List.foldl_cons, List.prod_cons, ih, mul_assoc]
      simpa using hgen 1 l
    rw [hfold_prod]
    have hLle : L n ≤ 2 ^ H :=
      (le_max_right 2 (L n)).trans (Nat.le_pow_clog one_lt_two (max 2 (L n)))
    have hr : List.range (2 ^ H) =
        List.range (L n) ++ (List.range (2 ^ H - L n)).map (L n + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le hLle]
    rw [hr, List.map_append, List.prod_append]
    have hones : ((List.range (2 ^ H - L n)).map (L n + ·) |>.map extMs).prod = 1 := by
      apply List.prod_eq_one
      intro M hM
      simp only [List.mem_map, List.mem_range] at hM
      rcases hM with ⟨_, ⟨t, -, rfl⟩, rfl⟩
      simp [extMs, show ¬(L n + t < L n) by omega]
    rw [hones, mul_one]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < L n := by simpa using hk1
    simp [extMs, hk]
  simp only [Nat.zero_mul, Nat.zero_add, hprod_eq]

end ParallelMatrixProducts

end Papers.arxiv_0909_5313
