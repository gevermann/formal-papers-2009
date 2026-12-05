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

public import Papers.arxiv_0909_5313.BerkowitzNC2

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel `NC^2` Cayley–Hamilton Matrix Inversion and Mulmuley Rank Test

This module implements `zmodMatInvStage` (Cayley–Hamilton matrix inversion over `ZMod p`) and
`zmodRankGeStage` (Mulmuley unary rank indicators over `ZMod p`) in logspace-uniform `NC^2`,
building on `berkowitzCharpolyStage` from `BerkowitzNC2`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix
open scoped Polynomial

/-! ### Private Rewire Sub-Stages for `zmodMatInvStage` and `zmodRankGeStage` -/

section InvRankSubStages

private def invPowPrepStage (p : ℕ) (N : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let W (n : ℕ) : ℕ := N n * N n * B
  have hNN_poly := poly_mul hN_poly hN_poly
  have hNN_space := budget_natMul hN_space hN_space
  have hW_poly := poly_mul hNN_poly (poly_const B)
  have hW_space := budget_natMul hNN_space (budget_const B)
  StageSpec.rewireConst W (fun n ↦ N n * (N n * (N n * N n * 1 * B)))
    (fun q ↦
      let n := q.1
      let idx := q.2
      if W n = 0 then W n
      else
        let blk := idx / W n
        let loc := idx % W n
        let k := blk / N n
        let step := blk % N n
        let ij := loc / B
        let b := loc % B
        let i := ij / N n
        let j := ij % N n
        if step < N n - 1 - k then loc
        else if i = j ∧ b = 0 ∧ (1 : ZMod p).val = 1 then W n + 1 else W n)
    (fun n idx _ ↦ by
      dsimp only
      by_cases hW0 : W n = 0
      · simp only [hW0, ↓reduceIte]; omega
      · simp only [hW0, ↓reduceIte]
        have hloc : idx % W n < W n := Nat.mod_lt _ (by omega)
        split_ifs <;> omega)
    hW_poly (poly_mul hN_poly (poly_mul hN_poly (poly_mul (poly_mul hNN_poly (poly_const 1))
      (poly_const B))))
    hW_space (budget_natMul hN_space (budget_natMul hN_space (budget_natMul
      (budget_natMul hNN_space (budget_const 1)) (budget_const B))))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hWp := budget_comp_linear hW_space hn
      have hblk := budget_natDiv hidx hWp
      have hloc := budget_natMod hidx hWp
      have hk := budget_natDiv hblk hNp
      have hstep := budget_natMod hblk hNp
      have hij := budget_natDiv hloc (budget_const B)
      have hb := budget_natMod hloc (budget_const B)
      have hi := budget_natDiv hij hNp
      have hj := budget_natMod hij hNp
      have hexp := budget_natSub (budget_natSub hNp (budget_const 1)) hk
      have hId := budget_boolAnd' (budget_natEq hi hj)
        (budget_boolAnd' (budget_natIsZero hb) (budget_const (decide ((1 : ZMod p).val = 1))))
      exact (budget_ite (budget_natIsZero hWp) hWp
        (budget_ite (budget_natLt hstep hexp) hloc
          (budget_ite hId (budget_natAdd hWp (budget_const 1)) hWp))).of_enc_eq fun _ ↦ by
        dsimp only [W]; simp only [decide_eq_true_eq, Bool.and_eq_true])

private theorem inLen_invPowPrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (invPowPrepStage p N hN_poly hN_space).inLen = fun n ↦ N n * N n * zmodWidth p :=
  StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_invPowPrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (invPowPrepStage p N hN_poly hN_space).outLen =
      fun n ↦ N n * (N n * (N n * N n * 1 * zmodWidth p)) :=
  StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_invPowPrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) (n : ℕ) :
    (invPowPrepStage p N hN_poly hN_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def invPickCNStage (p : ℕ) (N : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let bothOut (n : ℕ) : ℕ := (N n + 1) * 1 * B + N n * (N n * N n * 1 * B)
  have hNN_poly := poly_mul hN_poly hN_poly
  have hNN_space := budget_natMul hN_space hN_space
  have hN1_poly := poly_add hN_poly (poly_const 1)
  have hN1_space := budget_natAdd hN_space (budget_const 1)
  have hbothOut_poly := poly_add (poly_mul (poly_mul hN1_poly (poly_const 1)) (poly_const B))
    (poly_mul hN_poly (poly_mul (poly_mul hNN_poly (poly_const 1)) (poly_const B)))
  have hbothOut_space := budget_natAdd
    (budget_natMul (budget_natMul hN1_space (budget_const 1)) (budget_const B))
    (budget_natMul hN_space (budget_natMul (budget_natMul hNN_space (budget_const 1))
      (budget_const B)))
  StageSpec.rewireConst bothOut (fun _ ↦ B)
    (fun q ↦ N q.1 * B + q.2)
    (fun n j hj ↦ by
      dsimp only [bothOut]; rw [Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega)
    hbothOut_poly (poly_const B) hbothOut_space (budget_const B)
    (budget_natAdd
      (budget_natMul (budget_comp_linear hN_space (ComputableInSpace.fst encNat encNat))
        (budget_const B))
      (ComputableInSpace.snd encNat encNat))

private theorem inLen_invPickCNStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (invPickCNStage p N hN_poly hN_space).inLen =
      fun n ↦ (N n + 1) * 1 * zmodWidth p + N n * (N n * N n * 1 * zmodWidth p) :=
  StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_invPickCNStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (invPickCNStage p N hN_poly hN_space).outLen = fun _ ↦ zmodWidth p :=
  StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_invPickCNStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) (n : ℕ) :
    (invPickCNStage p N hN_poly hN_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def invTermPrepStage (p : ℕ) (N : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let W (n : ℕ) : ℕ := N n * N n * B
  let bothOut (n : ℕ) : ℕ := (N n + 1) * 1 * B + N n * (N n * N n * 1 * B)
  have hB_pos : 0 < B := zmodWidth_pos p
  have hNN_poly := poly_mul hN_poly hN_poly
  have hNN_space := budget_natMul hN_space hN_space
  have hW_poly := poly_mul hNN_poly (poly_const B)
  have hW_space := budget_natMul hNN_space (budget_const B)
  have hN1_poly := poly_add hN_poly (poly_const 1)
  have hN1_space := budget_natAdd hN_space (budget_const 1)
  have hNNN_poly := poly_mul hNN_poly hN_poly
  have hNNN_space := budget_natMul hNN_space hN_space
  have hbothOut_poly := poly_add (poly_mul (poly_mul hN1_poly (poly_const 1)) (poly_const B))
    (poly_mul hN_poly (poly_mul (poly_mul hNN_poly (poly_const 1)) (poly_const B)))
  have hbothOut_space := budget_natAdd
    (budget_natMul (budget_natMul hN1_space (budget_const 1)) (budget_const B))
    (budget_natMul hN_space (budget_natMul (budget_natMul hNN_space (budget_const 1))
      (budget_const B)))
  StageSpec.rewireConst bothOut (fun n ↦ N n * N n * N n * (2 * B))
    (fun q ↦
      let n := q.1
      let idx := q.2
      if N n = 0 then bothOut n
      else
        let blk := idx / (2 * B)
        let off := idx % (2 * B)
        let ij := blk / N n
        let k := blk % N n
        if off < B then k * B + off
        else (N n + 1) * B + k * W n + ij * B + (off - B))
    (fun n idx hidx ↦ by
      dsimp only
      by_cases hN0 : N n = 0
      · simp only [hN0, ↓reduceIte]; omega
      · simp only [hN0, ↓reduceIte]
        have hN_pos : 0 < N n := by omega
        set blk := idx / (2 * B)
        set off := idx % (2 * B)
        have hoff : off < 2 * B := Nat.mod_lt _ (by omega)
        have hblk : blk < N n * N n * N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hij : blk / N n < N n * N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hk : blk % N n < N n := Nat.mod_lt _ hN_pos
        split_ifs with h1
        · have h1' : (blk % N n + 1) * B ≤ (N n + 1) * B := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h1'
          dsimp only [bothOut]; rw [Nat.mul_one]; omega
        · have h1' : (blk / N n + 1) * B ≤ W n := Nat.mul_le_mul_right _ hij
          have h2' : (blk % N n + 1) * W n ≤ N n * W n := Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at h1' h2'
          dsimp only [bothOut, W] at h1' h2' ⊢; rw [Nat.mul_one, Nat.mul_one]; omega)
    hbothOut_poly (poly_mul hNNN_poly (poly_const (2 * B)))
    hbothOut_space (budget_natMul hNNN_space (budget_const (2 * B)))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hWp := budget_comp_linear hW_space hn
      have hbp := budget_comp_linear hbothOut_space hn
      have hblk := budget_natDiv hidx (budget_const (2 * B))
      have hoff := budget_natMod hidx (budget_const (2 * B))
      have hij := budget_natDiv hblk hNp
      have hk := budget_natMod hblk hNp
      have hA := budget_natAdd (budget_natMul hk (budget_const B)) hoff
      have hB := budget_natAdd (budget_natAdd (budget_natAdd
        (budget_natMul (budget_natAdd hNp (budget_const 1)) (budget_const B))
        (budget_natMul hk hWp)) (budget_natMul hij (budget_const B)))
        (budget_natSub hoff (budget_const B))
      exact (budget_ite (budget_natIsZero hNp) hbp
        (budget_ite (budget_natLt hoff (budget_const B)) hA hB)).of_enc_eq fun _ ↦ by
        dsimp only [bothOut, W]; simp only [decide_eq_true_eq])

private theorem inLen_invTermPrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (invTermPrepStage p N hN_poly hN_space).inLen =
      fun n ↦ (N n + 1) * 1 * zmodWidth p + N n * (N n * N n * 1 * zmodWidth p) :=
  StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_invTermPrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (invTermPrepStage p N hN_poly hN_space).outLen =
      fun n ↦ N n * N n * N n * (2 * zmodWidth p) :=
  StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_invTermPrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) (n : ℕ) :
    (invTermPrepStage p N hN_poly hN_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def invScalePrepStage (p : ℕ) (N : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let W (n : ℕ) : ℕ := N n * N n * B
  have hB_pos : 0 < B := zmodWidth_pos p
  have hNN_poly := poly_mul hN_poly hN_poly
  have hNN_space := budget_natMul hN_space hN_space
  have hW_poly := poly_mul hNN_poly (poly_const B)
  have hW_space := budget_natMul hNN_space (budget_const B)
  StageSpec.rewireConst (fun n ↦ B + W n) (fun n ↦ N n * N n * (2 * B))
    (fun q ↦
      let idx := q.2
      let ij := idx / (2 * B)
      let off := idx % (2 * B)
      if off < B then off else B + ij * B + (off - B))
    (fun n idx hidx ↦ by
      dsimp only
      set ij := idx / (2 * B)
      set off := idx % (2 * B)
      have hoff : off < 2 * B := Nat.mod_lt _ (by omega)
      have hij : ij < N n * N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      split_ifs with h1
      · omega
      · have h1' : (ij + 1) * B ≤ W n := Nat.mul_le_mul_right _ hij
        rw [Nat.succ_mul] at h1'; omega)
    (poly_add (poly_const B) hW_poly) (poly_mul hNN_poly (poly_const (2 * B)))
    (budget_natAdd (budget_const B) hW_space) (budget_natMul hNN_space (budget_const (2 * B)))
    (by
      have hidx := ComputableInSpace.snd encNat encNat
      have hij := budget_natDiv hidx (budget_const (2 * B))
      have hoff := budget_natMod hidx (budget_const (2 * B))
      have hB := budget_natAdd (budget_natAdd (budget_const B) (budget_natMul hij (budget_const B)))
        (budget_natSub hoff (budget_const B))
      exact (budget_ite (budget_natLt hoff (budget_const B)) hoff hB).of_enc_eq fun _ ↦ by
        simp only [decide_eq_true_eq])

private theorem inLen_invScalePrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (invScalePrepStage p N hN_poly hN_space).inLen =
      fun n ↦ zmodWidth p + N n * N n * zmodWidth p :=
  StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_invScalePrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (invScalePrepStage p N hN_poly hN_space).outLen =
      fun n ↦ N n * N n * (2 * zmodWidth p) :=
  StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_invScalePrepStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) (n : ℕ) :
    (invScalePrepStage p N hN_poly hN_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def rankEmbedStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let N (n : ℕ) : ℕ := R n + C n
  let D (n : ℕ) : ℕ := N n * N n + 1
  have hB_pos : 0 < B := zmodWidth_pos p
  have hRC_poly := poly_mul hR_poly hC_poly
  have hRC_space := budget_natMul hR_space hC_space
  have hN_poly := poly_add hR_poly hC_poly
  have hN_space := budget_natAdd hR_space hC_space
  have hD_poly := poly_add (poly_mul hN_poly hN_poly) (poly_const 1)
  have hD_space := budget_natAdd (budget_natMul hN_space hN_space) (budget_const 1)
  StageSpec.rewireConst (fun n ↦ R n * C n * B) (fun n ↦ N n * N n * D n * B)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if N n = 0 then R n * C n * B
      else
        let ijd := idx / B
        let b := idx % B
        let ij := ijd / D n
        let d := ijd % D n
        let i := ij / N n
        let j := ij % N n
        if d = i then
          if i < R n ∧ R n ≤ j then (i * C n + (j - R n)) * B + b
          else if R n ≤ i ∧ j < R n then (j * C n + (i - R n)) * B + b
          else R n * C n * B
        else R n * C n * B)
    (fun n idx hidx ↦ by
      dsimp only
      by_cases hN0 : N n = 0
      · simp only [hN0, ↓reduceIte]; omega
      · simp only [hN0, ↓reduceIte]
        have hN_pos : 0 < N n := by omega
        have hD_pos : 0 < D n := by dsimp only [D]; omega
        set ijd := idx / B
        set b := idx % B
        have hb : b < B := Nat.mod_lt _ hB_pos
        have hijd : ijd < N n * N n * D n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hij : ijd / D n < N n * N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : (ijd / D n) / N n < N n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : (ijd / D n) % N n < N n := Nat.mod_lt _ hN_pos
        split_ifs with h1 h2 h3
        · have hj' : (ijd / D n) % N n < R n + C n := hj
          have h1' : ((ijd / D n) / N n + 1) * C n ≤ R n * C n := Nat.mul_le_mul_right _ h2.1
          rw [Nat.succ_mul] at h1'
          have h2' : ((ijd / D n) / N n * C n + ((ijd / D n) % N n - R n) + 1) * B ≤
              R n * C n * B := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2'; omega
        · have hi' : (ijd / D n) / N n < R n + C n := hi
          have h1' : ((ijd / D n) % N n + 1) * C n ≤ R n * C n := Nat.mul_le_mul_right _ h3.2
          rw [Nat.succ_mul] at h1'
          have h2' : ((ijd / D n) % N n * C n + ((ijd / D n) / N n - R n) + 1) * B ≤
              R n * C n * B := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2'; omega
        · omega
        · omega)
    (poly_mul hRC_poly (poly_const B))
    (poly_mul (poly_mul (poly_mul hN_poly hN_poly) hD_poly) (poly_const B))
    (budget_natMul hRC_space (budget_const B))
    (budget_natMul (budget_natMul (budget_natMul hN_space hN_space) hD_space) (budget_const B))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hCp := budget_comp_linear hC_space hn
      have hNp := budget_comp_linear hN_space hn
      have hDp := budget_comp_linear hD_space hn
      have hRCB := budget_natMul (budget_natMul hRp hCp) (budget_const B)
      have hijd := budget_natDiv hidx (budget_const B)
      have hb := budget_natMod hidx (budget_const B)
      have hij := budget_natDiv hijd hDp
      have hd := budget_natMod hijd hDp
      have hi := budget_natDiv hij hNp
      have hj := budget_natMod hij hNp
      have hup := budget_boolAnd' (budget_natLt hi hRp) (budget_natLe hRp hj)
      have hlo := budget_boolAnd' (budget_natLe hRp hi) (budget_natLt hj hRp)
      have hU := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hi hCp)
        (budget_natSub hj hRp)) (budget_const B)) hb
      have hL := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hj hCp)
        (budget_natSub hi hRp)) (budget_const B)) hb
      exact (budget_ite (budget_natIsZero hNp) hRCB
        (budget_ite (budget_natEq hd hi)
          (budget_ite hup hU (budget_ite hlo hL hRCB)) hRCB)).of_enc_eq fun _ ↦ by
        dsimp only [N, D]; simp only [decide_eq_true_eq, Bool.and_eq_true])

private theorem inLen_rankEmbedStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (rankEmbedStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ R n * C n * zmodWidth p := StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_rankEmbedStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (rankEmbedStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n + C n) * (R n + C n) * ((R n + C n) * (R n + C n) + 1) * zmodWidth p :=
  StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_rankEmbedStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (rankEmbedStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

private def rankOrPrepStage (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let N (n : ℕ) : ℕ := R n + C n
  have hN_poly := poly_add hR_poly hC_poly
  have hN_space := budget_natAdd hR_space hC_space
  have hN1_poly := poly_add hN_poly (poly_const 1)
  have hN1_space := budget_natAdd hN_space (budget_const 1)
  StageSpec.rewireConst (fun n ↦ N n + 1) (fun n ↦ (N n + 1) * (N n + 1))
    (fun q ↦
      let n := q.1
      let idx := q.2
      let r := idx / (N n + 1)
      let s := idx % (N n + 1)
      if r ≤ s ∧ 2 * s ≤ N n then 2 * s else N n + 1)
    (fun n _ _ ↦ by dsimp only; split_ifs <;> omega)
    hN1_poly (poly_mul hN1_poly hN1_poly) hN1_space (budget_natMul hN1_space hN1_space)
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNp := budget_comp_linear hN_space hn
      have hN1p := budget_natAdd hNp (budget_const 1)
      have hr := budget_natDiv hidx hN1p
      have hs := budget_natMod hidx hN1p
      have h2s := budget_natMul (budget_const 2) hs
      have hcond := budget_boolAnd' (budget_natLe hr hs) (budget_natLe h2s hNp)
      exact (budget_ite hcond h2s hN1p).of_enc_eq fun _ ↦ by
        dsimp only [N]; simp only [decide_eq_true_eq, Bool.and_eq_true])

private theorem inLen_rankOrPrepStage (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (rankOrPrepStage R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ R n + C n + 1 := StageSpec.inLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem outLen_rankOrPrepStage (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (rankOrPrepStage R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n + C n + 1) * (R n + C n + 1) := StageSpec.outLen_rewireConst _ _ _ _ _ _ _ _ _

private theorem depthBound_rankOrPrepStage (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (rankOrPrepStage R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 :=
  StageSpec.depthBound_rewireConst _ _ _ _ _ _ _ _ _ n

end InvRankSubStages

/-! ### `NC^2` Cayley–Hamilton Matrix Inversion (`zmodMatInvStage`) -/

section MatrixInverseNC2

/-- `NC^2` matrix inversion over `ZMod p` for `N n × N n` matrices via Cayley–Hamilton:
computes `-(c_N)⁻¹ • ∑ k : Fin N, c_k • M ^ (N - 1 - k)` where `c = berkowitzVec N M`. -/
def zmodMatInvStage (p : ℕ) (N : ℕ → ℕ)
    (hN_poly : ∃ d, ∀ n, N n ≤ (n + 2) ^ d)
    (hN_space : ComputableInSpace N encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let hNN_poly := poly_mul hN_poly hN_poly
  let hNN_space := budget_natMul hN_space hN_space
  let hNNN_poly := poly_mul hNN_poly hN_poly
  let hNNN_space := budget_natMul hNN_space hN_space
  let berk : StageSpec := berkowitzCharpolyStage p N (fun _ ↦ 1) hN_poly hN_space
    (poly_const 1) (budget_const 1)
  let powPrep := invPowPrepStage p N hN_poly hN_space
  let powProds : StageSpec :=
    (truncPolyMatProdStage p N (fun _ ↦ 1) N hN_poly hN_space (poly_const 1) (budget_const 1)
      hN_poly hN_space).fanout N hN_poly hN_space
  let powStage : StageSpec := powPrep.seq powProds (by
    rw [StageSpec.inLen_fanout, inLen_truncPolyMatProdStage, outLen_invPowPrepStage])
  let both : StageSpec := berk.par powStage (by
    rw [inLen_berkowitzCharpolyStage, StageSpec.inLen_seq, inLen_invPowPrepStage]
    funext _; ring)
  let pickCN := invPickCNStage p N hN_poly hN_space
  let scalarStage : StageSpec :=
    (pickCN.seq (zmodInvStage p) (by rw [inLen_zmodInvStage, outLen_invPickCNStage])).seq
      (zmodNegStage p) (by rw [inLen_zmodNegStage, StageSpec.outLen_seq, outLen_zmodInvStage])
  let termPrep := invTermPrepStage p N hN_poly hN_space
  let termMuls := (zmodMulStage p).fanout (fun n ↦ N n * N n * N n) hNNN_poly hNNN_space
  let termSums := (zmodSumStage p N hN_poly hN_space).fanout (fun n ↦ N n * N n)
    hNN_poly hNN_space
  let sumStage : StageSpec :=
    (termPrep.seq termMuls (by
      rw [StageSpec.inLen_fanout, inLen_zmodMulStage, outLen_invTermPrepStage])).seq
      termSums (by
        rw [StageSpec.inLen_fanout, inLen_zmodSumStage, StageSpec.outLen_seq,
          StageSpec.outLen_fanout, outLen_zmodMulStage]
        funext _; ring)
  let scalAndSum : StageSpec := scalarStage.par sumStage (by
    dsimp only [scalarStage, sumStage, pickCN, termPrep]
    simp only [StageSpec.inLen_seq, inLen_invPickCNStage, inLen_invTermPrepStage])
  let scalePrep := invScalePrepStage p N hN_poly hN_space
  let finalMul := (zmodMulStage p).fanout (fun n ↦ N n * N n) hNN_poly hNN_space
  (both.seq scalAndSum (by
    rw [StageSpec.inLen_par, StageSpec.inLen_seq, StageSpec.inLen_seq, inLen_invPickCNStage,
      StageSpec.outLen_par, outLen_berkowitzCharpolyStage, StageSpec.outLen_seq,
      StageSpec.outLen_fanout, outLen_truncPolyMatProdStage])).seq
    (scalePrep.seq finalMul (by
      rw [StageSpec.inLen_fanout, inLen_zmodMulStage, outLen_invScalePrepStage]))
    (by
      rw [StageSpec.inLen_seq, inLen_invScalePrepStage, StageSpec.outLen_seq,
        StageSpec.outLen_par, StageSpec.outLen_seq, outLen_zmodNegStage, StageSpec.outLen_seq,
        StageSpec.outLen_fanout, outLen_zmodSumStage])

theorem inLen_zmodMatInvStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (zmodMatInvStage p N hN_poly hN_space).inLen = fun n ↦ N n * N n * zmodWidth p := by
  unfold zmodMatInvStage
  simp only [StageSpec.inLen_seq, StageSpec.inLen_par, inLen_berkowitzCharpolyStage]
  funext _; ring

theorem outLen_zmodMatInvStage (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    (zmodMatInvStage p N hN_poly hN_space).outLen = fun n ↦ N n * N n * zmodWidth p := by
  unfold zmodMatInvStage
  simp only [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodMulStage]

theorem depth_zmodMatInvStage_le (p : ℕ) (N : ℕ → ℕ) (hN_poly hN_space) :
    ∃ C : ℕ, ∀ n, (zmodMatInvStage p N hN_poly hN_space).depthBound n ≤
      C * (Nat.log 2 n + 1) ^ 2 := by
  obtain ⟨Cb, hCb⟩ := depth_berkowitzCharpolyStage_le p N (fun _ ↦ 1) hN_poly hN_space
    (poly_const 1) (budget_const 1)
  obtain ⟨Cp, hCp⟩ := depth_truncPolyMatProdStage_le p N (fun _ ↦ 1) N hN_poly hN_space
    (poly_const 1) (budget_const 1) hN_poly hN_space
  obtain ⟨Ci, hCi⟩ := depthBound_zmodInvStage p
  obtain ⟨Cn, hCn⟩ := depthBound_zmodNegStage p
  obtain ⟨Cm, hCm⟩ := depthBound_zmodMulStage p
  obtain ⟨Cs, hCs⟩ := depth_zmodSumStage_le p N hN_poly hN_space
  refine ⟨Cb + Cp + Ci + Cn + 2 * Cm + Cs + 5, fun n ↦ ?_⟩
  unfold zmodMatInvStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, StageSpec.depthBound_fanout,
    depthBound_invPowPrepStage, depthBound_invPickCNStage, depthBound_invTermPrepStage,
    depthBound_invScalePrepStage]
  have h1 := hCb n
  have h2 := hCp n
  have h3 : (zmodInvStage p).depthBound n = Ci := hCi n
  have h4 : (zmodNegStage p).depthBound n = Cn := hCn n
  have h5 : (zmodMulStage p).depthBound n = Cm := hCm n
  have h6 := hCs n
  have hpos : 1 ≤ Nat.log 2 n + 1 := by omega
  have hle_sq : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
  have hpos_sq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
  rw [h3, h4, h5]
  have hm1 : max ((berkowitzCharpolyStage p N (fun _ ↦ 1) hN_poly hN_space
      (poly_const 1) (budget_const 1)).depthBound n)
      (1 + (truncPolyMatProdStage p N (fun _ ↦ 1) N hN_poly hN_space (poly_const 1)
        (budget_const 1) hN_poly hN_space).depthBound n) ≤
      (Cb + Cp) * (Nat.log 2 n + 1) ^ 2 + 1 := by
    apply max_le <;> nlinarith
  have hm2 : max (1 + Ci + Cn)
      (1 + Cm + (zmodSumStage p N hN_poly hN_space).depthBound n) ≤
      (Ci + Cn + Cm + Cs + 1) * (Nat.log 2 n + 1) ^ 2 := by
    apply max_le <;> nlinarith
  nlinarith

/-- `zmodMatInvStage` computes `(M.det)⁻¹ • M.adjugate` whenever `M.det ≠ 0`. -/
theorem eval_zmodMatInvStage {p : ℕ} [Fact p.Prime] (N : ℕ → ℕ) (hN_poly hN_space)
    (n : ℕ) (x : ℕ → Bool) (M : Matrix (Fin (N n)) (Fin (N n)) (ZMod p)) (hdet : M.det ≠ 0)
    (hM : ∀ (i j : Fin (N n)) (b : ℕ), b < zmodWidth p →
      x ((i.val * N n + j.val) * zmodWidth p + b) = zmodToBits p (M i j) b)
    (i j : Fin (N n)) {b : ℕ} (hb : b < zmodWidth p) :
    (zmodMatInvStage p N hN_poly hN_space).eval n x
      ((i.val * N n + j.val) * zmodWidth p + b) =
        zmodToBits p (((M.det)⁻¹ • M.adjugate) i j) b := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hB_pos : 0 < zmodWidth p := zmodWidth_pos p
  have hN_pos : 0 < N n := by have := i.isLt; omega
  have hW_pos : 0 < N n * N n * zmodWidth p := Nat.mul_pos (Nat.mul_pos hN_pos hN_pos) hB_pos
  have hij_lt : i.val * N n + j.val < N n * N n := by
    have h1 : (i.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at h1; omega
  have hout_lt : (i.val * N n + j.val) * zmodWidth p + b < N n * N n * zmodWidth p := by
    have h1 : (i.val * N n + j.val + 1) * zmodWidth p ≤ N n * N n * zmodWidth p :=
      Nat.mul_le_mul_right _ hij_lt
    rw [Nat.succ_mul] at h1; omega
  -- Lift `M` to `TruncPoly p 1` via ring isomorphism `e1 : ZMod p →+* TruncPoly p 1`.
  let e1 : ZMod p →+* TruncPoly p 1 := (TruncPoly.truncHom p 1).comp Polynomial.C
  have he1_coeff (z : ZMod p) : (e1 z).coeff 0 = z := by
    rw [RingHom.comp_apply, TruncPoly.truncHom_coeff]
    exact Polynomial.coeff_C_zero
  let c := berkowitzVec (N n) M
  have hc_trunc (k : Fin (N n + 1)) :
      (berkowitzVec (N n) (M.map e1) k).coeff 0 = c k := by
    rw [berkowitzVec_eq_charpoly_coeff, Matrix.charpoly_map, Polynomial.coeff_map,
      he1_coeff, ← berkowitzVec_eq_charpoly_coeff]
  have hpow_trunc (k : ℕ) (a d : Fin (N n)) :
      (((M.map e1) ^ k) a d).coeff 0 = (M ^ k) a d := by
    rw [← Matrix.map_pow, Matrix.map_apply, he1_coeff]
  rw [← cayley_hamilton_inv_eq M hdet]
  change _ = zmodToBits p (((-(c ⟨N n, Nat.lt_succ_self (N n)⟩)⁻¹) •
    (∑ k : Fin (N n), c ⟨k.val, by omega⟩ • M ^ (N n - 1 - k.val))) i j) b
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  unfold zmodMatInvStage
  rw [StageSpec.eval_seq _ _ _ n x
    (by rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodMulStage]; exact hout_lt)]
  rw [StageSpec.eval_seq _ _ _ _ _
    (by rw [StageSpec.outLen_fanout, outLen_zmodMulStage]; exact hout_lt)]
  have hfanF : (i.val * N n + j.val) * zmodWidth p + b =
      (i.val * N n + j.val) * (zmodMulStage p).outLen n + b := by rw [outLen_zmodMulStage]
  rw [hfanF, StageSpec.eval_fanout (fun m ↦ N m * N m) _ _ _ n _ hij_lt
    (by rw [outLen_zmodMulStage]; exact hb)]
  refine eval_zmodMulStage n _ (-(c ⟨N n, Nat.lt_succ_self (N n)⟩)⁻¹)
    (∑ k : Fin (N n), c ⟨k.val, by omega⟩ * (M ^ (N n - 1 - k.val)) i j)
    (fun r hr ↦ ?_) (fun r hr ↦ ?_) hb
  · -- First factor: `-(c_N)⁻¹`.
    rw [inLen_zmodMulStage]
    have hp_lt : (i.val * N n + j.val) * (2 * zmodWidth p) + r <
        N n * N n * (2 * zmodWidth p) := by
      have h1 : (i.val * N n + j.val + 1) * (2 * zmodWidth p) ≤
          N n * N n * (2 * zmodWidth p) := Nat.mul_le_mul_right _ hij_lt
      rw [Nat.succ_mul] at h1; omega
    unfold invScalePrepStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hp_lt]
    have hmod2 : ((i.val * N n + j.val) * (2 * zmodWidth p) + r) % (2 * zmodWidth p) = r := by
      rw [show (i.val * N n + j.val) * (2 * zmodWidth p) + r =
          r + (2 * zmodWidth p) * (i.val * N n + j.val) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod2, hr, ↓reduceIte, show r < zmodWidth p + N n * N n * zmodWidth p by omega]
    rw [StageSpec.eval_seq _ _ _ n x
      (by rw [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_zmodNegStage,
        StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodSumStage]; dsimp only; omega)]
    rw [StageSpec.eval_par _ _ _ n _
      (by rw [StageSpec.outLen_seq, outLen_zmodNegStage,
        StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodSumStage]; dsimp only; omega)]
    simp only [StageSpec.outLen_seq, outLen_zmodNegStage, hr, ↓reduceIte]
    rw [StageSpec.eval_seq _ _ _ n _ (by rw [outLen_zmodNegStage]; exact hr)]
    refine eval_zmodNegStage n _ ((c ⟨N n, Nat.lt_succ_self (N n)⟩)⁻¹) (fun u hu ↦ ?_) hr
    rw [StageSpec.eval_seq _ _ _ n _ (by rw [outLen_zmodInvStage]; exact hu)]
    refine eval_zmodInvStage n _ (c ⟨N n, Nat.lt_succ_self (N n)⟩) (fun v hv ↦ ?_) hu
    unfold invPickCNStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hv]
    have hlt_b : N n * zmodWidth p + v <
        (N n + 1) * 1 * zmodWidth p + N n * (N n * N n * 1 * zmodWidth p) := by
      rw [Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
    simp only [hlt_b, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n x
      (by rw [outLen_berkowitzCharpolyStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_truncPolyMatProdStage]; exact hlt_b)]
    have hlt_c : N n * zmodWidth p + v < (N n + 1) * 1 * zmodWidth p := by
      rw [Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
    simp only [outLen_berkowitzCharpolyStage, hlt_c, ↓reduceIte]
    have hkey : N n * zmodWidth p + v = ((⟨N n, Nat.lt_succ_self (N n)⟩ : Fin (N n + 1)).val * 1 +
        (0 : Fin 1).val) * zmodWidth p + v := by simp
    rw [hkey, ← hc_trunc ⟨N n, Nat.lt_succ_self (N n)⟩]
    refine eval_berkowitzCharpolyStage N (fun _ ↦ 1) _ _ _ _ n x (M.map e1) (fun a c' e' t ht ↦ ?_)
      ⟨N n, Nat.lt_succ_self (N n)⟩ 0 hv
    have he0 : e' = 0 := Fin.eq_zero e'
    subst he0
    simpa [Matrix.map_apply, he1_coeff] using hM a c' t ht
  · -- Second factor: `∑ k < N, c[k] * (M ^ (N - 1 - k))[i, j]`.
    rw [inLen_zmodMulStage]
    have hp_lt : (i.val * N n + j.val) * (2 * zmodWidth p) + (zmodWidth p + r) <
        N n * N n * (2 * zmodWidth p) := by
      have h1 : (i.val * N n + j.val + 1) * (2 * zmodWidth p) ≤
          N n * N n * (2 * zmodWidth p) := Nat.mul_le_mul_right _ hij_lt
      rw [Nat.succ_mul] at h1; omega
    unfold invScalePrepStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hp_lt]
    have hdiv2 : ((i.val * N n + j.val) * (2 * zmodWidth p) + (zmodWidth p + r)) /
        (2 * zmodWidth p) = i.val * N n + j.val := by
      rw [show (i.val * N n + j.val) * (2 * zmodWidth p) + (zmodWidth p + r) =
          (zmodWidth p + r) + (2 * zmodWidth p) * (i.val * N n + j.val) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod2 : ((i.val * N n + j.val) * (2 * zmodWidth p) + (zmodWidth p + r)) %
        (2 * zmodWidth p) = zmodWidth p + r := by
      rw [show (i.val * N n + j.val) * (2 * zmodWidth p) + (zmodWidth p + r) =
          (zmodWidth p + r) + (2 * zmodWidth p) * (i.val * N n + j.val) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hltW : zmodWidth p + (i.val * N n + j.val) * zmodWidth p + r <
        zmodWidth p + N n * N n * zmodWidth p := by
      have h1 : (i.val * N n + j.val + 1) * zmodWidth p ≤ N n * N n * zmodWidth p :=
        Nat.mul_le_mul_right _ hij_lt
      rw [Nat.succ_mul] at h1; omega
    simp only [hdiv2, hmod2, show ¬(zmodWidth p + r < zmodWidth p) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hltW]
    rw [StageSpec.eval_seq _ _ _ n x
      (by rw [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_zmodNegStage,
        StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodSumStage]; exact hltW)]
    rw [StageSpec.eval_par _ _ _ n _
      (by rw [StageSpec.outLen_seq, outLen_zmodNegStage,
        StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodSumStage]; exact hltW)]
    simp only [StageSpec.outLen_seq, outLen_zmodNegStage,
      show ¬(zmodWidth p + (i.val * N n + j.val) * zmodWidth p + r < zmodWidth p) by omega,
      ↓reduceIte,
      show zmodWidth p + (i.val * N n + j.val) * zmodWidth p + r - zmodWidth p =
        (i.val * N n + j.val) * zmodWidth p + r by omega]
    have hout_r : (i.val * N n + j.val) * zmodWidth p + r < N n * N n * zmodWidth p := by
      have h1 : (i.val * N n + j.val + 1) * zmodWidth p ≤ N n * N n * zmodWidth p :=
        Nat.mul_le_mul_right _ hij_lt
      rw [Nat.succ_mul] at h1; omega
    rw [StageSpec.eval_seq _ _ _ n _
      (by rw [StageSpec.outLen_fanout, outLen_zmodSumStage]; exact hout_r)]
    have hfanS : (i.val * N n + j.val) * zmodWidth p + r =
        (i.val * N n + j.val) * (zmodSumStage p N hN_poly hN_space).outLen n + r := by
      rw [outLen_zmodSumStage]
    rw [hfanS, StageSpec.eval_fanout (fun m ↦ N m * N m) _ _ _ n _ hij_lt
      (by rw [outLen_zmodSumStage]; exact hr)]
    refine eval_zmodSumStage N hN_poly hN_space n _
      (fun k ↦ c ⟨k.val, by omega⟩ * (M ^ (N n - 1 - k.val)) i j) (fun k u hu ↦ ?_) hr
    have hblk_lt : (i.val * N n + j.val) * N n + k.val < N n * N n * N n := by
      have h1 : (i.val * N n + j.val + 1) * N n ≤ N n * N n * N n :=
        Nat.mul_le_mul_right _ hij_lt
      rw [Nat.succ_mul] at h1; omega
    have hmul_lt : ((i.val * N n + j.val) * N n + k.val) * zmodWidth p + u <
        N n * N n * N n * zmodWidth p := by
      have h1 : ((i.val * N n + j.val) * N n + k.val + 1) * zmodWidth p ≤
          N n * N n * N n * zmodWidth p := Nat.mul_le_mul_right _ hblk_lt
      rw [Nat.succ_mul] at h1; omega
    have hidx_m : (i.val * N n + j.val) * (zmodSumStage p N hN_poly hN_space).inLen n +
        (k.val * zmodWidth p + u) =
          ((i.val * N n + j.val) * N n + k.val) * (zmodMulStage p).outLen n + u := by
      rw [inLen_zmodSumStage, outLen_zmodMulStage]; ring
    rw [hidx_m, StageSpec.eval_seq _ _ _ n _
        (by rw [StageSpec.outLen_fanout, outLen_zmodMulStage]; exact hmul_lt),
      StageSpec.eval_fanout (fun m ↦ N m * N m * N m) _ _ _ n _ hblk_lt
        (by rw [outLen_zmodMulStage]; exact hu)]
    refine eval_zmodMulStage n _ (c ⟨k.val, by omega⟩) ((M ^ (N n - 1 - k.val)) i j)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) hu
    · -- `c[k]` from `both`.
      rw [inLen_zmodMulStage]
      have hpos : ((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) + t <
          N n * N n * N n * (2 * zmodWidth p) := by
        have h1 : ((i.val * N n + j.val) * N n + k.val + 1) * (2 * zmodWidth p) ≤
            N n * N n * N n * (2 * zmodWidth p) := Nat.mul_le_mul_right _ hblk_lt
        rw [Nat.succ_mul] at h1; omega
      unfold invTermPrepStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hpos]
      have hdiv2 : (((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) + t) /
          (2 * zmodWidth p) = (i.val * N n + j.val) * N n + k.val := by
        rw [show ((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) + t =
            t + (2 * zmodWidth p) * ((i.val * N n + j.val) * N n + k.val) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod2 : (((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) + t) %
          (2 * zmodWidth p) = t := by
        rw [show ((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) + t =
            t + (2 * zmodWidth p) * ((i.val * N n + j.val) * N n + k.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hmodN : ((i.val * N n + j.val) * N n + k.val) % N n = k.val := by
        rw [show (i.val * N n + j.val) * N n + k.val = k.val + N n * (i.val * N n + j.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
      have hlt_c : k.val * zmodWidth p + t < (N n + 1) * 1 * zmodWidth p := by
        have h1 : (k.val + 1) * zmodWidth p ≤ (N n + 1) * zmodWidth p :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1; rw [Nat.mul_one]; omega
      simp only [show N n ≠ 0 by omega, ↓reduceIte, hdiv2, hmod2, hmodN, ht,
        show k.val * zmodWidth p + t <
          (N n + 1) * 1 * zmodWidth p + N n * (N n * N n * 1 * zmodWidth p) by omega]
      rw [StageSpec.eval_par _ _ _ n x
        (by rw [outLen_berkowitzCharpolyStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
          outLen_truncPolyMatProdStage]; dsimp only; omega)]
      simp only [outLen_berkowitzCharpolyStage, hlt_c, ↓reduceIte]
      have hkey : k.val * zmodWidth p + t = ((⟨k.val, by omega⟩ : Fin (N n + 1)).val * 1 +
          (0 : Fin 1).val) * zmodWidth p + t := by simp
      rw [hkey, ← hc_trunc ⟨k.val, by omega⟩]
      refine eval_berkowitzCharpolyStage N (fun _ ↦ 1) _ _ _ _ n x (M.map e1)
        (fun a c' e' s hs ↦ ?_) ⟨k.val, by omega⟩ 0 ht
      have he0 : e' = 0 := Fin.eq_zero e'; subst he0
      simpa [Matrix.map_apply, he1_coeff] using hM a c' s hs
    · -- `(M ^ (N - 1 - k))[i, j]` from `both`.
      rw [inLen_zmodMulStage]
      have hpos : ((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) + (zmodWidth p + t) <
          N n * N n * N n * (2 * zmodWidth p) := by
        have h1 : ((i.val * N n + j.val) * N n + k.val + 1) * (2 * zmodWidth p) ≤
            N n * N n * N n * (2 * zmodWidth p) := Nat.mul_le_mul_right _ hblk_lt
        rw [Nat.succ_mul] at h1; omega
      unfold invTermPrepStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hpos]
      have hdiv2 : (((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) +
          (zmodWidth p + t)) / (2 * zmodWidth p) = (i.val * N n + j.val) * N n + k.val := by
        rw [show ((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) + (zmodWidth p + t) =
            (zmodWidth p + t) + (2 * zmodWidth p) * ((i.val * N n + j.val) * N n + k.val) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod2 : (((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) +
          (zmodWidth p + t)) % (2 * zmodWidth p) = zmodWidth p + t := by
        rw [show ((i.val * N n + j.val) * N n + k.val) * (2 * zmodWidth p) + (zmodWidth p + t) =
            (zmodWidth p + t) + (2 * zmodWidth p) * ((i.val * N n + j.val) * N n + k.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdivN : ((i.val * N n + j.val) * N n + k.val) / N n = i.val * N n + j.val := by
        rw [show (i.val * N n + j.val) * N n + k.val = k.val + N n * (i.val * N n + j.val) by ring,
          Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
      have hmodN : ((i.val * N n + j.val) * N n + k.val) % N n = k.val := by
        rw [show (i.val * N n + j.val) * N n + k.val = k.val + N n * (i.val * N n + j.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
      have hloc_t : (i.val * N n + j.val) * zmodWidth p + t < N n * N n * zmodWidth p := by
        have h1 : (i.val * N n + j.val + 1) * zmodWidth p ≤ N n * N n * zmodWidth p :=
          Nat.mul_le_mul_right _ hij_lt
        rw [Nat.succ_mul] at h1; omega
      have hkw_lt : k.val * (N n * N n * zmodWidth p) + (i.val * N n + j.val) * zmodWidth p + t <
          N n * (N n * N n * zmodWidth p) := by
        have h1 : (k.val + 1) * (N n * N n * zmodWidth p) ≤ N n * (N n * N n * zmodWidth p) :=
          Nat.mul_le_mul_right _ k.isLt
        rw [Nat.succ_mul] at h1; omega
      have hboth_lt : (N n + 1) * zmodWidth p + k.val * (N n * N n * zmodWidth p) +
          (i.val * N n + j.val) * zmodWidth p + t <
          (N n + 1) * 1 * zmodWidth p + N n * (N n * N n * 1 * zmodWidth p) := by
        simp only [Nat.mul_one]; omega
      simp only [show N n ≠ 0 by omega, ↓reduceIte, hdiv2, hmod2, hdivN, hmodN,
        show ¬(zmodWidth p + t < zmodWidth p) by omega, Nat.add_sub_cancel_left, hboth_lt]
      rw [StageSpec.eval_par _ _ _ n x
        (by rw [outLen_berkowitzCharpolyStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
          outLen_truncPolyMatProdStage]; exact hboth_lt)]
      simp only [outLen_berkowitzCharpolyStage, Nat.mul_one,
        show ¬((N n + 1) * zmodWidth p + k.val * (N n * N n * zmodWidth p) +
          (i.val * N n + j.val) * zmodWidth p + t < (N n + 1) * zmodWidth p) by omega,
        ↓reduceIte,
        show (N n + 1) * zmodWidth p + k.val * (N n * N n * zmodWidth p) +
          (i.val * N n + j.val) * zmodWidth p + t - (N n + 1) * zmodWidth p =
          k.val * (N n * N n * zmodWidth p) + ((i.val * N n + j.val) * zmodWidth p + t) by omega]
      rw [StageSpec.eval_seq _ _ _ n x
        (by rw [StageSpec.outLen_fanout, outLen_truncPolyMatProdStage]
            simp only [Nat.mul_one]; omega)]
      have hfanP : k.val * (N n * N n * zmodWidth p) + ((i.val * N n + j.val) * zmodWidth p + t) =
          k.val * (truncPolyMatProdStage p N (fun _ ↦ 1) N hN_poly hN_space (poly_const 1)
            (budget_const 1) hN_poly hN_space).outLen n +
            (((i.val * N n + j.val) * 1 + (0 : Fin 1).val) * zmodWidth p + t) := by
        rw [outLen_truncPolyMatProdStage]; simp
      rw [hfanP, StageSpec.eval_fanout N _ _ _ n _ k.isLt
        (by rw [outLen_truncPolyMatProdStage]; simpa using hloc_t)]
      rw [← hpow_trunc (N n - 1 - k.val) i j]
      let pList : Fin (N n) → Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p 1) :=
        fun step ↦ if step.val < N n - 1 - k.val then M.map e1 else 1
      have hpList_prod : (List.ofFn pList).prod = (M.map e1) ^ (N n - 1 - k.val) := by
        have hrange : List.ofFn pList =
            List.replicate (N n - 1 - k.val) (M.map e1) ++
              List.replicate (k.val + 1) (1 : Matrix (Fin (N n)) (Fin (N n)) (TruncPoly p 1)) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            simp only [List.getElem_ofFn, pList]
            by_cases hlt' : idx < N n - 1 - k.val
            · rw [List.getElem_append_left (by simp; omega)]
              simp [hlt']
            · rw [List.getElem_append_right (by simp; omega)]
              simp [hlt']
        rw [hrange, List.prod_append, List.prod_replicate, List.prod_replicate, one_pow, mul_one]
      rw [← hpList_prod]
      refine eval_truncPolyMatProdStage N (fun _ ↦ 1) N _ _ _ _ _ _ n _ pList
        (fun step a c' e' b' hb' ↦ ?_) i j 0 ht
      have he0 : e' = 0 := Fin.eq_zero e'; subst he0
      rw [inLen_truncPolyMatProdStage]
      have hloc' : (a.val * N n + c'.val) * zmodWidth p + b' < N n * N n * zmodWidth p := by
        have h1 : (a.val + 1) * N n ≤ N n * N n := Nat.mul_le_mul_right _ a.isLt
        rw [Nat.succ_mul] at h1
        have h2 : (a.val * N n + c'.val + 1) * zmodWidth p ≤ N n * N n * zmodWidth p :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2; omega
      have hidxP : k.val * (N n * (N n * N n * 1 * zmodWidth p)) +
          (step.val * (N n * N n * 1 * zmodWidth p) +
            ((a.val * N n + c'.val) * 1 + 0) * zmodWidth p + b') <
          N n * (N n * (N n * N n * 1 * zmodWidth p)) := by
        have h1 : (k.val + 1) * (N n * (N n * N n * zmodWidth p)) ≤
            N n * (N n * (N n * N n * zmodWidth p)) := Nat.mul_le_mul_right _ k.isLt
        have h2 : (step.val + 1) * (N n * N n * zmodWidth p) ≤
            N n * (N n * N n * zmodWidth p) := Nat.mul_le_mul_right _ step.isLt
        rw [Nat.succ_mul] at h1 h2
        simp only [Nat.mul_one, Nat.add_zero]; omega
      have hidx_eq : k.val * (N n * (N n * N n * 1 * zmodWidth p)) +
          (step.val * (N n * N n * 1 * zmodWidth p) +
            ((a.val * N n + c'.val) * 1 + 0) * zmodWidth p + b') =
          (k.val * N n + step.val) * (N n * N n * zmodWidth p) +
            ((a.val * N n + c'.val) * zmodWidth p + b') := by ring
      conv_lhs => arg 4; dsimp only; simp only [Fin.val_zero]; rw [hidx_eq]
      unfold invPowPrepStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x (by rw [← hidx_eq]; exact hidxP)]
      have hdivW' : ((k.val * N n + step.val) * (N n * N n * zmodWidth p) +
          ((a.val * N n + c'.val) * zmodWidth p + b')) / (N n * N n * zmodWidth p) =
          k.val * N n + step.val := by
        rw [show (k.val * N n + step.val) * (N n * N n * zmodWidth p) +
            ((a.val * N n + c'.val) * zmodWidth p + b') =
            ((a.val * N n + c'.val) * zmodWidth p + b') +
              (N n * N n * zmodWidth p) * (k.val * N n + step.val) by ring,
          Nat.add_mul_div_left _ _ hW_pos, Nat.div_eq_of_lt hloc', Nat.zero_add]
      have hmodW' : ((k.val * N n + step.val) * (N n * N n * zmodWidth p) +
          ((a.val * N n + c'.val) * zmodWidth p + b')) % (N n * N n * zmodWidth p) =
          (a.val * N n + c'.val) * zmodWidth p + b' := by
        rw [show (k.val * N n + step.val) * (N n * N n * zmodWidth p) +
            ((a.val * N n + c'.val) * zmodWidth p + b') =
            ((a.val * N n + c'.val) * zmodWidth p + b') +
              (N n * N n * zmodWidth p) * (k.val * N n + step.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloc']
      have hdivN' : (k.val * N n + step.val) / N n = k.val := by
        rw [show k.val * N n + step.val = step.val + N n * k.val by ring,
          Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt step.isLt, Nat.zero_add]
      have hmodN' : (k.val * N n + step.val) % N n = step.val := by
        rw [show k.val * N n + step.val = step.val + N n * k.val by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt step.isLt]
      have hdivB' : ((a.val * N n + c'.val) * zmodWidth p + b') / zmodWidth p =
          a.val * N n + c'.val := by
        rw [show (a.val * N n + c'.val) * zmodWidth p + b' =
            b' + zmodWidth p * (a.val * N n + c'.val) by ring,
          Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_of_lt hb', Nat.zero_add]
      have hmodB' : ((a.val * N n + c'.val) * zmodWidth p + b') % zmodWidth p = b' := by
        rw [show (a.val * N n + c'.val) * zmodWidth p + b' =
            b' + zmodWidth p * (a.val * N n + c'.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
      have hdivNa : (a.val * N n + c'.val) / N n = a.val := by
        rw [show a.val * N n + c'.val = c'.val + N n * a.val by ring,
          Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt c'.isLt, Nat.zero_add]
      have hmodNa : (a.val * N n + c'.val) % N n = c'.val := by
        rw [show a.val * N n + c'.val = c'.val + N n * a.val by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c'.isLt]
      simp only [show N n * N n * zmodWidth p ≠ 0 by omega, ↓reduceIte, hdivW', hmodW', hdivN',
        hmodN', hdivB', hmodB', hdivNa, hmodNa, h1val, and_true, pList]
      by_cases hst : step.val < N n - 1 - k.val
      · simp only [hst, ↓reduceIte, hloc', Matrix.map_apply, he1_coeff]
        exact hM a c' b' hb'
      · simp only [hst, ↓reduceIte]
        by_cases hcond : a.val = c'.val ∧ b' = 0
        · rcases hcond with ⟨hac, hb0⟩
          have hace : a = c' := Fin.ext hac; subst hace
          simp [hb0, show ¬(N n * N n * zmodWidth p + 1 < N n * N n * zmodWidth p) by omega,
            Matrix.one_apply_eq, TruncPoly.coeff_one, zmodToBits_one]
        · simp only [hcond, ↓reduceIte, lt_self_iff_false,
            show ¬(N n * N n * zmodWidth p = N n * N n * zmodWidth p + 1) by omega, decide_false]
          by_cases hac : a = c'
          · subst hac
            have hbne : b' ≠ 0 := fun h ↦ hcond ⟨rfl, h⟩
            rw [Matrix.one_apply_eq, TruncPoly.coeff_one]
            simp [zmodToBits_one, hbne]
          · rw [Matrix.one_apply_ne hac, TruncPoly.coeff_zero, zmodToBits_zero]

end MatrixInverseNC2

/-! ### `NC^2` Mulmuley Matrix Rank Test (`zmodRankGeStage`) -/

section RankNC2

private def rankCoeffNonZeroStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let N (n : ℕ) : ℕ := R n + C n
  let D (n : ℕ) : ℕ := N n * N n + 1
  let hN_poly := poly_add hR_poly hC_poly
  let hN_space := budget_natAdd hR_space hC_space
  let hN1_poly := poly_add hN_poly (poly_const 1)
  let hN1_space := budget_natAdd hN_space (budget_const 1)
  let hD_poly := poly_add (poly_mul hN_poly hN_poly) (poly_const 1)
  let hD_space := budget_natAdd (budget_natMul hN_space hN_space) (budget_const 1)
  let embed := rankEmbedStage p R C hR_poly hR_space hC_poly hC_space
  let berk := berkowitzCharpolyStage p N D hN_poly hN_space hD_poly hD_space
  let eqZ := (zmodEqZeroStage p).fanout (fun n ↦ (N n + 1) * D n)
    (poly_mul hN1_poly hD_poly) (budget_natMul hN1_space hD_space)
  let allZ := (boolTreeStage false D hD_poly hD_space).fanout (fun n ↦ N n + 1)
    hN1_poly hN1_space
  let nonZ := boolNotStage.fanout (fun n ↦ N n + 1) hN1_poly hN1_space
  ((((embed.seq berk (by
    rw [inLen_berkowitzCharpolyStage, outLen_rankEmbedStage])).seq eqZ (by
      rw [StageSpec.inLen_fanout, inLen_zmodEqZeroStage, StageSpec.outLen_seq,
        outLen_berkowitzCharpolyStage])).seq allZ (by
          rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_seq,
            StageSpec.outLen_fanout, outLen_zmodEqZeroStage]
          funext _; ring)).seq nonZ (by
            rw [StageSpec.inLen_fanout, inLen_boolNotStage, StageSpec.outLen_seq,
              StageSpec.outLen_fanout, outLen_boolTreeStage]))

private theorem inLen_rankCoeffNonZeroStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (rankCoeffNonZeroStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ R n * C n * zmodWidth p := by
  unfold rankCoeffNonZeroStage
  simp only [StageSpec.inLen_seq, inLen_rankEmbedStage]

private theorem outLen_rankCoeffNonZeroStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (rankCoeffNonZeroStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n + C n + 1) * 1 := by
  unfold rankCoeffNonZeroStage
  simp only [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolNotStage]

private theorem depthBound_rankCoeffNonZeroStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (rankCoeffNonZeroStage p R C hR_poly hR_space hC_poly hC_space).depthBound n =
      1 + (berkowitzCharpolyStage p (fun m ↦ R m + C m)
        (fun m ↦ (R m + C m) * (R m + C m) + 1) (poly_add hR_poly hC_poly)
        (budget_natAdd hR_space hC_space)
        (poly_add (poly_mul (poly_add hR_poly hC_poly) (poly_add hR_poly hC_poly)) (poly_const 1))
        (budget_natAdd (budget_natMul (budget_natAdd hR_space hC_space)
          (budget_natAdd hR_space hC_space)) (budget_const 1))).depthBound n +
        (zmodEqZeroStage p).depthBound n +
        (boolTreeStage false (fun m ↦ (R m + C m) * (R m + C m) + 1)
          (poly_add (poly_mul (poly_add hR_poly hC_poly) (poly_add hR_poly hC_poly)) (poly_const 1))
          (budget_natAdd (budget_natMul (budget_natAdd hR_space hC_space)
            (budget_natAdd hR_space hC_space)) (budget_const 1))).depthBound n +
        boolNotStage.depthBound n := by
  unfold rankCoeffNonZeroStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_fanout, depthBound_rankEmbedStage]

/-- `NC^2` matrix rank indicator circuit over `ZMod p`: takes an `R n × C n` matrix `A`
(`R * C * B_p` bits) and outputs `R n + C n + 1` bits, where output bit `r` equals
`decide (r ≤ A.rank)`. -/
def zmodRankGeStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let N (n : ℕ) : ℕ := R n + C n
  let hN1_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 1)
  let hN1_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 1)
  let coeffNZ := rankCoeffNonZeroStage p R C hR_poly hR_space hC_poly hC_space
  let orPrep := rankOrPrepStage R C hR_poly hR_space hC_poly hC_space
  let orTree := (boolTreeStage true (fun n ↦ N n + 1) hN1_poly hN1_space).fanout
    (fun n ↦ N n + 1) hN1_poly hN1_space
  ((coeffNZ.seq orPrep (by
    rw [inLen_rankOrPrepStage, outLen_rankCoeffNonZeroStage]; funext _; ring)).seq orTree (by
      rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_seq,
        outLen_rankOrPrepStage]))

theorem inLen_zmodRankGeStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodRankGeStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ R n * C n * zmodWidth p := by
  unfold zmodRankGeStage
  simp only [StageSpec.inLen_seq, inLen_rankCoeffNonZeroStage]

theorem outLen_zmodRankGeStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodRankGeStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ R n + C n + 1 := by
  unfold zmodRankGeStage
  simp only [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolTreeStage]
  funext _; ring

theorem depth_zmodRankGeStage_le (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    ∃ D0 : ℕ, ∀ n,
      (zmodRankGeStage p R C hR_poly hR_space hC_poly hC_space).depthBound n ≤
        D0 * (Nat.log 2 n + 1) ^ 2 := by
  have hN_poly := poly_add hR_poly hC_poly
  have hN_space := budget_natAdd hR_space hC_space
  have hN1_poly := poly_add hN_poly (poly_const 1)
  have hN1_space := budget_natAdd hN_space (budget_const 1)
  have hD_poly := poly_add (poly_mul hN_poly hN_poly) (poly_const 1)
  have hD_space := budget_natAdd (budget_natMul hN_space hN_space) (budget_const 1)
  obtain ⟨Cb, hCb⟩ := depth_berkowitzCharpolyStage_le p (fun n ↦ R n + C n)
    (fun n ↦ (R n + C n) * (R n + C n) + 1) hN_poly hN_space hD_poly hD_space
  obtain ⟨Cz, hCz⟩ := depthBound_zmodEqZeroStage p
  obtain ⟨Ca, hCa⟩ := depth_boolTreeStage_le false (fun n ↦ (R n + C n) * (R n + C n) + 1)
    hD_poly hD_space
  obtain ⟨Cn, hCn⟩ := depthBound_boolNotStage
  obtain ⟨Co, hCo⟩ := depth_boolTreeStage_le true (fun n ↦ R n + C n + 1) hN1_poly hN1_space
  refine ⟨Cb + Cz + Ca + Cn + Co + 2, fun n ↦ ?_⟩
  unfold zmodRankGeStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_fanout,
    depthBound_rankCoeffNonZeroStage, depthBound_rankOrPrepStage]
  have h1 := hCb n
  have h2 := hCz n
  have h3 := hCa n
  have h4 := hCn n
  have h5 := hCo n
  have hpos : 1 ≤ Nat.log 2 n + 1 := by omega
  have hle_sq : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
  have hpos_sq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
  rw [h2, h4]
  nlinarith

/-- `zmodRankGeStage` evaluates output `r ≤ R n + C n` to `decide (r ≤ A.rank)`. -/
theorem eval_zmodRankGeStage {p : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) (x : ℕ → Bool) (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod p))
    (hA : ∀ (i : Fin (R n)) (j : Fin (C n)) (b : ℕ), b < zmodWidth p →
      x ((i.val * C n + j.val) * zmodWidth p + b) = zmodToBits p (A i j) b)
    {r : ℕ} (hr : r ≤ R n + C n) :
    (zmodRankGeStage p R C hR_poly hR_space hC_poly hC_space).eval n x r =
      decide (r ≤ A.rank) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hB_pos : 0 < zmodWidth p := zmodWidth_pos p
  have hD_eq : (R n + C n) * (R n + C n) + 1 = (R n + C n) ^ 2 + 1 := by ring
  have hD_pos : 0 < (R n + C n) * (R n + C n) + 1 := by omega
  have hr_lt : r < R n + C n + 1 := by omega
  have hiff : (zmodRankGeStage p R C hR_poly hR_space hC_poly hC_space).eval n x r = true ↔
      r ≤ A.rank := by
    have hN1_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 1)
    have hN1_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 1)
    have hD_poly := poly_add (poly_mul (poly_add hR_poly hC_poly) (poly_add hR_poly hC_poly))
      (poly_const 1)
    have hD_space := budget_natAdd (budget_natMul (budget_natAdd hR_space hC_space)
      (budget_natAdd hR_space hC_space)) (budget_const 1)
    unfold zmodRankGeStage
    rw [StageSpec.eval_seq _ _ _ n x
      (by rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
    have hfan_r : r =
        r * (boolTreeStage true (fun m ↦ R m + C m + 1) hN1_poly hN1_space).outLen n + 0 := by
      rw [outLen_boolTreeStage]; ring
    conv_lhs => arg 1; rw [hfan_r]
    rw [StageSpec.eval_fanout (fun m ↦ R m + C m + 1) _ _ _ n _ hr_lt
      (by rw [outLen_boolTreeStage]; dsimp only; omega)]
    rw [eval_boolTreeStage_or, inLen_boolTreeStage]
    dsimp only
    let coeffNZ := rankCoeffNonZeroStage p R C hR_poly hR_space hC_poly hC_space
    let orPrep := rankOrPrepStage R C hR_poly hR_space hC_poly hC_space
    let preOr : StageSpec := coeffNZ.seq orPrep (by
      rw [inLen_rankOrPrepStage, outLen_rankCoeffNonZeroStage]; funext _; ring)
    have hstep (s : ℕ) (hs : s < R n + C n + 1) :
        preOr.eval n x (r * (R n + C n + 1) + s) = true ↔
          r ≤ s ∧ 2 * s ≤ R n + C n ∧
            (mulmuleyPolyMat A).charpoly.coeff ((R n + C n) - 2 * s) ≠ 0 := by
      have hidx_lt : r * (R n + C n + 1) + s < (R n + C n + 1) * (R n + C n + 1) := by
        have h1 : (r + 1) * (R n + C n + 1) ≤ (R n + C n + 1) * (R n + C n + 1) :=
          Nat.mul_le_mul_right _ hr_lt
        rw [Nat.succ_mul] at h1; omega
      dsimp only [preOr]
      rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_rankOrPrepStage]; exact hidx_lt)]
      dsimp only [orPrep]
      unfold rankOrPrepStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hidx_lt]
      have hdiv : (r * (R n + C n + 1) + s) / (R n + C n + 1) = r := by
        rw [show r * (R n + C n + 1) + s = s + (R n + C n + 1) * r by ring,
          Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hs, Nat.zero_add]
      have hmod : (r * (R n + C n + 1) + s) % (R n + C n + 1) = s := by
        rw [show r * (R n + C n + 1) + s = s + (R n + C n + 1) * r by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      simp only [hdiv, hmod]
      by_cases hcond : r ≤ s ∧ 2 * s ≤ R n + C n
      · have h2s_lt : 2 * s < R n + C n + 1 := by omega
        simp only [hcond, ↓reduceIte, h2s_lt, true_and]
        dsimp only [coeffNZ]
        unfold rankCoeffNonZeroStage
        rw [StageSpec.eval_seq _ _ _ n x
          (by rw [StageSpec.outLen_fanout, outLen_boolNotStage]; dsimp only; omega)]
        have hfanN : 2 * s = 2 * s * boolNotStage.outLen n + 0 := by rw [outLen_boolNotStage]; ring
        conv_lhs => arg 1; rw [hfanN]
        rw [StageSpec.eval_fanout (fun m ↦ R m + C m + 1) _ _ _ n _ h2s_lt
          (by rw [outLen_boolNotStage]; dsimp only; omega), eval_boolNotStage, Bool.not_eq_true']
        rw [inLen_boolNotStage, Nat.mul_one, Nat.add_zero]
        rw [StageSpec.eval_seq _ _ _ n x
          (by rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
        have hfanA : 2 * s = 2 * s * (boolTreeStage false
            (fun m ↦ (R m + C m) * (R m + C m) + 1) hD_poly hD_space).outLen n + 0 := by
          rw [outLen_boolTreeStage]; ring
        conv_lhs => arg 1; rw [hfanA]
        rw [StageSpec.eval_fanout (fun m ↦ R m + C m + 1) _ _ _ n _ h2s_lt
          (by rw [outLen_boolTreeStage]; dsimp only; omega)]
        rw [Bool.eq_false_iff, ne_eq, eval_boolTreeStage_and, inLen_boolTreeStage]
        dsimp only
        let embed := rankEmbedStage p R C hR_poly hR_space hC_poly hC_space
        let berk := berkowitzCharpolyStage p (fun m ↦ R m + C m)
          (fun m ↦ (R m + C m) * (R m + C m) + 1)
          (poly_add hR_poly hC_poly) (budget_natAdd hR_space hC_space) hD_poly hD_space
        let eqZ := (zmodEqZeroStage p).fanout
          (fun m ↦ (R m + C m + 1) * ((R m + C m) * (R m + C m) + 1))
          (poly_mul hN1_poly hD_poly) (budget_natMul hN1_space hD_space)
        let eqZStage : StageSpec :=
          (embed.seq berk (by rw [inLen_berkowitzCharpolyStage, outLen_rankEmbedStage])).seq eqZ
            (by rw [StageSpec.inLen_fanout, inLen_zmodEqZeroStage, StageSpec.outLen_seq,
              outLen_berkowitzCharpolyStage])
        have hcoeff_iff : (∀ d < (R n + C n) * (R n + C n) + 1,
            eqZStage.eval n x (2 * s * ((R n + C n) * (R n + C n) + 1) + d) = true) ↔
            berkowitzVec (R n + C n) ((mulmuleyPolyMat A).map
              (TruncPoly.truncHom p ((R n + C n) * (R n + C n) + 1))) ⟨2 * s, h2s_lt⟩ = 0 := by
          have hbit (d : ℕ) (hd : d < (R n + C n) * (R n + C n) + 1) :
              eqZStage.eval n x (2 * s * ((R n + C n) * (R n + C n) + 1) + d) =
                  true ↔
                (berkowitzVec (R n + C n) ((mulmuleyPolyMat A).map
                  (TruncPoly.truncHom p ((R n + C n) * (R n + C n) + 1)))
                  ⟨2 * s, h2s_lt⟩).coeff ⟨d, hd⟩ = 0 := by
            have hsd_lt : 2 * s * ((R n + C n) * (R n + C n) + 1) + d <
                (R n + C n + 1) * ((R n + C n) * (R n + C n) + 1) := by
              have h1 : (2 * s + 1) * ((R n + C n) * (R n + C n) + 1) ≤
                  (R n + C n + 1) * ((R n + C n) * (R n + C n) + 1) :=
                Nat.mul_le_mul_right _ h2s_lt
              rw [Nat.succ_mul] at h1; omega
            dsimp only [eqZStage, eqZ]
            rw [StageSpec.eval_seq _ _ _ n x
              (by rw [StageSpec.outLen_fanout, outLen_zmodEqZeroStage]; dsimp only; omega)]
            have hfanZ : 2 * s * ((R n + C n) * (R n + C n) + 1) + d =
                (2 * s * ((R n + C n) * (R n + C n) + 1) + d) * (zmodEqZeroStage p).outLen n +
                  0 := by
              rw [outLen_zmodEqZeroStage]; ring
            conv_lhs => arg 1; rw [hfanZ]
            rw [StageSpec.eval_fanout (fun m ↦ (R m + C m + 1) * ((R m + C m) *
                (R m + C m) + 1)) _ _ _ n _ hsd_lt
              (by rw [outLen_zmodEqZeroStage]; dsimp only; omega)]
            rw [eval_zmodEqZeroStage n _
              ((berkowitzVec (R n + C n) ((mulmuleyPolyMat A).map
                (TruncPoly.truncHom p ((R n + C n) * (R n + C n) + 1)))
                ⟨2 * s, h2s_lt⟩).coeff ⟨d, hd⟩) (fun t ht ↦ ?_)]
            · simp
            · rw [inLen_zmodEqZeroStage]
              have hout_t : (2 * s * ((R n + C n) * (R n + C n) + 1) + d) * zmodWidth p + t <
                  (R n + C n + 1) * ((R n + C n) * (R n + C n) + 1) * zmodWidth p := by
                have h1 : (2 * s * ((R n + C n) * (R n + C n) + 1) + d + 1) * zmodWidth p ≤
                    (R n + C n + 1) * ((R n + C n) * (R n + C n) + 1) * zmodWidth p :=
                  Nat.mul_le_mul_right _ hsd_lt
                rw [Nat.succ_mul] at h1; omega
              rw [StageSpec.eval_seq _ _ _ n x
                (by rw [outLen_berkowitzCharpolyStage]; exact hout_t)]
              refine eval_berkowitzCharpolyStage (fun m ↦ R m + C m)
                (fun m ↦ (R m + C m) * (R m + C m) + 1) _ _ _ _ n _
                ((mulmuleyPolyMat A).map (TruncPoly.truncHom p ((R n + C n) * (R n + C n) + 1)))
                (fun i' j' d' b' hb' ↦ ?_) ⟨2 * s, h2s_lt⟩ ⟨d, hd⟩ ht
              -- Verify Mulmuley embedding `rankEmbedStage`.
              have hN_pos : 0 < R n + C n := by have := i'.isLt; omega
              have hij' : i'.val * (R n + C n) + j'.val < (R n + C n) * (R n + C n) := by
                have h1 : (i'.val + 1) * (R n + C n) ≤ (R n + C n) * (R n + C n) :=
                  Nat.mul_le_mul_right _ i'.isLt
                rw [Nat.succ_mul] at h1; omega
              have hijd' : (i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                  d'.val < (R n + C n) * (R n + C n) * ((R n + C n) * (R n + C n) + 1) := by
                have h1 : (i'.val * (R n + C n) + j'.val + 1) * ((R n + C n) * (R n + C n) + 1) ≤
                    (R n + C n) * (R n + C n) * ((R n + C n) * (R n + C n) + 1) :=
                  Nat.mul_le_mul_right _ hij'
                rw [Nat.succ_mul] at h1; omega
              have hp_lt : ((i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                  d'.val) * zmodWidth p + b' <
                  (R n + C n) * (R n + C n) * ((R n + C n) * (R n + C n) + 1) * zmodWidth p := by
                have h1 : (((i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                    d'.val) + 1) * zmodWidth p ≤
                    (R n + C n) * (R n + C n) * ((R n + C n) * (R n + C n) + 1) * zmodWidth p :=
                  Nat.mul_le_mul_right _ hijd'
                rw [Nat.succ_mul] at h1; omega
              dsimp only [embed]
              unfold rankEmbedStage
              rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hp_lt]
              have hdivB' : (((i'.val * (R n + C n) + j'.val) *
                  ((R n + C n) * (R n + C n) + 1) + d'.val) * zmodWidth p + b') / zmodWidth p =
                  (i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) + d'.val := by
                rw [show ((i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                    d'.val) * zmodWidth p + b' =
                    b' + zmodWidth p * ((i'.val * (R n + C n) + j'.val) *
                      ((R n + C n) * (R n + C n) + 1) + d'.val) by ring,
                  Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_of_lt hb', Nat.zero_add]
              have hmodB' : (((i'.val * (R n + C n) + j'.val) *
                  ((R n + C n) * (R n + C n) + 1) + d'.val) * zmodWidth p + b') % zmodWidth p =
                  b' := by
                rw [show ((i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                    d'.val) * zmodWidth p + b' =
                    b' + zmodWidth p * ((i'.val * (R n + C n) + j'.val) *
                      ((R n + C n) * (R n + C n) + 1) + d'.val) by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
              have hdivD' : ((i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                  d'.val) / ((R n + C n) * (R n + C n) + 1) = i'.val * (R n + C n) + j'.val := by
                rw [show (i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                    d'.val =
                    d'.val + ((R n + C n) * (R n + C n) + 1) * (i'.val * (R n + C n) + j'.val)
                    by ring,
                  Nat.add_mul_div_left _ _ hD_pos, Nat.div_eq_of_lt d'.isLt, Nat.zero_add]
              have hmodD' : ((i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                  d'.val) % ((R n + C n) * (R n + C n) + 1) = d'.val := by
                rw [show (i'.val * (R n + C n) + j'.val) * ((R n + C n) * (R n + C n) + 1) +
                    d'.val =
                    d'.val + ((R n + C n) * (R n + C n) + 1) * (i'.val * (R n + C n) + j'.val)
                    by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d'.isLt]
              have hdivN' : (i'.val * (R n + C n) + j'.val) / (R n + C n) = i'.val := by
                rw [show i'.val * (R n + C n) + j'.val = j'.val + (R n + C n) * i'.val by ring,
                  Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt j'.isLt, Nat.zero_add]
              have hmodN' : (i'.val * (R n + C n) + j'.val) % (R n + C n) = j'.val := by
                rw [show i'.val * (R n + C n) + j'.val = j'.val + (R n + C n) * i'.val by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j'.isLt]
              simp only [show R n + C n ≠ 0 by omega, ↓reduceIte, hdivB', hmodB', hdivD', hmodD',
                hdivN', hmodN', Matrix.map_apply, TruncPoly.truncHom_coeff, mulmuleyPolyMat_apply,
                Polynomial.coeff_X_pow_mul']
              by_cases hdi : d'.val = i'.val
              · simp only [hdi, ↓reduceIte, le_refl, Nat.sub_self, Polynomial.coeff_C_zero,
                  mulmuleyBlock_apply]
                by_cases hiR : i'.val < R n
                · by_cases hjR : j'.val < R n
                  · simp only [hiR, hjR, ↓reduceDIte, show ¬(R n ≤ j'.val) by omega, and_false,
                      show ¬(R n ≤ i'.val) by omega, false_and, ↓reduceIte, lt_self_iff_false,
                      show ¬(R n * C n * zmodWidth p = R n * C n * zmodWidth p + 1) by omega,
                      decide_false, zmodToBits_zero]
                  · have hjge : R n ≤ j'.val := by omega
                    have hlt_in : (i'.val * C n + (j'.val - R n)) * zmodWidth p + b' <
                        R n * C n * zmodWidth p := by
                      have h1 : (i'.val + 1) * C n ≤ R n * C n := Nat.mul_le_mul_right _ hiR
                      rw [Nat.succ_mul] at h1
                      have h2 : (i'.val * C n + (j'.val - R n) + 1) * zmodWidth p ≤
                          R n * C n * zmodWidth p :=
                        Nat.mul_le_mul_right _ (by have := j'.isLt; omega)
                      rw [Nat.succ_mul] at h2; omega
                    simp only [hiR, hjR, hjge, and_self, ↓reduceDIte, ↓reduceIte, hlt_in]
                    exact hA ⟨i'.val, hiR⟩ ⟨j'.val - R n, by have := j'.isLt; omega⟩ b' hb'
                · by_cases hjR : j'.val < R n
                  · have hige : R n ≤ i'.val := by omega
                    have hlt_in : (j'.val * C n + (i'.val - R n)) * zmodWidth p + b' <
                        R n * C n * zmodWidth p := by
                      have h1 : (j'.val + 1) * C n ≤ R n * C n := Nat.mul_le_mul_right _ hjR
                      rw [Nat.succ_mul] at h1
                      have h2 : (j'.val * C n + (i'.val - R n) + 1) * zmodWidth p ≤
                          R n * C n * zmodWidth p :=
                        Nat.mul_le_mul_right _ (by have := i'.isLt; omega)
                      rw [Nat.succ_mul] at h2; omega
                    simp only [hiR, hjR, hige, false_and, and_self, ↓reduceDIte, ↓reduceIte, hlt_in]
                    exact hA ⟨j'.val, hjR⟩ ⟨i'.val - R n, by have := i'.isLt; omega⟩ b' hb'
                  · simp only [hiR, hjR, false_and, and_false, ↓reduceDIte, ↓reduceIte,
                      lt_self_iff_false,
                      show ¬(R n * C n * zmodWidth p = R n * C n * zmodWidth p + 1) by omega,
                      decide_false, zmodToBits_zero]
              · simp only [hdi, ↓reduceIte, lt_self_iff_false,
                  show ¬(R n * C n * zmodWidth p = R n * C n * zmodWidth p + 1) by omega,
                  decide_false]
                split_ifs with hle
                · rw [Polynomial.coeff_C]
                  simp [show d'.val - i'.val ≠ 0 by omega, zmodToBits_zero]
                · simp [zmodToBits_zero]
          constructor
          · intro hall; ext ⟨d, hd⟩
            rw [TruncPoly.coeff_zero]; exact (hbit d hd).mp (hall d hd)
          · intro h0 d hd
            rw [hbit d hd, h0, TruncPoly.coeff_zero]
        change ¬(∀ d < (R n + C n) * (R n + C n) + 1,
          eqZStage.eval n x (2 * s * ((R n + C n) * (R n + C n) + 1) + d) = true) ↔ _
        rw [hcoeff_iff]
        have hbridge : berkowitzVec (R n + C n) ((mulmuleyPolyMat A).map
            (TruncPoly.truncHom p ((R n + C n) * (R n + C n) + 1))) ⟨2 * s, h2s_lt⟩ = 0 ↔
            (mulmuleyPolyMat A).charpoly.coeff ((R n + C n) - 2 * s) = 0 := by
          have h : ∀ D' (_ : D' = (R n + C n) ^ 2 + 1),
              berkowitzVec (R n + C n) ((mulmuleyPolyMat A).map (TruncPoly.truncHom p D'))
                ⟨2 * s, h2s_lt⟩ = 0 ↔
                (mulmuleyPolyMat A).charpoly.coeff ((R n + C n) - 2 * s) = 0 := by
            rintro _ rfl
            exact TruncPoly.berkowitzVec_trunc_mulmuley_eq_zero_iff A ⟨2 * s, h2s_lt⟩
          exact h _ hD_eq
        rw [hbridge]
      · simp only [hcond, ↓reduceIte, lt_self_iff_false,
          show ¬(R n + C n + 1 = R n + C n + 1 + 1) by omega, decide_false, Bool.false_eq_true,
          false_iff]
        rintro ⟨h1, h2, _⟩; exact hcond ⟨h1, h2⟩
    have hiff_or :
        (∃ s < R n + C n + 1, preOr.eval n x (r * (R n + C n + 1) + s) = true) ↔
          ∃ s < R n + C n + 1, r ≤ s ∧ 2 * s ≤ R n + C n ∧
            (mulmuleyPolyMat A).charpoly.coeff ((R n + C n) - 2 * s) ≠ 0 :=
      exists_congr fun s ↦ and_congr_right fun hs ↦ hstep s hs
    change (∃ s < R n + C n + 1, preOr.eval n x (r * (R n + C n + 1) + s) = true) ↔ r ≤ A.rank
    rw [hiff_or]
    have hmulm := mulmuley_rank_spec A
    have hrk_R : A.rank ≤ R n := by
      have := Matrix.rank_le_height A; simpa using this
    have hrk_C : A.rank ≤ C n := by
      have := Matrix.rank_le_width A; simpa using this
    constructor
    · rintro ⟨s, -, hrs, h2s, hne⟩
      by_contra hlt
      have hgt : A.rank < s := by omega
      have h0 := hmulm.1 ((R n + C n) - 2 * s) (by omega)
      exact hne h0
    · intro hrle
      exact ⟨A.rank, by omega, hrle, by omega, hmulm.2.1⟩
  cases hval : (zmodRankGeStage p R C hR_poly hR_space hC_poly hC_space).eval n x r <;>
    simp_all

end RankNC2

end Papers.arxiv_0909_5313
