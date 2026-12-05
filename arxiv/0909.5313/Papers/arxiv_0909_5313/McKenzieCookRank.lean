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

public import Papers.arxiv_0909_5313.McKenzieCookOrbit

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbit Representative, Rank, and Preservation `NC^2` Stages for McKenzie–Cook

This module constructs Stage 2 of the logspace-uniform `NC^2` circuit for `b`-bounded Abelian
permutation-group membership (`thm_Luks_algo`, `Arvind.tex:362-365`):

* `mcRepRankPresStage`: `O(log N)`-depth computation of orbit representatives `isRep[u]`,
  orbit-rank indicators `elemAtRank[u, x, a]` (via saturating-addition `StageSpec.treeFold`), and
  the orbit-preservation check `presOrbits`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

section McKenzieCookRank

private theorem mc_pair_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1; omega

private theorem mc_mul_add_div {a b M : ℕ} (hb : b < M) : (a * M + b) / M = a := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mc_mul_add_mod {a b M : ℕ} (hb : b < M) : (a * M + b) % M = b := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem budget_id_nat :
    ComputableInSpace (id : ℕ → ℕ) encNat encNat fun n ↦ (encNat n).length :=
  ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))

private theorem poly_id_nat : ∃ d, ∀ n, (id n : ℕ) ≤ (n + 2) ^ d :=
  ⟨1, fun n ↦ by simp⟩

/-! ### Stage 2: Orbit Representatives, Orbit Rank Indicators, and Orbit Preservation -/

/-- Constant-depth 1-bit Boolean negation stage. -/
private def mcNotStage : StageSpec :=
  StageSpec.ofTruthTable (wIn := 1) (wOut := 1) fun v _ ↦ !v ⟨0, by omega⟩

private theorem inLen_mcNotStage : mcNotStage.inLen = fun _ ↦ 1 := by
  unfold mcNotStage; rw [StageSpec.inLen_ofTruthTable]

private theorem outLen_mcNotStage : mcNotStage.outLen = fun _ ↦ 1 := by
  unfold mcNotStage; rw [StageSpec.outLen_ofTruthTable]

private theorem depthBound_mcNotStage : ∃ C : ℕ, ∀ N, mcNotStage.depthBound N = C :=
  StageSpec.depthBound_ofTruthTable
    (f := fun (v : Fin 1 → Bool) (_ : Fin 1) ↦ !v ⟨0, by omega⟩)

private theorem eval_mcNotStage (N : ℕ) (x : ℕ → Bool) :
    mcNotStage.eval N x 0 = !x 0 := by
  unfold mcNotStage
  rw [StageSpec.eval_ofTruthTable _ N x (by omega : 0 < 1)]

/-- `O(log N)`-depth stage computing `isRep[u]` (`N` bits) from `mcOrbitOutLen N`. -/
private def mcIsRepStage : StageSpec :=
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  let gather := StageSpec.rewireConst mcOrbitOutLen (fun N ↦ N * N)
    (fun q ↦
      let N := q.1
      let idx := q.2
      if N = 0 then mcOrbitOutLen N
      else
        let u := idx / N
        let w := idx % N
        if w < u then mcPermBitsLen N + (u * N + w) else mcOrbitOutLen N)
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with hN0 hwu
      · omega
      · have hu : idx / N < N := Nat.div_lt_of_lt_mul hidx
        have hw : idx % N < N := Nat.mod_lt _ (by omega)
        have := mc_pair_lt hu hw
        rw [mcOrbitOutLen_eq]; omega
      · omega)
    poly_mcOrbitOutLen hN2_poly budget_mcOrbitOutLen hN2_space
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hOut := budget_comp_linear budget_mcOrbitOutLen hN
      have hPerm := budget_comp_linear budget_mcPermBitsLen hN
      have hu := budget_natDiv hidx hN
      have hw := budget_natMod hidx hN
      have haddr := budget_natAdd hPerm (budget_natAdd (budget_natMul hu hN) hw)
      have hnz := budget_ite (budget_natLt hw hu) haddr hOut
      exact (budget_ite (budget_natEq hN (budget_const 0)) hOut hnz).of_enc_eq fun q ↦ by
        congr 1; simp only [decide_eq_true_eq])
  let ors := (boolTreeStage true id poly_id_nat budget_id_nat).fanout id poly_id_nat budget_id_nat
  let nots := mcNotStage.fanout id poly_id_nat budget_id_nat
  (gather.seq ors (by
    dsimp only [gather, ors]
    rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_rewireConst]; rfl)).seq
    nots (by
      dsimp only [ors, nots]
      rw [StageSpec.inLen_fanout, inLen_mcNotStage, StageSpec.outLen_seq,
        StageSpec.outLen_fanout, outLen_boolTreeStage])

private theorem inLen_mcIsRepStage : mcIsRepStage.inLen = mcOrbitOutLen := by
  unfold mcIsRepStage; rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

private theorem outLen_mcIsRepStage : mcIsRepStage.outLen = id := by
  unfold mcIsRepStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_mcNotStage]
  funext N; dsimp only [id]; ring

private theorem depth_mcIsRepStage_le :
    ∃ K : ℕ, ∀ N, mcIsRepStage.depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  obtain ⟨Cnot, hCnot⟩ := depthBound_mcNotStage
  refine ⟨1 + 2 + 2 * (Cor + 1) + Cnot, fun N ↦ ?_⟩
  unfold mcIsRepStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst,
    StageSpec.depthBound_fanout, depthBound_boolTreeStage, StageSpec.depthBound_fanout, hCnot N]
  simp only [↓reduceIte, hCor N, id]
  have hclog : Nat.clog 2 (max 2 N) ≤ 2 * (Nat.log 2 N + 1) := by
    have hpow : max 2 N ≤ 2 ^ (2 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two N
      exact max_le (le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
        (le_trans hlt.le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.clog_le_of_le_pow hpow
  have hmul := Nat.mul_le_mul_right (Cor + 1) hclog
  have hstep : 2 * (Nat.log 2 N + 1) * (Cor + 1) = 2 * (Cor + 1) * (Nat.log 2 N + 1) := by ring
  have hCnot' : Cnot ≤ Cnot * (Nat.log 2 N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc 1 + (1 + (1 + Nat.clog 2 (max 2 N) * (Cor + 1))) + Cnot
      ≤ 1 + 2 + 2 * (Cor + 1) * (Nat.log 2 N + 1) + Cnot := by omega
    _ ≤ (1 + 2 + 2 * (Cor + 1) + Cnot) * (Nat.log 2 N + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

private theorem eval_mcIsRepStage {N : ℕ} (y : ℕ → Bool) (G : Subgroup (Equiv.Perm (Fin N)))
    (hy : ∀ u v : Fin N, y (mcPermBitsLen N + (u.val * N + v.val)) = true ↔ v ∈ permOrbit G u)
    (u : Fin N) :
    mcIsRepStage.eval N y u.val = isOrbitRep G u := by
  have hNpos : 0 < N := by have := u.isLt; omega
  unfold mcIsRepStage
  rw [StageSpec.eval_seq _ _ _ N y (by
    rw [StageSpec.outLen_fanout, outLen_mcNotStage]; dsimp only [id]; omega)]
  have hf1 : u.val = u.val * mcNotStage.outLen N + 0 := by rw [outLen_mcNotStage]; ring
  rw [hf1, StageSpec.eval_fanout id _ _ _ N _ u.isLt
    (by rw [outLen_mcNotStage]; exact Nat.zero_lt_one), eval_mcNotStage]
  rw [inLen_mcNotStage, Nat.mul_one, Nat.add_zero]
  rw [StageSpec.eval_seq _ _ _ N y (by
    rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only [id]; omega)]
  have hf2 : u.val = u.val * (boolTreeStage true id poly_id_nat budget_id_nat).outLen N + 0 := by
    rw [outLen_boolTreeStage]; dsimp only; ring
  rw [hf2, StageSpec.eval_fanout id _ _ _ N _ u.isLt
    (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one)]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eval_boolTreeStage_or, isOrbitRep_eq_true_iff]
  simp only [id, inLen_boolTreeStage, not_exists, not_and]
  constructor
  · intro h w hwu hmem
    refine h w.val w.isLt ?_
    have htot := mc_pair_lt u.isLt w.isLt
    rw [StageSpec.eval_rewireConst mcOrbitOutLen (fun M ↦ M * M) _ _ _ _ _ _ _ N y htot]
    simp only [show N ≠ 0 by omega, ↓reduceIte, mc_mul_add_div w.isLt, mc_mul_add_mod w.isLt,
      hwu, show mcPermBitsLen N + (u.val * N + w.val) < mcOrbitOutLen N by
        rw [mcOrbitOutLen_eq]; omega]
    exact (hy u w).mpr hmem
  · intro h w hw hval
    have htot := mc_pair_lt u.isLt hw
    rw [StageSpec.eval_rewireConst mcOrbitOutLen (fun M ↦ M * M) _ _ _ _ _ _ _ N y htot] at hval
    simp only [show N ≠ 0 by omega, ↓reduceIte, mc_mul_add_div hw, mc_mul_add_mod hw] at hval
    by_cases hwu : w < u.val
    · simp only [hwu, ↓reduceIte, show mcPermBitsLen N + (u.val * N + w) < mcOrbitOutLen N by
        rw [mcOrbitOutLen_eq]; omega] at hval
      exact h ⟨w, hw⟩ hwu ((hy u ⟨w, hw⟩).mp hval)
    · simp only [hwu, ↓reduceIte, lt_self_iff_false,
        show mcOrbitOutLen N ≠ mcOrbitOutLen N + 1 by omega] at hval
      cases hval

/-- Constant-width saturating addition `(a, c) ↦ min (a + c) b` on `zmodWidth (b + 1)` bits. -/
private def satAddStage (b : ℕ) : StageSpec :=
  let w := zmodWidth (b + 1)
  StageSpec.ofTruthTable (wIn := 2 * w) (wOut := w) fun v j ↦
    let a := ∑ i ∈ Finset.range w, if h : i < w then (if v ⟨i, by omega⟩ then 2 ^ i else 0) else 0
    let c := ∑ i ∈ Finset.range w,
      if h : i < w then (if v ⟨w + i, by omega⟩ then 2 ^ i else 0) else 0
    (min (a + c) b).testBit j.val

private theorem sum_range_testBit_eq {w m : ℕ} (hm : m < 2 ^ w) :
    (∑ i ∈ Finset.range w, if m.testBit i then 2 ^ i else 0) = m := by
  induction w generalizing m with
  | zero => simp; omega
  | succ w ih =>
    rw [Finset.sum_range_succ']
    have hdiv : m / 2 < 2 ^ w := by rw [pow_succ'] at hm; omega
    have hshift : (∑ k ∈ Finset.range w, if m.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * (∑ k ∈ Finset.range w, if (m / 2).testBit k then 2 ^ k else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.testBit_succ, pow_succ']; split_ifs <;> ring
    rw [hshift, ih hdiv, pow_zero]
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [hm2] <;> omega

private theorem eval_satAddStage (b n : ℕ) (x : ℕ → Bool) (a c : ℕ) (ha_le : a ≤ b)
    (hc_le : c ≤ b)
    (ha : ∀ i < zmodWidth (b + 1), x i = a.testBit i)
    (hc : ∀ i < zmodWidth (b + 1), x (zmodWidth (b + 1) + i) = c.testBit i)
    {j : ℕ} (hj : j < zmodWidth (b + 1)) :
    (satAddStage b).eval n x j = (min (a + c) b).testBit j := by
  unfold satAddStage
  rw [StageSpec.eval_ofTruthTable _ n x hj]
  dsimp only
  have hpow : b + 1 ≤ 2 ^ zmodWidth (b + 1) := le_two_pow_zmodWidth (b + 1)
  have ha_eq : (∑ i ∈ Finset.range (zmodWidth (b + 1)),
      if h : i < zmodWidth (b + 1) then (if x i then 2 ^ i else 0) else 0) = a := by
    have : (∑ i ∈ Finset.range (zmodWidth (b + 1)),
        if h : i < zmodWidth (b + 1) then (if x i then 2 ^ i else 0) else 0) =
        ∑ i ∈ Finset.range (zmodWidth (b + 1)), if a.testBit i then 2 ^ i else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      simp [hi', ha i hi']
    rw [this, sum_range_testBit_eq (by omega)]
  have hc_eq : (∑ i ∈ Finset.range (zmodWidth (b + 1)),
      if h : i < zmodWidth (b + 1) then
        (if x (zmodWidth (b + 1) + i) then 2 ^ i else 0) else 0) = c := by
    have : (∑ i ∈ Finset.range (zmodWidth (b + 1)),
        if h : i < zmodWidth (b + 1) then
          (if x (zmodWidth (b + 1) + i) then 2 ^ i else 0) else 0) =
        ∑ i ∈ Finset.range (zmodWidth (b + 1)), if c.testBit i then 2 ^ i else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      simp [hi', hc i hi']
    rw [this, sum_range_testBit_eq (by omega)]
  rw [ha_eq, hc_eq]

/-- Pre-stage for `mcElemAtRankStage`: emits `inOrbit[u, x]` paired with `wB`-bit saturating
rank `min (orbitRank G u x) b`. -/
private def mcElemAtRankPreStage (b : ℕ) : StageSpec :=
  let wB := zmodWidth (b + 1)
  let D (N : ℕ) : ℕ := Nat.clog 2 (max 2 N)
  have hmax := budget_max2 budget_id_nat
  have hD_pos : ∀ N, 1 ≤ D N := fun N ↦ Nat.clog_pos one_lt_two (by omega : 1 < max 2 N)
  have hD_space := budget_clog2 hmax
  have hP_poly := poly_pow2Clog2_max2 poly_id_nat
  have hP_space := budget_powClog2 hmax
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  have hLeaf_poly := poly_mul hN2_poly (poly_mul hP_poly (poly_const wB))
  have hLeaf_space := budget_natMul hN2_space (budget_natMul hP_space (budget_const wB))
  let prepLeaves := StageSpec.rewireConst mcOrbitOutLen (fun N ↦ N * N * (2 ^ D N * wB))
    (fun q ↦
      let N := q.1
      let idx := q.2
      if N = 0 then mcOrbitOutLen N
      else
        let blk := 2 ^ D N * wB
        let ux := idx / blk
        let rem := idx % blk
        let u := ux / N
        let x := ux % N
        let w := rem / wB
        let t := rem % wB
        if t = 0 ∧ w < x then mcPermBitsLen N + (u * N + w) else mcOrbitOutLen N)
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with hN0 hcond
      · omega
      · have hblk_pos : 0 < 2 ^ D N * wB := Nat.mul_pos (Nat.two_pow_pos _) (zmodWidth_pos _)
        have hux : idx / (2 ^ D N * wB) < N * N :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have hu : idx / (2 ^ D N * wB) / N < N := Nat.div_lt_of_lt_mul hux
        have hx : idx / (2 ^ D N * wB) % N < N := Nat.mod_lt _ (by omega)
        have hw : idx % (2 ^ D N * wB) / wB < N := lt_trans hcond.2 hx
        have := mc_pair_lt hu hw
        rw [mcOrbitOutLen_eq]; omega
      · omega)
    poly_mcOrbitOutLen hLeaf_poly budget_mcOrbitOutLen hLeaf_space
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hOut := budget_comp_linear budget_mcOrbitOutLen hN
      have hPerm := budget_comp_linear budget_mcPermBitsLen hN
      have hP := budget_comp_linear hP_space hN
      have hblk := budget_natMul hP (budget_const wB)
      have hux := budget_natDiv hidx hblk
      have hrem := budget_natMod hidx hblk
      have hu := budget_natDiv hux hN
      have hx := budget_natMod hux hN
      have hw := budget_natDiv hrem (budget_const wB)
      have ht := budget_natMod hrem (budget_const wB)
      have haddr := budget_natAdd hPerm (budget_natAdd (budget_natMul hu hN) hw)
      have hnz := budget_ite (budget_natEq ht (budget_const 0))
        (budget_ite (budget_natLt hw hx) haddr hOut) hOut
      exact (budget_ite (budget_natEq hN (budget_const 0)) hOut hnz).of_enc_eq fun q ↦ by
        congr 1; dsimp only [D, id]
        by_cases h1 : q.1 = 0
        · simp only [h1, ↓reduceIte, decide_true]
        · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true, decide_eq_true_eq]
          by_cases h2 : q.2 % (2 ^ Nat.clog 2 (max 2 q.1) * wB) % wB = 0 <;>
            simp only [h2, ↓reduceIte, true_and, false_and])
  let fold := (StageSpec.treeFold (fun _ ↦ wB) D (satAddStage b)
    (poly_const wB) (budget_const wB) hD_pos hD_space hP_poly hP_space
    (by unfold satAddStage; rw [StageSpec.inLen_ofTruthTable])
    (by unfold satAddStage; rw [StageSpec.outLen_ofTruthTable])).fanout (fun N ↦ N * N)
      hN2_poly hN2_space
  let rankStage := prepLeaves.seq fold (by
    dsimp only [prepLeaves, fold]
    rw [StageSpec.inLen_fanout, StageSpec.inLen_treeFold, StageSpec.outLen_rewireConst])
  let keepOrb := StageSpec.rewireConst mcOrbitOutLen (fun N ↦ N * N)
    (fun q ↦ mcPermBitsLen q.1 + q.2)
    (fun N j hj ↦ by dsimp only; rw [mcOrbitOutLen_eq]; omega)
    poly_mcOrbitOutLen hN2_poly budget_mcOrbitOutLen hN2_space
    (budget_natAdd (budget_comp_linear budget_mcPermBitsLen (ComputableInSpace.fst encNat encNat))
      (ComputableInSpace.snd encNat encNat))
  let both := keepOrb.par rankStage (by
    dsimp only [keepOrb, rankStage, prepLeaves]
    rw [StageSpec.inLen_rewireConst, StageSpec.inLen_seq, StageSpec.inLen_rewireConst])
  let pairUX := StageSpec.rewireConst (fun N ↦ N * N + N * N * wB) (fun N ↦ N * N * (1 + wB))
    (fun q ↦
      let N := q.1
      let idx := q.2
      let ux := idx / (1 + wB)
      let t := idx % (1 + wB)
      if t = 0 then ux else N * N + ux * wB + (t - 1))
    (fun N idx hidx ↦ by
      dsimp only
      have hux : idx / (1 + wB) < N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
      have ht : idx % (1 + wB) < 1 + wB := Nat.mod_lt _ (by omega)
      split_ifs with h0
      · omega
      · have := mc_pair_lt hux (show idx % (1 + wB) - 1 < wB by omega); omega)
    (poly_add hN2_poly (poly_mul hN2_poly (poly_const wB)))
    (poly_mul hN2_poly (poly_const (1 + wB)))
    (budget_natAdd hN2_space (budget_natMul hN2_space (budget_const wB)))
    (budget_natMul hN2_space (budget_const (1 + wB)))
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hN2 := budget_natMul hN hN
      have hux := budget_natDiv hidx (budget_const (1 + wB))
      have ht := budget_natMod hidx (budget_const (1 + wB))
      have h1 := budget_natAdd (budget_natAdd hN2 (budget_natMul hux (budget_const wB)))
        (budget_natSub ht (budget_const 1))
      exact (budget_ite (budget_natEq ht (budget_const 0)) hux h1).of_enc_eq fun q ↦ by
        congr 1; simp only [decide_eq_true_eq])
  both.seq pairUX (by
    dsimp only [both, keepOrb, rankStage, fold, pairUX]
    rw [StageSpec.inLen_rewireConst, StageSpec.outLen_par, StageSpec.outLen_rewireConst,
      StageSpec.outLen_seq, StageSpec.outLen_fanout, StageSpec.outLen_treeFold])

/-- Decoder truth-table stage for `mcElemAtRankStage`. -/
private def mcDecodeRankStage (b : ℕ) : StageSpec :=
  let wB := zmodWidth (b + 1)
  StageSpec.ofTruthTable (wIn := 1 + wB) (wOut := b) fun v a ↦
    let inO := v ⟨0, by omega⟩
    let r := ∑ i ∈ Finset.range wB,
      if h : i < wB then (if v ⟨1 + i, by omega⟩ then 2 ^ i else 0) else 0
    inO && decide (r = a.val)

private theorem outLen_mcElemAtRankPreStage (b : ℕ) :
    (mcElemAtRankPreStage b).outLen = fun N ↦ N * N * (1 + zmodWidth (b + 1)) := by
  unfold mcElemAtRankPreStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_rewireConst]

private theorem inLen_mcDecodeRankStage (b : ℕ) :
    (mcDecodeRankStage b).inLen = fun _ ↦ 1 + zmodWidth (b + 1) := by
  unfold mcDecodeRankStage; rw [StageSpec.inLen_ofTruthTable]

/-- `O(log N)`-depth stage computing `elemAtRank[u, x, a]` (`N * N * b` bits) from
`mcOrbitOutLen N`. -/
private def mcElemAtRankStage (b : ℕ) : StageSpec :=
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  let decAll := (mcDecodeRankStage b).fanout (fun N ↦ N * N) hN2_poly hN2_space
  (mcElemAtRankPreStage b).seq decAll (by
    dsimp only [decAll]
    rw [StageSpec.inLen_fanout, inLen_mcDecodeRankStage, outLen_mcElemAtRankPreStage])

private theorem inLen_mcElemAtRankStage (b : ℕ) : (mcElemAtRankStage b).inLen = mcOrbitOutLen := by
  unfold mcElemAtRankStage; rw [StageSpec.inLen_seq]
  unfold mcElemAtRankPreStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_par, StageSpec.inLen_rewireConst]

private theorem outLen_mcElemAtRankStage (b : ℕ) :
    (mcElemAtRankStage b).outLen = fun N ↦ N * N * b := by
  unfold mcElemAtRankStage; rw [StageSpec.outLen_seq, StageSpec.outLen_fanout]
  unfold mcDecodeRankStage; rw [StageSpec.outLen_ofTruthTable]

private theorem depth_mcElemAtRankStage_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcElemAtRankStage b).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Csat, hCsat⟩ := StageSpec.depthBound_ofTruthTable
    (f := fun (v : Fin (2 * zmodWidth (b + 1)) → Bool)
    (j : Fin (zmodWidth (b + 1))) ↦
      let a := ∑ i ∈ Finset.range (zmodWidth (b + 1)),
        if h : i < zmodWidth (b + 1) then (if v ⟨i, by omega⟩ then 2 ^ i else 0) else 0
      let c := ∑ i ∈ Finset.range (zmodWidth (b + 1)),
        if h : i < zmodWidth (b + 1) then
          (if v ⟨zmodWidth (b + 1) + i, by omega⟩ then 2 ^ i else 0) else 0
      (min (a + c) b).testBit j.val)
  obtain ⟨Cdec, hCdec⟩ := StageSpec.depthBound_ofTruthTable
    (f := fun (v : Fin (1 + zmodWidth (b + 1)) → Bool)
    (a : Fin b) ↦
      let inO := v ⟨0, by omega⟩
      let r := ∑ i ∈ Finset.range (zmodWidth (b + 1)),
        if h : i < zmodWidth (b + 1) then (if v ⟨1 + i, by omega⟩ then 2 ^ i else 0) else 0
      inO && decide (r = a.val))
  refine ⟨1 + 1 + 2 * (Csat + 1) + 1 + Cdec, fun N ↦ ?_⟩
  unfold mcElemAtRankStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_fanout]
  unfold mcElemAtRankPreStage mcDecodeRankStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_par,
    StageSpec.depthBound_rewireConst, StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst,
    StageSpec.depthBound_fanout, StageSpec.depthBound_treeFold, StageSpec.depthBound_rewireConst]
  have hsat_eq : (satAddStage b).depthBound N = Csat := hCsat N
  have hdec_eq :
      (StageSpec.ofTruthTable (wIn := 1 + zmodWidth (b + 1)) (wOut := b) _).depthBound N =
      Cdec := hCdec N
  rw [hsat_eq, hdec_eq]
  have hclog : Nat.clog 2 (max 2 N) ≤ 2 * (Nat.log 2 N + 1) := by
    have hpow : max 2 N ≤ 2 ^ (2 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two N
      exact max_le (le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
        (le_trans hlt.le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.clog_le_of_le_pow hpow
  have hmul := Nat.mul_le_mul_right (Csat + 1) hclog
  have hstep : 2 * (Nat.log 2 N + 1) * (Csat + 1) = 2 * (Csat + 1) * (Nat.log 2 N + 1) := by ring
  have hmax : max 1 (1 + (1 + Nat.clog 2 (max 2 N) * (Csat + 1))) =
      1 + (1 + Nat.clog 2 (max 2 N) * (Csat + 1)) := Nat.max_eq_right (by omega)
  rw [hmax]
  have hCdec' : Cdec ≤ Cdec * (Nat.log 2 N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc 1 + (1 + Nat.clog 2 (max 2 N) * (Csat + 1)) + 1 + Cdec
      ≤ 1 + 1 + 2 * (Csat + 1) * (Nat.log 2 N + 1) + 1 + Cdec := by omega
    _ ≤ (1 + 1 + 2 * (Csat + 1) + 1 + Cdec) * (Nat.log 2 N + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

private theorem eval_mcElemAtRankStage {b N : ℕ} (y : ℕ → Bool)
    (G : Subgroup (Equiv.Perm (Fin N))) (hG : IsBoundedPermGroup b G)
    (hy : ∀ u v : Fin N, y (mcPermBitsLen N + (u.val * N + v.val)) = true ↔ v ∈ permOrbit G u)
    (u x : Fin N) (a : Fin b) :
    (mcElemAtRankStage b).eval N y ((u.val * N + x.val) * b + a.val) = true ↔
      x ∈ permOrbit G u ∧ orbitRank G u x = a.val := by
  classical
  have hNpos : 0 < N := by have := u.isLt; omega
  have hux : u.val * N + x.val < N * N := mc_pair_lt u.isLt x.isLt
  have hpow : b + 1 ≤ 2 ^ zmodWidth (b + 1) := le_two_pow_zmodWidth (b + 1)
  have hwB_pos : 0 < zmodWidth (b + 1) := zmodWidth_pos _
  let D := Nat.clog 2 (max 2 N)
  have hN_le_P : N ≤ 2 ^ D :=
    (le_max_right 2 N).trans (Nat.le_pow_clog one_lt_two (max 2 N))
  have hDecOut : (mcDecodeRankStage b).outLen N = b := by
    unfold mcDecodeRankStage; rw [StageSpec.outLen_ofTruthTable]
  have hDecIn : (mcDecodeRankStage b).inLen N = 1 + zmodWidth (b + 1) := by
    unfold mcDecodeRankStage; rw [StageSpec.inLen_ofTruthTable]
  unfold mcElemAtRankStage
  rw [StageSpec.eval_seq _ _ _ N y (by
    rw [StageSpec.outLen_fanout]; dsimp only; rw [hDecOut]; exact mc_pair_lt hux a.isLt)]
  have hf1 : (u.val * N + x.val) * b + a.val =
      (u.val * N + x.val) * (mcDecodeRankStage b).outLen N + a.val := by rw [hDecOut]
  rw [hf1, StageSpec.eval_fanout (fun M ↦ M * M) _ _ _ N _ hux (by rw [hDecOut]; exact a.isLt)]
  have hInO :
      (mcElemAtRankPreStage b).eval N y
        ((u.val * N + x.val) * (1 + zmodWidth (b + 1)) + 0) =
      y (mcPermBitsLen N + (u.val * N + x.val)) := by
    have hltP := mc_pair_lt hux (by omega : 0 < 1 + zmodWidth (b + 1))
    unfold mcElemAtRankPreStage
    rw [StageSpec.eval_seq _ _ _ N y (by
        rw [StageSpec.outLen_rewireConst]; exact hltP),
      StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N _ hltP]
    simp only [mc_mul_add_div (by omega : 0 < 1 + zmodWidth (b + 1)),
      mc_mul_add_mod (by omega : 0 < 1 + zmodWidth (b + 1)), ↓reduceIte,
      show u.val * N + x.val < N * N + N * N * zmodWidth (b + 1) by omega]
    rw [StageSpec.eval_par _ _ _ N y (by rw [StageSpec.outLen_rewireConst]; omega)]
    simp only [StageSpec.outLen_rewireConst, hux, ↓reduceIte]
    rw [StageSpec.eval_rewireConst mcOrbitOutLen (fun M ↦ M * M) _ _ _ _ _ _ _ N y hux]
    simp only [show mcPermBitsLen N + (u.val * N + x.val) < mcOrbitOutLen N by
      rw [mcOrbitOutLen_eq]; omega, ↓reduceIte]
  have hRankBit (t : ℕ) (ht : t < zmodWidth (b + 1)) :
      (mcElemAtRankPreStage b).eval N y
        ((u.val * N + x.val) * (1 + zmodWidth (b + 1)) + (1 + t)) =
      (min (orbitRank G u x) b).testBit t := by
    have hltP := mc_pair_lt hux (show 1 + t < 1 + zmodWidth (b + 1) by omega)
    unfold mcElemAtRankPreStage
    rw [StageSpec.eval_seq _ _ _ N y (by
        rw [StageSpec.outLen_rewireConst]; exact hltP),
      StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N _ hltP]
    simp only [mc_mul_add_div (show 1 + t < 1 + zmodWidth (b + 1) by omega),
      mc_mul_add_mod (show 1 + t < 1 + zmodWidth (b + 1) by omega),
      show 1 + t ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have hloc := mc_pair_lt hux ht
    simp only [show N * N + (u.val * N + x.val) * zmodWidth (b + 1) + t <
      N * N + N * N * zmodWidth (b + 1) by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        StageSpec.outLen_treeFold]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬(N * N + (u.val * N + x.val) * zmodWidth (b + 1) + t < N * N) by omega, ↓reduceIte,
      show N * N + (u.val * N + x.val) * zmodWidth (b + 1) + t - N * N =
        (u.val * N + x.val) * zmodWidth (b + 1) + t by omega]
    rw [StageSpec.eval_seq _ _ _ N y (by
      rw [StageSpec.outLen_fanout, StageSpec.outLen_treeFold]; exact hloc)]
    have hmax := budget_max2 budget_id_nat
    have hD_pos : ∀ M, 1 ≤ Nat.clog 2 (max 2 M) :=
      fun M ↦ Nat.clog_pos one_lt_two (by omega : 1 < max 2 M)
    have hD_space := budget_clog2 hmax
    have hP_poly := poly_pow2Clog2_max2 poly_id_nat
    have hP_space := budget_powClog2 hmax
    have hf2 : (u.val * N + x.val) * zmodWidth (b + 1) + t =
        (u.val * N + x.val) *
          (StageSpec.treeFold (fun _ ↦ zmodWidth (b + 1)) (fun M ↦ Nat.clog 2 (max 2 M))
            (satAddStage b) (poly_const _) (budget_const _) hD_pos hD_space hP_poly hP_space
            (by unfold satAddStage; rw [StageSpec.inLen_ofTruthTable])
            (by unfold satAddStage; rw [StageSpec.outLen_ofTruthTable])).outLen N + t := by
      rw [StageSpec.outLen_treeFold]
    rw [hf2, StageSpec.eval_fanout (fun M ↦ M * M) _ _ _ N _ hux
      (by rw [StageSpec.outLen_treeFold]; exact ht)]
    let op : Fin (b + 1) → Fin (b + 1) → Fin (b + 1) :=
      fun p q ↦ ⟨min (p.val + q.val) b, by omega⟩
    let encF : Fin (b + 1) → ℕ → Bool := fun p i ↦ p.val.testBit i
    let combF : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun y₁ y₂ j ↦
      let a1 := ∑ i ∈ Finset.range (zmodWidth (b + 1)), if y₁ i then 2 ^ i else 0
      let c1 := ∑ i ∈ Finset.range (zmodWidth (b + 1)), if y₂ i then 2 ^ i else 0
      (min (a1 + c1) b).testBit j
    rw [StageSpec.eval_treeFold (fun _ ↦ zmodWidth (b + 1)) (fun M ↦ Nat.clog 2 (max 2 M))
      (satAddStage b) (poly_const _) (budget_const _) hD_pos hD_space hP_poly hP_space _ _
      N _ combF
      (fun y₁ y₂ i hi ↦ by
        unfold satAddStage
        rw [StageSpec.eval_ofTruthTable _ N _ hi]
        dsimp only [combF]
        congr 1; congr 1; congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' := Finset.mem_range.mp hk
          simp [hk']
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' := Finset.mem_range.mp hk
          simp [hk', show ¬(zmodWidth (b + 1) + k < zmodWidth (b + 1)) by omega]) ht]
    let vals : ℕ → Fin (b + 1) := fun w ↦
      if h : w < x.val ∧ y (mcPermBitsLen N + (u.val * N + w)) = true then
        ⟨min 1 b, by omega⟩
      else ⟨0, Nat.succ_pos b⟩
    rw [treeReduce_eq_foldl op ⟨0, Nat.succ_pos b⟩
      (fun p q r ↦ Fin.ext (by dsimp only [op]; omega))
      (fun p ↦ Fin.ext (by dsimp only [op]; omega))
      (fun p ↦ Fin.ext (by dsimp only [op]; omega))
      (zmodWidth (b + 1)) D encF combF
      (fun x₁ x₂ p q h1 h2 i _ ↦ by
        dsimp only [combF, encF, op]
        have ha1 : (∑ k ∈ Finset.range (zmodWidth (b + 1)), if x₁ k then 2 ^ k else 0) = p.val := by
          rw [show (∑ k ∈ Finset.range (zmodWidth (b + 1)), if x₁ k then 2 ^ k else 0) =
              ∑ k ∈ Finset.range (zmodWidth (b + 1)), if p.val.testBit k then 2 ^ k else 0 from
            Finset.sum_congr rfl fun k hk ↦ by rw [h1 k (Finset.mem_range.mp hk)]]
          exact sum_range_testBit_eq (by omega)
        have hc1 : (∑ k ∈ Finset.range (zmodWidth (b + 1)), if x₂ k then 2 ^ k else 0) = q.val := by
          rw [show (∑ k ∈ Finset.range (zmodWidth (b + 1)), if x₂ k then 2 ^ k else 0) =
              ∑ k ∈ Finset.range (zmodWidth (b + 1)), if q.val.testBit k then 2 ^ k else 0 from
            Finset.sum_congr rfl fun k hk ↦ by rw [h2 k (Finset.mem_range.mp hk)]]
          exact sum_range_testBit_eq (by omega)
        rw [ha1, hc1])
      vals _
      (fun w hw i hi ↦ by
        rw [StageSpec.inLen_treeFold]
        have hrem_lt : w * zmodWidth (b + 1) + i <
            2 ^ Nat.clog 2 (max 2 N) * zmodWidth (b + 1) := mc_pair_lt hw hi
        have htot_lt := mc_pair_lt hux hrem_lt
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N y htot_lt]
        simp only [show N ≠ 0 by omega, ↓reduceIte, mc_mul_add_div hrem_lt, mc_mul_add_mod hrem_lt,
          mc_mul_add_div x.isLt, mc_mul_add_mod x.isLt, mc_mul_add_div hi, mc_mul_add_mod hi]
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hwx : w < x.val
          · have hltO : mcPermBitsLen N + (u.val * N + w) < mcOrbitOutLen N := by
              have := mc_pair_lt u.isLt (lt_trans hwx x.isLt); rw [mcOrbitOutLen_eq]; omega
            simp only [hwx, and_self, ↓reduceIte, hltO, vals, encF]
            cases hyw : y (mcPermBitsLen N + (u.val * N + w))
            · simp
            · have hb1 : 1 ≤ b := by have := a.isLt; omega
              simp [min_eq_left hb1]
          · simp only [hwx, and_false, ↓reduceIte, lt_self_iff_false,
              show mcOrbitOutLen N ≠ mcOrbitOutLen N + 1 by omega, vals, encF]
            simp
        · simp only [hi0, false_and, ↓reduceIte, lt_self_iff_false,
            show mcOrbitOutLen N ≠ mcOrbitOutLen N + 1 by omega, vals, encF]
          split_ifs with h
          · have hb1 : 1 ≤ b := by have := a.isLt; omega
            dsimp only
            rw [min_eq_left hb1]
            cases i with
            | zero => exact absurd rfl hi0
            | succ k => simp [Nat.testBit_succ]
          · simp)
      D le_rfl 0 (by simp) t ht]
    have hfold_val : ∀ (l : List ℕ) (init : Fin (b + 1)),
        ((l.map vals).foldl op init).val =
          min (init.val + (l.filter fun w ↦ decide (w < x.val ∧
            y (mcPermBitsLen N + (u.val * N + w)) = true)).length) b := by
      intro l
      induction l with
      | nil => intro init; simp; omega
      | cons w tl ih =>
        intro init
        rw [List.map_cons, List.foldl_cons, ih]
        dsimp only [op, vals]
        have hb1 : 1 ≤ b := by have := a.isLt; omega
        by_cases h : w < x.val ∧ y (mcPermBitsLen N + (u.val * N + w)) = true
        · simp [h, min_eq_left hb1]; omega
        · simp [h]; omega
    dsimp only [encF]
    rw [show ((List.range (2 ^ D)).map fun k ↦ vals (0 * 2 ^ D + k)) =
        (List.range (2 ^ D)).map vals by simp, hfold_val, Nat.zero_add]
    congr 2
    have hnodup : ((List.range (2 ^ D)).filter fun w ↦ decide (w < x.val ∧
        y (mcPermBitsLen N + (u.val * N + w)) = true)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup, orbitRank_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ (⟨w, by
      have hw := List.mem_filter.mp (List.mem_toFinset.mp ‹_›)
      have := (decide_eq_true_eq.mp hw.2).1; omega⟩ : Fin N)) ?_ ?_ ?_
    · intro w hw
      have hw' := List.mem_filter.mp (List.mem_toFinset.mp hw)
      have hcond := decide_eq_true_eq.mp hw'.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1, ?_⟩
      exact (hy u ⟨w, by omega⟩).mp hcond.2
    · intro w₁ _ w₂ _ h; exact congrArg Fin.val h
    · intro w hw
      have hcond := (Finset.mem_filter.mp hw).2
      refine ⟨w.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr
        (lt_of_lt_of_le w.isLt hN_le_P), decide_eq_true_eq.mpr ⟨hcond.1, (hy u w).mpr hcond.2⟩⟩),
        Fin.ext rfl⟩
  rw [hDecIn]
  unfold mcDecodeRankStage
  rw [StageSpec.eval_ofTruthTable _ N _ a.isLt]
  dsimp only
  rw [Bool.and_eq_true, decide_eq_true_eq, hInO, hy u x]
  have hsum_eq :
      (∑ i ∈ Finset.range (zmodWidth (b + 1)),
        if h : i < zmodWidth (b + 1) then
          (if (mcElemAtRankPreStage b).eval N y
              ((u.val * N + x.val) * (1 + zmodWidth (b + 1)) + (1 + i))
          then 2 ^ i else 0)
        else 0) = min (orbitRank G u x) b := by
    have h1 :
        (∑ i ∈ Finset.range (zmodWidth (b + 1)),
          if h : i < zmodWidth (b + 1) then
            (if (mcElemAtRankPreStage b).eval N y
                ((u.val * N + x.val) * (1 + zmodWidth (b + 1)) + (1 + i))
            then 2 ^ i else 0)
          else 0) =
        ∑ i ∈ Finset.range (zmodWidth (b + 1)),
          if (min (orbitRank G u x) b).testBit i then 2 ^ i else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      simp [hi', hRankBit i hi']
    rw [h1, sum_range_testBit_eq (by omega)]
  rw [hsum_eq]
  constructor
  · rintro ⟨hx, hmin⟩
    have hlt : orbitRank G u x < b :=
      lt_of_lt_of_le (orbitRank_lt_orbitSize G hx) (by
        rw [orbitSize_eq_natCard]; exact isBoundedPermGroup_iff.mp hG u)
    rw [min_eq_left hlt.le] at hmin
    exact ⟨hx, hmin⟩
  · rintro ⟨hx, hrank⟩
    refine ⟨hx, ?_⟩
    rw [hrank, min_eq_left a.isLt.le]

/-- Pre-stage for `mcPresOrbitsStage`: computes implication bit per `(u, x, z)`. -/
private def mcPresOrbitsPreStage : StageSpec :=
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  have hN3_poly := poly_mul hN2_poly poly_id_nat
  have hN3_space := budget_natMul hN2_space budget_id_nat
  let gather := StageSpec.rewireConst mcOrbitOutLen (fun N ↦ N * N * N * 3)
    (fun q ↦
      let N := q.1
      let idx := q.2
      if N = 0 then mcOrbitOutLen N
      else
        let uxy := idx / 3
        let s := idx % 3
        let ux := uxy / N
        let y := uxy % N
        let u := ux / N
        let x := ux % N
        if s = 0 then mcPermBitsLen N + (u * N + x)
        else if s = 1 then N * (N * N) + x * N + y
        else mcPermBitsLen N + (u * N + y))
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with hN0 hs0 hs1
      · omega
      · have huxy : idx / 3 < N * N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have hux : idx / 3 / N < N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ huxy)
        have hu : idx / 3 / N / N < N := Nat.div_lt_of_lt_mul hux
        have hx : idx / 3 / N % N < N := Nat.mod_lt _ (by omega)
        have := mc_pair_lt hu hx; rw [mcOrbitOutLen_eq]; omega
      · have huxy : idx / 3 < N * N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have hux : idx / 3 / N < N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ huxy)
        have hx : idx / 3 / N % N < N := Nat.mod_lt _ (by omega)
        have hy : idx / 3 % N < N := Nat.mod_lt _ (by omega)
        have := mc_pair_lt (show N < N + 1 by omega) (mc_pair_lt hx hy)
        rw [mcOrbitOutLen_eq, mcPermBitsLen_eq]; omega
      · have huxy : idx / 3 < N * N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have hux : idx / 3 / N < N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ huxy)
        have hu : idx / 3 / N / N < N := Nat.div_lt_of_lt_mul hux
        have hy : idx / 3 % N < N := Nat.mod_lt _ (by omega)
        have := mc_pair_lt hu hy; rw [mcOrbitOutLen_eq]; omega)
    poly_mcOrbitOutLen (poly_mul hN3_poly (poly_const 3))
    budget_mcOrbitOutLen (budget_natMul hN3_space (budget_const 3))
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hOut := budget_comp_linear budget_mcOrbitOutLen hN
      have hPerm := budget_comp_linear budget_mcPermBitsLen hN
      have huxy := budget_natDiv hidx (budget_const 3)
      have hs := budget_natMod hidx (budget_const 3)
      have hux := budget_natDiv huxy hN
      have hy := budget_natMod huxy hN
      have hu := budget_natDiv hux hN
      have hx := budget_natMod hux hN
      have hN2 := budget_natMul hN hN
      have h0 := budget_natAdd hPerm (budget_natAdd (budget_natMul hu hN) hx)
      have h1 := budget_natAdd (budget_natAdd (budget_natMul hN hN2) (budget_natMul hx hN)) hy
      have h2 := budget_natAdd hPerm (budget_natAdd (budget_natMul hu hN) hy)
      have hnz := budget_ite (budget_natEq hs (budget_const 0)) h0
        (budget_ite (budget_natEq hs (budget_const 1)) h1 h2)
      exact (budget_ite (budget_natEq hN (budget_const 0)) hOut hnz).of_enc_eq fun q ↦ by
        congr 1; simp only [decide_eq_true_eq])
  let impGate := StageSpec.ofTruthTable (wIn := 3) (wOut := 1) fun v _ ↦
    !(v ⟨0, by omega⟩ && v ⟨1, by omega⟩) || v ⟨2, by omega⟩
  let imps := impGate.fanout (fun N ↦ N * N * N) hN3_poly hN3_space
  gather.seq imps (by
    dsimp only [gather, imps, impGate]
    rw [StageSpec.inLen_fanout, StageSpec.inLen_ofTruthTable, StageSpec.outLen_rewireConst])

/-- `O(log N)`-depth stage checking whether `target` preserves every `G`-orbit. -/
private def mcPresOrbitsStage : StageSpec :=
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  have hN3_poly := poly_mul hN2_poly poly_id_nat
  have hN3_space := budget_natMul hN2_space budget_id_nat
  let allAnd := boolTreeStage false (fun N ↦ N * N * N) hN3_poly hN3_space
  mcPresOrbitsPreStage.seq allAnd (by
    dsimp only [allAnd]; unfold mcPresOrbitsPreStage
    rw [inLen_boolTreeStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
      StageSpec.outLen_ofTruthTable]
    funext N; ring)

private theorem inLen_mcPresOrbitsStage : mcPresOrbitsStage.inLen = mcOrbitOutLen := by
  unfold mcPresOrbitsStage; rw [StageSpec.inLen_seq]
  unfold mcPresOrbitsPreStage; rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

private theorem outLen_mcPresOrbitsStage : mcPresOrbitsStage.outLen = fun _ ↦ 1 := by
  unfold mcPresOrbitsStage; rw [StageSpec.outLen_seq, outLen_boolTreeStage]

private theorem depth_mcPresOrbitsStage_le :
    ∃ K : ℕ, ∀ N, mcPresOrbitsStage.depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Cimp, hCimp⟩ := StageSpec.depthBound_ofTruthTable
    (f := fun (v : Fin 3 → Bool) (_ : Fin 1) ↦
    !(v ⟨0, by omega⟩ && v ⟨1, by omega⟩) || v ⟨2, by omega⟩)
  obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
  refine ⟨1 + Cimp + 2 + 4 * (Cand + 1), fun N ↦ ?_⟩
  unfold mcPresOrbitsStage
  rw [StageSpec.depthBound_seq, depthBound_boolTreeStage]
  unfold mcPresOrbitsPreStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst,
    StageSpec.depthBound_fanout, hCimp N]
  simp only [Bool.false_eq_true, ↓reduceIte, hCand N]
  have hclog : Nat.clog 2 (max 2 (N * N * N)) ≤ 4 * (Nat.log 2 N + 1) := by
    have hpow : max 2 (N * N * N) ≤ 2 ^ (4 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two N
      have h3 : N * N * N ≤ 2 ^ (3 * (Nat.log 2 N + 1)) := by
        calc N * N * N ≤ 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul hlt.le hlt.le) hlt.le
          _ = 2 ^ (3 * (Nat.log 2 N + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      exact max_le (le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
        (h3.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.clog_le_of_le_pow hpow
  have hmul := Nat.mul_le_mul_right (Cand + 1) hclog
  have hstep : 4 * (Nat.log 2 N + 1) * (Cand + 1) = 4 * (Cand + 1) * (Nat.log 2 N + 1) := by ring
  have hCimp' : Cimp ≤ Cimp * (Nat.log 2 N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc 1 + Cimp + (1 + (1 + Nat.clog 2 (max 2 (N * N * N)) * (Cand + 1)))
      ≤ 1 + Cimp + 2 + 4 * (Cand + 1) * (Nat.log 2 N + 1) := by omega
    _ ≤ (1 + Cimp + 2 + 4 * (Cand + 1)) * (Nat.log 2 N + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

private theorem eval_mcPresOrbitsStage {N : ℕ} (y : ℕ → Bool)
    (G : Subgroup (Equiv.Perm (Fin N))) (τ : Equiv.Perm (Fin N))
    (htau : ∀ x z : Fin N, y (N * (N * N) + x.val * N + z.val) = decide (τ x = z))
    (hy : ∀ u v : Fin N, y (mcPermBitsLen N + (u.val * N + v.val)) = true ↔ v ∈ permOrbit G u) :
    mcPresOrbitsStage.eval N y 0 = true ↔
      ∀ u x : Fin N, x ∈ permOrbit G u → τ x ∈ permOrbit G u := by
  unfold mcPresOrbitsStage
  rw [StageSpec.eval_seq _ _ _ N y (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one),
    eval_boolTreeStage_and]
  have hcell (u x z : Fin N) :
      mcPresOrbitsPreStage.eval N y ((u.val * N + x.val) * N + z.val) = true ↔
        (x ∈ permOrbit G u ∧ τ x = z → z ∈ permOrbit G u) := by
    have hNpos : 0 < N := by have := u.isLt; omega
    have hux := mc_pair_lt u.isLt x.isLt
    have huxz := mc_pair_lt hux z.isLt
    unfold mcPresOrbitsPreStage
    rw [StageSpec.eval_seq _ _ _ N y (by
      rw [StageSpec.outLen_fanout, StageSpec.outLen_ofTruthTable]; dsimp only; omega)]
    have hf : (u.val * N + x.val) * N + z.val =
        ((u.val * N + x.val) * N + z.val) *
          (StageSpec.ofTruthTable (wIn := 3) (wOut := 1)
            (fun v _ ↦ !(v ⟨0, by omega⟩ && v ⟨1, by omega⟩) || v ⟨2, by omega⟩)).outLen N + 0 := by
      rw [StageSpec.outLen_ofTruthTable]; ring
    rw [hf, StageSpec.eval_fanout (fun M ↦ M * M * M) _ _ _ N _ huxz
      (by rw [StageSpec.outLen_ofTruthTable]; exact Nat.zero_lt_one)]
    rw [StageSpec.eval_ofTruthTable _ N _ (by omega : 0 < 1)]
    dsimp only
    rw [StageSpec.inLen_ofTruthTable]
    have h0 := mc_pair_lt huxz (by omega : 0 < 3)
    have h1 := mc_pair_lt huxz (by omega : 1 < 3)
    have h2 := mc_pair_lt huxz (by omega : 2 < 3)
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N y h0,
      StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N y h1,
      StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N y h2]
    have hltO1 : mcPermBitsLen N + (u.val * N + x.val) < mcOrbitOutLen N := by
      rw [mcOrbitOutLen_eq]; omega
    have hltO2 : mcPermBitsLen N + (u.val * N + z.val) < mcOrbitOutLen N := by
      have := mc_pair_lt u.isLt z.isLt; rw [mcOrbitOutLen_eq]; omega
    have hltT : N * (N * N) + x.val * N + z.val < mcOrbitOutLen N := by
      have := mc_pair_lt (show N < N + 1 by omega) (mc_pair_lt x.isLt z.isLt)
      rw [mcOrbitOutLen_eq, mcPermBitsLen_eq]; omega
    simp only [show N ≠ 0 by omega, ↓reduceIte,
      mc_mul_add_div (by omega : 0 < 3), mc_mul_add_mod (by omega : 0 < 3),
      mc_mul_add_div (by omega : 1 < 3), mc_mul_add_mod (by omega : 1 < 3),
      mc_mul_add_div (by omega : 2 < 3), mc_mul_add_mod (by omega : 2 < 3),
      Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      mc_mul_add_div z.isLt, mc_mul_add_mod z.isLt, mc_mul_add_div x.isLt, mc_mul_add_mod x.isLt,
      hltO1, hltO2, hltT, htau x z]
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      decide_eq_true_eq, hy u x, hy u z]
    tauto
  constructor
  · intro hall u x hx
    exact (hcell u x (τ x)).mp (hall _ (mc_pair_lt (mc_pair_lt u.isLt x.isLt) (τ x).isLt)) ⟨hx, rfl⟩
  · intro hpres k hk
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | h
      · simp at hk
      · exact h
    have hux : k / N < N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk)
    let u : Fin N := ⟨k / N / N, Nat.div_lt_of_lt_mul hux⟩
    let x : Fin N := ⟨k / N % N, Nat.mod_lt _ hNpos⟩
    let z : Fin N := ⟨k % N, Nat.mod_lt _ hNpos⟩
    have hk_eq : k = (u.val * N + x.val) * N + z.val := by
      dsimp only [u, x, z]
      have h1 : k / N / N * N + k / N % N = k / N := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [h1, Nat.mul_comm]; exact (Nat.div_add_mod k N).symm
    rw [hk_eq, hcell u x z]
    rintro ⟨hx, htx⟩
    rw [← htx]
    exact hpres u x hx

/-- Combined output length of Stage 2 (`mcRepRankPresStage`):
`(N + 1) * N^2` (perms) + `N` (`isRep`) + `N^2 * b` (`elemAtRank`) + `1` (`presOrbits`). -/
def mcStage2OutLen (b N : ℕ) : ℕ :=
  mcPermBitsLen N + N + N * N * b + 1

theorem mcStage2OutLen_eq (b N : ℕ) :
    mcStage2OutLen b N = mcPermBitsLen N + N + N * N * b + 1 := by rfl

theorem poly_mcStage2OutLen (b : ℕ) : ∃ d, ∀ N, mcStage2OutLen b N ≤ (N + 2) ^ d :=
  poly_add (poly_add (poly_add poly_mcPermBitsLen poly_id_nat)
    (poly_mul (poly_mul poly_id_nat poly_id_nat) (poly_const b))) (poly_const 1)

theorem budget_mcStage2OutLen (b : ℕ) :
    ComputableInSpace (mcStage2OutLen b) encNat encNat fun N ↦ (encNat N).length :=
  budget_natAdd (budget_natAdd (budget_natAdd budget_mcPermBitsLen budget_id_nat)
    (budget_natMul (budget_natMul budget_id_nat budget_id_nat) (budget_const b))) (budget_const 1)

/-- Stage 2: from `mcOrbitOutLen N` compute `(perms, isRep, elemAtRank, presOrbits)`. -/
def mcRepRankPresStage (b : ℕ) : StageSpec :=
  let keepPerms := StageSpec.rewireConst mcOrbitOutLen mcPermBitsLen (fun q ↦ q.2)
    (fun N j hj ↦ by rw [mcOrbitOutLen_eq]; omega)
    poly_mcOrbitOutLen poly_mcPermBitsLen budget_mcOrbitOutLen budget_mcPermBitsLen
    (ComputableInSpace.snd encNat encNat)
  let s1 := keepPerms.par mcIsRepStage (by
    dsimp only [keepPerms]; rw [StageSpec.inLen_rewireConst, inLen_mcIsRepStage])
  let s2 := s1.par (mcElemAtRankStage b) (by
    dsimp only [s1, keepPerms]
    rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst, inLen_mcElemAtRankStage])
  s2.par mcPresOrbitsStage (by
    dsimp only [s2, s1, keepPerms]
    rw [StageSpec.inLen_par, StageSpec.inLen_par, StageSpec.inLen_rewireConst,
      inLen_mcPresOrbitsStage])

theorem inLen_mcRepRankPresStage (b : ℕ) : (mcRepRankPresStage b).inLen = mcOrbitOutLen := by
  unfold mcRepRankPresStage
  rw [StageSpec.inLen_par, StageSpec.inLen_par, StageSpec.inLen_par, StageSpec.inLen_rewireConst]

theorem outLen_mcRepRankPresStage (b : ℕ) : (mcRepRankPresStage b).outLen = mcStage2OutLen b := by
  unfold mcRepRankPresStage
  rw [StageSpec.outLen_par, StageSpec.outLen_par, StageSpec.outLen_par,
    StageSpec.outLen_rewireConst,
    outLen_mcIsRepStage, outLen_mcElemAtRankStage, outLen_mcPresOrbitsStage]
  rfl

theorem depth_mcRepRankPresStage_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcRepRankPresStage b).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨K1, hK1⟩ := depth_mcIsRepStage_le
  obtain ⟨K2, hK2⟩ := depth_mcElemAtRankStage_le b
  obtain ⟨K3, hK3⟩ := depth_mcPresOrbitsStage_le
  refine ⟨max (max (max 1 K1) K2) K3, fun N ↦ ?_⟩
  unfold mcRepRankPresStage
  rw [StageSpec.depthBound_par, StageSpec.depthBound_par, StageSpec.depthBound_par,
    StageSpec.depthBound_rewireConst]
  have hL : 1 ≤ max (max (max 1 K1) K2) K3 * (Nat.log 2 N + 1) :=
    (le_trans (le_max_left 1 K1) (le_trans (le_max_left _ K2) (le_max_left _ K3))).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have h1 : mcIsRepStage.depthBound N ≤ max (max (max 1 K1) K2) K3 * (Nat.log 2 N + 1) :=
    (hK1 N).trans (Nat.mul_le_mul_right _
      (le_trans (le_max_right 1 K1) (le_trans (le_max_left _ K2) (le_max_left _ K3))))
  have h2 : (mcElemAtRankStage b).depthBound N ≤ max (max (max 1 K1) K2) K3 * (Nat.log 2 N + 1) :=
    (hK2 N).trans (Nat.mul_le_mul_right _ (le_trans (le_max_right _ K2) (le_max_left _ K3)))
  have h3 : mcPresOrbitsStage.depthBound N ≤ max (max (max 1 K1) K2) K3 * (Nat.log 2 N + 1) :=
    (hK3 N).trans (Nat.mul_le_mul_right _ (le_max_right _ K3))
  exact max_le (max_le (max_le hL h1) h2) h3

theorem eval_mcRepRankPresStage {b N : ℕ} (y : ℕ → Bool)
    (G : Subgroup (Equiv.Perm (Fin N))) (hG : IsBoundedPermGroup b G) (τ : Equiv.Perm (Fin N))
    (htau : ∀ x z : Fin N, y (N * (N * N) + x.val * N + z.val) = decide (τ x = z))
    (hy : ∀ u v : Fin N, y (mcPermBitsLen N + (u.val * N + v.val)) = true ↔ v ∈ permOrbit G u) :
    (∀ k < mcPermBitsLen N, (mcRepRankPresStage b).eval N y k = y k) ∧
    (∀ u : Fin N, (mcRepRankPresStage b).eval N y (mcPermBitsLen N + u.val) = isOrbitRep G u) ∧
    (∀ (u x : Fin N) (a : Fin b),
      (mcRepRankPresStage b).eval N y (mcPermBitsLen N + N + ((u.val * N + x.val) * b + a.val)) =
        true ↔ x ∈ permOrbit G u ∧ orbitRank G u x = a.val) ∧
    ((mcRepRankPresStage b).eval N y (mcPermBitsLen N + N + N * N * b) = true ↔
      ∀ u x : Fin N, x ∈ permOrbit G u → τ x ∈ permOrbit G u) := by
  refine ⟨fun k hk ↦ ?_, fun u ↦ ?_, fun u x a ↦ ?_, ?_⟩
  · unfold mcRepRankPresStage
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_par, StageSpec.outLen_par, StageSpec.outLen_rewireConst]
      dsimp only; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst,
      show k < mcPermBitsLen N + mcIsRepStage.outLen N + (mcElemAtRankStage b).outLen N by omega,
      ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst]; dsimp only; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst,
      show k < mcPermBitsLen N + mcIsRepStage.outLen N by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ N y (by rw [StageSpec.outLen_rewireConst]; omega)]
    simp only [StageSpec.outLen_rewireConst, hk, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N y hk]
    simp only [show k < mcOrbitOutLen N by rw [mcOrbitOutLen_eq]; omega, ↓reduceIte]
  · unfold mcRepRankPresStage
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_par, StageSpec.outLen_par, StageSpec.outLen_rewireConst,
        outLen_mcIsRepStage]; dsimp only [id]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcIsRepStage, id,
      show mcPermBitsLen N + u.val < mcPermBitsLen N + N + (mcElemAtRankStage b).outLen N by omega,
      ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcIsRepStage]
      dsimp only [id]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcIsRepStage, id,
      show mcPermBitsLen N + u.val < mcPermBitsLen N + N by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_rewireConst, outLen_mcIsRepStage]; dsimp only [id]; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬(mcPermBitsLen N + u.val < mcPermBitsLen N) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact eval_mcIsRepStage y G hy u
  · have hloc := mc_pair_lt (mc_pair_lt u.isLt x.isLt) a.isLt
    unfold mcRepRankPresStage
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_par, StageSpec.outLen_par, StageSpec.outLen_rewireConst,
        outLen_mcIsRepStage, outLen_mcElemAtRankStage]; dsimp only [id]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcIsRepStage,
      outLen_mcElemAtRankStage, id,
      show mcPermBitsLen N + N + ((u.val * N + x.val) * b + a.val) <
        mcPermBitsLen N + N + N * N * b by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcIsRepStage,
        outLen_mcElemAtRankStage]; dsimp only [id]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcIsRepStage, id,
      show ¬(mcPermBitsLen N + N + ((u.val * N + x.val) * b + a.val) <
        mcPermBitsLen N + N) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact eval_mcElemAtRankStage y G hG hy u x a
  · unfold mcRepRankPresStage
    rw [StageSpec.eval_par _ _ _ N y (by
      rw [StageSpec.outLen_par, StageSpec.outLen_par, StageSpec.outLen_rewireConst,
        outLen_mcIsRepStage, outLen_mcElemAtRankStage, outLen_mcPresOrbitsStage]
      dsimp only [id]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcIsRepStage,
      outLen_mcElemAtRankStage, id, lt_self_iff_false, ↓reduceIte, Nat.sub_self]
    exact eval_mcPresOrbitsStage y G τ htau hy

end McKenzieCookRank

end Papers.arxiv_0909_5313
