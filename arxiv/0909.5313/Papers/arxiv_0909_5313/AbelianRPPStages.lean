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

public import Papers.arxiv_0909_5313.AbelianRPPHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import Mathlib.Tactic.Ring

/-!
# Parallel Selection Wiring Stages for Abelian Remote Point Algorithms

This module provides four reusable logspace-uniform `O(log n)`-depth `StageSpec` combinators used
by the parallel Abelian Remote Point Problem engine in `AbelianRPPBlock.lean`:

## Main definitions
* `rppPairAndOrStage`: pairwise `AND` followed by fan-in `OR` reduction across `M n` masks.
* `rppPairAndNotStage`: pointwise `a && !b` filter across `K n` candidates.
* `rppOwnerBroadcastStage`: routes per-block winning-candidate indicators to owning coordinates.
* `rppInterleaveMuxStage`: interleaves flags with fixed-width payloads and selects the first valid
  payload per coordinate via `leftMuxTreeStage`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Helper Wiring Stages for Parallel Candidate Selection -/

section RPPWiringStages

/-- 2-input gate `(a, b) ↦ a && !b`. -/
private def andNotGate : StageSpec :=
  StageSpec.ofTruthTable (wIn := 2) (wOut := 1) fun v _ ↦ v 0 && !v 1

private theorem inLen_andNotGate : andNotGate.inLen = fun _ ↦ 2 := by
  unfold andNotGate; rw [StageSpec.inLen_ofTruthTable]

private theorem outLen_andNotGate : andNotGate.outLen = fun _ ↦ 1 := by
  unfold andNotGate; rw [StageSpec.outLen_ofTruthTable]

private theorem depthBound_andNotGate : ∃ C : ℕ, ∀ n, andNotGate.depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

private theorem eval_andNotGate (n : ℕ) (x : ℕ → Bool) :
    andNotGate.eval n x 0 = (x 0 && !x 1) := by
  unfold andNotGate
  rw [StageSpec.eval_ofTruthTable _ n x Nat.zero_lt_one]
  rfl

/-- `O(log n)`-depth stage taking `(u, v)` of width `K n * M n + K n * M n` and outputting for
each `k < K n` the disjunction `∃ m < M n, u (k * M n + m) ∧ v (k * M n + m)`. -/
def rppPairAndOrStage (K M : ℕ → ℕ)
    (hK_poly : ∃ d, ∀ n, K n ≤ (n + 2) ^ d)
    (hK_space : ComputableInSpace K encNat encNat fun n ↦ (encNat n).length)
    (hM_poly : ∃ d, ∀ n, M n ≤ (n + 2) ^ d)
    (hM_space : ComputableInSpace M encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let KM : ℕ → ℕ := fun n ↦ K n * M n
  have hKM_poly := poly_mul hK_poly hM_poly
  have hKM_space := budget_natMul hK_space hM_space
  let gather := StageSpec.rewireConst (fun n ↦ KM n + KM n) (fun n ↦ KM n * 2)
    (fun q ↦ if q.2 % 2 = 0 then q.2 / 2 else KM q.1 + q.2 / 2)
    (fun n idx hidx ↦ by
      dsimp only
      have hq : idx / 2 < KM n := rpp_div_lt_left hidx
      split_ifs <;> omega)
    (poly_add hKM_poly hKM_poly) (poly_mul hKM_poly (poly_const 2))
    (budget_natAdd hKM_space hKM_space) (budget_natMul hKM_space (budget_const 2))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hq := budget_natDiv hidx (budget_const 2)
      have hr := budget_natMod hidx (budget_const 2)
      have hKMp := budget_comp_linear hKM_space hn
      exact (budget_ite (budget_natIsZero hr) hq (budget_natAdd hKMp hq)).of_enc_eq fun q ↦ by
        simp only [decide_eq_true_eq, KM])
  let andAll := gather.seq (boolAndStage.fanout KM hKM_poly hKM_space) (by
    rw [StageSpec.inLen_fanout, inLen_boolAndStage, StageSpec.outLen_rewireConst])
  let orRows := (boolTreeStage true M hM_poly hM_space).fanout K hK_poly hK_space
  andAll.seq orRows (by
    dsimp only [andAll, orRows]
    rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
      outLen_boolAndStage]
    funext n; simp [KM])

/-- Input width of `rppPairAndOrStage`. -/
theorem inLen_rppPairAndOrStage (K M : ℕ → ℕ) (hKp hKs hMp hMs) :
    (rppPairAndOrStage K M hKp hKs hMp hMs).inLen = fun n ↦ K n * M n + K n * M n := by
  unfold rppPairAndOrStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

/-- Output width of `rppPairAndOrStage`. -/
theorem outLen_rppPairAndOrStage (K M : ℕ → ℕ) (hKp hKs hMp hMs) :
    (rppPairAndOrStage K M hKp hKs hMp hMs).outLen = K := by
  unfold rppPairAndOrStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolTreeStage]
  funext n; simp

/-- Logarithmic depth bound of `rppPairAndOrStage`. -/
theorem depth_rppPairAndOrStage_le (K M : ℕ → ℕ) (hKp hKs hMp hMs) :
    ∃ C : ℕ, ∀ n, (rppPairAndOrStage K M hKp hKs hMp hMs).depthBound n ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  obtain ⟨Kd, hKd⟩ := clog2_max2_le_const_mul_log hMp
  refine ⟨3 + Cand + Kd * (Cor + 1), fun n ↦ ?_⟩
  unfold rppPairAndOrStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst,
    StageSpec.depthBound_fanout, StageSpec.depthBound_fanout, depthBound_boolTreeStage, hCand n]
  simp only [↓reduceIte, hCor n]
  have h1 := Nat.mul_le_mul_right (Cor + 1) (hKd n)
  have h2 : 3 + Cand ≤ (3 + Cand) * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hassoc : Kd * (Nat.log 2 n + 1) * (Cor + 1) = Kd * (Cor + 1) * (Nat.log 2 n + 1) := by ring
  rw [Nat.add_mul]
  omega

/-- Semantics of `rppPairAndOrStage`. -/
theorem eval_rppPairAndOrStage (K M : ℕ → ℕ) (hKp hKs hMp hMs)
    (n : ℕ) (x : ℕ → Bool) {k : ℕ} (hk : k < K n) :
    (rppPairAndOrStage K M hKp hKs hMp hMs).eval n x k = true ↔
      ∃ m < M n, x (k * M n + m) = true ∧ x (K n * M n + (k * M n + m)) = true := by
  let KM (t : ℕ) := K t * M t
  unfold rppPairAndOrStage
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
  have hf : k = k * (boolTreeStage true M hMp hMs).outLen n + 0 := by
    rw [outLen_boolTreeStage]; ring
  conv_lhs => rw [hf]
  rw [StageSpec.eval_fanout K _ _ _ n _ hk
    (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one), inLen_boolTreeStage,
    eval_boolTreeStage_or]
  refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
  have hkm : k * M n + m < KM n := rpp_pair_lt hk hm
  have hkm' : k * M n + m < K n * M n := hkm
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_boolAndStage]; dsimp only [KM]; omega)]
  have hf2 : k * M n + m = (k * M n + m) * boolAndStage.outLen n + 0 := by
    rw [outLen_boolAndStage]; ring
  conv_lhs => rw [hf2]
  rw [StageSpec.eval_fanout KM _ _ _ n _ hkm
    (by rw [outLen_boolAndStage]; exact Nat.zero_lt_one), inLen_boolAndStage, eval_boolAndStage,
    Bool.and_eq_true]
  have h2 (r : ℕ) (hr : r < 2) : (k * M n + m) * 2 + r < KM n * 2 := rpp_pair_lt hkm hr
  rw [StageSpec.eval_rewireConst (fun t ↦ KM t + KM t) (fun t ↦ KM t * 2) _ _ _ _ _ _ _ n x
    (h2 0 (by omega)),
    StageSpec.eval_rewireConst (fun t ↦ KM t + KM t) (fun t ↦ KM t * 2) _ _ _ _ _ _ _ n x
    (h2 1 (by omega))]
  simp only [rpp_mul_add_div (by omega : 0 < 2), rpp_mul_add_mod (by omega : 0 < 2),
    rpp_mul_add_div (by omega : 1 < 2), rpp_mul_add_mod (by omega : 1 < 2),
    ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, KM,
    show k * M n + m < K n * M n + K n * M n by omega,
    show K n * M n + (k * M n + m) < K n * M n + K n * M n by omega]

/-- `O(1)`-depth stage taking `(u, v)` of width `K n + K n` and outputting `u k && !v k`. -/
def rppPairAndNotStage (K : ℕ → ℕ)
    (hK_poly : ∃ d, ∀ n, K n ≤ (n + 2) ^ d)
    (hK_space : ComputableInSpace K encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let gather := StageSpec.rewireConst (fun n ↦ K n + K n) (fun n ↦ K n * 2)
    (fun q ↦ if q.2 % 2 = 0 then q.2 / 2 else K q.1 + q.2 / 2)
    (fun n idx hidx ↦ by
      dsimp only
      have hq : idx / 2 < K n := rpp_div_lt_left hidx
      split_ifs <;> omega)
    (poly_add hK_poly hK_poly) (poly_mul hK_poly (poly_const 2))
    (budget_natAdd hK_space hK_space) (budget_natMul hK_space (budget_const 2))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hq := budget_natDiv hidx (budget_const 2)
      have hr := budget_natMod hidx (budget_const 2)
      have hKp := budget_comp_linear hK_space hn
      exact (budget_ite (budget_natIsZero hr) hq (budget_natAdd hKp hq)).of_enc_eq fun q ↦ by
        simp only [decide_eq_true_eq])
  gather.seq (andNotGate.fanout K hK_poly hK_space) (by
    rw [StageSpec.inLen_fanout, inLen_andNotGate, StageSpec.outLen_rewireConst])

/-- Input width of `rppPairAndNotStage`. -/
theorem inLen_rppPairAndNotStage (K : ℕ → ℕ) (hKp hKs) :
    (rppPairAndNotStage K hKp hKs).inLen = fun n ↦ K n + K n := by
  unfold rppPairAndNotStage; rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

/-- Output width of `rppPairAndNotStage`. -/
theorem outLen_rppPairAndNotStage (K : ℕ → ℕ) (hKp hKs) :
    (rppPairAndNotStage K hKp hKs).outLen = K := by
  unfold rppPairAndNotStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_andNotGate]
  funext n; simp

/-- Constant depth bound of `rppPairAndNotStage`. -/
theorem depth_rppPairAndNotStage_le (K : ℕ → ℕ) (hKp hKs) :
    ∃ C : ℕ, ∀ n, (rppPairAndNotStage K hKp hKs).depthBound n = C := by
  obtain ⟨Cg, hCg⟩ := depthBound_andNotGate
  refine ⟨1 + Cg, fun n ↦ ?_⟩
  unfold rppPairAndNotStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst, StageSpec.depthBound_fanout,
    hCg n]

/-- Semantics of `rppPairAndNotStage`. -/
theorem eval_rppPairAndNotStage (K : ℕ → ℕ) (hKp hKs)
    (n : ℕ) (x : ℕ → Bool) {k : ℕ} (hk : k < K n) :
    (rppPairAndNotStage K hKp hKs).eval n x k = (x k && !x (K n + k)) := by
  unfold rppPairAndNotStage
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_andNotGate]; dsimp only; omega)]
  have hf : k = k * andNotGate.outLen n + 0 := by rw [outLen_andNotGate]; ring
  conv_lhs => rw [hf]
  rw [StageSpec.eval_fanout K _ _ _ n _ hk
    (by rw [outLen_andNotGate]; exact Nat.zero_lt_one), inLen_andNotGate, eval_andNotGate]
  have h2 (r : ℕ) (hr : r < 2) : k * 2 + r < K n * 2 := rpp_pair_lt hk hr
  rw [StageSpec.eval_rewireConst (fun t ↦ K t + K t) (fun t ↦ K t * 2) _ _ _ _ _ _ _ n x
    (h2 0 (by omega)),
    StageSpec.eval_rewireConst (fun t ↦ K t + K t) (fun t ↦ K t * 2) _ _ _ _ _ _ _ n x
    (h2 1 (by omega))]
  simp only [rpp_mul_add_div (by omega : 0 < 2), rpp_mul_add_mod (by omega : 0 < 2),
    rpp_mul_add_div (by omega : 1 < 2), rpp_mul_add_mod (by omega : 1 < 2),
    ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
    show k < K n + K n by omega, show K n + k < K n + K n by omega]

/-- `O(log n)`-depth stage broadcasting block flags `goodBlk[i, s]` to coordinates `j < n` via
ownership indicator `isOwner[j, i]`: outputs `∃ i < B n, isOwner[j, i] ∧ goodBlk[i, s]`. -/
def rppOwnerBroadcastStage (B S : ℕ → ℕ)
    (hB_poly : ∃ d, ∀ n, B n ≤ (n + 2) ^ d)
    (hB_space : ComputableInSpace B encNat encNat fun n ↦ (encNat n).length)
    (hS_poly : ∃ d, ∀ n, S n ≤ (n + 2) ^ d)
    (hS_space : ComputableInSpace S encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  have hId_poly : ∃ d, ∀ n, n ≤ (n + 2) ^ d := ⟨1, fun _ ↦ by simp⟩
  have hId_space : ComputableInSpace id encNat encNat fun n ↦ (encNat n).length :=
    ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
  let NS (n : ℕ) := n * S n
  let NSB (n : ℕ) := n * S n * B n
  have hNS_poly := poly_mul hId_poly hS_poly
  have hNS_space := budget_natMul hId_space hS_space
  have hNSB_poly := poly_mul hNS_poly hB_poly
  have hNSB_space := budget_natMul hNS_space hB_space
  have hIn_poly := poly_add (poly_mul hId_poly hB_poly) (poly_mul hB_poly hS_poly)
  have hIn_space :=
    budget_natAdd (budget_natMul hId_space hB_space) (budget_natMul hB_space hS_space)
  let gather := StageSpec.rewireConst (fun n ↦ n * B n + B n * S n) (fun n ↦ NSB n * 2)
    (fun q ↦
      let n := q.1
      let idx := q.2
      let q1 := idx / 2
      let r := idx % 2
      let js := q1 / B n
      let i := q1 % B n
      let j := js / S n
      let s := js % S n
      if r = 0 then j * B n + i else n * B n + (i * S n + s))
    (fun n idx hidx ↦ by
      dsimp only
      have hq1 : idx / 2 < n * S n * B n := rpp_div_lt_left hidx
      have hBpos : 0 < B n := by
        by_contra h0; have hb0 : B n = 0 := by omega
        rw [hb0, Nat.mul_zero] at hq1; exact Nat.not_lt_zero _ hq1
      have hjs : idx / 2 / B n < n * S n := rpp_div_lt_left hq1
      have hi : idx / 2 % B n < B n := Nat.mod_lt _ hBpos
      have hSpos : 0 < S n := by
        by_contra h0; have hs0 : S n = 0 := by omega
        rw [hs0, Nat.mul_zero] at hjs; exact Nat.not_lt_zero _ hjs
      have hj : idx / 2 / B n / S n < n := rpp_div_lt_left hjs
      have hs : idx / 2 / B n % S n < S n := Nat.mod_lt _ hSpos
      split_ifs
      · have := rpp_pair_lt hj hi; omega
      · have := rpp_pair_lt hi hs; omega)
    hIn_poly (poly_mul hNSB_poly (poly_const 2)) hIn_space
    (budget_natMul hNSB_space (budget_const 2))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hBp := budget_comp_linear hB_space hn
      have hSp := budget_comp_linear hS_space hn
      have hq1 := budget_natDiv hidx (budget_const 2)
      have hr := budget_natMod hidx (budget_const 2)
      have hjs := budget_natDiv hq1 hBp
      have hi := budget_natMod hq1 hBp
      have hj := budget_natDiv hjs hSp
      have hs := budget_natMod hjs hSp
      have h0 := budget_natAdd (budget_natMul hj hBp) hi
      have h1 := budget_natAdd (budget_natMul hn hBp) (budget_natAdd (budget_natMul hi hSp) hs)
      exact (budget_ite (budget_natIsZero hr) h0 h1).of_enc_eq fun q ↦ by
        simp only [decide_eq_true_eq])
  let andAll := gather.seq (boolAndStage.fanout NSB hNSB_poly hNSB_space) (by
    rw [StageSpec.inLen_fanout, inLen_boolAndStage, StageSpec.outLen_rewireConst])
  andAll.seq ((boolTreeStage true B hB_poly hB_space).fanout NS hNS_poly hNS_space) (by
    dsimp only [andAll, NS, NSB]
    rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
      outLen_boolAndStage]
    funext n; simp)

/-- Input width of `rppOwnerBroadcastStage`. -/
theorem inLen_rppOwnerBroadcastStage (B S : ℕ → ℕ) (hBp hBs hSp hSs) :
    (rppOwnerBroadcastStage B S hBp hBs hSp hSs).inLen = fun n ↦ n * B n + B n * S n := by
  unfold rppOwnerBroadcastStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

/-- Output width of `rppOwnerBroadcastStage`. -/
theorem outLen_rppOwnerBroadcastStage (B S : ℕ → ℕ) (hBp hBs hSp hSs) :
    (rppOwnerBroadcastStage B S hBp hBs hSp hSs).outLen = fun n ↦ n * S n := by
  unfold rppOwnerBroadcastStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolTreeStage]
  funext n; simp

/-- Logarithmic depth bound of `rppOwnerBroadcastStage`. -/
theorem depth_rppOwnerBroadcastStage_le (B S : ℕ → ℕ) (hBp hBs hSp hSs) :
    ∃ C : ℕ, ∀ n,
      (rppOwnerBroadcastStage B S hBp hBs hSp hSs).depthBound n ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  obtain ⟨Kd, hKd⟩ := clog2_max2_le_const_mul_log hBp
  refine ⟨3 + Cand + Kd * (Cor + 1), fun n ↦ ?_⟩
  unfold rppOwnerBroadcastStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst,
    StageSpec.depthBound_fanout, StageSpec.depthBound_fanout, depthBound_boolTreeStage, hCand n]
  simp only [↓reduceIte, hCor n]
  have h1 := Nat.mul_le_mul_right (Cor + 1) (hKd n)
  have h2 : 3 + Cand ≤ (3 + Cand) * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hassoc : Kd * (Nat.log 2 n + 1) * (Cor + 1) = Kd * (Cor + 1) * (Nat.log 2 n + 1) := by ring
  rw [Nat.add_mul]
  omega

/-- Semantics of `rppOwnerBroadcastStage`. -/
theorem eval_rppOwnerBroadcastStage (B S : ℕ → ℕ) (hBp hBs hSp hSs)
    (n : ℕ) (x : ℕ → Bool) {j s : ℕ} (hj : j < n) (hs : s < S n) :
    (rppOwnerBroadcastStage B S hBp hBs hSp hSs).eval n x (j * S n + s) = true ↔
      ∃ i < B n, x (j * B n + i) = true ∧ x (n * B n + (i * S n + s)) = true := by
  have hjs : j * S n + s < n * S n := rpp_pair_lt hj hs
  unfold rppOwnerBroadcastStage
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
  have hf : j * S n + s = (j * S n + s) * (boolTreeStage true B hBp hBs).outLen n + 0 := by
    rw [outLen_boolTreeStage]; ring
  conv_lhs => rw [hf]
  rw [StageSpec.eval_fanout (fun t ↦ t * S t) _ _ _ n _ hjs
    (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one), inLen_boolTreeStage,
    eval_boolTreeStage_or]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have hjsi : (j * S n + s) * B n + i < n * S n * B n := rpp_pair_lt hjs hi
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_boolAndStage]; dsimp only; omega)]
  have hf2 : (j * S n + s) * B n + i = ((j * S n + s) * B n + i) * boolAndStage.outLen n + 0 := by
    rw [outLen_boolAndStage]; ring
  conv_lhs => rw [hf2]
  rw [StageSpec.eval_fanout (fun t ↦ t * S t * B t) _ _ _ n _ hjsi
    (by rw [outLen_boolAndStage]; exact Nat.zero_lt_one), inLen_boolAndStage, eval_boolAndStage,
    Bool.and_eq_true]
  have h2 (r : ℕ) (hr : r < 2) : ((j * S n + s) * B n + i) * 2 + r < n * S n * B n * 2 :=
    rpp_pair_lt hjsi hr
  rw [StageSpec.eval_rewireConst (fun t ↦ t * B t + B t * S t) (fun t ↦ t * S t * B t * 2)
    _ _ _ _ _ _ _ n x (h2 0 (by omega)),
    StageSpec.eval_rewireConst (fun t ↦ t * B t + B t * S t) (fun t ↦ t * S t * B t * 2)
    _ _ _ _ _ _ _ n x (h2 1 (by omega))]
  have h0_lt : j * B n + i < n * B n + B n * S n := by have := rpp_pair_lt hj hi; omega
  have h1_lt : n * B n + (i * S n + s) < n * B n + B n * S n := by have := rpp_pair_lt hi hs; omega
  simp only [rpp_mul_add_div (by omega : 0 < 2), rpp_mul_add_mod (by omega : 0 < 2),
    rpp_mul_add_div (by omega : 1 < 2), rpp_mul_add_mod (by omega : 1 < 2),
    rpp_mul_add_div hi, rpp_mul_add_mod hi, rpp_mul_add_div hs, rpp_mul_add_mod hs,
    ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, h0_lt, h1_lt]

/-- `O(log n)`-depth stage interleaving flags `goodJ[j, s]` (`n * S n` bits) with payloads
`pay[j, s, b]` (`n * S n * w` bits) and running `leftMuxTreeStage w S` per coordinate `j < n`. -/
private def rppInterleaveGather (w : ℕ) (S : ℕ → ℕ)
    (hS_poly : ∃ d, ∀ n, S n ≤ (n + 2) ^ d)
    (hS_space : ComputableInSpace S encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  have hId_poly : ∃ d, ∀ n, n ≤ (n + 2) ^ d := ⟨1, fun _ ↦ by simp⟩
  have hId_space : ComputableInSpace id encNat encNat fun n ↦ (encNat n).length :=
    ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
  let NS (n : ℕ) := n * S n
  have hNS_poly := poly_mul hId_poly hS_poly
  have hNS_space := budget_natMul hId_space hS_space
  StageSpec.rewireConst (fun n ↦ NS n + NS n * w) (fun n ↦ n * (S n * (1 + w)))
    (fun q ↦
      let n := q.1
      let idx := q.2
      let js := idx / (1 + w)
      let r := idx % (1 + w)
      if r = 0 then js else NS n + (js * w + (r - 1)))
    (fun n idx hidx ↦ by
      dsimp only
      have hidx' : idx < NS n * (1 + w) := by
        dsimp only [NS]; rwa [Nat.mul_assoc]
      have hjs : idx / (1 + w) < NS n := rpp_div_lt_left hidx'
      have hr : idx % (1 + w) < 1 + w := Nat.mod_lt _ (by omega)
      split_ifs with h0
      · omega
      · have := rpp_pair_lt hjs (show idx % (1 + w) - 1 < w by omega); omega)
    (poly_add hNS_poly (poly_mul hNS_poly (poly_const w)))
    (poly_mul hId_poly (poly_mul hS_poly (poly_const (1 + w))))
    (budget_natAdd hNS_space (budget_natMul hNS_space (budget_const w)))
    (budget_natMul hId_space (budget_natMul hS_space (budget_const (1 + w))))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hNSp := budget_comp_linear hNS_space hn
      have hjs := budget_natDiv hidx (budget_const (1 + w))
      have hr := budget_natMod hidx (budget_const (1 + w))
      have h1 := budget_natAdd hNSp
        (budget_natAdd (budget_natMul hjs (budget_const w)) (budget_natSub hr (budget_const 1)))
      exact (budget_ite (budget_natIsZero hr) hjs h1).of_enc_eq fun q ↦ by
        simp only [decide_eq_true_eq, NS, id])

/-- Interleaved multiplexer stage combining `rppInterleaveGather` with `n` parallel copies of
`leftMuxTreeStage` to select the leftmost valid candidate row in each block. -/
def rppInterleaveMuxStage (w : ℕ) (S : ℕ → ℕ)
    (hS_poly : ∃ d, ∀ n, S n ≤ (n + 2) ^ d)
    (hS_space : ComputableInSpace S encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  have hId_poly : ∃ d, ∀ n, n ≤ (n + 2) ^ d := ⟨1, fun _ ↦ by simp⟩
  have hId_space : ComputableInSpace id encNat encNat fun n ↦ (encNat n).length :=
    ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
  (rppInterleaveGather w S hS_poly hS_space).seq
    ((leftMuxTreeStage w S hS_poly hS_space).fanout id hId_poly hId_space) (by
      rw [StageSpec.inLen_fanout, inLen_leftMuxTreeStage]
      unfold rppInterleaveGather
      rw [StageSpec.outLen_rewireConst]; rfl)

/-- Input width of `rppInterleaveMuxStage`. -/
theorem inLen_rppInterleaveMuxStage (w : ℕ) (S : ℕ → ℕ) (hSp hSs) :
    (rppInterleaveMuxStage w S hSp hSs).inLen = fun n ↦ n * S n + n * S n * w := by
  unfold rppInterleaveMuxStage
  rw [StageSpec.inLen_seq]
  unfold rppInterleaveGather
  rw [StageSpec.inLen_rewireConst]

/-- Output width of `rppInterleaveMuxStage`. -/
theorem outLen_rppInterleaveMuxStage (w : ℕ) (S : ℕ → ℕ) (hSp hSs) :
    (rppInterleaveMuxStage w S hSp hSs).outLen = fun n ↦ n * w := by
  unfold rppInterleaveMuxStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_leftMuxTreeStage]
  rfl

/-- Logarithmic depth bound of `rppInterleaveMuxStage`. -/
theorem depth_rppInterleaveMuxStage_le (w : ℕ) (S : ℕ → ℕ) (hSp hSs) :
    ∃ C : ℕ, ∀ n,
      (rppInterleaveMuxStage w S hSp hSs).depthBound n ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨Cm, hCm⟩ := depth_leftMuxTreeStage_le w S hSp hSs
  refine ⟨1 + Cm, fun n ↦ ?_⟩
  unfold rppInterleaveMuxStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_fanout]
  have hgd : (rppInterleaveGather w S hSp hSs).depthBound n = 1 := by
    unfold rppInterleaveGather; rw [StageSpec.depthBound_rewireConst]
  rw [hgd]
  have h1 := hCm n
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Semantics of `rppInterleaveMuxStage`. -/
theorem eval_rppInterleaveMuxStage (w : ℕ) (S : ℕ → ℕ) (hSp hSs)
    (n : ℕ) (x : ℕ → Bool) {j b : ℕ} (hj : j < n) (hb : b < w) :
    (rppInterleaveMuxStage w S hSp hSs).eval n x (j * w + b) =
      if h : ∃ s < S n, x (j * S n + s) = true then
        x (n * S n + ((j * S n + Nat.find h) * w + b))
      else false := by
  classical
  unfold rppInterleaveMuxStage
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_leftMuxTreeStage]; exact rpp_pair_lt hj hb)]
  have hf : j * w + b = j * (leftMuxTreeStage w S hSp hSs).outLen n + b := by
    rw [outLen_leftMuxTreeStage]
  conv_lhs => rw [hf]
  rw [StageSpec.eval_fanout id _ _ _ n _ hj (by rw [outLen_leftMuxTreeStage]; exact hb),
    inLen_leftMuxTreeStage, eval_leftMuxTreeStage w S hSp hSs n _ hb]
  let gather := rppInterleaveGather w S hSp hSs
  have hflag (s : ℕ) (hs : s < S n) :
      gather.eval n x (j * (S n * (1 + w)) + s * (1 + w)) = x (j * S n + s) := by
    have hjs : j * S n + s < n * S n := rpp_pair_lt hj hs
    have hidx : j * (S n * (1 + w)) + s * (1 + w) < n * (S n * (1 + w)) := by
      have := rpp_pair_lt hj (rpp_pair_lt hs (show 0 < 1 + w by omega)); omega
    have hrew : j * (S n * (1 + w)) + s * (1 + w) = (j * S n + s) * (1 + w) + 0 := by ring
    dsimp only [gather]; unfold rppInterleaveGather
    rw [StageSpec.eval_rewireConst (fun t ↦ t * S t + t * S t * w)
      (fun t ↦ t * (S t * (1 + w))) _ _ _ _ _ _ _ n x hidx, hrew]
    simp only [rpp_mul_add_div (by omega : 0 < 1 + w), rpp_mul_add_mod (by omega : 0 < 1 + w),
      ↓reduceIte, show j * S n + s < n * S n + n * S n * w by omega]
  have hpay (s : ℕ) (hs : s < S n) :
      gather.eval n x (j * (S n * (1 + w)) + (s * (1 + w) + (1 + b))) =
        x (n * S n + ((j * S n + s) * w + b)) := by
    have hjs : j * S n + s < n * S n := rpp_pair_lt hj hs
    have hidx : j * (S n * (1 + w)) + (s * (1 + w) + (1 + b)) < n * (S n * (1 + w)) := by
      have := rpp_pair_lt hj (rpp_pair_lt hs (show 1 + b < 1 + w by omega)); omega
    have hrew : j * (S n * (1 + w)) + (s * (1 + w) + (1 + b)) =
        (j * S n + s) * (1 + w) + (1 + b) := by ring
    dsimp only [gather]; unfold rppInterleaveGather
    rw [StageSpec.eval_rewireConst (fun t ↦ t * S t + t * S t * w)
      (fun t ↦ t * (S t * (1 + w))) _ _ _ _ _ _ _ n x hidx, hrew]
    have hlt_in : n * S n + ((j * S n + s) * w + b) < n * S n + n * S n * w := by
      have := rpp_pair_lt hjs hb; omega
    simp only [rpp_mul_add_div (by omega : 1 + b < 1 + w),
      rpp_mul_add_mod (by omega : 1 + b < 1 + w), show 1 + b ≠ 0 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hlt_in]
  have hex_iff :
      (∃ s < S n, gather.eval n x (j * (S n * (1 + w)) + s * (1 + w)) = true) ↔
        ∃ s < S n, x (j * S n + s) = true :=
    exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [hflag s hs]
  change (if h : ∃ s < S n, gather.eval n x (j * (S n * (1 + w)) + s * (1 + w)) = true then
      gather.eval n x (j * (S n * (1 + w)) + (Nat.find h * (1 + w) + (1 + b)))
    else false) = _
  by_cases h : ∃ s < S n, x (j * S n + s) = true
  · have h' : ∃ s < S n, gather.eval n x (j * (S n * (1 + w)) + s * (1 + w)) = true :=
      hex_iff.mpr h
    simp only [h, h', ↓reduceDIte]
    have hfind : Nat.find h' = Nat.find h := by
      apply le_antisymm
      · exact Nat.find_min' h' ⟨(Nat.find_spec h).1, by
          rw [hflag _ (Nat.find_spec h).1]; exact (Nat.find_spec h).2⟩
      · exact Nat.find_min' h ⟨(Nat.find_spec h').1, by
          rw [← hflag _ (Nat.find_spec h').1]; exact (Nat.find_spec h').2⟩
    rw [hfind, hpay _ (Nat.find_spec h).1]
  · have h' : ¬ ∃ s < S n, gather.eval n x (j * (S n * (1 + w)) + s * (1 + w)) = true :=
      fun h0 ↦ h (hex_iff.mp h0)
    simp [h, h']

end RPPWiringStages

end Papers.arxiv_0909_5313
