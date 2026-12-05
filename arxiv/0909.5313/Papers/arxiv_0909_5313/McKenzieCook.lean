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

public import Papers.arxiv_0909_5313.McKenzieCookRestr
public import Papers.arxiv_0909_5313.ZModPrimePowNC2

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# McKenzie–Cook `NC^2` Membership for `b`-Bounded Abelian Permutation Groups

This module completes the logspace-uniform `NC^2` circuit for `b`-bounded Abelian permutation-group
membership (**Theorem `thm_Luks_algo`**, `Arvind.tex:362-365`), combining Stages 0–3 from
`McKenzieCookOrbit`/`McKenzieCookRank`/`McKenzieCookRestr` with the `ZMod (p ^ e)` linear-system
solver from `ZModPrimePowNC2`:

* **Stage 4 (`mcFinalStage`)**: checks local orbit-closure membership `τ_u ∈ H_u` at every orbit
  representative `u` (`O(log N)` depth) and simultaneous linear solvability across all primes
  `p ∈ primesLe b` via `zmodPowSolvableStagePos` (`O((log N)^2)` depth), combining with
  `presOrbits` into a single decision bit.
* **`thm_Luks_algo`**: packages the full composition into `LogSpaceUniformNC 2`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

section McKenzieCook

private theorem mc_pair_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1; omega

private theorem mc_div_lt_left {x A B : ℕ} (h : x < A * B) : x / B < A :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm B A]; exact h)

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

/-! ### Stage 4: Local Orbit-Closure Check and Simultaneous Prime-Power Linear Systems -/

/-- Constant-size gate checking `isRep[u] → τ_u ∈ Subgroup.closure (S_u)`. -/
private noncomputable def mcTauInHuGate (b : ℕ) : StageSpec :=
  let P := mcPermCard b
  StageSpec.ofTruthTable (wIn := 1 + P + P) (wOut := 1) fun v _ ↦ by
    classical
    let S : Finset (Equiv.Perm (Fin b)) :=
      Finset.univ.filter fun ρ ↦ v ⟨1 + P + (mcPermEquiv b ρ).val, by omega⟩ = true
    exact if !v ⟨0, by omega⟩ then true
      else decide (∃ idx : Fin P, v ⟨1 + idx.val, by omega⟩ = true ∧
        (mcPermEquiv b).symm idx ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin b))))

private theorem inLen_mcTauInHuGate (b : ℕ) :
    (mcTauInHuGate b).inLen = fun _ ↦ 1 + mcPermCard b + mcPermCard b := by
  unfold mcTauInHuGate; rw [StageSpec.inLen_ofTruthTable]

private theorem outLen_mcTauInHuGate (b : ℕ) : (mcTauInHuGate b).outLen = fun _ ↦ 1 := by
  unfold mcTauInHuGate; rw [StageSpec.outLen_ofTruthTable]

private theorem depthBound_mcTauInHuGate (b : ℕ) :
    ∃ C : ℕ, ∀ N, (mcTauInHuGate b).depthBound N = C :=
  StageSpec.depthBound_ofTruthTable _

/-- Gather stage for `mcTauInHuPre`: collects `(isRep[u], isPerm[u, N, ·], inGenSet[u, ·])`. -/
private def mcTauInHuGather (b : ℕ) : StageSpec :=
  let P := mcPermCard b
  let W := 1 + P + P
  have hWpos : 0 < W := by omega
  StageSpec.rewireConst (mcStage3OutLen b) (fun N ↦ N * W)
    (fun q ↦
      let N := q.1
      let idx := q.2
      let u := idx / W
      let r := idx % W
      if r = 0 then u
      else if r < 1 + P then (N + 1) + ((u * (N + 1) + N) * P + (r - 1))
      else (N + 1) + N * (N + 1) * P + (u * P + (r - (1 + P))))
    (fun N idx hidx ↦ by
      dsimp only
      have hu : idx / W < N := mc_div_lt_left hidx
      have hr : idx % W < W := Nat.mod_lt _ hWpos
      split_ifs with h0 h1
      · rw [mcStage3OutLen_eq]; omega
      · have := mc_pair_lt (mc_pair_lt hu (show N < N + 1 by omega)) (show idx % W - 1 < P by omega)
        dsimp only [P] at this ⊢; rw [mcStage3OutLen_eq]; omega
      · have := mc_pair_lt hu (show idx % W - (1 + P) < P by omega)
        dsimp only [P] at this ⊢; rw [mcStage3OutLen_eq]; omega)
    (poly_mcStage3OutLen b) (poly_mul poly_id_nat (poly_const W))
    (budget_mcStage3OutLen b) (budget_natMul budget_id_nat (budget_const W))
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hN1 := budget_natAdd hN (budget_const 1)
      have hu := budget_natDiv hidx (budget_const W)
      have hr := budget_natMod hidx (budget_const W)
      have h1 := budget_natAdd hN1
        (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hu hN1) hN) (budget_const P))
          (budget_natSub hr (budget_const 1)))
      have h2 := budget_natAdd
        (budget_natAdd hN1 (budget_natMul (budget_natMul hN hN1) (budget_const P)))
        (budget_natAdd (budget_natMul hu (budget_const P))
          (budget_natSub hr (budget_const (1 + P))))
      exact (budget_ite (budget_natEq hr (budget_const 0)) hu
        (budget_ite (budget_natLt hr (budget_const (1 + P))) h1 h2)).of_enc_eq fun q ↦ by
          congr 1; simp only [decide_eq_true_eq])

/-- `O(log N)`-depth stage verifying `∀ u, isRep[u] → τ_u ∈ H_u` from `mcStage3OutLen b N`. -/
private noncomputable def mcTauInHuPre (b : ℕ) : StageSpec :=
  let gates := (mcTauInHuGate b).fanout id poly_id_nat budget_id_nat
  (mcTauInHuGather b).seq gates (by
    dsimp only [gates]; unfold mcTauInHuGather
    rw [StageSpec.inLen_fanout, inLen_mcTauInHuGate, StageSpec.outLen_rewireConst]; rfl)

private noncomputable def mcTauInHuStage (b : ℕ) : StageSpec :=
  (mcTauInHuPre b).seq (boolTreeStage false id poly_id_nat budget_id_nat) (by
    unfold mcTauInHuPre
    rw [inLen_boolTreeStage, StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_mcTauInHuGate]
    funext N; dsimp only [id]; ring)

private theorem inLen_mcTauInHuStage (b : ℕ) : (mcTauInHuStage b).inLen = mcStage3OutLen b := by
  unfold mcTauInHuStage; rw [StageSpec.inLen_seq]
  unfold mcTauInHuPre; rw [StageSpec.inLen_seq]
  unfold mcTauInHuGather; rw [StageSpec.inLen_rewireConst]

private theorem outLen_mcTauInHuStage (b : ℕ) : (mcTauInHuStage b).outLen = fun _ ↦ 1 := by
  unfold mcTauInHuStage; rw [StageSpec.outLen_seq, outLen_boolTreeStage]

private theorem depth_mcTauInHuStage_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcTauInHuStage b).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Cg, hCg⟩ := depthBound_mcTauInHuGate b
  obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
  refine ⟨1 + Cg + 2 + 2 * (Cand + 1), fun N ↦ ?_⟩
  unfold mcTauInHuStage
  rw [StageSpec.depthBound_seq, depthBound_boolTreeStage]
  unfold mcTauInHuPre
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_fanout, hCg N]
  unfold mcTauInHuGather
  rw [StageSpec.depthBound_rewireConst]
  simp only [Bool.false_eq_true, ↓reduceIte, hCand N, id]
  have hclog : Nat.clog 2 (max 2 N) ≤ 2 * (Nat.log 2 N + 1) := by
    have hpow : max 2 N ≤ 2 ^ (2 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two N
      exact max_le (le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
        (le_trans hlt.le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.clog_le_of_le_pow hpow
  have hmul := Nat.mul_le_mul_right (Cand + 1) hclog
  have hstep : 2 * (Nat.log 2 N + 1) * (Cand + 1) = 2 * (Cand + 1) * (Nat.log 2 N + 1) := by ring
  have hCg' : Cg ≤ Cg * (Nat.log 2 N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc 1 + Cg + (1 + (1 + Nat.clog 2 (max 2 N) * (Cand + 1)))
      ≤ 1 + Cg + 2 + 2 * (Cand + 1) * (Nat.log 2 N + 1) := by omega
    _ ≤ (1 + Cg + 2 + 2 * (Cand + 1)) * (Nat.log 2 N + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

private theorem eval_mcTauInHuStage {b N : ℕ} (w : ℕ → Bool)
    (g : Fin N → Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin N))
    (hG : IsBoundedPermGroup b (Subgroup.closure (Set.range g)))
    (hpres : ∀ u x : Fin N, x ∈ permOrbit (Subgroup.closure (Set.range g)) u →
      τ x ∈ permOrbit (Subgroup.closure (Set.range g)) u)
    (hrep : ∀ u : Fin N, w u.val = isOrbitRep (Subgroup.closure (Set.range g)) u)
    (htauP : ∀ (u : Fin N) (idx : Fin (mcPermCard b)),
      w ((N + 1) + ((u.val * (N + 1) + N) * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx =
          orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u))
    (hgenS : ∀ (u : Fin N) (idx : Fin (mcPermCard b)),
      w ((N + 1) + N * (N + 1) * mcPermCard b + (u.val * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx ∈ orbitGenSet g hG u) :
    (mcTauInHuStage b).eval N w 0 = true ↔
      ∀ u : Fin N, isOrbitRep (Subgroup.closure (Set.range g)) u = true →
        orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u) ∈
          Subgroup.closure (orbitGenSet g hG u : Set (Equiv.Perm (Fin b))) := by
  classical
  let P := mcPermCard b
  let W := 1 + P + P
  have hWpos : 0 < W := by omega
  unfold mcTauInHuStage
  rw [StageSpec.eval_seq _ _ _ N w (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one),
    eval_boolTreeStage_and]
  simp only [id]
  have hu_iff (u : Fin N) :
      (mcTauInHuPre b).eval N w u.val = true ↔
        (isOrbitRep (Subgroup.closure (Set.range g)) u = true →
          orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u) ∈
            Subgroup.closure (orbitGenSet g hG u : Set (Equiv.Perm (Fin b)))) := by
    unfold mcTauInHuPre
    rw [StageSpec.eval_seq _ _ _ N w (by
      rw [StageSpec.outLen_fanout, outLen_mcTauInHuGate]; dsimp only [id]; omega)]
    have hf : u.val = u.val * (mcTauInHuGate b).outLen N + 0 := by
      rw [outLen_mcTauInHuGate]; ring
    rw [hf, StageSpec.eval_fanout id _ _ _ N _ u.isLt
      (by rw [outLen_mcTauInHuGate]; exact Nat.zero_lt_one), inLen_mcTauInHuGate]
    unfold mcTauInHuGate
    rw [StageSpec.eval_ofTruthTable _ N _ (by omega : 0 < 1)]
    dsimp only
    have h0 : (mcTauInHuGather b).eval N w (u.val * W + 0) =
        isOrbitRep (Subgroup.closure (Set.range g)) u := by
      have hlt := mc_pair_lt u.isLt hWpos
      unfold mcTauInHuGather
      rw [StageSpec.eval_rewireConst (mcStage3OutLen b) (fun M ↦ M * W) _ _ _ _ _ _ _ N w hlt]
      dsimp only [W, P] at hWpos ⊢
      simp only [mc_mul_add_div hWpos, mc_mul_add_mod hWpos, ↓reduceIte,
        show u.val < mcStage3OutLen b N by rw [mcStage3OutLen_eq]; omega, hrep u]
    have h1 (idx : Fin P) :
        (mcTauInHuGather b).eval N w (u.val * W + (1 + idx.val)) = true ↔
          (mcPermEquiv b).symm idx =
            orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u) := by
      have hr : 1 + idx.val < W := by omega
      have hlt := mc_pair_lt u.isLt hr
      unfold mcTauInHuGather
      rw [StageSpec.eval_rewireConst (mcStage3OutLen b) (fun M ↦ M * W) _ _ _ _ _ _ _ N w hlt]
      have hloc := mc_pair_lt (mc_pair_lt u.isLt (show N < N + 1 by omega)) idx.isLt
      dsimp only [W, P] at hr hloc ⊢
      simp only [mc_mul_add_div hr, mc_mul_add_mod hr, show 1 + idx.val ≠ 0 by omega,
        show 1 + idx.val < 1 + mcPermCard b by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        show (N + 1) + ((u.val * (N + 1) + N) * mcPermCard b + idx.val) < mcStage3OutLen b N by
          rw [mcStage3OutLen_eq]; omega]
      exact htauP u idx
    have hS :
        (Finset.univ.filter fun ρ : Equiv.Perm (Fin b) ↦
          (mcTauInHuGather b).eval N w
            (u.val * W + (1 + P + (mcPermEquiv b ρ).val)) = true) =
          orbitGenSet g hG u := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr : 1 + P + (mcPermEquiv b ρ).val < W := by omega
      have hlt := mc_pair_lt u.isLt hr
      unfold mcTauInHuGather
      rw [StageSpec.eval_rewireConst (mcStage3OutLen b) (fun M ↦ M * W) _ _ _ _ _ _ _ N w hlt]
      have hloc := mc_pair_lt u.isLt (mcPermEquiv b ρ).isLt
      dsimp only [W, P] at hr hloc ⊢
      simp only [mc_mul_add_div hr, mc_mul_add_mod hr,
        show 1 + mcPermCard b + (mcPermEquiv b ρ).val ≠ 0 by omega,
        show ¬(1 + mcPermCard b + (mcPermEquiv b ρ).val < 1 + mcPermCard b) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left,
        show (N + 1) + N * (N + 1) * mcPermCard b + (u.val * mcPermCard b +
          (mcPermEquiv b ρ).val) < mcStage3OutLen b N by
          rw [mcStage3OutLen_eq]; omega]
      simpa using hgenS u (mcPermEquiv b ρ)
    dsimp only [W, P] at h0 h1 hS ⊢
    simp only [h0, hS]
    cases hr_eq : isOrbitRep (Subgroup.closure (Set.range g)) u
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, true_imp_iff]
      constructor
      · rintro ⟨idx, hidx, hmem⟩
        rw [← (h1 idx).mp hidx]; exact hmem
      · intro hmem
        let idx := mcPermEquiv b (orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u))
        refine ⟨idx, (h1 idx).mpr (Equiv.symm_apply_apply _ _), ?_⟩
        simpa [idx] using hmem
  constructor
  · intro hall u hu
    exact (hu_iff u).mp (hall u.val u.isLt) hu
  · intro hall u hu
    exact (hu_iff ⟨u, hu⟩).mpr (hall ⟨u, hu⟩)

/-- Constant-size gate mapping `(isRep[u], isPerm[u, j, ·], inGenSet[u, ·])` to the `b * Wp`
bits encoding `t ↦ if isRep[u] then embedPermFamily b S_u p σ_{u, j} t else 0`. -/
private noncomputable def mcEmbedEntryGate (b p : ℕ) : StageSpec :=
  let P := mcPermCard b
  let Wp := zmodWidth (p ^ Nat.log p b)
  StageSpec.ofTruthTable (wIn := 1 + P + P) (wOut := b * Wp) fun v k ↦ by
    classical
    let t : Fin b := ⟨k.val / Wp, mc_div_lt_left k.isLt⟩
    let bit := k.val % Wp
    let S : Finset (Equiv.Perm (Fin b)) :=
      Finset.univ.filter fun ρ ↦ v ⟨1 + P + (mcPermEquiv b ρ).val, by omega⟩ = true
    let val : ZMod (p ^ Nat.log p b) :=
      if v ⟨0, by omega⟩ = true then
        if h : ∃ idx : Fin P, v ⟨1 + idx.val, by omega⟩ = true then
          embedPermFamily b S p ((mcPermEquiv b).symm h.choose) t
        else 0
      else 0
    exact zmodToBits (p ^ Nat.log p b) val bit

private theorem inLen_mcEmbedEntryGate (b p : ℕ) :
    (mcEmbedEntryGate b p).inLen = fun _ ↦ 1 + mcPermCard b + mcPermCard b := by
  unfold mcEmbedEntryGate; rw [StageSpec.inLen_ofTruthTable]

private theorem outLen_mcEmbedEntryGate (b p : ℕ) :
    (mcEmbedEntryGate b p).outLen = fun _ ↦ b * zmodWidth (p ^ Nat.log p b) := by
  unfold mcEmbedEntryGate; rw [StageSpec.outLen_ofTruthTable]

private theorem depthBound_mcEmbedEntryGate (b p : ℕ) :
    ∃ C : ℕ, ∀ N, (mcEmbedEntryGate b p).depthBound N = C :=
  StageSpec.depthBound_ofTruthTable _

/-- `O(1)`-depth stage gathering `(isRep[u], isPerm[u, j, ·], inGenSet[u, ·])` for all
`(u, j) ∈ Fin N × Fin (N + 1)` from `mcStage3OutLen b N`. -/
private def mcGatherEntryStage (b : ℕ) : StageSpec :=
  let P := mcPermCard b
  let W := 1 + P + P
  have hWpos : 0 < W := by omega
  have hNN1_poly := poly_mul poly_id_nat (poly_add poly_id_nat (poly_const 1))
  have hNN1_space := budget_natMul budget_id_nat (budget_natAdd budget_id_nat (budget_const 1))
  StageSpec.rewireConst (mcStage3OutLen b) (fun N ↦ N * (N + 1) * W)
    (fun q ↦
      let N := q.1
      let idx := q.2
      let uj := idx / W
      let r := idx % W
      let u := uj / (N + 1)
      let j := uj % (N + 1)
      if r = 0 then u
      else if r < 1 + P then (N + 1) + ((u * (N + 1) + j) * P + (r - 1))
      else (N + 1) + N * (N + 1) * P + (u * P + (r - (1 + P))))
    (fun N idx hidx ↦ by
      dsimp only
      have huj : idx / W < N * (N + 1) := mc_div_lt_left hidx
      have hr : idx % W < W := Nat.mod_lt _ hWpos
      have hu : idx / W / (N + 1) < N := mc_div_lt_left huj
      have hj : idx / W % (N + 1) < N + 1 := Nat.mod_lt _ (by omega)
      split_ifs with h0 h1
      · rw [mcStage3OutLen_eq]; omega
      · have := mc_pair_lt (mc_pair_lt hu hj) (show idx % W - 1 < P by omega)
        dsimp only [P] at this ⊢; rw [mcStage3OutLen_eq]; omega
      · have := mc_pair_lt hu (show idx % W - (1 + P) < P by omega)
        dsimp only [P] at this ⊢; rw [mcStage3OutLen_eq]; omega)
    (poly_mcStage3OutLen b) (poly_mul hNN1_poly (poly_const W))
    (budget_mcStage3OutLen b) (budget_natMul hNN1_space (budget_const W))
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hN1 := budget_natAdd hN (budget_const 1)
      have huj := budget_natDiv hidx (budget_const W)
      have hr := budget_natMod hidx (budget_const W)
      have hu := budget_natDiv huj hN1
      have hj := budget_natMod huj hN1
      have h1 := budget_natAdd hN1
        (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hu hN1) hj) (budget_const P))
          (budget_natSub hr (budget_const 1)))
      have h2 := budget_natAdd
        (budget_natAdd hN1 (budget_natMul (budget_natMul hN hN1) (budget_const P)))
        (budget_natAdd (budget_natMul hu (budget_const P))
          (budget_natSub hr (budget_const (1 + P))))
      exact (budget_ite (budget_natEq hr (budget_const 0)) hu
        (budget_ite (budget_natLt hr (budget_const (1 + P))) h1 h2)).of_enc_eq fun q ↦ by
          congr 1; simp only [decide_eq_true_eq])

/-- `O(1)`-depth stage assembling the `(N * b) × N` linear system `(A_p, rhs_p)` over
`ZMod (p ^ Nat.log p b)` from `mcStage3OutLen b N`. -/
private noncomputable def mcPrimeSysStage (b p : ℕ) : StageSpec :=
  let Wp := zmodWidth (p ^ Nat.log p b)
  have hWp_pos : 0 < Wp := zmodWidth_pos _
  have hNN1_poly := poly_mul poly_id_nat (poly_add poly_id_nat (poly_const 1))
  have hNN1_space := budget_natMul budget_id_nat (budget_natAdd budget_id_nat (budget_const 1))
  have hNb_poly := poly_mul poly_id_nat (poly_const b)
  have hNb_space := budget_natMul budget_id_nat (budget_const b)
  have hSys_poly := poly_mul (poly_add (poly_mul hNb_poly poly_id_nat) hNb_poly) (poly_const Wp)
  have hSys_space := budget_natMul (budget_natAdd (budget_natMul hNb_space budget_id_nat) hNb_space)
    (budget_const Wp)
  let embAll := (mcEmbedEntryGate b p).fanout (fun N ↦ N * (N + 1)) hNN1_poly hNN1_space
  let arrange := StageSpec.rewireConst (fun N ↦ N * (N + 1) * (b * Wp))
    (fun N ↦ (N * b * N + N * b) * Wp)
    (fun q ↦
      let N := q.1
      let k := q.2
      if N = 0 ∨ b = 0 then 0
      else
        let cell := k / Wp
        let bit := k % Wp
        if cell < N * b * N then
          let it := cell / N
          let j := cell % N
          let u := it / b
          let t := it % b
          (u * (N + 1) + j) * (b * Wp) + (t * Wp + bit)
        else
          let it := cell - N * b * N
          let u := it / b
          let t := it % b
          (u * (N + 1) + N) * (b * Wp) + (t * Wp + bit))
    (fun N k hk ↦ by
      dsimp only
      split_ifs with h0 hcell
      · omega
      · have hNpos : 0 < N := by omega
        have hbpos : 0 < b := by omega
        have hit : k / Wp / N < N * b := mc_div_lt_left hcell
        have hj : k / Wp % N < N := Nat.mod_lt _ hNpos
        have hu : k / Wp / N / b < N := mc_div_lt_left hit
        have ht : k / Wp / N % b < b := Nat.mod_lt _ hbpos
        have hbit : k % Wp < Wp := Nat.mod_lt _ hWp_pos
        have := mc_pair_lt (mc_pair_lt hu (show k / Wp % N < N + 1 by omega)) (mc_pair_lt ht hbit)
        omega
      · have hNpos : 0 < N := by omega
        have hbpos : 0 < b := by omega
        have hc_lt : k / Wp < N * b * N + N * b := mc_div_lt_left hk
        have hit : k / Wp - N * b * N < N * b := by omega
        have hu : (k / Wp - N * b * N) / b < N := mc_div_lt_left hit
        have ht : (k / Wp - N * b * N) % b < b := Nat.mod_lt _ hbpos
        have hbit : k % Wp < Wp := Nat.mod_lt _ hWp_pos
        have := mc_pair_lt (mc_pair_lt hu (show N < N + 1 by omega)) (mc_pair_lt ht hbit)
        omega)
    (poly_mul hNN1_poly (poly_const (b * Wp))) hSys_poly
    (budget_natMul hNN1_space (budget_const (b * Wp))) hSys_space
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hk := ComputableInSpace.snd encNat encNat
      have hN1 := budget_natAdd hN (budget_const 1)
      have hNb := budget_natMul hN (budget_const b)
      have hNbN := budget_natMul hNb hN
      have hcell := budget_natDiv hk (budget_const Wp)
      have hbit := budget_natMod hk (budget_const Wp)
      have hit1 := budget_natDiv hcell hN
      have hj1 := budget_natMod hcell hN
      have hu1 := budget_natDiv hit1 (budget_const b)
      have ht1 := budget_natMod hit1 (budget_const b)
      have hbr1 := budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hu1 hN1) hj1) (budget_const (b * Wp)))
        (budget_natAdd (budget_natMul ht1 (budget_const Wp)) hbit)
      have hit2 := budget_natSub hcell hNbN
      have hu2 := budget_natDiv hit2 (budget_const b)
      have ht2 := budget_natMod hit2 (budget_const b)
      have hbr2 := budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hu2 hN1) hN) (budget_const (b * Wp)))
        (budget_natAdd (budget_natMul ht2 (budget_const Wp)) hbit)
      have hsel := budget_ite (budget_natLt hcell hNbN) hbr1 hbr2
      have hnz := budget_ite (budget_natEq (budget_const b) (budget_const 0)) (budget_const 0) hsel
      exact (budget_ite (budget_natEq hN (budget_const 0)) (budget_const 0) hnz).of_enc_eq
        fun q ↦ by
        congr 1; dsimp only
        by_cases h1 : q.1 = 0
        · simp [h1]
        · by_cases h2 : b = 0 <;> simp [h1, h2])
  ((mcGatherEntryStage b).seq embAll (by
    dsimp only [embAll]; unfold mcGatherEntryStage
    rw [StageSpec.inLen_fanout, inLen_mcEmbedEntryGate, StageSpec.outLen_rewireConst])).seq
    arrange (by
      dsimp only [embAll, arrange]
      rw [StageSpec.inLen_rewireConst, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_mcEmbedEntryGate])

private theorem inLen_mcPrimeSysStage (b p : ℕ) :
    (mcPrimeSysStage b p).inLen = mcStage3OutLen b := by
  unfold mcPrimeSysStage; rw [StageSpec.inLen_seq, StageSpec.inLen_seq]
  unfold mcGatherEntryStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_mcPrimeSysStage (b p : ℕ) :
    (mcPrimeSysStage b p).outLen = fun N ↦ (N * b * N + N * b) * zmodWidth (p ^ Nat.log p b) := by
  unfold mcPrimeSysStage; rw [StageSpec.outLen_seq, StageSpec.outLen_rewireConst]

private theorem depth_mcPrimeSysStage_le (b p : ℕ) :
    ∃ K : ℕ, ∀ N, (mcPrimeSysStage b p).depthBound N ≤ K := by
  obtain ⟨Ce, hCe⟩ := depthBound_mcEmbedEntryGate b p
  refine ⟨1 + Ce + 1, fun N ↦ ?_⟩
  unfold mcPrimeSysStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_fanout, hCe N,
    StageSpec.depthBound_rewireConst]
  unfold mcGatherEntryStage
  rw [StageSpec.depthBound_rewireConst]

/-- `NC^2` stage deciding linear solvability for a single prime `p ∈ primesLe b`. -/
private noncomputable def mcOnePrimeSolveStage (b p : ℕ)
    (hE : 1 ≤ Nat.log p b) : StageSpec :=
  have hR_poly : ∃ d, ∀ N, N * b ≤ (N + 2) ^ d := poly_mul poly_id_nat (poly_const b)
  have hR_space : ComputableInSpace (fun N ↦ N * b) encNat encNat fun N ↦ (encNat N).length :=
    budget_natMul budget_id_nat (budget_const b)
  (mcPrimeSysStage b p).seq
    (zmodPowSolvableStagePos p (Nat.log p b) (fun N ↦ N * b) id hR_poly hR_space poly_id_nat
      budget_id_nat)
    (by
      rw [inLen_zmodPowSolvableStagePos p (Nat.log p b) hE, outLen_mcPrimeSysStage]; rfl)

private theorem inLen_mcOnePrimeSolveStage (b p : ℕ) (hE : 1 ≤ Nat.log p b) :
    (mcOnePrimeSolveStage b p hE).inLen = mcStage3OutLen b := by
  unfold mcOnePrimeSolveStage; rw [StageSpec.inLen_seq, inLen_mcPrimeSysStage]

private theorem outLen_mcOnePrimeSolveStage (b p : ℕ) (hE : 1 ≤ Nat.log p b) :
    (mcOnePrimeSolveStage b p hE).outLen = fun _ ↦ 1 := by
  unfold mcOnePrimeSolveStage; rw [StageSpec.outLen_seq, outLen_zmodPowSolvableStagePos]

private theorem depth_mcOnePrimeSolveStage_le (b p : ℕ) (hE : 1 ≤ Nat.log p b) :
    ∃ K : ℕ, ∀ N, (mcOnePrimeSolveStage b p hE).depthBound N ≤ K * (Nat.log 2 N + 1) ^ 2 := by
  obtain ⟨K1, hK1⟩ := depth_mcPrimeSysStage_le b p
  obtain ⟨K2, hK2⟩ := depth_zmodPowSolvableStagePos_le p (Nat.log p b) (fun N ↦ N * b) id
    (poly_mul poly_id_nat (poly_const b)) (budget_natMul budget_id_nat (budget_const b))
    poly_id_nat budget_id_nat
  refine ⟨K1 + K2, fun N ↦ ?_⟩
  unfold mcOnePrimeSolveStage
  rw [StageSpec.depthBound_seq, Nat.add_mul]
  have hsq : 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  exact Nat.add_le_add ((hK1 N).trans (Nat.le_mul_of_pos_right K1 hsq)) (hK2 N)

private theorem eval_mcOnePrimeSolveStage {b N p : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (hE : 1 ≤ Nat.log p b) (w : ℕ → Bool)
    (g : Fin N → Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin N))
    (hG : IsBoundedPermGroup b (Subgroup.closure (Set.range g)))
    (hpres : ∀ u x : Fin N, x ∈ permOrbit (Subgroup.closure (Set.range g)) u →
      τ x ∈ permOrbit (Subgroup.closure (Set.range g)) u)
    (hrep : ∀ u : Fin N, w u.val = isOrbitRep (Subgroup.closure (Set.range g)) u)
    (hgenP : ∀ (u j : Fin N) (idx : Fin (mcPermCard b)),
      w ((N + 1) + ((u.val * (N + 1) + j.val) * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx =
          orbitRestrHom (Subgroup.closure (Set.range g)) hG u
            ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩)
    (htauP : ∀ (u : Fin N) (idx : Fin (mcPermCard b)),
      w ((N + 1) + ((u.val * (N + 1) + N) * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx =
          orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u))
    (hgenS : ∀ (u : Fin N) (idx : Fin (mcPermCard b)),
      w ((N + 1) + N * (N + 1) * mcPermCard b + (u.val * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx ∈ orbitGenSet g hG u) :
    (mcOnePrimeSolveStage b p hE).eval N w 0 = true ↔
      ∃ v : Fin N → ZMod (p ^ Nat.log p b),
        ∀ (u : Fin N) (t : Fin b),
          (∑ j : Fin N,
            (if isOrbitRep (Subgroup.closure (Set.range g)) u then
              embedPermFamily b (orbitGenSet g hG u) p
                (orbitRestrHom (Subgroup.closure (Set.range g)) hG u
                  ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩) t
            else 0) * v j) =
          if isOrbitRep (Subgroup.closure (Set.range g)) u then
            embedPermFamily b (orbitGenSet g hG u) p
              (orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u)) t
          else 0 := by
  classical
  let G := Subgroup.closure (Set.range g)
  let P := mcPermCard b
  let W := 1 + P + P
  let Wp := zmodWidth (p ^ Nat.log p b)
  have hWpos : 0 < W := by omega
  have hWp_pos : 0 < Wp := zmodWidth_pos _
  let A : Matrix (Fin (N * b)) (Fin N) (ZMod (p ^ Nat.log p b)) := fun it j ↦
    let u : Fin N := ⟨it.val / b, mc_div_lt_left it.isLt⟩
    let t : Fin b := ⟨it.val % b, Nat.mod_lt _ (by omega)⟩
    if isOrbitRep G u then
      embedPermFamily b (orbitGenSet g hG u) p
        (orbitRestrHom G hG u ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩) t
    else 0
  let rhs : Fin (N * b) → ZMod (p ^ Nat.log p b) := fun it ↦
    let u : Fin N := ⟨it.val / b, mc_div_lt_left it.isLt⟩
    let t : Fin b := ⟨it.val % b, Nat.mod_lt _ (by omega)⟩
    if isOrbitRep G u then
      embedPermFamily b (orbitGenSet g hG u) p (orbitRestr G hG u τ (hpres u)) t
    else 0
  have hemb_eval (u : Fin N) (j : Fin (N + 1)) (σ_uj : Equiv.Perm (Fin b))
      (hσ : ∀ idx : Fin P,
        w ((N + 1) + ((u.val * (N + 1) + j.val) * P + idx.val)) = true ↔
          (mcPermEquiv b).symm idx = σ_uj)
      (t : Fin b) (bit : ℕ) (hbit : bit < Wp) :
      ((mcGatherEntryStage b).seq
        ((mcEmbedEntryGate b p).fanout (fun M ↦ M * (M + 1))
          (poly_mul poly_id_nat (poly_add poly_id_nat (poly_const 1)))
          (budget_natMul budget_id_nat (budget_natAdd budget_id_nat (budget_const 1))))
        (by
          unfold mcGatherEntryStage
          rw [StageSpec.inLen_fanout, inLen_mcEmbedEntryGate, StageSpec.outLen_rewireConst])).eval
        N w ((u.val * (N + 1) + j.val) * (b * Wp) + (t.val * Wp + bit)) =
        zmodToBits (p ^ Nat.log p b)
          (if isOrbitRep G u then embedPermFamily b (orbitGenSet g hG u) p σ_uj t else 0) bit := by
    have huj := mc_pair_lt u.isLt j.isLt
    have htb := mc_pair_lt t.isLt hbit
    have hOut : (mcEmbedEntryGate b p).outLen N = b * Wp := by rw [outLen_mcEmbedEntryGate]
    have hIn : (mcEmbedEntryGate b p).inLen N = W := by rw [inLen_mcEmbedEntryGate]
    rw [StageSpec.eval_seq _ _ _ N w
      (by rw [StageSpec.outLen_fanout]; dsimp only; rw [hOut]; exact mc_pair_lt huj htb)]
    have hf : (u.val * (N + 1) + j.val) * (b * Wp) + (t.val * Wp + bit) =
        (u.val * (N + 1) + j.val) * (mcEmbedEntryGate b p).outLen N + (t.val * Wp + bit) := by
      rw [hOut]
    rw [hf, StageSpec.eval_fanout (fun M ↦ M * (M + 1)) _ _ _ N _ huj (by rw [hOut]; exact htb),
      hIn]
    unfold mcEmbedEntryGate
    rw [StageSpec.eval_ofTruthTable _ N _ htb]
    dsimp only
    have h0 : (mcGatherEntryStage b).eval N w ((u.val * (N + 1) + j.val) * W + 0) =
        isOrbitRep G u := by
      have hlt := mc_pair_lt huj hWpos
      unfold mcGatherEntryStage
      rw [StageSpec.eval_rewireConst (mcStage3OutLen b) (fun M ↦ M * (M + 1) * W) _ _ _ _ _ _ _ N w
        hlt]
      dsimp only [W, P] at hWpos ⊢
      simp only [mc_mul_add_div hWpos, mc_mul_add_mod hWpos, mc_mul_add_div j.isLt, ↓reduceIte,
        show u.val < mcStage3OutLen b N by rw [mcStage3OutLen_eq]; omega, hrep u]
      rfl
    have h1 (idx : Fin P) :
        (mcGatherEntryStage b).eval N w ((u.val * (N + 1) + j.val) * W + (1 + idx.val)) = true ↔
          (mcPermEquiv b).symm idx = σ_uj := by
      have hr : 1 + idx.val < W := by omega
      have hlt := mc_pair_lt huj hr
      unfold mcGatherEntryStage
      rw [StageSpec.eval_rewireConst (mcStage3OutLen b) (fun M ↦ M * (M + 1) * W) _ _ _ _ _ _ _ N w
        hlt]
      have hloc := mc_pair_lt huj idx.isLt
      dsimp only [W, P] at hr hloc ⊢
      simp only [mc_mul_add_div hr, mc_mul_add_mod hr, mc_mul_add_div j.isLt, mc_mul_add_mod j.isLt,
        show 1 + idx.val ≠ 0 by omega, show 1 + idx.val < 1 + mcPermCard b by omega, ↓reduceIte,
        Nat.add_sub_cancel_left,
        show (N + 1) + ((u.val * (N + 1) + j.val) * mcPermCard b + idx.val) < mcStage3OutLen b N by
          rw [mcStage3OutLen_eq]; omega]
      exact hσ idx
    have hS :
        (Finset.univ.filter fun ρ : Equiv.Perm (Fin b) ↦
          (mcGatherEntryStage b).eval N w
            ((u.val * (N + 1) + j.val) * W + (1 + P + (mcPermEquiv b ρ).val)) = true) =
          orbitGenSet g hG u := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr : 1 + P + (mcPermEquiv b ρ).val < W := by omega
      have hlt := mc_pair_lt huj hr
      unfold mcGatherEntryStage
      rw [StageSpec.eval_rewireConst (mcStage3OutLen b) (fun M ↦ M * (M + 1) * W) _ _ _ _ _ _ _ N w
        hlt]
      have hloc := mc_pair_lt u.isLt (mcPermEquiv b ρ).isLt
      dsimp only [W, P] at hr hloc ⊢
      simp only [mc_mul_add_div hr, mc_mul_add_mod hr, mc_mul_add_div j.isLt,
        show 1 + mcPermCard b + (mcPermEquiv b ρ).val ≠ 0 by omega,
        show ¬(1 + mcPermCard b + (mcPermEquiv b ρ).val < 1 + mcPermCard b) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left,
        show (N + 1) + N * (N + 1) * mcPermCard b + (u.val * mcPermCard b +
          (mcPermEquiv b ρ).val) < mcStage3OutLen b N by
          rw [mcStage3OutLen_eq]; omega]
      simpa using hgenS u (mcPermEquiv b ρ)
    have hdiv : (t.val * Wp + bit) / Wp = t.val := mc_mul_add_div hbit
    have hmod : (t.val * Wp + bit) % Wp = bit := mc_mul_add_mod hbit
    have ht_eq : (⟨(t.val * Wp + bit) / Wp, by rw [hdiv]; exact t.isLt⟩ : Fin b) = t :=
      Fin.ext hdiv
    dsimp only [W, P, Wp] at h0 h1 hS hdiv hmod ht_eq ⊢
    simp only [h0, hS, hmod]
    congr 1
    by_cases hru : isOrbitRep G u = true
    · have hex : ∃ idx : Fin (mcPermCard b),
          (mcGatherEntryStage b).eval N w
            ((u.val * (N + 1) + j.val) * (1 + mcPermCard b + mcPermCard b) + (1 + idx.val)) =
              true :=
        ⟨mcPermEquiv b σ_uj, (h1 _).mpr (Equiv.symm_apply_apply _ _)⟩
      have hch : (mcPermEquiv b).symm hex.choose = σ_uj := (h1 hex.choose).mp hex.choose_spec
      simp only [hru, ↓reduceIte, hex, ↓reduceDIte, hch]
      exact congrArg (embedPermFamily b (orbitGenSet g hG u) p σ_uj) ht_eq
    · simp [hru]
  unfold mcOnePrimeSolveStage
  rw [StageSpec.eval_seq _ _ _ N w (by rw [outLen_zmodPowSolvableStagePos]; exact Nat.zero_lt_one)]
  rw [eval_zmodPowSolvableStagePos hE (fun M ↦ M * b) id _ _ _ _ N _ A rhs
    (fun it j bit hbit ↦ ?_) (fun it bit hbit ↦ ?_)]
  · refine exists_congr fun v ↦ ?_
    constructor
    · intro hEq u t
      have hit_lt := mc_pair_lt u.isLt t.isLt
      have hrow := congrFun hEq ⟨u.val * b + t.val, hit_lt⟩
      simp only [Matrix.mulVec, dotProduct, A, rhs, mc_mul_add_div t.isLt, mc_mul_add_mod t.isLt,
        Fin.eta] at hrow
      exact hrow
    · intro hEq
      funext it
      let u : Fin N := ⟨it.val / b, mc_div_lt_left it.isLt⟩
      let t : Fin b := ⟨it.val % b, Nat.mod_lt _ (by omega)⟩
      simpa [Matrix.mulVec, dotProduct, A, rhs, u, t] using hEq u t
  · have hjlt : j.val < N := j.isLt
    have hNpos : 0 < N := by omega
    have hij : it.val * N + j.val < N * b * N := mc_pair_lt it.isLt hjlt
    have hk := mc_pair_lt (show it.val * N + j.val < N * b * N + N * b by omega) hbit
    unfold mcPrimeSysStage
    dsimp only [id]
    rw [StageSpec.eval_seq _ _ _ N w (by rw [StageSpec.outLen_rewireConst]; exact hk),
      StageSpec.eval_rewireConst (fun M ↦ M * (M + 1) * (b * Wp))
        (fun M ↦ (M * b * M + M * b) * Wp) _ _ _ _ _ _ _ N _ hk]
    let u : Fin N := ⟨it.val / b, mc_div_lt_left it.isLt⟩
    let t : Fin b := ⟨it.val % b, Nat.mod_lt _ (by omega)⟩
    have hlt_in : (u.val * (N + 1) + j.val) * (b * Wp) + (t.val * Wp + bit) <
        N * (N + 1) * (b * Wp) :=
      mc_pair_lt (mc_pair_lt u.isLt (show j.val < N + 1 by omega)) (mc_pair_lt t.isLt hbit)
    dsimp only [Wp, u, t] at hlt_in ⊢
    simp only [show ¬(N = 0 ∨ b = 0) by omega, ↓reduceIte, mc_mul_add_div hbit, mc_mul_add_mod hbit,
      hij, mc_mul_add_div hjlt, mc_mul_add_mod hjlt, hlt_in]
    exact hemb_eval u ⟨j.val, by omega⟩
      (orbitRestrHom G hG u ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩) (hgenP u j) t bit hbit
  · have hNpos : 0 < N := by
      have := it.isLt
      rcases Nat.eq_zero_or_pos N with rfl | h
      · simp at this
      · exact h
    have hk := mc_pair_lt (show N * b * N + it.val < N * b * N + N * b by omega) hbit
    unfold mcPrimeSysStage
    dsimp only [id]
    rw [StageSpec.eval_seq _ _ _ N w (by rw [StageSpec.outLen_rewireConst]; exact hk),
      StageSpec.eval_rewireConst (fun M ↦ M * (M + 1) * (b * Wp))
        (fun M ↦ (M * b * M + M * b) * Wp) _ _ _ _ _ _ _ N _ hk]
    let u : Fin N := ⟨it.val / b, mc_div_lt_left it.isLt⟩
    let t : Fin b := ⟨it.val % b, Nat.mod_lt _ (by omega)⟩
    have hlt_in : (u.val * (N + 1) + N) * (b * Wp) + (t.val * Wp + bit) <
        N * (N + 1) * (b * Wp) :=
      mc_pair_lt (mc_pair_lt u.isLt (show N < N + 1 by omega)) (mc_pair_lt t.isLt hbit)
    dsimp only [Wp, u, t] at hlt_in ⊢
    simp only [show ¬(N = 0 ∨ b = 0) by omega, ↓reduceIte, mc_mul_add_div hbit, mc_mul_add_mod hbit,
      show ¬(N * b * N + it.val < N * b * N) by omega, Nat.add_sub_cancel_left, hlt_in]
    exact hemb_eval u ⟨N, Nat.lt_succ_self N⟩ (orbitRestr G hG u τ (hpres u)) (htauP u) t bit hbit

/-- Structural core ANDing `mcOnePrimeSolveStage b p` across all primes `p ∈ L`. -/
private noncomputable def mcAllPrimesCore (b : ℕ) :
    ∀ (L : List ℕ), (∀ p ∈ L, p.Prime ∧ 1 ≤ Nat.log p b) →
      { S : StageSpec // S.inLen = mcStage3OutLen b ∧ S.outLen = fun _ ↦ 1 }
  | [], _ =>
    ⟨StageSpec.constBits (mcStage3OutLen b) (fun _ ↦ 1) (fun _ ↦ true)
      (poly_mcStage3OutLen b) (poly_const 1) (budget_mcStage3OutLen b) (budget_const 1)
      (ComputableInSpace.const (encIn := encPair encNat encNat) true),
      StageSpec.inLen_constBits .., StageSpec.outLen_constBits ..⟩
  | p :: tl, hL =>
    let hE : 1 ≤ Nat.log p b := (hL p List.mem_cons_self).2
    let head := mcOnePrimeSolveStage b p hE
    let sub := mcAllPrimesCore b tl (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    let both := head.par sub.1 (by rw [inLen_mcOnePrimeSolveStage, sub.2.1])
    ⟨both.seq boolAndStage (by
      dsimp only [both, head]
      rw [inLen_boolAndStage, StageSpec.outLen_par, outLen_mcOnePrimeSolveStage, sub.2.2]; rfl),
      by rw [StageSpec.inLen_seq]; dsimp only [both, head]
         rw [StageSpec.inLen_par, inLen_mcOnePrimeSolveStage],
      by rw [StageSpec.outLen_seq, outLen_boolAndStage]⟩

private theorem depth_mcAllPrimesCore_le (b : ℕ) :
    ∀ (L : List ℕ) (hL : ∀ p ∈ L, p.Prime ∧ 1 ≤ Nat.log p b),
      ∃ K : ℕ, ∀ N, (mcAllPrimesCore b L hL).1.depthBound N ≤ K * (Nat.log 2 N + 1) ^ 2
  | [], _ =>
    ⟨1, fun N ↦ by
      unfold mcAllPrimesCore; dsimp only
      rw [StageSpec.depthBound_constBits, Nat.one_mul]
      exact Nat.one_le_pow _ _ (by omega)⟩
  | p :: tl, hL => by
    have hE : 1 ≤ Nat.log p b := (hL p List.mem_cons_self).2
    obtain ⟨K1, hK1⟩ := depth_mcOnePrimeSolveStage_le b p hE
    obtain ⟨K2, hK2⟩ := depth_mcAllPrimesCore_le b tl (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
    refine ⟨max K1 K2 + Cand, fun N ↦ ?_⟩
    unfold mcAllPrimesCore; dsimp only
    rw [StageSpec.depthBound_seq, StageSpec.depthBound_par, hCand N, Nat.add_mul]
    have hsq : 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact Nat.add_le_add
      (max_le ((hK1 N).trans (Nat.mul_le_mul_right _ (le_max_left K1 K2)))
        ((hK2 N).trans (Nat.mul_le_mul_right _ (le_max_right K1 K2))))
      (Nat.le_mul_of_pos_right Cand hsq)

private theorem eval_mcAllPrimesCore {b N : ℕ} (hb : 1 ≤ b) (w : ℕ → Bool)
    (g : Fin N → Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin N))
    (hG : IsBoundedPermGroup b (Subgroup.closure (Set.range g)))
    (hpres : ∀ u x : Fin N, x ∈ permOrbit (Subgroup.closure (Set.range g)) u →
      τ x ∈ permOrbit (Subgroup.closure (Set.range g)) u)
    (hrep : ∀ u : Fin N, w u.val = isOrbitRep (Subgroup.closure (Set.range g)) u)
    (hgenP : ∀ (u j : Fin N) (idx : Fin (mcPermCard b)),
      w ((N + 1) + ((u.val * (N + 1) + j.val) * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx =
          orbitRestrHom (Subgroup.closure (Set.range g)) hG u
            ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩)
    (htauP : ∀ (u : Fin N) (idx : Fin (mcPermCard b)),
      w ((N + 1) + ((u.val * (N + 1) + N) * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx =
          orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u))
    (hgenS : ∀ (u : Fin N) (idx : Fin (mcPermCard b)),
      w ((N + 1) + N * (N + 1) * mcPermCard b + (u.val * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx ∈ orbitGenSet g hG u) :
    ∀ (L : List ℕ) (hL : ∀ p ∈ L, p.Prime ∧ 1 ≤ Nat.log p b),
      (mcAllPrimesCore b L hL).1.eval N w 0 = true ↔
        ∀ p ∈ L, ∃ v : Fin N → ZMod (p ^ Nat.log p b),
          ∀ (u : Fin N) (t : Fin b),
            (∑ j : Fin N,
              (if isOrbitRep (Subgroup.closure (Set.range g)) u then
                embedPermFamily b (orbitGenSet g hG u) p
                  (orbitRestrHom (Subgroup.closure (Set.range g)) hG u
                    ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩) t
              else 0) * v j) =
            if isOrbitRep (Subgroup.closure (Set.range g)) u then
              embedPermFamily b (orbitGenSet g hG u) p
                (orbitRestr (Subgroup.closure (Set.range g)) hG u τ (hpres u)) t
            else 0
  | [], _ => by
    unfold mcAllPrimesCore; dsimp only
    rw [StageSpec.eval_constBits _ _ _ _ _ _ _ _ N w (by omega)]
    simp
  | p :: tl, hL => by
    have : Fact p.Prime := ⟨(hL p List.mem_cons_self).1⟩
    have hE : 1 ≤ Nat.log p b := (hL p List.mem_cons_self).2
    unfold mcAllPrimesCore; dsimp only
    rw [StageSpec.eval_seq _ _ _ N w (by rw [outLen_boolAndStage]; exact Nat.zero_lt_one),
      eval_boolAndStage, Bool.and_eq_true]
    rw [StageSpec.eval_par _ _ _ N w (by rw [outLen_mcOnePrimeSolveStage]; dsimp only; omega),
      StageSpec.eval_par _ _ _ N w (by
        rw [outLen_mcOnePrimeSolveStage,
          (mcAllPrimesCore b tl (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))).2.2]
        dsimp only; omega)]
    simp only [outLen_mcOnePrimeSolveStage, Nat.zero_lt_one, lt_self_iff_false, ↓reduceIte,
      Nat.sub_self]
    refine (and_congr (eval_mcOnePrimeSolveStage hb hE w g τ hG hpres hrep hgenP htauP hgenS)
      (eval_mcAllPrimesCore hb w g τ hG hpres hrep hgenP htauP hgenS tl _)).trans (by simp)

/-- Pre-stage for `mcFinalStage`: computes the 3-bit tuple `(presOrbits, tauInHu, allPrimes)`. -/
private noncomputable def mcFinalPreStage (b : ℕ) : StageSpec :=
  let getPres := StageSpec.rewireConst (mcStage3OutLen b) (fun _ ↦ 1) (fun q ↦ q.1)
    (fun N _ _ ↦ by rw [mcStage3OutLen_eq]; omega)
    (poly_mcStage3OutLen b) (poly_const 1) (budget_mcStage3OutLen b) (budget_const 1)
    (ComputableInSpace.fst encNat encNat)
  let hL : ∀ p ∈ primesLe b, p.Prime ∧ 1 ≤ Nat.log p b :=
    fun _ hp ↦ ⟨(mem_primesLe_iff.mp hp).2, log_pos_of_mem_primesLe hp⟩
  let allP := (mcAllPrimesCore b (primesLe b) hL).1
  let s1 := getPres.par (mcTauInHuStage b) (by
    dsimp only [getPres]; rw [StageSpec.inLen_rewireConst, inLen_mcTauInHuStage])
  s1.par allP (by
    dsimp only [s1, getPres, allP]
    rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst, (mcAllPrimesCore b (primesLe b) hL).2.1])

/-- Full Stage 4: combines `presOrbits`, `mcTauInHuStage b`, and `mcAllPrimesCore b (primesLe b)`
into a single Boolean decision bit (`depth O((log N)^2)`). -/
private noncomputable def mcFinalStage (b : ℕ) : StageSpec :=
  (mcFinalPreStage b).seq mcAnd3Stage (by
    unfold mcFinalPreStage
    rw [inLen_mcAnd3Stage, StageSpec.outLen_par, StageSpec.outLen_par, StageSpec.outLen_rewireConst,
      outLen_mcTauInHuStage, (mcAllPrimesCore b (primesLe b) _).2.2]
    rfl)

private theorem inLen_mcFinalStage (b : ℕ) : (mcFinalStage b).inLen = mcStage3OutLen b := by
  unfold mcFinalStage; rw [StageSpec.inLen_seq]
  unfold mcFinalPreStage
  rw [StageSpec.inLen_par, StageSpec.inLen_par, StageSpec.inLen_rewireConst]

private theorem outLen_mcFinalStage (b : ℕ) : (mcFinalStage b).outLen = fun _ ↦ 1 := by
  unfold mcFinalStage; rw [StageSpec.outLen_seq, outLen_mcAnd3Stage]

private theorem depth_mcFinalStage_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcFinalStage b).depthBound N ≤ K * (Nat.log 2 N + 1) ^ 2 := by
  obtain ⟨K1, hK1⟩ := depth_mcTauInHuStage_le b
  obtain ⟨K2, hK2⟩ := depth_mcAllPrimesCore_le b (primesLe b)
    fun _ hp ↦ ⟨(mem_primesLe_iff.mp hp).2, log_pos_of_mem_primesLe hp⟩
  obtain ⟨Cand3, hCand3⟩ := depthBound_mcAnd3Stage
  refine ⟨max (max 1 K1) K2 + Cand3, fun N ↦ ?_⟩
  unfold mcFinalStage
  rw [StageSpec.depthBound_seq, hCand3 N, Nat.add_mul]
  unfold mcFinalPreStage
  rw [StageSpec.depthBound_par, StageSpec.depthBound_par, StageSpec.depthBound_rewireConst]
  have hsq : 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hlin_sq : Nat.log 2 N + 1 ≤ (Nat.log 2 N + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hL : 1 ≤ max (max 1 K1) K2 * (Nat.log 2 N + 1) ^ 2 :=
    (le_trans (le_max_left 1 K1) (le_max_left _ K2)).trans (Nat.le_mul_of_pos_right _ hsq)
  have hM : (mcTauInHuStage b).depthBound N ≤ max (max 1 K1) K2 * (Nat.log 2 N + 1) ^ 2 :=
    ((hK1 N).trans (Nat.mul_le_mul_left K1 hlin_sq)).trans
      (Nat.mul_le_mul_right _ (le_trans (le_max_right 1 K1) (le_max_left _ K2)))
  have hR : (mcAllPrimesCore b (primesLe b) _).1.depthBound N ≤
      max (max 1 K1) K2 * (Nat.log 2 N + 1) ^ 2 :=
    (hK2 N).trans (Nat.mul_le_mul_right _ (le_max_right _ K2))
  exact Nat.add_le_add (max_le (max_le hL hM) hR) (Nat.le_mul_of_pos_right Cand3 hsq)

/-! ### Main Theorem (`thm_Luks_algo`, `Arvind.tex:362-365`) -/

/-- **Theorem `thm_Luks_algo` (`Arvind.tex:362-365`, McKenzie–Cook 1987)**:
For every fixed bound `b : ℕ`, there is a logspace-uniform `NC^2` algorithm that decides membership
in any `b`-bounded Abelian permutation group `G ≤ Equiv.Perm (Fin m)` given by a generator list. -/
theorem thm_Luks_algo (b : ℕ) :
    ∃ alg : PermMembershipInput → Bool,
      LogSpaceUniformNC 2 alg encPermMembershipInput ∧
      ∀ (m : ℕ) (gens : List (List ℕ)) (target : List ℕ),
        (∀ l ∈ gens, IsPermList m l) →
        IsPermList m target →
        IsBoundedPermGroup b (permSubgroupOfGens m gens) →
        (∀ a ∈ permSubgroupOfGens m gens, ∀ c ∈ permSubgroupOfGens m gens, a * c = c * a) →
        (alg (m, (gens, target)) = true ↔ permOfList m target ∈ permSubgroupOfGens m gens) := by
  classical
  by_cases hb : 1 ≤ b
  · obtain ⟨S0, hS0_in, hS0_out, ⟨K0, hK0⟩, hS0_eval⟩ :=
      exists_stageSpec_of_logSpaceBits mcPermBitsLen poly_mcPermBitsLen budget_mcPermBitsLen
        mcExtractBit computableInLogSpace_mcExtractBit
    let S1 := S0.seq (mcOrbitStage b) (by rw [inLen_mcOrbitStage, hS0_out])
    let S2 := S1.seq (mcRepRankPresStage b) (by
      dsimp only [S1]; rw [inLen_mcRepRankPresStage, StageSpec.outLen_seq, outLen_mcOrbitStage])
    let S3 := S2.seq (mcStage3 b) (by
      dsimp only [S2]; rw [inLen_mcStage3, StageSpec.outLen_seq, outLen_mcRepRankPresStage])
    let S := S3.seq (mcFinalStage b) (by
      dsimp only [S3]; rw [inLen_mcFinalStage, StageSpec.outLen_seq, outLen_mcStage3])
    obtain ⟨K1, hK1⟩ := depth_mcOrbitStage_le b
    obtain ⟨K2, hK2⟩ := depth_mcRepRankPresStage_le b
    obtain ⟨K3, hK3⟩ := depth_mcStage3_le b
    obtain ⟨K4, hK4⟩ := depth_mcFinalStage_le b
    let alg : PermMembershipInput → Bool := fun inp ↦
      S.eval (encPermMembershipInput inp).length
        (fun i ↦ (encPermMembershipInput inp).getD i false) 0
    refine ⟨alg, S.toLogSpaceUniformNC
      (by dsimp only [S, S3, S2, S1]; rw [StageSpec.inLen_seq, StageSpec.inLen_seq,
            StageSpec.inLen_seq, StageSpec.inLen_seq, hS0_in])
      (fun N ↦ by dsimp only [S]; rw [StageSpec.outLen_seq, outLen_mcFinalStage])
      (K0 + K1 + K2 + K3 + K4) (fun N ↦ by
        dsimp only [S, S3, S2, S1]
        rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_seq,
          StageSpec.depthBound_seq]
        have hlin_sq : Nat.log 2 N + 1 ≤ (Nat.log 2 N + 1) ^ 2 := by
          rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
        have h1' := (hK1 N).trans (Nat.mul_le_mul_left K1 hlin_sq)
        have h2' := (hK2 N).trans (Nat.mul_le_mul_left K2 hlin_sq)
        have h3' := (hK3 N).trans (Nat.mul_le_mul_left K3 hlin_sq)
        have h4' := hK4 N
        have h0' := hK0 N
        simp only [Nat.add_mul]; omega)
      (fun _ ↦ rfl), fun m gens target hgens htarget hGb hcomm ↦ ?_⟩
    let inp : PermMembershipInput := (m, (gens, target))
    set N := (encPermMembershipInput inp).length
    have hm : m ≤ N := length_encPermMembershipInput_ge_m inp
    have hgens_le : gens.length ≤ N := length_encPermMembershipInput_ge_gens inp
    let g := paddedGens hm gens
    let G := Subgroup.closure (Set.range g)
    let τ := extendPermHom hm (permOfList m target)
    have hG_eq : G = (permSubgroupOfGens m gens).map (extendPermHom hm) :=
      closure_paddedGens_eq hm gens hgens_le
    have hGb' : IsBoundedPermGroup b G :=
      hG_eq ▸ isBoundedPermGroup_map_extendPermHom hm hb hGb
    have hcomm' : ∀ a ∈ G, ∀ c ∈ G, a * c = c * a :=
      hG_eq ▸ comm_map_extendPermHom hm hcomm
    have hmem_iff : permOfList m target ∈ permSubgroupOfGens m gens ↔ τ ∈ G := by
      rw [hG_eq]
      constructor
      · intro h; exact ⟨permOfList m target, h, rfl⟩
      · rintro ⟨σ, hσ, heq⟩
        exact (extendPermHom_injective hm heq) ▸ hσ
    rw [hmem_iff]
    let x0 : ℕ → Bool := S0.eval N fun i ↦ (encPermMembershipInput inp).getD i false
    let x1 : ℕ → Bool := (mcOrbitStage b).eval N x0
    let x2 : ℕ → Bool := (mcRepRankPresStage b).eval N x1
    let x3 : ℕ → Bool := (mcStage3 b).eval N x2
    have hx0_gen (j u v : Fin N) :
        x0 (j.val * (N * N) + u.val * N + v.val) = decide (g j u = v) := by
      have hlt : j.val * (N * N) + u.val * N + v.val < mcPermBitsLen N := by
        have := mc_pair_lt (show j.val < N + 1 by omega) (mc_pair_lt u.isLt v.isLt)
        rw [mcPermBitsLen_eq]; omega
      dsimp only [x0]
      rw [hS0_eval inp _ hlt]
      exact mcExtractBit_gen_eq hgens j u v
    have hx0_tar (u v : Fin N) :
        x0 (N * (N * N) + u.val * N + v.val) = decide (τ u = v) := by
      have hlt : N * (N * N) + u.val * N + v.val < mcPermBitsLen N := by
        have := mc_pair_lt (show N < N + 1 by omega) (mc_pair_lt u.isLt v.isLt)
        rw [mcPermBitsLen_eq]; omega
      dsimp only [x0]
      rw [hS0_eval inp _ hlt]
      exact mcExtractBit_target_eq htarget u v
    obtain ⟨hx1_keep, hx1_orb⟩ := eval_mcOrbitStage x0 g hGb' hx0_gen
    have hx1_tar (u v : Fin N) :
        x1 (N * (N * N) + u.val * N + v.val) = decide (τ u = v) := by
      have hlt : N * (N * N) + u.val * N + v.val < mcPermBitsLen N := by
        have := mc_pair_lt (show N < N + 1 by omega) (mc_pair_lt u.isLt v.isLt)
        rw [mcPermBitsLen_eq]; omega
      dsimp only [x1]
      rw [hx1_keep _ hlt, hx0_tar u v]
    obtain ⟨hx2_keep, hx2_rep, hx2_rank, hx2_pres⟩ :=
      eval_mcRepRankPresStage x1 G hGb' τ hx1_tar hx1_orb
    have hx2_gen (j u v : Fin N) :
        x2 (j.val * (N * N) + u.val * N + v.val) = decide (g j u = v) := by
      have hlt : j.val * (N * N) + u.val * N + v.val < mcPermBitsLen N := by
        have := mc_pair_lt (show j.val < N + 1 by omega) (mc_pair_lt u.isLt v.isLt)
        rw [mcPermBitsLen_eq]; omega
      dsimp only [x2]
      rw [hx2_keep _ hlt]
      dsimp only [x1]
      rw [hx1_keep _ hlt, hx0_gen j u v]
    have hx2_tar (u v : Fin N) :
        x2 (N * (N * N) + u.val * N + v.val) = decide (τ u = v) := by
      have hlt : N * (N * N) + u.val * N + v.val < mcPermBitsLen N := by
        have := mc_pair_lt (show N < N + 1 by omega) (mc_pair_lt u.isLt v.isLt)
        rw [mcPermBitsLen_eq]; omega
      dsimp only [x2]
      rw [hx2_keep _ hlt, hx1_tar u v]
    obtain ⟨hx3_rep, hx3_pres, hx3_genP, hx3_tauP, hx3_genS⟩ :=
      eval_mcStage3 hb x2 g τ hGb' hx2_gen hx2_tar hx2_rep hx2_rank hx2_pres
    have hS_eq : alg inp = (mcFinalStage b).eval N x3 0 := by
      dsimp only [alg, S, S3, S2, S1, x3, x2, x1, x0]
      rw [StageSpec.eval_seq _ _ _ N _ (by rw [outLen_mcFinalStage]; exact Nat.zero_lt_one)]
      refine StageSpec.eval_congr (mcFinalStage b) N (fun k hk ↦ ?_) 0
      rw [inLen_mcFinalStage] at hk
      rw [StageSpec.eval_seq _ _ _ N _ (by rw [outLen_mcStage3]; exact hk)]
      refine StageSpec.eval_congr (mcStage3 b) N (fun k2 hk2 ↦ ?_) k
      rw [inLen_mcStage3] at hk2
      rw [StageSpec.eval_seq _ _ _ N _ (by rw [outLen_mcRepRankPresStage]; exact hk2)]
      refine StageSpec.eval_congr (mcRepRankPresStage b) N (fun k1 hk1 ↦ ?_) k2
      rw [inLen_mcRepRankPresStage] at hk1
      rw [StageSpec.eval_seq _ _ _ N _ (by rw [outLen_mcOrbitStage]; exact hk1)]
    rw [show alg (m, (gens, target)) = (mcFinalStage b).eval N x3 0 from hS_eq]
    unfold mcFinalStage
    rw [StageSpec.eval_seq _ _ _ N x3 (by rw [outLen_mcAnd3Stage]; exact Nat.zero_lt_one),
      eval_mcAnd3Stage, Bool.and_eq_true, Bool.and_eq_true]
    have hbit0 : (mcFinalPreStage b).eval N x3 0 = x3 N := by
      unfold mcFinalPreStage
      rw [StageSpec.eval_par _ _ _ N x3 (by
        rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcTauInHuStage]
        dsimp only; omega)]
      simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcTauInHuStage,
        show 0 < 1 + 1 by omega, ↓reduceIte]
      rw [StageSpec.eval_par _ _ _ N x3 (by rw [StageSpec.outLen_rewireConst]; omega)]
      simp only [StageSpec.outLen_rewireConst, Nat.zero_lt_one, ↓reduceIte]
      rw [StageSpec.eval_rewireConst (mcStage3OutLen b) (fun _ ↦ 1) _ _ _ _ _ _ _ N x3
        Nat.zero_lt_one]
      simp only [show N < mcStage3OutLen b N by rw [mcStage3OutLen_eq]; omega, ↓reduceIte]
    have hbit1 : (mcFinalPreStage b).eval N x3 1 = (mcTauInHuStage b).eval N x3 0 := by
      unfold mcFinalPreStage
      rw [StageSpec.eval_par _ _ _ N x3 (by
        rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcTauInHuStage]
        dsimp only; omega)]
      simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcTauInHuStage,
        show 1 < 1 + 1 by omega, ↓reduceIte]
      rw [StageSpec.eval_par _ _ _ N x3 (by
        rw [StageSpec.outLen_rewireConst, outLen_mcTauInHuStage]; dsimp only; omega)]
      simp only [StageSpec.outLen_rewireConst, lt_self_iff_false, ↓reduceIte, Nat.sub_self]
    have hbit2 : (mcFinalPreStage b).eval N x3 2 =
        (mcAllPrimesCore b (primesLe b)
          (fun _ hp ↦ ⟨(mem_primesLe_iff.mp hp).2, log_pos_of_mem_primesLe hp⟩)).1.eval N x3 0 := by
      unfold mcFinalPreStage
      rw [StageSpec.eval_par _ _ _ N x3 (by
        rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcTauInHuStage,
          (mcAllPrimesCore b (primesLe b) _).2.2]
        dsimp only; omega)]
      simp only [StageSpec.outLen_par, StageSpec.outLen_rewireConst, outLen_mcTauInHuStage,
        show ¬(2 < 1 + 1) by omega, ↓reduceIte, Nat.sub_self]
    rw [hbit0, hbit1, hbit2, hx3_pres, mem_abelian_bounded_iff_linear g hGb' hcomm' τ]
    constructor
    · rintro ⟨⟨hpres, htau⟩, hlin⟩
      refine ⟨hpres,
        (eval_mcTauInHuStage x3 g τ hGb' hpres hx3_rep (hx3_tauP hpres) hx3_genS).mp htau,
        (eval_mcAllPrimesCore hb x3 g τ hGb' hpres hx3_rep hx3_genP (hx3_tauP hpres) hx3_genS
          (primesLe b) _).mp hlin⟩
    · rintro ⟨hpres, htau, hlin⟩
      exact ⟨⟨hpres,
        (eval_mcTauInHuStage x3 g τ hGb' hpres hx3_rep (hx3_tauP hpres) hx3_genS).mpr htau⟩,
        (eval_mcAllPrimesCore hb x3 g τ hGb' hpres hx3_rep hx3_genP (hx3_tauP hpres) hx3_genS
          (primesLe b) _).mpr hlin⟩
  · have hb0 : b = 0 := by omega
    subst hb0
    let S := StageSpec.constBits id (fun _ ↦ 1) (fun _ ↦ true)
      poly_id_nat (poly_const 1) budget_id_nat (budget_const 1)
      (ComputableInSpace.const (encIn := encPair encNat encNat) true)
    refine ⟨fun _ ↦ true, S.toLogSpaceUniformNC (StageSpec.inLen_constBits ..)
      (fun N ↦ by dsimp only [S]; rw [StageSpec.outLen_constBits]) 1
      (fun N ↦ by
        dsimp only [S]; rw [StageSpec.depthBound_constBits, Nat.one_mul]
        exact Nat.one_le_pow _ _ (by omega))
      (fun inp ↦ by
        dsimp only [S]
        rw [StageSpec.eval_constBits _ _ _ _ _ _ _ _ _ _ Nat.zero_lt_one]),
      fun m gens target _ _ hGb _ ↦ ?_⟩
    have hm0 : m = 0 := by
      by_contra hne
      have hpos : 0 < m := Nat.pos_of_ne_zero hne
      have hle := isBoundedPermGroup_iff.mp hGb ⟨0, hpos⟩
      have hcard : 0 < Nat.card (permOrbit (permSubgroupOfGens m gens) ⟨0, hpos⟩) := by
        rw [Nat.card_pos_iff]
        exact ⟨⟨⟨0, hpos⟩, mem_permOrbit_iff.mpr ⟨1, Subgroup.one_mem _, rfl⟩⟩, inferInstance⟩
      omega
    subst hm0
    have h1 : permOfList 0 target = 1 := Subsingleton.elim _ _
    simp [h1]

end McKenzieCook

end Papers.arxiv_0909_5313
