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

public import Papers.arxiv_0909_5313.McKenzieCookRank

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbit-Restriction and Generator-Subset `NC^2` Stage for McKenzie–Cook

This module constructs Stage 3 of the logspace-uniform `NC^2` circuit for `b`-bounded Abelian
permutation-group membership (`thm_Luks_algo`, `Arvind.tex:362-365`), computing `hasRank[u, a]`,
`edgeRestr[u, j, a, c]`, one-hot restricted permutation indicators `isPerm[u, j, idx]` over
`Equiv.Perm (Fin b)`, and the orbit generator subset indicator `inGenSet[u, idx]` in `O(log N)`
depth.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

section McKenzieCookRestr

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

/-- Number of permutations of `Fin b` (`b!`). -/
def mcPermCard (b : ℕ) : ℕ :=
  Fintype.card (Equiv.Perm (Fin b))

theorem mcPermCard_pos (b : ℕ) : 0 < mcPermCard b :=
  Fintype.card_pos

/-- Canonical enumeration of `Equiv.Perm (Fin b)`. -/
noncomputable def mcPermEquiv (b : ℕ) : Equiv.Perm (Fin b) ≃ Fin (mcPermCard b) :=
  Fintype.equivFin (Equiv.Perm (Fin b))

/-! ### Stage 3: Orbit Restrictions, One-Hot Permutation Codes, and Generator Subsets -/

/-- `O(log N)`-depth stage computing `hasRank[u, a]` (`N * b` bits) from `mcStage2OutLen b N`. -/
private def mcHasRankGather (b : ℕ) : StageSpec :=
  have hNb_poly := poly_mul poly_id_nat (poly_const b)
  have hNb_space := budget_natMul budget_id_nat (budget_const b)
  StageSpec.rewireConst (mcStage2OutLen b) (fun N ↦ N * b * N)
    (fun q ↦
      let N := q.1
      let idx := q.2
      if N = 0 ∨ b = 0 then mcStage2OutLen b N
      else
        let ua := idx / N
        let x := idx % N
        let u := ua / b
        let a := ua % b
        mcPermBitsLen N + N + ((u * N + x) * b + a))
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with h0
      · omega
      · have hNpos : 0 < N := by omega
        have hbpos : 0 < b := by omega
        have hua : idx / N < N * b := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have hx : idx % N < N := Nat.mod_lt _ hNpos
        have hu : idx / N / b < N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hua)
        have ha : idx / N % b < b := Nat.mod_lt _ hbpos
        have hloc := mc_pair_lt (mc_pair_lt hu hx) ha
        rw [mcStage2OutLen_eq]; omega)
    (poly_mcStage2OutLen b) (poly_mul hNb_poly poly_id_nat)
    (budget_mcStage2OutLen b) (budget_natMul hNb_space budget_id_nat)
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hOut := budget_comp_linear (budget_mcStage2OutLen b) hN
      have hPerm := budget_comp_linear budget_mcPermBitsLen hN
      have hua := budget_natDiv hidx hN
      have hx := budget_natMod hidx hN
      have hu := budget_natDiv hua (budget_const b)
      have ha := budget_natMod hua (budget_const b)
      have haddr := budget_natAdd (budget_natAdd hPerm hN)
        (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hu hN) hx) (budget_const b)) ha)
      have hbr := budget_ite (budget_natEq (budget_const b) (budget_const 0)) hOut haddr
      exact (budget_ite (budget_natEq hN (budget_const 0)) hOut hbr).of_enc_eq fun q ↦ by
        congr 1; dsimp only
        by_cases h1 : q.1 = 0
        · simp [h1]
        · by_cases h2 : b = 0 <;> simp [h1, h2])

private def mcHasRankStage (b : ℕ) : StageSpec :=
  have hNb_poly := poly_mul poly_id_nat (poly_const b)
  have hNb_space := budget_natMul budget_id_nat (budget_const b)
  let ors := (boolTreeStage true id poly_id_nat budget_id_nat).fanout (fun N ↦ N * b)
    hNb_poly hNb_space
  (mcHasRankGather b).seq ors (by
    dsimp only [ors]; unfold mcHasRankGather
    rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_rewireConst]; rfl)

private theorem inLen_mcHasRankStage (b : ℕ) : (mcHasRankStage b).inLen = mcStage2OutLen b := by
  unfold mcHasRankStage; rw [StageSpec.inLen_seq]
  unfold mcHasRankGather; rw [StageSpec.inLen_rewireConst]

private theorem outLen_mcHasRankStage (b : ℕ) : (mcHasRankStage b).outLen = fun N ↦ N * b := by
  unfold mcHasRankStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolTreeStage]
  funext N; ring

private theorem depth_mcHasRankStage_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcHasRankStage b).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  refine ⟨1 + 2 + 2 * (Cor + 1), fun N ↦ ?_⟩
  unfold mcHasRankStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_fanout, depthBound_boolTreeStage]
  unfold mcHasRankGather
  rw [StageSpec.depthBound_rewireConst]
  simp only [↓reduceIte, hCor N, id]
  have hclog : Nat.clog 2 (max 2 N) ≤ 2 * (Nat.log 2 N + 1) := by
    have hpow : max 2 N ≤ 2 ^ (2 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two N
      exact max_le (le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
        (le_trans hlt.le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.clog_le_of_le_pow hpow
  have hmul := Nat.mul_le_mul_right (Cor + 1) hclog
  have hstep : 2 * (Nat.log 2 N + 1) * (Cor + 1) = 2 * (Cor + 1) * (Nat.log 2 N + 1) := by ring
  calc 1 + (1 + (1 + Nat.clog 2 (max 2 N) * (Cor + 1)))
      ≤ 1 + 2 + 2 * (Cor + 1) * (Nat.log 2 N + 1) := by omega
    _ ≤ (1 + 2 + 2 * (Cor + 1)) * (Nat.log 2 N + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

private theorem eval_mcHasRankStage {b N : ℕ} (z : ℕ → Bool)
    (G : Subgroup (Equiv.Perm (Fin N)))
    (hz : ∀ (u x : Fin N) (a : Fin b),
      z (mcPermBitsLen N + N + ((u.val * N + x.val) * b + a.val)) = true ↔
        x ∈ permOrbit G u ∧ orbitRank G u x = a.val)
    (u : Fin N) (a : Fin b) :
    (mcHasRankStage b).eval N z (u.val * b + a.val) = true ↔
      ∃ x : Fin N, x ∈ permOrbit G u ∧ orbitRank G u x = a.val := by
  have hNpos : 0 < N := by have := u.isLt; omega
  have hbpos : 0 < b := by have := a.isLt; omega
  have hua : u.val * b + a.val < N * b := mc_pair_lt u.isLt a.isLt
  unfold mcHasRankStage
  rw [StageSpec.eval_seq _ _ _ N z (by
    rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
  have hf : u.val * b + a.val =
      (u.val * b + a.val) * (boolTreeStage true id poly_id_nat budget_id_nat).outLen N + 0 := by
    rw [outLen_boolTreeStage]; dsimp only; ring
  rw [hf, StageSpec.eval_fanout (fun M ↦ M * b) _ _ _ N _ hua
    (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one), eval_boolTreeStage_or]
  simp only [id, inLen_boolTreeStage]
  constructor
  · rintro ⟨x, hx, hval⟩
    have htot := mc_pair_lt hua hx
    unfold mcHasRankGather at hval
    rw [StageSpec.eval_rewireConst (mcStage2OutLen b) (fun M ↦ M * b * M) _ _ _ _ _ _ _ N z htot]
      at hval
    have hlt2 : mcPermBitsLen N + N + ((u.val * N + x) * b + a.val) < mcStage2OutLen b N := by
      have := mc_pair_lt (mc_pair_lt u.isLt hx) a.isLt; rw [mcStage2OutLen_eq]; omega
    simp only [show ¬(N = 0 ∨ b = 0) by omega, ↓reduceIte, mc_mul_add_div hx, mc_mul_add_mod hx,
      mc_mul_add_div a.isLt, mc_mul_add_mod a.isLt, hlt2] at hval
    exact ⟨⟨x, hx⟩, (hz u ⟨x, hx⟩ a).mp hval⟩
  · rintro ⟨x, hmem, hrk⟩
    refine ⟨x.val, x.isLt, ?_⟩
    have htot := mc_pair_lt hua x.isLt
    unfold mcHasRankGather
    rw [StageSpec.eval_rewireConst (mcStage2OutLen b) (fun M ↦ M * b * M) _ _ _ _ _ _ _ N z htot]
    have hlt2 : mcPermBitsLen N + N + ((u.val * N + x.val) * b + a.val) < mcStage2OutLen b N := by
      have := mc_pair_lt (mc_pair_lt u.isLt x.isLt) a.isLt; rw [mcStage2OutLen_eq]; omega
    simp only [show ¬(N = 0 ∨ b = 0) by omega, ↓reduceIte, mc_mul_add_div x.isLt,
      mc_mul_add_mod x.isLt, mc_mul_add_div a.isLt, mc_mul_add_mod a.isLt, hlt2]
    exact (hz u x a).mpr ⟨hmem, hrk⟩

/-- Constant-depth 3-input Boolean AND gate. -/
def mcAnd3Stage : StageSpec :=
  StageSpec.ofTruthTable (wIn := 3) (wOut := 1) fun v _ ↦
    v ⟨0, by omega⟩ && v ⟨1, by omega⟩ && v ⟨2, by omega⟩

theorem inLen_mcAnd3Stage : mcAnd3Stage.inLen = fun _ ↦ 3 := by
  unfold mcAnd3Stage; rw [StageSpec.inLen_ofTruthTable]

theorem outLen_mcAnd3Stage : mcAnd3Stage.outLen = fun _ ↦ 1 := by
  unfold mcAnd3Stage; rw [StageSpec.outLen_ofTruthTable]

theorem depthBound_mcAnd3Stage : ∃ C : ℕ, ∀ N, mcAnd3Stage.depthBound N = C :=
  StageSpec.depthBound_ofTruthTable
    (f := fun (v : Fin 3 → Bool) (_ : Fin 1) ↦
      v ⟨0, by omega⟩ && v ⟨1, by omega⟩ && v ⟨2, by omega⟩)

theorem eval_mcAnd3Stage (N : ℕ) (x : ℕ → Bool) :
    mcAnd3Stage.eval N x 0 = (x 0 && x 1 && x 2) := by
  unfold mcAnd3Stage
  rw [StageSpec.eval_ofTruthTable _ N x (by omega : 0 < 1)]

/-- Pre-stage for `mcEdgeRestrStage`: computes `elemAtRank[u, x, a] ∧ perms[j, x, y] ∧
elemAtRank[u, y, c]` for all `(u, j, a, c, x, y)`. -/
private def mcEdgeRestrPre (b : ℕ) : StageSpec :=
  have hN1_poly := poly_add poly_id_nat (poly_const 1)
  have hN1_space := budget_natAdd budget_id_nat (budget_const 1)
  have hNN1_poly := poly_mul poly_id_nat hN1_poly
  have hNN1_space := budget_natMul budget_id_nat hN1_space
  have hQ_poly := poly_mul hNN1_poly (poly_const (b * b))
  have hQ_space := budget_natMul hNN1_space (budget_const (b * b))
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  have hM_poly := poly_mul hQ_poly hN2_poly
  have hM_space := budget_natMul hQ_space hN2_space
  let gather := StageSpec.rewireConst (mcStage2OutLen b)
    (fun N ↦ N * (N + 1) * (b * b) * (N * N) * 3)
    (fun q ↦
      let N := q.1
      let idx := q.2
      if N = 0 ∨ b = 0 then mcStage2OutLen b N
      else
        let cell := idx / 3
        let s := idx % 3
        let qIdx := cell / (N * N)
        let xy := cell % (N * N)
        let x := xy / N
        let y := xy % N
        let uj := qIdx / (b * b)
        let ac := qIdx % (b * b)
        let u := uj / (N + 1)
        let j := uj % (N + 1)
        let a := ac / b
        let c := ac % b
        if s = 0 then mcPermBitsLen N + N + ((u * N + x) * b + a)
        else if s = 1 then j * (N * N) + x * N + y
        else mcPermBitsLen N + N + ((u * N + y) * b + c))
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with h0 hs0 hs1
      · omega
      · have hNpos : 0 < N := by omega
        have hbpos : 0 < b := by omega
        have hcell : idx / 3 < N * (N + 1) * (b * b) * (N * N) :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
        have hq : idx / 3 / (N * N) < N * (N + 1) * (b * b) :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcell)
        have hxy : idx / 3 % (N * N) < N * N := Nat.mod_lt _ (Nat.mul_pos hNpos hNpos)
        have hx : idx / 3 % (N * N) / N < N := Nat.div_lt_of_lt_mul hxy
        have huj : idx / 3 / (N * N) / (b * b) < N * (N + 1) := mc_div_lt_left hq
        have hac : idx / 3 / (N * N) % (b * b) < b * b := Nat.mod_lt _ (Nat.mul_pos hbpos hbpos)
        have hu : idx / 3 / (N * N) / (b * b) / (N + 1) < N := mc_div_lt_left huj
        have ha : idx / 3 / (N * N) % (b * b) / b < b := Nat.div_lt_of_lt_mul hac
        have hloc := mc_pair_lt (mc_pair_lt hu hx) ha
        rw [mcStage2OutLen_eq]; omega
      · have hNpos : 0 < N := by omega
        have hbpos : 0 < b := by omega
        have hcell : idx / 3 < N * (N + 1) * (b * b) * (N * N) := mc_div_lt_left hidx
        have hq : idx / 3 / (N * N) < N * (N + 1) * (b * b) := mc_div_lt_left hcell
        have hxy : idx / 3 % (N * N) < N * N := Nat.mod_lt _ (Nat.mul_pos hNpos hNpos)
        have hx : idx / 3 % (N * N) / N < N := Nat.div_lt_of_lt_mul hxy
        have hy : idx / 3 % (N * N) % N < N := Nat.mod_lt _ hNpos
        have hj : idx / 3 / (N * N) / (b * b) % (N + 1) < N + 1 := Nat.mod_lt _ (by omega)
        have hloc := mc_pair_lt hj (mc_pair_lt hx hy)
        rw [mcStage2OutLen_eq, mcPermBitsLen_eq]; omega
      · have hNpos : 0 < N := by omega
        have hbpos : 0 < b := by omega
        have hcell : idx / 3 < N * (N + 1) * (b * b) * (N * N) := mc_div_lt_left hidx
        have hq : idx / 3 / (N * N) < N * (N + 1) * (b * b) := mc_div_lt_left hcell
        have hxy : idx / 3 % (N * N) < N * N := Nat.mod_lt _ (Nat.mul_pos hNpos hNpos)
        have hy : idx / 3 % (N * N) % N < N := Nat.mod_lt _ hNpos
        have huj : idx / 3 / (N * N) / (b * b) < N * (N + 1) := mc_div_lt_left hq
        have hu : idx / 3 / (N * N) / (b * b) / (N + 1) < N := mc_div_lt_left huj
        have hc : idx / 3 / (N * N) % (b * b) % b < b := Nat.mod_lt _ hbpos
        have hloc := mc_pair_lt (mc_pair_lt hu hy) hc
        rw [mcStage2OutLen_eq]; omega)
    (poly_mcStage2OutLen b) (poly_mul hM_poly (poly_const 3))
    (budget_mcStage2OutLen b) (budget_natMul hM_space (budget_const 3))
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hOut := budget_comp_linear (budget_mcStage2OutLen b) hN
      have hPerm := budget_comp_linear budget_mcPermBitsLen hN
      have hN1 := budget_natAdd hN (budget_const 1)
      have hN2 := budget_natMul hN hN
      have hcell := budget_natDiv hidx (budget_const 3)
      have hs := budget_natMod hidx (budget_const 3)
      have hq := budget_natDiv hcell hN2
      have hxy := budget_natMod hcell hN2
      have hx := budget_natDiv hxy hN
      have hy := budget_natMod hxy hN
      have huj := budget_natDiv hq (budget_const (b * b))
      have hac := budget_natMod hq (budget_const (b * b))
      have hu := budget_natDiv huj hN1
      have hj := budget_natMod huj hN1
      have ha := budget_natDiv hac (budget_const b)
      have hc := budget_natMod hac (budget_const b)
      have h0 := budget_natAdd (budget_natAdd hPerm hN)
        (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hu hN) hx) (budget_const b)) ha)
      have h1 := budget_natAdd (budget_natAdd (budget_natMul hj hN2) (budget_natMul hx hN)) hy
      have h2 := budget_natAdd (budget_natAdd hPerm hN)
        (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hu hN) hy) (budget_const b)) hc)
      have hsel := budget_ite (budget_natEq hs (budget_const 0)) h0
        (budget_ite (budget_natEq hs (budget_const 1)) h1 h2)
      have hbr := budget_ite (budget_natEq (budget_const b) (budget_const 0)) hOut hsel
      exact (budget_ite (budget_natEq hN (budget_const 0)) hOut hbr).of_enc_eq fun q ↦ by
        congr 1; dsimp only
        by_cases h1 : q.1 = 0
        · simp [h1]
        · by_cases h2 : b = 0 <;> simp [h1, h2])
  let ands := mcAnd3Stage.fanout (fun N ↦ N * (N + 1) * (b * b) * (N * N)) hM_poly hM_space
  gather.seq ands (by
    dsimp only [gather, ands]
    rw [StageSpec.inLen_fanout, inLen_mcAnd3Stage, StageSpec.outLen_rewireConst])

private theorem outLen_mcEdgeRestrPre (b : ℕ) :
    (mcEdgeRestrPre b).outLen = fun N ↦ N * (N + 1) * (b * b) * (N * N) := by
  unfold mcEdgeRestrPre
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_mcAnd3Stage]
  funext N; ring

/-- `O(log N)`-depth stage computing `edgeRestr[u, j, a, c]` (`N * (N + 1) * (b * b)` bits). -/
private def mcEdgeRestrStage (b : ℕ) : StageSpec :=
  have hQ_poly := poly_mul (poly_mul poly_id_nat (poly_add poly_id_nat (poly_const 1)))
    (poly_const (b * b))
  have hQ_space := budget_natMul
    (budget_natMul budget_id_nat (budget_natAdd budget_id_nat (budget_const 1)))
    (budget_const (b * b))
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  let ors := (boolTreeStage true (fun N ↦ N * N) hN2_poly hN2_space).fanout
    (fun N ↦ N * (N + 1) * (b * b)) hQ_poly hQ_space
  (mcEdgeRestrPre b).seq ors (by
    dsimp only [ors]
    rw [StageSpec.inLen_fanout, inLen_boolTreeStage, outLen_mcEdgeRestrPre])

private theorem inLen_mcEdgeRestrStage (b : ℕ) : (mcEdgeRestrStage b).inLen = mcStage2OutLen b := by
  unfold mcEdgeRestrStage; rw [StageSpec.inLen_seq]
  unfold mcEdgeRestrPre; rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

private theorem outLen_mcEdgeRestrStage (b : ℕ) :
    (mcEdgeRestrStage b).outLen = fun N ↦ N * (N + 1) * (b * b) := by
  unfold mcEdgeRestrStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolTreeStage]
  funext N; ring

private theorem depth_mcEdgeRestrStage_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcEdgeRestrStage b).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Cand3, hCand3⟩ := depthBound_mcAnd3Stage
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  refine ⟨1 + Cand3 + 2 + 3 * (Cor + 1), fun N ↦ ?_⟩
  unfold mcEdgeRestrStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_fanout, depthBound_boolTreeStage]
  unfold mcEdgeRestrPre
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst, StageSpec.depthBound_fanout,
    hCand3 N]
  simp only [↓reduceIte, hCor N]
  have hclog : Nat.clog 2 (max 2 (N * N)) ≤ 3 * (Nat.log 2 N + 1) := by
    have hpow : max 2 (N * N) ≤ 2 ^ (3 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two N
      have h2 : N * N ≤ 2 ^ (2 * (Nat.log 2 N + 1)) := by
        calc N * N ≤ 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) :=
              Nat.mul_le_mul hlt.le hlt.le
          _ = 2 ^ (2 * (Nat.log 2 N + 1)) := by rw [← pow_add]; congr 1; ring
      exact max_le (le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
        (h2.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.clog_le_of_le_pow hpow
  have hmul := Nat.mul_le_mul_right (Cor + 1) hclog
  have hstep : 3 * (Nat.log 2 N + 1) * (Cor + 1) = 3 * (Cor + 1) * (Nat.log 2 N + 1) := by ring
  have hC3' : Cand3 ≤ Cand3 * (Nat.log 2 N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc 1 + Cand3 + (1 + (1 + Nat.clog 2 (max 2 (N * N)) * (Cor + 1)))
      ≤ 1 + Cand3 + 2 + 3 * (Cor + 1) * (Nat.log 2 N + 1) := by omega
    _ ≤ (1 + Cand3 + 2 + 3 * (Cor + 1)) * (Nat.log 2 N + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

private theorem eval_mcEdgeRestrStage {b N : ℕ} (z : ℕ → Bool)
    (G : Subgroup (Equiv.Perm (Fin N))) (σ : Fin (N + 1) → Equiv.Perm (Fin N))
    (hperm : ∀ (j : Fin (N + 1)) (x y : Fin N),
      z (j.val * (N * N) + x.val * N + y.val) = decide (σ j x = y))
    (hrank : ∀ (u x : Fin N) (a : Fin b),
      z (mcPermBitsLen N + N + ((u.val * N + x.val) * b + a.val)) = true ↔
        x ∈ permOrbit G u ∧ orbitRank G u x = a.val)
    (u : Fin N) (j : Fin (N + 1)) (a c : Fin b) :
    (mcEdgeRestrStage b).eval N z ((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val)) =
      true ↔
        ∃ x y : Fin N, x ∈ permOrbit G u ∧ orbitRank G u x = a.val ∧
          y ∈ permOrbit G u ∧ orbitRank G u y = c.val ∧ σ j x = y := by
  have hNpos : 0 < N := by have := u.isLt; omega
  have hbpos : 0 < b := by have := a.isLt; omega
  have huj : u.val * (N + 1) + j.val < N * (N + 1) := mc_pair_lt u.isLt j.isLt
  have hac : a.val * b + c.val < b * b := mc_pair_lt a.isLt c.isLt
  have hq : (u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val) < N * (N + 1) * (b * b) :=
    mc_pair_lt huj hac
  unfold mcEdgeRestrStage
  rw [StageSpec.eval_seq _ _ _ N z (by
    rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
  have hN2_poly : ∃ d, ∀ M, M * M ≤ (M + 2) ^ d := poly_mul poly_id_nat poly_id_nat
  have hN2_space : ComputableInSpace (fun M ↦ M * M) encNat encNat fun M ↦ (encNat M).length :=
    budget_natMul budget_id_nat budget_id_nat
  have hf : (u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val) =
      ((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val)) *
        (boolTreeStage true (fun M ↦ M * M) hN2_poly hN2_space).outLen N + 0 := by
    rw [outLen_boolTreeStage]; dsimp only; ring
  rw [hf, StageSpec.eval_fanout (fun M ↦ M * (M + 1) * (b * b)) _ _ _ N _ hq
    (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one), eval_boolTreeStage_or]
  rw [inLen_boolTreeStage]
  have hcell (x y : Fin N) :
      (mcEdgeRestrPre b).eval N z
        (((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val)) * (N * N) +
          (x.val * N + y.val)) = true ↔
        x ∈ permOrbit G u ∧ orbitRank G u x = a.val ∧
          y ∈ permOrbit G u ∧ orbitRank G u y = c.val ∧ σ j x = y := by
    have hxy := mc_pair_lt x.isLt y.isLt
    have hM := mc_pair_lt hq hxy
    unfold mcEdgeRestrPre
    rw [StageSpec.eval_seq _ _ _ N z (by
      rw [StageSpec.outLen_fanout, outLen_mcAnd3Stage]; dsimp only; omega)]
    have hf2 :
        ((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val)) * (N * N) +
          (x.val * N + y.val) =
        (((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val)) * (N * N) +
          (x.val * N + y.val)) * mcAnd3Stage.outLen N + 0 := by
      rw [outLen_mcAnd3Stage]; ring
    rw [hf2, StageSpec.eval_fanout (fun M ↦ M * (M + 1) * (b * b) * (M * M)) _ _ _ N _ hM
      (by rw [outLen_mcAnd3Stage]; exact Nat.zero_lt_one), eval_mcAnd3Stage, inLen_mcAnd3Stage]
    have h0 := mc_pair_lt hM (by omega : 0 < 3)
    have h1 := mc_pair_lt hM (by omega : 1 < 3)
    have h2 := mc_pair_lt hM (by omega : 2 < 3)
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N z h0,
      StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N z h1,
      StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N z h2]
    have hlt0 : mcPermBitsLen N + N + ((u.val * N + x.val) * b + a.val) < mcStage2OutLen b N := by
      have := mc_pair_lt (mc_pair_lt u.isLt x.isLt) a.isLt; rw [mcStage2OutLen_eq]; omega
    have hlt1 : j.val * (N * N) + x.val * N + y.val < mcStage2OutLen b N := by
      have := mc_pair_lt j.isLt hxy; rw [mcStage2OutLen_eq, mcPermBitsLen_eq]; omega
    have hlt2 : mcPermBitsLen N + N + ((u.val * N + y.val) * b + c.val) < mcStage2OutLen b N := by
      have := mc_pair_lt (mc_pair_lt u.isLt y.isLt) c.isLt; rw [mcStage2OutLen_eq]; omega
    simp only [show ¬(N = 0 ∨ b = 0) by omega, ↓reduceIte,
      mc_mul_add_div (by omega : 0 < 3), mc_mul_add_mod (by omega : 0 < 3),
      mc_mul_add_div (by omega : 1 < 3), mc_mul_add_mod (by omega : 1 < 3),
      mc_mul_add_div (by omega : 2 < 3), mc_mul_add_mod (by omega : 2 < 3),
      Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      mc_mul_add_div hxy, mc_mul_add_mod hxy, mc_mul_add_div y.isLt, mc_mul_add_mod y.isLt,
      mc_mul_add_div hac, mc_mul_add_mod hac, mc_mul_add_div j.isLt, mc_mul_add_mod j.isLt,
      mc_mul_add_div c.isLt, mc_mul_add_mod c.isLt, hlt0, hlt1, hlt2, hperm j x y]
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, hrank u x a, hrank u y c]
    tauto
  constructor
  · rintro ⟨xy, hxy, hval⟩
    let x : Fin N := ⟨xy / N, Nat.div_lt_of_lt_mul hxy⟩
    let y : Fin N := ⟨xy % N, Nat.mod_lt _ hNpos⟩
    have hxy_eq : xy = x.val * N + y.val := by
      dsimp only [x, y]; rw [Nat.mul_comm]; exact (Nat.div_add_mod xy N).symm
    rw [hxy_eq] at hval
    exact ⟨x, y, (hcell x y).mp hval⟩
  · rintro ⟨x, y, hx⟩
    exact ⟨x.val * N + y.val, mc_pair_lt x.isLt y.isLt, (hcell x y).mpr hx⟩

/-- Constant-size truth-table matching `(hasRank[u, ·], edgeRestr[u, j, ·, ·])` against each
`σ ∈ Equiv.Perm (Fin b)`. -/
private noncomputable def mcMatchPermGate (b : ℕ) : StageSpec :=
  StageSpec.ofTruthTable (wIn := b + b * b) (wOut := mcPermCard b) fun v idx ↦
    let σ := (mcPermEquiv b).symm idx
    decide (∀ a c : Fin b,
      (if v ⟨a.val, by omega⟩ then
        v ⟨b + (a.val * b + c.val), by have := mc_pair_lt a.isLt c.isLt; omega⟩
      else decide (a = c)) = decide (σ a = c))

private theorem inLen_mcMatchPermGate (b : ℕ) :
    (mcMatchPermGate b).inLen = fun _ ↦ b + b * b := by
  unfold mcMatchPermGate; rw [StageSpec.inLen_ofTruthTable]

private theorem outLen_mcMatchPermGate (b : ℕ) :
    (mcMatchPermGate b).outLen = fun _ ↦ mcPermCard b := by
  unfold mcMatchPermGate; rw [StageSpec.outLen_ofTruthTable]

private theorem depthBound_mcMatchPermGate (b : ℕ) :
    ∃ C : ℕ, ∀ N, (mcMatchPermGate b).depthBound N = C :=
  StageSpec.depthBound_ofTruthTable _

/-- Gather stage for `mcIsPermStage`: aligns `(hasRank[u, ·], edgeRestr[u, j, ·, ·])` per `(u, j)`.
-/
private def mcIsPermGather (b : ℕ) : StageSpec :=
  have hN1_poly := poly_add poly_id_nat (poly_const 1)
  have hN1_space := budget_natAdd budget_id_nat (budget_const 1)
  have hNN1_poly := poly_mul poly_id_nat hN1_poly
  have hNN1_space := budget_natMul budget_id_nat hN1_space
  have hNb_poly := poly_mul poly_id_nat (poly_const b)
  have hNb_space := budget_natMul budget_id_nat (budget_const b)
  have hIn_poly := poly_add hNb_poly (poly_mul hNN1_poly (poly_const (b * b)))
  have hIn_space := budget_natAdd hNb_space (budget_natMul hNN1_space (budget_const (b * b)))
  StageSpec.rewireConst (fun N ↦ N * b + N * (N + 1) * (b * b))
    (fun N ↦ N * (N + 1) * (b + b * b))
    (fun q ↦
      let N := q.1
      let idx := q.2
      if b = 0 then 0
      else
        let uj := idx / (b + b * b)
        let r := idx % (b + b * b)
        let u := uj / (N + 1)
        if r < b then u * b + r
        else N * b + (uj * (b * b) + (r - b)))
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with hb0 hr
      · omega
      · have hbpos : 0 < b := by omega
        have huj : idx / (b + b * b) < N * (N + 1) := mc_div_lt_left hidx
        have hu : idx / (b + b * b) / (N + 1) < N := mc_div_lt_left huj
        have := mc_pair_lt hu hr; omega
      · have hbpos : 0 < b := by omega
        have huj : idx / (b + b * b) < N * (N + 1) := mc_div_lt_left hidx
        have hrem : idx % (b + b * b) < b + b * b := Nat.mod_lt _ (by omega)
        have := mc_pair_lt huj (show idx % (b + b * b) - b < b * b by omega); omega)
    hIn_poly (poly_mul hNN1_poly (poly_const (b + b * b)))
    hIn_space (budget_natMul hNN1_space (budget_const (b + b * b)))
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hN1 := budget_natAdd hN (budget_const 1)
      have huj := budget_natDiv hidx (budget_const (b + b * b))
      have hr := budget_natMod hidx (budget_const (b + b * b))
      have hu := budget_natDiv huj hN1
      have h0 := budget_natAdd (budget_natMul hu (budget_const b)) hr
      have h1 := budget_natAdd (budget_natMul hN (budget_const b))
        (budget_natAdd (budget_natMul huj (budget_const (b * b)))
          (budget_natSub hr (budget_const b)))
      have hbr := budget_ite (budget_natLt hr (budget_const b)) h0 h1
      exact (budget_ite (budget_natEq (budget_const b) (budget_const 0))
        (budget_const 0) hbr).of_enc_eq fun q ↦ by
          congr 1; dsimp only; by_cases hb0 : b = 0 <;> simp [hb0])

/-- `O(1)`-depth stage turning `(hasRank, edgeRestr)` into one-hot `isPerm[u, j, idx]`. -/
private noncomputable def mcIsPermStage (b : ℕ) : StageSpec :=
  have hN1_poly := poly_add poly_id_nat (poly_const 1)
  have hN1_space := budget_natAdd budget_id_nat (budget_const 1)
  have hNN1_poly := poly_mul poly_id_nat hN1_poly
  have hNN1_space := budget_natMul budget_id_nat hN1_space
  let matchAll := (mcMatchPermGate b).fanout (fun N ↦ N * (N + 1)) hNN1_poly hNN1_space
  (mcIsPermGather b).seq matchAll (by
    dsimp only [matchAll]; unfold mcIsPermGather
    rw [StageSpec.inLen_fanout, inLen_mcMatchPermGate, StageSpec.outLen_rewireConst])

private theorem inLen_mcIsPermStage (b : ℕ) :
    (mcIsPermStage b).inLen = fun N ↦ N * b + N * (N + 1) * (b * b) := by
  unfold mcIsPermStage; rw [StageSpec.inLen_seq]
  unfold mcIsPermGather; rw [StageSpec.inLen_rewireConst]

private theorem outLen_mcIsPermStage (b : ℕ) :
    (mcIsPermStage b).outLen = fun N ↦ N * (N + 1) * mcPermCard b := by
  unfold mcIsPermStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_mcMatchPermGate]

private theorem depth_mcIsPermStage_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcIsPermStage b).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Cm, hCm⟩ := depthBound_mcMatchPermGate b
  refine ⟨1 + Cm, fun N ↦ ?_⟩
  unfold mcIsPermStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_fanout, hCm N]
  unfold mcIsPermGather
  rw [StageSpec.depthBound_rewireConst]
  have h1 : 1 ≤ Nat.log 2 N + 1 := by omega
  exact Nat.le_mul_of_pos_right (1 + Cm) h1

private theorem eval_mcIsPermStage {b N : ℕ} (hb : 1 ≤ b) (w : ℕ → Bool)
    (G : Subgroup (Equiv.Perm (Fin N))) (hG : IsBoundedPermGroup b G)
    (σ : Fin (N + 1) → Equiv.Perm (Fin N))
    (hHas : ∀ (u : Fin N) (a : Fin b),
      w (u.val * b + a.val) = true ↔ ∃ x : Fin N, x ∈ permOrbit G u ∧ orbitRank G u x = a.val)
    (hEdge : ∀ (u : Fin N) (j : Fin (N + 1)) (a c : Fin b),
      w (N * b + ((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val))) = true ↔
        ∃ x y : Fin N, x ∈ permOrbit G u ∧ orbitRank G u x = a.val ∧
          y ∈ permOrbit G u ∧ orbitRank G u y = c.val ∧ σ j x = y)
    (u : Fin N) (j : Fin (N + 1)) (hpres : ∀ x ∈ permOrbit G u, σ j x ∈ permOrbit G u)
    (idx : Fin (mcPermCard b)) :
    (mcIsPermStage b).eval N w ((u.val * (N + 1) + j.val) * mcPermCard b + idx.val) = true ↔
      (mcPermEquiv b).symm idx = orbitRestr G hG u (σ j) hpres := by
  have huj := mc_pair_lt u.isLt j.isLt
  have hOut : (mcMatchPermGate b).outLen N = mcPermCard b := by rw [outLen_mcMatchPermGate]
  have hIn : (mcMatchPermGate b).inLen N = b + b * b := by rw [inLen_mcMatchPermGate]
  unfold mcIsPermStage
  rw [StageSpec.eval_seq _ _ _ N w (by
    rw [StageSpec.outLen_fanout, outLen_mcMatchPermGate]; exact mc_pair_lt huj idx.isLt)]
  have hf : (u.val * (N + 1) + j.val) * mcPermCard b + idx.val =
      (u.val * (N + 1) + j.val) * (mcMatchPermGate b).outLen N + idx.val := by rw [hOut]
  rw [hf, StageSpec.eval_fanout (fun M ↦ M * (M + 1)) _ _ _ N _ huj
    (by rw [hOut]; exact idx.isLt)]
  rw [hIn]
  unfold mcMatchPermGate
  rw [StageSpec.eval_ofTruthTable _ N _ idx.isLt]
  dsimp only
  rw [decide_eq_true_eq]
  have hread_has (a : Fin b) :
      (mcIsPermGather b).eval N w ((u.val * (N + 1) + j.val) * (b + b * b) + a.val) =
        w (u.val * b + a.val) := by
    have hlt := mc_pair_lt huj (show a.val < b + b * b by omega)
    unfold mcIsPermGather
    rw [StageSpec.eval_rewireConst (fun M ↦ M * b + M * (M + 1) * (b * b))
      (fun M ↦ M * (M + 1) * (b + b * b)) _ _ _ _ _ _ _ N w hlt]
    have hltW : u.val * b + a.val < N * b + N * (N + 1) * (b * b) := by
      have := mc_pair_lt u.isLt a.isLt; omega
    simp only [show b ≠ 0 by omega, ↓reduceIte,
      mc_mul_add_div (show a.val < b + b * b by omega),
      mc_mul_add_mod (show a.val < b + b * b by omega),
      mc_mul_add_div j.isLt, a.isLt, hltW]
  have hread_edge (a c : Fin b) :
      (mcIsPermGather b).eval N w
          ((u.val * (N + 1) + j.val) * (b + b * b) + (b + (a.val * b + c.val))) =
        w (N * b + ((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val))) := by
    have hac := mc_pair_lt a.isLt c.isLt
    have hlt := mc_pair_lt huj (show b + (a.val * b + c.val) < b + b * b by omega)
    unfold mcIsPermGather
    rw [StageSpec.eval_rewireConst (fun M ↦ M * b + M * (M + 1) * (b * b))
      (fun M ↦ M * (M + 1) * (b + b * b)) _ _ _ _ _ _ _ N w hlt]
    have hltW : N * b + ((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val)) <
        N * b + N * (N + 1) * (b * b) := by
      have := mc_pair_lt huj hac; omega
    simp only [show b ≠ 0 by omega, ↓reduceIte,
      mc_mul_add_div (show b + (a.val * b + c.val) < b + b * b by omega),
      mc_mul_add_mod (show b + (a.val * b + c.val) < b + b * b by omega),
      show ¬(b + (a.val * b + c.val) < b) by omega, Nat.add_sub_cancel_left, hltW]
  have hiff (a c : Fin b) :
      ((if w (u.val * b + a.val) = true then
          w (N * b + ((u.val * (N + 1) + j.val) * (b * b) + (a.val * b + c.val)))
        else decide (a = c)) = true) ↔
        orbitRestr G hG u (σ j) hpres a = c := by
    rw [orbitRestr_matrix_iff G hG u (σ j) hpres a c]
    cases hw : w (u.val * b + a.val)
    · have hno : ¬∃ x : Fin N, x ∈ permOrbit G u ∧ orbitRank G u x = a.val := by
        rw [← hHas u a]; simp [hw]
      simp [hno]
    · have hex : ∃ x : Fin N, x ∈ permOrbit G u ∧ orbitRank G u x = a.val :=
        (hHas u a).mp hw
      simp only [↓reduceIte, hEdge u j a c, hex, true_and, not_true_eq_false, false_and, or_false]
  constructor
  · intro hall
    ext a
    have h1 := hall a (orbitRestr G hG u (σ j) hpres a)
    simp only [hread_has, hread_edge] at h1
    have htrue : (if w (u.val * b + a.val) = true then
        w (N * b + ((u.val * (N + 1) + j.val) * (b * b) +
          (a.val * b + (orbitRestr G hG u (σ j) hpres a).val)))
      else decide (a = orbitRestr G hG u (σ j) hpres a)) = true :=
      (hiff a _).mpr rfl
    rw [htrue] at h1
    exact congrArg Fin.val (decide_eq_true_eq.mp h1.symm)
  · intro heq a c
    simp only [hread_has, hread_edge, heq]
    rw [Bool.eq_iff_iff, hiff a c, decide_eq_true_eq]

/-- Stage 3A+B+C bundled with `isRep` and `presOrbits`:
output length `N + 1 + N * (N + 1) * mcPermCard b`. -/
private noncomputable def mcStage3Base (b : ℕ) : StageSpec :=
  let keepRP := StageSpec.rewireConst (mcStage2OutLen b) (fun N ↦ N + 1)
    (fun q ↦
      let N := q.1
      let idx := q.2
      if idx < N then mcPermBitsLen N + idx else mcPermBitsLen N + N + N * N * b)
    (fun N idx hidx ↦ by
      dsimp only; split_ifs <;> rw [mcStage2OutLen_eq] <;> omega)
    (poly_mcStage2OutLen b) (poly_add poly_id_nat (poly_const 1))
    (budget_mcStage2OutLen b) (budget_natAdd budget_id_nat (budget_const 1))
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hPerm := budget_comp_linear budget_mcPermBitsLen hN
      have h0 := budget_natAdd hPerm hidx
      have h1 := budget_natAdd (budget_natAdd hPerm hN)
        (budget_natMul (budget_natMul hN hN) (budget_const b))
      exact (budget_ite (budget_natLt hidx hN) h0 h1).of_enc_eq fun q ↦ by
        congr 1; simp only [decide_eq_true_eq])
  let he := (mcHasRankStage b).par (mcEdgeRestrStage b) (by
    rw [inLen_mcHasRankStage, inLen_mcEdgeRestrStage])
  let perms := he.seq (mcIsPermStage b) (by
    dsimp only [he]
    rw [inLen_mcIsPermStage, StageSpec.outLen_par, outLen_mcHasRankStage,
      outLen_mcEdgeRestrStage])
  keepRP.par perms (by
    dsimp only [keepRP, perms, he]
    rw [StageSpec.inLen_rewireConst, StageSpec.inLen_seq, StageSpec.inLen_par,
      inLen_mcHasRankStage])

private theorem outLen_mcStage3Base (b : ℕ) :
    (mcStage3Base b).outLen = fun N ↦ (N + 1) + N * (N + 1) * mcPermCard b := by
  unfold mcStage3Base
  rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
    outLen_mcIsPermStage]

/-- Total output width of Stage 3:
`(N + 1) + N * (N + 1) * P + N * P` (`isRep`, `presOrbits`, `isPerm`, `inGenSet`). -/
def mcStage3OutLen (b N : ℕ) : ℕ :=
  (N + 1) + N * (N + 1) * mcPermCard b + N * mcPermCard b

theorem mcStage3OutLen_eq (b N : ℕ) :
    mcStage3OutLen b N = (N + 1) + N * (N + 1) * mcPermCard b + N * mcPermCard b := by rfl

theorem poly_mcStage3OutLen (b : ℕ) : ∃ d, ∀ N, mcStage3OutLen b N ≤ (N + 2) ^ d :=
  poly_add (poly_add (poly_add poly_id_nat (poly_const 1))
    (poly_mul (poly_mul poly_id_nat (poly_add poly_id_nat (poly_const 1)))
      (poly_const (mcPermCard b))))
    (poly_mul poly_id_nat (poly_const (mcPermCard b)))

theorem budget_mcStage3OutLen (b : ℕ) :
    ComputableInSpace (mcStage3OutLen b) encNat encNat fun N ↦ (encNat N).length :=
  budget_natAdd (budget_natAdd (budget_natAdd budget_id_nat (budget_const 1))
    (budget_natMul (budget_natMul budget_id_nat (budget_natAdd budget_id_nat (budget_const 1)))
      (budget_const (mcPermCard b))))
    (budget_natMul budget_id_nat (budget_const (mcPermCard b)))

/-- Gather stage for `mcAddGenSetStage`: groups `isPerm[u, j, idx]` over `j < N` per `(u, idx)`. -/
private def mcAddGenSetGather (b : ℕ) : StageSpec :=
  let P := mcPermCard b
  have hPpos : 0 < P := mcPermCard_pos b
  have hBase_poly : ∃ d, ∀ N, (N + 1) + N * (N + 1) * P ≤ (N + 2) ^ d :=
    poly_add (poly_add poly_id_nat (poly_const 1))
      (poly_mul (poly_mul poly_id_nat (poly_add poly_id_nat (poly_const 1))) (poly_const P))
  have hBase_space :
      ComputableInSpace (fun N ↦ (N + 1) + N * (N + 1) * P) encNat encNat
        fun N ↦ (encNat N).length :=
    budget_natAdd (budget_natAdd budget_id_nat (budget_const 1))
      (budget_natMul (budget_natMul budget_id_nat (budget_natAdd budget_id_nat (budget_const 1)))
        (budget_const P))
  have hNP_poly := poly_mul poly_id_nat (poly_const P)
  have hNP_space := budget_natMul budget_id_nat (budget_const P)
  StageSpec.rewireConst (fun N ↦ (N + 1) + N * (N + 1) * P) (fun N ↦ N * P * N)
    (fun q ↦
      let N := q.1
      let idx := q.2
      if N = 0 then (N + 1) + N * (N + 1) * P
      else
        let up := idx / N
        let j := idx % N
        let u := up / P
        let p := up % P
        (N + 1) + ((u * (N + 1) + j) * P + p))
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with hN0
      · omega
      · have hup : idx / N < N * P := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have hj : idx % N < N := Nat.mod_lt _ (by omega)
        have hu : idx / N / P < N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hup)
        have hp : idx / N % P < P := Nat.mod_lt _ hPpos
        have := mc_pair_lt (mc_pair_lt hu (show idx % N < N + 1 by omega)) hp; omega)
    hBase_poly (poly_mul hNP_poly poly_id_nat)
    hBase_space (budget_natMul hNP_space budget_id_nat)
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hN1 := budget_natAdd hN (budget_const 1)
      have hOut := budget_natAdd hN1
        (budget_natMul (budget_natMul hN hN1) (budget_const P))
      have hup := budget_natDiv hidx hN
      have hj := budget_natMod hidx hN
      have hu := budget_natDiv hup (budget_const P)
      have hp := budget_natMod hup (budget_const P)
      have haddr := budget_natAdd hN1
        (budget_natAdd
          (budget_natMul (budget_natAdd (budget_natMul hu hN1) hj) (budget_const P)) hp)
      exact (budget_ite (budget_natEq hN (budget_const 0)) hOut haddr).of_enc_eq fun q ↦ by
        congr 1; simp only [decide_eq_true_eq])

/-- Stage 3.2: appends `inGenSet[u, idx] = ⋁_{j < N} isPerm[u, j, idx]` to `mcStage3Base`. -/
private def mcAddGenSetStage (b : ℕ) : StageSpec :=
  let P := mcPermCard b
  have hBase_poly : ∃ d, ∀ N, (N + 1) + N * (N + 1) * P ≤ (N + 2) ^ d :=
    poly_add (poly_add poly_id_nat (poly_const 1))
      (poly_mul (poly_mul poly_id_nat (poly_add poly_id_nat (poly_const 1))) (poly_const P))
  have hBase_space :
      ComputableInSpace (fun N ↦ (N + 1) + N * (N + 1) * P) encNat encNat
        fun N ↦ (encNat N).length :=
    budget_natAdd (budget_natAdd budget_id_nat (budget_const 1))
      (budget_natMul (budget_natMul budget_id_nat (budget_natAdd budget_id_nat (budget_const 1)))
        (budget_const P))
  have hNP_poly := poly_mul poly_id_nat (poly_const P)
  have hNP_space := budget_natMul budget_id_nat (budget_const P)
  let keep := StageSpec.rewireConst (fun N ↦ (N + 1) + N * (N + 1) * P)
    (fun N ↦ (N + 1) + N * (N + 1) * P) (fun q ↦ q.2) (fun _ _ hj ↦ by omega)
    hBase_poly hBase_poly hBase_space hBase_space (ComputableInSpace.snd encNat encNat)
  let ors := (boolTreeStage true id poly_id_nat budget_id_nat).fanout (fun N ↦ N * P)
    hNP_poly hNP_space
  let genSet := (mcAddGenSetGather b).seq ors (by
    dsimp only [ors]; unfold mcAddGenSetGather
    rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_rewireConst]; rfl)
  keep.par genSet (by
    dsimp only [keep, genSet]; unfold mcAddGenSetGather
    rw [StageSpec.inLen_rewireConst, StageSpec.inLen_seq, StageSpec.inLen_rewireConst])

/-- Full Stage 3 (`mcStage2OutLen b N → mcStage3OutLen b N`, depth `O(log N)`). -/
noncomputable def mcStage3 (b : ℕ) : StageSpec :=
  (mcStage3Base b).seq (mcAddGenSetStage b) (by
    rw [outLen_mcStage3Base]
    unfold mcAddGenSetStage
    rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst])

theorem inLen_mcStage3 (b : ℕ) : (mcStage3 b).inLen = mcStage2OutLen b := by
  unfold mcStage3; rw [StageSpec.inLen_seq]
  unfold mcStage3Base; rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst]

theorem outLen_mcStage3 (b : ℕ) : (mcStage3 b).outLen = mcStage3OutLen b := by
  unfold mcStage3; rw [StageSpec.outLen_seq]
  unfold mcAddGenSetStage
  rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
    StageSpec.outLen_fanout, outLen_boolTreeStage]
  funext N; dsimp only [mcStage3OutLen]; ring

theorem depth_mcStage3_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcStage3 b).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨K1, hK1⟩ := depth_mcHasRankStage_le b
  obtain ⟨K2, hK2⟩ := depth_mcEdgeRestrStage_le b
  obtain ⟨K3, hK3⟩ := depth_mcIsPermStage_le b
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  let Kb := max 1 (max K1 K2 + K3)
  let Kg := 1 + 2 + 2 * (Cor + 1)
  refine ⟨Kb + Kg, fun N ↦ ?_⟩
  unfold mcStage3
  rw [StageSpec.depthBound_seq]
  have hbase : (mcStage3Base b).depthBound N ≤ Kb * (Nat.log 2 N + 1) := by
    unfold mcStage3Base
    rw [StageSpec.depthBound_par, StageSpec.depthBound_rewireConst, StageSpec.depthBound_seq,
      StageSpec.depthBound_par]
    have hL : 1 ≤ Kb * (Nat.log 2 N + 1) :=
      (le_max_left 1 _).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hR : max ((mcHasRankStage b).depthBound N) ((mcEdgeRestrStage b).depthBound N) +
        (mcIsPermStage b).depthBound N ≤ Kb * (Nat.log 2 N + 1) := by
      have hm1 : (mcHasRankStage b).depthBound N ≤ max K1 K2 * (Nat.log 2 N + 1) :=
        (hK1 N).trans (Nat.mul_le_mul_right _ (le_max_left K1 K2))
      have hm2 : (mcEdgeRestrStage b).depthBound N ≤ max K1 K2 * (Nat.log 2 N + 1) :=
        (hK2 N).trans (Nat.mul_le_mul_right _ (le_max_right K1 K2))
      have hsum : max ((mcHasRankStage b).depthBound N) ((mcEdgeRestrStage b).depthBound N) +
          (mcIsPermStage b).depthBound N ≤ (max K1 K2 + K3) * (Nat.log 2 N + 1) := by
        rw [Nat.add_mul]; exact Nat.add_le_add (max_le hm1 hm2) (hK3 N)
      exact hsum.trans (Nat.mul_le_mul_right _ (le_max_right 1 _))
    exact max_le hL hR
  have hgen : (mcAddGenSetStage b).depthBound N ≤ Kg * (Nat.log 2 N + 1) := by
    unfold mcAddGenSetStage
    rw [StageSpec.depthBound_par, StageSpec.depthBound_rewireConst, StageSpec.depthBound_seq,
      StageSpec.depthBound_fanout, depthBound_boolTreeStage]
    unfold mcAddGenSetGather
    rw [StageSpec.depthBound_rewireConst]
    simp only [↓reduceIte, hCor N, id]
    have hclog : Nat.clog 2 (max 2 N) ≤ 2 * (Nat.log 2 N + 1) := by
      have hpow : max 2 N ≤ 2 ^ (2 * (Nat.log 2 N + 1)) := by
        have hlt := Nat.lt_pow_succ_log_self one_lt_two N
        exact max_le (le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
          (le_trans hlt.le (Nat.pow_le_pow_right (by omega) (by omega)))
      exact Nat.clog_le_of_le_pow hpow
    have hmul := Nat.mul_le_mul_right (Cor + 1) hclog
    have hstep : 2 * (Nat.log 2 N + 1) * (Cor + 1) = 2 * (Cor + 1) * (Nat.log 2 N + 1) := by ring
    have hR : 1 + (1 + (1 + Nat.clog 2 (max 2 N) * (Cor + 1))) ≤ Kg * (Nat.log 2 N + 1) := by
      dsimp only [Kg]
      calc 1 + (1 + (1 + Nat.clog 2 (max 2 N) * (Cor + 1)))
          ≤ 1 + 2 + 2 * (Cor + 1) * (Nat.log 2 N + 1) := by omega
        _ ≤ (1 + 2 + 2 * (Cor + 1)) * (Nat.log 2 N + 1) := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hKg := Nat.le_mul_of_pos_right Kg (by omega : 0 < Nat.log 2 N + 1)
    exact max_le (by dsimp only [Kg] at hKg ⊢; omega) hR
  rw [Nat.add_mul]
  exact Nat.add_le_add hbase hgen

theorem eval_mcStage3 {b N : ℕ} (hb : 1 ≤ b) (z : ℕ → Bool)
    (g : Fin N → Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin N))
    (hG : IsBoundedPermGroup b (Subgroup.closure (Set.range g)))
    (hpermG : ∀ (j x y : Fin N), z (j.val * (N * N) + x.val * N + y.val) = decide (g j x = y))
    (hpermT : ∀ (x y : Fin N), z (N * (N * N) + x.val * N + y.val) = decide (τ x = y))
    (hrep : ∀ u : Fin N,
      z (mcPermBitsLen N + u.val) = isOrbitRep (Subgroup.closure (Set.range g)) u)
    (hrank : ∀ (u x : Fin N) (a : Fin b),
      z (mcPermBitsLen N + N + ((u.val * N + x.val) * b + a.val)) = true ↔
        x ∈ permOrbit (Subgroup.closure (Set.range g)) u ∧
          orbitRank (Subgroup.closure (Set.range g)) u x = a.val)
    (hpresBit : z (mcPermBitsLen N + N + N * N * b) = true ↔
      ∀ u x : Fin N, x ∈ permOrbit (Subgroup.closure (Set.range g)) u →
        τ x ∈ permOrbit (Subgroup.closure (Set.range g)) u) :
    let G := Subgroup.closure (Set.range g)
    let out := (mcStage3 b).eval N z
    (∀ u : Fin N, out u.val = isOrbitRep G u) ∧
    (out N = true ↔ ∀ u x : Fin N, x ∈ permOrbit G u → τ x ∈ permOrbit G u) ∧
    (∀ (u j : Fin N) (idx : Fin (mcPermCard b)),
      out ((N + 1) + ((u.val * (N + 1) + j.val) * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx = orbitRestrHom G hG u ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩) ∧
    (∀ (hpres : ∀ u x : Fin N, x ∈ permOrbit G u → τ x ∈ permOrbit G u)
      (u : Fin N) (idx : Fin (mcPermCard b)),
      out ((N + 1) + ((u.val * (N + 1) + N) * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx = orbitRestr G hG u τ (hpres u)) ∧
    (∀ (u : Fin N) (idx : Fin (mcPermCard b)),
      out ((N + 1) + N * (N + 1) * mcPermCard b + (u.val * mcPermCard b + idx.val)) = true ↔
        (mcPermEquiv b).symm idx ∈ orbitGenSet g hG u) := by
  dsimp only
  let G := Subgroup.closure (Set.range g)
  let σ : Fin (N + 1) → Equiv.Perm (Fin N) := fun j ↦
    if hj : j.val < N then g ⟨j.val, hj⟩ else τ
  have hσ_perm : ∀ (j : Fin (N + 1)) (x y : Fin N),
      z (j.val * (N * N) + x.val * N + y.val) = decide (σ j x = y) := by
    intro j x y
    dsimp only [σ]
    split_ifs with hj
    · exact hpermG ⟨j.val, hj⟩ x y
    · have hjN : j.val = N := by omega
      rw [hjN]; exact hpermT x y
  have hBase_rep (u : Fin N) : (mcStage3Base b).eval N z u.val = isOrbitRep G u := by
    unfold mcStage3Base
    rw [StageSpec.eval_par _ _ _ N z (by rw [StageSpec.outLen_rewireConst]; omega)]
    simp only [StageSpec.outLen_rewireConst, show u.val < N + 1 by omega, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N z (show u.val < N + 1 by omega)]
    simp only [u.isLt, ↓reduceIte,
      show mcPermBitsLen N + u.val < mcStage2OutLen b N by rw [mcStage2OutLen_eq]; omega]
    exact hrep u
  have hBase_pres : (mcStage3Base b).eval N z N = true ↔
      ∀ u x : Fin N, x ∈ permOrbit G u → τ x ∈ permOrbit G u := by
    unfold mcStage3Base
    rw [StageSpec.eval_par _ _ _ N z (by rw [StageSpec.outLen_rewireConst]; omega)]
    simp only [StageSpec.outLen_rewireConst, show N < N + 1 by omega, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N z (show N < N + 1 by omega)]
    simp only [lt_self_iff_false, ↓reduceIte,
      show mcPermBitsLen N + N + N * N * b < mcStage2OutLen b N by rw [mcStage2OutLen_eq]; omega]
    exact hpresBit
  have hBase_perm (u : Fin N) (j : Fin (N + 1))
      (hpres_j : ∀ x ∈ permOrbit G u, σ j x ∈ permOrbit G u) (idx : Fin (mcPermCard b)) :
      (mcStage3Base b).eval N z ((N + 1) + ((u.val * (N + 1) + j.val) * mcPermCard b + idx.val)) =
        true ↔ (mcPermEquiv b).symm idx = orbitRestr G hG u (σ j) hpres_j := by
    have hloc := mc_pair_lt (mc_pair_lt u.isLt j.isLt) idx.isLt
    unfold mcStage3Base
    rw [StageSpec.eval_par _ _ _ N z (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, outLen_mcIsPermStage]; dsimp only
      omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬((N + 1) + ((u.val * (N + 1) + j.val) * mcPermCard b + idx.val) < N + 1) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    rw [StageSpec.eval_seq _ _ _ N z (by rw [outLen_mcIsPermStage]; exact hloc)]
    refine eval_mcIsPermStage hb _ G hG σ (fun u' a' ↦ ?_) (fun u' j' a' c' ↦ ?_) u j hpres_j idx
    · rw [StageSpec.eval_par _ _ _ N z (by
        rw [outLen_mcHasRankStage]; exact Nat.lt_add_right _ (mc_pair_lt u'.isLt a'.isLt))]
      simp only [outLen_mcHasRankStage, mc_pair_lt u'.isLt a'.isLt, ↓reduceIte]
      exact eval_mcHasRankStage z G hrank u' a'
    · have hloc' := mc_pair_lt (mc_pair_lt u'.isLt j'.isLt) (mc_pair_lt a'.isLt c'.isLt)
      rw [StageSpec.eval_par _ _ _ N z (by
        rw [outLen_mcHasRankStage, outLen_mcEdgeRestrStage]; dsimp only; omega)]
      simp only [outLen_mcHasRankStage,
        show ¬(N * b + ((u'.val * (N + 1) + j'.val) * (b * b) + (a'.val * b + c'.val)) < N * b) by
          omega, ↓reduceIte, Nat.add_sub_cancel_left]
      exact eval_mcEdgeRestrStage z G σ hσ_perm hrank u' j' a' c'
  have hKeep (k : ℕ) (hk : k < (N + 1) + N * (N + 1) * mcPermCard b) :
      (mcStage3 b).eval N z k = (mcStage3Base b).eval N z k := by
    unfold mcStage3
    rw [StageSpec.eval_seq _ _ _ N z (by
      unfold mcAddGenSetStage
      rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst]; dsimp only; omega)]
    unfold mcAddGenSetStage
    rw [StageSpec.eval_par _ _ _ N _ (by rw [StageSpec.outLen_rewireConst]; omega)]
    simp only [StageSpec.outLen_rewireConst, hk, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N _ hk]
    simp only [hk, ↓reduceIte]
  refine ⟨fun u ↦ ?_, ?_, fun u j idx ↦ ?_, fun hpres u idx ↦ ?_, fun u idx ↦ ?_⟩
  · rw [hKeep u.val (by omega)]; exact hBase_rep u
  · rw [hKeep N (by omega)]; exact hBase_pres
  · have hloc := mc_pair_lt (mc_pair_lt u.isLt (show j.val < N + 1 by omega)) idx.isLt
    rw [hKeep _ (by omega)]
    have hσj : σ ⟨j.val, by omega⟩ = g j := by simp [σ, j.isLt]
    have hpres_g : ∀ x ∈ permOrbit G u, g j x ∈ permOrbit G u := by
      intro x hx
      obtain ⟨ρ, hρ, rfl⟩ := mem_permOrbit_iff.mp hx
      exact mem_permOrbit_iff.mpr ⟨g j * ρ, G.mul_mem (Subgroup.subset_closure ⟨j, rfl⟩) hρ, rfl⟩
    have hpres_j : ∀ x ∈ permOrbit G u, σ ⟨j.val, by omega⟩ x ∈ permOrbit G u := by
      intro x hx; rw [hσj]; exact hpres_g x hx
    rw [hBase_perm u ⟨j.val, by omega⟩ hpres_j idx,
      orbitRestrHom_apply G hG u ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩ hpres_g]
    have hEq : orbitRestr G hG u (σ ⟨j.val, by omega⟩) hpres_j = orbitRestr G hG u (g j) hpres_g :=
      by congr 1
    rw [hEq]
  · have hloc := mc_pair_lt (mc_pair_lt u.isLt (show N < N + 1 by omega)) idx.isLt
    rw [hKeep _ (by omega)]
    have hσN : σ ⟨N, Nat.lt_succ_self N⟩ = τ := by simp [σ]
    have hpres_N : ∀ x ∈ permOrbit G u, σ ⟨N, Nat.lt_succ_self N⟩ x ∈ permOrbit G u := by
      rw [hσN]; exact hpres u
    rw [hBase_perm u ⟨N, Nat.lt_succ_self N⟩ hpres_N idx]
    have hEq : orbitRestr G hG u (σ ⟨N, Nat.lt_succ_self N⟩) hpres_N =
        orbitRestr G hG u τ (hpres u) := by congr 1
    rw [hEq]
  · have hNpos : 0 < N := by have := u.isLt; omega
    have hup := mc_pair_lt u.isLt idx.isLt
    unfold mcStage3
    rw [StageSpec.eval_seq _ _ _ N z (by
      unfold mcAddGenSetStage
      rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
        StageSpec.outLen_fanout, outLen_boolTreeStage]
      dsimp only; omega)]
    unfold mcAddGenSetStage
    rw [StageSpec.eval_par _ _ _ N _ (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_boolTreeStage]
      dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬((N + 1) + N * (N + 1) * mcPermCard b + (u.val * mcPermCard b + idx.val) <
        (N + 1) + N * (N + 1) * mcPermCard b) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [StageSpec.eval_seq _ _ _ N _ (by
      rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
    have hf : u.val * mcPermCard b + idx.val =
        (u.val * mcPermCard b + idx.val) *
          (boolTreeStage true id poly_id_nat budget_id_nat).outLen N + 0 := by
      rw [outLen_boolTreeStage]; dsimp only; ring
    rw [hf, StageSpec.eval_fanout (fun M ↦ M * mcPermCard b) _ _ _ N _ hup
      (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one), eval_boolTreeStage_or,
      mem_orbitGenSet_iff]
    simp only [id, inLen_boolTreeStage]
    have hread (j : Fin N) :
        (mcAddGenSetGather b).eval N ((mcStage3Base b).eval N z)
            ((u.val * mcPermCard b + idx.val) * N + j.val) = true ↔
          (mcPermEquiv b).symm idx =
            orbitRestrHom G hG u ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩ := by
      have htot := mc_pair_lt hup j.isLt
      unfold mcAddGenSetGather
      rw [StageSpec.eval_rewireConst (fun M ↦ (M + 1) + M * (M + 1) * mcPermCard b)
        (fun M ↦ M * mcPermCard b * M) _ _ _ _ _ _ _ N _ htot]
      have hloc := mc_pair_lt (mc_pair_lt u.isLt (show j.val < N + 1 by omega)) idx.isLt
      simp only [show N ≠ 0 by omega, ↓reduceIte, mc_mul_add_div j.isLt, mc_mul_add_mod j.isLt,
        mc_mul_add_div idx.isLt, mc_mul_add_mod idx.isLt,
        show (N + 1) + ((u.val * (N + 1) + j.val) * mcPermCard b + idx.val) <
          (N + 1) + N * (N + 1) * mcPermCard b by omega]
      have hσj : σ ⟨j.val, by omega⟩ = g j := by simp [σ, j.isLt]
      have hpres_g : ∀ x ∈ permOrbit G u, g j x ∈ permOrbit G u := by
        intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := mem_permOrbit_iff.mp hx
        exact mem_permOrbit_iff.mpr ⟨g j * ρ, G.mul_mem (Subgroup.subset_closure ⟨j, rfl⟩) hρ, rfl⟩
      have hpres_j : ∀ x ∈ permOrbit G u, σ ⟨j.val, by omega⟩ x ∈ permOrbit G u := by
        intro x hx; rw [hσj]; exact hpres_g x hx
      rw [hBase_perm u ⟨j.val, by omega⟩ hpres_j idx,
        orbitRestrHom_apply G hG u ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩ hpres_g]
      have hEq : orbitRestr G hG u (σ ⟨j.val, by omega⟩) hpres_j =
          orbitRestr G hG u (g j) hpres_g := by congr 1
      rw [hEq]
    constructor
    · rintro ⟨j, hj, hval⟩
      exact ⟨⟨j, hj⟩, ((hread ⟨j, hj⟩).mp hval).symm⟩
    · rintro ⟨j, heq⟩
      exact ⟨j.val, j.isLt, (hread j).mpr heq.symm⟩

end McKenzieCookRestr

end Papers.arxiv_0909_5313
