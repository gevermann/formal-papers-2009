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

public import Papers.arxiv_0909_5313.CoverSubgroupsLogSpace
public import Papers.arxiv_0909_5313.StepanovSmallBias
public import Papers.arxiv_0909_5313.ZModPrimePowNC2

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reusable `NC^2` Circuit Combinators and Logspace Helpers for Abelian RPP

This module provides the shared `StageSpec` combinators and logspace-computability primitives used
by both `thm_rpp_abelian` and `thm_arb_k_abelian` in `AbelianRPP.lean`:

## Main definitions
* `StageSpec.reindex`: re-index a `StageSpec` along a polynomially bounded logspace-computable size
  function `L : ℕ → ℕ`.
* `groupCodeWidth`, `groupSlotWidth`, `groupSlotBits`, `slotStripTransducer`, `slotStripFn`:
  fixed-width active/inactive slot encoding for `List G` and its finite-state stripping transducer
  recovering `encList (encGroup G)`.
* `leftMuxComb`, `leftMuxTreeStage`: constant-width left-biased selector tree over `StageSpec`
  using `StageSpec.treeFold`, returning the first valid candidate payload (or all-`false` if none).
* `coverGenEntry`, `coverGenVecs`: direct `(coord, j)` generator-matrix entry for covering
  subgroups `H ⊔ coordSubgroup G (coverCoordSet n ℓ hℓ (maskSet ℓ mask))`.

## Main results
* `exists_slotStripStage`: `O((log₂ M + 1)^2)`-depth `StageSpec` unframing stripped slot streams
  to `encList (encGroup G)`.
* `eval_leftMuxTreeStage`, `depth_leftMuxTreeStage_le`: exact first-valid selection semantics and
  `O(log₂ N + 1)` depth bound for `leftMuxTreeStage`.
* `subgroupOfGens_coverGenVecs`: exact subgroup equality for `coverGenVecs`.
* `computableInLogSpace_testBit_unary`, `computableInLogSpace_popcountUpTo`: logspace bit-mask
  predicates for covering subgroups.
* `rpp_pair_lt`, `rpp_div_lt_left`, `rpp_mul_add_div`, `rpp_mul_add_mod`: shared index-flattening
  arithmetic lemmas used across the Abelian RPP stage proofs.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Polynomial-Bound and Space-Budget Utilities -/

section PolySpaceUtils

/-- Composition of polynomially bounded functions is polynomially bounded. -/
theorem poly_comp {f g : ℕ → ℕ} (hf : ∃ d, ∀ n, f n ≤ (n + 2) ^ d)
    (hg : ∃ d, ∀ n, g n ≤ (n + 2) ^ d) : ∃ d, ∀ n, f (g n) ≤ (n + 2) ^ d := by
  obtain ⟨df, hdf⟩ := hf
  obtain ⟨dg, hdg⟩ := hg
  refine ⟨(dg + 2) * df, fun n ↦ ?_⟩
  have hgn : g n + 2 ≤ (n + 2) ^ (dg + 2) := by
    have h1 : g n ≤ (n + 2) ^ dg := hdg n
    have h2 : (n + 2) ^ dg ≤ (n + 2) ^ (dg + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ≤ (n + 2) ^ (dg + 1) :=
      le_trans (by simp : 2 ≤ (n + 2) ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    have h4 : (n + 2) ^ (dg + 1) + (n + 2) ^ (dg + 1) ≤ (n + 2) ^ (dg + 2) := by
      calc (n + 2) ^ (dg + 1) + (n + 2) ^ (dg + 1)
          = 2 * (n + 2) ^ (dg + 1) := (two_mul _).symm
        _ ≤ (n + 2) * (n + 2) ^ (dg + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 2) ^ (dg + 2) := (pow_succ' _ _).symm
    omega
  calc f (g n) ≤ (g n + 2) ^ df := hdf (g n)
    _ ≤ ((n + 2) ^ (dg + 2)) ^ df := Nat.pow_le_pow_left hgn df
    _ = (n + 2) ^ ((dg + 2) * df) := (pow_mul _ _ _).symm

/-- Constant powers of polynomially bounded functions are polynomially bounded. -/
theorem poly_natPow_const {f : ℕ → ℕ} (hf : ∃ d, ∀ n, f n ≤ (n + 2) ^ d) (k : ℕ) :
    ∃ d, ∀ n, f n ^ k ≤ (n + 2) ^ d := by
  obtain ⟨df, hdf⟩ := hf
  exact ⟨df * k, fun n ↦ by
    calc f n ^ k ≤ ((n + 2) ^ df) ^ k := Nat.pow_le_pow_left (hdf n) k
      _ = (n + 2) ^ (df * k) := (pow_mul _ _ _).symm⟩

/-- Constant powers within a common linear space budget. -/
theorem budget_natPow_const {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f : α → ℕ} (hf : ComputableInSpace f encIn encNat Bs) :
    ∀ k : ℕ, ComputableInSpace (fun x ↦ f x ^ k) encIn encNat Bs
  | 0 => budget_const 1
  | k + 1 =>
    (budget_natMul (budget_natPow_const hf k) hf).of_enc_eq fun x ↦ by
      rw [pow_succ]

/-- `max 2 (f n)` is polynomially bounded when `f` is. -/
theorem poly_max2 {f : ℕ → ℕ} (hf : ∃ d, ∀ n, f n ≤ (n + 2) ^ d) :
    ∃ d, ∀ n, max 2 (f n) ≤ (n + 2) ^ d := by
  obtain ⟨df, hdf⟩ := hf
  refine ⟨max df 1, fun n ↦ max_le ?_ ?_⟩
  · exact le_trans (by simp : 2 ≤ (n + 2) ^ 1) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  · exact (hdf n).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

/-- `2 ^ Nat.clog 2 (max 2 (f n))` is polynomially bounded when `f` is. -/
theorem poly_powClog2_max2 {f : ℕ → ℕ} (hf : ∃ d, ∀ n, f n ≤ (n + 2) ^ d) :
    ∃ d, ∀ n, 2 ^ Nat.clog 2 (max 2 (f n)) ≤ (n + 2) ^ d := by
  obtain ⟨dm, hdm⟩ := poly_max2 hf
  refine ⟨dm + 1, fun n ↦ ?_⟩
  have hle : 2 ^ Nat.clog 2 (max 2 (f n)) ≤ 2 * max 2 (f n) := by
    have hpos : 1 ≤ Nat.clog 2 (max 2 (f n)) := by
      by_contra hc0
      have h0 : Nat.clog 2 (max 2 (f n)) = 0 := by omega
      have := Nat.le_pow_clog one_lt_two (max 2 (f n))
      rw [h0] at this; omega
    have hprev : 2 ^ (Nat.clog 2 (max 2 (f n)) - 1) < max 2 (f n) := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
      omega
    have hpow : 2 ^ Nat.clog 2 (max 2 (f n)) = 2 * 2 ^ (Nat.clog 2 (max 2 (f n)) - 1) := by
      conv_lhs => rw [show Nat.clog 2 (max 2 (f n)) = (Nat.clog 2 (max 2 (f n)) - 1) + 1 by omega,
        pow_succ']
    omega
  calc 2 ^ Nat.clog 2 (max 2 (f n)) ≤ 2 * max 2 (f n) := hle
    _ ≤ (n + 2) * (n + 2) ^ dm := Nat.mul_le_mul (by omega) (hdm n)
    _ = (n + 2) ^ (dm + 1) := (pow_succ' _ _).symm

/-- `Nat.clog 2 (max 2 (f n))` is `O(log₂ n + 1)` when `f` is polynomially bounded. -/
theorem clog2_max2_le_const_mul_log {f : ℕ → ℕ} (hf : ∃ d, ∀ n, f n ≤ (n + 2) ^ d) :
    ∃ K : ℕ, ∀ n, Nat.clog 2 (max 2 (f n)) ≤ K * (Nat.log 2 n + 1) := by
  obtain ⟨dm, hdm⟩ := poly_max2 hf
  refine ⟨2 * dm + 2, fun n ↦ ?_⟩
  have hn2 : n + 2 ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
    have hlt := Nat.lt_pow_succ_log_self one_lt_two n
    have h1 : 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : n + 2 ≤ 2 ^ (Nat.log 2 n + 2) := by rw [pow_succ']; omega
    exact h2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow : max 2 (f n) ≤ 2 ^ ((2 * dm + 2) * (Nat.log 2 n + 1)) := by
    calc max 2 (f n) ≤ (n + 2) ^ dm := hdm n
      _ ≤ (2 ^ (2 * (Nat.log 2 n + 1))) ^ dm := Nat.pow_le_pow_left hn2 dm
      _ = 2 ^ (2 * dm * (Nat.log 2 n + 1)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ ((2 * dm + 2) * (Nat.log 2 n + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  exact Nat.clog_le_of_le_pow hpow

/-- `Nat.log 2 (L n) + 1` is `O(log₂ n + 1)` when `L` is polynomially bounded. -/
theorem log2_le_const_mul_log {L : ℕ → ℕ} (hL : ∃ d, ∀ n, L n ≤ (n + 2) ^ d) :
    ∃ K : ℕ, ∀ n, Nat.log 2 (L n) + 1 ≤ K * (Nat.log 2 n + 1) := by
  obtain ⟨K, hK⟩ := clog2_max2_le_const_mul_log hL
  refine ⟨K + 1, fun n ↦ ?_⟩
  have h1 : Nat.log 2 (L n) ≤ Nat.clog 2 (max 2 (L n)) :=
    (Nat.log_mono_right (le_max_right 2 (L n))).trans (Nat.log_le_clog 2 _)
  have h2 := hK n
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Auxiliary arithmetic: `a * B + b < A * B` when `a < A` and `b < B`. -/
theorem rpp_pair_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.succ_mul] at h1
  omega

/-- Auxiliary arithmetic: `x / B < A` when `x < A * B`. -/
theorem rpp_div_lt_left {x A B : ℕ} (h : x < A * B) : x / B < A :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm B A]; exact h)

/-- Auxiliary arithmetic: `(q * B + r) / B = q` when `r < B`. -/
theorem rpp_mul_add_div {q r B : ℕ} (hr : r < B) : (q * B + r) / B = q := by
  rw [show q * B + r = r + B * q by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Auxiliary arithmetic: `(q * B + r) % B = r` when `r < B`. -/
theorem rpp_mul_add_mod {q r B : ℕ} (hr : r < B) : (q * B + r) % B = r := by
  rw [show q * B + r = r + B * q by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

end PolySpaceUtils

/-! ### Re-indexing a `StageSpec` along a Polynomial Size Function -/

section Reindex

namespace StageSpec

/-- Re-index a `StageSpec` `S` along a polynomially bounded logspace-computable size function
`L : ℕ → ℕ`, so the resulting stage at input parameter `n` is literally `S` at parameter `L n`. -/
def reindex (S : StageSpec) (L : ℕ → ℕ)
    (hL_poly : ∃ d, ∀ n, L n ≤ (n + 2) ^ d)
    (hL_space : ComputableInSpace L encNat encNat fun n ↦ (encNat n).length) : StageSpec where
  inLen := fun n ↦ S.inLen (L n)
  outLen := fun n ↦ S.outLen (L n)
  numGates := fun n ↦ S.numGates (L n)
  gateAt := fun p ↦ S.gateAt (L p.1, p.2)
  outputAt := fun p ↦ S.outputAt (L p.1, p.2)
  depthBound := fun n ↦ S.depthBound (L n)
  gate_wf := fun n g hg ↦ S.gate_wf (L n) g hg
  output_wf := fun n j hj ↦ S.output_wf (L n) j hj
  inLen_poly := poly_comp S.inLen_poly hL_poly
  outLen_poly := poly_comp S.outLen_poly hL_poly
  numGates_poly := poly_comp S.numGates_poly hL_poly
  inLen_space := budget_comp_linear S.inLen_space hL_space
  outLen_space := budget_comp_linear S.outLen_space hL_space
  numGates_space := budget_comp_linear S.numGates_space hL_space
  gateAt_space :=
    budget_comp_linear S.gateAt_space
      (budget_prod (budget_comp_linear hL_space (ComputableInSpace.fst encNat encNat))
        (ComputableInSpace.snd encNat encNat))
  outputAt_space :=
    budget_comp_linear S.outputAt_space
      (budget_prod (budget_comp_linear hL_space (ComputableInSpace.fst encNat encNat))
        (ComputableInSpace.snd encNat encNat))
  depth_le := fun n g hg ↦ by
    have hle := stageWireDepth_le_of_layer (fun m ↦ S.inLen (L m)) (fun m ↦ S.numGates (L m))
      (fun p ↦ S.gateAt (L p.1, p.2)) (fun m g' hg' ↦ S.gate_wf (L m) g' hg') n (S.wireDepth (L n))
      (fun g' hg' ↦ by rw [S.wireDepth_gate (L n) hg']; omega)
      (fun g' hg' w hw ↦ by
        rw [S.wireDepth_gate (L n) hg']
        obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hw
        let a : Fin (Boolean.signature.Arity (S.gateAt (L n, g')).1) :=
          ⟨k, (S.gate_wf (L n) g' hg').1 ▸ hk⟩
        have hsup := Finset.le_sup
          (f := fun b : Fin (Boolean.signature.Arity (S.gateAt (L n, g')).1) ↦
            (S.gateAt (L n, g')).2[b.val]?.elim 0 (S.wireDepth (L n) ·)) (Finset.mem_univ a)
        simp only [a, List.getElem?_eq_getElem hk, Option.elim_some, hwk] at hsup
        exact Nat.lt_succ_of_le hsup)
      (S.inLen (L n) + g) (by omega)
    exact hle.trans (S.wireDepth_le_depthBound (L n) (by omega))

theorem inLen_reindex (S : StageSpec) (L : ℕ → ℕ) (hL_poly hL_space) :
    (S.reindex L hL_poly hL_space).inLen = fun n ↦ S.inLen (L n) := by rfl

theorem outLen_reindex (S : StageSpec) (L : ℕ → ℕ) (hL_poly hL_space) :
    (S.reindex L hL_poly hL_space).outLen = fun n ↦ S.outLen (L n) := by rfl

theorem depthBound_reindex (S : StageSpec) (L : ℕ → ℕ) (hL_poly hL_space) (n : ℕ) :
    (S.reindex L hL_poly hL_space).depthBound n = S.depthBound (L n) := by rfl

theorem eval_reindex (S : StageSpec) (L : ℕ → ℕ) (hL_poly hL_space)
    (n : ℕ) (x : ℕ → Bool) {j : ℕ} (hj : j < S.outLen (L n)) :
    (S.reindex L hL_poly hL_space).eval n x j = S.eval (L n) x j := by
  let H := S.reindex L hL_poly hL_space
  have hwire : ∀ w < S.inLen (L n) + S.numGates (L n), H.wireVal n x w = S.wireVal (L n) x w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hin : w < S.inLen (L n)
      · rw [H.wireVal_lt_inLen n x hin, S.wireVal_lt_inLen (L n) x hin]
      · set g := w - S.inLen (L n)
        have hg : g < S.numGates (L n) := by omega
        have hw_eq : w = S.inLen (L n) + g := by omega
        have hH_in : H.inLen n = S.inLen (L n) := rfl
        rw [hw_eq, ← hH_in, H.wireVal_gate n x hg, hH_in, S.wireVal_gate (L n) x hg]
        change Boolean.interpretation (S.gateAt (L n, g)).1 _ =
          Boolean.interpretation (S.gateAt (L n, g)).1 _
        congr 1
        funext a
        have ha : a.val < (S.gateAt (L n, g)).2.length := (S.gate_wf (L n) g hg).1.symm ▸ a.isLt
        have hgate : H.gateAt (n, g) = S.gateAt (L n, g) := rfl
        simp only [hgate, List.getElem?_eq_getElem ha, Option.elim_some]
        have hu_lt := (S.gate_wf (L n) g hg).2 _ (List.getElem_mem ha)
        exact ih _ (by omega) (by omega)
  rw [StageSpec.eval_eq, StageSpec.eval_eq]
  exact hwire _ (S.output_wf (L n) j hj)

end StageSpec

end Reindex

/-! ### Fixed-Width Group Slot Encoding and Finite-State Stripping Transducer -/

section SlotStrip

/-- Fixed upper bound on `(encGroup G g).length` for a finite type `G`. -/
noncomputable abbrev groupCodeWidth (G : Type) [Fintype G] : ℕ :=
  Finset.univ.sup (fun g : G ↦ (encGroup G g).length) + 1

/-- Fixed bit-width of one `(active, padded frame (encGroup G g))` slot. -/
noncomputable abbrev groupSlotWidth (G : Type) [Fintype G] : ℕ := 2 * groupCodeWidth G + 2

/-- Characterization of `groupSlotWidth G` in terms of `groupCodeWidth G`. -/
theorem groupSlotWidth_eq (G : Type) [Fintype G] :
    groupSlotWidth G = 2 * groupCodeWidth G + 2 := rfl

/-- Every element of `G` has framed encoding of length at most `2 * groupCodeWidth G + 1`. -/
theorem length_frame_encGroup_le (G : Type) [Fintype G] (g : G) :
    (frame (encGroup G g)).length ≤ 2 * groupCodeWidth G + 1 := by
  rw [length_frame]
  have hlen : (encGroup G g).length ≤ Finset.univ.sup (fun x : G ↦ (encGroup G x).length) :=
    Finset.le_sup (f := fun x : G ↦ (encGroup G x).length) (Finset.mem_univ g)
  dsimp only [groupCodeWidth]
  omega

/-- Fixed-width `(2 * groupCodeWidth G + 2)`-bit slot carrying `active : Bool` followed by
`frame (encGroup G g)` zero-padded to length `2 * groupCodeWidth G + 1`. -/
noncomputable def groupSlotBits (G : Type) [Fintype G] (active : Bool) (g : G) : List Bool :=
  active :: (List.range (2 * groupCodeWidth G + 1)).map fun t ↦
    (frame (encGroup G g)).getD t false

theorem length_groupSlotBits (G : Type) [Fintype G] (active : Bool) (g : G) :
    (groupSlotBits G active g).length = groupSlotWidth G := by
  simp [groupSlotBits, groupSlotWidth]

theorem groupSlotBits_getD (G : Type) [Fintype G] (active : Bool) (g : G) (b : ℕ)
    (hb : b < groupSlotWidth G) :
    (groupSlotBits G active g).getD b false =
      if b = 0 then active else (frame (encGroup G g)).getD (b - 1) false := by
  cases b with
  | zero => simp [groupSlotBits]
  | succ b =>
    have hb' : b < 2 * groupCodeWidth G + 1 := by simp only [groupSlotWidth] at hb; omega
    simp [groupSlotBits, List.getD_eq_getElem?_getD, hb']

/-- Finite-state transducer stripping fixed-width `(W + 1)`-bit slots (`W` odd): an active slot
`(true :: frame w ++ pad)` emits `frame w`, and an inactive slot `(false :: tail)` emits `[]`. -/
def slotStripTransducer (W : ℕ) : Transducer Bool (Fin (W + 1) × Bool) where
  q₀ := (⟨0, Nat.succ_pos W⟩, false)
  step := fun q a ↦
    let pos := q.1
    let live := q.2
    let nextPos : Fin (W + 1) := ⟨(pos.val + 1) % (W + 1), Nat.mod_lt _ (Nat.succ_pos W)⟩
    if pos.val = 0 then ((nextPos, a), [])
    else if pos.val % 2 = 1 then
      if live then ((nextPos, a), [a]) else ((nextPos, false), [])
    else
      if live then ((nextPos, true), [a]) else ((nextPos, false), [])
  final := fun _ ↦ []
  length_step_le := fun q a ↦ by dsimp only; split_ifs <;> simp
  length_final_le := fun _ ↦ by simp

/-- Output of `slotStripTransducer W` starting from its initial state. -/
def slotStripFn (W : ℕ) (w : List Bool) : List Bool :=
  (slotStripTransducer W).run (⟨0, Nat.succ_pos W⟩, false) w

private theorem slotStripTransducer_run_length_le (W : ℕ) (q : Fin (W + 1) × Bool) (w : List Bool) :
    ((slotStripTransducer W).run q w).length ≤ w.length := by
  induction w generalizing q with
  | nil => simp [slotStripTransducer]
  | cons a ws ih =>
    rw [Transducer.run_cons, List.length_append, List.length_cons]
    have h1 : ((slotStripTransducer W).step q a).2.length ≤ 1 := by
      dsimp only [slotStripTransducer]; split_ifs <;> simp
    have h2 := ih ((slotStripTransducer W).step q a).1
    omega

theorem length_slotStripFn_le (W : ℕ) (w : List Bool) :
    (slotStripFn W w).length ≤ w.length :=
  slotStripTransducer_run_length_le W _ w

private theorem slotStrip_skip (W : ℕ) :
    ∀ (tail rest : List Bool) (pos : Fin (W + 1)),
      1 ≤ pos.val → pos.val + tail.length = W + 1 →
      (slotStripTransducer W).run (pos, false) (tail ++ rest) =
        (slotStripTransducer W).run (⟨0, Nat.succ_pos W⟩, false) rest
  | [], rest, pos, _, hlen => by
      simp only [List.length_nil, Nat.add_zero] at hlen
      exact absurd hlen (Nat.ne_of_lt pos.isLt)
  | a :: bs, rest, pos, hpos, hlen => by
      rw [List.cons_append, Transducer.run_cons]
      have hne0 : pos.val ≠ 0 := by omega
      have hstep : (slotStripTransducer W).step (pos, false) a =
          ((⟨(pos.val + 1) % (W + 1), Nat.mod_lt _ (Nat.succ_pos W)⟩, false), []) := by
        dsimp only [slotStripTransducer]
        simp only [hne0, ↓reduceIte, Bool.false_eq_true, ite_self]
      rw [hstep, List.nil_append]
      cases bs with
      | nil =>
        have hlast : pos.val + 1 = W + 1 := by simpa using hlen
        have hzero : (⟨(pos.val + 1) % (W + 1), Nat.mod_lt _ (Nat.succ_pos W)⟩ : Fin (W + 1)) =
            ⟨0, Nat.succ_pos W⟩ := Fin.ext (by simp [hlast])
        rw [hzero, List.nil_append]
      | cons b cs =>
        have hlt : pos.val + 1 < W + 1 := by simp only [List.length_cons] at hlen; omega
        have hnext : (pos.val + 1) % (W + 1) = pos.val + 1 := Nat.mod_eq_of_lt hlt
        refine slotStrip_skip W (b :: cs) rest
          ⟨(pos.val + 1) % (W + 1), Nat.mod_lt _ (Nat.succ_pos W)⟩
          (by simp only [hnext]; omega) ?_
        simp only [hnext]
        simp only [List.length_cons] at hlen ⊢
        omega

private theorem slotStrip_active_tail (W : ℕ) :
    ∀ (w pad rest : List Bool) (pos : Fin (W + 1)),
      pos.val % 2 = 1 → pos.val + (2 * w.length + 1) + pad.length = W + 1 →
      (slotStripTransducer W).run (pos, true) (frame w ++ pad ++ rest) =
        frame w ++ (slotStripTransducer W).run (⟨0, Nat.succ_pos W⟩, false) rest
  | [], pad, rest, pos, hodd, hlen => by
      simp only [frame_nil, List.cons_append, Transducer.run_cons]
      have hne0 : pos.val ≠ 0 := by omega
      have hstep : (slotStripTransducer W).step (pos, true) false =
          ((⟨(pos.val + 1) % (W + 1), Nat.mod_lt _ (Nat.succ_pos W)⟩, false), [false]) := by
        dsimp only [slotStripTransducer]
        simp only [hne0, hodd, ↓reduceIte]
      rw [hstep]
      dsimp only
      simp only [List.singleton_append, List.nil_append]
      congr 1
      cases pad with
      | nil =>
        have hlast : pos.val + 1 = W + 1 := by simpa using hlen
        have hzero : (⟨(pos.val + 1) % (W + 1), Nat.mod_lt _ (Nat.succ_pos W)⟩ : Fin (W + 1)) =
            ⟨0, Nat.succ_pos W⟩ := Fin.ext (by simp [hlast])
        rw [hzero, List.nil_append]
      | cons p ps =>
        have hlt : pos.val + 1 < W + 1 := by
          simp only [List.length_nil, List.length_cons] at hlen; omega
        have hnext : (pos.val + 1) % (W + 1) = pos.val + 1 := Nat.mod_eq_of_lt hlt
        refine slotStrip_skip W (p :: ps) rest
          ⟨(pos.val + 1) % (W + 1), Nat.mod_lt _ (Nat.succ_pos W)⟩
          (by simp only [hnext]; omega) ?_
        simp only [hnext]
        simp only [List.length_nil, List.length_cons] at hlen ⊢
        omega
  | b :: ws, pad, rest, pos, hodd, hlen => by
      simp only [frame_cons, List.cons_append, Transducer.run_cons]
      have hne0 : pos.val ≠ 0 := by omega
      have hlt1 : pos.val + 1 < W + 1 := by simp only [List.length_cons] at hlen; omega
      have hlt2 : pos.val + 2 < W + 1 := by simp only [List.length_cons] at hlen; omega
      have hstep1 : (slotStripTransducer W).step (pos, true) true =
          ((⟨pos.val + 1, hlt1⟩, true), [true]) := by
        dsimp only [slotStripTransducer]
        simp only [hne0, hodd, ↓reduceIte]
        congr 1; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt1)
      have hstep2 : (slotStripTransducer W).step (⟨pos.val + 1, hlt1⟩, true) b =
          ((⟨pos.val + 2, hlt2⟩, true), [b]) := by
        dsimp only [slotStripTransducer]
        have hne1 : pos.val + 1 ≠ 0 := by omega
        have heven : (pos.val + 1) % 2 ≠ 1 := by omega
        simp only [hne1, heven, ↓reduceIte]
        congr 1; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt2)
      rw [hstep1]
      dsimp only
      rw [List.singleton_append, hstep2]
      dsimp only
      rw [List.singleton_append,
        slotStrip_active_tail W ws pad rest ⟨pos.val + 2, hlt2⟩
        (by dsimp only; omega) (by dsimp only; simp only [List.length_cons] at hlen ⊢; omega)]

/-- `slotStripFn` strips any concatenation of valid slots (with arbitrary tail bits on inactive
slots) to `encList (encGroup G)` of the active entries. -/
theorem slotStripFn_slots (G : Type) [Fintype G]
    (slots : List (Bool × G × List Bool))
    (hslots : ∀ s ∈ slots,
      s.2.2.length = 2 * groupCodeWidth G + 1 ∧
      (s.1 = true → ∀ t < 2 * groupCodeWidth G + 1,
        s.2.2.getD t false = (frame (encGroup G s.2.1)).getD t false)) :
    slotStripFn (2 * groupCodeWidth G + 1)
        (slots.flatMap fun s ↦ s.1 :: s.2.2) =
      encList (encGroup G) ((slots.filter Prod.fst).map fun s ↦ s.2.1) := by
  let W := 2 * groupCodeWidth G + 1
  have hWpos : 0 < W := by dsimp only [W]; omega
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    have hs := hslots s List.mem_cons_self
    have hss := ih fun u hu ↦ hslots u (List.mem_cons_of_mem s hu)
    rcases s with ⟨act, g, tail⟩
    dsimp only at hs ⊢
    change (slotStripTransducer W).run (⟨0, Nat.succ_pos W⟩, false)
      (act :: tail ++ ss.flatMap fun u ↦ u.1 :: u.2.2) = _
    rw [List.cons_append, Transducer.run_cons]
    have hstep0 : (slotStripTransducer W).step (⟨0, Nat.succ_pos W⟩, false) act =
        ((⟨1, by omega⟩, act), []) := by
      dsimp only [slotStripTransducer]
      simp only [↓reduceIte]
      exact Prod.ext (Prod.ext (Fin.ext (Nat.mod_eq_of_lt (by omega))) rfl) rfl
    rw [hstep0]
    dsimp only
    rw [List.nil_append]
    cases act with
    | false =>
      rw [slotStrip_skip W tail _ ⟨1, by omega⟩ le_rfl (by dsimp only [W]; omega)]
      simpa [slotStripFn, W] using hss
    | true =>
      have htail_eq : tail =
          frame (encGroup G g) ++ List.replicate (W - (frame (encGroup G g)).length) false := by
        have hfl : (frame (encGroup G g)).length ≤ W := length_frame_encGroup_le G g
        apply List.ext_getElem (by rw [List.length_append, List.length_replicate]; omega)
        intro t ht1 ht2
        have hget := hs.2 rfl t (hs.1 ▸ ht1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some] at hget
        rw [hget]
        by_cases hlt : t < (frame (encGroup G g)).length
        · rw [List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some]
        · rw [List.getElem_append_right (by omega), List.getElem_replicate,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [htail_eq,
        slotStrip_active_tail W (encGroup G g)
          (List.replicate (W - (frame (encGroup G g)).length) false) _ ⟨1, by omega⟩ rfl
          (by
            have hfl : (frame (encGroup G g)).length ≤ W := length_frame_encGroup_le G g
            rw [length_frame] at hfl
            dsimp only
            rw [List.length_replicate, length_frame]; omega)]
      have hcons : encList (encGroup G) (g :: (ss.filter Prod.fst).map fun u ↦ u.2.1) =
          frame (encGroup G g) ++
            encList (encGroup G) ((ss.filter Prod.fst).map fun u ↦ u.2.1) := rfl
      simp only [List.filter_cons, ↓reduceIte, List.map_cons, hcons]
      rw [← hss]; rfl

/-- `slotStripFn W` is computable in deterministic logspace (zero work space). -/
theorem computableInLogSpace_slotStripFn (W : ℕ) :
    ComputableInLogSpace (slotStripFn W) encBits encBits :=
  (slotStripTransducer W).computableInLogSpace fun _ ↦ rfl

/-- `O((log₂ M + 1)^2)`-depth `StageSpec` converting `M` raw slot bits into `2 * M + 1` framed
output bits whose `unframe` equals `slotStripFn (2 * groupCodeWidth G + 1) w`. -/
theorem exists_slotStripStage (G : Type) [Fintype G] :
    ∃ S : StageSpec,
      S.inLen = id ∧
      S.outLen = (fun M ↦ 2 * M + 1) ∧
      (∃ C : ℕ, ∀ M, S.depthBound M ≤ C * (Nat.log 2 M + 1) ^ 2) ∧
      ∀ (M : ℕ) (w : List Bool), w.length = M →
        unframe (List.ofFn fun j : Fin (2 * M + 1) ↦
          S.eval M (fun i ↦ w.getD i false) j.val) =
          slotStripFn (2 * groupCodeWidth G + 1) w := by
  let W := 2 * groupCodeWidth G + 1
  let bitFn : List Bool × ℕ → Bool := fun p ↦ (frame (slotStripFn W p.1)).getD p.2 false
  have hbit : ComputableInLogSpace bitFn (encPair encBits encUnary) encBool := by
    have h1 := ComputableInLogSpace.fst encBits encUnary
    have h2 := ComputableInLogSpace.snd encBits encUnary
    have hfr := ComputableInLogSpace.frame.comp ((computableInLogSpace_slotStripFn W).comp h1)
    have hget := computableInLogSpace_bitsGetElem?.comp
      (ComputableInLogSpace.pair hfr (ComputableInLogSpace.unaryToBinary h2))
    exact ((ComputableInLogSpace.optionGetD (encOut := encBool) false).comp hget).congr_fun
      fun p ↦ by simp [bitFn, List.getD_eq_getElem?_getD]
  have hK_poly : ∃ d, ∀ M, 2 * M + 1 ≤ (M + 2) ^ d :=
    poly_add (poly_mul (poly_const 2) ⟨1, fun _ ↦ by simp⟩) (poly_const 1)
  have hK_space : ComputableInSpace (fun M ↦ 2 * M + 1) encNat encNat fun M ↦ (encNat M).length :=
    budget_natAdd (budget_natMul (budget_const 2)
      (ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat)))) (budget_const 1)
  obtain ⟨S, hIn, hOut, ⟨C, hC⟩, hEval⟩ :=
    exists_stageSpec_of_logSpaceBits (fun M ↦ 2 * M + 1) hK_poly hK_space bitFn hbit
  refine ⟨S, hIn, hOut, ⟨C, hC⟩, fun M w hw ↦ ?_⟩
  have hlen_le : (frame (slotStripFn W w)).length ≤ 2 * M + 1 := by
    rw [length_frame, ← hw]
    have := length_slotStripFn_le W w
    omega
  have hvec :
      (List.ofFn fun j : Fin (2 * M + 1) ↦ S.eval M (fun i ↦ w.getD i false) j.val) =
      frame (slotStripFn W w) ++
        List.replicate (2 * M + 1 - (frame (slotStripFn W w)).length) false := by
    apply List.ext_getElem
      (by rw [List.length_ofFn, List.length_append, List.length_replicate]; omega)
    intro j hj1 hj2
    rw [List.getElem_ofFn]
    have hj_lt : j < 2 * M + 1 := by simpa [List.length_ofFn] using hj1
    have hev := hEval w j (by simpa [encBits, hw] using hj_lt)
    simp only [encBits_apply, hw, bitFn] at hev
    rw [hev]
    by_cases hlt : j < (frame (slotStripFn W w)).length
    · rw [List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  rw [hvec, unframe_frame_append]

end SlotStrip

/-! ### Constant-Width Left-Biased Selector Tree (`leftMuxTreeStage`) -/

section LeftMuxTree

/-- 4-input guarded multiplexer gate `(g₁, a, g₂, b) ↦ if g₁ then a else if g₂ then b else false`.
-/
private def mux4Gate : StageSpec :=
  StageSpec.ofTruthTable (wIn := 4) (wOut := 1) fun v _ ↦
    if v 0 then v 1 else if v 2 then v 3 else false

private theorem inLen_mux4Gate : mux4Gate.inLen = fun _ ↦ 4 := by
  unfold mux4Gate; rw [StageSpec.inLen_ofTruthTable]

private theorem outLen_mux4Gate : mux4Gate.outLen = fun _ ↦ 1 := by
  unfold mux4Gate; rw [StageSpec.outLen_ofTruthTable]

private theorem depthBound_mux4Gate : ∃ C : ℕ, ∀ n, mux4Gate.depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

private theorem eval_mux4Gate (n : ℕ) (x : ℕ → Bool) :
    mux4Gate.eval n x 0 = if x 0 then x 1 else if x 2 then x 3 else false := by
  unfold mux4Gate
  rw [StageSpec.eval_ofTruthTable _ n x Nat.zero_lt_one]
  rfl

/-- Constant-depth binary combiner on `(1 + w)`-bit chunks `(g₁, p₁)` and `(g₂, p₂)` computing
`(g₁ || g₂, if g₁ then p₁ else if g₂ then p₂ else false)`. -/
def leftMuxComb (w : ℕ) : StageSpec :=
  let gatherOr := StageSpec.rewireConst (fun _ ↦ 2 * (1 + w)) (fun _ ↦ 2)
    (fun q ↦ if q.2 = 0 then 0 else 1 + w)
    (fun _ j _ ↦ by dsimp only; split_ifs <;> omega)
    (poly_const _) (poly_const _) (budget_const _) (budget_const _)
    (by
      have hj := ComputableInSpace.snd encNat encNat
      exact (budget_ite (budget_natIsZero hj) (budget_const (encB := encNat) 0)
        (budget_const (encB := encNat) (1 + w))).of_enc_eq fun q ↦ by
          simp only [decide_eq_true_eq])
  let gatherMux := StageSpec.rewireConst (fun _ ↦ 2 * (1 + w)) (fun _ ↦ w * 4)
    (fun q ↦
      let t := q.2 / 4
      let r := q.2 % 4
      if r = 0 then 0 else if r = 1 then 1 + t else if r = 2 then 1 + w else 1 + w + 1 + t)
    (fun _ k hk ↦ by
      dsimp only
      have ht : k / 4 < w := rpp_div_lt_left hk
      split_ifs <;> omega)
    (poly_const _) (poly_const _) (budget_const _) (budget_const _)
    (by
      have hk := ComputableInSpace.snd encNat encNat
      have ht := budget_natDiv hk (budget_const 4)
      have hr := budget_natMod hk (budget_const 4)
      exact (budget_ite (budget_natIsZero hr) (budget_const 0)
        (budget_ite (budget_natEq hr (budget_const 1))
          (budget_natAdd (budget_const 1) ht)
          (budget_ite (budget_natEq hr (budget_const 2))
            (budget_const (1 + w))
            (budget_natAdd (budget_const (1 + w + 1)) ht)))).of_enc_eq fun q ↦ by
              simp only [decide_eq_true_eq])
  let orPart := gatherOr.seq boolOrStage (by
    rw [inLen_boolOrStage, StageSpec.outLen_rewireConst])
  let muxPart := gatherMux.seq (mux4Gate.fanout (fun _ ↦ w) (poly_const w) (budget_const w)) (by
    rw [StageSpec.inLen_fanout, inLen_mux4Gate, StageSpec.outLen_rewireConst])
  orPart.par muxPart (by
    dsimp only [orPart, muxPart, gatherOr, gatherMux]
    rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_rewireConst,
      StageSpec.inLen_rewireConst])

theorem inLen_leftMuxComb (w : ℕ) : (leftMuxComb w).inLen = fun _ ↦ 2 * (1 + w) := by
  unfold leftMuxComb
  rw [StageSpec.inLen_par, StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

theorem outLen_leftMuxComb (w : ℕ) : (leftMuxComb w).outLen = fun _ ↦ 1 + w := by
  unfold leftMuxComb
  rw [StageSpec.outLen_par, StageSpec.outLen_seq, StageSpec.outLen_seq, outLen_boolOrStage,
    StageSpec.outLen_fanout, outLen_mux4Gate]
  funext _; simp

theorem depthBound_leftMuxComb (w : ℕ) : ∃ C : ℕ, ∀ n, (leftMuxComb w).depthBound n = C := by
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  obtain ⟨Cmux, hCmux⟩ := depthBound_mux4Gate
  refine ⟨max (1 + Cor) (1 + Cmux), fun n ↦ ?_⟩
  unfold leftMuxComb
  rw [StageSpec.depthBound_par, StageSpec.depthBound_seq, StageSpec.depthBound_seq,
    StageSpec.depthBound_rewireConst, StageSpec.depthBound_rewireConst, StageSpec.depthBound_fanout,
    hCor n, hCmux n]

theorem eval_leftMuxComb (w n : ℕ) (y₁ y₂ : ℕ → Bool) (b : ℕ) (hb : b < 1 + w) :
    (leftMuxComb w).eval n (fun j ↦ if j < 1 + w then y₁ j else y₂ (j - (1 + w))) b =
      if b = 0 then (y₁ 0 || y₂ 0)
      else (if y₁ 0 then y₁ b else if y₂ 0 then y₂ b else false) := by
  let x := fun j ↦ if j < 1 + w then y₁ j else y₂ (j - (1 + w))
  unfold leftMuxComb
  have hpar_lt : b < 1 + w * 1 := by omega
  rw [StageSpec.eval_par _ _ _ n x (by
    rw [StageSpec.outLen_seq, StageSpec.outLen_seq, outLen_boolOrStage, StageSpec.outLen_fanout,
      outLen_mux4Gate]; exact hpar_lt)]
  rw [StageSpec.outLen_seq, outLen_boolOrStage]
  cases b with
  | zero =>
    simp only [Nat.zero_lt_one, ↓reduceIte]
    rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_boolOrStage]; exact Nat.zero_lt_one),
      eval_boolOrStage]
    rw [StageSpec.eval_rewireConst (fun _ ↦ 2 * (1 + w)) (fun _ ↦ 2) _ _ _ _ _ _ _ n x
      (by omega : 0 < 2),
      StageSpec.eval_rewireConst (fun _ ↦ 2 * (1 + w)) (fun _ ↦ 2) _ _ _ _ _ _ _ n x
      (by omega : 1 < 2)]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show 0 < 2 * (1 + w) by omega,
      show 1 + w < 2 * (1 + w) by omega, x, show 0 < 1 + w by omega, lt_self_iff_false,
      Nat.sub_self]
  | succ t =>
    have ht : t < w := by omega
    simp only [show ¬(t + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero]
    rw [StageSpec.eval_seq _ _ _ n x (by
      rw [StageSpec.outLen_fanout, outLen_mux4Gate]; dsimp only; omega)]
    have hf : t = t * mux4Gate.outLen n + 0 := by rw [outLen_mux4Gate]; ring
    rw [hf, StageSpec.eval_fanout (fun _ ↦ w) _ _ _ n _ ht
      (by rw [outLen_mux4Gate]; exact Nat.zero_lt_one), inLen_mux4Gate, eval_mux4Gate]
    have h4 (r : ℕ) (hr : r < 4) : t * 4 + r < w * 4 := rpp_pair_lt ht hr
    rw [StageSpec.eval_rewireConst (fun _ ↦ 2 * (1 + w)) (fun _ ↦ w * 4) _ _ _ _ _ _ _ n x
      (h4 0 (by omega)),
      StageSpec.eval_rewireConst (fun _ ↦ 2 * (1 + w)) (fun _ ↦ w * 4) _ _ _ _ _ _ _ n x
      (h4 1 (by omega)),
      StageSpec.eval_rewireConst (fun _ ↦ 2 * (1 + w)) (fun _ ↦ w * 4) _ _ _ _ _ _ _ n x
      (h4 2 (by omega)),
      StageSpec.eval_rewireConst (fun _ ↦ 2 * (1 + w)) (fun _ ↦ w * 4) _ _ _ _ _ _ _ n x
      (h4 3 (by omega))]
    have htr : t * mux4Gate.outLen n + 0 + 1 = t + 1 := by rw [outLen_mux4Gate]; ring
    rw [htr]
    simp only [rpp_mul_add_mod (by omega : 0 < 4),
      rpp_mul_add_div (by omega : 1 < 4), rpp_mul_add_mod (by omega : 1 < 4),
      rpp_mul_add_mod (by omega : 2 < 4),
      rpp_mul_add_div (by omega : 3 < 4), rpp_mul_add_mod (by omega : 3 < 4),
      ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
      show 0 < 2 * (1 + w) by omega,
      show 1 + w < 2 * (1 + w) by omega, show 1 + w + 1 + t < 2 * (1 + w) by omega,
      x, show 0 < 1 + w by omega, lt_self_iff_false,
      show ¬(1 + w + 1 + t < 1 + w) by omega, Nat.sub_self,
      show 1 + w + 1 + t - (1 + w) = t + 1 by omega, show 1 + t = t + 1 by omega,
      show t + 1 < 2 * (1 + w) by omega, show t + 1 < 1 + w by omega]

private def leftMuxPadStage (w : ℕ) (K : ℕ → ℕ)
    (hK_poly : ∃ d, ∀ n, K n ≤ (n + 2) ^ d)
    (hK_space : ComputableInSpace K encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let D : ℕ → ℕ := fun n ↦ Nat.clog 2 (max 2 (K n))
  have hP_poly : ∃ d, ∀ n, 2 ^ D n ≤ (n + 2) ^ d := poly_powClog2_max2 hK_poly
  have hP_space : ComputableInSpace (fun n ↦ 2 ^ D n) encNat encNat fun n ↦ (encNat n).length :=
    budget_powClog2 (budget_max2 hK_space)
  let gatherMask := StageSpec.rewireConst (fun n ↦ K n * (1 + w)) (fun n ↦ K n * (1 + w) * 2)
    (fun q ↦
      let k := q.2 / 2
      let r := q.2 % 2
      let s := k / (1 + w)
      if r = 0 then s * (1 + w) else k)
    (fun n idx hidx ↦ by
      dsimp only
      have hk : idx / 2 < K n * (1 + w) := rpp_div_lt_left hidx
      have hs : idx / 2 / (1 + w) < K n := rpp_div_lt_left hk
      split_ifs
      · have := rpp_pair_lt hs (show 0 < 1 + w by omega); omega
      · omega)
    (poly_mul hK_poly (poly_const _)) (poly_mul (poly_mul hK_poly (poly_const _)) (poly_const 2))
    (budget_natMul hK_space (budget_const _))
    (budget_natMul (budget_natMul hK_space (budget_const _)) (budget_const 2))
    (by
      have hidx := ComputableInSpace.snd encNat encNat
      have hk := budget_natDiv hidx (budget_const 2)
      have hr := budget_natMod hidx (budget_const 2)
      have hs := budget_natDiv hk (budget_const (1 + w))
      exact (budget_ite (budget_natIsZero hr)
        (budget_natMul hs (budget_const (1 + w))) hk).of_enc_eq fun q ↦ by
          simp only [decide_eq_true_eq])
  let mask := gatherMask.seq
    (boolAndStage.fanout (fun n ↦ K n * (1 + w)) (poly_mul hK_poly (poly_const _))
      (budget_natMul hK_space (budget_const _))) (by
        rw [StageSpec.inLen_fanout, inLen_boolAndStage, StageSpec.outLen_rewireConst])
  let pad := StageSpec.rewireConst (fun n ↦ K n * (1 + w)) (fun n ↦ 2 ^ D n * (1 + w))
    (fun q ↦ if q.2 < K q.1 * (1 + w) then q.2 else K q.1 * (1 + w))
    (fun _ _ _ ↦ by dsimp only; split_ifs <;> omega)
    (poly_mul hK_poly (poly_const _)) (poly_mul hP_poly (poly_const _))
    (budget_natMul hK_space (budget_const _)) (budget_natMul hP_space (budget_const _))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hj := ComputableInSpace.snd encNat encNat
      have hKW := budget_natMul (budget_comp_linear hK_space hn) (budget_const (1 + w))
      exact (budget_ite (budget_natLt hj hKW) hj hKW).of_enc_eq fun q ↦ by
        simp only [decide_eq_true_eq])
  mask.seq pad (by
    dsimp only [mask, pad]
    rw [StageSpec.inLen_rewireConst, StageSpec.outLen_seq, StageSpec.outLen_fanout,
      outLen_boolAndStage]
    funext n; simp)

private theorem inLen_leftMuxPadStage (w : ℕ) (K : ℕ → ℕ) (hK_poly hK_space) :
    (leftMuxPadStage w K hK_poly hK_space).inLen = fun n ↦ K n * (1 + w) := by
  unfold leftMuxPadStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

private theorem outLen_leftMuxPadStage (w : ℕ) (K : ℕ → ℕ) (hK_poly hK_space) :
    (leftMuxPadStage w K hK_poly hK_space).outLen =
      fun n ↦ 2 ^ Nat.clog 2 (max 2 (K n)) * (1 + w) := by
  unfold leftMuxPadStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_rewireConst]

private theorem eval_leftMuxPadStage (w : ℕ) (K : ℕ → ℕ) (hK_poly hK_space)
    (n : ℕ) (x : ℕ → Bool) {s i : ℕ} (hs : s < 2 ^ Nat.clog 2 (max 2 (K n))) (hi : i < 1 + w) :
    (leftMuxPadStage w K hK_poly hK_space).eval n x (s * (1 + w) + i) =
      if s < K n then (x (s * (1 + w)) && x (s * (1 + w) + i)) else false := by
  have hidx : s * (1 + w) + i < 2 ^ Nat.clog 2 (max 2 (K n)) * (1 + w) := rpp_pair_lt hs hi
  unfold leftMuxPadStage
  rw [StageSpec.eval_seq _ _ _ n x (by rw [StageSpec.outLen_rewireConst]; exact hidx)]
  rw [StageSpec.eval_rewireConst (fun m ↦ K m * (1 + w))
    (fun m ↦ 2 ^ Nat.clog 2 (max 2 (K m)) * (1 + w)) _ _ _ _ _ _ _ n _ hidx]
  by_cases hsK : s < K n
  · have hlt : s * (1 + w) + i < K n * (1 + w) := rpp_pair_lt hsK hi
    simp only [hsK, hlt, ↓reduceIte]
    rw [StageSpec.eval_seq _ _ _ n x (by
      rw [StageSpec.outLen_fanout, outLen_boolAndStage]; dsimp only; omega)]
    have hf : s * (1 + w) + i = (s * (1 + w) + i) * boolAndStage.outLen n + 0 := by
      rw [outLen_boolAndStage]; ring
    rw [hf, StageSpec.eval_fanout (fun m ↦ K m * (1 + w)) _ _ _ n _ hlt
      (by rw [outLen_boolAndStage]; exact Nat.zero_lt_one), inLen_boolAndStage, eval_boolAndStage]
    have h2 (r : ℕ) (hr : r < 2) : (s * (1 + w) + i) * 2 + r < K n * (1 + w) * 2 :=
      rpp_pair_lt hlt hr
    rw [StageSpec.eval_rewireConst (fun m ↦ K m * (1 + w)) (fun m ↦ K m * (1 + w) * 2)
      _ _ _ _ _ _ _ n x (h2 0 (by omega)),
      StageSpec.eval_rewireConst (fun m ↦ K m * (1 + w)) (fun m ↦ K m * (1 + w) * 2)
      _ _ _ _ _ _ _ n x (h2 1 (by omega))]
    have hflag_lt : s * (1 + w) < K n * (1 + w) := Nat.mul_lt_mul_of_pos_right hsK (by omega)
    simp only [rpp_mul_add_div (by omega : 0 < 2), rpp_mul_add_mod (by omega : 0 < 2),
      rpp_mul_add_div (by omega : 1 < 2), rpp_mul_add_mod (by omega : 1 < 2),
      rpp_mul_add_div hi, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, hflag_lt, hlt, ← hf]
  · have hge : ¬(s * (1 + w) + i < K n * (1 + w)) := by
      have h1 : K n * (1 + w) ≤ s * (1 + w) := Nat.mul_le_mul_right _ (by omega)
      omega
    simp [hsK, hge]

/-- `O(log₂ N + 1)`-depth left-biased selector stage over `K n` chunks of width `1 + w`:
returns the `w`-bit payload of the first index `s < K n` whose flag bit is `true`, or all-`false`
if every flag bit is `false`. -/
def leftMuxTreeStage (w : ℕ) (K : ℕ → ℕ)
    (hK_poly : ∃ d, ∀ n, K n ≤ (n + 2) ^ d)
    (hK_space : ComputableInSpace K encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let D : ℕ → ℕ := fun n ↦ Nat.clog 2 (max 2 (K n))
  have hD_pos : ∀ n, 1 ≤ D n := fun n ↦ by
    dsimp only [D]
    by_contra h0
    have hz : Nat.clog 2 (max 2 (K n)) = 0 := by omega
    have := Nat.le_pow_clog one_lt_two (max 2 (K n))
    rw [hz] at this; omega
  have hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length :=
    budget_clog2 (budget_max2 hK_space)
  have hP_poly : ∃ d, ∀ n, 2 ^ D n ≤ (n + 2) ^ d := poly_powClog2_max2 hK_poly
  have hP_space : ComputableInSpace (fun n ↦ 2 ^ D n) encNat encNat fun n ↦ (encNat n).length :=
    budget_powClog2 (budget_max2 hK_space)
  let tree := StageSpec.treeFold (fun _ ↦ 1 + w) D (leftMuxComb w)
    (poly_const _) (budget_const _) hD_pos hD_space hP_poly hP_space
    (inLen_leftMuxComb w) (outLen_leftMuxComb w)
  let dropFlag := StageSpec.rewireConst (fun _ ↦ 1 + w) (fun _ ↦ w)
    (fun q ↦ 1 + q.2) (fun _ _ hj ↦ by dsimp only at hj ⊢; omega)
    (poly_const _) (poly_const _) (budget_const _) (budget_const _)
    (budget_natAdd (budget_const 1) (ComputableInSpace.snd encNat encNat))
  ((leftMuxPadStage w K hK_poly hK_space).seq tree (by
    rw [StageSpec.inLen_treeFold, outLen_leftMuxPadStage])).seq dropFlag (by
    rw [StageSpec.inLen_rewireConst, StageSpec.outLen_seq, StageSpec.outLen_treeFold])

theorem inLen_leftMuxTreeStage (w : ℕ) (K : ℕ → ℕ) (hK_poly hK_space) :
    (leftMuxTreeStage w K hK_poly hK_space).inLen = fun n ↦ K n * (1 + w) := by
  unfold leftMuxTreeStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_seq, inLen_leftMuxPadStage]

theorem outLen_leftMuxTreeStage (w : ℕ) (K : ℕ → ℕ) (hK_poly hK_space) :
    (leftMuxTreeStage w K hK_poly hK_space).outLen = fun _ ↦ w := by
  unfold leftMuxTreeStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_rewireConst]

private theorem depthBound_leftMuxPadStage_le (w : ℕ) (K : ℕ → ℕ) (hK_poly hK_space) (n : ℕ) :
    (leftMuxPadStage w K hK_poly hK_space).depthBound n ≤ boolAndStage.depthBound n + 2 := by
  unfold leftMuxPadStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst,
    StageSpec.depthBound_fanout, StageSpec.depthBound_rewireConst]
  omega

theorem depth_leftMuxTreeStage_le (w : ℕ) (K : ℕ → ℕ) (hK_poly hK_space) :
    ∃ C : ℕ, ∀ n, (leftMuxTreeStage w K hK_poly hK_space).depthBound n ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨Cc, hCc⟩ := depthBound_leftMuxComb w
  obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
  obtain ⟨Kd, hKd⟩ := clog2_max2_le_const_mul_log hK_poly
  refine ⟨4 + Cand + Kd * (Cc + 1), fun n ↦ ?_⟩
  unfold leftMuxTreeStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, StageSpec.depthBound_treeFold,
    StageSpec.depthBound_rewireConst, hCc n]
  have hpad := depthBound_leftMuxPadStage_le w K hK_poly hK_space n
  rw [hCand n] at hpad
  have h1 := Nat.mul_le_mul_right (Cc + 1) (hKd n)
  have h2 : 4 + Cand ≤ (4 + Cand) * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hassoc : Kd * (Nat.log 2 n + 1) * (Cc + 1) = Kd * (Cc + 1) * (Nat.log 2 n + 1) := by ring
  rw [Nat.add_mul]
  omega

/-- Left-biased `Option` fold over a list returns the first `some` element, or `none`. -/
private theorem foldl_optionOr_eq_find {α : Type*} (f : ℕ → Option α) (M : ℕ) :
    ((List.range M).map f).foldl Option.or none =
      if h : ∃ s < M, (f s).isSome = true then f (Nat.find h) else none := by
  classical
  have hfold_some : ∀ (l : List (Option α)) (p : α), l.foldl Option.or (some p) = some p := by
    intro l p
    induction l with
    | nil => rfl
    | cons a ls ih => simpa using ih
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih]
    by_cases hM : ∃ s < M, (f s).isSome = true
    · have hM1 : ∃ s < M + 1, (f s).isSome = true := by
        obtain ⟨s, hs, hf⟩ := hM; exact ⟨s, by omega, hf⟩
      simp only [hM, hM1, ↓reduceDIte]
      have hspec := Nat.find_spec hM
      have hfind : Nat.find hM1 = Nat.find hM := by
        apply le_antisymm
        · exact Nat.find_min' hM1 ⟨by omega, hspec.2⟩
        · have hs1 := Nat.find_spec hM1
          have hlt : Nat.find hM1 < M :=
            lt_of_le_of_lt (Nat.find_min' hM1 ⟨by omega, hspec.2⟩) hspec.1
          exact Nat.find_min' hM ⟨hlt, hs1.2⟩
      rw [hfind]
      cases hfv : f (Nat.find hM) with
      | none => simp [hfv] at hspec
      | some p => rfl
    · simp only [hM, ↓reduceDIte, Option.or]
      by_cases hfM : (f M).isSome = true
      · have hM1 : ∃ s < M + 1, (f s).isSome = true := ⟨M, Nat.lt_succ_self M, hfM⟩
        simp only [hM1, ↓reduceDIte]
        have hfind : Nat.find hM1 = M := by
          apply le_antisymm
          · exact Nat.find_min' hM1 ⟨Nat.lt_succ_self M, hfM⟩
          · by_contra hlt
            exact hM ⟨Nat.find hM1, by omega, (Nat.find_spec hM1).2⟩
        rw [hfind]
      · have hM1 : ¬ ∃ s < M + 1, (f s).isSome = true := by
          rintro ⟨s, hs, hfs⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact hM ⟨s, hlt, hfs⟩
          · exact hfM hfs
        simp only [hM1, ↓reduceDIte]
        cases hfv : f M with
        | none => rfl
        | some p => simp [hfv] at hfM

/-- Exact first-valid semantics of `leftMuxTreeStage`: if some `s < K n` has `x (s * (1 + w)) =
true`, outputs the payload of the least such `s`; otherwise outputs `false`. -/
theorem eval_leftMuxTreeStage (w : ℕ) (K : ℕ → ℕ) (hK_poly hK_space)
    (n : ℕ) (x : ℕ → Bool) {b : ℕ} (hb : b < w) :
    (leftMuxTreeStage w K hK_poly hK_space).eval n x b =
      if h : ∃ s < K n, x (s * (1 + w)) = true then
        x (Nat.find h * (1 + w) + (1 + b))
      else false := by
  classical
  let D := Nat.clog 2 (max 2 (K n))
  have hK_le : K n ≤ 2 ^ D := (le_max_right 2 (K n)).trans (Nat.le_pow_clog one_lt_two _)
  unfold leftMuxTreeStage
  rw [StageSpec.eval_seq _ _ _ n x (by rw [StageSpec.outLen_rewireConst]; exact hb)]
  rw [StageSpec.eval_rewireConst (fun _ ↦ 1 + w) (fun _ ↦ w) _ _ _ _ _ _ _ n _ hb]
  simp only [show 1 + b < 1 + w by omega, ↓reduceIte]
  rw [StageSpec.eval_seq _ _ _ n x (by rw [StageSpec.outLen_treeFold]; omega)]
  let f : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun y₁ y₂ j ↦
    if j = 0 then (y₁ 0 || y₂ 0)
    else (if y₁ 0 then y₁ j else if y₂ 0 then y₂ j else false)
  rw [StageSpec.eval_treeFold (fun _ ↦ 1 + w) (fun m ↦ Nat.clog 2 (max 2 (K m)))
    (leftMuxComb w) _ _ _ _ _ _ _ _ n _ f (fun y₁ y₂ j hj ↦ eval_leftMuxComb w n y₁ y₂ j hj)
    (by omega : 1 + b < 1 + w)]
  let op : Option (Fin w → Bool) → Option (Fin w → Bool) → Option (Fin w → Bool) := Option.or
  let encOpt : Option (Fin w → Bool) → ℕ → Bool := fun o j ↦
    match o with
    | none => false
    | some p => if j = 0 then true else if hj : j - 1 < w then p ⟨j - 1, hj⟩ else false
  let vals : ℕ → Option (Fin w → Bool) := fun s ↦
    if s < K n ∧ x (s * (1 + w)) = true then
      some fun t : Fin w ↦ x (s * (1 + w) + (1 + t.val))
    else none
  have hleaf : ∀ s < 2 ^ D, ∀ i < 1 + w,
      (leftMuxPadStage w K hK_poly hK_space).eval n x (s * (1 + w) + i) = encOpt (vals s) i := by
    intro s hs i hi
    rw [eval_leftMuxPadStage w K hK_poly hK_space n x hs hi]
    by_cases hsK : s < K n
    · simp only [hsK, ↓reduceIte]
      by_cases hfl : x (s * (1 + w)) = true
      · simp only [hfl, Bool.true_and, vals, hsK, and_self, ↓reduceIte, encOpt]
        cases i with
        | zero => simp [hfl]
        | succ t => simp [show t < w by omega, show t + 1 = 1 + t by omega]
      · have hflF : x (s * (1 + w)) = false := Bool.eq_false_iff.mpr hfl
        simp [hflF, vals, hsK, encOpt]
    · simp [hsK, vals, encOpt]
  rw [treeReduce_eq_foldl op none (fun a c d ↦ by cases a <;> rfl) (fun _ ↦ rfl)
    (fun a ↦ by cases a <;> rfl) (1 + w) D encOpt f
    (fun y₁ y₂ a c ha hc i hi ↦ by
      dsimp only [f]
      rw [ha 0 (by omega), hc 0 (by omega), ha i hi, hc i hi]
      cases a with
      | none =>
        cases c with
        | none => simp [op, encOpt]
        | some p =>
          cases i with
          | zero => simp [op, encOpt]
          | succ t => simp [op, encOpt, show t < w by omega]
      | some p =>
        cases i with
        | zero => simp [op, encOpt]
        | succ t => simp [op, encOpt, show t < w by omega])
    vals _ hleaf D le_rfl 0 (by simp) (1 + b) (by omega)]
  simp only [Nat.zero_mul, Nat.zero_add]
  have hfold : List.foldl op none (List.map (fun t ↦ vals t) (List.range (2 ^ D))) =
      if h : ∃ s < 2 ^ D, (vals s).isSome = true then vals (Nat.find h) else none :=
    foldl_optionOr_eq_find vals (2 ^ D)
  rw [hfold]
  have hex_iff : (∃ s < 2 ^ D, (vals s).isSome = true) ↔ ∃ s < K n, x (s * (1 + w)) = true := by
    constructor
    · rintro ⟨s, _, hs⟩
      dsimp only [vals] at hs
      split_ifs at hs with hcond
      · exact ⟨s, hcond.1, hcond.2⟩
      · cases hs
    · rintro ⟨s, hsK, hfl⟩
      exact ⟨s, lt_of_lt_of_le hsK hK_le, by simp [vals, hsK, hfl]⟩
  by_cases h : ∃ s < K n, x (s * (1 + w)) = true
  · have h2 : ∃ s < 2 ^ D, (vals s).isSome = true := hex_iff.mpr h
    simp only [h, h2, ↓reduceDIte]
    have hfind : Nat.find h2 = Nat.find h := by
      apply le_antisymm
      · exact Nat.find_min' h2 ⟨lt_of_lt_of_le (Nat.find_spec h).1 hK_le,
          by simp [vals, (Nat.find_spec h).1, (Nat.find_spec h).2]⟩
      · have hs := Nat.find_spec h2
        dsimp only [vals] at hs
        split_ifs at hs with hcond
        · exact Nat.find_min' h ⟨hcond.1, hcond.2⟩
        · cases hs.2
    rw [hfind]
    simp [vals, (Nat.find_spec h).1, (Nat.find_spec h).2, encOpt, hb]
  · have h2 : ¬ ∃ s < 2 ^ D, (vals s).isSome = true := fun h' ↦ h (hex_iff.mp h')
    simp [h, h2, encOpt]

end LeftMuxTree

/-! ### Logspace Bitmask Predicates and Direct Covering-Subgroup Generators -/

section CoverGenerators

/-- Bit `i` of `mask` (`(mask / 2 ^ i) % 2 = 1`) matches `(encNat mask)[i]?.getD false`. -/
theorem encNat_getD_eq_div_mod (mask i : ℕ) :
    (encNat mask)[i]?.getD false = decide ((mask / 2 ^ i) % 2 = 1) := by
  rw [encNat_apply, ← List.getD_eq_getElem?_getD]
  have h1 : ∀ n k, n.bits.getD k false = decide ((n / 2 ^ k) % 2 = 1) := by
    intro n
    induction n using Nat.binaryRec with
    | zero => intro k; simp
    | bit b m ih =>
      intro k
      by_cases h0 : b = false ∧ m = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · have hbits : (Nat.bit b m).bits = b :: m.bits := Nat.bits_append_bit m b fun hm ↦ by
          subst hm; cases b <;> simp_all
        rw [hbits]
        cases k with
        | zero =>
          simp only [List.getD_cons_zero, pow_zero, Nat.div_one]
          cases b <;> simp [Nat.bit]
        | succ k =>
          have hdiv2 : Nat.bit b m / 2 = m := by cases b <;> simp [Nat.bit]; omega
          simp only [List.getD_cons_succ, ih k, pow_succ', ← Nat.div_div_eq_div_mul, hdiv2]
  exact h1 mask i

/-- Testing `(mask / 2 ^ i) % 2 = 1` on unary inputs is `ComputableInLogSpace`. -/
theorem computableInLogSpace_testBit_unary {α : Type} {encIn : α ↪ List Bool}
    {maskF iF : α → ℕ}
    (hmask : ComputableInLogSpace maskF encIn encUnary)
    (hi : ComputableInLogSpace iF encIn encUnary) :
    ComputableInLogSpace (fun a ↦ decide ((maskF a / 2 ^ iF a) % 2 = 1)) encIn encBool := by
  have hbits : ComputableInLogSpace (fun a ↦ encNat (maskF a)) encIn encBits :=
    (ComputableInLogSpace.unaryToBinary hmask).encoding_comp
  have hidx : ComputableInLogSpace iF encIn encNat := ComputableInLogSpace.unaryToBinary hi
  have hget := computableInLogSpace_bitsGetElem?.comp (ComputableInLogSpace.pair hbits hidx)
  exact ((ComputableInLogSpace.optionGetD (encOut := encBool) false).comp hget).congr_fun
    fun a ↦ by simp only [Function.comp_apply, encNat_getD_eq_div_mod]

/-- 1-state transducer keeping only `true` bits (outputting `encUnary (w.count true)`). -/
private def countTrueTransducer : Transducer Bool Unit where
  q₀ := ()
  step := fun _ a ↦ ((), if a then [true] else [])
  final := fun _ ↦ []
  length_step_le := fun _ a ↦ by cases a <;> simp
  length_final_le := fun _ ↦ by simp

private theorem countTrueTransducer_run (w : List Bool) :
    countTrueTransducer.run () w = List.replicate (w.count true) true := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    rw [Transducer.run_cons]
    change (if a then [true] else []) ++ countTrueTransducer.run () ws = _
    rw [ih]
    cases a <;> simp [List.replicate_succ]

/-- `popcountUpTo ℓ mask` equals `((encNat mask).take ℓ).count true`. -/
theorem popcountUpTo_eq_count_take (ℓ mask : ℕ) :
    popcountUpTo ℓ mask = ((encNat mask).take ℓ).count true := by
  rw [popcountUpTo_eq]
  have hcount : ∀ (w : List Bool),
      w.count true = ((List.range w.length).filter fun i ↦ w.getD i false = true).length := by
    intro w
    induction w with
    | nil => simp
    | cons a ws ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
      cases a <;> simp [ih, Nat.add_comm]
  rw [hcount ((encNat mask).take ℓ), List.length_take]
  have hlen_le : ∀ m : ℕ, m ≤ ℓ →
      ((List.range ℓ).filter fun i ↦ decide ((mask / 2 ^ i) % 2 = 1)).length =
      ((List.range m).filter fun i ↦ decide ((mask / 2 ^ i) % 2 = 1)).length +
        (((List.range (ℓ - m)).map (m + ·)).filter fun i ↦
          decide ((mask / 2 ^ i) % 2 = 1)).length := by
    intro m hm
    rw [← List.length_append, ← List.filter_append, ← List.range_add,
      show m + (ℓ - m) = ℓ by omega]
  by_cases hle : (encNat mask).length ≤ ℓ
  · rw [min_eq_right hle, hlen_le (encNat mask).length hle]
    have hrest :
        (((List.range (ℓ - (encNat mask).length)).map ((encNat mask).length + ·)).filter fun i ↦
          decide ((mask / 2 ^ i) % 2 = 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      have hfalse := encNat_getD_eq_div_mod mask ((encNat mask).length + j)
      rw [List.getElem?_eq_none (by omega), Option.getD_none] at hfalse
      simpa using hfalse.symm
    rw [hrest, List.length_nil, Nat.add_zero]
    congr 1
    refine List.filter_congr fun i hi ↦ ?_
    have hi_lt : i < (encNat mask).length := List.mem_range.mp hi
    rw [← encNat_getD_eq_div_mod mask i]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (lt_of_lt_of_le hi_lt hle)]
    cases (encNat mask)[i]?.getD false <;> rfl
  · rw [min_eq_left (by omega)]
    congr 1
    refine List.filter_congr fun i hi ↦ ?_
    have hi_lt : i < ℓ := List.mem_range.mp hi
    rw [← encNat_getD_eq_div_mod mask i]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi_lt]
    cases (encNat mask)[i]?.getD false <;> rfl

/-- `popcountUpTo ℓ mask` on unary inputs is `ComputableInLogSpace` to `encUnary`. -/
theorem computableInLogSpace_popcountUpTo {α : Type} {encIn : α ↪ List Bool}
    {ℓF maskF : α → ℕ}
    (hℓ : ComputableInLogSpace ℓF encIn encUnary)
    (hmask : ComputableInLogSpace maskF encIn encUnary) :
    ComputableInLogSpace (fun a ↦ popcountUpTo (ℓF a) (maskF a)) encIn encUnary := by
  have hbits : ComputableInLogSpace (fun a ↦ encNat (maskF a)) encIn encBits :=
    (ComputableInLogSpace.unaryToBinary hmask).encoding_comp
  have htake : ComputableInLogSpace (fun a ↦ (encNat (maskF a)).take (ℓF a)) encIn encBits :=
    ComputableInLogSpace.bitsTake' hbits hℓ
  have hcnt : ComputableInLogSpace (fun w : List Bool ↦ w.count true) encBits encUnary :=
    countTrueTransducer.computableInLogSpace fun w ↦ by
      rw [countTrueTransducer_run]; rfl
  exact (hcnt.comp htake).congr_fun fun a ↦ popcountUpTo_eq_count_take (ℓF a) (maskF a)

/-- Direct `(coord, j)` generator-matrix entry for covering subgroup `H ⊔ G ^ n(coverCoordSet)`:
columns `0 ≤ j < N` hold the input generators `gens`, and columns `N + c' * |G| + gIdx` hold the
basis vectors `basisVecList G n c' g` for coordinates `c'` selected by `(ℓ, mask)`. -/
noncomputable def coverGenEntry (G : Type) [One G] [Fintype G]
    (n ℓ mask : ℕ) (gens : List (List G)) (N coord j : ℕ) : G :=
  if coord < n then
    if j < N then (gens.getD j []).getD coord 1
    else
      let r := j - N
      let b := Fintype.card G
      let c' := r / b
      let gIdx := r % b
      if c' = coord ∧ 0 < ℓ ∧ (mask / 2 ^ (coord % ℓ)) % 2 = 1 then
        (Fintype.equivFin G).symm ⟨gIdx, Nat.mod_lt _ Fintype.card_pos⟩
      else 1
  else 1

/-- Unfolding characterization of `coverGenEntry`. -/
theorem coverGenEntry_eq (G : Type) [One G] [Fintype G]
    (n ℓ mask : ℕ) (gens : List (List G)) (N coord j : ℕ) :
    coverGenEntry G n ℓ mask gens N coord j =
      if coord < n then
        if j < N then (gens.getD j []).getD coord 1
        else
          let r := j - N
          let b := Fintype.card G
          if r / b = coord ∧ 0 < ℓ ∧ (mask / 2 ^ (coord % ℓ)) % 2 = 1 then
            (Fintype.equivFin G).symm ⟨r % b, Nat.mod_lt _ Fintype.card_pos⟩
          else 1
      else 1 := by
  rfl

/-- Explicit list of `N * (|G| + 1)` generator vectors corresponding to `coverGenEntry`. -/
noncomputable def coverGenVecs (G : Type) [One G] [Fintype G]
    (n ℓ mask : ℕ) (gens : List (List G)) (N : ℕ) : List (List G) :=
  (List.range (N * (Fintype.card G + 1))).map fun j ↦
    (List.range n).map fun coord ↦ coverGenEntry G n ℓ mask gens N coord j

theorem length_coverGenVecs (G : Type) [One G] [Fintype G]
    (n ℓ mask : ℕ) (gens : List (List G)) (N : ℕ) :
    (coverGenVecs G n ℓ mask gens N).length = N * (Fintype.card G + 1) := by
  simp [coverGenVecs]

theorem coverGenVecs_getD (G : Type) [One G] [Fintype G]
    (n ℓ mask : ℕ) (gens : List (List G)) (N coord j : ℕ)
    (hcoord : coord < n) (hj : j < N * (Fintype.card G + 1)) :
    ((coverGenVecs G n ℓ mask gens N).getD j []).getD coord 1 =
      coverGenEntry G n ℓ mask gens N coord j := by
  simp [coverGenVecs, List.getD_eq_getElem?_getD, hcoord, hj]

/-- The subgroup generated by `coverGenVecs` equals the covering subgroup
`coverSubgroup (subgroupOfGens G n gens) ℓ hℓ (maskSet ℓ mask)`. -/
theorem subgroupOfGens_coverGenVecs (G : Type) [Group G] [Fintype G]
    (n ℓ mask : ℕ) (hℓ : 0 < ℓ) (gens : List (List G)) (N : ℕ)
    (hn : n ≤ N) (hgens : gens.length ≤ N) :
    subgroupOfGens G n (coverGenVecs G n ℓ mask gens N) =
      coverSubgroup (subgroupOfGens G n gens) ℓ hℓ (maskSet ℓ mask) := by
  let b := Fintype.card G
  have hb : 0 < b := Fintype.card_pos
  rw [coverSubgroup_eq, subgroupOfGens_eq]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    rw [List.mem_range] at hj
    by_cases hjN : j < N
    · by_cases hjg : j < gens.length
      · have hvec : vecOfList G n ((List.range n).map fun coord ↦
            coverGenEntry G n ℓ mask gens N coord j) = vecOfList G n gens[j] := by
          funext i
          simp [vecOfList_apply, coverGenEntry, i.isLt, hjN, List.getD_eq_getElem?_getD, hjg]
        rw [hvec]
        exact Subgroup.mem_sup_left (mem_subgroupOfGens_of_mem (List.getElem_mem hjg))
      · have hvec : vecOfList G n ((List.range n).map fun coord ↦
            coverGenEntry G n ℓ mask gens N coord j) = 1 := by
          funext i
          simp [vecOfList_apply, coverGenEntry, i.isLt, hjN, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : gens.length ≤ j)]
        rw [hvec]; exact Subgroup.one_mem _
    · refine Subgroup.mem_sup_right (mem_coordSubgroup_iff.mpr fun i hi ↦ ?_)
      simp only [vecOfList_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some, coverGenEntry,
        i.isLt, hjN, ↓reduceIte]
      have hnot : ¬((mask / 2 ^ (i.val % ℓ)) % 2 = 1) := by
        intro hbit
        exact hi ((mem_coverCoordSet_iff hℓ).mpr (mem_maskSet_iff.mpr hbit))
      simp [hnot]
  · refine sup_le ?_ ?_
    · rw [subgroupOfGens_eq, Subgroup.closure_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hj_tot : j < N * (b + 1) := by
        have : N ≤ N * (b + 1) := Nat.le_mul_of_pos_right N (by omega)
        omega
      refine Subgroup.subset_closure ⟨(List.range n).map fun coord ↦
        coverGenEntry G n ℓ mask gens N coord j,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj_tot, rfl⟩, ?_⟩
      funext i
      simp [vecOfList_apply, coverGenEntry, i.isLt, show j < N by omega,
        List.getD_eq_getElem?_getD, hj]
    · rw [← subgroupOfGens_coordGenLists G n ℓ mask hℓ, subgroupOfGens_eq, Subgroup.closure_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [coordGenLists_eq, List.mem_flatMap] at hv
      obtain ⟨c', hc', hv2⟩ := hv
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hc'
      rw [List.mem_map] at hv2
      obtain ⟨g, _, rfl⟩ := hv2
      let j := N + (c' * b + (Fintype.equivFin G g).val)
      have hj_lt : j < N * (b + 1) := by
        have h1 : c' * b + (Fintype.equivFin G g).val < N * b :=
          rpp_pair_lt (by omega) (Fintype.equivFin G g).isLt
        rw [Nat.mul_add, Nat.mul_one]
        omega
      refine Subgroup.subset_closure ⟨(List.range n).map fun coord ↦
        coverGenEntry G n ℓ mask gens N coord j,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩, ?_⟩
      funext i
      simp only [vecOfList_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some, coverGenEntry,
        i.isLt, show ¬(j < N) by dsimp only [j]; omega, ↓reduceIte,
        show j - N = c' * Fintype.card G + (Fintype.equivFin G g).val by dsimp only [j, b]; omega,
        rpp_mul_add_div (Fintype.equivFin G g).isLt, rpp_mul_add_mod (Fintype.equivFin G g).isLt,
        basisVecList_eq]
      by_cases hic : c' = i.val
      · subst hic
        simp [hc'.2.1, hc'.2.2]
      · simp [hic, Ne.symm hic]

end CoverGenerators

end Papers.arxiv_0909_5313
