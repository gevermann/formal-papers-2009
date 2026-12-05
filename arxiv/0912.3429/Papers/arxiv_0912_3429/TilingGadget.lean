module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Montanari, G. Puppis, P. Sala, G.
   Sciavicco, "Decidability of the interval temporal logic ABBar over the natural numbers",
   arXiv:0912.3429, https://arxiv.org/abs/0912.3429. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0912_3429.Encoding
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Exponential-Corridor Tiling Gadget for Multi-Tape Turing Machines

This module constructs the polynomial-time tiling gadget used in `TilingHardness.lean` to reduce
any deterministic `EXPSPACE` multi-tape Turing machine to `ExpCorridorTiling`.

## Main definitions

* `Papers.arxiv_0912_3429.TilingHardness.FixedPart`: input-length-independent interior tile
  record carrying global TM control, `K`-bit clock signals, folded two-track tape cells, and
  vertical head-handoff bits.
* `Papers.arxiv_0912_3429.TilingHardness.buildInstance`: polynomial-time map turning a binary
  input word `w` into a `TilingInstance` of corridor height `2^(|w|^d + |w| + C₀)`.

## Main results

* `Papers.arxiv_0912_3429.TilingHardness.computableInPolyTime_buildInstance`: `buildInstance`
  is computable in polynomial time.
* `Papers.arxiv_0912_3429.TilingHardness.mem_vert_iff`,
  `Papers.arxiv_0912_3429.TilingHardness.mem_horiz_iff`: exact edge characterizations.
* `Papers.arxiv_0912_3429.TilingHardness.natAbs_workTapePos_le_space`: a space-`s` TM keeps
  every work-tape head inside `[-s, s]`.

## References

* P. van Emde Boas, *The convenience of tilings*, Complexity, Logic, and Recursion Theory,
  Lecture Notes in Pure and Applied Mathematics 187, 1997, pp. 331–363.
* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing Turing.MultiTapeTM

namespace TilingHardness

/-! ### Auxiliary finite output tracker and input-head movement -/

/-- Four-state summary of the write-only Boolean output tape: empty, `[false]`, `[true]`, or
length `≥ 2`. -/
inductive OutSt : Type
  | empty
  | oneFalse
  | oneTrue
  | many
  deriving DecidableEq

instance instFintypeOutSt : Fintype OutSt :=
  Fintype.ofEquiv (Fin 4)
    { toFun
        | ⟨0, _⟩ => .empty
        | ⟨1, _⟩ => .oneFalse
        | ⟨2, _⟩ => .oneTrue
        | ⟨3, _⟩ => .many
      invFun
        | .empty => 0
        | .oneFalse => 1
        | .oneTrue => 2
        | .many => 3
      left_inv x := by fin_cases x <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Summarize a TM output word into its four-value acceptance state. -/
def OutSt.ofList : List Bool → OutSt
  | [] => .empty
  | [false] => .oneFalse
  | [true] => .oneTrue
  | _ => .many

/-- Update an output summary upon emitting an optional output bit. -/
def OutSt.push : OutSt → Option Bool → OutSt
  | o, none => o
  | .empty, some false => .oneFalse
  | .empty, some true => .oneTrue
  | _, some _ => .many

theorem OutSt.ofList_empty : OutSt.ofList [] = .empty := by rfl

theorem OutSt.ofList_append_toList (l : List Bool) (o : Option Bool) :
    OutSt.ofList (l ++ o.toList) = (OutSt.ofList l).push o := by
  cases o with
  | none => simp [OutSt.push]
  | some b =>
    cases l with
    | nil => cases b <;> rfl
    | cons a tl =>
      cases tl with
      | nil => cases a <;> cases b <;> rfl
      | cons _ _ => simp [OutSt.ofList, OutSt.push]

theorem OutSt.ofList_eq_oneTrue_iff (l : List Bool) :
    OutSt.ofList l = .oneTrue ↔ l = [true] := by
  cases l with
  | nil => simp [OutSt.ofList]
  | cons a tl =>
    cases tl with
    | nil => cases a <;> simp [OutSt.ofList]
    | cons _ _ => simp [OutSt.ofList]

/-- Input symbol read at shifted position `pos` on word `w` (`0` and `w.length + 1` are blanks). -/
def symOf (w : List Bool) (pos : ℕ) : Option Bool :=
  if pos = 0 then none else w[pos - 1]?

theorem symOf_eq_inputSymbol {k : ℕ} {State : Type} {w : List Bool}
    (cfg : Cfg k Bool State w) :
    symOf w cfg.inputPos.val = cfg.inputSymbol := by
  unfold symOf
  by_cases h0 : cfg.inputPos.val = 0
  · simp [h0, inputSymbol_eq_none_of_boundary (Or.inl h0)]
  · simp only [h0, ↓reduceIte]
    by_cases hhi : cfg.inputPos.val = w.length + 1
    · rw [inputSymbol_eq_none_of_boundary (Or.inr hhi), hhi, Nat.add_sub_cancel]
      exact List.getElem?_eq_none le_rfl
    · have hlt : cfg.inputPos.val - 1 < w.length := by have := cfg.inputPos.isLt; omega
      rw [inputSymbolInner (cfg.inputPos.val - 1) (by omega) hlt]
      exact List.getElem?_eq_getElem hlt

/-- Natural-number version of `moveInputPos` on `{0, …, m + 1}`. -/
def moveNat (m pos : ℕ) (d : SignType) : ℕ :=
  match d with
  | .zero => pos
  | .neg => pos - 1
  | .pos => if pos < m + 1 then pos + 1 else m + 1

theorem moveNat_eq_moveInputPos {m : ℕ} (pos : Fin (m + 2)) (d : SignType) :
    moveNat m pos.val d = (moveInputPos pos d).val := by
  cases d with
  | zero =>
    simp [moveNat]
  | neg =>
    by_cases h0 : pos = 0
    · subst h0
      simp [moveNat]
    · rw [moveInputPos_neg_of_ne_left pos h0]
      rfl
  | pos =>
    by_cases hhi : pos.val = m + 1
    · have hp : pos = ⟨m + 1, by omega⟩ := Fin.ext hhi
      rw [hp]
      simp [moveNat]
    · have hlt : pos.val < m + 1 := by have := pos.isLt; omega
      rw [moveInputPos_pos_of_ne_right pos hhi]
      simp [moveNat, hlt]

/-! ### Space bound implies work-tape head positions stay in `[-s, s]` -/

theorem natAbs_workTapePos_le_space {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (w : List Bool) (s : ℕ)
    (hsp : tm.RunsInSpace w s) (t : ℕ) (i : Fin k) :
    ((tm.runFrom (tm.initCfg w) t).workTapePos i).natAbs ≤ s := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm w t
  let rp : (tm : MultiTapeNTM k Bool State).RunPath w := p.toRunPath
  have hp_sp : MultiTapeNTM.RunPath.space rp ≤ s := hsp p
  have hi_card : (MultiTapeNTM.RunPath.visitedByTapeHead rp i).card ≤ s := by
    have hle : MultiTapeNTM.RunPath.spaceUsedByTape rp i ≤ MultiTapeNTM.RunPath.space rp :=
      Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape rp j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hle.trans hp_sp
  have hbetween : ∀ u : ℕ, u ≤ t →
      ∀ z : ℤ,
        ((0 ≤ z ∧ z ≤ (tm.runFrom (tm.initCfg w) u).workTapePos i) ∨
          ((tm.runFrom (tm.initCfg w) u).workTapePos i ≤ z ∧ z ≤ 0)) →
        z ∈ MultiTapeNTM.RunPath.visitedByTapeHead rp i := by
    intro u
    induction u with
    | zero =>
      intro _ z hz
      have h0 : (tm.runFrom (tm.initCfg w) 0).workTapePos i = 0 := rfl
      rw [h0] at hz
      have hz0 : z = 0 := by omega
      subst hz0
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
      refine ⟨rp ⟨0, Nat.zero_lt_succ _⟩, ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩, ?_⟩
      rfl
    | succ u ih =>
      intro hu z hz
      let a := (tm.runFrom (tm.initCfg w) u).workTapePos i
      let b := (tm.runFrom (tm.initCfg w) (u + 1)).workTapePos i
      have hb_eq : b = (tm.step (tm.runFrom (tm.initCfg w) u)).workTapePos i := by
        dsimp only [b]; rw [tm.runFrom_succ]
      have hstep : |b - a| ≤ 1 := by
        rw [hb_eq]
        by_cases hq : (tm.runFrom (tm.initCfg w) u).state = none
        · rw [tm.step_of_halt hq]; simp [a]
        · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
          rw [tm.step_of_state hq]
          exact workTapePos_apply_le _ _ i
      by_cases hzb : z = b
      · subst hzb
        rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
        have hrplen : rp.length = t := rfl
        refine ⟨rp ⟨u + 1, by omega⟩, ⟨⟨u + 1, by omega⟩, rfl⟩, ?_⟩
        rw [MultiTapeTM.runPath_apply_eq_runFrom]
        rfl
      · apply ih (by omega) z
        have hab : -1 ≤ b - a ∧ b - a ≤ 1 := abs_le.mp hstep
        dsimp only [a, b] at hzb hab ⊢
        omega
  let z := (tm.runFrom (tm.initCfg w) t).workTapePos i
  by_cases hz : 0 ≤ z
  · have hsub : Finset.Icc 0 z ⊆ MultiTapeNTM.RunPath.visitedByTapeHead rp i := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      exact hbetween t le_rfl x (Or.inl hx)
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have : z.natAbs ≤ (z + 1 - 0).toNat := by omega
    exact this.trans (hcard.trans hi_card)
  · have hsub : Finset.Icc z 0 ⊆ MultiTapeNTM.RunPath.visitedByTapeHead rp i := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      exact hbetween t le_rfl x (Or.inr hx)
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have : z.natAbs ≤ (0 + 1 - z).toNat := by omega
    exact this.trans (hcard.trans hi_card)

/-! ### Fixed-size interior tile component for a given TM -/

/-- The input-length-independent part of an interior corridor tile for a `k`-tape TM with finite
control `State`. The full interior tile is `(pos : Fin (m + 2)) × FixedPart k State`. -/
@[ext]
structure FixedPart (k : ℕ) (State : Type) where
  /-- Current control state (`none` when halted). -/
  q : Option State
  /-- Summary of output emitted so far. -/
  out : OutSt
  /-- Work-tape symbols currently read under the `k` heads. -/
  readWork : Fin k → Option Bool
  /-- Flag indicating the row-0 clock value is `0`. -/
  isZero : Bool
  /-- Flag indicating the clock has reached `2 ^ K - 1`. -/
  isMax : Bool
  /-- Flag marking row `1` (base of the tape corridor). -/
  isRow1 : Bool
  /-- Current bit of the `K`-bit horizontal step counter. -/
  clkBit : Bool
  /-- Incoming carry bit for the `K`-bit step counter increment. -/
  carryIn : Bool
  /-- Whether all counter bits strictly below this row are `0`. -/
  allZeroBelow : Bool
  /-- Whether all counter bits strictly below this row are `1`. -/
  allOneBelow : Bool
  /-- Work-tape symbol stored at nonnegative cell `+r`. -/
  symPos : Fin k → Option Bool
  /-- Work-tape symbol stored at negative cell `-(r + 1)`. -/
  symNeg : Fin k → Option Bool
  /-- Whether head `i` is at nonnegative cell `+r`. -/
  headPos : Fin k → Bool
  /-- Whether head `i` is at negative cell `-(r + 1)`. -/
  headNeg : Fin k → Bool
  /-- Cumulative flag indicating head `i` was seen at or below this row. -/
  seen : Fin k → Bool
  /-- Whether head `i` moves into `+r` from below (`r - 1` or `-1`). -/
  inFromBelowPos : Fin k → Bool
  /-- Whether head `i` moves into `-(r + 1)` from below (`-r` or `0`). -/
  inFromBelowNeg : Fin k → Bool
  /-- Whether head `i` moves into `+r` from above (`r + 1`). -/
  inFromAbovePos : Fin k → Bool
  /-- Whether head `i` moves into `-(r + 1)` from above (`-(r + 2)`). -/
  inFromAboveNeg : Fin k → Bool

/-- Product-type equivalence witnessing finiteness of `FixedPart k State`. -/
def fixedPartEquiv (k : ℕ) (State : Type) :
    FixedPart k State ≃
      (Option State × OutSt × (Fin k → Option Bool) × Bool × Bool × Bool ×
        Bool × Bool × Bool × Bool) ×
      ((Fin k → Option Bool) × (Fin k → Option Bool) ×
        (Fin k → Bool) × (Fin k → Bool) × (Fin k → Bool) ×
        (Fin k → Bool) × (Fin k → Bool) × (Fin k → Bool) × (Fin k → Bool)) where
  toFun fp :=
    ((fp.q, fp.out, fp.readWork, fp.isZero, fp.isMax, fp.isRow1,
      fp.clkBit, fp.carryIn, fp.allZeroBelow, fp.allOneBelow),
     (fp.symPos, fp.symNeg, fp.headPos, fp.headNeg, fp.seen,
      fp.inFromBelowPos, fp.inFromBelowNeg, fp.inFromAbovePos, fp.inFromAboveNeg))
  invFun p :=
    { q := p.1.1
      out := p.1.2.1
      readWork := p.1.2.2.1
      isZero := p.1.2.2.2.1
      isMax := p.1.2.2.2.2.1
      isRow1 := p.1.2.2.2.2.2.1
      clkBit := p.1.2.2.2.2.2.2.1
      carryIn := p.1.2.2.2.2.2.2.2.1
      allZeroBelow := p.1.2.2.2.2.2.2.2.2.1
      allOneBelow := p.1.2.2.2.2.2.2.2.2.2
      symPos := p.2.1
      symNeg := p.2.2.1
      headPos := p.2.2.2.1
      headNeg := p.2.2.2.2.1
      seen := p.2.2.2.2.2.1
      inFromBelowPos := p.2.2.2.2.2.2.1
      inFromBelowNeg := p.2.2.2.2.2.2.2.1
      inFromAbovePos := p.2.2.2.2.2.2.2.2.1
      inFromAboveNeg := p.2.2.2.2.2.2.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeFixedPart (k : ℕ) (State : Type) [Fintype State] :
    Fintype (FixedPart k State) :=
  Fintype.ofEquiv _ (fixedPartEquiv k State).symm

section FixedTM

variable {k : ℕ} {State : Type}
variable (tm : MultiTapeTM k Bool State)

/-- Transition action of `tm` for input symbol `sym` and tile state `fp`. -/
noncomputable def stepAct (sym : Option Bool) (fp : FixedPart k State) :
    Option (Action k Bool State) :=
  fp.q.map fun q => tm.tr q sym fp.readWork

theorem stepAct_eq (sym : Option Bool) (fp : FixedPart k State) :
    stepAct tm sym fp = fp.q.map fun q => tm.tr q sym fp.readWork := by rfl

/-- Next control state produced by `stepAct`. -/
noncomputable def nextQ (sym : Option Bool) (fp : FixedPart k State) : Option State :=
  match stepAct tm sym fp with
  | none => none
  | some a => a.state

theorem nextQ_eq (sym : Option Bool) (fp : FixedPart k State) :
    nextQ tm sym fp = match stepAct tm sym fp with | none => none | some a => a.state := by rfl

/-- Next output summary produced by `stepAct`. -/
noncomputable def nextOut (sym : Option Bool) (fp : FixedPart k State) : OutSt :=
  match stepAct tm sym fp with
  | none => fp.out
  | some a => fp.out.push a.output

theorem nextOut_eq (sym : Option Bool) (fp : FixedPart k State) :
    nextOut tm sym fp =
      match stepAct tm sym fp with | none => fp.out | some a => fp.out.push a.output := by rfl

/-- Input-head movement direction produced by `stepAct`. -/
noncomputable def inDir (sym : Option Bool) (fp : FixedPart k State) : SignType :=
  match stepAct tm sym fp with
  | none => 0
  | some a => a.inputTape

theorem inDir_eq (sym : Option Bool) (fp : FixedPart k State) :
    inDir tm sym fp = match stepAct tm sym fp with | none => 0 | some a => a.inputTape := by rfl

/-- Work-tape `i` head movement direction produced by `stepAct`. -/
noncomputable def workMove (sym : Option Bool) (fp : FixedPart k State) (i : Fin k) :
    SignType :=
  match stepAct tm sym fp with
  | none => 0
  | some a => (a.workTapes i).2

theorem workMove_eq (sym : Option Bool) (fp : FixedPart k State) (i : Fin k) :
    workMove tm sym fp i =
      match stepAct tm sym fp with | none => 0 | some a => (a.workTapes i).2 := by rfl

/-- Updated work-tape `i` symbol written by `stepAct`. -/
noncomputable def workWrite (sym : Option Bool) (fp : FixedPart k State) (i : Fin k)
    (cur : Option Bool) : Option Bool :=
  match stepAct tm sym fp with
  | none => cur
  | some a =>
    match (a.workTapes i).1 with
    | none => cur
    | some s => s

theorem workWrite_eq (sym : Option Bool) (fp : FixedPart k State) (i : Fin k)
    (cur : Option Bool) :
    workWrite tm sym fp i cur =
      match stepAct tm sym fp with
      | none => cur
      | some a => match (a.workTapes i).1 with | none => cur | some s => s := by rfl

/-- Local invariants enforced on every interior tile. -/
def validTile (fp : FixedPart k State) : Prop :=
  (fp.q = none → fp.out = .oneTrue) ∧
  (fp.isZero = true →
    fp.q = some tm.q₀ ∧ fp.out = .empty ∧
    (∀ i, fp.readWork i = none) ∧
    (∀ i, fp.symPos i = none ∧ fp.symNeg i = none) ∧
    (∀ i, fp.headPos i = fp.isRow1 ∧ fp.headNeg i = false)) ∧
  (∀ i, !(fp.headPos i && fp.headNeg i)) ∧
  (∀ i, fp.headPos i = true → fp.symPos i = fp.readWork i) ∧
  (∀ i, fp.headNeg i = true → fp.symNeg i = fp.readWork i)

theorem validTile_iff (fp : FixedPart k State) :
    validTile tm fp ↔
      (fp.q = none → fp.out = .oneTrue) ∧
      (fp.isZero = true →
        fp.q = some tm.q₀ ∧ fp.out = .empty ∧
        (∀ i, fp.readWork i = none) ∧
        (∀ i, fp.symPos i = none ∧ fp.symNeg i = none) ∧
        (∀ i, fp.headPos i = fp.isRow1 ∧ fp.headNeg i = false)) ∧
      (∀ i, !(fp.headPos i && fp.headNeg i)) ∧
      (∀ i, fp.headPos i = true → fp.symPos i = fp.readWork i) ∧
      (∀ i, fp.headNeg i = true → fp.symNeg i = fp.readWork i) := Iff.rfl

/-- Bottom-boundary condition for `V(0, tile)` (row `1`). -/
def validBot (isPosOne : Bool) (fp : FixedPart k State) : Prop :=
  validTile tm fp ∧
  fp.isRow1 = true ∧
  (fp.isZero = true → isPosOne = true) ∧
  fp.carryIn = true ∧
  fp.allZeroBelow = !fp.clkBit ∧
  fp.allOneBelow = fp.clkBit ∧
  (∀ i, fp.seen i = (fp.headPos i || fp.headNeg i)) ∧
  (∀ i, fp.inFromBelowPos i = false ∧ fp.inFromBelowNeg i = false)

theorem validBot_iff (isPosOne : Bool) (fp : FixedPart k State) :
    validBot tm isPosOne fp ↔
      validTile tm fp ∧
      fp.isRow1 = true ∧
      (fp.isZero = true → isPosOne = true) ∧
      fp.carryIn = true ∧
      fp.allZeroBelow = !fp.clkBit ∧
      fp.allOneBelow = fp.clkBit ∧
      (∀ i, fp.seen i = (fp.headPos i || fp.headNeg i)) ∧
      (∀ i, fp.inFromBelowPos i = false ∧ fp.inFromBelowNeg i = false) := Iff.rfl

/-- Interior vertical constraint `V(fp₁, fp₂)` from row `y` to row `y + 1`. -/
def validVert (sym : Option Bool) (fp₁ fp₂ : FixedPart k State) : Prop :=
  validTile tm fp₁ ∧ validTile tm fp₂ ∧
  fp₂.isRow1 = false ∧
  fp₂.q = fp₁.q ∧ fp₂.out = fp₁.out ∧ fp₂.readWork = fp₁.readWork ∧
  fp₂.isZero = fp₁.isZero ∧ fp₂.isMax = fp₁.isMax ∧
  fp₂.carryIn = (fp₁.carryIn && fp₁.clkBit) ∧
  fp₂.allZeroBelow = (fp₁.allZeroBelow && !fp₂.clkBit) ∧
  fp₂.allOneBelow = (fp₁.allOneBelow && fp₂.clkBit) ∧
  (∀ i, !(fp₁.seen i && (fp₂.headPos i || fp₂.headNeg i))) ∧
  (∀ i, fp₂.seen i = (fp₁.seen i || fp₂.headPos i || fp₂.headNeg i)) ∧
  (∀ i, fp₂.inFromBelowPos i = (fp₁.headPos i && decide (workMove tm sym fp₁ i = .pos))) ∧
  (∀ i, fp₂.inFromBelowNeg i = (fp₁.headNeg i && decide (workMove tm sym fp₁ i = .neg))) ∧
  (∀ i, fp₁.inFromAbovePos i = (fp₂.headPos i && decide (workMove tm sym fp₂ i = .neg))) ∧
  (∀ i, fp₁.inFromAboveNeg i = (fp₂.headNeg i && decide (workMove tm sym fp₂ i = .pos)))

theorem validVert_iff (sym : Option Bool) (fp₁ fp₂ : FixedPart k State) :
    validVert tm sym fp₁ fp₂ ↔
      validTile tm fp₁ ∧ validTile tm fp₂ ∧
      fp₂.isRow1 = false ∧
      fp₂.q = fp₁.q ∧ fp₂.out = fp₁.out ∧ fp₂.readWork = fp₁.readWork ∧
      fp₂.isZero = fp₁.isZero ∧ fp₂.isMax = fp₁.isMax ∧
      fp₂.carryIn = (fp₁.carryIn && fp₁.clkBit) ∧
      fp₂.allZeroBelow = (fp₁.allZeroBelow && !fp₂.clkBit) ∧
      fp₂.allOneBelow = (fp₁.allOneBelow && fp₂.clkBit) ∧
      (∀ i, !(fp₁.seen i && (fp₂.headPos i || fp₂.headNeg i))) ∧
      (∀ i, fp₂.seen i = (fp₁.seen i || fp₂.headPos i || fp₂.headNeg i)) ∧
      (∀ i, fp₂.inFromBelowPos i = (fp₁.headPos i && decide (workMove tm sym fp₁ i = .pos))) ∧
      (∀ i, fp₂.inFromBelowNeg i = (fp₁.headNeg i && decide (workMove tm sym fp₁ i = .neg))) ∧
      (∀ i, fp₁.inFromAbovePos i = (fp₂.headPos i && decide (workMove tm sym fp₂ i = .neg))) ∧
      (∀ i, fp₁.inFromAboveNeg i = (fp₂.headNeg i && decide (workMove tm sym fp₂ i = .pos))) :=
  Iff.rfl

/-- Top-boundary condition for `V(tile, 1)` (row `K = 2^n - 2`). -/
def validTop (sym : Option Bool) (fp : FixedPart k State) : Prop :=
  validTile tm fp ∧
  fp.allZeroBelow = fp.isZero ∧
  fp.allOneBelow = fp.isMax ∧
  (∀ i, fp.seen i = true) ∧
  (∀ i, fp.inFromAbovePos i = false ∧ fp.inFromAboveNeg i = false) ∧
  (∀ i, !(fp.headPos i && decide (workMove tm sym fp i = .pos))) ∧
  (∀ i, !(fp.headNeg i && decide (workMove tm sym fp i = .neg)))

theorem validTop_iff (sym : Option Bool) (fp : FixedPart k State) :
    validTop tm sym fp ↔
      validTile tm fp ∧
      fp.allZeroBelow = fp.isZero ∧
      fp.allOneBelow = fp.isMax ∧
      (∀ i, fp.seen i = true) ∧
      (∀ i, fp.inFromAbovePos i = false ∧ fp.inFromAboveNeg i = false) ∧
      (∀ i, !(fp.headPos i && decide (workMove tm sym fp i = .pos))) ∧
      (∀ i, !(fp.headNeg i && decide (workMove tm sym fp i = .neg))) := Iff.rfl

/-- Horizontal transition constraint `H(fp₁, fp₂)` from `(x, y)` to `(x + 1, y)`. -/
def validHoriz (sym : Option Bool) (fp₁ fp₂ : FixedPart k State) : Prop :=
  validTile tm fp₁ ∧ validTile tm fp₂ ∧
  fp₂.isRow1 = fp₁.isRow1 ∧
  fp₂.clkBit = xor fp₁.clkBit fp₁.carryIn ∧
  (if fp₁.isMax = true then
    fp₂.isZero = true
  else
    fp₂.isZero = false ∧
    fp₂.q = nextQ tm sym fp₁ ∧
    fp₂.out = nextOut tm sym fp₁ ∧
    (∀ i, fp₂.symPos i =
      if fp₁.headPos i then workWrite tm sym fp₁ i (fp₁.symPos i) else fp₁.symPos i) ∧
    (∀ i, fp₂.symNeg i =
      if fp₁.headNeg i then workWrite tm sym fp₁ i (fp₁.symNeg i) else fp₁.symNeg i) ∧
    (∀ i, fp₂.headPos i =
      ((fp₁.headPos i && decide (workMove tm sym fp₁ i = .zero)) ||
        fp₁.inFromBelowPos i || fp₁.inFromAbovePos i ||
        (fp₁.isRow1 && fp₁.headNeg i && decide (workMove tm sym fp₁ i = .pos)))) ∧
    (∀ i, fp₂.headNeg i =
      ((fp₁.headNeg i && decide (workMove tm sym fp₁ i = .zero)) ||
        fp₁.inFromBelowNeg i || fp₁.inFromAboveNeg i ||
        (fp₁.isRow1 && fp₁.headPos i && decide (workMove tm sym fp₁ i = .neg)))))

theorem validHoriz_iff (sym : Option Bool) (fp₁ fp₂ : FixedPart k State) :
    validHoriz tm sym fp₁ fp₂ ↔
      validTile tm fp₁ ∧ validTile tm fp₂ ∧
      fp₂.isRow1 = fp₁.isRow1 ∧
      fp₂.clkBit = xor fp₁.clkBit fp₁.carryIn ∧
      (if fp₁.isMax = true then
        fp₂.isZero = true
      else
        fp₂.isZero = false ∧
        fp₂.q = nextQ tm sym fp₁ ∧
        fp₂.out = nextOut tm sym fp₁ ∧
        (∀ i, fp₂.symPos i =
          if fp₁.headPos i then workWrite tm sym fp₁ i (fp₁.symPos i) else fp₁.symPos i) ∧
        (∀ i, fp₂.symNeg i =
          if fp₁.headNeg i then workWrite tm sym fp₁ i (fp₁.symNeg i) else fp₁.symNeg i) ∧
        (∀ i, fp₂.headPos i =
          ((fp₁.headPos i && decide (workMove tm sym fp₁ i = .zero)) ||
            fp₁.inFromBelowPos i || fp₁.inFromAbovePos i ||
            (fp₁.isRow1 && fp₁.headNeg i && decide (workMove tm sym fp₁ i = .pos)))) ∧
        (∀ i, fp₂.headNeg i =
          ((fp₁.headNeg i && decide (workMove tm sym fp₁ i = .zero)) ||
            fp₁.inFromBelowNeg i || fp₁.inFromAboveNeg i ||
            (fp₁.isRow1 && fp₁.headPos i && decide (workMove tm sym fp₁ i = .neg))))) :=
  Iff.rfl

/-- Number of fixed interior tile components. -/
noncomputable def numFixed (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  Fintype.card (FixedPart k State)

section FiniteState

variable [Fintype State]

/-- Encoding of `FixedPart k State` into `{0, …, numFixed k State - 1}`. -/
noncomputable def eFixed : FixedPart k State ≃ Fin (numFixed k State) :=
  Fintype.equivFin (FixedPart k State)

theorem numFixed_pos : 0 < numFixed k State := by
  have : Nonempty (FixedPart k State) :=
    ⟨{ q := none, out := .empty, readWork := fun _ => none, isZero := false, isMax := false,
       isRow1 := false, clkBit := false, carryIn := false, allZeroBelow := false,
       allOneBelow := false, symPos := fun _ => none, symNeg := fun _ => none,
       headPos := fun _ => false, headNeg := fun _ => false, seen := fun _ => false,
       inFromBelowPos := fun _ => false, inFromBelowNeg := fun _ => false,
       inFromAbovePos := fun _ => false, inFromAboveNeg := fun _ => false }⟩
  exact Fintype.card_pos

/-- Tile index of interior pair `(pos, fp)`: `2 + pos * numFixed k State + (eFixed fp).val`. -/
noncomputable def tileIdx (pos : ℕ) (fp : FixedPart k State) : ℕ :=
  2 + pos * numFixed k State + (eFixed fp).val

theorem two_le_tileIdx (pos : ℕ) (fp : FixedPart k State) : 2 ≤ tileIdx pos fp := by
  dsimp only [tileIdx]; omega

theorem tileIdx_lt_numTiles {m : ℕ} (pos : Fin (m + 2)) (fp : FixedPart k State) :
    tileIdx pos.val fp < 2 + (m + 2) * numFixed k State := by
  dsimp only [tileIdx]
  have h1 := pos.isLt
  have h2 : (eFixed fp).val < numFixed k State := (eFixed fp).isLt
  have h3 : (pos.val + 1) * numFixed k State ≤ (m + 2) * numFixed k State :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

theorem tileIdx_injective {p₁ p₂ : ℕ} {f₁ f₂ : FixedPart k State}
    (h : tileIdx p₁ f₁ = tileIdx p₂ f₂) : p₁ = p₂ ∧ f₁ = f₂ := by
  have h1 : p₁ * numFixed k State + (eFixed f₁).val =
      p₂ * numFixed k State + (eFixed f₂).val := by
    unfold tileIdx at h; omega
  have hlt₁ : (eFixed f₁).val < numFixed k State := (eFixed f₁).isLt
  have hlt₂ : (eFixed f₂).val < numFixed k State := (eFixed f₂).isLt
  have hp : p₁ = p₂ := by
    have hd₁ : (p₁ * numFixed k State + (eFixed f₁).val) / numFixed k State = p₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div (numFixed_pos (k := k) (State := State)),
        Nat.div_eq_of_lt hlt₁, Nat.add_zero]
    have hd₂ : (p₂ * numFixed k State + (eFixed f₂).val) / numFixed k State = p₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div (numFixed_pos (k := k) (State := State)),
        Nat.div_eq_of_lt hlt₂, Nat.add_zero]
    rw [← hd₁, h1, hd₂]
  subst hp
  have hf : (eFixed f₁).val = (eFixed f₂).val := by omega
  exact ⟨rfl, eFixed.injective (Fin.ext hf)⟩

/-- Constant finite tables indexed by `(sym : Option Bool, isPosOne : Bool)`. -/
private noncomputable def botTable (isPosOne : Bool) : List ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (numFixed k State))).filter fun i =>
    validBot tm isPosOne (eFixed.symm i)).toList.map Fin.val

private noncomputable def topTable (sym : Option Bool) : List ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (numFixed k State))).filter fun i =>
    validTop tm sym (eFixed.symm i)).toList.map Fin.val

private noncomputable def vertTable (sym : Option Bool) : List (ℕ × ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin (numFixed k State) × Fin (numFixed k State))).filter fun p =>
    validVert tm sym (eFixed.symm p.1) (eFixed.symm p.2)).toList.map fun p => (p.1.val, p.2.val)

private noncomputable def horizTable (sym : Option Bool) : List (ℕ × ℕ × Option SignType) := by
  classical
  exact ((Finset.univ : Finset (Fin (numFixed k State) × Fin (numFixed k State))).filter fun p =>
    validHoriz tm sym (eFixed.symm p.1) (eFixed.symm p.2)).toList.map fun p =>
      let fp₁ := eFixed.symm p.1
      let dir := if fp₁.isMax = true then none else some (inDir tm sym fp₁)
      (p.1.val, p.2.val, dir)

private theorem mem_botTable_iff (isPosOne : Bool) (i : ℕ) :
    i ∈ botTable tm isPosOne ↔
      ∃ h : i < numFixed k State, validBot tm isPosOne (eFixed.symm ⟨i, h⟩) := by
  classical
  simp only [botTable, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    exact ⟨j.isLt, hj.2⟩
  · rintro ⟨hi, hval⟩
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, rfl⟩

private theorem mem_topTable_iff (sym : Option Bool) (i : ℕ) :
    i ∈ topTable tm sym ↔
      ∃ h : i < numFixed k State, validTop tm sym (eFixed.symm ⟨i, h⟩) := by
  classical
  simp only [topTable, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    exact ⟨j.isLt, hj.2⟩
  · rintro ⟨hi, hval⟩
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, rfl⟩

private theorem mem_vertTable_iff (sym : Option Bool) (i₁ i₂ : ℕ) :
    (i₁, i₂) ∈ vertTable tm sym ↔
      ∃ (h₁ : i₁ < numFixed k State) (h₂ : i₂ < numFixed k State),
        validVert tm sym (eFixed.symm ⟨i₁, h₁⟩) (eFixed.symm ⟨i₂, h₂⟩) := by
  classical
  simp only [vertTable, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j₁, j₂⟩, hj, rfl, rfl⟩
    rw [Finset.mem_filter] at hj
    exact ⟨j₁.isLt, j₂.isLt, hj.2⟩
  · rintro ⟨h₁, h₂, hval⟩
    exact ⟨(⟨i₁, h₁⟩, ⟨i₂, h₂⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, rfl, rfl⟩

private theorem mem_horizTable_iff (sym : Option Bool) (i₁ i₂ : ℕ) (d : Option SignType) :
    (i₁, i₂, d) ∈ horizTable tm sym ↔
      ∃ (h₁ : i₁ < numFixed k State) (h₂ : i₂ < numFixed k State),
        validHoriz tm sym (eFixed.symm ⟨i₁, h₁⟩) (eFixed.symm ⟨i₂, h₂⟩) ∧
        d = if (eFixed.symm ⟨i₁, h₁⟩).isMax = true then none
          else some (inDir tm sym (eFixed.symm ⟨i₁, h₁⟩)) := by
  classical
  simp only [horizTable, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j₁, j₂⟩, hj, rfl, rfl, rfl⟩
    rw [Finset.mem_filter] at hj
    exact ⟨j₁.isLt, j₂.isLt, hj.2, rfl⟩
  · rintro ⟨h₁, h₂, hval, rfl⟩
    exact ⟨(⟨i₁, h₁⟩, ⟨i₂, h₂⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, rfl, rfl, rfl⟩

/-- Select a fixed table entry according to `(w, pos)` using only `getD` and comparisons. -/
private def pickBySym {β : Type} (vNone vFalse vTrue : β) (w : List Bool) (pos : ℕ) : β :=
  if pos == 0 then vNone
  else if pos <= w.length then
    if w.getD (pos - 1) false then vTrue else vFalse
  else vNone

private theorem pickBySym_eq {β : Type} (vNone vFalse vTrue : β) (w : List Bool) (pos : ℕ) :
    pickBySym vNone vFalse vTrue w pos =
      match symOf w pos with
      | none => vNone
      | some false => vFalse
      | some true => vTrue := by
  unfold pickBySym symOf
  by_cases h0 : pos = 0
  · simp [h0]
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    by_cases hle : pos ≤ w.length
    · have hlt : pos - 1 < w.length := by omega
      simp only [hle, ↓reduceIte, List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD]
      cases w[pos - 1] <;> rfl
    · have hge : w.length ≤ pos - 1 := by omega
      simp only [hle, ↓reduceIte, List.getElem?_eq_none hge]

/-- Vertical edges contributed by input-head position `pos`. -/
private noncomputable def vertForPos (w : List Bool) (pos : ℕ) : List (ℕ × ℕ) :=
  let P := numFixed k State
  let base := 2 + pos * P
  let bots :=
    if pos == 1 then (botTable tm true).map fun i => (0, base + i)
    else (botTable tm false).map fun i => (0, base + i)
  let tops :=
    pickBySym
      ((topTable tm none).map fun i => (base + i, 1))
      ((topTable tm (some false)).map fun i => (base + i, 1))
      ((topTable tm (some true)).map fun i => (base + i, 1))
      w pos
  let mids :=
    pickBySym
      ((vertTable tm none).map fun p => (base + p.1, base + p.2))
      ((vertTable tm (some false)).map fun p => (base + p.1, base + p.2))
      ((vertTable tm (some true)).map fun p => (base + p.1, base + p.2))
      w pos
  bots ++ (tops ++ mids)

/-- Horizontal edges contributed by input-head position `pos`. -/
private noncomputable def horizForPos (w : List Bool) (pos : ℕ) : List (ℕ × ℕ) :=
  let P := numFixed k State
  let base := 2 + pos * P
  let mkEdge (t : ℕ × ℕ × Option SignType) : ℕ × ℕ :=
    let nextPos :=
      match t.2.2 with
      | none => 1
      | some d => moveNat w.length pos d
    (base + t.1, 2 + nextPos * P + t.2.1)
  pickBySym
    ((horizTable tm none).map mkEdge)
    ((horizTable tm (some false)).map mkEdge)
    ((horizTable tm (some true)).map mkEdge)
    w pos

/-- The exponential-corridor tiling instance produced from input word `w` for TM `tm` and
exponent parameters `(d, C₀)`. -/
noncomputable def buildInstance (d C₀ : ℕ) (w : List Bool) : TilingInstance where
  numTiles := 2 + (w.length + 2) * numFixed k State
  bottomTile := 0
  topTile := 1
  horiz := (0, 0) :: (1, 1) :: (List.range (w.length + 2)).flatMap (horizForPos tm w)
  vert := (List.range (w.length + 2)).flatMap (vertForPos tm w)
  heightExp := w.length ^ d + w.length + C₀

theorem buildInstance_numTiles (d C₀ : ℕ) (w : List Bool) :
    (buildInstance tm d C₀ w).numTiles = 2 + (w.length + 2) * numFixed k State := by rfl

theorem buildInstance_bottomTile (d C₀ : ℕ) (w : List Bool) :
    (buildInstance tm d C₀ w).bottomTile = 0 := by rfl

theorem buildInstance_topTile (d C₀ : ℕ) (w : List Bool) :
    (buildInstance tm d C₀ w).topTile = 1 := by rfl

theorem buildInstance_heightExp (d C₀ : ℕ) (w : List Bool) :
    (buildInstance tm d C₀ w).heightExp = w.length ^ d + w.length + C₀ := by rfl

/-! ### Polynomial-time computability of `buildInstance` -/

private theorem computableInPolyTime_moveNat_const (d : SignType) :
    ComputableInPolyTime (fun p : List Bool × ℕ => moveNat p.1.length p.2 d)
      (encPair encBits encUnary) encUnary := by
  cases d with
  | zero =>
    change ComputableInPolyTime (fun p : List Bool × ℕ => p.2) (encPair encBits encUnary) encUnary
    exact ComputableInPolyTime.snd encBits encUnary
  | neg =>
    change ComputableInPolyTime (fun p : List Bool × ℕ => p.2 - 1)
      (encPair encBits encUnary) encUnary
    polytime
  | pos =>
    change ComputableInPolyTime
      (fun p : List Bool × ℕ => if p.2 < p.1.length + 1 then p.2 + 1 else p.1.length + 1)
      (encPair encBits encUnary) encUnary
    polytime

private theorem computableInPolyTime_pickBySym {β : Type} {encB : β ↪ List Bool}
    {fNone fFalse fTrue : List Bool × ℕ → β}
    (hN : ComputableInPolyTime fNone (encPair encBits encUnary) encB)
    (hF : ComputableInPolyTime fFalse (encPair encBits encUnary) encB)
    (hT : ComputableInPolyTime fTrue (encPair encBits encUnary) encB) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => pickBySym (fNone p) (fFalse p) (fTrue p) p.1 p.2)
      (encPair encBits encUnary) encB := by
  unfold pickBySym
  have hget : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD (p.2 - 1) false)
      (encPair encBits encUnary) encBool := by
    apply ComputableInPolyTime.bitsGetDWithInput
    · exact ComputableInPolyTime.fst encBits encUnary
    · polytime
  have hInner : ComputableInPolyTime
      (fun p : List Bool × ℕ => if p.1.getD (p.2 - 1) false = true then fTrue p else fFalse p)
      (encPair encBits encUnary) encB :=
    ComputableInPolyTime.ite hget hT hF
  have hCondLe : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.2 ≤ p.1.length))
      (encPair encBits encUnary) encBool := by
    polytime
  have hMid : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        if p.2 ≤ p.1.length then
          (if p.1.getD (p.2 - 1) false = true then fTrue p else fFalse p)
        else fNone p)
      (encPair encBits encUnary) encB :=
    ComputableInPolyTime.ite_decide hCondLe hInner hN
  have hCondEq : ComputableInPolyTime (fun p : List Bool × ℕ => (p.2 == 0))
      (encPair encBits encUnary) encBool := by
    polytime
  simpa using ComputableInPolyTime.ite hCondEq hN hMid

private theorem computableInPolyTime_vertForPos :
    ComputableInPolyTime (fun p : List Bool × ℕ => vertForPos tm p.1 p.2)
      (encPair encBits encUnary) (encList (encPair encNat encNat)) := by
  let P := numFixed k State
  have haddNat : ∀ c : ℕ, ComputableInPolyTime (fun p : List Bool × ℕ => 2 + p.2 * P + c)
      (encPair encBits encUnary) encNat := fun c => by
    have hu : ComputableInPolyTime (fun p : List Bool × ℕ => 2 + p.2 * P + c)
        (encPair encBits encUnary) encUnary := by
      polytime
    exact ComputableInPolyTime.unary_to_binary.comp hu
  have hbotMap : ∀ b : Bool,
      ComputableInPolyTime
        (fun p : List Bool × ℕ => (botTable tm b).map fun i => (0, 2 + p.2 * P + i))
        (encPair encBits encUnary) (encList (encPair encNat encNat)) := fun b =>
    ComputableInPolyTime.mapConst (botTable tm b) fun i _ =>
      ComputableInPolyTime.prod (ComputableInPolyTime.const 0) (haddNat i)
  have hbots : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        if p.2 == 1 then (botTable tm true).map fun i => (0, 2 + p.2 * P + i)
        else (botTable tm false).map fun i => (0, 2 + p.2 * P + i))
      (encPair encBits encUnary) (encList (encPair encNat encNat)) := by
    have hcond : ComputableInPolyTime (fun p : List Bool × ℕ => (p.2 == 1))
        (encPair encBits encUnary) encBool := by
      polytime
    exact ComputableInPolyTime.ite hcond (hbotMap true) (hbotMap false)
  have htopMap : ∀ s : Option Bool,
      ComputableInPolyTime
        (fun p : List Bool × ℕ => (topTable tm s).map fun i => (2 + p.2 * P + i, 1))
        (encPair encBits encUnary) (encList (encPair encNat encNat)) := fun s =>
    ComputableInPolyTime.mapConst (topTable tm s) fun i _ =>
      ComputableInPolyTime.prod (haddNat i) (ComputableInPolyTime.const 1)
  have htops := computableInPolyTime_pickBySym (htopMap none) (htopMap (some false))
    (htopMap (some true))
  have hmidMap : ∀ s : Option Bool,
      ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          (vertTable tm s).map fun q => (2 + p.2 * P + q.1, 2 + p.2 * P + q.2))
        (encPair encBits encUnary) (encList (encPair encNat encNat)) := fun s =>
    ComputableInPolyTime.mapConst (vertTable tm s) fun q _ =>
      ComputableInPolyTime.prod (haddNat q.1) (haddNat q.2)
  have hmids := computableInPolyTime_pickBySym (hmidMap none) (hmidMap (some false))
    (hmidMap (some true))
  have htail := ComputableInPolyTime.listAppend' (encA := encPair encNat encNat) htops hmids
  simpa [vertForPos, P] using
    ComputableInPolyTime.listAppend' (encA := encPair encNat encNat) hbots htail

private theorem computableInPolyTime_horizForPos :
    ComputableInPolyTime (fun p : List Bool × ℕ => horizForPos tm p.1 p.2)
      (encPair encBits encUnary) (encList (encPair encNat encNat)) := by
  let P := numFixed k State
  have haddNat : ∀ c : ℕ, ComputableInPolyTime (fun p : List Bool × ℕ => 2 + p.2 * P + c)
      (encPair encBits encUnary) encNat := fun c => by
    have hu : ComputableInPolyTime (fun p : List Bool × ℕ => 2 + p.2 * P + c)
        (encPair encBits encUnary) encUnary := by
      polytime
    exact ComputableInPolyTime.unary_to_binary.comp hu
  have hEdge : ∀ t : ℕ × ℕ × Option SignType,
      ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          let nextPos := match t.2.2 with | none => 1 | some d => moveNat p.1.length p.2 d
          (2 + p.2 * P + t.1, 2 + nextPos * P + t.2.1))
        (encPair encBits encUnary) (encPair encNat encNat) := fun t => by
    have hnp : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          match t.2.2 with | none => 1 | some d => moveNat p.1.length p.2 d)
        (encPair encBits encUnary) encUnary := by
      cases hd : t.2.2 with
      | none => exact ComputableInPolyTime.const 1
      | some d => exact computableInPolyTime_moveNat_const d
    have hrhsU : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          2 + (match t.2.2 with | none => 1 | some d => moveNat p.1.length p.2 d) * P + t.2.1)
        (encPair encBits encUnary) encUnary := by
      polytime
    exact ComputableInPolyTime.prod (haddNat t.1)
      (ComputableInPolyTime.unary_to_binary.comp hrhsU)
  have hMap : ∀ s : Option Bool,
      ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          (horizTable tm s).map fun t =>
            let nextPos := match t.2.2 with | none => 1 | some d => moveNat p.1.length p.2 d
            (2 + p.2 * P + t.1, 2 + nextPos * P + t.2.1))
        (encPair encBits encUnary) (encList (encPair encNat encNat)) := fun s =>
    ComputableInPolyTime.mapConst (horizTable tm s) fun t _ => hEdge t
  simpa [horizForPos, P] using
    computableInPolyTime_pickBySym (hMap none) (hMap (some false)) (hMap (some true))

theorem computableInPolyTime_buildInstance (d C₀ : ℕ) :
    ComputableInPolyTime (buildInstance tm d C₀) encBits encTiling := by
  have hrange : ComputableInPolyTime (fun w : List Bool => List.range (w.length + 2))
      encBits (encList encUnary) := by
    polytime
  have hnum : ComputableInPolyTime
      (fun w : List Bool => 2 + (w.length + 2) * numFixed k State)
      encBits encUnary := by
    polytime
  have hbot : ComputableInPolyTime (fun _ : List Bool => (0 : ℕ)) encBits encNat :=
    ComputableInPolyTime.const 0
  have htop : ComputableInPolyTime (fun _ : List Bool => (1 : ℕ)) encBits encNat :=
    ComputableInPolyTime.const 1
  have hhoriz : ComputableInPolyTime
      (fun w : List Bool =>
        (0, 0) :: (1, 1) :: (List.range (w.length + 2)).flatMap (horizForPos tm w))
      encBits (encList (encPair encNat encNat)) := by
    have hfm := ComputableInPolyTime.flatMapWithInput hrange (computableInPolyTime_horizForPos tm)
    have h1 := ComputableInPolyTime.cons' (encA := encPair encNat encNat)
      (ComputableInPolyTime.const (1, 1)) hfm
    exact ComputableInPolyTime.cons' (encA := encPair encNat encNat)
      (ComputableInPolyTime.const (0, 0)) h1
  have hvert : ComputableInPolyTime
      (fun w : List Bool => (List.range (w.length + 2)).flatMap (vertForPos tm w))
      encBits (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hrange (computableInPolyTime_vertForPos tm)
  have hexp : ComputableInPolyTime (fun w : List Bool => w.length ^ d + w.length + C₀)
      encBits encUnary := by
    polytime
  exact encTiling_mk_polyTime hnum hbot htop hhoriz hvert hexp

/-! ### Characterization of `horiz` and `vert` membership -/

theorem mem_vert_iff (d C₀ : ℕ) (w : List Bool) (a b : ℕ) :
    (a, b) ∈ (buildInstance tm d C₀ w).vert ↔
      (a = 0 ∧ ∃ (pos : Fin (w.length + 2)) (fp : FixedPart k State),
        b = tileIdx pos.val fp ∧ validBot tm (decide (pos.val = 1)) fp) ∨
      (b = 1 ∧ ∃ (pos : Fin (w.length + 2)) (fp : FixedPart k State),
        a = tileIdx pos.val fp ∧ validTop tm (symOf w pos.val) fp) ∨
      (∃ (pos : Fin (w.length + 2)) (fp₁ fp₂ : FixedPart k State),
        a = tileIdx pos.val fp₁ ∧ b = tileIdx pos.val fp₂ ∧
        validVert tm (symOf w pos.val) fp₁ fp₂) := by
  let P := numFixed k State
  simp only [buildInstance, List.mem_flatMap, List.mem_range, vertForPos, List.mem_append]
  constructor
  · rintro ⟨pos, hpos, hcase⟩
    have hpos' : pos < w.length + 2 := hpos
    rcases hcase with hbot | htop | hmid
    · left
      by_cases h1 : pos = 1
      · simp only [beq_iff_eq, h1, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hbot
        obtain ⟨i, hi, ha, hb⟩ := hbot
        obtain ⟨hi_lt, hval⟩ := (mem_botTable_iff tm true i).mp hi
        refine ⟨ha.symm, ⟨1, by omega⟩, eFixed.symm ⟨i, hi_lt⟩, ?_, by simpa using hval⟩
        simpa [tileIdx, h1] using hb.symm
      · simp only [beq_iff_eq, h1, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hbot
        obtain ⟨i, hi, ha, hb⟩ := hbot
        obtain ⟨hi_lt, hval⟩ := (mem_botTable_iff tm false i).mp hi
        refine ⟨ha.symm, ⟨pos, hpos'⟩, eFixed.symm ⟨i, hi_lt⟩, ?_, by simpa [h1] using hval⟩
        simpa [tileIdx] using hb.symm
    · right; left
      rw [pickBySym_eq] at htop
      have hmem : ∃ i ∈ topTable tm (symOf w pos), (2 + pos * P + i, 1) = (a, b) := by
        cases hsym : symOf w pos with
        | none => simpa [hsym, P] using htop
        | some bv => cases bv <;> simpa [hsym, P] using htop
      obtain ⟨i, hi, hab⟩ := hmem
      simp only [Prod.mk.injEq] at hab
      obtain ⟨hi_lt, hval⟩ := (mem_topTable_iff tm (symOf w pos) i).mp hi
      exact ⟨hab.2.symm, ⟨pos, hpos'⟩, eFixed.symm ⟨i, hi_lt⟩,
        by simpa [tileIdx, P] using hab.1.symm, hval⟩
    · right; right
      rw [pickBySym_eq] at hmid
      have hmem : ∃ p ∈ vertTable tm (symOf w pos),
          (2 + pos * P + p.1, 2 + pos * P + p.2) = (a, b) := by
        cases hsym : symOf w pos with
        | none => simpa [hsym, P] using hmid
        | some bv => cases bv <;> simpa [hsym, P] using hmid
      obtain ⟨⟨i₁, i₂⟩, hi, hab⟩ := hmem
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2, hval⟩ := (mem_vertTable_iff tm (symOf w pos) i₁ i₂).mp hi
      exact ⟨⟨pos, hpos'⟩, eFixed.symm ⟨i₁, h1⟩, eFixed.symm ⟨i₂, h2⟩,
        by simpa [tileIdx, P] using hab.1.symm, by simpa [tileIdx, P] using hab.2.symm, hval⟩
  · rintro (⟨rfl, pos, fp, rfl, hbot⟩ | ⟨rfl, pos, fp, rfl, htop⟩ |
        ⟨pos, fp₁, fp₂, rfl, rfl, hv⟩)
    · refine ⟨pos.val, pos.isLt, Or.inl ?_⟩
      by_cases h1 : pos.val = 1
      · simp only [beq_iff_eq, h1, ↓reduceIte, List.mem_map, Prod.mk.injEq]
        refine ⟨(eFixed fp).val, (mem_botTable_iff tm true _).mpr ⟨(eFixed fp).isLt, ?_⟩,
          trivial, by simp [tileIdx]⟩
        simpa [h1] using hbot
      · simp only [beq_iff_eq, h1, ↓reduceIte, List.mem_map, Prod.mk.injEq]
        refine ⟨(eFixed fp).val, (mem_botTable_iff tm false _).mpr ⟨(eFixed fp).isLt, ?_⟩,
          trivial, by simp [tileIdx]⟩
        simpa [h1] using hbot
    · refine ⟨pos.val, pos.isLt, Or.inr (Or.inl ?_)⟩
      rw [pickBySym_eq]
      have hmem : (eFixed fp).val ∈ topTable tm (symOf w pos.val) :=
        (mem_topTable_iff tm (symOf w pos.val) _).mpr ⟨(eFixed fp).isLt, by simpa using htop⟩
      cases hsym : symOf w pos.val with
      | none =>
        rw [hsym] at hmem
        exact List.mem_map.mpr ⟨_, hmem, by simp [tileIdx]⟩
      | some bv =>
        rw [hsym] at hmem
        cases bv <;> exact List.mem_map.mpr ⟨_, hmem, by simp [tileIdx]⟩
    · refine ⟨pos.val, pos.isLt, Or.inr (Or.inr ?_)⟩
      rw [pickBySym_eq]
      have hmem : ((eFixed fp₁).val, (eFixed fp₂).val) ∈ vertTable tm (symOf w pos.val) :=
        (mem_vertTable_iff tm (symOf w pos.val) _ _).mpr
          ⟨(eFixed fp₁).isLt, (eFixed fp₂).isLt, by simpa using hv⟩
      cases hsym : symOf w pos.val with
      | none =>
        rw [hsym] at hmem
        exact List.mem_map.mpr ⟨_, hmem, by simp [tileIdx]⟩
      | some bv =>
        rw [hsym] at hmem
        cases bv <;> exact List.mem_map.mpr ⟨_, hmem, by simp [tileIdx]⟩

theorem mem_horiz_iff (d C₀ : ℕ) (w : List Bool) (a b : ℕ) :
    (a, b) ∈ (buildInstance tm d C₀ w).horiz ↔
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
      (∃ (pos : Fin (w.length + 2)) (fp₁ fp₂ : FixedPart k State),
        a = tileIdx pos.val fp₁ ∧
        b = tileIdx
          (if fp₁.isMax = true then 1 else (moveInputPos pos (inDir tm (symOf w pos.val) fp₁)).val)
          fp₂ ∧
        validHoriz tm (symOf w pos.val) fp₁ fp₂) := by
  let P := numFixed k State
  simp only [buildInstance, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_range,
    horizForPos]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨pos, hpos, hmem⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · right; right
      rw [pickBySym_eq] at hmem
      have hex : ∃ t ∈ horizTable tm (symOf w pos),
          (2 + pos * P + t.1,
            2 + (match t.2.2 with | none => 1 | some dir => moveNat w.length pos dir) *
              P + t.2.1) = (a, b) := by
        cases hsym : symOf w pos with
        | none => simpa [hsym, P] using hmem
        | some bv => cases bv <;> simpa [hsym, P] using hmem
      obtain ⟨⟨i₁, i₂, dir⟩, ht, hab⟩ := hex
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2, hval, hdir⟩ := (mem_horizTable_iff tm (symOf w pos) i₁ i₂ dir).mp ht
      let pFin : Fin (w.length + 2) := ⟨pos, hpos⟩
      refine ⟨pFin, eFixed.symm ⟨i₁, h1⟩, eFixed.symm ⟨i₂, h2⟩,
        by simpa [tileIdx, P] using hab.1.symm, ?_, hval⟩
      rw [← hab.2]
      dsimp only [tileIdx, P]
      simp only [Equiv.apply_symm_apply, hdir]
      by_cases hmax : (eFixed.symm ⟨i₁, h1⟩).isMax = true
      · simp [hmax]
      · simp only [hmax, Bool.false_eq_true, ↓reduceIte]
        have hmv := moveNat_eq_moveInputPos pFin (inDir tm (symOf w pos) (eFixed.symm ⟨i₁, h1⟩))
        dsimp only [pFin] at hmv ⊢
        rw [hmv]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨pos, fp₁, fp₂, rfl, rfl, hv⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · right; right
      refine ⟨pos.val, pos.isLt, ?_⟩
      rw [pickBySym_eq]
      have hgoal : ∀ s : Option Bool, validHoriz tm s fp₁ fp₂ →
          (tileIdx pos.val fp₁,
            tileIdx (if fp₁.isMax = true then 1 else (moveInputPos pos (inDir tm s fp₁)).val) fp₂) ∈
          (horizTable tm s).map fun t =>
            (2 + pos.val * P + t.1,
              2 + (match t.2.2 with | none => 1 | some d => moveNat w.length pos.val d) * P +
                t.2.1) := by
        intro s hvs
        let dir : Option SignType :=
          if fp₁.isMax = true then none else some (inDir tm s fp₁)
        have hmem : ((eFixed fp₁).val, (eFixed fp₂).val, dir) ∈ horizTable tm s :=
          (mem_horizTable_iff tm s _ _ _).mpr
            ⟨(eFixed fp₁).isLt, (eFixed fp₂).isLt, by simpa using hvs, by simp [dir]⟩
        refine List.mem_map.mpr ⟨((eFixed fp₁).val, (eFixed fp₂).val, dir), hmem, ?_⟩
        apply Prod.ext
        · rfl
        · dsimp only [tileIdx, P, dir]
          by_cases hmax : fp₁.isMax = true
          · simp [hmax]
          · simp only [hmax, Bool.false_eq_true, ↓reduceIte]
            rw [moveNat_eq_moveInputPos pos]
      cases hsym : symOf w pos.val with
      | none => exact hgoal none (hsym ▸ hv)
      | some bv => cases bv <;> exact hgoal _ (hsym ▸ hv)

end FiniteState

end FixedTM

/-! ### Binary clock arithmetic helpers -/

theorem testBit_eq_mod_div (clk r : ℕ) :
    clk.testBit r = decide ((clk / 2 ^ r) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (clk / 2 ^ r) with h | h <;> simp [h]

theorem mod_two_pow_succ (clk r : ℕ) :
    clk % 2 ^ (r + 1) = clk % 2 ^ r + 2 ^ r * ((clk / 2 ^ r) % 2) := by
  have h1 : clk = 2 ^ r * (clk / 2 ^ r) + clk % 2 ^ r := (Nat.div_add_mod clk (2 ^ r)).symm
  have h2 : clk / 2 ^ r = 2 * ((clk / 2 ^ r) / 2) + (clk / 2 ^ r) % 2 :=
    (Nat.div_add_mod _ 2).symm
  have h3 : clk = 2 ^ (r + 1) * ((clk / 2 ^ r) / 2) +
      (clk % 2 ^ r + 2 ^ r * ((clk / 2 ^ r) % 2)) := by
    calc clk = 2 ^ r * (2 * ((clk / 2 ^ r) / 2) + (clk / 2 ^ r) % 2) + clk % 2 ^ r := by
          conv_lhs => rw [h1, h2]
      _ = 2 ^ r * 2 * ((clk / 2 ^ r) / 2) + (clk % 2 ^ r + 2 ^ r * ((clk / 2 ^ r) % 2)) := by
          ring
      _ = 2 ^ (r + 1) * ((clk / 2 ^ r) / 2) +
          (clk % 2 ^ r + 2 ^ r * ((clk / 2 ^ r) % 2)) := by
          rw [Nat.pow_succ]
  have hlt : clk % 2 ^ r + 2 ^ r * ((clk / 2 ^ r) % 2) < 2 ^ (r + 1) := by
    have hpos := Nat.two_pow_pos r
    have hlt1 := Nat.mod_lt clk hpos
    have hlt2 := Nat.mod_lt (clk / 2 ^ r) (by omega : 0 < 2)
    rw [Nat.pow_succ]
    have : (clk / 2 ^ r) % 2 ≤ 1 := by omega
    nlinarith
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem testBit_add_one (clk r : ℕ) :
    (clk + 1).testBit r = xor (clk.testBit r) (decide (clk % 2 ^ r = 2 ^ r - 1)) := by
  rw [testBit_eq_mod_div, testBit_eq_mod_div]
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hdm : clk = 2 ^ r * (clk / 2 ^ r) + clk % 2 ^ r := (Nat.div_add_mod clk (2 ^ r)).symm
  have hlt : clk % 2 ^ r < 2 ^ r := Nat.mod_lt clk hpos
  by_cases hcarry : clk % 2 ^ r = 2 ^ r - 1
  · have hdiv : (clk + 1) / 2 ^ r = clk / 2 ^ r + 1 := by
      have heq : clk + 1 = 2 ^ r * (clk / 2 ^ r + 1) := by
        calc clk + 1 = 2 ^ r * (clk / 2 ^ r) + (2 ^ r - 1) + 1 := by rw [← hcarry, ← hdm]
          _ = 2 ^ r * (clk / 2 ^ r) + 2 ^ r := by omega
          _ = 2 ^ r * (clk / 2 ^ r + 1) := by ring
      rw [heq, Nat.mul_div_cancel_left _ hpos]
    simp only [hcarry, decide_true, Bool.xor_true, hdiv]
    rcases Nat.mod_two_eq_zero_or_one (clk / 2 ^ r) with h | h <;> simp [Nat.add_mod, h]
  · have hdiv : (clk + 1) / 2 ^ r = clk / 2 ^ r := by
      have hlt' : clk % 2 ^ r + 1 < 2 ^ r := by omega
      have heq : clk + 1 = 2 ^ r * (clk / 2 ^ r) + (clk % 2 ^ r + 1) := by omega
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt', Nat.add_zero]
    simp only [hcarry, decide_false, Bool.xor_false, hdiv]

/-- Prefix binary decoding of the lowest `m` bits of `bits : Fin K → Bool`. -/
def prefixClock (K : ℕ) (bits : Fin K → Bool) (m : ℕ) : ℕ :=
  (List.range m).foldl (fun acc r => acc + if h : r < K then (bits ⟨r, h⟩).toNat * 2 ^ r else 0) 0

theorem prefixClock_zero (K : ℕ) (bits : Fin K → Bool) : prefixClock K bits 0 = 0 := by rfl

theorem prefixClock_succ (K : ℕ) (bits : Fin K → Bool) {m : ℕ} (hm : m < K) :
    prefixClock K bits (m + 1) = prefixClock K bits m + (bits ⟨m, hm⟩).toNat * 2 ^ m := by
  simp [prefixClock, List.range_succ, hm]

theorem prefixClock_lt (K : ℕ) (bits : Fin K → Bool) :
    ∀ m, m ≤ K → prefixClock K bits m < 2 ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [prefixClock]
  | succ m ih =>
    intro hm
    rw [prefixClock_succ K bits (by omega)]
    have hprev := ih (by omega)
    have hlt : m < K := by omega
    have hb : (bits ⟨m, hlt⟩).toNat ≤ 1 := by cases bits ⟨m, hlt⟩ <;> decide
    have hpos := Nat.two_pow_pos m
    rw [Nat.pow_succ]
    nlinarith

theorem prefixClock_step (K : ℕ) (b₁ b₂ : Fin K → Bool)
    (hstep : ∀ r : Fin K, b₂ r = xor (b₁ r) (decide (prefixClock K b₁ r.val = 2 ^ r.val - 1))) :
    ∀ m, m ≤ K →
      prefixClock K b₂ m =
        if prefixClock K b₁ m = 2 ^ m - 1 then 0 else prefixClock K b₁ m + 1 := by
  intro m
  induction m with
  | zero => intro _; simp [prefixClock]
  | succ m ih =>
    intro hm
    rw [prefixClock_succ K b₂ (by omega), prefixClock_succ K b₁ (by omega), ih (by omega),
      hstep ⟨m, by omega⟩]
    have hprev_lt := prefixClock_lt K b₁ m (by omega)
    have hpos := Nat.two_pow_pos m
    have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hc : prefixClock K b₁ m = 2 ^ m - 1
    · simp only [hc, ↓reduceIte, decide_true, Bool.xor_true]
      cases hb : b₁ ⟨m, by omega⟩
      · simp only [Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.zero_mul, Nat.add_zero,
          Nat.zero_add, Nat.one_mul]
        have hne : 2 ^ m - 1 ≠ 2 ^ (m + 1) - 1 := by omega
        simp [hne]; omega
      · simp only [Bool.not_true, Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.add_zero,
          Nat.one_mul]
        have heq : 2 ^ m - 1 + 2 ^ m = 2 ^ (m + 1) - 1 := by omega
        simp [heq]
    · simp only [hc, ↓reduceIte, decide_false, Bool.xor_false]
      have hne : prefixClock K b₁ m + (b₁ ⟨m, by omega⟩).toNat * 2 ^ m ≠ 2 ^ (m + 1) - 1 := by
        cases hb : b₁ ⟨m, by omega⟩ <;> simp <;> omega
      simp [hne]; omega

end TilingHardness

end Papers.arxiv_0912_3429
