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

public import Papers.arxiv_0912_3429.ClosureTable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Compiler
import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO

/-!
# Exponential-Space Nondeterministic Query Machine for `ABB` Satisfiability

This module constructs the loop-free `Turing.NondeterministicQueryMachine` deciding `ABBSat`
over finite shading runs and periodic shading lassos (Section 4 of Montanari, Puppis, Sala, and
Sciavicco, `arXiv:0912.3429`), and certifies:

* linear work-space bounds for all machine callbacks (`query`, `next`, `halted`, `accept`),
* `2 ^ (9 * |encFormula φ|)` work space for computing the initial machine state `startState φ`,
* a uniform `O(2 ^ (9 * |encFormula φ|))` size invariant across every reachable state.

## Main definitions

* `Papers.arxiv_0912_3429.MState`: abstract state of the shading-run verifier.
* `Papers.arxiv_0912_3429.encMState`: canonical binary encoding of `MState`.
* `Papers.arxiv_0912_3429.abbMachine`: nondeterministic query machine for `ABBSat`.
* `Papers.arxiv_0912_3429.startState`: initial state built from `compileClosure φ`.
* `Papers.arxiv_0912_3429.checkAtomAt`, `checkNoReqBAt`, `checkTerminalAt`, `checkPairAt`:
  bit-level local atom and transition predicates.

## Main results

* `Papers.arxiv_0912_3429.abbMachine_query_inSpace`, `abbMachine_next_inSpace`,
  `abbMachine_halted_inSpace`, `abbMachine_accept_inSpace`: linear-space callback certificates.
* `Papers.arxiv_0912_3429.startState_inSpace`: `O(2 ^ (9 * n))` space for initialization.
* `Papers.arxiv_0912_3429.abbMachine_size_bound`: uniform `O(2 ^ (9 * n))` bound on every
  reachable encoded state.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing Turing.MultiTapeTM Turing.NondeterministicQueryMachine

/-! ### Machine state structures and encodings -/

/-- Control counters of `abbMachine`. Phases `0..13` are active; `14` rejects; `15` accepts. -/
@[ext]
structure MCtrl where
  /-- Current control phase (`0..15`). -/
  phase : ℕ
  /-- Outer atom scan index in `[0, numAtoms]`. -/
  curAtom : ℕ
  /-- Guessed corner (or initial) atom code in `[0, numAtoms)`. -/
  fNew : ℕ
  /-- Guessed aligned successor atom code in `[0, numAtoms)`. -/
  fNext : ℕ
  /-- Current closure formula index in `[0, table.numCl]` for lasso fulfillment. -/
  clIdx : ℕ
  /-- Inner bit-guess or verification counter. -/
  idx : ℕ
  deriving DecidableEq

/-- Boolean mode and progress flags of `abbMachine`. -/
@[ext]
structure MFlags where
  /-- `false` for finite shading run mode, `true` for infinite shading lasso mode. -/
  mode : Bool
  /-- Whether lasso mode has saved `S0` and entered the periodic loop. -/
  inLoop : Bool
  /-- Whether at least one row transition occurred after entering the loop. -/
  tookLoopStep : Bool
  /-- Whether `φ.normNeg` has been featured by some atom added to a shading. -/
  seenPhi : Bool
  deriving DecidableEq

/-- Bitvector buffers of length `numAtoms` storing row shadings and fulfillment trackers. -/
@[ext]
structure MBufs where
  /-- Current row shading bitvector (0/1 entries). -/
  S : List ℕ
  /-- Saved loop-start shading bitvector (0/1 entries). -/
  S0 : List ℕ
  /-- Next row shading bitvector being constructed (0/1 entries). -/
  Snext : List ℕ
  /-- Current awaiting-observation bitvector for `clIdx` (0/1 entries). -/
  U : List ℕ
  /-- Next awaiting-observation bitvector for `clIdx` (0/1 entries). -/
  Unext : List ℕ
  deriving DecidableEq

/-- Full abstract state of the exponential-space nondeterministic query machine for `ABBSat`. -/
@[ext]
structure MState where
  /-- Precompiled closure table of the input formula. -/
  table : ClosureTable
  /-- Total atom code space `2 ^ table.m`. -/
  numAtoms : ℕ
  /-- Control counters. -/
  ctrl : MCtrl
  /-- Mode and progress flags. -/
  flags : MFlags
  /-- Bitvector buffers of length `numAtoms`. -/
  bufs : MBufs
  deriving DecidableEq

/-- Canonical binary encoding of `MCtrl`. -/
enc_structure encMCtrl : MCtrl where
  phase : encNat,
  curAtom : encNat,
  fNew : encNat,
  fNext : encNat,
  clIdx : encNat,
  idx : encNat

/-- Canonical binary encoding of `MFlags`. -/
enc_structure encMFlags : MFlags where
  mode : encBool,
  inLoop : encBool,
  tookLoopStep : encBool,
  seenPhi : encBool

/-- Canonical binary encoding of `MBufs`. -/
enc_structure encMBufs : MBufs where
  S : (encList encNat),
  S0 : (encList encNat),
  Snext : (encList encNat),
  U : (encList encNat),
  Unext : (encList encNat)

/-- Canonical binary encoding of `MState`. -/
enc_structure encMState : MState where
  table : encClosureTable,
  numAtoms : encNat,
  ctrl : encMCtrl,
  flags : encMFlags,
  bufs : encMBufs

/-! ### Bit-level local verification predicates -/

/-- Check disjunction consistency at index `j < T.m` for integer code `code`. -/
@[expose]
def checkAtomAt (T : ClosureTable) (code j : ℕ) : Bool :=
  let l := T.orLeft.getD j 0
  if l < 2 * T.m then
    decide (T.bitAt code j = (T.evalSigned code l || T.evalSigned code (T.orRight.getD j 0)))
  else true

/-- Check that closure formula `c` is not a `B`-request of `code`. -/
@[expose]
def checkNoReqBAt (T : ClosureTable) (code c : ℕ) : Bool :=
  !T.bitAt code (T.reqB.getD c 0)

/-- Check that closure formula `c` is neither an `A`- nor a `B̄`-request of `code`. -/
@[expose]
def checkTerminalAt (T : ClosureTable) (code c : ℕ) : Bool :=
  !T.bitAt code (T.reqA.getD c 0) && !T.bitAt code (T.reqBBar.getD c 0)

/-- Check the exact `ShadingStep` local conditions at closure index `c` for `(f, g, fNew)`. -/
@[expose]
def checkPairAt (T : ClosureTable) (f g fNew c : ℕ) : Bool :=
  let obsG := T.evalSigned g (T.obsSigned.getD c 0)
  let obsF := T.evalSigned f (T.obsSigned.getD c 0)
  let obsN := T.evalSigned fNew (T.obsSigned.getD c 0)
  let rAF := T.bitAt f (T.reqA.getD c 0)
  let rBF := T.bitAt f (T.reqB.getD c 0)
  let rBBF := T.bitAt f (T.reqBBar.getD c 0)
  let rBG := T.bitAt g (T.reqB.getD c 0)
  let rBBG := T.bitAt g (T.reqBBar.getD c 0)
  let rBN := T.bitAt fNew (T.reqB.getD c 0)
  let rBBN := T.bitAt fNew (T.reqBBar.getD c 0)
  decide (rBBF = (obsG || rBBG)) &&
    decide (rBG = (obsF || rBF)) &&
    decide (rAF = (obsN || rBN || rBBN))

/-! ### Phase transition functions (`0..13`, `14` reject, `15` accept) -/

/-- Transition to the halted rejecting state (`phase = 14`). -/
@[expose]
def rejectState (s : MState) : MState :=
  { s with ctrl := { s.ctrl with phase := 14 } }

/-- Transition to the halted accepting state (`phase = 15`). -/
@[expose]
def acceptState (s : MState) : MState :=
  { s with ctrl := { s.ctrl with phase := 15 } }

/-- Phase 0 (`CHOOSE_MODE`): choose finite run (`false`) or lasso (`true`). -/
@[expose]
def stepPhase0 (s : MState) (choice : Bool) : MState :=
  { s with
    flags := { s.flags with mode := choice }
    ctrl := { s.ctrl with phase := 1, fNew := 0, idx := 0 } }

/-- Phase 1 (`GUESS_INIT`): guess `m` bits of `initAtom` into `fNew`. -/
@[expose]
def stepPhase1 (s : MState) (choice : Bool) : MState :=
  if s.ctrl.idx < s.table.m then
    let add := if choice then s.table.pow2.getD s.ctrl.idx 1 else 0
    { s with ctrl := { s.ctrl with fNew := s.ctrl.fNew + add, idx := s.ctrl.idx + 1 } }
  else
    { s with ctrl := { s.ctrl with phase := 2, idx := 0 } }

/-- Phase 2 (`CHECK_INIT`): verify `isAtomCode fNew` and `fNew.req .B = ∅`, then set `S`. -/
@[expose]
def stepPhase2 (s : MState) : MState :=
  if s.ctrl.idx < s.table.m then
    if checkAtomAt s.table s.ctrl.fNew s.ctrl.idx then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } }
    else rejectState s
  else if s.ctrl.idx < s.table.m + s.table.numCl then
    if checkNoReqBAt s.table s.ctrl.fNew (s.ctrl.idx - s.table.m) then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } }
    else rejectState s
  else
    { s with
      bufs := { s.bufs with S := s.bufs.S.set s.ctrl.fNew 1 }
      flags := { s.flags with seenPhi := s.table.evalSigned s.ctrl.fNew s.table.phiSigned }
      ctrl := { s.ctrl with phase := 3, idx := 0 } }

/-- Phase 3 (`ROW_DECIDE`): branch between terminating / entering loop / advancing one row. -/
@[expose]
def stepPhase3 (s : MState) (choice : Bool) : MState :=
  if !s.flags.mode then
    if choice then
      if s.flags.seenPhi then
        { s with ctrl := { s.ctrl with phase := 10, curAtom := 0, idx := 0 } }
      else rejectState s
    else
      { s with ctrl := { s.ctrl with phase := 4, fNew := 0, idx := 0 } }
  else if !s.flags.inLoop then
    if choice then
      { s with
        flags := { s.flags with inLoop := true, tookLoopStep := false }
        bufs := { s.bufs with S0 := s.bufs.S }
        ctrl := { s.ctrl with phase := 11, clIdx := 0, curAtom := 0 } }
    else
      { s with ctrl := { s.ctrl with phase := 4, fNew := 0, idx := 0 } }
  else if choice then
    if s.flags.seenPhi && s.flags.tookLoopStep && decide (s.ctrl.clIdx = s.table.numCl) then
      { s with ctrl := { s.ctrl with phase := 12, curAtom := 0 } }
    else rejectState s
  else
    { s with ctrl := { s.ctrl with phase := 4, fNew := 0, idx := 0 } }

/-- Phase 4 (`GUESS_FNEW`): guess `m` bits of the corner atom `fNew`. -/
@[expose]
def stepPhase4 (s : MState) (choice : Bool) : MState :=
  if s.ctrl.idx < s.table.m then
    let add := if choice then s.table.pow2.getD s.ctrl.idx 1 else 0
    { s with ctrl := { s.ctrl with fNew := s.ctrl.fNew + add, idx := s.ctrl.idx + 1 } }
  else
    { s with ctrl := { s.ctrl with phase := 5, idx := 0 } }

/-- Phase 5 (`CHECK_FNEW`): verify `isAtomCode fNew` and `fNew.req .B = ∅`. -/
@[expose]
def stepPhase5 (s : MState) : MState :=
  if s.ctrl.idx < s.table.m then
    if checkAtomAt s.table s.ctrl.fNew s.ctrl.idx then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } }
    else rejectState s
  else if s.ctrl.idx < s.table.m + s.table.numCl then
    if checkNoReqBAt s.table s.ctrl.fNew (s.ctrl.idx - s.table.m) then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } }
    else rejectState s
  else
    { s with ctrl := { s.ctrl with phase := 6, curAtom := 0, idx := 0 } }

/-- Phase 6 (`CLEAR_NEXT`): zero `Snext` and `Unext`, then insert `fNew` into `Snext`. -/
@[expose]
def stepPhase6 (s : MState) : MState :=
  if s.ctrl.curAtom < s.numAtoms then
    { s with
      bufs :=
        { s.bufs with
          Snext := s.bufs.Snext.set s.ctrl.curAtom 0
          Unext := s.bufs.Unext.set s.ctrl.curAtom 0 }
      ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } }
  else
    { s with
      bufs := { s.bufs with Snext := s.bufs.Snext.set s.ctrl.fNew 1 }
      flags :=
        { s.flags with
          seenPhi := s.flags.seenPhi || s.table.evalSigned s.ctrl.fNew s.table.phiSigned }
      ctrl := { s.ctrl with phase := 7, curAtom := 0 } }

/-- Phase 7 (`SCAN_S`): iterate over `curAtom ∈ S` to guess aligned successors, then commit row. -/
@[expose]
def stepPhase7 (s : MState) : MState :=
  if s.ctrl.curAtom < s.numAtoms then
    if s.bufs.S.getD s.ctrl.curAtom 0 = 0 then
      { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } }
    else
      { s with ctrl := { s.ctrl with phase := 8, fNext := 0, idx := 0 } }
  else
    let nextPhase := if s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl) then 13 else 3
    { s with
      bufs := { s.bufs with S := s.bufs.Snext, U := s.bufs.Unext }
      flags := { s.flags with tookLoopStep := s.flags.tookLoopStep || s.flags.inLoop }
      ctrl := { s.ctrl with phase := nextPhase, curAtom := 0 } }

/-- Phase 8 (`GUESS_FNEXT`): guess `m` bits of `fNext = g(curAtom)`. -/
@[expose]
def stepPhase8 (s : MState) (choice : Bool) : MState :=
  if s.ctrl.idx < s.table.m then
    let add := if choice then s.table.pow2.getD s.ctrl.idx 1 else 0
    { s with ctrl := { s.ctrl with fNext := s.ctrl.fNext + add, idx := s.ctrl.idx + 1 } }
  else
    { s with ctrl := { s.ctrl with phase := 9, idx := 0 } }

/-- Phase 9 (`CHECK_FNEXT`): verify `isAtomCode fNext` and `ShadingStep` local conditions. -/
@[expose]
def stepPhase9 (s : MState) : MState :=
  if s.ctrl.idx < s.table.m then
    if checkAtomAt s.table s.ctrl.fNext s.ctrl.idx then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } }
    else rejectState s
  else if s.ctrl.idx < s.table.m + s.table.numCl then
    if checkPairAt s.table s.ctrl.curAtom s.ctrl.fNext s.ctrl.fNew (s.ctrl.idx - s.table.m) then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } }
    else rejectState s
  else
    let keepU :=
      s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl) &&
        decide (s.bufs.U.getD s.ctrl.curAtom 0 ≠ 0) &&
        !s.table.evalSigned s.ctrl.fNext (s.table.obsSigned.getD s.ctrl.clIdx 0)
    { s with
      bufs :=
        { s.bufs with
          Snext := s.bufs.Snext.set s.ctrl.fNext 1
          Unext := if keepU then s.bufs.Unext.set s.ctrl.fNext 1 else s.bufs.Unext }
      flags :=
        { s.flags with
          seenPhi := s.flags.seenPhi || s.table.evalSigned s.ctrl.fNext s.table.phiSigned }
      ctrl := { s.ctrl with phase := 7, curAtom := s.ctrl.curAtom + 1, idx := 0 } }

/-- Phase 10 (`CHECK_TERMINAL`): verify every atom in `S` has empty `req .A` and `req .BBar`. -/
@[expose]
def stepPhase10 (s : MState) : MState :=
  if s.ctrl.curAtom < s.numAtoms then
    if s.bufs.S.getD s.ctrl.curAtom 0 = 0 then
      { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1, idx := 0 } }
    else if s.ctrl.idx < s.table.numCl then
      if checkTerminalAt s.table s.ctrl.curAtom s.ctrl.idx then
        { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } }
      else rejectState s
    else
      { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1, idx := 0 } }
  else acceptState s

/-- Phase 11 (`INIT_U`): populate `U` with all atoms in `S` requesting `clIdx` via `B̄`. -/
@[expose]
def stepPhase11 (s : MState) : MState :=
  if s.ctrl.clIdx < s.table.numCl then
    if s.ctrl.curAtom < s.numAtoms then
      let v :=
        if s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0 &&
            s.table.bitAt s.ctrl.curAtom (s.table.reqBBar.getD s.ctrl.clIdx 0) then 1 else 0
      { s with
        bufs := { s.bufs with U := s.bufs.U.set s.ctrl.curAtom v }
        ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } }
    else
      { s with ctrl := { s.ctrl with phase := 13, curAtom := 0 } }
  else
    { s with ctrl := { s.ctrl with phase := 3, curAtom := 0 } }

/-- Phase 12 (`CHECK_S_EQ_S0`): verify `S = S0` entrywise before accepting a lasso. -/
@[expose]
def stepPhase12 (s : MState) : MState :=
  if s.ctrl.curAtom < s.numAtoms then
    if s.bufs.S.getD s.ctrl.curAtom 0 = s.bufs.S0.getD s.ctrl.curAtom 0 then
      { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } }
    else rejectState s
  else acceptState s

/-- Phase 13 (`CHECK_U_EMPTY`): advance `clIdx` if `U` is all zeros, else return to `ROW_DECIDE`. -/
@[expose]
def stepPhase13 (s : MState) : MState :=
  if s.ctrl.curAtom < s.numAtoms then
    if s.bufs.U.getD s.ctrl.curAtom 0 = 0 then
      { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } }
    else
      { s with ctrl := { s.ctrl with phase := 3, curAtom := 0 } }
  else if s.ctrl.clIdx + 1 < s.table.numCl then
    { s with ctrl := { s.ctrl with phase := 11, clIdx := s.ctrl.clIdx + 1, curAtom := 0 } }
  else
    { s with ctrl := { s.ctrl with phase := 3, clIdx := s.ctrl.clIdx + 1, curAtom := 0 } }

/-- Dispatch one step across phases `0..13`. -/
@[expose]
def abbStepByPhase : ℕ → MState × Option Bool × Bool → MState
  | 0, p => stepPhase0 p.1 p.2.2
  | 1, p => stepPhase1 p.1 p.2.2
  | 2, p => stepPhase2 p.1
  | 3, p => stepPhase3 p.1 p.2.2
  | 4, p => stepPhase4 p.1 p.2.2
  | 5, p => stepPhase5 p.1
  | 6, p => stepPhase6 p.1
  | 7, p => stepPhase7 p.1
  | 8, p => stepPhase8 p.1 p.2.2
  | 9, p => stepPhase9 p.1
  | 10, p => stepPhase10 p.1
  | 11, p => stepPhase11 p.1
  | 12, p => stepPhase12 p.1
  | 13, p => stepPhase13 p.1
  | _, p => p.1

/-- Fixed phase dispatch table `[0, 1, …, 13]`. -/
@[expose]
def abbPhaseList : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- Initial blank state (overridden per input via `withInit (startState φ)`). -/
@[expose]
def blankState : MState :=
  { table := compileClosure (.atom 0)
    numAtoms := 0
    ctrl := { phase := 14, curAtom := 0, fNew := 0, fNext := 0, clIdx := 0, idx := 0 }
    flags := { mode := false, inLoop := false, tookLoopStep := false, seenPhi := false }
    bufs := { S := [], S0 := [], Snext := [], U := [], Unext := [] } }

/-- Nondeterministic query machine deciding `ABBSat` in exponential space. -/
@[expose]
def abbMachine : NondeterministicQueryMachine MState where
  init := blankState
  query := fun _ => 0
  next := fun p => abbStepByPhase (abbPhaseList.getD p.1.ctrl.phase 14) p
  halted := fun s => decide (s.ctrl.phase = 14) || decide (s.ctrl.phase = 15)
  accept := fun s => decide (s.ctrl.phase = 15)

/-- Build the initial `MState` for an input formula `φ : Formula ℕ`. -/
@[expose]
def startState (φ : Formula ℕ) : MState :=
  let T := compileClosure φ
  let numAtoms := T.pow2.getD T.m 1
  let zeros := List.replicate numAtoms 0
  { table := T
    numAtoms := numAtoms
    ctrl := { phase := 0, curAtom := 0, fNew := 0, fNext := 0, clIdx := 0, idx := 0 }
    flags := { mode := false, inLoop := false, tookLoopStep := false, seenPhi := false }
    bufs := { S := zeros, S0 := zeros, Snext := zeros, U := zeros, Unext := zeros } }

/-! ### Semantic transition and predicate API for `abbMachine` -/

theorem checkAtomAt_eq_true_iff (T : ClosureTable) (code j : ℕ) :
    checkAtomAt T code j = true ↔
      (T.orLeft.getD j 0 < 2 * T.m →
        T.bitAt code j =
          (T.evalSigned code (T.orLeft.getD j 0) ||
            T.evalSigned code (T.orRight.getD j 0))) := by
  unfold checkAtomAt
  by_cases h : T.orLeft.getD j 0 < 2 * T.m
  · simp only [h, ↓reduceIte, decide_eq_true_eq, true_implies]
  · simp only [h, ↓reduceIte, false_implies]

theorem checkNoReqBAt_eq_true_iff (T : ClosureTable) (code c : ℕ) :
    checkNoReqBAt T code c = true ↔ T.bitAt code (T.reqB.getD c 0) = false := by
  simp [checkNoReqBAt]

theorem checkTerminalAt_eq_true_iff (T : ClosureTable) (code c : ℕ) :
    checkTerminalAt T code c = true ↔
      T.bitAt code (T.reqA.getD c 0) = false ∧
      T.bitAt code (T.reqBBar.getD c 0) = false := by
  simp [checkTerminalAt]

theorem checkPairAt_eq_true_iff (T : ClosureTable) (f g fNew c : ℕ) :
    checkPairAt T f g fNew c = true ↔
      T.bitAt f (T.reqBBar.getD c 0) =
        (T.evalSigned g (T.obsSigned.getD c 0) || T.bitAt g (T.reqBBar.getD c 0)) ∧
      T.bitAt g (T.reqB.getD c 0) =
        (T.evalSigned f (T.obsSigned.getD c 0) || T.bitAt f (T.reqB.getD c 0)) ∧
      T.bitAt f (T.reqA.getD c 0) =
        (T.evalSigned fNew (T.obsSigned.getD c 0) ||
          T.bitAt fNew (T.reqB.getD c 0) || T.bitAt fNew (T.reqBBar.getD c 0)) := by
  simp [checkPairAt, and_assoc]

@[simp] theorem rejectState_ctrl_phase (s : MState) : (rejectState s).ctrl.phase = 14 := rfl
@[simp] theorem acceptState_ctrl_phase (s : MState) : (acceptState s).ctrl.phase = 15 := rfl

@[simp] theorem startState_table (φ : Formula ℕ) :
    (startState φ).table = compileClosure φ := rfl
@[simp] theorem startState_numAtoms (φ : Formula ℕ) :
    (startState φ).numAtoms = (compileClosure φ).pow2.getD (compileClosure φ).m 1 := rfl
@[simp] theorem startState_ctrl (φ : Formula ℕ) :
    (startState φ).ctrl =
      { phase := 0, curAtom := 0, fNew := 0, fNext := 0, clIdx := 0, idx := 0 } := rfl
@[simp] theorem startState_flags (φ : Formula ℕ) :
    (startState φ).flags =
      { mode := false, inLoop := false, tookLoopStep := false, seenPhi := false } := rfl
@[simp] theorem startState_bufs (φ : Formula ℕ) :
    (startState φ).bufs =
      let z := List.replicate ((compileClosure φ).pow2.getD (compileClosure φ).m 1) 0
      { S := z, S0 := z, Snext := z, U := z, Unext := z } := rfl

theorem abbMachine_halted_iff (s : MState) :
    abbMachine.halted s = true ↔ s.ctrl.phase = 14 ∨ s.ctrl.phase = 15 := by
  simp [abbMachine]

theorem abbMachine_accept_iff (s : MState) :
    abbMachine.accept s = true ↔ s.ctrl.phase = 15 := by
  simp [abbMachine]

theorem abbMachine_step_of_lt14 (input : List Bool) (s : MState) (b : Bool)
    (hph : s.ctrl.phase < 14) :
    abbMachine.step input s b = abbStepByPhase s.ctrl.phase (s, abbMachine.read input s, b) := by
  unfold NondeterministicQueryMachine.step
  have hhalt : abbMachine.halted s = false := by
    simp only [abbMachine, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hget : abbPhaseList.getD s.ctrl.phase 14 = s.ctrl.phase := by
    have haux : ∀ p < 14, abbPhaseList.getD p 14 = p := fun p hp => by
      interval_cases p <;> simp [abbPhaseList]
    exact haux s.ctrl.phase hph
  simp only [hhalt, Bool.false_eq_true, ↓reduceIte]
  change abbStepByPhase (abbPhaseList.getD s.ctrl.phase 14) (s, abbMachine.read input s, b) = _
  rw [hget]

@[simp] theorem abbStepByPhase_0 (p) : abbStepByPhase 0 p = stepPhase0 p.1 p.2.2 := rfl
@[simp] theorem abbStepByPhase_1 (p) : abbStepByPhase 1 p = stepPhase1 p.1 p.2.2 := rfl
@[simp] theorem abbStepByPhase_2 (p) : abbStepByPhase 2 p = stepPhase2 p.1 := rfl
@[simp] theorem abbStepByPhase_3 (p) : abbStepByPhase 3 p = stepPhase3 p.1 p.2.2 := rfl
@[simp] theorem abbStepByPhase_4 (p) : abbStepByPhase 4 p = stepPhase4 p.1 p.2.2 := rfl
@[simp] theorem abbStepByPhase_5 (p) : abbStepByPhase 5 p = stepPhase5 p.1 := rfl
@[simp] theorem abbStepByPhase_6 (p) : abbStepByPhase 6 p = stepPhase6 p.1 := rfl
@[simp] theorem abbStepByPhase_7 (p) : abbStepByPhase 7 p = stepPhase7 p.1 := rfl
@[simp] theorem abbStepByPhase_8 (p) : abbStepByPhase 8 p = stepPhase8 p.1 p.2.2 := rfl
@[simp] theorem abbStepByPhase_9 (p) : abbStepByPhase 9 p = stepPhase9 p.1 := rfl
@[simp] theorem abbStepByPhase_10 (p) : abbStepByPhase 10 p = stepPhase10 p.1 := rfl
@[simp] theorem abbStepByPhase_11 (p) : abbStepByPhase 11 p = stepPhase11 p.1 := rfl
@[simp] theorem abbStepByPhase_12 (p) : abbStepByPhase 12 p = stepPhase12 p.1 := rfl
@[simp] theorem abbStepByPhase_13 (p) : abbStepByPhase 13 p = stepPhase13 p.1 := rfl

theorem stepPhase0_eq (s : MState) (choice : Bool) :
    stepPhase0 s choice =
      { s with
        flags := { s.flags with mode := choice }
        ctrl := { s.ctrl with phase := 1, fNew := 0, idx := 0 } } := rfl

theorem stepPhase1_of_lt {s : MState} (choice : Bool) (h : s.ctrl.idx < s.table.m) :
    stepPhase1 s choice = { s with ctrl := { s.ctrl with
      fNew := s.ctrl.fNew + (if choice then s.table.pow2.getD s.ctrl.idx 1 else 0),
      idx := s.ctrl.idx + 1 } } := by simp only [stepPhase1, h, ↓reduceIte]

theorem stepPhase1_of_ge {s : MState} (choice : Bool) (h : ¬s.ctrl.idx < s.table.m) :
    stepPhase1 s choice = { s with ctrl := { s.ctrl with phase := 2, idx := 0 } } := by
  simp only [stepPhase1, h, ↓reduceIte]

theorem stepPhase2_of_lt_m {s : MState} (h : s.ctrl.idx < s.table.m) :
    stepPhase2 s = if checkAtomAt s.table s.ctrl.fNew s.ctrl.idx then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } } else rejectState s := by
  simp only [stepPhase2, h, ↓reduceIte]

theorem stepPhase2_of_lt_sum {s : MState} (h1 : ¬s.ctrl.idx < s.table.m)
    (h2 : s.ctrl.idx < s.table.m + s.table.numCl) :
    stepPhase2 s = if checkNoReqBAt s.table s.ctrl.fNew (s.ctrl.idx - s.table.m) then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } } else rejectState s := by
  simp only [stepPhase2, h1, h2, ↓reduceIte]

theorem stepPhase2_of_ge {s : MState} (h1 : ¬s.ctrl.idx < s.table.m)
    (h2 : ¬s.ctrl.idx < s.table.m + s.table.numCl) :
    stepPhase2 s =
      { s with
        bufs := { s.bufs with S := s.bufs.S.set s.ctrl.fNew 1 }
        flags := { s.flags with seenPhi := s.table.evalSigned s.ctrl.fNew s.table.phiSigned }
        ctrl := { s.ctrl with phase := 3, idx := 0 } } := by
  simp only [stepPhase2, h1, h2, ↓reduceIte]

theorem stepPhase3_of_not_mode {s : MState} (choice : Bool) (h : s.flags.mode = false) :
    stepPhase3 s choice = if choice then
      (if s.flags.seenPhi then
        { s with ctrl := { s.ctrl with phase := 10, curAtom := 0, idx := 0 } }
       else rejectState s)
      else { s with ctrl := { s.ctrl with phase := 4, fNew := 0, idx := 0 } } := by
  simp only [stepPhase3, h, Bool.not_false, ↓reduceIte]

theorem stepPhase3_of_mode_not_inLoop {s : MState} (choice : Bool) (h1 : s.flags.mode = true)
    (h2 : s.flags.inLoop = false) :
    stepPhase3 s choice = if choice then
      { s with
        flags := { s.flags with inLoop := true, tookLoopStep := false }
        bufs := { s.bufs with S0 := s.bufs.S }
        ctrl := { s.ctrl with phase := 11, clIdx := 0, curAtom := 0 } }
      else { s with ctrl := { s.ctrl with phase := 4, fNew := 0, idx := 0 } } := by
  simp only [stepPhase3, h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

theorem stepPhase3_of_mode_inLoop {s : MState} (choice : Bool) (h1 : s.flags.mode = true)
    (h2 : s.flags.inLoop = true) :
    stepPhase3 s choice = if choice then
      (if s.flags.seenPhi && s.flags.tookLoopStep && decide (s.ctrl.clIdx = s.table.numCl) then
        { s with ctrl := { s.ctrl with phase := 12, curAtom := 0 } } else rejectState s)
      else { s with ctrl := { s.ctrl with phase := 4, fNew := 0, idx := 0 } } := by
  simp only [stepPhase3, h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem stepPhase3_false (s : MState) :
    stepPhase3 s false = { s with ctrl := { s.ctrl with phase := 4, fNew := 0, idx := 0 } } := by
  cases hm : s.flags.mode <;> cases hi : s.flags.inLoop <;> simp [stepPhase3, hm, hi]

theorem stepPhase4_of_lt {s : MState} (choice : Bool) (h : s.ctrl.idx < s.table.m) :
    stepPhase4 s choice = { s with ctrl := { s.ctrl with
      fNew := s.ctrl.fNew + (if choice then s.table.pow2.getD s.ctrl.idx 1 else 0),
      idx := s.ctrl.idx + 1 } } := by simp only [stepPhase4, h, ↓reduceIte]

theorem stepPhase4_of_ge {s : MState} (choice : Bool) (h : ¬s.ctrl.idx < s.table.m) :
    stepPhase4 s choice = { s with ctrl := { s.ctrl with phase := 5, idx := 0 } } := by
  simp only [stepPhase4, h, ↓reduceIte]

theorem stepPhase5_of_lt_m {s : MState} (h : s.ctrl.idx < s.table.m) :
    stepPhase5 s = if checkAtomAt s.table s.ctrl.fNew s.ctrl.idx then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } } else rejectState s := by
  simp only [stepPhase5, h, ↓reduceIte]

theorem stepPhase5_of_lt_sum {s : MState} (h1 : ¬s.ctrl.idx < s.table.m)
    (h2 : s.ctrl.idx < s.table.m + s.table.numCl) :
    stepPhase5 s = if checkNoReqBAt s.table s.ctrl.fNew (s.ctrl.idx - s.table.m) then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } } else rejectState s := by
  simp only [stepPhase5, h1, h2, ↓reduceIte]

theorem stepPhase5_of_ge {s : MState} (h1 : ¬s.ctrl.idx < s.table.m)
    (h2 : ¬s.ctrl.idx < s.table.m + s.table.numCl) :
    stepPhase5 s = { s with ctrl := { s.ctrl with phase := 6, curAtom := 0, idx := 0 } } := by
  simp only [stepPhase5, h1, h2, ↓reduceIte]

theorem stepPhase6_of_lt {s : MState} (h : s.ctrl.curAtom < s.numAtoms) :
    stepPhase6 s = { s with
      bufs := { s.bufs with
        Snext := s.bufs.Snext.set s.ctrl.curAtom 0
        Unext := s.bufs.Unext.set s.ctrl.curAtom 0 }
      ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } } := by
  simp only [stepPhase6, h, ↓reduceIte]

theorem stepPhase6_of_ge {s : MState} (h : ¬s.ctrl.curAtom < s.numAtoms) :
    stepPhase6 s = { s with
      bufs := { s.bufs with Snext := s.bufs.Snext.set s.ctrl.fNew 1 }
      flags := { s.flags with
        seenPhi := s.flags.seenPhi || s.table.evalSigned s.ctrl.fNew s.table.phiSigned }
      ctrl := { s.ctrl with phase := 7, curAtom := 0 } } := by simp only [stepPhase6, h, ↓reduceIte]

theorem stepPhase7_of_lt_zero {s : MState} (h1 : s.ctrl.curAtom < s.numAtoms)
    (h2 : s.bufs.S.getD s.ctrl.curAtom 0 = 0) :
    stepPhase7 s = { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } } := by
  simp only [stepPhase7, h1, h2, ↓reduceIte]

theorem stepPhase7_of_lt_nonzero {s : MState} (h1 : s.ctrl.curAtom < s.numAtoms)
    (h2 : s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0) :
    stepPhase7 s = { s with ctrl := { s.ctrl with phase := 8, fNext := 0, idx := 0 } } := by
  simp only [stepPhase7, h1, h2, ↓reduceIte]

theorem stepPhase7_of_ge {s : MState} (h : ¬s.ctrl.curAtom < s.numAtoms) :
    stepPhase7 s = { s with
      bufs := { s.bufs with S := s.bufs.Snext, U := s.bufs.Unext }
      flags := { s.flags with tookLoopStep := s.flags.tookLoopStep || s.flags.inLoop }
      ctrl := { s.ctrl with
        phase := if s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl) then 13 else 3
        curAtom := 0 } } := by simp only [stepPhase7, h, ↓reduceIte]

theorem stepPhase8_of_lt {s : MState} (choice : Bool) (h : s.ctrl.idx < s.table.m) :
    stepPhase8 s choice = { s with ctrl := { s.ctrl with
      fNext := s.ctrl.fNext + (if choice then s.table.pow2.getD s.ctrl.idx 1 else 0),
      idx := s.ctrl.idx + 1 } } := by simp only [stepPhase8, h, ↓reduceIte]

theorem stepPhase8_of_ge {s : MState} (choice : Bool) (h : ¬s.ctrl.idx < s.table.m) :
    stepPhase8 s choice = { s with ctrl := { s.ctrl with phase := 9, idx := 0 } } := by
  simp only [stepPhase8, h, ↓reduceIte]

theorem stepPhase9_of_lt_m {s : MState} (h : s.ctrl.idx < s.table.m) :
    stepPhase9 s = if checkAtomAt s.table s.ctrl.fNext s.ctrl.idx then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } } else rejectState s := by
  simp only [stepPhase9, h, ↓reduceIte]

theorem stepPhase9_of_lt_sum {s : MState} (h1 : ¬s.ctrl.idx < s.table.m)
    (h2 : s.ctrl.idx < s.table.m + s.table.numCl) :
    stepPhase9 s = if checkPairAt s.table s.ctrl.curAtom s.ctrl.fNext s.ctrl.fNew
      (s.ctrl.idx - s.table.m) then { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } }
      else rejectState s := by simp only [stepPhase9, h1, h2, ↓reduceIte]

theorem stepPhase9_of_ge {s : MState} (h1 : ¬s.ctrl.idx < s.table.m)
    (h2 : ¬s.ctrl.idx < s.table.m + s.table.numCl) :
    stepPhase9 s =
      let keepU := s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl) &&
        decide (s.bufs.U.getD s.ctrl.curAtom 0 ≠ 0) &&
        !s.table.evalSigned s.ctrl.fNext (s.table.obsSigned.getD s.ctrl.clIdx 0)
      { s with
        bufs := { s.bufs with
          Snext := s.bufs.Snext.set s.ctrl.fNext 1
          Unext := if keepU then s.bufs.Unext.set s.ctrl.fNext 1 else s.bufs.Unext }
        flags := { s.flags with
          seenPhi := s.flags.seenPhi || s.table.evalSigned s.ctrl.fNext s.table.phiSigned }
        ctrl := { s.ctrl with phase := 7, curAtom := s.ctrl.curAtom + 1, idx := 0 } } := by
  simp only [stepPhase9, h1, h2, ↓reduceIte]

theorem stepPhase10_of_lt_zero {s : MState} (h1 : s.ctrl.curAtom < s.numAtoms)
    (h2 : s.bufs.S.getD s.ctrl.curAtom 0 = 0) :
    stepPhase10 s = { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1, idx := 0 } } := by
  simp only [stepPhase10, h1, h2, ↓reduceIte]

theorem stepPhase10_of_lt_nonzero_lt {s : MState} (h1 : s.ctrl.curAtom < s.numAtoms)
    (h2 : s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0) (h3 : s.ctrl.idx < s.table.numCl) :
    stepPhase10 s = if checkTerminalAt s.table s.ctrl.curAtom s.ctrl.idx then
      { s with ctrl := { s.ctrl with idx := s.ctrl.idx + 1 } } else rejectState s := by
  simp only [stepPhase10, h1, h2, h3, ↓reduceIte]

theorem stepPhase10_of_lt_nonzero_ge {s : MState} (h1 : s.ctrl.curAtom < s.numAtoms)
    (h2 : s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0) (h3 : ¬s.ctrl.idx < s.table.numCl) :
    stepPhase10 s = { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1, idx := 0 } } := by
  simp only [stepPhase10, h1, h2, h3, ↓reduceIte]

theorem stepPhase10_of_ge {s : MState} (h : ¬s.ctrl.curAtom < s.numAtoms) :
    stepPhase10 s = acceptState s := by simp only [stepPhase10, h, ↓reduceIte]

theorem stepPhase11_of_lt_lt {s : MState} (h1 : s.ctrl.clIdx < s.table.numCl)
    (h2 : s.ctrl.curAtom < s.numAtoms) :
    stepPhase11 s =
      let v := if s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0 &&
        s.table.bitAt s.ctrl.curAtom (s.table.reqBBar.getD s.ctrl.clIdx 0) then 1 else 0
      { s with
        bufs := { s.bufs with U := s.bufs.U.set s.ctrl.curAtom v }
        ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } } := by
  simp only [stepPhase11, h1, h2, ↓reduceIte]

theorem stepPhase11_of_lt_ge {s : MState} (h1 : s.ctrl.clIdx < s.table.numCl)
    (h2 : ¬s.ctrl.curAtom < s.numAtoms) :
    stepPhase11 s = { s with ctrl := { s.ctrl with phase := 13, curAtom := 0 } } := by
  simp only [stepPhase11, h1, h2, ↓reduceIte]

theorem stepPhase11_of_ge {s : MState} (h : ¬s.ctrl.clIdx < s.table.numCl) :
    stepPhase11 s = { s with ctrl := { s.ctrl with phase := 3, curAtom := 0 } } := by
  simp only [stepPhase11, h, ↓reduceIte]

theorem stepPhase12_of_lt {s : MState} (h : s.ctrl.curAtom < s.numAtoms) :
    stepPhase12 s = if s.bufs.S.getD s.ctrl.curAtom 0 = s.bufs.S0.getD s.ctrl.curAtom 0 then
      { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } } else rejectState s := by
  simp only [stepPhase12, h, ↓reduceIte]

theorem stepPhase12_of_ge {s : MState} (h : ¬s.ctrl.curAtom < s.numAtoms) :
    stepPhase12 s = acceptState s := by simp only [stepPhase12, h, ↓reduceIte]

theorem stepPhase13_of_lt_zero {s : MState} (h1 : s.ctrl.curAtom < s.numAtoms)
    (h2 : s.bufs.U.getD s.ctrl.curAtom 0 = 0) :
    stepPhase13 s = { s with ctrl := { s.ctrl with curAtom := s.ctrl.curAtom + 1 } } := by
  simp only [stepPhase13, h1, h2, ↓reduceIte]

theorem stepPhase13_of_lt_nonzero {s : MState} (h1 : s.ctrl.curAtom < s.numAtoms)
    (h2 : s.bufs.U.getD s.ctrl.curAtom 0 ≠ 0) :
    stepPhase13 s = { s with ctrl := { s.ctrl with phase := 3, curAtom := 0 } } := by
  simp only [stepPhase13, h1, h2, ↓reduceIte]

theorem stepPhase13_of_ge {s : MState} (h : ¬s.ctrl.curAtom < s.numAtoms) :
    stepPhase13 s = if s.ctrl.clIdx + 1 < s.table.numCl then
      { s with ctrl := { s.ctrl with phase := 11, clIdx := s.ctrl.clIdx + 1, curAtom := 0 } }
      else { s with ctrl := { s.ctrl with phase := 3, clIdx := s.ctrl.clIdx + 1, curAtom := 0 } } :=
  by simp only [stepPhase13, h, ↓reduceIte]

/-! ### Linear-space certificates for `abbMachine` callbacks -/

private theorem budget_getD_one {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {l : α → List ℕ} {i : α → ℕ}
    (hl : ComputableInSpace l encIn (encList encNat) Bs)
    (hi : ComputableInSpace i encIn encNat Bs) :
    ComputableInSpace (fun x => (l x).getD (i x) 1) encIn encNat Bs := by
  have h : ComputableInSpace
      (fun x => if i x < (l x).length then (l x).getD (i x) 0 else 1) encIn encNat Bs := by
    space
  refine h.of_enc_eq fun x => congrArg encNat ?_
  by_cases hlt : i x < (l x).length
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
  · have hge : (l x).length ≤ i x := Nat.le_of_not_lt hlt
    simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
      Option.getD_none]

private theorem budget_bitAt {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {T : α → ClosureTable} {code j : α → ℕ}
    (hT : ComputableInSpace T encIn encClosureTable Bs)
    (hcode : ComputableInSpace code encIn encNat Bs)
    (hj : ComputableInSpace j encIn encNat Bs) :
    ComputableInSpace (fun x => (T x).bitAt (code x) (j x)) encIn encBool Bs := by
  have hpow : ComputableInSpace (fun x => (T x).pow2.getD (j x) 1) encIn encNat Bs :=
    budget_getD_one (encClosureTable_pow2_budget hT) hj
  have hfun : (fun x => (T x).bitAt (code x) (j x)) =
      fun x => decide ((code x / (T x).pow2.getD (j x) 1) % 2 = 1) :=
    funext fun x => (T x).bitAt_eq_decide (code x) (j x)
  rw [hfun]
  space

private theorem budget_evalSigned {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {T : α → ClosureTable} {code s : α → ℕ}
    (hT : ComputableInSpace T encIn encClosureTable Bs)
    (hcode : ComputableInSpace code encIn encNat Bs)
    (hs : ComputableInSpace s encIn encNat Bs) :
    ComputableInSpace (fun x => (T x).evalSigned (code x) (s x)) encIn encBool Bs := by
  have hb1 : ComputableInSpace (fun x => (T x).bitAt (code x) (s x)) encIn encBool Bs :=
    budget_bitAt hT hcode hs
  have hsub : ComputableInSpace (fun x => s x - (T x).m) encIn encNat Bs := by space
  have hb2 : ComputableInSpace (fun x => (T x).bitAt (code x) (s x - (T x).m))
      encIn encBool Bs :=
    budget_bitAt hT hcode hsub
  have hfun : (fun x => (T x).evalSigned (code x) (s x)) =
      fun x => if s x < (T x).m then (T x).bitAt (code x) (s x)
        else !((T x).bitAt (code x) (s x - (T x).m)) :=
    funext fun x => (T x).evalSigned_eq_ite (code x) (s x)
  rw [hfun]
  space

private theorem budget_checkAtomAt {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {T : α → ClosureTable} {code j : α → ℕ}
    (hT : ComputableInSpace T encIn encClosureTable Bs)
    (hcode : ComputableInSpace code encIn encNat Bs)
    (hj : ComputableInSpace j encIn encNat Bs) :
    ComputableInSpace (fun x => checkAtomAt (T x) (code x) (j x)) encIn encBool Bs := by
  have hl : ComputableInSpace (fun x => (T x).orLeft.getD (j x) 0) encIn encNat Bs := by space
  have hr : ComputableInSpace (fun x => (T x).orRight.getD (j x) 0) encIn encNat Bs := by space
  have hbj := budget_bitAt hT hcode hj
  have hel := budget_evalSigned hT hcode hl
  have her := budget_evalSigned hT hcode hr
  unfold checkAtomAt
  space

private theorem budget_checkNoReqBAt {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {T : α → ClosureTable} {code c : α → ℕ}
    (hT : ComputableInSpace T encIn encClosureTable Bs)
    (hcode : ComputableInSpace code encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs) :
    ComputableInSpace (fun x => checkNoReqBAt (T x) (code x) (c x)) encIn encBool Bs := by
  have hrB : ComputableInSpace (fun x => (T x).reqB.getD (c x) 0) encIn encNat Bs := by space
  have hb := budget_bitAt hT hcode hrB
  unfold checkNoReqBAt
  space

private theorem budget_checkTerminalAt {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {T : α → ClosureTable} {code c : α → ℕ}
    (hT : ComputableInSpace T encIn encClosureTable Bs)
    (hcode : ComputableInSpace code encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs) :
    ComputableInSpace (fun x => checkTerminalAt (T x) (code x) (c x)) encIn encBool Bs := by
  have hrA : ComputableInSpace (fun x => (T x).reqA.getD (c x) 0) encIn encNat Bs := by space
  have hrBB : ComputableInSpace (fun x => (T x).reqBBar.getD (c x) 0) encIn encNat Bs := by space
  have hbA := budget_bitAt hT hcode hrA
  have hbBB := budget_bitAt hT hcode hrBB
  unfold checkTerminalAt
  space

private theorem budget_checkPairAt {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {T : α → ClosureTable} {f g fNew c : α → ℕ}
    (hT : ComputableInSpace T encIn encClosureTable Bs)
    (hf : ComputableInSpace f encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs)
    (hfNew : ComputableInSpace fNew encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs) :
    ComputableInSpace (fun x => checkPairAt (T x) (f x) (g x) (fNew x) (c x)) encIn encBool Bs := by
  have hobsI : ComputableInSpace (fun x => (T x).obsSigned.getD (c x) 0) encIn encNat Bs := by space
  have hrAI : ComputableInSpace (fun x => (T x).reqA.getD (c x) 0) encIn encNat Bs := by space
  have hrBI : ComputableInSpace (fun x => (T x).reqB.getD (c x) 0) encIn encNat Bs := by space
  have hrBBI : ComputableInSpace (fun x => (T x).reqBBar.getD (c x) 0) encIn encNat Bs := by space
  have h1 := budget_evalSigned hT hg hobsI
  have h2 := budget_evalSigned hT hf hobsI
  have h3 := budget_evalSigned hT hfNew hobsI
  have h4 := budget_bitAt hT hf hrAI
  have h5 := budget_bitAt hT hf hrBI
  have h6 := budget_bitAt hT hf hrBBI
  have h7 := budget_bitAt hT hg hrBI
  have h8 := budget_bitAt hT hg hrBBI
  have h9 := budget_bitAt hT hfNew hrBI
  have h10 := budget_bitAt hT hfNew hrBBI
  unfold checkPairAt
  space

private abbrev encInput : (MState × Option Bool × Bool) ↪ List Bool :=
  encPair encMState encReadChoice

private theorem inSpace_table :
    ComputableInSpace (fun p : MState × Option Bool × Bool => p.1.table)
      encInput encClosureTable fun p => (encInput p).length := by space

private theorem inSpace_curAtom :
    ComputableInSpace (fun p : MState × Option Bool × Bool => p.1.ctrl.curAtom)
      encInput encNat fun p => (encInput p).length := by space

private theorem inSpace_fNew :
    ComputableInSpace (fun p : MState × Option Bool × Bool => p.1.ctrl.fNew)
      encInput encNat fun p => (encInput p).length := by space

private theorem inSpace_fNext :
    ComputableInSpace (fun p : MState × Option Bool × Bool => p.1.ctrl.fNext)
      encInput encNat fun p => (encInput p).length := by space

private theorem inSpace_idx :
    ComputableInSpace (fun p : MState × Option Bool × Bool => p.1.ctrl.idx)
      encInput encNat fun p => (encInput p).length := by space

private theorem inSpace_idxSub :
    ComputableInSpace (fun p : MState × Option Bool × Bool => p.1.ctrl.idx - p.1.table.m)
      encInput encNat fun p => (encInput p).length := by space

private theorem inSpace_phiSigned :
    ComputableInSpace (fun p : MState × Option Bool × Bool => p.1.table.phiSigned)
      encInput encNat fun p => (encInput p).length := by space

private theorem inSpace_pow2Idx :
    ComputableInSpace (fun p : MState × Option Bool × Bool => p.1.table.pow2.getD p.1.ctrl.idx 1)
      encInput encNat fun p => (encInput p).length :=
  budget_getD_one (encClosureTable_pow2_budget inSpace_table) inSpace_idx

private theorem stepPhase0_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase0 p.1 p.2.2)
      encInput encMState fun p => (encInput p).length := by
  unfold stepPhase0; space

private theorem stepPhase1_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase1 p.1 p.2.2)
      encInput encMState fun p => (encInput p).length := by
  have hpow := inSpace_pow2Idx
  unfold stepPhase1; space

private theorem stepPhase2_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase2 p.1)
      encInput encMState fun p => (encInput p).length := by
  have hca := budget_checkAtomAt inSpace_table inSpace_fNew inSpace_idx
  have hcb := budget_checkNoReqBAt inSpace_table inSpace_fNew inSpace_idxSub
  have hphi := budget_evalSigned inSpace_table inSpace_fNew inSpace_phiSigned
  unfold stepPhase2 rejectState; space

private theorem stepPhase3_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase3 p.1 p.2.2)
      encInput encMState fun p => (encInput p).length := by
  unfold stepPhase3 rejectState; space

private theorem stepPhase4_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase4 p.1 p.2.2)
      encInput encMState fun p => (encInput p).length := by
  have hpow := inSpace_pow2Idx
  unfold stepPhase4; space

private theorem stepPhase5_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase5 p.1)
      encInput encMState fun p => (encInput p).length := by
  have hca := budget_checkAtomAt inSpace_table inSpace_fNew inSpace_idx
  have hcb := budget_checkNoReqBAt inSpace_table inSpace_fNew inSpace_idxSub
  unfold stepPhase5 rejectState; space

private theorem stepPhase6_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase6 p.1)
      encInput encMState fun p => (encInput p).length := by
  have hphi := budget_evalSigned inSpace_table inSpace_fNew inSpace_phiSigned
  unfold stepPhase6; space

private theorem stepPhase7_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase7 p.1)
      encInput encMState fun p => (encInput p).length := by
  unfold stepPhase7; space

private theorem stepPhase8_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase8 p.1 p.2.2)
      encInput encMState fun p => (encInput p).length := by
  have hpow := inSpace_pow2Idx
  unfold stepPhase8; space

private theorem stepPhase9_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase9 p.1)
      encInput encMState fun p => (encInput p).length := by
  have hobsI : ComputableInSpace
      (fun p : MState × Option Bool × Bool => p.1.table.obsSigned.getD p.1.ctrl.clIdx 0)
      encInput encNat fun p => (encInput p).length := by space
  have hca := budget_checkAtomAt inSpace_table inSpace_fNext inSpace_idx
  have hcp := budget_checkPairAt inSpace_table inSpace_curAtom inSpace_fNext inSpace_fNew
    inSpace_idxSub
  have hobs := budget_evalSigned inSpace_table inSpace_fNext hobsI
  have hphi := budget_evalSigned inSpace_table inSpace_fNext inSpace_phiSigned
  unfold stepPhase9 rejectState; space

private theorem stepPhase10_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase10 p.1)
      encInput encMState fun p => (encInput p).length := by
  have hct := budget_checkTerminalAt inSpace_table inSpace_curAtom inSpace_idx
  unfold stepPhase10 rejectState acceptState; space

private theorem stepPhase11_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase11 p.1)
      encInput encMState fun p => (encInput p).length := by
  have hrBBI : ComputableInSpace
      (fun p : MState × Option Bool × Bool => p.1.table.reqBBar.getD p.1.ctrl.clIdx 0)
      encInput encNat fun p => (encInput p).length := by space
  have hrb := budget_bitAt inSpace_table inSpace_curAtom hrBBI
  unfold stepPhase11; space

private theorem stepPhase12_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase12 p.1)
      encInput encMState fun p => (encInput p).length := by
  unfold stepPhase12 rejectState acceptState; space

private theorem stepPhase13_inSpace :
    ComputableInSpace (fun p : MState × Option Bool × Bool => stepPhase13 p.1)
      encInput encMState fun p => (encInput p).length := by
  unfold stepPhase13; space

private theorem stepPhase_inSpace (ph : ℕ) :
    ComputableInSpace (abbStepByPhase ph) encInput encMState
      fun p => (encInput p).length := by
  match ph with
  | 0 => exact stepPhase0_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 1 => exact stepPhase1_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 2 => exact stepPhase2_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 3 => exact stepPhase3_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 4 => exact stepPhase4_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 5 => exact stepPhase5_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 6 => exact stepPhase6_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 7 => exact stepPhase7_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 8 => exact stepPhase8_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 9 => exact stepPhase9_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 10 => exact stepPhase10_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 11 => exact stepPhase11_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 12 => exact stepPhase12_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | 13 => exact stepPhase13_inSpace.of_enc_eq fun _ => congrArg encMState rfl
  | ph + 14 =>
    have hs : ComputableInSpace (fun p : MState × Option Bool × Bool => p.1) encInput encMState
        fun p => (encInput p).length := by space
    exact hs.of_enc_eq fun _ => congrArg encMState (by simp [abbStepByPhase])

theorem abbMachine_query_inSpace :
    ComputableInSpace abbMachine.query encMState encNat fun s => (encMState s).length := by
  unfold abbMachine; space

theorem abbMachine_halted_inSpace :
    ComputableInSpace abbMachine.halted encMState encBool fun s => (encMState s).length := by
  unfold abbMachine; space

theorem abbMachine_accept_inSpace :
    ComputableInSpace abbMachine.accept encMState encBool fun s => (encMState s).length := by
  unfold abbMachine; space

theorem abbMachine_next_inSpace :
    ComputableInSpace abbMachine.next (encPair encMState encReadChoice) encMState
      fun p => (encPair encMState encReadChoice p).length := by
  unfold abbMachine
  exact ComputableInSpace.dispatch abbPhaseList 14 abbStepByPhase stepPhase_inSpace (by space)

/-! ### `O(2 ^ (9 * n))` initialization space for `startState` -/

/-- `startState` is computable in space `2 ^ (9 * (encFormula φ).length)`. -/
theorem startState_inSpace :
    ComputableInSpace startState encFormula encMState
      fun φ => 2 ^ (9 * (encFormula φ).length) := by
  have hcomp_sp : ComputableInSpace compileClosure encFormula encClosureTable
      fun φ => 2 ^ (9 * (encFormula φ).length) := by
    obtain ⟨t, s, _, hs, hts⟩ := computableInPolyTime_compileClosure
    obtain ⟨K, hK⟩ := exists_mul_two_pow_ge_of_polyBounded hs
    have hlen_poly := computableInPolyTime_compileClosure.polyBounded_length
    obtain ⟨cL, dL, hL⟩ := hlen_poly.exists_le
    obtain ⟨KL, hKL⟩ := exists_mul_two_pow_ge_pow dL
    refine ⟨fun φ => t (encFormula φ).length, max K (cL * KL), ?_, ?_⟩
    · refine hts.mono (fun _ => le_rfl) fun φ => ?_
      dsimp only
      have h1 := hK (encFormula φ).length
      have h2 : 2 ^ (encFormula φ).length ≤ 2 ^ (9 * (encFormula φ).length) + 1 :=
        (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
      exact h1.trans (Nat.mul_le_mul (le_max_left K (cL * KL)) h2)
    · intro φ
      dsimp only
      have h1 : (encClosureTable (compileClosure φ)).length ≤
          (cL * KL) * 2 ^ (encFormula φ).length :=
        (hL φ).trans ((Nat.mul_le_mul_left cL (hKL _)).trans (by rw [Nat.mul_assoc]))
      have h2 : 2 ^ (encFormula φ).length ≤ 2 ^ (9 * (encFormula φ).length) + 1 :=
        (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
      exact h1.trans (Nat.mul_le_mul (le_max_right K (cL * KL)) h2)
  have hnumAtoms : ComputableInSpace
      (fun φ => (compileClosure φ).pow2.getD (compileClosure φ).m 1) encFormula encNat
      fun φ => 2 ^ (9 * (encFormula φ).length) :=
    budget_getD_one (encClosureTable_pow2_budget hcomp_sp) (encClosureTable_m_budget hcomp_sp)
  have hzeros : ComputableInSpace
      (fun φ => List.replicate ((compileClosure φ).pow2.getD (compileClosure φ).m 1) 0)
      encFormula (encList encNat) fun φ => 2 ^ (9 * (encFormula φ).length) := by
    have hpair : ComputableInSpace
        (fun φ => ((compileClosure φ).pow2.getD (compileClosure φ).m 1, 0))
        encFormula (encPair encNat encNat) fun φ => 2 ^ (9 * (encFormula φ).length) := by
      space
    refine ComputableInSpace.budget_comp (ComputableInSpace.replicate (enc := encNat)) hpair ?_
    refine ⟨64 * 40, fun φ => ?_⟩
    dsimp only
    set n := (encFormula φ).length
    have hm : (compileClosure φ).m ≤ 7 * n := compileClosure_m_le φ
    have hna : (compileClosure φ).pow2.getD (compileClosure φ).m 1 = 2 ^ (compileClosure φ).m :=
      compileClosure_pow2_getD φ le_rfl
    rw [hna]
    have hpow_le : 2 ^ (compileClosure φ).m ≤ 2 ^ (7 * n) :=
      Nat.pow_le_pow_right (by omega) hm
    have hlen_na : (encNat (2 ^ (compileClosure φ).m)).length ≤ 7 * n + 2 := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (by omega))
    have hpair_len : (encPair encNat encNat (2 ^ (compileClosure φ).m, 0)).length ≤
        14 * n + 6 := by
      rw [length_encPair]
      dsimp only
      have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; rfl
      omega
    have hlin : 14 * n + 7 ≤ 20 * 2 ^ n := by
      have h2n : n + 1 ≤ 2 ^ n := by
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      omega
    have h2m1 : 2 ^ (compileClosure φ).m + 1 ≤ 2 * 2 ^ (7 * n) := by
      have : 1 ≤ 2 ^ (7 * n) := Nat.one_le_two_pow
      omega
    have hmul : (2 ^ (compileClosure φ).m + 1) *
        ((encPair encNat encNat (2 ^ (compileClosure φ).m, 0)).length + 1) ≤
        40 * 2 ^ (9 * n) := by
      calc (2 ^ (compileClosure φ).m + 1) *
            ((encPair encNat encNat (2 ^ (compileClosure φ).m, 0)).length + 1)
          ≤ (2 * 2 ^ (7 * n)) * (20 * 2 ^ n) := Nat.mul_le_mul h2m1 (by omega)
        _ = 40 * 2 ^ (8 * n) := by
          have : 2 ^ (7 * n) * 2 ^ n = 2 ^ (8 * n) := by rw [← pow_add]; congr 1; omega
          linarith
        _ ≤ 40 * 2 ^ (9 * n) := Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  have hres : ComputableInSpace
      (fun φ =>
        MState.mk (compileClosure φ) ((compileClosure φ).pow2.getD (compileClosure φ).m 1)
          (MCtrl.mk 0 0 0 0 0 0) (MFlags.mk false false false false)
          (MBufs.mk
            (List.replicate ((compileClosure φ).pow2.getD (compileClosure φ).m 1) 0)
            (List.replicate ((compileClosure φ).pow2.getD (compileClosure φ).m 1) 0)
            (List.replicate ((compileClosure φ).pow2.getD (compileClosure φ).m 1) 0)
            (List.replicate ((compileClosure φ).pow2.getD (compileClosure φ).m 1) 0)
            (List.replicate ((compileClosure φ).pow2.getD (compileClosure φ).m 1) 0)))
      encFormula encMState fun φ => 2 ^ (9 * (encFormula φ).length) := by
    space
  exact hres.of_enc_eq fun φ => congrArg encMState rfl

/-! ### Reachable state size invariant -/

/-- Structural size invariant preserved by every step of `abbMachine` from `startState φ`. -/
@[expose]
def SizeInv (φ : Formula ℕ) (s : MState) : Prop :=
  s.table = compileClosure φ ∧
  s.numAtoms = 2 ^ s.table.m ∧
  s.ctrl.phase ≤ 15 ∧
  s.ctrl.curAtom ≤ s.numAtoms ∧
  s.ctrl.fNew < s.numAtoms ∧
  s.ctrl.fNext < s.numAtoms ∧
  s.ctrl.clIdx ≤ s.table.numCl ∧
  s.ctrl.idx ≤ s.table.m + s.table.numCl ∧
  (s.ctrl.phase = 1 → s.ctrl.idx ≤ s.table.m ∧ s.ctrl.fNew < 2 ^ s.ctrl.idx) ∧
  (s.ctrl.phase = 4 → s.ctrl.idx ≤ s.table.m ∧ s.ctrl.fNew < 2 ^ s.ctrl.idx) ∧
  (s.ctrl.phase = 8 → s.ctrl.idx ≤ s.table.m ∧ s.ctrl.fNext < 2 ^ s.ctrl.idx) ∧
  (s.ctrl.phase = 8 ∨ s.ctrl.phase = 9 → s.ctrl.curAtom < s.numAtoms) ∧
  (s.ctrl.phase = 13 → s.ctrl.clIdx < s.table.numCl) ∧
  s.bufs.S.length = s.numAtoms ∧ (∀ x ∈ s.bufs.S, x ≤ 1) ∧
  s.bufs.S0.length = s.numAtoms ∧ (∀ x ∈ s.bufs.S0, x ≤ 1) ∧
  s.bufs.Snext.length = s.numAtoms ∧ (∀ x ∈ s.bufs.Snext, x ≤ 1) ∧
  s.bufs.U.length = s.numAtoms ∧ (∀ x ∈ s.bufs.U, x ≤ 1) ∧
  s.bufs.Unext.length = s.numAtoms ∧ (∀ x ∈ s.bufs.Unext, x ≤ 1)

private theorem mem_set_le_one {l : List ℕ} {i v : ℕ} (hl : ∀ x ∈ l, x ≤ 1) (hv : v ≤ 1) :
    ∀ x ∈ l.set i v, x ≤ 1 := by
  induction l generalizing i with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    intro x hx
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact hv
      · exact hl x (List.mem_cons_of_mem a h)
    | succ i =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact hl x (List.mem_cons_self ..)
      · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x h

theorem sizeInv_startState (φ : Formula ℕ) : SizeInv φ (startState φ) := by
  have hna : (compileClosure φ).pow2.getD (compileClosure φ).m 1 = 2 ^ (compileClosure φ).m :=
    compileClosure_pow2_getD φ le_rfl
  have hpos : 0 < 2 ^ (compileClosure φ).m := Nat.two_pow_pos _
  refine ⟨rfl, hna, by dsimp [startState]; omega, by dsimp [startState]; omega,
    by dsimp only [startState]; rw [hna]; exact hpos,
    by dsimp only [startState]; rw [hna]; exact hpos, Nat.zero_le _, Nat.zero_le _,
    fun h => by simp [startState] at h, fun h => by simp [startState] at h,
    fun h => by simp [startState] at h, fun h => by simp [startState] at h,
    fun h => by simp [startState] at h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [startState]

private theorem sizeInv_step_guess {φ : Formula ℕ} {T : ClosureTable} {idx acc : ℕ}
    (ht : T = compileClosure φ) (hidx : idx < T.m) (hacc : acc < 2 ^ idx) (choice : Bool) :
    acc + (if choice then T.pow2.getD idx 1 else 0) < 2 ^ (idx + 1) ∧
    acc + (if choice then T.pow2.getD idx 1 else 0) < 2 ^ T.m := by
  have hpow : T.pow2.getD idx 1 = 2 ^ idx := by
    rw [ht]; exact compileClosure_pow2_getD φ (Nat.le_of_lt (ht ▸ hidx))
  rw [hpow]
  have h1 : acc + (if choice then 2 ^ idx else 0) < 2 ^ (idx + 1) := by
    rw [pow_succ]; split_ifs <;> omega
  have h2 : 2 ^ (idx + 1) ≤ 2 ^ T.m := Nat.pow_le_pow_right (by omega) hidx
  exact ⟨h1, lt_of_lt_of_le h1 h2⟩

theorem sizeInv_step (φ : Formula ℕ) (input : List Bool) {s : MState} (hs : SizeInv φ s)
    (choice : Bool) : SizeInv φ (abbMachine.step input s choice) := by
  by_cases hhalt : abbMachine.halted s = true
  · unfold NondeterministicQueryMachine.step; simp only [hhalt, ↓reduceIte]; exact hs
  · rcases hs with ⟨ht, hna, hph, hcur, hfNew, hfNext, hcl, hidx, hp1, hp4, hp8, hp89, hp13,
      hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
    have hpos : 0 < s.numAtoms := by rw [hna]; exact Nat.two_pow_pos _
    have hph_lt : s.ctrl.phase < 14 := by
      rw [abbMachine_halted_iff] at hhalt; omega
    rw [abbMachine_step_of_lt14 input s choice hph_lt]
    match hpc : s.ctrl.phase with
    | 0 =>
      change SizeInv φ (stepPhase0 s choice)
      dsimp only [SizeInv, stepPhase0]
      refine ⟨ht, hna, by decide, hcur, hpos, hfNext, hcl, Nat.zero_le _,
        fun _ => ⟨Nat.zero_le _, by simp⟩, by omega, by omega, by omega, by omega,
        hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
    | 1 =>
      change SizeInv φ (stepPhase1 s choice)
      dsimp only [stepPhase1]
      by_cases hlt : s.ctrl.idx < s.table.m
      · simp only [hlt, ↓reduceIte, SizeInv]
        have ⟨h1, h2⟩ := sizeInv_step_guess ht hlt (hp1 hpc).2 choice
        refine ⟨ht, hna, by omega, hcur, hna ▸ h2, hfNext, hcl, by omega,
          fun _ => ⟨by omega, h1⟩, by omega, by omega, by omega, by omega,
          hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
      · simp only [hlt, ↓reduceIte, SizeInv]
        refine ⟨ht, hna, by decide, hcur, hfNew, hfNext, hcl, Nat.zero_le _,
          by omega, by omega, by omega, by omega, by omega,
          hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
    | 2 =>
      change SizeInv φ (stepPhase2 s)
      dsimp only [stepPhase2, rejectState]
      split_ifs <;>
        (dsimp only [SizeInv]
         refine ⟨ht, hna, by omega, hcur, hfNew, hfNext, hcl, by omega,
           by omega, by omega, by omega, by omega, by omega,
           ?_, ?_, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩)
      all_goals first
        | exact hSl | exact hSb
        | (rw [List.length_set]; exact hSl)
        | exact mem_set_le_one hSb le_rfl
    | 3 =>
      change SizeInv φ (stepPhase3 s choice)
      dsimp only [stepPhase3, rejectState]
      split_ifs <;>
        (dsimp only [SizeInv]
         refine ⟨ht, hna, by omega, by omega, by omega, hfNext, by omega, by omega,
           by omega, fun h => by first | (exfalso; omega) | exact ⟨Nat.zero_le _, by simp⟩,
           by omega, by omega, by omega,
           hSl, hSb, ?_, ?_, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩)
      all_goals first | exact hS0l | exact hS0b | exact hSl | exact hSb
    | 4 =>
      change SizeInv φ (stepPhase4 s choice)
      dsimp only [stepPhase4]
      by_cases hlt : s.ctrl.idx < s.table.m
      · simp only [hlt, ↓reduceIte, SizeInv]
        have ⟨h1, h2⟩ := sizeInv_step_guess ht hlt (hp4 hpc).2 choice
        refine ⟨ht, hna, by omega, hcur, hna ▸ h2, hfNext, hcl, by omega,
          by omega, fun _ => ⟨by omega, h1⟩, by omega, by omega, by omega,
          hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
      · simp only [hlt, ↓reduceIte, SizeInv]
        refine ⟨ht, hna, by decide, hcur, hfNew, hfNext, hcl, Nat.zero_le _,
          by omega, by omega, by omega, by omega, by omega,
          hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
    | 5 =>
      change SizeInv φ (stepPhase5 s)
      dsimp only [stepPhase5, rejectState]
      split_ifs <;>
        (dsimp only [SizeInv]
         refine ⟨ht, hna, by omega, by omega, hfNew, hfNext, hcl, by omega,
           by omega, by omega, by omega, by omega, by omega,
           hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩)
    | 6 =>
      change SizeInv φ (stepPhase6 s)
      dsimp only [stepPhase6]
      split_ifs with hlt
      · dsimp only [SizeInv]
        refine ⟨ht, hna, by omega, by omega, hfNew, hfNext, hcl, hidx,
          by omega, by omega, by omega, by omega, by omega, hSl, hSb, hS0l, hS0b,
          by rw [List.length_set]; exact hSnl, mem_set_le_one hSnb (Nat.zero_le 1),
          hUl, hUb, by rw [List.length_set]; exact hUnl, mem_set_le_one hUnb (Nat.zero_le 1)⟩
      · dsimp only [SizeInv]
        refine ⟨ht, hna, by decide, by omega, hfNew, hfNext, hcl, hidx,
          by omega, by omega, by omega, by omega, by omega, hSl, hSb, hS0l, hS0b,
          by rw [List.length_set]; exact hSnl, mem_set_le_one hSnb le_rfl,
          hUl, hUb, hUnl, hUnb⟩
    | 7 =>
      change SizeInv φ (stepPhase7 s)
      dsimp only [stepPhase7]
      by_cases hcur_lt : s.ctrl.curAtom < s.numAtoms
      · simp only [hcur_lt, ↓reduceIte]
        by_cases hzero : s.bufs.S.getD s.ctrl.curAtom 0 = 0
        · simp only [hzero, ↓reduceIte, SizeInv]
          refine ⟨ht, hna, by omega, by omega, hfNew, hfNext, hcl, hidx,
            by omega, by omega, by omega, by omega, by omega,
            hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
        · simp only [hzero, ↓reduceIte, SizeInv]
          refine ⟨ht, hna, by decide, by omega, hfNew, hpos, hcl, Nat.zero_le _,
            by omega, by omega, fun _ => ⟨Nat.zero_le _, by simp⟩,
            fun _ => hcur_lt, by omega,
            hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
      · simp only [hcur_lt, ↓reduceIte]
        by_cases hloop : (s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl)) = true
        · have hcl_lt : s.ctrl.clIdx < s.table.numCl := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hloop
            exact hloop.2
          simp only [hloop, ↓reduceIte, SizeInv]
          refine ⟨ht, hna, by decide, Nat.zero_le _, hfNew, hfNext, hcl, hidx,
            by omega, by omega, by omega, by omega, fun _ => hcl_lt,
            hSnl, hSnb, hS0l, hS0b, hSnl, hSnb, hUnl, hUnb, hUnl, hUnb⟩
        · have hloop' : (s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl)) = false :=
            Bool.eq_false_iff.mpr hloop
          simp only [hloop', Bool.false_eq_true, ↓reduceIte, SizeInv]
          refine ⟨ht, hna, by decide, Nat.zero_le _, hfNew, hfNext, hcl, hidx,
            by omega, by omega, by omega, by omega, by omega,
            hSnl, hSnb, hS0l, hS0b, hSnl, hSnb, hUnl, hUnb, hUnl, hUnb⟩
    | 8 =>
      change SizeInv φ (stepPhase8 s choice)
      dsimp only [stepPhase8]
      have hcur_lt : s.ctrl.curAtom < s.numAtoms := hp89 (Or.inl hpc)
      by_cases hlt : s.ctrl.idx < s.table.m
      · simp only [hlt, ↓reduceIte, SizeInv]
        have ⟨h1, h2⟩ := sizeInv_step_guess ht hlt (hp8 hpc).2 choice
        refine ⟨ht, hna, by omega, hcur, hfNew, hna ▸ h2, hcl, by omega,
          by omega, by omega, fun _ => ⟨by omega, h1⟩, fun _ => hcur_lt, by omega,
          hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
      · simp only [hlt, ↓reduceIte, SizeInv]
        refine ⟨ht, hna, by decide, hcur, hfNew, hfNext, hcl, Nat.zero_le _,
          by omega, by omega, by omega, fun _ => hcur_lt, by omega,
          hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
    | 9 =>
      change SizeInv φ (stepPhase9 s)
      dsimp only [stepPhase9, rejectState]
      have hcur_lt : s.ctrl.curAtom < s.numAtoms := hp89 (Or.inr hpc)
      split_ifs
      all_goals
        dsimp only [SizeInv]
        refine ⟨ht, hna, by omega, by omega, hfNew, hfNext, hcl, by omega,
          by omega, by omega, by omega, fun _ => by omega, by omega,
          hSl, hSb, hS0l, hS0b, ?_, ?_, hUl, hUb, ?_, ?_⟩
      all_goals first
        | exact hSnl | exact hSnb | exact hUnl | exact hUnb
        | (rw [List.length_set]; exact hSnl)
        | exact mem_set_le_one hSnb le_rfl
        | (rw [List.length_set]; exact hUnl)
        | exact mem_set_le_one hUnb le_rfl
    | 10 =>
      change SizeInv φ (stepPhase10 s)
      dsimp only [stepPhase10, rejectState, acceptState]
      split_ifs <;>
        (dsimp only [SizeInv]
         refine ⟨ht, hna, by omega, by omega, hfNew, hfNext, hcl, by omega,
           by omega, by omega, by omega, by omega, by omega,
           hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩)
    | 11 =>
      change SizeInv φ (stepPhase11 s)
      dsimp only [stepPhase11]
      split_ifs <;>
        (dsimp only [SizeInv]
         refine ⟨ht, hna, by omega, by omega, hfNew, hfNext, hcl, hidx,
           by omega, by omega, by omega, by omega, by omega,
           hSl, hSb, hS0l, hS0b, hSnl, hSnb, ?_, ?_, hUnl, hUnb⟩)
      all_goals first
        | exact hUl | exact hUb
        | (rw [List.length_set]; exact hUl)
        | exact mem_set_le_one hUb (by omega)
    | 12 =>
      change SizeInv φ (stepPhase12 s)
      dsimp only [stepPhase12, rejectState, acceptState]
      split_ifs <;>
        (dsimp only [SizeInv]
         refine ⟨ht, hna, by omega, by omega, hfNew, hfNext, hcl, hidx,
           by omega, by omega, by omega, by omega, by omega,
           hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩)
    | 13 =>
      change SizeInv φ (stepPhase13 s)
      dsimp only [stepPhase13]
      have hcl_lt : s.ctrl.clIdx < s.table.numCl := hp13 hpc
      split_ifs <;>
        (dsimp only [SizeInv]
         refine ⟨ht, hna, by omega, by omega, hfNew, hfNext, by omega, hidx,
           by omega, by omega, by omega, by omega, fun _ => by omega,
           hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩)
    | _ + 14 => omega

theorem sizeInv_run (φ : Formula ℕ) (choices : List Bool) :
    SizeInv φ ((abbMachine.withInit (startState φ)).run (encFormula φ) choices) := by
  rw [run_withInit]
  suffices ∀ s, SizeInv φ s → SizeInv φ (abbMachine.replay (encFormula φ) choices s) from
    this (startState φ) (sizeInv_startState φ)
  induction choices with
  | nil => intro s hs; exact hs
  | cons b bs ih =>
    intro s hs
    rw [replay_cons]
    exact ih _ (sizeInv_step φ (encFormula φ) hs b)

private theorem length_encList_bitvec {l : List ℕ} (hb : ∀ x ∈ l, x ≤ 1) :
    (encList encNat l).length ≤ 3 * l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := hb a (List.mem_cons_self ..)
    have htl := ih fun x hx => hb x (List.mem_cons_of_mem a hx)
    have hlen_a : (encNat a).length ≤ 1 := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr (by omega)
    simp only [length_encList, List.map_cons, List.sum_cons, List.length_cons] at htl ⊢
    omega

/-- Uniform `O(2 ^ (9 * n))` bound on the encoded length of every reachable state. -/
theorem abbMachine_size_bound :
    ∃ c : ℕ, ∀ (φ : Formula ℕ) (choices : List Bool),
      (encMState ((abbMachine.withInit (startState φ)).run (encFormula φ) choices)).length ≤
        c * 2 ^ (9 * (encFormula φ).length) := by
  obtain ⟨cT, dT, hTpoly⟩ := computableInPolyTime_compileClosure.polyBounded_length.exists_le
  obtain ⟨KT, hKT⟩ := exists_mul_two_pow_ge_pow dT
  refine ⟨2 * (cT * KT) + 2000, fun φ choices => ?_⟩
  have hinv := sizeInv_run φ choices
  set s := (abbMachine.withInit (startState φ)).run (encFormula φ) choices
  rcases hinv with ⟨ht, hna, hph, hcur, hfNew, hfNext, hcl, hidx, _, _, _, _, _,
    hSl, hSb, hS0l, hS0b, hSnl, hSnb, hUl, hUb, hUnl, hUnb⟩
  set n := (encFormula φ).length
  have hm : s.table.m ≤ 7 * n := ht ▸ compileClosure_m_le φ
  have hnc : s.table.numCl ≤ 2 * n := ht ▸ compileClosure_numCl_le φ
  have h2m_le : s.numAtoms ≤ 2 ^ (7 * n) := by
    rw [hna]; exact Nat.pow_le_pow_right (by omega) hm
  have hpow_mono : 2 ^ n ≤ 2 ^ (9 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow7_mono : 2 ^ (7 * n) ≤ 2 ^ (9 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_le : 1 ≤ 2 ^ (9 * n) := Nat.one_le_two_pow
  have hn_le : n ≤ 2 ^ (9 * n) := by
    have h2n : n + 1 ≤ 2 ^ n := by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    omega
  have hlen_tab : (encClosureTable s.table).length ≤ cT * KT * 2 ^ (9 * n) := by
    rw [ht]
    calc (encClosureTable (compileClosure φ)).length
        ≤ cT * (n + 1) ^ dT := hTpoly φ
      _ ≤ cT * (KT * 2 ^ n) := Nat.mul_le_mul_left cT (hKT n)
      _ = cT * KT * 2 ^ n := by ring
      _ ≤ cT * KT * 2 ^ (9 * n) := Nat.mul_le_mul_left _ hpow_mono
  have hlen_nat_of_le : ∀ x, x ≤ 2 ^ (7 * n) + 9 * n + 15 →
      (encNat x).length ≤ 7 * n + 10 := fun x hx => by
    rw [length_encNat_eq_size]
    refine Nat.size_le.mpr (lt_of_le_of_lt hx ?_)
    have h710 : 2 ^ (7 * n + 10) = 1024 * 2 ^ (7 * n) := by
      rw [pow_add, Nat.mul_comm]; norm_num
    have h7n : 7 * n + 1 ≤ 2 ^ (7 * n) := by
      have aux : ∀ k, k + 1 ≤ 2 ^ k := fun k => by
        induction k with | zero => simp | succ k ih => rw [pow_succ]; omega
      exact aux _
    omega
  have hlen_na := hlen_nat_of_le s.numAtoms (by omega)
  have hlen_ph := hlen_nat_of_le s.ctrl.phase (by omega)
  have hlen_cur := hlen_nat_of_le s.ctrl.curAtom (by omega)
  have hlen_fn := hlen_nat_of_le s.ctrl.fNew (by omega)
  have hlen_fx := hlen_nat_of_le s.ctrl.fNext (by omega)
  have hlen_cl := hlen_nat_of_le s.ctrl.clIdx (by omega)
  have hlen_ix := hlen_nat_of_le s.ctrl.idx (by omega)
  have hlen_S : (encList encNat s.bufs.S).length ≤ 3 * 2 ^ (9 * n) :=
    (length_encList_bitvec hSb).trans (by omega)
  have hlen_S0 : (encList encNat s.bufs.S0).length ≤ 3 * 2 ^ (9 * n) :=
    (length_encList_bitvec hS0b).trans (by omega)
  have hlen_Sn : (encList encNat s.bufs.Snext).length ≤ 3 * 2 ^ (9 * n) :=
    (length_encList_bitvec hSnb).trans (by omega)
  have hlen_U : (encList encNat s.bufs.U).length ≤ 3 * 2 ^ (9 * n) :=
    (length_encList_bitvec hUb).trans (by omega)
  have hlen_Un : (encList encNat s.bufs.Unext).length ≤ 3 * 2 ^ (9 * n) :=
    (length_encList_bitvec hUnb).trans (by omega)
  have hlen_ctrl : (encMCtrl s.ctrl).length ≤ 14 * (7 * n + 10) + 10 := by
    simp only [encMCtrl_apply, encMCtrlFields, length_encPair]
    omega
  have hlen_flags : (encMFlags s.flags).length ≤ 20 := by
    simp only [encMFlags_apply, encMFlagsFields, length_encPair, encBool_apply,
      List.length_singleton]
    omega
  have hlen_bufs : (encMBufs s.bufs).length ≤ 30 * 2 ^ (9 * n) + 10 := by
    simp only [encMBufs_apply, encMBufsFields, length_encPair]
    omega
  simp only [encMState_apply, encMStateFields, length_encPair]
  have hf1 : (2 * (cT * KT) + 2000) * 2 ^ (9 * n) =
      2 * (cT * KT * 2 ^ (9 * n)) + 2000 * 2 ^ (9 * n) := by ring
  rw [hf1]
  omega

end Papers.arxiv_0912_3429
