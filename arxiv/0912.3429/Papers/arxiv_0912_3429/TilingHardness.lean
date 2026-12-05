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

public import Papers.arxiv_0912_3429.TilingGadget
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime

/-!
# EXPSPACE-Hardness of the Exponential-Corridor Tiling Problem

This module proves unconditionally under standard Lean axioms that the exponential-corridor
tiling problem (`ExpCorridorTiling`) is `EXPSPACE`-hard under polynomial-time many-one
reductions, providing the foundation cited in Section 4 of Montanari, Puppis, Sala, and
Sciavicco (`arXiv:0912.3429`, citing van Emde Boas, *The Convenience of Tilings*).

## Main results

* `Papers.arxiv_0912_3429.expCorridorTiling_expspaceHard`:
  `Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE encTiling ExpCorridorTiling`.

## References

* P. van Emde Boas, *The convenience of tilings*, Complexity, Logic, and Recursion Theory,
  Lecture Notes in Pure and Applied Mathematics 187, 1997, pp. 331–363.
* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing Turing.MultiTapeTM Cslib.Complexity

namespace TilingHardness

section FixedTM

variable {k : ℕ} {State : Type} [Fintype State]
variable (tm : MultiTapeTM k Bool State)

/-- Exact `FixedPart` snapshot of configuration `cfg` at clock value `clk < 2^K` and interior
row index `r < K` (corresponding to corridor row `y = r + 1`). -/
private noncomputable def snapshotFP (w : List Bool) (K : ℕ) (clk : ℕ)
    (cfg : Cfg k Bool State w) (r : ℕ) : FixedPart k State :=
  let act := cfg.state.map fun q => tm.tr q cfg.inputSymbol cfg.workTapeSymbols
  let mv (i : Fin k) : SignType := match act with | none => 0 | some a => (a.workTapes i).2
  { q := cfg.state
    out := OutSt.ofList cfg.output
    readWork := cfg.workTapeSymbols
    isZero := decide (clk = 0)
    isMax := decide (clk + 1 = 2 ^ K)
    isRow1 := decide (r = 0)
    clkBit := clk.testBit r
    carryIn := decide (clk % 2 ^ r = 2 ^ r - 1)
    allZeroBelow := decide (clk % 2 ^ (r + 1) = 0)
    allOneBelow := decide (clk % 2 ^ (r + 1) = 2 ^ (r + 1) - 1)
    symPos := fun i => cfg.workTapes i (r : ℤ)
    symNeg := fun i => cfg.workTapes i (-(r + 1 : ℤ))
    headPos := fun i => decide (cfg.workTapePos i = (r : ℤ))
    headNeg := fun i => decide (cfg.workTapePos i = -(r + 1 : ℤ))
    seen := fun i => decide (-(r + 1 : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ (r : ℤ))
    inFromBelowPos := fun i =>
      decide (0 < r ∧ cfg.workTapePos i = ((r - 1 : ℕ) : ℤ) ∧ mv i = .pos)
    inFromBelowNeg := fun i =>
      decide (0 < r ∧ cfg.workTapePos i = -((r : ℕ) : ℤ) ∧ mv i = .neg)
    inFromAbovePos := fun i =>
      decide (r + 1 < K ∧ cfg.workTapePos i = ((r + 1 : ℕ) : ℤ) ∧ mv i = .neg)
    inFromAboveNeg := fun i =>
      decide (r + 1 < K ∧ cfg.workTapePos i = -((r + 2 : ℕ) : ℤ) ∧ mv i = .pos) }

/-- Forward direction: if `tm` accepts `w` within space `s` and time `T < 2^K` with `s + 2 ≤ K`,
then `buildInstance tm d C₀ w` has a valid exponential-corridor tiling. -/
private theorem hasTiling_of_accepts {d C₀ : ℕ} {w : List Bool} {s T : ℕ}
    (hHpos : 0 < w.length ^ d + w.length + C₀)
    (hKge : 2 ≤ 2 ^ (w.length ^ d + w.length + C₀) - 2)
    (hsK : s + 2 ≤ 2 ^ (w.length ^ d + w.length + C₀) - 2)
    (hcomp : tm.ComputesInTimeAndSpace w [true] T s) :
    (buildInstance tm d C₀ w).HasTiling := by
  let n := w.length ^ d + w.length + C₀
  let H := 2 ^ n
  let K := H - 2
  have hKdef : K = 2 ^ (w.length ^ d + w.length + C₀) - 2 := rfl
  have hHdef : H = 2 ^ (w.length ^ d + w.length + C₀) := rfl
  rw [← hKdef] at hKge hsK
  have hH_eq : K + 2 = H := by dsimp only [K]; omega
  have hKpos : 0 < K := by omega
  have h2Kpos : 0 < 2 ^ K := Nat.two_pow_pos K
  have h2K_ge : 4 ≤ 2 ^ K :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hKge)
  let cfgAt (t : ℕ) : Cfg k Bool State w := tm.runFrom (tm.initCfg w) t
  have hcfg_succ : ∀ t, cfgAt (t + 1) = tm.step (cfgAt t) := fun t =>
    tm.runFrom_succ (tm.initCfg w) t
  have hcfg_head_bound : ∀ t i, ((cfgAt t).workTapePos i).natAbs ≤ s :=
    fun t i => natAbs_workTapePos_le_space tm w s hcomp.2.2 t i
  have hcfg_halt_out : ∀ t, (cfgAt t).state = none → (cfgAt t).output = [true] := by
    intro t ht
    obtain ⟨u, hu, hout⟩ := hcomp.1
    have heq : cfgAt t = cfgAt u := by
      rcases le_total u t with hle | hle
      · exact tm.runFrom_eq_of_halt _ hle hu
      · exact (tm.runFrom_eq_of_halt _ hle ht).symm
    exact heq ▸ hout
  have hnum_pos : 0 < (buildInstance tm d C₀ w).numTiles := by
    rw [buildInstance_numTiles]; omega
  have hbot_lt : (buildInstance tm d C₀ w).bottomTile < (buildInstance tm d C₀ w).numTiles := by
    rw [buildInstance_bottomTile, buildInstance_numTiles]; omega
  have htop_lt : (buildInstance tm d C₀ w).topTile < (buildInstance tm d C₀ w).numTiles := by
    rw [buildInstance_topTile, buildInstance_numTiles]; omega
  have h0_lt : 0 < (buildInstance tm d C₀ w).numTiles := hnum_pos
  have h1_lt : 1 < (buildInstance tm d C₀ w).numTiles := by
    rw [buildInstance_numTiles]; omega
  have hHpos' : 0 < (buildInstance tm d C₀ w).heightExp := by
    rw [buildInstance_heightExp]; exact hHpos
  have hfp_lt : ∀ (pos : Fin (w.length + 2)) (fp : FixedPart k State),
      tileIdx pos.val fp < (buildInstance tm d C₀ w).numTiles := by
    intro pos fp
    rw [buildInstance_numTiles]
    exact tileIdx_lt_numTiles pos fp
  rw [TilingInstance.hasTiling_iff]
  refine ⟨hnum_pos, hbot_lt, htop_lt, hHpos', ?_⟩
  let tileAt (x : ℕ) (y : Fin (2 ^ (buildInstance tm d C₀ w).heightExp)) :
      Fin (buildInstance tm d C₀ w).numTiles :=
    if y.val = 0 then ⟨0, h0_lt⟩
    else if y.val = H - 1 then ⟨1, h1_lt⟩
    else
      let clk := x % 2 ^ K
      let cfg := cfgAt clk
      let fp := snapshotFP tm w K clk cfg (y.val - 1)
      ⟨tileIdx cfg.inputPos.val fp, hfp_lt cfg.inputPos fp⟩
  have hvalidTile : ∀ clk r, validTile tm (snapshotFP tm w K clk (cfgAt clk) r) := by
    intro clk r
    rw [validTile_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hq
      simp only [snapshotFP] at hq ⊢
      exact (OutSt.ofList_eq_oneTrue_iff _).mpr (hcfg_halt_out clk hq)
    · intro hz
      have hclk0 : clk = 0 := by simpa [snapshotFP] using hz
      subst hclk0
      have hinit : cfgAt 0 = Cfg.init tm.q₀ w := rfl
      refine ⟨rfl, OutSt.ofList_empty, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i => ?_⟩
      simp only [snapshotFP, hinit, Cfg.init]
      constructor
      · apply Bool.eq_iff_iff.mpr; simp [eq_comm]
      · simp; omega
    · intro i
      simp only [snapshotFP, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · intro i hp
      have heq : (cfgAt clk).workTapePos i = (r : ℤ) := by simpa [snapshotFP] using hp
      simp [snapshotFP, Cfg.workTapeSymbols, heq]
    · intro i hn
      have heq : (cfgAt clk).workTapePos i = -(r + 1 : ℤ) := by simpa [snapshotFP] using hn
      simp [snapshotFP, Cfg.workTapeSymbols, heq]
  have hstepAct_eq : ∀ clk r,
      stepAct tm (symOf w (cfgAt clk).inputPos.val) (snapshotFP tm w K clk (cfgAt clk) r) =
        (cfgAt clk).state.map fun q =>
          tm.tr q (cfgAt clk).inputSymbol (cfgAt clk).workTapeSymbols := by
    intro clk r
    rw [stepAct_eq]
    simp [snapshotFP, symOf_eq_inputSymbol]
  refine ⟨tileAt, ?_, ?_, ?_, ?_⟩
  · intro x; simp [tileAt, buildInstance_bottomTile]
  · intro x
    have hH' : 2 ^ (buildInstance tm d C₀ w).heightExp = H := by
      rw [buildInstance_heightExp]
    have hne : H - 1 ≠ 0 := by omega
    simp [tileAt, buildInstance_topTile, hH', hne]
  · intro x y
    have hyLt : y.val < H := by simpa [buildInstance_heightExp] using y.isLt
    by_cases hy0 : y.val = 0
    · simp only [tileAt, hy0, ↓reduceIte]
      exact (mem_horiz_iff tm d C₀ w 0 0).mpr (Or.inl ⟨rfl, rfl⟩)
    · by_cases hytop : y.val = H - 1
      · have hHne : H - 1 ≠ 0 := by omega
        simp only [tileAt, hytop, hHne, ↓reduceIte]
        exact (mem_horiz_iff tm d C₀ w 1 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · simp only [tileAt, hy0, hytop, ↓reduceIte]
        rw [mem_horiz_iff]
        right; right
        let clk := x % 2 ^ K
        let clk' := (x + 1) % 2 ^ K
        let r := y.val - 1
        have hrK : r < K := by omega
        have hclk_lt : clk < 2 ^ K := Nat.mod_lt x h2Kpos
        have hclk'_eq : clk' = if clk + 1 = 2 ^ K then 0 else clk + 1 := by
          dsimp only [clk, clk']
          by_cases hmax : x % 2 ^ K + 1 = 2 ^ K
          · simp only [hmax, ↓reduceIte]
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ K), hmax, Nat.mod_self]
          · simp only [hmax, ↓reduceIte]
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ K),
              Nat.mod_eq_of_lt (by omega)]
        refine ⟨(cfgAt clk).inputPos,
          snapshotFP tm w K clk (cfgAt clk) r,
          snapshotFP tm w K clk' (cfgAt clk') r, rfl, ?_, ?_⟩
        · congr 1
          by_cases hmax : clk + 1 = 2 ^ K
          · have hclk'0 : clk' = 0 := by rw [hclk'_eq]; simp [hmax]
            have hmaxT : (snapshotFP tm w K clk (cfgAt clk) r).isMax = true := by
              simp [snapshotFP, hmax]
            simp only [hmaxT, ↓reduceIte]
            change (cfgAt clk').inputPos.val = 1
            rw [hclk'0]; rfl
          · have hclk'1 : clk' = clk + 1 := by rw [hclk'_eq]; simp [hmax]
            have hmaxF : (snapshotFP tm w K clk (cfgAt clk) r).isMax = false := by
              simp [snapshotFP, hmax]
            simp only [hmaxF, Bool.false_eq_true, ↓reduceIte]
            change (cfgAt clk').inputPos.val = _
            rw [hclk'1, hcfg_succ, inDir_eq, hstepAct_eq]
            cases hq : (cfgAt clk).state with
            | none => rw [tm.step_of_halt hq]; simp
            | some q => rw [tm.step_of_state hq]; simp [Action.apply]
        · rw [validHoriz_iff]
          refine ⟨hvalidTile clk r, hvalidTile clk' r, rfl, ?_, ?_⟩
          · have hbit : clk'.testBit r = (clk + 1).testBit r := by
              by_cases hmax : clk + 1 = 2 ^ K
              · have hclk'0 : clk' = 0 := by rw [hclk'_eq]; simp [hmax]
                rw [hclk'0, hmax, Nat.zero_testBit, Nat.testBit_two_pow]
                simp [show K ≠ r by omega]
              · rw [hclk'_eq]; simp [hmax]
            simp only [snapshotFP]
            rw [hbit, testBit_add_one]
          · by_cases hmax : clk + 1 = 2 ^ K
            · have hclk'0 : clk' = 0 := by rw [hclk'_eq]; simp [hmax]
              simp [snapshotFP, hmax, hclk'0]
            · have hclk'1 : clk' = clk + 1 := by rw [hclk'_eq]; simp [hmax]
              have hmaxF : (snapshotFP tm w K clk (cfgAt clk) r).isMax = false := by
                simp [snapshotFP, hmax]
              simp only [hmaxF, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by simp [snapshotFP, hclk'1], ?_, ?_, ?_, ?_, ?_, ?_⟩
              · change (cfgAt clk').state = _
                rw [hclk'1, hcfg_succ, nextQ_eq, hstepAct_eq]
                cases hq : (cfgAt clk).state with
                | none => rw [tm.step_of_halt hq]; simp [hq]
                | some q => rw [tm.step_of_state hq]; simp [Action.apply]
              · change OutSt.ofList (cfgAt clk').output = _
                rw [hclk'1, hcfg_succ, nextOut_eq, hstepAct_eq]
                cases hq : (cfgAt clk).state with
                | none => rw [tm.step_of_halt hq]; simp [snapshotFP]
                | some q =>
                  rw [tm.step_of_state hq]
                  simp [snapshotFP, Action.apply, OutSt.ofList_append_toList]
              · intro i
                change (cfgAt clk').workTapes i (r : ℤ) = _
                rw [hclk'1, hcfg_succ, workWrite_eq, hstepAct_eq]
                cases hq : (cfgAt clk).state with
                | none => rw [tm.step_of_halt hq]; simp [snapshotFP]
                | some q =>
                  rw [tm.step_of_state hq]
                  simp only [hq, Option.map_some, snapshotFP, Action.apply, decide_eq_true_eq]
                  cases hwr :
                    ((tm.tr q (cfgAt clk).inputSymbol (cfgAt clk).workTapeSymbols).workTapes i).1
                  with
                  | none => simp
                  | some sym' =>
                    dsimp only
                    by_cases hp : (cfgAt clk).workTapePos i = (r : ℤ)
                    · simp only [hp, ↓reduceIte, Function.update_self]
                    · simp only [hp, ↓reduceIte, Function.update_of_ne (Ne.symm hp)]
              · intro i
                change (cfgAt clk').workTapes i (-(r + 1 : ℤ)) = _
                rw [hclk'1, hcfg_succ, workWrite_eq, hstepAct_eq]
                cases hq : (cfgAt clk).state with
                | none => rw [tm.step_of_halt hq]; simp [snapshotFP]
                | some q =>
                  rw [tm.step_of_state hq]
                  simp only [hq, Option.map_some, snapshotFP, Action.apply, decide_eq_true_eq]
                  cases hwr :
                    ((tm.tr q (cfgAt clk).inputSymbol (cfgAt clk).workTapeSymbols).workTapes i).1
                  with
                  | none => simp
                  | some sym' =>
                    dsimp only
                    by_cases hp : (cfgAt clk).workTapePos i = -(r + 1 : ℤ)
                    · simp only [hp, ↓reduceIte, Function.update_self]
                    · simp only [hp, ↓reduceIte]
                      exact Function.update_of_ne (Ne.symm hp) sym' ((cfgAt clk).workTapes i)
              · intro i
                set dir : SignType := match (cfgAt clk).state.map fun q =>
                    tm.tr q (cfgAt clk).inputSymbol (cfgAt clk).workTapeSymbols with
                    | none => .zero
                    | some a => (a.workTapes i).2
                have hmv_eq : workMove tm (symOf w (cfgAt clk).inputPos.val)
                    (snapshotFP tm w K clk (cfgAt clk) r) i = dir := by
                  rw [workMove_eq, hstepAct_eq]; rfl
                have hstep_pos : (tm.step (cfgAt clk)).workTapePos i =
                    (cfgAt clk).workTapePos i + (dir.cast : ℤ) := by
                  cases hq : (cfgAt clk).state with
                  | none => rw [tm.step_of_halt hq]; simp [dir, hq, SignType.cast]
                  | some q => rw [tm.step_of_state hq]; simp [dir, hq, Action.apply]
                change decide ((cfgAt clk').workTapePos i = (r : ℤ)) = _
                rw [hmv_eq, hclk'1, hcfg_succ, hstep_pos]
                simp only [snapshotFP]
                have hbd := hcfg_head_bound clk i
                have hdir_eq : (match (cfgAt clk).state.map fun q =>
                    tm.tr q (cfgAt clk).inputSymbol (cfgAt clk).workTapeSymbols with
                    | none => (0 : SignType)
                    | some a => (a.workTapes i).2) = dir := rfl
                simp only [hdir_eq]
                cases dir with
                | zero =>
                  apply Bool.eq_iff_iff.mpr; simp [SignType.cast]
                | neg =>
                  apply Bool.eq_iff_iff.mpr
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                    reduceCtorEq, and_true, and_false, or_false, false_or]
                  simp only [SignType.cast]
                  exact ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
                | pos =>
                  apply Bool.eq_iff_iff.mpr
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                    reduceCtorEq, and_true, and_false, or_false, false_or]
                  simp only [SignType.cast]
                  rcases r with _ | r'
                  · exact ⟨fun h => Or.inr ⟨rfl, by omega⟩,
                      fun h => by rcases h with h | h <;> omega⟩
                  · exact ⟨fun h => Or.inl ⟨Nat.zero_lt_succ _, by omega⟩,
                      fun h => by rcases h with h | h <;> omega⟩
              · intro i
                set dir : SignType := match (cfgAt clk).state.map fun q =>
                    tm.tr q (cfgAt clk).inputSymbol (cfgAt clk).workTapeSymbols with
                    | none => .zero
                    | some a => (a.workTapes i).2
                have hmv_eq : workMove tm (symOf w (cfgAt clk).inputPos.val)
                    (snapshotFP tm w K clk (cfgAt clk) r) i = dir := by
                  rw [workMove_eq, hstepAct_eq]; rfl
                have hstep_pos : (tm.step (cfgAt clk)).workTapePos i =
                    (cfgAt clk).workTapePos i + (dir.cast : ℤ) := by
                  cases hq : (cfgAt clk).state with
                  | none => rw [tm.step_of_halt hq]; simp [dir, hq, SignType.cast]
                  | some q => rw [tm.step_of_state hq]; simp [dir, hq, Action.apply]
                change decide ((cfgAt clk').workTapePos i = -(r + 1 : ℤ)) = _
                rw [hmv_eq, hclk'1, hcfg_succ, hstep_pos]
                simp only [snapshotFP]
                have hbd := hcfg_head_bound clk i
                have hdir_eq : (match (cfgAt clk).state.map fun q =>
                    tm.tr q (cfgAt clk).inputSymbol (cfgAt clk).workTapeSymbols with
                    | none => (0 : SignType)
                    | some a => (a.workTapes i).2) = dir := rfl
                simp only [hdir_eq]
                cases dir with
                | zero =>
                  apply Bool.eq_iff_iff.mpr; simp [SignType.cast]
                | neg =>
                  apply Bool.eq_iff_iff.mpr
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                    reduceCtorEq, and_true, and_false, or_false, false_or]
                  simp only [SignType.cast]
                  rcases r with _ | r'
                  · exact ⟨fun h => Or.inr ⟨rfl, by omega⟩,
                      fun h => by rcases h with h | h <;> omega⟩
                  · exact ⟨fun h => Or.inl ⟨Nat.zero_lt_succ _, by omega⟩,
                      fun h => by rcases h with h | h <;> omega⟩
                | pos =>
                  apply Bool.eq_iff_iff.mpr
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                    reduceCtorEq, and_true, and_false, or_false, false_or]
                  simp only [SignType.cast]
                  exact ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
  · intro x y hy
    have hyLt : y + 1 < H := by rwa [buildInstance_heightExp] at hy
    let clk := x % 2 ^ K
    have hclk_lt : clk < 2 ^ K := Nat.mod_lt x h2Kpos
    by_cases hy0 : y = 0
    · subst hy0
      have h1ne : (1 : ℕ) ≠ H - 1 := by omega
      simp only [tileAt, ↓reduceIte, h1ne]
      rw [mem_vert_iff]
      left
      refine ⟨rfl, (cfgAt clk).inputPos, snapshotFP tm w K clk (cfgAt clk) 0, rfl, ?_⟩
      rw [validBot_iff]
      refine ⟨hvalidTile clk 0, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hz
        have hclk0 : clk = 0 := by simpa [snapshotFP] using hz
        rw [hclk0]; rfl
      · simp [snapshotFP, Nat.mod_one]
      · simp only [snapshotFP, testBit_eq_mod_div]
        rcases Nat.mod_two_eq_zero_or_one clk with h | h <;> simp [h]
      · simp only [snapshotFP, testBit_eq_mod_div]
        rcases Nat.mod_two_eq_zero_or_one clk with h | h <;> simp [h]
      · intro i
        apply Bool.eq_iff_iff.mpr
        simp only [snapshotFP, Nat.cast_zero, zero_add, decide_eq_true_eq, Bool.or_eq_true]
        omega
      · intro i; simp [snapshotFP]
    · by_cases hyK : y + 1 = H - 1
      · have hyne : y ≠ H - 1 := by omega
        have hy1 : y - 1 = K - 1 := by omega
        have hHne : H - 1 ≠ 0 := by omega
        simp only [tileAt, hy0, hyne, hyK, hHne, ↓reduceIte, hy1]
        rw [mem_vert_iff]
        right; left
        refine ⟨rfl, (cfgAt clk).inputPos, snapshotFP tm w K clk (cfgAt clk) (K - 1), rfl, ?_⟩
        rw [validTop_iff]
        have hK1 : K - 1 + 1 = K := by omega
        refine ⟨hvalidTile clk (K - 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [snapshotFP, hK1, Nat.mod_eq_of_lt hclk_lt]
        · simp only [snapshotFP, hK1, Nat.mod_eq_of_lt hclk_lt]
          apply Bool.eq_iff_iff.mpr; simp; omega
        · intro i
          have hbd := hcfg_head_bound clk i
          simp only [snapshotFP, decide_eq_true_eq]
          omega
        · intro i
          simp only [snapshotFP, hK1, lt_self_iff_false, false_and, decide_false, and_self]
        · intro i
          have hbd := hcfg_head_bound clk i
          simp only [snapshotFP, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not]
          left; omega
        · intro i
          have hbd := hcfg_head_bound clk i
          simp only [snapshotFP, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not]
          left; omega
      · have hyne : y ≠ H - 1 := by omega
        have hy1ne : y + 1 ≠ H - 1 := hyK
        let r := y - 1
        have hr1 : y + 1 - 1 = r + 1 := by omega
        have hrK : r + 1 < K := by omega
        simp only [tileAt, hy0, hyne, Nat.add_eq_zero_iff, one_ne_zero, and_false, hy1ne,
          ↓reduceIte, hr1]
        rw [mem_vert_iff]
        right; right
        refine ⟨(cfgAt clk).inputPos,
          snapshotFP tm w K clk (cfgAt clk) r,
          snapshotFP tm w K clk (cfgAt clk) (r + 1), rfl, rfl, ?_⟩
        rw [validVert_iff]
        refine ⟨hvalidTile clk r, hvalidTile clk (r + 1), by simp [snapshotFP],
          rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [snapshotFP, testBit_eq_mod_div]
          rw [mod_two_pow_succ clk r]
          have hpos := Nat.two_pow_pos r
          have hlt := Nat.mod_lt clk hpos
          apply Bool.eq_iff_iff.mpr
          rcases Nat.mod_two_eq_zero_or_one (clk / 2 ^ r) with h | h
          · simp [h, Nat.pow_succ]; omega
          · simp [h, Nat.pow_succ]; omega
        · simp only [snapshotFP, testBit_eq_mod_div]
          rw [mod_two_pow_succ clk (r + 1)]
          have hpos := Nat.two_pow_pos (r + 1)
          have hlt := Nat.mod_lt clk hpos
          apply Bool.eq_iff_iff.mpr
          rcases Nat.mod_two_eq_zero_or_one (clk / 2 ^ (r + 1)) with h | h
          · simp [h]
          · simp [h]
        · simp only [snapshotFP, testBit_eq_mod_div]
          rw [mod_two_pow_succ clk (r + 1)]
          have hpos := Nat.two_pow_pos (r + 1)
          have hlt := Nat.mod_lt clk hpos
          have hpow : 2 ^ (r + 1 + 1) = 2 ^ (r + 1) * 2 := by rw [Nat.pow_succ]
          apply Bool.eq_iff_iff.mpr
          rcases Nat.mod_two_eq_zero_or_one (clk / 2 ^ (r + 1)) with h | h
          · simp [h, hpow]; omega
          · simp [h, hpow]; omega
        · intro i
          simp only [snapshotFP, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
            decide_eq_false_iff_not]
          omega
        · intro i
          apply Bool.eq_iff_iff.mpr
          simp only [snapshotFP, decide_eq_true_eq, Bool.or_eq_true]
          omega
        · intro i
          apply Bool.eq_iff_iff.mpr
          rw [workMove_eq, hstepAct_eq]
          simp only [snapshotFP, Bool.and_eq_true, decide_eq_true_eq,
            Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
          rfl
        · intro i
          apply Bool.eq_iff_iff.mpr
          rw [workMove_eq, hstepAct_eq]
          simp only [snapshotFP, Bool.and_eq_true, decide_eq_true_eq,
            Nat.zero_lt_succ, true_and]
          push_cast; rfl
        · intro i
          apply Bool.eq_iff_iff.mpr
          rw [workMove_eq, hstepAct_eq]
          simp only [snapshotFP, Bool.and_eq_true, decide_eq_true_eq, hrK, true_and]
          push_cast; rfl
        · intro i
          apply Bool.eq_iff_iff.mpr
          rw [workMove_eq, hstepAct_eq]
          simp only [snapshotFP, Bool.and_eq_true, decide_eq_true_eq, hrK, true_and]
          constructor <;> intro h <;> exact ⟨by omega, h.2⟩

/-- Reverse direction: any valid exponential-corridor tiling of `buildInstance tm d C₀ w` forces
`tm` to accept `w` (assuming `tm` decides `w` within `T < 2^K` steps). -/
private theorem accepts_of_hasTiling {d C₀ : ℕ} {w : List Bool} {s T : ℕ} {out : Bool}
    (hKge : 2 ≤ 2 ^ (w.length ^ d + w.length + C₀) - 2)
    (hTK : T < 2 ^ (2 ^ (w.length ^ d + w.length + C₀) - 2))
    (hcomp : tm.ComputesInTimeAndSpace w [out] T s)
    (htil : (buildInstance tm d C₀ w).HasTiling) :
    out = true := by
  let n := w.length ^ d + w.length + C₀
  let H := 2 ^ n
  let K := H - 2
  have hKdef : K = 2 ^ (w.length ^ d + w.length + C₀) - 2 := rfl
  have hHdef : H = 2 ^ (buildInstance tm d C₀ w).heightExp := by
    rw [buildInstance_heightExp]
  rw [← hKdef] at hKge hTK
  have hKpos : 0 < K := by omega
  have h2K_ge : 4 ≤ 2 ^ K :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hKge)
  have hH_eq : K + 2 = H := by dsimp only [K]; omega
  rw [TilingInstance.hasTiling_iff] at htil
  obtain ⟨_, _, _, _, f, hfbot, hftop, hfH, hfV⟩ := htil
  rw [buildInstance_bottomTile] at hfbot
  rw [buildInstance_topTile] at hftop
  -- Every interior cell `(x, r + 1)` (`r < K`) decodes uniquely to `(pos, fp)`.
  have hint_ex : ∀ (x : ℕ) (r : ℕ) (hr : r < K),
      ∃ (pos : Fin (w.length + 2)) (fp : FixedPart k State),
        (f x ⟨r + 1, by rw [← hHdef]; omega⟩).val = tileIdx pos.val fp := by
    intro x r
    induction r with
    | zero =>
      intro _
      have hv := hfV x 0 (by rw [← hHdef]; omega)
      have h0 : (f x ⟨0, by rw [← hHdef]; omega⟩).val = 0 := hfbot x
      rw [h0, mem_vert_iff] at hv
      rcases hv with ⟨_, pos, fp, hb, _⟩ | ⟨_, pos, fp, ha, _⟩ | ⟨pos, fp₁, _, ha, _, _⟩
      · exact ⟨pos, fp, hb⟩
      · exfalso; have := two_le_tileIdx pos.val fp; omega
      · exfalso; have := two_le_tileIdx pos.val fp₁; omega
    | succ r ih =>
      intro hr
      obtain ⟨pos₀, fp₀, hlab₀⟩ := ih (by omega)
      have hv := hfV x (r + 1) (by rw [← hHdef]; omega)
      rw [hlab₀, mem_vert_iff] at hv
      rcases hv with ⟨h0, _⟩ | ⟨hb1, _⟩ | ⟨pos, fp₁, fp₂, _, hb, _⟩
      · exfalso; have := two_le_tileIdx pos₀.val fp₀; omega
      · exfalso
        have hv' := hfV x (r + 2) (by rw [← hHdef]; omega)
        rw [hb1, mem_vert_iff] at hv'
        rcases hv' with ⟨h10, _⟩ | ⟨_, pos', fp', ha', _⟩ | ⟨pos', fp₁', _, ha', _, _⟩
        · omega
        · have := two_le_tileIdx pos'.val fp'; omega
        · have := two_le_tileIdx pos'.val fp₁'; omega
      · exact ⟨pos, fp₂, hb⟩
  choose posAt fpAt htileAt using hint_ex
  -- Extract column-wide properties from `V`.
  have hbot_valid : ∀ x, validBot tm (decide ((posAt x 0 hKpos).val = 1)) (fpAt x 0 hKpos) := by
    intro x
    have hv := hfV x 0 (by rw [← hHdef]; omega)
    rw [hfbot x, htileAt x 0 hKpos, mem_vert_iff] at hv
    rcases hv with ⟨_, pos, fp, heq, hval⟩ | ⟨_, pos, fp, ha, _⟩ | ⟨pos, fp₁, _, ha, _, _⟩
    · obtain ⟨hp, hf⟩ := tileIdx_injective heq
      have hp' : posAt x 0 hKpos = pos := Fin.ext hp
      rw [hp', hf]; exact hval
    · exfalso; have := two_le_tileIdx pos.val fp; omega
    · exfalso; have := two_le_tileIdx pos.val fp₁; omega
  have hvert_valid : ∀ (x r : ℕ) (hr : r + 1 < K),
      posAt x (r + 1) hr = posAt x r (by omega) ∧
      validVert tm (symOf w (posAt x r (by omega)).val)
        (fpAt x r (by omega)) (fpAt x (r + 1) hr) := by
    intro x r hr
    have hv := hfV x (r + 1) (by rw [← hHdef]; omega)
    rw [htileAt x r (by omega), htileAt x (r + 1) hr, mem_vert_iff] at hv
    rcases hv with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨pos, fp₁, fp₂, ha, hb, hval⟩
    · exfalso; have := two_le_tileIdx (posAt x r (by omega)).val (fpAt x r (by omega)); omega
    · exfalso; have := two_le_tileIdx (posAt x (r + 1) hr).val (fpAt x (r + 1) hr); omega
    · obtain ⟨hp₁, hf₁⟩ := tileIdx_injective ha
      obtain ⟨hp₂, hf₂⟩ := tileIdx_injective hb
      have hp₁' : posAt x r (by omega) = pos := Fin.ext hp₁
      have hp₂' : posAt x (r + 1) hr = pos := Fin.ext hp₂
      rw [hp₁', hp₂', hf₁, hf₂]
      exact ⟨rfl, hval⟩
  have htop_valid : ∀ x,
      validTop tm (symOf w (posAt x (K - 1) (by omega)).val) (fpAt x (K - 1) (by omega)) := by
    intro x
    have hv := hfV x K (by rw [← hHdef]; omega)
    have hK1 : (⟨K, by rw [← hHdef]; omega⟩ : Fin (2 ^ (buildInstance tm d C₀ w).heightExp)) =
        ⟨(K - 1) + 1, by rw [← hHdef]; omega⟩ := by
      apply Fin.ext; dsimp; omega
    have hK2 : (⟨K + 1, by rw [← hHdef]; omega⟩ : Fin (2 ^ (buildInstance tm d C₀ w).heightExp)) =
        ⟨2 ^ (buildInstance tm d C₀ w).heightExp - 1,
          Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hK1, hK2, htileAt x (K - 1) (by omega), hftop x, mem_vert_iff] at hv
    rcases hv with ⟨h0, _⟩ | ⟨_, pos, fp, ha, hval⟩ | ⟨pos, _, fp₂, _, hb, _⟩
    · exfalso
      have := two_le_tileIdx (posAt x (K - 1) (by omega)).val (fpAt x (K - 1) (by omega)); omega
    · obtain ⟨hp, hf⟩ := tileIdx_injective ha
      have hp' : posAt x (K - 1) (by omega) = pos := Fin.ext hp
      rw [hp', hf]; exact hval
    · exfalso; have := two_le_tileIdx pos.val fp₂; omega
  have hhoriz_valid : ∀ (x r : ℕ) (hr : r < K),
      (posAt (x + 1) r hr).val =
        (if (fpAt x r hr).isMax = true then 1
         else (moveInputPos (posAt x r hr)
           (inDir tm (symOf w (posAt x r hr).val) (fpAt x r hr))).val) ∧
      validHoriz tm (symOf w (posAt x r hr).val) (fpAt x r hr) (fpAt (x + 1) r hr) := by
    intro x r hr
    have hh := hfH x ⟨r + 1, by rw [← hHdef]; omega⟩
    rw [htileAt x r hr, htileAt (x + 1) r hr, mem_horiz_iff] at hh
    rcases hh with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨pos, fp₁, fp₂, ha, hb, hval⟩
    · exfalso; have := two_le_tileIdx (posAt x r hr).val (fpAt x r hr); omega
    · exfalso; have := two_le_tileIdx (posAt x r hr).val (fpAt x r hr); omega
    · obtain ⟨hp₁, hf₁⟩ := tileIdx_injective ha
      obtain ⟨hp₂, hf₂⟩ := tileIdx_injective hb
      have hp₁' : posAt x r hr = pos := Fin.ext hp₁
      rw [hp₁', hf₁, hf₂]
      exact ⟨hp₂, hval⟩
  -- Global column values are independent of `r`.
  have hcol_const : ∀ (x r : ℕ) (hr : r < K),
      posAt x r hr = posAt x 0 hKpos ∧
      (fpAt x r hr).q = (fpAt x 0 hKpos).q ∧
      (fpAt x r hr).out = (fpAt x 0 hKpos).out ∧
      (fpAt x r hr).readWork = (fpAt x 0 hKpos).readWork ∧
      (fpAt x r hr).isZero = (fpAt x 0 hKpos).isZero ∧
      (fpAt x r hr).isMax = (fpAt x 0 hKpos).isMax ∧
      (fpAt x r hr).isRow1 = decide (r = 0) := by
    intro x r
    induction r with
    | zero =>
      intro _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ((validBot_iff _ _ _).mp (hbot_valid x)).2.1⟩
    | succ r ih =>
      intro hr
      obtain ⟨hp0, hq0, ho0, hrw0, hz0, hm0, _⟩ := ih (by omega)
      obtain ⟨hp, hv⟩ := hvert_valid x r hr
      rw [validVert_iff] at hv
      exact ⟨hp.trans hp0, hv.2.2.2.1.trans hq0, hv.2.2.2.2.1.trans ho0,
        hv.2.2.2.2.2.1.trans hrw0, hv.2.2.2.2.2.2.1.trans hz0,
        hv.2.2.2.2.2.2.2.1.trans hm0, by simp [hv.2.2.1]⟩
  -- Clock decoding for column `x`.
  let clkBits (x : ℕ) : Fin K → Bool := fun r => (fpAt x r.val r.isLt).clkBit
  let clkVal (x : ℕ) : ℕ := prefixClock K (clkBits x) K
  have hclk_invs : ∀ (x r : ℕ) (hr : r < K),
      (fpAt x r hr).carryIn = decide (prefixClock K (clkBits x) r = 2 ^ r - 1) ∧
      (fpAt x r hr).allZeroBelow = decide (prefixClock K (clkBits x) (r + 1) = 0) ∧
      (fpAt x r hr).allOneBelow = decide (prefixClock K (clkBits x) (r + 1) = 2 ^ (r + 1) - 1) := by
    intro x r
    induction r with
    | zero =>
      intro _
      have hb := (validBot_iff _ _ _).mp (hbot_valid x)
      refine ⟨by simp [prefixClock_zero, hb.2.2.2.1], ?_, ?_⟩
      · rw [hb.2.2.2.2.1, prefixClock_succ K (clkBits x) hKpos, prefixClock_zero]
        cases hcb : (fpAt x 0 hKpos).clkBit <;> simp [clkBits, hcb]
      · rw [hb.2.2.2.2.2.1, prefixClock_succ K (clkBits x) hKpos, prefixClock_zero]
        cases hcb : (fpAt x 0 hKpos).clkBit <;> simp [clkBits, hcb]
    | succ r ih =>
      intro hr
      obtain ⟨hc, hz, ho⟩ := ih (by omega)
      obtain ⟨_, hv⟩ := hvert_valid x r hr
      rw [validVert_iff] at hv
      have hpos := Nat.two_pow_pos r
      have hlt_r := prefixClock_lt K (clkBits x) r (by omega)
      have hlt_r1 := prefixClock_lt K (clkBits x) (r + 1) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [hv.2.2.2.2.2.2.2.2.1, hc, prefixClock_succ K (clkBits x) (by omega)]
        change (decide (prefixClock K (clkBits x) r = 2 ^ r - 1) && clkBits x ⟨r, by omega⟩) = _
        rw [Nat.pow_succ]
        apply Bool.eq_iff_iff.mpr
        cases hcb : clkBits x ⟨r, by omega⟩ <;> simp <;> omega
      · rw [hv.2.2.2.2.2.2.2.2.2.1, hz, prefixClock_succ K (clkBits x) hr]
        change (decide (prefixClock K (clkBits x) (r + 1) = 0) && !clkBits x ⟨r + 1, hr⟩) = _
        have hpos1 := Nat.two_pow_pos (r + 1)
        apply Bool.eq_iff_iff.mpr
        cases hcb : clkBits x ⟨r + 1, hr⟩ <;> simp
      · rw [hv.2.2.2.2.2.2.2.2.2.2.1, ho, prefixClock_succ K (clkBits x) hr]
        change (decide (prefixClock K (clkBits x) (r + 1) = 2 ^ (r + 1) - 1) &&
          clkBits x ⟨r + 1, hr⟩) = _
        have hpos1 := Nat.two_pow_pos (r + 1)
        rw [Nat.pow_succ]
        apply Bool.eq_iff_iff.mpr
        cases hcb : clkBits x ⟨r + 1, hr⟩ <;> simp <;> omega
  have hclk_flags : ∀ x,
      (fpAt x 0 hKpos).isZero = decide (clkVal x = 0) ∧
      (fpAt x 0 hKpos).isMax = decide (clkVal x = 2 ^ K - 1) := by
    intro x
    have htop := (validTop_iff _ _ _).mp (htop_valid x)
    have hc := hcol_const x (K - 1) (by omega)
    have hci := hclk_invs x (K - 1) (by omega)
    have hK1 : K - 1 + 1 = K := by omega
    rw [← hc.2.2.2.2.1, ← hc.2.2.2.2.2.1, ← htop.2.1, ← htop.2.2.1, hci.2.1, hci.2.2, hK1]
    exact ⟨rfl, rfl⟩
  have hclk_step : ∀ x,
      clkVal (x + 1) = if clkVal x = 2 ^ K - 1 then 0 else clkVal x + 1 := by
    intro x
    apply prefixClock_step K (clkBits x) (clkBits (x + 1)) _ K le_rfl
    intro r
    have hh := (validHoriz_iff _ _ _ _).mp (hhoriz_valid x r.val r.isLt).2
    have hc := (hclk_invs x r.val r.isLt).1
    simpa [clkBits, hc] using hh.2.2.2.1
  have hclk_mod : ∀ x t, clkVal (x + t) = (clkVal x + t) % 2 ^ K := by
    intro x t
    induction t with
    | zero =>
      simpa using (Nat.mod_eq_of_lt (prefixClock_lt K (clkBits x) K le_rfl)).symm
    | succ t ih =>
      rw [← Nat.add_assoc, hclk_step (x + t), ih]
      have hpos := Nat.two_pow_pos K
      have hlt := Nat.mod_lt (clkVal x + t) hpos
      by_cases hmax : (clkVal x + t) % 2 ^ K = 2 ^ K - 1
      · simp only [hmax, ↓reduceIte]
        have : clkVal x + (t + 1) = (clkVal x + t) + 1 := by omega
        rw [this, Nat.add_mod (clkVal x + t) 1, hmax, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ K)]
        have : 2 ^ K - 1 + 1 = 2 ^ K := by omega
        rw [this, Nat.mod_self]
      · simp only [hmax, ↓reduceIte]
        have : clkVal x + (t + 1) = (clkVal x + t) + 1 := by omega
        rw [this, Nat.add_mod (clkVal x + t) 1, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ K),
          Nat.mod_eq_of_lt (by omega : (clkVal x + t) % 2 ^ K + 1 < 2 ^ K)]
  let x₀ := (2 ^ K - clkVal 0) % 2 ^ K
  have hx₀_zero : clkVal x₀ = 0 := by
    have hlt : clkVal 0 < 2 ^ K := prefixClock_lt K (clkBits 0) K le_rfl
    have h1 := hclk_mod 0 x₀
    rw [Nat.zero_add] at h1
    rw [h1]
    by_cases h0 : clkVal 0 = 0
    · simp [x₀, h0]
    · have hx : x₀ = 2 ^ K - clkVal 0 := Nat.mod_eq_of_lt (by omega)
      rw [hx, Nat.add_sub_of_le (by omega), Nat.mod_self]
  have hvt_all : ∀ (x r : ℕ) (hr : r < K), validTile tm (fpAt x r hr) := by
    intro x r
    cases r with
    | zero => intro _; exact ((validBot_iff _ _ _).mp (hbot_valid x)).1
    | succ r' => intro hr; exact ((validVert_iff _ _ _ _).mp (hvert_valid x r' hr).2).2.1
  have hcol_readWork : ∀ (x : ℕ) (cfg : Cfg k Bool State w),
      (∀ (r : ℕ) (hr : r < K) (i : Fin k),
        (fpAt x r hr).symPos i = cfg.workTapes i (r : ℤ) ∧
        (fpAt x r hr).symNeg i = cfg.workTapes i (-(r + 1 : ℤ)) ∧
        (fpAt x r hr).headPos i = decide (cfg.workTapePos i = (r : ℤ)) ∧
        (fpAt x r hr).headNeg i = decide (cfg.workTapePos i = -(r + 1 : ℤ))) →
      (∀ i, -(K : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i < (K : ℤ)) →
      (fpAt x 0 hKpos).readWork = cfg.workTapeSymbols := by
    intro x cfg hcells hbd
    funext i
    have hbi := hbd i
    by_cases hnn : 0 ≤ cfg.workTapePos i
    · let r := (cfg.workTapePos i).toNat
      have hr : r < K := by omega
      have hreq : cfg.workTapePos i = (r : ℤ) := by omega
      have hhp : (fpAt x r hr).headPos i = true := by
        rw [(hcells r hr i).2.2.1]; simp [hreq]
      have hsym := ((validTile_iff _ _).mp (hvt_all x r hr)).2.2.2.1 i hhp
      rw [(hcells r hr i).1, (hcol_const x r hr).2.2.2.1] at hsym
      rw [← hsym, Cfg.workTapeSymbols, hreq]
    · let r := (-(cfg.workTapePos i) - 1).toNat
      have hr : r < K := by omega
      have hreq : cfg.workTapePos i = -(r + 1 : ℤ) := by omega
      have hhn : (fpAt x r hr).headNeg i = true := by
        rw [(hcells r hr i).2.2.2]; simp [hreq]
      have hsym := ((validTile_iff _ _).mp (hvt_all x r hr)).2.2.2.2 i hhn
      rw [(hcells r hr i).2.1, (hcol_const x r hr).2.2.2.1] at hsym
      rw [← hsym, Cfg.workTapeSymbols, hreq]
  -- Induction on `t ≤ T`: column `x₀ + t` faithfully simulates `tm.runFrom (tm.initCfg w) t`.
  let cfgAt (t : ℕ) : Cfg k Bool State w := tm.runFrom (tm.initCfg w) t
  have hcfg_succ : ∀ t, cfgAt (t + 1) = tm.step (cfgAt t) := fun t =>
    tm.runFrom_succ (tm.initCfg w) t
  have hsim : ∀ t ≤ T,
      clkVal (x₀ + t) = t ∧
      (posAt (x₀ + t) 0 hKpos) = (cfgAt t).inputPos ∧
      (fpAt (x₀ + t) 0 hKpos).q = (cfgAt t).state ∧
      (fpAt (x₀ + t) 0 hKpos).out = OutSt.ofList (cfgAt t).output ∧
      (∀ (r : ℕ) (hr : r < K) (i : Fin k),
        (fpAt (x₀ + t) r hr).symPos i = (cfgAt t).workTapes i (r : ℤ) ∧
        (fpAt (x₀ + t) r hr).symNeg i = (cfgAt t).workTapes i (-(r + 1 : ℤ)) ∧
        (fpAt (x₀ + t) r hr).headPos i = decide ((cfgAt t).workTapePos i = (r : ℤ)) ∧
        (fpAt (x₀ + t) r hr).headNeg i = decide ((cfgAt t).workTapePos i = -(r + 1 : ℤ))) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hz0 : (fpAt (x₀ + 0) 0 hKpos).isZero = true := by
        rw [Nat.add_zero, (hclk_flags x₀).1, hx₀_zero]; rfl
      have hbot0 := (validBot_iff _ _ _).mp (hbot_valid (x₀ + 0))
      have hpos1 : (posAt (x₀ + 0) 0 hKpos).val = 1 := by
        have := hbot0.2.2.1 hz0; simpa using this
      have hinit_pos : posAt (x₀ + 0) 0 hKpos = (cfgAt 0).inputPos := by
        apply Fin.ext; rw [hpos1]; rfl
      have hvt0 := ((validTile_iff _ _).mp hbot0.1).2.1 hz0
      refine ⟨by simpa using hx₀_zero, hinit_pos, hvt0.1, hvt0.2.1.trans OutSt.ofList_empty.symm,
        fun r hr i => ?_⟩
      have hzr : (fpAt (x₀ + 0) r hr).isZero = true := by
        rw [(hcol_const (x₀ + 0) r hr).2.2.2.2.1]; exact hz0
      have hvt_r : validTile tm (fpAt (x₀ + 0) r hr) := by
        cases r with
        | zero => exact hbot0.1
        | succ r' => exact ((validVert_iff _ _ _ _).mp (hvert_valid (x₀ + 0) r' hr).2).2.1
      have hinit_r := ((validTile_iff _ _).mp hvt_r).2.1 hzr
      have hrow1 := (hcol_const (x₀ + 0) r hr).2.2.2.2.2.2
      refine ⟨(hinit_r.2.2.2.1 i).1, (hinit_r.2.2.2.1 i).2, ?_, ?_⟩
      · rw [(hinit_r.2.2.2.2 i).1, hrow1]
        change decide (r = 0) = decide ((0 : ℤ) = (r : ℤ))
        apply Bool.eq_iff_iff.mpr; simp [eq_comm]
      · rw [(hinit_r.2.2.2.2 i).2]
        change false = decide ((0 : ℤ) = -(r + 1 : ℤ))
        simp; omega
    | succ t ih =>
      intro ht
      obtain ⟨hclk_t, hpos_t, hq_t, hout_t, hcells_t⟩ := ih (by omega)
      have hclk_next : clkVal (x₀ + (t + 1)) = t + 1 := by
        rw [← Nat.add_assoc, hclk_step (x₀ + t), hclk_t]
        have hne : t ≠ 2 ^ K - 1 := by omega
        simp [hne]
      have hnotMax : (fpAt (x₀ + t) 0 hKpos).isMax = false := by
        rw [(hclk_flags (x₀ + t)).2, hclk_t]
        simp [show t ≠ 2 ^ K - 1 by omega]
      have hhead_in : ∀ i,
          -(K : ℤ) ≤ (cfgAt t).workTapePos i ∧ (cfgAt t).workTapePos i < (K : ℤ) := by
        intro i
        have hseen_ind : ∀ r (hr : r < K),
            (fpAt (x₀ + t) r hr).seen i =
              decide (-(r + 1 : ℤ) ≤ (cfgAt t).workTapePos i ∧
                (cfgAt t).workTapePos i ≤ (r : ℤ)) := by
          intro r
          induction r with
          | zero =>
            intro _
            rw [((validBot_iff _ _ _).mp (hbot_valid (x₀ + t))).2.2.2.2.2.2.1 i,
              (hcells_t 0 hKpos i).2.2.1, (hcells_t 0 hKpos i).2.2.2]
            apply Bool.eq_iff_iff.mpr; simp; omega
          | succ r ihr =>
            intro hr
            have hvs :=
              ((validVert_iff _ _ _ _).mp (hvert_valid (x₀ + t) r hr).2).2.2.2.2.2.2.2.2.2.2.2.2.1 i
            rw [hvs, ihr (by omega), (hcells_t (r + 1) hr i).2.2.1, (hcells_t (r + 1) hr i).2.2.2]
            apply Bool.eq_iff_iff.mpr; simp; omega
        have htop_seen := ((validTop_iff _ _ _).mp (htop_valid (x₀ + t))).2.2.2.1 i
        rw [hseen_ind (K - 1) (by omega)] at htop_seen
        have h' := of_decide_eq_true htop_seen
        omega
      have hrw_t : (fpAt (x₀ + t) 0 hKpos).readWork = (cfgAt t).workTapeSymbols :=
        hcol_readWork (x₀ + t) (cfgAt t) hcells_t hhead_in
      have hact_r : ∀ (r : ℕ) (hr : r < K),
          stepAct tm (symOf w (posAt (x₀ + t) r hr).val) (fpAt (x₀ + t) r hr) =
            (cfgAt t).state.map fun q =>
              tm.tr q (cfgAt t).inputSymbol (cfgAt t).workTapeSymbols := by
        intro r hr
        have hc := hcol_const (x₀ + t) r hr
        rw [stepAct_eq, hc.1, hc.2.1, hc.2.2.2.1, hpos_t, hq_t, hrw_t, symOf_eq_inputSymbol]
      have hh0 := hhoriz_valid (x₀ + t) 0 hKpos
      have hh0_body := ((validHoriz_iff _ _ _ _).mp hh0.2).2.2.2.2
      simp only [hnotMax, Bool.false_eq_true, ↓reduceIte] at hh0_body
      have hpos_next : posAt (x₀ + (t + 1)) 0 hKpos = (cfgAt (t + 1)).inputPos := by
        apply Fin.ext
        have hpv := hh0.1
        simp only [hnotMax, Bool.false_eq_true, ↓reduceIte] at hpv
        rw [← Nat.add_assoc, hpv, hcfg_succ, inDir_eq, hact_r 0 hKpos, hpos_t]
        cases hq : (cfgAt t).state with
        | none => rw [tm.step_of_halt hq]; simp
        | some q => rw [tm.step_of_state hq]; simp [Action.apply]
      have hq_next : (fpAt (x₀ + (t + 1)) 0 hKpos).q = (cfgAt (t + 1)).state := by
        rw [← Nat.add_assoc, hh0_body.2.1, hcfg_succ]
        cases hq : (cfgAt t).state with
        | none => rw [tm.step_of_halt hq]; simp [nextQ_eq, hact_r 0 hKpos, hq]
        | some q => rw [tm.step_of_state hq]; simp [nextQ_eq, hact_r 0 hKpos, hq, Action.apply]
      have hout_next : (fpAt (x₀ + (t + 1)) 0 hKpos).out = OutSt.ofList (cfgAt (t + 1)).output := by
        rw [← Nat.add_assoc, hh0_body.2.2.1, hcfg_succ]
        cases hq : (cfgAt t).state with
        | none => rw [tm.step_of_halt hq]; simp [nextOut_eq, hact_r 0 hKpos, hq, hout_t]
        | some q =>
          rw [tm.step_of_state hq]
          simp [nextOut_eq, hact_r 0 hKpos, hq, Action.apply, hout_t, OutSt.ofList_append_toList]
      refine ⟨hclk_next, hpos_next, hq_next, hout_next, fun r hr i => ?_⟩
      have hhr := ((validHoriz_iff _ _ _ _).mp (hhoriz_valid (x₀ + t) r hr).2).2.2.2.2
      have hnotMax_r : (fpAt (x₀ + t) r hr).isMax = false :=
        (hcol_const (x₀ + t) r hr).2.2.2.2.2.1.trans hnotMax
      simp only [hnotMax_r, Bool.false_eq_true, ↓reduceIte] at hhr
      set dir : SignType := match (cfgAt t).state.map fun q =>
          tm.tr q (cfgAt t).inputSymbol (cfgAt t).workTapeSymbols with
          | none => .zero
          | some a => (a.workTapes i).2
      have hmv_r : ∀ (r' : ℕ) (hr' : r' < K),
          workMove tm (symOf w (posAt (x₀ + t) r' hr').val) (fpAt (x₀ + t) r' hr') i = dir :=
        fun r' hr' => by rw [workMove_eq, hact_r r' hr']; rfl
      have hstep_pos : (tm.step (cfgAt t)).workTapePos i =
          (cfgAt t).workTapePos i + (dir.cast : ℤ) := by
        cases hq : (cfgAt t).state with
        | none => rw [tm.step_of_halt hq]; simp [dir, hq, SignType.cast]
        | some q => rw [tm.step_of_state hq]; simp [dir, hq, Action.apply]
      have hbelowP : (fpAt (x₀ + t) r hr).inFromBelowPos i =
          decide (0 < r ∧ (cfgAt t).workTapePos i = ((r - 1 : ℕ) : ℤ) ∧ dir = .pos) := by
        cases r with
        | zero => simp [((validBot_iff _ _ _).mp (hbot_valid (x₀ + t))).2.2.2.2.2.2.2 i]
        | succ r' =>
          have hv := (validVert_iff _ _ _ _).mp (hvert_valid (x₀ + t) r' hr).2
          rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, (hcells_t r' (by omega) i).2.2.1,
            hmv_r r' (by omega)]
          simp [Bool.decide_and]
      have hbelowN : (fpAt (x₀ + t) r hr).inFromBelowNeg i =
          decide (0 < r ∧ (cfgAt t).workTapePos i = -((r : ℕ) : ℤ) ∧ dir = .neg) := by
        cases r with
        | zero => simp [((validBot_iff _ _ _).mp (hbot_valid (x₀ + t))).2.2.2.2.2.2.2 i]
        | succ r' =>
          have hv := (validVert_iff _ _ _ _).mp (hvert_valid (x₀ + t) r' hr).2
          rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, (hcells_t r' (by omega) i).2.2.2,
            hmv_r r' (by omega)]
          apply Bool.eq_iff_iff.mpr; simp
      have haboveP : (fpAt (x₀ + t) r hr).inFromAbovePos i =
          decide (r + 1 < K ∧ (cfgAt t).workTapePos i = ((r + 1 : ℕ) : ℤ) ∧ dir = .neg) := by
        by_cases hr1 : r + 1 < K
        · have hv := (validVert_iff _ _ _ _).mp (hvert_valid (x₀ + t) r hr1).2
          have hpeq := (hvert_valid (x₀ + t) r hr1).1
          rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, (hcells_t (r + 1) hr1 i).2.2.1, ← hpeq,
            hmv_r (r + 1) hr1]
          simp [hr1, Bool.decide_and]
        · have hrK : r = K - 1 := by omega
          subst hrK
          simp [((validTop_iff _ _ _).mp (htop_valid (x₀ + t))).2.2.2.2.1 i, hr1]
      have haboveN : (fpAt (x₀ + t) r hr).inFromAboveNeg i =
          decide (r + 1 < K ∧ (cfgAt t).workTapePos i = -((r + 2 : ℕ) : ℤ) ∧ dir = .pos) := by
        by_cases hr1 : r + 1 < K
        · have hv := (validVert_iff _ _ _ _).mp (hvert_valid (x₀ + t) r hr1).2
          have hpeq := (hvert_valid (x₀ + t) r hr1).1
          rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i, (hcells_t (r + 1) hr1 i).2.2.2, ← hpeq,
            hmv_r (r + 1) hr1]
          apply Bool.eq_iff_iff.mpr
          simp only [hr1, true_and, Bool.and_eq_true, decide_eq_true_eq]
          constructor <;> intro h <;> exact ⟨by omega, h.2⟩
        · have hrK : r = K - 1 := by omega
          subst hrK
          simp [((validTop_iff _ _ _).mp (htop_valid (x₀ + t))).2.2.2.2.1 i, hr1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← Nat.add_assoc, hhr.2.2.2.1 i, (hcells_t r hr i).1, (hcells_t r hr i).2.2.1,
          hcfg_succ]
        cases hq : (cfgAt t).state with
        | none => rw [tm.step_of_halt hq]; simp [workWrite_eq, hact_r r hr, hq]
        | some q =>
          rw [tm.step_of_state hq]
          simp only [hq, workWrite_eq, hact_r r hr, Option.map_some, Action.apply,
            decide_eq_true_eq]
          cases hwr : ((tm.tr q (cfgAt t).inputSymbol (cfgAt t).workTapeSymbols).workTapes i).1
          with
          | none => simp
          | some sym' =>
            dsimp only
            by_cases hp : (cfgAt t).workTapePos i = (r : ℤ)
            · simp only [hp, ↓reduceIte, Function.update_self]
            · simp only [hp, ↓reduceIte]
              exact (Function.update_of_ne (Ne.symm hp) sym' ((cfgAt t).workTapes i)).symm
      · rw [← Nat.add_assoc, hhr.2.2.2.2.1 i, (hcells_t r hr i).2.1, (hcells_t r hr i).2.2.2,
          hcfg_succ]
        cases hq : (cfgAt t).state with
        | none => rw [tm.step_of_halt hq]; simp [workWrite_eq, hact_r r hr, hq]
        | some q =>
          rw [tm.step_of_state hq]
          simp only [hq, workWrite_eq, hact_r r hr, Option.map_some, Action.apply,
            decide_eq_true_eq]
          cases hwr : ((tm.tr q (cfgAt t).inputSymbol (cfgAt t).workTapeSymbols).workTapes i).1
          with
          | none => simp
          | some sym' =>
            dsimp only
            by_cases hp : (cfgAt t).workTapePos i = -(r + 1 : ℤ)
            · simp only [hp, ↓reduceIte, Function.update_self]
            · simp only [hp, ↓reduceIte]
              exact (Function.update_of_ne (Ne.symm hp) sym' ((cfgAt t).workTapes i)).symm
      · rw [← Nat.add_assoc, hhr.2.2.2.2.2.1 i, (hcells_t r hr i).2.2.1, (hcells_t r hr i).2.2.2,
          (hcol_const (x₀ + t) r hr).2.2.2.2.2.2, hmv_r r hr, hbelowP, haboveP, hcfg_succ,
          hstep_pos]
        have hbi := hhead_in i
        cases dir with
        | zero =>
          apply Bool.eq_iff_iff.mpr; simp [SignType.cast]
        | neg =>
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            reduceCtorEq, and_true, and_false, or_false, false_or]
          simp only [SignType.cast]
          exact ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩
        | pos =>
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            reduceCtorEq, and_true, and_false, or_false, false_or]
          simp only [SignType.cast]
          rcases r with _ | r'
          · exact ⟨fun h => by rcases h with h | h <;> omega, fun h => Or.inr ⟨rfl, by omega⟩⟩
          · exact ⟨fun h => by rcases h with h | h <;> omega,
              fun h => Or.inl ⟨Nat.zero_lt_succ _, by omega⟩⟩
      · rw [← Nat.add_assoc, hhr.2.2.2.2.2.2 i, (hcells_t r hr i).2.2.1, (hcells_t r hr i).2.2.2,
          (hcol_const (x₀ + t) r hr).2.2.2.2.2.2, hmv_r r hr, hbelowN, haboveN, hcfg_succ,
          hstep_pos]
        have hbi := hhead_in i
        cases dir with
        | zero =>
          apply Bool.eq_iff_iff.mpr; simp [SignType.cast]
        | neg =>
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            reduceCtorEq, and_true, and_false, or_false, false_or]
          simp only [SignType.cast]
          rcases r with _ | r'
          · exact ⟨fun h => by rcases h with h | h <;> omega, fun h => Or.inr ⟨rfl, by omega⟩⟩
          · exact ⟨fun h => by rcases h with h | h <;> omega,
              fun h => Or.inl ⟨Nat.zero_lt_succ _, by omega⟩⟩
        | pos =>
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            reduceCtorEq, and_true, and_false, or_false, false_or]
          simp only [SignType.cast]
          exact ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩
  obtain ⟨_, _, hqT, houtT, _⟩ := hsim T le_rfl
  have hhaltT : (cfgAt T).state = none := by
    let p := MultiTapeNTM.ComputationPath.ofDeterministic tm w T
    have hpt : T ≤ p.time := le_rfl
    exact hcomp.2.1 p hpt
  have hout_eq : (cfgAt T).output = [out] := by
    obtain ⟨u, hu, hout⟩ := hcomp.1
    rcases le_total u T with hle | hle
    · rw [show cfgAt T = tm.runFrom (tm.initCfg w) u from tm.runFrom_eq_of_halt _ hle hu, hout]
    · rw [← hout, show tm.runFrom (tm.initCfg w) u = cfgAt T from
        tm.runFrom_eq_of_halt _ hle hhaltT]
  have htile_ok :=
    ((validTile_iff _ _).mp ((validBot_iff _ _ _).mp (hbot_valid (x₀ + T))).1).1 (hqT.trans hhaltT)
  rw [houtT, hout_eq, OutSt.ofList_eq_oneTrue_iff] at htile_ok
  exact (List.cons.inj htile_ok).1

end FixedTM

private theorem two_pow_ge_add_one (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem mul_two_pow_lt_two_pow (a b : ℕ) : a * 2 ^ b < 2 ^ (a + b + 1) := by
  have ha : a < 2 ^ (a + 1) := lt_of_lt_of_le (Nat.lt_succ_self a) (by
    have := two_pow_ge_add_one (a + 1); omega)
  calc a * 2 ^ b < 2 ^ (a + 1) * 2 ^ b :=
        Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos b)
    _ = 2 ^ (a + 1 + b) := (Nat.pow_add 2 (a + 1) b).symm
    _ = 2 ^ (a + b + 1) := by ring_nf

end TilingHardness

/-- **EXPSPACE-hardness of the exponential-corridor tiling problem**:
every problem in `Cslib.Complexity.EXPSPACE` reduces in polynomial time to `ExpCorridorTiling`. -/
theorem expCorridorTiling_expspaceHard :
    Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE encTiling ExpCorridorTiling := by
  intro α enc A hA
  obtain ⟨d, hD⟩ := mem_EXPSPACE_iff.mp hA
  obtain ⟨c₁, c₂, t, hdec⟩ := hD
  obtain ⟨c₀, k, State, hfin, tm, htm⟩ :=
    ComputableInTimeAndSpace.exists_time_two_pow (s := fun n => c₁ * 2 ^ n ^ d + c₂) hdec
  classical
  let : Fintype State := Fintype.ofFinite State
  let C₀ := c₀ * c₁ + c₀ * c₂ + 3 * c₀ + c₁ + c₂ + 10
  let f : α → TilingInstance := fun a => TilingHardness.buildInstance tm d C₀ (enc a)
  refine ⟨f, ?_, ?_⟩
  · have henc : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (TilingHardness.computableInPolyTime_buildInstance tm d C₀).comp henc
  · intro a
    let w := enc a
    let m := w.length
    let s := c₁ * 2 ^ m ^ d + c₂
    let T := (m + 2) * c₀ * 2 ^ (c₀ * s)
    let n := m ^ d + m + C₀
    let K := 2 ^ n - 2
    have hHpos : 0 < n := by dsimp only [n, C₀]; omega
    have h2n_ge : 2 ^ n ≥ 2 ^ (m ^ d) * (m + 1) * (C₀ + 1) := by
      have h1 := TilingHardness.two_pow_ge_add_one m
      have h2 := TilingHardness.two_pow_ge_add_one C₀
      calc 2 ^ n = 2 ^ (m ^ d) * 2 ^ m * 2 ^ C₀ := by
            simp only [n, Nat.pow_add]
        _ ≥ 2 ^ (m ^ d) * (m + 1) * (C₀ + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    have h2md_pos : 1 ≤ 2 ^ (m ^ d) := Nat.two_pow_pos (m ^ d)
    have hK_big : c₀ * s + (m + 2) * c₀ + 1 ≤ K ∧ s + 2 ≤ K ∧ 2 ≤ K := by
      have h3 : c₀ * c₁ + c₀ * c₂ + (m + 2) * c₀ + c₁ + c₂ + 6 ≤ (m + 1) * (C₀ + 1) := by
        have ha1 : c₀ * c₁ + c₀ * c₂ + 2 * c₀ + c₁ + c₂ + 6 ≤ C₀ + 1 := by
          dsimp only [C₀]; omega
        have ha2 : m * c₀ ≤ m * (C₀ + 1) :=
          Nat.mul_le_mul_left m (by dsimp only [C₀]; omega)
        calc c₀ * c₁ + c₀ * c₂ + (m + 2) * c₀ + c₁ + c₂ + 6
            = m * c₀ + (c₀ * c₁ + c₀ * c₂ + 2 * c₀ + c₁ + c₂ + 6) := by ring
          _ ≤ m * (C₀ + 1) + (C₀ + 1) := Nat.add_le_add ha2 ha1
          _ = (m + 1) * (C₀ + 1) := by ring
      have hprod :
          c₀ * c₁ * 2 ^ (m ^ d) + c₀ * c₂ + (m + 2) * c₀ + c₁ * 2 ^ (m ^ d) + c₂ + 6 ≤
            2 ^ (m ^ d) * (m + 1) * (C₀ + 1) := by
        have hle : c₀ * c₂ + (m + 2) * c₀ + c₂ + 6 ≤
            2 ^ (m ^ d) * (c₀ * c₂ + (m + 2) * c₀ + c₂ + 6) :=
          Nat.le_mul_of_pos_left _ h2md_pos
        calc c₀ * c₁ * 2 ^ (m ^ d) + c₀ * c₂ + (m + 2) * c₀ + c₁ * 2 ^ (m ^ d) + c₂ + 6
            = 2 ^ (m ^ d) * (c₀ * c₁ + c₁) + (c₀ * c₂ + (m + 2) * c₀ + c₂ + 6) := by ring
          _ ≤ 2 ^ (m ^ d) * (c₀ * c₁ + c₁) +
              2 ^ (m ^ d) * (c₀ * c₂ + (m + 2) * c₀ + c₂ + 6) := Nat.add_le_add_left hle _
          _ = 2 ^ (m ^ d) * (c₀ * c₁ + c₀ * c₂ + (m + 2) * c₀ + c₁ + c₂ + 6) := by ring
          _ ≤ 2 ^ (m ^ d) * ((m + 1) * (C₀ + 1)) := Nat.mul_le_mul_left _ h3
          _ = 2 ^ (m ^ d) * (m + 1) * (C₀ + 1) := by ring
      have hcs : c₀ * s = c₀ * c₁ * 2 ^ (m ^ d) + c₀ * c₂ := by
        dsimp only [s]; ring
      dsimp only [K]
      omega
    have hTK : T < 2 ^ K := by
      have h1 := TilingHardness.mul_two_pow_lt_two_pow ((m + 2) * c₀) (c₀ * s)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hcomp := htm a
    rw [mem_expCorridorTiling_iff]
    constructor
    · intro ha
      have hind : indicator A a = true := (indicator_eq_iff.mp rfl a).mp ha
      have hcomp' : tm.ComputesInTimeAndSpace w [true] T s := by
        simpa [w, m, s, T, hind] using hcomp
      exact TilingHardness.hasTiling_of_accepts tm hHpos hK_big.2.2 hK_big.2.1 hcomp'
    · intro htil
      have hcomp' : tm.ComputesInTimeAndSpace w [indicator A a] T s := by
        simpa [w, m, s, T] using hcomp
      have htrue := TilingHardness.accepts_of_hasTiling tm hK_big.2.2 hTK hcomp' htil
      exact (indicator_eq_iff.mp rfl a).mpr htrue

end Papers.arxiv_0912_3429
