module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Hirsch, Dmitry Itsykson, "On
   optimal heuristic randomized semidecision procedures, with application to proof complexity",
   arXiv:0908.2707, https://arxiv.org/abs/0908.2707. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0908_2707.Defs
public import Papers.arxiv_0908_2707.HeuristicProofSystems
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_0908_2707.OptimalAutomatizer

/-!
# Joint Non-Vacuity Witness for Distributional Proving Problems and Proof Systems

This module exhibits an explicit, unconditional, non-degenerate witness on standard Lean axioms
satisfying every hypothesis of the main theorems of `arXiv:0908.2707`: a distributional proving
problem `P` with infinite recursively enumerable language `P.lang` and non-singleton polynomial-time
samplable ensemble `P.ens`, together with an optimal automatizer `U` and an automatizable heuristic
proof system `(Pi, A)`.
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped ENNReal

/-- A 1-state deterministic `MultiTapeTM` that halts with `[true]` on words starting with `true`
and diverges on all other inputs. -/
private def headTrueSemiTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ sym _ =>
    if sym = some true then
      { inputTape := .zero, workTapes := Fin.elim0, output := some true, state := none }
    else
      { inputTape := .zero, workTapes := Fin.elim0, output := none, state := some () }

private theorem headTrueSemiTM_halts_iff (x : List Bool) :
    headTrueSemiTM.Halts x ↔ (1 ≤ x.length ∧ x[0]? = some true) := by
  have hread : (headTrueSemiTM.initCfg x).inputSymbol = x[0]? := by
    cases x with
    | nil => exact inputSymbol_eq_none_of_boundary (Or.inr rfl)
    | cons b rest => exact inputSymbolInner 0 rfl (by simp)
  have hstep1 : headTrueSemiTM.step (headTrueSemiTM.initCfg x) =
      if x[0]? = some true then
        { state := none, inputPos := 1, workTapes := Fin.elim0, workTapePos := Fin.elim0,
          output := [true] }
      else headTrueSemiTM.initCfg x := by
    rw [MultiTapeTM.step_of_state (q := ()) rfl, hread]
    dsimp only [headTrueSemiTM]
    rw [MultiTapeTM.tr_ofTr]
    split_ifs with h
    · exact Cfg.ext_zero_tapes rfl (by simp [Action.apply, MultiTapeNTM.initCfg, Cfg.init]) rfl
    · exact Cfg.ext_zero_tapes rfl (by simp [Action.apply, MultiTapeNTM.initCfg, Cfg.init]) rfl
  constructor
  · rintro ⟨t, ht⟩
    by_contra hnot
    have hnot0 : x[0]? ≠ some true := fun h0 => by
      cases x with
      | nil => simp at h0
      | cons b rest => exact hnot ⟨by simp, h0⟩
    have hfix (n : ℕ) : headTrueSemiTM.runFrom (headTrueSemiTM.initCfg x) n =
        headTrueSemiTM.initCfg x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [MultiTapeTM.runFrom_succ, ih, hstep1, ite_eq_right hnot0]
    rw [hfix t] at ht
    simp [Cfg.Halted, MultiTapeNTM.initCfg, Cfg.init] at ht
  · rintro ⟨_, h0⟩
    exact ⟨1, by rw [MultiTapeTM.runFrom_one, hstep1, ite_eq_left h0]⟩

/-- Unconditional joint non-vacuity witness on standard Lean axioms: there exists a nontrivial
distributional proving problem `P` (infinite `P.lang`, non-singleton `P.ens.dist n` for `n ≥ 2`)
that is recursively enumerable and `PSamp`, together with an optimal automatizer `U`
(`IsOptimalAutomatizer P U`) and an automatizable heuristic proof system `(Pi, A)`
(`IsHeuristicProofSystem P Pi` and `IsAutomatizableBy P Pi A`). -/
theorem nonvacuity_distProvingProblem_optimal_and_hps :
    ∃ (P : DistProvingProblem) (U Pi A : RandTM),
      (∀ n : ℕ, (true :: List.replicate n false) ∈ P.lang) ∧
      (∀ n : ℕ, (false :: List.replicate n false) ∈ (P.ens.dist (n + 1)).support ∧
        (false :: List.replicate n true) ∈ (P.ens.dist (n + 1)).support) ∧
      IsRecursivelyEnumerable P.lang ∧
      P.ens.PSamp ∧
      IsOptimalAutomatizer P U ∧
      IsHeuristicProofSystem P Pi ∧
      IsAutomatizableBy P Pi A := by
  classical
  let ensP : Cslib.Complexity.Ensemble :=
    { dist := fun n => match n with
        | 0 => PMF.pure []
        | n + 1 => (BitString.uniformList n).map (false :: ·)
      length_eq := fun n x hx => by
        cases n with
        | zero =>
          simp only [PMF.mem_support_pure_iff] at hx
          simp [hx]
        | succ n =>
          rw [PMF.mem_support_map_iff] at hx
          obtain ⟨s, hs, rfl⟩ := hx
          simp [BitString.length_of_mem_support_uniformList hs] }
  let P : DistProvingProblem :=
    { ens := ensP
      lang := {x | 1 ≤ x.length ∧ x[0]? = some true}
      support_not_mem := fun n x hx ⟨_, h0⟩ => by
        cases n with
        | zero =>
          simp only [ensP, PMF.mem_support_pure_iff] at hx
          rw [hx] at h0; simp at h0
        | succ n =>
          simp only [ensP, PMF.mem_support_map_iff] at hx
          obtain ⟨s, _, rfl⟩ := hx
          simp at h0 }
  have hL_re : IsRecursivelyEnumerable P.lang :=
    isRecursivelyEnumerable_iff.mpr
      ⟨0, Unit, inferInstance, headTrueSemiTM, fun x => (headTrueSemiTM_halts_iff x).symm⟩
  have hD_psamp : P.ens.PSamp := by
    let samp : ℕ → ProbComp (List Bool) := fun n =>
      if n = 0 then pure [] else (false :: ·) <$> BitString.sampleList (n - 1)
    refine ⟨samp, ?_, ?_⟩
    · have h0 : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool :=
        ComputableInPolyTime.decide_eq' ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
      have hpred : ComputableInPolyTime (fun n : ℕ => n - 1) encUnary encUnary :=
        ComputableInPolyTime.unary_sub' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
      have hcons : ComputableInPolyTime (fun s : List Bool => false :: s) encBits encBits :=
        ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false])
          ComputableInPolyTime.id'
      have hnonzero : IsPPTOn encUnary encBits
          (fun n : ℕ => (false :: ·) <$> BitString.sampleList (n - 1)) :=
        (isPPTOn_sampleList.preprocess hpred).map hcons
      have hcond := IsPPTOn.cond h0 (ComputableInPolyTime.const ([] : List Bool)).isPPTOn hnonzero
      refine hcond.congr fun n => ?_
      cases n <;> simp [samp]
    · intro n
      cases n with
      | zero => simp [samp, P, ensP]
      | succ n =>
        simp [samp, P, ensP, ProbComp.eval_map, BitString.eval_sampleList]
  obtain ⟨U, hU_opt⟩ := thm_optimal_automatizer P hL_re hD_psamp
  have hPi_pt : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => (q.1.1[0]?).getD false) hpsInput encBool :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.bitsGetElem?
        ((ComputableInPolyTime.fst encBits encBits).comp
          (ComputableInPolyTime.fst (encPair encBits encBits) encUnary))
        (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const false)
  obtain ⟨tTime, _, htPoly, _, kPi, StatePi, hfinPi, tmPi, htmPi⟩ := hPi_pt
  obtain ⟨cT, dT, hcT⟩ := polynomiallyBounded_iff_le.mp htPoly
  let pPi : Polynomial ℕ := Polynomial.C cT * (Polynomial.X + 1) ^ dT
  have htTime_le (m : ℕ) : tTime m ≤ pPi.eval m := by
    simpa [pPi] using hcT m
  let Pi : RandTM := ⟨kPi, StatePi, ofDeterministic tmPi⟩
  let tmA : MultiTapeTM 0 Bool Unit :=
    MultiTapeTM.ofTr () fun _ _ _ =>
      { inputTape := .zero, workTapes := Fin.elim0, output := none, state := none }
  let A : RandTM := ⟨0, Unit, ofDeterministic tmA⟩
  have hPi_eval (x w : List Bool) (d : ℕ) :
      hpsAcceptProb Pi x w d = if x[0]? = some true then 1 else 0 := by
    have hcomp := htmPi ((x, w), d)
    set tPi := pPi.eval (hpsInput ((x, w), d)).length
    have hrun := hcomp.runFrom_of_le (htTime_le (hpsInput ((x, w), d)).length)
    have hdet (t : ℕ) :
        ProbComp.eval (Pi.machine.runClosedConfigFrom t
          (Pi.machine.initialConfig (hpsInput ((x, w), d)))) =
        PMF.pure
          { tapes := tmPi.runFrom (tmPi.initCfg (hpsInput ((x, w), d))) t
            channels := (Pi.machine.initialConfig (hpsInput ((x, w), d))).channels } :=
      eval_runClosedConfigFrom_ofDeterministic tmPi t
        (Pi.machine.initialConfig (hpsInput ((x, w), d)))
    have hhalted_at : ∀ final ∈ (ProbComp.eval (Pi.machine.runClosedConfigFrom tPi
        (Pi.machine.initialConfig (hpsInput ((x, w), d))))).support, final.tapes.state = none := by
      intro final hmem
      rw [hdet tPi, PMF.mem_support_pure_iff] at hmem
      rw [hmem]; exact hrun.1
    have hrun1 : (tmPi.runFrom (tmPi.initCfg (hpsInput ((x, w), d))) tPi).state = none := hrun.1
    have hrun2 : (tmPi.runFrom (tmPi.initCfg (hpsInput ((x, w), d))) tPi).output =
        encBool (x[0]?.getD false) := hrun.2
    rw [hpsAcceptProb_eq_le_of_halted Pi x w d tPi hhalted_at, hpsAcceptProbLe_eq, hdet tPi,
      PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_ofPred_eq, hrun1, hrun2, true_and]
    cases hx0 : x[0]? with
    | none => simp [encBool_apply]
    | some b => cases b <;> simp [encBool_apply]
  have hPi_hps : IsHeuristicProofSystem P Pi := by
    rw [isHeuristicProofSystem_iff]
    refine ⟨⟨pPi.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 4), ?_⟩, ?_, ?_⟩
    · intro x w d _ final hmem
      have hlen : (hpsInput ((x, w), d)).length ≤ 4 * (d + x.length + w.length) + 4 := by
        rw [hpsInput_length]
        omega
      have hle : tTime (hpsInput ((x, w), d)).length ≤
          (pPi.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)).eval
            (d + x.length + w.length) := by
        refine (htTime_le _).trans ?_
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        exact polynomial_nat_eval_mono pPi hlen
      have hrun := (htmPi ((x, w), d)).runFrom_of_le hle
      rw [eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hmem
      rw [hmem]; exact hrun.1
    · intro x hx d _
      refine ⟨[], ?_⟩
      rw [isHPSProof_iff, hPi_eval, ite_eq_left hx.2, ENNReal.toReal_one]
      norm_num
    · intro n d hd
      have hempty : ({x | ∃ w : List Bool, (1 / 4 : ℝ) < (hpsAcceptProb Pi x w d).toReal} ∩
          (P.ens.dist n).support) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨w, hgt⟩, hsup⟩
        have hnotL := P.support_not_mem n x hsup
        have hx0 : x[0]? ≠ some true := fun h0 => by
          cases x with
          | nil => simp at h0
          | cons b rest => exact hnotL ⟨by simp, h0⟩
        rw [hPi_eval, ite_eq_right hx0, ENNReal.toReal_zero] at hgt
        norm_num at hgt
      have hmeas0 : (P.ens.dist n).toOuterMeasure
          {x | ∃ w : List Bool, (1 / 4 : ℝ) < (hpsAcceptProb Pi x w d).toReal} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro x
        by_cases hsup : x ∈ (P.ens.dist n).support
        · have hnot : x ∉ {x | ∃ w : List Bool, (1 / 4 : ℝ) < (hpsAcceptProb Pi x w d).toReal} :=
            fun hx => by
              have : x ∈ (∅ : Set (List Bool)) := hempty ▸ ⟨hx, hsup⟩
              exact this
          exact Set.indicator_of_notMem hnot _
        · have hz := (PMF.apply_eq_zero_iff _ _).mpr hsup
          simp [Set.indicator_apply, hz]
      rw [hmeas0, ENNReal.toReal_zero]
      positivity
  have hA_aut : IsAutomatizableBy P Pi A := by
    let haltCfg (input : List Bool) : Cfg 0 Bool Unit input :=
      { state := none, inputPos := 1, workTapes := Fin.elim0,
        workTapePos := Fin.elim0, output := [] }
    have htmA_step (input : List Bool) :
        tmA.runFrom (tmA.initCfg input) 1 = haltCfg input := by
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := ()) rfl]
      dsimp only [tmA]
      rw [MultiTapeTM.tr_ofTr]
      exact Cfg.ext_zero_tapes rfl (by simp [Action.apply, MultiTapeNTM.initCfg, Cfg.init, haltCfg])
        rfl
    have hdetA (input : List Bool) :
        ProbComp.eval (A.machine.runClosedConfigFrom 1 (A.machine.initialConfig input)) =
          PMF.pure (({
            tapes := haltCfg input
            channels := (A.machine.initialConfig input).channels } :
            Config 0 Bool Unit Empty input)) := by
      rw [eval_runClosedConfigFrom_ofDeterministic]
      change PMF.pure (({
        tapes := tmA.runFrom (tmA.initCfg input) 1
        channels := (A.machine.initialConfig input).channels } :
        Config 0 Bool Unit Empty input)) = _
      rw [htmA_step]
    rw [isAutomatizableBy_iff]
    refine ⟨⟨0, fun x hx d _ => ?_⟩, ⟨Polynomial.C 1, fun x _ d _ coins hst => ?_⟩⟩
    · have h1 : (ProbComp.eval (A.machine.runClosedConfigFrom 1
          (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
          {c | c.tapes.state = none ∧ IsHPSProof Pi x d c.tapes.output ∧
            c.tapes.output.length ≤
              (0 : Polynomial ℕ).eval (d + x.length + shortestProofLen Pi x d)} = 1 := by
        rw [hdetA, PMF.toOuterMeasure_pure_apply]
        have hmem : ({
            tapes := haltCfg (autInput (x, d))
            channels := (A.machine.initialConfig (autInput (x, d))).channels } :
            Config 0 Bool Unit Empty (autInput (x, d))) ∈
            {c | c.tapes.state = none ∧ IsHPSProof Pi x d c.tapes.output ∧
              c.tapes.output.length ≤
                (0 : Polynomial ℕ).eval (d + x.length + shortestProofLen Pi x d)} := by
          refine ⟨rfl, ?_, by simp [haltCfg]⟩
          rw [isHPSProof_iff, hPi_eval, ite_eq_left hx.2, ENNReal.toReal_one]
          norm_num
        rw [ite_eq_left hmem]
      have hle1 : (1 : ℝ≥0∞) ≤ ⨆ t, (ProbComp.eval (A.machine.runClosedConfigFrom t
          (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
          {c | c.tapes.state = none ∧ IsHPSProof Pi x d c.tapes.output ∧
            c.tapes.output.length ≤
              (0 : Polynomial ℕ).eval (d + x.length + shortestProofLen Pi x d)} :=
        h1 ▸ le_iSup (fun t => (ProbComp.eval (A.machine.runClosedConfigFrom t
          (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure _) 1
      have hne : (⨆ t, (ProbComp.eval (A.machine.runClosedConfigFrom t
          (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
          {c | c.tapes.state = none ∧ IsHPSProof Pi x d c.tapes.output ∧
            c.tapes.output.length ≤
              (0 : Polynomial ℕ).eval (d + x.length + shortestProofLen Pi x d)}) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ =>
          Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      have hr := ENNReal.toReal_mono hne hle1
      rw [ENNReal.toReal_one] at hr; linarith
    · simp only [Polynomial.eval_C]
      cases coins with
      | nil =>
        simp [runClosedConfigFromCoins, MultiTapeMachine.initialConfig, Cfg.init] at hst
      | cons b rest =>
        simp only [List.take_succ_cons, List.take_zero]
        have hsup := runClosedConfigFromCoins_mem_support A.machine [b]
          (A.machine.initialConfig (autInput (x, d)))
        rw [List.length_singleton, hdetA, PMF.mem_support_pure_iff] at hsup
        rw [hsup]
  refine ⟨P, U, Pi, A, ?_, ?_, hL_re, hD_psamp, hU_opt, hPi_hps, hA_aut⟩
  · intro n; exact ⟨by simp, rfl⟩
  · intro n
    constructor
    · simp only [P, ensP, PMF.mem_support_map_iff]
      refine ⟨List.replicate n false, ?_, rfl⟩
      rw [BitString.mem_support_uniformList_iff]; simp
    · simp only [P, ensP, PMF.mem_support_map_iff]
      refine ⟨List.replicate n true, ?_, rfl⟩
      rw [BitString.mem_support_uniformList_iff]; simp

end Papers.arxiv_0908_2707
