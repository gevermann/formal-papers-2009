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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExpectedTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0908_2707.MachineTools
import Papers.arxiv_0908_2707.OptimalAutomatizerAux

/-!
# Automatizers from Automatizable Heuristic Proof Systems (Proposition 4.6)

This module formalizes **Proposition 4.6** (`hirsch.tex:919-977`) of `arXiv:0908.2707`:
for any distributional proving problem `(D, L)` with recursively enumerable language `L` and any
automatizable heuristic proof system `(Pi, A)`, running 1000 parallel copies of `A(x, d)` with a
`10000`-trial threshold-`4000` verifier for `Pi` alongside the semidecision procedure for `L` yields
an automatizer `A_Pi` whose median running time is polynomially bounded in `|x|`, `d`, and the
length of the shortest `Pi^{(d)}`-proof of `x`.
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal

/-! ### Round-robin 1000-copy automatizer `A_Pi` for Proposition 4.6 -/

private abbrev HpsState : Type := ((List Bool × ℕ) × ℕ) × List (Option (List Bool))

private def encHpsState : HpsState ↪ List Bool :=
  encPair (encPair autInput encUnary) (encList (encOption encBits))

private def hpsInit (a : List Bool × ℕ) : HpsState :=
  ((a, 0), List.replicate 1000 (some []))

private noncomputable def hpsRound (descL : Universal.Desc) (Pi A : RandTM) (pTimePi : Polynomial ℕ)
    (st : HpsState) : ProbComp (Option HpsState) :=
  let x := st.1.1.1
  let d := st.1.1.2
  let r := st.1.2
  let states := st.2
  if (Universal.runWord descL x r).isSome then
    pure none
  else
    let j := r % 1000
    match states.getD j none with
    | none => pure (some (((x, d), r + 1), states))
    | some coins => do
        let b ← ProbComp.uniform Bool
        let coins' := coins ++ [b]
        let tag := replayTagOutput A.machine coins' (autInput (x, d))
        if tagHalted tag then
          let ok ← hpsVerify Pi pTimePi x (tagOutput tag) d
          if ok then pure none
          else pure (some (((x, d), r + 1), setListAt states j none))
        else
          pure (some (((x, d), r + 1), setListAt states j (some coins')))

private theorem hpsInit_polyTime : ComputableInPolyTime hpsInit autInput encHpsState :=
  (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0)).prod
    (ComputableInPolyTime.const (List.replicate 1000 (some ([] : List Bool))))

private theorem hpsRound_ppt (descL : Universal.Desc) (Pi A : RandTM) (pTimePi : Polynomial ℕ) :
    IsPPTOn encHpsState (encOption encHpsState) (hpsRound descL Pi A pTimePi) := by
  have hst_xd : ComputableInPolyTime (fun st : HpsState => st.1.1) encHpsState autInput :=
    (ComputableInPolyTime.fst autInput encUnary).comp
      (ComputableInPolyTime.fst (encPair autInput encUnary) (encList (encOption encBits)))
  have hst_x : ComputableInPolyTime (fun st : HpsState => st.1.1.1) encHpsState encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp hst_xd
  have hst_d : ComputableInPolyTime (fun st : HpsState => st.1.1.2) encHpsState encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp hst_xd
  have hst_r : ComputableInPolyTime (fun st : HpsState => st.1.2) encHpsState encUnary :=
    (ComputableInPolyTime.snd autInput encUnary).comp
      (ComputableInPolyTime.fst (encPair autInput encUnary) (encList (encOption encBits)))
  have hst_states : ComputableInPolyTime (fun st : HpsState => st.2) encHpsState
      (encList (encOption encBits)) :=
    ComputableInPolyTime.snd (encPair autInput encUnary) (encList (encOption encBits))
  have hst_j : ComputableInPolyTime (fun st : HpsState => st.1.2 % 1000) encHpsState encUnary :=
    ComputableInPolyTime.unary_mod' hst_r (ComputableInPolyTime.const 1000)
  have hst_entry : ComputableInPolyTime (fun st : HpsState => st.2.getD (st.1.2 % 1000) none)
      encHpsState (encOption encBits) :=
    ComputableInPolyTime.listGetDWithInput hst_states hst_j none
  have hcondL : ComputableInPolyTime
      (fun st : HpsState => (Universal.runWord descL st.1.1.1 st.1.2).isSome)
      encHpsState encBool :=
    ComputableInPolyTime.optionIsSome
      (Universal.computableInPolyTime_runWord (ComputableInPolyTime.const descL) hst_x hst_r)
  have hcondEntry : ComputableInPolyTime
      (fun st : HpsState => (st.2.getD (st.1.2 % 1000) none).isSome) encHpsState encBool :=
    ComputableInPolyTime.optionIsSome hst_entry
  have hskip : ComputableInPolyTime
      (fun st : HpsState => some (((st.1.1.1, st.1.1.2), st.1.2 + 1), st.2))
      encHpsState (encOption encHpsState) :=
    (ComputableInPolyTime.optionSome encHpsState).comp
      ((hst_xd.prod (ComputableInPolyTime.unary_add' hst_r (ComputableInPolyTime.const 1))).prod
        hst_states)
  let encSB := encPair encHpsState encBool
  have hfstSB := ComputableInPolyTime.fst encHpsState encBool
  have hsndSB := ComputableInPolyTime.snd encHpsState encBool
  have hsb_coins' : ComputableInPolyTime
      (fun p : HpsState × Bool => (p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2])
      encSB encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.optionGetDWithInput (hst_entry.comp hfstSB)
        (ComputableInPolyTime.const []))
      ((ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits)
        (f := fun b => [b]) (fun _ => rfl)).comp hsndSB)
  have hsb_aut : ComputableInPolyTime (fun p : HpsState × Bool => autInput p.1.1.1) encSB encBits :=
    (ComputableInPolyTime.of_eq (encIn := autInput) (encOut := encBits)
      (f := autInput) (fun _ => rfl)).comp (hst_xd.comp hfstSB)
  have hsb_tag : ComputableInPolyTime
      (fun p : HpsState × Bool =>
        replayTagOutput A.machine ((p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2])
          (autInput p.1.1.1))
      encSB encBits :=
    (computableInPolyTime_replayTagOutput A.machine).comp (hsb_coins'.prod hsb_aut)
  have hsb_halted := computableInPolyTime_tagHalted hsb_tag
  have hsb_out := computableInPolyTime_tagOutput hsb_tag
  have hsb_x := hst_x.comp hfstSB
  have hsb_d := hst_d.comp hfstSB
  have hsb_j := hst_j.comp hfstSB
  have hsb_trial : IsPPTOn encSB encBool
      (fun p : HpsState × Bool =>
        runHpsTrial Pi pTimePi p.1.1.1.1
          (tagOutput (replayTagOutput A.machine
            ((p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2]) (autInput p.1.1.1)))
          p.1.1.1.2) := by
    have hT : ComputableInPolyTime
        (fun p : HpsState × Bool =>
          pTimePi.eval (p.1.1.1.2 + p.1.1.1.1.length +
            (tagOutput (replayTagOutput A.machine
              ((p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2])
              (autInput p.1.1.1))).length))
        encSB encUnary :=
      (ComputableInPolyTime.unary_eval pTimePi).comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hsb_d (ComputableInPolyTime.length_bits_comp hsb_x))
          (ComputableInPolyTime.length_bits_comp hsb_out))
    have hdraw := isPPTOn_sampleList.preprocess hT
    have hmap : IsPPTOn encSB encBool
        (fun p : HpsState × Bool => do
          let cs ← BitString.sampleList (pTimePi.eval (p.1.1.1.2 + p.1.1.1.1.length +
            (tagOutput (replayTagOutput A.machine
              ((p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2])
              (autInput p.1.1.1))).length))
          pure (replayHaltedAccept Pi.machine cs
            (hpsInput ((p.1.1.1.1, tagOutput (replayTagOutput A.machine
              ((p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2]) (autInput p.1.1.1))),
              p.1.1.1.2)))) := by
      refine IsPPTOn.bind_with hdraw ?_
      have hf := ComputableInPolyTime.fst encSB encBits
      have hcs := ComputableInPolyTime.snd encSB encBits
      have harg : ComputableInPolyTime
          (fun q : (HpsState × Bool) × List Bool =>
            hpsInput ((q.1.1.1.1.1, tagOutput (replayTagOutput A.machine
              ((q.1.1.2.getD (q.1.1.1.2 % 1000) none).getD [] ++ [q.1.2]) (autInput q.1.1.1.1))),
              q.1.1.1.1.2))
          (encPair encSB encBits) encBits :=
        (ComputableInPolyTime.of_eq (encIn := hpsInput) (encOut := encBits)
          (f := hpsInput) (fun _ => rfl)).comp
          (((hsb_x.comp hf).prod (hsb_out.comp hf)).prod (hsb_d.comp hf))
      exact ((computableInPolyTime_replayHaltedAccept Pi.machine).comp (hcs.prod harg)).isPPTOn
    refine hmap.congr fun p => ?_
    rw [eval_runHpsTrial, ProbComp.eval_bind, BitString.eval_sampleList]
    simp [PMF.map, Function.comp_def]
  have hsb_verify : IsPPTOn encSB encBool
      (fun p : HpsState × Bool =>
        hpsVerify Pi pTimePi p.1.1.1.1
          (tagOutput (replayTagOutput A.machine
            ((p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2]) (autInput p.1.1.1)))
          p.1.1.1.2) := by
    have hlt := IsPPTOn.testProbabilityLT hsb_trial (ComputableInPolyTime.const 10000)
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 5)
    exact hlt.map ComputableInPolyTime.bool_not
  have hsb_kill : ComputableInPolyTime
      (fun p : HpsState × Bool =>
        some (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 + 1), setListAt p.1.2 (p.1.1.2 % 1000) none))
      encSB (encOption encHpsState) :=
    (ComputableInPolyTime.optionSome encHpsState).comp
      (((hst_xd.comp hfstSB).prod
        (ComputableInPolyTime.unary_add' (hst_r.comp hfstSB) (ComputableInPolyTime.const 1))).prod
        (computableInPolyTime_setListAt (hst_states.comp hfstSB) hsb_j
          (ComputableInPolyTime.const none)))
  have hsb_keep : ComputableInPolyTime
      (fun p : HpsState × Bool =>
        some (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 + 1),
          setListAt p.1.2 (p.1.1.2 % 1000)
            (some ((p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2]))))
      encSB (encOption encHpsState) :=
    (ComputableInPolyTime.optionSome encHpsState).comp
      (((hst_xd.comp hfstSB).prod
        (ComputableInPolyTime.unary_add' (hst_r.comp hfstSB) (ComputableInPolyTime.const 1))).prod
        (computableInPolyTime_setListAt (hst_states.comp hfstSB) hsb_j
          ((ComputableInPolyTime.optionSome encBits).comp hsb_coins')))
  have hsb_then : IsPPTOn encSB (encOption encHpsState)
      (fun p : HpsState × Bool => do
        let ok ← hpsVerify Pi pTimePi p.1.1.1.1
          (tagOutput (replayTagOutput A.machine
            ((p.1.2.getD (p.1.1.2 % 1000) none).getD [] ++ [p.2]) (autInput p.1.1.1)))
          p.1.1.1.2
        if ok then pure none
        else pure (some (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 + 1),
          setListAt p.1.2 (p.1.1.2 % 1000) none))) := by
    refine IsPPTOn.bind_with hsb_verify ?_
    have hres :=
      (ComputableInPolyTime.ite' (ComputableInPolyTime.snd encSB encBool)
        (ComputableInPolyTime.const (none : Option HpsState))
        (hsb_kill.comp (ComputableInPolyTime.fst encSB encBool))).isPPTOn
    refine hres.congr fun z => ?_
    cases z.2 <;> simp
  let bodyStep (st : HpsState) (b : Bool) : ProbComp (Option HpsState) :=
    if tagHalted (replayTagOutput A.machine
        ((st.2.getD (st.1.2 % 1000) none).getD [] ++ [b]) (autInput st.1.1)) = true then
      do
        let ok ← hpsVerify Pi pTimePi st.1.1.1
          (tagOutput (replayTagOutput A.machine
            ((st.2.getD (st.1.2 % 1000) none).getD [] ++ [b]) (autInput st.1.1)))
          st.1.1.2
        if ok then pure none
        else pure (some (((st.1.1.1, st.1.1.2), st.1.2 + 1),
          setListAt st.2 (st.1.2 % 1000) none))
    else
      pure (some (((st.1.1.1, st.1.1.2), st.1.2 + 1),
        setListAt st.2 (st.1.2 % 1000)
          (some ((st.2.getD (st.1.2 % 1000) none).getD [] ++ [b]))))
  have hsb_body : IsPPTOn (encPair encHpsState encBool) (encOption encHpsState)
      (fun p => bodyStep p.1 p.2) :=
    IsPPTOn.cond hsb_halted hsb_then hsb_keep.isPPTOn
  have hactive := IsPPTOn.bind_with (isPPTOn_uniform_bool encHpsState) (second := bodyStep) hsb_body
  have hfull := IsPPTOn.cond hcondL
    (ComputableInPolyTime.const (none : Option HpsState)).isPPTOn
    (IsPPTOn.cond hcondEntry hactive hskip.isPPTOn)
  refine hfull.congr fun st => ?_
  by_cases h1 : (Universal.runWord descL st.1.1.1 st.1.2).isSome = true
  · simp [hpsRound, h1]
  · simp only [hpsRound, h1]
    cases hget : st.2.getD (st.1.2 % 1000) none with
    | none => simp
    | some coins => dsimp only [bodyStep]; rw [hget]; simp

private def hpsInv (a : List Bool × ℕ) (r : ℕ) (st : HpsState) : Prop :=
  st.1.1 = a ∧ st.1.2 = r ∧ st.2.length = 1000 ∧
    ∀ o ∈ st.2, ∀ cs, o = some cs → cs.length ≤ r

private theorem hpsInv_zero (a : List Bool × ℕ) : hpsInv a 0 (hpsInit a) := by
  refine ⟨rfl, rfl, by rw [hpsInit]; exact List.length_replicate, fun o ho cs hcs => ?_⟩
  rw [hpsInit] at ho
  have ho' := List.mem_replicate.mp ho
  rw [ho'.2] at hcs
  cases hcs; simp

private theorem hpsInv_step (descL : Universal.Desc) (Pi A : RandTM) (pTimePi : Polynomial ℕ)
    (a : List Bool × ℕ) (r : ℕ) (st : HpsState) (hinv : hpsInv a r st) :
    ∀ st', some st' ∈ (ProbComp.eval (hpsRound descL Pi A pTimePi st)).support →
      hpsInv a (r + 1) st' := by
  rcases hinv with ⟨hxd, hr, hlen, hcs_le⟩
  intro st' hmem
  dsimp only [hpsRound] at hmem
  split_ifs at hmem
  · simp [ProbComp.eval_pure] at hmem
  · cases hget : st.2.getD (st.1.2 % 1000) none with
    | none =>
      rw [hget] at hmem
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hmem
      subst hmem
      exact ⟨hxd, by dsimp only; omega, hlen,
        fun o ho cs hcs => (hcs_le o ho cs hcs).trans (Nat.le_succ _)⟩
    | some coins =>
      rw [hget] at hmem
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
      obtain ⟨b, _, hb⟩ := hmem
      have hcoins_le : coins.length ≤ r := by
        have hj_lt : st.1.2 % 1000 < st.2.length := by rw [hlen]; omega
        have hmem_s : some coins ∈ st.2 := by
          rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
          exact List.getElem_mem hj_lt
        exact hcs_le _ hmem_s coins rfl
      split_ifs at hb
      · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
        obtain ⟨ok, _, hok⟩ := hb
        split_ifs at hok
        · simp [ProbComp.eval_pure] at hok
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hok
          subst hok
          refine ⟨hxd, by dsimp only; omega, by rw [setListAt_length, hlen], fun o ho cs hcs => ?_⟩
          rcases mem_setListAt ho with rfl | ho'
          · cases hcs
          · exact (hcs_le o ho' cs hcs).trans (Nat.le_succ _)
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hb
        subst hb
        refine ⟨hxd, by dsimp only; omega, by rw [setListAt_length, hlen], fun o ho cs hcs => ?_⟩
        rcases mem_setListAt ho with rfl | ho'
        · cases hcs; simp; omega
        · exact (hcs_le o ho' cs hcs).trans (Nat.le_succ _)

private theorem hpsRound_hit_of_runWord (descL : Universal.Desc) (Pi A : RandTM)
    (pTimePi : Polynomial ℕ) (x : List Bool) (d t : ℕ)
    (hhalt : (Universal.runWord descL x t).isSome = true) :
    hitProb (hpsRound descL Pi A pTimePi) (t + 1) (hpsInit (x, d)) = 1 := by
  have haux : ∀ m (r : ℕ) (states : List (Option (List Bool))), r + m = t →
      hitProb (hpsRound descL Pi A pTimePi) (m + 1) (((x, d), r), states) = 1 := by
    intro m
    induction m with
    | zero =>
      intro r states hr
      have hr_eq : r = t := by omega
      rw [hitProb_succ]
      dsimp only [hpsRound]
      rw [hr_eq, hhalt, ite_eq_left rfl, ProbComp.eval_pure, PMF.pure_apply_self]
      have h0 : ∑' s' : HpsState, (PMF.pure (none : Option HpsState)) (some s') *
          hitProb (hpsRound descL Pi A pTimePi) 0 s' = 0 :=
        tsum_eq_zero_iff.mpr fun _ => by simp [PMF.pure_apply]
      rw [h0, add_zero]
    | succ m ih =>
      intro r states hr
      rw [hitProb_succ]
      have hone : ∀ o ∈ (ProbComp.eval (hpsRound descL Pi A pTimePi (((x, d), r), states))).support,
          match o with
          | none => True
          | some s' => hitProb (hpsRound descL Pi A pTimePi) (m + 1) s' = 1 := by
        intro o ho
        dsimp only [hpsRound] at ho
        split_ifs at ho
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ho; subst ho; trivial
        · cases hget : states.getD (r % 1000) none with
          | none =>
            rw [hget, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ho
            subst ho; exact ih (r + 1) states (by omega)
          | some coins =>
            rw [hget, ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
            obtain ⟨b, _, hb⟩ := ho
            split_ifs at hb
            · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
              obtain ⟨ok, _, hok⟩ := hb
              split_ifs at hok
              · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hok; subst hok; trivial
              · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hok
                subst hok; exact ih (r + 1) _ (by omega)
            · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
              subst hb; exact ih (r + 1) _ (by omega)
      have htsum : ∑' s' : HpsState,
            (ProbComp.eval (hpsRound descL Pi A pTimePi (((x, d), r), states))) (some s') *
              hitProb (hpsRound descL Pi A pTimePi) (m + 1) s' =
          ∑' s' : HpsState,
            (ProbComp.eval (hpsRound descL Pi A pTimePi (((x, d), r), states))) (some s') := by
        refine tsum_congr fun s' => ?_
        by_cases hs' : some s' ∈
            (ProbComp.eval (hpsRound descL Pi A pTimePi (((x, d), r), states))).support
        · rw [hone (some s') hs', mul_one]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hs', zero_mul]
      rw [htsum, ← tsum_option_eq]
      exact PMF.tsum_coe _
  exact haux t 0 _ (by omega)

private theorem hpsRound_bind_bool_expand (round : HpsState → ProbComp (Option HpsState)) (m : ℕ)
    (bodyB : Bool → ProbComp (Option HpsState)) :
    (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) none +
      ∑' s' : HpsState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) (some s') *
        hitProb round m s' =
    ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
      ((ProbComp.eval (bodyB b)) none +
        ∑' s' : HpsState, (ProbComp.eval (bodyB b)) (some s') * hitProb round m s') := by
  let hfn (o : Option HpsState) : ℝ≥0∞ := match o with | none => 1 | some s' => hitProb round m s'
  have hlhs :
      (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) none +
        ∑' s' : HpsState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) (some s') *
          hitProb round m s' =
      ∑' o : Option HpsState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) o * hfn o := by
    rw [tsum_option_eq]; simp [hfn]
  rw [hlhs, ProbComp.eval_bind]
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun b => ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left, tsum_option_eq]
  simp [hfn]

/-- Soundness induction for `hpsRound`: if every candidate proof `w` passes verification with
probability `≤ ε`, then `hitProb ≤ (active copies) * ε`. -/
private theorem hpsRound_hit_upper (descL : Universal.Desc) (Pi A : RandTM) (pTimePi : Polynomial ℕ)
    (x : List Bool) (d : ℕ) (ε : ℝ≥0∞)
    (hno : ∀ t, (Universal.runWord descL x t).isSome = false)
    (hver : ∀ w : List Bool, ProbComp.eval (hpsVerify Pi pTimePi x w d) true ≤ ε) :
    ∀ (m r : ℕ) (states : List (Option (List Bool))),
      states.length = 1000 →
      hitProb (hpsRound descL Pi A pTimePi) m (((x, d), r), states) ≤
        (states.countP Option.isSome : ℝ≥0∞) * ε := by
  intro m
  induction m with
  | zero => intro _ _ _; rw [hitProb_zero]; exact zero_le
  | succ m ih =>
    intro r states hlen
    let j := r % 1000
    have hj_lt : j < states.length := by rw [hlen]; omega
    rw [hitProb_succ]
    have hstep : hpsRound descL Pi A pTimePi (((x, d), r), states) =
        (match states.getD j none with
        | none => pure (some (((x, d), r + 1), states))
        | some coins => do
            let b ← ProbComp.uniform Bool
            let coins' := coins ++ [b]
            let tag := replayTagOutput A.machine coins' (autInput (x, d))
            if tagHalted tag then
              let ok ← hpsVerify Pi pTimePi x (tagOutput tag) d
              if ok then pure none
              else pure (some (((x, d), r + 1), setListAt states j none))
            else
              pure (some (((x, d), r + 1), setListAt states j (some coins')))) := by
      dsimp only [hpsRound, j]; rw [hno r]; simp
    rw [hstep]
    cases hget : states.getD j none with
    | none =>
      have hnone0 : (ProbComp.eval (pure (some (((x, d), r + 1), states))) :
          PMF (Option HpsState)) none = 0 := by simp [ProbComp.eval_pure, PMF.pure_apply]
      have hsum1 : ∑' s' : HpsState,
          (ProbComp.eval (pure (some (((x, d), r + 1), states))) : PMF (Option HpsState))
            (some s') * hitProb (hpsRound descL Pi A pTimePi) m s' =
          hitProb (hpsRound descL Pi A pTimePi) m (((x, d), r + 1), states) := by
        rw [tsum_eq_single (((x, d), r + 1), states)]
        · simp [ProbComp.eval_pure]
        · intro s' hs'; simp [ProbComp.eval_pure, PMF.pure_apply, hs']
      rw [hnone0, zero_add, hsum1]
      exact ih (r + 1) states hlen
    | some coins =>
      let bodyB (b : Bool) : ProbComp (Option HpsState) :=
        let tag := replayTagOutput A.machine (coins ++ [b]) (autInput (x, d))
        if tagHalted tag then
          hpsVerify Pi pTimePi x (tagOutput tag) d >>= fun ok =>
            if ok then pure none
            else pure (some (((x, d), r + 1), setListAt states j none))
        else
          pure (some (((x, d), r + 1), setListAt states j (some (coins ++ [b]))))
      change (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) none +
          ∑' s' : HpsState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) (some s') *
            hitProb (hpsRound descL Pi A pTimePi) m s' ≤ _
      rw [hpsRound_bind_bool_expand]
      calc ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
              ((ProbComp.eval (bodyB b)) none +
                ∑' s' : HpsState, (ProbComp.eval (bodyB b)) (some s') *
                  hitProb (hpsRound descL Pi A pTimePi) m s')
          ≤ ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
              ((states.countP Option.isSome : ℝ≥0∞) * ε) := by
            refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
            dsimp only [bodyB]
            split_ifs with hhalt
            · set verP := hpsVerify Pi pTimePi x
                (tagOutput (replayTagOutput A.machine (coins ++ [b]) (autInput (x, d)))) d
              let kNext : HpsState := (((x, d), r + 1), setListAt states j none)
              let verRes : ProbComp (Option HpsState) :=
                verP >>= fun ok => if ok then pure none else pure (some kNext)
              have heval : (ProbComp.eval verRes) none +
                    ∑' s' : HpsState, (ProbComp.eval verRes) (some s') *
                      hitProb (hpsRound descL Pi A pTimePi) m s' =
                  ProbComp.eval verP true +
                    ProbComp.eval verP false * hitProb (hpsRound descL Pi A pTimePi) m kNext := by
                have h1 : (ProbComp.eval verRes) none = ProbComp.eval verP true := by
                  dsimp only [verRes]
                  rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
                  simp [ProbComp.eval_pure, PMF.pure_apply]
                have h2 (s' : HpsState) : (ProbComp.eval verRes) (some s') =
                    if s' = kNext then ProbComp.eval verP false else 0 := by
                  dsimp only [verRes]
                  rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
                  by_cases hs : s' = kNext <;> simp [ProbComp.eval_pure, PMF.pure_apply, hs]
                rw [h1]; congr 1
                simp_rw [h2]; rw [tsum_eq_single kNext]
                · simp
                · intro s' hs'; simp [hs']
              change (ProbComp.eval verRes) none +
                  ∑' s' : HpsState, (ProbComp.eval verRes) (some s') *
                    hitProb (hpsRound descL Pi A pTimePi) m s' ≤ _
              rw [heval]
              have hcnt := countP_isSome_setListAt states hj_lt none
              rw [hget] at hcnt
              simp only [Option.isSome_some, Bool.toNat_true, Option.isSome_none,
                Bool.toNat_false, add_zero] at hcnt
              have hih := ih (r + 1) (setListAt states j none) (by rw [setListAt_length, hlen])
              calc ProbComp.eval verP true +
                    ProbComp.eval verP false * hitProb (hpsRound descL Pi A pTimePi) m kNext
                  ≤ ε + ((setListAt states j none).countP Option.isSome : ℝ≥0∞) * ε :=
                    add_le_add (hver _)
                      ((mul_le_of_le_one_left zero_le (PMF.coe_le_one _ _)).trans hih)
                _ = (((setListAt states j none).countP Option.isSome + 1 : ℕ) : ℝ≥0∞) * ε := by
                    push_cast; ring
                _ = (states.countP Option.isSome : ℝ≥0∞) * ε := by rw [hcnt]
            · let kNext : HpsState := (((x, d), r + 1), setListAt states j (some (coins ++ [b])))
              have hnone0 : (ProbComp.eval (pure (some kNext)) : PMF (Option HpsState)) none = 0 :=
                by simp [ProbComp.eval_pure, PMF.pure_apply]
              have hsum1 : ∑' s' : HpsState,
                  (ProbComp.eval (pure (some kNext)) : PMF (Option HpsState)) (some s') *
                    hitProb (hpsRound descL Pi A pTimePi) m s' =
                  hitProb (hpsRound descL Pi A pTimePi) m kNext := by
                rw [tsum_eq_single kNext]
                · simp [ProbComp.eval_pure]
                · intro s' hs'; simp [ProbComp.eval_pure, PMF.pure_apply, hs']
              rw [hnone0, zero_add, hsum1]
              have hcnt := countP_isSome_setListAt states hj_lt (some (coins ++ [b]))
              rw [hget] at hcnt
              simp only [Option.isSome_some, Bool.toNat_true, Nat.add_right_cancel_iff] at hcnt
              rw [← hcnt]
              exact ih (r + 1) (setListAt states j (some (coins ++ [b])))
                (by rw [setListAt_length, hlen])
        _ = (states.countP Option.isSome : ℝ≥0∞) * ε := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Single-copy non-acceptance probability over `m` coin-flip steps of `A(x, d)` + `hpsVerify`. -/
private noncomputable def copyFail (Pi A : RandTM) (pTimePi : Polynomial ℕ)
    (x : List Bool) (d : ℕ) : ℕ → Option (List Bool) → ℝ≥0∞
  | _, none => 1
  | 0, some _ => 1
  | m + 1, some coins =>
      ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
        let tag := replayTagOutput A.machine (coins ++ [b]) (autInput (x, d))
        if tagHalted tag then
          ProbComp.eval (hpsVerify Pi pTimePi x (tagOutput tag) d) false
        else
          copyFail Pi A pTimePi x d m (some (coins ++ [b]))

private theorem copyFail_none (Pi A : RandTM) (pTimePi : Polynomial ℕ) (x : List Bool) (d m : ℕ) :
    copyFail Pi A pTimePi x d m none = 1 := by
  cases m <;> rfl

private theorem copyFail_le_one (Pi A : RandTM) (pTimePi : Polynomial ℕ) (x : List Bool) (d : ℕ) :
    ∀ m st, copyFail Pi A pTimePi x d m st ≤ 1 := by
  intro m
  induction m with
  | zero => intro st; cases st <;> simp [copyFail]
  | succ m ih =>
    intro st
    cases st with
    | none => simp [copyFail]
    | some coins =>
      calc copyFail Pi A pTimePi x d (m + 1) (some coins)
          ≤ ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b * 1 := by
            refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
            dsimp only
            split_ifs
            · exact PMF.coe_le_one _ _
            · exact ih _
        _ = 1 := by simp only [mul_one]; exact PMF.tsum_coe _

/-- Product non-acceptance bound across the 1000 independent parallel copies of `A(x, d)`. -/
private theorem hpsRound_fail_upper (descL : Universal.Desc) (Pi A : RandTM)
    (pTimePi : Polynomial ℕ)
    (x : List Bool) (d : ℕ) :
    ∀ (m r : ℕ) (states : List (Option (List Bool))),
      states.length = 1000 →
      1 - hitProb (hpsRound descL Pi A pTimePi) m (((x, d), r), states) ≤
        ∏ j : Fin 1000,
          copyFail Pi A pTimePi x d (stepsFor 1000 r j.val m) (states.getD j.val none) := by
  intro m
  induction m with
  | zero =>
    intro r states _
    rw [hitProb_zero, tsub_zero]
    refine le_of_eq (Finset.prod_eq_one fun j _ => ?_).symm
    rw [stepsFor_zero]
    cases states.getD j.val none <;> rfl
  | succ m ih =>
    intro r states hlen
    rw [hitProb_succ]
    by_cases hLrun : (Universal.runWord descL x r).isSome = true
    · have hstep : hpsRound descL Pi A pTimePi (((x, d), r), states) = pure none := by
        dsimp only [hpsRound]; rw [hLrun]; simp
      rw [hstep, ProbComp.eval_pure, PMF.pure_apply_self]
      have hge1 : (1 : ℝ≥0∞) ≤ 1 + ∑' s' : HpsState,
          (PMF.pure (none : Option HpsState)) (some s') *
            hitProb (hpsRound descL Pi A pTimePi) m s' := le_self_add
      rw [tsub_eq_zero_of_le hge1]
      exact zero_le
    · have hLfalse : (Universal.runWord descL x r).isSome = false := by
        cases h : (Universal.runWord descL x r).isSome
        · rfl
        · exact (hLrun h).elim
      let j₀ : Fin 1000 := ⟨r % 1000, Nat.mod_lt _ (by omega)⟩
      have hstep : hpsRound descL Pi A pTimePi (((x, d), r), states) =
          (match states.getD j₀.val none with
          | none => pure (some (((x, d), r + 1), states))
          | some coins => do
              let b ← ProbComp.uniform Bool
              let coins' := coins ++ [b]
              let tag := replayTagOutput A.machine coins' (autInput (x, d))
              if tagHalted tag then
                let ok ← hpsVerify Pi pTimePi x (tagOutput tag) d
                if ok then pure none
                else pure (some (((x, d), r + 1), setListAt states j₀.val none))
              else
                pure (some (((x, d), r + 1), setListAt states j₀.val (some coins')))) := by
        dsimp only [hpsRound, j₀]; rw [hLfalse]; simp
      have hother_steps (j : Fin 1000) (hj : j ≠ j₀) :
          stepsFor 1000 r j.val (m + 1) = stepsFor 1000 (r + 1) j.val m := by
        have hne : r % 1000 ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        rw [stepsFor_succ, ite_eq_right hne, zero_add]
      have hj0_steps : stepsFor 1000 r j₀.val (m + 1) = stepsFor 1000 (r + 1) j₀.val m + 1 := by
        rw [stepsFor_succ, ite_eq_left rfl]; omega
      rw [hstep]
      cases hget : states.getD j₀.val none with
      | none =>
        have hnone0 : (ProbComp.eval (pure (some (((x, d), r + 1), states))) :
            PMF (Option HpsState)) none = 0 := by simp [ProbComp.eval_pure, PMF.pure_apply]
        have hsum1 : ∑' s' : HpsState,
            (ProbComp.eval (pure (some (((x, d), r + 1), states))) : PMF (Option HpsState))
              (some s') * hitProb (hpsRound descL Pi A pTimePi) m s' =
            hitProb (hpsRound descL Pi A pTimePi) m (((x, d), r + 1), states) := by
          rw [tsum_eq_single (((x, d), r + 1), states)]
          · simp [ProbComp.eval_pure]
          · intro s' hs'; simp [ProbComp.eval_pure, PMF.pure_apply, hs']
        rw [hnone0, zero_add, hsum1]
        refine (ih (r + 1) states hlen).trans_eq ?_
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = j₀
        · subst hj; rw [hget, copyFail_none, copyFail_none]
        · rw [hother_steps j hj]
      | some coins =>
        let restProd : ℝ≥0∞ := ∏ j ∈ Finset.univ.erase j₀,
          copyFail Pi A pTimePi x d (stepsFor 1000 (r + 1) j.val m) (states.getD j.val none)
        let bodyB (b : Bool) : ProbComp (Option HpsState) :=
          let tag := replayTagOutput A.machine (coins ++ [b]) (autInput (x, d))
          if tagHalted tag then
            hpsVerify Pi pTimePi x (tagOutput tag) d >>= fun ok =>
              if ok then pure none
              else pure (some (((x, d), r + 1), setListAt states j₀.val none))
          else
            pure (some (((x, d), r + 1), setListAt states j₀.val (some (coins ++ [b]))))
        have hprod_eq :
            ∏ j : Fin 1000,
              copyFail Pi A pTimePi x d (stepsFor 1000 r j.val (m + 1)) (states.getD j.val none) =
            copyFail Pi A pTimePi x d (stepsFor 1000 (r + 1) j₀.val m + 1) (some coins) *
              restProd := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hj0_steps, hget]
          exact congrArg
            (copyFail Pi A pTimePi x d (stepsFor 1000 (r + 1) j₀.val m + 1) (some coins) * ·)
            (Finset.prod_congr rfl fun j hj => by
              rw [hother_steps j (Finset.mem_erase.mp hj).1])
        rw [hprod_eq]
        change 1 - ((ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) none +
            ∑' s' : HpsState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) (some s') *
              hitProb (hpsRound descL Pi A pTimePi) m s') ≤ _
        rw [hpsRound_bind_bool_expand]
        have h1_sub :
            1 - ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
                ((ProbComp.eval (bodyB b)) none +
                  ∑' s' : HpsState, (ProbComp.eval (bodyB b)) (some s') *
                    hitProb (hpsRound descL Pi A pTimePi) m s') ≤
            ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
              (1 - ((ProbComp.eval (bodyB b)) none +
                ∑' s' : HpsState, (ProbComp.eval (bodyB b)) (some s') *
                  hitProb (hpsRound descL Pi A pTimePi) m s')) := by
          refine tsub_le_iff_right.mpr ?_
          rw [← tsum_add]
          calc (1 : ℝ≥0∞) = ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b * 1 := by
                simp only [mul_one]; exact (PMF.tsum_coe _).symm
            _ ≤ ∑' b : Bool, ((ProbComp.eval (ProbComp.uniform Bool)) b *
                  (1 - ((ProbComp.eval (bodyB b)) none +
                    ∑' s' : HpsState, (ProbComp.eval (bodyB b)) (some s') *
                      hitProb (hpsRound descL Pi A pTimePi) m s')) +
                (ProbComp.eval (ProbComp.uniform Bool)) b *
                  ((ProbComp.eval (bodyB b)) none +
                    ∑' s' : HpsState, (ProbComp.eval (bodyB b)) (some s') *
                      hitProb (hpsRound descL Pi A pTimePi) m s')) := by
                refine tsum_le_tsum fun b => ?_
                rw [← mul_add]
                exact mul_le_mul_of_nonneg_left le_tsub_add zero_le
        refine h1_sub.trans ?_
        dsimp only [copyFail]
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun b => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        dsimp only [bodyB]
        split_ifs with hhalt
        · set verP := hpsVerify Pi pTimePi x
            (tagOutput (replayTagOutput A.machine (coins ++ [b]) (autInput (x, d)))) d
          let kNext : HpsState := (((x, d), r + 1), setListAt states j₀.val none)
          let verRes : ProbComp (Option HpsState) :=
            verP >>= fun ok => if ok then pure none else pure (some kNext)
          have heval : (ProbComp.eval verRes) none +
                ∑' s' : HpsState, (ProbComp.eval verRes) (some s') *
                  hitProb (hpsRound descL Pi A pTimePi) m s' =
              ProbComp.eval verP true +
                ProbComp.eval verP false * hitProb (hpsRound descL Pi A pTimePi) m kNext := by
            have h1 : (ProbComp.eval verRes) none = ProbComp.eval verP true := by
              dsimp only [verRes]
              rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
              simp [ProbComp.eval_pure, PMF.pure_apply]
            have h2 (s' : HpsState) : (ProbComp.eval verRes) (some s') =
                if s' = kNext then ProbComp.eval verP false else 0 := by
              dsimp only [verRes]
              rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
              by_cases hs : s' = kNext <;> simp [ProbComp.eval_pure, PMF.pure_apply, hs]
            rw [h1]
            exact congrArg (ProbComp.eval verP true + ·) (by
              simp_rw [h2]; rw [tsum_eq_single kNext]
              · simp
              · intro s' hs'; simp [hs'])
          change 1 - ((ProbComp.eval verRes) none +
              ∑' s' : HpsState, (ProbComp.eval verRes) (some s') *
                hitProb (hpsRound descL Pi A pTimePi) m s') ≤ _
          rw [heval]
          have hsum_ver : ProbComp.eval verP true + ProbComp.eval verP false = 1 := by
            have := (ProbComp.eval verP).tsum_coe
            rwa [tsum_fintype, Fintype.sum_bool] at this
          have hsub_eq : 1 - (ProbComp.eval verP true +
                ProbComp.eval verP false * hitProb (hpsRound descL Pi A pTimePi) m kNext) ≤
              ProbComp.eval verP false * (1 - hitProb (hpsRound descL Pi A pTimePi) m kNext) := by
            refine tsub_le_iff_right.mpr ?_
            calc (1 : ℝ≥0∞) = ProbComp.eval verP true + ProbComp.eval verP false * 1 := by
                  rw [mul_one, hsum_ver]
              _ ≤ ProbComp.eval verP true +
                  ProbComp.eval verP false *
                    ((1 - hitProb (hpsRound descL Pi A pTimePi) m kNext) +
                      hitProb (hpsRound descL Pi A pTimePi) m kNext) :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left le_tsub_add zero_le)
              _ = ProbComp.eval verP false * (1 - hitProb (hpsRound descL Pi A pTimePi) m kNext) +
                  (ProbComp.eval verP true +
                    ProbComp.eval verP false * hitProb (hpsRound descL Pi A pTimePi) m kNext) := by
                  rw [mul_add]; ac_rfl
          have hih_kill : 1 - hitProb (hpsRound descL Pi A pTimePi) m kNext ≤ restProd := by
            refine (ih (r + 1) (setListAt states j₀.val none)
              (by rw [setListAt_length, hlen])).trans_eq ?_
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
              setListAt_getD_eq states (by rw [hlen]; exact j₀.isLt), copyFail_none, one_mul]
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j.val ≠ j₀.val := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
            rw [setListAt_getD_ne states hne]
          exact hsub_eq.trans (mul_le_mul_of_nonneg_left hih_kill zero_le)
        · let kNext : HpsState :=
            (((x, d), r + 1), setListAt states j₀.val (some (coins ++ [b])))
          have hnone0 : (ProbComp.eval (pure (some kNext)) : PMF (Option HpsState)) none = 0 := by
            simp [ProbComp.eval_pure, PMF.pure_apply]
          have hsum1 : ∑' s' : HpsState,
              (ProbComp.eval (pure (some kNext)) : PMF (Option HpsState)) (some s') *
                hitProb (hpsRound descL Pi A pTimePi) m s' =
              hitProb (hpsRound descL Pi A pTimePi) m kNext := by
            rw [tsum_eq_single kNext]
            · simp [ProbComp.eval_pure]
            · intro s' hs'; simp [ProbComp.eval_pure, PMF.pure_apply, hs']
          rw [hnone0, zero_add, hsum1]
          refine (ih (r + 1) (setListAt states j₀.val (some (coins ++ [b])))
            (by rw [setListAt_length, hlen])).trans_eq ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            setListAt_getD_eq states (by rw [hlen]; exact j₀.isLt)]
          exact congrArg
            (copyFail Pi A pTimePi x d (stepsFor 1000 (r + 1) j₀.val m) (some (coins ++ [b])) * ·)
            (Finset.prod_congr rfl fun j hj => by
              have hne : j.val ≠ j₀.val := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
              rw [setListAt_getD_ne states hne])

/-- Single-copy failure upper bound in terms of the non-good-output probability of `A(x, d)`. -/
private theorem copyFail_le_miss_add (Pi A : RandTM) (pTimePi : Polynomial ℕ)
    (x : List Bool) (d : ℕ) (good : List Bool → Prop) (δ : ℝ≥0∞)
    (hgood_ver : ∀ w, good w → ProbComp.eval (hpsVerify Pi pTimePi x w d) false ≤ δ) :
    ∀ (m : ℕ) (coins : List Bool),
      (A.machine.runClosedConfigFromCoins coins
        (A.machine.initialConfig (autInput (x, d)))).tapes.state ≠ none →
      copyFail Pi A pTimePi x d m (some coins) ≤
        (BitString.uniformList m).toOuterMeasure
          {ext | let cfg := A.machine.runClosedConfigFromCoins (coins ++ ext)
                   (A.machine.initialConfig (autInput (x, d)))
                 ¬ (cfg.tapes.state = none ∧ good cfg.tapes.output)} + δ := by
  intro m
  induction m with
  | zero =>
    intro coins hne
    rw [BitString.uniformList_zero, PMF.toOuterMeasure_pure_apply]
    simp [hne, copyFail]
  | succ m ih =>
    intro coins _
    have hdecomp : BitString.uniformList (m + 1) =
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun b =>
          (BitString.uniformList m).map (fun ext => b :: ext) := by
      simpa [ProbComp.eval_uniform] using BitString.uniformList_succ m
    rw [hdecomp, PMF.toOuterMeasure_bind_apply]
    have hδ_expand : (∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
          ((BitString.uniformList m).map (fun ext => b :: ext)).toOuterMeasure
            {ext | let cfg := A.machine.runClosedConfigFromCoins (coins ++ ext)
                     (A.machine.initialConfig (autInput (x, d)));
                   ¬ (cfg.tapes.state = none ∧ good cfg.tapes.output)}) + δ =
        ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
          (((BitString.uniformList m).map (fun ext => b :: ext)).toOuterMeasure
            {ext | let cfg := A.machine.runClosedConfigFromCoins (coins ++ ext)
                     (A.machine.initialConfig (autInput (x, d)));
                   ¬ (cfg.tapes.state = none ∧ good cfg.tapes.output)} + δ) := by
      simp_rw [mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hδ_expand]
    dsimp only [copyFail]
    refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun ext : List Bool => b :: ext) ⁻¹'
        {ext | let cfg := A.machine.runClosedConfigFromCoins (coins ++ ext)
                 (A.machine.initialConfig (autInput (x, d)));
               ¬ (cfg.tapes.state = none ∧ good cfg.tapes.output)} =
        {ext | let cfg := A.machine.runClosedConfigFromCoins ((coins ++ [b]) ++ ext)
                 (A.machine.initialConfig (autInput (x, d)));
               ¬ (cfg.tapes.state = none ∧ good cfg.tapes.output)} := by
      ext ext; simp [List.append_assoc]
    rw [hpre]
    rw [tagHalted_replayTagOutput, tagOutput_replayTagOutput]
    split_ifs with hhalt
    · have hst_none : (A.machine.runClosedConfigFromCoins (coins ++ [b])
          (A.machine.initialConfig (autInput (x, d)))).tapes.state = none :=
        Option.isNone_iff_eq_none.mp hhalt
      by_cases hg : good (A.machine.runClosedConfigFromCoins (coins ++ [b])
          (A.machine.initialConfig (autInput (x, d)))).tapes.output
      · exact (hgood_ver _ hg).trans le_add_self
      · have huniv : {ext : List Bool |
            let cfg := A.machine.runClosedConfigFromCoins ((coins ++ [b]) ++ ext)
              (A.machine.initialConfig (autInput (x, d)))
            ¬ (cfg.tapes.state = none ∧ good cfg.tapes.output)} = Set.univ := by
          ext ext
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rw [A.machine.replay_append,
            A.machine.tapes_runClosedConfigFromCoins_of_halted ext _ hst_none]
          exact fun h => hg h.2
        rw [huniv, PMF.toOuterMeasure_apply]
        simp only [Set.indicator_univ, PMF.tsum_coe]
        exact (PMF.coe_le_one _ _).trans le_self_add
    · have hne' : (A.machine.runClosedConfigFromCoins (coins ++ [b])
          (A.machine.initialConfig (autInput (x, d)))).tapes.state ≠ none := by
        intro heq; simp [heq] at hhalt
      exact ih (coins ++ [b]) hne'

/-! ### Proposition 4.6 (`hirsch.tex:919-977`) -/

/-- **Proposition 4.6** (`hirsch.tex:919-977`): if `(Pi, A)` is an automatizable heuristic proof
system for a distributional proving problem `(D, L)` with recursively enumerable language `L`, then
there exists an automatizer `A_Pi` for `(D, L)` whose median running time `medianTime A_Pi x d` is
polynomially bounded in `|x|`, `d`, and the length of the shortest `Pi^{(d)}`-proof of `x`. -/
theorem automatizer_of_automatizable_hps (P : DistProvingProblem)
    (hL : IsRecursivelyEnumerable P.lang) (Pi A : RandTM)
    (hPi : IsHeuristicProofSystem P Pi) (hA : IsAutomatizableBy P Pi A) :
    ∃ (APi : RandTM) (p : Polynomial ℕ),
      IsAutomatizer P APi ∧
      ∀ x ∈ P.lang, ∀ d : ℕ, 0 < d →
        medianTime APi x d ≤ p.eval (x.length + d + shortestProofLen Pi x d) := by
  classical
  obtain ⟨kL, StateL, hfinL, tmL, htmL⟩ := isRecursivelyEnumerable_iff.mp hL
  obtain ⟨⟨pTimePi, hPi_time⟩, _, hPi_sound⟩ := isHeuristicProofSystem_iff.mp hPi
  obtain ⟨⟨pLenA, hA_len⟩, ⟨pTimeA, hA_time⟩⟩ := isAutomatizableBy_iff.mp hA
  let instFL : Fintype StateL := Fintype.ofFinite StateL
  let eSL : StateL ↪ ℕ := (@Fintype.equivFin StateL instFL).toEmbedding.trans Fin.valEmbedding
  let descL : Universal.Desc :=
    @Universal.desc kL Bool StateL instFL inferInstance eSL Universal.eBit tmL
  have hrunWord_L (x : List Bool) (t : ℕ) :
      (Universal.runWord descL x t).isSome = decide (tmL.runFrom (tmL.initCfg x) t).Halted := by
    rw [@Universal.runWord_desc kL StateL instFL eSL tmL x t]
    split_ifs with h
    · exact (decide_eq_true h).symm
    · exact (decide_eq_false h).symm
  -- Compile `hpsInit`/`hpsRound` into `APi`.
  let LH (a : List Bool × ℕ) (r : ℕ) : ℕ :=
    4 * (autInput a).length + 2 * r + 6 + 1000 * (2 * r + 4)
  have hLH_mono (a : List Bool × ℕ) : Monotone (LH a) := fun r₁ r₂ h => by
    dsimp only [LH]; omega
  have hLH_poly : ∃ Q : Polynomial ℕ, ∀ a r, LH a r ≤ Q.eval ((autInput a).length + r) := by
    refine ⟨Polynomial.C 2010 * Polynomial.X + Polynomial.C 5000, fun a r => ?_⟩
    dsimp only [LH]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hLH_bound (a : List Bool × ℕ) (r : ℕ) (st : HpsState) (hinv : hpsInv a r st) :
      (encHpsState st).length ≤ LH a r := by
    rcases st with ⟨⟨xd, r'⟩, sts⟩
    rcases hinv with ⟨hxd, hr, hlen, hcs_le⟩
    dsimp only at hxd hr hlen hcs_le
    have hlst := length_encList_option_bits_le sts r hcs_le
    rw [hlen] at hlst
    have henc : (encHpsState ((xd, r'), sts)).length =
        2 * (2 * (autInput xd).length + 1 + r') + 1 +
          (encList (encOption encBits) sts).length := by
      rw [encHpsState, length_encPair, length_encPair, encUnary_apply, List.length_replicate]
    rw [henc, hxd, hr]
    dsimp only [LH]; omega
  obtain ⟨kH, StateH, hfinH, MH, TpolyH, hdivH, hlowH, hupH⟩ :=
    exists_semidecision_machine hpsInit (hpsRound descL Pi A pTimePi) hpsInit_polyTime
      (hpsRound_ppt descL Pi A pTimePi) hpsInv hpsInv_zero (hpsInv_step descL Pi A pTimePi)
      LH hLH_mono hLH_poly hLH_bound
  let APi : RandTM := ⟨kH, StateH, MH⟩
  let pBound : Polynomial ℕ :=
    TpolyH.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1 +
      Polynomial.C 1000 * pTimeA.comp (Polynomial.X + pLenA))
  refine ⟨APi, pBound, ?_, ?_⟩
  · -- Part 1: `IsAutomatizer P APi`.
    rw [isAutomatizer_iff, isCorrectAutomatizer_iff]
    refine ⟨by norm_num, fun _ _ _ => by norm_num, ?_, ?_, ?_⟩
    · rw [divergesOrAccepts_iff]
      intro x d _ t final hmem hhalt
      exact hdivH (x, d) t final hmem hhalt
    · intro x hx d _
      obtain ⟨t₀, ht₀⟩ := (htmL x).mp hx
      refine le_antisymm (acceptProb_le_one APi x d) ?_
      have h1 := hpsRound_hit_of_runWord descL Pi A pTimePi x d t₀
        (by rw [hrunWord_L, decide_eq_true ht₀])
      have h2 := hlowH (x, d) (t₀ + 1)
      rw [h1] at h2
      exact (h2.trans_eq (acceptProbLe_eq APi x d _).symm).trans
        (acceptProbLe_le_acceptProb APi x d _)
    · -- Soundness (`hirsch.tex:951-959`).
      intro n d hd
      have hexp300 : (1000 : ℝ) * Real.exp (-300) < 1 / 4 := by
        have h4000 : (4000 : ℝ) < Real.exp 300 := by
          have h1 : (4 : ℝ) < Real.exp 2 := by
            have h1' := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
            have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith
          have hpow : (4 : ℝ) ^ 6 < Real.exp 12 := by
            rw [show Real.exp 12 = (Real.exp 2) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
            exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
          have h12 : Real.exp 12 ≤ Real.exp 300 := Real.exp_le_exp.mpr (by norm_num)
          norm_num at hpow; linarith
        rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 300)]
        linarith
      have hsub : {x | (1 / 4 : ℝ) < (acceptProb APi x d).toReal} ∩ (P.ens.dist n).support ⊆
          {x | ∃ w : List Bool, (1 / 4 : ℝ) < (hpsAcceptProb Pi x w d).toReal} := by
        intro x ⟨hx_gt, hx_sup⟩
        by_contra hnot
        simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hnot
        have hx_notL : x ∉ P.lang := P.support_not_mem n x hx_sup
        have hno (t : ℕ) : (Universal.runWord descL x t).isSome = false := by
          rw [hrunWord_L, decide_eq_false fun hh => hx_notL ((htmL x).mpr ⟨t, hh⟩)]
        have hver (w : List Bool) :
            ProbComp.eval (hpsVerify Pi pTimePi x w d) true ≤ ENNReal.ofReal (Real.exp (-300)) := by
          have hacc_eq := hpsAcceptProb_eq_le_of_halted Pi x w d
            (pTimePi.eval (d + x.length + w.length)) (hPi_time x w d hd)
          have hlt := eval_hpsVerify_true_lt Pi pTimePi x w d (by rw [← hacc_eq]; exact hnot w)
          rw [← ENNReal.ofReal_toReal
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
          exact ENNReal.ofReal_le_ofReal hlt.le
        have hAPi_le : acceptProb APi x d ≤
            (1000 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-300)) := by
          rw [acceptProb_eq_iSup]
          refine iSup_le fun t => (acceptProbLe_le_stopProbLe APi x d t).trans ?_
          rw [stopProbLe_eq]
          refine (hupH (x, d) t).trans ?_
          rw [hitProbSup_eq_iSup]
          refine iSup_le fun m => ?_
          have hup_m := hpsRound_hit_upper descL Pi A pTimePi x d (ENNReal.ofReal (Real.exp (-300)))
            hno hver m 0 (List.replicate 1000 (some [])) List.length_replicate
          have hcnt :
              (List.replicate 1000 (some ([] : List Bool))).countP Option.isSome = 1000 := by
            rw [List.countP_replicate]; rfl
          rw [hcnt] at hup_m
          exact hup_m
        have hreal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hAPi_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
        norm_num at hreal
        simp only [Set.mem_ofPred_eq] at hx_gt
        linarith
      have hmeas_sup :
          (P.ens.dist n).toOuterMeasure {x | (1 / 4 : ℝ) < (acceptProb APi x d).toReal} =
          (P.ens.dist n).toOuterMeasure
            ({x | (1 / 4 : ℝ) < (acceptProb APi x d).toReal} ∩ (P.ens.dist n).support) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun r => ?_
        by_cases hsup : r ∈ (P.ens.dist n).support
        · simp [Set.indicator_apply, hsup]
        · have hz := (PMF.apply_eq_zero_iff _ _).mpr hsup
          simp [Set.indicator_apply, hz]
      have hle := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := (P.ens.dist n).toOuterMeasure) hsub)
      rw [← hmeas_sup] at hle
      simpa only [one_mul] using hle.trans_lt (hPi_sound n d hd)
  · -- Part 2: Median running time bound (`hirsch.tex:963-977`).
    intro x hx d hd
    let Lmax := pLenA.eval (d + x.length + shortestProofLen Pi x d)
    let T₀ := pTimeA.eval (x.length + d + Lmax)
    let good (w : List Bool) : Prop := IsHPSProof Pi x d w ∧ w.length ≤ Lmax
    have hA_T0_half : (1 / 2 : ℝ) ≤
        ((BitString.uniformList T₀).toOuterMeasure
          {cs | let cfg := A.machine.runClosedConfigFromCoins cs
                  (A.machine.initialConfig (autInput (x, d)))
                cfg.tapes.state = none ∧ good cfg.tapes.output}).toReal := by
      have hle_T0 (t : ℕ) :
          (ProbComp.eval (A.machine.runClosedConfigFrom t
            (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
            {c | c.tapes.state = none ∧ good c.tapes.output} ≤
          (BitString.uniformList T₀).toOuterMeasure
            {cs | let cfg := A.machine.runClosedConfigFromCoins cs
                    (A.machine.initialConfig (autInput (x, d)))
                  cfg.tapes.state = none ∧ good cfg.tapes.output} := by
        by_cases ht : t ≤ T₀
        · have hmono := A.machine.toOuterMeasure_halted_monotone
            (cfg := A.machine.initialConfig (autInput (x, d)))
            (S := {c | c.tapes.state = none ∧ good c.tapes.output})
            (hS := fun _ hc => (Set.mem_ofPred.mp hc).1) ht
          refine hmono.trans_eq ?_
          dsimp only
          rw [eval_runClosedConfigFrom_eq_map_coins, PMF.toOuterMeasure_map_apply]
          rfl
        · have hT0_le : T₀ ≤ t := by omega
          rw [eval_runClosedConfigFrom_eq_map_coins, PMF.toOuterMeasure_map_apply,
            ← BitString.uniformList_take hT0_le, PMF.toOuterMeasure_map_apply]
          refine PMF.toOuterMeasure_mono _ fun cs ⟨hmem, _⟩ => ?_
          simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmem ⊢
          rcases hmem with ⟨hst, hproof, hlen_w⟩
          set tw := pTimeA.eval (x.length + d + (A.machine.runClosedConfigFromCoins cs
            (A.machine.initialConfig (autInput (x, d)))).tapes.output.length)
          have htw_le : tw ≤ T₀ := polynomial_nat_eval_mono pTimeA (by omega)
          have htw_halt : (A.machine.runClosedConfigFromCoins (cs.take tw)
              (A.machine.initialConfig (autInput (x, d)))).tapes.state = none :=
            hA_time x hx d hd cs hst
          have htake_split : cs.take T₀ = cs.take tw ++ (cs.take T₀).drop tw :=
            (List.take_append_drop tw (cs.take T₀)).symm.trans (by
              rw [List.take_take, min_eq_left htw_le])
          have hT0_tapes : (A.machine.runClosedConfigFromCoins (cs.take T₀)
              (A.machine.initialConfig (autInput (x, d)))).tapes =
              (A.machine.runClosedConfigFromCoins (cs.take tw)
                (A.machine.initialConfig (autInput (x, d)))).tapes := by
            rw [htake_split, A.machine.replay_append]
            exact A.machine.tapes_runClosedConfigFromCoins_of_halted _ _ htw_halt
          have hT0_halt : (A.machine.runClosedConfigFromCoins (cs.take T₀)
              (A.machine.initialConfig (autInput (x, d)))).tapes.state = none := by
            rw [hT0_tapes]; exact htw_halt
          have hfull_tapes : (A.machine.runClosedConfigFromCoins cs
              (A.machine.initialConfig (autInput (x, d)))).tapes =
              (A.machine.runClosedConfigFromCoins (cs.take T₀)
                (A.machine.initialConfig (autInput (x, d)))).tapes := by
            have hsplit : cs = cs.take T₀ ++ cs.drop T₀ := (List.take_append_drop T₀ cs).symm
            conv_lhs => rw [hsplit]
            rw [A.machine.replay_append]
            exact A.machine.tapes_runClosedConfigFromCoins_of_halted _ _ hT0_halt
          rw [← hfull_tapes]
          exact ⟨hst, hproof, hlen_w⟩
      have hsup_le : (⨆ t, (ProbComp.eval (A.machine.runClosedConfigFrom t
          (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
          {c | c.tapes.state = none ∧ good c.tapes.output}) ≤
          (BitString.uniformList T₀).toOuterMeasure
            {cs | let cfg := A.machine.runClosedConfigFromCoins cs
                    (A.machine.initialConfig (autInput (x, d)))
                  cfg.tapes.state = none ∧ good cfg.tapes.output} := iSup_le hle_T0
      exact (hA_len x hx d hd).trans
        (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hsup_le)
    have hgood_ver (w : List Bool) (hw : good w) :
        ProbComp.eval (hpsVerify Pi pTimePi x w d) false ≤ ENNReal.ofReal (Real.exp (-100)) := by
      have hacc_eq := hpsAcceptProb_eq_le_of_halted Pi x w d
        (pTimePi.eval (d + x.length + w.length)) (hPi_time x w d hd)
      have hlt := eval_hpsVerify_false_lt Pi pTimePi x w d
        (by rw [← hacc_eq]; exact isHPSProof_iff.mp hw.1)
      rw [← ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
      exact ENNReal.ofReal_le_ofReal hlt.le
    have hcf_le : copyFail Pi A pTimePi x d T₀ (some []) ≤ ENNReal.ofReal (3 / 4) := by
      have hinit_ne : (A.machine.runClosedConfigFromCoins []
          (A.machine.initialConfig (autInput (x, d)))).tapes.state ≠ none := by
        simp [runClosedConfigFromCoins, MultiTapeMachine.initialConfig, Cfg.init]
      have h1 := copyFail_le_miss_add Pi A pTimePi x d good (ENNReal.ofReal (Real.exp (-100)))
        hgood_ver T₀ [] hinit_ne
      simp only [List.nil_append] at h1
      have hcompl := PMF.toOuterMeasure_toReal_add_compl (BitString.uniformList T₀)
        {cs | let cfg := A.machine.runClosedConfigFromCoins cs
                (A.machine.initialConfig (autInput (x, d)))
              cfg.tapes.state = none ∧ good cfg.tapes.output}
      have hexp100 : Real.exp (-100) < 1 / 4 := by
        have h4 : (4 : ℝ) < Real.exp 100 := by
          have := Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0); linarith
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 100) (by norm_num)]; linarith
      have hmiss_le : ((BitString.uniformList T₀).toOuterMeasure
          {cs | ¬ ((A.machine.runClosedConfigFromCoins cs
                  (A.machine.initialConfig (autInput (x, d)))).tapes.state = none ∧
                good (A.machine.runClosedConfigFromCoins cs
                  (A.machine.initialConfig (autInput (x, d)))).tapes.output)}).toReal ≤ 1 / 2 := by
        have hset_eq : {cs : List Bool | ¬ ((A.machine.runClosedConfigFromCoins cs
                (A.machine.initialConfig (autInput (x, d)))).tapes.state = none ∧
              good (A.machine.runClosedConfigFromCoins cs
                (A.machine.initialConfig (autInput (x, d)))).tapes.output)} =
            {cs | let cfg := A.machine.runClosedConfigFromCoins cs
                    (A.machine.initialConfig (autInput (x, d)))
                  cfg.tapes.state = none ∧ good cfg.tapes.output}ᶜ := by
          ext cs; rfl
        rw [hset_eq]; linarith
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
      rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
      rw [← ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (copyFail_le_one Pi A pTimePi x d T₀ (some [])))]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hhit_half : (1 / 2 : ℝ) ≤
        (hitProb (hpsRound descL Pi A pTimePi) (1000 * T₀) (hpsInit (x, d))).toReal := by
      have hfail := hpsRound_fail_upper descL Pi A pTimePi x d (1000 * T₀) 0
        (List.replicate 1000 (some [])) List.length_replicate
      have hprod_le : (∏ j : Fin 1000,
            copyFail Pi A pTimePi x d (stepsFor 1000 0 j.val (1000 * T₀))
              ((List.replicate 1000 (some ([] : List Bool))).getD j.val none)) ≤
          ENNReal.ofReal ((3 / 4 : ℝ) ^ 1000) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        calc ∏ j : Fin 1000,
              copyFail Pi A pTimePi x d (stepsFor 1000 0 j.val (1000 * T₀))
                ((List.replicate 1000 (some ([] : List Bool))).getD j.val none)
            ≤ ∏ _j : Fin 1000, ENNReal.ofReal (3 / 4) := by
              refine Finset.prod_le_prod fun j _ => ?_
              rw [stepsFor_mul j.isLt T₀]
              have hget : (List.replicate 1000 (some ([] : List Bool))).getD j.val none =
                  some [] := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by rw [List.length_replicate]; exact j.isLt),
                  Option.getD_some, List.getElem_replicate]
              rw [hget]; exact hcf_le
          _ = ENNReal.ofReal (3 / 4) ^ 1000 := by simp
      have hpow_le : (3 / 4 : ℝ) ^ 1000 ≤ 1 / 2 := by
        have h1 : (3 / 4 : ℝ) ^ 1000 ≤ (3 / 4 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
        have h2 : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2 := by norm_num
        exact h1.trans h2
      have hfail_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfail.trans hprod_le)
      rw [ENNReal.toReal_sub_of_le (hitProb_le_one _ _ _) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at hfail_real
      change 1 - (hitProb (hpsRound descL Pi A pTimePi) (1000 * T₀) (hpsInit (x, d))).toReal ≤ _
        at hfail_real
      have hhalf := hfail_real.trans hpow_le
      linarith
    have hmed_le : medianTime APi x d ≤
        TpolyH.eval ((autInput (x, d)).length + 1000 * T₀) :=
      medianTime_le_of_le (hhit_half.trans (ENNReal.toReal_mono (stopProbLe_ne_top APi x d _)
        (((hlowH (x, d) (1000 * T₀)).trans_eq (acceptProbLe_eq APi x d _).symm).trans
          (acceptProbLe_le_stopProbLe _ _ _ _))))
    refine hmed_le.trans ?_
    dsimp only [pBound]
    rw [Polynomial.eval_comp]
    refine polynomial_nat_eval_mono TpolyH ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X]
    have haut : (autInput (x, d)).length = 2 * x.length + 1 + d := autInput_length x d
    have hLmax_eq : Lmax = pLenA.eval (x.length + d + shortestProofLen Pi x d) := by
      dsimp only [Lmax]; congr 1; omega
    have hT0_le : T₀ ≤ pTimeA.eval ((x.length + d + shortestProofLen Pi x d) +
        pLenA.eval (x.length + d + shortestProofLen Pi x d)) := by
      dsimp only [T₀]
      rw [hLmax_eq]
      exact polynomial_nat_eval_mono pTimeA (by omega)
    omega

end Papers.arxiv_0908_2707
