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

public import CslibFrontier.Computability.Probabilistic.PPT
public import Papers.arxiv_0908_2707.Certification
public import Papers.arxiv_0908_2707.Defs
public import Papers.arxiv_0908_2707.OptimalAutomatizerAux
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith
import Papers.arxiv_0908_2707.MachineTools

/-!
# Universal Certified Round-Robin Machine for Theorem 3.4

This module compiles the optimal automatizer `U` of Theorem 3.4 (`hirsch.tex:720-741`) from a
semidecision machine `tmL` for `L` and a PPT sampler `S_D` for `D`, establishing:
1. `DivergesOrAccepts U`;
2. guaranteed acceptance within `TpolyU(|autInput (x, d)| + t + 1)` steps whenever `tmL` halts on
   `x` within `t` steps;
3. the soundness upper bound `acceptProb U x d ≤ ∑ j < s, ∑' u, condFirstHit j ... * cSched ...`
   whenever `tmL` does not halt on `x`;
4. the single-process simulation lower bound
   `∑ u < T₀, condFirstHit i₀ ... * cSched ... ≤ acceptProbLe U x d (TpolyU(|autInput| + s * T₀))`
   for every `i₀ < s`.
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal

/-- Certification acceptance probability `c_T^j` for sampler `S_D`, input length `n`, error
parameter `d`, process index `j`, and step threshold `T`. -/
@[expose] noncomputable def cSched (S_D : ℕ → ProbComp (List Bool)) (n d j T : ℕ) : ℝ≥0∞ :=
  ProbComp.eval (certifyProg (S_D n) (trialDesc j (optD' n d) T)
    (optD' n d) (optK n d) (optL n d) (optF n d)) true

/-- `cSched` is bounded by `1`. -/
theorem cSched_le_one (S_D : ℕ → ProbComp (List Bool)) (n d j T : ℕ) :
    cSched S_D n d j T ≤ 1 :=
  PMF.coe_le_one _ _

/-- `cSched` is antitone in the step budget `T`. -/
theorem cSched_anti (S_D : ℕ → ProbComp (List Bool)) (n d j : ℕ) :
    Antitone (cSched S_D n d j) := fun _ _ hle =>
  certifyProg_accept_antitone (S_D n) (fun r => eval_trialDesc_mono j (optD' n d) r hle)
    (optD' n d) (optK n d) (optL n d) (optF n d)

/-! ### Round-robin state, transition, PPT compilation, and probability bounds -/

private abbrev OptState : Type := ((List Bool × ℕ) × ℕ) × List (Option (List Bool))

private def encOptState : OptState ↪ List Bool :=
  encPair (encPair autInput encUnary) (encList (encOption encBits))

private def optInit (a : List Bool × ℕ) : OptState :=
  ((a, 0), List.replicate (optS a.1.length) (some []))

private noncomputable def optRound (descL : Universal.Desc) (S_D : ℕ → ProbComp (List Bool))
    (st : OptState) : ProbComp (Option OptState) :=
  let x := st.1.1.1
  let d := st.1.1.2
  let r := st.1.2
  let states := st.2
  if (Universal.runWord descL x r).isSome then
    pure none
  else
    let s := optS x.length
    let j := r % s
    match states.getD j none with
    | none => pure (some (((x, d), r + 1), states))
    | some coins => do
        let b ← ProbComp.uniform Bool
        let coins' := coins ++ [b]
        let d' := optD' x.length d
        if rawAccept j coins' (autInput (x, d')) then
          let cert ← certifyProg (S_D x.length) (trialDesc j d' coins'.length)
            d' (optK x.length d) (optL x.length d) (optF x.length d)
          if cert then pure none
          else pure (some (((x, d), r + 1), setListAt states j none))
        else
          pure (some (((x, d), r + 1), setListAt states j (some coins')))

private theorem optInit_polyTime : ComputableInPolyTime optInit autInput encOptState := by
  have hlen : ComputableInPolyTime (fun a : List Bool × ℕ => optS a.1.length) autInput encUnary :=
    computableInPolyTime_optS.comp
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary))
  exact (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0)).prod
    (ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const (some ([] : List Bool))))

private theorem optRound_ppt (descL : Universal.Desc) (S_D : ℕ → ProbComp (List Bool))
    (hSD_ppt : IsPPTOn encUnary encBits S_D) :
    IsPPTOn encOptState (encOption encOptState) (optRound descL S_D) := by
  have hst_xd : ComputableInPolyTime (fun st : OptState => st.1.1) encOptState autInput :=
    (ComputableInPolyTime.fst autInput encUnary).comp
      (ComputableInPolyTime.fst (encPair autInput encUnary) (encList (encOption encBits)))
  have hst_x : ComputableInPolyTime (fun st : OptState => st.1.1.1) encOptState encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp hst_xd
  have hst_d : ComputableInPolyTime (fun st : OptState => st.1.1.2) encOptState encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp hst_xd
  have hst_r : ComputableInPolyTime (fun st : OptState => st.1.2) encOptState encUnary :=
    (ComputableInPolyTime.snd autInput encUnary).comp
      (ComputableInPolyTime.fst (encPair autInput encUnary) (encList (encOption encBits)))
  have hst_states : ComputableInPolyTime (fun st : OptState => st.2) encOptState
      (encList (encOption encBits)) :=
    ComputableInPolyTime.snd (encPair autInput encUnary) (encList (encOption encBits))
  have hst_n : ComputableInPolyTime (fun st : OptState => st.1.1.1.length) encOptState encUnary :=
    ComputableInPolyTime.length_bits_comp hst_x
  have hst_nd : ComputableInPolyTime (fun st : OptState => (st.1.1.1.length, st.1.1.2))
      encOptState (encPair encUnary encUnary) := hst_n.prod hst_d
  have hst_s : ComputableInPolyTime (fun st : OptState => optS st.1.1.1.length)
      encOptState encUnary := computableInPolyTime_optS.comp hst_n
  have hst_j : ComputableInPolyTime (fun st : OptState => st.1.2 % optS st.1.1.1.length)
      encOptState encUnary := ComputableInPolyTime.unary_mod' hst_r hst_s
  have hst_entry : ComputableInPolyTime
      (fun st : OptState => st.2.getD (st.1.2 % optS st.1.1.1.length) none)
      encOptState (encOption encBits) :=
    ComputableInPolyTime.listGetDWithInput hst_states hst_j none
  have hcondL : ComputableInPolyTime
      (fun st : OptState => (Universal.runWord descL st.1.1.1 st.1.2).isSome)
      encOptState encBool :=
    ComputableInPolyTime.optionIsSome
      (Universal.computableInPolyTime_runWord (ComputableInPolyTime.const descL) hst_x hst_r)
  have hcondEntry : ComputableInPolyTime
      (fun st : OptState => (st.2.getD (st.1.2 % optS st.1.1.1.length) none).isSome)
      encOptState encBool := ComputableInPolyTime.optionIsSome hst_entry
  have hskip : ComputableInPolyTime
      (fun st : OptState => some (((st.1.1.1, st.1.1.2), st.1.2 + 1), st.2))
      encOptState (encOption encOptState) :=
    (ComputableInPolyTime.optionSome encOptState).comp
      ((hst_xd.prod (ComputableInPolyTime.unary_add' hst_r (ComputableInPolyTime.const 1))).prod
        hst_states)
  let encSB := encPair encOptState encBool
  have hfstSB := ComputableInPolyTime.fst encOptState encBool
  have hsndSB := ComputableInPolyTime.snd encOptState encBool
  have hsb_coins : ComputableInPolyTime
      (fun p : OptState × Bool => (p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [])
      encSB encBits :=
    ComputableInPolyTime.optionGetDWithInput (hst_entry.comp hfstSB)
      (ComputableInPolyTime.const [])
  have hsb_b : ComputableInPolyTime (fun p : OptState × Bool => [p.2]) encSB encBits :=
    (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits)
      (f := fun b => [b]) (fun _ => rfl)).comp hsndSB
  have hsb_coins' : ComputableInPolyTime
      (fun p : OptState × Bool =>
        (p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [] ++ [p.2])
      encSB encBits := ComputableInPolyTime.bitsAppend hsb_coins hsb_b
  have hsb_j : ComputableInPolyTime (fun p : OptState × Bool => p.1.1.2 % optS p.1.1.1.1.length)
      encSB encUnary := hst_j.comp hfstSB
  have hsb_n : ComputableInPolyTime (fun p : OptState × Bool => p.1.1.1.1.length)
      encSB encUnary := hst_n.comp hfstSB
  have hsb_nd : ComputableInPolyTime (fun p : OptState × Bool => (p.1.1.1.1.length, p.1.1.1.2))
      encSB (encPair encUnary encUnary) := hst_nd.comp hfstSB
  have hsb_d' : ComputableInPolyTime
      (fun p : OptState × Bool => optD' p.1.1.1.1.length p.1.1.1.2) encSB encUnary :=
    computableInPolyTime_optD'.comp hsb_nd
  have hsb_f : ComputableInPolyTime
      (fun p : OptState × Bool => optF p.1.1.1.1.length p.1.1.1.2) encSB encUnary :=
    computableInPolyTime_optF.comp hsb_nd
  have hsb_k : ComputableInPolyTime
      (fun p : OptState × Bool => optK p.1.1.1.1.length p.1.1.1.2) encSB encUnary :=
    computableInPolyTime_optK.comp hsb_nd
  have hsb_l : ComputableInPolyTime
      (fun p : OptState × Bool => optL p.1.1.1.1.length p.1.1.1.2) encSB encUnary :=
    computableInPolyTime_optL.comp hsb_nd
  have hsb_aut : ComputableInPolyTime
      (fun p : OptState × Bool => autInput (p.1.1.1.1, optD' p.1.1.1.1.length p.1.1.1.2))
      encSB encBits :=
    (ComputableInPolyTime.of_eq (encIn := autInput) (encOut := encBits)
      (f := autInput) (fun _ => rfl)).comp ((hst_x.comp hfstSB).prod hsb_d')
  have hsb_raw : ComputableInPolyTime
      (fun p : OptState × Bool =>
        rawAccept (p.1.1.2 % optS p.1.1.1.1.length)
          ((p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [] ++ [p.2])
          (autInput (p.1.1.1.1, optD' p.1.1.1.1.length p.1.1.1.2)))
      encSB encBool := computableInPolyTime_rawAccept hsb_j hsb_coins' hsb_aut
  have hsb_sample : IsPPTOn encSB encBits (fun p : OptState × Bool => S_D p.1.1.1.1.length) :=
    hSD_ppt.preprocess hsb_n
  have hsb_trial : IsPPTOn (encPair encSB encBits) encBool
      (fun q : (OptState × Bool) × List Bool =>
        trialDesc (q.1.1.1.2 % optS q.1.1.1.1.1.length)
          (optD' q.1.1.1.1.1.length q.1.1.1.1.2)
          ((q.1.1.2.getD (q.1.1.1.2 % optS q.1.1.1.1.1.length) none).getD [] ++ [q.1.2]).length
          q.2) := by
    have hT : ComputableInPolyTime
        (fun q : (OptState × Bool) × List Bool =>
          ((q.1.1.2.getD (q.1.1.1.2 % optS q.1.1.1.1.1.length) none).getD [] ++ [q.1.2]).length)
        (encPair encSB encBits) encUnary :=
      ComputableInPolyTime.length_bits_comp
        (hsb_coins'.comp (ComputableInPolyTime.fst encSB encBits))
    have hdraw : IsPPTOn (encPair encSB encBits) encBits
        (fun q : (OptState × Bool) × List Bool =>
          BitString.sampleList
            ((q.1.1.2.getD (q.1.1.1.2 % optS q.1.1.1.1.1.length) none).getD [] ++
              [q.1.2]).length) :=
      isPPTOn_sampleList.preprocess hT
    have hmap_ppt : IsPPTOn (encPair encSB encBits) encBool
        (fun q : (OptState × Bool) × List Bool => do
          let cs ← BitString.sampleList
            ((q.1.1.2.getD (q.1.1.1.2 % optS q.1.1.1.1.1.length) none).getD [] ++ [q.1.2]).length
          pure (procAccept (q.1.1.1.2 % optS q.1.1.1.1.1.length) cs
            (autInput (q.2, optD' q.1.1.1.1.1.length q.1.1.1.1.2)))) := by
      refine IsPPTOn.bind_with hdraw ?_
      have hf1 := ComputableInPolyTime.fst (encPair encSB encBits) encBits
      have hf11 := (ComputableInPolyTime.fst encSB encBits).comp hf1
      have hf12 := (ComputableInPolyTime.snd encSB encBits).comp hf1
      have hcs := ComputableInPolyTime.snd (encPair encSB encBits) encBits
      have haut_r : ComputableInPolyTime
          (fun z : ((OptState × Bool) × List Bool) × List Bool =>
            autInput (z.1.2, optD' z.1.1.1.1.1.1.length z.1.1.1.1.1.2))
          (encPair (encPair encSB encBits) encBits) encBits :=
        (ComputableInPolyTime.of_eq (encIn := autInput) (encOut := encBits)
          (f := autInput) (fun _ => rfl)).comp (hf12.prod (hsb_d'.comp hf11))
      exact (computableInPolyTime_procAccept (hsb_j.comp hf11) hcs haut_r).isPPTOn
    refine hmap_ppt.congr fun q => ?_
    rw [eval_trialDesc, ProbComp.eval_bind, BitString.eval_sampleList]
    simp [PMF.map, Function.comp_def]
  have hsb_cert : IsPPTOn encSB encBool
      (fun p : OptState × Bool =>
        certifyProg (S_D p.1.1.1.1.length)
          (trialDesc (p.1.1.2 % optS p.1.1.1.1.length)
            (optD' p.1.1.1.1.length p.1.1.1.2)
            ((p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [] ++ [p.2]).length)
          (optD' p.1.1.1.1.length p.1.1.1.2)
          (optK p.1.1.1.1.length p.1.1.1.2)
          (optL p.1.1.1.1.length p.1.1.1.2)
          (optF p.1.1.1.1.length p.1.1.1.2)) :=
    isPPTOn_certifyProg hsb_sample hsb_trial hsb_d' hsb_k hsb_l hsb_f
  have hsb_kill : ComputableInPolyTime
      (fun p : OptState × Bool =>
        some (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 + 1),
          setListAt p.1.2 (p.1.1.2 % optS p.1.1.1.1.length) none))
      encSB (encOption encOptState) :=
    (ComputableInPolyTime.optionSome encOptState).comp
      (((hst_xd.comp hfstSB).prod
        (ComputableInPolyTime.unary_add' (hst_r.comp hfstSB) (ComputableInPolyTime.const 1))).prod
        (computableInPolyTime_setListAt (hst_states.comp hfstSB) hsb_j
          (ComputableInPolyTime.const none)))
  have hsb_keep : ComputableInPolyTime
      (fun p : OptState × Bool =>
        some (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 + 1),
          setListAt p.1.2 (p.1.1.2 % optS p.1.1.1.1.length)
            (some ((p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [] ++ [p.2]))))
      encSB (encOption encOptState) :=
    (ComputableInPolyTime.optionSome encOptState).comp
      (((hst_xd.comp hfstSB).prod
        (ComputableInPolyTime.unary_add' (hst_r.comp hfstSB) (ComputableInPolyTime.const 1))).prod
        (computableInPolyTime_setListAt (hst_states.comp hfstSB) hsb_j
          ((ComputableInPolyTime.optionSome encBits).comp hsb_coins')))
  have hsb_then : IsPPTOn encSB (encOption encOptState)
      (fun p : OptState × Bool => do
        let cert ← certifyProg (S_D p.1.1.1.1.length)
          (trialDesc (p.1.1.2 % optS p.1.1.1.1.length)
            (optD' p.1.1.1.1.length p.1.1.1.2)
            ((p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [] ++ [p.2]).length)
          (optD' p.1.1.1.1.length p.1.1.1.2)
          (optK p.1.1.1.1.length p.1.1.1.2)
          (optL p.1.1.1.1.length p.1.1.1.2)
          (optF p.1.1.1.1.length p.1.1.1.2)
        if cert then pure none
        else pure (some (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 + 1),
          setListAt p.1.2 (p.1.1.2 % optS p.1.1.1.1.length) none))) := by
    refine IsPPTOn.bind_with hsb_cert ?_
    have hres :=
      (ComputableInPolyTime.ite' (ComputableInPolyTime.snd encSB encBool)
        (ComputableInPolyTime.const (none : Option OptState))
        (hsb_kill.comp (ComputableInPolyTime.fst encSB encBool))).isPPTOn
    refine hres.congr fun z => ?_
    cases z.2 <;> simp
  have hsb_body : IsPPTOn encSB (encOption encOptState)
      (fun p : OptState × Bool =>
        if rawAccept (p.1.1.2 % optS p.1.1.1.1.length)
            ((p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [] ++ [p.2])
            (autInput (p.1.1.1.1, optD' p.1.1.1.1.length p.1.1.1.2)) then
          do
            let cert ← certifyProg (S_D p.1.1.1.1.length)
              (trialDesc (p.1.1.2 % optS p.1.1.1.1.length)
                (optD' p.1.1.1.1.length p.1.1.1.2)
                ((p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [] ++ [p.2]).length)
              (optD' p.1.1.1.1.length p.1.1.1.2)
              (optK p.1.1.1.1.length p.1.1.1.2)
              (optL p.1.1.1.1.length p.1.1.1.2)
              (optF p.1.1.1.1.length p.1.1.1.2)
            if cert then pure none
            else pure (some (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 + 1),
              setListAt p.1.2 (p.1.1.2 % optS p.1.1.1.1.length) none))
        else
          pure (some (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 + 1),
            setListAt p.1.2 (p.1.1.2 % optS p.1.1.1.1.length)
              (some ((p.1.2.getD (p.1.1.2 % optS p.1.1.1.1.length) none).getD [] ++ [p.2]))))) :=
    IsPPTOn.cond hsb_raw hsb_then hsb_keep.isPPTOn
  have hactive : IsPPTOn encOptState (encOption encOptState)
      (fun st : OptState => do
        let b ← ProbComp.uniform Bool
        if rawAccept (st.1.2 % optS st.1.1.1.length)
            ((st.2.getD (st.1.2 % optS st.1.1.1.length) none).getD [] ++ [b])
            (autInput (st.1.1.1, optD' st.1.1.1.length st.1.1.2)) then
          do
            let cert ← certifyProg (S_D st.1.1.1.length)
              (trialDesc (st.1.2 % optS st.1.1.1.length)
                (optD' st.1.1.1.length st.1.1.2)
                ((st.2.getD (st.1.2 % optS st.1.1.1.length) none).getD [] ++ [b]).length)
              (optD' st.1.1.1.length st.1.1.2)
              (optK st.1.1.1.length st.1.1.2)
              (optL st.1.1.1.length st.1.1.2)
              (optF st.1.1.1.length st.1.1.2)
            if cert then pure none
            else pure (some (((st.1.1.1, st.1.1.2), st.1.2 + 1),
              setListAt st.2 (st.1.2 % optS st.1.1.1.length) none))
        else
          pure (some (((st.1.1.1, st.1.1.2), st.1.2 + 1),
            setListAt st.2 (st.1.2 % optS st.1.1.1.length)
              (some ((st.2.getD (st.1.2 % optS st.1.1.1.length) none).getD [] ++ [b]))))) :=
    IsPPTOn.bind_with (isPPTOn_uniform_bool encOptState) hsb_body
  have hfull := IsPPTOn.cond hcondL
    (ComputableInPolyTime.const (none : Option OptState)).isPPTOn
    (IsPPTOn.cond hcondEntry hactive hskip.isPPTOn)
  refine hfull.congr fun st => ?_
  by_cases h1 : (Universal.runWord descL st.1.1.1 st.1.2).isSome = true
  · simp [optRound, h1]
  · simp only [optRound, h1]
    cases hget : st.2.getD (st.1.2 % optS st.1.1.1.length) none with
    | none => simp
    | some coins => simp

private def optInv (a : List Bool × ℕ) (r : ℕ) (st : OptState) : Prop :=
  st.1.1 = a ∧ st.1.2 = r ∧ st.2.length = optS a.1.length ∧
    ∀ o ∈ st.2, ∀ cs, o = some cs → cs.length ≤ r

private theorem optInv_zero (a : List Bool × ℕ) : optInv a 0 (optInit a) := by
  refine ⟨rfl, rfl, by simp [optInit], fun o ho cs hcs => ?_⟩
  simp only [optInit, List.mem_replicate] at ho
  rw [ho.2] at hcs
  cases hcs; simp

private theorem optInv_step (descL : Universal.Desc) (S_D : ℕ → ProbComp (List Bool))
    (a : List Bool × ℕ) (r : ℕ) (st : OptState) (hinv : optInv a r st) :
    ∀ st', some st' ∈ (ProbComp.eval (optRound descL S_D st)).support → optInv a (r + 1) st' := by
  rcases hinv with ⟨hxd, hr, hlen, hcs_le⟩
  intro st' hmem
  dsimp only [optRound] at hmem
  split_ifs at hmem with hLrun
  · simp [ProbComp.eval_pure] at hmem
  · cases hget : st.2.getD (st.1.2 % optS st.1.1.1.length) none with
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
        have hj_lt : st.1.2 % optS st.1.1.1.length < st.2.length := by
          rw [hlen, hxd]; exact Nat.mod_lt _ (optS_pos _)
        have hmem_s : some coins ∈ st.2 := by
          rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
          exact List.getElem_mem hj_lt
        exact hcs_le _ hmem_s coins rfl
      split_ifs at hb with hraw
      · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
        obtain ⟨cert, _, hcert⟩ := hb
        split_ifs at hcert
        · simp [ProbComp.eval_pure] at hcert
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hcert
          subst hcert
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

private theorem optRound_hit_of_runWord (descL : Universal.Desc) (S_D : ℕ → ProbComp (List Bool))
    (x : List Bool) (d t : ℕ) (hhalt : (Universal.runWord descL x t).isSome = true) :
    hitProb (optRound descL S_D) (t + 1) (optInit (x, d)) = 1 := by
  have haux : ∀ m (r : ℕ) (states : List (Option (List Bool))), r + m = t →
      hitProb (optRound descL S_D) (m + 1) (((x, d), r), states) = 1 := by
    intro m
    induction m with
    | zero =>
      intro r states hr
      have hr_eq : r = t := by omega
      rw [hitProb_succ]
      dsimp only [optRound]
      rw [hr_eq, hhalt, ite_eq_left rfl, ProbComp.eval_pure, PMF.pure_apply_self]
      have h0 : ∑' s' : OptState, (PMF.pure (none : Option OptState)) (some s') *
          hitProb (optRound descL S_D) 0 s' = 0 :=
        tsum_eq_zero_iff.mpr fun _ => by simp [PMF.pure_apply]
      rw [h0, add_zero]
    | succ m ih =>
      intro r states hr
      rw [hitProb_succ]
      have hone : ∀ o ∈ (ProbComp.eval (optRound descL S_D (((x, d), r), states))).support,
          match o with | none => True | some s' => hitProb (optRound descL S_D) (m + 1) s' = 1 := by
        intro o ho
        dsimp only [optRound] at ho
        split_ifs at ho
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ho; subst ho; trivial
        · cases hget : states.getD (r % optS x.length) none with
          | none =>
            rw [hget, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ho
            subst ho; exact ih (r + 1) states (by omega)
          | some coins =>
            rw [hget, ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
            obtain ⟨b, _, hb⟩ := ho
            split_ifs at hb
            · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
              obtain ⟨cert, _, hcert⟩ := hb
              split_ifs at hcert
              · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcert; subst hcert; trivial
              · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcert
                subst hcert; exact ih (r + 1) _ (by omega)
            · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
              subst hb; exact ih (r + 1) _ (by omega)
      have htsum : ∑' s' : OptState,
            (ProbComp.eval (optRound descL S_D (((x, d), r), states))) (some s') *
              hitProb (optRound descL S_D) (m + 1) s' =
          ∑' s' : OptState,
            (ProbComp.eval (optRound descL S_D (((x, d), r), states))) (some s') := by
        refine tsum_congr fun s' => ?_
        by_cases hs' : some s' ∈ (ProbComp.eval (optRound descL S_D (((x, d), r), states))).support
        · rw [hone (some s') hs', mul_one]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hs', zero_mul]
      rw [htsum, ← tsum_option_eq]
      exact PMF.tsum_coe _
  exact haux t 0 _ (by omega)

private theorem hitProb_bind_bool_expand (round : OptState → ProbComp (Option OptState)) (m : ℕ)
    (bodyB : Bool → ProbComp (Option OptState)) :
    (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) none +
      ∑' s' : OptState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) (some s') *
        hitProb round m s' =
    ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
      ((ProbComp.eval (bodyB b)) none +
        ∑' s' : OptState, (ProbComp.eval (bodyB b)) (some s') * hitProb round m s') := by
  let hfn (o : Option OptState) : ℝ≥0∞ := match o with | none => 1 | some s' => hitProb round m s'
  have hlhs :
      (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) none +
        ∑' s' : OptState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) (some s') *
          hitProb round m s' =
      ∑' o : Option OptState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) o * hfn o := by
    rw [tsum_option_eq]; simp [hfn]
  rw [hlhs, ProbComp.eval_bind]
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun b => ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left, tsum_option_eq]
  simp [hfn]

private theorem optRound_hit_upper (descL : Universal.Desc) (S_D : ℕ → ProbComp (List Bool))
    (x : List Bool) (d : ℕ) (hno : ∀ t, (Universal.runWord descL x t).isSome = false) :
    ∀ (m roundIdx : ℕ) (states : List (Option (List Bool))),
      states.length = optS x.length →
      hitProb (optRound descL S_D) m (((x, d), roundIdx), states) ≤
        ∑ j : Fin (optS x.length),
          remHit j.val (cSched S_D x.length d j.val) (autInput (x, optD' x.length d)) m
            (states.getD j.val none) := by
  intro m
  induction m with
  | zero => intro _ _ _; simp [hitProb_zero, remHit_zero]
  | succ m ih =>
    intro roundIdx states hlen
    let s := optS x.length
    let w := autInput (x, optD' x.length d)
    let j₀ : Fin s := ⟨roundIdx % s, Nat.mod_lt _ (optS_pos _)⟩
    rw [hitProb_succ]
    have hround_eq : optRound descL S_D (((x, d), roundIdx), states) =
        (match states.getD j₀.val none with
        | none => pure (some (((x, d), roundIdx + 1), states))
        | some coins => do
            let b ← ProbComp.uniform Bool
            let coins' := coins ++ [b]
            if rawAccept j₀.val coins' w then
              let cert ← certifyProg (S_D x.length) (trialDesc j₀.val (optD' x.length d)
                coins'.length) (optD' x.length d) (optK x.length d) (optL x.length d)
                (optF x.length d)
              if cert then pure none
              else pure (some (((x, d), roundIdx + 1), setListAt states j₀.val none))
            else
              pure (some (((x, d), roundIdx + 1), setListAt states j₀.val (some coins')))) := by
      dsimp only [optRound, s, w, j₀]; rw [hno roundIdx]; simp
    rw [hround_eq]
    cases hget : states.getD j₀.val none with
    | none =>
      have hnone0 : (ProbComp.eval (pure (some (((x, d), roundIdx + 1), states))) :
          PMF (Option OptState)) none = 0 := by simp [ProbComp.eval_pure, PMF.pure_apply]
      have hsum1 : ∑' s' : OptState,
          (ProbComp.eval (pure (some (((x, d), roundIdx + 1), states))) : PMF (Option OptState))
            (some s') * hitProb (optRound descL S_D) m s' =
          hitProb (optRound descL S_D) m (((x, d), roundIdx + 1), states) := by
        rw [tsum_eq_single (((x, d), roundIdx + 1), states)]
        · simp [ProbComp.eval_pure]
        · intro s' hs'; simp [ProbComp.eval_pure, PMF.pure_apply, hs']
      rw [hnone0, zero_add, hsum1]
      exact (ih (roundIdx + 1) states hlen).trans
        (Finset.sum_le_sum fun j _ => remHit_mono _ _ _ _ (Nat.le_succ m))
    | some coins =>
      let bodyB (b : Bool) : ProbComp (Option OptState) :=
        if rawAccept j₀.val (coins ++ [b]) w then
          certifyProg (S_D x.length) (trialDesc j₀.val (optD' x.length d) (coins ++ [b]).length)
            (optD' x.length d) (optK x.length d) (optL x.length d) (optF x.length d) >>=
            fun cert => if cert then pure none
              else pure (some (((x, d), roundIdx + 1), setListAt states j₀.val none))
        else
          pure (some (((x, d), roundIdx + 1), setListAt states j₀.val (some (coins ++ [b]))))
      change (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) none +
          ∑' s' : OptState, (ProbComp.eval (ProbComp.uniform Bool >>= bodyB)) (some s') *
            hitProb (optRound descL S_D) m s' ≤ _
      rw [hitProb_bind_bool_expand]
      let restSum : ℝ≥0∞ :=
        ∑ j ∈ Finset.univ.erase j₀,
          remHit j.val (cSched S_D x.length d j.val) w (m + 1) (states.getD j.val none)
      have htarget :
          ∑ j : Fin s,
            remHit j.val (cSched S_D x.length d j.val) w (m + 1) (states.getD j.val none) =
          ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
            (restSum + if rawAccept j₀.val (coins ++ [b]) w then
                cSched S_D x.length d j₀.val (coins.length + 1)
              else remHit j₀.val (cSched S_D x.length d j₀.val) w m (some (coins ++ [b]))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_comm]
        have hrem_j0 : remHit j₀.val (cSched S_D x.length d j₀.val) w (m + 1)
            (states.getD j₀.val none) =
            ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
              if rawAccept j₀.val (coins ++ [b]) w then
                cSched S_D x.length d j₀.val (coins.length + 1)
              else remHit j₀.val (cSched S_D x.length d j₀.val) w m (some (coins ++ [b])) := by
          rw [hget]; rfl
        rw [hrem_j0]
        simp_rw [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [htarget]
      refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
      dsimp only [bodyB]
      split_ifs with hraw
      · set certP := certifyProg (S_D x.length)
          (trialDesc j₀.val (optD' x.length d) (coins ++ [b]).length)
          (optD' x.length d) (optK x.length d) (optL x.length d) (optF x.length d)
        let kNext : OptState := (((x, d), roundIdx + 1), setListAt states j₀.val none)
        let certRes : ProbComp (Option OptState) :=
          certP >>= fun cert => if cert then pure none else pure (some kNext)
        have hcert_eval :
            (ProbComp.eval certRes) none +
              ∑' s' : OptState, (ProbComp.eval certRes) (some s') *
                hitProb (optRound descL S_D) m s' =
            ProbComp.eval certP true +
              ProbComp.eval certP false * hitProb (optRound descL S_D) m kNext := by
          have h1 : (ProbComp.eval certRes) none = ProbComp.eval certP true := by
            dsimp only [certRes]
            rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
            simp [ProbComp.eval_pure, PMF.pure_apply]
          have h2 (s' : OptState) : (ProbComp.eval certRes) (some s') =
              if s' = kNext then ProbComp.eval certP false else 0 := by
            dsimp only [certRes]
            rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
            by_cases hs : s' = kNext <;> simp [ProbComp.eval_pure, PMF.pure_apply, hs]
          rw [h1]; congr 1
          simp_rw [h2]
          rw [tsum_eq_single kNext]
          · simp
          · intro s' hs'; simp [hs']
        change (ProbComp.eval certRes) none +
            ∑' s' : OptState, (ProbComp.eval certRes) (some s') *
              hitProb (optRound descL S_D) m s' ≤ _
        rw [hcert_eval]
        have hlen' : (setListAt states j₀.val none).length = optS x.length := by
          rw [setListAt_length, hlen]
        have hih_kill : hitProb (optRound descL S_D) m kNext ≤ restSum := by
          refine (ih (roundIdx + 1) (setListAt states j₀.val none) hlen').trans ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have hj0_zero : remHit j₀.val (cSched S_D x.length d j₀.val) w m
              ((setListAt states j₀.val none).getD j₀.val none) = 0 := by
            rw [setListAt_getD_eq states (by rw [hlen]; exact j₀.isLt)]
            cases m <;> rfl
          rw [hj0_zero, zero_add]
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : j.val ≠ j₀.val := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
          rw [setListAt_getD_ne states hne]
          exact remHit_mono _ _ _ _ (Nat.le_succ m)
        have hclen : (coins ++ [b]).length = coins.length + 1 := by simp
        have hcert_eq : ProbComp.eval certP true =
            cSched S_D x.length d j₀.val (coins.length + 1) := by
          simp only [certP, cSched, hclen]
        rw [hcert_eq, add_comm]
        exact add_le_add
          ((mul_le_of_le_one_left zero_le (PMF.coe_le_one _ _)).trans hih_kill) le_rfl
      · let kNext : OptState :=
          (((x, d), roundIdx + 1), setListAt states j₀.val (some (coins ++ [b])))
        have hnone0 : (ProbComp.eval (pure (some kNext)) : PMF (Option OptState)) none = 0 := by
          simp [ProbComp.eval_pure, PMF.pure_apply]
        have hsum1 : ∑' s' : OptState, (ProbComp.eval (pure (some kNext)) : PMF (Option OptState))
            (some s') * hitProb (optRound descL S_D) m s' =
            hitProb (optRound descL S_D) m kNext := by
          rw [tsum_eq_single kNext]
          · simp [ProbComp.eval_pure]
          · intro s' hs'; simp [ProbComp.eval_pure, PMF.pure_apply, hs']
        rw [hnone0, zero_add, hsum1]
        have hlen' : (setListAt states j₀.val (some (coins ++ [b]))).length = optS x.length := by
          rw [setListAt_length, hlen]
        refine (ih (roundIdx + 1) _ hlen').trans ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_comm]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun j hj => ?_
          have hne : j.val ≠ j₀.val := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
          rw [setListAt_getD_ne states hne]
          exact remHit_mono _ _ _ _ (Nat.le_succ m)
        · rw [setListAt_getD_eq states (by rw [hlen]; exact j₀.isLt)]

private theorem optRound_hit_lower (descL : Universal.Desc) (S_D : ℕ → ProbComp (List Bool))
    (x : List Bool) (d i₀ : ℕ) (hi₀ : i₀ < optS x.length) :
    ∀ (m roundIdx : ℕ) (states : List (Option (List Bool))),
      states.length = optS x.length →
      remHit i₀ (cSched S_D x.length d i₀) (autInput (x, optD' x.length d))
        (stepsFor (optS x.length) roundIdx i₀ m) (states.getD i₀ none) ≤
        hitProb (optRound descL S_D) m (((x, d), roundIdx), states) := by
  intro m
  induction m with
  | zero => intro _ _ _; simp [stepsFor_zero, remHit_zero, hitProb_zero]
  | succ m ih =>
    intro roundIdx states hlen
    let s := optS x.length
    let w := autInput (x, optD' x.length d)
    rw [hitProb_succ]
    by_cases hLrun : (Universal.runWord descL x roundIdx).isSome = true
    · have hstep : optRound descL S_D (((x, d), roundIdx), states) = pure none := by
        dsimp only [optRound]; rw [hLrun]; simp
      rw [hstep, ProbComp.eval_pure, PMF.pure_apply_self]
      exact (remHit_le_one i₀ _ (cSched_le_one S_D _ _ _) _ _ _).trans le_self_add
    · have hLfalse : (Universal.runWord descL x roundIdx).isSome = false := by
        cases h : (Universal.runWord descL x roundIdx).isSome
        · rfl
        · exact (hLrun h).elim
      by_cases hmod : roundIdx % s = i₀
      · have hsteps : stepsFor s roundIdx i₀ (m + 1) =
            stepsFor s (roundIdx + 1) i₀ m + 1 := by
          rw [stepsFor_succ, ite_eq_left hmod]; omega
        rw [hsteps]
        cases hget : states.getD i₀ none with
        | none => rw [remHit_none]; exact zero_le
        | some coins =>
          let bodyB (b : Bool) : ProbComp (Option OptState) :=
            if rawAccept i₀ (coins ++ [b]) w then
              certifyProg (S_D x.length) (trialDesc i₀ (optD' x.length d) (coins ++ [b]).length)
                (optD' x.length d) (optK x.length d) (optL x.length d) (optF x.length d) >>=
                fun cert => if cert then pure none
                  else pure (some (((x, d), roundIdx + 1), setListAt states i₀ none))
            else
              pure (some (((x, d), roundIdx + 1), setListAt states i₀ (some (coins ++ [b]))))
          have hstep : optRound descL S_D (((x, d), roundIdx), states) =
              ProbComp.uniform Bool >>= bodyB := by
            dsimp only [optRound, s] at hmod ⊢
            rw [hLfalse, ite_eq_right Bool.false_ne_true, hmod, hget]
          rw [hstep, hitProb_bind_bool_expand]
          refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
          dsimp only [bodyB]
          split_ifs with hraw
          · set certP := certifyProg (S_D x.length)
              (trialDesc i₀ (optD' x.length d) (coins ++ [b]).length)
              (optD' x.length d) (optK x.length d) (optL x.length d) (optF x.length d)
            let certRes : ProbComp (Option OptState) :=
              certP >>= fun cert =>
                if cert then pure none
                else pure (some (((x, d), roundIdx + 1), setListAt states i₀ none))
            have hnone_ge : ProbComp.eval certP true = (ProbComp.eval certRes) none := by
              dsimp only [certRes]
              rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
              simp [ProbComp.eval_pure, PMF.pure_apply]
            have hclen : (coins ++ [b]).length = coins.length + 1 := by simp
            have hc_eq : cSched S_D x.length d i₀ (coins.length + 1) =
                ProbComp.eval certP true := by
              simp only [certP, cSched, hclen]
            change cSched S_D x.length d i₀ (coins.length + 1) ≤
              (ProbComp.eval certRes) none +
                ∑' s' : OptState, (ProbComp.eval certRes) (some s') *
                  hitProb (optRound descL S_D) m s'
            rw [hc_eq, hnone_ge]
            exact le_self_add
          · let kNext : OptState :=
              (((x, d), roundIdx + 1), setListAt states i₀ (some (coins ++ [b])))
            have hsum1 : ∑' s' : OptState,
                (ProbComp.eval (pure (some kNext)) : PMF (Option OptState)) (some s') *
                  hitProb (optRound descL S_D) m s' =
                hitProb (optRound descL S_D) m kNext := by
              rw [tsum_eq_single kNext]
              · simp [ProbComp.eval_pure]
              · intro s' hs'; simp [ProbComp.eval_pure, PMF.pure_apply, hs']
            rw [hsum1]
            have hlen' : (setListAt states i₀ (some (coins ++ [b]))).length = s := by
              rw [setListAt_length, hlen]
            have hih := ih (roundIdx + 1) _ hlen'
            rw [setListAt_getD_eq states (by rw [hlen]; exact hi₀)] at hih
            exact hih.trans le_add_self
      · have hsteps : stepsFor s roundIdx i₀ (m + 1) = stepsFor s (roundIdx + 1) i₀ m := by
          rw [stepsFor_succ, ite_eq_right hmod, zero_add]
        rw [hsteps]
        set target : ℝ≥0∞ := remHit i₀ (cSched S_D x.length d i₀) w
          (stepsFor s (roundIdx + 1) i₀ m) (states.getD i₀ none)
        have hbranch : ∀ s',
            some s' ∈ (ProbComp.eval (optRound descL S_D (((x, d), roundIdx), states))).support →
            target ≤ hitProb (optRound descL S_D) m s' := by
          intro s' hs'
          dsimp only [optRound] at hs'
          rw [hLfalse, ite_eq_right Bool.false_ne_true] at hs'
          cases hget : states.getD (roundIdx % s) none with
          | none =>
            rw [hget, ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hs'
            subst hs'; exact ih (roundIdx + 1) states hlen
          | some coins =>
            rw [hget, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs'
            obtain ⟨b, _, hb⟩ := hs'
            split_ifs at hb
            · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
              obtain ⟨cert, _, hcert⟩ := hb
              split_ifs at hcert
              · simp [ProbComp.eval_pure] at hcert
              · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hcert
                subst hcert
                have hih := ih (roundIdx + 1) (setListAt states (roundIdx % s) none)
                  (by rw [setListAt_length, hlen])
                rwa [setListAt_getD_ne states (Ne.symm hmod)] at hih
            · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hb
              subst hb
              have hih := ih (roundIdx + 1) (setListAt states (roundIdx % s) (some (coins ++ [b])))
                (by rw [setListAt_length, hlen])
              rwa [setListAt_getD_ne states (Ne.symm hmod)] at hih
        have htarget_le_one : target ≤ 1 :=
          remHit_le_one i₀ _ (cSched_le_one S_D _ _ _) _ _ _
        let pStep := optRound descL S_D (((x, d), roundIdx), states)
        calc target = (∑' o : Option OptState, (ProbComp.eval pStep) o) * target := by
              rw [PMF.tsum_coe, one_mul]
          _ = (ProbComp.eval pStep) none * target +
              ∑' s' : OptState, (ProbComp.eval pStep) (some s') * target := by
              rw [tsum_option_eq, add_mul, ENNReal.tsum_mul_right]
          _ ≤ (ProbComp.eval pStep) none +
              ∑' s' : OptState, (ProbComp.eval pStep) (some s') *
                hitProb (optRound descL S_D) m s' := by
              refine add_le_add (mul_le_of_le_one_right' htarget_le_one) (tsum_le_tsum fun s' => ?_)
              by_cases hs' : some s' ∈ (ProbComp.eval pStep).support
              · exact mul_le_mul_of_nonneg_left (hbranch s' hs') zero_le
              · rw [(PMF.apply_eq_zero_iff _ _).mpr hs', zero_mul, zero_mul]

/-- Compilation and round-by-round probability bounds for the optimal automatizer `U`
(`hirsch.tex:720-741`). -/
theorem exists_universal_automatizer {kL : ℕ} {StateL : Type} [Finite StateL]
    (tmL : MultiTapeTM kL Bool StateL) (S_D : ℕ → ProbComp (List Bool))
    (hSD_ppt : IsPPTOn encUnary encBits S_D) :
    ∃ (U : RandTM) (TpolyU : Polynomial ℕ),
      DivergesOrAccepts U ∧
      (∀ x d t, (tmL.runFrom (tmL.initCfg x) t).Halted →
        acceptProbLe U x d (TpolyU.eval ((autInput (x, d)).length + (t + 1))) = 1) ∧
      (∀ x d, (∀ t, ¬ (tmL.runFrom (tmL.initCfg x) t).Halted) →
        acceptProb U x d ≤
          ∑ j : Fin (optS x.length),
            ∑' u : ℕ, condFirstHit j.val (autInput (x, optD' x.length d)) [] u *
              cSched S_D x.length d j.val (u + 1)) ∧
      (∀ x d i₀ T₀, i₀ < optS x.length →
        (∑ u ∈ Finset.range T₀,
          condFirstHit i₀ (autInput (x, optD' x.length d)) [] u *
            cSched S_D x.length d i₀ (u + 1)) ≤
        acceptProbLe U x d (TpolyU.eval ((autInput (x, d)).length + optS x.length * T₀))) := by
  classical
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
  let LU (a : List Bool × ℕ) (r : ℕ) : ℕ :=
    4 * (autInput a).length + 2 * r + 6 + (a.1.length + 1) * (2 * r + 4)
  have hLU_mono (a : List Bool × ℕ) : Monotone (LU a) := fun r₁ r₂ h => by
    dsimp only [LU]; nlinarith
  have hLU_poly : ∃ Q : Polynomial ℕ, ∀ a r, LU a r ≤ Q.eval ((autInput a).length + r) := by
    refine ⟨Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) ^ 2 + Polynomial.C 10, fun a r => ?_⟩
    have hx_le : a.1.length ≤ (autInput a).length := by
      have : (autInput a).length = 2 * a.1.length + 1 + a.2 := autInput_length a.1 a.2
      omega
    dsimp only [LU]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    nlinarith
  have hLU_bound (a : List Bool × ℕ) (r : ℕ) (st : OptState) (hinv : optInv a r st) :
      (encOptState st).length ≤ LU a r := by
    rcases st with ⟨⟨xd, r'⟩, sts⟩
    rcases hinv with ⟨hxd, hr, hlen, hcs_le⟩
    dsimp only at hxd hr hlen hcs_le
    have hlst := length_encList_option_bits_le sts r hcs_le
    rw [hlen] at hlst
    have hs_le := optS_le a.1.length
    have henc : (encOptState ((xd, r'), sts)).length =
        2 * (2 * (autInput xd).length + 1 + r') + 1 +
          (encList (encOption encBits) sts).length := by
      rw [encOptState, length_encPair, length_encPair, encUnary_apply, List.length_replicate]
    rw [henc, hxd, hr]
    dsimp only [LU]
    nlinarith
  obtain ⟨kU, StateU, hfinU, MU, TpolyU, hdivU, hlowU, hupU⟩ :=
    exists_semidecision_machine optInit (optRound descL S_D) optInit_polyTime
      (optRound_ppt descL S_D hSD_ppt) optInv optInv_zero (optInv_step descL S_D)
      LU hLU_mono hLU_poly hLU_bound
  let U : RandTM := ⟨kU, StateU, MU⟩
  refine ⟨U, TpolyU, ?_, ?_, ?_, ?_⟩
  · rw [divergesOrAccepts_iff]
    intro x d _ t final hmem hhalt
    exact hdivU (x, d) t final hmem hhalt
  · intro x d t hhalt
    refine le_antisymm (acceptProbLe_le_one U x d _) ?_
    have h1 := optRound_hit_of_runWord descL S_D x d t (by rw [hrunWord_L, decide_eq_true hhalt])
    have h2 := hlowU (x, d) (t + 1)
    rw [h1] at h2
    exact h2.trans_eq (acceptProbLe_eq U x d _).symm
  · intro x d hnohalt
    rw [acceptProb_eq_iSup]
    refine iSup_le fun t => (acceptProbLe_le_stopProbLe U x d t).trans ?_
    rw [stopProbLe_eq]
    refine (hupU (x, d) t).trans ?_
    rw [hitProbSup_eq_iSup]
    refine iSup_le fun m => ?_
    refine (optRound_hit_upper descL S_D x d
      (fun t' => by rw [hrunWord_L, decide_eq_false (hnohalt t')]) m 0
      (List.replicate (optS x.length) (some [])) (by simp)).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    have hget : (List.replicate (optS x.length) (some ([] : List Bool))).getD j.val none =
        some [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]), Option.getD_some,
        List.getElem_replicate]
    rw [hget, remHit_eq_sum_condFirstHit]
    simp only [List.length_nil, zero_add]
    exact sum_le_tsum (Finset.range m)
  · intro x d i₀ T₀ hi₀
    have hlow1 := optRound_hit_lower descL S_D x d i₀ hi₀ (optS x.length * T₀) 0
      (List.replicate (optS x.length) (some [])) (by simp)
    rw [stepsFor_mul hi₀ T₀] at hlow1
    have hget : (List.replicate (optS x.length) (some ([] : List Bool))).getD i₀ none =
        some [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi₀]), Option.getD_some,
        List.getElem_replicate]
    rw [hget, remHit_eq_sum_condFirstHit] at hlow1
    simp only [List.length_nil, zero_add] at hlow1
    exact hlow1.trans ((hlowU (x, d) (optS x.length * T₀)).trans_eq (acceptProbLe_eq U x d _).symm)

end Papers.arxiv_0908_2707
