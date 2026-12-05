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

public import CslibFrontier.Languages.Probabilistic.Repeat
public import Papers.arxiv_0908_2707.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExpectedTime
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_0908_2707.Chernoff
import Papers.arxiv_0908_2707.MachineTools

/-!
# Heuristic Proof Systems (Section 4, Definitions 4.1–4.4 and Proposition 4.5)

This module formalizes Definitions 4.1–4.4 and Proposition 4.5 of Section 4 (`hirsch.tex:843-916`)
of `arXiv:0908.2707`, together with the verifier and coin-marginal helpers used to prove
Proposition 4.6 in `AutomatizableHPS`:

* `hpsInput`, `hpsAcceptProbLe`, `hpsAcceptProb`, `IsHPSProof`, `shortestProofLen`,
  `IsHeuristicProofSystem`: **Definition 4.1** (`hirsch.tex:854-867`).
* `IsAutomatizableBy`, `IsAutomatizableHPS`: **Definition 4.2** (`hirsch.tex:869-889`).
* `HPSSimulates`: **Definition 4.3** (`hirsch.tex:891-899`).
* `IsPolyBoundedHPS`: **Definition 4.4** (`hirsch.tex:904-910`).
* `hps_isPolyBounded_of_simulates`: **Proposition 4.5** (`hirsch.tex:912-915`).
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal

/-! ### Definitions 4.1–4.4 (`hirsch.tex:854-910`) -/

/-- Canonical input encoding of `(x, w, d)` for a heuristic proof system `Pi`, with error parameter
`d` encoded in unary. -/
@[expose] def hpsInput : (List Bool × List Bool) × ℕ ↪ List Bool :=
  encPair (encPair encBits encBits) encUnary

/-- Length formula for `hpsInput ((x, w), d)`. -/
theorem hpsInput_length (x w : List Bool) (d : ℕ) :
    (hpsInput ((x, w), d)).length = 2 * (2 * x.length + 1 + w.length) + 1 + d := by
  simp [hpsInput, encBits_apply, encUnary_apply, List.length_replicate]

/-- Probability that heuristic proof system `Pi` halts with output `[true]` on `(x, w, d)` within
`t` steps. -/
noncomputable def hpsAcceptProbLe (Pi : RandTM) (x w : List Bool) (d t : ℕ) : ℝ≥0∞ :=
  (ProbComp.eval (Pi.machine.runClosedConfigFrom t
    (Pi.machine.initialConfig (hpsInput ((x, w), d))))).toOuterMeasure
    {c | c.tapes.state = none ∧ c.tapes.output = [true]}

/-- Eventual acceptance probability `Pr{Pi(x, w, d) = 1}`. -/
noncomputable def hpsAcceptProb (Pi : RandTM) (x w : List Bool) (d : ℕ) : ℝ≥0∞ :=
  ⨆ t, hpsAcceptProbLe Pi x w d t

/-- `hpsAcceptProbLe` equals the accepting-halting measure of the `t`-step configuration
distribution. -/
theorem hpsAcceptProbLe_eq (Pi : RandTM) (x w : List Bool) (d t : ℕ) :
    hpsAcceptProbLe Pi x w d t =
      (ProbComp.eval (Pi.machine.runClosedConfigFrom t
        (Pi.machine.initialConfig (hpsInput ((x, w), d))))).toOuterMeasure
        {c | c.tapes.state = none ∧ c.tapes.output = [true]} := by
  rfl

/-- `hpsAcceptProbLe` is monotone in `t`. -/
theorem hpsAcceptProbLe_mono (Pi : RandTM) (x w : List Bool) (d : ℕ) :
    Monotone (hpsAcceptProbLe Pi x w d) :=
  fun _ _ h => Pi.machine.toOuterMeasure_halted_monotone _ (fun _ hc => (Set.mem_ofPred.mp hc).1) h

/-- `hpsAcceptProbLe` is bounded by `1`. -/
theorem hpsAcceptProbLe_le_one (Pi : RandTM) (x w : List Bool) (d t : ℕ) :
    hpsAcceptProbLe Pi x w d t ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_le_one _ _

/-- `hpsAcceptProb` is bounded by `1`. -/
theorem hpsAcceptProb_le_one (Pi : RandTM) (x w : List Bool) (d : ℕ) :
    hpsAcceptProb Pi x w d ≤ 1 :=
  iSup_le fun t => hpsAcceptProbLe_le_one Pi x w d t

/-- `hpsAcceptProbLe` equals the uniform length-`t` coin measure of `replayHaltedAccept`. -/
theorem hpsAcceptProbLe_eq_uniform_replayHaltedAccept (Pi : RandTM) (x w : List Bool) (d t : ℕ) :
    hpsAcceptProbLe Pi x w d t =
      (BitString.uniformList t).toOuterMeasure
        {coins | replayHaltedAccept Pi.machine coins (hpsInput ((x, w), d)) = true} := by
  unfold hpsAcceptProbLe
  rw [eval_runClosedConfigFrom_eq_map_coins, PMF.toOuterMeasure_map_apply]
  congr 1
  ext coins
  simp [replayHaltedAccept_eq_true_iff]

/-- A string `w` is a `Pi^{(d)}`-proof of `x` iff `Pr{Pi(x, w, d) = 1} ≥ 1/2`
(`hirsch.tex:861-863`). -/
def IsHPSProof (Pi : RandTM) (x : List Bool) (d : ℕ) (w : List Bool) : Prop :=
  (1 / 2 : ℝ) ≤ (hpsAcceptProb Pi x w d).toReal

/-- Characterization of `IsHPSProof`. -/
theorem isHPSProof_iff {Pi : RandTM} {x : List Bool} {d : ℕ} {w : List Bool} :
    IsHPSProof Pi x d w ↔ (1 / 2 : ℝ) ≤ (hpsAcceptProb Pi x w d).toReal := by
  rfl

/-- Length of the shortest `Pi^{(d)}`-proof of `x`. -/
noncomputable def shortestProofLen (Pi : RandTM) (x : List Bool) (d : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ w : List Bool, w.length = m ∧ IsHPSProof Pi x d w}

/-- **Definition 4.1** (`hirsch.tex:854-867`): `Pi` is a heuristic proof system for `(D, L)`. -/
def IsHeuristicProofSystem (P : DistProvingProblem) (Pi : RandTM) : Prop :=
  (∃ pTime : Polynomial ℕ, ∀ x w : List Bool, ∀ d : ℕ, 0 < d →
    ∀ final ∈ (ProbComp.eval (Pi.machine.runClosedConfigFrom
      (pTime.eval (d + x.length + w.length))
      (Pi.machine.initialConfig (hpsInput ((x, w), d))))).support,
      final.tapes.state = none) ∧
  (∀ x ∈ P.lang, ∀ d, 0 < d → ∃ w : List Bool, IsHPSProof Pi x d w) ∧
  (∀ n d, 0 < d →
    ((P.ens.dist n).toOuterMeasure
      {x | ∃ w : List Bool, (1 / 4 : ℝ) < (hpsAcceptProb Pi x w d).toReal}).toReal <
      1 / (d : ℝ))

/-- Characterization of `IsHeuristicProofSystem`. -/
theorem isHeuristicProofSystem_iff {P : DistProvingProblem} {Pi : RandTM} :
    IsHeuristicProofSystem P Pi ↔
      (∃ pTime : Polynomial ℕ, ∀ x w : List Bool, ∀ d : ℕ, 0 < d →
        ∀ final ∈ (ProbComp.eval (Pi.machine.runClosedConfigFrom
          (pTime.eval (d + x.length + w.length))
          (Pi.machine.initialConfig (hpsInput ((x, w), d))))).support,
          final.tapes.state = none) ∧
      (∀ x ∈ P.lang, ∀ d, 0 < d → ∃ w : List Bool, IsHPSProof Pi x d w) ∧
      (∀ n d, 0 < d →
        ((P.ens.dist n).toOuterMeasure
          {x | ∃ w : List Bool, (1 / 4 : ℝ) < (hpsAcceptProb Pi x w d).toReal}).toReal <
          1 / (d : ℝ)) := by
  rfl

/-- **Definition 4.2** (`hirsch.tex:869-889`): `A` automatizes heuristic proof system `Pi` for
`(D, L)`. -/
def IsAutomatizableBy (P : DistProvingProblem) (Pi A : RandTM) : Prop :=
  (∃ pLen : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d : ℕ, 0 < d →
    (1 / 2 : ℝ) ≤
      (⨆ t, (ProbComp.eval (A.machine.runClosedConfigFrom t
        (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
        {c | c.tapes.state = none ∧ IsHPSProof Pi x d c.tapes.output ∧
          c.tapes.output.length ≤ pLen.eval (d + x.length + shortestProofLen Pi x d)}).toReal) ∧
  (∃ pTime : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d : ℕ, 0 < d →
    ∀ coins : List Bool,
      let cfg := A.machine.runClosedConfigFromCoins coins
        (A.machine.initialConfig (autInput (x, d)))
      cfg.tapes.state = none →
        (A.machine.runClosedConfigFromCoins
          (coins.take (pTime.eval (x.length + d + cfg.tapes.output.length)))
          (A.machine.initialConfig (autInput (x, d)))).tapes.state = none)

/-- Characterization of `IsAutomatizableBy`. -/
theorem isAutomatizableBy_iff {P : DistProvingProblem} {Pi A : RandTM} :
    IsAutomatizableBy P Pi A ↔
      (∃ pLen : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d : ℕ, 0 < d →
        (1 / 2 : ℝ) ≤
          (⨆ t, (ProbComp.eval (A.machine.runClosedConfigFrom t
            (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
            {c | c.tapes.state = none ∧ IsHPSProof Pi x d c.tapes.output ∧
              c.tapes.output.length ≤
                pLen.eval (d + x.length + shortestProofLen Pi x d)}).toReal) ∧
      (∃ pTime : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d : ℕ, 0 < d →
        ∀ coins : List Bool,
          let cfg := A.machine.runClosedConfigFromCoins coins
            (A.machine.initialConfig (autInput (x, d)))
          cfg.tapes.state = none →
            (A.machine.runClosedConfigFromCoins
              (coins.take (pTime.eval (x.length + d + cfg.tapes.output.length)))
              (A.machine.initialConfig (autInput (x, d)))).tapes.state = none) := by
  rfl

/-- `Pi` is automatizable (`hirsch.tex:869-871`). -/
def IsAutomatizableHPS (P : DistProvingProblem) (Pi : RandTM) : Prop :=
  ∃ A : RandTM, IsAutomatizableBy P Pi A

/-- **Definition 4.3** (`hirsch.tex:891-899`): heuristic proof system `Pi₁` simulates `Pi₂`. -/
def HPSSimulates (P : DistProvingProblem) (Pi₁ Pi₂ : RandTM) : Prop :=
  ∃ p q : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d : ℕ, 0 < d →
    shortestProofLen Pi₁ x d ≤
      p.eval (d * x.length *
        (Finset.Icc 1 (q.eval (x.length * d))).sup fun d' => shortestProofLen Pi₂ x d')

/-- **Definition 4.4** (`hirsch.tex:904-910`): `Pi` is polynomially bounded. -/
def IsPolyBoundedHPS (P : DistProvingProblem) (Pi : RandTM) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d : ℕ, 0 < d →
    shortestProofLen Pi x d ≤ p.eval (x.length * d)

/-! ### Proposition 4.5 (`hirsch.tex:912-915`) -/

/-- **Proposition 4.5** (`hirsch.tex:912-915`): if heuristic proof system `Pi₁` simulates `Pi₂` and
`Pi₂` is polynomially bounded, then `Pi₁` is also polynomially bounded. -/
theorem hps_isPolyBounded_of_simulates {P : DistProvingProblem} {Pi₁ Pi₂ : RandTM}
    (hsim : HPSSimulates P Pi₁ Pi₂) (hpb : IsPolyBoundedHPS P Pi₂) :
    IsPolyBoundedHPS P Pi₁ := by
  obtain ⟨p₁, q₁, h₁⟩ := hsim
  obtain ⟨p₂, h₂⟩ := hpb
  refine ⟨p₁.comp (Polynomial.X * p₂.comp (Polynomial.X * q₁)), fun x hx d hd => ?_⟩
  have hsup : ((Finset.Icc 1 (q₁.eval (x.length * d))).sup fun d' =>
      shortestProofLen Pi₂ x d') ≤ p₂.eval (x.length * q₁.eval (x.length * d)) := by
    refine Finset.sup_le fun d' hd' => ?_
    have hd'_mem := Finset.mem_Icc.mp hd'
    exact (h₂ x hx d' hd'_mem.1).trans
      (polynomial_nat_eval_mono p₂ (Nat.mul_le_mul_left x.length hd'_mem.2))
  have hmul : d * x.length *
      ((Finset.Icc 1 (q₁.eval (x.length * d))).sup fun d' => shortestProofLen Pi₂ x d') ≤
      (x.length * d) * p₂.eval (x.length * q₁.eval (x.length * d)) := by
    rw [mul_comm d x.length]
    exact Nat.mul_le_mul_left (x.length * d) hsup
  have harg : x.length * q₁.eval (x.length * d) ≤ (x.length * d) * q₁.eval (x.length * d) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right x.length hd)
  have hbound : d * x.length *
      ((Finset.Icc 1 (q₁.eval (x.length * d))).sup fun d' => shortestProofLen Pi₂ x d') ≤
      (x.length * d) * p₂.eval ((x.length * d) * q₁.eval (x.length * d)) :=
    hmul.trans (Nat.mul_le_mul_left _ (polynomial_nat_eval_mono p₂ harg))
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X] using
    (h₁ x hx d hd).trans (polynomial_nat_eval_mono p₁ hbound)

/-! ### Halting stability and `10000`-trial verifier helpers -/

/-- If `Pi` halts on all branches within `T` steps on `(x, w, d)`, then `hpsAcceptProb` equals
`hpsAcceptProbLe` at clock `T`. -/
theorem hpsAcceptProb_eq_le_of_halted (Pi : RandTM) (x w : List Bool) (d T : ℕ)
    (hhalt : ∀ final ∈ (ProbComp.eval (Pi.machine.runClosedConfigFrom T
      (Pi.machine.initialConfig (hpsInput ((x, w), d))))).support, final.tapes.state = none) :
    hpsAcceptProb Pi x w d = hpsAcceptProbLe Pi x w d T := by
  refine le_antisymm ?_ (le_iSup (hpsAcceptProbLe Pi x w d) T)
  refine iSup_le fun t => ?_
  by_cases ht : t ≤ T
  · exact hpsAcceptProbLe_mono Pi x w d ht
  · have hT_le : T ≤ t := by omega
    rw [hpsAcceptProbLe_eq_uniform_replayHaltedAccept,
      hpsAcceptProbLe_eq_uniform_replayHaltedAccept, ← BitString.uniformList_take hT_le,
      PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ fun coins ⟨hmem, hsup⟩ => ?_
    have hlen := BitString.length_of_mem_support_uniformList hsup
    have hpre_len : (coins.take T).length = T := by simp; omega
    have hpre_sup : Pi.machine.runClosedConfigFromCoins (coins.take T)
        (Pi.machine.initialConfig (hpsInput ((x, w), d))) ∈
        (ProbComp.eval (Pi.machine.runClosedConfigFrom T
          (Pi.machine.initialConfig (hpsInput ((x, w), d))))).support := by
      have h1 := runClosedConfigFromCoins_mem_support Pi.machine (coins.take T)
        (Pi.machine.initialConfig (hpsInput ((x, w), d)))
      rwa [hpre_len] at h1
    have hpre_halt : (Pi.machine.runClosedConfigFromCoins (coins.take T)
        (Pi.machine.initialConfig (hpsInput ((x, w), d)))).tapes.state = none :=
      hhalt _ hpre_sup
    have hsplit : coins = coins.take T ++ coins.drop T := (List.take_append_drop T coins).symm
    have hstay := Pi.machine.tapes_runClosedConfigFromCoins_of_halted (coins.drop T)
      (Pi.machine.runClosedConfigFromCoins (coins.take T)
        (Pi.machine.initialConfig (hpsInput ((x, w), d)))) hpre_halt
    rw [← Pi.machine.replay_append, ← hsplit] at hstay
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, replayHaltedAccept_eq_true_iff] at hmem ⊢
    rw [← hstay]
    exact hmem

/-- Extract the halted flag from a tagged replay output `output ++ [halted]`. -/
@[expose] def tagHalted (tag : List Bool) : Bool :=
  (tag.reverse[0]?).getD false

/-- Extract the output word from a tagged replay output `output ++ [halted]`. -/
@[expose] def tagOutput (tag : List Bool) : List Bool :=
  tag.reverse.tail.reverse

/-- `tagHalted` recovers the halted flag from `replayTagOutput`. -/
theorem tagHalted_replayTagOutput {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (coins input : List Bool) :
    tagHalted (replayTagOutput machine coins input) =
      (machine.runClosedConfigFromCoins coins
        (machine.initialConfig input)).tapes.state.isNone := by
  rw [tagHalted, replayTagOutput_eq]
  simp

/-- `tagOutput` recovers the output word from `replayTagOutput`. -/
theorem tagOutput_replayTagOutput {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (coins input : List Bool) :
    tagOutput (replayTagOutput machine coins input) =
      (machine.runClosedConfigFromCoins coins (machine.initialConfig input)).tapes.output := by
  rw [tagOutput, replayTagOutput_eq]
  simp

/-- `tagHalted` is computable in polynomial time. -/
theorem computableInPolyTime_tagHalted {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => tagHalted (f a)) encIn encBool :=
  ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? (ComputableInPolyTime.bitsReverse.comp hf)
      (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const false)

/-- `tagOutput` is computable in polynomial time. -/
theorem computableInPolyTime_tagOutput {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => tagOutput (f a)) encIn encBits :=
  ComputableInPolyTime.bitsReverse.comp
    (ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.bitsReverse.comp hf))

/-- One simulated execution of `Pi(x, w, d)` for `pTimePi.eval (d + |x| + |w|)` steps. -/
@[expose] noncomputable def runHpsTrial (Pi : RandTM) (pTimePi : Polynomial ℕ)
    (x w : List Bool) (d : ℕ) : ProbComp Bool :=
  (fun cs => replayHaltedAccept Pi.machine cs (hpsInput ((x, w), d))) <$>
    BitString.sampleList (pTimePi.eval (d + x.length + w.length))

/-- Evaluation law for `runHpsTrial`. -/
theorem eval_runHpsTrial (Pi : RandTM) (pTimePi : Polynomial ℕ)
    (x w : List Bool) (d : ℕ) :
    ProbComp.eval (runHpsTrial Pi pTimePi x w d) =
      (BitString.uniformList (pTimePi.eval (d + x.length + w.length))).map
        (fun cs => replayHaltedAccept Pi.machine cs (hpsInput ((x, w), d))) := by
  unfold runHpsTrial
  rw [ProbComp.eval_map, BitString.eval_sampleList]

/-- `10000`-trial threshold-`4000` verifier for `Pi(x, w, d)` (`hirsch.tex:930-933`). -/
@[expose] noncomputable def hpsVerify (Pi : RandTM) (pTimePi : Polynomial ℕ)
    (x w : List Bool) (d : ℕ) : ProbComp Bool :=
  (! ·) <$> OracleComp.testProbabilityLT 10000 2 5 (runHpsTrial Pi pTimePi x w d)

private theorem eval_runHpsTrial_true (Pi : RandTM) (pTimePi : Polynomial ℕ)
    (x w : List Bool) (d : ℕ) :
    ProbComp.eval (runHpsTrial Pi pTimePi x w d) true =
      hpsAcceptProbLe Pi x w d (pTimePi.eval (d + x.length + w.length)) := by
  unfold runHpsTrial
  rw [ProbComp.eval_map, BitString.eval_sampleList,
    hpsAcceptProbLe_eq_uniform_replayHaltedAccept]
  have hsing : ((BitString.uniformList (pTimePi.eval (d + x.length + w.length))).map
      (fun cs => replayHaltedAccept Pi.machine cs (hpsInput ((x, w), d)))) true =
      ((BitString.uniformList (pTimePi.eval (d + x.length + w.length))).map
        (fun cs => replayHaltedAccept Pi.machine cs (hpsInput ((x, w), d)))).toOuterMeasure
        {true} := by simp
  rw [hsing, PMF.toOuterMeasure_map_apply]
  congr 1

private theorem eval_not_testProbabilityLT_true (m num den : ℕ) (hden : 0 < den)
    (prog : ProbComp Bool) (thresh : ℝ) (hthresh : thresh * (den : ℝ) = (m : ℝ) * (num : ℝ)) :
    ProbComp.eval ((! ·) <$> OracleComp.testProbabilityLT m num den prog) true =
      (PMF.pi fun _ : Fin m => ProbComp.eval prog).toOuterMeasure
        {v | thresh ≤ ∑ i : Fin m, if v i then (1 : ℝ) else 0} := by
  let q := ProbComp.eval prog
  unfold OracleComp.testProbabilityLT
  rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_countTrue, PMF.map_comp, PMF.map_comp]
  have hsing : ((PMF.pi fun _ : Fin m => q).map
      (((! ·) ∘ fun successes => decide (successes * den < m * num)) ∘
        fun v : Fin m → Bool => ∑ i : Fin m, (v i).toNat)) true =
      ((PMF.pi fun _ : Fin m => q).map
        (((! ·) ∘ fun successes => decide (successes * den < m * num)) ∘
          fun v : Fin m → Bool => ∑ i : Fin m, (v i).toNat)).toOuterMeasure {true} := by
    simp
  rw [hsing, PMF.toOuterMeasure_map_apply]
  congr 1
  ext v
  have hcast : ((∑ i : Fin m, (v i).toNat : ℕ) : ℝ) =
      ∑ i : Fin m, if v i then (1 : ℝ) else 0 := by
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ => by cases v i <;> simp
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Set.mem_ofPred_eq, ← hcast]
  constructor
  · intro h
    have hR : ((m * num : ℕ) : ℝ) ≤ (((∑ i : Fin m, (v i).toNat) * den : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul] at hR
    nlinarith
  · intro h
    have hR : ((m * num : ℕ) : ℝ) ≤ (((∑ i : Fin m, (v i).toNat) * den : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; nlinarith
    exact_mod_cast hR

private theorem eval_not_testProbabilityLT_false (m num den : ℕ) (hden : 0 < den)
    (prog : ProbComp Bool) (thresh : ℝ) (hthresh : thresh * (den : ℝ) = (m : ℝ) * (num : ℝ)) :
    ProbComp.eval ((! ·) <$> OracleComp.testProbabilityLT m num den prog) false =
      (PMF.pi fun _ : Fin m => ProbComp.eval prog).toOuterMeasure
        {v | ∑ i : Fin m, (if v i then (1 : ℝ) else 0) < thresh} := by
  let q := ProbComp.eval prog
  unfold OracleComp.testProbabilityLT
  rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_countTrue, PMF.map_comp, PMF.map_comp]
  have hsing : ((PMF.pi fun _ : Fin m => q).map
      (((! ·) ∘ fun successes => decide (successes * den < m * num)) ∘
        fun v : Fin m → Bool => ∑ i : Fin m, (v i).toNat)) false =
      ((PMF.pi fun _ : Fin m => q).map
        (((! ·) ∘ fun successes => decide (successes * den < m * num)) ∘
          fun v : Fin m → Bool => ∑ i : Fin m, (v i).toNat)).toOuterMeasure {false} := by
    simp
  rw [hsing, PMF.toOuterMeasure_map_apply]
  congr 1
  ext v
  have hcast : ((∑ i : Fin m, (v i).toNat : ℕ) : ℝ) =
      ∑ i : Fin m, if v i then (1 : ℝ) else 0 := by
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ => by cases v i <;> simp
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, Bool.not_eq_false',
    decide_eq_true_eq, Set.mem_ofPred_eq, ← hcast]
  constructor
  · intro h
    have hR : (((∑ i : Fin m, (v i).toNat) * den : ℕ) : ℝ) < ((m * num : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul] at hR
    nlinarith
  · intro h
    have hR : (((∑ i : Fin m, (v i).toNat) * den : ℕ) : ℝ) < ((m * num : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; nlinarith
    exact_mod_cast hR

/-- If `Pi(x, w, d)` accepts with probability `≤ 1/4`, `hpsVerify` accepts with probability
`< exp (-300)`. -/
theorem eval_hpsVerify_true_lt (Pi : RandTM) (pTimePi : Polynomial ℕ)
    (x w : List Bool) (d : ℕ)
    (hq : (hpsAcceptProbLe Pi x w d (pTimePi.eval (d + x.length + w.length))).toReal ≤ 1 / 4) :
    (ProbComp.eval (hpsVerify Pi pTimePi x w d) true).toReal < Real.exp (-300) := by
  have hq' : (ProbComp.eval (runHpsTrial Pi pTimePi x w d) true).toReal ≤ 1 / 4 := by
    rwa [eval_runHpsTrial_true]
  rw [hpsVerify, eval_not_testProbabilityLT_true 10000 2 5 (by norm_num) _ 4000 (by norm_num)]
  exact hps_verifier_upper_lt _ hq'

/-- If `Pi(x, w, d)` accepts with probability `≥ 1/2`, `hpsVerify` rejects with probability
`< exp (-100)`. -/
theorem eval_hpsVerify_false_lt (Pi : RandTM) (pTimePi : Polynomial ℕ)
    (x w : List Bool) (d : ℕ)
    (hq : (1 / 2 : ℝ) ≤
      (hpsAcceptProbLe Pi x w d (pTimePi.eval (d + x.length + w.length))).toReal) :
    (ProbComp.eval (hpsVerify Pi pTimePi x w d) false).toReal < Real.exp (-100) := by
  have hq' : (1 / 2 : ℝ) ≤ (ProbComp.eval (runHpsTrial Pi pTimePi x w d) true).toReal := by
    rwa [eval_runHpsTrial_true]
  rw [hpsVerify, eval_not_testProbabilityLT_false 10000 2 5 (by norm_num) _ 4000 (by norm_num)]
  exact hps_verifier_lower_lt _ hq'

end Papers.arxiv_0908_2707
