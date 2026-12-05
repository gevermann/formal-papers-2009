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

public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Ensemble
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_0908_2707.MachineTools
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExpectedTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith

/-!
# Distributional Proving Problems and Heuristic Automatizers

This module formalizes Section 2 of `arXiv:0908.2707` (`hirsch.tex:345-451`):

* `DistProvingProblem`: distributional proving problems `(D, L)` where each `D_n` is supported on
  `Lᶜ ∩ {0, 1}^n` (`hirsch.tex:355-359`).
* `RandTM`, `autInput`, `stopProbLe`, `acceptProbLe`, `acceptProb`, `DivergesOrAccepts`,
  `IsCorrectAutomatizer`, `IsAutomatizer`: `(λ, ε)`-correct automatizers (`hirsch.tex:379-397`).
* `probTime`, `medianTime`: probability-`p` and median running time (`hirsch.tex:404-414`).
* `Simulates`, `IsOptimalAutomatizer`, `IsPolyBoundedAutomatizer`: simulation, optimality, and
  polynomial boundedness (`hirsch.tex:416-438`).
* `isPolyBounded_of_simulates`, `not_isPolyBounded_optimal_iff`: Proposition 2.7
  (`hirsch.tex:441-450`).
* `enforce_divergeOrAccept_and_complete`: Remark 2.1 (`hirsch.tex:398-400`), enforcing
  conditions (1) and (2) of Definition 2.2 in parallel for any recursively enumerable language `L`.
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal

/-! ### Distributional proving problems (`hirsch.tex:355-359`) -/

/-- **Definition 2.1** (`hirsch.tex:355-359`): a distributional proving problem `(D, L)` consists
of a language `L ⊆ {0, 1}^*` and a distribution ensemble `D = {D_n}` with each `D_n` supported on
`Lᶜ ∩ {0, 1}^n`. -/
@[ext]
structure DistProvingProblem where
  /-- The distribution ensemble `D = {D_n}` on binary words of length `n`. -/
  ens : Cslib.Complexity.Ensemble
  /-- The language `L ⊆ {0, 1}^*` of true statements. -/
  lang : Set (List Bool)
  /-- Each `D_n` is concentrated on `Lᶜ ∩ {0, 1}^n`. -/
  support_not_mem : ∀ n x, x ∈ (ens.dist n).support → x ∉ lang

/-- The empty string cannot belong to `P.lang`, because `P.ens.dist 0` is a probability
distribution supported on `{0, 1}^0 = {[]}` and disjoint from `P.lang`. -/
theorem DistProvingProblem.nil_not_mem (P : DistProvingProblem) : [] ∉ P.lang := by
  obtain ⟨x, hx⟩ := (P.ens.dist 0).support_nonempty
  have hlen : x.length = 0 := P.ens.length_eq 0 x hx
  have hxnil : x = [] := List.eq_nil_of_length_eq_zero hlen
  exact hxnil ▸ P.support_not_mem 0 x hx

/-- Every string in `P.lang` has length at least `1`. -/
theorem DistProvingProblem.one_le_length_of_mem (P : DistProvingProblem) {x : List Bool}
    (hx : x ∈ P.lang) : 1 ≤ x.length := by
  cases x with
  | nil => exact (P.nil_not_mem hx).elim
  | cons _ _ => simp

/-- A binary language `L ⊆ {0, 1}^*` is recursively enumerable if it is the halting set of some
finite-state deterministic multi-tape Turing machine. -/
def IsRecursivelyEnumerable (L : Set (List Bool)) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    ∀ x : List Bool, x ∈ L ↔ tm.Halts x

/-- Characterization of `IsRecursivelyEnumerable`. -/
theorem isRecursivelyEnumerable_iff {L : Set (List Bool)} :
    IsRecursivelyEnumerable L ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
        ∀ x : List Bool, x ∈ L ↔ tm.Halts x := by
  rfl

/-! ### Randomized Turing machines and automatizers (`hirsch.tex:379-414`) -/

/-- A fixed finite-state fair-coin multi-tape probabilistic Turing machine. -/
structure RandTM where
  /-- Number of work tapes. -/
  tapes : ℕ
  /-- Control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  [finiteState : Finite State]
  /-- Underlying fair-coin multi-tape Turing machine. -/
  machine : MultiTapePTM tapes Bool State

/-- Every `RandTM` has a finite control state space. -/
instance RandTM.instFiniteState (A : RandTM) : Finite A.State :=
  A.finiteState

/-- Canonical encoding of an automatizer input `(x, d)` with `x ∈ {0, 1}^*` and unary
parameter `d`. -/
@[expose] def autInput : List Bool × ℕ ↪ List Bool :=
  encPair encBits encUnary

/-- Explicit bit-string representation of `autInput (x, d)`. -/
theorem autInput_apply (x : List Bool) (d : ℕ) :
    autInput (x, d) = frame x ++ List.replicate d true := by
  simp [autInput, encPair_apply, encBits_apply, encUnary_apply]

/-- Length formula for `autInput (x, d)`. -/
theorem autInput_length (x : List Bool) (d : ℕ) :
    (autInput (x, d)).length = 2 * x.length + 1 + d := by
  rw [autInput_apply, List.length_append, length_frame, List.length_replicate]

/-- Probability that `A(x, d)` halts within `t` steps. -/
noncomputable def stopProbLe (A : RandTM) (x : List Bool) (d t : ℕ) : ℝ≥0∞ :=
  (ProbComp.eval (A.machine.runClosedConfigFrom t
    (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure {c | c.tapes.state = none}

/-- Probability that `A(x, d)` halts with output `[true]` (`1`) within `t` steps. -/
noncomputable def acceptProbLe (A : RandTM) (x : List Bool) (d t : ℕ) : ℝ≥0∞ :=
  (ProbComp.eval (A.machine.runClosedConfigFrom t
    (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
    {c | c.tapes.state = none ∧ c.tapes.output = [true]}

/-- Eventual acceptance probability `Pr_A{A(x, d) = 1}`. -/
noncomputable def acceptProb (A : RandTM) (x : List Bool) (d : ℕ) : ℝ≥0∞ :=
  ⨆ t, acceptProbLe A x d t

/-- `stopProbLe` is monotone in the step budget `t`. -/
theorem stopProbLe_mono (A : RandTM) (x : List Bool) (d : ℕ) :
    Monotone (stopProbLe A x d) :=
  fun _ _ h => A.machine.toOuterMeasure_halted_monotone _ (fun _ hc => hc) h

/-- `acceptProbLe` is monotone in the step budget `t`. -/
theorem acceptProbLe_mono (A : RandTM) (x : List Bool) (d : ℕ) :
    Monotone (acceptProbLe A x d) :=
  fun _ _ h => A.machine.toOuterMeasure_halted_monotone _ (fun _ hc => (Set.mem_ofPred.mp hc).1) h

/-- `stopProbLe` is bounded by `1`. -/
theorem stopProbLe_le_one (A : RandTM) (x : List Bool) (d t : ℕ) :
    stopProbLe A x d t ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_le_one _ _

/-- `acceptProbLe` is bounded by `stopProbLe`. -/
theorem acceptProbLe_le_stopProbLe (A : RandTM) (x : List Bool) (d t : ℕ) :
    acceptProbLe A x d t ≤ stopProbLe A x d t := by
  unfold acceptProbLe stopProbLe
  exact (ProbComp.eval _).toOuterMeasure.mono fun _ hc => hc.1

/-- `acceptProbLe` is bounded by `1`. -/
theorem acceptProbLe_le_one (A : RandTM) (x : List Bool) (d t : ℕ) :
    acceptProbLe A x d t ≤ 1 :=
  (acceptProbLe_le_stopProbLe A x d t).trans (stopProbLe_le_one A x d t)

/-- `acceptProb` is bounded by `1`. -/
theorem acceptProb_le_one (A : RandTM) (x : List Bool) (d : ℕ) :
    acceptProb A x d ≤ 1 :=
  iSup_le fun t => acceptProbLe_le_one A x d t

/-- `stopProbLe` equals the halting-event measure of the `t`-step configuration distribution. -/
theorem stopProbLe_eq (A : RandTM) (x : List Bool) (d t : ℕ) :
    stopProbLe A x d t =
      (ProbComp.eval (A.machine.runClosedConfigFrom t
        (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
        {c | c.tapes.state = none} := by
  rfl

/-- `acceptProbLe` equals the accepting-halting-event measure of the `t`-step configuration
distribution. -/
theorem acceptProbLe_eq (A : RandTM) (x : List Bool) (d t : ℕ) :
    acceptProbLe A x d t =
      (ProbComp.eval (A.machine.runClosedConfigFrom t
        (A.machine.initialConfig (autInput (x, d))))).toOuterMeasure
        {c | c.tapes.state = none ∧ c.tapes.output = [true]} := by
  rfl

/-- `stopProbLe` is finite (not `⊤`). -/
theorem stopProbLe_ne_top (A : RandTM) (x : List Bool) (d t : ℕ) :
    stopProbLe A x d t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (stopProbLe_le_one A x d t)

/-- `acceptProbLe` is finite (not `⊤`). -/
theorem acceptProbLe_ne_top (A : RandTM) (x : List Bool) (d t : ℕ) :
    acceptProbLe A x d t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (acceptProbLe_le_one A x d t)

/-- `acceptProb` is finite (not `⊤`). -/
theorem acceptProb_ne_top (A : RandTM) (x : List Bool) (d : ℕ) :
    acceptProb A x d ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (acceptProb_le_one A x d)

/-- At `t = 0`, no machine has halted yet. -/
theorem stopProbLe_zero (A : RandTM) (x : List Bool) (d : ℕ) :
    stopProbLe A x d 0 = 0 := by
  unfold stopProbLe
  have hrun0 : A.machine.runClosedConfigFrom 0 (A.machine.initialConfig (autInput (x, d))) =
      pure (A.machine.initialConfig (autInput (x, d))) := by
    unfold runClosedConfigFrom MultiTapePTM.runConfigFrom
    exact MultiTapeMachine.runConfigFrom_zero _ _ _ _
  rw [hrun0, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
  have hnot : A.machine.initialConfig (autInput (x, d)) ∉ {c | c.tapes.state = none} := by
    simp [MultiTapeMachine.initialConfig, Cfg.init]
  rw [ite_eq_right hnot]

/-- `acceptProb` equals the supremum of `acceptProbLe` over all step budgets. -/
theorem acceptProb_eq_iSup (A : RandTM) (x : List Bool) (d : ℕ) :
    acceptProb A x d = ⨆ t, acceptProbLe A x d t := by
  rfl

/-- `acceptProbLe` at any finite clock is bounded by `acceptProb`. -/
theorem acceptProbLe_le_acceptProb (A : RandTM) (x : List Bool) (d t : ℕ) :
    acceptProbLe A x d t ≤ acceptProb A x d :=
  le_iSup (acceptProbLe A x d) t

/-- `acceptProbLe` equals the probability over uniform length-`t` coin strings that
`replayHaltedAccept` returns `true`. -/
theorem acceptProbLe_eq_uniform_replayHaltedAccept (A : RandTM) (x : List Bool) (d t : ℕ) :
    acceptProbLe A x d t =
      (BitString.uniformList t).toOuterMeasure
        {coins | replayHaltedAccept A.machine coins (autInput (x, d)) = true} := by
  unfold acceptProbLe
  rw [eval_runClosedConfigFrom_eq_map_coins, PMF.toOuterMeasure_map_apply]
  congr 1
  ext coins
  simp [replayHaltedAccept_eq_true_iff]

/-- Condition 1 of Definition 2.2 (`hirsch.tex:385-389`): on every input `(x, d)` with `d ≥ 1`,
every halted execution of `A` outputs `[true]` (`1`). -/
def DivergesOrAccepts (A : RandTM) : Prop :=
  ∀ x : List Bool, ∀ d : ℕ, 0 < d → ∀ t final,
    final ∈ (ProbComp.eval (A.machine.runClosedConfigFrom t
      (A.machine.initialConfig (autInput (x, d))))).support →
    final.tapes.state = none → final.tapes.output = [true]

/-- Under `DivergesOrAccepts`, `acceptProbLe` and `stopProbLe` coincide for every `d > 0`. -/
theorem acceptProbLe_eq_stopProbLe {A : RandTM} (hA : DivergesOrAccepts A) (x : List Bool)
    {d : ℕ} (hd : 0 < d) (t : ℕ) :
    acceptProbLe A x d t = stopProbLe A x d t := by
  refine le_antisymm (acceptProbLe_le_stopProbLe A x d t) ?_
  unfold acceptProbLe stopProbLe
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun c => ?_
  by_cases hc : c ∈ (ProbComp.eval (A.machine.runClosedConfigFrom t
      (A.machine.initialConfig (autInput (x, d))))).support
  · by_cases hs : c.tapes.state = none
    · have hout := hA x d hd t c hc hs
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hs, hout, and_self, ↓reduceIte, le_rfl]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hs, false_and, ↓reduceIte, le_rfl]
  · have hz := (PMF.apply_eq_zero_iff _ _).mpr hc
    simp [Set.indicator_apply, hz]

/-- **Definition 2.2** (`hirsch.tex:379-396`): a `(λ, ε)`-correct automatizer for a
distributional proving problem `P`. Here `λ > 0` is a constant and `ε n d > 0` may depend on the
input length `n` and error parameter `d` (covering both the `ε(|x|)` of Definition 2.2 and the
`ε(|x|, d)` of Lemma 3.3). -/
def IsCorrectAutomatizer (P : DistProvingProblem) (lam : ℝ) (eps : ℕ → ℕ → ℝ) (A : RandTM) :
    Prop :=
  0 < lam ∧
  (∀ n d, 0 < d → 0 < eps n d) ∧
  DivergesOrAccepts A ∧
  (∀ x ∈ P.lang, ∀ d, 0 < d → acceptProb A x d = 1) ∧
  (∀ n d, 0 < d →
    ((P.ens.dist n).toOuterMeasure {r | eps n d < (acceptProb A r d).toReal}).toReal <
      1 / (lam * (d : ℝ)))

/-- An automatizer is a `(1, 1/4)`-correct automatizer (`hirsch.tex:396`). -/
def IsAutomatizer (P : DistProvingProblem) (A : RandTM) : Prop :=
  IsCorrectAutomatizer P 1 (fun _ _ => 1 / 4) A

/-! ### Probability-`p` and median running time (`hirsch.tex:404-414`) -/

/-- **Definition 2.3** (`hirsch.tex:410-414`): the probability-`p` running time
`t_A^{(p)}(x, d)`. -/
noncomputable def probTime (A : RandTM) (p : ℝ) (x : List Bool) (d : ℕ) : ℕ :=
  sInf {t : ℕ | p ≤ (stopProbLe A x d t).toReal}

/-- **Definition 2.3** (`hirsch.tex:405-409`): the median running time `t_A(x, d)`. -/
noncomputable def medianTime (A : RandTM) (x : List Bool) (d : ℕ) : ℕ :=
  probTime A (1 / 2) x d

/-- If `A` accepts `(x, d)` with probability `1` and `p < 1`, there exists a finite clock at which
`stopProbLe` is at least `p`. -/
theorem exists_stopProbLe_ge_of_acceptProb_eq_one {A : RandTM} (x : List Bool) (d : ℕ)
    (hacc : acceptProb A x d = 1) {p : ℝ} (hp : p < 1) :
    ∃ t : ℕ, p ≤ (stopProbLe A x d t).toReal := by
  by_contra h
  push Not at h
  have hle (t : ℕ) : acceptProbLe A x d t ≤ ENNReal.ofReal p := by
    have hs := (h t).le
    have hlt1 : acceptProbLe A x d t ≤ stopProbLe A x d t := acceptProbLe_le_stopProbLe A x d t
    have hne : stopProbLe A x d t ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (stopProbLe_le_one A x d t)
    calc acceptProbLe A x d t ≤ stopProbLe A x d t := hlt1
      _ = ENNReal.ofReal (stopProbLe A x d t).toReal := (ENNReal.ofReal_toReal hne).symm
      _ ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hs
  have hsup : acceptProb A x d ≤ ENNReal.ofReal p := iSup_le hle
  rw [hacc] at hsup
  have hlt : ENNReal.ofReal p < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hp
  exact not_lt_of_ge hsup hlt

/-- At `t = probTime A p x d`, `A` stops with probability at least `p` whenever `acceptProb = 1`
and `p < 1`. -/
theorem probTime_spec {A : RandTM} {x : List Bool} {d : ℕ} (hacc : acceptProb A x d = 1)
    {p : ℝ} (hp : p < 1) :
    p ≤ (stopProbLe A x d (probTime A p x d)).toReal := by
  unfold probTime
  exact Nat.sInf_mem (s := {t : ℕ | p ≤ (stopProbLe A x d t).toReal})
    (exists_stopProbLe_ge_of_acceptProb_eq_one x d hacc hp)

/-- At `t = medianTime A x d`, `A` stops with probability at least `1/2` when `acceptProb = 1`. -/
theorem medianTime_spec {A : RandTM} {x : List Bool} {d : ℕ} (hacc : acceptProb A x d = 1) :
    (1 / 2 : ℝ) ≤ (stopProbLe A x d (medianTime A x d)).toReal :=
  probTime_spec hacc (by norm_num)

/-- Any clock `t` at which `stopProbLe A x d t ≥ p` upper-bounds `probTime A p x d`. -/
theorem probTime_le_of_le {A : RandTM} {p : ℝ} {x : List Bool} {d t : ℕ}
    (h : p ≤ (stopProbLe A x d t).toReal) :
    probTime A p x d ≤ t := by
  unfold probTime
  exact Nat.sInf_le h

/-- Any clock `t` at which `stopProbLe A x d t ≥ 1/2` upper-bounds `medianTime A x d`. -/
theorem medianTime_le_of_le {A : RandTM} {x : List Bool} {d t : ℕ}
    (h : (1 / 2 : ℝ) ≤ (stopProbLe A x d t).toReal) :
    medianTime A x d ≤ t :=
  probTime_le_of_le h

/-! ### Simulation, optimality, polynomial boundedness, Proposition 2.7 (`hirsch.tex:416-450`) -/

/-- Characterization of `DivergesOrAccepts`. -/
theorem divergesOrAccepts_iff {A : RandTM} :
    DivergesOrAccepts A ↔
      ∀ x : List Bool, ∀ d : ℕ, 0 < d → ∀ t final,
        final ∈ (ProbComp.eval (A.machine.runClosedConfigFrom t
          (A.machine.initialConfig (autInput (x, d))))).support →
        final.tapes.state = none → final.tapes.output = [true] := by
  rfl

/-- Characterization of `IsCorrectAutomatizer`. -/
theorem isCorrectAutomatizer_iff {P : DistProvingProblem} {lam : ℝ} {eps : ℕ → ℕ → ℝ}
    {A : RandTM} :
    IsCorrectAutomatizer P lam eps A ↔
      0 < lam ∧
      (∀ n d, 0 < d → 0 < eps n d) ∧
      DivergesOrAccepts A ∧
      (∀ x ∈ P.lang, ∀ d, 0 < d → acceptProb A x d = 1) ∧
      (∀ n d, 0 < d →
        ((P.ens.dist n).toOuterMeasure {r | eps n d < (acceptProb A r d).toReal}).toReal <
          1 / (lam * (d : ℝ))) := by
  rfl

/-- Characterization of `IsAutomatizer`. -/
theorem isAutomatizer_iff {P : DistProvingProblem} {A : RandTM} :
    IsAutomatizer P A ↔ IsCorrectAutomatizer P 1 (fun _ _ => 1 / 4) A := by
  rfl

/-- **Definition 2.4** (`hirsch.tex:416-424`): automatizer `S` simulates automatizer `W`. -/
def Simulates (P : DistProvingProblem) (S W : RandTM) : Prop :=
  ∃ p q : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d, 0 < d →
    medianTime S x d ≤
      (Finset.Icc 1 (q.eval (d * x.length))).sup fun d' =>
        p.eval (medianTime W x d' * x.length * d)

/-- Characterization of `Simulates`. -/
theorem simulates_iff {P : DistProvingProblem} {S W : RandTM} :
    Simulates P S W ↔
      ∃ p q : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d, 0 < d →
        medianTime S x d ≤
          (Finset.Icc 1 (q.eval (d * x.length))).sup fun d' =>
            p.eval (medianTime W x d' * x.length * d) := by
  rfl

/-- **Definition 2.5** (`hirsch.tex:426-429`): an optimal automatizer for `P` is an automatizer
that simulates every automatizer for `P`. -/
def IsOptimalAutomatizer (P : DistProvingProblem) (U : RandTM) : Prop :=
  IsAutomatizer P U ∧ ∀ W, IsAutomatizer P W → Simulates P U W

/-- Characterization of `IsOptimalAutomatizer`. -/
theorem isOptimalAutomatizer_iff {P : DistProvingProblem} {U : RandTM} :
    IsOptimalAutomatizer P U ↔
      IsAutomatizer P U ∧ ∀ W, IsAutomatizer P W → Simulates P U W := by
  rfl

/-- **Definition 2.6** (`hirsch.tex:431-438`): an automatizer is polynomially bounded if its
median time on `x ∈ L` is bounded by a polynomial in `d * |x|`. -/
def IsPolyBoundedAutomatizer (P : DistProvingProblem) (A : RandTM) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d, 0 < d → medianTime A x d ≤ p.eval (d * x.length)

/-- Characterization of `IsPolyBoundedAutomatizer`. -/
theorem isPolyBoundedAutomatizer_iff {P : DistProvingProblem} {A : RandTM} :
    IsPolyBoundedAutomatizer P A ↔
      ∃ p : Polynomial ℕ, ∀ x ∈ P.lang, ∀ d, 0 < d → medianTime A x d ≤ p.eval (d * x.length) := by
  rfl

/-- Evaluation of a polynomial over `ℕ` is monotone. -/
theorem polynomial_nat_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- **Proposition 2.7 (1)** (`hirsch.tex:443-445`): if `W` is polynomially bounded and simulated
by `S`, then `S` is polynomially bounded as well. -/
theorem isPolyBounded_of_simulates {P : DistProvingProblem} {S W : RandTM}
    (hsim : Simulates P S W) (hW : IsPolyBoundedAutomatizer P W) :
    IsPolyBoundedAutomatizer P S := by
  obtain ⟨p, q, hSW⟩ := hsim
  obtain ⟨r, hr⟩ := hW
  let P_S : Polynomial ℕ := p.comp ((r.comp (q * Polynomial.X)) * Polynomial.X)
  refine ⟨P_S, fun x hx d hd => ?_⟩
  refine (hSW x hx d hd).trans ?_
  refine Finset.sup_le fun d' hd' => ?_
  have hd'1 : 0 < d' := (Finset.mem_Icc.mp hd').1
  have hd'q : d' ≤ q.eval (d * x.length) := (Finset.mem_Icc.mp hd').2
  have hx_le : x.length ≤ d * x.length := Nat.le_mul_of_pos_left x.length hd
  have h1 : medianTime W x d' ≤ r.eval (d' * x.length) := hr x hx d' hd'1
  have h2 : d' * x.length ≤ q.eval (d * x.length) * (d * x.length) :=
    Nat.mul_le_mul hd'q hx_le
  have h3 : medianTime W x d' * x.length * d ≤
      r.eval (q.eval (d * x.length) * (d * x.length)) * (d * x.length) := by
    calc medianTime W x d' * x.length * d
        = medianTime W x d' * (d * x.length) := by ring
      _ ≤ r.eval (d' * x.length) * (d * x.length) := Nat.mul_le_mul_right _ h1
      _ ≤ r.eval (q.eval (d * x.length) * (d * x.length)) * (d * x.length) :=
          Nat.mul_le_mul_right _ (polynomial_nat_eval_mono r h2)
  have h4 := polynomial_nat_eval_mono p h3
  simpa only [P_S, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X] using h4

/-- **Proposition 2.7 (2)** (`hirsch.tex:446-449`): an optimal automatizer is not polynomially
bounded if and only if no automatizer is polynomially bounded. -/
theorem not_isPolyBounded_optimal_iff {P : DistProvingProblem} {U : RandTM}
    (hU : IsOptimalAutomatizer P U) :
    ¬ IsPolyBoundedAutomatizer P U ↔ ∀ A, IsAutomatizer P A → ¬ IsPolyBoundedAutomatizer P A :=
  ⟨fun hnot A hA hpoly => hnot (isPolyBounded_of_simulates (hU.2 A hA) hpoly),
    fun hall => hall U hU.1⟩

/-! ### Remark 2.1: enforcing conditions (1) and (2) for recursively enumerable `L` -/

/-- **Remark 2.1** (`hirsch.tex:398-400`): for any recursively enumerable language `L` and any
randomized machine `A`, running `L`'s semidecision procedure in parallel yields a machine `A'`
satisfying conditions (1) and (2) of Definition 2.2, preserving upper bounds on acceptance
probabilities outside `L`, with at most polynomial time overhead. -/
theorem enforce_divergeOrAccept_and_complete {L : Set (List Bool)}
    (hRE : IsRecursivelyEnumerable L) (A : RandTM) :
    ∃ (A' : RandTM) (Tpoly : Polynomial ℕ),
      DivergesOrAccepts A' ∧
      (∀ x ∈ L, ∀ d, 0 < d → acceptProb A' x d = 1) ∧
      (∀ x ∉ L, ∀ d, 0 < d → acceptProb A' x d ≤ acceptProb A x d) ∧
      (∀ x d t, 0 < d →
        acceptProbLe A x d t ≤
          acceptProbLe A' x d (Tpoly.eval ((autInput (x, d)).length + t))) := by
  classical
  obtain ⟨kL, StateL, hfinL, tmL, htmL⟩ := hRE
  let _ : Fintype StateL := Fintype.ofFinite StateL
  let eSL : StateL ↪ ℕ := (Fintype.equivFin StateL).toEmbedding.trans Fin.valEmbedding
  let descL : MultiTapeTM.Universal.Desc :=
    MultiTapeTM.Universal.desc eSL MultiTapeTM.Universal.eBit tmL
  let σ := (List Bool × ℕ) × List Bool
  let encσ : σ ↪ List Bool := encPair autInput encBits
  let init : List Bool × ℕ → σ := fun p => (p, [])
  let round (s : σ) : ProbComp (Option σ) :=
    if (MultiTapeTM.Universal.runWord descL s.1.1 s.2.length).isSome then
      pure none
    else do
      let b ← ProbComp.uniform Bool
      pure (if replayHaltedAccept A.machine (s.2 ++ [b]) (autInput s.1) then none
        else some (s.1, s.2 ++ [b]))
  have hinit : ComputableInPolyTime init autInput encσ :=
    ComputableInPolyTime.id'.prod (ComputableInPolyTime.const [])
  have hround : IsPPTOn encσ (encOption encσ) round := by
    have hcondL : ComputableInPolyTime
        (fun s : σ => (MultiTapeTM.Universal.runWord descL s.1.1 s.2.length).isSome)
        encσ encBool := by
      have hx : ComputableInPolyTime (fun s : σ => s.1.1) encσ encBits :=
        (ComputableInPolyTime.fst encBits encUnary).comp (ComputableInPolyTime.fst autInput encBits)
      have hlen : ComputableInPolyTime (fun s : σ => s.2.length) encσ encUnary :=
        ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd autInput encBits)
      have hrun := MultiTapeTM.Universal.computableInPolyTime_runWord
        (ComputableInPolyTime.const descL) hx hlen
      exact ComputableInPolyTime.optionIsSome hrun
    have hbranch : IsPPTOn encσ (encOption encσ) (fun s : σ => do
        let b ← ProbComp.uniform Bool
        pure (if replayHaltedAccept A.machine (s.2 ++ [b]) (autInput s.1) then none
          else some (s.1, s.2 ++ [b]))) := by
      refine IsPPTOn.bind_with (isPPTOn_uniform_bool encσ) ?_
      have hcoins' : ComputableInPolyTime (fun p : σ × Bool => p.1.2 ++ [p.2])
          (encPair encσ encBool) encBits := by
        have hs2 : ComputableInPolyTime (fun p : σ × Bool => p.1.2)
            (encPair encσ encBool) encBits :=
          (ComputableInPolyTime.snd autInput encBits).comp
            (ComputableInPolyTime.fst encσ encBool)
        have hbit : ComputableInPolyTime (fun p : σ × Bool => [p.2])
            (encPair encσ encBool) encBits :=
          (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits)
            (f := fun b => [b]) (fun _ => rfl)).comp (ComputableInPolyTime.snd encσ encBool)
        exact ComputableInPolyTime.bitsAppend hs2 hbit
      have hacc_pt : ComputableInPolyTime
          (fun p : σ × Bool => replayHaltedAccept A.machine (p.1.2 ++ [p.2]) (autInput p.1.1))
          (encPair encσ encBool) encBool := by
        have harg : ComputableInPolyTime
            (fun p : σ × Bool => (p.1.2 ++ [p.2], autInput p.1.1))
            (encPair encσ encBool) (encPair encBits encBits) := by
          have hw : ComputableInPolyTime (fun p : σ × Bool => autInput p.1.1)
              (encPair encσ encBool) encBits :=
            (ComputableInPolyTime.of_eq (encIn := autInput) (encOut := encBits)
              (f := autInput) (fun _ => rfl)).comp
              ((ComputableInPolyTime.fst autInput encBits).comp
                (ComputableInPolyTime.fst encσ encBool))
          exact hcoins'.prod hw
        exact (computableInPolyTime_replayHaltedAccept A.machine).comp harg
      have hsome : ComputableInPolyTime (fun p : σ × Bool => some (p.1.1, p.1.2 ++ [p.2]))
          (encPair encσ encBool) (encOption encσ) := by
        have hp1 : ComputableInPolyTime (fun p : σ × Bool => p.1.1)
            (encPair encσ encBool) autInput :=
          (ComputableInPolyTime.fst autInput encBits).comp
            (ComputableInPolyTime.fst encσ encBool)
        exact (ComputableInPolyTime.optionSome encσ).comp (hp1.prod hcoins')
      exact (ComputableInPolyTime.ite' hacc_pt (ComputableInPolyTime.const none) hsome).isPPTOn
    exact IsPPTOn.cond hcondL (ComputableInPolyTime.const none).isPPTOn hbranch
  let inv (p : List Bool × ℕ) (r : ℕ) (s : σ) : Prop := s.1 = p ∧ s.2.length = r
  have hinv0 (p : List Bool × ℕ) : inv p 0 (init p) := ⟨rfl, rfl⟩
  have hinv_step (p : List Bool × ℕ) (r : ℕ) (s : σ) (hs : inv p r s) (s' : σ)
      (hs' : some s' ∈ (ProbComp.eval (round s)).support) : inv p (r + 1) s' := by
    dsimp only [round] at hs'
    split_ifs at hs' with hL
    · simp at hs'
    · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs'
      obtain ⟨b, _, hb⟩ := hs'
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
      by_cases hacc : replayHaltedAccept A.machine (s.2 ++ [b]) (autInput s.1) = true
      · simp [hacc] at hb
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        exact ⟨hs.1, by simp [hs.2]⟩
  let Lbound (p : List Bool × ℕ) (r : ℕ) : ℕ := 2 * (autInput p).length + r + 2
  have hL_mono (p : List Bool × ℕ) : Monotone (Lbound p) := fun _ _ h => by dsimp [Lbound]; omega
  have hL_poly : ∃ P : Polynomial ℕ, ∀ p r, Lbound p r ≤ P.eval ((autInput p).length + r) := by
    refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 2, fun p r => ?_⟩
    simp only [Lbound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hL_bound (p : List Bool × ℕ) (r : ℕ) (s : σ) (hs : inv p r s) :
      (encσ s).length ≤ Lbound p r := by
    dsimp only [encσ, Lbound]
    rw [length_encPair]
    simp only [encBits_apply, hs.1, hs.2]
    omega
  obtain ⟨k, State, hfin, M, Tpoly, hdiv, hlow, hup⟩ :=
    exists_semidecision_machine init round hinit hround inv hinv0 hinv_step Lbound hL_mono
      hL_poly hL_bound
  let A' : RandTM := ⟨k, State, M⟩
  -- Relate `hitProb round r (p, coins)` to `A` and `tmL`.
  have hrunWord_L (x : List Bool) (t : ℕ) :
      (MultiTapeTM.Universal.runWord descL x t).isSome =
        decide ((tmL.runFrom (tmL.initCfg x) t).Halted) := by
    dsimp only [descL]
    rw [MultiTapeTM.Universal.runWord_desc]
    by_cases h : (tmL.runFrom (tmL.initCfg x) t).Halted
    · rw [ite_eq_left h, Option.isSome_some, decide_eq_true h]
    · rw [ite_eq_right h, Option.isSome_none, decide_eq_false h]
  -- (a) Lower bound on `hitProb` for any `x ∈ L`: once `tmL` halts in `t₀` steps,
  -- `hitProb round (t₀ + 1) (p, []) = 1`.
  have hhit_mem_L : ∀ (x : List Bool) (d : ℕ) (t₀ : ℕ),
      (tmL.runFrom (tmL.initCfg x) t₀).Halted →
      ∀ (r : ℕ) (coins : List Bool), coins.length + r = t₀ →
        hitProb round (r + 1) ((x, d), coins) = 1 := by
    intro x d t₀ hh r
    induction r with
    | zero =>
      intro coins hlen
      have hlen' : coins.length = t₀ := by omega
      rw [hitProb_succ]
      dsimp only [round]
      rw [hrunWord_L, hlen', decide_eq_true hh]
      simp [hitProb_zero]
    | succ r ih =>
      intro coins hlen
      rw [hitProb_succ]
      dsimp only [round]
      split_ifs with hL
      · rw [ProbComp.eval_pure, PMF.pure_apply_self]
        have h0 : ∑' s' : σ, (PMF.pure (none : Option σ)) (some s') *
            hitProb round (r + 1) s' = 0 := by
          refine tsum_eq_zero_iff.mpr fun s' => ?_
          simp [PMF.pure_apply]
        rw [h0, add_zero]
      · have hone : ∀ o ∈ (ProbComp.eval (do
            let b ← ProbComp.uniform Bool
            pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
              else some ((x, d), coins ++ [b])))).support,
            match o with | none => True | some s'' => hitProb round (r + 1) s'' = 1 := by
          intro o ho
          rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
          obtain ⟨b, _, hb⟩ := ho
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
          split_ifs at hb
          · subst hb; trivial
          · subst hb
            exact ih (coins ++ [b]) (by simp; omega)
        have htsum : ∑' s' : σ, (ProbComp.eval (do
            let b ← ProbComp.uniform Bool
            pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
              else some ((x, d), coins ++ [b])))) (some s') * hitProb round (r + 1) s' =
          ∑' s' : σ, (ProbComp.eval (do
            let b ← ProbComp.uniform Bool
            pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
              else some ((x, d), coins ++ [b])))) (some s') := by
          refine tsum_congr fun s' => ?_
          by_cases hs' : some s' ∈ (ProbComp.eval (do
              let b ← ProbComp.uniform Bool
              pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                else some ((x, d), coins ++ [b])))).support
          · rw [hone (some s') hs', mul_one]
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hs', zero_mul]
        rw [htsum, ← tsum_option_eq]
        exact PMF.tsum_coe _
  -- (b) Exact comparison of `hitProb` with `replayHaltedAccept` over uniform coin extensions.
  have hhit_ge_accept : ∀ (x : List Bool) (d : ℕ) (r : ℕ) (coins : List Bool),
      (BitString.uniformList r).toOuterMeasure
          {ext | replayHaltedAccept A.machine (coins ++ ext) (autInput (x, d)) = true} ≤
        hitProb round r ((x, d), coins) ∨
      replayHaltedAccept A.machine coins (autInput (x, d)) = true := by
    intro x d r
    induction r with
    | zero =>
      intro coins
      by_cases h : replayHaltedAccept A.machine coins (autInput (x, d)) = true
      · exact Or.inr h
      · left
        have hzero : (BitString.uniformList 0).toOuterMeasure
            {ext | replayHaltedAccept A.machine (coins ++ ext) (autInput (x, d)) = true} = 0 := by
          rw [PMF.toOuterMeasure_apply]
          refine tsum_eq_zero_iff.mpr fun ext => ?_
          by_cases hsup : ext ∈ (BitString.uniformList 0).support
          · have hnil : ext = [] :=
              List.eq_nil_of_length_eq_zero (BitString.length_of_mem_support_uniformList hsup)
            rw [Set.indicator_of_notMem (by simp [hnil, h])]
          · have hz : (BitString.uniformList 0) ext = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsup
            rw [Set.indicator_apply, hz]
            split_ifs <;> rfl
        rw [hzero]
        exact zero_le
    | succ r ih =>
      intro coins
      left
      rw [hitProb_succ]
      dsimp only [round]
      split_ifs with hL
      · rw [ProbComp.eval_pure, PMF.pure_apply_self]
        exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans le_self_add
      · have hdecomp : BitString.uniformList (r + 1) =
            (ProbComp.eval (ProbComp.uniform Bool)).bind fun b =>
              (BitString.uniformList r).map (fun ext => b :: ext) := by
          simpa [ProbComp.eval_uniform] using BitString.uniformList_succ r
        rw [hdecomp, PMF.toOuterMeasure_bind_apply]
        have hstep_eval :
            (ProbComp.eval (do
                let b ← ProbComp.uniform Bool
                pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                  else some ((x, d), coins ++ [b])))) none +
              ∑' s' : σ, (ProbComp.eval (do
                let b ← ProbComp.uniform Bool
                pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                  else some ((x, d), coins ++ [b])))) (some s') * hitProb round r s' =
            ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
              if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then 1
              else hitProb round r ((x, d), coins ++ [b]) := by
          let hfn (o : Option σ) : ℝ≥0∞ :=
            match o with | none => 1 | some s' => hitProb round r s'
          have hlhs :
              (ProbComp.eval (do
                let b ← ProbComp.uniform Bool
                pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                  else some ((x, d), coins ++ [b])))) none +
              ∑' s' : σ, (ProbComp.eval (do
                let b ← ProbComp.uniform Bool
                pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                  else some ((x, d), coins ++ [b])))) (some s') * hitProb round r s' =
              ∑' o : Option σ, (ProbComp.eval (do
                let b ← ProbComp.uniform Bool
                pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                  else some ((x, d), coins ++ [b])))) o * hfn o := by
            rw [tsum_option_eq]
            simp [hfn]
          rw [hlhs, ProbComp.eval_bind]
          simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          refine tsum_congr fun b => ?_
          simp_rw [mul_assoc]
          rw [ENNReal.tsum_mul_left]
          congr 1
          split_ifs with hacc <;> simp [ProbComp.eval_pure, PMF.pure_apply, hfn]
        rw [hstep_eval]
        refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.toOuterMeasure_map_apply]
        split_ifs with hacc
        · exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _
        · have hpre : (fun ext => b :: ext) ⁻¹'
              {ext | replayHaltedAccept A.machine (coins ++ ext) (autInput (x, d)) = true} =
              {ext | replayHaltedAccept A.machine ((coins ++ [b]) ++ ext)
                (autInput (x, d)) = true} := by
            ext ext; simp [List.append_assoc]
          rw [hpre]
          exact (ih (coins ++ [b])).resolve_right hacc
  -- (c) For `x ∉ L`, `hitProb round r ((x, d), []) ≤ acceptProbLe A x d r`.
  have hhit_le_accept_not_mem : ∀ (x : List Bool) (d : ℕ), x ∉ L → ∀ (r : ℕ) (coins : List Bool),
      hitProb round r ((x, d), coins) ≤
        (BitString.uniformList r).toOuterMeasure
          {ext | replayHaltedAccept A.machine (coins ++ ext) (autInput (x, d)) = true} := by
    intro x d hx r
    have hnohalt (t : ℕ) : ¬ (tmL.runFrom (tmL.initCfg x) t).Halted := fun hh =>
      hx ((htmL x).mpr ⟨t, hh⟩)
    induction r with
    | zero => intro _; rw [hitProb_zero]; exact zero_le
    | succ r ih =>
      intro coins
      rw [hitProb_succ]
      have hround_eq : round ((x, d), coins) =
          (do
            let b ← ProbComp.uniform Bool
            pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
              else some ((x, d), coins ++ [b]))) := by
        dsimp only [round]
        rw [hrunWord_L, decide_eq_false (hnohalt coins.length)]
        simp
      rw [hround_eq]
      have hdecomp : BitString.uniformList (r + 1) =
          (ProbComp.eval (ProbComp.uniform Bool)).bind fun b =>
            (BitString.uniformList r).map (fun ext => b :: ext) := by
        simpa [ProbComp.eval_uniform] using BitString.uniformList_succ r
      rw [hdecomp, PMF.toOuterMeasure_bind_apply]
      have hstep_eval :
          (ProbComp.eval (do
              let b ← ProbComp.uniform Bool
              pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                else some ((x, d), coins ++ [b])))) none +
            ∑' s' : σ, (ProbComp.eval (do
              let b ← ProbComp.uniform Bool
              pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                else some ((x, d), coins ++ [b])))) (some s') * hitProb round r s' =
          ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
            if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then 1
            else hitProb round r ((x, d), coins ++ [b]) := by
        let hfn (o : Option σ) : ℝ≥0∞ :=
          match o with | none => 1 | some s' => hitProb round r s'
        have hlhs :
            (ProbComp.eval (do
              let b ← ProbComp.uniform Bool
              pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                else some ((x, d), coins ++ [b])))) none +
            ∑' s' : σ, (ProbComp.eval (do
              let b ← ProbComp.uniform Bool
              pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                else some ((x, d), coins ++ [b])))) (some s') * hitProb round r s' =
            ∑' o : Option σ, (ProbComp.eval (do
              let b ← ProbComp.uniform Bool
              pure (if replayHaltedAccept A.machine (coins ++ [b]) (autInput (x, d)) then none
                else some ((x, d), coins ++ [b])))) o * hfn o := by
          rw [tsum_option_eq]
          simp [hfn]
        rw [hlhs, ProbComp.eval_bind]
        simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        refine tsum_congr fun b => ?_
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
        congr 1
        split_ifs with hacc <;> simp [ProbComp.eval_pure, PMF.pure_apply, hfn]
      rw [hstep_eval]
      refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun ext => b :: ext) ⁻¹'
          {ext | replayHaltedAccept A.machine (coins ++ ext) (autInput (x, d)) = true} =
          {ext | replayHaltedAccept A.machine ((coins ++ [b]) ++ ext)
            (autInput (x, d)) = true} := by
        ext ext; simp [List.append_assoc]
      rw [hpre]
      split_ifs with hacc
      · -- Once `A` halts with `[true]` on `coins ++ [b]`, every extension stays halted.
        have hall : {ext | replayHaltedAccept A.machine ((coins ++ [b]) ++ ext)
            (autInput (x, d)) = true} = Set.univ := by
          ext ext
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact replayHaltedAccept_append_of_eq_true A.machine _ ext _ hacc
        rw [hall, PMF.toOuterMeasure_apply]
        simp only [Set.indicator_univ, PMF.tsum_coe, le_rfl]
      · exact ih (coins ++ [b])
  refine ⟨A', Tpoly, ?_, ?_, ?_, ?_⟩
  · intro x d _ t final hmem hhalt
    exact hdiv (x, d) t final hmem hhalt
  · intro x hx d _
    obtain ⟨t₀, ht₀⟩ := (htmL x).mp hx
    refine le_antisymm (acceptProb_le_one A' x d) ?_
    have h1 : hitProb round (t₀ + 1) (init (x, d)) = 1 :=
      hhit_mem_L x d t₀ ht₀ t₀ [] (by simp)
    have h2 := hlow (x, d) (t₀ + 1)
    rw [h1] at h2
    exact h2.trans
      (le_iSup (acceptProbLe A' x d) (Tpoly.eval ((autInput (x, d)).length + (t₀ + 1))))
  · intro x hx d _
    refine iSup_le fun t => ?_
    refine (acceptProbLe_le_stopProbLe A' x d t).trans ((hup (x, d) t).trans ?_)
    rw [hitProbSup_eq_iSup]
    refine iSup_le fun r => ?_
    have h1 := hhit_le_accept_not_mem x d hx r []
    simp only [List.nil_append] at h1
    rw [← acceptProbLe_eq_uniform_replayHaltedAccept] at h1
    exact h1.trans (le_iSup (acceptProbLe A x d) r)
  · intro x d t _
    have hnot0 : replayHaltedAccept A.machine [] (autInput (x, d)) ≠ true := by
      simp [replayHaltedAccept_nil]
    have h1 := (hhit_ge_accept x d t []).resolve_right hnot0
    simp only [List.nil_append] at h1
    rw [← acceptProbLe_eq_uniform_replayHaltedAccept] at h1
    exact h1.trans (hlow (x, d) t)

end Papers.arxiv_0908_2707
