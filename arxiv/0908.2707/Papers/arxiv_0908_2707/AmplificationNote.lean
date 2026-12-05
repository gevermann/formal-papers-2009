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

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_0908_2707.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalSimulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sequential.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_0908_2707.Certification

/-!
# Source Note on Literal Equation (1) of Lemma 3.3 (`hirsch.tex:517`)

This module formalizes the mathematical justification for including the factors `|x| · d` inside
`p(...)` in our statement of Lemma 3.3 (`lem_amplification`):

* `LiteralStrongSim`: the literal reading of equation `(1)` in `hirsch.tex:517`, omitting the
  factors `|x| · d` inside `p(...)`.
* `literal_strongsim_implies_BPP_subset_P`: proves that `LiteralStrongSim` implies `BPP ⊆ P`,
  explaining why Lemma 3.3 must carry the `|x| · d` factors matching Definition 2.4 and the proof
  of Theorem 3.4 (`hirsch.tex:836-840`).
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open _root_.Turing.MultiTapeMachine
open scoped BigOperators ENNReal

/-- Literal statement of Lemma 3.3 equation `(1)` (`hirsch.tex:506-519`), omitting the factors
`|x| · d` inside `p(...)`. -/
def LiteralStrongSim : Prop :=
  ∀ (P : DistProvingProblem) (W : RandTM), IsAutomatizer P W →
    ∀ (m : ℕ → ℕ → ℕ),
      (∀ n d, 0 < d → 0 < m n d) →
      ComputableInPolyTime (fun p : ℕ × ℕ => m p.1 p.2) (encPair encUnary encUnary) encUnary →
      ∃ (S : RandTM) (p q : Polynomial ℕ),
        IsCorrectAutomatizer P 4 (fun n d => Real.exp (-(m n d : ℝ) / 48)) S ∧
        Simulates P S W ∧
        ∀ x ∈ P.lang, ∀ d, 0 < d →
          probTime S (1 - Real.exp (-(m x.length d : ℝ) / 64)) x d ≤
            (Finset.Icc 1 (q.eval (d * x.length))).sup fun d' =>
              p.eval (medianTime W x d')

/-! ### Prefix-only `unframePrefixTM` and prefix locality of `MultiTapePTM` -/

/-- Zero-work-tape deterministic machine that decodes `frame y` from the front of `frame y ++ rest`
and halts immediately upon seeing the terminating `false` marker, in `2 * y.length + 1` steps
independent of `rest`. -/
private def unframePrefixTM : MultiTapeTM 0 Bool Bool :=
  MultiTapeTM.ofTr false fun q inp _ =>
    match q, inp with
    | false, some true => ⟨1, Fin.elim0, none, some true⟩
    | false, some false => ⟨0, Fin.elim0, none, none⟩
    | false, none => ⟨0, Fin.elim0, none, none⟩
    | true, some b => ⟨1, Fin.elim0, some b, some false⟩
    | true, none => ⟨0, Fin.elim0, none, none⟩

private theorem unframePrefixTM_run_loop (w : List Bool) :
    ∀ (y rest : List Bool) (pos : ℕ) (out : List Bool),
      pos + (frame y ++ rest).length = w.length →
      (∀ j, j < (frame y).length → w[pos + j]? = (frame y)[j]?) →
      ∀ (hpos_lt : pos + 1 < w.length + 2),
      ∃ (pFin : Fin (w.length + 2)),
        pFin.val = pos + 2 * y.length + 1 ∧
        (unframePrefixTM.runFrom
            ⟨some false, ⟨pos + 1, hpos_lt⟩, Fin.elim0, Fin.elim0, out⟩ (2 * y.length + 1) =
          ⟨none, pFin, Fin.elim0, Fin.elim0, out ++ y⟩) ∧
        ∀ t < 2 * y.length + 1,
          (unframePrefixTM.runFrom
            ⟨some false, ⟨pos + 1, hpos_lt⟩, Fin.elim0, Fin.elim0, out⟩ t).state ≠ none
  | [], rest, pos, out, hpos, hslice, hpos_lt => by
    have h0 : w[pos]? = some false := by
      simpa [frame] using hslice 0 (by simp [frame])
    refine ⟨⟨pos + 1, hpos_lt⟩, by simp, ?_, ?_⟩
    · simp only [List.length_nil, mul_zero, zero_add, List.append_nil]
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
      have hin : (⟨some false, ⟨pos + 1, hpos_lt⟩, Fin.elim0, Fin.elim0, out⟩ :
          Cfg 0 Bool Bool w).inputSymbol = some false := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simpa [inputAt] using h0
      simp only [unframePrefixTM, MultiTapeTM.tr_ofTr, hin, Action.apply]
      refine Cfg.ext rfl ?_ (funext fun i => i.elim0) (funext fun i => i.elim0) (by simp)
      ext
      simp only [val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, SignType.coe_zero]
      omega
    · intro t ht
      simp only [List.length_nil, mul_zero, zero_add] at ht
      have ht0 : t = 0 := by omega
      subst ht0
      simp [MultiTapeTM.runFrom]
  | b :: y, rest, pos, out, hpos, hslice, hpos_lt => by
    have hlen_f : (frame (b :: y)).length = 2 * (y.length + 1) + 1 := by
      simp [frame]; omega
    have hlen_w : pos + 2 * y.length + 3 ≤ w.length := by
      simp only [List.length_append, hlen_f] at hpos; omega
    have h0 : w[pos]? = some true := by
      simpa [frame] using hslice 0 (by simp [frame])
    have h1 : w[pos + 1]? = some b := by
      simpa [frame] using hslice 1 (by simp [frame])
    let c0 : Cfg 0 Bool Bool w := ⟨some false, ⟨pos + 1, hpos_lt⟩, Fin.elim0, Fin.elim0, out⟩
    let c1 : Cfg 0 Bool Bool w := ⟨some true, ⟨pos + 2, by omega⟩, Fin.elim0, Fin.elim0, out⟩
    let c2 : Cfg 0 Bool Bool w :=
      ⟨some false, ⟨pos + 3, by omega⟩, Fin.elim0, Fin.elim0, out ++ [b]⟩
    have hstep1 : unframePrefixTM.step c0 = c1 := by
      rw [MultiTapeTM.step_of_state rfl]
      have hin : c0.inputSymbol = some true := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simpa [c0, inputAt] using h0
      simp only [unframePrefixTM, MultiTapeTM.tr_ofTr, hin, Action.apply]
      refine Cfg.ext rfl ?_ (funext fun i => i.elim0) (funext fun i => i.elim0) (by simp [c0, c1])
      ext
      simp only [c0, c1, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, SignType.coe_one]
      omega
    have hstep2 : unframePrefixTM.step c1 = c2 := by
      rw [MultiTapeTM.step_of_state rfl]
      have hin : c1.inputSymbol = some b := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simpa [c1, inputAt] using h1
      simp only [unframePrefixTM, MultiTapeTM.tr_ofTr, hin, Action.apply]
      refine Cfg.ext rfl ?_ (funext fun i => i.elim0) (funext fun i => i.elim0) (by simp [c1, c2])
      ext
      simp only [c1, c2, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, SignType.coe_one]
      omega
    have hrun2 : unframePrefixTM.runFrom c0 2 = c2 := by
      simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
        hstep1, hstep2]
    have hslice' : ∀ j, j < (frame y).length → w[(pos + 2) + j]? = (frame y)[j]? := by
      intro j hj
      have hj' : j + 2 < (frame (b :: y)).length := by simp [frame] at hj ⊢; omega
      have hs := hslice (j + 2) hj'
      simpa [frame, add_assoc, add_comm, add_left_comm] using hs
    have hpos' : (pos + 2) + (frame y ++ rest).length = w.length := by
      simp only [List.length_append, hlen_f, length_frame] at hpos ⊢
      omega
    obtain ⟨pFin, hpFin, hrun_ih, hne_ih⟩ :=
      unframePrefixTM_run_loop w y rest (pos + 2) (out ++ [b]) hpos' hslice' (by omega)
    have hc2_eq : c2 = ⟨some false, ⟨pos + 2 + 1, by omega⟩, Fin.elim0, Fin.elim0, out ++ [b]⟩ :=
      rfl
    refine ⟨pFin, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · change unframePrefixTM.runFrom c0 (2 * (b :: y).length + 1) = _
      rw [show 2 * (b :: y).length + 1 = 2 + (2 * y.length + 1) by simp; omega,
        MultiTapeTM.runFrom_add, hrun2, hc2_eq, hrun_ih]
      simp [List.append_assoc]
    · intro t ht
      change (unframePrefixTM.runFrom c0 t).state ≠ none
      rcases t with _ | _ | t'
      · simp [c0, MultiTapeTM.runFrom]
      · rw [MultiTapeTM.runFrom_one, hstep1]; simp [c1]
      · rw [show t' + 1 + 1 = 2 + t' by omega, MultiTapeTM.runFrom_add, hrun2, hc2_eq]
        exact hne_ih t' (by simp at ht; omega)

private theorem unframePrefixTM_spec (y rest : List Bool) :
    (unframePrefixTM.runFrom (Cfg.init unframePrefixTM.q₀ (frame y ++ rest))
      (2 * y.length + 1)).state = none ∧
    (unframePrefixTM.runFrom (Cfg.init unframePrefixTM.q₀ (frame y ++ rest))
      (2 * y.length + 1)).output = y ∧
    ∀ t < 2 * y.length + 1,
      (unframePrefixTM.runFrom (Cfg.init unframePrefixTM.q₀ (frame y ++ rest)) t).state ≠ none := by
  have hslice (j : ℕ) (hj : j < (frame y).length) :
      (frame y ++ rest)[0 + j]? = (frame y)[j]? := by
    simp [List.getElem?_append_left hj]
  obtain ⟨_, _, hrun, hne⟩ :=
    unframePrefixTM_run_loop (frame y ++ rest) y rest 0 [] (by simp) hslice (by omega)
  have hinit : Cfg.init unframePrefixTM.q₀ (frame y ++ rest) =
      ⟨some false, ⟨0 + 1, by omega⟩, Fin.elim0, Fin.elim0, []⟩ := by
    refine Cfg.ext ?_ (by ext; rfl) (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
    simp [Cfg.init, unframePrefixTM, MultiTapeTM.q₀_ofTr]
  rw [hinit]
  refine ⟨by rw [hrun], by rw [hrun]; simp, hne⟩

/-- Two configurations of the same `MultiTapePTM` on inputs `w₁` and `w₂` agree in all components
(control state, integer input-head index, work tapes, work heads, and output). -/
private def CfgMatch {k : ℕ} {State : Type} {w₁ w₂ : List Bool}
    (c₁ : Cfg k Bool State w₁) (c₂ : Cfg k Bool State w₂) : Prop :=
  c₁.state = c₂.state ∧ c₁.inputPos.val = c₂.inputPos.val ∧
  c₁.workTapes = c₂.workTapes ∧ c₁.workTapePos = c₂.workTapePos ∧ c₁.output = c₂.output

/-- Prefix locality for `MultiTapePTM`: if `w₁` and `w₂` agree on their first `N` symbols and both
have length `≥ N`, then replaying any coin list of length `≤ N` yields matching configurations. -/
private theorem replay_prefix_locality {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    {w₁ w₂ : List Bool} {N : ℕ} (h1 : N ≤ w₁.length) (h2 : N ≤ w₂.length)
    (hpref : ∀ j < N, w₁[j]? = w₂[j]?) :
    ∀ (coins : List Bool) (c₁ : Config k Bool State Empty w₁) (c₂ : Config k Bool State Empty w₂),
      CfgMatch c₁.tapes c₂.tapes →
      c₁.tapes.inputPos.val + coins.length ≤ N →
      CfgMatch (M.runClosedConfigFromCoins coins c₁).tapes
        (M.runClosedConfigFromCoins coins c₂).tapes
  | [], c₁, c₂, hm, _ => hm
  | bit :: rest, c₁, c₂, hm, hbound => by
    have hstep_m : CfgMatch ((M.withCoin bit).step c₁).tapes ((M.withCoin bit).step c₂).tapes := by
      rw [MultiTapeMachine.step_toTM, MultiTapeMachine.step_toTM,
        M.withCoin_step_eq bit, M.withCoin_step_eq bit]
      have hin_eq : c₁.tapes.inputSymbol = c₂.tapes.inputSymbol := by
        rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hm.2.1]
        dsimp only [inputAt]
        split_ifs with h0
        · rfl
        · have hpos_eq := hm.2.1
          exact hpref (c₂.tapes.inputPos.val - 1) (by simp at hbound; omega)
      have hwt_eq : c₁.tapes.workTapeSymbols = c₂.tapes.workTapeSymbols := by
        ext i; simp [Cfg.workTapeSymbols, hm.2.2.1, hm.2.2.2.1]
      rw [hm.1, hin_eq, hwt_eq]
      let act := M.coinAction c₂.tapes.state c₂.tapes.inputSymbol c₂.tapes.workTapeSymbols bit
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp only [Action.apply, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat]
        have hpos_le : c₁.tapes.inputPos.val + 1 ≤ N := by simp at hbound; omega
        have hlt1 := c₁.tapes.inputPos.isLt
        have hlt2 := c₂.tapes.inputPos.isLt
        have hpos_eq := hm.2.1
        rcases act.inputTape with _ | _ | _ <;>
          simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one,
            SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;> omega
      · ext i z
        simp [Action.apply_workTapes_eq_ite, hm.2.2.1, hm.2.2.2.1]
      · ext i
        simp [Action.apply, hm.2.2.2.1]
      · simp [Action.apply, hm.2.2.2.2]
    have hpos_next : ((M.withCoin bit).step c₁).tapes.inputPos.val + rest.length ≤ N := by
      rw [MultiTapeMachine.step_toTM, M.withCoin_step_eq bit]
      simp only [Action.apply, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat]
      simp only [List.length_cons] at hbound
      rcases (M.coinAction c₁.tapes.state c₁.tapes.inputSymbol c₁.tapes.workTapeSymbols
        bit).inputTape with _ | _ | _ <;>
        simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one,
          SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;> omega
    have hcons1 : M.runClosedConfigFromCoins (bit :: rest) c₁ =
        M.runClosedConfigFromCoins rest ((M.withCoin bit).step c₁) := by
      simp [runClosedConfigFromCoins, List.foldl_cons]
    have hcons2 : M.runClosedConfigFromCoins (bit :: rest) c₂ =
        M.runClosedConfigFromCoins rest ((M.withCoin bit).step c₂) := by
      simp [runClosedConfigFromCoins, List.foldl_cons]
    rw [hcons1, hcons2]
    exact replay_prefix_locality M h1 h2 hpref rest _ _ hstep_m hpos_next

/-! ### 5-copy majority bounds and deterministic-prefix composition -/

private theorem maj5_upper_lt {q : PMF Bool} (hq : (q true).toReal ≤ 1 / 3) :
    ((PMF.pi fun _ : Fin 5 => q).toOuterMeasure
      {v | 3 ≤ ∑ i : Fin 5, (v i).toNat}).toReal < 1 / 4 := by
  classical
  let u : PMF Bool :=
    ⟨fun b => if b then (1 / 3 : ℝ≥0∞) else 2 / 3, by
      convert hasSum_fintype _ using 1
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hu_ge : q true ≤ u true := by
    have hq_ne : q true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one q true)
    have hu_val : u true = ENNReal.ofReal (1 / 3 : ℝ) := by
      change (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ)
      simp
    rw [hu_val, ← ENNReal.ofReal_toReal hq_ne]
    exact ENNReal.ofReal_le_ofReal hq
  have hup : ∀ a b : Fin 5 → Bool, a ≤ b →
      a ∈ {v : Fin 5 → Bool | 3 ≤ ∑ i : Fin 5, (v i).toNat} →
      b ∈ {v : Fin 5 → Bool | 3 ≤ ∑ i : Fin 5, (v i).toNat} := by
    intro a b hab ha
    have hsum : ∑ i : Fin 5, (a i).toNat ≤ ∑ i : Fin 5, (b i).toNat := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hab i
      cases ha' : a i <;> cases hb' : b i
      · simp
      · simp
      · rw [ha', hb'] at hi; exact Bool.noConfusion (hi rfl)
      · simp
    exact (Set.mem_ofPred_eq.mp ha).trans hsum
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (pi_bool_toOuterMeasure_mono (m := 5) (fun _ => hu_ge) hup)
  have hu_val : ((PMF.pi fun _ : Fin 5 => u).toOuterMeasure
      {v | 3 ≤ ∑ i : Fin 5, (v i).toNat}).toReal = 51 / 243 := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun v _ => by
        by_cases hv : v ∈ {v : Fin 5 → Bool | 3 ≤ ∑ i : Fin 5, (v i).toNat}
        · rw [Set.indicator_of_mem hv]; exact PMF.apply_ne_top _ _
        · rw [Set.indicator_of_notMem hv]; simp)]
    have hterm (v : Fin 5 → Bool) :
        (({v : Fin 5 → Bool | 3 ≤ ∑ i : Fin 5, (v i).toNat}.indicator
            ⇑(PMF.pi fun _ : Fin 5 => u)) v).toReal =
          if 3 ≤ ∑ i : Fin 5, (v i).toNat then
            ∏ i : Fin 5, if v i then (1 / 3 : ℝ) else (2 / 3 : ℝ)
          else 0 := by
      by_cases hv : 3 ≤ ∑ i : Fin 5, (v i).toNat
      · rw [Set.indicator_of_mem
            (show v ∈ {v : Fin 5 → Bool | 3 ≤ ∑ i : Fin 5, (v i).toNat} from hv),
          ite_eq_left hv, PMF.pi_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases v i
        · change ((2 / 3 : ℝ≥0∞)).toReal = (2 / 3 : ℝ)
          rw [ENNReal.toReal_div]; norm_num
        · change ((1 / 3 : ℝ≥0∞)).toReal = (1 / 3 : ℝ)
          rw [ENNReal.toReal_div]; norm_num
      · rw [Set.indicator_of_notMem
            (show v ∉ {v : Fin 5 → Bool | 3 ≤ ∑ i : Fin 5, (v i).toNat} from hv),
          ite_eq_right hv, ENNReal.toReal_zero]
    simp_rw [hterm]
    let e5 : Bool × Bool × Bool × Bool × Bool ≃ (Fin 5 → Bool) :=
      { toFun := fun p i => match i with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2.1
          | ⟨2, _⟩ => p.2.2.1
          | ⟨3, _⟩ => p.2.2.2.1
          | ⟨4, _⟩ => p.2.2.2.2
        invFun := fun v => (v 0, v 1, v 2, v 3, v 4)
        left_inv := fun _ => rfl
        right_inv := fun v => by ext ⟨i, hi⟩; interval_cases i <;> rfl }
    rw [← e5.sum_comp]
    simp only [e5, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ,
      Fin.prod_univ_zero, Fintype.sum_prod_type, Fintype.sum_bool, Bool.toNat_true,
      Bool.toNat_false]
    norm_num
  linarith

private theorem maj5_lower_ge {q : PMF Bool} (hq : (2 / 3 : ℝ) ≤ (q true).toReal) :
    (1 / 2 : ℝ) ≤ ((PMF.pi fun _ : Fin 5 => q).toOuterMeasure
      {v | 3 ≤ ∑ i : Fin 5, (v i).toNat}).toReal := by
  classical
  let q' : PMF Bool := q.map (!·)
  have hq'_true : (q' true).toReal ≤ 1 / 3 := by
    have hmap : q' true = q false := by
      simp only [q', PMF.map_apply]
      rw [tsum_eq_single false]
      · simp
      · intro b hb; cases b <;> simp_all
    have hsum : (q true).toReal + (q false).toReal = 1 := by
      have h1 : q true + q false = 1 := by
        have ht := q.tsum_coe
        rw [tsum_fintype, Fintype.sum_bool] at ht
        exact ht
      rw [← ENNReal.toReal_add (PMF.apply_ne_top q true) (PMF.apply_ne_top q false), h1,
        ENNReal.toReal_one]
    rw [hmap]
    linarith
  have hcompl_eq : {v : Fin 5 → Bool | 3 ≤ ∑ i : Fin 5, (v i).toNat}ᶜ =
      (fun v i => !v i) ⁻¹' {v : Fin 5 → Bool | 3 ≤ ∑ i : Fin 5, (v i).toNat} := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le]
    have hcomp : (∑ i : Fin 5, (v i).toNat) + (∑ i : Fin 5, (!v i).toNat) = 5 := by
      rw [← Finset.sum_add_distrib]
      have hpt (i : Fin 5) : (v i).toNat + (!v i).toNat = 1 := by cases v i <;> rfl
      simp [hpt]
    omega
  have hcompl_lt : ((PMF.pi fun _ : Fin 5 => q).toOuterMeasure
      {v | 3 ≤ ∑ i : Fin 5, (v i).toNat}ᶜ).toReal < 1 / 4 := by
    rw [hcompl_eq, ← PMF.toOuterMeasure_map_apply, ← PMF.pi_map]
    exact maj5_upper_lt hq'_true
  have hsum1 := PMF.toOuterMeasure_toReal_add_compl (PMF.pi fun _ : Fin 5 => q)
    {v | 3 ≤ ∑ i : Fin 5, (v i).toNat}
  linarith

/-- Sequential composition where the first machine follows a deterministic trajectory halting at
exact step `t₁` (without requiring the second machine to halt). -/
private theorem eval_det_seq_runClosedConfigFrom {k : ℕ} {S₀ S₁ : Type} {w : List Bool}
    (first : MultiTapePTM k Bool S₀) (second : MultiTapePTM k Bool S₁)
    (c₀ : Config k Bool S₀ Empty w) (t₁ : ℕ) (f : ℕ → Config k Bool S₀ Empty w)
    (hf0 : f 0 = c₀)
    (hdet : ∀ t ≤ t₁, ProbComp.eval (first.runClosedConfigFrom t c₀) = PMF.pure (f t))
    (hhalt : (f t₁).tapes.state = none)
    (hbefore : ∀ t < t₁, (f t).tapes.state ≠ none) :
    (∀ t ≤ t₁,
      ProbComp.eval ((first.seq second).runClosedConfigFrom t (Sequential.left second c₀)) =
        PMF.pure (Sequential.left second (f t))) ∧
    (∀ t₂ : ℕ,
      ProbComp.eval ((first.seq second).runClosedConfigFrom (t₁ + t₂)
        (Sequential.left second c₀)) =
        (ProbComp.eval (second.runClosedConfigFrom t₂ (Sequential.start second (f t₁)))).map
          Sequential.right) := by
  have hstep1 (t : ℕ) (ht : t < t₁) :
      ProbComp.eval (first.runClosedConfigFrom 1 (f t)) = PMF.pure (f (t + 1)) := by
    have h1 := hdet (t + 1) (by omega)
    have h2 : ProbComp.eval (first.runClosedConfigFrom (t + 1) c₀) =
        (ProbComp.eval (first.runClosedConfigFrom t c₀)).bind
          (fun c => ProbComp.eval (first.runClosedConfigFrom 1 c)) := by
      unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom
      rw [MultiTapeMachine.runConfigFrom_add, ProbComp.eval_bind]
    rw [h2, hdet t (by omega), PMF.pure_bind] at h1
    exact h1
  have hpref : ∀ t ≤ t₁,
      ProbComp.eval ((first.seq second).runClosedConfigFrom t (Sequential.left second c₀)) =
        PMF.pure (Sequential.left second (f t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom
      rw [MultiTapeMachine.runConfigFrom_zero, ProbComp.eval_pure, hf0]
    | succ t ih =>
      intro ht
      have hadd : ProbComp.eval ((first.seq second).runClosedConfigFrom (t + 1)
            (Sequential.left second c₀)) =
          (ProbComp.eval ((first.seq second).runClosedConfigFrom t
            (Sequential.left second c₀))).bind
            (fun c => ProbComp.eval ((first.seq second).runClosedConfigFrom 1 c)) := by
        unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom
        rw [MultiTapeMachine.runConfigFrom_add, ProbComp.eval_bind]
      rw [hadd, ih (by omega), PMF.pure_bind]
      have hone : (first.seq second).runClosedConfigFrom 1 (Sequential.left second (f t)) =
          Sequential.left second <$> first.runClosedConfigFrom 1 (f t) := by
        unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom
        exact Sequential.runConfigFrom_one first second
          (fun choices => choices <$> ProbComp.uniform Bool)
          (fun _ _ => by rw [Functor.map_map]; rfl) Empty.elim (f t) (hbefore t (by omega))
      rw [hone, ProbComp.eval_map, hstep1 t (by omega), PMF.pure_map]
  refine ⟨hpref, fun t₂ => ?_⟩
  have hadd : ProbComp.eval ((first.seq second).runClosedConfigFrom (t₁ + t₂)
        (Sequential.left second c₀)) =
      (ProbComp.eval ((first.seq second).runClosedConfigFrom t₁ (Sequential.left second c₀))).bind
        (fun c => ProbComp.eval ((first.seq second).runClosedConfigFrom t₂ c)) := by
    unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom
    rw [MultiTapeMachine.runConfigFrom_add, ProbComp.eval_bind]
  rw [hadd, hpref t₁ le_rfl, PMF.pure_bind, Sequential.left_halted second (f t₁) hhalt]
  have hright : (first.seq second).runClosedConfigFrom t₂
      (Sequential.right (Sequential.start second (f t₁))) =
      Sequential.right <$> second.runClosedConfigFrom t₂ (Sequential.start second (f t₁)) := by
    unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom
    exact Sequential.runConfigFrom_right first second
      (fun choices => choices <$> ProbComp.uniform Bool)
      (fun _ _ => by rw [Functor.map_map]; rfl) Empty.elim t₂ _
  rw [hright, ProbComp.eval_map]

/-- Composing a probabilistic machine `M` with `unframePrefixTM` produces a machine whose execution
on `frame y ++ rest` pays a deterministic prefix overhead `tPre ≤ 3 * y.length + 5` (never halting
before `tPre`) and thereafter matches `M` on `y`. -/
private theorem comp_unframePrefix_spec {kS : ℕ} {StateS : Type}
    (M : MultiTapePTM kS Bool StateS) (y rest : List Bool) :
    ∃ (tPre : ℕ)
      (emb : Config kS Bool StateS Empty y →
        Config (kS + 0 + 2) Bool (Bool ⊕ ((MarkWorkState ⊕ RewindWorkState) ⊕ StateS))
          Empty (frame y ++ rest)),
      tPre ≤ 3 * y.length + 5 ∧
      (∀ c, (emb c).tapes.state = none ↔ c.tapes.state = none) ∧
      (∀ c, (emb c).tapes.output = c.tapes.output) ∧
      (∀ t < tPre, ∀ c ∈ (ProbComp.eval
          ((M.comp (ofDeterministic unframePrefixTM) true).runClosedConfigFrom t
            ((M.comp (ofDeterministic unframePrefixTM) true).initialConfig
              (frame y ++ rest)))).support,
        c.tapes.state ≠ none) ∧
      (∀ t' : ℕ,
        ProbComp.eval ((M.comp (ofDeterministic unframePrefixTM) true).runClosedConfigFrom
          (tPre + t')
          ((M.comp (ofDeterministic unframePrefixTM) true).initialConfig
            (frame y ++ rest))) =
          (ProbComp.eval (M.runClosedConfigFrom t' (M.initialConfig y))).map emb) := by
  classical
  let w := frame y ++ rest
  let M₀ : MultiTapePTM 0 Bool Bool := ofDeterministic unframePrefixTM
  let src := MultiTapePTM.Composition.source M₀ kS
  let cont := MultiTapePTM.Composition.continuation M 0 true
  let t₁ := 2 * y.length + 1
  let f₁ (t : ℕ) : Config (kS + 0 + 2) Bool Bool Empty w :=
    MultiTapeMachine.Composition.buffer kS
      { M₀.initialConfig w with tapes := unframePrefixTM.runFrom (M₀.initialConfig w).tapes t }
  have hspec1 := unframePrefixTM_spec y rest
  have hf₁_det (t : ℕ) : ProbComp.eval (src.runClosedConfigFrom t (src.initialConfig w)) =
      PMF.pure (f₁ t) := by
    rw [MultiTapePTM.Composition.runClosedConfigFrom_source, ProbComp.eval_map,
      eval_runClosedConfigFrom_ofDeterministic, PMF.pure_map]
  have hf₁_0 : f₁ 0 = src.initialConfig w := by
    have h := hf₁_det 0
    unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom at h
    rw [MultiTapeMachine.runConfigFrom_zero, ProbComp.eval_pure] at h
    have h0 := congrArg (· (f₁ 0)) h
    simpa [PMF.pure_apply, eq_comm] using h0
  have hphase1 := eval_det_seq_runClosedConfigFrom src cont (src.initialConfig w) t₁ f₁ hf₁_0
    (fun t _ => hf₁_det t) hspec1.1 hspec1.2.2
  let cfg₀ : Config 0 Bool Bool Empty w :=
    { M₀.initialConfig w with tapes := unframePrefixTM.runFrom (M₀.initialConfig w).tapes t₁ }
  have hcfg₀_out : cfg₀.tapes.output = y := hspec1.2.1
  let prep := MultiTapeTM.prepareInput (kS + 0) true
  let initPrep : Config (kS + 0 + 2) Bool (MarkWorkState ⊕ RewindWorkState) Empty w :=
    Sequential.start (ofDeterministic prep) (MultiTapeMachine.Composition.buffer kS cfg₀)
  have hprep_done :
      prep.runFrom initPrep.tapes (y.length + 4) =
        (MultiTapeMachine.Composition.ready true kS cfg₀).tapes := by
    have h := MultiTapeMachine.Composition.runFrom_prepare true kS cfg₀
    rwa [hcfg₀_out] at h
  have hEx : ∃ t, (prep.runFrom initPrep.tapes t).state = none :=
    ⟨y.length + 4, by rw [hprep_done]; rfl⟩
  let t₂ : ℕ := Nat.find hEx
  have ht₂_le : t₂ ≤ y.length + 4 := Nat.find_min' hEx (by rw [hprep_done]; rfl)
  have ht₂_halt : (prep.runFrom initPrep.tapes t₂).state = none := Nat.find_spec hEx
  have ht₂_before : ∀ t < t₂, (prep.runFrom initPrep.tapes t).state ≠ none :=
    fun t ht => Nat.find_min hEx ht
  have ht₂_eq : prep.runFrom initPrep.tapes t₂ =
      (MultiTapeMachine.Composition.ready true kS cfg₀).tapes := by
    rw [← hprep_done]
    exact (prep.runFrom_eq_of_halt initPrep.tapes ht₂_le ht₂_halt).symm
  let f₂ (t : ℕ) : Config (kS + 0 + 2) Bool (MarkWorkState ⊕ RewindWorkState) Empty w :=
    { initPrep with tapes := prep.runFrom initPrep.tapes t }
  have hphase2 := eval_det_seq_runClosedConfigFrom (ofDeterministic prep)
    (MultiTapePTM.Composition.consumer M 0) initPrep t₂ f₂
    (by simp [f₂, MultiTapeTM.runFrom])
    (fun t _ => eval_runClosedConfigFrom_ofDeterministic prep t initPrep)
    ht₂_halt ht₂_before
  have hf₂_eq : f₂ t₂ = MultiTapeMachine.Composition.ready true kS cfg₀ := by
    rw [Config.eq_iff_tapes_eq]; exact ht₂_eq
  have hmain (t' : ℕ) :
      ProbComp.eval ((M.comp (ofDeterministic unframePrefixTM) true).runClosedConfigFrom
        (t₁ + t₂ + t')
        ((M.comp (ofDeterministic unframePrefixTM) true).initialConfig w)) =
        (ProbComp.eval (M.runClosedConfigFrom t'
          (M.initialConfig cfg₀.tapes.output))).map
          (MultiTapeMachine.Composition.finalConfig true cfg₀) := by
    have h1 := hphase1.2 (t₂ + t')
    have h2 := hphase2.2 t'
    change ProbComp.eval ((M.comp (ofDeterministic unframePrefixTM) true).runClosedConfigFrom
      (t₁ + (t₂ + t'))
      ((M.comp (ofDeterministic unframePrefixTM) true).initialConfig w)) = _ at h1
    change ProbComp.eval (cont.runClosedConfigFrom (t₂ + t')
      (Sequential.start cont (f₁ t₁))) = _ at h2
    rw [show t₁ + t₂ + t' = t₁ + (t₂ + t') by omega, h1, h2, hf₂_eq,
      MultiTapeMachine.Composition.start_ready,
      MultiTapePTM.Composition.runClosedConfigFrom_consumer, ProbComp.eval_map, PMF.map_comp,
      PMF.map_comp]
    rfl
  have hcast_all : ∃ emb : Config kS Bool StateS Empty y →
      Config (kS + 0 + 2) Bool (Bool ⊕ ((MarkWorkState ⊕ RewindWorkState) ⊕ StateS)) Empty w,
      (∀ c, (emb c).tapes.state = none ↔ c.tapes.state = none) ∧
      (∀ c, (emb c).tapes.output = c.tapes.output) ∧
      ∀ t' : ℕ,
        (ProbComp.eval (M.runClosedConfigFrom t' (M.initialConfig cfg₀.tapes.output))).map
            (MultiTapeMachine.Composition.finalConfig true cfg₀) =
          (ProbComp.eval (M.runClosedConfigFrom t' (M.initialConfig y))).map emb := by
    generalize hy_eq : y = y' at hcfg₀_out ⊢
    subst hcfg₀_out
    refine ⟨MultiTapeMachine.Composition.finalConfig true cfg₀, ?_, fun _ => rfl, fun _ => rfl⟩
    intro c
    change ((c.tapes.state.map Sum.inr).map Sum.inr = none) ↔ c.tapes.state = none
    cases c.tapes.state <;> simp
  obtain ⟨emb, hemb_st, hemb_out, hemb_eq⟩ := hcast_all
  refine ⟨t₁ + t₂, emb, by omega, hemb_st, hemb_out, ?_, fun t' => (hmain t').trans (hemb_eq t')⟩
  intro t ht c hc
  by_cases hlt : t < t₁
  · have h1 := hphase1.1 t (by omega)
    change c ∈ (ProbComp.eval ((src.seq cont).runClosedConfigFrom t
      (Sequential.left cont (src.initialConfig w)))).support at hc
    rw [h1, PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    simp [Sequential.left, Cfg.mapState]
  · have hu : t = t₁ + (t - t₁) := by omega
    rw [hu] at hc
    have h1 := hphase1.2 (t - t₁)
    change c ∈ (ProbComp.eval ((src.seq cont).runClosedConfigFrom (t₁ + (t - t₁))
      (Sequential.left cont (src.initialConfig w)))).support at hc
    have h2 := hphase2.1 (t - t₁) (by omega)
    change ProbComp.eval (cont.runClosedConfigFrom (t - t₁)
      (Sequential.start cont (f₁ t₁))) = _ at h2
    rw [h1, h2, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    simp [Sequential.right, Sequential.left, Cfg.mapState]

private theorem hitProb_pure_some {σ : Type} {round : σ → ProbComp (Option σ)} {s s' : σ}
    (h : round s = pure (some s')) (r : ℕ) :
    hitProb round (r + 1) s = hitProb round r s' := by
  rw [hitProb_succ, h, ProbComp.eval_pure]
  simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, zero_add]
  rw [tsum_eq_single s']
  · simp
  · intro t ht; simp [ht]

/-! ### Main consequence: `LiteralStrongSim → BPP ⊆ P` -/

/-- The literal statement of Lemma 3.3 equation `(1)` (`hirsch.tex:517`), omitting the factors
`|x| · d` inside `p(...)`, implies `BPP ⊆ P`. -/
theorem literal_strongsim_implies_BPP_subset_P (hLit : LiteralStrongSim) :
    Cslib.Complexity.BPP encBits ⊆ Cslib.Complexity.P encBits := by
  classical
  intro A hA
  obtain ⟨pV, V, hV_poly, hV_dec⟩ := (Cslib.Complexity.mem_BPP).mp hA
  -- Step 1: Build `P` with `L = { true :: x | x ∈ A }` and `D_n` uniform on `{0, 1}^n \ L`.
  let L : Set (List Bool) := {y | ∃ x ∈ A, y = true :: x}
  let B (n : ℕ) : Finset (List Bool) :=
    ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).filter (fun y => y ∉ L)
  have hB_mem (n : ℕ) (y : List Bool) : y ∈ B n ↔ y.length = n ∧ y ∉ L := by
    simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, rfl⟩, hnot⟩
      exact ⟨by simp, hnot⟩
    · rintro ⟨hlen, hnot⟩
      refine ⟨⟨fun i => y[i.val]'(by omega), ?_⟩, hnot⟩
      exact List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
  have hB_nonempty (n : ℕ) : (B n).Nonempty := by
    cases n with
    | zero =>
      refine ⟨[], (hB_mem 0 []).mpr ⟨rfl, ?_⟩⟩
      rintro ⟨x, _, hx⟩
      simp at hx
    | succ k =>
      refine ⟨false :: List.replicate k false,
        (hB_mem (k + 1) _).mpr ⟨by simp, ?_⟩⟩
      rintro ⟨x, _, hx⟩
      simp at hx
  have hB_card_le (n : ℕ) : (B n).card ≤ 2 ^ n := by
    calc (B n).card ≤ ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).card :=
          Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by simp
  let P : DistProvingProblem :=
    { ens :=
        { dist := fun n => PMF.uniformOfFinset (B n) (hB_nonempty n)
          length_eq := fun n x hx => by
            rw [PMF.mem_support_uniformOfFinset_iff] at hx
            exact ((hB_mem n x).mp hx).1 }
      lang := L
      support_not_mem := fun n x hx => by
        rw [PMF.mem_support_uniformOfFinset_iff] at hx
        exact ((hB_mem n x).mp hx).2 }
  -- Step 2: Build an automatizer `W` whose median time on `true :: x` (`x ∈ A`) is bounded by a
  -- polynomial `R(|x|)` independent of `d`.
  let σW : Type := List Bool ⊕ (List Bool × (ℕ × ℕ))
  let encσW : σW ↪ List Bool :=
    encSum encBits (encPair encBits (encPair encNat encNat))
  let initW (y : List Bool) : σW := Sum.inl y
  let roundW : σW → ProbComp (Option σW)
    | Sum.inl y =>
      if (y[0]?).getD false then do
        let rs ← OracleComp.replicate 5 (BitString.sampleList (pV.eval y.tail.length))
        pure (if 3 ≤ rs.countP (fun r => V (y.tail, r)) then
          none
        else
          some (Sum.inr (y.tail, (0, 0))))
      else
        pure (some (Sum.inl y))
    | Sum.inr (x, (idx, acc)) =>
      let width := pV.eval x.length
      let r := BitString.binaryWord width idx
      let acc' := acc + (V (x, r)).toNat
      let idx' := idx + 1
      pure (if idx' < 2 ^ width then
        some (Sum.inr (x, (idx', acc')))
      else if 2 * 2 ^ width ≤ 3 * acc' then
        none
      else
        some (Sum.inl []))
  have hinitW_poly : ComputableInPolyTime initW encBits encσW :=
    ComputableInPolyTime.sumInl _ _
  have hroundW_ppt : IsPPTOn encσW (encOption encσW) roundW := by
    have hcond_inl : ComputableInPolyTime (fun y : List Bool => (y[0]?).getD false)
        encBits encBool :=
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.bitsGetElem? ComputableInPolyTime.id' (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const false)
    have htail : ComputableInPolyTime List.tail encBits encBits := ComputableInPolyTime.bitsTail
    have hlen_tail : ComputableInPolyTime (fun y : List Bool => pV.eval y.tail.length)
        encBits encUnary :=
      (ComputableInPolyTime.unary_eval pV).comp (ComputableInPolyTime.length_bits_comp htail)
    have hsamp5 : IsPPTOn encBits (encList encBits)
        (fun y => OracleComp.replicate 5 (BitString.sampleList (pV.eval y.tail.length))) :=
      hlen_tail.sampleList.replicate (ComputableInPolyTime.const 5)
    have hcnt : ComputableInPolyTime (fun p : List Bool × List (List Bool) =>
        decide (3 ≤ p.2.countP (fun r => V (p.1.tail, r))))
        (encPair encBits (encList encBits)) encBool :=
      ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
        (ComputableInPolyTime.countPWithInput (ComputableInPolyTime.snd _ _)
          (hV_poly.comp ((htail.comp ((ComputableInPolyTime.fst encBits (encList encBits)).comp
            (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))))
    have hbranch_yes : IsPPTOn encBits (encOption encσW) (fun y => do
        let rs ← OracleComp.replicate 5 (BitString.sampleList (pV.eval y.tail.length))
        pure (if 3 ≤ rs.countP (fun r => V (y.tail, r)) then none
          else some (Sum.inr (y.tail, (0, 0))))) := by
      have hpost : ComputableInPolyTime (fun p : List Bool × List (List Bool) =>
          if 3 ≤ p.2.countP (fun r => V (p.1.tail, r)) then (none : Option σW)
          else some (Sum.inr (p.1.tail, (0, 0))))
          (encPair encBits (encList encBits)) (encOption encσW) := by
        convert ComputableInPolyTime.ite' hcnt (ComputableInPolyTime.const none)
          ((ComputableInPolyTime.optionSome encσW).comp ((ComputableInPolyTime.sumInr _ _).comp
            ((htail.comp (ComputableInPolyTime.fst _ _)).prod
              (ComputableInPolyTime.const (0, 0))))) using 1
        funext p; simp
      exact hsamp5.bind_with hpost.isPPTOn
    have hleft : IsPPTOn encBits (encOption encσW) (fun y => roundW (Sum.inl y)) :=
      IsPPTOn.cond hcond_inl hbranch_yes
        (((ComputableInPolyTime.optionSome encσW).comp
          (ComputableInPolyTime.sumInl _ _)).isPPTOn)
    have hright : IsPPTOn (encPair encBits (encPair encNat encNat)) (encOption encσW)
        (fun st => roundW (Sum.inr st)) := by
      let encR := encPair encBits (encPair encNat encNat)
      have hx := ComputableInPolyTime.fst encBits (encPair encNat encNat)
      have hidx := (ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd encBits (encPair encNat encNat))
      have hacc := (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd encBits (encPair encNat encNat))
      have hwidth := (ComputableInPolyTime.unary_eval pV).comp
        (ComputableInPolyTime.length_bits_comp hx)
      have hbits := ComputableInPolyTime.natBits.comp hidx
      have hr : ComputableInPolyTime
          (fun st : List Bool × (ℕ × ℕ) => BitString.binaryWord (pV.eval st.1.length) st.2.1)
          encR encBits := by
        unfold BitString.binaryWord
        exact ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.bitsReplicate false).comp
            (ComputableInPolyTime.unary_sub' hwidth
              (ComputableInPolyTime.length_bits_comp hbits)))
          (ComputableInPolyTime.bitsReverse.comp hbits)
      have hacc' := ComputableInPolyTime.binary_add' hacc
        ((ComputableInPolyTime.of_finite Bool.toNat).comp (hV_poly.comp (hx.prod hr)))
      have hidx' := ComputableInPolyTime.binary_add' hidx (ComputableInPolyTime.const 1)
      have hpow := ComputableInPolyTime.binary_two_pow.comp hwidth
      have hlt := ComputableInPolyTime.binary_lt' hidx' hpow
      have hmaj := ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hpow)
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hacc')
      have hdet : ComputableInPolyTime (fun st : List Bool × (ℕ × ℕ) =>
          let width := pV.eval st.1.length
          let acc' := st.2.2 + (V (st.1, BitString.binaryWord width st.2.1)).toNat
          if st.2.1 + 1 < 2 ^ width then some (Sum.inr (st.1, (st.2.1 + 1, acc')))
          else if 2 * 2 ^ width ≤ 3 * acc' then (none : Option σW) else some (Sum.inl []))
          encR (encOption encσW) := by
        convert ComputableInPolyTime.ite' hlt
          ((ComputableInPolyTime.optionSome encσW).comp
            ((ComputableInPolyTime.sumInr _ _).comp (hx.prod (hidx'.prod hacc'))))
          (ComputableInPolyTime.ite' hmaj (ComputableInPolyTime.const none)
            (ComputableInPolyTime.const (some (Sum.inl [])))) using 1
        funext st; simp
      exact hdet.isPPTOn
    have hsum : IsPPTOn encσW (encOption encσW) (Sum.elim (fun y => roundW (Sum.inl y))
        (fun st => roundW (Sum.inr st))) := by
      have hisL : ComputableInPolyTime (fun s : σW => s.isLeft) encσW encBool := by
        convert ComputableInPolyTime.sumElim (encA := encBits)
          (encB := encPair encBits (encPair encNat encNat)) (encC := encBool)
          (ComputableInPolyTime.const true) (ComputableInPolyTime.const false) using 1
        funext s; cases s <;> rfl
      have hgetL := ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.sumGetLeft? (ComputableInPolyTime.id' (encIn := encσW)))
        (ComputableInPolyTime.const [])
      have hgetR := ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.sumGetRight? (ComputableInPolyTime.id' (encIn := encσW)))
        (ComputableInPolyTime.const ([], (0, 0)))
      convert IsPPTOn.cond hisL (hleft.preprocess hgetL) (hright.preprocess hgetR) using 1
      funext s; cases s <;> rfl
    convert hsum using 1
    funext s; cases s <;> rfl
  -- Invariant and polynomial state-length bound for `roundW`.
  let InvW (y : List Bool) (_r : ℕ) : σW → Prop
    | Sum.inl z => z = y ∨ z = []
    | Sum.inr (x, (idx, acc)) =>
      x = y.tail ∧ idx < 2 ^ pV.eval x.length ∧ acc ≤ idx
  let polyLenW : Polynomial ℕ := Polynomial.C 4 * (pV + Polynomial.X + Polynomial.C 4)
  have hW_inner := exists_semidecision_machine initW roundW hinitW_poly hroundW_ppt InvW
    (fun y => Or.inl rfl)
    (fun y _r s hs s' hs' => by
      cases s with
      | inl z =>
        simp only [roundW] at hs'
        by_cases hc : (z[0]?).getD false = true
        · rw [ite_eq_left hc, ProbComp.eval_bind] at hs'
          obtain ⟨rs, _, hrs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs'
          rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hrs
          by_cases h3 : 3 ≤ rs.countP (fun r => V (z.tail, r))
          · simp [h3] at hrs
          · simp only [h3, ↓reduceIte, Option.some.injEq] at hrs
            subst hrs
            have hz : z = y := by
              rcases hs with rfl | rfl
              · rfl
              · simp at hc
            subst hz; exact ⟨rfl, Nat.two_pow_pos _, le_rfl⟩
        · rw [ite_eq_right hc, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs'
          obtain rfl := Option.some.inj hs'.symm; exact hs
      | inr st =>
        rcases st with ⟨x, idx, acc⟩
        simp only [roundW, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs'
        by_cases hlt : idx + 1 < 2 ^ pV.eval x.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hs'
          subst hs'
          have : (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat ≤ 1 := by
            cases V (x, BitString.binaryWord (pV.eval x.length) idx) <;> simp
          exact ⟨hs.1, hlt, by omega⟩
        · simp only [hlt, ↓reduceIte] at hs'
          by_cases hm : 2 * 2 ^ pV.eval x.length ≤
              3 * (acc + (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat)
          · simp [hm] at hs'
          · simp only [hm, ↓reduceIte, Option.some.injEq] at hs'
            subst hs'; exact Or.inr rfl)
    (fun y _ => polyLenW.eval y.length)
    (fun _ _ _ _ => le_rfl)
    ⟨polyLenW, fun y r => polynomial_nat_eval_mono polyLenW (by simp)⟩
    (fun y _r s hs => by
      have hpe : pV.eval y.tail.length ≤ pV.eval y.length :=
        polynomial_nat_eval_mono pV (by simp)
      cases s with
      | inl z =>
        have hzl : z.length ≤ y.length := by rcases hs with rfl | rfl <;> simp
        dsimp only [encσW]
        rw [length_encSum]
        simp only [Sum.elim_inl, encBits_apply, polyLenW, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      | inr st =>
        rcases st with ⟨x, idx, acc⟩
        rcases hs with ⟨rfl, hidx_lt, hacc_le⟩
        have hidx_len : (encNat idx).length ≤ pV.eval y.tail.length := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.2 hidx_lt
        have hacc_len : (encNat acc).length ≤ pV.eval y.tail.length := by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le.2 (lt_of_le_of_lt hacc_le hidx_lt)
        have hxl : y.tail.length ≤ y.length := by simp
        dsimp only [encσW]
        rw [length_encSum]
        simp only [Sum.elim_inr, length_encPair, encBits_apply, polyLenW, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        omega)
  obtain ⟨kI, StateI, hFinI, MI, TpolyI, hdivI, hlowI, hupI⟩ := hW_inner
  let W : RandTM :=
    ⟨kI + 0 + 2,
      Bool ⊕ ((MarkWorkState ⊕ RewindWorkState) ⊕ StateI),
      MI.comp (ofDeterministic unframePrefixTM) true⟩
  -- Exact round-1 and exhaustive-phase probabilities of `roundW`.
  have hsum_exhaust (x : List Bool) :
      ∀ (m idx acc : ℕ), idx + (m + 1) = 2 ^ pV.eval x.length →
        hitProb roundW (m + 1) (Sum.inr (x, (idx, acc))) =
          if 2 * 2 ^ pV.eval x.length ≤
            3 * (acc + ∑ j ∈ Finset.range (m + 1),
              (V (x, BitString.binaryWord (pV.eval x.length) (idx + j))).toNat)
          then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro idx acc hm
      have hlt : ¬ (idx + 1 < 2 ^ pV.eval x.length) := by omega
      have hsum1 : ∑ j ∈ Finset.range 1,
          (V (x, BitString.binaryWord (pV.eval x.length) (idx + j))).toNat =
          (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat := by simp
      rw [hsum1]
      by_cases hmaj : 2 * 2 ^ pV.eval x.length ≤
          3 * (acc + (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat)
      · have hstep : roundW (Sum.inr (x, (idx, acc))) = pure none := by
          simp [roundW, hlt, hmaj]
        rw [hitProb_succ, hstep, ProbComp.eval_pure, ite_eq_left hmaj]; simp
      · have hstep : roundW (Sum.inr (x, (idx, acc))) = pure (some (Sum.inl [])) := by
          simp [roundW, hlt, hmaj]
        rw [hitProb_pure_some hstep 0, hitProb_zero, ite_eq_right hmaj]
    | succ m ih =>
      intro idx acc hm
      have hlt : idx + 1 < 2 ^ pV.eval x.length := by omega
      have hstep : roundW (Sum.inr (x, (idx, acc))) =
          pure (some (Sum.inr (x, (idx + 1,
            acc + (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat)))) := by
        simp [roundW, hlt]
      rw [hitProb_pure_some hstep (m + 1), ih (idx + 1) _ (by omega)]
      have hshift :
          acc + (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat +
            ∑ j ∈ Finset.range (m + 1),
              (V (x, BitString.binaryWord (pV.eval x.length) (idx + 1 + j))).toNat =
          acc + ∑ j ∈ Finset.range (m + 1 + 1),
            (V (x, BitString.binaryWord (pV.eval x.length) (idx + j))).toNat := by
        conv_rhs => rw [Finset.sum_range_succ']
        rw [add_comm (∑ k ∈ Finset.range (m + 1), _), ← add_assoc]
        simp only [add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by
          rw [show idx + 1 + j = idx + (j + 1) by omega]
      rw [hshift]
  have hnot_true_zero (r : ℕ) (z : List Bool) (hz : (z[0]?).getD false = false) :
      hitProb roundW r (Sum.inl z) = 0 := by
    induction r with
    | zero => exact hitProb_zero _ _
    | succ r ih =>
      have hstep : roundW (Sum.inl z) = pure (some (Sum.inl z)) := by simp [roundW, hz]
      rw [hitProb_pure_some hstep r, ih]
  have hsum_eq_acceptCount (x : List Bool) :
      ∑ j ∈ Finset.range (2 ^ pV.eval x.length),
        (V (x, BitString.binaryWord (pV.eval x.length) j)).toNat =
      Cslib.Complexity.acceptCount V x (pV.eval x.length) := by
    let width := pV.eval x.length
    let e : Fin (2 ^ width) ≃ (Fin width → Bool) :=
      { toFun := fun i j =>
          (BitString.binaryWord width i.val)[j.val]'(by
            rw [BitString.length_binaryWord i.isLt]; exact j.isLt)
        invFun := fun v =>
          ⟨BitString.binaryValue (List.ofFn v), by
            simpa using BitString.binaryValue_lt_two_pow (List.ofFn v)⟩
        left_inv := fun i => by
          ext
          have hof : List.ofFn (fun j : Fin width =>
              (BitString.binaryWord width i.val)[j.val]'(by
                rw [BitString.length_binaryWord i.isLt]; exact j.isLt)) =
              BitString.binaryWord width i.val :=
            List.ext_getElem (by simp [BitString.length_binaryWord i.isLt]) fun j _ _ => by simp
          simp [hof]
        right_inv := fun v => by
          ext j
          have hlt : BitString.binaryValue (List.ofFn v) < 2 ^ width := by
            simpa using BitString.binaryValue_lt_two_pow (List.ofFn v)
          have heq : BitString.binaryWord width (BitString.binaryValue (List.ofFn v)) =
              List.ofFn v :=
            BitString.binaryValue_injective_of_length_eq
              (by rw [BitString.length_binaryWord hlt, List.length_ofFn])
              (by simp)
          simp [heq] }
    rw [← Fin.sum_univ_eq_sum_range (f := fun j => (V (x, BitString.binaryWord width j)).toNat)]
    have hpt (i : Fin (2 ^ width)) :
        BitString.binaryWord width i.val = List.ofFn (e i) := by
      refine List.ext_getElem (by simp [BitString.length_binaryWord i.isLt]) fun j _ _ => ?_
      simp [e]
    simp_rw [hpt]
    rw [e.sum_comp (fun v : Fin width → Bool => (V (x, List.ofFn v)).toNat)]
    simp only [Cslib.Complexity.acceptCount]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => by cases V (x, List.ofFn v) <;> simp
  have hround1_q (x : List Bool) :
      let q : PMF Bool := (BitString.uniformList (pV.eval x.length)).map fun r => V (x, r)
      (q true).toReal =
        (Cslib.Complexity.acceptCount V x (pV.eval x.length) : ℝ) /
          (2 ^ pV.eval x.length : ℝ) ∧
      ProbComp.eval (roundW (Sum.inl (true :: x))) none =
        (PMF.pi fun _ : Fin 5 => q).toOuterMeasure
          {v | 3 ≤ ∑ i : Fin 5, (v i).toNat} := by
    intro q
    constructor
    · have hsing : q true = q.toOuterMeasure {true} := by simp
      rw [hsing]
      dsimp only [q, BitString.uniformList]
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_apply_fintype]
      have hcard :
          (∑ u : Fin (pV.eval x.length) → Bool,
            ((fun u : Fin (pV.eval x.length) → Bool => V (x, List.ofFn u)) ⁻¹' {true}).indicator
              ⇑(PMF.uniformOfFintype (Fin (pV.eval x.length) → Bool)) u) =
          ((Cslib.Complexity.acceptCount V x (pV.eval x.length) : ℕ) : ℝ≥0∞) *
            ((2 ^ pV.eval x.length : ℕ) : ℝ≥0∞)⁻¹ := by
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
          PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
      change (∑ u : Fin (pV.eval x.length) → Bool,
        ((fun u : Fin (pV.eval x.length) → Bool => V (x, List.ofFn u)) ⁻¹' {true}).indicator
          ⇑(PMF.uniformOfFintype (Fin (pV.eval x.length) → Bool)) u).toReal = _
      rw [hcard, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
    · have hround_eq : roundW (Sum.inl (true :: x)) =
          (do
            let rs ← OracleComp.replicate 5 (BitString.sampleList (pV.eval x.length))
            pure (if 3 ≤ rs.countP (fun r => V (x, r)) then (none : Option σW)
              else some (Sum.inr (x, (0, 0))))) := rfl
      rw [hround_eq, ProbComp.eval_bind, PMF.bind_apply]
      have hterm (rs : List (List Bool)) :
          ProbComp.eval
            (pure (if 3 ≤ rs.countP (fun r => V (x, r)) then (none : Option σW)
             else some (Sum.inr (x, (0, 0))))) none =
          if 3 ≤ rs.countP (fun r => V (x, r)) then 1 else 0 := by
        rw [ProbComp.eval_pure]
        by_cases h : 3 ≤ rs.countP (fun r => V (x, r))
        · rw [ite_eq_left h, ite_eq_left h]; simp
        · rw [ite_eq_right h, ite_eq_right h]; simp
      simp_rw [hterm]
      have hmeas :
          (∑' rs : List (List Bool),
            (ProbComp.eval (OracleComp.replicate 5 (BitString.sampleList (pV.eval x.length)))) rs *
              if 3 ≤ rs.countP (fun r => V (x, r)) then (1 : ℝ≥0∞) else 0) =
          (ProbComp.eval (OracleComp.replicate 5 (BitString.sampleList
              (pV.eval x.length)))).toOuterMeasure {rs | 3 ≤ rs.countP (fun r => V (x, r))} := by
        rw [PMF.toOuterMeasure_apply]
        exact tsum_congr fun rs => by
          by_cases h : 3 ≤ rs.countP (fun r => V (x, r)) <;> simp [h]
      rw [hmeas]
      have hpre : {rs : List (List Bool) | 3 ≤ rs.countP (fun r => V (x, r))} =
          (List.map fun r => V (x, r)) ⁻¹' {bs : List Bool | 3 ≤ bs.countP id} := by
        ext rs
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.countP_map, Function.comp_def, id_eq]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, ← ProbComp.eval_map, ← OracleComp.replicate_map,
        ProbComp.eval_replicate, PMF.toOuterMeasure_map_apply,
        show ProbComp.eval ((fun r => V (x, r)) <$> BitString.sampleList (pV.eval x.length)) = q by
          rw [ProbComp.eval_map, BitString.eval_sampleList]]
      congr 1; ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hcnt_gen : ∀ l : List Bool, l.countP id = (l.map fun b => b.toNat).sum := by
        intro l; induction l with | nil => rfl | cons a l ih => cases a <;> simp [ih, Nat.add_comm]
      rw [show (List.ofFn u).countP id = ∑ i : Fin 5, (u i).toNat by
        rw [hcnt_gen, List.map_ofFn, List.sum_ofFn]; rfl]
  -- Prove `IsAutomatizer P W` and the `d`-independent median-time bound on `x ∈ A`.
  have hW_aut : IsAutomatizer P W := by
    rw [isAutomatizer_iff, isCorrectAutomatizer_iff]
    refine ⟨by norm_num, fun _ _ _ => by norm_num, ?_, ?_, ?_⟩
    · rw [divergesOrAccepts_iff]
      intro y d _ t final hmem hhalt
      obtain ⟨tPre, emb, _, hemb_st, hemb_out, hlt_ne, hge_eq⟩ :=
        comp_unframePrefix_spec MI y (encUnary d)
      change final ∈ (ProbComp.eval ((MI.comp (ofDeterministic unframePrefixTM)
        true).runClosedConfigFrom t ((MI.comp (ofDeterministic unframePrefixTM)
        true).initialConfig (frame y ++ encUnary d)))).support at hmem
      by_cases ht : t < tPre
      · exact (hlt_ne t ht final hmem hhalt).elim
      · have hsplit : t = tPre + (t - tPre) := by omega
        rw [hsplit, hge_eq (t - tPre)] at hmem
        obtain ⟨cI, hcI, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
        rw [hemb_out]; exact hdivI y (t - tPre) cI hcI ((hemb_st cI).mp hhalt)
    · intro y hy d _
      rcases hy with ⟨x, hxA, rfl⟩
      obtain ⟨tPre, emb, _, hemb_st, hemb_out, _, hge_eq⟩ :=
        comp_unframePrefix_spec MI (true :: x) (encUnary d)
      have hacc_b := Cslib.Complexity.boundedErrorAt_true_iff.mp ((hV_dec x).1 hxA)
      have hpos_pow : 0 < 2 ^ pV.eval x.length := Nat.two_pow_pos _
      have hhit_all : hitProb roundW (1 + 2 ^ pV.eval x.length) (Sum.inl (true :: x)) = 1 := by
        rw [show 1 + 2 ^ pV.eval x.length = (2 ^ pV.eval x.length) + 1 by omega, hitProb_succ]
        have hstep_ex : hitProb roundW (2 ^ pV.eval x.length) (Sum.inr (x, (0, 0))) = 1 := by
          have hm_eq : 2 ^ pV.eval x.length = (2 ^ pV.eval x.length - 1) + 1 := by omega
          rw [hm_eq, hsum_exhaust x (2 ^ pV.eval x.length - 1) 0 0 (by omega), ← hm_eq]
          simp only [zero_add, hsum_eq_acceptCount]
          exact ite_eq_left hacc_b
        have hsupp (s : σW) (hs : ProbComp.eval (roundW (Sum.inl (true :: x))) (some s) ≠ 0) :
            s = Sum.inr (x, (0, 0)) := by
          have hmem : some s ∈ (ProbComp.eval (roundW (Sum.inl (true :: x)))).support := hs
          simp only [roundW, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, List.tail_cons,
            ProbComp.eval_bind] at hmem
          obtain ⟨rs, _, hrs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
          rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hrs
          by_cases h3 : 3 ≤ rs.countP (fun r => V (x, r))
          · simp [h3] at hrs
          · simp only [h3, ↓reduceIte, Option.some.injEq] at hrs; exact hrs
        have hsum_s : (∑' s : σW,
              ProbComp.eval (roundW (Sum.inl (true :: x))) (some s) *
                hitProb roundW (2 ^ pV.eval x.length) s) =
            ∑' s : σW, ProbComp.eval (roundW (Sum.inl (true :: x))) (some s) := by
          refine tsum_congr fun s => ?_
          by_cases hs : ProbComp.eval (roundW (Sum.inl (true :: x))) (some s) = 0
          · simp [hs]
          · rw [hsupp s hs, hstep_ex, mul_one]
        rw [hsum_s]
        have hts := (ProbComp.eval (roundW (Sum.inl (true :: x)))).tsum_coe
        rwa [tsum_option_eq] at hts
      have hacc_le : acceptProbLe W (true :: x) d
          (tPre + TpolyI.eval ((true :: x).length + (1 + 2 ^ pV.eval x.length))) = 1 := by
        refine le_antisymm (acceptProbLe_le_one _ _ _ _) ?_
        have h1 : hitProb roundW (1 + 2 ^ pV.eval x.length) (initW (true :: x)) ≤
            (ProbComp.eval (MI.runClosedConfigFrom
              (TpolyI.eval ((true :: x).length + (1 + 2 ^ pV.eval x.length)))
              (MI.initialConfig (true :: x)))).toOuterMeasure
                {c | c.tapes.state = none ∧ c.tapes.output = [true]} :=
          hlowI (true :: x) (1 + 2 ^ pV.eval x.length)
        rw [hhit_all] at h1
        refine h1.trans ?_
        rw [acceptProbLe_eq]
        have haut : autInput (true :: x, d) = frame (true :: x) ++ encUnary d := rfl
        rw [haut, hge_eq, PMF.toOuterMeasure_map_apply]
        refine MeasureTheory.measure_mono fun c hc => ⟨(hemb_st c).mpr hc.1, by rw [hemb_out, hc.2]⟩
      exact le_antisymm (acceptProb_le_one W (true :: x) d)
        (hacc_le ▸ acceptProbLe_le_acceptProb W (true :: x) d _)
    · intro n d hd
      have hempty : ({r | (1 / 4 : ℝ) < (acceptProb W r d).toReal} ∩
          (P.ens.dist n).support) = ∅ := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hr_gt, hr_sup⟩
        have hr_notL : r ∉ L := P.support_not_mem n r hr_sup
        obtain ⟨tPre, emb, _, hemb_st, _, hlt_ne, hge_eq⟩ :=
          comp_unframePrefix_spec MI r (encUnary d)
        have hW_le_sup : acceptProb W r d ≤ hitProbSup roundW (initW r) := by
          rw [acceptProb_eq_iSup]
          refine iSup_le fun t => ?_
          refine (acceptProbLe_le_stopProbLe W r d t).trans ?_
          rw [stopProbLe_eq]
          have haut : autInput (r, d) = frame r ++ encUnary d := rfl
          rw [haut]
          by_cases ht : t < tPre
          · have hz : (ProbComp.eval (W.machine.runClosedConfigFrom t
                (W.machine.initialConfig (frame r ++ encUnary d)))).toOuterMeasure
                {c | c.tapes.state = none} = 0 := by
              rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
              intro c
              by_cases hsup : c ∈ (ProbComp.eval (W.machine.runClosedConfigFrom t
                  (W.machine.initialConfig (frame r ++ encUnary d)))).support
              · exact Set.indicator_of_notMem (hlt_ne t ht c hsup) _
              · rw [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hsup, ite_self]
            rw [hz]; exact zero_le
          · have hsplit : t = tPre + (t - tPre) := by omega
            rw [hsplit, hge_eq (t - tPre), PMF.toOuterMeasure_map_apply]
            have hpre_eq : emb ⁻¹' {c | c.tapes.state = none} = {c | c.tapes.state = none} := by
              ext c
              exact hemb_st c
            rw [hpre_eq]
            exact hupI r (t - tPre)
        have hsup_lt : (hitProbSup roundW (initW r)).toReal < 1 / 4 := by
          cases r with
          | nil =>
            have h0 : hitProbSup roundW (initW []) = 0 := by
              rw [hitProbSup_eq_iSup]
              exact le_antisymm (iSup_le fun m => by rw [hnot_true_zero m [] rfl]) zero_le
            rw [h0, ENNReal.toReal_zero]; norm_num
          | cons b x =>
            cases b with
            | false =>
              have h0 : hitProbSup roundW (initW (false :: x)) = 0 := by
                rw [hitProbSup_eq_iSup]
                exact le_antisymm
                  (iSup_le fun m => by rw [hnot_true_zero m (false :: x) rfl]) zero_le
              rw [h0, ENNReal.toReal_zero]; norm_num
            | true =>
              have hx_notA : x ∉ A := fun hxA => hr_notL ⟨x, hxA, rfl⟩
              have hrej := Cslib.Complexity.boundedErrorAt_false_iff.mp ((hV_dec x).2 hx_notA)
              have hex_zero : ∀ k : ℕ, hitProb roundW k (Sum.inr (x, (0, 0))) = 0 := by
                have hgen : ∀ (k idx acc : ℕ), idx < 2 ^ pV.eval x.length →
                    acc = ∑ j ∈ Finset.range idx,
                      (V (x, BitString.binaryWord (pV.eval x.length) j)).toNat →
                    hitProb roundW k (Sum.inr (x, (idx, acc))) = 0 := by
                  intro k
                  induction k with
                  | zero => intro _ _ _ _; exact hitProb_zero _ _
                  | succ k ih =>
                    intro idx acc hidx_lt hacc_eq
                    by_cases hlt : idx + 1 < 2 ^ pV.eval x.length
                    · have hstep : roundW (Sum.inr (x, (idx, acc))) =
                          pure (some (Sum.inr (x, (idx + 1,
                            acc + (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat)))) :=
                        by simp [roundW, hlt]
                      rw [hitProb_pure_some hstep k]
                      exact ih (idx + 1) _ hlt (by rw [Finset.sum_range_succ, hacc_eq])
                    · have hidx_eq : idx + 1 = 2 ^ pV.eval x.length := by omega
                      have htot : acc +
                          (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat =
                          Cslib.Complexity.acceptCount V x (pV.eval x.length) := by
                        rw [hacc_eq, ← Finset.sum_range_succ, hidx_eq, hsum_eq_acceptCount]
                      have hnotm : ¬ (2 * 2 ^ pV.eval x.length ≤
                          3 * (acc +
                            (V (x, BitString.binaryWord (pV.eval x.length) idx)).toNat)) := by
                        intro hle; rw [htot] at hle
                        simp only [encBits_apply] at hrej
                        have := Nat.two_pow_pos (pV.eval x.length); omega
                      have hstep : roundW (Sum.inr (x, (idx, acc))) =
                          pure (some (Sum.inl [])) := by
                        simp [roundW, hlt, hnotm]
                      rw [hitProb_pure_some hstep k, hnot_true_zero k [] rfl]
                exact fun k => hgen k 0 0 (Nat.two_pow_pos _) (by simp)
              have hhit_le (k : ℕ) :
                  hitProb roundW k (initW (true :: x)) ≤
                    ProbComp.eval (roundW (Sum.inl (true :: x))) none := by
                cases k with
                | zero => rw [hitProb_zero]; exact zero_le
                | succ k =>
                  rw [hitProb_succ]
                  have hz : (∑' s : σW,
                      ProbComp.eval (roundW (Sum.inl (true :: x))) (some s) *
                        hitProb roundW k s) = 0 := by
                    refine tsum_eq_zero_iff.mpr fun s => ?_
                    by_cases hs : ProbComp.eval (roundW (Sum.inl (true :: x))) (some s) = 0
                    · simp [hs]
                    · have hmem : some s ∈
                          (ProbComp.eval (roundW (Sum.inl (true :: x)))).support := hs
                      simp only [roundW, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
                        List.tail_cons, ProbComp.eval_bind] at hmem
                      obtain ⟨rs, _, hrs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
                      rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hrs
                      by_cases h3 : 3 ≤ rs.countP (fun r => V (x, r))
                      · simp [h3] at hrs
                      · simp only [h3, ↓reduceIte, Option.some.injEq] at hrs
                        subst hrs
                        rw [hex_zero k, mul_zero]
                  rw [hz, add_zero]
              have hsup_le : hitProbSup roundW (initW (true :: x)) ≤
                  ProbComp.eval (roundW (Sum.inl (true :: x))) none := by
                rw [hitProbSup_eq_iSup]
                exact iSup_le hhit_le
              obtain ⟨hq_eq, hr1_eq⟩ := hround1_q x
              have hq_le : ((BitString.uniformList (pV.eval x.length)).map
                  (fun r => V (x, r)) true).toReal ≤ 1 / 3 := by
                rw [hq_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
                have hreal : (3 * Cslib.Complexity.acceptCount V x (pV.eval x.length) : ℝ) ≤
                    (2 ^ pV.eval x.length : ℝ) := by exact_mod_cast hrej
                linarith
              have hr1_lt :
                  (ProbComp.eval (roundW (Sum.inl (true :: x))) none).toReal < 1 / 4 := by
                rw [hr1_eq]
                exact maj5_upper_lt hq_le
              exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsup_le).trans_lt hr1_lt
        have hsup_le1 : hitProbSup roundW (initW r) ≤ 1 := by
          rw [hitProbSup_eq_iSup]; exact iSup_le fun k => hitProb_le_one _ _ _
        have hW_real := ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top hsup_le1) hW_le_sup
        linarith
      have hmeas_zero : ((P.ens.dist n).toOuterMeasure
          {r | (1 / 4 : ℝ) < (acceptProb W r d).toReal}).toReal = 0 := by
        have h1 : (P.ens.dist n).toOuterMeasure
              {r | (1 / 4 : ℝ) < (acceptProb W r d).toReal} =
            (P.ens.dist n).toOuterMeasure
              ({r | (1 / 4 : ℝ) < (acceptProb W r d).toReal} ∩ (P.ens.dist n).support) := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun r => ?_
          by_cases hs : r ∈ (P.ens.dist n).support
          · simp [Set.indicator_apply, hs]
          · have hz := (PMF.apply_eq_zero_iff _ _).mpr hs
            simp [Set.indicator_apply, hz]
        rw [h1, hempty]; simp
      rw [hmeas_zero]
      positivity
  -- Step 3: `d`-independent polynomial upper bound `R(|x|)` on `medianTime W (true :: x) d'`.
  let R : Polynomial ℕ :=
    Polynomial.C 3 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 5 +
      TpolyI.comp (Polynomial.X + Polynomial.C 2)
  have hW_med_le (x : List Bool) (hxA : x ∈ A) (d' : ℕ) (_hd' : 0 < d') :
      medianTime W (true :: x) d' ≤ R.eval x.length := by
    obtain ⟨tPre, emb, htPre_le, hemb_st, _, _, hge_eq⟩ :=
      comp_unframePrefix_spec MI (true :: x) (encUnary d')
    obtain ⟨hq_eq, hr1_eq⟩ := hround1_q x
    have hacc_b := Cslib.Complexity.boundedErrorAt_true_iff.mp ((hV_dec x).1 hxA)
    have hq_ge : (2 / 3 : ℝ) ≤ ((BitString.uniformList (pV.eval x.length)).map
        (fun r => V (x, r)) true).toReal := by
      rw [hq_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hreal : (2 * 2 ^ pV.eval x.length : ℝ) ≤
          (3 * Cslib.Complexity.acceptCount V x (pV.eval x.length) : ℝ) := by
        exact_mod_cast hacc_b
      linarith
    have hhit1_ge : (1 / 2 : ℝ) ≤ (hitProb roundW 1 (initW (true :: x))).toReal := by
      have hle : ProbComp.eval (roundW (Sum.inl (true :: x))) none ≤
          hitProb roundW 1 (initW (true :: x)) := by
        rw [hitProb_succ]; exact le_self_add
      have hmaj := maj5_lower_ge hq_ge
      rw [← hr1_eq] at hmaj
      exact hmaj.trans (ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hitProb_le_one _ _ _)) hle)
    have hstop_ge : (1 / 2 : ℝ) ≤
        (stopProbLe W (true :: x) d' (tPre + TpolyI.eval ((true :: x).length + 1))).toReal := by
      have h1 : hitProb roundW 1 (initW (true :: x)) ≤
          stopProbLe W (true :: x) d' (tPre + TpolyI.eval ((true :: x).length + 1)) := by
        refine (hlowI (true :: x) 1).trans ?_
        rw [stopProbLe_eq]
        have haut : autInput (true :: x, d') = frame (true :: x) ++ encUnary d' := rfl
        rw [haut, hge_eq, PMF.toOuterMeasure_map_apply]
        refine MeasureTheory.measure_mono fun c hc => (hemb_st c).mpr hc.1
      exact hhit1_ge.trans (ENNReal.toReal_mono (stopProbLe_ne_top W (true :: x) d' _) h1)
    have hmed := medianTime_le_of_le hstop_ge
    simp only [List.length_cons] at htPre_le hmed
    rw [show x.length + 1 + 1 = x.length + 2 by omega] at hmed
    have hR : R.eval x.length = 3 * (x.length + 1) + 5 + TpolyI.eval (x.length + 2) := by
      simp [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp]
    rw [hR]
    omega
  -- Step 4: Apply `hLit` with `m(n, d) = 64 * d` and extract a deterministic polytime decider.
  have hm_poly : ComputableInPolyTime (fun p : ℕ × ℕ => 64 * p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64)
      (ComputableInPolyTime.snd _ _)
  obtain ⟨S, pS, qS, hS_corr, _, hS_strong⟩ :=
    hLit P W hW_aut (fun _ d => 64 * d) (fun _ d hd => by omega) hm_poly
  rw [isCorrectAutomatizer_iff] at hS_corr
  let Tpoly : Polynomial ℕ := pS.comp R
  let T (n : ℕ) : ℕ := Tpoly.eval n
  let d₀ (n : ℕ) : ℕ := max (2 ^ (n + 1)) (T n + 2)
  have hd₀_pos (n : ℕ) : 0 < d₀ n := lt_of_lt_of_le (Nat.two_pow_pos (n + 1)) (le_max_left _ _)
  have hexp_lt_inv_two (n : ℕ) :
      Real.exp (-(d₀ n : ℝ)) < 1 / (2 : ℝ) ^ (T n) := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hT_lt : T n < d₀ n := lt_of_lt_of_le (by omega) (le_max_right _ _)
    have hpow_lt : (2 : ℝ) ^ (T n) < Real.exp (d₀ n : ℝ) := by
      calc (2 : ℝ) ^ (T n) < (2 : ℝ) ^ (d₀ n) :=
            pow_lt_pow_right₀ (by norm_num) hT_lt
        _ < (Real.exp 1) ^ (d₀ n) :=
            pow_lt_pow_left₀ h2_lt_e (by norm_num) (hd₀_pos n).ne'
        _ = Real.exp (d₀ n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    rw [lt_div_iff₀ (by positivity), Real.exp_neg]
    have hexp_pos : 0 < Real.exp (d₀ n : ℝ) := Real.exp_pos _
    calc (Real.exp (d₀ n : ℝ))⁻¹ * (2 : ℝ) ^ (T n)
        < (Real.exp (d₀ n : ℝ))⁻¹ * Real.exp (d₀ n : ℝ) :=
          mul_lt_mul_of_pos_left hpow_lt (inv_pos.mpr hexp_pos)
      _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
  have hsingle_mass (k : ℕ) :
      ((BitString.uniformList k) (List.replicate k false)).toReal = 1 / (2 : ℝ) ^ k := by
    dsimp only [BitString.uniformList]
    rw [PMF.map_apply, tsum_eq_single (fun _ : Fin k => false)]
    · have hof : List.ofFn (fun _ : Fin k => false) = List.replicate k false :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      simp [hof, PMF.uniformOfFintype_apply, div_eq_mul_inv]
    · intro u hu
      have hne : List.replicate k false ≠ List.ofFn u := by
        intro heq
        apply hu
        ext i
        have hi := congrArg (fun l => l[i.val]?) heq
        simpa using hi.symm
      simp [hne]
  let f (x : List Bool) : Bool :=
    replayHaltedAccept S.machine (List.replicate (T x.length) false)
      (autInput (true :: x, T x.length + 2))
  refine (Cslib.Complexity.mem_P).mpr ⟨f, ?_, ?_⟩
  · have hTx : ComputableInPolyTime (fun x : List Bool => T x.length) encBits encUnary :=
      (ComputableInPolyTime.unary_eval Tpoly).comp ComputableInPolyTime.length_bits
    have hcoins : ComputableInPolyTime
        (fun x : List Bool => List.replicate (T x.length) false) encBits encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hTx
    have htx : ComputableInPolyTime (fun x : List Bool => true :: x) encBits encBits :=
      ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) ComputableInPolyTime.id'
    have hd_inp : ComputableInPolyTime (fun x : List Bool => T x.length + 2) encBits encUnary :=
      ComputableInPolyTime.unary_add' hTx (ComputableInPolyTime.const 2)
    have haut : ComputableInPolyTime
        (fun x : List Bool => autInput (true :: x, T x.length + 2)) encBits encBits := by
      have h1 : ComputableInPolyTime
          (fun x : List Bool => frame (true :: x) ++ List.replicate (T x.length + 2) true)
          encBits encBits :=
        ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.bitsFrame encBits).comp htx)
          ((ComputableInPolyTime.bitsReplicate true).comp hd_inp)
      simpa only [autInput_apply] using h1
    exact (computableInPolyTime_replayHaltedAccept S.machine).comp (hcoins.prod haut)
  · intro x
    have hpref_eq :
        replayHaltedAccept S.machine (List.replicate (T x.length) false)
          (autInput (true :: x, d₀ x.length)) = f x := by
      let w₁ := autInput (true :: x, d₀ x.length)
      let w₂ := autInput (true :: x, T x.length + 2)
      let N := (frame (true :: x)).length + (T x.length + 2)
      have hle_d : T x.length + 2 ≤ d₀ x.length := le_max_right _ _
      have hw1_len : N ≤ w₁.length := by
        dsimp only [N, w₁]
        rw [autInput_length, length_frame]
        omega
      have hw2_len : N ≤ w₂.length := by
        dsimp only [N, w₂]
        rw [autInput_length, length_frame]
      have hpref : ∀ j < N, w₁[j]? = w₂[j]? := by
        intro j hj
        dsimp only [w₁, w₂]
        rw [autInput_apply, autInput_apply]
        by_cases hjf : j < (frame (true :: x)).length
        · rw [List.getElem?_append_left hjf, List.getElem?_append_left hjf]
        · have hj1 : j - (frame (true :: x)).length < d₀ x.length := by omega
          have hj2 : j - (frame (true :: x)).length < T x.length + 2 := by omega
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_replicate, List.getElem?_replicate, ite_eq_left hj1, ite_eq_left hj2]
      have hinit_m : CfgMatch (S.machine.initialConfig w₁).tapes
          (S.machine.initialConfig w₂).tapes :=
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hbound : (S.machine.initialConfig w₁).tapes.inputPos.val +
          (List.replicate (T x.length) false).length ≤ N := by
        have hpos1 : (S.machine.initialConfig w₁).tapes.inputPos.val = 1 := by
          simp [MultiTapeMachine.initialConfig, Cfg.init]
        rw [hpos1, List.length_replicate]
        simp only [N, length_frame, List.length_cons]
        omega
      have hm := replay_prefix_locality S.machine hw1_len hw2_len hpref
        (List.replicate (T x.length) false)
        (S.machine.initialConfig w₁) (S.machine.initialConfig w₂) hinit_m hbound
      dsimp only [f]
      rw [Bool.eq_iff_iff, replayHaltedAccept_eq_true_iff, replayHaltedAccept_eq_true_iff,
        hm.1, hm.2.2.2.2]
    rw [← hpref_eq]
    constructor
    · intro hxA
      have hpt := hS_strong (true :: x) ⟨x, hxA, rfl⟩ (d₀ x.length) (hd₀_pos x.length)
      have hsup_le : ((Finset.Icc 1 (qS.eval (d₀ x.length * (true :: x).length))).sup
          fun d' => pS.eval (medianTime W (true :: x) d')) ≤ T x.length := by
        refine Finset.sup_le fun d' hd' => ?_
        have hd'_pos : 0 < d' := (Finset.mem_Icc.mp hd').1
        have hmed := hW_med_le x hxA d' hd'_pos
        simpa only [T, Tpoly, Polynomial.eval_comp] using polynomial_nat_eval_mono pS hmed
      have hpt_le : probTime S (1 - Real.exp (-(d₀ x.length : ℝ))) (true :: x) (d₀ x.length) ≤
          T x.length := by
        have h64 : -(64 * (d₀ x.length : ℝ)) / 64 = -(d₀ x.length : ℝ) := by ring
        have hpt' : probTime S (1 - Real.exp (-(d₀ x.length : ℝ))) (true :: x) (d₀ x.length) ≤
            (Finset.Icc 1 (qS.eval (d₀ x.length * (true :: x).length))).sup
              fun d' => pS.eval (medianTime W (true :: x) d') := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat, h64] using hpt
        exact hpt'.trans hsup_le
      have haccS : acceptProb S (true :: x) (d₀ x.length) = 1 :=
        hS_corr.2.2.2.1 (true :: x) ⟨x, hxA, rfl⟩ (d₀ x.length) (hd₀_pos x.length)
      have hprob_ge : 1 - Real.exp (-(d₀ x.length : ℝ)) ≤
          (acceptProbLe S (true :: x) (d₀ x.length) (T x.length)).toReal := by
        rw [acceptProbLe_eq_stopProbLe hS_corr.2.2.1 (true :: x) (hd₀_pos x.length)]
        have hspec := probTime_spec haccS (p := 1 - Real.exp (-(d₀ x.length : ℝ)))
          (by have := Real.exp_pos (-(d₀ x.length : ℝ)); linarith)
        exact hspec.trans (ENNReal.toReal_mono (stopProbLe_ne_top S (true :: x) (d₀ x.length) _)
          (stopProbLe_mono S (true :: x) (d₀ x.length) hpt_le))
      by_contra hfalse
      have hff : replayHaltedAccept S.machine (List.replicate (T x.length) false)
          (autInput (true :: x, d₀ x.length)) = false := by
        cases h : replayHaltedAccept S.machine (List.replicate (T x.length) false)
            (autInput (true :: x, d₀ x.length))
        · rfl
        · exact (hfalse h).elim
      rw [acceptProbLe_eq_uniform_replayHaltedAccept] at hprob_ge
      have hcompl_ge : 1 / (2 : ℝ) ^ (T x.length) ≤
          ((BitString.uniformList (T x.length)).toOuterMeasure
            {cs | replayHaltedAccept S.machine cs
              (autInput (true :: x, d₀ x.length)) = true}ᶜ).toReal := by
        rw [← hsingle_mass (T x.length)]
        have hsub : {List.replicate (T x.length) false} ⊆
            {cs | replayHaltedAccept S.machine cs
              (autInput (true :: x, d₀ x.length)) = true}ᶜ := fun cs hcs => by
          rw [Set.mem_singleton_iff] at hcs; subst hcs; simp [hff]
        have hm := MeasureTheory.measure_mono
          (μ := (BitString.uniformList (T x.length)).toOuterMeasure) hsub
        rw [PMF.toOuterMeasure_apply_singleton] at hm
        exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hm
      have hsum1 := PMF.toOuterMeasure_toReal_add_compl (BitString.uniformList (T x.length))
        {cs | replayHaltedAccept S.machine cs (autInput (true :: x, d₀ x.length)) = true}
      have hexp := hexp_lt_inv_two x.length; linarith
    · intro htrue; by_contra hx_notA
      have hy_memB : true :: x ∈ B (x.length + 1) :=
        (hB_mem (x.length + 1) (true :: x)).mpr ⟨by simp, fun ⟨x', hx', heq⟩ =>
          hx_notA ((List.cons.inj heq).2 ▸ hx')⟩
      have hmass_ge : 1 / (2 : ℝ) ^ (x.length + 1) ≤
          ((P.ens.dist (x.length + 1)) (true :: x)).toReal := by
        have happly : (P.ens.dist (x.length + 1)) (true :: x) =
            ((B (x.length + 1)).card : ℝ≥0∞)⁻¹ := by simp [P, PMF.uniformOfFinset_apply, hy_memB]
        rw [happly, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
        exact inv_anti₀ (by exact_mod_cast (hB_nonempty (x.length + 1)).card_pos)
          (by exact_mod_cast hB_card_le (x.length + 1))
      have hlt_mass : 1 / (4 * (d₀ x.length : ℝ)) < 1 / (2 : ℝ) ^ (x.length + 1) := by
        rw [div_lt_div_iff₀ (by have := hd₀_pos x.length; positivity) (by positivity)]
        have h2d : (2 : ℝ) ^ (x.length + 1) ≤ (d₀ x.length : ℝ) := by
          exact_mod_cast le_max_left (2 ^ (x.length + 1)) (T x.length + 2)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (x.length + 1) := by positivity
        linarith
      have herr_le : (acceptProb S (true :: x) (d₀ x.length)).toReal ≤
          Real.exp (-((64 * d₀ x.length : ℕ) : ℝ) / 48) := by
        by_contra hgt; push Not at hgt
        have hcorr := hS_corr.2.2.2.2 (x.length + 1) (d₀ x.length) (hd₀_pos x.length)
        have hsub : {true :: x} ⊆ {r | Real.exp (-((64 * d₀ x.length : ℕ) : ℝ) / 48) <
            (acceptProb S r (d₀ x.length)).toReal} := fun r hr => by
          rw [Set.mem_singleton_iff] at hr; subst hr; exact hgt
        have hm := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono (μ := (P.ens.dist (x.length + 1)).toOuterMeasure) hsub)
        simp only [PMF.toOuterMeasure_apply_singleton] at hm; linarith
      have hexp_le :
          Real.exp (-((64 * d₀ x.length : ℕ) : ℝ) / 48) ≤ Real.exp (-(d₀ x.length : ℝ)) :=
        Real.exp_le_exp.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (d₀ x.length)])
      have hacc_ge : 1 / (2 : ℝ) ^ (T x.length) ≤
          (acceptProb S (true :: x) (d₀ x.length)).toReal := by
        rw [← hsingle_mass (T x.length)]
        have hsub : {List.replicate (T x.length) false} ⊆
            {cs | replayHaltedAccept S.machine cs
              (autInput (true :: x, d₀ x.length)) = true} := fun cs hcs => by
          rw [Set.mem_singleton_iff] at hcs; subst hcs; exact htrue
        have h1 : (BitString.uniformList (T x.length)) (List.replicate (T x.length) false) ≤
            acceptProbLe S (true :: x) (d₀ x.length) (T x.length) := by
          rw [acceptProbLe_eq_uniform_replayHaltedAccept]
          have hm := MeasureTheory.measure_mono
            (μ := (BitString.uniformList (T x.length)).toOuterMeasure) hsub
          rwa [PMF.toOuterMeasure_apply_singleton] at hm
        exact ENNReal.toReal_mono (acceptProb_ne_top _ _ _)
          (h1.trans (acceptProbLe_le_acceptProb S (true :: x) (d₀ x.length) (T x.length)))
      have hexp := hexp_lt_inv_two x.length; linarith

end Papers.arxiv_0908_2707
