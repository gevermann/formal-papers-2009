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

public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Languages.Probabilistic.BitString
public import Papers.arxiv_0908_2707.Defs
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0908_2707.MachineTools

/-!
# Auxiliary Parameters and Universal Process Tools for Theorem 3.4

This module provides the parameter schedules, exponential tail bounds, list update helpers,
clocked universal replay predicates (`rawAccept`, `procAccept`, `trialDesc`), conditional
first-hit probabilities (`condFirstHit`, `remHit`), round-robin step counters (`stepsFor`), and
finite-length halting bounds used in the construction and analysis of the optimal automatizer in
`OptimalAutomatizerMachine` and `OptimalAutomatizer`.
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal

/-! ### Parameters and analytic inequalities for Theorem 3.4 -/

/-- Number of parallel simulated processes on inputs of length `n`: `max 1 (log_* n)`. -/
@[expose] def optS (n : ℕ) : ℕ :=
  max 1 (Nat.logStar n)

/-- Strengthened error parameter `d' = 16 d s^2`. -/
@[expose] def optD' (n d : ℕ) : ℕ :=
  16 * d * (optS n * optS n)

/-- Certification threshold denominator `f = 17 d s^2`. -/
@[expose] def optF (n d : ℕ) : ℕ :=
  17 * d * (optS n * optS n)

/-- Outer certification sample count `k = 12 d' (⌈log₂(64 d s^2)⌉ + 1)`. -/
@[expose] def optK (n d : ℕ) : ℕ :=
  12 * optD' n d * (Nat.clog 2 (64 * d * (optS n * optS n)) + 1)

/-- Inner test repetition count `l = 30300 f (⌈log₂(64 k d s^2)⌉ + 1)`. -/
@[expose] def optL (n d : ℕ) : ℕ :=
  30300 * optF n d * (Nat.clog 2 (64 * optK n d * d * (optS n * optS n)) + 1)

/-- `optS n` is always positive. -/
theorem optS_pos (n : ℕ) : 0 < optS n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

/-- `optS n` is bounded by `n + 1`. -/
theorem optS_le (n : ℕ) : optS n ≤ n + 1 :=
  max_le (by omega) ((Nat.logStar_le_self n).trans (Nat.le_succ n))

/-- `optD' n d` is positive whenever `0 < d`. -/
theorem optD'_pos (n : ℕ) {d : ℕ} (hd : 0 < d) : 0 < optD' n d := by
  have hs := optS_pos n; unfold optD'; positivity

/-- `optF n d` is positive whenever `0 < d`. -/
theorem optF_pos (n : ℕ) {d : ℕ} (hd : 0 < d) : 0 < optF n d := by
  have hs := optS_pos n; unfold optF; positivity

/-- Numeric comparison between `16 * optD' n d` and `(1011 / 1000) * optF n d`. -/
theorem optF_mul_lt_sixteen_optD' (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (1011 / 1000 : ℝ) * (optF n d : ℝ) < ((16 * optD' n d : ℕ) : ℝ) := by
  have hs := optS_pos n
  have hds : (0 : ℝ) < (d : ℝ) * (optS n : ℝ) ^ 2 := by positivity
  dsimp only [optD', optF]
  push_cast
  rw [← sq]
  linarith

/-- `optK n d` is positive whenever `0 < d`. -/
theorem optK_pos (n : ℕ) {d : ℕ} (hd : 0 < d) : 0 < optK n d := by
  have hd' := optD'_pos n hd; unfold optK; positivity

/-- `optL n d` is positive whenever `0 < d`. -/
theorem optL_pos (n : ℕ) {d : ℕ} (hd : 0 < d) : 0 < optL n d := by
  have hf := optF_pos n hd; unfold optL; positivity

/-- For every positive natural `M`, `exp (-(⌈log₂ M⌉ + 1)) < 1 / M`. -/
theorem exp_neg_clog_add_one_lt {M : ℕ} (hM : 0 < M) :
    Real.exp (-((Nat.clog 2 M + 1 : ℕ) : ℝ)) < 1 / (M : ℝ) := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hpow_le : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 M) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) M
  have hpow_lt : (2 : ℝ) ^ (Nat.clog 2 M) < (2 : ℝ) ^ (Nat.clog 2 M + 1) := by
    rw [pow_succ]; have : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 M) := by positivity
    linarith
  have hpow_exp : (2 : ℝ) ^ (Nat.clog 2 M + 1) < Real.exp ((Nat.clog 2 M + 1 : ℕ) : ℝ) := by
    rw [show Real.exp ((Nat.clog 2 M + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (Nat.clog 2 M + 1) by
      rw [← Real.exp_nat_mul, mul_one]]
    exact pow_lt_pow_left₀ h2e (by positivity) (Nat.succ_ne_zero _)
  have hM_lt : (M : ℝ) < Real.exp ((Nat.clog 2 M + 1 : ℕ) : ℝ) :=
    hpow_le.trans_lt (hpow_lt.trans hpow_exp)
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Nat.cast_pos.mpr hM) hM_lt

private theorem opt_exp_k_lt (n : ℕ) {d : ℕ} (hd : 0 < d) :
    Real.exp (-(optK n d : ℝ) / (12 * (optD' n d : ℝ))) <
      1 / (64 * (d : ℝ) * (optS n : ℝ) ^ 2) := by
  have hd' : (0 : ℝ) < (optD' n d : ℝ) := Nat.cast_pos.mpr (optD'_pos n hd)
  have hs := optS_pos n
  have hM : 0 < 64 * d * (optS n * optS n) := by positivity
  have harg : -(optK n d : ℝ) / (12 * (optD' n d : ℝ)) =
      -((Nat.clog 2 (64 * d * (optS n * optS n)) + 1 : ℕ) : ℝ) := by
    unfold optK; push_cast; field_simp
  rw [harg]
  have hlt := exp_neg_clog_add_one_lt hM
  simpa only [Nat.cast_mul, Nat.cast_ofNat, sq] using hlt

private theorem opt_exp_l_lt (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (optK n d : ℝ) * Real.exp (-(optL n d : ℝ) / (30300 * (optF n d : ℝ))) <
      1 / (64 * (d : ℝ) * (optS n : ℝ) ^ 2) := by
  have hf : (0 : ℝ) < (optF n d : ℝ) := Nat.cast_pos.mpr (optF_pos n hd)
  have hk : (0 : ℝ) < (optK n d : ℝ) := Nat.cast_pos.mpr (optK_pos n hd)
  have hs := optS_pos n
  have hM : 0 < 64 * optK n d * d * (optS n * optS n) := by
    have := optK_pos n hd; positivity
  have harg : -(optL n d : ℝ) / (30300 * (optF n d : ℝ)) =
      -((Nat.clog 2 (64 * optK n d * d * (optS n * optS n)) + 1 : ℕ) : ℝ) := by
    unfold optL; push_cast; field_simp
  rw [harg]
  have hlt := mul_lt_mul_of_pos_left (exp_neg_clog_add_one_lt hM) hk
  refine hlt.trans_eq ?_
  push_cast
  have hds : (0 : ℝ) < (d : ℝ) * (optS n : ℝ) ^ 2 := by positivity
  field_simp

/-- Key soundness budget inequality for Theorem 3.4 (`hirsch.tex:802-809`). -/
theorem opt_err_acc_lt (n : ℕ) {d : ℕ} (hd : 0 < d) :
    1 / ((99 / 100 : ℝ) * (optF n d : ℝ)) + 1 / (optD' n d : ℝ) +
      (Real.exp (-(optK n d : ℝ) / (8 * (optD' n d : ℝ))) +
        (optK n d : ℝ) * Real.exp (-(optL n d : ℝ) / (20000 * (optF n d : ℝ)))) <
      1 / (4 * (d : ℝ) * (optS n : ℝ) ^ 2) := by
  have hds : (0 : ℝ) < (d : ℝ) * (optS n : ℝ) ^ 2 := by
    have := optS_pos n; positivity
  have hk_le : Real.exp (-(optK n d : ℝ) / (8 * (optD' n d : ℝ))) ≤
      Real.exp (-(optK n d : ℝ) / (12 * (optD' n d : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hd' : (0 : ℝ) < (optD' n d : ℝ) := Nat.cast_pos.mpr (optD'_pos n hd)
    have hk : (0 : ℝ) ≤ (optK n d : ℝ) := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hl_le : (optK n d : ℝ) * Real.exp (-(optL n d : ℝ) / (20000 * (optF n d : ℝ))) ≤
      (optK n d : ℝ) * Real.exp (-(optL n d : ℝ) / (30300 * (optF n d : ℝ))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    have hf : (0 : ℝ) < (optF n d : ℝ) := Nat.cast_pos.mpr (optF_pos n hd)
    have hl : (0 : ℝ) ≤ (optL n d : ℝ) := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hk_lt := hk_le.trans_lt (opt_exp_k_lt n hd)
  have hl_lt := hl_le.trans_lt (opt_exp_l_lt n hd)
  have hconst : (100 / (99 * 17) + 1 / 16 + 1 / 64 + 1 / 64 : ℝ) < 1 / 4 := by norm_num
  have hsum_eq :
      1 / ((99 / 100 : ℝ) * (optF n d : ℝ)) + 1 / (optD' n d : ℝ) +
        1 / (64 * (d : ℝ) * (optS n : ℝ) ^ 2) + 1 / (64 * (d : ℝ) * (optS n : ℝ) ^ 2) =
      (100 / (99 * 17) + 1 / 16 + 1 / 64 + 1 / 64 : ℝ) / ((d : ℝ) * (optS n : ℝ) ^ 2) := by
    unfold optF optD'
    push_cast
    rw [← sq]
    field_simp
  have hdiv :
      (100 / (99 * 17) + 1 / 16 + 1 / 64 + 1 / 64 : ℝ) / ((d : ℝ) * (optS n : ℝ) ^ 2) <
        1 / (4 * (d : ℝ) * (optS n : ℝ) ^ 2) := by
    rw [show (1 : ℝ) / (4 * (d : ℝ) * (optS n : ℝ) ^ 2) =
      (1 / 4 : ℝ) / ((d : ℝ) * (optS n : ℝ) ^ 2) by field_simp]
    exact div_lt_div_of_pos_right hconst hds
  linarith

/-- Key certification false-rejection bound for Theorem 3.4 (`hirsch.tex:830-831`). -/
theorem opt_err_rej_lt (n : ℕ) {d : ℕ} (hd : 0 < d) :
    Real.exp (-(optK n d : ℝ) / (12 * (optD' n d : ℝ))) +
      (optK n d : ℝ) * Real.exp (-(optL n d : ℝ) / (30300 * (optF n d : ℝ))) < 1 / 32 := by
  have hk_lt := opt_exp_k_lt n hd
  have hl_lt := opt_exp_l_lt n hd
  have hds_ge : (1 : ℝ) ≤ (d : ℝ) * (optS n : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hs1 : (1 : ℝ) ≤ (optS n : ℝ) := by exact_mod_cast optS_pos n
    nlinarith
  have hinv_le : 1 / (64 * (d : ℝ) * (optS n : ℝ) ^ 2) ≤ 1 / 64 := by
    have hs := optS_pos n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-! ### Polynomial-time computability of parameters and list helpers -/

private theorem list_range_eq_map_zipIdx_replicate (n : ℕ) :
    List.range n = ((List.replicate n true).zipIdx).map Prod.snd := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp
  · simp

/-- `List.range (f a)` is polynomial-time computable in unary whenever `f` is. -/
theorem computableInPolyTime_range' {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => List.range (f a)) encIn (encList encUnary) := by
  have hfun : (fun a => List.range (f a)) =
      fun a => ((List.replicate (f a) true).zipIdx).map Prod.snd :=
    funext fun a => list_range_eq_map_zipIdx_replicate (f a)
  rw [hfun]
  have hrep : ComputableInPolyTime (fun a => List.replicate (f a) true) encIn (encList encBool) :=
    ComputableInPolyTime.replicate hf (ComputableInPolyTime.const true)
  have hzip : ComputableInPolyTime (fun a => (List.replicate (f a) true).zipIdx) encIn
      (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp hrep
  exact ComputableInPolyTime.mapWithInput hzip
    ((ComputableInPolyTime.snd encBool encUnary).comp
      (ComputableInPolyTime.snd encIn (encPair encBool encUnary)))

/-- `optS` is computable in polynomial time in unary. -/
theorem computableInPolyTime_optS :
    ComputableInPolyTime optS encUnary encUnary := by
  have hfun : optS = fun n => if 1 ≤ Nat.logStar n then Nat.logStar n else 1 := by
    funext n; unfold optS; split_ifs with h <;> omega
  rw [hfun]
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) computableInPolyTime_logStar)
    computableInPolyTime_logStar (ComputableInPolyTime.const 1)

/-- `optD'` is computable in polynomial time in unary. -/
theorem computableInPolyTime_optD' :
    ComputableInPolyTime (fun p : ℕ × ℕ => optD' p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have hs := computableInPolyTime_optS.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hs2 := ComputableInPolyTime.unary_mul' hs hs
  have hd := ComputableInPolyTime.snd encUnary encUnary
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 16) hd) hs2

/-- `optF` is computable in polynomial time in unary. -/
theorem computableInPolyTime_optF :
    ComputableInPolyTime (fun p : ℕ × ℕ => optF p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have hs := computableInPolyTime_optS.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hs2 := ComputableInPolyTime.unary_mul' hs hs
  have hd := ComputableInPolyTime.snd encUnary encUnary
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 17) hd) hs2

/-- `optK` is computable in polynomial time in unary. -/
theorem computableInPolyTime_optK :
    ComputableInPolyTime (fun p : ℕ × ℕ => optK p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have hs := computableInPolyTime_optS.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hs2 := ComputableInPolyTime.unary_mul' hs hs
  have hd := ComputableInPolyTime.snd encUnary encUnary
  have h64 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64) hd) hs2
  have hclog := (ComputableInPolyTime.unary_clog_const 2).comp h64
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12) computableInPolyTime_optD')
    (ComputableInPolyTime.unary_add' hclog (ComputableInPolyTime.const 1))

/-- `optL` is computable in polynomial time in unary. -/
theorem computableInPolyTime_optL :
    ComputableInPolyTime (fun p : ℕ × ℕ => optL p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have hs := computableInPolyTime_optS.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hs2 := ComputableInPolyTime.unary_mul' hs hs
  have hd := ComputableInPolyTime.snd encUnary encUnary
  have harg := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64) computableInPolyTime_optK)
      hd)
    hs2
  have hclog := (ComputableInPolyTime.unary_clog_const 2).comp harg
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 30300) computableInPolyTime_optF)
    (ComputableInPolyTime.unary_add' hclog (ComputableInPolyTime.const 1))

/-- Replace entry `idx` of a list `l` with `val` (leaving all other entries unchanged). -/
@[expose] def setListAt {α : Type} (l : List α) (idx : ℕ) (val : α) : List α :=
  l.zipIdx.map fun p => if p.2 = idx then val else p.1

/-- `setListAt` preserves list length. -/
theorem setListAt_length {α : Type} (l : List α) (idx : ℕ) (val : α) :
    (setListAt l idx val).length = l.length := by
  simp [setListAt]

/-- Reading `setListAt` at the updated in-bounds index returns `val`. -/
theorem setListAt_getD_eq {α : Type} (l : List α) {idx : ℕ} (h : idx < l.length)
    (val d : α) : (setListAt l idx val).getD idx d = val := by
  have h' : idx < (setListAt l idx val).length := by rwa [setListAt_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some]
  simp [setListAt]

/-- Reading `setListAt` at any other index returns the original entry. -/
theorem setListAt_getD_ne {α : Type} (l : List α) {i idx : ℕ} (hne : i ≠ idx)
    (val d : α) : (setListAt l idx val).getD i d = l.getD i d := by
  by_cases h : i < l.length
  · have h' : i < (setListAt l idx val).length := by rwa [setListAt_length]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h', List.getElem?_eq_getElem h, Option.getD_some, Option.getD_some]
    simp [setListAt, hne]
  · have h' : ¬ i < (setListAt l idx val).length := by rwa [setListAt_length]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (not_lt.mp h'), List.getElem?_eq_none (not_lt.mp h)]

/-- Every member of `setListAt l idx val` is either `val` or a member of `l`. -/
theorem mem_setListAt {α : Type} {l : List α} {idx : ℕ} {val x : α}
    (hx : x ∈ setListAt l idx val) : x = val ∨ x ∈ l := by
  unfold setListAt at hx
  rw [List.mem_map] at hx
  obtain ⟨p, hp, hpeq⟩ := hx
  split_ifs at hpeq
  · exact Or.inl hpeq.symm
  · right
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, hip⟩ := hp
    have hi' : i < l.length := by simpa using hi
    have hp1 : p.1 = l[i]'hi' := by
      have := congrArg Prod.fst hip
      simpa [List.getElem_zipIdx] using this.symm
    rw [← hpeq, hp1]
    exact List.getElem_mem hi'

/-- Updating an in-bounds entry changes `countP Option.isSome` by the difference of the old and new
presence bits. -/
theorem countP_isSome_setListAt {α : Type} (l : List (Option α)) {idx : ℕ}
    (hidx : idx < l.length) (v : Option α) :
    (setListAt l idx v).countP Option.isSome + (l.getD idx none).isSome.toNat =
      l.countP Option.isSome + v.isSome.toNat := by
  have haux : ∀ (l : List (Option α)) (k : ℕ),
      (l.zipIdx k).countP (fun p => (if p.2 = idx then v else p.1).isSome) +
        (if k ≤ idx ∧ idx < k + l.length then (l.getD (idx - k) none).isSome.toNat else 0) =
      l.countP Option.isSome +
        (if k ≤ idx ∧ idx < k + l.length then v.isSome.toNat else 0) := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a rest ih =>
      intro k
      simp only [List.zipIdx_cons, List.countP_cons, List.length_cons]
      have hih := ih (k + 1)
      by_cases hk : k = idx
      · subst hk
        have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + rest.length) := by omega
        have hpos : k ≤ k ∧ k < k + (rest.length + 1) := by omega
        simp only [ite_eq_left hpos, ite_eq_right hnot, add_zero, Nat.sub_self] at hih ⊢
        cases a <;> cases v <;> simp <;> omega
      · have heq_cond : (k ≤ idx ∧ idx < k + (rest.length + 1)) ↔
            (k + 1 ≤ idx ∧ idx < k + 1 + rest.length) := by omega
        have hget : k + 1 ≤ idx → (a :: rest).getD (idx - k) none =
            rest.getD (idx - (k + 1)) none := by
          intro hle
          have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
          rw [hsub]; rfl
        simp only [ite_eq_right hk]
        by_cases hcond : k + 1 ≤ idx ∧ idx < k + 1 + rest.length
        · have hcond' : k ≤ idx ∧ idx < k + (rest.length + 1) := heq_cond.mpr hcond
          rw [ite_eq_left hcond', ite_eq_left hcond', hget hcond.1]
          rw [ite_eq_left hcond, ite_eq_left hcond] at hih
          cases a <;> simp at hih ⊢ <;> omega
        · have hcond' : ¬ (k ≤ idx ∧ idx < k + (rest.length + 1)) := fun h => hcond (heq_cond.mp h)
          rw [ite_eq_right hcond', ite_eq_right hcond']
          rw [ite_eq_right hcond, ite_eq_right hcond] at hih
          cases a <;> simp at hih ⊢ <;> omega
  have h0 := haux l 0
  have hcond : 0 ≤ idx ∧ idx < 0 + l.length := by omega
  simp only [ite_eq_left hcond, Nat.sub_zero] at h0
  simpa only [setListAt, List.countP_map, Function.comp_def] using h0

/-- `setListAt` is computable in polynomial time. -/
theorem computableInPolyTime_setListAt {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => setListAt (l x) (idx x) (val x)) encIn (encList encA) := by
  unfold setListAt
  have hzip : ComputableInPolyTime (fun x => (l x).zipIdx) encIn
      (encList (encPair encA encUnary)) :=
    (ComputableInPolyTime.zipIdx encA).comp hl
  refine ComputableInPolyTime.mapWithInput hzip ?_
  have hp2 : ComputableInPolyTime (fun q : γ × (α × ℕ) => q.2.2)
      (encPair encIn (encPair encA encUnary)) encUnary :=
    (ComputableInPolyTime.snd encA encUnary).comp
      (ComputableInPolyTime.snd encIn (encPair encA encUnary))
  have hp1 : ComputableInPolyTime (fun q : γ × (α × ℕ) => q.2.1)
      (encPair encIn (encPair encA encUnary)) encA :=
    (ComputableInPolyTime.fst encA encUnary).comp
      (ComputableInPolyTime.snd encIn (encPair encA encUnary))
  have hcond : ComputableInPolyTime (fun q : γ × (α × ℕ) => decide (q.2.2 = idx q.1))
      (encPair encIn (encPair encA encUnary)) encBool :=
    ComputableInPolyTime.decide_eq' hp2
      (hidx.comp (ComputableInPolyTime.fst encIn (encPair encA encUnary)))
  have hres := ComputableInPolyTime.ite' hcond
    (hval.comp (ComputableInPolyTime.fst encIn (encPair encA encUnary))) hp1
  simpa only [decide_eq_true_eq, Function.comp_apply] using hres

/-- Length bound on `encList (encOption encBits)` when every `some cs` entry has length `≤ B`. -/
theorem length_encList_option_bits_le (l : List (Option (List Bool))) (B : ℕ)
    (hB : ∀ o ∈ l, ∀ cs, o = some cs → cs.length ≤ B) :
    (encList (encOption encBits) l).length ≤ l.length * (2 * B + 4) := by
  induction l with
  | nil => simp only [encList_nil, List.length_nil, Nat.zero_mul, le_rfl]
  | cons a rest ih =>
    have hrest := ih fun o ho cs hcs => hB o (List.mem_cons_of_mem _ ho) cs hcs
    have ha_le : (encOption encBits a).length ≤ B + 1 := by
      cases a with
      | none => simp [encOption]
      | some cs =>
        have := hB (some cs) (List.mem_cons_self ..) cs rfl
        simp [encOption, encBits]; omega
    have hcons : (encList (encOption encBits) (a :: rest)).length =
        2 * (encOption encBits a).length + 1 + (encList (encOption encBits) rest).length := by
      simp only [encList_cons, List.length_append, length_frame]
    rw [hcons, List.length_cons]
    nlinarith

/-! ### Universal simulated processes, first-hit probabilities, and `remHit` -/

/-- Clocked universal replay check for process index `j`: runs the `j`-th decoded machine
description on `(coins, w)` for `(|coins| + |w| + 1)^2` steps and tests whether it halted with
tagged output `[true, true]` (halted with `[true]`). -/
@[expose] def rawAccept (j : ℕ) (coins w : List Bool) : Bool :=
  Universal.runWord (Universal.decodeDesc (Ladner.word j)) (encPair encBits encBits (coins, w))
    ((coins.length + w.length + 1) ^ 2) == some [true, true]

/-- Cumulative acceptance check on a coin string `coins`: true iff `rawAccept j` triggers on some
nonempty prefix of `coins`. -/
@[expose] def procAccept (j : ℕ) (coins w : List Bool) : Bool :=
  (List.range coins.length).any fun u => rawAccept j (coins.take (u + 1)) w

/-- One `T`-step trial of simulated process `j` on `(r, d')`. -/
@[expose] noncomputable def trialDesc (j d' T : ℕ) (r : List Bool) : ProbComp Bool :=
  (fun cs => procAccept j cs (autInput (r, d'))) <$> BitString.sampleList T

/-- Characterization of `rawAccept`. -/
theorem rawAccept_eq_true_iff (j : ℕ) (coins w : List Bool) :
    rawAccept j coins w = true ↔
      Universal.runWord (Universal.decodeDesc (Ladner.word j)) (encPair encBits encBits (coins, w))
        ((coins.length + w.length + 1) ^ 2) = some [true, true] := by
  unfold rawAccept
  exact beq_iff_eq

/-- Characterization of `procAccept`. -/
theorem procAccept_eq_true_iff (j : ℕ) (coins w : List Bool) :
    procAccept j coins w = true ↔
      ∃ u < coins.length, rawAccept j (coins.take (u + 1)) w = true := by
  simp [procAccept]

/-- Evaluation law for `trialDesc`. -/
theorem eval_trialDesc (j d' T : ℕ) (r : List Bool) :
    ProbComp.eval (trialDesc j d' T r) =
      (BitString.uniformList T).map (fun cs => procAccept j cs (autInput (r, d'))) := by
  unfold trialDesc
  rw [ProbComp.eval_map, BitString.eval_sampleList]

/-- `rawAccept` is computable in polynomial time. -/
theorem computableInPolyTime_rawAccept {α : Type} {encIn : α ↪ List Bool}
    {j : α → ℕ} {coins w : α → List Bool}
    (hj : ComputableInPolyTime j encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => rawAccept (j a) (coins a) (w a)) encIn encBool := by
  unfold rawAccept
  obtain ⟨_, _, hdec_deg⟩ := Universal.exists_computableInDegree_decodeDesc
  have hdesc : ComputableInPolyTime (fun a => Universal.decodeDesc (Ladner.word (j a)))
      encIn Universal.eDesc :=
    hdec_deg.computableInPolyTime.comp (Ladner.computableInPolyTime_word.comp hj)
  have harg : ComputableInPolyTime (fun a => encPair encBits encBits (coins a, w a))
      encIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encPair encBits encBits) (encOut := encBits)
      (f := encPair encBits encBits) (fun _ => rfl)).comp (hcoins.prod hw)
  have hbase : ComputableInPolyTime (fun a => (coins a).length + (w a).length + 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits_comp hcoins)
        (ComputableInPolyTime.length_bits_comp hw))
      (ComputableInPolyTime.const 1)
  have hsteps : ComputableInPolyTime (fun a => ((coins a).length + (w a).length + 1) ^ 2)
      encIn encUnary := by
    have hsq : (fun a => ((coins a).length + (w a).length + 1) ^ 2) =
        fun a => ((coins a).length + (w a).length + 1) * ((coins a).length + (w a).length + 1) :=
      funext fun _ => sq _
    rw [hsq]
    exact ComputableInPolyTime.unary_mul' hbase hbase
  have hrun := Universal.computableInPolyTime_runWord hdesc harg hsteps
  have hfun : (fun a => Universal.runWord (Universal.decodeDesc (Ladner.word (j a)))
      (encPair encBits encBits (coins a, w a)) (((coins a).length + (w a).length + 1) ^ 2) ==
      some [true, true]) =
      fun a => decide (Universal.runWord (Universal.decodeDesc (Ladner.word (j a)))
        (encPair encBits encBits (coins a, w a)) (((coins a).length + (w a).length + 1) ^ 2) =
        some [true, true]) :=
    funext fun _ => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  rw [hfun]
  exact ComputableInPolyTime.decide_eq' hrun (ComputableInPolyTime.const (some [true, true]))

/-- `procAccept` is computable in polynomial time. -/
theorem computableInPolyTime_procAccept {α : Type} {encIn : α ↪ List Bool}
    {j : α → ℕ} {coins w : α → List Bool}
    (hj : ComputableInPolyTime j encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => procAccept (j a) (coins a) (w a)) encIn encBool := by
  unfold procAccept
  have hrange := computableInPolyTime_range' (ComputableInPolyTime.length_bits_comp hcoins)
  refine ComputableInPolyTime.anyWithInput hrange ?_
  have hfst := ComputableInPolyTime.fst encIn encUnary
  have hsnd := ComputableInPolyTime.snd encIn encUnary
  have htake : ComputableInPolyTime (fun p : α × ℕ => (coins p.1).take (p.2 + 1))
      (encPair encIn encUnary) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (hcoins.comp hfst)
      (ComputableInPolyTime.unary_add' hsnd (ComputableInPolyTime.const 1))
  exact computableInPolyTime_rawAccept (hj.comp hfst) htake (hw.comp hfst)

/-- Conditional probability that process `j`, starting from coin history `coins`, triggers
`rawAccept j` for the first time after `u + 1` additional fair coin flips. -/
@[expose] noncomputable def condFirstHit (j : ℕ) (w : List Bool) : List Bool → ℕ → ℝ≥0∞
  | coins, 0 =>
      ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
        if rawAccept j (coins ++ [b]) w then 1 else 0
  | coins, u + 1 =>
      ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
        if rawAccept j (coins ++ [b]) w then 0 else condFirstHit j w (coins ++ [b]) u

/-- Expected acceptance probability contributed by process `j` with certification probability
schedule `c` over at most `m` coin-flip steps starting from state `st : Option (List Bool)`. -/
@[expose] noncomputable def remHit (j : ℕ) (c : ℕ → ℝ≥0∞) (w : List Bool) :
    ℕ → Option (List Bool) → ℝ≥0∞
  | 0, _ => 0
  | _ + 1, none => 0
  | m + 1, some coins =>
      ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
        if rawAccept j (coins ++ [b]) w then c (coins.length + 1)
        else remHit j c w m (some (coins ++ [b]))

/-- Zero-step `remHit` is `0`. -/
theorem remHit_zero (j : ℕ) (c : ℕ → ℝ≥0∞) (w : List Bool) (st : Option (List Bool)) :
    remHit j c w 0 st = 0 := by
  cases st <;> rfl

/-- `remHit` on a terminated (`none`) process is `0`. -/
theorem remHit_none (j : ℕ) (c : ℕ → ℝ≥0∞) (w : List Bool) (m : ℕ) :
    remHit j c w m none = 0 := by
  cases m <;> rfl

/-- `remHit` is monotone in the remaining step count `m`. -/
theorem remHit_mono (j : ℕ) (c : ℕ → ℝ≥0∞) (w : List Bool) (st : Option (List Bool)) :
    Monotone fun m => remHit j c w m st := by
  refine monotone_nat_of_le_succ fun m => ?_
  induction m generalizing st with
  | zero => exact zero_le
  | succ m ih =>
    cases st with
    | none => simp [remHit]
    | some coins =>
      refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
      split_ifs
      · exact le_rfl
      · exact ih (some (coins ++ [b]))

/-- `remHit` is bounded by `1` whenever every schedule weight `c t ≤ 1`. -/
theorem remHit_le_one (j : ℕ) (c : ℕ → ℝ≥0∞) (hc : ∀ t, c t ≤ 1) (w : List Bool) :
    ∀ m st, remHit j c w m st ≤ 1 := by
  intro m
  induction m with
  | zero => intro _; exact zero_le
  | succ m ih =>
    intro st
    cases st with
    | none => simp [remHit]
    | some coins =>
      calc remHit j c w (m + 1) (some coins)
          ≤ ∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b * 1 := by
            refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
            split_ifs
            · exact hc _
            · exact ih _
        _ = 1 := by simp only [mul_one]; exact PMF.tsum_coe _

/-- Exact expansion of `remHit` in terms of first-hit probabilities `condFirstHit`. -/
theorem remHit_eq_sum_condFirstHit (j : ℕ) (c : ℕ → ℝ≥0∞) (w : List Bool) :
    ∀ m coins, remHit j c w m (some coins) =
      ∑ u ∈ Finset.range m, condFirstHit j w coins u * c (coins.length + u + 1) := by
  intro m
  induction m with
  | zero => intro _; simp [remHit]
  | succ m ih =>
    intro coins
    rw [Finset.sum_range_succ']
    rw [add_comm (∑ k ∈ Finset.range m, _)]
    simp only [condFirstHit, add_zero]
    have hsplit (b : Bool) :
        (ProbComp.eval (ProbComp.uniform Bool)) b *
          (if rawAccept j (coins ++ [b]) w then c (coins.length + 1)
           else remHit j c w m (some (coins ++ [b]))) =
        ((ProbComp.eval (ProbComp.uniform Bool)) b *
          (if rawAccept j (coins ++ [b]) w then 1 else 0)) * c (coins.length + 1) +
        (ProbComp.eval (ProbComp.uniform Bool)) b *
          (if rawAccept j (coins ++ [b]) w then 0
           else ∑ u ∈ Finset.range m,
             condFirstHit j w (coins ++ [b]) u * c (coins.length + (u + 1) + 1)) := by
      rw [ih (coins ++ [b])]
      have hlen : (coins ++ [b]).length = coins.length + 1 := by simp
      have hidx : ∀ u, (coins ++ [b]).length + u + 1 = coins.length + (u + 1) + 1 := by
        intro u; rw [hlen]; omega
      simp_rw [hidx]
      split_ifs <;> simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
    change (∑' b : Bool, (ProbComp.eval (ProbComp.uniform Bool)) b *
        if rawAccept j (coins ++ [b]) w then c (coins.length + 1)
        else remHit j c w m (some (coins ++ [b]))) = _
    simp_rw [hsplit]
    rw [tsum_add, ENNReal.tsum_mul_right]
    congr 1
    have hterm (b : Bool) :
        (ProbComp.eval (ProbComp.uniform Bool)) b *
          (if rawAccept j (coins ++ [b]) w then 0
           else ∑ u ∈ Finset.range m,
             condFirstHit j w (coins ++ [b]) u * c (coins.length + (u + 1) + 1)) =
        ∑ u ∈ Finset.range m,
          ((ProbComp.eval (ProbComp.uniform Bool)) b *
            (if rawAccept j (coins ++ [b]) w then 0 else condFirstHit j w (coins ++ [b]) u)) *
              c (coins.length + (u + 1) + 1) := by
      split_ifs
      · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm, tsum_fintype, Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul]

/-- Partial sum of `condFirstHit` equals the cumulative hitting probability over uniform coin
extensions. -/
theorem sum_condFirstHit_eq_uniform (j : ℕ) (w : List Bool) :
    ∀ m coins, ∑ u ∈ Finset.range m, condFirstHit j w coins u =
      (BitString.uniformList m).toOuterMeasure
        {ext | (List.range m).any (fun t => rawAccept j (coins ++ ext.take (t + 1)) w) = true} := by
  intro m
  induction m with
  | zero =>
    intro coins
    simp only [Finset.range_zero, Finset.sum_empty, List.range_zero, List.any_nil,
      Bool.false_eq_true, Set.ofPred_false]
    simp
  | succ m ih =>
    intro coins
    rw [Finset.sum_range_succ', add_comm (∑ k ∈ Finset.range m, _)]
    have hdecomp : BitString.uniformList (m + 1) =
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun b =>
          (BitString.uniformList m).map (fun ext => b :: ext) := by
      simpa [ProbComp.eval_uniform] using BitString.uniformList_succ m
    rw [hdecomp, PMF.toOuterMeasure_bind_apply]
    simp only [condFirstHit]
    simp_rw [tsum_fintype]
    rw [Finset.sum_comm (s := Finset.range m) (t := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← mul_add, PMF.toOuterMeasure_map_apply]
    congr 1
    have hpre : (fun ext : List Bool => b :: ext) ⁻¹'
        {ext | (List.range (m + 1)).any
          (fun t => rawAccept j (coins ++ ext.take (t + 1)) w) = true} =
        {ext | rawAccept j (coins ++ [b]) w = true ∨
          (List.range m).any (fun t => rawAccept j ((coins ++ [b]) ++ ext.take (t + 1)) w) =
            true} := by
      ext ext
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨t, ht, hacc⟩
        cases t with
        | zero => left; simpa [List.take_succ_cons] using hacc
        | succ t =>
          right
          refine ⟨t, by omega, ?_⟩
          simpa [List.take_succ_cons, List.append_assoc] using hacc
      · rintro (h0 | ⟨t, ht, hacc⟩)
        · exact ⟨0, Nat.zero_lt_succ m, by simpa [List.take_succ_cons] using h0⟩
        · exact ⟨t + 1, by omega, by simpa [List.take_succ_cons, List.append_assoc] using hacc⟩
    rw [hpre]
    split_ifs with hacc
    · simp only [Finset.sum_const_zero, add_zero]
      have huniv : {ext : List Bool | rawAccept j (coins ++ [b]) w = true ∨
          (List.range m).any (fun t => rawAccept j ((coins ++ [b]) ++ ext.take (t + 1)) w) =
            true} = Set.univ := by
        ext ext; simp [hacc]
      rw [huniv, PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe]
    · simp only [zero_add]
      have heq_set : {ext : List Bool | rawAccept j (coins ++ [b]) w = true ∨
          (List.range m).any (fun t => rawAccept j ((coins ++ [b]) ++ ext.take (t + 1)) w) =
            true} =
          {ext : List Bool | (List.range m).any
            (fun t => rawAccept j ((coins ++ [b]) ++ ext.take (t + 1)) w) = true} := by
        ext ext; simp [hacc]
      rw [heq_set, ← ih (coins ++ [b])]

/-- At the empty coin history, the `m`-step partial sum of `condFirstHit` equals the acceptance
probability of `trialDesc j d' m r`. -/
theorem sum_condFirstHit_nil_eq_trialDesc (j d' m : ℕ) (r : List Bool) :
    ∑ u ∈ Finset.range m, condFirstHit j (autInput (r, d')) [] u =
      ProbComp.eval (trialDesc j d' m r) true := by
  classical
  rw [sum_condFirstHit_eq_uniform]
  unfold trialDesc
  rw [ProbComp.eval_map, BitString.eval_sampleList]
  have hsing : ((BitString.uniformList m).map
      (fun cs => procAccept j cs (autInput (r, d')))) true =
      ((BitString.uniformList m).map
        (fun cs => procAccept j cs (autInput (r, d')))).toOuterMeasure {true} := by
    simp
  rw [hsing, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun cs => ?_
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases hsup : cs ∈ (BitString.uniformList m).support
  · have hlen := BitString.length_of_mem_support_uniformList hsup
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      procAccept, hlen, List.nil_append]
  · have hz := (PMF.apply_eq_zero_iff _ _).mpr hsup
    simp only [hz, ite_self]

/-- `ProbComp.eval (trialDesc j d' T r) true` is monotone in `T`. -/
theorem eval_trialDesc_mono (j d' : ℕ) (r : List Bool) :
    Monotone fun T => ProbComp.eval (trialDesc j d' T r) true := by
  intro T₁ T₂ hle
  dsimp only
  rw [← sum_condFirstHit_nil_eq_trialDesc, ← sum_condFirstHit_nil_eq_trialDesc]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hle)

/-- The infinite sum of first-hit probabilities is at most `1`. -/
theorem tsum_condFirstHit_le_one (j : ℕ) (w : List Bool) :
    (∑' u : ℕ, condFirstHit j w [] u) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m => ?_
  rw [sum_condFirstHit_eq_uniform]
  exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _

/-! ### Round-robin step counter and finite-length halting bound -/

/-- Number of rounds among `roundIdx, roundIdx + 1, ..., roundIdx + r - 1` whose residue modulo `s`
equals `i₀`. -/
@[expose] def stepsFor (s roundIdx i₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (if roundIdx % s = i₀ then 1 else 0) + stepsFor s (roundIdx + 1) i₀ r

/-- Zero rounds give `0` steps to every process. -/
theorem stepsFor_zero (s roundIdx i₀ : ℕ) :
    stepsFor s roundIdx i₀ 0 = 0 := rfl

/-- One-step recurrence for `stepsFor`. -/
theorem stepsFor_succ (s roundIdx i₀ r : ℕ) :
    stepsFor s roundIdx i₀ (r + 1) =
      (if roundIdx % s = i₀ then 1 else 0) + stepsFor s (roundIdx + 1) i₀ r := rfl

private theorem stepsFor_add (s roundIdx i₀ r₁ r₂ : ℕ) :
    stepsFor s roundIdx i₀ (r₁ + r₂) =
      stepsFor s roundIdx i₀ r₁ + stepsFor s (roundIdx + r₁) i₀ r₂ := by
  induction r₁ generalizing roundIdx with
  | zero => simp [stepsFor]
  | succ r₁ ih =>
    rw [show r₁ + 1 + r₂ = (r₁ + r₂) + 1 by omega, stepsFor, stepsFor,
      ih (roundIdx + 1), show roundIdx + 1 + r₁ = roundIdx + (r₁ + 1) by omega, add_assoc]

private theorem stepsFor_block {s : ℕ} {i₀ : ℕ} (hi : i₀ < s) (k : ℕ) :
    stepsFor s (k * s) i₀ s = 1 := by
  have hgen : ∀ m ≤ s, stepsFor s (k * s) i₀ m = if i₀ < m then 1 else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [stepsFor]
    | succ m ih =>
      intro hm
      rw [stepsFor_add, ih (by omega)]
      have h1 : stepsFor s (k * s + m) i₀ 1 = if m = i₀ then 1 else 0 := by
        simp only [stepsFor, add_zero, Nat.mul_add_mod_self_right]
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      split_ifs <;> omega
  simpa [hi] using hgen s le_rfl

/-- Over `s * T` rounds starting at `0`, process `i₀ < s` receives exactly `T` turns. -/
theorem stepsFor_mul {s : ℕ} {i₀ : ℕ} (hi : i₀ < s) (T : ℕ) :
    stepsFor s 0 i₀ (s * T) = T := by
  induction T with
  | zero => simp [stepsFor]
  | succ T ih =>
    rw [show s * (T + 1) = s * T + s by ring, stepsFor_add, zero_add, ih,
      show s * T = T * s by ring, stepsFor_block hi T]

/-- Uniform halting-time bound for a semidecision machine `tm` on all `x ∈ L` of length `≤ N`. -/
theorem exists_halting_bound_le_len {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (L : Set (List Bool)) (htm : ∀ x, x ∈ L ↔ tm.Halts x) (N : ℕ) :
    ∃ C : ℕ, ∀ x ∈ L, x.length ≤ N → (tm.runFrom (tm.initCfg x) C).Halted := by
  classical
  let allWords : Finset (List Bool) :=
    (Finset.range (N + 1)).biUnion fun m =>
      (Finset.univ : Finset (Fin m → Bool)).image List.ofFn
  let timeOf (x : List Bool) : ℕ :=
    if h : x ∈ L then Classical.choose ((htm x).mp h) else 0
  refine ⟨allWords.sup timeOf, fun x hx hlen => ?_⟩
  have hx_mem : x ∈ allWords := by
    rw [Finset.mem_biUnion]
    refine ⟨x.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨x.get, ?_, ?_⟩⟩
    · exact Finset.mem_univ _
    · exact List.ofFn_get x
  have hle : timeOf x ≤ allWords.sup timeOf := Finset.le_sup hx_mem
  have hspec : (tm.runFrom (tm.initCfg x) (timeOf x)).Halted := by
    simpa only [timeOf, dite_eq_left hx] using Classical.choose_spec ((htm x).mp hx)
  rw [runFrom_eq_of_halt tm _ hle hspec]
  exact hspec

end Papers.arxiv_0908_2707
