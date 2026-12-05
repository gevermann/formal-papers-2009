module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikraman Arvind, Srikanth Srinivasan, "The
   Remote Point Problem, Small Bias Space, and Expanding Generator Sets", arXiv:0909.5313,
   https://arxiv.org/abs/0909.5313. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0909_5313.AbelianCayley
public import Papers.arxiv_0909_5313.FLToFNC2
public import Papers.arxiv_0909_5313.FiniteFieldLogSpace
public import Papers.arxiv_0909_5313.GroupEncodings

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum.HasseStepanovEngine

/-!
# AMN Small-Bias Sample Space Construction and Stepanov Character-Sum Analysis

This module provides:
* `computableInLogSpace_matrix_unary_pair`: a generic `QueryMachine` logspace matrix streamer
  emitting a `rows (n, m) × n` matrix of fixed finite-group elements from unary pair input.
* `amnPrime`, `amnTarget`, `amnParams`, `amnCoord`: explicit finite-field parameters and
  logspace-certified coordinates for the Azar–Motwani–Naor small-bias space in `ℤ_d ^ n`.
* `amn_isEpsBiasedSpace`: proof that the symmetrized AMN sample space is `(1 / m)`-biased via
  `MultiplicativeShiftSum.norm_sum_mulChar_eval_le_stepanov`.
-/

public section

namespace Papers.arxiv_0909_5313

open Polynomial Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-! ### Generic Logspace Matrix Streamer from Unary Pair Input -/

section MatrixUnaryPair

private def framePref (l : List Bool) : List Bool :=
  l.flatMap fun b ↦ [true, b]

private theorem framePref_append (l₁ l₂ : List Bool) :
    framePref (l₁ ++ l₂) = framePref l₁ ++ framePref l₂ :=
  List.flatMap_append

private theorem frame_eq_framePref_false (l : List Bool) :
    MultiTapeTM.frame l = framePref l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    change true :: b :: MultiTapeTM.frame bs = true :: b :: (framePref bs ++ [false])
    rw [ih]

private theorem framePref_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    framePref (encList enc l) =
      (l.map fun a ↦ framePref (MultiTapeTM.frame (enc a))).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    change framePref (MultiTapeTM.frame (enc a) ++ encList enc as) = _
    rw [framePref_append, ih, List.map_cons, List.flatten_cons]

private theorem encUnaryPair_getElem?_even (n m k : ℕ) (hk : k < n) :
    (encPair encUnary encUnary (n, m))[2 * k]? = some true := by
  change (MultiTapeTM.frame (List.replicate n true) ++ List.replicate m true)[2 * k]? = some true
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ]
    change (true :: true :: MultiTapeTM.frame (List.replicate n true) ++
      List.replicate m true)[2 * k]? = some true
    cases k with
    | zero => rfl
    | succ k =>
      have : 2 * (k + 1) = (2 * k) + 2 := by omega
      rw [this]
      exact ih k (by omega)

private theorem encUnaryPair_getElem?_end_n (n m : ℕ) :
    (encPair encUnary encUnary (n, m))[2 * n]? = some false := by
  change (MultiTapeTM.frame (List.replicate n true) ++ List.replicate m true)[2 * n]? = some false
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change (true :: true :: MultiTapeTM.frame (List.replicate n true) ++
      List.replicate m true)[2 * (n + 1)]? = some false
    have : 2 * (n + 1) = (2 * n) + 2 := by omega
    rw [this]
    exact ih

private theorem encUnaryPair_getElem?_m (n m k : ℕ) (hk : k < m) :
    (encPair encUnary encUnary (n, m))[2 * n + 1 + k]? = some true := by
  change (MultiTapeTM.frame (List.replicate n true) ++ List.replicate m true)[2 * n + 1 + k]? = _
  have hlen : (MultiTapeTM.frame (List.replicate n true)).length = 2 * n + 1 := by
    rw [length_frame, List.length_replicate]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  simp [hk]

private theorem encUnaryPair_getElem?_end_m (n m : ℕ) :
    (encPair encUnary encUnary (n, m))[2 * n + 1 + m]? = none := by
  change (MultiTapeTM.frame (List.replicate n true) ++ List.replicate m true)[2 * n + 1 + m]? = none
  rw [List.getElem?_eq_none_iff, List.length_append, length_frame, List.length_replicate,
    List.length_replicate]

private theorem encUnaryPair_length (n m : ℕ) :
    (encPair encUnary encUnary (n, m)).length = 2 * n + 1 + m := by
  change (MultiTapeTM.frame (List.replicate n true) ++ List.replicate m true).length = _
  rw [List.length_append, length_frame, List.length_replicate, List.length_replicate]

private theorem range_mul_flatten {α : Type*} (A B : ℕ) (hB : 0 < B) (F : ℕ → ℕ → List α) :
    ((List.range (A * B)).map fun idx ↦ F (idx / B) (idx % B)).flatten =
      ((List.range A).map fun i ↦ ((List.range B).map fun r ↦ F i r).flatten).flatten := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.flatten_append, ih,
      List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    congr 1
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    have hrB : r < B := List.mem_range.mp hr
    have hdiv : (A * B + r) / B = A := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hrB, Nat.add_zero]
    have hmod : (A * B + r) % B = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrB]
    simp only [Function.comp_apply, hdiv, hmod]

/-- Streaming a `rows (n, m) × n` matrix of `G`-elements encoded as `encList (encList (encGroup G))`
from unary pair input `encPair encUnary encUnary` in deterministic logspace, whenever `rows` is
polynomially bounded and both `rows` and `entry` run in linear binary workspace. -/
theorem computableInLogSpace_matrix_unary_pair (G : Type) [Fintype G]
    {rows : ℕ × ℕ → ℕ} {entry : (ℕ × ℕ) × (ℕ × ℕ) → G}
    (hrows : ComputableInSpace rows (encPair encNat encNat) encNat
      fun p ↦ (encPair encNat encNat p).length)
    (hrows_poly : ∃ c : ℕ, ∀ n m, rows (n, m) ≤ (n + m + 2) ^ c)
    (hentry : ComputableInSpace entry (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encGroup G)
      fun p ↦ (encPair (encPair encNat encNat) (encPair encNat encNat) p).length) :
    ComputableInLogSpace
      (fun nm : ℕ × ℕ ↦
        (List.range (rows nm)).map fun r ↦ (List.range nm.1).map fun j ↦ entry (nm, (r, j)))
      (encPair encUnary encUnary) (encList (encList (encGroup G))) := by
  let σ := (Bool × Bool) × ((ℕ × ℕ) × ℕ)
  let encS : σ ↪ List Bool :=
    encPair (encPair encBool encBool) (encPair (encPair encNat encNat) encNat)
  let chunk : ((ℕ × ℕ) × ℕ) → List Bool := fun p ↦
    let n := p.1.1
    let pos := p.2
    let r := pos / (n + 1)
    let j := pos % (n + 1)
    if j < n then framePref (MultiTapeTM.frame (encGroup G (entry (p.1, (r, j)))))
    else [false]
  let M : QueryMachine σ :=
    { init := ((false, false), ((0, 0), 0))
      query := fun s ↦
        if !s.1.1 then
          if !s.1.2 then 2 * s.2.1.1 else 2 * s.2.1.1 + 1 + s.2.1.2
        else 0
      next := fun p ↦
        if !p.1.1.1 then
          if !p.1.1.2 then
            if p.2 = some true then ((false, false), ((p.1.2.1.1 + 1, 0), 0))
            else ((false, true), ((p.1.2.1.1, 0), 0))
          else
            if p.2.isSome then ((false, true), ((p.1.2.1.1, p.1.2.1.2 + 1), 0))
            else ((true, false), ((p.1.2.1.1, p.1.2.1.2), 0))
        else
          ((true, false), ((p.1.2.1.1, p.1.2.1.2), p.1.2.2 + 1))
      emit := fun p ↦ if p.1.1.1 then chunk p.1.2 else []
      halted := fun s ↦ s.1.1 && decide (rows s.2.1 * (s.2.1.1 + 1) ≤ s.2.2)
      finish := fun _ ↦ [] }
  have hS_p := ComputableInSpace.fst (encPair encBool encBool)
    (encPair (encPair encNat encNat) encNat)
  have hS_d := ComputableInSpace.snd (encPair encBool encBool)
    (encPair (encPair encNat encNat) encNat)
  have hS_p1 := hS_p.fst'; have hS_p2 := hS_p.snd'
  have hS_nm := hS_d.fst'; have hS_pos := hS_d.snd'
  have hS_n := hS_nm.fst'; have hS_m := hS_nm.snd'
  have hquery : ComputableInSpace M.query encS encNat fun s ↦ (encS s).length := by
    have h2n := budget_natMul (budget_const 2) hS_n
    have h2n1m := budget_natAdd (budget_natSucc h2n) hS_m
    exact budget_ite (budget_boolNot hS_p1)
      (budget_ite (budget_boolNot hS_p2) h2n h2n1m) (budget_const 0)
  have hhalted : ComputableInSpace M.halted encS encBool fun s ↦ (encS s).length := by
    have hr := budget_comp_linear hrows hS_nm
    have htot := budget_natMul hr (budget_natSucc hS_n)
    exact budget_boolAnd' hS_p1 (budget_natLe htot hS_pos)
  have hfinish : ComputableInSpace M.finish encS encBits fun s ↦ (encS s).length :=
    budget_const []
  let encR := QueryMachine.encStateRead encS
  have hR_s := ComputableInSpace.fst encS (encOption encBool)
  have hR_b := ComputableInSpace.snd encS (encOption encBool)
  have hR_p1 := hR_s.fst'.fst'; have hR_p2 := hR_s.fst'.snd'
  have hR_nm := hR_s.snd'.fst'; have hR_pos := hR_s.snd'.snd'
  have hR_n := hR_nm.fst'; have hR_m := hR_nm.snd'
  have hnext : ComputableInSpace M.next encR encS fun p ↦ (encR p).length := by
    have hEqTrue : ComputableInSpace (fun p : σ × Option Bool ↦ decide (p.2 = some true))
        encR encBool fun p ↦ (encR p).length :=
      budget_finite (encC := encBool) (fun o : Option Bool ↦ decide (o = some true)) hR_b
    have hIsSome := budget_optionIsSome hR_b
    have hB1 : ComputableInSpace (fun p : σ × Option Bool ↦
        ((false, false), ((p.1.2.1.1 + 1, 0), 0))) encR encS fun p ↦ (encR p).length :=
      budget_prod (budget_prod (budget_const false) (budget_const false))
        (budget_prod (budget_prod (budget_natSucc hR_n) (budget_const 0)) (budget_const 0))
    have hB2 : ComputableInSpace (fun p : σ × Option Bool ↦
        ((false, true), ((p.1.2.1.1, 0), 0))) encR encS fun p ↦ (encR p).length :=
      budget_prod (budget_prod (budget_const false) (budget_const true))
        (budget_prod (budget_prod hR_n (budget_const 0)) (budget_const 0))
    have hB3 : ComputableInSpace (fun p : σ × Option Bool ↦
        ((false, true), ((p.1.2.1.1, p.1.2.1.2 + 1), 0))) encR encS fun p ↦ (encR p).length :=
      budget_prod (budget_prod (budget_const false) (budget_const true))
        (budget_prod (budget_prod hR_n (budget_natSucc hR_m)) (budget_const 0))
    have hB4 : ComputableInSpace (fun p : σ × Option Bool ↦
        ((true, false), ((p.1.2.1.1, p.1.2.1.2), 0))) encR encS fun p ↦ (encR p).length :=
      budget_prod (budget_prod (budget_const true) (budget_const false))
        (budget_prod (budget_prod hR_n hR_m) (budget_const 0))
    have hB5 : ComputableInSpace (fun p : σ × Option Bool ↦
        ((true, false), ((p.1.2.1.1, p.1.2.1.2), p.1.2.2 + 1))) encR encS
        fun p ↦ (encR p).length :=
      budget_prod (budget_prod (budget_const true) (budget_const false))
        (budget_prod (budget_prod hR_n hR_m) (budget_natSucc hR_pos))
    refine (budget_ite (budget_boolNot hR_p1)
      (budget_ite (budget_boolNot hR_p2) (budget_ite hEqTrue hB1 hB2) (budget_ite hIsSome hB3 hB4))
      hB5).of_enc_eq fun p ↦ ?_
    dsimp only [M]
    cases p.1.1.1 <;> cases p.1.1.2 <;> cases p.2 with
    | none => simp
    | some b => cases b <;> simp
  have hemit : ComputableInSpace M.emit encR encBits fun p ↦ (encR p).length := by
    have hnp1 := budget_natSucc hR_n
    have hrow := budget_natDiv hR_pos hnp1
    have hcol := budget_natMod hR_pos hnp1
    have harg := budget_prod hR_nm (budget_prod hrow hcol)
    have hval := budget_comp_linear hentry harg
    have hbits : ComputableInSpace (fun p : σ × Option Bool ↦
        framePref (MultiTapeTM.frame (encGroup G
          (entry (p.1.2.1, (p.1.2.2 / (p.1.2.1.1 + 1), p.1.2.2 % (p.1.2.1.1 + 1)))))))
        encR encBits fun p ↦ (encR p).length :=
      budget_finite (encC := encBits) (fun g : G ↦ framePref (MultiTapeTM.frame (encGroup G g)))
        hval
    have hchunk : ComputableInSpace (fun p : σ × Option Bool ↦ chunk p.1.2) encR encBits
        fun p ↦ (encR p).length :=
      (budget_ite (budget_natLt hcol hR_n) hbits (budget_const [false])).of_enc_eq fun p ↦ by
        dsimp only [chunk]
        by_cases h : p.1.2.2 % (p.1.2.1.1 + 1) < p.1.2.1.1 <;> simp [h]
    exact budget_ite hR_p1 hchunk (budget_const [])
  have hscan_n (nm : ℕ × ℕ) : ∀ t ≤ nm.1,
      M.run (encPair encUnary encUnary nm) t = ((false, false), ((t, 0), 0)) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.run_succ, ih (by omega)]
      simp only [QueryMachine.step, QueryMachine.read, M, Bool.not_false, ↓reduceIte]
      rw [encUnaryPair_getElem?_even nm.1 nm.2 t (by omega)]
      rfl
  have hscan_n_done (nm : ℕ × ℕ) :
      M.run (encPair encUnary encUnary nm) (nm.1 + 1) = ((false, true), ((nm.1, 0), 0)) := by
    rw [QueryMachine.run_succ, hscan_n nm nm.1 le_rfl]
    simp only [QueryMachine.step, QueryMachine.read, M, Bool.not_false, ↓reduceIte]
    rw [encUnaryPair_getElem?_end_n nm.1 nm.2]
    rfl
  have hscan_m (nm : ℕ × ℕ) : ∀ t ≤ nm.2,
      M.run (encPair encUnary encUnary nm) (nm.1 + 1 + t) = ((false, true), ((nm.1, t), 0)) := by
    intro t ht
    induction t with
    | zero => simpa using hscan_n_done nm
    | succ t ih =>
      rw [show nm.1 + 1 + (t + 1) = (nm.1 + 1 + t) + 1 by omega, QueryMachine.run_succ,
        ih (by omega)]
      simp only [QueryMachine.step, QueryMachine.read, M, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [encUnaryPair_getElem?_m nm.1 nm.2 t (by omega)]
      rfl
  have hscan_m_done (nm : ℕ × ℕ) :
      M.run (encPair encUnary encUnary nm) (nm.1 + nm.2 + 2) = ((true, false), (nm, 0)) := by
    rw [show nm.1 + nm.2 + 2 = (nm.1 + 1 + nm.2) + 1 by omega, QueryMachine.run_succ,
      hscan_m nm nm.2 le_rfl]
    simp only [QueryMachine.step, QueryMachine.read, M, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [encUnaryPair_getElem?_end_m nm.1 nm.2]
    rfl
  have hstream (nm : ℕ × ℕ) (t : ℕ) (ht : t ≤ rows nm * (nm.1 + 1)) :
      M.run (encPair encUnary encUnary nm) (nm.1 + nm.2 + 2 + t) = ((true, false), (nm, t)) := by
    induction t with
    | zero => simpa using hscan_m_done nm
    | succ t ih =>
      rw [show nm.1 + nm.2 + 2 + (t + 1) = (nm.1 + nm.2 + 2 + t) + 1 by omega,
        QueryMachine.run_succ, ih (by omega)]
      simp [QueryMachine.step, M, show ¬(rows nm * (nm.1 + 1) ≤ t) by omega]
  let time : ℕ × ℕ → ℕ := fun nm ↦ nm.1 + nm.2 + 2 + rows nm * (nm.1 + 1)
  have hhalt : ∀ nm, M.halted (M.run (encPair encUnary encUnary nm) (time nm)) = true := by
    intro nm
    rw [hstream nm _ le_rfl]
    simp [M]
  have hpre : ∀ nm, ∀ t < time nm,
      M.halted (M.run (encPair encUnary encUnary nm) t) = false := by
    intro nm t ht
    by_cases h1 : t ≤ nm.1
    · rw [hscan_n nm t h1]; rfl
    · by_cases h2 : t ≤ nm.1 + 1 + nm.2
      · rw [show t = nm.1 + 1 + (t - (nm.1 + 1)) by omega, hscan_m nm _ (by omega)]; rfl
      · dsimp only [time] at ht
        rw [show t = nm.1 + nm.2 + 2 + (t - (nm.1 + nm.2 + 2)) by omega,
          hstream nm _ (by omega)]
        simp only [M, Bool.true_and, decide_eq_false_iff_not, not_le]
        omega
  have hout : ∀ nm,
      encList (encList (encGroup G))
          ((List.range (rows nm)).map fun r ↦ (List.range nm.1).map fun j ↦ entry (nm, (r, j))) =
        M.output (encPair encUnary encUnary nm) (time nm) := by
    intro nm
    rw [QueryMachine.output]
    have hfin : M.finish (M.run (encPair encUnary encUnary nm) (time nm)) = [] := rfl
    rw [hfin, List.append_nil]
    have hnohalt : ((List.range (time nm)).map fun i ↦
        if M.halted (M.run (encPair encUnary encUnary nm) i) = true then []
        else M.emit (M.run (encPair encUnary encUnary nm) i,
          M.read (encPair encUnary encUnary nm) (M.run (encPair encUnary encUnary nm) i))) =
        (List.range (time nm)).map fun i ↦
          M.emit (M.run (encPair encUnary encUnary nm) i,
            M.read (encPair encUnary encUnary nm) (M.run (encPair encUnary encUnary nm) i)) := by
      refine List.map_congr_left fun i hi ↦ ?_
      rw [hpre nm i (List.mem_range.mp hi)]
      rfl
    rw [hnohalt]
    dsimp only [time]
    rw [List.range_add, List.map_append, List.flatten_append]
    have hpref_nil : ((List.range (nm.1 + nm.2 + 2)).map fun t ↦
        M.emit (M.run (encPair encUnary encUnary nm) t,
          M.read (encPair encUnary encUnary nm) (M.run (encPair encUnary encUnary nm) t))).flatten =
        [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      have ht_lt : t < nm.1 + nm.2 + 2 := List.mem_range.mp ht
      by_cases h1 : t ≤ nm.1
      · rw [hscan_n nm t h1]; rfl
      · rw [show t = nm.1 + 1 + (t - (nm.1 + 1)) by omega, hscan_m nm _ (by omega)]; rfl
    rw [hpref_nil, List.nil_append, List.map_map]
    have hstream_map : (List.range (rows nm * (nm.1 + 1))).map
        ((fun t ↦ M.emit (M.run (encPair encUnary encUnary nm) t,
          M.read (encPair encUnary encUnary nm) (M.run (encPair encUnary encUnary nm) t))) ∘
          (nm.1 + nm.2 + 2 + ·)) =
        (List.range (rows nm * (nm.1 + 1))).map fun pos ↦ chunk (nm, pos) := by
      refine List.map_congr_left fun pos hpos ↦ ?_
      simp only [Function.comp_apply]
      rw [hstream nm pos (List.mem_range.mp hpos).le]
      rfl
    rw [hstream_map]
    symm
    have hchunk_eq : ((List.range (rows nm * (nm.1 + 1))).map fun pos ↦ chunk (nm, pos)).flatten =
        ((List.range (rows nm)).map fun r ↦
          ((List.range (nm.1 + 1)).map fun j ↦
            if j < nm.1 then framePref (MultiTapeTM.frame (encGroup G (entry (nm, (r, j)))))
            else [false]).flatten).flatten :=
      range_mul_flatten (rows nm) (nm.1 + 1) (Nat.succ_pos _)
        (fun r j ↦ if j < nm.1 then framePref (MultiTapeTM.frame (encGroup G (entry (nm, (r, j)))))
          else [false])
    rw [hchunk_eq]
    change _ = (((List.range (rows nm)).map fun r ↦
      (List.range nm.1).map fun j ↦ entry (nm, (r, j))).flatMap
        (MultiTapeTM.frame ∘ encList (encGroup G)))
    rw [List.flatMap_map, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, List.range_succ, List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, lt_self_iff_false, ↓reduceIte,
      frame_eq_framePref_false, framePref_encList, List.map_map]
    congr 2
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply, List.mem_range.mp hj, ↓reduceIte]
  obtain ⟨cPoly, hcPoly⟩ := hrows_poly
  have hsize : ∃ C, ∀ nm, ∀ t ≤ time nm,
      (encS (M.run (encPair encUnary encUnary nm) t)).length ≤
        C * (Nat.log2 (encPair encUnary encUnary nm).length + 1) := by
    refine ⟨16 * (cPoly + 4), fun nm t ht ↦ ?_⟩
    set w := encPair encUnary encUnary nm
    have hw_len : w.length = 2 * nm.1 + 1 + nm.2 := encUnaryPair_length nm.1 nm.2
    have hcnt :
        (M.run w t).2.1.1 ≤ nm.1 ∧
        (M.run w t).2.1.2 ≤ nm.2 ∧
        (M.run w t).2.2 ≤ rows nm * (nm.1 + 1) := by
      by_cases h1 : t ≤ nm.1
      · rw [hscan_n nm t h1]; exact ⟨h1, Nat.zero_le _, Nat.zero_le _⟩
      · by_cases h2 : t ≤ nm.1 + 1 + nm.2
        · rw [show t = nm.1 + 1 + (t - (nm.1 + 1)) by omega, hscan_m nm _ (by omega)]
          dsimp only
          exact ⟨le_rfl, by omega, Nat.zero_le _⟩
        · dsimp only [time] at ht
          rw [show t = nm.1 + nm.2 + 2 + (t - (nm.1 + nm.2 + 2)) by omega,
            hstream nm _ (by omega)]
          dsimp only
          exact ⟨le_rfl, le_rfl, by omega⟩
    have hlen_nat : ∀ {a N : ℕ}, a ≤ N → (encNat a).length ≤ Nat.log2 N + 1 := by
      intro a N ha
      rw [encNat_apply, Nat.size_eq_bits_len]
      refine Nat.size_le.mpr ?_
      have hlt : N < 2 ^ (Nat.log2 N + 1) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · exact (Nat.log2_lt hN.ne').mp (Nat.lt_succ_self _)
      omega
    have hl1 : (encNat (M.run w t).2.1.1).length ≤ Nat.log2 w.length + 1 :=
      hlen_nat (hcnt.1.trans (by omega))
    have hl2 : (encNat (M.run w t).2.1.2).length ≤ Nat.log2 w.length + 1 :=
      hlen_nat (hcnt.2.1.trans (by omega))
    have hl3 : (encNat (M.run w t).2.2).length ≤ (cPoly + 1) * (Nat.log2 w.length + 2) := by
      have hw_lt : nm.1 + nm.2 + 2 ≤ 2 ^ (Nat.log2 w.length + 2) := by
        have hlt : w.length < 2 ^ (Nat.log2 w.length + 1) :=
          (Nat.log2_lt (by omega : w.length ≠ 0)).mp (Nat.lt_succ_self _)
        have h2 : 2 ^ (Nat.log2 w.length + 2) = 2 * 2 ^ (Nat.log2 w.length + 1) := by
          rw [pow_succ']
        omega
      have hpos_lt : rows nm * (nm.1 + 1) < 2 ^ ((cPoly + 1) * (Nat.log2 w.length + 2)) := by
        have hr : rows nm ≤ (nm.1 + nm.2 + 2) ^ cPoly := hcPoly nm.1 nm.2
        have hlt1 : rows nm * (nm.1 + 1) < (nm.1 + nm.2 + 2) ^ cPoly * (nm.1 + nm.2 + 2) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ hr)
            (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega)))
        rw [← pow_succ] at hlt1
        exact lt_of_lt_of_le hlt1
          ((Nat.pow_le_pow_left hw_lt _).trans (by rw [← pow_mul, mul_comm]))
      exact length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hcnt.2.2 hpos_lt)
    have hb1 : (encBool (M.run w t).1.1).length = 1 := rfl
    have hb2 : (encBool (M.run w t).1.2).length = 1 := rfl
    have hpair : (encS (M.run w t)).length =
        2 * (2 * (encBool (M.run w t).1.1).length + 1 + (encBool (M.run w t).1.2).length) + 1 +
          (2 * (2 * (encNat (M.run w t).2.1.1).length + 1 + (encNat (M.run w t).2.1.2).length) + 1 +
            (encNat (M.run w t).2.2).length) := by
      dsimp only [encS]
      rw [length_encPair, length_encPair, length_encPair, length_encPair]
    rw [hpair, hb1, hb2]
    have hlin : 12 + 4 * (Nat.log2 w.length + 1) + 2 * (Nat.log2 w.length + 1) +
        (cPoly + 1) * (Nat.log2 w.length + 2) ≤ 16 * (cPoly + 4) * (Nat.log2 w.length + 1) := by
      have h1 : (cPoly + 1) * (Nat.log2 w.length + 2) ≤
          2 * (cPoly + 1) * (Nat.log2 w.length + 1) := by
        have : Nat.log2 w.length + 2 ≤ 2 * (Nat.log2 w.length + 1) := by omega
        calc (cPoly + 1) * (Nat.log2 w.length + 2)
            ≤ (cPoly + 1) * (2 * (Nat.log2 w.length + 1)) := Nat.mul_le_mul_left _ this
          _ = 2 * (cPoly + 1) * (Nat.log2 w.length + 1) := by ring
      have h2 : 12 ≤ 12 * (Nat.log2 w.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h3 : (12 + 4 + 2 + 2 * (cPoly + 1)) * (Nat.log2 w.length + 1) ≤
          16 * (cPoly + 4) * (Nat.log2 w.length + 1) := Nat.mul_le_mul_right _ (by omega)
      linarith
    omega
  exact M.computableInLogSpace hquery hnext hemit hhalted hfinish time hhalt hpre hout hsize

end MatrixUnaryPair

/-! ### Explicit AMN Field Parameters and Logspace Entry Function -/

section AMNAlg

/-- Fixed prime `p = minFac (d! + 1)` coprime to `d` (used when `2 ≤ d`). -/
def amnPrime (d : ℕ) : ℕ :=
  Nat.minFac (d.factorial + 1)

theorem amnPrime_prime {d : ℕ} (hd : 2 ≤ d) : (amnPrime d).Prime := by
  unfold amnPrime
  have hfac : 2 ≤ d.factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ d.factorial := Nat.factorial_le hd
  exact Nat.minFac_prime (by omega)

theorem amnPrime_coprime {d : ℕ} (hd : 2 ≤ d) : Nat.Coprime (amnPrime d) d := by
  have hp : (amnPrime d).Prime := amnPrime_prime hd
  refine hp.coprime_iff_not_dvd.mpr fun hpd ↦ ?_
  have hdvd_fac : amnPrime d ∣ d.factorial :=
    Nat.dvd_factorial hp.pos (Nat.le_of_dvd (by omega) hpd)
  have hdvd_succ : amnPrime d ∣ d.factorial + 1 := Nat.minFac_dvd (d.factorial + 1)
  have hdvd1 : amnPrime d ∣ 1 := (Nat.dvd_add_right hdvd_fac).mp hdvd_succ
  exact hp.ne_one (Nat.dvd_one.mp hdvd1)

/-- Target field size lower bound for the Stepanov character-sum bound over `ℤ_d ^ n` with bias
`1 / m`. -/
def amnTarget (d n m : ℕ) : ℕ :=
  max (n + 1) (((16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m + 1) ^ 2)

/-- Multiplying step `(k, q) ↦ (k + r₀, q * p ^ r₀)` while `q < target`. -/
def amnParamStep (p r₀ target : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.2 < target then (st.1 + r₀, st.2 * p ^ r₀) else st

/-- Explicit computable parameters `(k, q)` with `k = r₀ * s`, `q = p ^ k ≥ amnTarget d n m`, and
`d ∣ q - 1`. -/
def amnParams (d n m : ℕ) : ℕ × ℕ :=
  let p := amnPrime d
  let r₀ := Nat.totient d
  let B := amnTarget d n m
  (amnParamStep p r₀ B)^[Nat.log 2 B + 1] (r₀, p ^ r₀)

/-- Single coordinate `∈ [0, d)` of sample `row ∈ [0, 2 * q)` at position `j < n` in the
symmetrized AMN space for `ℤ_d ^ n` (for `d ≥ 2`). -/
def amnCoord (d n m row j : ℕ) : ℕ :=
  let p := amnPrime d
  let pq := amnParams d n m
  let k := pq.1
  let q := pq.2
  let tail := leastIrredCode p k
  let g := leastPrimGenCode p k tail
  let x := if row < q then row else row - q
  let v := dlogModDCode p k tail g d (polySubCode p k x j)
  if row < q then v % d else (d - v % d) % d

/-- Unfolding equation for `amnCoord`. -/
theorem amnCoord_eq (d n m row j : ℕ) :
    amnCoord d n m row j =
      let p := amnPrime d
      let pq := amnParams d n m
      let k := pq.1
      let q := pq.2
      let tail := leastIrredCode p k
      let g := leastPrimGenCode p k tail
      let x := if row < q then row else row - q
      let v := dlogModDCode p k tail g d (polySubCode p k x j)
      if row < q then v % d else (d - v % d) % d := by
  rfl

private theorem amnParamStep_inv (p r₀ B : ℕ) (t : ℕ) :
    let st := (amnParamStep p r₀ B)^[t] (r₀, p ^ r₀)
    ∃ s ≤ t, st = (r₀ * (s + 1), p ^ (r₀ * (s + 1))) ∧
      (s = 0 ∨ p ^ (r₀ * s) < B) ∧
      (st.2 < B → s = t) := by
  induction t with
  | zero =>
    refine ⟨0, le_rfl, by simp, Or.inl rfl, fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨s, hs_le, hst, hprev, hlt_eq⟩ := ih
    rw [Function.iterate_succ_apply', hst, amnParamStep]
    by_cases hlt : p ^ (r₀ * (s + 1)) < B
    · simp only [hlt, ↓reduceIte]
      have hs_eq : s = t := hlt_eq (by rw [hst]; exact hlt)
      refine ⟨s + 1, by omega, ?_, Or.inr hlt, fun _ ↦ by omega⟩
      refine Prod.ext (by ring) ?_
      rw [← pow_add, show r₀ * (s + 1) + r₀ = r₀ * (s + 1 + 1) by ring]
    · simp only [hlt, ↓reduceIte]
      exact ⟨s, by omega, rfl, hprev, False.elim⟩

/-- Exact algebraic specification and `O((n * m) ^ 2)` upper bound for `amnParams d n m`. -/
theorem amnParams_spec {d : ℕ} (hd : 2 ≤ d) (n m : ℕ) :
    let p := amnPrime d
    let r₀ := Nat.totient d
    let k := (amnParams d n m).1
    let q := (amnParams d n m).2
    1 ≤ k ∧ r₀ ∣ k ∧ q = p ^ k ∧ amnTarget d n m ≤ q ∧
      q ≤ p ^ r₀ * amnTarget d n m ∧ d ∣ q - 1 := by
  intro p r₀ k q
  have hp_prime : p.Prime := amnPrime_prime hd
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hr1 : 1 ≤ r₀ := Nat.totient_pos.mpr (by omega)
  have hB1 : 1 ≤ amnTarget d n m := (Nat.succ_pos n).trans_le (le_max_left _ _)
  obtain ⟨s, hs_le, hst, hprev, hlt_eq⟩ :=
    amnParamStep_inv p r₀ (amnTarget d n m) (Nat.log 2 (amnTarget d n m) + 1)
  have hk_eq : k = r₀ * (s + 1) := congrArg Prod.fst hst
  have hq_eq : q = p ^ (r₀ * (s + 1)) := congrArg Prod.snd hst
  have hq_ge : amnTarget d n m ≤ q := by
    by_contra hlt
    push Not at hlt
    have hs_eq : s = Nat.log 2 (amnTarget d n m) + 1 :=
      hlt_eq (by change q < amnTarget d n m; exact hlt)
    have hpow2 : 2 ^ (Nat.log 2 (amnTarget d n m) + 1) ≤ q := by
      rw [hq_eq, hs_eq]
      calc 2 ^ (Nat.log 2 (amnTarget d n m) + 1)
          ≤ 2 ^ (r₀ * (Nat.log 2 (amnTarget d n m) + 1 + 1)) :=
            Nat.pow_le_pow_right zero_lt_two (by nlinarith)
        _ ≤ p ^ (r₀ * (Nat.log 2 (amnTarget d n m) + 1 + 1)) :=
            Nat.pow_le_pow_left hp2 _
    have hlt_B : amnTarget d n m < 2 ^ (Nat.log 2 (amnTarget d n m) + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two _
    omega
  have hq_le : q ≤ p ^ r₀ * amnTarget d n m := by
    rcases hprev with rfl | hprev_lt
    · rw [hq_eq, Nat.zero_add, mul_one]
      exact Nat.le_mul_of_pos_right _ hB1
    · rw [hq_eq, show r₀ * (s + 1) = r₀ + r₀ * s by ring, pow_add]
      exact Nat.mul_le_mul_left _ hprev_lt.le
  have hdvd : d ∣ q - 1 := by
    have hmod1 : p ^ r₀ ≡ 1 [MOD d] := Nat.ModEq.pow_totient (amnPrime_coprime hd)
    have hmod_k : p ^ (r₀ * (s + 1)) ≡ 1 [MOD d] := by
      rw [pow_mul]
      simpa [one_pow] using hmod1.pow (s + 1)
    rw [hq_eq]
    have hpos : 1 ≤ p ^ (r₀ * (s + 1)) := Nat.one_le_pow _ _ hp_prime.pos
    exact (Nat.modEq_iff_dvd' hpos).mp hmod_k.symm
  refine ⟨by rw [hk_eq]; nlinarith, ⟨s + 1, hk_eq⟩, by rw [hk_eq, hq_eq], hq_ge, hq_le, hdvd⟩

/-- Explicit quadratic size constant for `amnTarget d n m`. -/
theorem amnTarget_le_const_mul_sq (d n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    amnTarget d n m ≤ (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 * (n * m) ^ 2 := by
  unfold amnTarget
  have h1 : n + 1 ≤ (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 * (n * m) ^ 2 := by
    have hnm : n ≤ (n * m) ^ 2 :=
      (Nat.le_mul_of_pos_right n hm).trans (Nat.le_self_pow (by omega) (n * m))
    have hc : 2 ≤ (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 := by
      have : 3 ≤ 16 * (d + 1) ^ 3 * (d + 2) + 3 := by omega
      nlinarith
    nlinarith
  have h2 : ((16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m + 1) ≤
      (16 * (d + 1) ^ 3 * (d + 2) + 3) * (n * m) := by
    have hdn : d * n + 2 ≤ (d + 2) * n := by nlinarith
    have hmul1 : 16 * (d + 1) ^ 3 * (d * n + 2) ≤ 16 * (d + 1) ^ 3 * ((d + 2) * n) :=
      Nat.mul_le_mul_left _ hdn
    have hmul2 : (16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m ≤
        (16 * (d + 1) ^ 3 * (d + 2) + 2) * (n * m) := by
      have hsum : 16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n ≤
          (16 * (d + 1) ^ 3 * (d + 2) + 2) * n := by linarith
      calc (16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m
          ≤ ((16 * (d + 1) ^ 3 * (d + 2) + 2) * n) * m := Nat.mul_le_mul_right m hsum
        _ = (16 * (d + 1) ^ 3 * (d + 2) + 2) * (n * m) := by ring
    have h1le : 1 ≤ n * m := Nat.mul_pos hn hm
    linarith
  have h2sq : ((16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m + 1) ^ 2 ≤
      (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 * (n * m) ^ 2 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h2 2
  exact max_le h1 h2sq

/-- Polynomial upper bound on `2 * (amnParams d n m).2` for all `n, m : ℕ` (including `0`). -/
theorem amnRows_poly_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℕ, ∀ n m : ℕ, 2 * (amnParams d n m).2 ≤ (n + m + 2) ^ c := by
  let p := amnPrime d
  let r₀ := Nat.totient d
  let C0 := 2 * p ^ r₀ * (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 + 2
  refine ⟨C0 + 4, fun n m ↦ ?_⟩
  have hq := (amnParams_spec hd n m).2.2.2.2.1
  have ht_le :
      amnTarget d n m ≤ (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 * ((n + 1) * (m + 1)) ^ 2 := by
    have hmon : amnTarget d n m ≤ amnTarget d (n + 1) (m + 1) := by
      unfold amnTarget
      refine max_le_max (by omega) (Nat.pow_le_pow_left ?_ 2)
      have h1 : 16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n ≤
          16 * (d + 1) ^ 3 * (d * (n + 1) + 2) + 2 * (n + 1) := by
        have : d * n + 2 ≤ d * (n + 1) + 2 := by nlinarith
        have := Nat.mul_le_mul_left (16 * (d + 1) ^ 3) this
        omega
      have h2 := Nat.mul_le_mul h1 (Nat.le_add_right m 1)
      omega
    exact hmon.trans (amnTarget_le_const_mul_sq d (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m))
  have h2q : 2 * (amnParams d n m).2 ≤ C0 * ((n + 1) * (m + 1)) ^ 2 := by
    have h1 : 2 * (amnParams d n m).2 ≤ 2 * (p ^ r₀ * amnTarget d n m) := Nat.mul_le_mul_left 2 hq
    have h2 : 2 * p ^ r₀ * amnTarget d n m ≤
        2 * p ^ r₀ * ((16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 * ((n + 1) * (m + 1)) ^ 2) :=
      Nat.mul_le_mul_left (2 * p ^ r₀) ht_le
    have h3 : 2 * p ^ r₀ * (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 ≤ C0 := by dsimp only [C0]; omega
    calc 2 * (amnParams d n m).2
        ≤ 2 * (p ^ r₀ * amnTarget d n m) := h1
      _ = 2 * p ^ r₀ * amnTarget d n m := (mul_assoc _ _ _).symm
      _ ≤ 2 * p ^ r₀ * ((16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 * ((n + 1) * (m + 1)) ^ 2) := h2
      _ = (2 * p ^ r₀ * (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2) * ((n + 1) * (m + 1)) ^ 2 := by
          ring
      _ ≤ C0 * ((n + 1) * (m + 1)) ^ 2 := Nat.mul_le_mul_right _ h3
  have hC0 : C0 ≤ (n + m + 2) ^ C0 :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) C0)
  have hnm : ((n + 1) * (m + 1)) ^ 2 ≤ (n + m + 2) ^ 4 := by
    have h1 : (n + 1) * (m + 1) ≤ (n + m + 2) ^ 2 := by nlinarith
    calc ((n + 1) * (m + 1)) ^ 2 ≤ ((n + m + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (n + m + 2) ^ 4 := by ring
  calc 2 * (amnParams d n m).2
      ≤ C0 * ((n + 1) * (m + 1)) ^ 2 := h2q
    _ ≤ (n + m + 2) ^ C0 * (n + m + 2) ^ 4 := Nat.mul_le_mul hC0 hnm
    _ = (n + m + 2) ^ (C0 + 4) := (pow_add _ _ _).symm

/-- `amnTarget d (nf x) (mf x)` within a common space budget. -/
theorem budget_amnTarget (d : ℕ) {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {nf mf : α → ℕ} (hn : ComputableInSpace nf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ amnTarget d (nf x) (mf x)) encIn encNat Bs := by
  have h1 := budget_natSucc hn
  have hdn2 := budget_natAdd (budget_natMul (budget_const d) hn) (budget_const 2)
  have hterm := budget_natAdd (budget_natMul (budget_const (16 * (d + 1) ^ 3)) hdn2)
    (budget_natMul (budget_const 2) hn)
  have hsq := budget_natPow (budget_natSucc (budget_natMul hterm hm)) 2
  refine (budget_ite (budget_natLe h1 hsq) hsq h1).of_enc_eq fun x ↦ ?_
  dsimp only [amnTarget]
  congr 1
  by_cases h : nf x + 1 ≤ ((16 * (d + 1) ^ 3 * (d * nf x + 2) + 2 * nf x) * mf x + 1) ^ 2
  · simp [h]
  · simp [h]; omega

/-- `amnParams d (nf x) (mf x)` within a common space budget (for fixed `d ≥ 2`). -/
theorem budget_amnParams {d : ℕ} (hd : 2 ≤ d) {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {nf mf : α → ℕ} (hn : ComputableInSpace nf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ amnParams d (nf x) (mf x)) encIn (encPair encNat encNat) Bs := by
  let p := amnPrime d
  let r₀ := Nat.totient d
  have hp2 : 2 ≤ p := (amnPrime_prime hd).two_le
  have hr1 : 1 ≤ r₀ := Nat.totient_pos.mpr (by omega)
  let encB := encPair encNat encNat
  have hB_fn := budget_amnTarget d hn hm
  have hiters := budget_natSucc (budget_log2 hB_fn)
  have hctx_in := ComputableInSpace.fst encNat encB
  have hst := ComputableInSpace.snd encNat encB
  have hstep : ComputableInSpace (fun q : ℕ × (ℕ × ℕ) ↦ amnParamStep p r₀ q.1 q.2)
      (encPair encNat encB) encB fun q ↦ (encPair encNat encB q).length := by
    have hlt := budget_natLt hst.snd' hctx_in
    have hupd := budget_prod (budget_natAdd hst.fst' (budget_const r₀))
      (budget_natMul hst.snd' (budget_const (p ^ r₀)))
    refine (budget_ite hlt hupd hst).of_enc_eq fun q ↦ ?_
    dsimp only [amnParamStep, encB]
    by_cases h : q.2.2 < q.1 <;> simp [h]
  have hinit : ComputableInSpace (fun _ : α ↦ (r₀, p ^ r₀)) encIn encB Bs :=
    budget_prod (budget_const r₀) (budget_const (p ^ r₀))
  have hlen : ∀ x, ∀ t ≤ Nat.log 2 (amnTarget d (nf x) (mf x)) + 1,
      (encB ((amnParamStep p r₀ (amnTarget d (nf x) (mf x)))^[t] (r₀, p ^ r₀))).length ≤
        4 * ((r₀ + 1) * ((encNat (amnTarget d (nf x) (mf x))).length + 2) +
          (encNat (p ^ r₀)).length + 2) := by
    intro x t ht
    obtain ⟨s, hs_le, hst_eq, hprev, -⟩ :=
      amnParamStep_inv p r₀ (amnTarget d (nf x) (mf x)) t
    rw [hst_eq]
    have hB1 : 1 ≤ amnTarget d (nf x) (mf x) := (Nat.succ_pos _).trans_le (le_max_left _ _)
    have hlog_le :
        Nat.log 2 (amnTarget d (nf x) (mf x)) ≤ (encNat (amnTarget d (nf x) (mf x))).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact ((Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr (Nat.lt_size_self _)).le
    have h1_le : r₀ * (s + 1) ≤ r₀ * ((encNat (amnTarget d (nf x) (mf x))).length + 2) :=
      Nat.mul_le_mul_left r₀ (by omega)
    have hl1 : (encNat (r₀ * (s + 1))).length ≤
        r₀ * ((encNat (amnTarget d (nf x) (mf x))).length + 2) :=
      (Turing.MultiTapeTM.length_encNat_le_self _).trans h1_le
    have hq_le : p ^ (r₀ * (s + 1)) ≤ p ^ r₀ * amnTarget d (nf x) (mf x) := by
      rcases hprev with rfl | hprev_lt
      · rw [Nat.zero_add, mul_one]; exact Nat.le_mul_of_pos_right _ hB1
      · rw [show r₀ * (s + 1) = r₀ + r₀ * s by ring, pow_add]
        exact Nat.mul_le_mul_left _ hprev_lt.le
    have hmul_lt : p ^ r₀ * amnTarget d (nf x) (mf x) <
        2 ^ ((encNat (p ^ r₀)).length + (encNat (amnTarget d (nf x) (mf x))).length) := by
      have ha : p ^ r₀ < 2 ^ (encNat (p ^ r₀)).length := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self _
      have hb : amnTarget d (nf x) (mf x) < 2 ^ (encNat (amnTarget d (nf x) (mf x))).length := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self _
      rw [pow_add]
      exact Nat.mul_lt_mul'' ha hb
    have hl2 : (encNat (p ^ (r₀ * (s + 1)))).length ≤
        (encNat (p ^ r₀)).length + (encNat (amnTarget d (nf x) (mf x))).length :=
      length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hq_le hmul_lt)
    dsimp only [encB]; rw [length_encPair]; dsimp only
    have hrm : (r₀ + 1) * ((encNat (amnTarget d (nf x) (mf x))).length + 2) =
        r₀ * ((encNat (amnTarget d (nf x) (mf x))).length + 2) +
          ((encNat (amnTarget d (nf x) (mf x))).length + 2) := by ring
    omega
  obtain ⟨cB, hcB⟩ := hB_fn.length_le
  have hB_le : (fun x ↦ 4 * ((r₀ + 1) * ((encNat (amnTarget d (nf x) (mf x))).length + 2) +
      (encNat (p ^ r₀)).length + 2)) ≼ Bs :=
    ⟨4 * ((r₀ + 1) * (cB + 2) + (encNat (p ^ r₀)).length + 2), fun x ↦ by
      have := hcB x; dsimp only at *; nlinarith⟩
  exact budget_iterate_ctx hiters hB_fn hinit hstep hlen hB_le

/-- `amnCoord d (nf x) (mf x) (rowf x) (jf x)` within a common space budget (for fixed `d ≥ 2`). -/
theorem budget_amnCoord {d : ℕ} (hd : 2 ≤ d) {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {nf mf rowf jf : α → ℕ}
    (hn : ComputableInSpace nf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs)
    (hrow : ComputableInSpace rowf encIn encNat Bs)
    (hj : ComputableInSpace jf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ amnCoord d (nf x) (mf x) (rowf x) (jf x)) encIn encNat Bs := by
  let p := amnPrime d
  have hp2 : 2 ≤ p := (amnPrime_prime hd).two_le
  have hpq := budget_amnParams hd hn hm
  have hk := hpq.fst'
  have hq := hpq.snd'
  have hq_eq : ∀ x, (amnParams d (nf x) (mf x)).2 = p ^ (amnParams d (nf x) (mf x)).1 :=
    fun x ↦ (amnParams_spec hd (nf x) (mf x)).2.2.1
  have htail := budget_leastIrredCode_of_pow p hp2 hk hq hq_eq
  have hg := budget_leastPrimGenCode_of_pow p hp2 hk hq hq_eq htail
  have hlt := budget_natLt hrow hq
  have hx := budget_ite hlt hrow (budget_natSub hrow hq)
  have hsub := budget_polySubCode_of_pow p hp2 hk hq hq_eq hx hj
  have hv := budget_dlogModDCode_of_pow p hp2 hk hq hq_eq htail hg (budget_const d) hsub
  have hvmod := budget_natMod hv (budget_const d)
  have hneg := budget_natMod (budget_natSub (budget_const d) hvmod) (budget_const d)
  refine (budget_ite hlt hvmod hneg).of_enc_eq fun x ↦ ?_
  dsimp only [amnCoord, p]
  by_cases h : rowf x < (amnParams d (nf x) (mf x)).2 <;> simp [h]

end AMNAlg

/-! ### Stepanov Character-Sum Bias Analysis for `ℤ_d ^ n` -/

section StepanovBias

private theorem rootMultiplicity_prod_X_sub_C_pow {F : Type*} [Field F]
    {n : ℕ} (a : Fin n → F) (ha : Function.Injective a) (c : Fin n → ℕ) (i : Fin n) :
    Polynomial.rootMultiplicity (a i) (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)) ^ c j) =
      c i := by
  classical
  have hsplit : ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)) ^ c j =
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)) ^ c j) *
        (Polynomial.X - Polynomial.C (a i)) ^ c i := by
    rw [mul_comm, Finset.mul_prod_erase Finset.univ
      (fun j ↦ (Polynomial.X - Polynomial.C (a j)) ^ c j) (Finset.mem_univ i)]
  set Q : Polynomial F := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)) ^ c j
  have hQ_eval : Q.eval (a i) ≠ 0 := by
    dsimp only [Q]
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun h ↦ hji (ha h.symm)))
  have hQ_ne0 : Q ≠ 0 := fun h ↦ hQ_eval (by simp [h])
  have hQ_rm : Q.rootMultiplicity (a i) = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hroot ↦ absurd hroot hQ_eval
  rw [hsplit, Polynomial.rootMultiplicity_mul_X_sub_C_pow hQ_ne0, hQ_rm, zero_add]

private theorem rootMultiplicity_pow_eq {F : Type*} [Field F] (a : F) (h : Polynomial F)
    (hh : h ≠ 0) (ℓ : ℕ) :
    (h ^ ℓ).rootMultiplicity a = ℓ * h.rootMultiplicity a := by
  induction ℓ with
  | zero =>
    simp [Polynomial.rootMultiplicity_eq_zero_iff]
  | succ ℓ ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero ℓ hh) hh), ih]
    ring

private theorem natDegree_prod_X_sub_C_pow {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (c : Fin n → ℕ) :
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)) ^ c j).Monic ∧
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)) ^ c j).natDegree = ∑ j : Fin n, c j := by
  have hmon (j : Fin n) : ((Polynomial.X - Polynomial.C (a j)) ^ c j).Monic :=
    (Polynomial.monic_X_sub_C (a j)).pow (c j)
  have hdeg (j : Fin n) : ((Polynomial.X - Polynomial.C (a j)) ^ c j).natDegree = c j := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  refine ⟨Polynomial.monic_prod_of_monic _ _ (fun j _ ↦ hmon j), ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ hmon j)]
  exact Finset.sum_congr rfl fun j _ ↦ hdeg j

/-- Core Stepanov–Schmidt bias bound for the AMN sample family over
`Fin n → Multiplicative (ZMod d)` (`d ≥ 2`, `n ≥ 1`, `m ≥ 1`). -/
theorem amn_isEpsBiasedSpace {d : ℕ} [NeZero d] (hd : 2 ≤ d) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let p := amnPrime d
    let pq := amnParams d n m
    let k := pq.1
    let q := pq.2
    let tail := leastIrredCode p k
    let g := leastPrimGenCode p k tail
    let f : Fin q → (Fin n → Multiplicative (ZMod d)) :=
      fun x i ↦ Multiplicative.ofAdd
        ((dlogModDCode p k tail g d (polySubCode p k x.val i.val) : ℕ) : ZMod d)
    IsEpsBiasedSpace ((1 : ℝ) / m) (SymmetricMultiset.symmetrize f) := by
  intro p pq k q tail g f
  have hp_prime : p.Prime := amnPrime_prime hd
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨hk1, -, hq_pow, hq_ge, -, hd_dvd⟩ := amnParams_spec hd n m
  change 1 ≤ k at hk1
  change q = p ^ k at hq_pow
  change amnTarget d n m ≤ q at hq_ge
  change d ∣ q - 1 at hd_dvd
  have hn_lt_q : n < q := by
    have : n + 1 ≤ amnTarget d n m := le_max_left _ _
    omega
  have hq_pos : 0 < q := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
  have hB_le_q : ((16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m + 1) ^ 2 ≤ q :=
    (le_max_right (n + 1) _).trans hq_ge
  obtain ⟨-, hirr⟩ := leastIrredCode_spec p k hk1
  set P := codeMonic p k tail
  have : Fact (Irreducible P) := ⟨hirr⟩
  let e : Fin q ≃ AdjoinRoot P := (finCongr hq_pow).trans (adjoinRootCodeEquiv p k tail hk1)
  have : Fintype (AdjoinRoot P) := Fintype.ofEquiv (Fin q) e
  have hcardF : Fintype.card (AdjoinRoot P) = q := by
    rw [Fintype.card_congr e.symm, Fintype.card_fin]
  have he_apply (x : Fin q) : e x = AdjoinRoot.mk P (codePoly p k x.val) :=
    adjoinRootCodeEquiv_apply p k tail hk1 (finCongr hq_pow x)
  obtain ⟨hg1, hg_lt, hα_ne0, hα_surj⟩ := leastPrimGenCode_spec p k tail hk1 hirr
  set αg : AdjoinRoot P := AdjoinRoot.mk P (codePoly p k g)
  let ug : (AdjoinRoot P)ˣ := Units.mk0 αg hα_ne0
  have hug_ord : orderOf ug = q - 1 := by
    have hcard_u : Fintype.card (AdjoinRoot P)ˣ = q - 1 := by rw [Fintype.card_units, hcardF]
    have htop : Subgroup.zpowers ug = ⊤ := by
      rw [eq_top_iff]
      intro u _
      obtain ⟨t, -, ht⟩ := hα_surj (u : AdjoinRoot P) u.ne_zero
      refine Subgroup.mem_zpowers_iff.mpr ⟨(t : ℤ), ?_⟩
      apply Units.ext
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact ht
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun u ↦ htop ▸ Subgroup.mem_top u),
      Nat.card_eq_fintype_card, hcard_u]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (by omega)
  have hζ_pow (t : ℕ) : ζ ^ (t % d) = ζ ^ t := by
    have hdiv : t = d * (t / d) + t % d := (Nat.div_add_mod t d).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hdlog_mul (x y : AdjoinRoot P) (hx : x ≠ 0) (hy : y ≠ 0) :
      ζ ^ dlogModDCode p k tail g d (e.symm (x * y)).val =
        ζ ^ dlogModDCode p k tail g d (e.symm x).val *
          ζ ^ dlogModDCode p k tail g d (e.symm y).val := by
    have hx_ne : (e.symm x).val ≠ 0 := by
      intro h0
      apply hx
      have : x = e (e.symm x) := (e.apply_symm_apply x).symm
      rw [this, he_apply, h0, codePoly_zero_eq, map_zero]
    have hy_ne : (e.symm y).val ≠ 0 := by
      intro h0
      apply hy
      have : y = e (e.symm y) := (e.apply_symm_apply y).symm
      rw [this, he_apply, h0, codePoly_zero_eq, map_zero]
    have hxy_ne : (e.symm (x * y)).val ≠ 0 := by
      intro h0
      apply mul_ne_zero hx hy
      have : x * y = e (e.symm (x * y)) := (e.apply_symm_apply (x * y)).symm
      rw [this, he_apply, h0, codePoly_zero_eq, map_zero]
    have hx_lt : (e.symm x).val < p ^ k := hq_pow ▸ (e.symm x).isLt
    have hy_lt : (e.symm y).val < p ^ k := hq_pow ▸ (e.symm y).isLt
    have hxy_lt : (e.symm (x * y)).val < p ^ k := hq_pow ▸ (e.symm (x * y)).isLt
    obtain ⟨tx, -, htx_eq, htx_dl⟩ :=
      dlogModDCode_spec p k tail d (e.symm x).val hk1 hirr hx_ne hx_lt
    obtain ⟨ty, -, hty_eq, hty_dl⟩ :=
      dlogModDCode_spec p k tail d (e.symm y).val hk1 hirr hy_ne hy_lt
    obtain ⟨txy, -, htxy_eq, htxy_dl⟩ :=
      dlogModDCode_spec p k tail d (e.symm (x * y)).val hk1 hirr hxy_ne hxy_lt
    have htx' : αg ^ tx = x :=
      htx_eq.trans ((he_apply (e.symm x)).symm.trans (e.apply_symm_apply x))
    have hty' : αg ^ ty = y :=
      hty_eq.trans ((he_apply (e.symm y)).symm.trans (e.apply_symm_apply y))
    have htxy' : αg ^ txy = x * y :=
      htxy_eq.trans ((he_apply (e.symm (x * y))).symm.trans (e.apply_symm_apply (x * y)))
    have hu_eq : ug ^ (tx + ty) = ug ^ txy := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, pow_add]
      change αg ^ tx * αg ^ ty = αg ^ txy
      rw [htx', hty', htxy']
    have hdvd_diff : ((q - 1 : ℕ) : ℤ) ∣ (((tx + ty : ℕ) : ℤ) - (txy : ℤ)) := by
      rw [← hug_ord]
      have h1 : ug ^ (((tx + ty : ℕ) : ℤ) - (txy : ℤ)) = 1 := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, hu_eq, mul_inv_cancel]
      exact orderOf_dvd_iff_zpow_eq_one.mpr h1
    have hd_diff : (d : ℤ) ∣ (((tx + ty : ℕ) : ℤ) - (txy : ℤ)) :=
      (Int.natCast_dvd_natCast.mpr hd_dvd).trans hdvd_diff
    rw [htx_dl, hty_dl, htxy_dl, hζ_pow, hζ_pow, hζ_pow, ← pow_add]
    have hζ_zpow : ζ ^ (((tx + ty : ℕ) : ℤ) - (txy : ℤ)) = 1 := by
      obtain ⟨c, hc⟩ := hd_diff
      rw [hc, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
    have hz : ζ ^ ((tx + ty : ℕ) : ℤ) = ζ ^ (txy : ℤ) := by
      rw [zpow_sub₀ hζ_ne0] at hζ_zpow
      exact eq_of_div_eq_one hζ_zpow
    rw [zpow_natCast, zpow_natCast] at hz
    exact hz.symm
  let ψ₀ : MulChar (AdjoinRoot P) ℂ :=
    { toFun := fun x ↦ if x = 0 then 0 else ζ ^ dlogModDCode p k tail g d (e.symm x).val
      map_one' := by
        have h1_ne : (1 : AdjoinRoot P) ≠ 0 := one_ne_zero
        simp only [h1_ne, ↓reduceIte]
        have h1_eq : (e.symm 1).val = 1 := by
          have h1lt : 1 < q := by omega
          have he1 : e ⟨1, h1lt⟩ = 1 := by
            rw [he_apply, codePoly_one_eq p k (by omega) hp_prime.one_lt, map_one]
          have : e.symm 1 = ⟨1, h1lt⟩ := e.symm_apply_eq.mpr he1.symm
          exact congrArg Fin.val this
        rw [h1_eq]
        obtain ⟨t, -, ht_eq, ht_dl⟩ :=
          dlogModDCode_spec p k tail d 1 hk1 hirr one_ne_zero (by rw [← hq_pow]; omega)
        have ht_u : ug ^ t = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_one]
          rw [codePoly_one_eq p k (by omega) hp_prime.one_lt, map_one] at ht_eq
          exact ht_eq
        have hdvd_t : d ∣ t := hd_dvd.trans (hug_ord ▸ orderOf_dvd_of_pow_eq_one ht_u)
        rw [ht_dl, Nat.mod_eq_zero_of_dvd hdvd_t, pow_zero]
      map_mul' := fun x y ↦ by
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hy : y = 0
          · simp [hy]
          · simp only [mul_ne_zero hx hy, hx, hy, ↓reduceIte]
            exact hdlog_mul x y hx hy
      map_nonunit' := fun x hx ↦ by
        have hx0 : x = 0 := by
          by_contra hne; exact hx (isUnit_iff_ne_zero.mpr hne)
        simp [hx0] }
  have hψ₀_apply (x : AdjoinRoot P) (hx : x ≠ 0) :
      ψ₀ x = ζ ^ dlogModDCode p k tail g d (e.symm x).val := by
    change (if x = 0 then 0 else _) = _; simp [hx]
  have hψ₀_ord : orderOf ψ₀ = d := by
    have hpow_d : ψ₀ ^ d = 1 := by
      ext x
      rw [MulChar.pow_apply' ψ₀ (by omega), hψ₀_apply (x : AdjoinRoot P) x.ne_zero,
        ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, MulChar.one_apply x.isUnit]
    have hψ₀_g : ψ₀ αg = ζ := by
      rw [hψ₀_apply αg hα_ne0]
      have hg_sym : (e.symm αg).val = g := by
        have : e ⟨g, hq_pow ▸ hg_lt⟩ = αg := he_apply ⟨g, hq_pow ▸ hg_lt⟩
        exact congrArg Fin.val (e.symm_apply_eq.mpr this.symm)
      rw [hg_sym]
      obtain ⟨t, -, ht_eq, ht_dl⟩ := dlogModDCode_spec p k tail d g hk1 hirr (by omega) hg_lt
      have hu_eq : ug ^ t = ug := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val]
        exact ht_eq
      have hdvd_diff : ((q - 1 : ℕ) : ℤ) ∣ (t : ℤ) - 1 := by
        rw [← hug_ord]
        exact orderOf_dvd_iff_zpow_eq_one.mpr (by
          rw [zpow_sub, zpow_natCast, zpow_one, hu_eq, mul_inv_cancel])
      have hd_diff : (d : ℤ) ∣ (t : ℤ) - 1 :=
        (Int.natCast_dvd_natCast.mpr hd_dvd).trans hdvd_diff
      rw [ht_dl, hζ_pow]
      have hz : ζ ^ ((t : ℤ) - 1) = 1 := by
        obtain ⟨c, hc⟩ := hd_diff
        rw [hc, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
      rw [zpow_sub₀ (Complex.exp_ne_zero _), zpow_one, zpow_natCast] at hz
      exact eq_of_div_eq_one hz
    refine orderOf_eq_of_pow_and_pow_div_prime hpow_d fun ℓ hℓ hℓd hpow_div ↦ ?_
    have h1 := congrArg (fun χ : MulChar (AdjoinRoot P) ℂ ↦ χ αg) hpow_div
    have hpos_div : 0 < d / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓd) hℓ.pos
    rw [MulChar.pow_apply' ψ₀ hpos_div.ne', hψ₀_g,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hα_ne0)] at h1
    have hlt_d : d / ℓ < d := Nat.div_lt_self (by omega) hℓ.one_lt
    exact hζ.pow_ne_one_of_pos_of_lt hpos_div.ne' hlt_d h1
  refine isEpsBiasedSpace_symmetrize f fun χ hχ ↦ ?_
  have hcoe_prod (s : Finset (Fin n)) (fn : Fin n → Circle) :
      ((∏ i ∈ s, fn i : Circle) : ℂ) = ∏ i ∈ s, (fn i : ℂ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, ih]
  have hchar_coord (i : Fin n) :
      ∃ c < d, (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod d))) : ℂ) = ζ ^ c := by
    have h1d : (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod d)) :
        Fin n → Multiplicative (ZMod d)) ^ d = 1 := by
      rw [← Pi.mulSingle_pow]
      have hd0 : (Multiplicative.ofAdd (1 : ZMod d)) ^ d = 1 := by
        change Multiplicative.ofAdd ((d : ℕ) • (1 : ZMod d)) = 1
        simp [nsmul_eq_mul]
      rw [hd0, Pi.mulSingle_one]
    have hpow_c : (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod d)))) ^ d = 1 := by
      rw [← map_pow, h1d, map_one]
    have hpow : (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod d))) : ℂ) ^ d = 1 := by
      have h := congrArg (fun z : Circle ↦ (z : ℂ)) hpow_c
      simpa using h
    obtain ⟨c, hc_lt, hc_eq⟩ := hζ.eq_pow_of_pow_eq_one hpow
    exact ⟨c, hc_lt, hc_eq.symm⟩
  choose c hc_lt hc_eq using hchar_coord
  have hχ_eval (v : Fin n → Multiplicative (ZMod d)) :
      (χ v : ℂ) = ∏ i : Fin n, ζ ^ (c i * (Multiplicative.toAdd (v i)).val) := by
    have hv : v = ∏ i : Fin n, Pi.mulSingle i (v i) := (Finset.univ_prod_mulSingle v).symm
    conv_lhs => rw [hv]
    rw [map_prod, hcoe_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hvi : v i = (Multiplicative.ofAdd (1 : ZMod d)) ^ (Multiplicative.toAdd (v i)).val := by
      change v i = Multiplicative.ofAdd ((Multiplicative.toAdd (v i)).val • (1 : ZMod d))
      simp [nsmul_eq_mul]
    have hpow : χ (Pi.mulSingle i (v i)) =
        (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod d)))) ^
          (Multiplicative.toAdd (v i)).val := by
      conv_lhs => rw [hvi]
      rw [Pi.mulSingle_pow, map_pow]
    rw [hpow, Circle.coe_pow, hc_eq i, ← pow_mul]
  have hc_nontriv : ∃ i₀ : Fin n, 0 < c i₀ := by
    by_contra hall
    push Not at hall
    apply hχ
    refine DFunLike.ext _ _ fun v ↦ Subtype.ext ?_
    have h1 : (χ v : ℂ) = 1 := by
      rw [hχ_eval v]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi0 : c i = 0 := by have := hall i; omega
      simp [hi0]
    exact h1.trans (Circle.coe_one).symm
  obtain ⟨i₀, hi₀_pos⟩ := hc_nontriv
  let r : ℕ := Nat.gcd d (Finset.univ.gcd c)
  have hr_dvd_d : r ∣ d := Nat.gcd_dvd_left _ _
  have hr_dvd_c (i : Fin n) : r ∣ c i :=
    (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
  have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hr_lt_d : r < d := lt_of_le_of_lt (Nat.le_of_dvd hi₀_pos (hr_dvd_c i₀)) (hc_lt i₀)
  let eOrd : ℕ := d / r
  have heOrd_ge2 : 2 ≤ eOrd := by
    have hmul : r * eOrd = d := Nat.mul_div_cancel' hr_dvd_d
    by_contra hlt
    have : eOrd ≤ 1 := by omega
    nlinarith
  let c' : Fin n → ℕ := fun i ↦ c i / r
  have hc'_mul (i : Fin n) : r * c' i = c i := Nat.mul_div_cancel' (hr_dvd_c i)
  have hc'_pos : 1 ≤ c' i₀ := by
    have := hc'_mul i₀; nlinarith
  let ψ' : MulChar (AdjoinRoot P) ℂ := ψ₀ ^ r
  have hψ'_ord : orderOf ψ' = eOrd := by
    dsimp only [ψ', eOrd]
    rw [orderOf_pow' ψ₀ hr_pos.ne', hψ₀_ord, Nat.gcd_eq_right hr_dvd_d]
  let a : Fin n → AdjoinRoot P := fun i ↦ e ⟨i.val, lt_trans i.isLt hn_lt_q⟩
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    have hfin := e.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  let polyF : Polynomial (AdjoinRoot P) := ∏ i : Fin n, (Polynomial.X - Polynomial.C (a i)) ^ c' i
  obtain ⟨hF_monic, hF_deg⟩ := natDegree_prod_X_sub_C_pow a c'
  have hF_deg_pos : 1 ≤ polyF.natDegree := by
    rw [hF_deg]
    exact hc'_pos.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hF_deg_le : polyF.natDegree ≤ d * n := by
    rw [hF_deg]
    calc ∑ j : Fin n, c' j ≤ ∑ _j : Fin n, d :=
          Finset.sum_le_sum fun j _ ↦ (Nat.div_le_self (c j) r).trans (hc_lt j).le
      _ = n * d := by simp
      _ = d * n := Nat.mul_comm n d
  have hF_npow : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf ψ' →
      ¬∃ h : Polynomial (AdjoinRoot P), polyF = h ^ ℓ := by
    rintro ℓ hℓ hℓ_dvd ⟨h, hEq⟩
    have hh0 : h ≠ 0 := by
      intro h0
      have hF0 : polyF = 0 := by rw [hEq, h0, zero_pow hℓ.ne_zero]
      exact hF_monic.ne_zero hF0
    have hℓ_dvd_c' (i : Fin n) : ℓ ∣ c' i := by
      have hrm := rootMultiplicity_prod_X_sub_C_pow a ha_inj c' i
      change polyF.rootMultiplicity (a i) = c' i at hrm
      rw [hEq, rootMultiplicity_pow_eq (a i) h hh0 ℓ] at hrm
      exact ⟨h.rootMultiplicity (a i), hrm.symm⟩
    have hrℓ_dvd_c (i : Fin n) : r * ℓ ∣ c i := by
      obtain ⟨m, hm⟩ := hℓ_dvd_c' i
      exact ⟨m, by rw [← hc'_mul i, hm]; ring⟩
    have hrℓ_dvd_d : r * ℓ ∣ d := by
      rw [hψ'_ord] at hℓ_dvd
      obtain ⟨m, hm⟩ := hℓ_dvd
      exact ⟨m, by rw [← Nat.mul_div_cancel' hr_dvd_d, show d / r = eOrd from rfl, hm]; ring⟩
    have hrℓ_dvd_gcd : r * ℓ ∣ Finset.univ.gcd c :=
      Finset.dvd_gcd fun i _ ↦ hrℓ_dvd_c i
    have hrℓ_dvd_r : r * ℓ ∣ r := Nat.dvd_gcd hrℓ_dvd_d hrℓ_dvd_gcd
    have hle : r * ℓ ≤ r := Nat.le_of_dvd hr_pos hrℓ_dvd_r
    have := hℓ.two_le
    nlinarith
  have hstepanov := MultiplicativeShiftSum.norm_sum_mulChar_eval_le_stepanov
    (ψ := ψ') (f := polyF) (hψ'_ord ▸ heOrd_ge2) hF_monic hF_deg_pos hF_npow
  rw [hψ'_ord, hcardF, MultiplicativeShiftSum.stepanovCharConst_def] at hstepanov
  have hagree (x : Fin q) (hx : n ≤ x.val) :
      (χ (f x) : ℂ) = ψ' (polyF.eval (e x)) := by
    rw [hχ_eval (f x)]
    have hdiff_ne0 (i : Fin n) : e x - a i ≠ 0 := by
      intro h0
      have heq : e x = a i := sub_eq_zero.mp h0
      have hfin := e.injective heq
      have : x.val = i.val := congrArg Fin.val hfin
      omega
    rw [show ψ' (polyF.eval (e x)) = (ψ₀ (polyF.eval (e x))) ^ r from
      MulChar.pow_apply' ψ₀ hr_pos.ne' (polyF.eval (e x))]
    dsimp only [polyF]
    rw [Polynomial.eval_prod, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_pow,
      hψ₀_apply (e x - a i) (hdiff_ne0 i)]
    have hsym_sub : (e.symm (e x - a i)).val = polySubCode p k x.val i.val := by
      have hsub_lt : polySubCode p k x.val i.val < q := by
        have := polySubCode_lt p k x.val i.val; omega
      have he_sub : e ⟨polySubCode p k x.val i.val, hsub_lt⟩ = e x - a i := by
        rw [he_apply, codePoly_polySubCode, map_sub, ← he_apply x,
          ← he_apply ⟨i.val, lt_trans i.isLt hn_lt_q⟩]
      exact congrArg Fin.val (e.symm_apply_eq.mpr he_sub.symm)
    rw [hsym_sub]
    dsimp only [f]
    rw [toAdd_ofAdd, ZMod.val_natCast, ← pow_mul, ← pow_mul]
    have hmod_eq : ζ ^ (c i * (dlogModDCode p k tail g d (polySubCode p k x.val i.val) % d)) =
        ζ ^ (c i * dlogModDCode p k tail g d (polySubCode p k x.val i.val)) := by
      rw [mul_comm (c i), pow_mul, hζ_pow, ← pow_mul, mul_comm]
    rw [hmod_eq, ← hc'_mul i]
    congr 1; ring
  have hsum_eq : ∑ y : AdjoinRoot P, ψ' (polyF.eval y) = ∑ x : Fin q, ψ' (polyF.eval (e x)) :=
    (Fintype.sum_equiv e (fun x ↦ ψ' (polyF.eval (e x))) (fun y ↦ ψ' (polyF.eval y))
      (fun _ ↦ rfl)).symm
  have hdiff_le : ‖(∑ x : Fin q, (χ (f x) : ℂ)) - ∑ x : Fin q, ψ' (polyF.eval (e x))‖ ≤
      2 * (n : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ x : Fin q, ((χ (f x) : ℂ) - ψ' (polyF.eval (e x)))‖
        ≤ ∑ x : Fin q, ‖(χ (f x) : ℂ) - ψ' (polyF.eval (e x))‖ := norm_sum_le _ _
      _ ≤ ∑ x : Fin q, (if x.val < n then (2 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx : x.val < n
          · simp only [hx, ↓reduceIte]
            calc ‖(χ (f x) : ℂ) - ψ' (polyF.eval (e x))‖
                ≤ ‖(χ (f x) : ℂ)‖ + ‖ψ' (polyF.eval (e x))‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (by simp)
                  (MultiplicativeShiftSum.norm_mulChar_apply_le_one ψ' _)
              _ = 2 := by norm_num
          · simp only [hx, ↓reduceIte, hagree x (by omega), sub_self, norm_zero, le_refl]
      _ = 2 * (n : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard_lt : (Finset.univ.filter fun x : Fin q ↦ x.val < n).card = n := by
            have hbij : Finset.univ.filter (fun x : Fin q ↦ x.val < n) =
                (Finset.univ : Finset (Fin n)).map
                  ⟨fun i ↦ ⟨i.val, lt_trans i.isLt hn_lt_q⟩,
                    fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              constructor
              · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
              · rintro ⟨i, rfl⟩; exact i.isLt
            rw [hbij, Finset.card_map, Finset.card_fin]
          rw [hcard_lt]; ring
  have hsum_norm : ‖∑ x : Fin q, (χ (f x) : ℂ)‖ ≤
      (16 * ((d + 1 : ℕ) : ℝ) ^ 3 * ((d * n + 2 : ℕ) : ℝ) + 2 * (n : ℝ)) * Real.sqrt q := by
    have htri : ‖∑ x : Fin q, (χ (f x) : ℂ)‖ ≤
        ‖∑ x : Fin q, ψ' (polyF.eval (e x))‖ + 2 * (n : ℝ) := by
      have h1 := norm_add_le (∑ x : Fin q, ψ' (polyF.eval (e x)))
        ((∑ x : Fin q, (χ (f x) : ℂ)) - ∑ x : Fin q, ψ' (polyF.eval (e x)))
      rw [add_sub_cancel] at h1
      linarith
    have hstep2 : ‖∑ x : Fin q, ψ' (polyF.eval (e x))‖ ≤
        16 * ((d + 1 : ℕ) : ℝ) ^ 3 * ((d * n + 2 : ℕ) : ℝ) * Real.sqrt q := by
      rw [← hsum_eq]
      refine hstepanov.trans ?_
      have he_le : ((eOrd + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.div_le_self d r) 1
      have hdeg_r : ((polyF.natDegree + 2 : ℕ) : ℝ) ≤ ((d * n + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hF_deg_le 2
      have hpow3 : ((eOrd + 1 : ℕ) : ℝ) ^ 3 ≤ ((d + 1 : ℕ) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) he_le 3
      gcongr
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt q := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq_pos)
    have h2n : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * Real.sqrt q :=
      le_mul_of_one_le_right (by positivity) hsqrt_ge1
    linarith
  rw [Fintype.card_fin, norm_div, Complex.norm_natCast]
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hqR_pos
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ge : (16 * ((d + 1 : ℕ) : ℝ) ^ 3 * ((d * n + 2 : ℕ) : ℝ) + 2 * (n : ℝ)) * (m : ℝ) ≤
      Real.sqrt q := by
    have hcast : (((16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m + 1 : ℕ) : ℝ) ^ 2 ≤ (q : ℝ) := by
      exact_mod_cast hB_le_q
    have h1 : (((16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m + 1 : ℕ) : ℝ) ≤ Real.sqrt q :=
      Real.le_sqrt_of_sq_le hcast
    have h2 : (16 * ((d + 1 : ℕ) : ℝ) ^ 3 * ((d * n + 2 : ℕ) : ℝ) + 2 * (n : ℝ)) * (m : ℝ) ≤
        (((16 * (d + 1) ^ 3 * (d * n + 2) + 2 * n) * m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact h2.trans h1
  rw [div_le_div_iff₀ hqR_pos hmR_pos, one_mul]
  have hq_sq : (q : ℝ) = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (by positivity)).symm
  calc ‖∑ x : Fin q, (χ (f x) : ℂ)‖ * (m : ℝ)
      ≤ ((16 * ((d + 1 : ℕ) : ℝ) ^ 3 * ((d * n + 2 : ℕ) : ℝ) + 2 * (n : ℝ)) * Real.sqrt q) *
          (m : ℝ) := mul_le_mul_of_nonneg_right hsum_norm (by positivity)
    _ = ((16 * ((d + 1 : ℕ) : ℝ) ^ 3 * ((d * n + 2 : ℕ) : ℝ) + 2 * (n : ℝ)) * (m : ℝ)) *
          Real.sqrt q := by ring
    _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
    _ = (q : ℝ) := hq_sq.symm

end StepanovBias

end Papers.arxiv_0909_5313
