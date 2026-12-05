module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasco Manquinho, Joao Marques-Silva, Jordi
   Planes, "Algorithms for Weighted Boolean Optimization", arXiv:0903.0843,
   https://arxiv.org/abs/0903.0843. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import CslibFrontier.Logics.Propositional.PseudoBoolean
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Reification
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for MaxSAT, PBO, and Weighted Boolean Optimization

This module formalizes the foundational optimization frameworks from Sections 2 and 4 of
Manquinho, Marques-Silva, and Planes, *"Algorithms for Weighted Boolean Optimization"*
(`arXiv:0903.0843`), building directly on the canonical propositional CNF (`Cslib.Logic.PL.CNF`)
and pseudo-Boolean constraint (`Cslib.Logic.PL.PBConstr`, `Cslib.Logic.PL.VeriPB.Objective`)
carriers from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_0903_0843.WPMaxSAT`: Weighted Partial MaxSAT formulas (`main.tex` §2.1),
  specializing to plain MaxSAT (`WPMaxSAT.ofMaxSAT`), Partial MaxSAT (`WPMaxSAT.ofPartialMaxSAT`),
  and Weighted MaxSAT (`WPMaxSAT.ofWeightedMaxSAT`).
* `Papers.arxiv_0903_0843.PBO`: Pseudo-Boolean Optimization in normal form with nonnegative
  integer coefficients (`main.tex` §2.2, Equation `eq:pbo_definition`).
* `Papers.arxiv_0903_0843.WBO`: Weighted Boolean Optimization formulas with hard and weighted
  soft pseudo-Boolean constraints (`main.tex` §4).
* `Papers.arxiv_0903_0843.pbAtLeastOne`, `pbAtMostOne`, `pbEqualsOne`, `relaxPB`: native
  pseudo-Boolean cardinality and constraint-relaxation primitives (`main.tex` §4.1).

## Main results

* Equivalence between minimizing unsatisfied soft weight and maximizing satisfied soft weight
  for `WPMaxSAT` and `WBO`.
* Exactness of encoding hard clauses as heavy soft clauses (`WPMaxSAT.toWeightedMaxSAT_correct`,
  `main.tex` §2.1).
* Normal-form reduction of arbitrary integer-coefficient linear objectives to `PBO`
  (`main.tex` §2.2).
* Exact semantics of `pbAtLeastOne`, `pbAtMostOne`, `pbEqualsOne`, and `relaxPB`.
-/

public section

namespace Papers.arxiv_0903_0843

open Cslib.Logic.PL

/-! ### Variable-index helpers -/

/-- Upper bound strictly greater than every natural number in a list. -/
@[expose]
def listFreshVar (vs : List ℕ) : ℕ :=
  vs.foldr (fun v acc => max (v + 1) acc) 0

theorem lt_listFreshVar {v : ℕ} {vs : List ℕ} (hv : v ∈ vs) : v < listFreshVar vs := by
  induction vs with
  | nil => cases hv
  | cons x xs ih =>
    simp only [listFreshVar, List.foldr_cons]
    rcases List.mem_cons.1 hv with rfl | hxs
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih hxs) (Nat.le_max_right _ _)

theorem listFreshVar_append (xs ys : List ℕ) :
    listFreshVar (xs ++ ys) = max (listFreshVar xs) (listFreshVar ys) := by
  induction xs with
  | nil => simp [listFreshVar]
  | cons x xs ih =>
    simp only [List.cons_append, listFreshVar, List.foldr_cons] at ih ⊢
    rw [ih, Nat.max_assoc]

/-- `listFreshVar vs ≤ n` whenever every element of `vs` is strictly below `n`. -/
theorem listFreshVar_le_of_forall_lt {vs : List ℕ} {n : ℕ} (h : ∀ v ∈ vs, v < n) :
    listFreshVar vs ≤ n := by
  induction vs with
  | nil => simp [listFreshVar]
  | cons x xs ih =>
    simp only [listFreshVar, List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

/-! ### Weighted Partial MaxSAT (`main.tex` §2.1) -/

/-- A **Weighted Partial MaxSAT** formula consisting of hard clauses `hard` and weighted soft
clauses `soft`, where each pair `(ω, c)` assigns natural cost `c` to falsifying clause `ω`
(`main.tex` §2.1). -/
@[ext]
structure WPMaxSAT where
  /-- Hard clauses that every feasible assignment must satisfy. -/
  hard : CNF ℕ
  /-- Weighted soft clauses `(ω, c)`. -/
  soft : List (Clause ℕ × ℕ)
  deriving DecidableEq, Repr

namespace WPMaxSAT

/-- Plain (unweighted) MaxSAT formula embedded as a `WPMaxSAT` with no hard clauses and unit soft
weights (`main.tex` §2.1). -/
@[expose]
def ofMaxSAT (φ : CNF ℕ) : WPMaxSAT :=
  ⟨[], φ.map fun c => (c, 1)⟩

/-- Partial MaxSAT formula embedded as a `WPMaxSAT` with unit soft weights (`main.tex` §2.1). -/
@[expose]
def ofPartialMaxSAT (hard soft : CNF ℕ) : WPMaxSAT :=
  ⟨hard, soft.map fun c => (c, 1)⟩

@[simp]
theorem ofPartialMaxSAT_hard (hard soft : CNF ℕ) : (ofPartialMaxSAT hard soft).hard = hard :=
  rfl

@[simp]
theorem ofPartialMaxSAT_soft (hard soft : CNF ℕ) :
    (ofPartialMaxSAT hard soft).soft = soft.map fun c => (c, 1) :=
  rfl

/-- Weighted MaxSAT formula embedded as a `WPMaxSAT` with no hard clauses (`main.tex` §2.1). -/
@[expose]
def ofWeightedMaxSAT (soft : List (Clause ℕ × ℕ)) : WPMaxSAT :=
  ⟨[], soft⟩

/-- An assignment `σ` satisfies all hard clauses of `φ`. -/
@[expose]
def SatisfiesHard (φ : WPMaxSAT) (σ : ℕ → Bool) : Prop :=
  φ.hard.eval σ = true

theorem satisfiesHard_iff (φ : WPMaxSAT) (σ : ℕ → Bool) :
    φ.SatisfiesHard σ ↔ φ.hard.eval σ = true :=
  Iff.rfl

/-- An assignment `σ` satisfies all hard and all soft clauses of `φ`. -/
@[expose]
def SatisfiesAll (φ : WPMaxSAT) (σ : ℕ → Bool) : Prop :=
  φ.hard.eval σ = true ∧ ∀ p ∈ φ.soft, p.1.eval σ = true

/-- `φ` is feasible if its hard clauses are satisfiable. -/
@[expose]
def Feasible (φ : WPMaxSAT) : Prop :=
  ∃ σ, φ.SatisfiesHard σ

theorem feasible_iff (φ : WPMaxSAT) : φ.Feasible ↔ ∃ σ, φ.SatisfiesHard σ :=
  Iff.rfl

/-- Every soft clause of `φ` has strictly positive weight (`c > 0`). -/
@[expose]
def AllPosWeights (φ : WPMaxSAT) : Prop :=
  ∀ p ∈ φ.soft, 0 < p.2

/-- Total weight of all soft clauses in `φ`. -/
@[expose]
def totalWeight (φ : WPMaxSAT) : ℕ :=
  (φ.soft.map Prod.snd).sum

theorem totalWeight_ofPartialMaxSAT (hard soft : CNF ℕ) :
    (ofPartialMaxSAT hard soft).totalWeight = soft.length := by
  simp only [totalWeight, ofPartialMaxSAT, List.map_map]
  induction soft with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

/-- Total weight of soft clauses falsified by assignment `σ`. -/
@[expose]
def unsatCost (φ : WPMaxSAT) (σ : ℕ → Bool) : ℕ :=
  (φ.soft.map fun p => if p.1.eval σ = true then 0 else p.2).sum

theorem unsatCost_eq_sum (φ : WPMaxSAT) (σ : ℕ → Bool) :
    φ.unsatCost σ = (φ.soft.map fun p => if p.1.eval σ = true then 0 else p.2).sum :=
  rfl

/-- Total weight of soft clauses satisfied by assignment `σ`. -/
@[expose]
def satWeight (φ : WPMaxSAT) (σ : ℕ → Bool) : ℕ :=
  (φ.soft.map fun p => if p.1.eval σ = true then p.2 else 0).sum

/-- All variables occurring in hard or soft clauses of `φ`. -/
@[expose]
def vars (φ : WPMaxSAT) : List ℕ :=
  CNF.vars φ.hard ++ CNF.vars (φ.soft.map Prod.fst)

theorem mem_vars_iff (φ : WPMaxSAT) {v : ℕ} :
    v ∈ φ.vars ↔ v ∈ CNF.vars φ.hard ∨ v ∈ CNF.vars (φ.soft.map Prod.fst) := by
  simp [vars]

/-- Strictly fresh variable index above all variables in `φ`. -/
@[expose]
def freshVar (φ : WPMaxSAT) : ℕ :=
  listFreshVar φ.vars

/-- `σ` is an optimal assignment for `φ`: it satisfies all hard clauses and minimizes `unsatCost`
among all feasible assignments. -/
@[expose]
def IsOptimal (φ : WPMaxSAT) (σ : ℕ → Bool) : Prop :=
  φ.SatisfiesHard σ ∧ ∀ τ, φ.SatisfiesHard τ → φ.unsatCost σ ≤ φ.unsatCost τ

theorem isOptimal_iff (φ : WPMaxSAT) (σ : ℕ → Bool) :
    φ.IsOptimal σ ↔ φ.SatisfiesHard σ ∧ ∀ τ, φ.SatisfiesHard τ → φ.unsatCost σ ≤ φ.unsatCost τ :=
  Iff.rfl

/-- Minimum unsatisfied soft-clause cost over all hard-satisfying assignments (totalized as `0`
when infeasible; all theorems guard with `φ.Feasible`). -/
noncomputable def optCost (φ : WPMaxSAT) : ℕ :=
  sInf {k : ℕ | ∃ σ, φ.SatisfiesHard σ ∧ φ.unsatCost σ = k}

/-- When `φ` is infeasible, the totalized `optCost` equals `0`. -/
theorem optCost_eq_zero_of_not_feasible {φ : WPMaxSAT} (h : ¬ φ.Feasible) : φ.optCost = 0 := by
  have hempty : {k : ℕ | ∃ σ, φ.SatisfiesHard σ ∧ φ.unsatCost σ = k} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨σ, hσ, _⟩; exact h ⟨σ, hσ⟩
  simp [optCost, hempty]

theorem unsatCost_add_satWeight (φ : WPMaxSAT) (σ : ℕ → Bool) :
    φ.unsatCost σ + φ.satWeight σ = φ.totalWeight := by
  obtain ⟨h, s⟩ := φ
  simp only [unsatCost, satWeight, totalWeight]
  induction s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    cases p.1.eval σ <;> simp <;> omega

theorem unsatCost_le_totalWeight (φ : WPMaxSAT) (σ : ℕ → Bool) :
    φ.unsatCost σ ≤ φ.totalWeight := by
  have := φ.unsatCost_add_satWeight σ
  omega

theorem satWeight_le_totalWeight (φ : WPMaxSAT) (σ : ℕ → Bool) :
    φ.satWeight σ ≤ φ.totalWeight := by
  have := φ.unsatCost_add_satWeight σ
  omega

/-- Minimizing unsatisfied soft-clause weight is equivalent to maximizing satisfied soft-clause
weight (`main.tex` §2.1, L127-129 and L150-152). -/
theorem isOptimal_iff_max_satWeight (φ : WPMaxSAT) (σ : ℕ → Bool) :
    φ.IsOptimal σ ↔
      φ.SatisfiesHard σ ∧ ∀ τ, φ.SatisfiesHard τ → φ.satWeight τ ≤ φ.satWeight σ := by
  constructor <;> rintro ⟨hσ, hopt⟩ <;> refine ⟨hσ, fun τ hτ => ?_⟩
  · have h1 := φ.unsatCost_add_satWeight σ
    have h2 := φ.unsatCost_add_satWeight τ
    have h3 := hopt τ hτ
    omega
  · have h1 := φ.unsatCost_add_satWeight σ
    have h2 := φ.unsatCost_add_satWeight τ
    have h3 := hopt τ hτ
    omega

theorem unsatCost_ofMaxSAT (φ : CNF ℕ) (σ : ℕ → Bool) :
    (ofMaxSAT φ).unsatCost σ = φ.countUnsat σ := by
  simp only [ofMaxSAT, unsatCost, CNF.countUnsat, List.map_map]
  induction φ with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.countP_cons]
    cases c.eval σ
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ih]; omega
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, zero_add, add_zero, ih]

theorem unsatCost_ofPartialMaxSAT (hard soft : CNF ℕ) (σ : ℕ → Bool) :
    (ofPartialMaxSAT hard soft).unsatCost σ = soft.countUnsat σ := by
  simpa [ofPartialMaxSAT, ofMaxSAT, unsatCost] using unsatCost_ofMaxSAT soft σ

theorem unsatCost_eq_zero_of_satisfiesAll {φ : WPMaxSAT} {σ : ℕ → Bool}
    (h : φ.SatisfiesAll σ) : φ.unsatCost σ = 0 := by
  obtain ⟨_, hs⟩ := h
  simp only [unsatCost]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  simp [hs p hp]

theorem satisfiesAll_of_unsatCost_eq_zero {φ : WPMaxSAT} {σ : ℕ → Bool}
    (hpos : φ.AllPosWeights) (hh : φ.SatisfiesHard σ) (hc : φ.unsatCost σ = 0) :
    φ.SatisfiesAll σ := by
  refine ⟨hh, fun p hp => ?_⟩
  by_contra hne
  have hmem : (if p.1.eval σ = true then 0 else p.2) ∈
      φ.soft.map (fun q => if q.1.eval σ = true then 0 else q.2) :=
    List.mem_map.2 ⟨p, hp, rfl⟩
  have hle := List.le_sum_of_mem hmem
  have hppos := hpos p hp
  simp only [hne, ↓reduceIte] at hle
  unfold unsatCost at hc
  omega

theorem exists_isOptimal_of_feasible {φ : WPMaxSAT} (hf : φ.Feasible) :
    ∃ σ, φ.IsOptimal σ ∧ φ.unsatCost σ = φ.optCost := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ σ, φ.SatisfiesHard σ ∧ φ.unsatCost σ = k}
  have hne : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := hf
    exact ⟨φ.unsatCost σ, σ, hσ, rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  obtain ⟨σ, hσ, heq⟩ := hmem
  refine ⟨σ, ⟨hσ, fun τ hτ => ?_⟩, heq⟩
  rw [heq]
  exact Nat.sInf_le ⟨τ, hτ, rfl⟩

theorem optCost_le_unsatCost {φ : WPMaxSAT} {σ : ℕ → Bool} (hσ : φ.SatisfiesHard σ) :
    φ.optCost ≤ φ.unsatCost σ :=
  Nat.sInf_le ⟨σ, hσ, rfl⟩

theorem optCost_eq_of_isOptimal {φ : WPMaxSAT} {σ : ℕ → Bool} (hopt : φ.IsOptimal σ) :
    φ.optCost = φ.unsatCost σ := by
  refine le_antisymm (optCost_le_unsatCost hopt.1) ?_
  obtain ⟨τ, hτopt, hτeq⟩ := exists_isOptimal_of_feasible ⟨σ, hopt.1⟩
  rw [← hτeq]
  exact hopt.2 τ hτopt.1

theorem optCost_eq_zero_of_satisfiesAll {φ : WPMaxSAT} {σ : ℕ → Bool}
    (h : φ.SatisfiesAll σ) : φ.optCost = 0 :=
  Nat.eq_zero_of_le_zero ((optCost_le_unsatCost h.1).trans (unsatCost_eq_zero_of_satisfiesAll h).le)

theorem satisfiesHard_congr {φ : WPMaxSAT} {σ τ : ℕ → Bool}
    (h : ∀ v ∈ φ.hard.vars, σ v = τ v) : φ.SatisfiesHard σ ↔ φ.SatisfiesHard τ := by
  simp only [SatisfiesHard, CNF.eval_congr h]

theorem unsatCost_congr {φ : WPMaxSAT} {σ τ : ℕ → Bool}
    (h : ∀ v ∈ CNF.vars (φ.soft.map Prod.fst), σ v = τ v) :
    φ.unsatCost σ = φ.unsatCost τ := by
  obtain ⟨hd, sf⟩ := φ
  simp only [unsatCost]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hce : p.1.eval σ = p.1.eval τ := by
    have h1 : CNF.eval σ [p.1] = CNF.eval τ [p.1] := by
      refine CNF.eval_congr fun v hv => h v ?_
      rw [CNF.mem_vars] at hv ⊢
      obtain ⟨c, hc, b, hmem⟩ := hv
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨p.1, List.mem_map.2 ⟨p, hp, rfl⟩, b, hmem⟩
    simpa [CNF.eval_cons, CNF.eval_nil] using h1
  rw [hce]

/-- Encoding hard clauses as heavy soft clauses of weight `M` (`main.tex` §2.1, L159-162). -/
@[expose]
def toWeightedMaxSAT (φ : WPMaxSAT) (M : ℕ) : WPMaxSAT :=
  ⟨[], φ.hard.map (fun c => (c, M)) ++ φ.soft⟩

theorem unsatCost_toWeightedMaxSAT (φ : WPMaxSAT) (M : ℕ) (σ : ℕ → Bool) :
    (φ.toWeightedMaxSAT M).unsatCost σ = M * φ.hard.countUnsat σ + φ.unsatCost σ := by
  simp only [toWeightedMaxSAT, unsatCost, List.map_append, List.sum_append]
  congr 1
  simp only [CNF.countUnsat, List.map_map]
  induction φ.hard with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.countP_cons]
    cases c.eval σ
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ih, Nat.mul_add]; ring
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, zero_add, add_zero, ih]

/-- **Hard-clause weight encoding correctness (`main.tex` §2.1, L159-162):**
When `φ` is feasible and `M > φ.totalWeight`, replacing hard clauses with weighted soft clauses
of weight `M` preserves both the exact optimal cost and the set of optimal assignments. -/
theorem toWeightedMaxSAT_correct {φ : WPMaxSAT} {M : ℕ}
    (hf : φ.Feasible) (hM : φ.totalWeight < M) :
    (φ.toWeightedMaxSAT M).optCost = φ.optCost ∧
      ∀ σ, (φ.toWeightedMaxSAT M).IsOptimal σ ↔ φ.IsOptimal σ := by
  have hhard_iff : ∀ σ, φ.SatisfiesHard σ ↔ φ.hard.countUnsat σ = 0 :=
    fun σ => (CNF.countUnsat_eq_zero_iff).symm
  have hopt_iff : ∀ σ, (φ.toWeightedMaxSAT M).IsOptimal σ ↔ φ.IsOptimal σ := by
    intro σ
    constructor
    · rintro ⟨_, hmin⟩
      obtain ⟨σ₀, hσ₀⟩ := hf
      have h0le : (φ.toWeightedMaxSAT M).unsatCost σ ≤ (φ.toWeightedMaxSAT M).unsatCost σ₀ :=
        hmin σ₀ (by simp [toWeightedMaxSAT, SatisfiesHard])
      rw [unsatCost_toWeightedMaxSAT, unsatCost_toWeightedMaxSAT,
        (hhard_iff σ₀).1 hσ₀, Nat.mul_zero, Nat.zero_add] at h0le
      have hσ_hard : φ.hard.countUnsat σ = 0 := by
        by_contra hne
        have hpos : 1 ≤ φ.hard.countUnsat σ := Nat.pos_of_ne_zero hne
        have hle : M ≤ M * φ.hard.countUnsat σ := Nat.le_mul_of_pos_right M hpos
        have htot := φ.unsatCost_le_totalWeight σ₀
        omega
      refine ⟨(hhard_iff σ).2 hσ_hard, fun τ hτ => ?_⟩
      have hle := hmin τ (by simp [toWeightedMaxSAT, SatisfiesHard])
      rw [unsatCost_toWeightedMaxSAT, unsatCost_toWeightedMaxSAT, hσ_hard,
        (hhard_iff τ).1 hτ] at hle
      simpa using hle
    · rintro ⟨hσ, hmin⟩
      refine ⟨by simp [toWeightedMaxSAT, SatisfiesHard], fun τ _ => ?_⟩
      rw [unsatCost_toWeightedMaxSAT, unsatCost_toWeightedMaxSAT, (hhard_iff σ).1 hσ,
        Nat.mul_zero, Nat.zero_add]
      by_cases hτ : φ.hard.countUnsat τ = 0
      · rw [hτ, Nat.mul_zero, Nat.zero_add]
        exact hmin τ ((hhard_iff τ).2 hτ)
      · have hpos : 1 ≤ φ.hard.countUnsat τ := Nat.pos_of_ne_zero hτ
        have hle : M ≤ M * φ.hard.countUnsat τ := Nat.le_mul_of_pos_right M hpos
        have htot := φ.unsatCost_le_totalWeight σ
        omega
  refine ⟨?_, hopt_iff⟩
  obtain ⟨σ, hσopt, hσeq⟩ := exists_isOptimal_of_feasible hf
  have hσw : (φ.toWeightedMaxSAT M).IsOptimal σ := (hopt_iff σ).2 hσopt
  rw [optCost_eq_of_isOptimal hσw, unsatCost_toWeightedMaxSAT, (hhard_iff σ).1 hσopt.1,
    Nat.mul_zero, Nat.zero_add, hσeq]

end WPMaxSAT

/-! ### Pseudo-Boolean Optimization (`main.tex` §2.2, Equation `eq:pbo_definition`) -/

/-- A **Pseudo-Boolean Optimization (PBO)** instance in normal form (`main.tex` §2.2,
Equation `eq:pbo_definition`): minimize `∑ (x, c) ∈ objective, c * x` subject to
`∀ C ∈ constraints, C.Holds σ`, with nonnegative coefficients `c ∈ ℕ`. -/
@[ext]
structure PBO where
  /-- Pseudo-Boolean constraints `∑ a_ij l_j ≥ b_i` in normal form (`a_ij, b_i ∈ ℕ`). -/
  constraints : List PBConstr
  /-- Linear objective terms `(x_j, c_j)` with nonnegative weights `c_j ∈ ℕ`. -/
  objective : List (ℕ × ℕ)
  deriving DecidableEq, Repr

namespace PBO

/-- An assignment `σ` satisfies all constraints of a PBO instance `P`. -/
@[expose]
def Satisfies (P : PBO) (σ : ℕ → Bool) : Prop :=
  ∀ c ∈ P.constraints, c.Holds σ

theorem satisfies_iff (P : PBO) (σ : ℕ → Bool) :
    P.Satisfies σ ↔ ∀ c ∈ P.constraints, c.Holds σ :=
  Iff.rfl

/-- `P` is feasible if some assignment satisfies all its constraints. -/
@[expose]
def Feasible (P : PBO) : Prop :=
  ∃ σ, P.Satisfies σ

/-- Objective value `∑ c_j · x_j` of assignment `σ` on `P`. -/
@[expose]
def objVal (P : PBO) (σ : ℕ → Bool) : ℕ :=
  (P.objective.map fun t => t.2 * (σ t.1).toNat).sum

theorem objVal_eq_sum (P : PBO) (σ : ℕ → Bool) :
    P.objVal σ = (P.objective.map fun t => t.2 * (σ t.1).toNat).sum :=
  rfl

/-- Bridge from `PBO.objective` to `Cslib.Logic.PL.VeriPB.Objective`. -/
@[expose]
def toVeriPBObjective (P : PBO) : VeriPB.Objective :=
  ⟨P.objective.map fun t => (t.1, (t.2 : ℤ)), 0⟩

theorem eval_toVeriPBObjective (P : PBO) (σ : ℕ → Bool) :
    P.toVeriPBObjective.eval σ = (P.objVal σ : ℤ) := by
  simp only [toVeriPBObjective, VeriPB.Objective.eval, add_zero, objVal]
  induction P.objective with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, PBConstr.linVal_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]

/-- All variables occurring in constraints or objective of `P`. -/
@[expose]
def vars (P : PBO) : List ℕ :=
  P.constraints.flatMap PBConstr.vars ++ P.objective.map Prod.fst

/-- Strictly fresh variable index above all variables in `P`. -/
@[expose]
def freshVar (P : PBO) : ℕ :=
  listFreshVar P.vars

/-- `σ` is an optimal solution of `P`. -/
@[expose]
def IsOptimal (P : PBO) (σ : ℕ → Bool) : Prop :=
  P.Satisfies σ ∧ ∀ τ, P.Satisfies τ → P.objVal σ ≤ P.objVal τ

theorem isOptimal_iff (P : PBO) (σ : ℕ → Bool) :
    P.IsOptimal σ ↔ P.Satisfies σ ∧ ∀ τ, P.Satisfies τ → P.objVal σ ≤ P.objVal τ :=
  Iff.rfl

/-- Optimal objective value of `P` (guarded by `P.Feasible` in all theorems). -/
noncomputable def optVal (P : PBO) : ℕ :=
  sInf {k : ℕ | ∃ σ, P.Satisfies σ ∧ P.objVal σ = k}

/-- When `P` is infeasible, the totalized `optVal` equals `0`. -/
theorem optVal_eq_zero_of_not_feasible {P : PBO} (h : ¬ P.Feasible) : P.optVal = 0 := by
  have hempty : {k : ℕ | ∃ σ, P.Satisfies σ ∧ P.objVal σ = k} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨σ, hσ, _⟩; exact h ⟨σ, hσ⟩
  simp [optVal, hempty]

theorem exists_isOptimal_of_feasible {P : PBO} (hf : P.Feasible) :
    ∃ σ, P.IsOptimal σ ∧ P.objVal σ = P.optVal := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ σ, P.Satisfies σ ∧ P.objVal σ = k}
  have hne : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := hf
    exact ⟨P.objVal σ, σ, hσ, rfl⟩
  obtain ⟨σ, hσ, heq⟩ := Nat.sInf_mem hne
  refine ⟨σ, ⟨hσ, fun τ hτ => ?_⟩, heq⟩
  rw [heq]
  exact Nat.sInf_le ⟨τ, hτ, rfl⟩

theorem optVal_le_objVal {P : PBO} {σ : ℕ → Bool} (hσ : P.Satisfies σ) :
    P.optVal ≤ P.objVal σ :=
  Nat.sInf_le ⟨σ, hσ, rfl⟩

theorem optVal_eq_of_isOptimal {P : PBO} {σ : ℕ → Bool} (hopt : P.IsOptimal σ) :
    P.optVal = P.objVal σ := by
  refine le_antisymm (optVal_le_objVal hopt.1) ?_
  obtain ⟨τ, hτopt, hτeq⟩ := exists_isOptimal_of_feasible ⟨σ, hopt.1⟩
  rw [← hτeq]
  exact hopt.2 τ hτopt.1

theorem satisfies_congr {P : PBO} {σ τ : ℕ → Bool}
    (h : ∀ v ∈ P.constraints.flatMap PBConstr.vars, σ v = τ v) :
    P.Satisfies σ ↔ P.Satisfies τ := by
  refine forall₂_congr fun c hc => PBConstr.holds_congr fun t ht => h _ ?_
  exact List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨t, ht, rfl⟩⟩

theorem objVal_congr {P : PBO} {σ τ : ℕ → Bool}
    (h : ∀ v ∈ P.objective.map Prod.fst, σ v = τ v) :
    P.objVal σ = P.objVal τ := by
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [h t.1 (List.mem_map.2 ⟨t, ht, rfl⟩)]

/-- Normal-form reduction of a general integer-coefficient objective `VeriPB.Objective`
(`main.tex` §2.2, L201-203): negative terms `(-w) x` become `w (1 - x) = w ¬x` shifted by `-w`,
so `f.eval σ = ∑ (l, w) ∈ normalTerms, w * l.eval σ + offset`. -/
@[expose]
def normalizeObjectiveTerms (f : VeriPB.Objective) : List (ℕ × Literal ℕ) :=
  f.lin.filterMap PBConstr.entryTerm

/-- Constant offset relating `VeriPB.Objective.eval` to its nonnegative literal sum. -/
@[expose]
def normalizeObjectiveOffset (f : VeriPB.Objective) : ℤ :=
  f.const - (PBConstr.negMass f.lin : ℤ)

/-- Every integer linear objective `∑ c_j x_j + k` equals a nonnegative literal sum plus a
constant offset (`main.tex` §2.2, L201-203). -/
theorem veriPBObjective_eq_nonneg_lhs_add_offset (f : VeriPB.Objective) (σ : ℕ → Bool) :
    f.eval σ = (PBConstr.lhs σ (normalizeObjectiveTerms f) : ℤ) + normalizeObjectiveOffset f := by
  have h := PBConstr.lhs_fromLinear σ f.lin 0
  simp only [PBConstr.fromLinear] at h
  simp only [VeriPB.Objective.eval, normalizeObjectiveTerms, normalizeObjectiveOffset]
  omega

end PBO

/-! ### Native Pseudo-Boolean Cardinality & Relaxation Primitives (`main.tex` §4.1) -/

/-- Native pseudo-Boolean `AtLeast1` constraint `∑_{r ∈ rs} r ≥ 1`. -/
@[expose]
def pbAtLeastOne (rs : List ℕ) : PBConstr :=
  ⟨rs.map fun r => (1, (r, true)), 1⟩

/-- Native pseudo-Boolean `AtMost1` constraint `∑_{r ∈ rs} r ≤ 1`, in normal form
`∑_{r ∈ rs} ¬r ≥ |rs| - 1` (`main.tex` §4.1, Equation `eq:wbo_unsat_core_relax`). -/
@[expose]
def pbAtMostOne (rs : List ℕ) : PBConstr :=
  ⟨rs.map fun r => (1, (r, false)), rs.length - 1⟩

/-- Native pseudo-Boolean `Equals1` constraint `∑_{r ∈ rs} r = 1` as the pair
`[∑ r ≥ 1, ∑ r ≤ 1]` (`main.tex` §4.1, L571-572). -/
@[expose]
def pbEqualsOne (rs : List ℕ) : List PBConstr :=
  [pbAtLeastOne rs, pbAtMostOne rs]

theorem mem_pbEqualsOne_iff {rs : List ℕ} {c : PBConstr} :
    c ∈ pbEqualsOne rs ↔ c = pbAtLeastOne rs ∨ c = pbAtMostOne rs := by
  simp [pbEqualsOne]

/-- Count of variables in `rs` assigned `true` by `σ`. -/
@[expose]
def countTrue (σ : ℕ → Bool) (rs : List ℕ) : ℕ :=
  (rs.map fun r => (σ r).toNat).sum

@[simp]
theorem countTrue_nil (σ : ℕ → Bool) : countTrue σ [] = 0 :=
  rfl

@[simp]
theorem countTrue_append (σ : ℕ → Bool) (xs ys : List ℕ) :
    countTrue σ (xs ++ ys) = countTrue σ xs + countTrue σ ys := by
  simp [countTrue, List.map_append, List.sum_append]

theorem lhs_pbAtLeastOne (σ : ℕ → Bool) (rs : List ℕ) :
    PBConstr.lhs σ (pbAtLeastOne rs).terms = countTrue σ rs := by
  simp only [pbAtLeastOne, countTrue]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, PBConstr.lhs_cons, List.sum_cons, PBConstr.termVal,
      Literal.eval_mk, beq_true, one_mul, ih]

theorem lhs_pbAtMostOne_add_countTrue (σ : ℕ → Bool) (rs : List ℕ) :
    PBConstr.lhs σ (pbAtMostOne rs).terms + countTrue σ rs = rs.length := by
  simp only [pbAtMostOne, countTrue]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, PBConstr.lhs_cons, List.sum_cons, List.length_cons,
      PBConstr.termVal, Literal.eval_mk, one_mul]
    cases σ r <;> simp <;> omega

theorem holds_pbAtLeastOne_iff (σ : ℕ → Bool) (rs : List ℕ) :
    (pbAtLeastOne rs).Holds σ ↔ 1 ≤ countTrue σ rs := by
  rw [PBConstr.Holds, lhs_pbAtLeastOne]
  rfl

theorem holds_pbAtMostOne_iff (σ : ℕ → Bool) (rs : List ℕ) :
    (pbAtMostOne rs).Holds σ ↔ countTrue σ rs ≤ 1 := by
  have h := lhs_pbAtMostOne_add_countTrue σ rs
  rw [PBConstr.Holds]
  dsimp only [pbAtMostOne] at h ⊢
  omega

theorem holds_pbEqualsOne_iff (σ : ℕ → Bool) (rs : List ℕ) :
    (∀ c ∈ pbEqualsOne rs, c.Holds σ) ↔ countTrue σ rs = 1 := by
  simp only [pbEqualsOne, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, holds_pbAtLeastOne_iff, holds_pbAtMostOne_iff]
  omega

theorem mem_vars_pbAtLeastOne {rs : List ℕ} {v : ℕ} :
    v ∈ (pbAtLeastOne rs).vars ↔ v ∈ rs := by
  simp [PBConstr.vars, pbAtLeastOne]

theorem mem_vars_pbAtMostOne {rs : List ℕ} {v : ℕ} :
    v ∈ (pbAtMostOne rs).vars ↔ v ∈ rs := by
  simp [PBConstr.vars, pbAtMostOne]

theorem countTrue_eq_one_of_unique {σ : ℕ → Bool} {rs : List ℕ} (hnodup : rs.Nodup)
    {r₀ : ℕ} (hr₀ : r₀ ∈ rs) (h : ∀ r ∈ rs, σ r = true ↔ r = r₀) :
    countTrue σ rs = 1 := by
  induction rs with
  | nil => cases hr₀
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [countTrue, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hr₀ with rfl | hxs
    · have hx : σ r₀ = true := (h r₀ List.mem_cons_self).2 rfl
      have hrest : countTrue σ xs = 0 := by
        simp only [countTrue]
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
        have hne : r ≠ r₀ := fun heq => hnodup.1 (heq ▸ hr)
        have hf : σ r = false := by
          cases hσr : σ r
          · rfl
          · exact absurd ((h r (List.mem_cons_of_mem _ hr)).1 hσr) hne
        simp [hf]
      simp [hx, countTrue] at hrest ⊢
      omega
    · have hne : x ≠ r₀ := fun heq => hnodup.1 (heq ▸ hxs)
      have hx : σ x = false := by
        cases hσx : σ x
        · rfl
        · exact absurd ((h x List.mem_cons_self).1 hσx) hne
      have hih := ih hnodup.2 hxs (fun r hr => h r (List.mem_cons_of_mem _ hr))
      simp [hx, countTrue] at hih ⊢
      omega

theorem countTrue_le_one_iff {σ : ℕ → Bool} {rs : List ℕ} (hnodup : rs.Nodup) :
    countTrue σ rs ≤ 1 ↔ ∀ x ∈ rs, ∀ y ∈ rs, σ x = true → σ y = true → x = y := by
  induction rs with
  | nil => simp [countTrue]
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    simp only [countTrue, List.map_cons, List.sum_cons]
    constructor
    · intro hle x hx y hy hσx hσy
      cases hσa : σ a
      · rw [hσa] at hle
        simp only [Bool.toNat_false, zero_add] at hle
        have hx' : x ∈ as := by
          rcases List.mem_cons.1 hx with rfl | hx'
          · simp [hσa] at hσx
          · exact hx'
        have hy' : y ∈ as := by
          rcases List.mem_cons.1 hy with rfl | hy'
          · simp [hσa] at hσy
          · exact hy'
        exact (ih hnodup.2).1 hle x hx' y hy' hσx hσy
      · rw [hσa] at hle
        simp only [Bool.toNat_true] at hle
        have h0 : (as.map fun r => (σ r).toNat).sum = 0 := by omega
        have hall : ∀ z ∈ as, σ z = false := fun z hz => by
          have hzle : (σ z).toNat ≤ 0 := h0 ▸ List.le_sum_of_mem (List.mem_map.2 ⟨z, hz, rfl⟩)
          cases hσz : σ z
          · rfl
          · simp [hσz] at hzle
        rcases List.mem_cons.1 hx with rfl | hx'
        · rcases List.mem_cons.1 hy with rfl | hy'
          · rfl
          · simp [hall y hy'] at hσy
        · simp [hall x hx'] at hσx
    · intro huniq
      cases hσa : σ a
      · simp only [Bool.toNat_false, zero_add]
        exact (ih hnodup.2).2 fun x hx y hy =>
          huniq x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      · simp only [Bool.toNat_true]
        have h0 : (as.map fun r => (σ r).toNat).sum = 0 := by
          refine List.sum_eq_zero fun k hk => ?_
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hk
          cases hσz : σ z
          · rfl
          · have heq := huniq z (List.mem_cons_of_mem _ hz) a List.mem_cons_self hσz hσa
            exact absurd (heq ▸ hz) hnodup.1
        omega

/-- Relaxing a pseudo-Boolean constraint `∑ a_j l_j ≥ b` with fresh relaxation variable `r`,
yielding `b · r + ∑ a_j l_j ≥ b` (`main.tex` §4.1, L566-568), implemented via `PBConstr.impl`. -/
@[expose]
def relaxPB (r : ℕ) (c : PBConstr) : PBConstr :=
  PBConstr.impl [(r, false)] c

theorem relaxPB_eq (r : ℕ) (c : PBConstr) :
    relaxPB r c = ⟨(c.degree, (r, true)) :: c.terms, c.degree⟩ := rfl

theorem holds_relaxPB_iff (σ : ℕ → Bool) (r : ℕ) (c : PBConstr) :
    (relaxPB r c).Holds σ ↔ σ r = true ∨ c.Holds σ := by
  rw [relaxPB, PBConstr.holds_impl]
  simp only [List.mem_singleton, forall_eq, Literal.eval_mk]
  cases σ r <;> simp

theorem mem_vars_relaxPB {r : ℕ} {c : PBConstr} {v : ℕ} :
    v ∈ (relaxPB r c).vars ↔ v = r ∨ v ∈ c.vars := by
  simp [relaxPB, PBConstr.impl, PBConstr.vars, Std.Sat.Literal.negate]

/-! ### Weighted Boolean Optimization (`main.tex` §4) -/

/-- A **Weighted Boolean Optimization (WBO)** formula (`main.tex` §4, L525-535) consisting of hard
pseudo-Boolean constraints `hard` and weighted soft pseudo-Boolean constraints `soft`. -/
@[ext]
structure WBO where
  /-- Hard pseudo-Boolean constraints that every feasible assignment must satisfy. -/
  hard : List PBConstr
  /-- Weighted soft pseudo-Boolean constraints `(ω_i, c_i)`. -/
  soft : List (PBConstr × ℕ)
  deriving DecidableEq, Repr

namespace WBO

/-- An assignment `σ` satisfies all hard constraints of `φ`. -/
@[expose]
def SatisfiesHard (φ : WBO) (σ : ℕ → Bool) : Prop :=
  ∀ c ∈ φ.hard, c.Holds σ

theorem satisfiesHard_iff (φ : WBO) (σ : ℕ → Bool) :
    φ.SatisfiesHard σ ↔ ∀ c ∈ φ.hard, c.Holds σ :=
  Iff.rfl

/-- An assignment `σ` satisfies all hard and all soft constraints of `φ`. -/
@[expose]
def SatisfiesAll (φ : WBO) (σ : ℕ → Bool) : Prop :=
  φ.SatisfiesHard σ ∧ ∀ p ∈ φ.soft, p.1.Holds σ

/-- `φ` is feasible if its hard constraints are simultaneously satisfiable. -/
@[expose]
def Feasible (φ : WBO) : Prop :=
  ∃ σ, φ.SatisfiesHard σ

theorem feasible_iff (φ : WBO) : φ.Feasible ↔ ∃ σ, φ.SatisfiesHard σ :=
  Iff.rfl

/-- Every soft constraint of `φ` has strictly positive weight `c_i > 0` (`main.tex` §4, L530). -/
@[expose]
def AllPosWeights (φ : WBO) : Prop :=
  ∀ p ∈ φ.soft, 0 < p.2

/-- Total weight of all soft constraints in `φ`. -/
@[expose]
def totalWeight (φ : WBO) : ℕ :=
  (φ.soft.map Prod.snd).sum

/-- Total weight of soft constraints falsified by `σ`. -/
@[expose]
def unsatCost (φ : WBO) (σ : ℕ → Bool) : ℕ :=
  (φ.soft.map fun p => if p.1.Holds σ then 0 else p.2).sum

theorem unsatCost_eq_sum (φ : WBO) (σ : ℕ → Bool) :
    φ.unsatCost σ = (φ.soft.map fun p => if p.1.Holds σ then 0 else p.2).sum :=
  rfl

/-- Total weight of soft constraints satisfied by `σ`. -/
@[expose]
def satWeight (φ : WBO) (σ : ℕ → Bool) : ℕ :=
  (φ.soft.map fun p => if p.1.Holds σ then p.2 else 0).sum

/-- All variables occurring in hard or soft constraints of `φ`. -/
@[expose]
def vars (φ : WBO) : List ℕ :=
  φ.hard.flatMap PBConstr.vars ++ (φ.soft.map Prod.fst).flatMap PBConstr.vars

theorem mem_vars_iff (φ : WBO) {v : ℕ} :
    v ∈ φ.vars ↔ (∃ c ∈ φ.hard, v ∈ c.vars) ∨ (∃ p ∈ φ.soft, v ∈ p.1.vars) := by
  simp [vars]

/-- Strictly fresh variable index above all variables in `φ`. -/
@[expose]
def freshVar (φ : WBO) : ℕ :=
  listFreshVar φ.vars

/-- `σ` is an optimal solution of `φ`. -/
@[expose]
def IsOptimal (φ : WBO) (σ : ℕ → Bool) : Prop :=
  φ.SatisfiesHard σ ∧ ∀ τ, φ.SatisfiesHard τ → φ.unsatCost σ ≤ φ.unsatCost τ

theorem isOptimal_iff (φ : WBO) (σ : ℕ → Bool) :
    φ.IsOptimal σ ↔ φ.SatisfiesHard σ ∧ ∀ τ, φ.SatisfiesHard τ → φ.unsatCost σ ≤ φ.unsatCost τ :=
  Iff.rfl

/-- Minimum unsatisfied soft-constraint cost over all hard-satisfying assignments (guarded by
`φ.Feasible` in all theorems). -/
noncomputable def optCost (φ : WBO) : ℕ :=
  sInf {k : ℕ | ∃ σ, φ.SatisfiesHard σ ∧ φ.unsatCost σ = k}

/-- When `φ` is infeasible, the totalized `optCost` equals `0`. -/
theorem optCost_eq_zero_of_not_feasible {φ : WBO} (h : ¬ φ.Feasible) : φ.optCost = 0 := by
  have hempty : {k : ℕ | ∃ σ, φ.SatisfiesHard σ ∧ φ.unsatCost σ = k} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨σ, hσ, _⟩; exact h ⟨σ, hσ⟩
  simp [optCost, hempty]

theorem unsatCost_add_satWeight (φ : WBO) (σ : ℕ → Bool) :
    φ.unsatCost σ + φ.satWeight σ = φ.totalWeight := by
  obtain ⟨h, s⟩ := φ
  simp only [unsatCost, satWeight, totalWeight]
  induction s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hp : p.1.Holds σ <;> simp [hp] <;> omega

theorem unsatCost_le_totalWeight (φ : WBO) (σ : ℕ → Bool) :
    φ.unsatCost σ ≤ φ.totalWeight := by
  have := φ.unsatCost_add_satWeight σ
  omega

/-- Minimizing unsatisfied soft-constraint cost is equivalent to maximizing satisfied soft weight
(`main.tex` §4, L532-534). -/
theorem isOptimal_iff_max_satWeight (φ : WBO) (σ : ℕ → Bool) :
    φ.IsOptimal σ ↔
      φ.SatisfiesHard σ ∧ ∀ τ, φ.SatisfiesHard τ → φ.satWeight τ ≤ φ.satWeight σ := by
  constructor <;> rintro ⟨hσ, hopt⟩ <;> refine ⟨hσ, fun τ hτ => ?_⟩
  · have h1 := φ.unsatCost_add_satWeight σ
    have h2 := φ.unsatCost_add_satWeight τ
    have h3 := hopt τ hτ
    omega
  · have h1 := φ.unsatCost_add_satWeight σ
    have h2 := φ.unsatCost_add_satWeight τ
    have h3 := hopt τ hτ
    omega

theorem unsatCost_eq_zero_of_satisfiesAll {φ : WBO} {σ : ℕ → Bool}
    (h : φ.SatisfiesAll σ) : φ.unsatCost σ = 0 := by
  obtain ⟨_, hs⟩ := h
  simp only [unsatCost]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  simp [hs p hp]

theorem satisfiesAll_of_unsatCost_eq_zero {φ : WBO} {σ : ℕ → Bool}
    (hpos : φ.AllPosWeights) (hh : φ.SatisfiesHard σ) (hc : φ.unsatCost σ = 0) :
    φ.SatisfiesAll σ := by
  refine ⟨hh, fun p hp => ?_⟩
  by_contra hne
  have hmem : (if p.1.Holds σ then 0 else p.2) ∈
      φ.soft.map (fun q => if q.1.Holds σ then 0 else q.2) :=
    List.mem_map.2 ⟨p, hp, rfl⟩
  have hle := List.le_sum_of_mem hmem
  have hppos := hpos p hp
  simp only [hne, ↓reduceIte] at hle
  unfold unsatCost at hc
  omega

theorem exists_isOptimal_of_feasible {φ : WBO} (hf : φ.Feasible) :
    ∃ σ, φ.IsOptimal σ ∧ φ.unsatCost σ = φ.optCost := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ σ, φ.SatisfiesHard σ ∧ φ.unsatCost σ = k}
  have hne : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := hf
    exact ⟨φ.unsatCost σ, σ, hσ, rfl⟩
  obtain ⟨σ, hσ, heq⟩ := Nat.sInf_mem hne
  refine ⟨σ, ⟨hσ, fun τ hτ => ?_⟩, heq⟩
  rw [heq]
  exact Nat.sInf_le ⟨τ, hτ, rfl⟩

theorem optCost_le_unsatCost {φ : WBO} {σ : ℕ → Bool} (hσ : φ.SatisfiesHard σ) :
    φ.optCost ≤ φ.unsatCost σ :=
  Nat.sInf_le ⟨σ, hσ, rfl⟩

theorem optCost_eq_of_isOptimal {φ : WBO} {σ : ℕ → Bool} (hopt : φ.IsOptimal σ) :
    φ.optCost = φ.unsatCost σ := by
  refine le_antisymm (optCost_le_unsatCost hopt.1) ?_
  obtain ⟨τ, hτopt, hτeq⟩ := exists_isOptimal_of_feasible ⟨σ, hopt.1⟩
  rw [← hτeq]
  exact hopt.2 τ hτopt.1

theorem optCost_eq_zero_of_satisfiesAll {φ : WBO} {σ : ℕ → Bool}
    (h : φ.SatisfiesAll σ) : φ.optCost = 0 :=
  Nat.eq_zero_of_le_zero ((optCost_le_unsatCost h.1).trans (unsatCost_eq_zero_of_satisfiesAll h).le)

theorem satisfiesHard_congr {φ : WBO} {σ τ : ℕ → Bool}
    (h : ∀ v ∈ φ.hard.flatMap PBConstr.vars, σ v = τ v) :
    φ.SatisfiesHard σ ↔ φ.SatisfiesHard τ := by
  refine forall₂_congr fun c hc => PBConstr.holds_congr fun t ht => h _ ?_
  exact List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨t, ht, rfl⟩⟩

theorem unsatCost_congr {φ : WBO} {σ τ : ℕ → Bool}
    (h : ∀ v ∈ (φ.soft.map Prod.fst).flatMap PBConstr.vars, σ v = τ v) :
    φ.unsatCost σ = φ.unsatCost τ := by
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have heq : p.1.Holds σ ↔ p.1.Holds τ :=
    PBConstr.holds_congr fun t ht => h _ <|
      List.mem_flatMap.2 ⟨p.1, List.mem_map.2 ⟨p, hp, rfl⟩, List.mem_map.2 ⟨t, ht, rfl⟩⟩
  by_cases h1 : p.1.Holds σ
  · simp [h1, heq.1 h1]
  · simp [h1, mt heq.2 h1]

end WBO

end Papers.arxiv_0903_0843
