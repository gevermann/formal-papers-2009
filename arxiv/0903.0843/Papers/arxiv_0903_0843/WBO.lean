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

public import Papers.arxiv_0903_0843.WMSU1
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Unsatisfiability-Based Weighted Boolean Optimization (`WBO`)

This module formalizes the native pseudo-Boolean unsatisfiability-based WBO algorithm and the
relaxation-variable sharing reduction rule from Section 4.1 of Manquinho, Marques-Silva, and
Planes, *"Algorithms for Weighted Boolean Optimization"* (`arXiv:0903.0843`, `main.tex:548-597`).

The graph-matching minimization reduction for pairwise relaxation-variable sharing (`main.tex`
§4.1, L630-640) lives in `Papers.arxiv_0903_0843.MatchingSharing`.

## Main definitions

* `Papers.arxiv_0903_0843.HasDominantLit`, `CanShareRelaxVar`, `canShareRelaxVarBool`:
  complementary dominant-literal condition for sharing a relaxation variable (`main.tex:578-590`).
* `Papers.arxiv_0903_0843.ValidRelaxAssign`, `wboStepWithAssign`, `SharingStrategy`: unified
  WBO relaxation step covering both unshared WBO and arbitrary valid relaxation-variable sharing.
* `Papers.arxiv_0903_0843.wboFuel`, `wboWithStrategy`, `wbo`, `wboConcrete`: computable
  unsatisfiability-based WBO solvers using native PB cardinality constraints `∑ r = 1` or
  `∑ r ≤ 1` (`main.tex:551-575`).

## Main results

* `not_both_unsat_of_canShareRelaxVar`: soundness of the sharing condition (`main.tex:591-593`).
* `wboStepWithAssign_invariant`: exact one-step optimal-cost drop `φ.optCost = φ'.optCost + minC`
  under any `ValidRelaxAssign` and either `Equals1` or `AtMost1`.
* `wboWithStrategy_correct`, `wbo_correct`, and `wboConcrete_correct`: termination and exact
  optimality of unsatisfiability-based WBO.
-/

public section

namespace Papers.arxiv_0903_0843

open Cslib.Logic.PL

/-! ### Relaxation-Variable Sharing Condition (`main.tex` §4.1, L576-597) -/

/-- Literal `l` dominates pseudo-Boolean constraint `c` if `c` contains a term `(a, l)` with
coefficient `a ≥ c.degree`, so setting `l` true immediately satisfies `c` (`main.tex:583-585`). -/
@[expose]
def HasDominantLit (c : PBConstr) (l : Literal ℕ) : Prop :=
  ∃ a, (a, l) ∈ c.terms ∧ c.degree ≤ a

/-- Computable Boolean check for `HasDominantLit c l`. -/
@[expose]
def hasDominantLitBool (c : PBConstr) (l : Literal ℕ) : Bool :=
  c.terms.any fun t => decide (t.2 = l ∧ c.degree ≤ t.1)

/-- `hasDominantLitBool c l = true` iff `HasDominantLit c l`. -/
theorem hasDominantLitBool_eq_true_iff (c : PBConstr) (l : Literal ℕ) :
    hasDominantLitBool c l = true ↔ HasDominantLit c l := by
  simp only [hasDominantLitBool, List.any_eq_true, decide_eq_true_eq, HasDominantLit]
  constructor
  · rintro ⟨⟨a, l'⟩, hmem, rfl, hle⟩
    exact ⟨a, hmem, hle⟩
  · rintro ⟨a, hmem, hle⟩
    exact ⟨(a, l), hmem, rfl, hle⟩

/-- If literal `l` dominates `c` and evaluates to `true` under `σ`, then `c` holds under `σ`
(`main.tex:584-585`). -/
theorem holds_of_hasDominantLit {c : PBConstr} {l : Literal ℕ} {σ : ℕ → Bool}
    (hdom : HasDominantLit c l) (hev : Literal.eval σ l = true) : c.Holds σ := by
  obtain ⟨a, hmem, hle⟩ := hdom
  unfold PBConstr.Holds PBConstr.lhs
  have hterm : PBConstr.termVal σ (a, l) = a := by simp [PBConstr.termVal, hev]
  have hsum : PBConstr.termVal σ (a, l) ≤ (c.terms.map (PBConstr.termVal σ)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨(a, l), hmem, rfl⟩)
  omega

/-- Two pseudo-Boolean constraints `c₁` and `c₂` can share a relaxation variable under the
reduction rule of `main.tex` §4.1 (L578-590) if some literal `l` dominates `c₁` and its negation
`l.negate` dominates `c₂`. -/
@[expose]
def CanShareRelaxVar (c₁ c₂ : PBConstr) : Prop :=
  ∃ l : Literal ℕ, HasDominantLit c₁ l ∧ HasDominantLit c₂ l.negate

/-- Computable Boolean check for `CanShareRelaxVar c₁ c₂`. -/
@[expose]
def canShareRelaxVarBool (c₁ c₂ : PBConstr) : Bool :=
  c₁.terms.any fun t => decide (c₁.degree ≤ t.1) && hasDominantLitBool c₂ t.2.negate

/-- `canShareRelaxVarBool c₁ c₂ = true` iff `CanShareRelaxVar c₁ c₂`. -/
theorem canShareRelaxVarBool_eq_true_iff (c₁ c₂ : PBConstr) :
    canShareRelaxVarBool c₁ c₂ = true ↔ CanShareRelaxVar c₁ c₂ := by
  simp only [canShareRelaxVarBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    hasDominantLitBool_eq_true_iff, CanShareRelaxVar, HasDominantLit]
  constructor
  · rintro ⟨⟨a, l⟩, hmem, hle, hdom₂⟩
    exact ⟨l, ⟨a, hmem, hle⟩, hdom₂⟩
  · rintro ⟨l, ⟨a, hmem, hle⟩, hdom₂⟩
    exact ⟨(a, l), hmem, hle, hdom₂⟩

/-- Symmetry of `CanShareRelaxVar`. -/
theorem CanShareRelaxVar.symm {c₁ c₂ : PBConstr} (h : CanShareRelaxVar c₁ c₂) :
    CanShareRelaxVar c₂ c₁ := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l.negate, h2, by simpa [negate_negate] using h1⟩

/-- **Soundness of relaxation-variable sharing (`main.tex` §4.1, L591-593):**
If `CanShareRelaxVar c₁ c₂`, then no assignment can falsify both `c₁` and `c₂`. -/
theorem not_both_unsat_of_canShareRelaxVar {c₁ c₂ : PBConstr} (h : CanShareRelaxVar c₁ c₂)
    (σ : ℕ → Bool) : c₁.Holds σ ∨ c₂.Holds σ := by
  obtain ⟨l, h1, h2⟩ := h
  cases hev : Literal.eval σ l with
  | true => left; exact holds_of_hasDominantLit h1 hev
  | false =>
    right
    refine holds_of_hasDominantLit h2 ?_
    rw [Literal.eval_negate, hev]
    rfl

/-! ### Unified WBO Core-Relaxation Step (`main.tex` §4.1, L551-597) -/

/-- Validity of a relaxation-variable assignment `assign` on a core `core` of `φ : WBO`:
(1) `assign i` is `some g` iff `i ∈ core`;
(2) any two distinct constraints assigned the same relaxation variable slot `g` cannot be
simultaneously falsified by any assignment. -/
@[expose]
def ValidRelaxAssign (φ : WBO) (core : List (Fin φ.soft.length)) (numVars : ℕ)
    (assign : Fin φ.soft.length → Option (Fin numVars)) : Prop :=
  (∀ i, (assign i).isSome ↔ i ∈ core) ∧
    ∀ i j g, i ≠ j → assign i = some g → assign j = some g →
      ∀ σ, φ.soft[i].1.Holds σ ∨ φ.soft[j].1.Holds σ

/-- Relaxation of a single soft pseudo-Boolean constraint `φ.soft[i]` under relaxation assignment
`assign`, using `relaxPB` (`b · r + ∑ a_j l_j ≥ b`, `main.tex:566-568`) and weight splitting
(`main.tex` Algorithm 2 lines 15-24 / §4.1 L564-568). -/
@[expose]
def wboRelaxEntry (φ : WBO) (nextVar minC numVars : ℕ)
    (assign : Fin φ.soft.length → Option (Fin numVars))
    (i : Fin φ.soft.length) : List (PBConstr × ℕ) :=
  let p := φ.soft[i]
  match assign i with
  | none => [p]
  | some g =>
      let relaxed := relaxPB (nextVar + g.val) p.1
      if minC < p.2 then [(p.1, p.2 - minC), (relaxed, minC)]
      else [(relaxed, minC)]

/-- Unified single UNSAT-core iteration of unsatisfiability-based WBO (`main.tex` §4.1, L551-597)
parameterized by a relaxation-variable assignment `assign`. -/
@[expose]
def wboStepWithAssign (mode : CardMode) (φ : WBO) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (numVars : ℕ)
    (assign : Fin φ.soft.length → Option (Fin numVars)) : WBO × ℕ × ℕ :=
  let minC := coreMinWeight φ.soft core
  let newVars := (List.range numVars).map (nextVar + ·)
  let newHard := φ.hard ++ mode.encodePB newVars
  let newSoft := (List.finRange φ.soft.length).flatMap
    (wboRelaxEntry φ nextVar minC numVars assign)
  (⟨newHard, newSoft⟩, nextVar + numVars, minC)

/-- Loop invariant for unsatisfiability-based WBO: feasible hard constraints, strictly positive
soft weights (`c_i > 0`, `main.tex:530`), and all variables strictly below `nextVar`. -/
@[expose]
def WBOInv (φ : WBO) (nextVar : ℕ) : Prop :=
  φ.Feasible ∧ φ.AllPosWeights ∧ φ.freshVar ≤ nextVar

private theorem list_map_finRange_getElem_wbo {α : Type*} (xs : List α) :
    (List.finRange xs.length).map (fun i => xs[i]) = xs :=
  List.ext_getElem (by simp) fun i _ _ => by simp

private theorem list_sum_finRange_wbo {α : Type*} (xs : List α) (f : α → ℕ) :
    ((List.finRange xs.length).map fun i => f xs[i]).sum = (xs.map f).sum := by
  have h : (List.finRange xs.length).map (fun i => f xs[i]) =
      ((List.finRange xs.length).map fun i => xs[i]).map f := by
    rw [List.map_map]; rfl
  rw [h, list_map_finRange_getElem_wbo]

private theorem sum_flatMap_map_wbo {α β : Type*} (xs : List α) (f : α → List β) (g : β → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_le_of_pointwise_wbo {α : Type*} (xs : List α) (a b : α → ℕ)
    (h : ∀ x ∈ xs, a x ≤ b x) : (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

private theorem sum_le_add_of_atMostOne_wbo {α : Type*} (xs : List α) (hnodup : xs.Nodup)
    (a b : α → ℕ) (P : α → Prop) [DecidablePred P] (δ : ℕ)
    (hstep : ∀ x ∈ xs, a x ≤ b x + if P x then δ else 0)
    (huniq : ∀ x ∈ xs, ∀ y ∈ xs, P x → P y → x = y) :
    (xs.map a).sum ≤ (xs.map b).sum + δ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    have hx := hstep x List.mem_cons_self
    by_cases hPx : P x
    · simp only [hPx, ↓reduceIte] at hx
      have hrest : (xs.map a).sum ≤ (xs.map b).sum := by
        refine sum_le_of_pointwise_wbo xs a b fun y hy => ?_
        have hy_not : ¬ P y := fun hPy =>
          hnodup.1 (huniq y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hPy hPx ▸ hy)
        have hys := hstep y (List.mem_cons_of_mem _ hy)
        simpa only [hy_not, ↓reduceIte, add_zero] using hys
      omega
    · simp only [hPx, ↓reduceIte, add_zero] at hx
      have htail := ih hnodup.2
        (fun z hz => hstep z (List.mem_cons_of_mem _ hz))
        (fun u hu v hv => huniq u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
      omega

private theorem sum_add_eq_of_unique_wbo {α : Type*} (xs : List α) (hnodup : xs.Nodup)
    (a b : α → ℕ) (x₀ : α) (hx₀ : x₀ ∈ xs) (δ : ℕ)
    (h0 : b x₀ + δ = a x₀)
    (hother : ∀ x ∈ xs, x ≠ x₀ → b x = a x) :
    (xs.map b).sum + δ = (xs.map a).sum := by
  induction xs with
  | nil => cases hx₀
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx₀ with rfl | hxs
    · have hrest : (xs.map b).sum = (xs.map a).sum :=
        congrArg List.sum (List.map_congr_left fun y hy =>
          hother y (List.mem_cons_of_mem _ hy) (fun heq => hnodup.1 (heq ▸ hy)))
      omega
    · have hne : x ≠ x₀ := fun heq => hnodup.1 (heq ▸ hxs)
      have hx := hother x List.mem_cons_self hne
      have htail := ih hnodup.2 hxs (fun y hy => hother y (List.mem_cons_of_mem _ hy))
      omega

private theorem pb_relax_cost_bound (c : PBConstr) (w minC r : ℕ) (σ : ℕ → Bool)
    (hle : minC ≤ w) :
    (if c.Holds σ then 0 else w) ≤
      ((if minC < w then [(c, w - minC), (relaxPB r c, minC)]
        else [(relaxPB r c, minC)]).map
        fun p => if p.1.Holds σ then 0 else p.2).sum +
        if ¬ c.Holds σ ∧ σ r = true then minC else 0 := by
  by_cases hgt : minC < w
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, holds_relaxPB_iff]
    by_cases hc : c.Holds σ
    · simp [hc]
    · cases σ r <;> simp [hc] <;> omega
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, holds_relaxPB_iff]
    by_cases hc : c.Holds σ
    · simp [hc]
    · cases σ r <;> simp [hc] <;> omega

private theorem pb_relax_cost_true_fail (c : PBConstr) (w minC r : ℕ) (σ : ℕ → Bool)
    (hle : minC ≤ w) (hfail : ¬ c.Holds σ) (hr : σ r = true) :
    ((if minC < w then [(c, w - minC), (relaxPB r c, minC)]
      else [(relaxPB r c, minC)]).map
      fun p => if p.1.Holds σ then 0 else p.2).sum + minC =
    if c.Holds σ then 0 else w := by
  by_cases hgt : minC < w <;>
    (simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, holds_relaxPB_iff, hr, true_or, hfail]; omega)

private theorem pb_relax_cost_holds (c : PBConstr) (w minC r : ℕ) (σ : ℕ → Bool)
    (hh : c.Holds σ) :
    ((if minC < w then [(c, w - minC), (relaxPB r c, minC)]
      else [(relaxPB r c, minC)]).map
      fun p => if p.1.Holds σ then 0 else p.2).sum =
    if c.Holds σ then 0 else w := by
  by_cases hgt : minC < w <;>
    simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, holds_relaxPB_iff, hh, or_true]

private theorem pb_relax_cost_false (c : PBConstr) (w minC r : ℕ) (σ : ℕ → Bool)
    (hle : minC ≤ w) (hr : σ r = false) :
    ((if minC < w then [(c, w - minC), (relaxPB r c, minC)]
      else [(relaxPB r c, minC)]).map
      fun p => if p.1.Holds σ then 0 else p.2).sum =
    if c.Holds σ then 0 else w := by
  by_cases hgt : minC < w
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, holds_relaxPB_iff, hr, Bool.false_eq_true, false_or]
    by_cases hc : c.Holds σ
    · simp [hc]
    · simp only [hc, ↓reduceIte]; omega
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, holds_relaxPB_iff, hr, Bool.false_eq_true, false_or]
    by_cases hc : c.Holds σ
    · simp [hc]
    · simp only [hc, ↓reduceIte]; omega

private def wboEntryCost (φ : WBO) (nextVar minC numVars : ℕ)
    (assign : Fin φ.soft.length → Option (Fin numVars))
    (σ : ℕ → Bool) (i : Fin φ.soft.length) : ℕ :=
  ((wboRelaxEntry φ nextVar minC numVars assign i).map
    fun p => if p.1.Holds σ then 0 else p.2).sum

private theorem wboStepWithAssign_unsatCost_eq_sum (mode : CardMode) (φ : WBO) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (numVars : ℕ)
    (assign : Fin φ.soft.length → Option (Fin numVars)) (σ : ℕ → Bool) :
    (wboStepWithAssign mode φ nextVar core numVars assign).1.unsatCost σ =
      ((List.finRange φ.soft.length).map
        (wboEntryCost φ nextVar (coreMinWeight φ.soft core) numVars assign σ)).sum := by
  simp only [WBO.unsatCost_eq_sum, wboStepWithAssign]
  exact sum_flatMap_map_wbo _ _ _

private theorem wboStepWithAssign_freshVar_le (mode : CardMode) (φ : WBO) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (numVars : ℕ)
    (assign : Fin φ.soft.length → Option (Fin numVars)) (hfresh : φ.freshVar ≤ nextVar) :
    (wboStepWithAssign mode φ nextVar core numVars assign).1.freshVar ≤ nextVar + numVars := by
  apply listFreshVar_le_of_forall_lt
  intro v hv
  rw [WBO.mem_vars_iff] at hv
  simp only [wboStepWithAssign, List.mem_append] at hv
  rcases hv with ⟨c, hc, hvc⟩ | ⟨p, hp, hvc⟩
  · rcases hc with hc0 | hcard
    · have hv0 : v < φ.freshVar :=
        lt_listFreshVar (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc0, hvc⟩))
      omega
    · have hvnew : v ∈ (List.range numVars).map (nextVar + ·) :=
        CardMode.mem_of_mem_vars_encodePB hcard hvc
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hvnew
      rw [List.mem_range] at hk
      omega
  · obtain ⟨i, _, hpi⟩ := List.mem_flatMap.1 hp
    simp only [wboRelaxEntry] at hpi
    cases ha : assign i with
    | none =>
      simp only [ha, List.mem_singleton] at hpi
      subst hpi
      have hv0 : v < φ.freshVar := lt_listFreshVar (List.mem_append_right _
        (List.mem_flatMap.2 ⟨φ.soft[i].1,
          List.mem_map.2 ⟨φ.soft[i], List.getElem_mem i.isLt, rfl⟩, hvc⟩))
      omega
    | some g =>
      simp only [ha] at hpi
      have hcor : p.1 = φ.soft[i].1 ∨ p.1 = relaxPB (nextVar + g.val) φ.soft[i].1 := by
        split_ifs at hpi with hgt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
          rcases hpi with rfl | rfl
          · left; rfl
          · right; rfl
        · simp only [List.mem_singleton] at hpi
          subst hpi; right; rfl
      rcases hcor with heq | heq
      · rw [heq] at hvc
        have hv0 : v < φ.freshVar := lt_listFreshVar (List.mem_append_right _
          (List.mem_flatMap.2 ⟨φ.soft[i].1,
            List.mem_map.2 ⟨φ.soft[i], List.getElem_mem i.isLt, rfl⟩, hvc⟩))
        omega
      · rw [heq, mem_vars_relaxPB] at hvc
        rcases hvc with rfl | hvc0
        · omega
        · have hv0 : v < φ.freshVar := lt_listFreshVar (List.mem_append_right _
            (List.mem_flatMap.2 ⟨φ.soft[i].1,
              List.mem_map.2 ⟨φ.soft[i], List.getElem_mem i.isLt, rfl⟩, hvc0⟩))
          omega

private theorem wboStepWithAssign_allPosWeights (mode : CardMode) (φ : WBO) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (numVars : ℕ)
    (assign : Fin φ.soft.length → Option (Fin numVars))
    (hne : core ≠ []) (hpos : φ.AllPosWeights) :
    (wboStepWithAssign mode φ nextVar core numVars assign).1.AllPosWeights := by
  have hminPos : 0 < coreMinWeight φ.soft core := coreMinWeight_pos hne hpos
  intro p hp
  simp only [wboStepWithAssign] at hp
  obtain ⟨i, _, hpi⟩ := List.mem_flatMap.1 hp
  simp only [wboRelaxEntry] at hpi
  cases ha : assign i with
  | none =>
    simp only [ha, List.mem_singleton] at hpi
    subst hpi
    exact hpos _ (List.getElem_mem i.isLt)
  | some g =>
    simp only [ha] at hpi
    split_ifs at hpi with hgt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
      rcases hpi with rfl | rfl
      · dsimp only; omega
      · exact hminPos
    · simp only [List.mem_singleton] at hpi
      subst hpi
      exact hminPos

/-- **One-Step Cost Inequality for `wboStepWithAssign`:**
Every assignment satisfying the relaxed hard constraints satisfies `φ.hard` and obeys
`φ.unsatCost σ ≤ φ'.unsatCost σ + minC` (even when relaxation variables are shared among
constraints that cannot be simultaneously falsified). -/
theorem wboStepWithAssign_unsatCost_le (mode : CardMode) (φ : WBO) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (numVars : ℕ)
    (assign : Fin φ.soft.length → Option (Fin numVars))
    (hvalid : ValidRelaxAssign φ core numVars assign) {σ : ℕ → Bool}
    (hσ : (wboStepWithAssign mode φ nextVar core numVars assign).1.SatisfiesHard σ) :
    φ.SatisfiesHard σ ∧
      φ.unsatCost σ ≤
        (wboStepWithAssign mode φ nextVar core numVars assign).1.unsatCost σ +
          coreMinWeight φ.soft core := by
  have hhard : φ.SatisfiesHard σ := fun c hc => hσ c (List.mem_append_left _ hc)
  have hcard : ∀ c ∈ mode.encodePB ((List.range numVars).map (nextVar + ·)), c.Holds σ :=
    fun c hc => hσ c (List.mem_append_right _ hc)
  refine ⟨hhard, ?_⟩
  rw [wboStepWithAssign_unsatCost_eq_sum]
  have horig : φ.unsatCost σ = ((List.finRange φ.soft.length).map
      fun i => if φ.soft[i].1.Holds σ then 0 else φ.soft[i].2).sum := by
    rw [WBO.unsatCost_eq_sum]
    exact (list_sum_finRange_wbo φ.soft fun p => if p.1.Holds σ then 0 else p.2).symm
  rw [horig]
  classical
  have hnodup_new : ((List.range numVars).map (nextVar + ·)).Nodup :=
    List.Nodup.map (fun _ _ h => by omega) List.nodup_range
  have hatMost := (countTrue_le_one_iff hnodup_new).1 (CardMode.countTrue_le_one_of_encodePB hcard)
  refine sum_le_add_of_atMostOne_wbo (List.finRange φ.soft.length) (List.nodup_finRange _)
    (fun i => if φ.soft[i].1.Holds σ then 0 else φ.soft[i].2)
    (wboEntryCost φ nextVar (coreMinWeight φ.soft core) numVars assign σ)
    (fun i => ¬ φ.soft[i].1.Holds σ ∧ ∃ g, assign i = some g ∧ σ (nextVar + g.val) = true)
    (coreMinWeight φ.soft core)
    (fun i _ => by
      unfold wboEntryCost wboRelaxEntry
      cases ha : assign i with
      | none =>
        simp only [reduceCtorEq, false_and, exists_false, and_false, ↓reduceIte, add_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        exact le_rfl
      | some g =>
        have hmem : i ∈ core := (hvalid.1 i).1 (by simp [ha])
        have hmin_le : coreMinWeight φ.soft core ≤ φ.soft[i].2 := coreMinWeight_le hmem
        have hex : (¬ φ.soft[i].1.Holds σ ∧ ∃ g', some g = some g' ∧ σ (nextVar + g'.val) = true) ↔
            (¬ φ.soft[i].1.Holds σ ∧ σ (nextVar + g.val) = true) := by simp
        simp only [hex]
        exact pb_relax_cost_bound φ.soft[i].1 φ.soft[i].2 (coreMinWeight φ.soft core)
          (nextVar + g.val) σ hmin_le) ?_
  rintro x _ y _ ⟨hxf, gx, hgx, hσx⟩ ⟨hyf, gy, hgy, hσy⟩
  have hmx : nextVar + gx.val ∈ (List.range numVars).map (nextVar + ·) :=
    List.mem_map.2 ⟨gx.val, List.mem_range.2 gx.isLt, rfl⟩
  have hmy : nextVar + gy.val ∈ (List.range numVars).map (nextVar + ·) :=
    List.mem_map.2 ⟨gy.val, List.mem_range.2 gy.isLt, rfl⟩
  have heq : nextVar + gx.val = nextVar + gy.val := hatMost _ hmx _ hmy hσx hσy
  have hg_eq : gx = gy := Fin.ext (by omega)
  subst hg_eq
  by_contra hne
  rcases hvalid.2 x y gx hne hgx hgy σ with hx | hy
  · exact hxf hx
  · exact hyf hy

private theorem wboStepWithAssign_extend_of_unsatCore (mode : CardMode) {φ : WBO} {nextVar : ℕ}
    (hfresh : φ.freshVar ≤ nextVar) {core : List (Fin φ.soft.length)} {numVars : ℕ}
    {assign : Fin φ.soft.length → Option (Fin numVars)}
    (hvalid : ValidRelaxAssign φ core numVars assign)
    (hunsat : ∀ σ, φ.SatisfiesHard σ → ∃ i ∈ core, ¬ (φ.soft[i].1).Holds σ)
    {σ : ℕ → Bool} (hσ : φ.SatisfiesHard σ) :
    ∃ σ', (wboStepWithAssign mode φ nextVar core numVars assign).1.SatisfiesHard σ' ∧
      (wboStepWithAssign mode φ nextVar core numVars assign).1.unsatCost σ' +
        coreMinWeight φ.soft core = φ.unsatCost σ := by
  obtain ⟨i₀, hi₀, hfail⟩ := hunsat σ hσ
  have hisSome : (assign i₀).isSome := (hvalid.1 i₀).2 hi₀
  obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.1 hisSome
  let σ' : ℕ → Bool := fun v =>
    if v = nextVar + g₀.val then true else if nextVar ≤ v then false else σ v
  have hagree_lt : ∀ v, v < nextVar → σ' v = σ v := fun v hv => by
    have h1 : v ≠ nextVar + g₀.val := by omega
    have h2 : ¬ nextVar ≤ v := by omega
    simp [σ', h1, h2]
  have hagree_hard : ∀ v ∈ φ.hard.flatMap PBConstr.vars, σ' v = σ v := fun v hv =>
    hagree_lt v (lt_of_lt_of_le (lt_listFreshVar (List.mem_append_left _ hv)) hfresh)
  have hagree_soft : ∀ i : Fin φ.soft.length, φ.soft[i].1.Holds σ' ↔ φ.soft[i].1.Holds σ := by
    intro i
    refine PBConstr.holds_congr fun t ht => hagree_lt _ (lt_of_lt_of_le ?_ hfresh)
    exact lt_listFreshVar (List.mem_append_right _
      (List.mem_flatMap.2 ⟨φ.soft[i].1,
        List.mem_map.2 ⟨φ.soft[i], List.getElem_mem i.isLt, rfl⟩,
        List.mem_map.2 ⟨t, ht, rfl⟩⟩))
  have hite_eq : ∀ i : Fin φ.soft.length,
      (if φ.soft[i].1.Holds σ' then 0 else φ.soft[i].2) =
        (if φ.soft[i].1.Holds σ then 0 else φ.soft[i].2) := fun i =>
    if_congr (hagree_soft i) rfl rfl
  have hnodup_new : ((List.range numVars).map (nextVar + ·)).Nodup :=
    List.Nodup.map (fun _ _ h => by omega) List.nodup_range
  have hcard : ∀ c ∈ mode.encodePB ((List.range numVars).map (nextVar + ·)), c.Holds σ' := by
    refine CardMode.holds_encodePB_of_unique mode hnodup_new
      (List.mem_map.2 ⟨g₀.val, List.mem_range.2 g₀.isLt, rfl⟩) ?_
    intro r hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
    simp only [σ']
    by_cases heq : k = g₀.val
    · simp [heq]
    · have hge : nextVar ≤ nextVar + k := Nat.le_add_right _ _
      simp [heq, hge]
  refine ⟨σ', ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hh | hcd
    · exact (WBO.satisfiesHard_congr hagree_hard).2 hσ c hh
    · exact hcard c hcd
  · rw [wboStepWithAssign_unsatCost_eq_sum]
    have horig : φ.unsatCost σ = ((List.finRange φ.soft.length).map
        fun i => if φ.soft[i].1.Holds σ then 0 else φ.soft[i].2).sum := by
      rw [WBO.unsatCost_eq_sum]
      exact (list_sum_finRange_wbo φ.soft fun p => if p.1.Holds σ then 0 else p.2).symm
    rw [horig]
    have hmin_le₀ : coreMinWeight φ.soft core ≤ φ.soft[i₀].2 := coreMinWeight_le hi₀
    refine sum_add_eq_of_unique_wbo (List.finRange φ.soft.length) (List.nodup_finRange _)
      (fun i => if φ.soft[i].1.Holds σ then 0 else φ.soft[i].2)
      (wboEntryCost φ nextVar (coreMinWeight φ.soft core) numVars assign σ')
      i₀ (List.mem_finRange i₀) (coreMinWeight φ.soft core) ?_ ?_
    · have hfail' : ¬ φ.soft[i₀].1.Holds σ' := fun hh => hfail ((hagree_soft i₀).1 hh)
      have hσ'g₀ : σ' (nextVar + g₀.val) = true := by simp [σ']
      unfold wboEntryCost wboRelaxEntry
      rw [hg₀]
      exact (pb_relax_cost_true_fail φ.soft[i₀].1 φ.soft[i₀].2 (coreMinWeight φ.soft core)
        (nextVar + g₀.val) σ' hmin_le₀ hfail' hσ'g₀).trans (hite_eq i₀)
    · intro i _ hne
      unfold wboEntryCost wboRelaxEntry
      cases ha : assign i with
      | none =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact hite_eq i
      | some g =>
        have hmem : i ∈ core := (hvalid.1 i).1 (by simp [ha])
        have hmin_le : coreMinWeight φ.soft core ≤ φ.soft[i].2 := coreMinWeight_le hmem
        by_cases hgg : g = g₀
        · subst hgg
          have hhi : φ.soft[i].1.Holds σ := by
            rcases hvalid.2 i i₀ g hne ha hg₀ σ with hi | hi0
            · exact hi
            · exact absurd hi0 hfail
          have hhi' : φ.soft[i].1.Holds σ' := (hagree_soft i).2 hhi
          exact (pb_relax_cost_holds φ.soft[i].1 φ.soft[i].2 (coreMinWeight φ.soft core)
            (nextVar + g.val) σ' hhi').trans (hite_eq i)
        · have hne_val : g.val ≠ g₀.val := fun hv => hgg (Fin.ext hv)
          have hσ'g : σ' (nextVar + g.val) = false := by
            have h2 : nextVar ≤ nextVar + g.val := Nat.le_add_right _ _
            simp [σ', hne_val, h2]
          exact (pb_relax_cost_false φ.soft[i].1 φ.soft[i].2 (coreMinWeight φ.soft core)
            (nextVar + g.val) σ' hmin_le hσ'g).trans (hite_eq i)

/-- **Unified One-Step Invariant of Unsatisfiability-Based WBO (`main.tex` §4.1):**
Under ANY valid relaxation-variable assignment `assign` (unshared or shared via complementary
dominant literals) and either `Equals1` or `AtMost1`, one WBO relaxation step preserves `WBOInv`,
has `0 < minC`, and decreases optimal cost by exactly `minC`: `φ.optCost = φ'.optCost + minC`. -/
theorem wboStepWithAssign_invariant (mode : CardMode) {φ : WBO} {nextVar : ℕ}
    (hinv : WBOInv φ nextVar) {core : List (Fin φ.soft.length)} {numVars : ℕ}
    {assign : Fin φ.soft.length → Option (Fin numVars)}
    (hvalid : ValidRelaxAssign φ core numVars assign)
    (hunsat : ∀ σ, φ.SatisfiesHard σ → ∃ i ∈ core, ¬ (φ.soft[i].1).Holds σ) :
    WBOInv (wboStepWithAssign mode φ nextVar core numVars assign).1
        (wboStepWithAssign mode φ nextVar core numVars assign).2.1 ∧
      0 < (wboStepWithAssign mode φ nextVar core numVars assign).2.2 ∧
      φ.optCost = (wboStepWithAssign mode φ nextVar core numVars assign).1.optCost +
        (wboStepWithAssign mode φ nextVar core numVars assign).2.2 := by
  obtain ⟨⟨σ₀, hσ₀⟩, hpos, hfresh⟩ := hinv
  have hne : core ≠ [] := by
    intro hempty
    obtain ⟨i, hi, _⟩ := hunsat σ₀ hσ₀
    rw [hempty] at hi; cases hi
  have hminPos : 0 < coreMinWeight φ.soft core := coreMinWeight_pos hne hpos
  obtain ⟨σ₁, hσ₁, _⟩ := wboStepWithAssign_extend_of_unsatCore mode hfresh hvalid hunsat hσ₀
  have hfeas' : (wboStepWithAssign mode φ nextVar core numVars assign).1.Feasible := ⟨σ₁, hσ₁⟩
  have hpos' : (wboStepWithAssign mode φ nextVar core numVars assign).1.AllPosWeights :=
    wboStepWithAssign_allPosWeights mode φ nextVar core numVars assign hne hpos
  have hfresh' : (wboStepWithAssign mode φ nextVar core numVars assign).1.freshVar ≤
      (wboStepWithAssign mode φ nextVar core numVars assign).2.1 :=
    wboStepWithAssign_freshVar_le mode φ nextVar core numVars assign hfresh
  have hopt_eq : φ.optCost =
      (wboStepWithAssign mode φ nextVar core numVars assign).1.optCost +
        coreMinWeight φ.soft core := by
    obtain ⟨σopt, hσopt, hσeq⟩ := WBO.exists_isOptimal_of_feasible ⟨σ₀, hσ₀⟩
    obtain ⟨τopt, hτopt, hτeq⟩ := WBO.exists_isOptimal_of_feasible hfeas'
    obtain ⟨σ', hσ'hard, hσ'cost⟩ :=
      wboStepWithAssign_extend_of_unsatCore mode hfresh hvalid hunsat hσopt.1
    have hle1 : (wboStepWithAssign mode φ nextVar core numVars assign).1.optCost +
        coreMinWeight φ.soft core ≤ φ.optCost := by
      have h1 := WBO.optCost_le_unsatCost hσ'hard
      omega
    have hle2 : φ.optCost ≤
        (wboStepWithAssign mode φ nextVar core numVars assign).1.optCost +
          coreMinWeight φ.soft core := by
      have ⟨hτhard, hτle⟩ := wboStepWithAssign_unsatCost_le mode φ nextVar core numVars assign
        hvalid hτopt.1
      have h2 := WBO.optCost_le_unsatCost hτhard
      omega
    omega
  exact ⟨⟨hfeas', hpos', hfresh'⟩, hminPos, hopt_eq⟩

/-! ### Strategy-Parameterized WBO Algorithm (`main.tex` §4.1) -/

/-- A core relaxation-variable sharing strategy: given a WBO formula `φ` and a duplicate-free
unsat core `core`, selects the number of fresh relaxation variables `numVars` and a valid
relaxation assignment `assign`. -/
structure SharingStrategy where
  /-- Number of fresh relaxation variables allocated for `core`. -/
  numVars : (φ : WBO) → (core : List (Fin φ.soft.length)) → ℕ
  /-- Assignment of core soft constraints to relaxation-variable slots. -/
  assign : (φ : WBO) → (core : List (Fin φ.soft.length)) →
    Fin φ.soft.length → Option (Fin (numVars φ core))
  /-- Validity of the assignment whenever `core` is duplicate-free. -/
  valid : ∀ φ core, core.Nodup → ValidRelaxAssign φ core (numVars φ core) (assign φ core)

/-- Standard unshared relaxation assignment: one distinct fresh variable per soft constraint in
`core` (`main.tex` §4.1, L564-575). -/
@[expose]
def unsharedAssign {m : ℕ} (core : List (Fin m)) (i : Fin m) : Option (Fin core.length) :=
  match h : findPos? core i with
  | none => none
  | some k => some ⟨k, (findPos?_eq_some_spec h).1⟩

/-- Standard unshared WBO strategy (`main.tex` §4.1, L551-575). -/
def unsharedStrategy : SharingStrategy where
  numVars _ core := core.length
  assign _ core := unsharedAssign core
  valid φ core _ := by
    refine ⟨fun i => ?_, fun i j g hne hi hj _ => ?_⟩
    · unfold unsharedAssign
      split
      · rename_i h
        simp [findPos?_eq_none_iff.1 h]
      · rename_i k h
        obtain ⟨hk, hki⟩ := findPos?_eq_some_spec h
        simp [hki ▸ List.getElem_mem hk]
    · unfold unsharedAssign at hi hj
      split at hi
      · cases hi
      · rename_i k1 h1
        split at hj
        · cases hj
        · rename_i k2 h2
          have hfeq : (⟨k1, (findPos?_eq_some_spec h1).1⟩ : Fin core.length) =
              ⟨k2, (findPos?_eq_some_spec h2).1⟩ :=
            (Option.some.inj hi).trans (Option.some.inj hj).symm
          have hk : k1 = k2 := congrArg Fin.val hfeq
          subst hk
          exact absurd (findPos?_injective h1 h2) hne

/-- Fuel-indexed WBO loop parameterized by any core-producing PB oracle `O`, cardinality mode
`mode`, and relaxation-variable sharing strategy `S` (`main.tex` §4.1). -/
@[expose]
def wboFuel (O : PBCoreOracle) (mode : CardMode) (S : SharingStrategy)
    (φ : WBO) (nextVar costLB : ℕ) : ℕ → Option (ℕ × (ℕ → Bool))
  | 0 =>
      match O.solve φ.hard (φ.soft.map Prod.fst) with
      | .sat σ => some (costLB, σ)
      | .unsat _ => none
  | fuel + 1 =>
      match O.solve φ.hard (φ.soft.map Prod.fst) with
      | .sat σ => some (costLB, σ)
      | .unsat coreIdx =>
          let core : List (Fin φ.soft.length) :=
            coreIdx.map fun i => ⟨i.val, by simpa using i.isLt⟩
          let step := wboStepWithAssign mode φ nextVar core (S.numVars φ core) (S.assign φ core)
          wboFuel O mode S step.1 step.2.1 (costLB + step.2.2) fuel

/-- Exact agreement of `wboFuel` with `φ.optCost` whenever `φ.optCost ≤ fuel`. -/
theorem wboFuel_correct (O : PBCoreOracle) (mode : CardMode) (S : SharingStrategy)
    (φ : WBO) (nextVar costLB fuel : ℕ) (hinv : WBOInv φ nextVar) (hfuel : φ.optCost ≤ fuel) :
    ∃ σ, wboFuel O mode S φ nextVar costLB fuel = some (costLB + φ.optCost, σ) ∧
      φ.IsOptimal σ := by
  induction fuel generalizing φ nextVar costLB with
  | zero =>
    have hopt0 : φ.optCost = 0 := Nat.eq_zero_of_le_zero hfuel
    simp only [wboFuel]
    cases hO : O.solve φ.hard (φ.soft.map Prod.fst) with
    | sat σ =>
      have hsat : φ.SatisfiesAll σ := by
        have ⟨hh, hs⟩ := O.sat_spec _ _ _ hO
        exact ⟨hh, fun p hp => hs p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
      refine ⟨σ, by simp [hopt0], hsat.1, fun _ _ => ?_⟩
      rw [WBO.unsatCost_eq_zero_of_satisfiesAll hsat]
      exact Nat.zero_le _
    | unsat coreIdx =>
      obtain ⟨σ, hσopt, hσeq⟩ := WBO.exists_isOptimal_of_feasible hinv.1
      have hsat := WBO.satisfiesAll_of_unsatCost_eq_zero hinv.2.1 hσopt.1 (hσeq.trans hopt0)
      obtain ⟨i, _, hfail⟩ := O.unsat_spec _ _ _ hO σ hsat.1
      have hhold : (φ.soft.map Prod.fst)[i].Holds σ := by
        have hlt : i.val < φ.soft.length := by simpa using i.isLt
        have hget : (φ.soft.map Prod.fst)[i] = φ.soft[i.val].1 := by simp
        rw [hget]
        exact hsat.2 _ (List.getElem_mem hlt)
      exact absurd hhold hfail
  | succ fuel ih =>
    simp only [wboFuel]
    cases hO : O.solve φ.hard (φ.soft.map Prod.fst) with
    | sat σ =>
      have hsat : φ.SatisfiesAll σ := by
        have ⟨hh, hs⟩ := O.sat_spec _ _ _ hO
        exact ⟨hh, fun p hp => hs p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
      have hopt0 : φ.optCost = 0 := WBO.optCost_eq_zero_of_satisfiesAll hsat
      refine ⟨σ, by simp [hopt0], hsat.1, fun _ _ => ?_⟩
      rw [WBO.unsatCost_eq_zero_of_satisfiesAll hsat]
      exact Nat.zero_le _
    | unsat coreIdx =>
      let core : List (Fin φ.soft.length) :=
        coreIdx.map fun i => ⟨i.val, by simpa using i.isLt⟩
      have hnodup : core.Nodup :=
        List.Nodup.map (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (O.unsat_nodup _ _ _ hO)
      have hunsat : ∀ σ, φ.SatisfiesHard σ → ∃ i ∈ core, ¬ (φ.soft[i].1).Holds σ := by
        intro σ hσ
        obtain ⟨i, hi, hfail⟩ := O.unsat_spec _ _ _ hO σ hσ
        refine ⟨⟨i.val, by simpa using i.isLt⟩, List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
        simpa [List.getElem_map] using hfail
      have hvalid := S.valid φ core hnodup
      have hstep := wboStepWithAssign_invariant mode hinv hvalid hunsat
      have hfuel' :
          (wboStepWithAssign mode φ nextVar core (S.numVars φ core) (S.assign φ core)).1.optCost ≤
            fuel := by
        have h1 := hstep.2.1
        have h2 := hstep.2.2
        omega
      obtain ⟨σ, hrun, hopt'⟩ :=
        ih _ _ (costLB +
          (wboStepWithAssign mode φ nextVar core (S.numVars φ core) (S.assign φ core)).2.2)
          hstep.1 hfuel'
      have hτ := wboStepWithAssign_unsatCost_le mode φ nextVar core (S.numVars φ core)
        (S.assign φ core) hvalid hopt'.1
      have hopt_le : φ.optCost ≤ φ.unsatCost σ := WBO.optCost_le_unsatCost hτ.1
      have hσeq :
          (wboStepWithAssign mode φ nextVar core (S.numVars φ core) (S.assign φ core)).1.unsatCost
            σ =
          (wboStepWithAssign mode φ nextVar core (S.numVars φ core) (S.assign φ core)).1.optCost :=
        (WBO.optCost_eq_of_isOptimal hopt').symm
      have heq : φ.unsatCost σ = φ.optCost := by
        have h2 := hstep.2.2
        have h3 : (wboStepWithAssign mode φ nextVar core (S.numVars φ core)
          (S.assign φ core)).2.2 = coreMinWeight φ.soft core := rfl
        have h4 := hτ.2
        omega
      refine ⟨σ, ?_, hτ.1, fun τ hτhard => heq.le.trans (WBO.optCost_le_unsatCost hτhard)⟩
      have h2 := hstep.2.2
      have hsum : costLB +
          (wboStepWithAssign mode φ nextVar core (S.numVars φ core) (S.assign φ core)).2.2 +
          (wboStepWithAssign mode φ nextVar core (S.numVars φ core) (S.assign φ core)).1.optCost =
          costLB + φ.optCost := by omega
      simpa only [hsum] using hrun

/-- Unsatisfiability-based WBO algorithm parameterized by PB core solver `O`, cardinality mode
`mode`, and relaxation-variable sharing strategy `S` (`main.tex` §4.1). -/
@[expose]
def wboWithStrategy (O : PBCoreOracle) (mode : CardMode) (S : SharingStrategy) (φ : WBO) :
    Option (ℕ × (ℕ → Bool)) :=
  wboFuel O mode S φ φ.freshVar 0 φ.totalWeight

/-- **Correctness of Unsatisfiability-Based WBO (`main.tex` §4.1):**
For every sound-and-complete core-producing PB solver `O`, cardinality mode `Equals1` or
`AtMost1`, valid relaxation-variable sharing strategy `S`, and feasible positive-weight WBO
formula `φ`, `wboWithStrategy` terminates and returns `φ.optCost` with an optimal assignment. -/
theorem wboWithStrategy_correct (O : PBCoreOracle) (mode : CardMode) (S : SharingStrategy)
    (φ : WBO) (hfeas : φ.Feasible) (hpos : φ.AllPosWeights) :
    ∃ σ, wboWithStrategy O mode S φ = some (φ.optCost, σ) ∧ φ.IsOptimal σ := by
  obtain ⟨σ₀, hσ₀⟩ := hfeas
  have hle : φ.optCost ≤ φ.totalWeight :=
    (WBO.optCost_le_unsatCost hσ₀).trans (φ.unsatCost_le_totalWeight σ₀)
  simpa [wboWithStrategy] using wboFuel_correct O mode S φ φ.freshVar 0 φ.totalWeight
    ⟨⟨σ₀, hσ₀⟩, hpos, le_rfl⟩ hle

/-- Standard unsatisfiability-based WBO algorithm without variable sharing (`main.tex` §4.1,
L551-575). -/
@[expose]
def wbo (O : PBCoreOracle) (mode : CardMode) (φ : WBO) : Option (ℕ × (ℕ → Bool)) :=
  wboWithStrategy O mode unsharedStrategy φ

/-- Correctness of standard unsatisfiability-based WBO (`main.tex` §4.1, L551-575). -/
theorem wbo_correct (O : PBCoreOracle) (mode : CardMode) (φ : WBO)
    (hfeas : φ.Feasible) (hpos : φ.AllPosWeights) :
    ∃ σ, wbo O mode φ = some (φ.optCost, σ) ∧ φ.IsOptimal σ :=
  wboWithStrategy_correct O mode unsharedStrategy φ hfeas hpos

/-- Concrete zero-oracle WBO solver instantiated with `musPBOracle`. -/
@[expose]
def wboConcrete (φ : WBO) : Option (ℕ × (ℕ → Bool)) :=
  wbo musPBOracle .equalsOne φ

/-- Zero-oracle correctness of `wboConcrete`. -/
theorem wboConcrete_correct (φ : WBO) (hfeas : φ.Feasible) (hpos : φ.AllPosWeights) :
    ∃ σ, wboConcrete φ = some (φ.optCost, σ) ∧ φ.IsOptimal σ :=
  wbo_correct musPBOracle .equalsOne φ hfeas hpos

end Papers.arxiv_0903_0843
