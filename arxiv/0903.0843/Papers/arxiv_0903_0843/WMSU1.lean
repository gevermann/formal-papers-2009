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

public import Papers.arxiv_0903_0843.CoreSolver
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Unsatisfiability-Based MaxSAT (`MSU1`) and Weighted MaxSAT (`WMSU1`)

This module formalizes Algorithm 1 (`msu1`, Fu & Malik 2006, `main.tex` §2.4, L330-395),
Algorithm 2 (`wmsu1`, `main.tex` §3, L419-465), and **Theorem 1 (Correctness of WMSU1)**
(`main.tex` §3, L506-513) of Manquinho, Marques-Silva, and Planes, *"Algorithms for Weighted
Boolean Optimization"* (`arXiv:0903.0843`).

## Main definitions

* `Papers.arxiv_0903_0843.CardMode`: cardinality constraint mode (`equalsOne` vs `atMostOne`,
  covering both Algorithm 1 line 13 and the `AtMost1` remark at `main.tex` L346-349).
* `Papers.arxiv_0903_0843.coreMinWeight`: minimum weight among soft clauses in an unsatisfiable
  core (`main.tex` Algorithm 2, lines 7-11).
* `Papers.arxiv_0903_0843.wmsu1Step`: single core-relaxation and clause-splitting iteration of
  Algorithm 2 (`main.tex` Algorithm 2, lines 7-27).
* `Papers.arxiv_0903_0843.wmsu1Fuel`, `wmsu1`, and `wmsu1Concrete`: computable implementations
  of Algorithm 2 (`wmsu1`), terminating within `φ.optCost ≤ φ.totalWeight` iterations.
* `Papers.arxiv_0903_0843.msu1Step`, `msu1Fuel`, and `msu1`: computable formalization of
  Algorithm 1 (`msu1`) returning `(|φ| - ν, ν, σ)` where `ν` is the count of true blocking
  variables (`main.tex` Algorithm 1, lines 16-18).

## Main results

* `wmsu1Step_invariant`: exact one-step optimal-cost drop `φ.optCost = φ'.optCost + minC`,
  preservation of feasibility, positive weights, and fresh-variable bounds.
* `wmsu1_correct` (**Theorem 1 — Correctness of WMSU1**, `main.tex` L506-509): for every
  sound-and-complete core-producing SAT solver `O` and either `Equals1` or `AtMost1` constraints,
  `wmsu1` terminates and returns `φ.optCost` together with an optimal assignment.
* `wmsu1Concrete_correct`: zero-oracle standalone correctness theorem for `wmsu1Concrete`.
* `msu1_correct`: correctness of Algorithm 1 (`msu1`) for both `Equals1` and `AtMost1`, proving
  `ν = optCost` and exact return value `|φ| - ν`.
* `wmsu1Step_collapses_replicas`: one `wmsu1` iteration with minimum core weight `minC` reduces
  optimal cost by `minC`, matching `minC` unit-weight iterations on `φ.replicateSoft`
  (`main.tex` §3, L500-504).
-/

public section

namespace Papers.arxiv_0903_0843

open Cslib.Logic.PL

/-! ### Cardinality Constraint Mode (`Equals1` vs `AtMost1`) -/

/-- Choice of cardinality constraint added over the fresh relaxation variables of an iteration:
`equalsOne` (`∑ r = 1`, Algorithm 1 line 13 / Algorithm 2 line 25) or `atMostOne` (`∑ r ≤ 1`,
`main.tex` L346-349 and Example 4 L624). -/
inductive CardMode where
  /-- Exact-one constraint `∑ r = 1`. -/
  | equalsOne
  /-- At-most-one constraint `∑ r ≤ 1`. -/
  | atMostOne
  deriving DecidableEq, Repr

namespace CardMode

/-- CNF encoding of the cardinality constraint over `rs` using `Cslib.Logic.PL.CNF.exactlyOne`
or `CNF.atMostOne`. -/
@[expose]
def encodeCNF : CardMode → List ℕ → CNF ℕ
  | equalsOne, rs => CNF.exactlyOne rs
  | atMostOne, rs => CNF.atMostOne rs

/-- Native pseudo-Boolean encoding of the cardinality constraint over `rs`. -/
@[expose]
def encodePB : CardMode → List ℕ → List PBConstr
  | equalsOne, rs => pbEqualsOne rs
  | atMostOne, rs => [pbAtMostOne rs]

/-- Satisfying `mode.encodeCNF rs` forces at most one variable in `rs` to be `true`. -/
theorem atMostOne_of_eval_encodeCNF {mode : CardMode} {rs : List ℕ} {σ : ℕ → Bool}
    (h : (mode.encodeCNF rs).eval σ = true) :
    ∀ x ∈ rs, ∀ y ∈ rs, σ x = true → σ y = true → x = y := by
  cases mode with
  | equalsOne => exact ((CNF.eval_exactlyOne σ rs).1 h).2
  | atMostOne => exact (CNF.eval_atMostOne σ rs).1 h

/-- Setting a unique variable `r₀ ∈ rs` to `true` satisfies `mode.encodeCNF rs` in both modes. -/
theorem eval_encodeCNF_of_unique (mode : CardMode) {rs : List ℕ} {σ : ℕ → Bool} {r₀ : ℕ}
    (hr₀ : r₀ ∈ rs) (h : ∀ r ∈ rs, σ r = true ↔ r = r₀) :
    (mode.encodeCNF rs).eval σ = true := by
  cases mode with
  | equalsOne => exact CNF.eval_exactlyOne_of_iff hr₀ h
  | atMostOne =>
    refine (CNF.eval_atMostOne σ rs).2 fun x hx y hy hσx hσy => ?_
    rw [(h x hx).1 hσx, (h y hy).1 hσy]

/-- Every variable occurring in `mode.encodeCNF rs` belongs to `rs`. -/
theorem mem_of_mem_vars_encodeCNF {mode : CardMode} {rs : List ℕ} {v : ℕ}
    (hv : v ∈ (mode.encodeCNF rs).vars) : v ∈ rs := by
  rw [CNF.mem_vars] at hv
  obtain ⟨c, hc, b, hmem⟩ := hv
  cases mode with
  | equalsOne => exact CNF.fst_mem_of_mem_exactlyOne hc hmem
  | atMostOne => exact CNF.fst_mem_of_mem_atMostOne hc hmem

/-- Satisfying `mode.encodePB rs` forces `countTrue σ rs ≤ 1`. -/
theorem countTrue_le_one_of_encodePB {mode : CardMode} {rs : List ℕ} {σ : ℕ → Bool}
    (h : ∀ c ∈ mode.encodePB rs, c.Holds σ) : countTrue σ rs ≤ 1 := by
  cases mode with
  | equalsOne => exact Nat.le_of_eq ((holds_pbEqualsOne_iff σ rs).1 h)
  | atMostOne =>
    exact (holds_pbAtMostOne_iff σ rs).1 (h _ List.mem_cons_self)

/-- Setting a unique variable `r₀ ∈ rs` to `true` satisfies `mode.encodePB rs` in both modes. -/
theorem holds_encodePB_of_unique (mode : CardMode) {rs : List ℕ} (hnodup : rs.Nodup)
    {σ : ℕ → Bool} {r₀ : ℕ} (hr₀ : r₀ ∈ rs) (h : ∀ r ∈ rs, σ r = true ↔ r = r₀) :
    ∀ c ∈ mode.encodePB rs, c.Holds σ := by
  have hcnt : countTrue σ rs = 1 := countTrue_eq_one_of_unique hnodup hr₀ h
  cases mode with
  | equalsOne => exact (holds_pbEqualsOne_iff σ rs).2 hcnt
  | atMostOne =>
    intro c hc
    simp only [encodePB, List.mem_singleton] at hc
    subst hc
    exact (holds_pbAtMostOne_iff σ rs).2 (Nat.le_of_eq hcnt)

/-- Every variable occurring in any constraint of `mode.encodePB rs` belongs to `rs`. -/
theorem mem_of_mem_vars_encodePB {mode : CardMode} {rs : List ℕ} {c : PBConstr}
    (hc : c ∈ mode.encodePB rs) {v : ℕ} (hv : v ∈ c.vars) : v ∈ rs := by
  cases mode with
  | equalsOne =>
    simp only [encodePB, mem_pbEqualsOne_iff] at hc
    rcases hc with rfl | rfl
    · exact mem_vars_pbAtLeastOne.1 hv
    · exact mem_vars_pbAtMostOne.1 hv
  | atMostOne =>
    simp only [encodePB, List.mem_singleton] at hc
    subst hc
    exact mem_vars_pbAtMostOne.1 hv

end CardMode

/-! ### Minimum Core Weight Helpers -/

/-- Minimum weight among soft items indexed by `core` (`main.tex` Algorithm 2, lines 7-11). -/
@[expose]
def coreMinWeight {α : Type*} (soft : List (α × ℕ)) (core : List (Fin soft.length)) : ℕ :=
  match core with
  | [] => 0
  | i :: rest => rest.foldl (fun acc j => min acc soft[j].2) soft[i].2

private theorem foldl_min_le_init {β : Type*} (f : β → ℕ) (xs : List β) (init : ℕ) :
    xs.foldl (fun acc x => min acc (f x)) init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih (min init (f x))).trans (Nat.min_le_left _ _)

private theorem foldl_min_le_of_mem {β : Type*} (f : β → ℕ) {xs : List β} {init : ℕ}
    {y : β} (hy : y ∈ xs) :
    xs.foldl (fun acc x => min acc (f x)) init ≤ f y := by
  induction xs generalizing init with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hy with rfl | hxs
    · exact (foldl_min_le_init f xs (min init (f y))).trans (Nat.min_le_right _ _)
    · exact ih hxs

private theorem lt_foldl_min {β : Type*} (f : β → ℕ) {xs : List β} {init b : ℕ}
    (hinit : b < init) (hxs : ∀ x ∈ xs, b < f x) :
    b < xs.foldl (fun acc x => min acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (lt_min hinit (hxs x List.mem_cons_self))
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

/-- `coreMinWeight soft core` is at most the weight of every soft item in `core`. -/
theorem coreMinWeight_le {α : Type*} {soft : List (α × ℕ)} {core : List (Fin soft.length)}
    {i : Fin soft.length} (hi : i ∈ core) :
    coreMinWeight soft core ≤ soft[i].2 := by
  cases core with
  | nil => cases hi
  | cons a rest =>
    simp only [coreMinWeight]
    rcases List.mem_cons.1 hi with rfl | hrest
    · exact foldl_min_le_init (fun j : Fin soft.length => soft[j].2) rest soft[i].2
    · exact foldl_min_le_of_mem (fun j : Fin soft.length => soft[j].2) hrest

/-- When `core` is nonempty and all soft items have positive weight, `coreMinWeight` is positive. -/
theorem coreMinWeight_pos {α : Type*} {soft : List (α × ℕ)} {core : List (Fin soft.length)}
    (hne : core ≠ []) (hpos : ∀ p ∈ soft, 0 < p.2) :
    0 < coreMinWeight soft core := by
  cases core with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [coreMinWeight]
    exact lt_foldl_min (fun j : Fin soft.length => soft[j].2) (hpos _ (List.getElem_mem a.isLt))
      (fun j _ => hpos _ (List.getElem_mem j.isLt))

/-! ### List Index-Lookup & Fresh-Variable Helpers -/

/-- Position of `x` in `xs`, or `none` if `x ∉ xs`. -/
@[expose]
def findPos? {α : Type*} [DecidableEq α] : List α → α → Option ℕ
  | [], _ => none
  | a :: as, x =>
      if a = x then some 0 else (findPos? as x).map (· + 1)

/-- `findPos? xs x = none` iff `x ∉ xs`. -/
theorem findPos?_eq_none_iff {α : Type*} [DecidableEq α] {xs : List α} {x : α} :
    findPos? xs x = none ↔ x ∉ xs := by
  induction xs with
  | nil => simp [findPos?]
  | cons a as ih =>
    simp only [findPos?, List.mem_cons, not_or]
    split_ifs with h
    · subst h; simp
    · simp [ih, Ne.symm h]

/-- If `findPos? xs x = some k`, then `k < xs.length` and `xs[k] = x`. -/
theorem findPos?_eq_some_spec {α : Type*} [DecidableEq α] {xs : List α} {x : α} {k : ℕ}
    (h : findPos? xs x = some k) :
    ∃ hk : k < xs.length, xs[k]'hk = x := by
  induction xs generalizing k with
  | nil => simp [findPos?] at h
  | cons a as ih =>
    simp only [findPos?] at h
    split_ifs at h with ha
    · cases h; exact ⟨by simp, ha⟩
    · cases hp : findPos? as x with
      | none => simp [hp] at h
      | some k' =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hk', heq⟩ := ih hp
        exact ⟨by simp; omega, by simpa using heq⟩

/-- For a duplicate-free list `xs`, `findPos? xs xs[k] = some k`. -/
theorem findPos?_of_getElem {α : Type*} [DecidableEq α] {xs : List α} (hnodup : xs.Nodup)
    {k : ℕ} (hk : k < xs.length) :
    findPos? xs (xs[k]'hk) = some k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    cases k with
    | zero => simp [findPos?]
    | succ k' =>
      simp only [List.getElem_cons_succ, findPos?]
      have hne : a ≠ as[k']'(by simpa using hk) := fun heq =>
        hnodup.1 (heq ▸ List.getElem_mem (by simpa using hk))
      rw [ite_eq_right_iff.2 (fun h => absurd h hne), ih hnodup.2 (by simpa using hk)]
      rfl

/-- `findPos?` is injective on values returning the same index `k`. -/
theorem findPos?_injective {α : Type*} [DecidableEq α] {xs : List α} {x y : α} {k : ℕ}
    (hx : findPos? xs x = some k) (hy : findPos? xs y = some k) : x = y := by
  obtain ⟨_, hxe⟩ := findPos?_eq_some_spec hx
  obtain ⟨_, hye⟩ := findPos?_eq_some_spec hy
  exact hxe.symm.trans hye

private theorem list_map_finRange_getElem {α : Type*} (xs : List α) :
    (List.finRange xs.length).map (fun i => xs[i]) = xs :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

private theorem list_sum_finRange {α : Type*} (xs : List α) (f : α → ℕ) :
    ((List.finRange xs.length).map fun i => f xs[i]).sum = (xs.map f).sum := by
  have h : (List.finRange xs.length).map (fun i => f xs[i]) =
      ((List.finRange xs.length).map fun i => xs[i]).map f := by
    rw [List.map_map]; rfl
  rw [h, list_map_finRange_getElem]

private theorem sum_le_of_pointwise {α : Type*} (xs : List α) (a b : α → ℕ)
    (h : ∀ x ∈ xs, a x ≤ b x) : (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

private theorem sum_le_add_of_atMostOne {α : Type*} (xs : List α) (hnodup : xs.Nodup)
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
        refine sum_le_of_pointwise xs a b fun y hy => ?_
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

private theorem sum_add_eq_of_unique {α : Type*} (xs : List α) (hnodup : xs.Nodup)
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

private theorem sum_flatMap_map {α β : Type*} (xs : List α) (f : α → List β) (g : β → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-! ### Algorithm 2: `wmsu1` (`main.tex` §3, L419-465) -/

/-- Relaxation of a single soft clause entry `φ.soft[i]` in Algorithm 2 (`wmsu1`, lines 15-24):
if `i` is at position `k` in `core`, introduce fresh variable `nextVar + k`; if `w > minC`, split
into `(ω, w - minC)` and `((nextVar + k, true) :: ω, minC)`; else replace with
`((nextVar + k, true) :: ω, minC)`. -/
@[expose]
def wmsu1RelaxEntry (φ : WPMaxSAT) (nextVar minC : ℕ) (core : List (Fin φ.soft.length))
    (i : Fin φ.soft.length) : List (Clause ℕ × ℕ) :=
  let p := φ.soft[i]
  match findPos? core i with
  | none => [p]
  | some k =>
      let relaxed : Clause ℕ := (nextVar + k, true) :: p.1
      if minC < p.2 then [(p.1, p.2 - minC), (relaxed, minC)]
      else [(relaxed, minC)]

/-- Single UNSAT-core iteration of Algorithm 2 (`wmsu1`, `main.tex` §3, L431-457). Returns the
updated working formula, next fresh variable index, and `minC` added to `cost_lb`. -/
@[expose]
def wmsu1Step (mode : CardMode) (φ : WPMaxSAT) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) : WPMaxSAT × ℕ × ℕ :=
  let minC := coreMinWeight φ.soft core
  let newVars := (List.range core.length).map (nextVar + ·)
  let newHard := φ.hard ++ mode.encodeCNF newVars
  let newSoft := (List.finRange φ.soft.length).flatMap (wmsu1RelaxEntry φ nextVar minC core)
  (⟨newHard, newSoft⟩, nextVar + core.length, minC)

/-- Loop invariant for Algorithm 2 (`wmsu1`): feasible hard clauses, strictly positive soft
weights, and all variables below `nextVar`. -/
@[expose]
def WMSU1Inv (φ : WPMaxSAT) (nextVar : ℕ) : Prop :=
  φ.Feasible ∧ φ.AllPosWeights ∧ φ.freshVar ≤ nextVar

private theorem wmsu1Step_freshVar_le (mode : CardMode) (φ : WPMaxSAT) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (hfresh : φ.freshVar ≤ nextVar) :
    (wmsu1Step mode φ nextVar core).1.freshVar ≤ nextVar + core.length := by
  apply listFreshVar_le_of_forall_lt
  intro v hv
  rw [WPMaxSAT.mem_vars_iff] at hv
  simp only [wmsu1Step] at hv
  rcases hv with hhard | hsoft
  · rw [CNF.mem_vars] at hhard
    obtain ⟨c, hc, b, hmem⟩ := hhard
    rcases List.mem_append.1 hc with hc0 | hcard
    · have hv0 : v < φ.freshVar :=
        lt_listFreshVar (List.mem_append_left _ (CNF.mem_vars.2 ⟨c, hc0, b, hmem⟩))
      omega
    · have hvnew : v ∈ (List.range core.length).map (nextVar + ·) :=
        CardMode.mem_of_mem_vars_encodeCNF (CNF.mem_vars.2 ⟨c, hcard, b, hmem⟩)
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hvnew
      rw [List.mem_range] at hk
      omega
  · rw [CNF.mem_vars] at hsoft
    obtain ⟨c, hc, b, hmem⟩ := hsoft
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, _, hpi⟩ := List.mem_flatMap.1 hp
    simp only [wmsu1RelaxEntry] at hpi
    cases hpos : findPos? core i with
    | none =>
      simp only [hpos, List.mem_singleton] at hpi
      subst hpi
      have hv0 : v < φ.freshVar := lt_listFreshVar (List.mem_append_right _
        (CNF.mem_vars.2 ⟨φ.soft[i].1, List.mem_map.2 ⟨φ.soft[i], List.getElem_mem i.isLt, rfl⟩,
          b, hmem⟩))
      omega
    | some k =>
      obtain ⟨hk, _⟩ := findPos?_eq_some_spec hpos
      simp only [hpos] at hpi
      have hclause_or : p.1 = φ.soft[i].1 ∨ p.1 = (nextVar + k, true) :: φ.soft[i].1 := by
        split_ifs at hpi with hgt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
          rcases hpi with rfl | rfl
          · left; rfl
          · right; rfl
        · simp only [List.mem_singleton] at hpi
          subst hpi; right; rfl
      rcases hclause_or with heq | heq
      · rw [heq] at hmem
        have hv0 : v < φ.freshVar := lt_listFreshVar (List.mem_append_right _
          (CNF.mem_vars.2 ⟨φ.soft[i].1, List.mem_map.2 ⟨φ.soft[i], List.getElem_mem i.isLt, rfl⟩,
            b, hmem⟩))
        omega
      · rw [heq] at hmem
        rcases List.mem_cons.1 hmem with hhead | htail
        · have : v = nextVar + k := congrArg Prod.fst hhead
          omega
        · have hv0 : v < φ.freshVar := lt_listFreshVar (List.mem_append_right _
            (CNF.mem_vars.2 ⟨φ.soft[i].1, List.mem_map.2 ⟨φ.soft[i], List.getElem_mem i.isLt, rfl⟩,
              b, htail⟩))
          omega

private theorem wmsu1Step_allPosWeights (mode : CardMode) (φ : WPMaxSAT) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (hne : core ≠ []) (hpos : φ.AllPosWeights) :
    (wmsu1Step mode φ nextVar core).1.AllPosWeights := by
  have hminPos : 0 < coreMinWeight φ.soft core := coreMinWeight_pos hne hpos
  intro p hp
  simp only [wmsu1Step] at hp
  obtain ⟨i, _, hpi⟩ := List.mem_flatMap.1 hp
  simp only [wmsu1RelaxEntry] at hpi
  cases hfind : findPos? core i with
  | none =>
    simp only [hfind, List.mem_singleton] at hpi
    subst hpi
    exact hpos _ (List.getElem_mem i.isLt)
  | some k =>
    simp only [hfind] at hpi
    split_ifs at hpi with hgt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
      rcases hpi with rfl | rfl
      · dsimp only; omega
      · exact hminPos
    · simp only [List.mem_singleton] at hpi
      subst hpi
      exact hminPos

private def wmsu1EntryCost (φ : WPMaxSAT) (nextVar minC : ℕ) (core : List (Fin φ.soft.length))
    (σ : ℕ → Bool) (i : Fin φ.soft.length) : ℕ :=
  ((wmsu1RelaxEntry φ nextVar minC core i).map
    fun p => if p.1.eval σ = true then 0 else p.2).sum

private theorem wmsu1Step_unsatCost_eq_sum (mode : CardMode) (φ : WPMaxSAT) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (σ : ℕ → Bool) :
    (wmsu1Step mode φ nextVar core).1.unsatCost σ =
      ((List.finRange φ.soft.length).map
        (wmsu1EntryCost φ nextVar (coreMinWeight φ.soft core) core σ)).sum := by
  simp only [WPMaxSAT.unsatCost_eq_sum, wmsu1Step]
  exact sum_flatMap_map _ _ _

private theorem clause_relax_cost_bound (c : Clause ℕ) (w minC r : ℕ) (σ : ℕ → Bool)
    (hle : minC ≤ w) :
    (if c.eval σ = true then 0 else w) ≤
      ((if minC < w then [(c, w - minC), ((r, true) :: c, minC)]
        else [((r, true) :: c, minC)]).map
        fun p => if p.1.eval σ = true then 0 else p.2).sum +
        if σ r = true then minC else 0 := by
  by_cases hgt : minC < w
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Clause.eval_cons, Literal.eval_mk, beq_true]
    cases c.eval σ <;> cases σ r <;> simp <;> omega
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Clause.eval_cons, Literal.eval_mk, beq_true]
    cases c.eval σ <;> cases σ r <;> simp <;> omega

private theorem clause_relax_cost_true (c : Clause ℕ) (w minC r : ℕ) (σ : ℕ → Bool)
    (hle : minC ≤ w) (hfail : c.eval σ = false) (hr : σ r = true) :
    ((if minC < w then [(c, w - minC), ((r, true) :: c, minC)]
      else [((r, true) :: c, minC)]).map
      fun p => if p.1.eval σ = true then 0 else p.2).sum + minC =
    if c.eval σ = true then 0 else w := by
  by_cases hgt : minC < w
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Clause.eval_cons, Literal.eval_mk, hr, beq_true, Bool.true_or, hfail,
      Bool.false_eq_true]
    omega
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Clause.eval_cons, Literal.eval_mk, hr, beq_true, Bool.true_or, hfail,
      Bool.false_eq_true]
    omega

private theorem clause_relax_cost_false (c : Clause ℕ) (w minC r : ℕ) (σ : ℕ → Bool)
    (hle : minC ≤ w) (hr : σ r = false) :
    ((if minC < w then [(c, w - minC), ((r, true) :: c, minC)]
      else [((r, true) :: c, minC)]).map
      fun p => if p.1.eval σ = true then 0 else p.2).sum =
    if c.eval σ = true then 0 else w := by
  by_cases hgt : minC < w
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Clause.eval_cons, Literal.eval_mk, hr, beq_true, Bool.false_or]
    cases c.eval σ
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, add_zero]
  · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Clause.eval_cons, Literal.eval_mk, hr, beq_true, Bool.false_or]
    cases c.eval σ
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]

private theorem wmsu1EntryCost_le_and_bound (φ : WPMaxSAT) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) (σ : ℕ → Bool) (i : Fin φ.soft.length) :
    (if φ.soft[i].1.eval σ = true then 0 else φ.soft[i].2) ≤
      wmsu1EntryCost φ nextVar (coreMinWeight φ.soft core) core σ i +
        if ∃ k, findPos? core i = some k ∧ σ (nextVar + k) = true
        then coreMinWeight φ.soft core else 0 := by
  unfold wmsu1EntryCost wmsu1RelaxEntry
  cases hfind : findPos? core i with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, add_zero, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    exact le_rfl
  | some k =>
    obtain ⟨hk, hki⟩ := findPos?_eq_some_spec hfind
    have hmem : i ∈ core := hki ▸ List.getElem_mem hk
    have hmin_le : coreMinWeight φ.soft core ≤ φ.soft[i].2 := coreMinWeight_le hmem
    have hex : (∃ k', some k = some k' ∧ σ (nextVar + k') = true) ↔ σ (nextVar + k) = true := by
      simp
    simp only [hex]
    exact clause_relax_cost_bound φ.soft[i].1 φ.soft[i].2 (coreMinWeight φ.soft core)
      (nextVar + k) σ hmin_le

/-- **One-Step Cost Inequality for `wmsu1Step`:** every assignment satisfying the relaxed hard
clauses satisfies `φ.hard` and has `φ.unsatCost σ ≤ φ'.unsatCost σ + minC`. -/
theorem wmsu1Step_unsatCost_le (mode : CardMode) (φ : WPMaxSAT) (nextVar : ℕ)
    (core : List (Fin φ.soft.length)) {σ : ℕ → Bool}
    (hσ : (wmsu1Step mode φ nextVar core).1.SatisfiesHard σ) :
    φ.SatisfiesHard σ ∧
      φ.unsatCost σ ≤ (wmsu1Step mode φ nextVar core).1.unsatCost σ +
        coreMinWeight φ.soft core := by
  simp only [WPMaxSAT.satisfiesHard_iff, wmsu1Step, CNF.eval_append, Bool.and_eq_true] at hσ
  refine ⟨hσ.1, ?_⟩
  rw [wmsu1Step_unsatCost_eq_sum]
  have horig : φ.unsatCost σ = ((List.finRange φ.soft.length).map
      fun i => if φ.soft[i].1.eval σ = true then 0 else φ.soft[i].2).sum := by
    rw [WPMaxSAT.unsatCost_eq_sum]
    exact (list_sum_finRange φ.soft fun p => if p.1.eval σ = true then 0 else p.2).symm
  rw [horig]
  classical
  have hatMost := CardMode.atMostOne_of_eval_encodeCNF hσ.2
  refine sum_le_add_of_atMostOne (List.finRange φ.soft.length) (List.nodup_finRange _)
    (fun i => if φ.soft[i].1.eval σ = true then 0 else φ.soft[i].2)
    (wmsu1EntryCost φ nextVar (coreMinWeight φ.soft core) core σ)
    (fun i => ∃ k, findPos? core i = some k ∧ σ (nextVar + k) = true)
    (coreMinWeight φ.soft core)
    (fun i _ => wmsu1EntryCost_le_and_bound φ nextVar core σ i) ?_
  rintro x _ y _ ⟨kx, hkx, hσx⟩ ⟨ky, hky, hσy⟩
  obtain ⟨hltx, _⟩ := findPos?_eq_some_spec hkx
  obtain ⟨hlty, _⟩ := findPos?_eq_some_spec hky
  have hmx : nextVar + kx ∈ (List.range core.length).map (nextVar + ·) :=
    List.mem_map.2 ⟨kx, List.mem_range.2 hltx, rfl⟩
  have hmy : nextVar + ky ∈ (List.range core.length).map (nextVar + ·) :=
    List.mem_map.2 ⟨ky, List.mem_range.2 hlty, rfl⟩
  have heq : nextVar + kx = nextVar + ky := hatMost _ hmx _ hmy hσx hσy
  have hk_eq : kx = ky := by omega
  subst hk_eq
  exact findPos?_injective hkx hky

private theorem wmsu1Step_extend_of_unsatCore (mode : CardMode) {φ : WPMaxSAT} {nextVar : ℕ}
    (hfresh : φ.freshVar ≤ nextVar) {core : List (Fin φ.soft.length)} (hnodup : core.Nodup)
    (hunsat : ∀ σ, φ.SatisfiesHard σ → ∃ i ∈ core, (φ.soft[i].1).eval σ ≠ true)
    {σ : ℕ → Bool} (hσ : φ.SatisfiesHard σ) :
    ∃ σ', (wmsu1Step mode φ nextVar core).1.SatisfiesHard σ' ∧
      (wmsu1Step mode φ nextVar core).1.unsatCost σ' + coreMinWeight φ.soft core =
        φ.unsatCost σ := by
  obtain ⟨i₀, hi₀, hfail⟩ := hunsat σ hσ
  obtain ⟨k₀, hk₀, hget₀⟩ := List.mem_iff_getElem.1 hi₀
  let σ' : ℕ → Bool := fun v =>
    if v = nextVar + k₀ then true else if nextVar ≤ v then false else σ v
  have hagree_lt : ∀ v, v < nextVar → σ' v = σ v := fun v hv => by
    have h1 : v ≠ nextVar + k₀ := by omega
    have h2 : ¬ nextVar ≤ v := by omega
    simp [σ', h1, h2]
  have hagree_hard : ∀ v ∈ φ.hard.vars, σ' v = σ v := fun v hv =>
    hagree_lt v (lt_of_lt_of_le (lt_listFreshVar (List.mem_append_left _ hv)) hfresh)
  have hagree_clause : ∀ i : Fin φ.soft.length, φ.soft[i].1.eval σ' = φ.soft[i].1.eval σ := by
    intro i
    have h1 : CNF.eval σ' [φ.soft[i].1] = CNF.eval σ [φ.soft[i].1] := by
      refine CNF.eval_congr fun v hv => hagree_lt v (lt_of_lt_of_le ?_ hfresh)
      rw [CNF.mem_vars] at hv
      obtain ⟨c, hc, b, hmem⟩ := hv
      rw [List.mem_singleton] at hc
      subst hc
      exact lt_listFreshVar (List.mem_append_right _
        (CNF.mem_vars.2 ⟨φ.soft[i].1, List.mem_map.2 ⟨φ.soft[i], List.getElem_mem i.isLt, rfl⟩,
          b, hmem⟩))
    simpa [CNF.eval_cons, CNF.eval_nil] using h1
  have hcard : (mode.encodeCNF ((List.range core.length).map (nextVar + ·))).eval σ' = true := by
    refine CardMode.eval_encodeCNF_of_unique mode
      (List.mem_map.2 ⟨k₀, List.mem_range.2 hk₀, rfl⟩) ?_
    intro r hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
    simp only [σ']
    by_cases heq : k = k₀
    · simp [heq]
    · have hge : nextVar ≤ nextVar + k := Nat.le_add_right _ _
      simp [heq, hge]
  refine ⟨σ', ?_, ?_⟩
  · simp only [WPMaxSAT.satisfiesHard_iff, wmsu1Step, CNF.eval_append, Bool.and_eq_true]
    exact ⟨(WPMaxSAT.satisfiesHard_congr hagree_hard).2 hσ, hcard⟩
  · rw [wmsu1Step_unsatCost_eq_sum]
    have horig : φ.unsatCost σ = ((List.finRange φ.soft.length).map
        fun i => if φ.soft[i].1.eval σ = true then 0 else φ.soft[i].2).sum := by
      rw [WPMaxSAT.unsatCost_eq_sum]
      exact (list_sum_finRange φ.soft fun p => if p.1.eval σ = true then 0 else p.2).symm
    rw [horig]
    have hpos₀ : findPos? core i₀ = some k₀ := by
      rw [← hget₀]; exact findPos?_of_getElem hnodup hk₀
    have hmin_le₀ : coreMinWeight φ.soft core ≤ φ.soft[i₀].2 := coreMinWeight_le hi₀
    refine sum_add_eq_of_unique (List.finRange φ.soft.length) (List.nodup_finRange _)
      (fun i => if φ.soft[i].1.eval σ = true then 0 else φ.soft[i].2)
      (wmsu1EntryCost φ nextVar (coreMinWeight φ.soft core) core σ')
      i₀ (List.mem_finRange i₀) (coreMinWeight φ.soft core) ?_ ?_
    · have hfail' : φ.soft[i₀].1.eval σ = false := by
        cases h : φ.soft[i₀].1.eval σ
        · rfl
        · exact absurd h hfail
      have hfailσ' : φ.soft[i₀].1.eval σ' = false := (hagree_clause i₀).trans hfail'
      have hσ'k₀ : σ' (nextVar + k₀) = true := by simp [σ']
      unfold wmsu1EntryCost wmsu1RelaxEntry
      rw [hpos₀]
      have h := clause_relax_cost_true φ.soft[i₀].1 φ.soft[i₀].2 (coreMinWeight φ.soft core)
        (nextVar + k₀) σ' hmin_le₀ hfailσ' hσ'k₀
      rw [hagree_clause i₀] at h
      exact h
    · intro i _ hne
      unfold wmsu1EntryCost wmsu1RelaxEntry
      cases hfind : findPos? core i with
      | none =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hagree_clause i]
      | some k =>
        obtain ⟨hk, hki⟩ := findPos?_eq_some_spec hfind
        have hmem : i ∈ core := hki ▸ List.getElem_mem hk
        have hmin_le : coreMinWeight φ.soft core ≤ φ.soft[i].2 := coreMinWeight_le hmem
        have hk_ne : k ≠ k₀ := fun heq => by
          subst heq
          exact hne (hki.symm.trans hget₀)
        have hσ'k : σ' (nextVar + k) = false := by
          have h2 : nextVar ≤ nextVar + k := Nat.le_add_right _ _
          simp [σ', hk_ne, h2]
        have h := clause_relax_cost_false φ.soft[i].1 φ.soft[i].2 (coreMinWeight φ.soft core)
          (nextVar + k) σ' hmin_le hσ'k
        rw [hagree_clause i] at h
        exact h

/-- **One-Step Invariant of Algorithm 2 (`wmsu1`):**
Given `WMSU1Inv φ nextVar` and an unsatisfiable core `core`, one iteration of `wmsu1Step`
preserves `WMSU1Inv`, satisfies `0 < minC`, and decreases optimal cost by exactly `minC`:
`φ.optCost = φ'.optCost + minC`. -/
theorem wmsu1Step_invariant (mode : CardMode) {φ : WPMaxSAT} {nextVar : ℕ}
    (hinv : WMSU1Inv φ nextVar) {core : List (Fin φ.soft.length)} (hnodup : core.Nodup)
    (hunsat : ∀ σ, φ.SatisfiesHard σ → ∃ i ∈ core, (φ.soft[i].1).eval σ ≠ true) :
    WMSU1Inv (wmsu1Step mode φ nextVar core).1 (wmsu1Step mode φ nextVar core).2.1 ∧
      0 < (wmsu1Step mode φ nextVar core).2.2 ∧
      φ.optCost = (wmsu1Step mode φ nextVar core).1.optCost +
        (wmsu1Step mode φ nextVar core).2.2 := by
  obtain ⟨hfeas, hpos, hfresh⟩ := hinv
  obtain ⟨σ₀, hσ₀⟩ := hfeas
  have hne : core ≠ [] := by
    intro hempty
    obtain ⟨i, hi, _⟩ := hunsat σ₀ hσ₀
    rw [hempty] at hi
    cases hi
  have hminPos : 0 < coreMinWeight φ.soft core := coreMinWeight_pos hne hpos
  obtain ⟨σ₁, hσ₁, _⟩ := wmsu1Step_extend_of_unsatCore mode hfresh hnodup hunsat hσ₀
  have hfeas' : (wmsu1Step mode φ nextVar core).1.Feasible := ⟨σ₁, hσ₁⟩
  have hpos' : (wmsu1Step mode φ nextVar core).1.AllPosWeights :=
    wmsu1Step_allPosWeights mode φ nextVar core hne hpos
  have hfresh' : (wmsu1Step mode φ nextVar core).1.freshVar ≤
      (wmsu1Step mode φ nextVar core).2.1 :=
    wmsu1Step_freshVar_le mode φ nextVar core hfresh
  have hopt_eq : φ.optCost = (wmsu1Step mode φ nextVar core).1.optCost +
      coreMinWeight φ.soft core := by
    obtain ⟨σopt, hσopt, hσeq⟩ := WPMaxSAT.exists_isOptimal_of_feasible ⟨σ₀, hσ₀⟩
    obtain ⟨τopt, hτopt, hτeq⟩ := WPMaxSAT.exists_isOptimal_of_feasible hfeas'
    obtain ⟨σ', hσ'hard, hσ'cost⟩ :=
      wmsu1Step_extend_of_unsatCore mode hfresh hnodup hunsat hσopt.1
    have hle1 : (wmsu1Step mode φ nextVar core).1.optCost + coreMinWeight φ.soft core ≤
        φ.optCost := by
      have h1 := WPMaxSAT.optCost_le_unsatCost hσ'hard
      omega
    have hle2 : φ.optCost ≤
        (wmsu1Step mode φ nextVar core).1.optCost + coreMinWeight φ.soft core := by
      have ⟨hτhard, hτle⟩ := wmsu1Step_unsatCost_le mode φ nextVar core hτopt.1
      have h2 := WPMaxSAT.optCost_le_unsatCost hτhard
      omega
    omega
  exact ⟨⟨hfeas', hpos', hfresh'⟩, hminPos, hopt_eq⟩

/-- Fuel-indexed computable loop implementing Algorithm 2 (`wmsu1`, `main.tex` §3, L422-460). -/
@[expose]
def wmsu1Fuel (O : CNFCoreOracle) (mode : CardMode) (φ : WPMaxSAT) (nextVar costLB : ℕ) :
    ℕ → Option (ℕ × (ℕ → Bool))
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
          let step := wmsu1Step mode φ nextVar core
          wmsu1Fuel O mode step.1 step.2.1 (costLB + step.2.2) fuel

/-- Exact agreement of fuel-indexed `wmsu1Fuel` with `φ.optCost` whenever `φ.optCost ≤ fuel`. -/
theorem wmsu1Fuel_correct (O : CNFCoreOracle) (mode : CardMode) (φ : WPMaxSAT)
    (nextVar costLB fuel : ℕ) (hinv : WMSU1Inv φ nextVar) (hfuel : φ.optCost ≤ fuel) :
    ∃ σ, wmsu1Fuel O mode φ nextVar costLB fuel = some (costLB + φ.optCost, σ) ∧
      φ.IsOptimal σ := by
  induction fuel generalizing φ nextVar costLB with
  | zero =>
    have hopt0 : φ.optCost = 0 := Nat.eq_zero_of_le_zero hfuel
    simp only [wmsu1Fuel]
    cases hO : O.solve φ.hard (φ.soft.map Prod.fst) with
    | sat σ =>
      have hsat : φ.SatisfiesAll σ := by
        have ⟨hh, hs⟩ := O.sat_spec _ _ _ hO
        exact ⟨hh, fun p hp => hs p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
      refine ⟨σ, by simp [hopt0], hsat.1, fun _ _ => ?_⟩
      rw [WPMaxSAT.unsatCost_eq_zero_of_satisfiesAll hsat]
      exact Nat.zero_le _
    | unsat coreIdx =>
      obtain ⟨σ, hσopt, hσeq⟩ := WPMaxSAT.exists_isOptimal_of_feasible hinv.1
      have hsat : φ.SatisfiesAll σ :=
        WPMaxSAT.satisfiesAll_of_unsatCost_eq_zero hinv.2.1 hσopt.1 (hσeq.trans hopt0)
      obtain ⟨i, _, hfail⟩ := O.unsat_spec _ _ _ hO σ hsat.1
      have hhold : (φ.soft.map Prod.fst)[i].eval σ = true := by
        have hlt : i.val < φ.soft.length := by simpa using i.isLt
        have hget : (φ.soft.map Prod.fst)[i] = φ.soft[i.val].1 := by simp
        rw [hget]
        exact hsat.2 _ (List.getElem_mem hlt)
      exact absurd hhold hfail
  | succ fuel ih =>
    simp only [wmsu1Fuel]
    cases hO : O.solve φ.hard (φ.soft.map Prod.fst) with
    | sat σ =>
      have hsat : φ.SatisfiesAll σ := by
        have ⟨hh, hs⟩ := O.sat_spec _ _ _ hO
        exact ⟨hh, fun p hp => hs p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
      have hopt0 : φ.optCost = 0 := WPMaxSAT.optCost_eq_zero_of_satisfiesAll hsat
      refine ⟨σ, by simp [hopt0], hsat.1, fun _ _ => ?_⟩
      rw [WPMaxSAT.unsatCost_eq_zero_of_satisfiesAll hsat]
      exact Nat.zero_le _
    | unsat coreIdx =>
      let core : List (Fin φ.soft.length) :=
        coreIdx.map fun i => ⟨i.val, by simpa using i.isLt⟩
      have hnodup : core.Nodup :=
        List.Nodup.map (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (O.unsat_nodup _ _ _ hO)
      have hunsat : ∀ σ, φ.SatisfiesHard σ → ∃ i ∈ core, (φ.soft[i].1).eval σ ≠ true := by
        intro σ hσ
        obtain ⟨i, hi, hfail⟩ := O.unsat_spec _ _ _ hO σ hσ
        refine ⟨⟨i.val, by simpa using i.isLt⟩, List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
        simpa [List.getElem_map] using hfail
      have hstep := wmsu1Step_invariant mode hinv hnodup hunsat
      have hfuel' : (wmsu1Step mode φ nextVar core).1.optCost ≤ fuel := by
        have h1 := hstep.2.1
        have h2 := hstep.2.2
        omega
      obtain ⟨σ, hrun, hopt'⟩ :=
        ih _ _ (costLB + (wmsu1Step mode φ nextVar core).2.2) hstep.1 hfuel'
      have hτ := wmsu1Step_unsatCost_le mode φ nextVar core hopt'.1
      have hopt_le : φ.optCost ≤ φ.unsatCost σ := WPMaxSAT.optCost_le_unsatCost hτ.1
      have hσeq : (wmsu1Step mode φ nextVar core).1.unsatCost σ =
          (wmsu1Step mode φ nextVar core).1.optCost :=
        (WPMaxSAT.optCost_eq_of_isOptimal hopt').symm
      have heq : φ.unsatCost σ = φ.optCost := by
        have h2 := hstep.2.2
        have h3 : (wmsu1Step mode φ nextVar core).2.2 = coreMinWeight φ.soft core := rfl
        have h4 := hτ.2
        omega
      refine ⟨σ, ?_, hτ.1, fun τ hτhard => heq.le.trans (WPMaxSAT.optCost_le_unsatCost hτhard)⟩
      have h2 := hstep.2.2
      have hsum : costLB + (wmsu1Step mode φ nextVar core).2.2 +
          (wmsu1Step mode φ nextVar core).1.optCost = costLB + φ.optCost := by omega
      simpa only [hsum] using hrun

/-- Algorithm 2 (`wmsu1`, `main.tex` §3, L422-460): executable unsatisfiability-based Weighted
Partial MaxSAT solver bounded by the total soft weight `φ.totalWeight`. -/
@[expose]
def wmsu1 (O : CNFCoreOracle) (mode : CardMode) (φ : WPMaxSAT) : Option (ℕ × (ℕ → Bool)) :=
  wmsu1Fuel O mode φ φ.freshVar 0 φ.totalWeight

/-- **Theorem 1 (Correctness of WMSU1, `main.tex` §3, L506-509):**
For every sound-and-complete core-producing SAT solver `O`, either `Equals1` or `AtMost1`
cardinality constraints, and every feasible positive-weight Weighted Partial MaxSAT formula `φ`,
Algorithm 2 (`wmsu1`) terminates within at most `φ.optCost ≤ φ.totalWeight` iterations and returns
the exact minimum cost `φ.optCost` of non-satisfied soft clauses in `φ` together with an optimal
assignment. -/
theorem wmsu1_correct (O : CNFCoreOracle) (mode : CardMode) (φ : WPMaxSAT)
    (hfeas : φ.Feasible) (hpos : φ.AllPosWeights) :
    ∃ σ, wmsu1 O mode φ = some (φ.optCost, σ) ∧ φ.IsOptimal σ := by
  obtain ⟨σ₀, hσ₀⟩ := hfeas
  have hle : φ.optCost ≤ φ.totalWeight :=
    (WPMaxSAT.optCost_le_unsatCost hσ₀).trans (φ.unsatCost_le_totalWeight σ₀)
  simpa [wmsu1] using wmsu1Fuel_correct O mode φ φ.freshVar 0 φ.totalWeight
    ⟨⟨σ₀, hσ₀⟩, hpos, le_rfl⟩ hle

/-- Concrete zero-oracle `wmsu1` instantiated with the verified MUS solver `musCNFOracle`. -/
@[expose]
def wmsu1Concrete (φ : WPMaxSAT) : Option (ℕ × (ℕ → Bool)) :=
  wmsu1 musCNFOracle .equalsOne φ

/-- Zero-oracle correctness of `wmsu1Concrete` (Theorem 1 instantiated with `musCNFOracle`). -/
theorem wmsu1Concrete_correct (φ : WPMaxSAT) (hfeas : φ.Feasible) (hpos : φ.AllPosWeights) :
    ∃ σ, wmsu1Concrete φ = some (φ.optCost, σ) ∧ φ.IsOptimal σ :=
  wmsu1_correct musCNFOracle .equalsOne φ hfeas hpos

/-- **Collapsing `min_c` naive replica iterations (`main.tex` §3, L500-504):**
One iteration of `wmsu1Step` on `φ` with minimum core weight `minC` reduces `optCost` by `minC`
in a single step — matching `minC` unit-cost steps on `φ.replicateSoft`. -/
theorem wmsu1Step_collapses_replicas (mode : CardMode) {φ : WPMaxSAT} {nextVar : ℕ}
    (hinv : WMSU1Inv φ nextVar) {core : List (Fin φ.soft.length)} (hnodup : core.Nodup)
    (hunsat : ∀ σ, φ.SatisfiesHard σ → ∃ i ∈ core, (φ.soft[i].1).eval σ ≠ true) :
    φ.replicateSoft.optCost = (wmsu1Step mode φ nextVar core).1.replicateSoft.optCost +
      (wmsu1Step mode φ nextVar core).2.2 := by
  have hstep := wmsu1Step_invariant mode hinv hnodup hunsat
  rw [(φ.replicateSoft_correct).1, ((wmsu1Step mode φ nextVar core).1.replicateSoft_correct).1]
  exact hstep.2.2

/-! ### Algorithm 1: `msu1` (Fu & Malik 2006, `main.tex` §2.4, L363-395) -/

/-- Single UNSAT-core relaxation iteration of Algorithm 1 (`msu1`, `main.tex` §2.4, L374-386):
each soft clause in `core` is relaxed with a fresh blocking variable, and `mode.encodeCNF V_R`
is added as hard clauses. Returns `(newHard, newSoft, nextVar', V_R)`. -/
@[expose]
def msu1Step (mode : CardMode) (hard soft : CNF ℕ) (nextVar : ℕ)
    (core : List (Fin soft.length)) : CNF ℕ × CNF ℕ × ℕ × List ℕ :=
  let newVars := (List.range core.length).map (nextVar + ·)
  let newHard := hard ++ mode.encodeCNF newVars
  let newSoft := (List.finRange soft.length).map fun i =>
    match findPos? core i with
    | none => soft[i]
    | some k => (nextVar + k, true) :: soft[i]
  (newHard, newSoft, nextVar + core.length, newVars)

private def castSoftIdx (hard soft : CNF ℕ) (i : Fin soft.length) :
    Fin (WPMaxSAT.ofPartialMaxSAT hard soft).soft.length :=
  ⟨i.val, by simp⟩

private theorem findPos?_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (xs : List α) (x : α) :
    findPos? (xs.map f) (f x) = findPos? xs x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, findPos?]
    by_cases h : a = x
    · subst h; simp
    · have hne : f a ≠ f x := fun heq => h (hf heq)
      simp [h, hne, ih]

private theorem msu1Step_eq_wmsu1Step (mode : CardMode) (hard soft : CNF ℕ) (nextVar : ℕ)
    (core : List (Fin soft.length)) (hne : core ≠ []) :
    WPMaxSAT.ofPartialMaxSAT (msu1Step mode hard soft nextVar core).1
        (msu1Step mode hard soft nextVar core).2.1 =
      (wmsu1Step mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar
        (core.map (castSoftIdx hard soft))).1 ∧
      (msu1Step mode hard soft nextVar core).2.2.1 =
        (wmsu1Step mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar
          (core.map (castSoftIdx hard soft))).2.1 ∧
      (wmsu1Step mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar
        (core.map (castSoftIdx hard soft))).2.2 = 1 := by
  set φ := WPMaxSAT.ofPartialMaxSAT hard soft
  set core' := core.map (castSoftIdx hard soft)
  have hmin : coreMinWeight φ.soft core' = 1 := by
    cases core with
    | nil => exact absurd rfl hne
    | cons a rest =>
      simp only [core', List.map_cons, coreMinWeight]
      have hfold : ∀ (xs : List (Fin soft.length)),
          (xs.map (castSoftIdx hard soft)).foldl (fun acc j => min acc φ.soft[j].2) 1 = 1 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.foldl_cons]
          have hw : φ.soft[castSoftIdx hard soft x].2 = 1 := by
            simp [φ, castSoftIdx]
          rw [hw, min_self]
          exact ih
      have hwa : φ.soft[castSoftIdx hard soft a].2 = 1 := by
        simp [φ, castSoftIdx]
      rw [hwa]
      exact hfold rest
  have hlen : core'.length = core.length := List.length_map ..
  have hsoft_len : φ.soft.length = soft.length := List.length_map ..
  refine ⟨?_, by dsimp only [msu1Step, wmsu1Step]; rw [List.length_map], hmin⟩
  refine WPMaxSAT.ext ?_ ?_
  · change hard ++ mode.encodeCNF ((List.range core.length).map (nextVar + ·)) =
      hard ++ mode.encodeCNF ((List.range core'.length).map (nextVar + ·))
    rw [hlen]
  · have hinj : Function.Injective (castSoftIdx hard soft) := fun a b hab =>
      Fin.ext (by simpa [castSoftIdx] using congrArg Fin.val hab)
    have hfind : ∀ (i : Fin soft.length),
        findPos? core' (castSoftIdx hard soft i) = findPos? core i :=
      fun i => findPos?_map_injective hinj core i
    have hsingle : ∀ i : Fin φ.soft.length,
        wmsu1RelaxEntry φ nextVar 1 core' i =
          [(match findPos? core ⟨i.val, by omega⟩ with
            | none => soft[i.val]'(by omega)
            | some k => (nextVar + k, true) :: soft[i.val]'(by omega), 1)] := fun i => by
      have hi' : i = castSoftIdx hard soft ⟨i.val, by omega⟩ := rfl
      simp only [wmsu1RelaxEntry]
      rw [hi', hfind ⟨i.val, by omega⟩]
      cases hfp : findPos? core ⟨i.val, by omega⟩ with
      | none => simp [φ, castSoftIdx, hfp]
      | some k => simp [φ, castSoftIdx, hfp]
    have hmap_flat : ∀ (n : ℕ) (f : Fin n → Clause ℕ × ℕ),
        (List.finRange n).flatMap (fun i => [f i]) = (List.finRange n).map f := fun n f => by
      induction (List.finRange n) with
      | nil => rfl
      | cons x xs ih => simp [ih]
    have hflat : (List.finRange φ.soft.length).flatMap (wmsu1RelaxEntry φ nextVar 1 core') =
        (List.finRange φ.soft.length).map (fun i =>
          (match findPos? core ⟨i.val, by omega⟩ with
           | none => soft[i.val]'(by omega)
           | some k => (nextVar + k, true) :: soft[i.val]'(by omega), 1)) := by
      rw [← hmap_flat]
      exact List.flatMap_congr fun i _ => hsingle i
    change ((msu1Step mode hard soft nextVar core).2.1).map (fun c => (c, 1)) =
      (wmsu1Step mode φ nextVar core').1.soft
    simp only [msu1Step, wmsu1Step, hmin]
    rw [List.map_map, hflat]
    refine List.ext_getElem (by simp [hsoft_len]) fun j hj1 hj2 => ?_
    simp

private theorem wmsu1Step_unsatCost_eq_of_countTrue_zero (mode : CardMode) (φ : WPMaxSAT)
    (nextVar : ℕ) (core : List (Fin φ.soft.length)) {σ : ℕ → Bool}
    (hzero : countTrue σ ((List.range core.length).map (nextVar + ·)) = 0) :
    φ.unsatCost σ ≤ (wmsu1Step mode φ nextVar core).1.unsatCost σ := by
  have hall_false : ∀ k < core.length, σ (nextVar + k) = false := fun k hk => by
    have hmem : nextVar + k ∈ (List.range core.length).map (nextVar + ·) :=
      List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
    have hle : (σ (nextVar + k)).toNat ≤ 0 :=
      hzero ▸ List.le_sum_of_mem (List.mem_map.2 ⟨nextVar + k, hmem, rfl⟩)
    cases h : σ (nextVar + k)
    · rfl
    · simp [h] at hle
  rw [wmsu1Step_unsatCost_eq_sum]
  have horig : φ.unsatCost σ = ((List.finRange φ.soft.length).map
      fun i => if φ.soft[i].1.eval σ = true then 0 else φ.soft[i].2).sum := by
    rw [WPMaxSAT.unsatCost_eq_sum]
    exact (list_sum_finRange φ.soft fun p => if p.1.eval σ = true then 0 else p.2).symm
  rw [horig]
  refine sum_le_of_pointwise (List.finRange φ.soft.length) _ _ fun i _ => ?_
  have hb := wmsu1EntryCost_le_and_bound φ nextVar core σ i
  have hno : ¬ ∃ k, findPos? core i = some k ∧ σ (nextVar + k) = true := by
    rintro ⟨k, hk, htrue⟩
    obtain ⟨hlt, _⟩ := findPos?_eq_some_spec hk
    rw [hall_false k hlt] at htrue
    cases htrue
  simpa only [hno, ↓reduceIte, add_zero] using hb

private theorem nodup_map_add_range (base n : ℕ) :
    ((List.range n).map (base + ·)).Nodup :=
  List.Nodup.map (fun _ _ h => by omega) List.nodup_range

/-- Fuel-indexed computable loop implementing Algorithm 1 (`msu1`, `main.tex` §2.4, L366-390):
tracks all blocking variables introduced across iterations and returns `(satClauses, ν, σ)`
where `ν = |blocking variables w/ value 1|` (line 17) and `satClauses = |φ| - ν` (line 18). -/
@[expose]
def msu1Fuel (O : CNFCoreOracle) (mode : CardMode) (origTotal : ℕ) (hard soft : CNF ℕ)
    (nextVar : ℕ) (blockingVars : List ℕ) : ℕ → Option (ℕ × ℕ × (ℕ → Bool))
  | 0 =>
      match O.solve hard soft with
      | .sat σ =>
          let ν := countTrue σ blockingVars
          some (origTotal - ν, ν, σ)
      | .unsat _ => none
  | fuel + 1 =>
      match O.solve hard soft with
      | .sat σ =>
          let ν := countTrue σ blockingVars
          some (origTotal - ν, ν, σ)
      | .unsat core =>
          let ms := msu1Step mode hard soft nextVar core
          msu1Fuel O mode origTotal ms.1 ms.2.1 ms.2.2.1 (blockingVars ++ ms.2.2.2) fuel

/-- Exact invariant for fuel-indexed `msu1Fuel` for both `Equals1` and `AtMost1`. -/
theorem msu1Fuel_correct (O : CNFCoreOracle) (mode : CardMode) (origTotal : ℕ)
    (hard soft : CNF ℕ) (nextVar stepsSoFar fuel : ℕ) (blockingVars : List ℕ)
    (hinv : WMSU1Inv (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar)
    (hcnt_le : ∀ σ, (WPMaxSAT.ofPartialMaxSAT hard soft).SatisfiesHard σ →
      countTrue σ blockingVars ≤ stepsSoFar)
    (hfuel : (WPMaxSAT.ofPartialMaxSAT hard soft).optCost ≤ fuel) :
    ∃ ν σ, msu1Fuel O mode origTotal hard soft nextVar blockingVars fuel =
        some (origTotal - ν, ν, σ) ∧
      (WPMaxSAT.ofPartialMaxSAT hard soft).IsOptimal σ ∧
      (WPMaxSAT.ofPartialMaxSAT hard soft).unsatCost σ =
        (WPMaxSAT.ofPartialMaxSAT hard soft).optCost ∧
      ν ≤ stepsSoFar + (WPMaxSAT.ofPartialMaxSAT hard soft).optCost ∧
      countTrue σ blockingVars + (WPMaxSAT.ofPartialMaxSAT hard soft).optCost ≤ ν := by
  induction fuel generalizing hard soft nextVar stepsSoFar blockingVars with
  | zero =>
    have hopt0 : (WPMaxSAT.ofPartialMaxSAT hard soft).optCost = 0 := Nat.eq_zero_of_le_zero hfuel
    simp only [msu1Fuel]
    cases hO : O.solve hard soft with
    | sat σ =>
      have hsat : (WPMaxSAT.ofPartialMaxSAT hard soft).SatisfiesAll σ := by
        have ⟨hh, hs⟩ := O.sat_spec _ _ _ hO
        exact ⟨hh, fun p hp => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
          exact hs c hc⟩
      have hcost0 := WPMaxSAT.unsatCost_eq_zero_of_satisfiesAll hsat
      have hle := hcnt_le σ hsat.1
      refine ⟨countTrue σ blockingVars, σ, rfl, ⟨hsat.1, fun _ _ => by omega⟩, by omega,
        by omega, by omega⟩
    | unsat core =>
      obtain ⟨σ, hσopt, hσeq⟩ := WPMaxSAT.exists_isOptimal_of_feasible hinv.1
      have hsat := WPMaxSAT.satisfiesAll_of_unsatCost_eq_zero hinv.2.1 hσopt.1 (hσeq.trans hopt0)
      obtain ⟨i, _, hfail⟩ := O.unsat_spec _ _ _ hO σ hsat.1
      have hhold : soft[i].eval σ = true :=
        hsat.2 (soft[i], 1) (List.mem_map.2 ⟨soft[i], List.getElem_mem i.isLt, rfl⟩)
      exact absurd hhold hfail
  | succ fuel ih =>
    simp only [msu1Fuel]
    cases hO : O.solve hard soft with
    | sat σ =>
      have hsat : (WPMaxSAT.ofPartialMaxSAT hard soft).SatisfiesAll σ := by
        have ⟨hh, hs⟩ := O.sat_spec _ _ _ hO
        exact ⟨hh, fun p hp => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
          exact hs c hc⟩
      have hcost0 := WPMaxSAT.unsatCost_eq_zero_of_satisfiesAll hsat
      have hopt0 := WPMaxSAT.optCost_eq_zero_of_satisfiesAll hsat
      have hle := hcnt_le σ hsat.1
      refine ⟨countTrue σ blockingVars, σ, rfl, ⟨hsat.1, fun _ _ => by omega⟩, by omega,
        by omega, by omega⟩
    | unsat core =>
      have hne : core ≠ [] := by
        intro hempty
        obtain ⟨σ₀, hσ₀⟩ := hinv.1
        obtain ⟨i, hi, _⟩ := O.unsat_spec _ _ _ hO σ₀ hσ₀
        rw [hempty] at hi; cases hi
      let core' := core.map (castSoftIdx hard soft)
      have hnodup' : core'.Nodup :=
        List.Nodup.map (fun a b hab => Fin.ext (by simpa [castSoftIdx] using congrArg Fin.val hab))
          (O.unsat_nodup _ _ _ hO)
      have hunsat' : ∀ σ, (WPMaxSAT.ofPartialMaxSAT hard soft).SatisfiesHard σ →
          ∃ i ∈ core', ((WPMaxSAT.ofPartialMaxSAT hard soft).soft[i].1).eval σ ≠ true := by
        intro σ hσ
        obtain ⟨i, hi, hfail⟩ := O.unsat_spec _ _ _ hO σ hσ
        refine ⟨castSoftIdx hard soft i, List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
        simpa [castSoftIdx] using hfail
      have heq := msu1Step_eq_wmsu1Step mode hard soft nextVar core hne
      have hstep := wmsu1Step_invariant mode hinv hnodup' hunsat'
      have hinv' : WMSU1Inv
          (WPMaxSAT.ofPartialMaxSAT (msu1Step mode hard soft nextVar core).1
            (msu1Step mode hard soft nextVar core).2.1)
          (msu1Step mode hard soft nextVar core).2.2.1 := by
        rw [heq.1, heq.2.1]; exact hstep.1
      have hcnt_le' : ∀ σ,
          (WPMaxSAT.ofPartialMaxSAT (msu1Step mode hard soft nextVar core).1
            (msu1Step mode hard soft nextVar core).2.1).SatisfiesHard σ →
          countTrue σ (blockingVars ++ (msu1Step mode hard soft nextVar core).2.2.2) ≤
            stepsSoFar + 1 := by
        intro σ hσ
        simp only [WPMaxSAT.satisfiesHard_iff, WPMaxSAT.ofPartialMaxSAT_hard, msu1Step,
          CNF.eval_append, Bool.and_eq_true] at hσ
        have h1 : countTrue σ blockingVars ≤ stepsSoFar := hcnt_le σ hσ.1
        have h2 : countTrue σ ((List.range core.length).map (nextVar + ·)) ≤ 1 :=
          (countTrue_le_one_iff (nodup_map_add_range nextVar core.length)).2
            (CardMode.atMostOne_of_eval_encodeCNF hσ.2)
        rw [countTrue_append]
        dsimp only [msu1Step]
        omega
      have hopt_step : (WPMaxSAT.ofPartialMaxSAT hard soft).optCost =
          (WPMaxSAT.ofPartialMaxSAT (msu1Step mode hard soft nextVar core).1
            (msu1Step mode hard soft nextVar core).2.1).optCost + 1 := by
        rw [heq.1]
        have h2 : (WPMaxSAT.ofPartialMaxSAT hard soft).optCost =
            (wmsu1Step mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar
              (core.map (castSoftIdx hard soft))).1.optCost +
            (wmsu1Step mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar
              (core.map (castSoftIdx hard soft))).2.2 := hstep.2.2
        have h3 := heq.2.2
        omega
      obtain ⟨ν, σ, hrun, hopt', hcost', hνle, hνge⟩ :=
        ih (msu1Step mode hard soft nextVar core).1 (msu1Step mode hard soft nextVar core).2.1
          (msu1Step mode hard soft nextVar core).2.2.1 (stepsSoFar + 1)
          (blockingVars ++ (msu1Step mode hard soft nextVar core).2.2.2)
          hinv' hcnt_le' (by omega)
      have hhard' :
          (wmsu1Step mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar core').1.SatisfiesHard
            σ := by
        rw [← heq.1]; exact hopt'.1
      have hτ :=
        wmsu1Step_unsatCost_le mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar core' hhard'
      have hopt_le : (WPMaxSAT.ofPartialMaxSAT hard soft).optCost ≤
          (WPMaxSAT.ofPartialMaxSAT hard soft).unsatCost σ :=
        WPMaxSAT.optCost_le_unsatCost hτ.1
      have hrec_eq :
          (wmsu1Step mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar core').1.unsatCost σ =
            (wmsu1Step mode (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar core').1.optCost := by
        rw [← heq.1]; exact hcost'
      have hmin1 : coreMinWeight (WPMaxSAT.ofPartialMaxSAT hard soft).soft core' = 1 := heq.2.2
      have hcost_eq : (WPMaxSAT.ofPartialMaxSAT hard soft).unsatCost σ =
          (WPMaxSAT.ofPartialMaxSAT hard soft).optCost := by
        have h2 := hstep.2.2
        have h3 := heq.2.2
        have hτ2 := hτ.2
        omega
      have hpos_new : 1 ≤ countTrue σ (msu1Step mode hard soft nextVar core).2.2.2 := by
        by_contra hlt
        have hzero : countTrue σ ((List.range core'.length).map (nextVar + ·)) = 0 := by
          have hz : countTrue σ (msu1Step mode hard soft nextVar core).2.2.2 = 0 := by omega
          have hlen' : core'.length = core.length := List.length_map ..
          rw [hlen']
          exact hz
        have hle_zero := wmsu1Step_unsatCost_eq_of_countTrue_zero mode
          (WPMaxSAT.ofPartialMaxSAT hard soft) nextVar core' hzero
        have h2 := hstep.2.2
        have h3 := heq.2.2
        omega
      rw [countTrue_append] at hνge
      refine ⟨ν, σ, hrun,
        ⟨hτ.1, fun τ hτh => hcost_eq.le.trans (WPMaxSAT.optCost_le_unsatCost hτh)⟩,
        hcost_eq, by omega, by omega⟩

/-- Algorithm 1 (`msu1`, Fu & Malik 2006, `main.tex` §2.4, L366-390): returns
`some (|φ| - ν, ν, σ)` where `ν` is the number of blocking variables assigned `true`. -/
@[expose]
def msu1 (O : CNFCoreOracle) (mode : CardMode) (hard soft : CNF ℕ) :
    Option (ℕ × ℕ × (ℕ → Bool)) :=
  msu1Fuel O mode (hard.length + soft.length) hard soft
    (WPMaxSAT.ofPartialMaxSAT hard soft).freshVar [] soft.length

/-- **Correctness of Algorithm 1 (`msu1`) under both `Equals1` and `AtMost1`
(`main.tex` §2.4, L346-349 and L363-395):**
For every sound-and-complete core-producing SAT solver `O` and either `Equals1` or `AtMost1`
constraints, `msu1` terminates with `ν = φ.optCost` (minimum unsatisfied soft clauses),
returned value `(hard.length + soft.length) - ν = hard.length + (soft.length - φ.optCost)`
(maximum simultaneously satisfiable clauses), and an optimal assignment `σ`. -/
theorem msu1_correct (O : CNFCoreOracle) (mode : CardMode) (hard soft : CNF ℕ)
    (hfeas : (WPMaxSAT.ofPartialMaxSAT hard soft).Feasible) :
    ∃ σ, msu1 O mode hard soft =
        some ((hard.length + soft.length) - (WPMaxSAT.ofPartialMaxSAT hard soft).optCost,
          (WPMaxSAT.ofPartialMaxSAT hard soft).optCost, σ) ∧
      (WPMaxSAT.ofPartialMaxSAT hard soft).IsOptimal σ ∧
      hard.length + (WPMaxSAT.ofPartialMaxSAT hard soft).satWeight σ =
        (hard.length + soft.length) - (WPMaxSAT.ofPartialMaxSAT hard soft).optCost := by
  have hpos : (WPMaxSAT.ofPartialMaxSAT hard soft).AllPosWeights := fun p hp => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hp
    exact Nat.zero_lt_one
  have htot : (WPMaxSAT.ofPartialMaxSAT hard soft).totalWeight = soft.length :=
    WPMaxSAT.totalWeight_ofPartialMaxSAT hard soft
  obtain ⟨σ₀, hσ₀⟩ := hfeas
  have hle : (WPMaxSAT.ofPartialMaxSAT hard soft).optCost ≤ soft.length := by
    have := (WPMaxSAT.optCost_le_unsatCost hσ₀).trans
      ((WPMaxSAT.ofPartialMaxSAT hard soft).unsatCost_le_totalWeight σ₀)
    omega
  obtain ⟨ν, σ, hrun, hopt, hcost, hνle, hνge⟩ :=
    msu1Fuel_correct O mode (hard.length + soft.length) hard soft
      (WPMaxSAT.ofPartialMaxSAT hard soft).freshVar 0 soft.length []
      ⟨⟨σ₀, hσ₀⟩, hpos, le_rfl⟩ (fun _ _ => by simp) hle
  have hν : ν = (WPMaxSAT.ofPartialMaxSAT hard soft).optCost := by
    simp only [countTrue_nil, zero_add] at hνle hνge
    omega
  subst hν
  have hadd := (WPMaxSAT.ofPartialMaxSAT hard soft).unsatCost_add_satWeight σ
  refine ⟨σ, hrun, hopt, by omega⟩

end Papers.arxiv_0903_0843
