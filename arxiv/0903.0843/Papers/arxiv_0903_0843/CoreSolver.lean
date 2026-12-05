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

public import Papers.arxiv_0903_0843.Translations

/-!
# Verified SAT and Pseudo-Boolean Unsatisfiable-Core Solvers

This module defines the sound-and-complete core-producing SAT and pseudo-Boolean solver
interfaces used in Algorithms 1 (`msu1`), 2 (`wmsu1`), and Section 4.1 (`WBO`) of
Manquinho, Marques-Silva, and Planes, *"Algorithms for Weighted Boolean Optimization"*
(`arXiv:0903.0843`), together with concrete computable, kernel-verified implementations
(including a minimal unsatisfiable core / MUS extractor and an executable linear-search PBO
solver from Section 2.2).

## Main definitions

* `Papers.arxiv_0903_0843.CoreResult`: result of a core-producing SAT or PB solver call
  (`sat σ` or `unsat core`).
* `Papers.arxiv_0903_0843.PBCoreOracle` and `CNFCoreOracle`: specifications of sound and
  complete core-producing PB and SAT solvers (`main.tex` Algorithms 1–2, line 4; §4.1, L557-560).
* `Papers.arxiv_0903_0843.decidePB`: concrete computable decision procedure for finite sets of
  pseudo-Boolean constraints.
* `Papers.arxiv_0903_0843.exhaustivePBOracle`, `musPBOracle`, `exhaustiveCNFOracle`,
  `musCNFOracle`: concrete computable core-producing PB and CNF solvers (proving unconditional
  inhabitation and executability).
* `Papers.arxiv_0903_0843.pboLinearSearch`: executable linear-search upper-bound PBO solver
  (`main.tex` §2.2, L219-225).

## Main results

* `decidePB_some_spec` and `decidePB_none_spec`: soundness and completeness of `decidePB`.
* `pboLinearSearch_correct`: termination and exact optimality of linear-search PBO.
-/

public section

namespace Papers.arxiv_0903_0843

open Cslib.Logic.PL

/-! ### Core-Producing Solver Specifications -/

/-- Outcome of calling a core-producing SAT or PB solver on a working formula with `m` soft
constraints (`main.tex` Algorithms 1–2, line 4): either a satisfying assignment `σ` for all hard
and soft constraints, or a list of indices `core : List (Fin m)` of soft constraints forming an
unsatisfiable sub-formula together with the hard constraints. -/
inductive CoreResult (m : ℕ) where
  /-- The working formula is satisfiable with witness assignment `σ`. -/
  | sat (σ : ℕ → Bool)
  /-- The working formula is unsatisfiable; `core` indexes soft constraints in an unsatisfiable
  sub-formula. -/
  | unsat (core : List (Fin m))

/-- A sound and complete unsatisfiable-core-producing pseudo-Boolean solver (`main.tex` §4.1,
L557-560). -/
structure PBCoreOracle where
  /-- Decide satisfiability of `hard ++ soft`, returning a model or an unsat core of soft
  indices. -/
  solve : (hard : List PBConstr) → (soft : List PBConstr) → CoreResult soft.length
  /-- Any `.sat σ` result satisfies every hard and soft constraint. -/
  sat_spec : ∀ hard soft σ, solve hard soft = .sat σ →
    (∀ c ∈ hard, c.Holds σ) ∧ (∀ c ∈ soft, c.Holds σ)
  /-- Returned core index lists contain no duplicate soft indices. -/
  unsat_nodup : ∀ hard soft core, solve hard soft = .unsat core → core.Nodup
  /-- Any `.unsat core` result certifies that `hard` together with `{soft[i] | i ∈ core}` is
  unsatisfiable. -/
  unsat_spec : ∀ hard soft core, solve hard soft = .unsat core →
    ∀ σ, (∀ c ∈ hard, c.Holds σ) → ∃ i ∈ core, ¬ (soft[i]).Holds σ

/-- A sound and complete unsatisfiable-core-producing SAT solver (`main.tex` Algorithms 1–2,
line 4). -/
structure CNFCoreOracle where
  /-- Decide satisfiability of `hard ++ soft`, returning a model or an unsat core of soft clause
  indices. -/
  solve : (hard : CNF ℕ) → (soft : List (Clause ℕ)) → CoreResult soft.length
  /-- Any `.sat σ` result satisfies all hard and soft clauses. -/
  sat_spec : ∀ hard soft σ, solve hard soft = .sat σ →
    hard.eval σ = true ∧ ∀ c ∈ soft, c.eval σ = true
  /-- Returned core index lists contain no duplicate soft indices. -/
  unsat_nodup : ∀ hard soft core, solve hard soft = .unsat core → core.Nodup
  /-- Any `.unsat core` result certifies that `hard` together with `{soft[i] | i ∈ core}` is
  unsatisfiable. -/
  unsat_spec : ∀ hard soft core, solve hard soft = .unsat core →
    ∀ σ, hard.eval σ = true → ∃ i ∈ core, (soft[i]).eval σ ≠ true

/-- Restrict any `PBCoreOracle` to a `CNFCoreOracle` via `Clause.toPB`. -/
def PBCoreOracle.toCNFCoreOracle (O : PBCoreOracle) : CNFCoreOracle where
  solve hard soft :=
    match O.solve (hard.map Clause.toPB) (soft.map Clause.toPB) with
    | .sat σ => .sat σ
    | .unsat core => .unsat (core.map fun i => ⟨i.val, by simpa using i.isLt⟩)
  sat_spec hard soft σ h := by
    cases hO : O.solve (hard.map Clause.toPB) (soft.map Clause.toPB) with
    | sat τ =>
      simp only [hO, CoreResult.sat.injEq] at h
      subst h
      have ⟨hh, hs⟩ := O.sat_spec _ _ _ hO
      refine ⟨(CNF.eval_eq_true_iff τ hard).2 fun c hc => ?_, fun c hc => ?_⟩
      · exact (Clause.holds_toPB_iff τ c).1 (hh _ (List.mem_map.2 ⟨c, hc, rfl⟩))
      · exact (Clause.holds_toPB_iff τ c).1 (hs _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    | unsat core => simp [hO] at h
  unsat_nodup hard soft core h := by
    cases hO : O.solve (hard.map Clause.toPB) (soft.map Clause.toPB) with
    | sat τ => simp [hO] at h
    | unsat core' =>
      simp only [hO, CoreResult.unsat.injEq] at h
      subst h
      refine List.Nodup.map ?_ (O.unsat_nodup _ _ _ hO)
      intro a b hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
  unsat_spec hard soft core h σ hσ := by
    cases hO : O.solve (hard.map Clause.toPB) (soft.map Clause.toPB) with
    | sat τ => simp [hO] at h
    | unsat core' =>
      simp only [hO, CoreResult.unsat.injEq] at h
      subst h
      have hh : ∀ c ∈ hard.map Clause.toPB, c.Holds σ := by
        intro c hc
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hc
        exact (Clause.holds_toPB_iff σ cl).2 ((CNF.eval_eq_true_iff σ hard).1 hσ cl hcl)
      obtain ⟨i, hi, hfail⟩ := O.unsat_spec _ _ _ hO σ hh
      refine ⟨⟨i.val, by simpa using i.isLt⟩, List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
      have hfail' : ¬ (soft[i.val]'(by simpa using i.isLt)).toPB.Holds σ := by
        simpa [List.getElem_map] using hfail
      exact fun hev => hfail' ((Clause.holds_toPB_iff σ _).2 hev)

/-! ### Concrete Computable PB Decision Procedure & Core Solvers -/

/-- Recursive backtracking search over variable list `vs` for a model of `F : List PBConstr`. -/
@[expose]
def searchPB : List ℕ → (ℕ → Bool) → List PBConstr → Option (ℕ → Bool)
  | [], σ, F => if F.all (fun c => decide (c.Holds σ)) then some σ else none
  | v :: vs, σ, F =>
      match searchPB vs (fun u => if u = v then false else σ u) F with
      | some τ => some τ
      | none => searchPB vs (fun u => if u = v then true else σ u) F

/-- Concrete computable decision procedure for finite lists of pseudo-Boolean constraints. -/
@[expose]
def decidePB (F : List PBConstr) : Option (ℕ → Bool) :=
  searchPB (F.flatMap PBConstr.vars).dedup (fun _ => false) F

private theorem searchPB_some_spec {vs : List ℕ} {σ τ : ℕ → Bool} {F : List PBConstr}
    (h : searchPB vs σ F = some τ) : ∀ c ∈ F, c.Holds τ := by
  induction vs generalizing σ with
  | nil =>
    simp only [searchPB] at h
    split_ifs at h with hall
    cases h
    intro c hc
    exact of_decide_eq_true (List.all_eq_true.1 hall c hc)
  | cons v vs ih =>
    simp only [searchPB] at h
    cases h1 : searchPB vs (fun u => if u = v then false else σ u) F with
    | some τ' =>
      rw [h1] at h
      cases h
      exact ih h1
    | none =>
      rw [h1] at h
      exact ih h

private theorem searchPB_none_spec {vs : List ℕ} {σ : ℕ → Bool} {F : List PBConstr}
    (h : searchPB vs σ F = none) (τ : ℕ → Bool) (hagree : ∀ v, v ∉ vs → τ v = σ v) :
    ¬ ∀ c ∈ F, c.Holds τ := by
  induction vs generalizing σ with
  | nil =>
    simp only [searchPB] at h
    split_ifs at h with hall
    intro hsat
    have heq : τ = σ := funext fun v => hagree v (List.not_mem_nil)
    subst heq
    have : F.all (fun c => decide (c.Holds τ)) = true :=
      List.all_eq_true.2 fun c hc => decide_eq_true (hsat c hc)
    exact hall this
  | cons v vs ih =>
    simp only [searchPB] at h
    cases h1 : searchPB vs (fun u => if u = v then false else σ u) F with
    | some τ' => rw [h1] at h; cases h
    | none =>
      rw [h1] at h
      cases hτv : τ v
      · apply ih h1
        intro u hu
        by_cases huv : u = v
        · subst huv; simp [hτv]
        · simp [huv, hagree u (by simp [huv, hu])]
      · apply ih h
        intro u hu
        by_cases huv : u = v
        · subst huv; simp [hτv]
        · simp [huv, hagree u (by simp [huv, hu])]

/-- Soundness of `decidePB`: any returned assignment satisfies every constraint in `F`. -/
theorem decidePB_some_spec {F : List PBConstr} {σ : ℕ → Bool} (h : decidePB F = some σ) :
    ∀ c ∈ F, c.Holds σ :=
  searchPB_some_spec h

/-- Completeness of `decidePB`: `decidePB F = none` certifies that `F` is unsatisfiable. -/
theorem decidePB_none_spec {F : List PBConstr} (h : decidePB F = none) :
    ∀ σ, ¬ ∀ c ∈ F, c.Holds σ := by
  intro σ hsat
  let vs := (F.flatMap PBConstr.vars).dedup
  let τ : ℕ → Bool := fun v => if v ∈ vs then σ v else false
  have hagree : ∀ v, v ∉ vs → τ v = false := fun v hv => by simp [τ, hv]
  have hsatτ : ∀ c ∈ F, c.Holds τ := fun c hc => by
    refine (PBConstr.holds_congr fun t ht => ?_).2 (hsat c hc)
    have hv : PBConstr.termVar t ∈ vs :=
      List.mem_dedup.2 (List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨t, ht, rfl⟩⟩)
    simp [τ, hv]
  exact searchPB_none_spec h τ hagree hsatτ

/-- Exhaustive computable `PBCoreOracle` returning all soft indices when unsatisfiable. -/
def exhaustivePBOracle : PBCoreOracle where
  solve hard soft :=
    match decidePB (hard ++ soft) with
    | some σ => .sat σ
    | none => .unsat (List.finRange soft.length)
  sat_spec hard soft σ h := by
    cases hd : decidePB (hard ++ soft) with
    | some τ =>
      simp only [hd, CoreResult.sat.injEq] at h
      subst h
      have hall := decidePB_some_spec hd
      exact ⟨fun c hc => hall c (List.mem_append_left _ hc),
        fun c hc => hall c (List.mem_append_right _ hc)⟩
    | none => simp [hd] at h
  unsat_nodup hard soft core h := by
    cases hd : decidePB (hard ++ soft) with
    | some τ => simp [hd] at h
    | none =>
      simp only [hd, CoreResult.unsat.injEq] at h
      subst h
      exact List.nodup_finRange soft.length
  unsat_spec hard soft core h σ hσ := by
    cases hd : decidePB (hard ++ soft) with
    | some τ => simp [hd] at h
    | none =>
      simp only [hd, CoreResult.unsat.injEq] at h
      subst h
      have hunsat := decidePB_none_spec hd σ
      by_contra hall
      push Not at hall
      apply hunsat
      intro c hc
      rcases List.mem_append.1 hc with hh | hs
      · exact hσ c hh
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
        exact hall ⟨i, hi⟩ (List.mem_finRange _)

/-- Exhaustive computable `CNFCoreOracle`. -/
def exhaustiveCNFOracle : CNFCoreOracle :=
  exhaustivePBOracle.toCNFCoreOracle

/-- Greedy deletion-based minimal unsatisfiable core (MUS) shrinker on soft indices. -/
@[expose]
def shrinkCore (hard soft : List PBConstr) :
    List (Fin soft.length) → List (Fin soft.length) → List (Fin soft.length)
  | [], core => core
  | i :: rest, core =>
      let candidate := core.filter (· != i)
      match decidePB (hard ++ candidate.map (soft[·])) with
      | none => shrinkCore hard soft rest candidate
      | some _ => shrinkCore hard soft rest core

private theorem shrinkCore_nodup (hard soft : List PBConstr)
    (todo core : List (Fin soft.length)) (hn : core.Nodup) :
    (shrinkCore hard soft todo core).Nodup := by
  induction todo generalizing core with
  | nil => exact hn
  | cons i rest ih =>
    simp only [shrinkCore]
    cases decidePB (hard ++ (core.filter (· != i)).map (soft[·])) with
    | none => exact ih _ (hn.filter _)
    | some _ => exact ih _ hn

private theorem shrinkCore_unsat (hard soft : List PBConstr)
    (todo core : List (Fin soft.length))
    (hunsat : ∀ σ, (∀ c ∈ hard, c.Holds σ) → ∃ i ∈ core, ¬ (soft[i]).Holds σ) :
    ∀ σ, (∀ c ∈ hard, c.Holds σ) →
      ∃ i ∈ shrinkCore hard soft todo core, ¬ (soft[i]).Holds σ := by
  induction todo generalizing core with
  | nil => exact hunsat
  | cons i rest ih =>
    simp only [shrinkCore]
    cases hd : decidePB (hard ++ (core.filter (· != i)).map (soft[·])) with
    | none =>
      apply ih
      intro σ hσ
      have hu := decidePB_none_spec hd σ
      by_contra hall
      push Not at hall
      apply hu
      intro c hc
      rcases List.mem_append.1 hc with hh | hs
      · exact hσ c hh
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
        exact hall j hj
    | some _ => exact ih _ hunsat

/-- Concrete computable minimal-unsat-core (MUS) `PBCoreOracle`. -/
def musPBOracle : PBCoreOracle where
  solve hard soft :=
    match decidePB (hard ++ soft) with
    | some σ => .sat σ
    | none =>
        let allIdx := List.finRange soft.length
        .unsat (shrinkCore hard soft allIdx allIdx)
  sat_spec hard soft σ h := by
    cases hd : decidePB (hard ++ soft) with
    | some τ =>
      simp only [hd, CoreResult.sat.injEq] at h
      subst h
      have hall := decidePB_some_spec hd
      exact ⟨fun c hc => hall c (List.mem_append_left _ hc),
        fun c hc => hall c (List.mem_append_right _ hc)⟩
    | none => simp [hd] at h
  unsat_nodup hard soft core h := by
    cases hd : decidePB (hard ++ soft) with
    | some τ => simp [hd] at h
    | none =>
      simp only [hd, CoreResult.unsat.injEq] at h
      subst h
      exact shrinkCore_nodup hard soft _ _ (List.nodup_finRange soft.length)
  unsat_spec hard soft core h := by
    cases hd : decidePB (hard ++ soft) with
    | some τ => simp [hd] at h
    | none =>
      simp only [hd, CoreResult.unsat.injEq] at h
      subst h
      apply shrinkCore_unsat
      intro σ hσ
      have hu := decidePB_none_spec hd σ
      by_contra hall
      push Not at hall
      apply hu
      intro c hc
      rcases List.mem_append.1 hc with hh | hs
      · exact hσ c hh
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
        exact hall ⟨i, hi⟩ (List.mem_finRange _)

/-- Concrete computable minimal-unsat-core (MUS) `CNFCoreOracle`. -/
def musCNFOracle : CNFCoreOracle :=
  musPBOracle.toCNFCoreOracle

/-! ### Executable Linear-Search PBO Solver (`main.tex` §2.2, L219-225) -/

/-- Recursive upper-bound improvement loop for linear-search PBO (`main.tex` §2.2, L219-225),
terminating structurally by decreasing objective value `P.objVal σ`. -/
def pboLinearSearchLoop (P : PBO) (σ : ℕ → Bool) (hσ : P.Satisfies σ) :
    {τ : ℕ → Bool // P.IsOptimal τ ∧ P.optVal = P.objVal τ} :=
  match hd : decidePB (P.withUpperBound (P.objVal σ)) with
  | none =>
      ⟨σ, P.isOptimal_of_unsat_withUpperBound hσ (decidePB_none_spec hd)⟩
  | some σ' =>
      have hspec : P.Satisfies σ' ∧ P.objVal σ' < P.objVal σ :=
        (P.holds_withUpperBound_iff (P.objVal σ) σ').1 (decidePB_some_spec hd)
      pboLinearSearchLoop P σ' hspec.1
termination_by P.objVal σ
decreasing_by exact hspec.2

/-- Executable linear-search upper-bound PBO solver (`main.tex` §2.2, L219-225): returns `none`
when infeasible and `some (τ, P.objVal τ)` with an optimal solution when feasible. -/
def pboLinearSearch (P : PBO) : Option ((ℕ → Bool) × ℕ) :=
  match hd : decidePB P.constraints with
  | none => none
  | some σ =>
      let res := pboLinearSearchLoop P σ (decidePB_some_spec hd)
      some (res.1, P.objVal res.1)

/-- **Soundness and completeness of linear-search PBO (`main.tex` §2.2, L219-225):**
`pboLinearSearch P` returns `none` iff `P` is infeasible, and whenever `P` is feasible it
terminates with an optimal assignment and the exact optimal objective value `P.optVal`. -/
theorem pboLinearSearch_correct (P : PBO) :
    (pboLinearSearch P = none ↔ ¬ P.Feasible) ∧
      (∀ σ v, pboLinearSearch P = some (σ, v) → P.IsOptimal σ ∧ v = P.optVal) := by
  constructor
  · unfold pboLinearSearch
    split
    · rename_i hd
      simp only [true_iff]
      rintro ⟨σ, hσ⟩
      exact decidePB_none_spec hd σ hσ
    · rename_i σ hd
      simp only [reduceCtorEq, false_iff, not_not]
      exact ⟨σ, decidePB_some_spec hd⟩
  · intro σ v h
    unfold pboLinearSearch at h
    split at h
    · cases h
    · rename_i σ₀ hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hprop := (pboLinearSearchLoop P σ₀ (decidePB_some_spec hd)).2
      exact ⟨hprop.1, hprop.2.symm⟩

end Papers.arxiv_0903_0843
