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

public import Papers.arxiv_0903_0843.MatchingSharing
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

This module formalizes all four worked examples from Manquinho, Marques-Silva, and Planes,
*"Algorithms for Weighted Boolean Optimization"* (`arXiv:0903.0843`):

* **Example 1** (`main.tex` §2.3, L262-285, Equations `eq:wms_instance` and `eq:pbo_instance`):
  Weighted Partial MaxSAT instance and its PBO translation (exact optimum `5`).
* **Example 2** (`main.tex` §2.3, L304-327, Equations `eq:pbo_instance2` and `eq:wms_instance2`):
  PBO instance and its Weighted Partial MaxSAT translation (exact optimum `3`).
* **Example 3** (`main.tex` §3, L480-498): first iteration of `wmsu1` on Example 1 using core
  `{(¬x₂ ∨ x₃), (¬x₁ ∨ x₃), (¬x₃, 6), (x₁ ∨ x₂, 3)}` with `min_c = 3`, producing the exact
  relaxed formula of lines 492-495, and full `wmsu1Concrete` optimality witness returning `5`.
* **Example 4** (`main.tex` §4.1, L598-628, Equations `eq:wbo_unsat_core` and
  `eq:wbo_unsat_core_relax`): WBO unsatisfiable core of 4 soft constraints reduced from 4 to 2
  relaxation variables via sharing pairs `(ω₁, ω₃)` on `x₃` and `(ω₂, ω₄)` on `x₁`, yielding the
  exact satisfiable relaxed formula `eq:wbo_unsat_core_relax`.

It also provides unconditional non-degenerate intended-domain witnesses confirming joint
satisfiability of the hypotheses of `msu1_correct`, `wmsu1_correct`, `wbo_correct`,
`wboMaxSharing_correct`, and `pboLinearSearch_correct`.

## Main definitions

* `Papers.arxiv_0903_0843.example1WPMaxSAT`, `example2PBO`, `example3Core`,
  `example4Core`, `example4Matching`, `example4WBO`, `example4RelaxedStep`.

## Main results

* `example1_optCost_eq_five` and `example1_pbo_optVal_eq_five`.
* `example2_optVal_eq_three` and `example2_translations_and_linearSearch`.
* `example3_wmsu1_spec`.
* `example4_sharing_and_relax_spec`.
* `algorithms_nonvacuity_witnesses`.
-/

public section

namespace Papers.arxiv_0903_0843

open Cslib.Logic.PL

/-! ### Example 1 (`main.tex` §2.3, Equations `eq:wms_instance` & `eq:pbo_instance`) -/

/-- Weighted Partial MaxSAT instance from Example 1 (`main.tex:264-271`, `eq:wms_instance`),
with variables `x₁ = 1`, `x₂ = 2`, `x₃ = 3`. -/
@[expose]
def example1WPMaxSAT : WPMaxSAT where
  hard :=
    [ [(1, true), (2, true), (3, false)],
      [(2, false), (3, true)],
      [(1, false), (3, true)] ]
  soft :=
    [ ([(3, false)], 6),
      ([(1, true), (2, true)], 3),
      ([(1, true), (3, true)], 2) ]

/-- `example1WPMaxSAT` is feasible (witnessed by `x₁ = x₂ = x₃ = false`). -/
theorem example1_feasible : example1WPMaxSAT.Feasible := by
  refine ⟨fun _ => false, ?_⟩
  rw [WPMaxSAT.satisfiesHard_iff]
  decide

/-- Every soft clause of `example1WPMaxSAT` has strictly positive weight (`6, 3, 2 > 0`). -/
theorem example1_allPosWeights : example1WPMaxSAT.AllPosWeights := by
  intro p hp
  simp only [example1WPMaxSAT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> omega

/-- Exact optimal cost of Example 1 (`eq:wms_instance`) is `5`, achieved at
`x₁ = x₂ = x₃ = false`. -/
theorem example1_optCost_eq_five :
    example1WPMaxSAT.optCost = 5 ∧ example1WPMaxSAT.IsOptimal (fun _ => false) := by
  have hsat0 : example1WPMaxSAT.SatisfiesHard (fun _ => false) := by
    rw [WPMaxSAT.satisfiesHard_iff]; decide
  have hcost0 : example1WPMaxSAT.unsatCost (fun _ => false) = 5 := by decide
  have hopt : example1WPMaxSAT.IsOptimal (fun _ => false) := by
    refine ⟨hsat0, fun τ hτ => ?_⟩
    rw [hcost0]
    simp only [WPMaxSAT.satisfiesHard_iff, example1WPMaxSAT, CNF.eval_cons, CNF.eval_nil,
      Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.and_true, Bool.or_false,
      Bool.and_eq_true, Bool.or_eq_true] at hτ
    simp only [WPMaxSAT.unsatCost_eq_sum, example1WPMaxSAT, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
      Bool.or_false]
    cases h1 : τ 1 <;> cases h2 : τ 2 <;> cases h3 : τ 3 <;> simp [h1, h2, h3] at hτ ⊢
  exact ⟨(WPMaxSAT.optCost_eq_of_isOptimal hopt).trans hcost0, hopt⟩

/-- Translating Example 1 to PBO (`eq:pbo_instance`, selection variables `s₁ = 4, s₂ = 5, s₃ = 6`)
preserves feasibility and exact optimal objective value `5`. -/
theorem example1_pbo_optVal_eq_five :
    (wpMaxSATToPBO example1WPMaxSAT 4).Feasible ∧
      (wpMaxSATToPBO example1WPMaxSAT 4).optVal = 5 ∧
      (wpMaxSATToPBO example1WPMaxSAT 4).objective = [(4, 6), (5, 3), (6, 2)] := by
  have hfresh : example1WPMaxSAT.freshVar ≤ 4 := by decide
  refine ⟨(wpMaxSATToPBO_feasible_iff hfresh).2 example1_feasible, ?_, by decide⟩
  rw [wpMaxSATToPBO_optVal_eq example1_feasible hfresh, example1_optCost_eq_five.1]

/-! ### Example 2 (`main.tex` §2.3, Equations `eq:pbo_instance2` & `eq:wms_instance2`) -/

/-- PBO instance from Example 2 (`main.tex:306-314`, `eq:pbo_instance2`), with variables
`x₁ = 1`, `x₂ = 2`, `x₃ = 3`. -/
@[expose]
def example2PBO : PBO where
  constraints :=
    [ ⟨[(2, (1, true)), (3, (2, true)), (5, (3, true))], 5⟩,
      ⟨[(1, (1, false)), (1, (2, false))], 1⟩,
      ⟨[(1, (1, true)), (1, (2, true)), (1, (3, true))], 2⟩ ]
  objective := [(1, 4), (2, 2), (3, 1)]

/-- Optimal assignment `x₁ = false, x₂ = true, x₃ = true` for Example 2. -/
@[expose]
def example2Sol : ℕ → Bool
  | 2 => true
  | 3 => true
  | _ => false

/-- Exact optimal objective value of Example 2 (`eq:pbo_instance2`) is `3`, achieved at
`(x₁, x₂, x₃) = (0, 1, 1)`. -/
theorem example2_optVal_eq_three :
    example2PBO.Feasible ∧ example2PBO.optVal = 3 ∧ example2PBO.IsOptimal example2Sol := by
  have hsat : example2PBO.Satisfies example2Sol := by
    intro c hc
    simp only [example2PBO, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hval : example2PBO.objVal example2Sol = 3 := by decide
  have hopt : example2PBO.IsOptimal example2Sol := by
    refine ⟨hsat, fun τ hτ => ?_⟩
    rw [hval]
    have hc1 := hτ ⟨[(2, (1, true)), (3, (2, true)), (5, (3, true))], 5⟩ (by simp [example2PBO])
    have hc2 := hτ ⟨[(1, (1, false)), (1, (2, false))], 1⟩ (by simp [example2PBO])
    have hc3 := hτ ⟨[(1, (1, true)), (1, (2, true)), (1, (3, true))], 2⟩ (by simp [example2PBO])
    simp only [PBConstr.Holds, PBConstr.lhs_cons, PBConstr.lhs_nil, PBConstr.termVal,
      Literal.eval_mk, add_zero] at hc1 hc2 hc3
    simp only [PBO.objVal_eq_sum, example2PBO, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    cases h1 : τ 1 <;> cases h2 : τ 2 <;> cases h3 : τ 3 <;>
      simp [h1, h2, h3] at hc1 hc2 hc3 ⊢
  exact ⟨⟨example2Sol, hsat⟩, (PBO.optVal_eq_of_isOptimal hopt).trans hval, hopt⟩

/-- Translating Example 2 to Weighted Partial MaxSAT (`eq:wms_instance2`) and WBO preserves
exact optimal cost `3`, and `pboLinearSearch` finds it. -/
theorem example2_translations_and_linearSearch :
    (pboToWPMaxSAT example2PBO).optCost = 3 ∧
      (pboToWPMaxSAT example2PBO).soft =
        [([(1, false)], 4), ([(2, false)], 2), ([(3, false)], 1)] ∧
      (pboToWBO example2PBO).optCost = 3 ∧
      ∃ σ, pboLinearSearch example2PBO = some (σ, 3) ∧ example2PBO.IsOptimal σ := by
  have h1 := (pboToWPMaxSAT_correct example2PBO).1
  have h2 := (pboToWBO_correct example2PBO).1
  have hls := pboLinearSearch_correct example2PBO
  refine ⟨h1.trans example2_optVal_eq_three.2.1, rfl, h2.trans example2_optVal_eq_three.2.1, ?_⟩
  cases hrun : pboLinearSearch example2PBO with
  | none => exact absurd (hls.1.1 hrun) (not_not.2 example2_optVal_eq_three.1)
  | some p =>
    obtain ⟨hopt, hveq⟩ := hls.2 p.1 p.2 hrun
    have hp2 : p.2 = 3 := hveq.trans example2_optVal_eq_three.2.1
    exact ⟨p.1, by rw [← hp2], hopt⟩

/-! ### Example 3 (`main.tex` §3, L480-498): `wmsu1` on Example 1 -/

/-- Soft-clause core indices `{0, 1}` corresponding to `(¬x₃, 6)` and `(x₁ ∨ x₂, 3)` in
Example 3 (`main.tex:485-486`). -/
@[expose]
def example3Core : List (Fin example1WPMaxSAT.soft.length) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩]

/-- **Verification of Example 3 (`main.tex` §3, L480-498):**
1. `example3Core` together with `example1WPMaxSAT.hard` is unsatisfiable;
2. `min_c = 3`;
3. `wmsu1Step .equalsOne example1WPMaxSAT 4 example3Core` produces the exact relaxed formula of
   `main.tex:492-495` (with `s₁ = 4, s₂ = 5`) and drops `optCost` from `5` to `2`;
4. Full `wmsu1Concrete example1WPMaxSAT` returns `some (5, σ)` with an optimal assignment `σ`. -/
theorem example3_wmsu1_spec :
    (∀ σ, example1WPMaxSAT.SatisfiesHard σ →
      ∃ i ∈ example3Core, (example1WPMaxSAT.soft[i].1).eval σ ≠ true) ∧
    coreMinWeight example1WPMaxSAT.soft example3Core = 3 ∧
    (wmsu1Step .equalsOne example1WPMaxSAT 4 example3Core).1.hard =
      example1WPMaxSAT.hard ++ CNF.exactlyOne [4, 5] ∧
    (wmsu1Step .equalsOne example1WPMaxSAT 4 example3Core).1.soft =
      [ ([(3, false)], 3),
        ([(4, true), (3, false)], 3),
        ([(5, true), (1, true), (2, true)], 3),
        ([(1, true), (3, true)], 2) ] ∧
    (wmsu1Step .equalsOne example1WPMaxSAT 4 example3Core).1.optCost = 2 ∧
    ∃ σ, wmsu1Concrete example1WPMaxSAT = some (5, σ) ∧ example1WPMaxSAT.IsOptimal σ := by
  have hunsat : ∀ σ, example1WPMaxSAT.SatisfiesHard σ →
      ∃ i ∈ example3Core, (example1WPMaxSAT.soft[i].1).eval σ ≠ true := by
    intro σ hσ
    simp only [WPMaxSAT.satisfiesHard_iff, example1WPMaxSAT, CNF.eval_cons, CNF.eval_nil,
      Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.and_true, Bool.or_false,
      Bool.and_eq_true, Bool.or_eq_true] at hσ
    cases h3 : σ 3
    · cases h1 : σ 1 <;> cases h2 : σ 2 <;> simp [h1, h2, h3] at hσ
      refine ⟨⟨1, by decide⟩, by decide, ?_⟩
      simp [example1WPMaxSAT, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, h1, h2]
    · refine ⟨⟨0, by decide⟩, by decide, ?_⟩
      simp [example1WPMaxSAT, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, h3]
  have hfresh : example1WPMaxSAT.freshVar ≤ 4 := by decide
  have hinv : WMSU1Inv example1WPMaxSAT 4 := ⟨example1_feasible, example1_allPosWeights, hfresh⟩
  have hnodup : example3Core.Nodup := by decide
  have hstep := wmsu1Step_invariant .equalsOne hinv hnodup hunsat
  have hmin : coreMinWeight example1WPMaxSAT.soft example3Core = 3 := by decide
  have hopt2 : (wmsu1Step .equalsOne example1WPMaxSAT 4 example3Core).1.optCost = 2 := by
    have h1 := example1_optCost_eq_five.1
    have h2 := hstep.2.2
    have h3 : (wmsu1Step .equalsOne example1WPMaxSAT 4 example3Core).2.2 = 3 := hmin
    omega
  have hconc := wmsu1Concrete_correct example1WPMaxSAT example1_feasible example1_allPosWeights
  rw [example1_optCost_eq_five.1] at hconc
  exact ⟨hunsat, hmin, by decide, by decide, hopt2, hconc⟩

/-! ### Example 4 (`main.tex` §4.1, Equations `eq:wbo_unsat_core` & `eq:wbo_unsat_core_relax`) -/

/-- The four soft pseudo-Boolean constraints of Example 4 (`main.tex:601-609`,
`eq:wbo_unsat_core`), with variables `x₁ = 1, x₂ = 2, x₃ = 3`. -/
@[expose]
def example4Core : List PBConstr :=
  [ ⟨[(2, (1, true)), (3, (2, true)), (5, (3, true))], 5⟩,
    ⟨[(1, (1, false)), (1, (2, false))], 1⟩,
    ⟨[(1, (2, true)), (1, (3, false))], 1⟩,
    ⟨[(1, (1, true)), (1, (3, false))], 1⟩ ]

/-- Unit-weight WBO instance whose soft constraints are `example4Core`. -/
@[expose]
def example4WBO : WBO where
  hard := []
  soft := example4Core.map fun c => (c, 1)

/-- The 2-edge sharing matching `{(ω₁, ω₃), (ω₂, ω₄)}` from Example 4 (`main.tex:610-616`). -/
@[expose]
def example4Matching : List (ℕ × ℕ) :=
  [(0, 2), (1, 3)]

/-- `example4Matching` is a valid edge matching of `sharingGraph example4Core`: `ω₁` and `ω₃`
share on `x₃`, while `ω₂` and `ω₄` share on `x₁` (`main.tex:610-614`). -/
theorem example4Matching_valid : IsValidEdgeMatching example4Core example4Matching := by
  constructor
  · intro e he
    simp only [example4Matching, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨by decide, by decide, by decide, (3, true), ⟨5, by decide, by decide⟩,
        ⟨1, by decide, by decide⟩⟩
    · refine ⟨by decide, by decide, by decide, (1, false), ⟨1, by decide, by decide⟩,
        ⟨1, by decide, by decide⟩⟩
  · decide

/-- The relaxed WBO step obtained on `example4WBO` using the 2-edge matching `example4Matching`
(`s₁ = 4`, `s₂ = 5`, `main.tex:618-627`, `eq:wbo_unsat_core_relax`). -/
@[expose]
def example4RelaxedStep : WBO × ℕ × ℕ :=
  let allIdx := List.finRange example4WBO.soft.length
  let S : PairwiseSharing (allIdx.map fun j => example4WBO.soft[j].1) 2 :=
    pairwiseSharingOfEdgeMatching example4Matching_valid
  wboStepWithAssign .atMostOne example4WBO 4 allIdx 2 (assignOfPairwiseSharing allIdx S)

/-- **Verification of Example 4 (`main.tex` §4.1, L598-628):**
1. `example4Core` is unsatisfiable;
2. `example4Matching` yields a valid `PairwiseSharing example4Core 2` using 2 relaxation
   variables (`s₁ = 4, s₂ = 5`) instead of 4, and no pairwise sharing scheme can use `< 2`;
3. `example4RelaxedStep` produces the exact relaxed formula `eq:wbo_unsat_core_relax`
   (`main.tex:618-627`), which is all-satisfiable;
4. `example4WBO.optCost = 1` and `wboMaxSharing` solves `example4WBO` with exact optimum `1`. -/
theorem example4_sharing_and_relax_spec :
    (∀ σ, ¬ ∀ c ∈ example4Core, c.Holds σ) ∧
    (∀ p, Nonempty (PairwiseSharing example4Core p) → 2 ≤ p) ∧
    (example4RelaxedStep.1.hard = [pbAtMostOne [4, 5]] ∧
      example4RelaxedStep.1.soft =
        [ (relaxPB 4 example4Core[0], 1),
          (relaxPB 5 example4Core[1], 1),
          (relaxPB 4 example4Core[2], 1),
          (relaxPB 5 example4Core[3], 1) ] ∧
      ∃ τ, example4RelaxedStep.1.SatisfiesAll τ) ∧
    example4WBO.optCost = 1 ∧
    (∃ σ, wboMaxSharing musPBOracle .atMostOne example4WBO = some (1, σ) ∧
      example4WBO.IsOptimal σ) := by
  have hunsat : ∀ σ, ¬ ∀ c ∈ example4Core, c.Holds σ := by
    intro σ hall
    have h1 := hall example4Core[0] (by decide)
    have h2 := hall example4Core[1] (by decide)
    have h3 := hall example4Core[2] (by decide)
    have h4 := hall example4Core[3] (by decide)
    simp only [example4Core, List.getElem_cons_zero, List.getElem_cons_succ, PBConstr.Holds,
      PBConstr.lhs_cons, PBConstr.lhs_nil, PBConstr.termVal, Literal.eval_mk, add_zero]
      at h1 h2 h3 h4
    cases a1 : σ 1 <;> cases a2 : σ 2 <;> cases a3 : σ 3 <;>
      simp [a1, a2, a3] at h1 h2 h3 h4
  have hmin2 : ∀ p, Nonempty (PairwiseSharing example4Core p) → 2 ≤ p := by
    rintro p ⟨S⟩
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ)
      (g := S.slot)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    have hlen : example4Core.length = 4 := rfl
    have hle : ∑ g : Fin p, (Finset.univ.filter fun i => S.slot i = g).card ≤ 2 * p := by
      calc ∑ g : Fin p, (Finset.univ.filter fun i => S.slot i = g).card
          ≤ ∑ _g : Fin p, 2 := Finset.sum_le_sum fun g _ => S.atMostTwo g
        _ = 2 * p := by simp [Nat.mul_comm]
    omega
  have hhard_eq : example4RelaxedStep.1.hard = [pbAtMostOne [4, 5]] := by decide
  have hsoft_eq : example4RelaxedStep.1.soft =
      [ (relaxPB 4 example4Core[0], 1),
        (relaxPB 5 example4Core[1], 1),
        (relaxPB 4 example4Core[2], 1),
        (relaxPB 5 example4Core[3], 1) ] := by
    have hslot : ∀ i : Fin example4Core.length,
        (pairwiseSharingOfEdgeMatching example4Matching_valid).slot i =
          ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ := by
      intro ⟨v, hv⟩
      apply Fin.ext
      rw [pairwiseSharingOfEdgeMatching_slot_val]
      have hv4 : v < 4 := hv
      interval_cases v <;> (dsimp only; decide)
    have hassign : assignOfPairwiseSharing (List.finRange example4WBO.soft.length)
        (pairwiseSharingOfEdgeMatching example4Matching_valid :
          PairwiseSharing
            ((List.finRange example4WBO.soft.length).map
              fun j : Fin example4WBO.soft.length => example4WBO.soft[j].1) 2) =
        fun i => some ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ := by
      funext ⟨v, hv⟩
      have hv4 : v < 4 := hv
      interval_cases v
      · exact congrArg some (hslot ⟨0, by decide⟩)
      · exact congrArg some (hslot ⟨1, by decide⟩)
      · exact congrArg some (hslot ⟨2, by decide⟩)
      · exact congrArg some (hslot ⟨3, by decide⟩)
    refine (congrArg (fun f => (wboStepWithAssign .atMostOne example4WBO 4
      (List.finRange example4WBO.soft.length) 2 f).1.soft) hassign).trans ?_
    decide
  have hstep_sat :
      example4RelaxedStep.1.hard = [pbAtMostOne [4, 5]] ∧
        example4RelaxedStep.1.soft =
          [ (relaxPB 4 example4Core[0], 1),
            (relaxPB 5 example4Core[1], 1),
            (relaxPB 4 example4Core[2], 1),
            (relaxPB 5 example4Core[3], 1) ] ∧
        ∃ τ, example4RelaxedStep.1.SatisfiesAll τ := by
    refine ⟨hhard_eq, hsoft_eq, ?_⟩
    -- Witness `x₁ = true, x₂ = false, x₃ = true, s₁ = true, s₂ = false`.
    let τ : ℕ → Bool := fun v => v == 1 || v == 3 || v == 4
    refine ⟨τ, ?_, ?_⟩
    · intro c hc
      rw [hhard_eq, List.mem_singleton] at hc
      subst hc
      decide
    · intro p hp
      rw [hsoft_eq] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hopt1 : example4WBO.optCost = 1 := by
    -- Witness `x₁ = true, x₂ = false, x₃ = true` falsifies only `ω₃`, giving cost `1`.
    let σ₁ : ℕ → Bool := fun v => v == 1 || v == 3
    have hsat1 : example4WBO.SatisfiesHard σ₁ := by intro c hc; cases hc
    have hcost1 : example4WBO.unsatCost σ₁ = 1 := by decide
    have hge1 : ∀ τ, example4WBO.SatisfiesHard τ → 1 ≤ example4WBO.unsatCost τ := by
      intro τ _
      by_contra hlt
      have h0 : example4WBO.unsatCost τ = 0 := by omega
      have hpos : example4WBO.AllPosWeights := by
        intro p hp
        simp only [example4WBO, example4Core, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> omega
      have hall := WBO.satisfiesAll_of_unsatCost_eq_zero hpos (fun _ h => by cases h) h0
      refine hunsat τ fun c hc => ?_
      exact hall.2 (c, 1) (List.mem_map.2 ⟨c, hc, rfl⟩)
    have hopt : example4WBO.IsOptimal σ₁ := ⟨hsat1, fun τ hτ => hcost1 ▸ hge1 τ hτ⟩
    exact (WBO.optCost_eq_of_isOptimal hopt).trans hcost1
  have hfeas4 : example4WBO.Feasible := ⟨fun _ => false, fun _ h => by cases h⟩
  have hpos4 : example4WBO.AllPosWeights := by
    intro p hp
    simp only [example4WBO, example4Core, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  have hwbo := wboMaxSharing_correct musPBOracle .atMostOne example4WBO hfeas4 hpos4
  rw [hopt1] at hwbo
  exact ⟨hunsat, hmin2, hstep_sat, hopt1, hwbo⟩

/-! ### Joint Non-Vacuity Witnesses for `msu1`, `wmsu1`, and `wbo` -/

/-- Hard clauses for the Partial MaxSAT joint non-vacuity witness (`x₁ ∨ x₂`, `¬x₁ ∨ x₂`). -/
@[expose]
def nonvacHard : CNF ℕ :=
  [[(1, true), (2, true)], [(1, false), (2, true)]]

/-- Soft clauses for the Partial MaxSAT joint non-vacuity witness (`¬x₂`, `x₁`). -/
@[expose]
def nonvacSoft : CNF ℕ :=
  [[(2, false)], [(1, true)]]

/-- Unconditional intended-domain joint non-vacuity witness exercising `msu1_correct` (in both
`equalsOne` and `atMostOne` modes on a non-trivial Partial MaxSAT instance with hard clauses and
positive optimum), `wmsu1_correct` (`atMostOne` on Example 1), and `wboConcrete_correct` (on
`wpMaxSATToWBO example1WPMaxSAT`). -/
theorem algorithms_nonvacuity_witnesses :
    (∃ σ, msu1 musCNFOracle .equalsOne nonvacHard nonvacSoft = some (3, 1, σ) ∧
        (WPMaxSAT.ofPartialMaxSAT nonvacHard nonvacSoft).IsOptimal σ) ∧
      (∃ σ, msu1 musCNFOracle .atMostOne nonvacHard nonvacSoft = some (3, 1, σ) ∧
        (WPMaxSAT.ofPartialMaxSAT nonvacHard nonvacSoft).IsOptimal σ) ∧
      (∃ σ, wmsu1 musCNFOracle .atMostOne example1WPMaxSAT = some (5, σ) ∧
        example1WPMaxSAT.IsOptimal σ) ∧
      (∃ σ, wboConcrete (wpMaxSATToWBO example1WPMaxSAT) = some (5, σ) ∧
        (wpMaxSATToWBO example1WPMaxSAT).IsOptimal σ) := by
  have hfeas : (WPMaxSAT.ofPartialMaxSAT nonvacHard nonvacSoft).Feasible :=
    ⟨fun _ => true, by rw [WPMaxSAT.satisfiesHard_iff]; decide⟩
  have hopt1 : (WPMaxSAT.ofPartialMaxSAT nonvacHard nonvacSoft).optCost = 1 := by
    have hsat :
        (WPMaxSAT.ofPartialMaxSAT nonvacHard nonvacSoft).SatisfiesHard (fun _ => true) := by
      rw [WPMaxSAT.satisfiesHard_iff]; decide
    have hcost :
        (WPMaxSAT.ofPartialMaxSAT nonvacHard nonvacSoft).unsatCost (fun _ => true) = 1 := by
      decide
    have hopt : (WPMaxSAT.ofPartialMaxSAT nonvacHard nonvacSoft).IsOptimal (fun _ => true) := by
      refine ⟨hsat, fun τ hτ => ?_⟩
      rw [hcost]
      simp only [WPMaxSAT.satisfiesHard_iff, WPMaxSAT.ofPartialMaxSAT_hard, nonvacHard,
        CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
        Bool.and_true, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true] at hτ
      simp only [WPMaxSAT.unsatCost_eq_sum, WPMaxSAT.ofPartialMaxSAT_soft, nonvacSoft,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Clause.eval_cons,
        Clause.eval_nil, Literal.eval_mk, Bool.or_false]
      cases h1 : τ 1 <;> cases h2 : τ 2 <;> simp [h1, h2] at hτ ⊢
    exact (WPMaxSAT.optCost_eq_of_isOptimal hopt).trans hcost
  have hms1 := msu1_correct musCNFOracle .equalsOne nonvacHard nonvacSoft hfeas
  have hms2 := msu1_correct musCNFOracle .atMostOne nonvacHard nonvacSoft hfeas
  have hwms := wmsu1_correct musCNFOracle .atMostOne example1WPMaxSAT
    example1_feasible example1_allPosWeights
  have hwbo_feas : (wpMaxSATToWBO example1WPMaxSAT).Feasible :=
    (wpMaxSATToWBO_feasible_iff example1WPMaxSAT).2 example1_feasible
  have hwbo_pos : (wpMaxSATToWBO example1WPMaxSAT).AllPosWeights := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact example1_allPosWeights q hq
  have hwbo := wboConcrete_correct (wpMaxSATToWBO example1WPMaxSAT) hwbo_feas hwbo_pos
  rw [hopt1] at hms1 hms2
  rw [example1_optCost_eq_five.1] at hwms
  rw [(wpMaxSATToWBO_optCost_eq example1WPMaxSAT).1, example1_optCost_eq_five.1] at hwbo
  refine ⟨?_, ?_, hwms, hwbo⟩
  · obtain ⟨σ, hrun, hopt, _⟩ := hms1
    exact ⟨σ, by simpa [nonvacHard, nonvacSoft] using hrun, hopt⟩
  · obtain ⟨σ, hrun, hopt, _⟩ := hms2
    exact ⟨σ, by simpa [nonvacHard, nonvacSoft] using hrun, hopt⟩

end Papers.arxiv_0903_0843
