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

public import Papers.arxiv_0903_0843.Defs
import Mathlib.Tactic.Linarith

/-!
# Translations Between MaxSAT, PBO, and WBO

This module formalizes all inter-formalism reductions and upper-bound search properties from
Sections 2.2, 2.3, 3, and 4 of Manquinho, Marques-Silva, and Planes, *"Algorithms for Weighted
Boolean Optimization"* (`arXiv:0903.0843`).

## Main definitions

* `Papers.arxiv_0903_0843.wpMaxSATToPBO`: encoding Weighted Partial MaxSAT into PBO using fresh
  selection variables (`main.tex` §2.3, L249-260).
* `Papers.arxiv_0903_0843.pbToCNF` and `pboToWPMaxSAT`: computable CNF encoding of arbitrary
  pseudo-Boolean constraints and PBO-to-WPMaxSAT translation (`main.tex` §2.3, L287-302).
* `Papers.arxiv_0903_0843.wpMaxSATToWBO` and `pboToWBO`: linear embeddings of Weighted Partial
  MaxSAT and PBO into WBO (`main.tex` §4, L536-546).
* `Papers.arxiv_0903_0843.wboToPBO`: encoding WBO into PBO via relaxation variables
  (`main.tex` §4.2, L645-650).
* `Papers.arxiv_0903_0843.WPMaxSAT.replicateSoft`: clause-replication reduction from Weighted
  Partial MaxSAT to Partial MaxSAT (`main.tex` §3, L404-416).

## Main results

* `wpMaxSATToPBO_optVal_eq`: exact optimality preservation for `WPMaxSAT → PBO`.
* `eval_singleton_iff_clause_toPB`, `pboToWPMaxSAT_correct`, and `pboToWPMaxSATWith_optCost_eq`:
  exact clause-to-PB equivalence and optimality preservation for `PBO → WPMaxSAT` (both concrete
  and for arbitrary auxiliary-variable encodings).
* `wpMaxSATToWBO_optCost_eq`, `pboToWBO_correct`, `wboToPBO_optVal_eq`: exact optimality
  preservation across `WPMaxSAT`, `PBO`, and `WBO`.
* `WPMaxSAT.replicateSoft_correct`: exact equivalence of weighted MaxSAT and clause replication.
* `PBO.isOptimal_of_unsat_withUpperBound`: soundness of iterative upper-bound refinement for PBO.
-/

public section

namespace Papers.arxiv_0903_0843

open Cslib.Logic.PL

/-! ### Helper: updating assignments on fresh variable blocks -/

/-- Override assignment `σ` on indices `[base, base + n)` using a Boolean vector `vals`. -/
@[expose]
def patchBlock (σ : ℕ → Bool) (base : ℕ) (vals : List Bool) : ℕ → Bool :=
  fun v =>
    if h : base ≤ v ∧ v - base < vals.length then
      vals[v - base]'(h.2)
    else
      σ v

private theorem patchBlock_of_lt {σ : ℕ → Bool} {base v : ℕ} {vals : List Bool} (hv : v < base) :
    patchBlock σ base vals v = σ v := by
  simp only [patchBlock]
  split_ifs with h
  · omega
  · rfl

private theorem patchBlock_add {σ : ℕ → Bool} {base i : ℕ} {vals : List Bool}
    (hi : i < vals.length) :
    patchBlock σ base vals (base + i) = vals[i]'hi := by
  simp only [patchBlock]
  have hcond : base ≤ base + i ∧ base + i - base < vals.length := by omega
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  congr 1
  omega

/-! ### WBO to PBO (`main.tex` §4.2, L645-650) -/

/-- Encode a `WBO` instance `φ` into a `PBO` instance by introducing fresh relaxation variable
`base + i` for the `i`-th soft constraint `(C_i, w_i)`, relaxing `C_i` to `b_i · s_i + C_i` and
minimizing `∑ w_i · s_i` (`main.tex` §4.2, L645-650). -/
@[expose]
def wboToPBO (φ : WBO) (base : ℕ) : PBO where
  constraints := φ.hard ++ φ.soft.zipIdx.map fun p => relaxPB (base + p.2) p.1.1
  objective := φ.soft.zipIdx.map fun p => (base + p.2, p.1.2)

private theorem wboToPBO_objVal_ge_unsatCost (φ : WBO) (base : ℕ) (τ : ℕ → Bool)
    (hτ : (wboToPBO φ base).Satisfies τ) :
    φ.unsatCost τ ≤ (wboToPBO φ base).objVal τ := by
  have hsoft : ∀ i (hi : i < φ.soft.length),
      (relaxPB (base + i) φ.soft[i].1).Holds τ := fun i hi => by
    apply hτ
    simp only [wboToPBO, List.mem_append, List.mem_map]
    right
    exact ⟨(φ.soft[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), rfl⟩
  simp only [WBO.unsatCost_eq_sum, PBO.objVal_eq_sum, wboToPBO, List.map_map]
  suffices ∀ (k : ℕ) (xs : List (PBConstr × ℕ)),
      (∀ i (hi : i < xs.length), (relaxPB (base + k + i) xs[i].1).Holds τ) →
      (xs.map fun p => if p.1.Holds τ then 0 else p.2).sum ≤
        ((xs.zipIdx k).map ((fun t => t.2 * (τ t.1).toNat) ∘
          fun p => (base + p.2, p.1.2))).sum by
    simpa using this 0 φ.soft (by simpa using hsoft)
  intro k xs
  induction xs generalizing k with
  | nil => intro _; simp
  | cons p ps ih =>
    intro hall
    simp only [List.map_cons, List.sum_cons, List.zipIdx_cons, Function.comp_apply]
    have h0 : (relaxPB (base + k) p.1).Holds τ := by
      have := hall 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using this
    rw [holds_relaxPB_iff] at h0
    have htail : (ps.map fun q => if q.1.Holds τ then 0 else q.2).sum ≤
        ((ps.zipIdx (k + 1)).map ((fun t => t.2 * (τ t.1).toNat) ∘
          fun q => (base + q.2, q.1.2))).sum := by
      apply ih (k + 1)
      intro i hi
      have hsucc := hall (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsucc
    have hhead : (if p.1.Holds τ then 0 else p.2) ≤ p.2 * (τ (base + k)).toNat := by
      by_cases hp : p.1.Holds τ
      · simp [hp]
      · rcases h0 with htrue | hholds
        · simp [hp, htrue]
        · exact absurd hholds hp
    omega

private theorem wboToPBO_extend_satisfies {φ : WBO} {base : ℕ} (hbase : φ.freshVar ≤ base)
    {σ : ℕ → Bool} (hσ : φ.SatisfiesHard σ) :
    let vals := φ.soft.map fun p => !(decide (p.1.Holds σ))
    let τ := patchBlock σ base vals
    (wboToPBO φ base).Satisfies τ ∧ (wboToPBO φ base).objVal τ = φ.unsatCost σ := by
  intro vals τ
  have hagree_hard : ∀ v ∈ φ.hard.flatMap PBConstr.vars, τ v = σ v := fun v hv => by
    have hlt : v < φ.freshVar :=
      lt_listFreshVar (List.mem_append_left _ hv)
    exact patchBlock_of_lt (lt_of_lt_of_le hlt hbase)
  have hagree_soft : ∀ c ∈ φ.soft.map Prod.fst, ∀ t ∈ c.terms,
      τ (PBConstr.termVar t) = σ (PBConstr.termVar t) := by
    intro c hc t ht
    have hmem_vars : PBConstr.termVar t ∈ (φ.soft.map Prod.fst).flatMap PBConstr.vars :=
      List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨t, ht, rfl⟩⟩
    have hlt : PBConstr.termVar t < φ.freshVar :=
      lt_listFreshVar (List.mem_append_right _ hmem_vars)
    exact patchBlock_of_lt (lt_of_lt_of_le hlt hbase)
  constructor
  · intro c hc
    simp only [wboToPBO, List.mem_append, List.mem_map] at hc
    rcases hc with hhard | ⟨⟨p, i⟩, hmem, rfl⟩
    · exact (WBO.satisfiesHard_congr hagree_hard).2 hσ c hhard
    · rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hi : i < φ.soft.length := by
        by_contra hge
        have : φ.soft[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [this] at hmem
        cases hmem
      have hp_eq : p = φ.soft[i]'hi := by
        rw [List.getElem?_eq_getElem hi] at hmem
        exact (Option.some.inj hmem).symm
      subst hp_eq
      rw [holds_relaxPB_iff]
      have hhi : i < vals.length := by simp [vals, hi]
      have hval : τ (base + i) = !(decide (φ.soft[i].1.Holds σ)) := by
        dsimp only [τ]
        rw [patchBlock_add hhi]
        simp [vals]
      have hcongr : φ.soft[i].1.Holds τ ↔ φ.soft[i].1.Holds σ :=
        PBConstr.holds_congr (hagree_soft _ (List.mem_map.2 ⟨φ.soft[i], List.getElem_mem hi, rfl⟩))
      by_cases hhold : φ.soft[i].1.Holds σ
      · right; exact hcongr.2 hhold
      · left; simp [hval, hhold]
  · simp only [PBO.objVal_eq_sum, WBO.unsatCost_eq_sum, wboToPBO, List.map_map]
    suffices ∀ (k : ℕ) (xs : List (PBConstr × ℕ)),
        (∀ i (hi : i < xs.length),
          ∃ hki : k + i < φ.soft.length, xs[i]'hi = φ.soft[k + i]'hki) →
        ((xs.zipIdx k).map ((fun t => t.2 * (τ t.1).toNat) ∘
          fun p => (base + p.2, p.1.2))).sum =
        (xs.map fun p => if p.1.Holds σ then 0 else p.2).sum by
      exact this 0 φ.soft (fun i hi => ⟨by simpa using hi, by simp⟩)
    intro k xs
    induction xs generalizing k with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hsub
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Function.comp_apply]
      obtain ⟨hk0, h0⟩ := hsub 0 (by simp)
      have hk : k < vals.length := by simp [vals]; omega
      have hτk : τ (base + k) = !(decide (p.1.Holds σ)) := by
        dsimp only [τ]
        rw [patchBlock_add hk]
        have hpeq : p = φ.soft[k]'(by omega) := by simpa using h0
        simp [vals, hpeq]
      have hhead : p.2 * (τ (base + k)).toNat = if p.1.Holds σ then 0 else p.2 := by
        rw [hτk]
        by_cases hp : p.1.Holds σ <;> simp [hp]
      have htail := ih (k + 1) (fun i hi => by
        obtain ⟨hki, hs⟩ := hsub (i + 1) (by simp; omega)
        refine ⟨by omega, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs)
      omega

/-- Feasibility equivalence for encoding `WBO` into `PBO` (`main.tex` §4.2, L645-650). -/
theorem wboToPBO_feasible_iff {φ : WBO} {base : ℕ} (hbase : φ.freshVar ≤ base) :
    (wboToPBO φ base).Feasible ↔ φ.Feasible := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ, fun c hc => hτ c (List.mem_append_left _ hc)⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, (wboToPBO_extend_satisfies hbase hσ).1⟩

/-- Exact optimal-value preservation for encoding `WBO` into `PBO` (`main.tex` §4.2, L645-650). -/
theorem wboToPBO_optVal_eq {φ : WBO} {base : ℕ} (hf : φ.Feasible) (hbase : φ.freshVar ≤ base) :
    (wboToPBO φ base).optVal = φ.optCost := by
  have hpf : (wboToPBO φ base).Feasible := (wboToPBO_feasible_iff hbase).2 hf
  obtain ⟨σ, hσopt, hσeq⟩ := WBO.exists_isOptimal_of_feasible hf
  obtain ⟨τ, hτopt, hτeq⟩ := PBO.exists_isOptimal_of_feasible hpf
  have hext := wboToPBO_extend_satisfies hbase hσopt.1
  have hle1 : (wboToPBO φ base).optVal ≤ φ.optCost := by
    rw [← hσeq, ← hext.2]
    exact PBO.optVal_le_objVal hext.1
  have hle2 : φ.optCost ≤ (wboToPBO φ base).optVal := by
    rw [← hτeq]
    have hτhard : φ.SatisfiesHard τ := fun c hc => hτopt.1 c (List.mem_append_left _ hc)
    exact (WBO.optCost_le_unsatCost hτhard).trans (wboToPBO_objVal_ge_unsatCost φ base τ hτopt.1)
  omega

/-! ### WPMaxSAT to WBO (`main.tex` §4, L536-539) -/

/-- Direct embedding of Weighted Partial MaxSAT into WBO (`main.tex` §4, L536-539). -/
@[expose]
def wpMaxSATToWBO (φ : WPMaxSAT) : WBO where
  hard := φ.hard.map Clause.toPB
  soft := φ.soft.map fun p => (p.1.toPB, p.2)

/-- Hard-clause satisfaction is preserved identically by `wpMaxSATToWBO`. -/
theorem wpMaxSATToWBO_satisfiesHard_iff (φ : WPMaxSAT) (σ : ℕ → Bool) :
    (wpMaxSATToWBO φ).SatisfiesHard σ ↔ φ.SatisfiesHard σ := by
  simp only [WBO.satisfiesHard_iff, wpMaxSATToWBO, WPMaxSAT.satisfiesHard_iff,
    CNF.eval_eq_true_iff, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Clause.holds_toPB_iff]

/-- Pointwise unsatisfied soft cost is preserved identically by `wpMaxSATToWBO`. -/
theorem wpMaxSATToWBO_unsatCost_eq (φ : WPMaxSAT) (σ : ℕ → Bool) :
    (wpMaxSATToWBO φ).unsatCost σ = φ.unsatCost σ := by
  simp only [WBO.unsatCost_eq_sum, WPMaxSAT.unsatCost_eq_sum, wpMaxSATToWBO, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, Clause.holds_toPB_iff]

/-- Feasibility is preserved identically by `wpMaxSATToWBO`. -/
theorem wpMaxSATToWBO_feasible_iff (φ : WPMaxSAT) :
    (wpMaxSATToWBO φ).Feasible ↔ φ.Feasible := by
  simp only [WBO.feasible_iff, WPMaxSAT.feasible_iff, wpMaxSATToWBO_satisfiesHard_iff]

/-- Optimal cost and optimal assignments are preserved identically by `wpMaxSATToWBO`
(`main.tex` §4, L536-539). -/
theorem wpMaxSATToWBO_optCost_eq (φ : WPMaxSAT) :
    (wpMaxSATToWBO φ).optCost = φ.optCost ∧
      ∀ σ, (wpMaxSATToWBO φ).IsOptimal σ ↔ φ.IsOptimal σ := by
  have hopt : ∀ σ, (wpMaxSATToWBO φ).IsOptimal σ ↔ φ.IsOptimal σ := fun σ => by
    simp only [WBO.isOptimal_iff, WPMaxSAT.isOptimal_iff, wpMaxSATToWBO_satisfiesHard_iff,
      wpMaxSATToWBO_unsatCost_eq]
  refine ⟨?_, hopt⟩
  by_cases hf : φ.Feasible
  · obtain ⟨σ, hσopt, hσeq⟩ := WPMaxSAT.exists_isOptimal_of_feasible hf
    rw [WBO.optCost_eq_of_isOptimal ((hopt σ).2 hσopt), wpMaxSATToWBO_unsatCost_eq, hσeq]
  · rw [WBO.optCost_eq_zero_of_not_feasible (by rwa [wpMaxSATToWBO_feasible_iff]),
      WPMaxSAT.optCost_eq_zero_of_not_feasible hf]

/-! ### Weighted Partial MaxSAT to PBO (`main.tex` §2.3, L249-260) -/

/-- Encode a Weighted Partial MaxSAT instance into a PBO instance (`main.tex` §2.3, L249-260):
hard clauses map to `ω.toPB`, each soft clause `(ω_i, c_i)` gets fresh selection variable
`base + i` with constraint `s_i + ∑ l ∈ ω_i ≥ 1`, and the objective minimizes `∑ c_i s_i`. -/
@[expose]
def wpMaxSATToPBO (φ : WPMaxSAT) (base : ℕ) : PBO :=
  wboToPBO (wpMaxSATToWBO φ) base

private theorem mem_vars_clause_toPB_imp {c : Clause ℕ} {v : ℕ} (hv : v ∈ c.toPB.vars) :
    ∃ b, (v, b) ∈ c := by
  simp only [Clause.toPB, PBConstr.vars, List.mem_map] at hv
  obtain ⟨t, ⟨l, hl, rfl⟩, rfl⟩ := hv
  rw [List.mem_dedup] at hl
  exact ⟨l.2, hl⟩

private theorem wpMaxSATToWBO_freshVar_le (φ : WPMaxSAT) :
    (wpMaxSATToWBO φ).freshVar ≤ φ.freshVar := by
  apply listFreshVar_le_of_forall_lt
  intro v hv
  apply lt_listFreshVar
  rw [WBO.mem_vars_iff] at hv
  rw [WPMaxSAT.mem_vars_iff]
  simp only [wpMaxSATToWBO, List.mem_map, CNF.mem_vars] at hv ⊢
  rcases hv with ⟨c, ⟨cl, hcl, rfl⟩, hvc⟩ | ⟨p, ⟨⟨cl', w'⟩, hmem, rfl⟩, hvc⟩
  · left
    obtain ⟨b, hb⟩ := mem_vars_clause_toPB_imp hvc
    exact ⟨cl, hcl, b, hb⟩
  · right
    obtain ⟨b, hb⟩ := mem_vars_clause_toPB_imp hvc
    exact ⟨cl', ⟨(cl', w'), hmem, rfl⟩, b, hb⟩

/-- Feasibility equivalence for encoding `WPMaxSAT` into `PBO` (`main.tex` §2.3, L249-260). -/
theorem wpMaxSATToPBO_feasible_iff {φ : WPMaxSAT} {base : ℕ} (hbase : φ.freshVar ≤ base) :
    (wpMaxSATToPBO φ base).Feasible ↔ φ.Feasible := by
  rw [wpMaxSATToPBO, wboToPBO_feasible_iff ((wpMaxSATToWBO_freshVar_le φ).trans hbase),
    wpMaxSATToWBO_feasible_iff]

/-- Exact optimal-value preservation for encoding `WPMaxSAT` into `PBO`
(`main.tex` §2.3, L249-260). -/
theorem wpMaxSATToPBO_optVal_eq {φ : WPMaxSAT} {base : ℕ}
    (hf : φ.Feasible) (hbase : φ.freshVar ≤ base) :
    (wpMaxSATToPBO φ base).optVal = φ.optCost := by
  rw [wpMaxSATToPBO,
    wboToPBO_optVal_eq ((wpMaxSATToWBO_feasible_iff φ).2 hf)
      ((wpMaxSATToWBO_freshVar_le φ).trans hbase),
    (wpMaxSATToWBO_optCost_eq φ).1]

/-! ### PBO to WBO (`main.tex` §4, L540-546) -/

/-- Linear encoding of a PBO instance into WBO (`main.tex` §4, L540-546): PBO constraints become
hard constraints and each objective term `(x_j, c_j)` becomes the soft unit constraint
`¬x_j ≥ 1` with weight `c_j`. -/
@[expose]
def pboToWBO (P : PBO) : WBO where
  hard := P.constraints
  soft := P.objective.map fun t => (⟨[(1, (t.1, false))], 1⟩, t.2)

/-- Hard-constraint satisfaction of `pboToWBO P` coincides identically with `P.Satisfies`. -/
theorem pboToWBO_satisfiesHard_iff (P : PBO) (σ : ℕ → Bool) :
    (pboToWBO P).SatisfiesHard σ ↔ P.Satisfies σ := Iff.rfl

/-- Pointwise unsatisfied soft cost of `pboToWBO P` equals `P.objVal`. -/
theorem pboToWBO_unsatCost_eq (P : PBO) (σ : ℕ → Bool) :
    (pboToWBO P).unsatCost σ = P.objVal σ := by
  simp only [WBO.unsatCost_eq_sum, PBO.objVal_eq_sum, pboToWBO, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, PBConstr.Holds, PBConstr.lhs_cons, PBConstr.lhs_nil,
    PBConstr.termVal, Literal.eval_mk, one_mul, add_zero]
  cases σ t.1 <;> simp

/-- Exact optimal-cost, optimal-assignment, and linear-size preservation for `PBO → WBO`
(`main.tex` §4, L540-546). -/
theorem pboToWBO_correct (P : PBO) :
    (pboToWBO P).optCost = P.optVal ∧
      (∀ σ, (pboToWBO P).IsOptimal σ ↔ P.IsOptimal σ) ∧
      (pboToWBO P).hard.length = P.constraints.length ∧
      (pboToWBO P).soft.length = P.objective.length := by
  have hopt : ∀ σ, (pboToWBO P).IsOptimal σ ↔ P.IsOptimal σ := fun σ => by
    simp only [WBO.isOptimal_iff, PBO.isOptimal_iff, pboToWBO_satisfiesHard_iff,
      pboToWBO_unsatCost_eq]
  refine ⟨?_, hopt, rfl, by simp [pboToWBO]⟩
  by_cases hf : P.Feasible
  · obtain ⟨σ, hσopt, hσeq⟩ := PBO.exists_isOptimal_of_feasible hf
    rw [WBO.optCost_eq_of_isOptimal ((hopt σ).2 hσopt), pboToWBO_unsatCost_eq, hσeq]
  · have hnf : ¬ (pboToWBO P).Feasible := hf
    rw [WBO.optCost_eq_zero_of_not_feasible hnf, PBO.optVal_eq_zero_of_not_feasible hf]

/-! ### PBO to Weighted Partial MaxSAT (`main.tex` §2.3, L287-302) -/

/-- Recursive blocking-clause CNF enumerator for a pseudo-Boolean constraint over variables `vs`. -/
@[expose]
def pbToCNFAux : List ℕ → Clause ℕ → (ℕ → Bool) → PBConstr → CNF ℕ
  | [], acc, σ, c => if c.Holds σ then [] else [acc]
  | v :: vs, acc, σ, c =>
      pbToCNFAux vs ((v, false) :: acc) (fun u => if u = v then true else σ u) c ++
      pbToCNFAux vs ((v, true) :: acc) (fun u => if u = v then false else σ u) c

/-- Concrete computable CNF encoding of any pseudo-Boolean constraint `c` using zero auxiliary
variables (`main.tex` §2.3, L287-294). -/
@[expose]
def pbToCNF (c : PBConstr) : CNF ℕ :=
  pbToCNFAux c.vars.dedup [] (fun _ => false) c

private theorem eval_pbToCNFAux (vs : List ℕ) (acc : Clause ℕ) (σ τ : ℕ → Bool) (c : PBConstr) :
    (pbToCNFAux vs acc σ c).eval τ = true ↔
      acc.eval τ = true ∨ c.Holds (fun u => if u ∈ vs then τ u else σ u) := by
  induction vs generalizing acc σ with
  | nil =>
    simp only [pbToCNFAux, List.not_mem_nil, ↓reduceIte]
    split_ifs with h
    · simp [h]
    · simp [h, CNF.eval_cons, CNF.eval_nil]
  | cons v vs ih =>
    simp only [pbToCNFAux, CNF.eval_append, Bool.and_eq_true]
    rw [ih, ih]
    cases hτv : τ v
    · have hleft : Clause.eval τ ((v, false) :: acc) = true := by
        simp [Clause.eval_cons, Literal.eval_mk, hτv]
      have hright : Clause.eval τ ((v, true) :: acc) = acc.eval τ := by
        simp [Clause.eval_cons, Literal.eval_mk, hτv]
      have hfn : (fun u => if u ∈ vs then τ u else if u = v then false else σ u) =
          (fun u => if u ∈ v :: vs then τ u else σ u) := by
        funext u
        by_cases huv : u ∈ vs
        · simp [huv]
        · by_cases heq : u = v
          · subst heq; simp [huv, hτv]
          · simp [huv, heq]
      rw [hleft, hright, hfn]
      simp
    · have hright : Clause.eval τ ((v, true) :: acc) = true := by
        simp [Clause.eval_cons, Literal.eval_mk, hτv]
      have hleft : Clause.eval τ ((v, false) :: acc) = acc.eval τ := by
        simp [Clause.eval_cons, Literal.eval_mk, hτv]
      have hfn : (fun u => if u ∈ vs then τ u else if u = v then true else σ u) =
          (fun u => if u ∈ v :: vs then τ u else σ u) := by
        funext u
        by_cases huv : u ∈ vs
        · simp [huv]
        · by_cases heq : u = v
          · subst heq; simp [huv, hτv]
          · simp [huv, heq]
      rw [hright, hleft, hfn]
      simp

/-- Exact semantic equivalence of the concrete CNF encoding `pbToCNF c` and `c.Holds`. -/
theorem eval_pbToCNF_iff (c : PBConstr) (τ : ℕ → Bool) :
    (pbToCNF c).eval τ = true ↔ c.Holds τ := by
  rw [pbToCNF, eval_pbToCNFAux, Clause.eval_nil]
  simp only [Bool.false_eq_true, false_or]
  refine PBConstr.holds_congr fun t ht => ?_
  have hmem : PBConstr.termVar t ∈ c.vars.dedup :=
    List.mem_dedup.2 (List.mem_map.2 ⟨t, ht, rfl⟩)
  simp [hmem]

/-- Trivial clause-encoding remark (`main.tex` §2.3, L293-294): when a PB constraint is already
a clause `ω.toPB`, the singleton CNF `[ω]` encodes it directly. -/
theorem eval_singleton_iff_clause_toPB (ω : Clause ℕ) (σ : ℕ → Bool) :
    CNF.eval σ [ω] = true ↔ ω.toPB.Holds σ := by
  rw [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.holds_toPB_iff]

/-- Concrete translation from PBO to Weighted Partial MaxSAT (`main.tex` §2.3, L287-302):
constraints are encoded as hard clauses via `pbToCNF`, and each objective term `(x_j, c_j)`
becomes the weighted soft unit clause `([(x_j, false)], c_j)`. -/
@[expose]
def pboToWPMaxSAT (P : PBO) : WPMaxSAT where
  hard := P.constraints.flatMap pbToCNF
  soft := P.objective.map fun t => ([(t.1, false)], t.2)

/-- Hard-clause satisfaction of `pboToWPMaxSAT P` coincides identically with `P.Satisfies`. -/
theorem pboToWPMaxSAT_satisfiesHard_iff (P : PBO) (σ : ℕ → Bool) :
    (pboToWPMaxSAT P).SatisfiesHard σ ↔ P.Satisfies σ := by
  simp only [WPMaxSAT.satisfiesHard_iff, pboToWPMaxSAT, CNF.eval_flatMap_eq_true_iff,
    eval_pbToCNF_iff, PBO.satisfies_iff]

/-- Pointwise unsatisfied soft cost of `pboToWPMaxSAT P` equals `P.objVal`. -/
theorem pboToWPMaxSAT_unsatCost_eq (P : PBO) (σ : ℕ → Bool) :
    (pboToWPMaxSAT P).unsatCost σ = P.objVal σ := by
  simp only [WPMaxSAT.unsatCost_eq_sum, PBO.objVal_eq_sum, pboToWPMaxSAT, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false]
  cases σ t.1 <;> simp

/-- Exact optimal-cost and optimal-assignment preservation for `PBO → WPMaxSAT`
(`main.tex` §2.3, L287-302). -/
theorem pboToWPMaxSAT_correct (P : PBO) :
    (pboToWPMaxSAT P).optCost = P.optVal ∧
      ∀ σ, (pboToWPMaxSAT P).IsOptimal σ ↔ P.IsOptimal σ := by
  have hopt : ∀ σ, (pboToWPMaxSAT P).IsOptimal σ ↔ P.IsOptimal σ := fun σ => by
    simp only [WPMaxSAT.isOptimal_iff, PBO.isOptimal_iff, pboToWPMaxSAT_satisfiesHard_iff,
      pboToWPMaxSAT_unsatCost_eq]
  refine ⟨?_, hopt⟩
  by_cases hf : P.Feasible
  · obtain ⟨σ, hσopt, hσeq⟩ := PBO.exists_isOptimal_of_feasible hf
    rw [WPMaxSAT.optCost_eq_of_isOptimal ((hopt σ).2 hσopt), pboToWPMaxSAT_unsatCost_eq, hσeq]
  · have hnf : ¬ (pboToWPMaxSAT P).Feasible := by
      rintro ⟨σ, hσ⟩; exact hf ⟨σ, (pboToWPMaxSAT_satisfiesHard_iff P σ).1 hσ⟩
    rw [WPMaxSAT.optCost_eq_zero_of_not_feasible hnf, PBO.optVal_eq_zero_of_not_feasible hf]

/-- General `PBO → WPMaxSAT` translation parameterized by any auxiliary-variable CNF encoder
`enc : List PBConstr → CNF ℕ` (`main.tex` §2.3, L287-302). -/
@[expose]
def pboToWPMaxSATWith (enc : List PBConstr → CNF ℕ) (P : PBO) : WPMaxSAT where
  hard := enc P.constraints
  soft := P.objective.map fun t => ([(t.1, false)], t.2)

/-- **General PBO-to-WPMaxSAT optimality preservation (`main.tex` §2.3, L287-302):**
For any CNF encoding `enc` of `P.constraints` that preserves satisfiability up to auxiliary
variables outside `P.objective`, the translated Weighted Partial MaxSAT instance has the exact
same feasibility and optimal cost as `P`. -/
theorem pboToWPMaxSATWith_optCost_eq {P : PBO} {enc : List PBConstr → CNF ℕ}
    (hsound : ∀ τ, (enc P.constraints).eval τ = true → P.Satisfies τ)
    (hcomp : ∀ σ, P.Satisfies σ →
      ∃ τ, (enc P.constraints).eval τ = true ∧
        ∀ v ∈ P.objective.map Prod.fst, τ v = σ v) :
    ((pboToWPMaxSATWith enc P).Feasible ↔ P.Feasible) ∧
      (P.Feasible → (pboToWPMaxSATWith enc P).optCost = P.optVal) := by
  have hcost : ∀ σ, (pboToWPMaxSATWith enc P).unsatCost σ = P.objVal σ :=
    pboToWPMaxSAT_unsatCost_eq P
  have hfeas : (pboToWPMaxSATWith enc P).Feasible ↔ P.Feasible := by
    constructor
    · rintro ⟨τ, hτ⟩; exact ⟨τ, hsound τ hτ⟩
    · rintro ⟨σ, hσ⟩
      obtain ⟨τ, hτ, _⟩ := hcomp σ hσ
      exact ⟨τ, hτ⟩
  refine ⟨hfeas, fun hf => ?_⟩
  obtain ⟨σ, hσopt, hσeq⟩ := PBO.exists_isOptimal_of_feasible hf
  obtain ⟨τ, hτopt, hτeq⟩ := WPMaxSAT.exists_isOptimal_of_feasible (hfeas.2 hf)
  obtain ⟨σ', hσ'sat, hσ'eq⟩ := hcomp σ hσopt.1
  have hle1 : (pboToWPMaxSATWith enc P).optCost ≤ P.optVal := by
    rw [← hσeq, ← PBO.objVal_congr hσ'eq, ← hcost σ']
    exact WPMaxSAT.optCost_le_unsatCost hσ'sat
  have hle2 : P.optVal ≤ (pboToWPMaxSATWith enc P).optCost := by
    rw [← hτeq, hcost τ]
    exact PBO.optVal_le_objVal (hsound τ hτopt.1)
  omega

/-! ### Clause Replication Reduction (`main.tex` §3, L404-416) -/

/-- Naive reduction from Weighted Partial MaxSAT to unweighted Partial MaxSAT by creating `c_j`
replicas of each soft clause `(ω_j, c_j)` (`main.tex` §3, L404-408). -/
@[expose]
def WPMaxSAT.replicateSoft (φ : WPMaxSAT) : WPMaxSAT :=
  WPMaxSAT.ofPartialMaxSAT φ.hard (φ.soft.flatMap fun p => List.replicate p.2 p.1)

/-- Pointwise unsatisfied cost of `φ.replicateSoft` equals `φ.unsatCost` (`main.tex` §3, L404). -/
theorem WPMaxSAT.replicateSoft_unsatCost_eq (φ : WPMaxSAT) (σ : ℕ → Bool) :
    φ.replicateSoft.unsatCost σ = φ.unsatCost σ := by
  rw [replicateSoft, unsatCost_ofPartialMaxSAT]
  simp only [CNF.countUnsat, unsatCost_eq_sum]
  induction φ.soft with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
    congr 1
    rw [List.countP_replicate]
    cases p.1.eval σ <;> simp

/-- Exact optimal-cost and optimal-assignment equivalence of weighted MaxSAT and clause
replication (`main.tex` §3, L404-408). -/
theorem WPMaxSAT.replicateSoft_correct (φ : WPMaxSAT) :
    φ.replicateSoft.optCost = φ.optCost ∧
      ∀ σ, φ.replicateSoft.IsOptimal σ ↔ φ.IsOptimal σ := by
  have hhard : ∀ σ, φ.replicateSoft.SatisfiesHard σ ↔ φ.SatisfiesHard σ := fun _ => Iff.rfl
  have hopt : ∀ σ, φ.replicateSoft.IsOptimal σ ↔ φ.IsOptimal σ := fun σ => by
    simp only [WPMaxSAT.isOptimal_iff, hhard, replicateSoft_unsatCost_eq]
  refine ⟨?_, hopt⟩
  by_cases hf : φ.Feasible
  · obtain ⟨σ, hσopt, hσeq⟩ := WPMaxSAT.exists_isOptimal_of_feasible hf
    rw [WPMaxSAT.optCost_eq_of_isOptimal ((hopt σ).2 hσopt), replicateSoft_unsatCost_eq, hσeq]
  · have hnf : ¬ φ.replicateSoft.Feasible := hf
    rw [WPMaxSAT.optCost_eq_zero_of_not_feasible hnf, WPMaxSAT.optCost_eq_zero_of_not_feasible hf]

/-! ### Linear-Search Upper-Bound Refinement for PBO (`main.tex` §2.2, L219-225; §4.2, L655-661) -/

/-- Augmenting a PBO instance with the strict upper-bound constraint `∑ c_j x_j ≤ u - 1`
using `VeriPB.Objective.improving` (`main.tex` §2.2, L221-225). -/
@[expose]
def PBO.withUpperBound (P : PBO) (u : ℕ) : List PBConstr :=
  P.toVeriPBObjective.improving (u : ℤ) :: P.constraints

/-- Satisfaction of `P.withUpperBound u` holds iff `σ` satisfies `P` and achieves strictly smaller
objective value `< u`. -/
theorem PBO.holds_withUpperBound_iff (P : PBO) (u : ℕ) (σ : ℕ → Bool) :
    (∀ c ∈ P.withUpperBound u, c.Holds σ) ↔ P.Satisfies σ ∧ P.objVal σ < u := by
  simp only [withUpperBound, List.mem_cons, forall_eq_or_imp, VeriPB.Objective.holds_improving,
    eval_toVeriPBObjective, Nat.cast_lt, PBO.satisfies_iff, and_comm]

/-- **Correctness of linear-search upper-bound PBO (`main.tex` §2.2, L221-225):**
If `σ` is a feasible solution of `P` and no assignment satisfies `P.withUpperBound (P.objVal σ)`,
then `σ` is optimal for `P` and `P.optVal = P.objVal σ`. -/
theorem PBO.isOptimal_of_unsat_withUpperBound {P : PBO} {σ : ℕ → Bool}
    (hσ : P.Satisfies σ)
    (hunsat : ∀ τ, ¬ ∀ c ∈ P.withUpperBound (P.objVal σ), c.Holds τ) :
    P.IsOptimal σ ∧ P.optVal = P.objVal σ := by
  have hopt : P.IsOptimal σ := by
    refine ⟨hσ, fun τ hτ => ?_⟩
    by_contra hlt
    have hlt' : P.objVal τ < P.objVal σ := Nat.lt_of_not_ge hlt
    exact hunsat τ ((P.holds_withUpperBound_iff (P.objVal σ) τ).2 ⟨hτ, hlt'⟩)
  exact ⟨hopt, optVal_eq_of_isOptimal hopt⟩

end Papers.arxiv_0903_0843
