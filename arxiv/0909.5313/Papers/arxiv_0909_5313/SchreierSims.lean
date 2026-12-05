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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_0909_5313.SchreierSimsCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Schreier–Sims Algorithms

This module establishes the polynomial-time computability of the Sims-table algorithms from
`SchreierSimsCore.lean` and proves Theorem `schreier-sims` (`Arvind.tex:329-341`) of V. Arvind and
S. Srinivasan, *"The Remote Point Problem, Small Bias Spaces, and Expanding Generator Sets"*
(`arXiv:0909.5313`).

## Main definitions
* `PermStabInput`, `encPermStabInput`: encoding of `(m, (gens, delta))` for pointwise stabilizers.
* `PermGroupInput`, `encPermGroupInput`: encoding of `(m, gens)` for subgroup order.

## Main results
* `schreier_sims`: Theorem `schreier-sims` (`Arvind.tex:329-341`) — deterministic polynomial-time
  algorithms for (1) computing generators of a pointwise stabilizer `G_{Δ}`, (2) computing `|G|`
  in binary, and (3) testing membership `σ ∈ G`.
-/

public section

namespace Papers.arxiv_0909_5313

open Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Canonical Input Encodings -/

section Encodings

/-- Input type `(m, (gens, delta))` for pointwise-stabilizer computation on `Fin m`. -/
abbrev PermStabInput : Type := ℕ × (List (List ℕ) × List ℕ)

/-- Canonical bitstring encoding of `(m, (gens, delta))` with unary coordinates. -/
noncomputable abbrev encPermStabInput : PermStabInput ↪ List Bool :=
  encPair encUnary (encPair (encList (encList encUnary)) (encList encUnary))

/-- Input type `(m, gens)` for permutation-group order computation on `Fin m`. -/
abbrev PermGroupInput : Type := ℕ × List (List ℕ)

/-- Canonical bitstring encoding of `(m, gens)` with unary coordinates. -/
noncomputable abbrev encPermGroupInput : PermGroupInput ↪ List Bool :=
  encPair encUnary (encList (encList encUnary))

end Encodings

/-! ### Polynomial-Time Combinators for List-Encoded Permutations and Sims Tables -/

section PolyTimeSims

private abbrev encPerm : List ℕ ↪ List Bool := encList encUnary

private abbrev encSimsTable : List (Option (List ℕ)) ↪ List Bool :=
  encList (encOption encPerm)

private theorem length_encUnary_eq (n : ℕ) : (encUnary n).length = n := by
  change (List.replicate n true).length = n
  exact List.length_replicate

private theorem length_encPerm_le_of_isPermList {m : ℕ} {l : List ℕ} (hl : IsPermList m l) :
    (encPerm l).length ≤ m * (2 * m + 1) := by
  rw [encPerm, length_encList]
  have hsum : ∀ xs : List ℕ, (∀ a ∈ xs, a ≤ m) →
      (xs.map fun a ↦ 2 * (encUnary a).length + 1).sum ≤ xs.length * (2 * m + 1) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hle
      have ha : a ≤ m := hle a List.mem_cons_self
      have htl := ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
      rw [List.map_cons, List.sum_cons, List.length_cons, length_encUnary_eq,
        Nat.add_mul tl.length 1, Nat.one_mul, Nat.add_comm (tl.length * (2 * m + 1))]
      exact Nat.add_le_add (by omega) htl
  have hle : ∀ a ∈ l, a ≤ m := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi' : i < m := isPermList_length hl ▸ hi
    have hlt := isPermList_getD_lt hl hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hlt
    omega
  simpa [isPermList_length hl] using hsum l hle

/-- Decidable check for `IsPermList m l`. -/
private def isPermListBool (m : ℕ) (l : List ℕ) : Bool :=
  (l.length == m) &&
  (List.range m).all fun i ↦
    decide (l.getD i 0 < m) &&
    (List.range m).all fun j ↦ !(l.getD i 0 == l.getD j 0) || (i == j)

private theorem isPermListBool_eq_true {m : ℕ} {l : List ℕ} :
    isPermListBool m l = true ↔ IsPermList m l := by
  rw [isPermList_iff]
  simp only [isPermListBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i hi ↦ (hall i hi).1, fun i hi j hj hij ↦ ?_⟩
    rcases (hall i hi).2 j hj with hne | hEq
    · exact absurd hij hne
    · exact hEq
  · rintro ⟨hlen, hlt, hinj⟩
    refine ⟨hlen, fun i hi ↦ ⟨hlt i hi, fun j hj ↦ ?_⟩⟩
    by_cases h : l.getD i 0 = l.getD j 0
    · exact Or.inr (hinj i hi j hj h)
    · exact Or.inl h

/-- Sanitize a candidate list to a valid permutation list of `Fin m` (`permId m` if invalid). -/
private def sanitizePerm (m : ℕ) (l : List ℕ) : List ℕ :=
  if isPermListBool m l then l else permId m

private theorem isPermList_sanitizePerm (m : ℕ) (l : List ℕ) :
    IsPermList m (sanitizePerm m l) := by
  unfold sanitizePerm
  split_ifs with h
  · exact isPermListBool_eq_true.mp h
  · exact isPermList_permId m

private theorem sanitizePerm_of_isPermList {m : ℕ} {l : List ℕ} (hl : IsPermList m l) :
    sanitizePerm m l = l := by
  unfold sanitizePerm
  simp [isPermListBool_eq_true.mpr hl]

private theorem pt_permId : ComputableInPolyTime permId encUnary encPerm :=
  ComputableInPolyTime.range

private theorem pt_permMulList :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ permMulList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encPerm) encPerm) encPerm := by
  let encIn := encPair (encPair encUnary encPerm) encPerm
  have h1 := fst (encPair encUnary encPerm) encPerm
  have hm := (fst encUnary encPerm).comp h1
  have hσ := (snd encUnary encPerm).comp h1
  have hτ := snd (encPair encUnary encPerm) encPerm
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ q.1.1.2.getD (q.1.2.getD q.2 0) 0)
      (encPair encIn encUnary) encUnary := by
    have hq1 := fst encIn encUnary
    have hi := snd encIn encUnary
    have hτi := listGetDWithInput (hτ.comp hq1) hi 0
    exact listGetDWithInput (hσ.comp hq1) hτi 0
  exact mapWith hbody id' (unary_range' hm)

private theorem pt_permInvList :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ permInvList p.1 p.2)
      (encPair encUnary encPerm) encPerm := by
  let encIn := encPair encUnary encPerm
  have hm := fst encUnary encPerm
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦
        ((List.range q.1.1).find? fun x ↦ q.1.2.getD x 0 == q.2).getD 0)
      (encPair encIn encUnary) encUnary := by
    have hq1 := fst encIn encUnary
    have hy := snd encIn encUnary
    have hqm := hm.comp hq1
    have htest : ComputableInPolyTime
        (fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦ r.1.1.2.getD r.2 0 == r.1.2)
        (encPair (encPair encIn encUnary) encUnary) encBool := by
      have hr1 := fst (encPair encIn encUnary) encUnary
      have hx := snd (encPair encIn encUnary) encUnary
      have hσ := (snd encUnary encPerm).comp (hq1.comp hr1)
      have hry := hy.comp hr1
      exact unary_beq (listGetDWithInput hσ hx 0) hry
    have hfind := findWithInput (test := fun q x ↦ q.1.2.getD x 0 == q.2)
      (unary_range' hqm) htest
    exact optionGetDWithInput hfind (const 0)
  exact mapWith hbody id' (unary_range' hm)

private theorem pt_permConjList :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ permConjList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encPerm) encPerm) encPerm := by
  have h1 := fst (encPair encUnary encPerm) encPerm
  have hm := (fst encUnary encPerm).comp h1
  have hmul1 := pt_permMulList
  have hinv := pt_permInvList.comp h1
  exact pt_permMulList.comp ((hm.prod hmul1).prod hinv)

private theorem pt_ordList :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ ordList p.1 p.2)
      (encPair encUnary encPerm) encPerm := by
  let encIn := encPair encUnary encPerm
  have hm := fst encUnary encPerm
  have hdelta := snd encUnary encPerm
  have hmem : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2.any fun d ↦ d == q.2)
      (encPair encIn encUnary) encBool := by
    have htest : ComputableInPolyTime
        (fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦ r.2 == r.1.2)
        (encPair (encPair encIn encUnary) encUnary) encBool :=
      unary_beq (snd _ _) ((snd encIn encUnary).comp (fst _ _))
    exact anyWithInput (test := fun q d ↦ d == q.2) (hdelta.comp (fst encIn encUnary)) htest
  have hnotmem : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ !(q.1.2.any fun d ↦ d == q.2))
      (encPair encIn encUnary) encBool :=
    bool_not.comp hmem
  have hf1 := filterWithInput (test := fun p x ↦ p.2.any fun d ↦ d == x)
    (unary_range' hm) hmem
  have hf2 := filterWithInput (test := fun p x ↦ !(p.2.any fun d ↦ d == x))
    (unary_range' hm) hnotmem
  exact listAppend' hf1 hf2

private theorem pt_isPermListBool :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ isPermListBool p.1 p.2)
      (encPair encUnary encPerm) encBool := by
  let encIn := encPair encUnary encPerm
  have hm := fst encUnary encPerm
  have hl := snd encUnary encPerm
  have hlen := unary_beq ((length_list encUnary).comp hl) hm
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦
        decide (q.1.2.getD q.2 0 < q.1.1) &&
          (List.range q.1.1).all fun j ↦ !(q.1.2.getD q.2 0 == q.1.2.getD j 0) || (q.2 == j))
      (encPair encIn encUnary) encBool := by
    have hq1 := fst encIn encUnary
    have hi := snd encIn encUnary
    have hqm := hm.comp hq1
    have hql := hl.comp hq1
    have hli := listGetDWithInput hql hi 0
    have hlt := unary_lt' hli hqm
    have htestJ : ComputableInPolyTime
        (fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦
          !(r.1.1.2.getD r.1.2 0 == r.1.1.2.getD r.2 0) || (r.1.2 == r.2))
        (encPair (encPair encIn encUnary) encUnary) encBool := by
      have hr1 := fst (encPair encIn encUnary) encUnary
      have hj := snd (encPair encIn encUnary) encUnary
      have hri := hi.comp hr1
      have hrl := hql.comp hr1
      have hneq := bool_not.comp
        (unary_beq (listGetDWithInput hrl hri 0) (listGetDWithInput hrl hj 0))
      have heq := unary_beq hri hj
      exact bool_or.comp (hneq.prod heq)
    have hallJ := allWithInput
      (test := fun q j ↦ !(q.1.2.getD q.2 0 == q.1.2.getD j 0) || (q.2 == j))
      (unary_range' hqm) htestJ
    exact bool_and.comp (hlt.prod hallJ)
  have hallI := allWithInput
    (test := fun p i ↦ decide (p.2.getD i 0 < p.1) &&
      (List.range p.1).all fun j ↦ !(p.2.getD i 0 == p.2.getD j 0) || (i == j))
    (unary_range' hm) hinner
  exact bool_and.comp (hlen.prod hallI)

private theorem pt_sanitizePerm :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ sanitizePerm p.1 p.2)
      (encPair encUnary encPerm) encPerm :=
  ite' pt_isPermListBool (snd encUnary encPerm) (pt_permId.comp (fst encUnary encPerm))

private theorem pt_initSimsTable :
    ComputableInPolyTime initSimsTable encUnary encSimsTable := by
  have hrow : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ (List.range q.1).map fun j ↦ if q.2 = j then some (permId q.1) else none)
      (encPair encUnary encUnary) encSimsTable := by
    have hm := fst encUnary encUnary
    have hcell : ComputableInPolyTime
        (fun r : (ℕ × ℕ) × ℕ ↦ if r.1.2 = r.2 then some (permId r.1.1) else none)
        (encPair (encPair encUnary encUnary) encUnary) (encOption encPerm) := by
      have hr1 := fst (encPair encUnary encUnary) encUnary
      have hj := snd (encPair encUnary encUnary) encUnary
      have hrm := (fst encUnary encUnary).comp hr1
      have hri := (snd encUnary encUnary).comp hr1
      have hcond := unary_beq hri hj
      have hsome := (optionSome encPerm).comp (pt_permId.comp hrm)
      have hite := ite' hcond hsome (const (encOut := encOption encPerm) (none : Option (List ℕ)))
      have heq : (fun r : (ℕ × ℕ) × ℕ ↦
            if (r.1.2 == r.2) = true then some (permId r.1.1) else none) =
          (fun r : (ℕ × ℕ) × ℕ ↦ if r.1.2 = r.2 then some (permId r.1.1) else none) := by
        funext r
        simp only [beq_iff_eq]
      exact heq ▸ hite
    exact mapWith hcell id' (unary_range' hm)
  exact flatMapWith hrow id' ComputableInPolyTime.range

private abbrev encSiftAcc : (List ℕ × Option (ℕ × ℕ)) ↪ List Bool :=
  encPair encPerm (encOption (encPair encUnary encUnary))

private theorem pt_siftStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (Option (List ℕ))) × (List ℕ × Option (ℕ × ℕ))) × ℕ ↦
        siftStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encSimsTable) encSiftAcc) encUnary) encSiftAcc := by
  let encP := encPair encUnary encSimsTable
  let encIn := encPair (encPair encP encSiftAcc) encUnary
  have hp1 := fst (encPair encP encSiftAcc) encUnary
  have hi := snd (encPair encP encSiftAcc) encUnary
  have hpar := (fst encP encSiftAcc).comp hp1
  have hacc := (snd encP encSiftAcc).comp hp1
  have hm := (fst encUnary encSimsTable).comp hpar
  have hT := (snd encUnary encSimsTable).comp hpar
  have hcur := (fst encPerm _).comp hacc
  have hslot := (snd encPerm _).comp hacc
  have hj := listGetDWithInput hcur hi 0
  have hidx := unary_add' (unary_mul' hi hm) hj
  have hent := listGetDWithInput hT hidx (none : Option (List ℕ))
  have hnoneCase : ComputableInPolyTime
      (fun p : ((ℕ × List (Option (List ℕ))) × (List ℕ × Option (ℕ × ℕ))) × ℕ ↦
        let j := p.1.2.1.getD p.2 0
        (p.1.1.2.getD (p.2 * p.1.1.1 + j) none).elim
          (p.1.2.1, some (p.2, j))
          (fun u ↦ (permMulList p.1.1.1 (permInvList p.1.1.1 u) p.1.2.1, none)))
      encIn encSiftAcc := by
    have hfb := hcur.prod ((optionSome (encPair encUnary encUnary)).comp (hi.prod hj))
    have hbody : ComputableInPolyTime
        (fun q : (((ℕ × List (Option (List ℕ))) × (List ℕ × Option (ℕ × ℕ))) × ℕ) × List ℕ ↦
          (permMulList q.1.1.1.1 (permInvList q.1.1.1.1 q.2) q.1.1.2.1, none))
        (encPair encIn encPerm) encSiftAcc := by
      have hq1 := fst encIn encPerm
      have hu := snd encIn encPerm
      have hqm := hm.comp hq1
      have hqcur := hcur.comp hq1
      have hinv := pt_permInvList.comp (hqm.prod hu)
      have hmul := pt_permMulList.comp ((hqm.prod hinv).prod hqcur)
      exact hmul.prod (const (none : Option (ℕ × ℕ)))
    exact optionElimWithInput hent hfb hbody
  have hsomeCase : ComputableInPolyTime
      (fun q : (((ℕ × List (Option (List ℕ))) × (List ℕ × Option (ℕ × ℕ))) × ℕ) × (ℕ × ℕ) ↦
        q.1.1.2)
      (encPair encIn (encPair encUnary encUnary)) encSiftAcc :=
    hacc.comp (fst encIn _)
  exact optionElimWithInput hslot hnoneCase hsomeCase

/-- `siftWithSlot` is polynomial-time on sanitized permutation lists and tables whose entries are
bounded by `m`. -/
private def sanitizeTable (m : ℕ) (T : List (Option (List ℕ))) : List (Option (List ℕ)) :=
  (T.take (m * m)).map fun o ↦ o.elim none fun u ↦ some (sanitizePerm m u)

private theorem sanitizeTable_of_valid {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) :
    sanitizeTable m T = T := by
  unfold sanitizeTable
  rw [List.take_of_length_le (isValidSimsTable_length hT).le]
  apply List.ext_getElem (by simp)
  intro idx h1 h2
  rw [List.getElem_map]
  cases hu : T[idx] with
  | none => rfl
  | some u =>
    have hmem : some u ∈ T := hu ▸ List.getElem_mem h2
    have hup := (isValidSimsTable_mem hT hmem).1
    simp [sanitizePerm_of_isPermList hup]

private theorem pt_sanitizeTable :
    ComputableInPolyTime (fun p : ℕ × List (Option (List ℕ)) ↦ sanitizeTable p.1 p.2)
      (encPair encUnary encSimsTable) encSimsTable := by
  have hm := fst encUnary encSimsTable
  have hT := snd encUnary encSimsTable
  have htake := listTakeWithInput hT (unary_mul' hm hm)
  have hmap : ComputableInPolyTime
      (fun q : ℕ × Option (List ℕ) ↦ q.2.elim none fun u ↦ some (sanitizePerm q.1 u))
      (encPair encUnary (encOption encPerm)) (encOption encPerm) := by
    have hfb := const (encIn := encPair encUnary (encOption encPerm))
      (encOut := encOption encPerm) (none : Option (List ℕ))
    have hbody : ComputableInPolyTime
        (fun r : (ℕ × Option (List ℕ)) × List ℕ ↦ some (sanitizePerm r.1.1 r.2))
        (encPair (encPair encUnary (encOption encPerm)) encPerm) (encOption encPerm) :=
      (optionSome encPerm).comp
        (pt_sanitizePerm.comp (((fst encUnary _).comp (fst _ _)).prod (snd _ _)))
    exact optionElimWithInput (snd encUnary (encOption encPerm)) hfb hbody
  exact mapWith hmap hm htake

/-- Safe sifting: sanitizes `T` and `σ` so all intermediate states satisfy `IsPermList m`. -/
private def safeSiftWithSlot (m : ℕ) (T : List (Option (List ℕ))) (σ : List ℕ) :
    List ℕ × Option (ℕ × ℕ) :=
  siftWithSlot m (sanitizeTable m T) (sanitizePerm m σ)

private theorem safeSiftWithSlot_eq {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T)
    {σ : List ℕ} (hσ : IsPermList m σ) :
    safeSiftWithSlot m T σ = siftWithSlot m T σ := by
  unfold safeSiftWithSlot
  rw [sanitizeTable_of_valid hT, sanitizePerm_of_isPermList hσ]

private theorem pt_safeSiftWithSlot :
    ComputableInPolyTime
      (fun p : (ℕ × List (Option (List ℕ))) × List ℕ ↦ safeSiftWithSlot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encSimsTable) encPerm) encSiftAcc := by
  let encIn := encPair (encPair encUnary encSimsTable) encPerm
  have hp1 := fst (encPair encUnary encSimsTable) encPerm
  have hm := (fst encUnary encSimsTable).comp hp1
  have hσ := snd (encPair encUnary encSimsTable) encPerm
  have hTsan := pt_sanitizeTable.comp hp1
  have hσsan := pt_sanitizePerm.comp (hm.prod hσ)
  let Inv : ((ℕ × List (Option (List ℕ))) × List ℕ) → List ℕ →
      (List ℕ × Option (ℕ × ℕ)) → Prop := fun p _ acc ↦
    IsPermList p.1.1 acc.1 ∧
    match acc.2 with
    | none => True
    | some (i, j) => i < p.1.1 ∧ j < p.1.1
  let B (p : (ℕ × List (Option (List ℕ))) × List ℕ) : ℕ :=
    let m := p.1.1
    2 * (m * (2 * m + 1)) + 1 + (1 + (2 * m + 1 + m))
  have hB_poly : PolyBounded (fun p : (ℕ × List (Option (List ℕ))) × List ℕ ↦
      (encIn p).length) B := by
    have h2m1 := unary_add' (unary_mul' (const 2) hm) (const 1)
    have hB_pt : ComputableInPolyTime B encIn encUnary :=
      unary_add' (unary_add' (unary_mul' (const 2) (unary_mul' hm h2m1)) (const 1))
        (unary_add' (const 1) (unary_add' h2m1 hm))
    exact hB_pt.polyBounded
  have hsanT_perm : ∀ (m : ℕ) (T : List (Option (List ℕ))) (idx : ℕ) (u : List ℕ),
      (sanitizeTable m T)[idx]? = some (some u) → IsPermList m u := by
    intro m T idx u hu
    unfold sanitizeTable at hu
    rw [List.getElem?_map] at hu
    cases hget : (T.take (m * m))[idx]? with
    | none => simp [hget] at hu
    | some o =>
      rw [hget] at hu
      cases o with
      | none => simp at hu
      | some v =>
        simp only [Option.map_some, Option.elim_some, Option.some.injEq] at hu
        rw [← hu]
        exact isPermList_sanitizePerm m v
  refine (foldlWith_spec (encA := encUnary)
    (step := fun (par : ℕ × List (Option (List ℕ))) acc i ↦ siftStep par.1 par.2 acc i)
    (hm.prod hTsan) (unary_range' hm)
    (hσsan.prod (const (encOut := encOption (encPair encUnary encUnary)) none))
    pt_siftStep Inv ?_ ?_ hB_poly ?_).1
  · intro p; exact ⟨isPermList_sanitizePerm p.1.1 p.2, trivial⟩
  · intro p consumed acc i hpref hinv
    obtain ⟨hcur, hslot⟩ := hinv
    have hi : i < p.1.1 := List.mem_range.mp (hpref.subset (by simp))
    rcases acc with ⟨cur, slot⟩
    dsimp only [Function.comp_apply] at hcur hslot ⊢
    cases slot with
    | some ij =>
      rw [siftStep_some]
      exact ⟨hcur, hslot⟩
    | none =>
      rw [siftStep_none]
      set j := cur.getD i 0
      have hj : j < p.1.1 := isPermList_getD_lt hcur hi
      cases hent : (sanitizeTable p.1.1 p.1.2).getD (i * p.1.1 + j) none with
      | none =>
        simp only [Option.elim_none]
        exact ⟨hcur, hi, hj⟩
      | some u =>
        simp only [Option.elim_some]
        have hu_mem : (sanitizeTable p.1.1 p.1.2)[i * p.1.1 + j]? = some (some u) := by
          rw [List.getD_eq_getElem?_getD (l := sanitizeTable p.1.1 p.1.2)] at hent
          cases hq : (sanitizeTable p.1.1 p.1.2)[i * p.1.1 + j]? with
          | none => simp [hq] at hent
          | some o => rw [hq] at hent; simpa using congrArg some hent
        have hup := hsanT_perm _ _ _ _ hu_mem
        exact ⟨isPermList_permMulList (isPermList_permInvList hup) hcur, trivial⟩
  · intro p _ acc _ hinv
    obtain ⟨hcur, hslot⟩ := hinv
    rw [length_encPair]
    have h1 := length_encPerm_le_of_isPermList hcur
    have h2 : (encOption (encPair encUnary encUnary) acc.2).length ≤
        1 + (2 * p.1.1 + 1 + p.1.1) := by
      cases hs : acc.2 with
      | none => simp [encOption_none]
      | some ij =>
        rcases ij with ⟨i, j⟩
        rw [hs] at hslot
        rw [encOption_some, List.length_cons, length_encPair, length_encUnary_eq,
          length_encUnary_eq]
        omega
    dsimp only [B]; omega

/-- Safe insertion using `safeSiftWithSlot`. -/
private def safeSiftInsert (m : ℕ) (T : List (Option (List ℕ))) (σ : List ℕ) :
    List (Option (List ℕ)) :=
  let T' := sanitizeTable m T
  let res := safeSiftWithSlot m T' σ
  res.2.elim T' fun p ↦ T'.set (p.1 * m + p.2) (some res.1)

private theorem safeSiftInsert_eq {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T)
    {σ : List ℕ} (hσ : IsPermList m σ) :
    safeSiftInsert m T σ = siftInsert m T σ := by
  rw [siftInsert_apply]
  dsimp only [safeSiftInsert]
  rw [sanitizeTable_of_valid hT, safeSiftWithSlot_eq hT hσ]

private theorem pt_safeSiftInsert :
    ComputableInPolyTime
      (fun p : (ℕ × List (Option (List ℕ))) × List ℕ ↦ safeSiftInsert p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encSimsTable) encPerm) encSimsTable := by
  let encIn := encPair (encPair encUnary encSimsTable) encPerm
  have hp1 := fst (encPair encUnary encSimsTable) encPerm
  have hm := (fst encUnary encSimsTable).comp hp1
  have hσ := snd (encPair encUnary encSimsTable) encPerm
  have hTsan := pt_sanitizeTable.comp hp1
  have hres := pt_safeSiftWithSlot.comp ((hm.prod hTsan).prod hσ)
  have hslot := (snd encPerm _).comp hres
  have hbody : ComputableInPolyTime
      (fun q : (((ℕ × List (Option (List ℕ))) × List ℕ) × (ℕ × ℕ)) ↦
        (sanitizeTable q.1.1.1 q.1.1.2).set (q.2.1 * q.1.1.1 + q.2.2)
          (some (safeSiftWithSlot q.1.1.1 (sanitizeTable q.1.1.1 q.1.1.2) q.1.2).1))
      (encPair encIn (encPair encUnary encUnary)) encSimsTable := by
    have hq1 := fst encIn (encPair encUnary encUnary)
    have hq2 := snd encIn (encPair encUnary encUnary)
    have hqm := hm.comp hq1
    have hidx := unary_add' (unary_mul' ((fst encUnary encUnary).comp hq2) hqm)
      ((snd encUnary encUnary).comp hq2)
    have hval := (optionSome encPerm).comp ((fst encPerm _).comp (hres.comp hq1))
    exact listSetWithInput (encOption encPerm) (hTsan.comp hq1) hidx hval
  exact optionElimWithInput hslot hTsan hbody

private theorem pt_tableElems :
    ComputableInPolyTime tableElems encSimsTable (encList encPerm) := by
  have hstep : ComputableInPolyTime
      (fun o : Option (List ℕ) ↦ o.elim [] fun l ↦ [l])
      (encOption encPerm) (encList encPerm) := by
    have hbody : ComputableInPolyTime
        (fun q : Option (List ℕ) × List ℕ ↦ [q.2])
        (encPair (encOption encPerm) encPerm) (encList encPerm) :=
      cons' (snd _ _) (const [])
    exact optionElimWithInput id' (const []) hbody
  exact flatMapWith (hstep.comp (snd encBool (encOption encPerm))) (const false) id'

/-- Safe `closeOnce` using `safeSiftInsert`. -/
private def safeCloseOnce (m : ℕ) (T : List (Option (List ℕ))) : List (Option (List ℕ)) :=
  let T' := sanitizeTable m T
  let es := tableElems T'
  (es.flatMap fun u ↦ es.map fun v ↦ permMulList m u v).foldl (safeSiftInsert m) T'

private theorem safeCloseOnce_eq {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) :
    safeCloseOnce m T = closeOnce m T := by
  rw [closeOnce_apply]
  dsimp only [safeCloseOnce]
  rw [sanitizeTable_of_valid hT]
  set L := (tableElems T).flatMap fun u ↦ (tableElems T).map fun v ↦ permMulList m u v
  have hL : ∀ w ∈ L, IsPermList m w ∧ permOfList m w ∈ G := by
    intro w hw
    rw [List.mem_flatMap] at hw
    obtain ⟨u, hu, hw⟩ := hw
    rw [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨hup, huG⟩ := tableElems_valid hT u hu
    obtain ⟨hvp, hvG⟩ := tableElems_valid hT v hv
    exact ⟨isPermList_permMulList hup hvp,
      by rw [permOfList_permMulList hup hvp]; exact G.mul_mem huG hvG⟩
  have hfold : ∀ (xs : List (List ℕ)), (∀ w ∈ xs, IsPermList m w ∧ permOfList m w ∈ G) →
      ∀ (S : List (Option (List ℕ))), IsValidSimsTable m G S →
        xs.foldl (safeSiftInsert m) S = xs.foldl (siftInsert m) S := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons w ws ih =>
      intro hxs S hS
      obtain ⟨hwp, hwG⟩ := hxs w List.mem_cons_self
      rw [List.foldl_cons, List.foldl_cons, safeSiftInsert_eq hS hwp]
      exact ih (fun z hz ↦ hxs z (List.mem_cons_of_mem w hz)) _
        (siftInsert_spec hS hwp hwG).1
  exact hfold L hL T hT

private theorem sanitizeTable_bounded (m : ℕ) (T : List (Option (List ℕ))) :
    (sanitizeTable m T).length ≤ m * m ∧
    ∀ o ∈ sanitizeTable m T, ∀ u, o = some u → IsPermList m u := by
  refine ⟨by simp [sanitizeTable], fun o ho u hu ↦ ?_⟩
  subst hu
  unfold sanitizeTable at ho
  rw [List.mem_map] at ho
  obtain ⟨o', _, heq⟩ := ho
  cases o' with
  | none => simp at heq
  | some v =>
    simp only [Option.elim_some, Option.some.injEq] at heq
    rw [← heq]; exact isPermList_sanitizePerm m v

private theorem safeSiftInsert_bounded (m : ℕ) (T : List (Option (List ℕ))) (σ : List ℕ) :
    (safeSiftInsert m T σ).length ≤ m * m ∧
    ∀ o ∈ safeSiftInsert m T σ, ∀ u, o = some u → IsPermList m u := by
  have hsan := sanitizeTable_bounded m T
  have hsift_perm : IsPermList m (safeSiftWithSlot m (sanitizeTable m T) σ).1 := by
    have hfold : ∀ l : List ℕ, ∀ acc : List ℕ × Option (ℕ × ℕ),
        IsPermList m acc.1 →
        IsPermList m (l.foldl (siftStep m (sanitizeTable m (sanitizeTable m T))) acc).1 := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons i tl ih =>
        intro acc h
        rw [List.foldl_cons]
        refine ih _ ?_
        rcases acc with ⟨cur, slot⟩
        dsimp only at h ⊢
        cases slot with
        | some _ => rw [siftStep_some]; exact h
        | none =>
          rw [siftStep_none]
          set pos := i * m + cur.getD i 0
          cases hent : (sanitizeTable m (sanitizeTable m T)).getD pos none with
          | none => exact h
          | some u =>
            have hmem : some u ∈ sanitizeTable m (sanitizeTable m T) := by
              rw [List.getD_eq_getElem?_getD] at hent
              cases hq : (sanitizeTable m (sanitizeTable m T))[pos]? with
              | none => simp [hq] at hent
              | some o =>
                rw [hq] at hent
                have ho : o = some u := by simpa using hent
                exact List.mem_of_getElem? (ho ▸ hq)
            have hup := (sanitizeTable_bounded m (sanitizeTable m T)).2 _ hmem u rfl
            exact isPermList_permMulList (isPermList_permInvList hup) h
    exact hfold (List.range m) (sanitizePerm m σ, none) (isPermList_sanitizePerm m σ)
  dsimp only [safeSiftInsert]
  cases hslot : (safeSiftWithSlot m (sanitizeTable m T) σ).2 with
  | none => simpa only [Option.elim_none] using hsan
  | some p =>
    simp only [Option.elim_some]
    refine ⟨by simpa using hsan.1, fun o ho u hu ↦ ?_⟩
    subst hu
    rcases List.mem_or_eq_of_mem_set ho with hmem | hEq
    · exact hsan.2 _ hmem u rfl
    · have hu_eq : u = (safeSiftWithSlot m (sanitizeTable m T) σ).1 :=
        Option.some.inj hEq
      rw [hu_eq]; exact hsift_perm

private theorem length_encSimsTable_of_bounded {m : ℕ} {T : List (Option (List ℕ))}
    (hlen : T.length ≤ m * m) (hperm : ∀ o ∈ T, ∀ u, o = some u → IsPermList m u) :
    (encSimsTable T).length ≤ m * m * (2 * (1 + m * (2 * m + 1)) + 1) := by
  rw [encSimsTable, length_encList]
  have hsum : ∀ xs : List (Option (List ℕ)),
      (∀ o ∈ xs, ∀ u, o = some u → IsPermList m u) →
      (xs.map fun o ↦ 2 * (encOption encPerm o).length + 1).sum ≤
        xs.length * (2 * (1 + m * (2 * m + 1)) + 1) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons o tl ih =>
      intro h
      have htl := ih fun x hx ↦ h x (List.mem_cons_of_mem o hx)
      have ho : (encOption encPerm o).length ≤ 1 + m * (2 * m + 1) := by
        cases o with
        | none => simp [encOption_none]
        | some u =>
          rw [encOption_some, List.length_cons]
          have := length_encPerm_le_of_isPermList (h _ List.mem_cons_self u rfl)
          omega
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul tl.length 1, Nat.one_mul,
        Nat.add_comm (tl.length * _)]
      exact Nat.add_le_add (by omega) htl
  exact (hsum T hperm).trans (Nat.mul_le_mul_right _ hlen)

private theorem pt_safeCloseOnce :
    ComputableInPolyTime (fun p : ℕ × List (Option (List ℕ)) ↦ safeCloseOnce p.1 p.2)
      (encPair encUnary encSimsTable) encSimsTable := by
  let encIn := encPair encUnary encSimsTable
  have hm := fst encUnary encSimsTable
  have hTsan := pt_sanitizeTable
  have hes := pt_tableElems.comp hTsan
  have hpairs : ComputableInPolyTime
      (fun p : ℕ × List (Option (List ℕ)) ↦
        let es := tableElems (sanitizeTable p.1 p.2)
        es.flatMap fun u ↦ es.map fun v ↦ permMulList p.1 u v)
      encIn (encList encPerm) := by
    have hinner : ComputableInPolyTime
        (fun q : (ℕ × List (List ℕ)) × List ℕ ↦
          q.1.2.map fun v ↦ permMulList q.1.1 q.2 v)
        (encPair (encPair encUnary (encList encPerm)) encPerm) (encList encPerm) := by
      have hq1 := fst (encPair encUnary (encList encPerm)) encPerm
      have hu := snd (encPair encUnary (encList encPerm)) encPerm
      have hqm := (fst encUnary (encList encPerm)).comp hq1
      have hqes := (snd encUnary (encList encPerm)).comp hq1
      exact mapWith pt_permMulList (hqm.prod hu) hqes
    exact flatMapWith hinner (hm.prod hes) hes
  let Inv : (ℕ × List (Option (List ℕ))) → List (List ℕ) → List (Option (List ℕ)) → Prop :=
    fun p _ T ↦ T.length ≤ p.1 * p.1 ∧ ∀ o ∈ T, ∀ u, o = some u → IsPermList p.1 u
  let B (p : ℕ × List (Option (List ℕ))) : ℕ :=
    p.1 * p.1 * (2 * (1 + p.1 * (2 * p.1 + 1)) + 1)
  have hB_poly : PolyBounded (fun p : ℕ × List (Option (List ℕ)) ↦ (encIn p).length) B := by
    have h2m1 := unary_add' (unary_mul' (const 2) hm) (const 1)
    have hB_pt : ComputableInPolyTime B encIn encUnary :=
      unary_mul' (unary_mul' hm hm)
        (unary_add' (unary_mul' (const 2) (unary_add' (const 1) (unary_mul' hm h2m1))) (const 1))
    exact hB_pt.polyBounded
  refine (foldlWith_spec hm hpairs hTsan pt_safeSiftInsert Inv ?_ ?_ hB_poly ?_).1
  · intro p; exact sanitizeTable_bounded p.1 p.2
  · intro p _ T σ _ _
    exact safeSiftInsert_bounded p.1 T σ
  · intro p _ T _ hinv
    exact length_encSimsTable_of_bounded hinv.1 hinv.2

/-- Safe `buildSimsTable`: unconditionally polynomial-time on all inputs, and equals
`buildSimsTable m gens` whenever every generator satisfies `IsPermList m`. -/
private def safeBuildSimsTable (m : ℕ) (gens : List (List ℕ)) : List (Option (List ℕ)) :=
  (safeCloseOnce m)^[m * m] (gens.foldl (safeSiftInsert m) (initSimsTable m))

private theorem safeBuildSimsTable_eq {m : ℕ} {gens : List (List ℕ)}
    (hgens : ∀ l ∈ gens, IsPermList m l) :
    safeBuildSimsTable m gens = buildSimsTable m gens := by
  set G := permSubgroupOfGens m gens
  have hfold : ∀ (L : List (List ℕ)), (∀ l ∈ L, IsPermList m l ∧ permOfList m l ∈ G) →
      ∀ (S : List (Option (List ℕ))), IsValidSimsTable m G S →
        L.foldl (safeSiftInsert m) S = L.foldl (siftInsert m) S ∧
        IsValidSimsTable m G (L.foldl (siftInsert m) S) := by
    intro L
    induction L with
    | nil => intro _ S hS; exact ⟨rfl, hS⟩
    | cons l tl ih =>
      intro hL S hS
      obtain ⟨hlp, hlG⟩ := hL l List.mem_cons_self
      rw [List.foldl_cons, List.foldl_cons, safeSiftInsert_eq hS hlp]
      exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem l hz)) _
        (siftInsert_spec hS hlp hlG).1
  have hgens' : ∀ l ∈ gens, IsPermList m l ∧ permOfList m l ∈ G := fun l hl ↦
    ⟨hgens l hl, by
      dsimp only [G]; rw [permSubgroupOfGens_eq]; exact Subgroup.subset_closure ⟨l, hl, rfl⟩⟩
  obtain ⟨hT₀_eq, hT₀_val⟩ := hfold gens hgens' (initSimsTable m)
    (isValidSimsTable_initSimsTable m G)
  have hiter : ∀ t, (safeCloseOnce m)^[t] (gens.foldl (siftInsert m) (initSimsTable m)) =
      (closeOnce m)^[t] (gens.foldl (siftInsert m) (initSimsTable m)) ∧
      IsValidSimsTable m G ((closeOnce m)^[t] (gens.foldl (siftInsert m) (initSimsTable m))) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, hT₀_val⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
        safeCloseOnce_eq ih.2]
      exact ⟨rfl, (closeOnce_spec ih.2).1⟩
  rw [buildSimsTable_apply]
  dsimp only [safeBuildSimsTable]
  rw [hT₀_eq]
  exact (hiter (m * m)).1

private theorem pt_safeBuildSimsTable :
    ComputableInPolyTime (fun p : PermGroupInput ↦ safeBuildSimsTable p.1 p.2)
      encPermGroupInput encSimsTable := by
  have hm := fst encUnary (encList encPerm)
  have hgens := snd encUnary (encList encPerm)
  let Inv : PermGroupInput → List (List ℕ) → List (Option (List ℕ)) → Prop :=
    fun p _ T ↦ T.length ≤ p.1 * p.1 ∧ ∀ o ∈ T, ∀ u, o = some u → IsPermList p.1 u
  let B (p : PermGroupInput) : ℕ := p.1 * p.1 * (2 * (1 + p.1 * (2 * p.1 + 1)) + 1)
  have hB_poly : PolyBounded (fun p : PermGroupInput ↦ (encPermGroupInput p).length) B := by
    have h2m1 := unary_add' (unary_mul' (const 2) hm) (const 1)
    have hB_pt : ComputableInPolyTime B encPermGroupInput encUnary :=
      unary_mul' (unary_mul' hm hm)
        (unary_add' (unary_mul' (const 2) (unary_add' (const 1) (unary_mul' hm h2m1))) (const 1))
    exact hB_pt.polyBounded
  have hinit_inv (p : PermGroupInput) :
      (initSimsTable p.1).length ≤ p.1 * p.1 ∧
      ∀ o ∈ initSimsTable p.1, ∀ u, o = some u → IsPermList p.1 u := by
    refine ⟨(length_initSimsTable p.1).le, fun o ho u hu ↦ ?_⟩
    subst hu
    exact (isValidSimsTable_mem (isValidSimsTable_initSimsTable p.1 ⊤) ho).1
  have hT₀ := (foldlWith_spec hm hgens (pt_initSimsTable.comp hm) pt_safeSiftInsert Inv
    hinit_inv (fun p _ T σ _ _ ↦ safeSiftInsert_bounded p.1 T σ) hB_poly
    (fun p _ T _ hinv ↦ length_encSimsTable_of_bounded hinv.1 hinv.2))
  let InvIter : PermGroupInput → ℕ → List (Option (List ℕ)) → Prop :=
    fun p _ T ↦ T.length ≤ p.1 * p.1 ∧ ∀ o ∈ T, ∀ u, o = some u → IsPermList p.1 u
  have hclose_inv : ∀ m T,
      (safeCloseOnce m T).length ≤ m * m ∧
      ∀ o ∈ safeCloseOnce m T, ∀ u, o = some u → IsPermList m u := by
    intro m T
    have hfold_b : ∀ (L : List (List ℕ)) (S : List (Option (List ℕ))),
        (S.length ≤ m * m ∧ ∀ o ∈ S, ∀ u, o = some u → IsPermList m u) →
        (L.foldl (safeSiftInsert m) S).length ≤ m * m ∧
        ∀ o ∈ L.foldl (safeSiftInsert m) S, ∀ u, o = some u → IsPermList m u := by
      intro L
      induction L with
      | nil => intro S hS; exact hS
      | cons σ tl ih =>
        intro S _
        rw [List.foldl_cons]
        exact ih _ (safeSiftInsert_bounded m S σ)
    unfold safeCloseOnce
    exact hfold_b _ _ (sanitizeTable_bounded m T)
  exact (iterateWith_spec hm (unary_mul' hm hm) hT₀.1 pt_safeCloseOnce InvIter
    hT₀.2 (fun p _ T _ _ ↦ hclose_inv p.1 T) hB_poly
    (fun p _ T _ hinv ↦ length_encSimsTable_of_bounded hinv.1 hinv.2)).1

private theorem pt_tableOrder :
    ComputableInPolyTime (fun p : ℕ × List (Option (List ℕ)) ↦ tableOrder p.1 p.2)
      (encPair encUnary encSimsTable) encNat := by
  let encIn := encPair encUnary encSimsTable
  have hm := fst encUnary encSimsTable
  have hrowBin : ComputableInPolyTime
      (fun q : (ℕ × List (Option (List ℕ))) × ℕ ↦
        ((List.range q.1.1).filter fun j ↦ (q.1.2.getD (q.2 * q.1.1 + j) none).isSome).length)
      (encPair encIn encUnary) encNat := by
    have hq1 := fst encIn encUnary
    have hi := snd encIn encUnary
    have hqm := hm.comp hq1
    have hqT := (snd encUnary encSimsTable).comp hq1
    have htest : ComputableInPolyTime
        (fun r : ((ℕ × List (Option (List ℕ))) × ℕ) × ℕ ↦
          (r.1.1.2.getD (r.1.2 * r.1.1.1 + r.2) none).isSome)
        (encPair (encPair encIn encUnary) encUnary) encBool := by
      have hr1 := fst (encPair encIn encUnary) encUnary
      have hj := snd (encPair encIn encUnary) encUnary
      have hidx := unary_add' (unary_mul' (hi.comp hr1) (hqm.comp hr1)) hj
      exact optionIsSome (listGetDWithInput (hqT.comp hr1) hidx (none : Option (List ℕ)))
    have hfilt := filterWithInput
      (test := fun q j ↦ (q.1.2.getD (q.2 * q.1.1 + j) none).isSome)
      (unary_range' hqm) htest
    exact unary_to_binary.comp ((length_list encUnary).comp hfilt)
  have hrows := mapWith hrowBin id' (unary_range' hm)
  let Inv : (ℕ × List (Option (List ℕ))) → List ℕ → ℕ → Prop :=
    fun p consumed acc ↦ acc ≤ (p.1 + 1) ^ consumed.length
  let B (p : ℕ × List (Option (List ℕ))) : ℕ := p.1 * (p.1 + 1) + 1
  have hB_poly : PolyBounded (fun p : ℕ × List (Option (List ℕ)) ↦ (encIn p).length) B := by
    have hB_pt : ComputableInPolyTime B encIn encUnary :=
      unary_add' (unary_mul' hm (unary_add' hm (const 1))) (const 1)
    exact hB_pt.polyBounded
  refine (foldl_spec hrows (const 1) binary_mul Inv (fun _ ↦ by dsimp only [Inv]; simp)
    ?_ hB_poly ?_).1
  · intro p consumed acc val hpref hacc
    have hval_mem : val ∈ (List.range p.1).map fun i ↦
        ((List.range p.1).filter fun j ↦ (p.2.getD (i * p.1 + j) none).isSome).length :=
      hpref.subset (by simp)
    rw [List.mem_map] at hval_mem
    obtain ⟨i, _, rfl⟩ := hval_mem
    have hval_le : ((List.range p.1).filter fun j ↦
        (p.2.getD (i * p.1 + j) none).isSome).length ≤ p.1 + 1 :=
      (List.length_filter_le _ _).trans (by rw [List.length_range]; omega)
    dsimp only [Inv] at hacc ⊢
    rw [List.length_append, List.length_singleton, pow_succ]
    exact Nat.mul_le_mul hacc hval_le
  · intro p consumed acc hpref hacc
    have hlen_le : consumed.length ≤ p.1 := by
      have := hpref.length_le
      simpa using this
    have hacc_le : acc ≤ (p.1 + 1) ^ p.1 :=
      hacc.trans (Nat.pow_le_pow_right (by omega) hlen_le)
    have hpow2 : (p.1 + 1) ^ p.1 < 2 ^ (p.1 * (p.1 + 1) + 1) := by
      have h1 : p.1 + 1 ≤ 2 ^ (p.1 + 1) := le_of_lt Nat.lt_two_pow_self
      calc (p.1 + 1) ^ p.1 ≤ (2 ^ (p.1 + 1)) ^ p.1 := Nat.pow_le_pow_left h1 p.1
        _ = 2 ^ ((p.1 + 1) * p.1) := (pow_mul 2 _ _).symm
        _ = 2 ^ (p.1 * (p.1 + 1)) := by ring_nf
        _ < 2 ^ (p.1 * (p.1 + 1) + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
    exact length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hacc_le hpow2)

private theorem pt_tableTailGens :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (Option (List ℕ)) ↦
        tableTailGens p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encSimsTable) (encList encPerm) := by
  have hp1 := fst (encPair encUnary encUnary) encSimsTable
  have hm := (fst encUnary encUnary).comp hp1
  have hk := (snd encUnary encUnary).comp hp1
  have hT := snd (encPair encUnary encUnary) encSimsTable
  exact pt_tableElems.comp (listDropWithInput hT (unary_mul' hk hm))

end PolyTimeSims

/-! ### Theorem `schreier-sims` (`Arvind.tex:329-341`) -/

section SchreierSimsTheorem

private theorem schreier_sims_stab :
    ∃ stabAlg : PermStabInput → List (List ℕ),
      ComputableInPolyTime stabAlg encPermStabInput (encList (encList encUnary)) ∧
      ∀ (m : ℕ) (gens : List (List ℕ)) (delta : List ℕ),
        (∀ l ∈ gens, IsPermList m l) →
        (∀ l ∈ stabAlg (m, (gens, delta)), IsPermList m l) ∧
        permSubgroupOfGens m (stabAlg (m, (gens, delta))) =
          pointwiseStabilizer (permSubgroupOfGens m gens) { i : Fin m | i.val ∈ delta } := by
  let stabAlg : PermStabInput → List (List ℕ) := fun inp ↦
    let m := inp.1
    let gens := inp.2.1
    let delta := inp.2.2
    let ord := ordList m delta
    let ordInv := permInvList m ord
    let k := ((List.range m).filter fun x ↦ delta.any fun d ↦ d == x).length
    let gens' := gens.map fun g ↦ permConjList m ordInv g
    let T := safeBuildSimsTable m gens'
    (tableTailGens m k T).map fun g ↦ permConjList m ord g
  refine ⟨stabAlg, ?_, ?_⟩
  · have hm := fst encUnary (encPair (encList encPerm) encPerm)
    have hp2 := snd encUnary (encPair (encList encPerm) encPerm)
    have hgens := (fst (encList encPerm) encPerm).comp hp2
    have hdelta := (snd (encList encPerm) encPerm).comp hp2
    have hord := pt_ordList.comp (hm.prod hdelta)
    have hordInv := pt_permInvList.comp (hm.prod hord)
    have hk : ComputableInPolyTime
        (fun inp : PermStabInput ↦
          ((List.range inp.1).filter fun x ↦ inp.2.2.any fun d ↦ d == x).length)
        encPermStabInput encUnary := by
      have htest : ComputableInPolyTime
          (fun q : PermStabInput × ℕ ↦ q.1.2.2.any fun d ↦ d == q.2)
          (encPair encPermStabInput encUnary) encBool := by
        have hmem : ComputableInPolyTime
            (fun r : (PermStabInput × ℕ) × ℕ ↦ r.2 == r.1.2)
            (encPair (encPair encPermStabInput encUnary) encUnary) encBool :=
          unary_beq (snd _ _) ((snd encPermStabInput encUnary).comp (fst _ _))
        exact anyWithInput (test := fun q d ↦ d == q.2)
          (hdelta.comp (fst encPermStabInput encUnary)) hmem
      exact (length_list encUnary).comp
        (filterWithInput (test := fun inp x ↦ inp.2.2.any fun d ↦ d == x) (unary_range' hm) htest)
    have hgens' := mapWith pt_permConjList (hm.prod hordInv) hgens
    have hT := pt_safeBuildSimsTable.comp (hm.prod hgens')
    have htail := pt_tableTailGens.comp ((hm.prod hk).prod hT)
    exact mapWith pt_permConjList (hm.prod hord) htail
  · intro m gens delta hgens
    set ord := ordList m delta
    set ordInv := permInvList m ord
    set k := ((List.range m).filter fun x ↦ delta.any fun d ↦ d == x).length
    set gens' := gens.map fun g ↦ permConjList m ordInv g
    have hord_p : IsPermList m ord := isPermList_ordList m delta
    have hordInv_p : IsPermList m ordInv := isPermList_permInvList hord_p
    have hgens'_p : ∀ l ∈ gens', IsPermList m l := by
      intro l hl
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
      exact isPermList_permConjList hordInv_p (hgens g hg)
    have hk_le : k ≤ m := (List.length_filter_le _ _).trans (by rw [List.length_range])
    have hT_eq : safeBuildSimsTable m gens' = buildSimsTable m gens' :=
      safeBuildSimsTable_eq hgens'_p
    obtain ⟨htail_p, htail_sub⟩ := permSubgroupOfGens_tableTailGens hgens'_p hk_le
    have hstab_eq : stabAlg (m, (gens, delta)) =
        (tableTailGens m k (buildSimsTable m gens')).map fun g ↦ permConjList m ord g := by
      simp only [stabAlg, ord, ordInv, k, gens', hT_eq]
    rw [hstab_eq]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
      exact isPermList_permConjList hord_p (htail_p g hg)
    · set π : Equiv.Perm (Fin m) := permOfList m ordInv
      have hπ_inv : permOfList m ord = π⁻¹ := by
        dsimp only [π, ordInv]
        rw [permOfList_permInvList hord_p, inv_inv]
      let conjHom : Equiv.Perm (Fin m) ≃* Equiv.Perm (Fin m) := MulAut.conj π
      have hG'_eq : permSubgroupOfGens m gens' =
          (permSubgroupOfGens m gens).map conjHom.toMonoidHom := by
        rw [permSubgroupOfGens_eq, permSubgroupOfGens_eq, MonoidHom.map_closure]
        congr 1
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_image, MulEquiv.coe_toMonoidHom, conjHom,
          MulAut.conj_apply]
        constructor
        · rintro ⟨l, hl, rfl⟩
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
          exact ⟨permOfList m g, ⟨g, hg, rfl⟩,
            (permOfList_permConjList hordInv_p (hgens g hg)).symm⟩
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          exact ⟨permConjList m ordInv g, List.mem_map.mpr ⟨g, hg, rfl⟩,
            permOfList_permConjList hordInv_p (hgens g hg)⟩
      have hRes_eq : permSubgroupOfGens m
            ((tableTailGens m k (buildSimsTable m gens')).map fun g ↦ permConjList m ord g) =
          (permSubgroupOfGens m (tableTailGens m k (buildSimsTable m gens'))).map
            conjHom.symm.toMonoidHom := by
        rw [permSubgroupOfGens_eq, permSubgroupOfGens_eq, MonoidHom.map_closure]
        congr 1
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_image, MulEquiv.coe_toMonoidHom, conjHom,
          MulAut.conj_symm_apply]
        constructor
        · rintro ⟨l, hl, rfl⟩
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
          refine ⟨permOfList m g, ⟨g, hg, rfl⟩, ?_⟩
          rw [permOfList_permConjList hord_p (htail_p g hg), hπ_inv, inv_inv]
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          refine ⟨permConjList m ord g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
          rw [permOfList_permConjList hord_p (htail_p g hg), hπ_inv, inv_inv]
      rw [hRes_eq, htail_sub, hG'_eq]
      ext σ
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, conjHom, MulAut.conj_symm_apply,
        MulAut.conj_apply, mem_pointwiseStabilizer_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨τ, ⟨⟨σ₀, hσ₀, rfl⟩, hfix⟩, hEq⟩
        have hσ_eq : σ = σ₀ := by rw [← hEq]; group
        subst hσ_eq
        refine ⟨hσ₀, fun i hi ↦ ?_⟩
        have hlt : (π i).val < k := (ordList_inv_lt_iff m delta i).mpr hi
        have hπ_fix := hfix (π i) hlt
        have : π (σ i) = π i := by simpa [Equiv.Perm.mul_apply] using hπ_fix
        exact π.injective this
      · rintro ⟨hσG, hfix⟩
        refine ⟨π * σ * π⁻¹, ⟨⟨σ, hσG, rfl⟩, fun j hj ↦ ?_⟩, by group⟩
        set i : Fin m := π⁻¹ j
        have hi : i.val ∈ delta := by
          rw [← ordList_inv_lt_iff m delta i]
          have hπi : permOfList m (permInvList m (ordList m delta)) i = j := by
            change π (π⁻¹ j) = j
            exact π.apply_symm_apply j
          rw [hπi]; exact hj
        have hσi : σ i = i := hfix i hi
        change π (σ (π⁻¹ j)) = j
        rw [show π⁻¹ j = i from rfl, hσi]
        exact π.apply_symm_apply j

private theorem schreier_sims_order :
    ∃ orderAlg : PermGroupInput → ℕ,
      ComputableInPolyTime orderAlg encPermGroupInput encNat ∧
      ∀ (m : ℕ) (gens : List (List ℕ)),
        (∀ l ∈ gens, IsPermList m l) →
        orderAlg (m, gens) = Nat.card (permSubgroupOfGens m gens) := by
  let orderAlg : PermGroupInput → ℕ :=
    (fun p : ℕ × List (Option (List ℕ)) ↦ tableOrder p.1 p.2) ∘
      (fun inp : PermGroupInput ↦ (inp.1, safeBuildSimsTable inp.1 inp.2))
  have hord_pt : ComputableInPolyTime orderAlg encPermGroupInput encNat :=
    pt_tableOrder.comp ((fst encUnary (encList encPerm)).prod pt_safeBuildSimsTable)
  refine ⟨orderAlg, hord_pt, ?_⟩
  intro m gens hgens
  change tableOrder m (safeBuildSimsTable m gens) = Nat.card (permSubgroupOfGens m gens)
  rw [safeBuildSimsTable_eq hgens]
  exact tableOrder_buildSimsTable hgens

private theorem schreier_sims_mem :
    ∃ memAlg : PermMembershipInput → Bool,
      ComputableInPolyTime memAlg encPermMembershipInput encBool ∧
      ∀ (m : ℕ) (gens : List (List ℕ)) (target : List ℕ),
        (∀ l ∈ gens, IsPermList m l) →
        IsPermList m target →
        (memAlg (m, (gens, target)) = true ↔
          permOfList m target ∈ permSubgroupOfGens m gens) := by
  let memAlg : PermMembershipInput → Bool := fun inp ↦
    !(safeSiftWithSlot inp.1 (safeBuildSimsTable inp.1 inp.2.1) inp.2.2).2.isSome
  refine ⟨memAlg, ?_, ?_⟩
  · have hm := fst encUnary (encPair (encList encPerm) encPerm)
    have hp2 := snd encUnary (encPair (encList encPerm) encPerm)
    have hgens := (fst (encList encPerm) encPerm).comp hp2
    have htar := (snd (encList encPerm) encPerm).comp hp2
    have hT := pt_safeBuildSimsTable.comp (hm.prod hgens)
    have hsift := pt_safeSiftWithSlot.comp ((hm.prod hT).prod htar)
    exact bool_not.comp (optionIsSome ((snd encPerm _).comp hsift))
  · intro m gens target hgens htarget
    dsimp only [memAlg]
    rw [safeBuildSimsTable_eq hgens,
      safeSiftWithSlot_eq (buildSimsTable_fixed_and_valid hgens).1 htarget]
    rw [← siftWithSlot_buildSimsTable_isNone hgens htarget]
    cases (siftWithSlot m (buildSimsTable m gens) target).2 <;> simp

/-- **Theorem `schreier-sims` (`Arvind.tex:329-341`)**:
For permutation groups `G ≤ Equiv.Perm (Fin m)` given by generating lists:
1. There is a deterministic polynomial-time algorithm computing a generating set for the pointwise
   stabilizer `G_{Δ}` given `(m, (gens, delta))`.
2. There is a deterministic polynomial-time algorithm computing `|G|` (in binary) given `(m, gens)`.
3. There is a deterministic polynomial-time algorithm deciding `σ ∈ G` given `(m, (gens, σ))`. -/
theorem schreier_sims :
    (∃ stabAlg : PermStabInput → List (List ℕ),
      ComputableInPolyTime stabAlg encPermStabInput (encList (encList encUnary)) ∧
      ∀ (m : ℕ) (gens : List (List ℕ)) (delta : List ℕ),
        (∀ l ∈ gens, IsPermList m l) →
        (∀ l ∈ stabAlg (m, (gens, delta)), IsPermList m l) ∧
        permSubgroupOfGens m (stabAlg (m, (gens, delta))) =
          pointwiseStabilizer (permSubgroupOfGens m gens) { i : Fin m | i.val ∈ delta }) ∧
    (∃ orderAlg : PermGroupInput → ℕ,
      ComputableInPolyTime orderAlg encPermGroupInput encNat ∧
      ∀ (m : ℕ) (gens : List (List ℕ)),
        (∀ l ∈ gens, IsPermList m l) →
        orderAlg (m, gens) = Nat.card (permSubgroupOfGens m gens)) ∧
    (∃ memAlg : PermMembershipInput → Bool,
      ComputableInPolyTime memAlg encPermMembershipInput encBool ∧
      ∀ (m : ℕ) (gens : List (List ℕ)) (target : List ℕ),
        (∀ l ∈ gens, IsPermList m l) →
        IsPermList m target →
        (memAlg (m, (gens, target)) = true ↔
          permOfList m target ∈ permSubgroupOfGens m gens)) :=
  ⟨schreier_sims_stab, schreier_sims_order, schreier_sims_mem⟩

end SchreierSimsTheorem

end Papers.arxiv_0909_5313
