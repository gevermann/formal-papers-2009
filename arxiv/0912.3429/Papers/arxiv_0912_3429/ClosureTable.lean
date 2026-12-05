module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Montanari, G. Puppis, P. Sala, G.
   Sciavicco, "Decidability of the interval temporal logic ABBar over the natural numbers",
   arXiv:0912.3429, https://arxiv.org/abs/0912.3429. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0912_3429.Compass
public import Papers.arxiv_0912_3429.Encoding
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial-Time Closure Table Compilation for `ABB` Formulas

This module compiles an `ABB` formula `φ : Formula ℕ` in polynomial time into a flat index table
`ClosureTable` representing `𝒞l(φ)`, `𝒞l⁺(φ)`, local disjunction constraints, and binary powers
`2 ^ 0, …, 2 ^ m` (`m = |posEClosure φ| ≤ 7 * |φ|`), together with an exact bijection between
`Atom φ` and valid `m`-bit integer codes `< 2 ^ m`.

## Main definitions

* `Papers.arxiv_0912_3429.ClosureTable`: polynomial-size table encoding `𝒞l(φ)` and `𝒞l⁺(φ)`.
* `Papers.arxiv_0912_3429.encClosureTable`: canonical binary encoding of `ClosureTable`.
* `Papers.arxiv_0912_3429.compileClosure`: polynomial-time compiler `Formula ℕ → ClosureTable`.
* `Papers.arxiv_0912_3429.ClosureTable.isAtomCode`: local consistency predicate on `m`-bit codes.
* `Papers.arxiv_0912_3429.encodeAtom`, `Papers.arxiv_0912_3429.decodeAtom`: exact bijection
  between `Atom φ` and valid atom codes.

## Main results

* `Papers.arxiv_0912_3429.computableInPolyTime_compileClosure`: `compileClosure` is computable
  in polynomial time under `encFormula` and `encClosureTable`.
* `Papers.arxiv_0912_3429.compileClosure_m_le`:
  `(compileClosure φ).m ≤ 7 * (encFormula φ).length`.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing.MultiTapeTM

/-! ### Polish subtree extraction and deduplication -/

/-- One arity-balance scan step for finding the length of the leading Polish subformula. -/
def subLenStep (st : ℕ × ℕ) (tok : ℕ × ℕ) : ℕ × ℕ :=
  if st.2 = 0 then st
  else (st.1 + 1, if tok.1 = 0 then st.2 - 1 else if tok.1 = 2 then st.2 + 1 else st.2)

/-- Length of the leading Polish subformula of a token list `l`. -/
def subLen (l : List (ℕ × ℕ)) : ℕ :=
  (l.foldl subLenStep (0, 1)).1

/-- Order-preserving first-occurrence deduplication on lists of token streams. -/
def dedupTokLists (l : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) :=
  ((List.range l.length).filter fun i =>
    !(l.take i).any fun x => decide (x = l.getD i [])).map fun i => l.getD i []

/-- All prefix-extracted subformula token streams of `ntoks`. -/
def rawSubToks (ntoks : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  (List.range ntoks.length).map fun i => (ntoks.drop i).take (subLen (ntoks.drop i))

/-- Deduplicated non-negated subformula token streams of `ntoks`. -/
def posToks (ntoks : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  dedupTokLists ((rawSubToks ntoks).filter fun t => !(decide ((t.headD (0, 0)).1 = 1)))

/-- Deduplicated closure token streams `𝒞l(φ)` from `ntoks`. -/
def clToks (ntoks : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  let pl := posToks ntoks
  pl ++ pl.map fun t => (1, 0) :: t

/-- Deduplicated positive extended closure token streams `posEClosure φ` from `ntoks`. -/
def peToks (ntoks : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  let pl := posToks ntoks
  let cl := clToks ntoks
  dedupTokLists
    (pl ++ cl.map (fun t => (3, 0) :: t) ++ cl.map (fun t => (4, 0) :: t) ++
      cl.map (fun t => (5, 0) :: t))

/-- Signed index in `[0, 2 * pe.length)`: positive formulas map to `[0, m)`, negated formulas
`(1, 0) :: u` map to `m + pe.idxOf u`. -/
def signedIdx (pe : List (List (ℕ × ℕ))) (t : List (ℕ × ℕ)) : ℕ :=
  if (t.headD (0, 0)).1 = 1 then pe.length + pe.idxOf (t.drop 1) else pe.idxOf t

/-- One step appending the next power of two. -/
def pow2Step (st : List ℕ × ℕ) (_ : ℕ) : List ℕ × ℕ :=
  (st.1 ++ [st.2], 2 * st.2)

/-- List `[2 ^ 0, 2 ^ 1, …, 2 ^ m]` of length `m + 1`. -/
def pow2List (m : ℕ) : List ℕ :=
  ((List.range (m + 1)).foldl pow2Step ([], 1)).1

/-! ### Flat closure table structure -/

/-- Flat polynomial-size table encoding `𝒞l(φ)` and `𝒞l⁺(φ)` for `NSPACE` execution. -/
@[ext]
structure ClosureTable where
  /-- Number `m = |posEClosure φ|` of positive extended-closure formulas. -/
  m : ℕ
  /-- Number `numCl = |closure φ|` of closure formulas. -/
  numCl : ℕ
  /-- Signed index of `φ.normNeg` in `[0, 2 * m)`. -/
  phiSigned : ℕ
  /-- Precomputed binary powers `[2 ^ 0, 2 ^ 1, …, 2 ^ m]` of length `m + 1`. -/
  pow2 : List ℕ
  /-- Left disjunct signed index for each `j < m` (`2 * m` sentinel if not a disjunction). -/
  orLeft : List ℕ
  /-- Right disjunct signed index for each `j < m` (`2 * m` sentinel if not a disjunction). -/
  orRight : List ℕ
  /-- Signed index in `[0, 2 * m)` of each closure formula `c < numCl`. -/
  obsSigned : List ℕ
  /-- Positive index in `[0, m)` of `⟨A⟩ ψ_c` for each `c < numCl`. -/
  reqA : List ℕ
  /-- Positive index in `[0, m)` of `⟨B⟩ ψ_c` for each `c < numCl`. -/
  reqB : List ℕ
  /-- Positive index in `[0, m)` of `⟨B̄⟩ ψ_c` for each `c < numCl`. -/
  reqBBar : List ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `ClosureTable`. -/
enc_structure encClosureTable : ClosureTable where
  m : encNat,
  numCl : encNat,
  phiSigned : encNat,
  pow2 : (encList encNat),
  orLeft : (encList encNat),
  orRight : (encList encNat),
  obsSigned : (encList encNat),
  reqA : (encList encNat),
  reqB : (encList encNat),
  reqBBar : (encList encNat)

/-- Compile a normalized Polish token stream into a `ClosureTable`. -/
def compileClosureToks (ntoks : List (ℕ × ℕ)) : ClosureTable :=
  let cl := clToks ntoks
  let pe := peToks ntoks
  let m := pe.length
  { m := m
    numCl := cl.length
    phiSigned := signedIdx pe ntoks
    pow2 := pow2List m
    orLeft := pe.map fun t =>
      if (t.headD (0, 0)).1 = 2 then
        let rest := t.drop 1
        signedIdx pe (rest.take (subLen rest))
      else 2 * m
    orRight := pe.map fun t =>
      if (t.headD (0, 0)).1 = 2 then
        let rest := t.drop 1
        signedIdx pe (rest.drop (subLen rest))
      else 2 * m
    obsSigned := cl.map fun t => signedIdx pe t
    reqA := cl.map fun t => pe.idxOf ((3, 0) :: t)
    reqB := cl.map fun t => pe.idxOf ((4, 0) :: t)
    reqBBar := cl.map fun t => pe.idxOf ((5, 0) :: t) }

/-- Compile an `ABB` formula `φ : Formula ℕ` into its flat `ClosureTable`. -/
def compileClosure (φ : Formula ℕ) : ClosureTable :=
  compileClosureToks (normPolish (toPolish φ))

/-! ### Bit-level evaluation on atom codes -/

namespace ClosureTable

/-- Bit `j` of integer code `code` via `T.pow2`. -/
@[expose] def bitAt (T : ClosureTable) (code j : ℕ) : Bool :=
  decide ((code / T.pow2.getD j 1) % 2 = 1)

theorem bitAt_eq_decide (T : ClosureTable) (code j : ℕ) :
    T.bitAt code j = decide ((code / T.pow2.getD j 1) % 2 = 1) := rfl

/-- Evaluate signed formula index `s < 2 * T.m` at integer code `code`. -/
@[expose] def evalSigned (T : ClosureTable) (code s : ℕ) : Bool :=
  if s < T.m then T.bitAt code s else !(T.bitAt code (s - T.m))

theorem evalSigned_eq_ite (T : ClosureTable) (code s : ℕ) :
    T.evalSigned code s = if s < T.m then T.bitAt code s else !(T.bitAt code (s - T.m)) := rfl

/-- Validity of `code < 2 ^ T.m` as a locally consistent `φ`-atom code. -/
@[expose] def isAtomCode (T : ClosureTable) (code : ℕ) : Prop :=
  code < 2 ^ T.m ∧
  ∀ j < T.m, T.orLeft.getD j 0 < 2 * T.m →
    T.bitAt code j =
      (T.evalSigned code (T.orLeft.getD j 0) || T.evalSigned code (T.orRight.getD j 0))

theorem isAtomCode_iff (T : ClosureTable) (code : ℕ) :
    T.isAtomCode code ↔
      code < 2 ^ T.m ∧
      ∀ j < T.m, T.orLeft.getD j 0 < 2 * T.m →
        T.bitAt code j =
          (T.evalSigned code (T.orLeft.getD j 0) || T.evalSigned code (T.orRight.getD j 0)) :=
  Iff.rfl

end ClosureTable

/-! ### Correctness of Polish subtree extraction -/

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private theorem testBit_eq_decide_div_mod (n j : ℕ) :
    n.testBit j = decide ((n / 2 ^ j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;> simp [h]

private theorem foldl_subLenStep_zero (l : List (ℕ × ℕ)) (c : ℕ) :
    l.foldl subLenStep (c, 0) = (c, 0) := by
  induction l with
  | nil => rfl
  | cons tok tl ih => simp [subLenStep, ih]

private theorem toPolish_diamond_tag (R : Rel) (ψ : Formula ℕ) :
    ∃ t, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ toPolish (.diamond R ψ) = (t, 0) :: toPolish ψ := by
  cases R
  · exact ⟨3, by decide, by decide, by decide, toPolish_diamondA ψ⟩
  · exact ⟨4, by decide, by decide, by decide, toPolish_diamondB ψ⟩
  · exact ⟨5, by decide, by decide, by decide, toPolish_diamondBBar ψ⟩

private theorem foldl_subLenStep_toPolish (ψ : Formula ℕ) :
    ∀ (rest : List (ℕ × ℕ)) (c k : ℕ),
      (toPolish ψ ++ rest).foldl subLenStep (c, k + 1) =
        rest.foldl subLenStep (c + ψ.size, k) := by
  induction ψ with
  | atom n => intro rest c k; rw [toPolish_atom]; simp [subLenStep]
  | neg ψ ih =>
    intro rest c k; rw [toPolish_neg]
    simp only [List.cons_append, List.foldl_cons, subLenStep, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, OfNat.one_ne_ofNat, Formula.size_neg]
    rw [ih rest (c + 1) k, Nat.add_assoc, Nat.add_comm 1 ψ.size]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro rest c k; rw [toPolish_or]
    simp only [List.cons_append, List.append_assoc, List.foldl_cons, subLenStep,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, OfNat.ofNat_ne_zero, Formula.size_or]
    rw [ih₁ (toPolish ψ₂ ++ rest) (c + 1) (k + 1), ih₂ rest (c + 1 + ψ₁.size) k]
    congr 2; omega
  | diamond R ψ ih =>
    intro rest c k
    obtain ⟨t, ht0, _, ht2, htok⟩ := toPolish_diamond_tag R ψ
    rw [htok]
    simp only [List.cons_append, List.foldl_cons, subLenStep, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, ht0, ht2, Formula.size_diamond]
    rw [ih rest (c + 1) k, Nat.add_assoc, Nat.add_comm 1 ψ.size]

private theorem subLen_toPolish_append (ψ : Formula ℕ) (rest : List (ℕ × ℕ)) :
    subLen (toPolish ψ ++ rest) = ψ.size := by
  unfold subLen
  rw [foldl_subLenStep_toPolish ψ rest 0 0, Nat.zero_add, foldl_subLenStep_zero]

private theorem take_subLen_toPolish_append (ψ : Formula ℕ) (rest : List (ℕ × ℕ)) :
    (toPolish ψ ++ rest).take (subLen (toPolish ψ ++ rest)) = toPolish ψ := by
  rw [subLen_toPolish_append, ← toPolish_length ψ, List.take_left]

private theorem mem_rawSubToks_iff_mem_subformulas (φ : Formula ℕ) :
    ∀ t : List (ℕ × ℕ), t ∈ rawSubToks (toPolish φ) ↔ ∃ ψ ∈ φ.subformulas, toPolish ψ = t := by
  have haux : ∀ (φ : Formula ℕ) (rest : List (ℕ × ℕ)) (i : ℕ),
      i < (toPolish φ).length →
      ∃ ψ ∈ φ.subformulas,
        ((toPolish φ ++ rest).drop i).take (subLen ((toPolish φ ++ rest).drop i)) = toPolish ψ := by
    intro φ
    induction φ with
    | atom n =>
      intro rest i hi
      rw [toPolish_atom] at hi
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      exact ⟨.atom n, Formula.self_mem_subformulas _, take_subLen_toPolish_append (.atom n) rest⟩
    | neg φ ih =>
      intro rest i hi
      cases i with
      | zero =>
        exact ⟨.neg φ, Formula.self_mem_subformulas _, take_subLen_toPolish_append (.neg φ) rest⟩
      | succ i =>
        rw [toPolish_neg] at hi
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        obtain ⟨ψ, hψ, heq⟩ := ih rest i hi
        refine ⟨ψ, (Formula.mem_subformulas_neg φ ψ).mpr (Or.inr hψ), ?_⟩
        rw [toPolish_neg]
        simpa using heq
    | or φ₁ φ₂ ih₁ ih₂ =>
      intro rest i hi
      cases i with
      | zero =>
        exact ⟨.or φ₁ φ₂, Formula.self_mem_subformulas _,
          take_subLen_toPolish_append (.or φ₁ φ₂) rest⟩
      | succ i =>
        rw [toPolish_or] at hi
        simp only [List.length_cons, List.length_append, Nat.add_lt_add_iff_right] at hi
        by_cases hlt : i < (toPolish φ₁).length
        · obtain ⟨ψ, hψ, heq⟩ := ih₁ (toPolish φ₂ ++ rest) i hlt
          refine ⟨ψ, (Formula.mem_subformulas_or φ₁ φ₂ ψ).mpr (Or.inr (Or.inl hψ)), ?_⟩
          rw [toPolish_or]
          simpa [List.append_assoc] using heq
        · have hlt₂ : i - (toPolish φ₁).length < (toPolish φ₂).length := by omega
          obtain ⟨ψ, hψ, heq⟩ := ih₂ rest (i - (toPolish φ₁).length) hlt₂
          refine ⟨ψ, (Formula.mem_subformulas_or φ₁ φ₂ ψ).mpr (Or.inr (Or.inr hψ)), ?_⟩
          have hdrop : ((toPolish (Formula.or φ₁ φ₂) ++ rest).drop (i + 1)) =
              (toPolish φ₂ ++ rest).drop (i - (toPolish φ₁).length) := by
            rw [toPolish_or]
            simp only [List.cons_append, List.drop_succ_cons, List.append_assoc]
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
          rw [hdrop]; exact heq
    | diamond R φ ih =>
      intro rest i hi
      cases i with
      | zero =>
        exact ⟨.diamond R φ, Formula.self_mem_subformulas _,
          take_subLen_toPolish_append (.diamond R φ) rest⟩
      | succ i =>
        obtain ⟨t, _, _, _, htok⟩ := toPolish_diamond_tag R φ
        rw [htok] at hi
        obtain ⟨ψ, hψ, heq⟩ := ih rest i (by simpa using hi)
        exact ⟨ψ, (Formula.mem_subformulas_diamond R φ ψ).mpr (Or.inr hψ),
          by rw [htok]; simpa using heq⟩
  have hrev : ∀ (φ : Formula ℕ) (rest : List (ℕ × ℕ)) (ψ : Formula ℕ),
      ψ ∈ φ.subformulas →
      ∃ i < (toPolish φ).length,
        ((toPolish φ ++ rest).drop i).take (subLen ((toPolish φ ++ rest).drop i)) = toPolish ψ := by
    intro φ
    induction φ with
    | atom n =>
      intro rest ψ hψ
      rw [Formula.mem_subformulas_atom] at hψ; subst hψ
      exact ⟨0, by rw [toPolish_atom]; simp, take_subLen_toPolish_append (.atom n) rest⟩
    | neg φ ih =>
      intro rest ψ hψ
      rw [Formula.mem_subformulas_neg] at hψ
      rcases hψ with rfl | hψ
      · exact ⟨0, by rw [toPolish_neg]; simp, take_subLen_toPolish_append (.neg φ) rest⟩
      · obtain ⟨i, hi, heq⟩ := ih rest ψ hψ
        exact ⟨i + 1, by rw [toPolish_neg]; simp; omega, by rw [toPolish_neg]; simpa using heq⟩
    | or φ₁ φ₂ ih₁ ih₂ =>
      intro rest ψ hψ
      rw [Formula.mem_subformulas_or] at hψ
      rcases hψ with rfl | h₁ | h₂
      · exact ⟨0, by rw [toPolish_or]; simp, take_subLen_toPolish_append (.or φ₁ φ₂) rest⟩
      · obtain ⟨i, hi, heq⟩ := ih₁ (toPolish φ₂ ++ rest) ψ h₁
        exact ⟨i + 1, by rw [toPolish_or]; simp; omega,
          by rw [toPolish_or]; simpa [List.append_assoc] using heq⟩
      · obtain ⟨i, hi, heq⟩ := ih₂ rest ψ h₂
        refine ⟨(toPolish φ₁).length + i + 1, by rw [toPolish_or]; simp; omega, ?_⟩
        have hdrop : (toPolish (Formula.or φ₁ φ₂) ++ rest).drop ((toPolish φ₁).length + i + 1) =
            (toPolish φ₂ ++ rest).drop i := by
          rw [toPolish_or]
          simp only [List.cons_append, List.drop_succ_cons, List.append_assoc]
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left]
        rw [hdrop]; exact heq
    | diamond R φ ih =>
      intro rest ψ hψ
      obtain ⟨t, _, _, _, htok⟩ := toPolish_diamond_tag R φ
      rw [Formula.mem_subformulas_diamond] at hψ
      rcases hψ with rfl | hψ
      · exact ⟨0, by rw [htok]; simp, take_subLen_toPolish_append (.diamond R φ) rest⟩
      · obtain ⟨i, hi, heq⟩ := ih rest ψ hψ
        exact ⟨i + 1, by rw [htok]; simp; omega, by rw [htok]; simpa using heq⟩
  intro t
  simp only [rawSubToks, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨ψ, hψ, heq⟩ := haux φ [] i hi
    exact ⟨ψ, hψ, by simpa using heq.symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨i, hi, heq⟩ := hrev φ [] ψ hψ
    exact ⟨i, hi, by simpa using heq⟩

private theorem mem_dedupTokLists_iff (l : List (List (ℕ × ℕ))) (t : List (ℕ × ℕ)) :
    t ∈ dedupTokLists l ↔ t ∈ l := by
  classical
  simp only [dedupTokLists, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨hi, _⟩, rfl⟩
    rw [getD_eq_getElem_of_lt l [] hi]
    exact List.getElem_mem hi
  · intro ht
    have hex : ∃ i, i < l.length ∧ l.getD i [] = t := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ⟨i, hi, getD_eq_getElem_of_lt l [] hi⟩
    let i := Nat.find hex
    have hi := Nat.find_spec hex
    refine ⟨i, ⟨hi.1, fun x hx => ?_⟩, hi.2⟩
    intro hxe
    rw [hi.2] at hxe
    subst hxe
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, hjeq⟩ := hx
    simp only [List.length_take] at hj
    have hjlt : j < i := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hjlen : j < l.length := lt_trans hjlt hi.1
    rw [List.getElem_take] at hjeq
    exact Nat.find_min hex hjlt ⟨hjlen, by rw [getD_eq_getElem_of_lt l [] hjlen, hjeq]⟩

private theorem nodup_dedupTokLists (l : List (List (ℕ × ℕ))) :
    (dedupTokLists l).Nodup := by
  unfold dedupTokLists
  rw [List.nodup_map_iff_inj_on ((List.nodup_range).filter _)]
  intro i hi j hj hij
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
    decide_eq_true_eq] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : l.getD i [] ∈ l.take j := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp; omega, ?_⟩
      rw [List.getElem_take, getD_eq_getElem_of_lt l [] hi.1]
    exact hj.2 _ hmem hij
  · have hmem : l.getD j [] ∈ l.take i := by
      rw [List.mem_iff_getElem]
      refine ⟨j, by simp; omega, ?_⟩
      rw [List.getElem_take, getD_eq_getElem_of_lt l [] hj.1]
    exact hi.2 _ hmem hij.symm

private theorem headD_toPolish_fst_eq_one_iff (ψ : Formula ℕ) :
    ((toPolish ψ).headD (0, 0)).1 = 1 ↔ ψ.isNeg = true := by
  cases ψ with
  | atom _ => rw [toPolish_atom]; simp
  | neg _ => rw [toPolish_neg]; simp
  | or _ _ => rw [toPolish_or]; simp
  | diamond R φ =>
    obtain ⟨t, _, ht1, _, htok⟩ := toPolish_diamond_tag R φ
    rw [htok]; simp [ht1]

private theorem mem_posToks_iff (φ : Formula ℕ) (t : List (ℕ × ℕ)) :
    t ∈ posToks (toPolish φ.normNeg) ↔ ∃ ψ ∈ posClosure φ, toPolish ψ = t := by
  simp only [posToks, mem_dedupTokLists_iff, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_rawSubToks_iff_mem_subformulas]
  constructor
  · rintro ⟨⟨ψ, hψ, rfl⟩, hne⟩
    refine ⟨ψ, (mem_posClosure_iff).mpr ⟨hψ, ?_⟩, rfl⟩
    cases h : ψ.isNeg
    · rfl
    · exact False.elim (hne ((headD_toPolish_fst_eq_one_iff ψ).mpr h))
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨h1, h2⟩ := mem_posClosure_iff.mp hψ
    refine ⟨⟨ψ, h1, rfl⟩, ?_⟩
    intro hne
    have := (headD_toPolish_fst_eq_one_iff ψ).mp hne
    rw [h2] at this
    cases this

private theorem nodup_posToks (φ : Formula ℕ) : (posToks (toPolish φ.normNeg)).Nodup :=
  nodup_dedupTokLists _

private theorem mem_clToks_iff (φ : Formula ℕ) (t : List (ℕ × ℕ)) :
    t ∈ clToks (toPolish φ.normNeg) ↔ ∃ ψ ∈ closure φ, toPolish ψ = t := by
  simp only [clToks, List.mem_append, List.mem_map, mem_posToks_iff]
  constructor
  · rintro (⟨ψ, hψ, rfl⟩ | ⟨u, ⟨ψ, hψ, rfl⟩, rfl⟩)
    · exact ⟨ψ, mem_closure_iff.mpr (Or.inl hψ), rfl⟩
    · exact ⟨.neg ψ, mem_closure_iff.mpr (Or.inr ⟨ψ, hψ, rfl⟩), toPolish_neg ψ⟩
  · rintro ⟨ψ, hψ, rfl⟩
    rcases mem_closure_iff.mp hψ with h | ⟨χ, hχ, rfl⟩
    · exact Or.inl ⟨ψ, h, rfl⟩
    · exact Or.inr ⟨toPolish χ, ⟨χ, hχ, rfl⟩, (toPolish_neg χ).symm⟩

private theorem nodup_clToks (φ : Formula ℕ) : (clToks (toPolish φ.normNeg)).Nodup := by
  unfold clToks
  rw [List.nodup_append]
  refine ⟨nodup_posToks φ, (nodup_posToks φ).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
  intro a ha b hb hab
  subst hab
  rw [List.mem_map] at hb
  obtain ⟨u, _, rfl⟩ := hb
  obtain ⟨ψ, hψ, hpeq⟩ := (mem_posToks_iff φ _).mp ha
  have hneg := isNeg_eq_false_of_mem_posClosure hψ
  have h1 : ((toPolish ψ).headD (0, 0)).1 = 1 := by rw [hpeq]; rfl
  have h2 := (headD_toPolish_fst_eq_one_iff ψ).mp h1
  rw [hneg] at h2
  cases h2

private theorem mem_peToks_iff (φ : Formula ℕ) (t : List (ℕ × ℕ)) :
    t ∈ peToks (toPolish φ.normNeg) ↔ ∃ ψ ∈ posEClosure φ, toPolish ψ = t := by
  simp only [peToks, mem_dedupTokLists_iff, List.mem_append, List.mem_map,
    mem_posToks_iff, mem_clToks_iff]
  constructor
  · rintro (((⟨ψ, hψ, rfl⟩ | ⟨u, ⟨ψ, hψ, rfl⟩, rfl⟩) | ⟨u, ⟨ψ, hψ, rfl⟩, rfl⟩) |
      ⟨u, ⟨ψ, hψ, rfl⟩, rfl⟩)
    · exact ⟨ψ, mem_posEClosure_iff.mpr (Or.inl hψ), rfl⟩
    · exact ⟨.diamond .A ψ, diamond_mem_posEClosure .A hψ, toPolish_diamondA ψ⟩
    · exact ⟨.diamond .B ψ, diamond_mem_posEClosure .B hψ, toPolish_diamondB ψ⟩
    · exact ⟨.diamond .BBar ψ, diamond_mem_posEClosure .BBar hψ, toPolish_diamondBBar ψ⟩
  · rintro ⟨ψ, hψ, rfl⟩
    rcases mem_posEClosure_iff.mp hψ with h | ⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨ψ, h, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨toPolish χ, ⟨χ, hχ, rfl⟩, (toPolish_diamondA χ).symm⟩))
    · exact Or.inl (Or.inr ⟨toPolish χ, ⟨χ, hχ, rfl⟩, (toPolish_diamondB χ).symm⟩)
    · exact Or.inr ⟨toPolish χ, ⟨χ, hχ, rfl⟩, (toPolish_diamondBBar χ).symm⟩

private theorem nodup_peToks (φ : Formula ℕ) : (peToks (toPolish φ.normNeg)).Nodup :=
  nodup_dedupTokLists _

private theorem peToks_length_eq (φ : Formula ℕ) :
    (peToks (toPolish φ.normNeg)).length = (posEClosure φ).card := by
  have hbij : (peToks (toPolish φ.normNeg)).toFinset = (posEClosure φ).image toPolish := by
    ext t; simp [mem_peToks_iff]
  rw [← List.toFinset_card_of_nodup (nodup_peToks φ), hbij,
    Finset.card_image_of_injective _ toPolish_injective]

private theorem clToks_length_eq (φ : Formula ℕ) :
    (clToks (toPolish φ.normNeg)).length = (closure φ).card := by
  have hbij : (clToks (toPolish φ.normNeg)).toFinset = (closure φ).image toPolish := by
    ext t; simp [mem_clToks_iff]
  rw [← List.toFinset_card_of_nodup (nodup_clToks φ), hbij,
    Finset.card_image_of_injective _ toPolish_injective]

/-! ### `pow2List` specification -/

private theorem foldl_pow2Step (l : List ℕ) (acc : List ℕ) (p : ℕ) :
    l.foldl pow2Step (acc, p) =
      (acc ++ (List.range l.length).map (fun j => p * 2 ^ j), p * 2 ^ l.length) := by
  induction l generalizing acc p with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.foldl_cons, pow2Step, ih, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, pow_zero, Nat.mul_one, List.append_assoc,
      List.singleton_append, Prod.mk.injEq]
    refine ⟨?_, by rw [Nat.pow_succ]; ring⟩
    congr 2; apply List.map_congr_left; intro j _; simp only [Function.comp_def, Nat.pow_succ]; ring

theorem pow2List_eq (m : ℕ) : pow2List m = (List.range (m + 1)).map (fun j => 2 ^ j) := by
  unfold pow2List; rw [foldl_pow2Step]; simp

theorem pow2List_length (m : ℕ) : (pow2List m).length = m + 1 := by rw [pow2List_eq]; simp

theorem pow2List_getD (m j : ℕ) (hj : j ≤ m) : (pow2List m).getD j 1 = 2 ^ j := by
  rw [pow2List_eq, getD_eq_getElem_of_lt _ 1 (by simp; omega)]; simp

/-! ### Structural properties of `compileClosure φ` -/

theorem compileClosure_m_eq (φ : Formula ℕ) :
    (compileClosure φ).m = (posEClosure φ).card := by
  simp only [compileClosure, compileClosureToks, normPolish_toPolish]
  exact peToks_length_eq φ

theorem compileClosure_m_pos (φ : Formula ℕ) : 1 ≤ (compileClosure φ).m := by
  rw [compileClosure_m_eq]
  have hmem := normNeg_mem_closure φ
  have hdiam := diamond_mem_posEClosure .A hmem
  exact Finset.card_pos.mpr ⟨_, hdiam⟩

theorem compileClosure_m_le (φ : Formula ℕ) :
    (compileClosure φ).m ≤ 7 * (encFormula φ).length := by
  rw [compileClosure_m_eq]
  exact (card_posEClosure_le φ).trans
    (Nat.mul_le_mul_left 7 (subformulaCount_le_length_encFormula φ))

theorem compileClosure_numCl_eq (φ : Formula ℕ) :
    (compileClosure φ).numCl = (closure φ).card := by
  simp only [compileClosure, compileClosureToks, normPolish_toPolish]
  exact clToks_length_eq φ

theorem compileClosure_numCl_le (φ : Formula ℕ) :
    (compileClosure φ).numCl ≤ 2 * (encFormula φ).length := by
  rw [compileClosure_numCl_eq]
  exact (card_closure_le_two_mul φ).trans
    (Nat.mul_le_mul_left 2 (subformulaCount_le_length_encFormula φ))

theorem compileClosure_pow2_getD (φ : Formula ℕ) {j : ℕ} (hj : j ≤ (compileClosure φ).m) :
    (compileClosure φ).pow2.getD j 1 = 2 ^ j := by
  simp only [compileClosure, compileClosureToks, normPolish_toPolish] at hj ⊢
  exact pow2List_getD _ j hj

theorem compileClosure_bitAt_eq_testBit (φ : Formula ℕ) (code : ℕ) {j : ℕ}
    (hj : j < (compileClosure φ).m) :
    (compileClosure φ).bitAt code j = code.testBit j := by
  unfold ClosureTable.bitAt
  rw [compileClosure_pow2_getD φ (Nat.le_of_lt hj), testBit_eq_decide_div_mod]

/-! ### Exact bijection between `Atom φ` and valid atom codes -/

/-- Canonical positive extended-closure formula at index `j < (compileClosure φ).m`. -/
noncomputable def peFormula (φ : Formula ℕ) (j : ℕ) : Formula ℕ :=
  let pe := peToks (toPolish φ.normNeg)
  if h : j < pe.length then
    Classical.choose ((mem_peToks_iff φ (pe[j]'h)).mp (List.getElem_mem h))
  else .atom 0

theorem peFormula_mem (φ : Formula ℕ) {j : ℕ} (hj : j < (compileClosure φ).m) :
    peFormula φ j ∈ posEClosure φ := by
  have hj' : j < (peToks (toPolish φ.normNeg)).length := by
    simpa [compileClosure, compileClosureToks, normPolish_toPolish] using hj
  simp only [peFormula, hj', ↓reduceDIte]
  exact (Classical.choose_spec
    ((mem_peToks_iff φ ((peToks (toPolish φ.normNeg))[j]'hj')).mp (List.getElem_mem hj'))).1

theorem toPolish_peFormula (φ : Formula ℕ) {j : ℕ} (hj : j < (compileClosure φ).m) :
    toPolish (peFormula φ j) = (peToks (toPolish φ.normNeg)).getD j [] := by
  have hj' : j < (peToks (toPolish φ.normNeg)).length := by
    simpa [compileClosure, compileClosureToks, normPolish_toPolish] using hj
  simp only [peFormula, hj', ↓reduceDIte, getD_eq_getElem_of_lt _ [] hj']
  exact (Classical.choose_spec
    ((mem_peToks_iff φ ((peToks (toPolish φ.normNeg))[j]'hj')).mp (List.getElem_mem hj'))).2

/-- Canonical closure formula at index `c < (compileClosure φ).numCl`. -/
noncomputable def clFormula (φ : Formula ℕ) (c : ℕ) : Formula ℕ :=
  let cl := clToks (toPolish φ.normNeg)
  if h : c < cl.length then
    Classical.choose ((mem_clToks_iff φ (cl[c]'h)).mp (List.getElem_mem h))
  else .atom 0

theorem clFormula_mem (φ : Formula ℕ) {c : ℕ} (hc : c < (compileClosure φ).numCl) :
    clFormula φ c ∈ closure φ := by
  have hc' : c < (clToks (toPolish φ.normNeg)).length := by
    simpa [compileClosure, compileClosureToks, normPolish_toPolish] using hc
  simp only [clFormula, hc', ↓reduceDIte]
  exact (Classical.choose_spec
    ((mem_clToks_iff φ ((clToks (toPolish φ.normNeg))[c]'hc')).mp (List.getElem_mem hc'))).1

theorem toPolish_clFormula (φ : Formula ℕ) {c : ℕ} (hc : c < (compileClosure φ).numCl) :
    toPolish (clFormula φ c) = (clToks (toPolish φ.normNeg)).getD c [] := by
  have hc' : c < (clToks (toPolish φ.normNeg)).length := by
    simpa [compileClosure, compileClosureToks, normPolish_toPolish] using hc
  simp only [clFormula, hc', ↓reduceDIte, getD_eq_getElem_of_lt _ [] hc']
  exact (Classical.choose_spec
    ((mem_clToks_iff φ ((clToks (toPolish φ.normNeg))[c]'hc')).mp (List.getElem_mem hc'))).2

theorem exists_clFormula_eq (φ : Formula ℕ) {ψ : Formula ℕ} (hψ : ψ ∈ closure φ) :
    ∃ c < (compileClosure φ).numCl, clFormula φ c = ψ := by
  have hmem : toPolish ψ ∈ clToks (toPolish φ.normNeg) :=
    (mem_clToks_iff φ _).mpr ⟨ψ, hψ, rfl⟩
  obtain ⟨c, hc, hceq⟩ := List.getElem_of_mem hmem
  have hc' : c < (compileClosure φ).numCl := by
    simpa [compileClosure, compileClosureToks, normPolish_toPolish] using hc
  refine ⟨c, hc', toPolish_injective ?_⟩
  rw [toPolish_clFormula φ hc', getD_eq_getElem_of_lt _ [] hc, hceq]

private theorem idxOf_peToks_lt {φ ψ : Formula ℕ} (hψ : ψ ∈ posEClosure φ) :
    (peToks (toPolish φ.normNeg)).idxOf (toPolish ψ) < (compileClosure φ).m := by
  have hmem : toPolish ψ ∈ peToks (toPolish φ.normNeg) :=
    (mem_peToks_iff φ _).mpr ⟨ψ, hψ, rfl⟩
  simpa [compileClosure, compileClosureToks, normPolish_toPolish] using
    List.idxOf_lt_length_of_mem hmem

private theorem peFormula_idxOf {φ ψ : Formula ℕ} (hψ : ψ ∈ posEClosure φ) :
    peFormula φ ((peToks (toPolish φ.normNeg)).idxOf (toPolish ψ)) = ψ := by
  have hmem : toPolish ψ ∈ peToks (toPolish φ.normNeg) :=
    (mem_peToks_iff φ _).mpr ⟨ψ, hψ, rfl⟩
  have hlt := idxOf_peToks_lt hψ
  apply toPolish_injective
  rw [toPolish_peFormula φ hlt,
    getD_eq_getElem_of_lt _ [] (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]

private theorem signedIdx_of_mem_posEClosure {φ ψ : Formula ℕ} (hpos : ψ ∈ posEClosure φ) :
    signedIdx (peToks (toPolish φ.normNeg)) (toPolish ψ) =
      (peToks (toPolish φ.normNeg)).idxOf (toPolish ψ) := by
  have hneg := isNeg_eq_false_of_mem_posEClosure hpos
  have hne : ((toPolish ψ).headD (0, 0)).1 ≠ 1 := by
    intro h1; have := (headD_toPolish_fst_eq_one_iff ψ).mp h1; rw [hneg] at this; cases this
  simp only [signedIdx, hne, ↓reduceIte]

private theorem signedIdx_of_mem_eclosure {φ ψ : Formula ℕ} (hψ : ψ ∈ eclosure φ) :
    let pe := peToks (toPolish φ.normNeg)
    let s := signedIdx pe (toPolish ψ)
    (ψ ∈ posEClosure φ ∧ s = pe.idxOf (toPolish ψ) ∧ pe.idxOf (toPolish ψ) < pe.length) ∨
    (∃ χ ∈ posEClosure φ, ψ = .neg χ ∧ s = pe.length + pe.idxOf (toPolish χ) ∧
      pe.idxOf (toPolish χ) < pe.length) := by
  rcases mem_eclosure_iff.mp hψ with hpos | ⟨χ, hχ, rfl⟩
  · have hmem : toPolish ψ ∈ peToks (toPolish φ.normNeg) :=
      (mem_peToks_iff φ _).mpr ⟨ψ, hpos, rfl⟩
    exact Or.inl ⟨hpos, signedIdx_of_mem_posEClosure hpos, List.idxOf_lt_length_of_mem hmem⟩
  · have hmem : toPolish χ ∈ peToks (toPolish φ.normNeg) :=
      (mem_peToks_iff φ _).mpr ⟨χ, hχ, rfl⟩
    refine Or.inr ⟨χ, hχ, rfl, ?_, List.idxOf_lt_length_of_mem hmem⟩
    simp [signedIdx, toPolish_neg]

/-- Encode an atom `F : Atom φ` as its `m`-bit integer code `< 2 ^ m`. -/
noncomputable def encodeAtom (φ : Formula ℕ) (F : Atom φ) : ℕ :=
  ∑ j ∈ (Finset.range (compileClosure φ).m).filter (fun j => peFormula φ j ∈ F.formulas), 2 ^ j

private theorem sum_two_pow_lt {m : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range m) :
    ∑ j ∈ S, 2 ^ j < 2 ^ m := by
  have hle : ∑ j ∈ S, 2 ^ j ≤ ∑ j ∈ Finset.range m, 2 ^ j :=
    Finset.sum_le_sum_of_subset hS
  have hgeom : ∀ k, ∑ j ∈ Finset.range k, 2 ^ j + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Nat.pow_succ, Nat.mul_two]; omega
  have := hgeom m
  omega

private theorem testBit_sum_two_pow {m : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range m) (j : ℕ) :
    (∑ i ∈ S, 2 ^ i).testBit j = decide (j ∈ S) := by
  induction m generalizing S j with
  | zero =>
    have hSe : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hSe; simp
  | succ m ih =>
    let S' := S.erase m
    have hS' : S' ⊆ Finset.range m := by
      intro x hx
      have hx' := hS (Finset.mem_of_mem_erase hx)
      have hne := Finset.ne_of_mem_erase hx
      simp only [Finset.mem_range] at hx' ⊢; omega
    have hlt := sum_two_pow_lt S' hS'
    by_cases hm : m ∈ S
    · have hsum : ∑ i ∈ S, 2 ^ i = 2 ^ m + ∑ i ∈ S', 2 ^ i := by
        rw [← Finset.add_sum_erase S (fun i => 2 ^ i) hm]
      rw [hsum]
      by_cases hjm : j = m
      · subst hjm
        rw [testBit_eq_decide_div_mod, Nat.add_div_left _ (Nat.two_pow_pos j),
          Nat.div_eq_of_lt hlt]
        simp [hm]
      · rcases lt_or_gt_of_ne hjm with hjlt | hjgt
        · have hdiv : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hjlt)]
          obtain ⟨q, hq⟩ := dvd_pow_self 2 (by omega : m - j ≠ 0)
          rw [testBit_eq_decide_div_mod, hdiv, Nat.mul_add_div (Nat.two_pow_pos j), hq,
            Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
            ← testBit_eq_decide_div_mod, ih S' hS' j]
          simp [S', hjm]
        · have hbound : 2 ^ m + ∑ i ∈ S', 2 ^ i < 2 ^ j := by
            have hpow : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.pow_succ] at hpow; omega
          rw [testBit_eq_decide_div_mod, Nat.div_eq_of_lt hbound]
          have hjnot : j ∉ S := fun hmem => by have := Finset.mem_range.mp (hS hmem); omega
          simp [hjnot]
    · have hSsub : S ⊆ Finset.range m := fun x hx => by
        have hx' := Finset.mem_range.mp (hS hx)
        have hne : x ≠ m := fun h => hm (h ▸ hx)
        exact Finset.mem_range.mpr (by omega)
      exact ih S hSsub j

theorem encodeAtom_lt (φ : Formula ℕ) (F : Atom φ) :
    encodeAtom φ F < 2 ^ (compileClosure φ).m :=
  sum_two_pow_lt _ (Finset.filter_subset _ _)

theorem bitAt_encodeAtom (φ : Formula ℕ) (F : Atom φ) {j : ℕ}
    (hj : j < (compileClosure φ).m) :
    (compileClosure φ).bitAt (encodeAtom φ F) j = decide (peFormula φ j ∈ F.formulas) := by
  rw [compileClosure_bitAt_eq_testBit φ _ hj, encodeAtom,
    testBit_sum_two_pow _ (Finset.filter_subset _ _) j]
  simp [hj]

theorem evalSigned_encodeAtom (φ : Formula ℕ) (F : Atom φ) {ψ : Formula ℕ}
    (hψ : ψ ∈ eclosure φ) :
    (compileClosure φ).evalSigned (encodeAtom φ F)
      (signedIdx (peToks (toPolish φ.normNeg)) (toPolish ψ)) =
      decide (ψ ∈ F.formulas) := by
  have hm : (compileClosure φ).m = (peToks (toPolish φ.normNeg)).length := by
    simp [compileClosure, compileClosureToks, normPolish_toPolish]
  rcases signedIdx_of_mem_eclosure hψ with ⟨hpos, hs, hlt⟩ | ⟨χ, hχ, rfl, hs, hlt⟩
  · unfold ClosureTable.evalSigned
    rw [hs, hm]
    simp only [hlt, ↓reduceIte]
    rw [bitAt_encodeAtom φ F (by omega), peFormula_idxOf hpos]
  · unfold ClosureTable.evalSigned
    have hge : ¬((peToks (toPolish φ.normNeg)).length +
        (peToks (toPolish φ.normNeg)).idxOf (toPolish χ) <
        (peToks (toPolish φ.normNeg)).length) := by omega
    rw [hs, hm]
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [bitAt_encodeAtom φ F (by omega), peFormula_idxOf hχ]
    have hχe : χ ∈ eclosure φ := mem_eclosure_iff.mpr (Or.inl hχ)
    have hneg := isNeg_eq_false_of_mem_posEClosure hχ
    have hdual : χ.dualNeg = Formula.neg χ := Formula.dualNeg_of_isNeg_false hneg
    have hnc := F.neg_complete χ hχe
    rw [hdual] at hnc
    by_cases hmem : χ ∈ F.formulas
    · simp [hmem, hnc.mp hmem]
    · have hneg_mem : χ.neg ∈ F.formulas := by by_contra h; exact hmem (hnc.mpr h)
      simp [hmem, hneg_mem]

private theorem compileClosure_orLeft_getD (φ : Formula ℕ) {j : ℕ}
    (hj : j < (compileClosure φ).m) :
    (compileClosure φ).orLeft.getD j 0 =
      let t := toPolish (peFormula φ j)
      if (t.headD (0, 0)).1 = 2 then
        signedIdx (peToks (toPolish φ.normNeg)) ((t.drop 1).take (subLen (t.drop 1)))
      else 2 * (compileClosure φ).m := by
  have hj' : j < (peToks (toPolish φ.normNeg)).length := by
    simpa only [compileClosure, compileClosureToks, normPolish_toPolish] using hj
  have hpe : (peToks (toPolish φ.normNeg))[j]'hj' = toPolish (peFormula φ j) := by
    rw [toPolish_peFormula φ hj, getD_eq_getElem_of_lt _ [] hj']
  simp only [compileClosure, compileClosureToks, normPolish_toPolish]
  rw [getD_eq_getElem_of_lt _ 0 (by rw [List.length_map]; exact hj'), List.getElem_map, hpe]

private theorem compileClosure_orRight_getD (φ : Formula ℕ) {j : ℕ}
    (hj : j < (compileClosure φ).m) :
    (compileClosure φ).orRight.getD j 0 =
      let t := toPolish (peFormula φ j)
      if (t.headD (0, 0)).1 = 2 then
        signedIdx (peToks (toPolish φ.normNeg)) ((t.drop 1).drop (subLen (t.drop 1)))
      else 2 * (compileClosure φ).m := by
  have hj' : j < (peToks (toPolish φ.normNeg)).length := by
    simpa only [compileClosure, compileClosureToks, normPolish_toPolish] using hj
  have hpe : (peToks (toPolish φ.normNeg))[j]'hj' = toPolish (peFormula φ j) := by
    rw [toPolish_peFormula φ hj, getD_eq_getElem_of_lt _ [] hj']
  simp only [compileClosure, compileClosureToks, normPolish_toPolish]
  rw [getD_eq_getElem_of_lt _ 0 (by rw [List.length_map]; exact hj'), List.getElem_map, hpe]

theorem encodeAtom_isAtomCode (φ : Formula ℕ) (F : Atom φ) :
    (compileClosure φ).isAtomCode (encodeAtom φ F) := by
  refine ⟨encodeAtom_lt φ F, fun j hj hor => ?_⟩
  have horL := compileClosure_orLeft_getD φ hj
  have horR := compileClosure_orRight_getD φ hj
  have htag2 : ((toPolish (peFormula φ j)).headD (0, 0)).1 = 2 := by
    by_contra hne
    rw [horL] at hor
    simp only [hne, ↓reduceIte] at hor
    omega
  cases hψ : peFormula φ j with
  | atom _ => rw [hψ, toPolish_atom] at htag2; simp at htag2
  | neg _ => rw [hψ, toPolish_neg] at htag2; simp at htag2
  | diamond R _ =>
    rw [hψ] at htag2
    cases R
    · rw [toPolish_diamondA] at htag2; simp at htag2
    · rw [toPolish_diamondB] at htag2; simp at htag2
    · rw [toPolish_diamondBBar] at htag2; simp at htag2
  | or ψ₁ ψ₂ =>
    have hmem : Formula.or ψ₁ ψ₂ ∈ posEClosure φ := hψ ▸ peFormula_mem φ hj
    have hmeme : Formula.or ψ₁ ψ₂ ∈ eclosure φ := mem_eclosure_iff.mpr (Or.inl hmem)
    have ⟨h₁c, h₂c⟩ := mem_closure_of_or_mem_closure (mem_closure_of_or_mem_eclosure hmeme)
    have h₁e := closure_subset_eclosure φ h₁c
    have h₂e := closure_subset_eclosure φ h₂c
    rw [horL, horR]
    simp only [hψ, toPolish_or, List.headD_cons, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
      take_subLen_toPolish_append]
    rw [subLen_toPolish_append, ← toPolish_length ψ₁, List.drop_left,
      evalSigned_encodeAtom φ F h₁e, evalSigned_encodeAtom φ F h₂e,
      bitAt_encodeAtom φ F hj, hψ]
    have hoc := F.or_consistent ψ₁ ψ₂ hmeme
    by_cases h1 : ψ₁ ∈ F.formulas <;> by_cases h2 : ψ₂ ∈ F.formulas <;> simp [h1, h2, hoc]

private theorem evalSigned_dualNeg (φ : Formula ℕ) (code : ℕ) {ψ : Formula ℕ}
    (hψ : ψ ∈ eclosure φ) :
    (compileClosure φ).evalSigned code
        (signedIdx (peToks (toPolish φ.normNeg)) (toPolish ψ.dualNeg)) =
      !(compileClosure φ).evalSigned code
        (signedIdx (peToks (toPolish φ.normNeg)) (toPolish ψ)) := by
  have hm : (compileClosure φ).m = (peToks (toPolish φ.normNeg)).length := by
    simp [compileClosure, compileClosureToks, normPolish_toPolish]
  rcases signedIdx_of_mem_eclosure hψ with ⟨hpos, hs, hlt⟩ | ⟨χ, hχ, rfl, hs, hlt⟩
  · have hneg := isNeg_eq_false_of_mem_posEClosure hpos
    have hdual : ψ.dualNeg = Formula.neg ψ := Formula.dualNeg_of_isNeg_false hneg
    have hs' : signedIdx (peToks (toPolish φ.normNeg)) (toPolish (.neg ψ)) =
        (peToks (toPolish φ.normNeg)).length +
          (peToks (toPolish φ.normNeg)).idxOf (toPolish ψ) := by
      simp [signedIdx, toPolish_neg]
    have hge : ¬((peToks (toPolish φ.normNeg)).length +
        (peToks (toPolish φ.normNeg)).idxOf (toPolish ψ) <
        (peToks (toPolish φ.normNeg)).length) := by omega
    rw [hdual]
    unfold ClosureTable.evalSigned
    rw [hs, hs', hm]
    simp only [hlt, hge, ↓reduceIte, Nat.add_sub_cancel_left]
  · have hs' : signedIdx (peToks (toPolish φ.normNeg)) (toPolish χ) =
        (peToks (toPolish φ.normNeg)).idxOf (toPolish χ) :=
      signedIdx_of_mem_posEClosure hχ
    have hge : ¬((peToks (toPolish φ.normNeg)).length +
        (peToks (toPolish φ.normNeg)).idxOf (toPolish χ) <
        (peToks (toPolish φ.normNeg)).length) := by omega
    change (compileClosure φ).evalSigned code
        (signedIdx (peToks (toPolish φ.normNeg)) (toPolish χ)) =
      !(compileClosure φ).evalSigned code
        (signedIdx (peToks (toPolish φ.normNeg)) (toPolish (.neg χ)))
    unfold ClosureTable.evalSigned
    rw [hs, hs', hm]
    simp only [hlt, hge, ↓reduceIte, Nat.add_sub_cancel_left, Bool.not_not]

/-- Decode a valid atom code `code` into its unique `Atom φ`. -/
noncomputable def decodeAtom (φ : Formula ℕ) (code : ℕ)
    (hcode : (compileClosure φ).isAtomCode code) : Atom φ :=
  { formulas := (eclosure φ).filter fun ψ =>
      (compileClosure φ).evalSigned code
        (signedIdx (peToks (toPolish φ.normNeg)) (toPolish ψ)) = true
    subset_eclosure := Finset.filter_subset _ _
    nonempty := by
      have hmem : φ.normNeg ∈ eclosure φ := closure_subset_eclosure φ (normNeg_mem_closure φ)
      by_cases hb : (compileClosure φ).evalSigned code
          (signedIdx (peToks (toPolish φ.normNeg)) (toPolish φ.normNeg)) = true
      · exact ⟨φ.normNeg, Finset.mem_filter.mpr ⟨hmem, hb⟩⟩
      · refine ⟨φ.normNeg.dualNeg, Finset.mem_filter.mpr ⟨dualNeg_mem_eclosure hmem, ?_⟩⟩
        rw [evalSigned_dualNeg φ code hmem]
        simp [hb]
    neg_complete := by
      intro ψ hψ
      simp only [Finset.mem_filter, hψ, dualNeg_mem_eclosure hψ, true_and,
        evalSigned_dualNeg φ code hψ]
      cases (compileClosure φ).evalSigned code
          (signedIdx (peToks (toPolish φ.normNeg)) (toPolish ψ)) <;> simp
    or_consistent := by
      intro ψ₁ ψ₂ hor
      have hcl := mem_closure_of_or_mem_eclosure hor
      have ⟨h₁c, h₂c⟩ := mem_closure_of_or_mem_closure hcl
      have h₁e := closure_subset_eclosure φ h₁c
      have h₂e := closure_subset_eclosure φ h₂c
      have hpos : Formula.or ψ₁ ψ₂ ∈ posEClosure φ := by
        rcases mem_eclosure_iff.mp hor with h | ⟨_, _, h⟩
        · exact h
        · cases h
      simp only [Finset.mem_filter, hor, h₁e, h₂e, true_and]
      let j := (peToks (toPolish φ.normNeg)).idxOf (toPolish (.or ψ₁ ψ₂))
      have hm : (compileClosure φ).m = (peToks (toPolish φ.normNeg)).length := by
        simp only [compileClosure, compileClosureToks, normPolish_toPolish]
      have hj : j < (compileClosure φ).m := idxOf_peToks_lt hpos
      have hpef : peFormula φ j = .or ψ₁ ψ₂ := peFormula_idxOf hpos
      have horL : (compileClosure φ).orLeft.getD j 0 =
          signedIdx (peToks (toPolish φ.normNeg)) (toPolish ψ₁) := by
        rw [compileClosure_orLeft_getD φ hj, hpef, toPolish_or]
        simp only [List.headD_cons, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
          take_subLen_toPolish_append]
      have horR : (compileClosure φ).orRight.getD j 0 =
          signedIdx (peToks (toPolish φ.normNeg)) (toPolish ψ₂) := by
        rw [compileClosure_orRight_getD φ hj, hpef, toPolish_or]
        simp only [List.headD_cons, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
        rw [subLen_toPolish_append, ← toPolish_length ψ₁, List.drop_left]
      have horL_lt : (compileClosure φ).orLeft.getD j 0 < 2 * (compileClosure φ).m := by
        rw [horL, hm]
        rcases signedIdx_of_mem_eclosure h₁e with ⟨_, hs, hlt⟩ | ⟨_, _, _, hs, hlt⟩ <;>
          rw [hs] <;> omega
      have hbit := hcode.2 j hj horL_lt
      rw [horL, horR] at hbit
      have hs_or : signedIdx (peToks (toPolish φ.normNeg)) (toPolish (.or ψ₁ ψ₂)) = j := by
        simp [signedIdx, toPolish_or, j]
      have heval_or : (compileClosure φ).evalSigned code
          (signedIdx (peToks (toPolish φ.normNeg)) (toPolish (.or ψ₁ ψ₂))) =
          (compileClosure φ).bitAt code j := by
        unfold ClosureTable.evalSigned
        simp only [hs_or, hj, ↓reduceIte]
      rw [heval_or, hbit, Bool.or_eq_true] }

theorem decodeAtom_encodeAtom (φ : Formula ℕ) (F : Atom φ) :
    decodeAtom φ (encodeAtom φ F) (encodeAtom_isAtomCode φ F) = F := by
  ext ψ
  simp only [decodeAtom, Finset.mem_filter]
  constructor
  · rintro ⟨hψ, h⟩
    rw [evalSigned_encodeAtom φ F hψ] at h
    exact of_decide_eq_true h
  · intro hmem
    have hψ := F.subset_eclosure hmem
    exact ⟨hψ, by rw [evalSigned_encodeAtom φ F hψ]; simp [hmem]⟩

theorem encodeAtom_decodeAtom (φ : Formula ℕ) (code : ℕ)
    (hcode : (compileClosure φ).isAtomCode code) :
    encodeAtom φ (decodeAtom φ code hcode) = code := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < (compileClosure φ).m
  · rw [← compileClosure_bitAt_eq_testBit φ (encodeAtom φ _) hj,
      ← compileClosure_bitAt_eq_testBit φ code hj, bitAt_encodeAtom φ _ hj]
    simp only [decodeAtom, Finset.mem_filter]
    have hpos := peFormula_mem φ hj
    have hj' : j < (peToks (toPolish φ.normNeg)).length := by
      simpa [compileClosure, compileClosureToks, normPolish_toPolish] using hj
    have hidx : (peToks (toPolish φ.normNeg)).idxOf (toPolish (peFormula φ j)) = j := by
      rw [toPolish_peFormula φ hj, getD_eq_getElem_of_lt _ [] hj']
      exact (nodup_peToks φ).idxOf_getElem j hj'
    have hs : signedIdx (peToks (toPolish φ.normNeg)) (toPolish (peFormula φ j)) = j :=
      (signedIdx_of_mem_posEClosure hpos).trans hidx
    have heval : (compileClosure φ).evalSigned code j = (compileClosure φ).bitAt code j := by
      unfold ClosureTable.evalSigned; simp only [hj, ↓reduceIte]
    simp [mem_eclosure_iff.mpr (Or.inl hpos), hs, heval]
  · have hpow : 2 ^ (compileClosure φ).m ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod,
      Nat.div_eq_of_lt (lt_of_lt_of_le (encodeAtom_lt φ _) hpow),
      Nat.div_eq_of_lt (lt_of_lt_of_le hcode.1 hpow)]

theorem encodeAtom_injective (φ : Formula ℕ) : Function.Injective (encodeAtom φ) := by
  intro F G hFG
  rw [← decodeAtom_encodeAtom φ F, ← decodeAtom_encodeAtom φ G]
  congr 1

/-! ### Lookup equations for `phiSigned`, `obsSigned`, `reqA`, `reqB`, `reqBBar` -/

theorem evalSigned_phiSigned_encodeAtom (φ : Formula ℕ) (F : Atom φ) :
    (compileClosure φ).evalSigned (encodeAtom φ F) (compileClosure φ).phiSigned =
      decide (φ.normNeg ∈ F.formulas) := by
  have hphi : (compileClosure φ).phiSigned =
      signedIdx (peToks (toPolish φ.normNeg)) (toPolish φ.normNeg) := by
    simp [compileClosure, compileClosureToks, normPolish_toPolish]
  rw [hphi]
  exact evalSigned_encodeAtom φ F (closure_subset_eclosure φ (normNeg_mem_closure φ))

theorem evalSigned_obsSigned_encodeAtom (φ : Formula ℕ) (F : Atom φ) {c : ℕ}
    (hc : c < (compileClosure φ).numCl) :
    (compileClosure φ).evalSigned (encodeAtom φ F) ((compileClosure φ).obsSigned.getD c 0) =
      decide (clFormula φ c ∈ F.obs) := by
  have hc' : c < (clToks (toPolish φ.normNeg)).length := by
    simpa [compileClosure, compileClosureToks, normPolish_toPolish] using hc
  have hget : (compileClosure φ).obsSigned.getD c 0 =
      signedIdx (peToks (toPolish φ.normNeg)) (toPolish (clFormula φ c)) := by
    simp only [compileClosure, compileClosureToks, normPolish_toPolish]
    rw [getD_eq_getElem_of_lt _ 0 (by simp [hc']), List.getElem_map,
      toPolish_clFormula φ hc, getD_eq_getElem_of_lt _ [] hc']
  have hcmem := clFormula_mem φ hc
  rw [hget, evalSigned_encodeAtom φ F (closure_subset_eclosure φ hcmem)]
  simp [Atom.mem_obs, hcmem]

private theorem bitAt_req_aux (φ : Formula ℕ) (F : Atom φ) (R : Rel) (tag : ℕ) {c : ℕ}
    (hc : c < (compileClosure φ).numCl)
    (htag : toPolish (.diamond R (clFormula φ c)) = (tag, 0) :: toPolish (clFormula φ c)) :
    (compileClosure φ).bitAt (encodeAtom φ F)
        (((clToks (toPolish φ.normNeg)).map fun t =>
          (peToks (toPolish φ.normNeg)).idxOf ((tag, 0) :: t)).getD c 0) =
      decide (clFormula φ c ∈ F.req R) := by
  have hc' : c < (clToks (toPolish φ.normNeg)).length := by
    simpa [compileClosure, compileClosureToks, normPolish_toPolish] using hc
  have hcmem := clFormula_mem φ hc
  have hdmem := diamond_mem_posEClosure R hcmem
  rw [getD_eq_getElem_of_lt _ 0 (by simp [hc']), List.getElem_map,
    ← getD_eq_getElem_of_lt _ [] hc', ← toPolish_clFormula φ hc, ← htag,
    bitAt_encodeAtom φ F (idxOf_peToks_lt hdmem), peFormula_idxOf hdmem]
  simp [Atom.mem_req, hcmem]

theorem bitAt_reqA_encodeAtom (φ : Formula ℕ) (F : Atom φ) {c : ℕ}
    (hc : c < (compileClosure φ).numCl) :
    (compileClosure φ).bitAt (encodeAtom φ F) ((compileClosure φ).reqA.getD c 0) =
      decide (clFormula φ c ∈ F.req .A) := by
  have := bitAt_req_aux φ F .A 3 hc (toPolish_diamondA _)
  simpa only [compileClosure, compileClosureToks, normPolish_toPolish] using this

theorem bitAt_reqB_encodeAtom (φ : Formula ℕ) (F : Atom φ) {c : ℕ}
    (hc : c < (compileClosure φ).numCl) :
    (compileClosure φ).bitAt (encodeAtom φ F) ((compileClosure φ).reqB.getD c 0) =
      decide (clFormula φ c ∈ F.req .B) := by
  have := bitAt_req_aux φ F .B 4 hc (toPolish_diamondB _)
  simpa only [compileClosure, compileClosureToks, normPolish_toPolish] using this

theorem bitAt_reqBBar_encodeAtom (φ : Formula ℕ) (F : Atom φ) {c : ℕ}
    (hc : c < (compileClosure φ).numCl) :
    (compileClosure φ).bitAt (encodeAtom φ F) ((compileClosure φ).reqBBar.getD c 0) =
      decide (clFormula φ c ∈ F.req .BBar) := by
  have := bitAt_req_aux φ F .BBar 5 hc (toPolish_diamondBBar _)
  simpa only [compileClosure, compileClosureToks, normPolish_toPolish] using this

/-! ### Polynomial-time computability of `compileClosure` -/

private abbrev encTok : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
private abbrev encTokList : List (ℕ × ℕ) ↪ List Bool := encList encTok

private theorem computableInPolyTime_headFst :
    ComputableInPolyTime (fun l : List (ℕ × ℕ) => (l.headD (0, 0)).1) encTokList encNat :=
  (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.headD (encA := encTok) (encL := encTokList) (0, 0))

private theorem length_encList_normPolishStep (tok : ℕ × ℕ) (acc : List (ℕ × ℕ)) :
    (encTokList (normPolishStep tok acc)).length ≤
      (encTokList acc).length + (2 * (encTok tok).length + 1) := by
  cases acc with
  | nil =>
    rw [normPolishStep_nil]
    simp only [encTokList, length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | cons hd tl =>
    rw [normPolishStep_cons]
    split_ifs <;>
      simp only [encTokList, length_encList, List.map_cons, List.sum_cons] <;> omega

private theorem length_encList_foldl_normPolishStep (xs acc : List (ℕ × ℕ)) :
    (encTokList (xs.foldl (fun a t => normPolishStep t a) acc)).length ≤
      (encTokList acc).length + (encTokList xs).length := by
  induction xs generalizing acc with
  | nil => simp [encTokList, length_encList]
  | cons tok tl ih =>
    simp only [List.foldl_cons]
    have h1 := ih (normPolishStep tok acc)
    have h2 := length_encList_normPolishStep tok acc
    have h3 : (encTokList (tok :: tl)).length =
        2 * (encTok tok).length + 1 + (encTokList tl).length := by
      simp [encTokList, length_encList]
    omega

private theorem computableInPolyTime_normPolishStep :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => normPolishStep p.2 p.1)
      (encPair encTokList encTok) encTokList := by
  have heq : (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => normPolishStep p.2 p.1) =
      fun p =>
        if decide (p.2 = (1, 0)) && !p.1.isEmpty && decide (p.1.headD (0, 0) = (1, 0)) then
          p.1.drop 1
        else p.2 :: p.1 := by
    funext ⟨acc, tok⟩
    cases acc with
    | nil => simp [normPolishStep_nil]
    | cons hd tl =>
      rw [normPolishStep_cons]
      by_cases h1 : tok = (1, 0) <;> by_cases h2 : hd = (1, 0) <;> simp [h1, h2]
  rw [heq]
  have h1 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2 = (1, 0)))
      (encPair encTokList encTok) encBool :=
    ComputableInPolyTime.decide_eq' (encB := encTok)
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const (1, 0))
  have h2 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => !p.1.isEmpty)
      (encPair encTokList encTok) encBool := by polytime
  have h3 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.headD (0, 0) = (1, 0)))
      (encPair encTokList encTok) encBool :=
    ComputableInPolyTime.decide_eq' (encB := encTok)
      ((ComputableInPolyTime.headD (encA := encTok) (encL := encTokList) (0, 0)).comp
        (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.const (1, 0))
  have hcond : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
        decide (p.2 = (1, 0)) && !p.1.isEmpty && decide (p.1.headD (0, 0) = (1, 0)))
      (encPair encTokList encTok) encBool := by polytime
  exact ComputableInPolyTime.ite hcond (by polytime)
    (ComputableInPolyTime.cons' (encA := encTok)
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _))

private theorem computableInPolyTime_normPolish :
    ComputableInPolyTime normPolish encTokList encTokList := by
  have heq : normPolish = fun l => l.reverse.foldl (fun acc tok => normPolishStep tok acc) [] :=
    funext normPolish_eq_foldl_reverse
  rw [heq]
  exact ComputableInPolyTime.foldl' (encA := encTok) (encB := encTokList) (encL := encTokList)
    (by polytime) (ComputableInPolyTime.const []) computableInPolyTime_normPolishStep
    (B := fun l => (encTokList l).length) PolyBounded.self (fun l i _ => by
      have h1 := length_encList_foldl_normPolishStep (l.reverse.take i) []
      have htake : (encTokList (l.reverse.take i)).length ≤ (encTokList l.reverse).length := by
        have happ : l.reverse = l.reverse.take i ++ l.reverse.drop i :=
          (List.take_append_drop i _).symm
        conv_rhs => rw [happ]
        simp only [encTokList, length_encList, List.map_append, List.sum_append]
        omega
      rw [Turing.MultiTapeTM.length_encList_reverse] at htake
      change (encTokList (l.reverse.take i)).length ≤ (encTokList l).length at htake
      have hnil : (encTokList []).length = 0 := rfl
      omega)

private theorem subLenStep_bound (l : List (ℕ × ℕ)) :
    (l.foldl subLenStep (0, 1)).1 ≤ l.length ∧
    (l.foldl subLenStep (0, 1)).2 ≤ l.length + 1 := by
  suffices ∀ (st : ℕ × ℕ),
      (l.foldl subLenStep st).1 ≤ st.1 + l.length ∧
      (l.foldl subLenStep st).2 ≤ st.2 + l.length by
    have h := this (0, 1)
    exact ⟨by simpa using h.1, by have := h.2; omega⟩
  induction l with
  | nil => intro st; simp
  | cons tok tl ih =>
    intro st
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (subLenStep st tok)
    have hstep : (subLenStep st tok).1 ≤ st.1 + 1 ∧ (subLenStep st tok).2 ≤ st.2 + 1 := by
      unfold subLenStep; split_ifs <;> omega
    omega

private theorem computableInPolyTime_subLen :
    ComputableInPolyTime subLen encTokList encUnary := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => subLenStep p.1 p.2)
      (encPair (encPair encUnary encUnary) encTok) (encPair encUnary encUnary) := by
    unfold subLenStep
    have hc1 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.2 = 0))
        (encPair (encPair encUnary encUnary) encTok) encBool := by polytime
    have hc2 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2.1 = 0))
        (encPair (encPair encUnary encUnary) encTok) encBool :=
      ComputableInPolyTime.decide_eq' (encB := encNat) (by polytime) (ComputableInPolyTime.const 0)
    have hc3 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2.1 = 2))
        (encPair (encPair encUnary encUnary) encTok) encBool :=
      ComputableInPolyTime.decide_eq' (encB := encNat) (by polytime) (ComputableInPolyTime.const 2)
    have hfst : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 + 1)
        (encPair (encPair encUnary encUnary) encTok) encUnary := by polytime
    have hsnd : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
          if p.2.1 = 0 then p.1.2 - 1 else if p.2.1 = 2 then p.1.2 + 1 else p.1.2)
        (encPair (encPair encUnary encUnary) encTok) encUnary := by
      simpa only [decide_eq_true_eq] using
        ComputableInPolyTime.ite hc2 (by polytime)
          (ComputableInPolyTime.ite hc3 (by polytime) (by polytime))
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite hc1 (ComputableInPolyTime.fst _ _) (hfst.prod hsnd)
  have hfold := ComputableInPolyTime.foldl'
    (encA := encTok) (encB := encPair encUnary encUnary) (encL := encTokList)
    ComputableInPolyTime.id' (ComputableInPolyTime.const (0, 1)) hstep
    (B := fun l => 4 * (encTokList l).length + 10)
    ((PolyBounded.self.mul (.const 4)).add (.const 10) |>.mono fun _ => by ring_nf; omega)
    (fun l i _ => by
      have ⟨h1, h2⟩ := subLenStep_bound (l.take i)
      have hlen : (l.take i).length ≤ (encTokList l).length := by
        rw [List.length_take]
        exact (Nat.min_le_right _ _).trans (length_le_length_encList encTok l)
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate]
      omega)
  exact (ComputableInPolyTime.fst encUnary encUnary).comp hfold

private theorem computableInPolyTime_dedupTokLists :
    ComputableInPolyTime dedupTokLists (encList encTokList) (encList encTokList) := by
  unfold dedupTokLists
  have hfilt : ComputableInPolyTime
      (fun l : List (List (ℕ × ℕ)) =>
        (List.range l.length).filter fun i =>
          !(l.take i).any fun x => decide (x = l.getD i []))
      (encList encTokList) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (by polytime) ?_
    refine ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput (by polytime) ?_)
    exact ComputableInPolyTime.decide_eq' (encB := encTokList)
      (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) [])
  exact ComputableInPolyTime.mapWithInput hfilt
    (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) [])

private theorem computableInPolyTime_rawSubToks :
    ComputableInPolyTime rawSubToks encTokList (encList encTokList) := by
  unfold rawSubToks
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  have hdrop : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1.drop p.2)
      (encPair encTokList encUnary) encTokList := by polytime
  exact ComputableInPolyTime.listTakeWithInput hdrop (computableInPolyTime_subLen.comp hdrop)

private theorem computableInPolyTime_posToks :
    ComputableInPolyTime posToks encTokList (encList encTokList) := by
  unfold posToks
  refine computableInPolyTime_dedupTokLists.comp
    (ComputableInPolyTime.filterWithInput computableInPolyTime_rawSubToks ?_)
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_eq' (encB := encNat)
      (computableInPolyTime_headFst.comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const 1))

private theorem idxOf_decidableEq_eq (l : List (List (ℕ × ℕ))) (x : List (ℕ × ℕ)) :
    @List.idxOf (List (ℕ × ℕ)) instBEqOfDecidableEq x l = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.idxOf_cons]
    have hb : (@BEq.beq _ instBEqOfDecidableEq a x) = (a == x) := by
      by_cases h : a = x <;> simp [h]
    rw [hb, ih]

private theorem computableInPolyTime_clToks :
    ComputableInPolyTime clToks encTokList (encList encTokList) := by
  unfold clToks
  have hmap : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => (posToks l).map fun t => (1, 0) :: t)
      encTokList (encList encTokList) :=
    ComputableInPolyTime.mapWithInput (encB := encTokList) computableInPolyTime_posToks
      (ComputableInPolyTime.cons' (encA := encTok)
        (ComputableInPolyTime.const (1, 0)) (ComputableInPolyTime.snd encTokList encTokList))
  exact ComputableInPolyTime.listAppend' (encA := encTokList) computableInPolyTime_posToks hmap

private theorem computableInPolyTime_peToks :
    ComputableInPolyTime peToks encTokList (encList encTokList) := by
  unfold peToks
  refine computableInPolyTime_dedupTokLists.comp ?_
  have htag (k : ℕ) : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => (clToks l).map fun t => (k, 0) :: t)
      encTokList (encList encTokList) :=
    ComputableInPolyTime.mapWithInput (encB := encTokList) computableInPolyTime_clToks
      (ComputableInPolyTime.cons' (encA := encTok)
        (ComputableInPolyTime.const (k, 0)) (ComputableInPolyTime.snd encTokList encTokList))
  exact ComputableInPolyTime.listAppend' (encA := encTokList)
    (ComputableInPolyTime.listAppend' (encA := encTokList)
      (ComputableInPolyTime.listAppend' (encA := encTokList)
        computableInPolyTime_posToks (htag 3)) (htag 4)) (htag 5)

private theorem computableInPolyTime_signedIdx :
    ComputableInPolyTime (fun p : List (List (ℕ × ℕ)) × List (ℕ × ℕ) => signedIdx p.1 p.2)
      (encPair (encList encTokList) encTokList) encUnary := by
  unfold signedIdx
  have hc : ComputableInPolyTime
      (fun p : List (List (ℕ × ℕ)) × List (ℕ × ℕ) => decide ((p.2.headD (0, 0)).1 = 1))
      (encPair (encList encTokList) encTokList) encBool :=
    ComputableInPolyTime.decide_eq' (encB := encNat)
      (computableInPolyTime_headFst.comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const 1)
  have hlen : ComputableInPolyTime
      (fun p : List (List (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.length)
      (encPair (encList encTokList) encTokList) encUnary :=
    (ComputableInPolyTime.length (enc := encTokList) (encL := encList encTokList)).comp
      (ComputableInPolyTime.fst _ _)
  have hdrop : ComputableInPolyTime
      (fun p : List (List (ℕ × ℕ)) × List (ℕ × ℕ) => p.2.drop 1)
      (encPair (encList encTokList) encTokList) encTokList := by polytime
  have hidx1 : ComputableInPolyTime
      (fun p : List (List (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.idxOf (p.2.drop 1))
      (encPair (encList encTokList) encTokList) encUnary :=
    (ComputableInPolyTime.idxOfWithInput (encA := encTokList)
      (ComputableInPolyTime.fst _ _) hdrop).of_enc_eq fun p => by
        rw [idxOf_decidableEq_eq]
  have ht : ComputableInPolyTime
      (fun p : List (List (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.length + p.1.idxOf (p.2.drop 1))
      (encPair (encList encTokList) encTokList) encUnary :=
    ComputableInPolyTime.unary_add.comp (hlen.prod hidx1)
  have hf : ComputableInPolyTime
      (fun p : List (List (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.idxOf p.2)
      (encPair (encList encTokList) encTokList) encUnary :=
    (ComputableInPolyTime.idxOfWithInput (encA := encTokList)
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)).of_enc_eq fun p => by
        rw [idxOf_decidableEq_eq]
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hc ht hf

private theorem length_encList_le_of_forall {α : Type*} (enc : α ↪ List Bool) (l : List α) (k : ℕ)
    (h : ∀ x ∈ l, (enc x).length ≤ k) :
    (encList enc l).length ≤ l.length * (2 * k + 1) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (List.mem_cons_self ..)
    have htl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [length_encList, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul] at htl ⊢
    omega

private theorem computableInPolyTime_pow2List :
    ComputableInPolyTime pow2List encUnary (encList encNat) := by
  unfold pow2List
  have hstep : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => pow2Step p.1 p.2)
      (encPair (encPair (encList encNat) encNat) encUnary) (encPair (encList encNat) encNat) := by
    unfold pow2Step
    have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1 ++ [p.1.2])
        (encPair (encPair (encList encNat) encNat) encUnary) (encList encNat) :=
      ComputableInPolyTime.listAppend' (encA := encNat) (by polytime)
        (ComputableInPolyTime.cons' (encA := encNat) (by polytime) (ComputableInPolyTime.const []))
    have hcur : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2)
        (encPair (encPair (encList encNat) encNat) encUnary) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => 2 * p.1.2)
        (encPair (encPair (encList encNat) encNat) encUnary) encNat :=
      (ComputableInDegree.natAdd.computableInPolyTime.comp (hcur.prod hcur)).of_enc_eq fun p => by
        simp [Nat.two_mul]
    exact hl.prod hr
  have hrange : ComputableInPolyTime (fun m : ℕ => List.range (m + 1))
      encUnary (encList encUnary) := by polytime
  have hfold := ComputableInPolyTime.foldl'
    (encA := encUnary) (encB := encPair (encList encNat) encNat) (encL := encList encUnary)
    hrange (ComputableInPolyTime.const ([], 1)) hstep
    (B := fun m => 2 * ((m + 1) * (2 * (m + 3) + 1)) + 1 + (m + 3))
    (by
      have h1 : PolyBounded (fun m : ℕ => (encUnary m).length) (fun m => m + 1) :=
        PolyBounded.self.add (.const 1) |>.mono fun _ => by simp [encUnary_apply]
      have h2 : PolyBounded (fun m : ℕ => (encUnary m).length) (fun m => m + 3) :=
        PolyBounded.self.add (.const 3) |>.mono fun _ => by simp [encUnary_apply]
      exact ((((h1.mul ((h2.mul (.const 2)).add (.const 1))).mul (.const 2)).add (.const 1)).add
        h2).mono fun m => by ring_nf; omega)
    (fun m i hi => by
      simp only [List.length_range] at hi
      rw [foldl_pow2Step, List.nil_append, List.length_take, List.length_range,
        Nat.min_eq_left hi, Nat.one_mul]
      have hpow_len : ∀ j ≤ m + 1, (encNat (2 ^ j)).length ≤ m + 3 := fun j hj => by
        rw [length_encNat_eq_size]
        exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (by omega))
      have hlist_len :
          (encList encNat ((List.range i).map fun j => 1 * 2 ^ j)).length ≤
            (m + 1) * (2 * (m + 3) + 1) := by
        refine (length_encList_le_of_forall encNat _ (m + 3) fun x hx => ?_).trans ?_
        · simp only [List.mem_map, List.mem_range] at hx
          obtain ⟨j, hj, rfl⟩ := hx; simpa using hpow_len j (by omega)
        · simp only [List.length_map, List.length_range]; exact Nat.mul_le_mul_right _ hi
      rw [length_encPair]; dsimp only; have hlast := hpow_len i hi; omega)
  exact (ComputableInPolyTime.fst (encList encNat) encNat).comp hfold

private theorem computableInPolyTime_peLen_unary :
    ComputableInPolyTime (fun l : List (ℕ × ℕ) => (peToks l).length) encTokList encUnary :=
  (ComputableInPolyTime.length (enc := encTokList) (encL := encList encTokList)).comp
    computableInPolyTime_peToks

private theorem computableInPolyTime_orMap (isRight : Bool) :
    ComputableInPolyTime
      (fun l : List (ℕ × ℕ) =>
        (peToks l).map fun t =>
          if (t.headD (0, 0)).1 = 2 then
            let rest := t.drop 1
            signedIdx (peToks l) (if isRight then rest.drop (subLen rest)
              else rest.take (subLen rest))
          else 2 * (peToks l).length)
      encTokList (encList encNat) := by
  refine ComputableInPolyTime.mapWithInput computableInPolyTime_peToks
    (ComputableInPolyTime.unary_to_binary.comp ?_)
  have hc : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => decide ((p.2.headD (0, 0)).1 = 2))
      (encPair encTokList encTokList) encBool :=
    ComputableInPolyTime.decide_eq' (encB := encNat)
      (computableInPolyTime_headFst.comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const 2)
  have hrest : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => p.2.drop 1)
      (encPair encTokList encTokList) encTokList := by polytime
  have hslice : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) =>
        if isRight then (p.2.drop 1).drop (subLen (p.2.drop 1))
        else (p.2.drop 1).take (subLen (p.2.drop 1)))
      (encPair encTokList encTokList) encTokList := by
    cases isRight
    · exact (ComputableInPolyTime.listTakeWithInput hrest
        (computableInPolyTime_subLen.comp hrest)).of_enc_eq fun _ => rfl
    · exact (ComputableInPolyTime.listDropWithInput hrest
        (computableInPolyTime_subLen.comp hrest)).of_enc_eq fun _ => rfl
  have ht := computableInPolyTime_signedIdx.comp
    ((computableInPolyTime_peToks.comp (ComputableInPolyTime.fst _ _)).prod hslice)
  have hf : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => 2 * (peToks p.1).length)
      (encPair encTokList encTokList) encUnary :=
    (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encIn := encPair encTokList encTokList)
        (encOut := encUnary) 2).prod
        (computableInPolyTime_peLen_unary.comp
          (ComputableInPolyTime.fst encTokList encTokList)))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.ite hc ht hf).of_enc_eq fun p => by
    dsimp only [Function.comp_apply]
    by_cases h : (p.2.headD (0, 0)).1 = 2
    · simp only [h, decide_true, ↓reduceDIte, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

private theorem computableInPolyTime_peToks_fst :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => peToks p.1)
      (encPair encTokList encTokList) (encList encTokList) :=
  (computableInPolyTime_peToks.comp (ComputableInPolyTime.fst encTokList encTokList)).of_enc_eq
    fun _ => congrArg (encList encTokList) rfl

private theorem computableInPolyTime_obs :
    ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => (clToks l).map fun t => signedIdx (peToks l) t)
      encTokList (encList encNat) :=
  ComputableInPolyTime.mapWithInput (encB := encNat) computableInPolyTime_clToks
    ((ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_signedIdx.comp
        (computableInPolyTime_peToks_fst.prod
          (ComputableInPolyTime.snd encTokList encTokList)))).of_enc_eq
      (g := fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => signedIdx (peToks p.1) p.2)
      fun _ => congrArg encNat rfl)

private theorem computableInPolyTime_req (tag : ℕ) :
    ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => (clToks l).map fun t => (peToks l).idxOf ((tag, 0) :: t))
      encTokList (encList encNat) := by
  have hidx : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => (peToks p.1).idxOf ((tag, 0) :: p.2))
      (encPair encTokList encTokList) encUnary :=
    (ComputableInPolyTime.idxOfWithInput (encA := encTokList) computableInPolyTime_peToks_fst
      (ComputableInPolyTime.cons' (encA := encTok) (ComputableInPolyTime.const (tag, 0))
        (ComputableInPolyTime.snd encTokList encTokList))).of_enc_eq fun p => by
          rw [idxOf_decidableEq_eq]
  exact ComputableInPolyTime.mapWithInput (encB := encNat) computableInPolyTime_clToks
    ((ComputableInPolyTime.unary_to_binary.comp hidx).of_enc_eq
      (g := fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => (peToks p.1).idxOf ((tag, 0) :: p.2))
      fun _ => congrArg encNat rfl)

private theorem computableInPolyTime_compileClosureToks :
    ComputableInPolyTime compileClosureToks encTokList encClosureTable := by
  have hm := (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_peLen_unary).of_enc_eq
    (g := fun l : List (ℕ × ℕ) => (peToks l).length) fun _ => congrArg encNat rfl
  have hnumCl := (ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encTokList) (encL := encList encTokList)).comp
      computableInPolyTime_clToks)).of_enc_eq
    (g := fun l : List (ℕ × ℕ) => (clToks l).length) fun _ => congrArg encNat rfl
  have hphi := (ComputableInPolyTime.unary_to_binary.comp
    (computableInPolyTime_signedIdx.comp
      (computableInPolyTime_peToks.prod ComputableInPolyTime.id'))).of_enc_eq
    (g := fun l : List (ℕ × ℕ) => signedIdx (peToks l) l) fun _ => congrArg encNat rfl
  have hpow2 := (computableInPolyTime_pow2List.comp computableInPolyTime_peLen_unary).of_enc_eq
    (g := fun l : List (ℕ × ℕ) => pow2List (peToks l).length) fun _ =>
      congrArg (encList encNat) rfl
  have horL := (computableInPolyTime_orMap false).of_enc_eq
    (g := fun l => (peToks l).map fun t =>
      if (t.headD (0, 0)).1 = 2 then
        let rest := t.drop 1
        signedIdx (peToks l) (rest.take (subLen rest))
      else 2 * (peToks l).length) fun _ =>
    congrArg (encList encNat) (List.map_congr_left fun _ _ => by simp)
  have horR := (computableInPolyTime_orMap true).of_enc_eq
    (g := fun l => (peToks l).map fun t =>
      if (t.headD (0, 0)).1 = 2 then
        let rest := t.drop 1
        signedIdx (peToks l) (rest.drop (subLen rest))
      else 2 * (peToks l).length) fun _ =>
    congrArg (encList encNat) (List.map_congr_left fun _ _ => by simp)
  have hall := encClosureTable_mk_polyTime hm hnumCl hphi hpow2 horL horR
    computableInPolyTime_obs (computableInPolyTime_req 3) (computableInPolyTime_req 4)
    (computableInPolyTime_req 5)
  exact hall.of_enc_eq fun l => congrArg encClosureTable (by dsimp only [compileClosureToks])

/-- `compileClosure : Formula ℕ → ClosureTable` is computable in polynomial time. -/
theorem computableInPolyTime_compileClosure :
    ComputableInPolyTime compileClosure encFormula encClosureTable :=
  computableInPolyTime_compileClosureToks.comp
    (computableInPolyTime_normPolish.comp computableInPolyTime_toPolish)

end Papers.arxiv_0912_3429
