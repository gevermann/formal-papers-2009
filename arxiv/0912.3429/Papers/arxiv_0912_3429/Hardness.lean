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

public import Papers.arxiv_0912_3429.TilingHardness
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison

/-!
# EXPSPACE-Hardness of `ABB` Satisfiability over `ℕ`

This module formalizes Lemma `lemma:hardness` (Section 4 of Montanari, Puppis, Sala, and
Sciavicco, `arXiv:0912.3429`): a polynomial-time many-one reduction from the exponential-corridor
tiling problem (`ExpCorridorTiling`) to the satisfiability problem for `ABB` (`ABBSat`), using
only the `AB` fragment (`⟨A⟩` and `⟨B⟩`).

Combined with `expCorridorTiling_expspaceHard`, this establishes unconditional `EXPSPACE`-hardness
of `ABBSat` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_0912_3429.tilingToFormula`: polynomial-time reduction mapping an instance
  `T : TilingInstance` to an `AB`-fragment formula `Formula ℕ`.

## Main results

* `Papers.arxiv_0912_3429.tilingToFormula_mem_abbSat_iff`:
  `tilingToFormula T ∈ ABBSat ↔ T ∈ ExpCorridorTiling`.
* `Papers.arxiv_0912_3429.hardness_reduction` (Lemma `lemma:hardness`):
  `Cslib.Complexity.PolyTimeReducible encTiling encFormula ExpCorridorTiling ABBSat`.
* `Papers.arxiv_0912_3429.abbSat_expspaceHard`:
  `Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE encFormula ABBSat`.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing.MultiTapeTM Cslib.Complexity

/-! ### `AB`-fragment formula combinators -/

/-- Big conjunction `⋀ l`, empty list yielding `⊤`. -/
def bigAnd (l : List (Formula ℕ)) : Formula ℕ :=
  l.foldr Formula.and (Formula.top 0)

/-- Big disjunction `⋁ l`, empty list yielding `⊥`. -/
def bigOr (l : List (Formula ℕ)) : Formula ℕ :=
  l.foldr Formula.or (Formula.bot 0)

theorem sat_bigAnd_iff {N : ℕ∞} (S : IntervalStructure ℕ N) (I : Interval N)
    (l : List (Formula ℕ)) :
    S.Sat I (bigAnd l) ↔ ∀ ψ ∈ l, S.Sat I ψ := by
  induction l with
  | nil => simp [bigAnd]
  | cons ψ tl ih =>
    simp only [bigAnd, List.foldr_cons, IntervalStructure.sat_and, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

theorem sat_bigOr_iff {N : ℕ∞} (S : IntervalStructure ℕ N) (I : Interval N)
    (l : List (Formula ℕ)) :
    S.Sat I (bigOr l) ↔ ∃ ψ ∈ l, S.Sat I ψ := by
  induction l with
  | nil => simp [bigOr]
  | cons ψ tl ih =>
    simp only [bigOr, List.foldr_cons, IntervalStructure.sat_or, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

/-- Unit-interval test `[B] ⊥`. -/
def fUnit : Formula ℕ := Formula.box .B (Formula.bot 0)

/-- `⟨A⟩ (unit ∧ ψ)`: holds at `[a, b]` iff `b + 1 < N` and `[b, b + 1] ⊨ ψ`. -/
def fNextUnit (ψ : Formula ℕ) : Formula ℕ := Formula.diamond .A (Formula.and fUnit ψ)

/-- `(unit ∧ ψ) ∨ ⟨B⟩ (unit ∧ ψ)`: holds at `[a, b]` iff `[a, a + 1] ⊨ ψ`. -/
def fFirstUnit (ψ : Formula ℕ) : Formula ℕ :=
  Formula.or (Formula.and fUnit ψ) (Formula.diamond .B (Formula.and fUnit ψ))

/-- `[A] ψ ∧ [A][A] ψ`: holds at `[x₀, u₀]` iff every `[a, b]` with `u₀ ≤ a < b` satisfies `ψ`. -/
def fAlwaysAfter (ψ : Formula ℕ) : Formula ℕ :=
  Formula.and (Formula.box .A ψ) (Formula.box .A (Formula.box .A ψ))

private theorem sat_fUnit_iff {N : ℕ∞} (S : IntervalStructure ℕ N) (I : Interval N) :
    S.Sat I fUnit ↔ I.right = I.left + 1 :=
  S.sat_boxB_bot_iff 0 I

private theorem sat_fNextUnit_inf_iff (S : IntervalStructure ℕ (⊤ : ℕ∞)) (I : Interval (⊤ : ℕ∞))
    (ψ : Formula ℕ) :
    S.Sat I (fNextUnit ψ) ↔
      S.Sat (Interval.mkInf I.right (I.right + 1) (Nat.lt_succ_self _)) ψ := by
  simp only [fNextUnit, IntervalStructure.sat_diamond, IntervalStructure.sat_and, sat_fUnit_iff,
    Interval.rel_A, Interval.relA_iff]
  constructor
  · rintro ⟨J, hIJ, hJunit, hJψ⟩
    have hJeq : J = Interval.mkInf I.right (I.right + 1) (Nat.lt_succ_self _) := by
      ext
      · exact hIJ.symm
      · simp only [Interval.mkInf_right]; omega
    exact hJeq ▸ hJψ
  · intro hψ
    exact ⟨Interval.mkInf I.right (I.right + 1) (Nat.lt_succ_self _), rfl, rfl, hψ⟩

private theorem sat_fFirstUnit_inf_iff (S : IntervalStructure ℕ (⊤ : ℕ∞)) (I : Interval (⊤ : ℕ∞))
    (ψ : Formula ℕ) :
    S.Sat I (fFirstUnit ψ) ↔ S.Sat (Interval.mkInf I.left (I.left + 1) (Nat.lt_succ_self _)) ψ := by
  simp only [fFirstUnit, IntervalStructure.sat_or, IntervalStructure.sat_and,
    IntervalStructure.sat_diamond, sat_fUnit_iff, Interval.rel_B, Interval.relB_iff]
  constructor
  · rintro (⟨hIunit, hIψ⟩ | ⟨J, ⟨hL, _⟩, hJunit, hJψ⟩)
    · have hIeq : I = Interval.mkInf I.left (I.left + 1) (Nat.lt_succ_self _) := by
        ext
        · rfl
        · simp only [Interval.mkInf_right]; exact hIunit
      exact hIeq ▸ hIψ
    · have hJeq : J = Interval.mkInf I.left (I.left + 1) (Nat.lt_succ_self _) := by
        ext
        · exact hL.symm
        · simp only [Interval.mkInf_right]; omega
      exact hJeq ▸ hJψ
  · intro hψ
    have hlt := I.lt
    by_cases h1 : I.right = I.left + 1
    · left
      have hIeq : I = Interval.mkInf I.left (I.left + 1) (Nat.lt_succ_self _) := by
        ext
        · rfl
        · simp only [Interval.mkInf_right]; exact h1
      exact ⟨h1, hIeq.symm ▸ hψ⟩
    · right
      refine ⟨Interval.mkInf I.left (I.left + 1) (Nat.lt_succ_self _),
        ⟨rfl, by simp only [Interval.mkInf_right]; omega⟩, rfl, hψ⟩

private theorem sat_fAlwaysAfter_inf_iff (S : IntervalStructure ℕ (⊤ : ℕ∞)) (I₀ : Interval (⊤ : ℕ∞))
    (ψ : Formula ℕ) :
    S.Sat I₀ (fAlwaysAfter ψ) ↔
      ∀ (a b : ℕ) (hab : a < b), I₀.right ≤ a → S.Sat (Interval.mkInf a b hab) ψ := by
  simp only [fAlwaysAfter, IntervalStructure.sat_and, IntervalStructure.sat_box, Interval.rel_A,
    Interval.relA_iff]
  constructor
  · rintro ⟨h1, h2⟩ a b hab hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h1 (Interval.mkInf I₀.right b hab) rfl
    · exact h2 (Interval.mkInf I₀.right a hlt) rfl (Interval.mkInf a b hab) rfl
  · intro hall
    refine ⟨fun J hJ => ?_, fun J hJ K hK => ?_⟩
    · have heq : J = Interval.mkInf J.left J.right J.lt := by ext <;> rfl
      rw [heq]
      exact hall J.left J.right J.lt (by omega)
    · have heq : K = Interval.mkInf K.left K.right K.lt := by ext <;> rfl
      rw [heq]
      have := J.lt
      exact hall K.left K.right K.lt (by omega)

/-! ### Construction of `tilingToFormula` -/

/-- Valid horizontal successors of tile `u₁` (`< m`) in `T.horiz`. -/
private def hSuccs (T : TilingInstance) (u₁ : ℕ) : List ℕ :=
  (T.horiz.filter fun p => p.1 == u₁ && decide (p.2 < T.numTiles)).map Prod.snd

/-- Valid vertical successors of tile `u₁` (`< m`) in `T.vert`. -/
private def vSuccs (T : TilingInstance) (u₁ : ℕ) : List ℕ :=
  (T.vert.filter fun p => p.1 == u₁ && decide (p.2 < T.numTiles)).map Prod.snd

/-- All-zeros test on the `n`-bit row counter (variables `m, …, m + n - 1`). -/
private def fIsZero (m n : ℕ) : Formula ℕ :=
  bigAnd ((List.range n).map fun i => Formula.neg (Formula.atom (m + i)))

/-- All-ones test on the `n`-bit row counter (variables `m, …, m + n - 1`). -/
private def fIsTop (m n : ℕ) : Formula ℕ :=
  bigAnd ((List.range n).map fun i => Formula.atom (m + i))

/-- Carry-in into bit `i`: all lower bits `0, …, i - 1` are true. -/
private def fCarryIn (m i : ℕ) : Formula ℕ :=
  bigAnd ((List.range i).map fun j => Formula.atom (m + j))

/-- Single-bit increment rule for bit `i` of the `n`-bit row counter. -/
private def fBitStep (m i : ℕ) : Formula ℕ :=
  let c := fCarryIn m i
  let b := Formula.atom (m + i)
  Formula.and
    (Formula.and
      (Formula.imp (Formula.and c b) (fNextUnit (Formula.neg b)))
      (Formula.imp (Formula.and c (Formula.neg b)) (fNextUnit b)))
    (Formula.and
      (Formula.imp (Formula.and (Formula.neg c) b) (fNextUnit b))
      (Formula.imp (Formula.and (Formula.neg c) (Formula.neg b)) (fNextUnit (Formula.neg b))))

/-- Same `n`-bit row counter on the first unit subinterval and the next unit interval. -/
private def fSameRow (m n : ℕ) : Formula ℕ :=
  bigAnd ((List.range n).map fun i =>
    let b := Formula.atom (m + i)
    Formula.or
      (Formula.and (fFirstUnit b) (fNextUnit b))
      (Formula.and (fFirstUnit (Formula.neg b)) (fNextUnit (Formula.neg b))))

/-- Exact distance `2^n` characterization: `sameRow ∧ [B] ¬sameRow`. -/
private def fDist2n (m n : ℕ) : Formula ℕ :=
  Formula.and (fSameRow m n) (Formula.box .B (Formula.neg (fSameRow m n)))

/-- The `AB`-fragment reduction from `ExpCorridorTiling` to `ABBSat` (Lemma `lemma:hardness`). -/
def tilingToFormula (T : TilingInstance) : Formula ℕ :=
  let m := T.numTiles
  let n := T.heightExp
  if decide (0 < m) && decide (T.bottomTile < m) && decide (T.topTile < m) && decide (0 < n) then
    let fInf :=
      Formula.and (Formula.diamond .A (Formula.top 0))
        (fAlwaysAfter (Formula.diamond .A (Formula.top 0)))
    let fCntInit := fNextUnit (fIsZero m n)
    let fCntStep := fAlwaysAfter (Formula.imp fUnit (bigAnd ((List.range n).map (fBitStep m))))
    let fAtLeastOne := bigOr ((List.range m).map Formula.atom)
    let fAtMostOne :=
      bigAnd ((List.range m).flatMap fun u₁ =>
        (List.range m).flatMap fun u₂ =>
          if u₁ < u₂ then [Formula.neg (Formula.and (Formula.atom u₁) (Formula.atom u₂))]
          else [])
    let fUniqTile := fAlwaysAfter (Formula.imp fUnit (Formula.and fAtLeastOne fAtMostOne))
    let fBotTop :=
      fAlwaysAfter (Formula.imp fUnit
        (Formula.and
          (Formula.imp (fIsZero m n) (Formula.atom T.bottomTile))
          (Formula.imp (fIsTop m n) (Formula.atom T.topTile))))
    let fVert :=
      fAlwaysAfter (Formula.imp (Formula.and fUnit (Formula.neg (fIsTop m n)))
        (bigAnd ((List.range m).map fun u₁ =>
          Formula.imp (Formula.atom u₁)
            (fNextUnit (bigOr ((vSuccs T u₁).map Formula.atom))))))
    let fHoriz :=
      fAlwaysAfter (Formula.imp (fDist2n m n)
        (bigAnd ((List.range m).map fun u₁ =>
          Formula.imp (fFirstUnit (Formula.atom u₁))
            (fNextUnit (bigOr ((hSuccs T u₁).map Formula.atom))))))
    bigAnd [fInf, fCntInit, fCntStep, fUniqTile, fBotTop, fVert, fHoriz]
  else
    Formula.bot 0

/-! ### Polynomial-time computability of `tilingToFormula` -/

private abbrev TokList := List (ℕ × ℕ)
private abbrev encTokList : TokList ↪ List Bool := encList (encPair encNat encNat)

private def pNeg (l : TokList) : TokList := (1, 0) :: l
private def pOr (l₁ l₂ : TokList) : TokList := (2, 0) :: (l₁ ++ l₂)
private def pAnd (l₁ l₂ : TokList) : TokList := pNeg (pOr (pNeg l₁) (pNeg l₂))
private def pImp (l₁ l₂ : TokList) : TokList := pOr (pNeg l₁) l₂
private def pDiaA (l : TokList) : TokList := (3, 0) :: l
private def pDiaB (l : TokList) : TokList := (4, 0) :: l
private def pBoxA (l : TokList) : TokList := pNeg (pDiaA (pNeg l))
private def pBoxB (l : TokList) : TokList := pNeg (pDiaB (pNeg l))
private def pBigAnd (ls : List TokList) : TokList :=
  ls.flatMap (fun l => [(1, 0), (2, 0), (1, 0)] ++ l ++ [(1, 0)]) ++ toPolish (Formula.top 0)
private def pBigOr (ls : List TokList) : TokList :=
  ls.flatMap (fun l => (2, 0) :: l) ++ toPolish (Formula.bot 0)

private theorem toPolish_and (φ₁ φ₂ : Formula ℕ) :
    toPolish (Formula.and φ₁ φ₂) = pAnd (toPolish φ₁) (toPolish φ₂) := by
  rw [Formula.and_eq]; simp [pAnd, pNeg, pOr, toPolish_neg, toPolish_or]

private theorem toPolish_imp (φ₁ φ₂ : Formula ℕ) :
    toPolish (Formula.imp φ₁ φ₂) = pImp (toPolish φ₁) (toPolish φ₂) := by
  rw [Formula.imp_eq]; simp [pImp, pNeg, pOr, toPolish_neg, toPolish_or]

private theorem toPolish_boxA (φ : Formula ℕ) :
    toPolish (Formula.box .A φ) = pBoxA (toPolish φ) := by
  rw [Formula.box_eq]; simp [pBoxA, pNeg, pDiaA, toPolish_neg, toPolish_diamondA]

private theorem toPolish_boxB (φ : Formula ℕ) :
    toPolish (Formula.box .B φ) = pBoxB (toPolish φ) := by
  rw [Formula.box_eq]; simp [pBoxB, pNeg, pDiaB, toPolish_neg, toPolish_diamondB]

private theorem toPolish_bigAnd (l : List (Formula ℕ)) :
    toPolish (bigAnd l) = pBigAnd (l.map toPolish) := by
  induction l with
  | nil => rfl
  | cons ψ tl ih =>
    rw [bigAnd, List.foldr_cons, toPolish_and, show tl.foldr Formula.and (Formula.top 0) =
      bigAnd tl from rfl, ih]
    simp [pBigAnd, pAnd, pNeg, pOr]

private theorem toPolish_bigOr (l : List (Formula ℕ)) :
    toPolish (bigOr l) = pBigOr (l.map toPolish) := by
  induction l with
  | nil => rfl
  | cons ψ tl ih =>
    rw [bigOr, List.foldr_cons, toPolish_or, show tl.foldr Formula.or (Formula.bot 0) =
      bigOr tl from rfl, ih]
    simp [pBigOr]

private theorem pt_natLt {γ : Type} {e : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => decide (f x < g x)) e encBool :=
  ComputableInDegree.natLt.computableInPolyTime.comp (hf.prod hg)

private theorem pt_pNeg {γ : Type} {e : γ ↪ List Bool} {f : γ → TokList}
    (hf : ComputableInPolyTime f e encTokList) :
    ComputableInPolyTime (fun x => pNeg (f x)) e encTokList :=
  ComputableInPolyTime.cons' (encA := encPair encNat encNat) (ComputableInPolyTime.const (1, 0)) hf

private theorem pt_pOr {γ : Type} {e : γ ↪ List Bool} {f g : γ → TokList}
    (hf : ComputableInPolyTime f e encTokList) (hg : ComputableInPolyTime g e encTokList) :
    ComputableInPolyTime (fun x => pOr (f x) (g x)) e encTokList :=
  ComputableInPolyTime.cons' (encA := encPair encNat encNat) (ComputableInPolyTime.const (2, 0))
    (ComputableInPolyTime.listAppend' (encA := encPair encNat encNat) hf hg)

private theorem pt_pAnd {γ : Type} {e : γ ↪ List Bool} {f g : γ → TokList}
    (hf : ComputableInPolyTime f e encTokList) (hg : ComputableInPolyTime g e encTokList) :
    ComputableInPolyTime (fun x => pAnd (f x) (g x)) e encTokList :=
  pt_pNeg (pt_pOr (pt_pNeg hf) (pt_pNeg hg))

private theorem pt_pImp {γ : Type} {e : γ ↪ List Bool} {f g : γ → TokList}
    (hf : ComputableInPolyTime f e encTokList) (hg : ComputableInPolyTime g e encTokList) :
    ComputableInPolyTime (fun x => pImp (f x) (g x)) e encTokList :=
  pt_pOr (pt_pNeg hf) hg

private theorem pt_pDiaA {γ : Type} {e : γ ↪ List Bool} {f : γ → TokList}
    (hf : ComputableInPolyTime f e encTokList) :
    ComputableInPolyTime (fun x => pDiaA (f x)) e encTokList :=
  ComputableInPolyTime.cons' (encA := encPair encNat encNat) (ComputableInPolyTime.const (3, 0)) hf

private theorem pt_pDiaB {γ : Type} {e : γ ↪ List Bool} {f : γ → TokList}
    (hf : ComputableInPolyTime f e encTokList) :
    ComputableInPolyTime (fun x => pDiaB (f x)) e encTokList :=
  ComputableInPolyTime.cons' (encA := encPair encNat encNat) (ComputableInPolyTime.const (4, 0)) hf

private theorem pt_pBoxA {γ : Type} {e : γ ↪ List Bool} {f : γ → TokList}
    (hf : ComputableInPolyTime f e encTokList) :
    ComputableInPolyTime (fun x => pBoxA (f x)) e encTokList :=
  pt_pNeg (pt_pDiaA (pt_pNeg hf))

private theorem pt_pBoxB {γ : Type} {e : γ ↪ List Bool} {f : γ → TokList}
    (hf : ComputableInPolyTime f e encTokList) :
    ComputableInPolyTime (fun x => pBoxB (f x)) e encTokList :=
  pt_pNeg (pt_pDiaB (pt_pNeg hf))

private theorem pt_pNextUnit {γ : Type} {e : γ ↪ List Bool} {f : γ → Formula ℕ}
    (hf : ComputableInPolyTime (fun x => toPolish (f x)) e encTokList) :
    ComputableInPolyTime (fun x => toPolish (fNextUnit (f x))) e encTokList := by
  have h : (fun x => toPolish (fNextUnit (f x))) =
      fun x => pDiaA (pAnd (toPolish fUnit) (toPolish (f x))) := by
    funext x; simp [fNextUnit, toPolish_diamondA, toPolish_and, pDiaA]
  rw [h]
  exact pt_pDiaA (pt_pAnd (ComputableInPolyTime.const _) hf)

private theorem pt_pFirstUnit {γ : Type} {e : γ ↪ List Bool} {f : γ → Formula ℕ}
    (hf : ComputableInPolyTime (fun x => toPolish (f x)) e encTokList) :
    ComputableInPolyTime (fun x => toPolish (fFirstUnit (f x))) e encTokList := by
  have h : (fun x => toPolish (fFirstUnit (f x))) =
      fun x => pOr (pAnd (toPolish fUnit) (toPolish (f x)))
        (pDiaB (pAnd (toPolish fUnit) (toPolish (f x)))) := by
    funext x; simp [fFirstUnit, toPolish_or, toPolish_and, toPolish_diamondB, pOr, pDiaB]
  rw [h]
  exact pt_pOr (pt_pAnd (ComputableInPolyTime.const _) hf)
    (pt_pDiaB (pt_pAnd (ComputableInPolyTime.const _) hf))

private theorem pt_pAlwaysAfter {γ : Type} {e : γ ↪ List Bool} {f : γ → Formula ℕ}
    (hf : ComputableInPolyTime (fun x => toPolish (f x)) e encTokList) :
    ComputableInPolyTime (fun x => toPolish (fAlwaysAfter (f x))) e encTokList := by
  have h : (fun x => toPolish (fAlwaysAfter (f x))) =
      fun x => pAnd (pBoxA (toPolish (f x))) (pBoxA (pBoxA (toPolish (f x)))) := by
    funext x; simp [fAlwaysAfter, toPolish_and, toPolish_boxA]
  rw [h]
  exact pt_pAnd (pt_pBoxA hf) (pt_pBoxA (pt_pBoxA hf))

private theorem pt_bigAnd_map {γ α : Type} {e : γ ↪ List Bool} {ea : α ↪ List Bool}
    {ls : γ → List α} {f : γ → α → Formula ℕ}
    (hls : ComputableInPolyTime ls e (encList ea))
    (hf : ComputableInPolyTime (fun p : γ × α => toPolish (f p.1 p.2)) (encPair e ea) encTokList) :
    ComputableInPolyTime (fun x => toPolish (bigAnd ((ls x).map (f x)))) e encTokList := by
  have heq : (fun x => toPolish (bigAnd ((ls x).map (f x)))) =
      fun x => ((ls x).flatMap fun a =>
        [(1, 0), (2, 0), (1, 0)] ++ toPolish (f x a) ++ [(1, 0)]) ++ toPolish (Formula.top 0) := by
    funext x
    rw [toPolish_bigAnd, pBigAnd, List.map_map, List.flatMap_map]
    rfl
  rw [heq]
  have hstep : ComputableInPolyTime
      (fun p : γ × α => [(1, 0), (2, 0), (1, 0)] ++ toPolish (f p.1 p.2) ++ [(1, 0)])
      (encPair e ea) encTokList :=
    ComputableInPolyTime.listAppend' (encA := encPair encNat encNat)
      (ComputableInPolyTime.listAppend' (encA := encPair encNat encNat)
        (ComputableInPolyTime.const _) hf)
      (ComputableInPolyTime.const _)
  exact ComputableInPolyTime.listAppend' (encA := encPair encNat encNat)
    (ComputableInPolyTime.flatMapWithInput hls hstep)
    (ComputableInPolyTime.const _)

private theorem pt_bigOr_map {γ α : Type} {e : γ ↪ List Bool} {ea : α ↪ List Bool}
    {ls : γ → List α} {f : γ → α → Formula ℕ}
    (hls : ComputableInPolyTime ls e (encList ea))
    (hf : ComputableInPolyTime (fun p : γ × α => toPolish (f p.1 p.2)) (encPair e ea) encTokList) :
    ComputableInPolyTime (fun x => toPolish (bigOr ((ls x).map (f x)))) e encTokList := by
  have heq : (fun x => toPolish (bigOr ((ls x).map (f x)))) =
      fun x => ((ls x).flatMap fun a => (2, 0) :: toPolish (f x a)) ++
        toPolish (Formula.bot 0) := by
    funext x
    rw [toPolish_bigOr, pBigOr, List.map_map, List.flatMap_map]
    rfl
  rw [heq]
  have hstep : ComputableInPolyTime (fun p : γ × α => (2, 0) :: toPolish (f p.1 p.2))
      (encPair e ea) encTokList :=
    ComputableInPolyTime.cons' (encA := encPair encNat encNat) (ComputableInPolyTime.const (2, 0))
      hf
  exact ComputableInPolyTime.listAppend' (encA := encPair encNat encNat)
    (ComputableInPolyTime.flatMapWithInput hls hstep)
    (ComputableInPolyTime.const _)

private theorem pt_atom {γ : Type} {e : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f e encNat) :
    ComputableInPolyTime (fun x => toPolish (Formula.atom (f x))) e encTokList := by
  have heq : (fun x => toPolish (Formula.atom (f x))) = fun x => [(0, f x)] := by
    funext x; exact toPolish_atom (f x)
  rw [heq]
  exact ComputableInPolyTime.cons' (encA := encPair encNat encNat)
    (ComputableInPolyTime.prod (ComputableInPolyTime.const 0) hf)
    (ComputableInPolyTime.const [])

private theorem pt_fNeg {γ : Type} {e : γ ↪ List Bool} {f : γ → Formula ℕ}
    (hf : ComputableInPolyTime (fun x => toPolish (f x)) e encTokList) :
    ComputableInPolyTime (fun x => toPolish (Formula.neg (f x))) e encTokList := by
  simpa only [toPolish_neg, pNeg] using pt_pNeg hf

private theorem pt_fOr {γ : Type} {e : γ ↪ List Bool} {f g : γ → Formula ℕ}
    (hf : ComputableInPolyTime (fun x => toPolish (f x)) e encTokList)
    (hg : ComputableInPolyTime (fun x => toPolish (g x)) e encTokList) :
    ComputableInPolyTime (fun x => toPolish (Formula.or (f x) (g x))) e encTokList := by
  simpa only [toPolish_or, pOr] using pt_pOr hf hg

private theorem pt_fAnd {γ : Type} {e : γ ↪ List Bool} {f g : γ → Formula ℕ}
    (hf : ComputableInPolyTime (fun x => toPolish (f x)) e encTokList)
    (hg : ComputableInPolyTime (fun x => toPolish (g x)) e encTokList) :
    ComputableInPolyTime (fun x => toPolish (Formula.and (f x) (g x))) e encTokList := by
  simpa only [toPolish_and] using pt_pAnd hf hg

private theorem pt_fImp {γ : Type} {e : γ ↪ List Bool} {f g : γ → Formula ℕ}
    (hf : ComputableInPolyTime (fun x => toPolish (f x)) e encTokList)
    (hg : ComputableInPolyTime (fun x => toPolish (g x)) e encTokList) :
    ComputableInPolyTime (fun x => toPolish (Formula.imp (f x) (g x))) e encTokList := by
  simpa only [toPolish_imp] using pt_pImp hf hg

private theorem pt_fBoxB {γ : Type} {e : γ ↪ List Bool} {f : γ → Formula ℕ}
    (hf : ComputableInPolyTime (fun x => toPolish (f x)) e encTokList) :
    ComputableInPolyTime (fun x => toPolish (Formula.box .B (f x))) e encTokList := by
  simpa only [toPolish_boxB] using pt_pBoxB hf

private theorem computableInPolyTime_tilingToFormula :
    ComputableInPolyTime tilingToFormula encTiling encFormula := by
  apply computableInPolyTime_of_toPolish
  have hmU : ComputableInPolyTime (fun T : TilingInstance => T.numTiles) encTiling encUnary :=
    encTiling_numTiles_polyTime ComputableInPolyTime.id'
  have hnU : ComputableInPolyTime (fun T : TilingInstance => T.heightExp) encTiling encUnary :=
    encTiling_heightExp_polyTime ComputableInPolyTime.id'
  have hmN : ComputableInPolyTime (fun T : TilingInstance => T.numTiles) encTiling encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmU
  have hbotN : ComputableInPolyTime (fun T : TilingInstance => T.bottomTile) encTiling encNat :=
    encTiling_bottomTile_polyTime ComputableInPolyTime.id'
  have htopN : ComputableInPolyTime (fun T : TilingInstance => T.topTile) encTiling encNat :=
    encTiling_topTile_polyTime ComputableInPolyTime.id'
  have hH : ComputableInPolyTime (fun T : TilingInstance => T.horiz) encTiling
      (encList (encPair encNat encNat)) :=
    encTiling_horiz_polyTime ComputableInPolyTime.id'
  have hV : ComputableInPolyTime (fun T : TilingInstance => T.vert) encTiling
      (encList (encPair encNat encNat)) :=
    encTiling_vert_polyTime ComputableInPolyTime.id'
  have hRangeM : ComputableInPolyTime (fun T : TilingInstance => List.range T.numTiles)
      encTiling (encList encUnary) := by polytime
  have hRangeN : ComputableInPolyTime (fun T : TilingInstance => List.range T.heightExp)
      encTiling (encList encUnary) := by polytime
  have hcond : ComputableInPolyTime
      (fun T : TilingInstance =>
        decide (0 < T.numTiles) && decide (T.bottomTile < T.numTiles) &&
        decide (T.topTile < T.numTiles) && decide (0 < T.heightExp))
      encTiling encBool := by
    have h1 : ComputableInPolyTime (fun T : TilingInstance => decide (0 < T.numTiles))
        encTiling encBool := by polytime
    have h2 : ComputableInPolyTime (fun T : TilingInstance => decide (T.bottomTile < T.numTiles))
        encTiling encBool := pt_natLt hbotN hmN
    have h3 : ComputableInPolyTime (fun T : TilingInstance => decide (T.topTile < T.numTiles))
        encTiling encBool := pt_natLt htopN hmN
    have h4 : ComputableInPolyTime (fun T : TilingInstance => decide (0 < T.heightExp))
        encTiling encBool := by polytime
    polytime
  have hBitPair : ComputableInPolyTime
      (fun p : TilingInstance × ℕ => toPolish (Formula.atom (p.1.numTiles + p.2)))
      (encPair encTiling encUnary) encTokList :=
    pt_atom (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have hNegBitPair := pt_fNeg hBitPair
  have hIsZero : ComputableInPolyTime
      (fun T : TilingInstance => toPolish (fIsZero T.numTiles T.heightExp))
      encTiling encTokList := pt_bigAnd_map hRangeN hNegBitPair
  have hIsTop : ComputableInPolyTime
      (fun T : TilingInstance => toPolish (fIsTop T.numTiles T.heightExp))
      encTiling encTokList := pt_bigAnd_map hRangeN hBitPair
  have hfInf : ComputableInPolyTime
      (fun _ : TilingInstance => toPolish (Formula.and (Formula.diamond .A (Formula.top 0))
        (fAlwaysAfter (Formula.diamond .A (Formula.top 0)))))
      encTiling encTokList := ComputableInPolyTime.const _
  have hfCntInit : ComputableInPolyTime
      (fun T : TilingInstance => toPolish (fNextUnit (fIsZero T.numTiles T.heightExp)))
      encTiling encTokList := pt_pNextUnit hIsZero
  have hfCntStep : ComputableInPolyTime
      (fun T : TilingInstance => toPolish (fAlwaysAfter (Formula.imp fUnit
        (bigAnd ((List.range T.heightExp).map (fBitStep T.numTiles))))))
      encTiling encTokList := by
    apply pt_pAlwaysAfter; apply pt_fImp (ComputableInPolyTime.const _)
    apply pt_bigAnd_map hRangeN
    have hCarry : ComputableInPolyTime
        (fun p : TilingInstance × ℕ => toPolish (fCarryIn p.1.numTiles p.2))
        (encPair encTiling encUnary) encTokList :=
      pt_bigAnd_map (by polytime)
        (pt_atom (ComputableInPolyTime.unary_to_binary.comp (by polytime)))
    have hNextB := pt_pNextUnit hBitPair
    have hNextNB := pt_pNextUnit hNegBitPair
    unfold fBitStep
    exact pt_fAnd (pt_fAnd (pt_fImp (pt_fAnd hCarry hBitPair) hNextNB)
        (pt_fImp (pt_fAnd hCarry hNegBitPair) hNextB))
      (pt_fAnd (pt_fImp (pt_fAnd (pt_fNeg hCarry) hBitPair) hNextB)
        (pt_fImp (pt_fAnd (pt_fNeg hCarry) hNegBitPair) hNextNB))
  have hfUniqTile : ComputableInPolyTime
      (fun T : TilingInstance =>
        toPolish (fAlwaysAfter (Formula.imp fUnit
          (Formula.and (bigOr ((List.range T.numTiles).map Formula.atom))
            (bigAnd ((List.range T.numTiles).flatMap fun u₁ =>
              (List.range T.numTiles).flatMap fun u₂ =>
                if u₁ < u₂ then [Formula.neg (Formula.and (Formula.atom u₁) (Formula.atom u₂))]
                else []))))))
      encTiling encTokList := by
    apply pt_pAlwaysAfter; apply pt_fImp (ComputableInPolyTime.const _); apply pt_fAnd
    · exact pt_bigOr_map hRangeM
        (pt_atom (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encTiling encUnary)))
    · have hpairList : ComputableInPolyTime
          (fun T : TilingInstance =>
            (List.range T.numTiles).flatMap fun u₁ =>
              (List.range T.numTiles).flatMap fun u₂ =>
                if u₁ < u₂ then [(u₁, u₂)] else [])
          encTiling (encList (encPair encUnary encUnary)) := by
        apply ComputableInPolyTime.flatMapWithInput hRangeM
        apply ComputableInPolyTime.flatMapWithInput (by polytime)
        exact ComputableInPolyTime.ite_decide (by polytime) (by polytime)
          (ComputableInPolyTime.const [])
      have hmap_eq : ∀ T : TilingInstance,
          ((List.range T.numTiles).flatMap fun u₁ =>
            (List.range T.numTiles).flatMap fun u₂ =>
              if u₁ < u₂ then [Formula.neg (Formula.and (Formula.atom u₁) (Formula.atom u₂))]
              else []) =
          (((List.range T.numTiles).flatMap fun u₁ =>
            (List.range T.numTiles).flatMap fun u₂ =>
              if u₁ < u₂ then [(u₁, u₂)] else []).map fun q =>
                Formula.neg (Formula.and (Formula.atom q.1) (Formula.atom q.2))) := by
        intro T; simp only [List.map_flatMap]
        congr 1; funext u₁; congr 1; funext u₂; split_ifs <;> rfl
      simp_rw [hmap_eq]
      apply pt_bigAnd_map hpairList
      exact pt_fNeg (pt_fAnd
        (pt_atom (ComputableInPolyTime.unary_to_binary.comp (by polytime)))
        (pt_atom (ComputableInPolyTime.unary_to_binary.comp (by polytime))))
  have hfBotTop : ComputableInPolyTime
      (fun T : TilingInstance =>
        toPolish (fAlwaysAfter (Formula.imp fUnit
          (Formula.and
            (Formula.imp (fIsZero T.numTiles T.heightExp) (Formula.atom T.bottomTile))
            (Formula.imp (fIsTop T.numTiles T.heightExp) (Formula.atom T.topTile))))))
      encTiling encTokList :=
    pt_pAlwaysAfter (pt_fImp (ComputableInPolyTime.const _)
      (pt_fAnd (pt_fImp hIsZero (pt_atom hbotN)) (pt_fImp hIsTop (pt_atom htopN))))
  have hSuccsFun (rel : TilingInstance → List (ℕ × ℕ))
      (hrel : ComputableInPolyTime rel encTiling (encList (encPair encNat encNat))) :
      ComputableInPolyTime
        (fun p : TilingInstance × ℕ =>
          ((rel p.1).filter fun q => q.1 == p.2 && decide (q.2 < p.1.numTiles)).map Prod.snd)
        (encPair encTiling encUnary) (encList encNat) := by
    have hfilt : ComputableInPolyTime
        (fun p : TilingInstance × ℕ =>
          (rel p.1).filter fun q => q.1 == p.2 && decide (q.2 < p.1.numTiles))
        (encPair encTiling encUnary) (encList (encPair encNat encNat)) := by
      apply ComputableInPolyTime.filterWithInput (hrel.comp (ComputableInPolyTime.fst _ _))
      have hu1 : ComputableInPolyTime
          (fun r : (TilingInstance × ℕ) × (ℕ × ℕ) => r.1.2)
          (encPair (encPair encTiling encUnary) (encPair encNat encNat)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by polytime)
      have hm1 : ComputableInPolyTime
          (fun r : (TilingInstance × ℕ) × (ℕ × ℕ) => r.1.1.numTiles)
          (encPair (encPair encTiling encUnary) (encPair encNat encNat)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by polytime)
      have h1 : ComputableInPolyTime
          (fun r : (TilingInstance × ℕ) × (ℕ × ℕ) => (r.2.1 == r.1.2))
          (encPair (encPair encTiling encUnary) (encPair encNat encNat)) encBool := by polytime
      have h2 : ComputableInPolyTime
          (fun r : (TilingInstance × ℕ) × (ℕ × ℕ) => decide (r.2.2 < r.1.1.numTiles))
          (encPair (encPair encTiling encUnary) (encPair encNat encNat)) encBool :=
        pt_natLt (by polytime) hm1
      polytime
    exact ComputableInPolyTime.mapWithInput hfilt (by polytime)
  have hu1N : ComputableInPolyTime (fun p : TilingInstance × ℕ => p.2)
      (encPair encTiling encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encTiling encUnary)
  have hfVert : ComputableInPolyTime
      (fun T : TilingInstance =>
        toPolish (fAlwaysAfter (Formula.imp (Formula.and fUnit
            (Formula.neg (fIsTop T.numTiles T.heightExp)))
          (bigAnd ((List.range T.numTiles).map fun u₁ =>
            Formula.imp (Formula.atom u₁)
              (fNextUnit (bigOr ((vSuccs T u₁).map Formula.atom))))))))
      encTiling encTokList :=
    pt_pAlwaysAfter (pt_fImp (pt_fAnd (ComputableInPolyTime.const _) (pt_fNeg hIsTop))
      (pt_bigAnd_map hRangeM (pt_fImp (pt_atom hu1N)
        (pt_pNextUnit (pt_bigOr_map (hSuccsFun TilingInstance.vert hV)
          (pt_atom (ComputableInPolyTime.snd _ _)))))))
  have hSameRow : ComputableInPolyTime
      (fun T : TilingInstance => toPolish (fSameRow T.numTiles T.heightExp))
      encTiling encTokList :=
    pt_bigAnd_map hRangeN (pt_fOr (pt_fAnd (pt_pFirstUnit hBitPair) (pt_pNextUnit hBitPair))
      (pt_fAnd (pt_pFirstUnit hNegBitPair) (pt_pNextUnit hNegBitPair)))
  have hDist : ComputableInPolyTime
      (fun T : TilingInstance => toPolish (fDist2n T.numTiles T.heightExp))
      encTiling encTokList := pt_fAnd hSameRow (pt_fBoxB (pt_fNeg hSameRow))
  have hfHoriz : ComputableInPolyTime
      (fun T : TilingInstance =>
        toPolish (fAlwaysAfter (Formula.imp (fDist2n T.numTiles T.heightExp)
          (bigAnd ((List.range T.numTiles).map fun u₁ =>
            Formula.imp (fFirstUnit (Formula.atom u₁))
              (fNextUnit (bigOr ((hSuccs T u₁).map Formula.atom))))))))
      encTiling encTokList :=
    pt_pAlwaysAfter (pt_fImp hDist
      (pt_bigAnd_map hRangeM (pt_fImp (pt_pFirstUnit (pt_atom hu1N))
        (pt_pNextUnit (pt_bigOr_map (hSuccsFun TilingInstance.horiz hH)
          (pt_atom (ComputableInPolyTime.snd _ _)))))))
  have hbody :=
    pt_pAnd hfInf (pt_pAnd hfCntInit (pt_pAnd hfCntStep
      (pt_pAnd hfUniqTile (pt_pAnd hfBotTop (pt_pAnd hfVert
        (pt_pAnd hfHoriz (ComputableInPolyTime.const (toPolish (Formula.top 0)))))))))
  have hite := ComputableInPolyTime.ite hcond hbody
    (ComputableInPolyTime.const (toPolish (Formula.bot 0)))
  refine hite.of_enc_eq fun T => ?_
  dsimp only [tilingToFormula]
  split_ifs with h
  · simp [bigAnd, toPolish_and]
  · rfl

/-! ### Semantic correctness of `tilingToFormula` -/

private theorem eq_mod_two_pow_of_testBit_eq {a b n : ℕ}
    (h : ∀ i < n, a.testBit i = b.testBit i) : a % 2 ^ n = b % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp [hi, h i hi]
  · simp [hi]

/-- Exact semantic equivalence for `tilingToFormula`. -/
theorem tilingToFormula_mem_abbSat_iff (T : TilingInstance) :
    tilingToFormula T ∈ ABBSat ↔ T ∈ ExpCorridorTiling := by
  rw [mem_abbSat_iff, mem_expCorridorTiling_iff, TilingInstance.hasTiling_iff, satisfiable_iff]
  let m := T.numTiles
  let n := T.heightExp
  by_cases hvalid : 0 < m ∧ T.bottomTile < m ∧ T.topTile < m ∧ 0 < n
  · obtain ⟨hm, hbot, htop, hn⟩ := hvalid
    have hcond : (decide (0 < m) && decide (T.bottomTile < m) &&
        decide (T.topTile < m) && decide (0 < n)) = true := by
      simp [hm, hbot, htop, hn]
    have hform : tilingToFormula T =
        bigAnd [
          Formula.and (Formula.diamond .A (Formula.top 0))
            (fAlwaysAfter (Formula.diamond .A (Formula.top 0))),
          fNextUnit (fIsZero m n),
          fAlwaysAfter (Formula.imp fUnit (bigAnd ((List.range n).map (fBitStep m)))),
          fAlwaysAfter (Formula.imp fUnit
            (Formula.and (bigOr ((List.range m).map Formula.atom))
              (bigAnd ((List.range m).flatMap fun u₁ =>
                (List.range m).flatMap fun u₂ =>
                  if u₁ < u₂ then [Formula.neg (Formula.and (Formula.atom u₁) (Formula.atom u₂))]
                  else [])))),
          fAlwaysAfter (Formula.imp fUnit
            (Formula.and
              (Formula.imp (fIsZero m n) (Formula.atom T.bottomTile))
              (Formula.imp (fIsTop m n) (Formula.atom T.topTile)))),
          fAlwaysAfter (Formula.imp (Formula.and fUnit (Formula.neg (fIsTop m n)))
            (bigAnd ((List.range m).map fun u₁ =>
              Formula.imp (Formula.atom u₁)
                (fNextUnit (bigOr ((vSuccs T u₁).map Formula.atom)))))),
          fAlwaysAfter (Formula.imp (fDist2n m n)
            (bigAnd ((List.range m).map fun u₁ =>
              Formula.imp (fFirstUnit (Formula.atom u₁))
                (fNextUnit (bigOr ((hSuccs T u₁).map Formula.atom))))))] := by
      simp [tilingToFormula, m, n, hcond]
    rw [hform]
    constructor
    · rintro ⟨N, S, hsat⟩
      obtain ⟨I₀, hsat⟩ := (IntervalStructure.satisfies_iff S _).mp hsat
      simp only [sat_bigAnd_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hsat
      obtain ⟨hInf, hCntInit, hCntStep, hUniq, hBotTop, hVert, hHoriz⟩ := hsat
      -- Step 1: `hInf` forces `N = ⊤`.
      have hNtop : N = ⊤ := by
        cases N with
        | top => rfl
        | coe L =>
          exfalso
          have hstep : ∀ k : ℕ,
              ∃ J : Interval (L : ℕ∞), J.left = I₀.right ∧ J.right = I₀.right + k + 1 := by
            obtain ⟨hInf1, hInf2⟩ := (IntervalStructure.sat_and S I₀ _ _).mp hInf
            rw [IntervalStructure.sat_diamond] at hInf1
            rw [fAlwaysAfter, IntervalStructure.sat_and, IntervalStructure.sat_box] at hInf2
            intro k
            induction k with
            | zero =>
              obtain ⟨J, hIJ, _⟩ := hInf1
              have hlt : I₀.right < I₀.right + 1 := Nat.lt_succ_self _
              have hJlt : I₀.right + 1 ≤ J.right := by
                have := J.lt; simp only [Interval.rel_A, Interval.relA_iff] at hIJ; omega
              have hrt : ((I₀.right + 1 : ℕ) : ℕ∞) < (L : ℕ∞) :=
                lt_of_le_of_lt (WithTop.coe_le_coe.mpr hJlt) J.right_lt
              exact ⟨⟨I₀.right, I₀.right + 1, hlt, hrt⟩, rfl, rfl⟩
            | succ k ih =>
              obtain ⟨J, hJL, hJR⟩ := ih
              have hA := (IntervalStructure.sat_diamond S J .A _).mp (hInf2.1 J hJL.symm)
              obtain ⟨K, hJK, _⟩ := hA
              simp only [Interval.rel_A, Interval.relA_iff] at hJK
              have hKlt : I₀.right + (k + 1) + 1 ≤ K.right := by have := K.lt; omega
              have hrt : ((I₀.right + (k + 1) + 1 : ℕ) : ℕ∞) < (L : ℕ∞) :=
                lt_of_le_of_lt (WithTop.coe_le_coe.mpr hKlt) K.right_lt
              exact ⟨⟨I₀.right, I₀.right + (k + 1) + 1, by omega, hrt⟩, rfl, rfl⟩
          obtain ⟨J, _, hJR⟩ := hstep L
          have hJL := WithTop.coe_lt_coe.mp J.right_lt
          omega
      subst hNtop
      let u₀ := I₀.right
      let unitAt (k : ℕ) : Interval (⊤ : ℕ∞) :=
        Interval.mkInf (u₀ + k) (u₀ + k + 1) (Nat.lt_succ_self _)
      -- Step 2: Counter invariant: at `unitAt k`, bit `i < n` equals `(k % 2^n).testBit i`.
      have hcnt : ∀ k i, i < n →
          (S.Sat (unitAt k) (Formula.atom (m + i)) ↔ k.testBit i = true) := by
        intro k
        induction k with
        | zero =>
          intro i hi
          rw [sat_fNextUnit_inf_iff] at hCntInit
          simp only [fIsZero, sat_bigAnd_iff, List.mem_map, List.mem_range,
            forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            IntervalStructure.sat_neg] at hCntInit
          have h0 : ¬ S.Sat (unitAt 0) (Formula.atom (m + i)) := by
            simpa [unitAt, u₀] using hCntInit i hi
          simp [h0]
        | succ k ih =>
          intro i hi
          have hstep := (sat_fAlwaysAfter_inf_iff S I₀ _).mp hCntStep (u₀ + k) (u₀ + k + 1)
            (Nat.lt_succ_self _) (by omega)
          rw [IntervalStructure.sat_imp, sat_fUnit_iff] at hstep
          have hbits := hstep rfl
          simp only [sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index,
            and_imp, forall_apply_eq_imp_iff₂] at hbits
          have hbi := hbits i hi
          simp only [fBitStep, IntervalStructure.sat_and, IntervalStructure.sat_imp,
            IntervalStructure.sat_neg, sat_fNextUnit_inf_iff] at hbi
          have hcarry_iff : S.Sat (unitAt k) (fCarryIn m i) ↔ k % 2 ^ i = 2 ^ i - 1 := by
            simp only [fCarryIn, sat_bigAnd_iff, List.mem_map, List.mem_range,
              forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            have hall : (∀ j < i, S.Sat (unitAt k) (Formula.atom (m + j))) ↔
                (∀ j < i, k.testBit j = true) :=
              forall₂_congr fun j hj => ih j (lt_trans hj hi)
            rw [hall]
            constructor
            · intro h
              have hmod : k % 2 ^ i = (2 ^ i - 1) % 2 ^ i := by
                apply eq_mod_two_pow_of_testBit_eq
                intro j hj
                rw [h j hj, Nat.testBit_two_pow_sub_one]
                simp [hj]
              rwa [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos i) Nat.zero_lt_one)] at hmod
            · intro h j hj
              have htb := Nat.testBit_mod_two_pow k i j
              rw [h, Nat.testBit_two_pow_sub_one] at htb
              simpa [hj] using htb.symm
          have hnext_eq :
              Interval.mkInf (unitAt k).right ((unitAt k).right + 1) (Nat.lt_succ_self _) =
                unitAt (k + 1) := by
            ext <;> simp only [unitAt, Interval.mkInf_left, Interval.mkInf_right] <;> omega
          rw [hnext_eq] at hbi
          rw [TilingHardness.testBit_add_one k i]
          have hbk := ih i hi
          by_cases hc : k % 2 ^ i = 2 ^ i - 1
          · have hcs : S.Sat (unitAt k) (fCarryIn m i) := hcarry_iff.mpr hc
            by_cases hb : k.testBit i = true
            · have hbs : S.Sat (unitAt k) (Formula.atom (m + i)) := hbk.mpr hb
              have hres := hbi.1.1 ⟨hcs, hbs⟩
              simp [hc, hb, hres]
            · have hbs : ¬ S.Sat (unitAt k) (Formula.atom (m + i)) := fun h => hb (hbk.mp h)
              have hres := hbi.1.2 ⟨hcs, hbs⟩
              have hbf : k.testBit i = false := Bool.eq_false_iff.mpr hb
              simp [hc, hbf, hres]
          · have hcs : ¬ S.Sat (unitAt k) (fCarryIn m i) := fun h => hc (hcarry_iff.mp h)
            by_cases hb : k.testBit i = true
            · have hbs : S.Sat (unitAt k) (Formula.atom (m + i)) := hbk.mpr hb
              have hres := hbi.2.1 ⟨hcs, hbs⟩
              simp [hc, hb, hres]
            · have hbs : ¬ S.Sat (unitAt k) (Formula.atom (m + i)) := fun h => hb (hbk.mp h)
              have hres := hbi.2.2 ⟨hcs, hbs⟩
              have hbf : k.testBit i = false := Bool.eq_false_iff.mpr hb
              simp [hc, hbf, hres]
      -- Step 3: Unique tile at each `unitAt k`.
      have htile_ex : ∀ k : ℕ, ∃ u : Fin m,
          S.Sat (unitAt k) (Formula.atom u.val) ∧
          ∀ u' : Fin m, S.Sat (unitAt k) (Formula.atom u'.val) → u' = u := by
        intro k
        have hu := (sat_fAlwaysAfter_inf_iff S I₀ _).mp hUniq (u₀ + k) (u₀ + k + 1)
          (Nat.lt_succ_self _) (by omega)
        rw [IntervalStructure.sat_imp, sat_fUnit_iff, IntervalStructure.sat_and] at hu
        obtain ⟨hal, hamo⟩ := hu rfl
        simp only [sat_bigOr_iff, List.mem_map, List.mem_range] at hal
        obtain ⟨_, ⟨u, hum, rfl⟩, hsat_u⟩ := hal
        refine ⟨⟨u, hum⟩, hsat_u, fun u' hsat_u' => ?_⟩
        apply Fin.ext
        by_contra hne
        simp only [sat_bigAnd_iff, List.mem_flatMap, List.mem_range] at hamo
        rcases Nat.lt_or_gt.mp hne with hlt | hlt
        · have hforb := hamo (Formula.neg (Formula.and (Formula.atom u'.val) (Formula.atom u)))
            ⟨u'.val, u'.isLt, u, hum, by simp [hlt]⟩
          rw [IntervalStructure.sat_neg, IntervalStructure.sat_and] at hforb
          exact hforb ⟨hsat_u', hsat_u⟩
        · have hforb := hamo (Formula.neg (Formula.and (Formula.atom u) (Formula.atom u'.val)))
            ⟨u, hum, u'.val, u'.isLt, by simp [hlt]⟩
          rw [IntervalStructure.sat_neg, IntervalStructure.sat_and] at hforb
          exact hforb ⟨hsat_u, hsat_u'⟩
      choose tileAt htile_sat htile_uniq using htile_ex
      -- Helper: `isZero` and `isTop` characterizations at `unitAt k`.
      have hzero_iff : ∀ k, S.Sat (unitAt k) (fIsZero m n) ↔ k % 2 ^ n = 0 := by
        intro k
        simp only [fIsZero, sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, IntervalStructure.sat_neg]
        constructor
        · intro h
          have hmod : k % 2 ^ n = 0 % 2 ^ n := by
            apply eq_mod_two_pow_of_testBit_eq
            intro i hi
            have hf : k.testBit i ≠ true := fun ht => h i hi ((hcnt k i hi).mpr ht)
            simp [Bool.eq_false_iff.mpr hf]
          simpa using hmod
        · intro h i hi hsat_i
          have ht := (hcnt k i hi).mp hsat_i
          have htb := Nat.testBit_mod_two_pow k n i
          rw [h, Nat.zero_testBit] at htb
          simp [hi, ht] at htb
      have htop_iff : ∀ k, S.Sat (unitAt k) (fIsTop m n) ↔ k % 2 ^ n = 2 ^ n - 1 := by
        intro k
        simp only [fIsTop, sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        constructor
        · intro h
          have hmod : k % 2 ^ n = (2 ^ n - 1) % 2 ^ n := by
            apply eq_mod_two_pow_of_testBit_eq
            intro i hi
            rw [(hcnt k i hi).mp (h i hi), Nat.testBit_two_pow_sub_one]
            simp [hi]
          rwa [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one)] at hmod
        · intro h i hi
          apply (hcnt k i hi).mpr
          have htb := Nat.testBit_mod_two_pow k n i
          rw [h, Nat.testBit_two_pow_sub_one] at htb
          simpa [hi] using htb.symm
      -- Step 4: `sameRow` and `dist2n` characterizations.
      have hsame_iff : ∀ a b (hab : a < b),
          S.Sat (Interval.mkInf (u₀ + a) (u₀ + b) (by omega)) (fSameRow m n) ↔
            a % 2 ^ n = b % 2 ^ n := by
        intro a b hab
        simp only [fSameRow, sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, IntervalStructure.sat_or, IntervalStructure.sat_and,
          sat_fFirstUnit_inf_iff, sat_fNextUnit_inf_iff, IntervalStructure.sat_neg]
        constructor
        · intro hall
          apply eq_mod_two_pow_of_testBit_eq
          intro i hi
          rcases hall i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [Interval.mkInf_left, Interval.mkInf_right] at ha hb
            have h1 := (hcnt a i hi).mp ha
            have h2 := (hcnt b i hi).mp hb
            rw [h1, h2]
          · simp only [Interval.mkInf_left, Interval.mkInf_right] at ha hb
            have h1 : a.testBit i = false :=
              Bool.eq_false_iff.mpr fun ht => ha ((hcnt a i hi).mpr ht)
            have h2 : b.testBit i = false :=
              Bool.eq_false_iff.mpr fun ht => hb ((hcnt b i hi).mpr ht)
            rw [h1, h2]
        · intro hmod i hi
          have htb : a.testBit i = b.testBit i := by
            have h1 := Nat.testBit_mod_two_pow a n i
            have h2 := Nat.testBit_mod_two_pow b n i
            rw [hmod] at h1
            have : (decide (i < n) && a.testBit i) = (decide (i < n) && b.testBit i) :=
              h1.symm.trans h2
            simpa [hi] using this
          cases hbi : a.testBit i
          · right
            have hbi' : b.testBit i = false := htb.symm.trans hbi
            exact ⟨fun h => by have := (hcnt a i hi).mp h; simp [hbi] at this,
              fun h => by have := (hcnt b i hi).mp h; simp [hbi'] at this⟩
          · left
            have hbi' : b.testBit i = true := htb.symm.trans hbi
            exact ⟨(hcnt a i hi).mpr hbi, (hcnt b i hi).mpr hbi'⟩
      -- Step 5: Assemble the tiling `f x y := tileAt (x * 2^n + y.val)`.
      refine ⟨hm, hbot, htop, hn, fun x y => tileAt (x * 2 ^ n + y.val), ?_, ?_, ?_, ?_⟩
      · intro x
        have hbt := (sat_fAlwaysAfter_inf_iff S I₀ _).mp hBotTop
          (u₀ + (x * 2 ^ n + 0)) (u₀ + (x * 2 ^ n + 0) + 1) (Nat.lt_succ_self _) (by omega)
        rw [IntervalStructure.sat_imp, sat_fUnit_iff, IntervalStructure.sat_and,
          IntervalStructure.sat_imp, IntervalStructure.sat_imp] at hbt
        have hsat_b := (hbt rfl).1 ((hzero_iff (x * 2 ^ n + 0)).mpr (by simp))
        have heq := htile_uniq (x * 2 ^ n + 0) ⟨T.bottomTile, hbot⟩ hsat_b
        exact (congrArg Fin.val heq).symm
      · intro x
        have hbt := (sat_fAlwaysAfter_inf_iff S I₀ _).mp hBotTop
          (u₀ + (x * 2 ^ n + (2 ^ n - 1))) (u₀ + (x * 2 ^ n + (2 ^ n - 1)) + 1)
          (Nat.lt_succ_self _) (by omega)
        rw [IntervalStructure.sat_imp, sat_fUnit_iff, IntervalStructure.sat_and,
          IntervalStructure.sat_imp, IntervalStructure.sat_imp] at hbt
        have hmod : (x * 2 ^ n + (2 ^ n - 1)) % 2 ^ n = 2 ^ n - 1 := by
          rw [Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one)]
        have hsat_t := (hbt rfl).2 ((htop_iff _).mpr hmod)
        have heq := htile_uniq (x * 2 ^ n + (2 ^ n - 1)) ⟨T.topTile, htop⟩ hsat_t
        exact (congrArg Fin.val heq).symm
      · intro x y
        let a := x * 2 ^ n + y.val
        let b := (x + 1) * 2 ^ n + y.val
        have hba : b = a + 2 ^ n := by dsimp only [a, b]; ring
        have hab : a < b := by have := Nat.two_pow_pos n; omega
        have hh := (sat_fAlwaysAfter_inf_iff S I₀ _).mp hHoriz (u₀ + a) (u₀ + b) (by omega)
          (by omega)
        rw [IntervalStructure.sat_imp] at hh
        have hdist : S.Sat (Interval.mkInf (u₀ + a) (u₀ + b) (by omega)) (fDist2n m n) := by
          rw [fDist2n, IntervalStructure.sat_and, IntervalStructure.sat_box]
          refine ⟨(hsame_iff a b hab).mpr ?_, ?_⟩
          · rw [hba, Nat.add_mod_right]
          · intro J ⟨hJL, hJR⟩
            rw [IntervalStructure.sat_neg]
            intro hJsame
            simp only [Interval.mkInf_left, Interval.mkInf_right] at hJL hJR
            let c := J.right - u₀
            have hca : a < c := by have := J.lt; omega
            have hcb : c < b := by omega
            have hJeq : J = Interval.mkInf (u₀ + a) (u₀ + c) (by omega) := by
              ext <;> simp only [Interval.mkInf_left, Interval.mkInf_right] <;> omega
            rw [hJeq] at hJsame
            have hmod := (hsame_iff a c hca).mp hJsame
            have hca_lt : c - a < 2 ^ n := by omega
            have hca_pos : 0 < c - a := by omega
            have hdvd : (c - a) % 2 ^ n = 0 := by
              have h1 : c = a + (c - a) := by omega
              have h2 := Nat.add_mod a (c - a) (2 ^ n)
              rw [← h1, ← hmod] at h2
              have hlt1 := Nat.mod_lt a (Nat.two_pow_pos n)
              have hlt2 := Nat.mod_lt (c - a) (Nat.two_pow_pos n)
              by_cases hsum : a % 2 ^ n + (c - a) % 2 ^ n < 2 ^ n
              · rw [Nat.mod_eq_of_lt hsum] at h2; omega
              · have hsub : (a % 2 ^ n + (c - a) % 2 ^ n) % 2 ^ n =
                    a % 2 ^ n + (c - a) % 2 ^ n - 2 ^ n := by
                  have := Nat.mod_eq_sub_mod (by omega : 2 ^ n ≤ a % 2 ^ n + (c - a) % 2 ^ n)
                  rw [this, Nat.mod_eq_of_lt (by omega)]
                rw [hsub] at h2; omega
            rw [Nat.mod_eq_of_lt hca_lt] at hdvd
            omega
        have hall := hh hdist
        simp only [sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at hall
        have himp := hall (tileAt a).val (tileAt a).isLt
        rw [IntervalStructure.sat_imp, sat_fFirstUnit_inf_iff, sat_fNextUnit_inf_iff] at himp
        have hfirst : S.Sat (Interval.mkInf (u₀ + a) (u₀ + a + 1) (Nat.lt_succ_self _))
            (Formula.atom (tileAt a).val) := htile_sat a
        have hnext := himp hfirst
        simp only [sat_bigOr_iff, List.mem_map, hSuccs, List.mem_filter, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hnext
        obtain ⟨_, ⟨u₂, ⟨p, ⟨hpH, hp1, hp2m⟩, hp2eq⟩, rfl⟩, hsat_u₂⟩ := hnext
        rw [← hp2eq] at hsat_u₂
        have heq := htile_uniq b ⟨p.2, hp2m⟩ hsat_u₂
        have hp2 : p.2 = (tileAt b).val := congrArg Fin.val heq
        rw [← hp1, ← hp2]
        exact hpH
      · intro x y hy
        let a := x * 2 ^ n + y
        have ha1 : a + 1 = x * 2 ^ n + (y + 1) := by dsimp only [a]; omega
        have hv := (sat_fAlwaysAfter_inf_iff S I₀ _).mp hVert (u₀ + a) (u₀ + a + 1)
          (Nat.lt_succ_self _) (by omega)
        rw [IntervalStructure.sat_imp, IntervalStructure.sat_and, sat_fUnit_iff,
          IntervalStructure.sat_neg] at hv
        have hy' : y + 1 < 2 ^ n := hy
        have hnotTop : ¬ S.Sat (unitAt a) (fIsTop m n) := by
          rw [htop_iff]
          have hmod : a % 2 ^ n = y := by
            dsimp only [a]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : y < 2 ^ n)]
          omega
        have hall := hv ⟨rfl, hnotTop⟩
        simp only [sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at hall
        have himp := hall (tileAt a).val (tileAt a).isLt
        rw [IntervalStructure.sat_imp, sat_fNextUnit_inf_iff] at himp
        have hnext := himp (htile_sat a)
        simp only [sat_bigOr_iff, List.mem_map, vSuccs, List.mem_filter, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hnext
        obtain ⟨_, ⟨u₂, ⟨p, ⟨hpV, hp1, hp2m⟩, hp2eq⟩, rfl⟩, hsat_u₂⟩ := hnext
        rw [← hp2eq] at hsat_u₂
        have hnext_eq :
            Interval.mkInf (unitAt a).right ((unitAt a).right + 1) (Nat.lt_succ_self _) =
              unitAt (a + 1) := by
          ext <;> simp only [unitAt, Interval.mkInf_left, Interval.mkInf_right] <;> omega
        rw [hnext_eq] at hsat_u₂
        have heq := htile_uniq (a + 1) ⟨p.2, hp2m⟩ hsat_u₂
        have hp2 : p.2 = (tileAt (a + 1)).val := congrArg Fin.val heq
        dsimp only
        rw [← ha1, ← hp1, ← hp2]
        exact hpV
    · -- Reverse direction: build an infinite interval model from a tiling `f`.
      rintro ⟨_, _, _, _, f, hfbot, hftop, hfH, hfV⟩
      let S : IntervalStructure ℕ (⊤ : ℕ∞) :=
        { val := fun I =>
            { v : ℕ |
              I.right = I.left + 1 ∧ 1 ≤ I.left ∧
              let k := I.left - 1
              (v < m ∧ (f (k / 2 ^ n) ⟨k % 2 ^ n, Nat.mod_lt k (Nat.two_pow_pos n)⟩).val = v) ∨
              (m ≤ v ∧ v < m + n ∧ k.testBit (v - m) = true) } }
      let I₀ : Interval (⊤ : ℕ∞) := Interval.mkInf 0 1 Nat.zero_lt_one
      let unitAt (k : ℕ) : Interval (⊤ : ℕ∞) :=
        Interval.mkInf (1 + k) (1 + k + 1) (Nat.lt_succ_self _)
      have htile_iff : ∀ k (u : ℕ), u < m →
          (S.Sat (unitAt k) (Formula.atom u) ↔
            (f (k / 2 ^ n) ⟨k % 2 ^ n, Nat.mod_lt k (Nat.two_pow_pos n)⟩).val = u) := by
        intro k u hu
        simp only [S, unitAt, IntervalStructure.sat_atom, Set.mem_ofPred_eq,
          Interval.mkInf_left, Interval.mkInf_right, Nat.add_sub_cancel_left]
        constructor
        · rintro ⟨_, _, ⟨_, heq⟩ | ⟨hge, _⟩⟩
          · exact heq
          · omega
        · intro heq
          exact ⟨trivial, by omega, Or.inl ⟨hu, heq⟩⟩
      have hbit_iff : ∀ k (i : ℕ), i < n →
          (S.Sat (unitAt k) (Formula.atom (m + i)) ↔ k.testBit i = true) := by
        intro k i hi
        simp only [S, unitAt, IntervalStructure.sat_atom, Set.mem_ofPred_eq,
          Interval.mkInf_left, Interval.mkInf_right, Nat.add_sub_cancel_left]
        constructor
        · rintro ⟨_, _, ⟨hlt, _⟩ | ⟨_, _, htb⟩⟩
          · omega
          · exact htb
        · intro htb
          exact ⟨trivial, by omega, Or.inr ⟨by omega, by omega, htb⟩⟩
      have hzero_iff : ∀ k, S.Sat (unitAt k) (fIsZero m n) ↔ k % 2 ^ n = 0 := by
        intro k
        simp only [fIsZero, sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, IntervalStructure.sat_neg]
        constructor
        · intro h
          have hmod : k % 2 ^ n = 0 % 2 ^ n := by
            apply eq_mod_two_pow_of_testBit_eq
            intro i hi
            have hf : k.testBit i ≠ true := fun ht => h i hi ((hbit_iff k i hi).mpr ht)
            simp [Bool.eq_false_iff.mpr hf]
          simpa using hmod
        · intro h i hi hsat
          have ht := (hbit_iff k i hi).mp hsat
          have htb := Nat.testBit_mod_two_pow k n i
          rw [h, Nat.zero_testBit] at htb
          simp [hi, ht] at htb
      have htop_iff : ∀ k, S.Sat (unitAt k) (fIsTop m n) ↔ k % 2 ^ n = 2 ^ n - 1 := by
        intro k
        simp only [fIsTop, sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        constructor
        · intro h
          have hmod : k % 2 ^ n = (2 ^ n - 1) % 2 ^ n := by
            apply eq_mod_two_pow_of_testBit_eq
            intro i hi
            rw [(hbit_iff k i hi).mp (h i hi), Nat.testBit_two_pow_sub_one]
            simp [hi]
          rwa [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one)] at hmod
        · intro h i hi
          apply (hbit_iff k i hi).mpr
          have htb := Nat.testBit_mod_two_pow k n i
          rw [h, Nat.testBit_two_pow_sub_one] at htb
          simpa [hi] using htb.symm
      have hsame_iff : ∀ a b (hab : a < b),
          S.Sat (Interval.mkInf (1 + a) (1 + b) (by omega)) (fSameRow m n) ↔
            a % 2 ^ n = b % 2 ^ n := by
        intro a b hab
        simp only [fSameRow, sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, IntervalStructure.sat_or, IntervalStructure.sat_and,
          sat_fFirstUnit_inf_iff, sat_fNextUnit_inf_iff, IntervalStructure.sat_neg]
        constructor
        · intro hall
          apply eq_mod_two_pow_of_testBit_eq
          intro i hi
          rcases hall i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [(hbit_iff a i hi).mp ha, (hbit_iff b i hi).mp hb]
          · have h1 : a.testBit i = false :=
              Bool.eq_false_iff.mpr fun ht => ha ((hbit_iff a i hi).mpr ht)
            have h2 : b.testBit i = false :=
              Bool.eq_false_iff.mpr fun ht => hb ((hbit_iff b i hi).mpr ht)
            rw [h1, h2]
        · intro hmod i hi
          have htb : a.testBit i = b.testBit i := by
            have h1 := Nat.testBit_mod_two_pow a n i
            have h2 := Nat.testBit_mod_two_pow b n i
            rw [hmod] at h1
            have : (decide (i < n) && a.testBit i) = (decide (i < n) && b.testBit i) :=
              h1.symm.trans h2
            simpa [hi] using this
          cases hbi : a.testBit i
          · right
            have hbi' : b.testBit i = false := htb.symm.trans hbi
            exact ⟨fun h => by have := (hbit_iff a i hi).mp h; simp [hbi] at this,
              fun h => by have := (hbit_iff b i hi).mp h; simp [hbi'] at this⟩
          · left
            have hbi' : b.testBit i = true := htb.symm.trans hbi
            exact ⟨(hbit_iff a i hi).mpr hbi, (hbit_iff b i hi).mpr hbi'⟩
      refine ⟨⊤, S, (IntervalStructure.satisfies_iff S _).mpr ⟨I₀, ?_⟩⟩
      simp only [sat_bigAnd_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. `fInf`
        rw [IntervalStructure.sat_and, IntervalStructure.sat_diamond, sat_fAlwaysAfter_inf_iff]
        refine ⟨⟨Interval.mkInf 1 2 (by omega), rfl, IntervalStructure.sat_top _ _ _⟩,
          fun a b _ _ => (IntervalStructure.sat_diamond _ _ _ _).mpr
            ⟨Interval.mkInf b (b + 1) (Nat.lt_succ_self _), rfl,
              IntervalStructure.sat_top _ _ _⟩⟩
      · -- 2. `fCntInit`
        rw [sat_fNextUnit_inf_iff]
        exact (hzero_iff 0).mpr (Nat.zero_mod _)
      · -- 3. `fCntStep`
        rw [sat_fAlwaysAfter_inf_iff]
        intro a b hab ha
        simp only [I₀, Interval.mkInf_right] at ha
        rw [IntervalStructure.sat_imp, sat_fUnit_iff]
        intro hunit
        simp only [Interval.mkInf_left, Interval.mkInf_right] at hunit
        obtain ⟨k, rfl⟩ : ∃ k, a = 1 + k := ⟨a - 1, by omega⟩
        subst hunit
        simp only [sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        intro i hi
        simp only [fBitStep, IntervalStructure.sat_and, IntervalStructure.sat_imp,
          IntervalStructure.sat_neg, sat_fNextUnit_inf_iff]
        have hcarry : S.Sat (unitAt k) (fCarryIn m i) ↔ k % 2 ^ i = 2 ^ i - 1 := by
          simp only [fCarryIn, sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index,
            and_imp, forall_apply_eq_imp_iff₂]
          constructor
          · intro h
            have hmod : k % 2 ^ i = (2 ^ i - 1) % 2 ^ i := by
              apply eq_mod_two_pow_of_testBit_eq
              intro j hj
              rw [(hbit_iff k j (lt_trans hj hi)).mp (h j hj), Nat.testBit_two_pow_sub_one]
              simp [hj]
            rwa [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos i) Nat.zero_lt_one)] at hmod
          · intro h j hj
            apply (hbit_iff k j (lt_trans hj hi)).mpr
            have htb := Nat.testBit_mod_two_pow k i j
            rw [h, Nat.testBit_two_pow_sub_one] at htb
            simpa [hj] using htb.symm
        have hnext_eq :
            Interval.mkInf (Interval.mkInf (1 + k) (1 + k + 1) hab).right
              ((Interval.mkInf (1 + k) (1 + k + 1) hab).right + 1) (Nat.lt_succ_self _) =
              unitAt (k + 1) := by
          ext <;> simp only [unitAt, Interval.mkInf_left, Interval.mkInf_right] <;> omega
        rw [hnext_eq]
        have htb_next := TilingHardness.testBit_add_one k i
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rintro ⟨hc, hb⟩
          have hc' := hcarry.mp hc
          have hb' := (hbit_iff k i hi).mp hb
          intro hnext
          have h1 := (hbit_iff (k + 1) i hi).mp hnext
          have h0 : (k + 1).testBit i = false := by simpa [hc', hb'] using htb_next
          rw [h0] at h1
          cases h1
        · rintro ⟨hc, hnb⟩
          have hc' := hcarry.mp hc
          have hbf : k.testBit i = false :=
            Bool.eq_false_iff.mpr fun ht => hnb ((hbit_iff k i hi).mpr ht)
          apply (hbit_iff (k + 1) i hi).mpr
          simp [htb_next, hc', hbf]
        · rintro ⟨hnc, hb⟩
          have hnc' : k % 2 ^ i ≠ 2 ^ i - 1 := fun h => hnc (hcarry.mpr h)
          have hb' := (hbit_iff k i hi).mp hb
          apply (hbit_iff (k + 1) i hi).mpr
          simp [htb_next, hnc', hb']
        · rintro ⟨hnc, hnb⟩
          have hnc' : k % 2 ^ i ≠ 2 ^ i - 1 := fun h => hnc (hcarry.mpr h)
          have hbf : k.testBit i = false :=
            Bool.eq_false_iff.mpr fun ht => hnb ((hbit_iff k i hi).mpr ht)
          intro hnext
          have h1 := (hbit_iff (k + 1) i hi).mp hnext
          have h0 : (k + 1).testBit i = false := by simpa [hnc', hbf] using htb_next
          rw [h0] at h1
          cases h1
      · -- 4. `fUniqTile`
        rw [sat_fAlwaysAfter_inf_iff]
        intro a b hab ha
        simp only [I₀, Interval.mkInf_right] at ha
        rw [IntervalStructure.sat_imp, sat_fUnit_iff, IntervalStructure.sat_and]
        intro hunit
        simp only [Interval.mkInf_left, Interval.mkInf_right] at hunit
        obtain ⟨k, rfl⟩ : ∃ k, a = 1 + k := ⟨a - 1, by omega⟩
        subst hunit
        refine ⟨?_, ?_⟩
        · simp only [sat_bigOr_iff, List.mem_map, List.mem_range]
          let u := f (k / 2 ^ n) ⟨k % 2 ^ n, Nat.mod_lt k (Nat.two_pow_pos n)⟩
          exact ⟨Formula.atom u.val, ⟨u.val, u.isLt, rfl⟩, (htile_iff k u.val u.isLt).mpr rfl⟩
        · simp only [sat_bigAnd_iff, List.mem_flatMap, List.mem_range]
          rintro ψ ⟨u₁, hu₁, u₂, hu₂, hmem⟩
          split_ifs at hmem with hlt
          · simp only [List.mem_singleton] at hmem
            subst hmem
            rw [IntervalStructure.sat_neg, IntervalStructure.sat_and]
            rintro ⟨h1, h2⟩
            have e1 := (htile_iff k u₁ hu₁).mp h1
            have e2 := (htile_iff k u₂ hu₂).mp h2
            omega
          · simp at hmem
      · -- 5. `fBotTop`
        rw [sat_fAlwaysAfter_inf_iff]
        intro a b hab ha
        simp only [I₀, Interval.mkInf_right] at ha
        rw [IntervalStructure.sat_imp, sat_fUnit_iff, IntervalStructure.sat_and,
          IntervalStructure.sat_imp, IntervalStructure.sat_imp]
        intro hunit
        simp only [Interval.mkInf_left, Interval.mkInf_right] at hunit
        obtain ⟨k, rfl⟩ : ∃ k, a = 1 + k := ⟨a - 1, by omega⟩
        subst hunit
        refine ⟨?_, ?_⟩
        · intro hz
          have hk0 := (hzero_iff k).mp hz
          apply (htile_iff k T.bottomTile hbot).mpr
          have hfin : (⟨k % 2 ^ n, Nat.mod_lt k (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) =
              ⟨0, Nat.two_pow_pos n⟩ := Fin.ext hk0
          rw [hfin]
          exact hfbot (k / 2 ^ n)
        · intro ht
          have hkt := (htop_iff k).mp ht
          apply (htile_iff k T.topTile htop).mpr
          have hfin : (⟨k % 2 ^ n, Nat.mod_lt k (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) =
              ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one⟩ := Fin.ext hkt
          rw [hfin]
          exact hftop (k / 2 ^ n)
      · -- 6. `fVert`
        rw [sat_fAlwaysAfter_inf_iff]
        intro a b hab ha
        simp only [I₀, Interval.mkInf_right] at ha
        rw [IntervalStructure.sat_imp, IntervalStructure.sat_and, sat_fUnit_iff,
          IntervalStructure.sat_neg]
        rintro ⟨hunit, hnotTop⟩
        simp only [Interval.mkInf_left, Interval.mkInf_right] at hunit
        obtain ⟨k, rfl⟩ : ∃ k, a = 1 + k := ⟨a - 1, by omega⟩
        subst hunit
        have hlt_top : k % 2 ^ n + 1 < 2 ^ n := by
          have h1 := Nat.mod_lt k (Nat.two_pow_pos n)
          have h2 : k % 2 ^ n ≠ 2 ^ n - 1 := fun h => hnotTop ((htop_iff k).mpr h)
          omega
        simp only [sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        intro u₁ hu₁
        rw [IntervalStructure.sat_imp, sat_fNextUnit_inf_iff]
        intro hsat_u₁
        have heq₁ := (htile_iff k u₁ hu₁).mp hsat_u₁
        have hdiv : (k + 1) / 2 ^ n = k / 2 ^ n := by
          have hdm := (Nat.div_add_mod k (2 ^ n)).symm
          have heq : k + 1 = 2 ^ n * (k / 2 ^ n) + (k % 2 ^ n + 1) := by omega
          rw [heq, Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt_top, Nat.add_zero]
        have hmod : (k + 1) % 2 ^ n = k % 2 ^ n + 1 := by
          have hdm := (Nat.div_add_mod k (2 ^ n)).symm
          have heq : k + 1 = 2 ^ n * (k / 2 ^ n) + (k % 2 ^ n + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_top]
        let u₂ := f (k / 2 ^ n) ⟨k % 2 ^ n + 1, hlt_top⟩
        have hmemV : (u₁, u₂.val) ∈ T.vert := by
          rw [← heq₁]
          exact hfV (k / 2 ^ n) (k % 2 ^ n) hlt_top
        simp only [sat_bigOr_iff, List.mem_map, vSuccs, List.mem_filter, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq]
        refine ⟨Formula.atom u₂.val, ⟨u₂.val, ⟨(u₁, u₂.val), ⟨hmemV, rfl, u₂.isLt⟩, rfl⟩, rfl⟩, ?_⟩
        have hnext_eq :
            Interval.mkInf (Interval.mkInf (1 + k) (1 + k + 1) hab).right
              ((Interval.mkInf (1 + k) (1 + k + 1) hab).right + 1) (Nat.lt_succ_self _) =
              unitAt (k + 1) := by
          ext <;> simp only [unitAt, Interval.mkInf_left, Interval.mkInf_right] <;> omega
        rw [hnext_eq]
        apply (htile_iff (k + 1) u₂.val u₂.isLt).mpr
        have hfin : (⟨(k + 1) % 2 ^ n, Nat.mod_lt (k + 1) (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) =
            ⟨k % 2 ^ n + 1, hlt_top⟩ := Fin.ext hmod
        rw [hdiv, hfin]
      · -- 7. `fHoriz`
        rw [sat_fAlwaysAfter_inf_iff]
        intro a b hab ha
        simp only [I₀, Interval.mkInf_right] at ha
        rw [IntervalStructure.sat_imp]
        intro hdist
        obtain ⟨ka, rfl⟩ : ∃ ka, a = 1 + ka := ⟨a - 1, by omega⟩
        obtain ⟨kb, rfl⟩ : ∃ kb, b = 1 + kb := ⟨b - 1, by omega⟩
        have hkab : ka < kb := by omega
        rw [fDist2n, IntervalStructure.sat_and, IntervalStructure.sat_box] at hdist
        have hsame := (hsame_iff ka kb hkab).mp hdist.1
        have hkb_eq : kb = ka + 2 ^ n := by
          have hge : ka + 2 ^ n ≤ kb := by
            by_contra hlt
            have hlt' : kb - ka < 2 ^ n := by omega
            have hpos : 0 < kb - ka := by omega
            have hdvd : (kb - ka) % 2 ^ n = 0 := by
              have h1 : kb = ka + (kb - ka) := by omega
              have h2 := Nat.add_mod ka (kb - ka) (2 ^ n)
              rw [← h1, ← hsame] at h2
              have hlt1 := Nat.mod_lt ka (Nat.two_pow_pos n)
              have hlt2 := Nat.mod_lt (kb - ka) (Nat.two_pow_pos n)
              by_cases hsum : ka % 2 ^ n + (kb - ka) % 2 ^ n < 2 ^ n
              · rw [Nat.mod_eq_of_lt hsum] at h2; omega
              · have hsub : (ka % 2 ^ n + (kb - ka) % 2 ^ n) % 2 ^ n =
                    ka % 2 ^ n + (kb - ka) % 2 ^ n - 2 ^ n := by
                  have := Nat.mod_eq_sub_mod (by omega : 2 ^ n ≤ ka % 2 ^ n + (kb - ka) % 2 ^ n)
                  rw [this, Nat.mod_eq_of_lt (by omega)]
                rw [hsub] at h2; omega
            rw [Nat.mod_eq_of_lt hlt'] at hdvd
            omega
          by_contra hne
          have hgt : ka + 2 ^ n < kb := by omega
          let J : Interval (⊤ : ℕ∞) :=
            Interval.mkInf (1 + ka) (1 + (ka + 2 ^ n)) (by have := Nat.two_pow_pos n; omega)
          have hnot := (IntervalStructure.sat_neg _ _ _).mp
            (hdist.2 J ⟨rfl, by simp only [J, Interval.mkInf_right]; omega⟩)
          exact hnot ((hsame_iff ka (ka + 2 ^ n) (by have := Nat.two_pow_pos n; omega)).mpr
            (Nat.add_mod_right ka (2 ^ n)).symm)
        subst hkb_eq
        simp only [sat_bigAnd_iff, List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        intro u₁ hu₁
        rw [IntervalStructure.sat_imp, sat_fFirstUnit_inf_iff, sat_fNextUnit_inf_iff]
        intro hsat_u₁
        have heq₁ := (htile_iff ka u₁ hu₁).mp hsat_u₁
        let u₂ := f (ka / 2 ^ n + 1) ⟨ka % 2 ^ n, Nat.mod_lt ka (Nat.two_pow_pos n)⟩
        have hmemH : (u₁, u₂.val) ∈ T.horiz := by
          rw [← heq₁]
          exact hfH (ka / 2 ^ n) ⟨ka % 2 ^ n, Nat.mod_lt ka (Nat.two_pow_pos n)⟩
        simp only [sat_bigOr_iff, List.mem_map, hSuccs, List.mem_filter, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq]
        refine ⟨Formula.atom u₂.val, ⟨u₂.val, ⟨(u₁, u₂.val), ⟨hmemH, rfl, u₂.isLt⟩, rfl⟩, rfl⟩, ?_⟩
        apply (htile_iff (ka + 2 ^ n) u₂.val u₂.isLt).mpr
        have hdiv : (ka + 2 ^ n) / 2 ^ n = ka / 2 ^ n + 1 :=
          Nat.add_div_right ka (Nat.two_pow_pos n)
        have hmod : (ka + 2 ^ n) % 2 ^ n = ka % 2 ^ n := Nat.add_mod_right ka (2 ^ n)
        have hfin :
            (⟨(ka + 2 ^ n) % 2 ^ n, Nat.mod_lt (ka + 2 ^ n) (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) =
            ⟨ka % 2 ^ n, Nat.mod_lt ka (Nat.two_pow_pos n)⟩ := Fin.ext hmod
        rw [hdiv, hfin]
  · -- Invalid `TilingInstance`: `tilingToFormula T = Formula.bot 0`, neither side holds.
    have hcond : (decide (0 < m) && decide (T.bottomTile < m) &&
        decide (T.topTile < m) && decide (0 < n)) = false := by
      by_contra hne
      have ht := Bool.eq_true_of_not_eq_false hne
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hvalid ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
    have hbot_eq : tilingToFormula T = Formula.bot 0 := by
      simp [tilingToFormula, m, n, hcond]
    rw [hbot_eq]
    constructor
    · rintro ⟨N, S, hsat⟩
      obtain ⟨I, hsat⟩ := (IntervalStructure.satisfies_iff S _).mp hsat
      exact False.elim (S.sat_bot I 0 hsat)
    · rintro ⟨h1, h2, h3, h4, _⟩
      exact False.elim (hvalid ⟨h1, h2, h3, h4⟩)

/-- **Lemma `lemma:hardness`** (Section 4 of `arXiv:0912.3429`):
there is a polynomial-time many-one reduction from the exponential-corridor tiling problem
to the satisfiability problem for `ABB`. -/
theorem hardness_reduction :
    Cslib.Complexity.PolyTimeReducible encTiling encFormula ExpCorridorTiling ABBSat :=
  ⟨tilingToFormula, computableInPolyTime_tilingToFormula,
    fun T => (tilingToFormula_mem_abbSat_iff T).symm⟩

/-- **`EXPSPACE`-hardness of `ABB` satisfiability over `ℕ`**:
combining `expCorridorTiling_expspaceHard` and `hardness_reduction`. -/
theorem abbSat_expspaceHard :
    Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE encFormula ABBSat :=
  expCorridorTiling_expspaceHard.trans hardness_reduction

end Papers.arxiv_0912_3429
