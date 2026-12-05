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

public import Papers.arxiv_0912_3429.Syntax
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Encodings for `ABB` Formulas and Exponential-Corridor Tiling

This module defines canonical polynomial-size binary encodings for `ABB` formulas
(`Formula ℕ`) and instances of the exponential-corridor tiling problem
(Section 4 of Montanari, Puppis, Sala, and Sciavicco, `arXiv:0912.3429`).

## Main definitions

* `Papers.arxiv_0912_3429.toPolish`: prefix-order tokenization of `Formula ℕ`.
* `Papers.arxiv_0912_3429.encFormula`: injective binary encoding `Formula ℕ ↪ List Bool`.
* `Papers.arxiv_0912_3429.ABBSat`: the satisfiability decision problem for `ABB` over `ℕ`.
* `Papers.arxiv_0912_3429.TilingInstance`: instance `(T, t_⊥, t_⊤, H, V, n)` of the
  exponential-corridor tiling problem.
* `Papers.arxiv_0912_3429.encTiling`: injective binary encoding `TilingInstance ↪ List Bool`
  with `numTiles` and `heightExp` in unary (`encUnary`).
* `Papers.arxiv_0912_3429.ExpCorridorTiling`: the exponential-corridor tiling language.

## Main results

* `Papers.arxiv_0912_3429.toPolish_length`: `(toPolish φ).length = φ.size`.
* `Papers.arxiv_0912_3429.size_le_length_encFormula`: `φ.size ≤ (encFormula φ).length`.
* `Papers.arxiv_0912_3429.normPolish_toPolish`: double-negation elimination on Polish lists
  matches `Formula.normNeg`.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing.MultiTapeTM

/-! ### Prefix-order encoding of `ABB` formulas -/

/-- Prefix-order (Polish) token stream of a formula over `ℕ`.
Tags: `0` = propositional variable `n`, `1` = negation, `2` = disjunction,
`3` = `⟨A⟩`, `4` = `⟨B⟩`, `5` = `⟨B̄⟩`. -/
def toPolish : Formula ℕ → List (ℕ × ℕ)
  | .atom n => [(0, n)]
  | .neg φ => (1, 0) :: toPolish φ
  | .or φ₁ φ₂ => (2, 0) :: (toPolish φ₁ ++ toPolish φ₂)
  | .diamond .A φ => (3, 0) :: toPolish φ
  | .diamond .B φ => (4, 0) :: toPolish φ
  | .diamond .BBar φ => (5, 0) :: toPolish φ

theorem toPolish_atom (n : ℕ) : toPolish (.atom n) = [(0, n)] := by rfl

theorem toPolish_neg (φ : Formula ℕ) : toPolish (.neg φ) = (1, 0) :: toPolish φ := by rfl

theorem toPolish_or (φ₁ φ₂ : Formula ℕ) :
    toPolish (.or φ₁ φ₂) = (2, 0) :: (toPolish φ₁ ++ toPolish φ₂) := by rfl

theorem toPolish_diamondA (φ : Formula ℕ) :
    toPolish (.diamond .A φ) = (3, 0) :: toPolish φ := by rfl

theorem toPolish_diamondB (φ : Formula ℕ) :
    toPolish (.diamond .B φ) = (4, 0) :: toPolish φ := by rfl

theorem toPolish_diamondBBar (φ : Formula ℕ) :
    toPolish (.diamond .BBar φ) = (5, 0) :: toPolish φ := by rfl

theorem toPolish_length (φ : Formula ℕ) : (toPolish φ).length = φ.size := by
  induction φ with
  | atom _ => rfl
  | neg φ ih => simp [toPolish, ih, Nat.add_comm]
  | or φ₁ φ₂ ih₁ ih₂ => simp [toPolish, ih₁, ih₂, Nat.add_comm]
  | diamond R φ ih =>
    cases R <;> simp [toPolish, ih, Nat.add_comm]

theorem toPolish_prefix_inj :
    ∀ {φ ψ : Formula ℕ} {r₁ r₂ : List (ℕ × ℕ)},
      toPolish φ ++ r₁ = toPolish ψ ++ r₂ → φ = ψ ∧ r₁ = r₂ := by
  intro φ
  induction φ with
  | atom n =>
    intro ψ r₁ r₂ h
    cases ψ with
    | atom m =>
      simp only [toPolish, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
      exact ⟨congrArg Formula.atom h.1.2, h.2⟩
    | neg _ => simp [toPolish] at h
    | or _ _ => simp [toPolish] at h
    | diamond R _ => cases R <;> simp [toPolish] at h
  | neg φ ih =>
    intro ψ r₁ r₂ h
    cases ψ with
    | neg ψ' =>
      simp only [toPolish, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih h.2
      exact ⟨congrArg Formula.neg h1, h2⟩
    | atom _ => simp [toPolish] at h
    | or _ _ => simp [toPolish] at h
    | diamond R _ => cases R <;> simp [toPolish] at h
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro ψ r₁ r₂ h
    cases ψ with
    | or ψ₁ ψ₂ =>
      simp only [toPolish, List.cons_append, List.cons.injEq, List.append_assoc] at h
      obtain ⟨h1, hrest⟩ := ih₁ h.2
      obtain ⟨h2, hr⟩ := ih₂ hrest
      exact ⟨by rw [h1, h2], hr⟩
    | atom _ => simp [toPolish] at h
    | neg _ => simp [toPolish] at h
    | diamond R _ => cases R <;> simp [toPolish] at h
  | diamond R φ ih =>
    intro ψ r₁ r₂ h
    cases ψ with
    | diamond R' ψ' =>
      cases R <;> cases R' <;> simp only [toPolish, List.cons_append, List.cons.injEq,
        Prod.mk.injEq] at h
      all_goals try (exact False.elim (by omega))
      all_goals
        obtain ⟨h1, h2⟩ := ih h.2
        exact ⟨congrArg (Formula.diamond _) h1, h2⟩
    | atom _ => cases R <;> simp [toPolish] at h
    | neg _ => cases R <;> simp [toPolish] at h
    | or _ _ => cases R <;> simp [toPolish] at h

theorem toPolish_injective : Function.Injective toPolish := by
  intro φ ψ h
  have h' : toPolish φ ++ [] = toPolish ψ ++ [] := by simpa using h
  exact (toPolish_prefix_inj h').1

/-- Canonical binary encoding of `ABB` formulas via framed Polish token lists. -/
def encFormula : Formula ℕ ↪ List Bool :=
  ⟨fun φ => encList (encPair encNat encNat) (toPolish φ),
    (encList (encPair encNat encNat)).injective.comp toPolish_injective⟩

theorem encFormula_apply (φ : Formula ℕ) :
    encFormula φ = encList (encPair encNat encNat) (toPolish φ) := by rfl

theorem size_le_length_encFormula (φ : Formula ℕ) : φ.size ≤ (encFormula φ).length := by
  rw [← toPolish_length, encFormula_apply]
  exact length_le_length_encList (encPair encNat encNat) (toPolish φ)

theorem subformulaCount_le_length_encFormula (φ : Formula ℕ) :
    φ.subformulaCount ≤ (encFormula φ).length :=
  (Formula.subformulaCount_le_size φ).trans (size_le_length_encFormula φ)

theorem length_encFormula_pos (φ : Formula ℕ) : 0 < (encFormula φ).length :=
  lt_of_lt_of_le (Formula.size_pos φ) (size_le_length_encFormula φ)

/-- `toPolish` is a zero-overhead identity under `encFormula`. -/
theorem computableInPolyTime_toPolish :
    ComputableInPolyTime toPolish encFormula (encList (encPair encNat encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Any polynomial-time construction of Polish token lists yields a polynomial-time formula map. -/
theorem computableInPolyTime_of_toPolish {α : Type*} {encIn : α ↪ List Bool}
    {f : α → Formula ℕ}
    (hf : ComputableInPolyTime (fun a => toPolish (f a)) encIn
      (encList (encPair encNat encNat))) :
    ComputableInPolyTime f encIn encFormula := by
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := hf
  exact ⟨t, s, ht, hs, k, S, hfin, tm, fun a => by simpa [encFormula_apply] using htm a⟩

/-! ### Double-negation normalization on Polish token lists -/

/-- Cancel adjacent `(1, 0), (1, 0)` negation pairs from right to left. -/
def normPolishStep (tok : ℕ × ℕ) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match tok, acc with
  | (1, 0), (1, 0) :: tl => tl
  | _, _ => tok :: acc

/-- Double-negation elimination directly on Polish token streams. -/
def normPolish (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.foldr normPolishStep []

theorem normPolishStep_nil (tok : ℕ × ℕ) : normPolishStep tok [] = [tok] := by
  rcases tok with ⟨a, b⟩; simp [normPolishStep]

theorem normPolishStep_cons (tok hd : ℕ × ℕ) (tl : List (ℕ × ℕ)) :
    normPolishStep tok (hd :: tl) =
      if tok = (1, 0) ∧ hd = (1, 0) then tl else tok :: hd :: tl := by
  rcases tok with ⟨a, b⟩
  rcases hd with ⟨c, d⟩
  by_cases h1 : a = 1 ∧ b = 0
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases h2 : c = 1 ∧ d = 0
    · rcases h2 with ⟨rfl, rfl⟩
      rfl
    · simp [normPolishStep, h2]
  · simp [normPolishStep, h1]

theorem normPolish_eq_foldl_reverse (l : List (ℕ × ℕ)) :
    normPolish l = l.reverse.foldl (fun acc tok => normPolishStep tok acc) [] := by
  simp [normPolish, List.foldl_reverse]

private theorem foldr_normPolishStep_toPolish (φ : Formula ℕ) :
    ∀ acc : List (ℕ × ℕ),
      (toPolish φ).foldr normPolishStep acc = toPolish φ.normNeg ++ acc := by
  induction φ with
  | atom n =>
    intro acc
    rfl
  | neg φ ih =>
    intro acc
    simp only [toPolish, List.foldr_cons, ih, Formula.normNeg_neg]
    cases hφ : φ.normNeg with
    | neg ψ =>
      simp only [toPolish, List.cons_append, normPolishStep, Formula.dualNeg_neg]
    | atom n =>
      simp only [toPolish, List.cons_append, List.nil_append, normPolishStep, Formula.dualNeg_atom]
    | or ψ₁ ψ₂ =>
      simp only [toPolish, List.cons_append, normPolishStep, Formula.dualNeg_or]
    | diamond R ψ =>
      cases R <;> simp only [toPolish, List.cons_append, normPolishStep, Formula.dualNeg_diamond]
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro acc
    simp only [toPolish, List.foldr_cons, List.foldr_append, ih₂, ih₁, Formula.normNeg_or,
      normPolishStep, List.cons_append, List.append_assoc]
  | diamond R φ ih =>
    intro acc
    cases R <;>
      simp only [toPolish, List.foldr_cons, ih, Formula.normNeg_diamond, normPolishStep,
        List.cons_append]

/-- Double-negation elimination on Polish token streams matches `Formula.normNeg` exactly. -/
theorem normPolish_toPolish (φ : Formula ℕ) :
    normPolish (toPolish φ) = toPolish φ.normNeg := by
  simpa [normPolish] using foldr_normPolishStep_toPolish φ []

/-! ### The `ABB` satisfiability language -/

/-- The satisfiability decision problem for `ABB` over `ℕ` (finite or infinite `ℕ`-intervals). -/
def ABBSat : Set (Formula ℕ) :=
  { φ | Satisfiable φ }

theorem mem_abbSat_iff (φ : Formula ℕ) : φ ∈ ABBSat ↔ Satisfiable φ :=
  Iff.rfl

/-! ### Exponential-corridor tiling problem -/

/-- An instance `(T, t_⊥, t_⊤, H, V, n)` of the exponential-corridor tiling problem
(Section 4 of `arXiv:0912.3429`). The tile set is `{0, …, numTiles - 1}`, and both `numTiles`
and `heightExp` (`n`) are encoded in unary. -/
@[ext]
structure TilingInstance where
  /-- Number of tiles `|T|`. -/
  numTiles : ℕ
  /-- Bottom-row tile `t_⊥ ∈ T`. -/
  bottomTile : ℕ
  /-- Top-row tile `t_⊤ ∈ T`. -/
  topTile : ℕ
  /-- Horizontal adjacency relation `H ⊆ T × T`. -/
  horiz : List (ℕ × ℕ)
  /-- Vertical adjacency relation `V ⊆ T × T`. -/
  vert : List (ℕ × ℕ)
  /-- Positive corridor height exponent `n` (corridor height is `2 ^ n`). -/
  heightExp : ℕ
  deriving DecidableEq

/-- Canonical encoding of `TilingInstance` with `numTiles` and `heightExp` in unary. -/
enc_structure encTiling : TilingInstance where
  numTiles : encUnary,
  bottomTile : encNat,
  topTile : encNat,
  horiz : (encList (encPair encNat encNat)),
  vert : (encList (encPair encNat encNat)),
  heightExp : encUnary

/-- Validity and existence of a tiling `f : ℕ × {0, …, 2^n - 1} → T` satisfying
conditions (i)–(iv) of Section 4 in `arXiv:0912.3429`. -/
def TilingInstance.HasTiling (T : TilingInstance) : Prop :=
  0 < T.numTiles ∧ T.bottomTile < T.numTiles ∧ T.topTile < T.numTiles ∧ 0 < T.heightExp ∧
  ∃ f : ℕ → Fin (2 ^ T.heightExp) → Fin T.numTiles,
    (∀ x, (f x ⟨0, Nat.two_pow_pos T.heightExp⟩).val = T.bottomTile) ∧
    (∀ x, (f x ⟨2 ^ T.heightExp - 1,
      Nat.sub_lt (Nat.two_pow_pos T.heightExp) Nat.zero_lt_one⟩).val = T.topTile) ∧
    (∀ x (y : Fin (2 ^ T.heightExp)), ((f x y).val, (f (x + 1) y).val) ∈ T.horiz) ∧
    (∀ x (y : ℕ) (hy : y + 1 < 2 ^ T.heightExp),
      ((f x ⟨y, Nat.lt_of_succ_lt hy⟩).val, (f x ⟨y + 1, hy⟩).val) ∈ T.vert)

theorem TilingInstance.hasTiling_iff (T : TilingInstance) :
    T.HasTiling ↔
      0 < T.numTiles ∧ T.bottomTile < T.numTiles ∧ T.topTile < T.numTiles ∧ 0 < T.heightExp ∧
      ∃ f : ℕ → Fin (2 ^ T.heightExp) → Fin T.numTiles,
        (∀ x, (f x ⟨0, Nat.two_pow_pos T.heightExp⟩).val = T.bottomTile) ∧
        (∀ x, (f x ⟨2 ^ T.heightExp - 1,
          Nat.sub_lt (Nat.two_pow_pos T.heightExp) Nat.zero_lt_one⟩).val = T.topTile) ∧
        (∀ x (y : Fin (2 ^ T.heightExp)), ((f x y).val, (f (x + 1) y).val) ∈ T.horiz) ∧
        (∀ x (y : ℕ) (hy : y + 1 < 2 ^ T.heightExp),
          ((f x ⟨y, Nat.lt_of_succ_lt hy⟩).val, (f x ⟨y + 1, hy⟩).val) ∈ T.vert) :=
  Iff.rfl

/-- The exponential-corridor tiling decision problem. -/
def ExpCorridorTiling : Set TilingInstance :=
  { T | T.HasTiling }

theorem mem_expCorridorTiling_iff (T : TilingInstance) :
    T ∈ ExpCorridorTiling ↔ T.HasTiling :=
  Iff.rfl

/-! ### Elementary exponential-dominates-polynomial bound -/

/-- Every polynomial `(n + 1) ^ d` is dominated by a constant multiple of `2 ^ n`. -/
theorem exists_mul_two_pow_ge_pow (d : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, (n + 1) ^ d ≤ K * 2 ^ n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, fun n => by simp [Nat.one_le_two_pow]⟩
  · have hstep : ∀ m : ℕ, 2 * d ≤ m → (m + 1) ^ d ≤ 2 * m ^ d := by
      intro m hm
      have haux : ∀ j ≤ d, (m + 1) ^ j * (2 * d - j) ≤ 2 * d * m ^ j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have hj' := ih (by omega)
          have hmul : (m + 1) * (2 * d - (j + 1)) ≤ m * (2 * d - j) := by
            have h1 : 2 * d - j = (2 * d - (j + 1)) + 1 := by omega
            rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
            omega
          calc (m + 1) ^ (j + 1) * (2 * d - (j + 1))
              = (m + 1) ^ j * ((m + 1) * (2 * d - (j + 1))) := by rw [pow_succ]; ring
            _ ≤ (m + 1) ^ j * (m * (2 * d - j)) := Nat.mul_le_mul_left _ hmul
            _ = ((m + 1) ^ j * (2 * d - j)) * m := by ring
            _ ≤ (2 * d * m ^ j) * m := Nat.mul_le_mul_right m hj'
            _ = 2 * d * m ^ (j + 1) := by rw [pow_succ]; ring
      have hfinal := haux d le_rfl
      have hsub : 2 * d - d = d := by omega
      rw [hsub] at hfinal
      exact Nat.le_of_mul_le_mul_right (by linarith) hd
    refine ⟨(2 * d + 1) ^ d, fun n => ?_⟩
    induction n with
    | zero =>
      simp only [Nat.zero_add, one_pow, pow_zero, Nat.mul_one]
      exact Nat.one_le_pow d _ (by omega)
    | succ n ih =>
      by_cases hn : n + 1 < 2 * d
      · calc (n + 1 + 1) ^ d = (n + 2) ^ d := rfl
          _ ≤ (2 * d + 1) ^ d := Nat.pow_le_pow_left (by omega) d
          _ ≤ (2 * d + 1) ^ d * 2 ^ (n + 1) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      · have hle : 2 * d ≤ n + 1 := by omega
        have h2 := hstep (n + 1) hle
        rw [pow_succ]
        nlinarith

/-- Any polynomially bounded function `s : ℕ → ℕ` is `O(2 ^ n)`. -/
theorem exists_mul_two_pow_ge_of_polyBounded {s : ℕ → ℕ} (hs : Cslib.PolynomiallyBounded s) :
    ∃ K : ℕ, ∀ n : ℕ, s n ≤ K * 2 ^ n := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  obtain ⟨K, hK⟩ := exists_mul_two_pow_ge_pow d
  exact ⟨c * K, fun n => (hcd n).trans (by
    calc c * (n + 1) ^ d ≤ c * (K * 2 ^ n) := Nat.mul_le_mul_left c (hK n)
      _ = c * K * 2 ^ n := by ring)⟩

end Papers.arxiv_0912_3429
