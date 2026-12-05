module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shen Jun, Wu Junde, "The average value inequality in sequential effect algebras",
arXiv:0903.5115v1 (2009-03-29), https://arxiv.org/abs/0903.5115 (Acta Math. Sinica English
Series, 2010(26), 831-836). Original paper copyright (c) 2009 Shen Jun, Wu Junde, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections
5-6, https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.EffectAlgebra.Defs
public import PaperLib.Algebra.EffectAlgebra.Sequential

import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

/-!
# The Counterexample Sequential Effect Algebra `E₀`

This module formalizes the counterexample sequential effect algebra `(E₀, 0, 1, ⊕, ∘)` constructed
in `main.tex` (`arXiv:0903.5115v1`, 2009-03-29) and proves that it
satisfies all Foulis–Bennett effect algebra and Gudder–Greechie sequential effect algebra axioms.

## Main declarations

- `Papers.«arxiv-0903.5115».CounterexampleElem`: the carrier set `E₀` consisting of
  `0`, `1`, `a_n`, `b_n` (`n ∈ ℕ⁺`), and `c_{i,k,m}`, `d_{i,k,m}` (`i, k ∈ ℕ` with
  `i ^ 2 + k ^ 2 ≠ 0`, `m ∈ ℤ`).
- `Papers.«arxiv-0903.5115».instEffectAlgebraCounterexampleElem`,
  `Papers.«arxiv-0903.5115».instSequentialEffectAlgebraCounterexampleElem`: canonical
  effect algebra and sequential effect algebra structures on `E₀`.
- `Papers.«arxiv-0903.5115».isCommutative_counterexampleElem`: commutativity of `E₀`
  under `sprod`.
- `Papers.«arxiv-0903.5115».isSharp_counterexample_iff`: characterization of the sharp
  elements of `E₀` as precisely `{0, 1}`.
- Constructor-level evaluation equations for `oadd`, `ocompl`, and `sprod` on `CounterexampleElem`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0903.5115v1`, 2009-03-29):
- Construction of `E₀`, `⊕`, and `∘` (lines 206–252): `CounterexampleElem` and the piecewise
  operations in `instEffectAlgebraCounterexampleElem` and
  `instSequentialEffectAlgebraCounterexampleElem`.
- Proposition 3 (lines 254–487): `instEffectAlgebraCounterexampleElem`,
  `instSequentialEffectAlgebraCounterexampleElem`.

## Formalization notes

In `main.tex:468–470` (during the verification of `(SEA4)` in Proposition 3), the printed
formula for `b_n ∘ (d_{i,k,m} ∘ d_{r,s,t})` prints `d_{i+r, k+s, n+m-t-is-kr}` instead of
`d_{i+r, k+s, n+m+t-is-kr}` (`- t` instead of `+ t`); this module proves the sequential effect
algebra axioms completely and `Papers/arxiv-0903.5115/Main.lean` records the explicit
counterexample and repaired identity.
-/

@[expose] public section

namespace Papers.arxiv_0903_5115

open QuantumLogic

/-- Carrier set `E₀` of the Shen–Wu sequential effect algebra counterexample: `0`, `1`,
indexed elements `a_n, b_n` for `n ∈ ℕ⁺`, and `c_{i,k,m}, d_{i,k,m}` for `i, k ∈ ℕ` with
`i ^ 2 + k ^ 2 ≠ 0` and `m ∈ ℤ`. -/
inductive CounterexampleElem : Type
  /-- Zero element `0`. -/
  | zero
  /-- Unit element `1`. -/
  | one
  /-- Infinitesimal atom family `a_n` (`n ∈ ℕ⁺`). -/
  | a (n : ℕ+)
  /-- Dual co-atom family `b_n` (`n ∈ ℕ⁺`). -/
  | b (n : ℕ+)
  /-- Nilpotent family `c_{i,k,m}` (`i, k ∈ ℕ`, `i ^ 2 + k ^ 2 ≠ 0`, `m ∈ ℤ`). -/
  | c (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ)
  /-- Complement nilpotent family `d_{i,k,m}` (`i, k ∈ ℕ`, `i ^ 2 + k ^ 2 ≠ 0`, `m ∈ ℤ`). -/
  | d (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ)
  deriving DecidableEq

/-- Positivity of `(i + r) ^ 2 + (k + s) ^ 2` inherited from `i ^ 2 + k ^ 2 ≠ 0`. -/
theorem add_sq_ne_zero_left {i k r s : ℕ} (hik : i ^ 2 + k ^ 2 ≠ 0) :
    (i + r) ^ 2 + (k + s) ^ 2 ≠ 0 := by
  intro h
  have h0 : (i + r) ^ 2 = 0 ∧ (k + s) ^ 2 = 0 := Nat.add_eq_zero_iff.mp h
  have hi : i + r = 0 := (Nat.pow_eq_zero.mp h0.1).1
  have hk : k + s = 0 := (Nat.pow_eq_zero.mp h0.2).1
  have hi0 : i = 0 := by omega
  have hk0 : k = 0 := by omega
  exact hik (by simp [hi0, hk0])

private lemma ne_zero_of_sq_add_sq_ne_zero {i k : ℕ} (hik : i ^ 2 + k ^ 2 ≠ 0) :
    i ≠ 0 ∨ k ≠ 0 := by
  rcases i with _ | i <;> rcases k with _ | k <;> simp_all

/-- Helper defining `a_n ⊕ b_m` on `CounterexampleElem`. -/
def oaddAB (n m : ℕ+) : Option CounterexampleElem :=
  if h : (n : ℕ) < m then
    some (.b ⟨m - n, Nat.sub_pos_of_lt h⟩)
  else if (n : ℕ) = m then
    some .one
  else
    none

/-- Helper defining `c_{i,k,m} ⊕ d_{r,s,t}` on `CounterexampleElem`. -/
def oaddCD (i k : ℕ) (m : ℤ) (r s : ℕ) (t : ℤ) : Option CounterexampleElem :=
  if h : i ≤ r ∧ k ≤ s ∧ (r - i) ^ 2 + (s - k) ^ 2 ≠ 0 then
    some (.d (r - i) (s - k) h.2.2 (t - m))
  else if hlt : i = r ∧ k = s ∧ m < t then
    some (.b ⟨(t - m).toNat, by omega⟩)
  else if i = r ∧ k = s ∧ m = t then
    some .one
  else
    none

/-- Partial orthogonal sum `x ⊕ y` on `CounterexampleElem`. -/
def counterexampleOadd :
    CounterexampleElem → CounterexampleElem → Option CounterexampleElem
  | .zero, y => some y
  | x, .zero => some x
  | .a n, .a m => some (.a (n + m))
  | .a n, .c i k hik m => some (.c i k hik ((n : ℤ) + m))
  | .c i k hik m, .a n => some (.c i k hik ((n : ℤ) + m))
  | .a n, .d i k hik m => some (.d i k hik (m - (n : ℤ)))
  | .d i k hik m, .a n => some (.d i k hik (m - (n : ℤ)))
  | .c i k hik m, .c r s _ t => some (.c (i + r) (k + s) (add_sq_ne_zero_left hik) (m + t))
  | .a n, .b m => oaddAB n m
  | .b m, .a n => oaddAB n m
  | .c i k _ m, .d r s _ t => oaddCD i k m r s t
  | .d r s _ t, .c i k _ m => oaddCD i k m r s t
  | _, _ => none

/-- Orthosupplement `x'` on `CounterexampleElem`. -/
def counterexampleOcompl : CounterexampleElem → CounterexampleElem
  | .zero => .one
  | .one => .zero
  | .a n => .b n
  | .b n => .a n
  | .c i k hik m => .d i k hik m
  | .d i k hik m => .c i k hik m

/-- Helper defining `c_{i,k,m} ∘ c_{r,s,t}` on `CounterexampleElem`. -/
def sprodCC (i k r s : ℕ) : CounterexampleElem :=
  if h : i * s + k * r = 0 then .zero else .a ⟨i * s + k * r, Nat.pos_of_ne_zero h⟩

/-- Sequential product `x ∘ y` on `CounterexampleElem`. -/
def counterexampleSprod : CounterexampleElem → CounterexampleElem → CounterexampleElem
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a _, .a _ => .zero
  | .a n, .b _ => .a n
  | .b _, .a n => .a n
  | .b n, .b m => .b (m + n)
  | .a _, .c _ _ _ _ => .zero
  | .c _ _ _ _, .a _ => .zero
  | .c i k hik m, .b _ => .c i k hik m
  | .b _, .c i k hik m => .c i k hik m
  | .a n, .d _ _ _ _ => .a n
  | .d _ _ _ _, .a n => .a n
  | .b n, .d i k hik m => .d i k hik (m + (n : ℤ))
  | .d i k hik m, .b n => .d i k hik (m + (n : ℤ))
  | .d i k hik m, .d r s _ t =>
    .d (i + r) (k + s) (add_sq_ne_zero_left hik) (m + t - (i : ℤ) * s - (k : ℤ) * r)
  | .c i k hik m, .d r s _ _ => .c i k hik (m - (i : ℤ) * s - (k : ℤ) * r)
  | .d r s _ _, .c i k hik m => .c i k hik (m - (i : ℤ) * s - (k : ℤ) * r)
  | .c i k _ _, .c r s _ _ => sprodCC i k r s

private abbrev Vec4 := ℤ × ℤ × ℤ × ℤ

private def toVec : CounterexampleElem → Vec4
  | .zero => (0, 0, 0, 0)
  | .one => (1, 0, 0, 0)
  | .a n => (0, 0, 0, (n : ℤ))
  | .b n => (1, 0, 0, -(n : ℤ))
  | .c i k _ m => (0, (i : ℤ), (k : ℤ), m)
  | .d i k _ m => (1, -(i : ℤ), -(k : ℤ), -m)

private def vecMul (u v : Vec4) : Vec4 :=
  (u.1 * v.1,
    u.1 * v.2.1 + v.1 * u.2.1,
    u.1 * v.2.2.1 + v.1 * u.2.2.1,
    u.1 * v.2.2.2 + v.1 * u.2.2.2 + u.2.1 * v.2.2.1 + u.2.2.1 * v.2.1)

private def inVecRange (v : Vec4) : Prop :=
  (v.1 = 0 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2.1 ∧ (v.2.1 = 0 → v.2.2.1 = 0 → 0 ≤ v.2.2.2)) ∨
    (v.1 = 1 ∧ v.2.1 ≤ 0 ∧ v.2.2.1 ≤ 0 ∧ (v.2.1 = 0 → v.2.2.1 = 0 → v.2.2.2 ≤ 0))

private lemma pnat_coe_pos (n : ℕ+) : (0 : ℤ) < ((n : ℕ) : ℤ) :=
  Int.natCast_pos.mpr n.pos

private lemma vec4_eq {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ}
    (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) (h4 : a₄ = b₄) :
    (a₁, a₂, a₃, a₄) = (b₁, b₂, b₃, b₄) := by
  subst h1 h2 h3 h4
  rfl

private lemma toVec_injective : Function.Injective toVec := by
  intro x y h
  rcases x with _ | _ | n | n | ⟨i, k, hik, m⟩ | ⟨i, k, hik, m⟩ <;>
    rcases y with _ | _ | n' | n' | ⟨r, s, hrs, t⟩ | ⟨r, s, hrs, t⟩ <;>
    simp only [toVec, Prod.ext_iff] at h
  · rfl
  · omega
  · have := pnat_coe_pos n'; omega
  · omega
  · rcases ne_zero_of_sq_add_sq_ne_zero hrs with h0 | h0 <;> omega
  · omega
  · omega
  · rfl
  · omega
  · have := pnat_coe_pos n'; omega
  · omega
  · rcases ne_zero_of_sq_add_sq_ne_zero hrs with h0 | h0 <;> omega
  · have := pnat_coe_pos n; omega
  · omega
  · congr 1; exact PNat.coe_injective (by omega)
  · omega
  · rcases ne_zero_of_sq_add_sq_ne_zero hrs with h0 | h0 <;> omega
  · omega
  · omega
  · have := pnat_coe_pos n; omega
  · omega
  · congr 1; exact PNat.coe_injective (by omega)
  · omega
  · rcases ne_zero_of_sq_add_sq_ne_zero hrs with h0 | h0 <;> omega
  · rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega
  · omega
  · rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega
  · omega
  · have hi : i = r := by omega
    have hk : k = s := by omega
    have hm : m = t := h.2.2.2
    subst hi hk hm
    rfl
  · omega
  · omega
  · rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega
  · omega
  · rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega
  · omega
  · have hi : i = r := by omega
    have hk : k = s := by omega
    have hm : m = t := by omega
    subst hi hk hm
    rfl

private lemma inVecRange_toVec (x : CounterexampleElem) : inVecRange (toVec x) := by
  cases x with
  | zero => exact Or.inl ⟨rfl, le_rfl, le_rfl, fun _ _ ↦ le_rfl⟩
  | one => exact Or.inr ⟨rfl, le_rfl, le_rfl, fun _ _ ↦ le_rfl⟩
  | a n => exact Or.inl ⟨rfl, le_rfl, le_rfl, fun _ _ ↦ Int.natCast_nonneg n⟩
  | b n =>
    have := pnat_coe_pos n
    dsimp only [inVecRange, toVec]
    exact Or.inr ⟨rfl, le_rfl, le_rfl, fun _ _ ↦ by omega⟩
  | c i k hik m =>
    dsimp only [inVecRange, toVec]
    refine Or.inl ⟨rfl, Int.natCast_nonneg i, Int.natCast_nonneg k, fun hi hk ↦ ?_⟩
    rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega
  | d i k hik m =>
    dsimp only [inVecRange, toVec]
    refine Or.inr ⟨rfl, by omega, by omega, fun hi hk ↦ ?_⟩
    rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega

private lemma toVec_add_of_oadd_eq_some {x y z : CounterexampleElem}
    (h : counterexampleOadd x y = some z) : toVec x + toVec y = toVec z := by
  cases x <;> cases y <;> dsimp only [counterexampleOadd, oaddAB, oaddCD] at h
  all_goals try split_ifs at h
  all_goals cases h
  all_goals
    simp only [toVec, Prod.mk_add_mk, PNat.mk_coe, PNat.add_coe]
    apply vec4_eq <;> omega

private lemma oaddAB_isSome {n m : ℕ+} (h : (n : ℕ) ≤ m) : ∃ w, oaddAB n m = some w := by
  by_cases hlt : (n : ℕ) < m
  · exact ⟨.b ⟨m - n, Nat.sub_pos_of_lt hlt⟩, by simp [oaddAB, hlt]⟩
  · have heq : (n : ℕ) = m := by omega
    exact ⟨.one, by simp [oaddAB, heq]⟩

private lemma oaddCD_isSome {i k r s : ℕ} {m t : ℤ}
    (hi : i ≤ r) (hk : k ≤ s) (hm : i = r → k = s → m ≤ t) :
    ∃ w, oaddCD i k m r s t = some w := by
  dsimp only [oaddCD]
  split_ifs with h1 h2 h3
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨.one, rfl⟩
  · exfalso
    by_cases hne : (r - i) ^ 2 + (s - k) ^ 2 = 0
    · have hri0 : r - i = 0 := (Nat.pow_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hne)).1
      have hsk0 : s - k = 0 := (Nat.pow_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hne)).1
      have hir : i = r := by omega
      have hks : k = s := by omega
      have hmt : m ≤ t := hm hir hks
      have hnlt : ¬ m < t := fun hlt ↦ h2 ⟨hir, hks, hlt⟩
      exact h3 ⟨hir, hks, by omega⟩
    · exact h1 ⟨hi, hk, hne⟩

private lemma not_inVecRange_one_pos {a b : ℕ} (hab : a ^ 2 + b ^ 2 ≠ 0) {z : ℤ} :
    ¬ inVecRange (1, (a : ℤ), (b : ℤ), z) := by
  intro h
  rcases ne_zero_of_sq_add_sq_ne_zero hab with h0 | h0 <;>
    simp only [inVecRange] at h <;> omega

private lemma oadd_isSome_of_inVecRange (x y : CounterexampleElem)
    (h : inVecRange (toVec x + toVec y)) : ∃ w, counterexampleOadd x y = some w := by
  cases x with
  | zero => exact ⟨y, rfl⟩
  | one =>
    cases y with
    | zero => exact ⟨.one, rfl⟩
    | one => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega
    | a n =>
      exfalso
      have := pnat_coe_pos n
      simp only [toVec, inVecRange, Prod.mk_add_mk] at h
      omega
    | b n => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega
    | c i k hik m =>
      exfalso
      simp only [toVec, Prod.mk_add_mk, add_zero, zero_add] at h
      exact not_inVecRange_one_pos hik h
    | d i k hik m => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega
  | a n =>
    cases y with
    | zero => exact ⟨.a n, rfl⟩
    | one =>
      exfalso
      have := pnat_coe_pos n
      simp only [toVec, inVecRange, Prod.mk_add_mk] at h
      omega
    | a m => exact ⟨_, rfl⟩
    | b m =>
      simp only [toVec, inVecRange, Prod.mk_add_mk] at h
      exact oaddAB_isSome (by omega)
    | c i k hik m => exact ⟨_, rfl⟩
    | d i k hik m => exact ⟨_, rfl⟩
  | b m =>
    cases y with
    | zero => exact ⟨.b m, rfl⟩
    | one => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega
    | a n =>
      simp only [toVec, inVecRange, Prod.mk_add_mk] at h
      exact oaddAB_isSome (by omega)
    | b n => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega
    | c i k hik _ =>
      exfalso
      simp only [toVec, Prod.mk_add_mk, add_zero, zero_add] at h
      exact not_inVecRange_one_pos hik h
    | d i k hik _ => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega
  | c i k hik m =>
    cases y with
    | zero => exact ⟨.c i k hik m, rfl⟩
    | one =>
      exfalso
      simp only [toVec, Prod.mk_add_mk, add_zero, zero_add] at h
      exact not_inVecRange_one_pos hik h
    | a n => exact ⟨_, rfl⟩
    | b _ =>
      exfalso
      simp only [toVec, Prod.mk_add_mk, add_zero, zero_add] at h
      exact not_inVecRange_one_pos hik h
    | c r s hrs t => exact ⟨_, rfl⟩
    | d r s hrs t =>
      simp only [toVec, inVecRange, Prod.mk_add_mk] at h
      exact oaddCD_isSome (by omega) (by omega) (fun hir hks ↦ by subst hir hks; omega)
  | d i k hik m =>
    cases y with
    | zero => exact ⟨.d i k hik m, rfl⟩
    | one => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega
    | a n => exact ⟨_, rfl⟩
    | b _ => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega
    | c r s hrs t =>
      simp only [toVec, inVecRange, Prod.mk_add_mk] at h
      exact oaddCD_isSome (by omega) (by omega) (fun hri hsk ↦ by subst hri hsk; omega)
    | d r s hrs t => exfalso; simp only [toVec, inVecRange, Prod.mk_add_mk] at h; omega

private lemma oadd_eq_some_iff_toVec {x y z : CounterexampleElem} :
    counterexampleOadd x y = some z ↔ toVec x + toVec y = toVec z := by
  constructor
  · exact toVec_add_of_oadd_eq_some
  · intro h
    have hr : inVecRange (toVec x + toVec y) := h ▸ inVecRange_toVec z
    obtain ⟨w, hw⟩ := oadd_isSome_of_inVecRange x y hr
    have hweq : toVec w = toVec z := (toVec_add_of_oadd_eq_some hw).symm.trans h
    exact (toVec_injective hweq) ▸ hw

private lemma inVecRange_add_right {u v w : Vec4} (hu : inVecRange u) (hv : inVecRange v)
    (hw : inVecRange w) (huvw : inVecRange (u + v + w)) : inVecRange (v + w) := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  rcases w with ⟨w0, w1, w2, w3⟩
  simp only [inVecRange, Prod.mk_add_mk] at hu hv hw huvw ⊢
  omega

private lemma toVec_ocompl (x : CounterexampleElem) :
    toVec (counterexampleOcompl x) = (1, 0, 0, 0) - toVec x := by
  cases x <;> simp [counterexampleOcompl, toVec]

private lemma toVec_sprod (x y : CounterexampleElem) :
    toVec (counterexampleSprod x y) = vecMul (toVec x) (toVec y) := by
  rcases x with _ | _ | n | n | ⟨i, k, hik, m⟩ | ⟨i, k, hik, m⟩ <;>
    rcases y with _ | _ | n' | n' | ⟨r, s, hrs, t⟩ | ⟨r, s, hrs, t⟩ <;>
    dsimp only [counterexampleSprod, sprodCC, toVec, vecMul]
  all_goals
    try split_ifs with h
  all_goals
    try dsimp only [toVec, PNat.mk_coe]
  all_goals
    try rw [PNat.add_coe]
  all_goals
    try (apply vec4_eq <;>
      first
      | rfl
      | (push_cast; done)
      | (push_cast; ring; done))
  have h0 : (i : ℤ) * s + k * r = 0 := by exact_mod_cast h
  apply vec4_eq
  · ring
  · ring
  · ring
  · calc
      (0 : ℤ) = (i : ℤ) * s + k * r := h0.symm
      _ = _ := by ring

private lemma vecMul_add (u v w : Vec4) : vecMul u (v + w) = vecMul u v + vecMul u w := by
  ext <;> dsimp [vecMul] <;> ring

private lemma vecMul_comm (u v : Vec4) : vecMul u v = vecMul v u := by
  ext <;> dsimp [vecMul] <;> ring

private lemma vecMul_assoc (u v w : Vec4) : vecMul (vecMul u v) w = vecMul u (vecMul v w) := by
  ext <;> dsimp [vecMul] <;> ring

/-- Foulis–Bennett effect algebra structure on `CounterexampleElem`. -/
instance instEffectAlgebraCounterexampleElem : EffectAlgebra CounterexampleElem :=
  EffectAlgebra.ofCore
    .zero
    .one
    counterexampleOadd
    counterexampleOcompl
    (by decide)
    (fun a b ↦ by
      refine Option.ext (fun z ↦ ?_)
      simp only [oadd_eq_some_iff_toVec, add_comm (toVec a) (toVec b)])
    (fun a b c ↦ by
      refine Option.ext (fun z ↦ ?_)
      rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff]
      simp only [oadd_eq_some_iff_toVec]
      constructor
      · rintro ⟨ab, hab, habc⟩
        have hsum : toVec a + toVec b + toVec c = toVec z := by rw [hab, habc]
        have hbc_range : inVecRange (toVec b + toVec c) :=
          inVecRange_add_right (inVecRange_toVec a) (inVecRange_toVec b) (inVecRange_toVec c)
            (hsum ▸ inVecRange_toVec z)
        obtain ⟨bc, hbc⟩ := oadd_isSome_of_inVecRange b c hbc_range
        have hbc' : toVec b + toVec c = toVec bc := toVec_add_of_oadd_eq_some hbc
        refine ⟨bc, hbc', ?_⟩
        rw [← hbc', ← add_assoc, hsum]
      · rintro ⟨bc, hbc, habc⟩
        have hsum : toVec b + toVec a + toVec c = toVec z := by
          rw [add_comm (toVec b) (toVec a), add_assoc, hbc, habc]
        have hac_range : inVecRange (toVec a + toVec b) := by
          rw [add_comm (toVec a) (toVec b)]
          refine inVecRange_add_right (inVecRange_toVec c) (inVecRange_toVec b)
            (inVecRange_toVec a) ?_
          rw [add_comm (toVec c) (toVec b), add_assoc, add_comm (toVec c) (toVec a),
            ← add_assoc, add_comm (toVec b) (toVec a), add_assoc, hbc, habc]
          exact inVecRange_toVec z
        obtain ⟨ab, hab⟩ := oadd_isSome_of_inVecRange a b hac_range
        have hab' : toVec a + toVec b = toVec ab := toVec_add_of_oadd_eq_some hab
        refine ⟨ab, hab', ?_⟩
        rw [← hab', add_assoc, hbc, habc])
    (fun a ↦ by
      rw [oadd_eq_some_iff_toVec, toVec_ocompl]
      exact add_sub_cancel (toVec a) (toVec .one))
    (fun {a b} h ↦ by
      rw [oadd_eq_some_iff_toVec] at h
      apply toVec_injective
      rw [toVec_ocompl]
      exact eq_sub_of_add_eq' h)
    (fun {a} h ↦ by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      rw [oadd_eq_some_iff_toVec] at hz
      have hr := inVecRange_toVec z
      rw [← hz] at hr
      cases a with
      | zero => rfl
      | one => simp only [toVec, inVecRange, Prod.mk_add_mk] at hr; omega
      | a n =>
        have := pnat_coe_pos n
        simp only [toVec, inVecRange, Prod.mk_add_mk] at hr
        omega
      | b n => simp only [toVec, inVecRange, Prod.mk_add_mk] at hr; omega
      | c i k hik m =>
        simp only [toVec, inVecRange, Prod.mk_add_mk] at hr
        rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega
      | d i k hik m => simp only [toVec, inVecRange, Prod.mk_add_mk] at hr; omega)

/-- Commutative Gudder–Greechie sequential effect algebra structure on `CounterexampleElem`. -/
instance instSequentialEffectAlgebraCounterexampleElem :
    SequentialEffectAlgebra CounterexampleElem :=
  SequentialEffectAlgebra.ofCommAssoc
    counterexampleSprod
    (fun {a b c d} h ↦ by
      change counterexampleOadd b c = some d at h
      change counterexampleOadd (counterexampleSprod a b) (counterexampleSprod a c) =
        some (counterexampleSprod a d)
      rw [oadd_eq_some_iff_toVec] at h ⊢
      rw [toVec_sprod, toVec_sprod, toVec_sprod, ← vecMul_add, h])
    (fun a ↦ by
      apply toVec_injective
      rw [toVec_sprod]
      change vecMul (1, 0, 0, 0) (toVec a) = toVec a
      ext <;> dsimp [vecMul] <;> ring)
    (fun a b ↦ by
      apply toVec_injective
      rw [toVec_sprod, toVec_sprod, vecMul_comm])
    (fun a b c ↦ by
      apply toVec_injective
      simp only [toVec_sprod, vecMul_assoc])

/-- The counterexample sequential effect algebra `E₀` is commutative. -/
theorem isCommutative_counterexampleElem :
    SequentialEffectAlgebra.IsCommutative CounterexampleElem :=
  fun a b ↦ by
    apply toVec_injective
    change toVec (counterexampleSprod a b) = toVec (counterexampleSprod b a)
    rw [toVec_sprod, toVec_sprod, vecMul_comm]

/-- In `E₀`, the sharp elements are precisely `{0, 1}`. -/
theorem isSharp_counterexample_iff {x : CounterexampleElem} :
    EffectAlgebra.IsSharp x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro hs
    have hsq : SequentialEffectAlgebra.sq x = x :=
      SequentialEffectAlgebra.sq_eq_self_of_isSharp hs
    have hvec : vecMul (toVec x) (toVec x) = toVec x := by
      have hsq' : toVec (counterexampleSprod x x) = toVec x := by
        have h1 : toVec (SequentialEffectAlgebra.sprod x x) = toVec x := by
          simpa only [SequentialEffectAlgebra.sq_def] using congrArg toVec hsq
        exact h1
      exact (toVec_sprod x x).symm.trans hsq'
    simp only [Prod.ext_iff, vecMul] at hvec
    rcases hvec with ⟨_, h2, h3, h4⟩
    cases x with
    | zero => exact Or.inl rfl
    | one => exact Or.inr rfl
    | a n =>
      have := pnat_coe_pos n
      simp only [toVec] at h4
      omega
    | b n =>
      have := pnat_coe_pos n
      simp only [toVec] at h4
      omega
    | c i k hik m =>
      simp only [toVec] at h2 h3
      rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega
    | d i k hik m =>
      simp only [toVec] at h2 h3
      rcases ne_zero_of_sq_add_sq_ne_zero hik with h0 | h0 <;> omega
  · rintro (rfl | rfl)
    · exact EffectAlgebra.isSharp_zero
    · exact EffectAlgebra.isSharp_one

/-! ### Explicit Operation Laws on `CounterexampleElem` -/

@[simp]
theorem zero_eq : (0 : CounterexampleElem) = .zero :=
  rfl

@[simp]
theorem one_eq : (1 : CounterexampleElem) = .one :=
  rfl

/-- No element `a_n` in `E₀` equals `0`. -/
theorem a_ne_zero (n : ℕ+) : CounterexampleElem.a n ≠ 0 := by
  rw [zero_eq]
  intro h
  cases h

/-- No element `a_n` in `E₀` lies below `0`. -/
theorem not_a_le_zero (n : ℕ+) : ¬ CounterexampleElem.a n ≤ 0 :=
  fun h ↦ a_ne_zero n (EffectAlgebra.le_zero_iff.mp h)

@[simp]
theorem oadd_a_a (n m : ℕ+) :
    EffectAlgebra.oadd (CounterexampleElem.a n) (CounterexampleElem.a m) =
      some (CounterexampleElem.a (n + m)) :=
  rfl

@[simp]
theorem oadd_c_c (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ)
    (r s : ℕ) (hrs : r ^ 2 + s ^ 2 ≠ 0) (t : ℤ) :
    EffectAlgebra.oadd (CounterexampleElem.c i k hik m) (CounterexampleElem.c r s hrs t) =
      some (CounterexampleElem.c (i + r) (k + s) (add_sq_ne_zero_left hik) (m + t)) :=
  rfl

@[simp]
theorem ocompl_a (n : ℕ+) :
    EffectAlgebra.ocompl (CounterexampleElem.a n) = CounterexampleElem.b n :=
  rfl

@[simp]
theorem ocompl_b (n : ℕ+) :
    EffectAlgebra.ocompl (CounterexampleElem.b n) = CounterexampleElem.a n :=
  rfl

@[simp]
theorem ocompl_c (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ) :
    EffectAlgebra.ocompl (CounterexampleElem.c i k hik m) = CounterexampleElem.d i k hik m :=
  rfl

@[simp]
theorem ocompl_d (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ) :
    EffectAlgebra.ocompl (CounterexampleElem.d i k hik m) = CounterexampleElem.c i k hik m :=
  rfl

/-- Sequential product `c_{i,k,m} ∘ c_{r,s,t}` when `i * s + k * r ≠ 0`. -/
theorem sprod_c_c_of_ne_zero (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ)
    (r s : ℕ) (hrs : r ^ 2 + s ^ 2 ≠ 0) (t : ℤ) (h : i * s + k * r ≠ 0) :
    SequentialEffectAlgebra.sprod
        (CounterexampleElem.c i k hik m) (CounterexampleElem.c r s hrs t) =
      CounterexampleElem.a ⟨i * s + k * r, Nat.pos_of_ne_zero h⟩ := by
  change counterexampleSprod (.c i k hik m) (.c r s hrs t) = _
  dsimp only [counterexampleSprod, sprodCC]
  split_ifs with h0
  · exact absurd h0 h
  · rfl

/-- Sequential product `c_{i,k,m} ∘ c_{r,s,t}` when `i * s + k * r = 0`. -/
theorem sprod_c_c_of_eq_zero (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ)
    (r s : ℕ) (hrs : r ^ 2 + s ^ 2 ≠ 0) (t : ℤ) (h : i * s + k * r = 0) :
    SequentialEffectAlgebra.sprod
        (CounterexampleElem.c i k hik m) (CounterexampleElem.c r s hrs t) = 0 := by
  change counterexampleSprod (.c i k hik m) (.c r s hrs t) = 0
  dsimp only [counterexampleSprod, sprodCC]
  split_ifs
  rfl

/-- Sequential product `b_n ∘ d_{i,k,m} = d_{i,k,m+n}` in `E₀`. -/
@[simp]
theorem sprod_b_d (n : ℕ+) (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ) :
    SequentialEffectAlgebra.sprod (CounterexampleElem.b n) (CounterexampleElem.d i k hik m) =
      CounterexampleElem.d i k hik (m + (n : ℤ)) :=
  rfl

/-- Sequential product `d_{i,k,m} ∘ b_n = d_{i,k,m+n}` in `E₀`. -/
@[simp]
theorem sprod_d_b (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ) (n : ℕ+) :
    SequentialEffectAlgebra.sprod (CounterexampleElem.d i k hik m) (CounterexampleElem.b n) =
      CounterexampleElem.d i k hik (m + (n : ℤ)) :=
  rfl

/-- Sequential product `d_{i,k,m} ∘ d_{r,s,t} = d_{i+r,k+s,m+t-is-kr}` in `E₀`. -/
@[simp]
theorem sprod_d_d (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ)
    (r s : ℕ) (hrs : r ^ 2 + s ^ 2 ≠ 0) (t : ℤ) :
    SequentialEffectAlgebra.sprod
        (CounterexampleElem.d i k hik m) (CounterexampleElem.d r s hrs t) =
      CounterexampleElem.d (i + r) (k + s) (add_sq_ne_zero_left hik)
        (m + t - (i : ℤ) * s - (k : ℤ) * r) :=
  rfl

/-- Corrected `(SEA4)` identity for `b_n`, `d_{i,k,m}`, `d_{r,s,t}`: all three nested products
agree and carry `+ t` rather than `- t`. -/
theorem sprod_b_sprod_d_d (n : ℕ+) (i k : ℕ) (hik : i ^ 2 + k ^ 2 ≠ 0) (m : ℤ)
    (r s : ℕ) (hrs : r ^ 2 + s ^ 2 ≠ 0) (t : ℤ) :
    SequentialEffectAlgebra.sprod (CounterexampleElem.b n)
          (SequentialEffectAlgebra.sprod
            (CounterexampleElem.d i k hik m) (CounterexampleElem.d r s hrs t)) =
        CounterexampleElem.d (i + r) (k + s) (add_sq_ne_zero_left hik)
          ((n : ℤ) + m + t - (i : ℤ) * s - (k : ℤ) * r) ∧
      SequentialEffectAlgebra.sprod (CounterexampleElem.d r s hrs t)
          (SequentialEffectAlgebra.sprod
            (CounterexampleElem.b n) (CounterexampleElem.d i k hik m)) =
        CounterexampleElem.d (i + r) (k + s) (add_sq_ne_zero_left hik)
          ((n : ℤ) + m + t - (i : ℤ) * s - (k : ℤ) * r) ∧
      SequentialEffectAlgebra.sprod (CounterexampleElem.d i k hik m)
          (SequentialEffectAlgebra.sprod
            (CounterexampleElem.b n) (CounterexampleElem.d r s hrs t)) =
        CounterexampleElem.d (i + r) (k + s) (add_sq_ne_zero_left hik)
          ((n : ℤ) + m + t - (i : ℤ) * s - (k : ℤ) * r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sprod_d_d, sprod_b_d]
    congr 1
    ring
  · rw [sprod_b_d, sprod_d_d]
    simp only [Nat.add_comm r i, Nat.add_comm s k]
    congr 1
    ring
  · rw [sprod_b_d, sprod_d_d]
    congr 1
    ring

end Papers.arxiv_0903_5115
