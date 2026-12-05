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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-`p` Finite-Field Encodings and Deterministic Algorithms in `𝔽_p[X] / (P)`

This module implements base-`p` natural-number encodings of polynomials over `ZMod p` of degree
`< k`, together with arithmetic modulo a monic degree-`k` polynomial `P = X ^ k + tail`,
irreducibility testing, deterministic search for the lexicographically least irreducible monic
polynomial `leastIrredCode p k`, search for the least multiplicative generator `leastPrimGenCode`,
and discrete logarithm modulo `d` (`dlogModDCode`). Space-complexity certificates in
`ComputableInSpace` are proved in `FiniteFieldLogSpace.lean`.

## Main definitions
* `codePoly`, `polyCode`, `codeMonic`: bijective base-`p` correspondence between `{a // a < p ^ k}`
  and polynomials over `ZMod p` of degree `< k`.
* `polyAddCode`, `polySubCode`, `polyScalarMulCode`, `polyMulXModCode`, `polyMulModCode`,
  `polyModCode`: arithmetic in `𝔽_p[X]` modulo a monic polynomial.
* `isIrredCode`, `leastIrredCode`, `isPrimGenCode`, `leastPrimGenCode`, `dlogModDCode`:
  deterministic finite-field construction and discrete-logarithm routines.

## Main results
* `leastIrredCode_spec`: `codeMonic p k (leastIrredCode p k)` is irreducible of degree `k`.
* `leastPrimGenCode_spec`: `leastPrimGenCode p k tail` generates `(AdjoinRoot P)ˣ`.
* `dlogModDCode_spec`: exact discrete-logarithm characterization in
  `AdjoinRoot (codeMonic p k tail)`.
-/

public section

namespace Papers.arxiv_0909_5313

open Polynomial

/-! ### Base-`p` Polynomial Encoding over `ZMod p` -/

section BasePPoly

/-- Polynomial of degree `< k` over `ZMod p` decoded from the base-`p` digits of `a`. -/
noncomputable def codePoly (p k a : ℕ) : Polynomial (ZMod p) :=
  ∑ i ∈ Finset.range k, Polynomial.monomial i (((a / p ^ i) % p : ℕ) : ZMod p)

/-- Base-`p` natural-number encoding of the first `k` coefficients of `P : Polynomial (ZMod p)`. -/
def polyCode (p k : ℕ) (P : Polynomial (ZMod p)) : ℕ :=
  ∑ i ∈ Finset.range k, (P.coeff i).val * p ^ i

/-- Monic polynomial `X ^ k + codePoly p k tail` of degree `k` over `ZMod p`. -/
noncomputable def codeMonic (p k tail : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ k + codePoly p k tail

theorem coeff_codePoly (p k a i : ℕ) :
    (codePoly p k a).coeff i = if i < k then (((a / p ^ i) % p : ℕ) : ZMod p) else 0 := by
  unfold codePoly
  change (Polynomial.lcoeff (ZMod p) i)
    (∑ j ∈ Finset.range k, Polynomial.monomial j (((a / p ^ j) % p : ℕ) : ZMod p)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_range.mp hj)
    simp [hji]

theorem natDegree_codePoly_lt (p k a : ℕ) (hk : 0 < k) :
    (codePoly p k a).natDegree < k := by
  by_cases h0 : codePoly p k a = 0
  · simpa [h0] using hk
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_codePoly]
    simp [show ¬(i < k) by omega]

theorem codePoly_zero_eq (p k : ℕ) : codePoly p k 0 = 0 := by
  ext i
  rw [coeff_codePoly, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem codePoly_one_eq (p k : ℕ) (hk : 0 < k) (hp : 1 < p) : codePoly p k 1 = 1 := by
  ext i
  rw [coeff_codePoly, Polynomial.coeff_one]
  cases i with
  | zero =>
    simp [hk, Nat.mod_eq_of_lt hp]
  | succ i =>
    have hdiv : 1 / p ^ (i + 1) = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hp (Nat.le_self_pow (Nat.succ_ne_zero i) p))
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs
    · simp [hdiv]
    · rfl

theorem codeMonic_monic (p k tail : ℕ) (hk : 0 < k) : (codeMonic p k tail).Monic := by
  by_cases hp1 : p = 1
  · subst hp1
    exact Subsingleton.elim _ _
  · have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp1
    unfold codeMonic
    have hlt : (codePoly p k tail).degree < (Polynomial.X ^ k : Polynomial (ZMod p)).degree := by
      by_cases h0 : codePoly p k tail = 0
      · rw [h0, Polynomial.degree_zero, Polynomial.degree_X_pow]
        exact WithBot.bot_lt_coe k
      · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (natDegree_codePoly_lt p k tail hk)
    exact (Polynomial.monic_X_pow k).add_of_left hlt

theorem natDegree_codeMonic (p k tail : ℕ) (hk : 0 < k)
    (hp : 1 < p) : (codeMonic p k tail).natDegree = k := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  unfold codeMonic
  have hlt :
      (codePoly p k tail).natDegree < (Polynomial.X ^ k : Polynomial (ZMod p)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact natDegree_codePoly_lt p k tail hk
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem polyCode_lt (p k : ℕ) [NeZero p] (P : Polynomial (ZMod p)) :
    polyCode p k P < p ^ k := by
  unfold polyCode
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hcoeff : (P.coeff k).val < p := ZMod.val_lt _
    have hmul : ((P.coeff k).val + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hcoeff
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem polyCode_codePoly (p k a : ℕ) [NeZero p] (ha : a < p ^ k) :
    polyCode p k (codePoly p k a) = a := by
  unfold polyCode
  induction k generalizing a with
  | zero => simp at ha; simp [ha]
  | succ k ih =>
    have hp : 0 < p := NeZero.pos p
    rw [Finset.sum_range_succ']
    have hcoeff0 : ((codePoly p (k + 1) a).coeff 0).val = a % p := by
      rw [coeff_codePoly]
      simp only [Nat.succ_pos, ↓reduceIte, pow_zero, Nat.div_one, ZMod.val_natCast, Nat.mod_mod]
    have hterm : ∑ i ∈ Finset.range k, ((codePoly p (k + 1) a).coeff (i + 1)).val * p ^ (i + 1) =
        p * ∑ i ∈ Finset.range k, ((codePoly p k (a / p)).coeff i).val * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [coeff_codePoly, coeff_codePoly]
      simp only [show i + 1 < k + 1 by omega, hik, ↓reduceIte, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hterm, hcoeff0, pow_zero, mul_one, ih (a / p) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))]
    exact (Nat.div_add_mod a p)

theorem codePoly_polyCode (p k : ℕ) [NeZero p] (P : Polynomial (ZMod p))
    (hdeg : ∀ i ≥ k, P.coeff i = 0) :
    codePoly p k (polyCode p k P) = P := by
  have hp : 0 < p := NeZero.pos p
  have hsum_digit (m : ℕ) : ∀ (Q : Polynomial (ZMod p)) (i : ℕ), i < m →
      (polyCode p m Q / p ^ i) % p = (Q.coeff i).val := by
    induction m with
    | zero => intro _ i hi; omega
    | succ m ih =>
      intro Q i hi
      unfold polyCode
      rw [Finset.sum_range_succ']
      have h0 : (Q.coeff 0).val * p ^ 0 = (Q.coeff 0).val := by simp
      have h1 : ∑ j ∈ Finset.range m, (Q.coeff (j + 1)).val * p ^ (j + 1) =
          p * polyCode p m (Polynomial.divX Q) := by
        unfold polyCode
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.coeff_divX, pow_succ']; ring
      rw [h0, h1]
      cases i with
      | zero =>
        rw [pow_zero, Nat.div_one, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt (ZMod.val_lt _)]
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.mul_add_div hp, Nat.div_eq_of_lt (ZMod.val_lt _), Nat.add_zero]
        simpa [Polynomial.coeff_divX] using ih (Polynomial.divX Q) i (by omega)
  ext i
  rw [coeff_codePoly]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, hsum_digit k P i hi, ZMod.natCast_zmod_val]
  · simp only [hi, ↓reduceIte]
    exact (hdeg i (by omega)).symm

theorem codePoly_inj (p k a b : ℕ) [NeZero p] (ha : a < p ^ k) (hb : b < p ^ k)
    (h : codePoly p k a = codePoly p k b) : a = b := by
  have := congrArg (polyCode p k) h
  rwa [polyCode_codePoly p k a ha, polyCode_codePoly p k b hb] at this

/-- Every monic polynomial of degree `k ≥ 1` over `ZMod p` equals `codeMonic p k tail` for a
unique `tail < p ^ k`. -/
theorem exists_tail_codeMonic (p k : ℕ) [NeZero p] (P : Polynomial (ZMod p))
    (hmon : P.Monic) (hdeg : P.natDegree = k) :
    ∃ tail < p ^ k, codeMonic p k tail = P := by
  refine ⟨polyCode p k (P - Polynomial.X ^ k), polyCode_lt p k _, ?_⟩
  unfold codeMonic
  have hzero : ∀ i ≥ k, (P - Polynomial.X ^ k).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hi with rfl | hgt
    · simp only [↓reduceIte]
      have hl : P.coeff P.natDegree = 1 := hmon
      rw [hdeg] at hl
      rw [hl, sub_self]
    · simp only [show i ≠ k by omega, ↓reduceIte, sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [codePoly_polyCode p k (P - Polynomial.X ^ k) hzero]
  ring

end BasePPoly

/-! ### Arithmetic Operations on Base-`p` Polynomial Codes -/

section BasePArith

/-- Step of digitwise addition in base `p`. -/
def addStep (p : ℕ) (s : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((s.1.1 / p, s.1.2 / p), (s.2.1 * p, s.2.2 + ((s.1.1 % p + s.1.2 % p) % p) * s.2.1))

/-- Base-`p` coefficientwise addition of degree-`< k` polynomials over `ZMod p`. -/
def polyAddCode (p k a b : ℕ) : ℕ :=
  ((addStep p)^[k] ((a, b), (1, 0))).2.2

/-- Step of digitwise subtraction in base `p`. -/
def subStep (p : ℕ) (s : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((s.1.1 / p, s.1.2 / p), (s.2.1 * p, s.2.2 + ((s.1.1 % p + (p - s.1.2 % p)) % p) * s.2.1))

/-- Base-`p` coefficientwise subtraction of degree-`< k` polynomials over `ZMod p`. -/
def polySubCode (p k a b : ℕ) : ℕ :=
  ((subStep p)^[k] ((a, b), (1, 0))).2.2

/-- Step of digitwise scalar multiplication by `c` in base `p`. -/
def smulStep (p c : ℕ) (s : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  (s.1 / p, (s.2.1 * p, s.2.2 + ((c % p * (s.1 % p)) % p) * s.2.1))

/-- Base-`p` scalar multiplication by `(c : ZMod p)` of a degree-`< k` polynomial. -/
def polyScalarMulCode (p k c a : ℕ) : ℕ :=
  ((smulStep p c)^[k] (a, (1, 0))).2.2

/-- Multiply `a` by `X` modulo `X ^ k + codePoly p k tail` in base `p`. -/
def polyMulXModCode (p k tail a : ℕ) : ℕ :=
  let top := (a / p ^ (k - 1)) % p
  let shift := (a % p ^ (k - 1)) * p
  let negTop := (p - top) % p
  polyAddCode p k shift (polyScalarMulCode p k negTop tail)

/-- Horner step for multiplying `a` and `b` modulo `X ^ k + codePoly p k tail`. -/
def mulModStep (p k tail a b : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let i := s.1 - 1
  (i, polyAddCode p k (polyMulXModCode p k tail s.2)
    (polyScalarMulCode p k ((b / p ^ i) % p) a))

/-- Multiplication of `a` and `b` modulo `codeMonic p k tail`. -/
def polyMulModCode (p k tail a b : ℕ) : ℕ :=
  ((mulModStep p k tail a b)^[k] (k, 0)).2

/-- Horner step for reducing `codeMonic p k tail` modulo `codeMonic p dQ qTail`. -/
def modStep (p dQ tail qTail : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let i := s.1 - 1
  (i, polyAddCode p dQ (polyMulXModCode p dQ qTail s.2) ((tail / p ^ i) % p))

/-- Remainder of `codeMonic p k tail` modulo `codeMonic p dQ qTail` (for `1 ≤ dQ`). -/
def polyModCode (p k tail dQ qTail : ℕ) : ℕ :=
  ((modStep p dQ tail qTail)^[k] (k, 1)).2

theorem addStep_iter (p t a b pw acc : ℕ) :
    (addStep p)^[t] ((a, b), (pw, acc)) =
      ((a / p ^ t, b / p ^ t),
        (pw * p ^ t,
          acc + pw * ∑ i ∈ Finset.range t,
            (((a / p ^ i) % p + (b / p ^ i) % p) % p) * p ^ i)) := by
  induction t generalizing a b pw acc with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, addStep, ih]
    simp only [Prod.mk.injEq, Nat.div_div_eq_div_mul, ← pow_succ']
    refine ⟨trivial, ⟨by ring, ?_⟩⟩
    rw [Finset.sum_range_succ', Finset.mul_sum, mul_add]
    have hsum : ∑ i ∈ Finset.range t,
        pw * p * (((a / p ^ (i + 1)) % p + (b / p ^ (i + 1)) % p) % p * p ^ i) =
        ∑ i ∈ Finset.range t,
          pw * (((a / p ^ (i + 1)) % p + (b / p ^ (i + 1)) % p) % p * p ^ (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']; ring
    rw [Finset.mul_sum, hsum]
    simp only [pow_zero, Nat.div_one, mul_one]
    ring

theorem subStep_iter (p t a b pw acc : ℕ) :
    (subStep p)^[t] ((a, b), (pw, acc)) =
      ((a / p ^ t, b / p ^ t),
        (pw * p ^ t,
          acc + pw * ∑ i ∈ Finset.range t,
            (((a / p ^ i) % p + (p - (b / p ^ i) % p)) % p) * p ^ i)) := by
  induction t generalizing a b pw acc with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, subStep, ih]
    simp only [Prod.mk.injEq, Nat.div_div_eq_div_mul, ← pow_succ']
    refine ⟨trivial, ⟨by ring, ?_⟩⟩
    rw [Finset.sum_range_succ', Finset.mul_sum, mul_add]
    have hsum : ∑ i ∈ Finset.range t,
        pw * p * (((a / p ^ (i + 1)) % p + (p - (b / p ^ (i + 1)) % p)) % p * p ^ i) =
        ∑ i ∈ Finset.range t,
          pw * (((a / p ^ (i + 1)) % p + (p - (b / p ^ (i + 1)) % p)) % p * p ^ (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']; ring
    rw [Finset.mul_sum, hsum]
    simp only [pow_zero, Nat.div_one, mul_one]
    ring

theorem smulStep_iter (p c t a pw acc : ℕ) :
    (smulStep p c)^[t] (a, (pw, acc)) =
      (a / p ^ t,
        (pw * p ^ t,
          acc + pw * ∑ i ∈ Finset.range t, (((c % p) * ((a / p ^ i) % p)) % p) * p ^ i)) := by
  induction t generalizing a pw acc with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, smulStep, ih]
    simp only [Prod.mk.injEq, Nat.div_div_eq_div_mul, ← pow_succ']
    refine ⟨trivial, ⟨by ring, ?_⟩⟩
    rw [Finset.sum_range_succ', Finset.mul_sum, mul_add]
    have hsum : ∑ i ∈ Finset.range t,
        pw * p * ((c % p * ((a / p ^ (i + 1)) % p)) % p * p ^ i) =
        ∑ i ∈ Finset.range t,
          pw * ((c % p * ((a / p ^ (i + 1)) % p)) % p * p ^ (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']; ring
    rw [Finset.mul_sum, hsum]
    simp only [pow_zero, Nat.div_one, mul_one]
    ring

theorem polyAddCode_eq_polyCode (p k a b : ℕ) :
    polyAddCode p k a b = polyCode p k (codePoly p k a + codePoly p k b) := by
  unfold polyAddCode polyCode
  rw [addStep_iter]
  simp only [zero_add, one_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  rw [Polynomial.coeff_add, coeff_codePoly, coeff_codePoly]
  simp only [hik, ↓reduceIte, ← Nat.cast_add, ZMod.val_natCast]

theorem polyAddCode_lt (p k a b : ℕ) [NeZero p] : polyAddCode p k a b < p ^ k := by
  rw [polyAddCode_eq_polyCode]; exact polyCode_lt p k _

theorem codePoly_polyAddCode (p k a b : ℕ) [NeZero p] :
    codePoly p k (polyAddCode p k a b) = codePoly p k a + codePoly p k b := by
  rw [polyAddCode_eq_polyCode]
  refine codePoly_polyCode p k _ fun i hi ↦ ?_
  rw [Polynomial.coeff_add, coeff_codePoly, coeff_codePoly]
  simp [show ¬(i < k) by omega]

theorem polySubCode_eq_polyCode (p k a b : ℕ) [NeZero p] :
    polySubCode p k a b = polyCode p k (codePoly p k a - codePoly p k b) := by
  unfold polySubCode polyCode
  rw [subStep_iter]
  simp only [zero_add, one_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  rw [Polynomial.coeff_sub, coeff_codePoly, coeff_codePoly]
  simp only [hik, ↓reduceIte]
  have hp : 0 < p := NeZero.pos p
  have hb_lt : (b / p ^ i) % p < p := Nat.mod_lt _ hp
  have hcast : (((a / p ^ i) % p : ℕ) : ZMod p) - (((b / p ^ i) % p : ℕ) : ZMod p) =
      (((a / p ^ i) % p + (p - (b / p ^ i) % p) : ℕ) : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_sub hb_lt.le, ZMod.natCast_self, zero_sub, sub_eq_add_neg]
  rw [hcast, ZMod.val_natCast]

theorem polySubCode_lt (p k a b : ℕ) [NeZero p] : polySubCode p k a b < p ^ k := by
  rw [polySubCode_eq_polyCode]; exact polyCode_lt p k _

theorem codePoly_polySubCode (p k a b : ℕ) [NeZero p] :
    codePoly p k (polySubCode p k a b) = codePoly p k a - codePoly p k b := by
  rw [polySubCode_eq_polyCode]
  refine codePoly_polyCode p k _ fun i hi ↦ ?_
  rw [Polynomial.coeff_sub, coeff_codePoly, coeff_codePoly]
  simp [show ¬(i < k) by omega]

theorem polyScalarMulCode_eq_polyCode (p k c a : ℕ) :
    polyScalarMulCode p k c a = polyCode p k (Polynomial.C (c : ZMod p) * codePoly p k a) := by
  unfold polyScalarMulCode polyCode
  rw [smulStep_iter]
  simp only [zero_add, one_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  rw [Polynomial.coeff_C_mul, coeff_codePoly]
  simp only [hik, ↓reduceIte, ← Nat.cast_mul, ZMod.val_natCast]
  congr 1
  rw [Nat.mul_mod c, Nat.mod_mod]

theorem polyScalarMulCode_lt (p k c a : ℕ) [NeZero p] : polyScalarMulCode p k c a < p ^ k := by
  rw [polyScalarMulCode_eq_polyCode]; exact polyCode_lt p k _

theorem codePoly_polyScalarMulCode (p k c a : ℕ) [NeZero p] :
    codePoly p k (polyScalarMulCode p k c a) = Polynomial.C (c : ZMod p) * codePoly p k a := by
  rw [polyScalarMulCode_eq_polyCode]
  refine codePoly_polyCode p k _ fun i hi ↦ ?_
  rw [Polynomial.coeff_C_mul, coeff_codePoly]
  simp [show ¬(i < k) by omega]

theorem polyMulXModCode_lt (p k tail a : ℕ) [NeZero p] :
    polyMulXModCode p k tail a < p ^ k := by
  unfold polyMulXModCode
  exact polyAddCode_lt p k _ _

/-- Key algebraic identity for `polyMulXModCode`: `codePoly p k (polyMulXModCode p k tail a)`
equals `X * codePoly p k a - C top * codeMonic p k tail`. -/
theorem codePoly_polyMulXModCode (p k tail a : ℕ) [NeZero p] (hk : 0 < k) :
    codePoly p k (polyMulXModCode p k tail a) =
      Polynomial.X * codePoly p k a -
        Polynomial.C ((((a / p ^ (k - 1)) % p : ℕ) : ZMod p)) * codeMonic p k tail := by
  have hp : 0 < p := NeZero.pos p
  unfold polyMulXModCode
  rw [codePoly_polyAddCode, codePoly_polyScalarMulCode]
  have hneg : (((p - (a / p ^ (k - 1)) % p) % p : ℕ) : ZMod p) =
      -(((a / p ^ (k - 1)) % p : ℕ) : ZMod p) := by
    have hlt : (a / p ^ (k - 1)) % p < p := Nat.mod_lt _ hp
    rw [ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub]
  rw [hneg, map_neg, neg_mul]
  have hshift : codePoly p k ((a % p ^ (k - 1)) * p) =
      Polynomial.X * codePoly p k a -
        Polynomial.C (((a / p ^ (k - 1)) % p : ℕ) : ZMod p) * Polynomial.X ^ k := by
    ext i
    rw [coeff_codePoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    cases i with
    | zero =>
      simp only [hk, ↓reduceIte, pow_zero, Nat.div_one, Nat.mul_mod_left, Nat.cast_zero,
        show 0 ≠ k by omega, mul_zero, sub_zero, Polynomial.coeff_X_mul_zero]
    | succ i =>
      rw [Polynomial.coeff_X_mul, coeff_codePoly]
      by_cases hi : i + 1 < k
      · simp only [hi, show i < k by omega, show i + 1 ≠ k by omega, ↓reduceIte, mul_zero,
          sub_zero]
        have hmod : (a % p ^ (k - 1)) * p / p ^ (i + 1) % p = (a / p ^ i) % p := by
          rw [pow_succ, Nat.mul_div_mul_right _ _ hp]
          have hdvd : p ^ (i + 1) ∣ p ^ (k - 1) := Nat.pow_dvd_pow p (by omega)
          obtain ⟨m, hm⟩ := hdvd
          have h1 : a = a % p ^ (k - 1) + p ^ (k - 1) * (a / p ^ (k - 1)) :=
            (Nat.mod_add_div a (p ^ (k - 1))).symm
          have h2 : a / p ^ i = (a % p ^ (k - 1)) / p ^ i + p * (m * (a / p ^ (k - 1))) := by
            have hrew : a = a % p ^ (k - 1) + p ^ i * (p * (m * (a / p ^ (k - 1)))) := by
              calc a = a % p ^ (k - 1) + p ^ (k - 1) * (a / p ^ (k - 1)) := h1
                _ = a % p ^ (k - 1) + (p ^ (i + 1) * m) * (a / p ^ (k - 1)) := by
                    congr 1; rw [hm]
                _ = a % p ^ (k - 1) + p ^ i * (p * (m * (a / p ^ (k - 1)))) := by
                    rw [pow_succ]; ring
            conv_lhs => rw [hrew]
            rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hp)]
          rw [h2, Nat.add_mul_mod_self_left]
        rw [hmod]
      · simp only [hi, ↓reduceIte]
        by_cases heq : i + 1 = k
        · subst heq
          simp [show i < i + 1 by omega]
        · simp [show ¬(i < k) by omega, heq]
  rw [hshift, codeMonic]
  ring

theorem mulModStep_iter_fst (p k tail a b t n acc : ℕ) (ht : t ≤ n) :
    ((mulModStep p k tail a b)^[t] (n, acc)).1 = n - t := by
  induction t generalizing n acc with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, mulModStep, ih (n - 1) _ (by omega)]
    omega

theorem mulModStep_iter_snd_lt (p k tail a b t n acc : ℕ) [NeZero p]
    (hacc : acc < p ^ k) :
    ((mulModStep p k tail a b)^[t] (n, acc)).2 < p ^ k := by
  induction t generalizing n acc with
  | zero => exact hacc
  | succ t ih =>
    rw [Function.iterate_succ_apply, mulModStep]
    exact ih _ _ (polyAddCode_lt p k _ _)

theorem polyMulModCode_lt (p k tail a b : ℕ) [NeZero p] :
    polyMulModCode p k tail a b < p ^ k :=
  mulModStep_iter_snd_lt p k tail a b k k 0 (Nat.pow_pos (NeZero.pos p))

/-- `polyMulModCode` implements exact multiplication in `AdjoinRoot (codeMonic p k tail)`. -/
theorem adjoinRoot_mk_polyMulModCode (p k tail a b : ℕ) [NeZero p] (hk : 0 < k) :
    AdjoinRoot.mk (codeMonic p k tail) (codePoly p k (polyMulModCode p k tail a b)) =
      AdjoinRoot.mk (codeMonic p k tail) (codePoly p k a) *
        AdjoinRoot.mk (codeMonic p k tail) (codePoly p k b) := by
  set P := codeMonic p k tail
  have hmk_X (u : ℕ) :
      AdjoinRoot.mk P (codePoly p k (polyMulXModCode p k tail u)) =
        AdjoinRoot.root P * AdjoinRoot.mk P (codePoly p k u) := by
    rw [codePoly_polyMulXModCode p k tail u hk, map_sub, map_mul, map_mul,
      AdjoinRoot.mk_self, mul_zero, sub_zero, AdjoinRoot.mk_X]
  have hhorner (t : ℕ) (ht : t ≤ k) :
      AdjoinRoot.mk P (codePoly p k ((mulModStep p k tail a b)^[t] (k, 0)).2) =
        AdjoinRoot.mk P (codePoly p k a) *
          ∑ j ∈ Finset.range t,
            AdjoinRoot.mk P (Polynomial.C (((b / p ^ (k - t + j)) % p : ℕ) : ZMod p)) *
              (AdjoinRoot.root P) ^ j := by
    induction t with
    | zero => simp [codePoly_zero_eq]
    | succ t ih =>
      rw [Function.iterate_succ_apply', mulModStep, mulModStep_iter_fst p k tail a b t k 0
        (by omega), codePoly_polyAddCode, map_add, hmk_X, codePoly_polyScalarMulCode, map_mul,
        ih (by omega)]
      rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum]
      have hterm : ∑ j ∈ Finset.range t,
          AdjoinRoot.root P * (AdjoinRoot.mk P (codePoly p k a) *
            (AdjoinRoot.mk P (Polynomial.C (((b / p ^ (k - t + j)) % p : ℕ) : ZMod p)) *
              AdjoinRoot.root P ^ j)) =
          ∑ j ∈ Finset.range t,
            AdjoinRoot.mk P (codePoly p k a) *
              (AdjoinRoot.mk P (Polynomial.C (((b / p ^ (k - (t + 1) + (j + 1))) % p : ℕ) :
                ZMod p)) * AdjoinRoot.root P ^ (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show k - (t + 1) + (j + 1) = k - t + j by omega, pow_succ']
        ring
      rw [hterm, mul_add, Finset.mul_sum]
      simp only [Nat.add_zero, pow_zero, mul_one]
      rw [show k - t - 1 = k - (t + 1) by omega]
      ring
  have hfull := hhorner k le_rfl
  unfold polyMulModCode
  rw [hfull]
  congr 1
  simp only [Nat.sub_self, Nat.zero_add]
  unfold codePoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X]

theorem modStep_iter_fst (p dQ tail qTail t n rem : ℕ) (ht : t ≤ n) :
    ((modStep p dQ tail qTail)^[t] (n, rem)).1 = n - t := by
  induction t generalizing n rem with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, modStep, ih (n - 1) _ (by omega)]
    omega

theorem modStep_iter_snd_lt (p dQ tail qTail t n rem : ℕ) [NeZero p]
    (hrem : rem < p ^ dQ) :
    ((modStep p dQ tail qTail)^[t] (n, rem)).2 < p ^ dQ := by
  induction t generalizing n rem with
  | zero => exact hrem
  | succ t ih =>
    rw [Function.iterate_succ_apply, modStep]
    exact ih _ _ (polyAddCode_lt p dQ _ _)

theorem polyModCode_lt (p k tail dQ qTail : ℕ) [NeZero p] (hp : 1 < p) (hdQ : 0 < dQ) :
    polyModCode p k tail dQ qTail < p ^ dQ :=
  modStep_iter_snd_lt p dQ tail qTail k k 1
    (lt_of_lt_of_le hp (Nat.le_self_pow hdQ.ne' p))

/-- `polyModCode p k tail dQ qTail = 0` iff `codeMonic p dQ qTail ∣ codeMonic p k tail`. -/
theorem polyModCode_eq_zero_iff_dvd (p k tail dQ qTail : ℕ) [Fact p.Prime] (hdQ : 0 < dQ) :
    polyModCode p k tail dQ qTail = 0 ↔ codeMonic p dQ qTail ∣ codeMonic p k tail := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set Q := codeMonic p dQ qTail
  have hmk_X (u : ℕ) :
      AdjoinRoot.mk Q (codePoly p dQ (polyMulXModCode p dQ qTail u)) =
        AdjoinRoot.root Q * AdjoinRoot.mk Q (codePoly p dQ u) := by
    rw [codePoly_polyMulXModCode p dQ qTail u hdQ, map_sub, map_mul, map_mul,
      AdjoinRoot.mk_self, mul_zero, sub_zero, AdjoinRoot.mk_X]
  have hconst_code (c : ℕ) (hc : c < p) :
      codePoly p dQ c = Polynomial.C (c : ZMod p) := by
    ext i
    rw [coeff_codePoly, Polynomial.coeff_C]
    cases i with
    | zero => simp [hdQ, Nat.mod_eq_of_lt hc]
    | succ i =>
      have hdiv : c / p ^ (i + 1) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.le_self_pow (Nat.succ_ne_zero i) p))
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      split_ifs
      · simp [hdiv]
      · rfl
  have hhorner (t : ℕ) (ht : t ≤ k) :
      AdjoinRoot.mk Q (codePoly p dQ ((modStep p dQ tail qTail)^[t] (k, 1)).2) =
        (AdjoinRoot.root Q) ^ t +
          ∑ j ∈ Finset.range t,
            AdjoinRoot.mk Q (Polynomial.C (((tail / p ^ (k - t + j)) % p : ℕ) : ZMod p)) *
              (AdjoinRoot.root Q) ^ j := by
    induction t with
    | zero => simp [codePoly_one_eq p dQ hdQ hp]
    | succ t ih =>
      rw [Function.iterate_succ_apply', modStep, modStep_iter_fst p dQ tail qTail t k 1 (by omega),
        codePoly_polyAddCode, map_add, hmk_X, hconst_code _ (Nat.mod_lt _ (NeZero.pos p)),
        ih (by omega), mul_add, Finset.mul_sum, Finset.sum_range_succ']
      have hterm : ∑ j ∈ Finset.range t,
          AdjoinRoot.root Q * (AdjoinRoot.mk Q (Polynomial.C
            (((tail / p ^ (k - t + j)) % p : ℕ) : ZMod p)) * AdjoinRoot.root Q ^ j) =
          ∑ j ∈ Finset.range t,
            AdjoinRoot.mk Q (Polynomial.C
              (((tail / p ^ (k - (t + 1) + (j + 1))) % p : ℕ) : ZMod p)) *
              AdjoinRoot.root Q ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show k - (t + 1) + (j + 1) = k - t + j by omega, pow_succ']
        ring
      rw [hterm, pow_succ', show k - t - 1 = k - (t + 1) by omega]
      simp only [Nat.add_zero, pow_zero, mul_one]
      ring
  have hmk_eq :
      AdjoinRoot.mk Q (codePoly p dQ (polyModCode p k tail dQ qTail)) =
        AdjoinRoot.mk Q (codeMonic p k tail) := by
    unfold polyModCode
    rw [hhorner k le_rfl]
    simp only [Nat.sub_self, Nat.zero_add]
    unfold codeMonic codePoly
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X]
  rw [← AdjoinRoot.mk_eq_zero, ← hmk_eq, AdjoinRoot.mk_eq_zero]
  constructor
  · intro h0
    rw [h0, codePoly_zero_eq]; exact dvd_zero Q
  · intro hdvd
    have hrem_zero : codePoly p dQ (polyModCode p k tail dQ qTail) = 0 := by
      by_contra hne
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hne
      have hdeg_Q : Q.natDegree = dQ := natDegree_codeMonic p dQ qTail hdQ hp
      have hdeg_lt := natDegree_codePoly_lt p dQ (polyModCode p k tail dQ qTail) hdQ
      omega
    have hlt := polyModCode_lt p k tail dQ qTail hp hdQ
    have h0lt : 0 < p ^ dQ := Nat.pow_pos (NeZero.pos p)
    exact codePoly_inj p dQ _ 0 hlt h0lt (by rw [hrem_zero, codePoly_zero_eq])

end BasePArith

/-! ### Irreducible Polynomial Search, Primitive Generator, and Discrete Log -/

section IrredAndDlog

/-- Step checking whether any monic degree-`dQ` polynomial divides `codeMonic p k tail`. -/
def divDegStep (p k tail dQ : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  (s.1 + 1, s.2 || decide (polyModCode p k tail dQ s.1 = 0))

/-- Whether `codeMonic p k tail` has a monic divisor of degree `dQ`. -/
def hasDivisorOfDeg (p k tail dQ : ℕ) : Bool :=
  ((divDegStep p k tail dQ)^[p ^ dQ] (0, false)).2

/-- Step scanning degrees `1 ≤ dQ ≤ k / 2`. -/
def irredStep (p k tail : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  (s.1 + 1, s.2 && !hasDivisorOfDeg p k tail s.1)

/-- Deterministic irreducibility test for `codeMonic p k tail` (`1 ≤ k`). -/
def isIrredCode (p k tail : ℕ) : Bool :=
  ((irredStep p k tail)^[k / 2] (1, true)).2

/-- Step scanning `tail = 0, …, p ^ k - 1` for the lexicographically least irreducible polynomial.
-/
def leastIrredStep (p k : ℕ) (s : ℕ × (Bool × ℕ)) : ℕ × (Bool × ℕ) :=
  let ok := isIrredCode p k s.1
  (s.1 + 1, (s.2.1 || ok, if !s.2.1 && ok then s.1 else s.2.2))

/-- Lexicographically least `tail < p ^ k` such that `codeMonic p k tail` is irreducible over
`ZMod p`. -/
def leastIrredCode (p k : ℕ) : ℕ :=
  ((leastIrredStep p k)^[p ^ k] (0, (false, 0))).2.2

/-- Step verifying that `g ^ t ≠ 1` for `t = 1, …, p ^ k - 2` in `AdjoinRoot (codeMonic p k tail)`.
-/
def primGenStep (p k tail g : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  (polyMulModCode p k tail s.1 g, s.2 && decide (s.1 ≠ 1))

/-- Deterministic test whether `g` is a multiplicative generator of
`(AdjoinRoot (codeMonic p k tail))ˣ`. -/
def isPrimGenCode (p k tail g : ℕ) : Bool :=
  decide (1 ≤ g) && decide (g < p ^ k) &&
    ((primGenStep p k tail g)^[p ^ k - 2] (g, true)).2

/-- Step scanning `g = 1, …, p ^ k - 1` for the least multiplicative generator. -/
def leastPrimGenStep (p k tail : ℕ) (s : ℕ × (Bool × ℕ)) : ℕ × (Bool × ℕ) :=
  let ok := isPrimGenCode p k tail s.1
  (s.1 + 1, (s.2.1 || ok, if !s.2.1 && ok then s.1 else s.2.2))

/-- Least code `g ∈ [1, p ^ k)` generating `(AdjoinRoot (codeMonic p k tail))ˣ`. -/
def leastPrimGenCode (p k tail : ℕ) : ℕ :=
  ((leastPrimGenStep p k tail)^[p ^ k] (0, (false, 0))).2.2

/-- Step scanning `t = 0, …, p ^ k - 1` to find `t` with `g ^ t = u` and record `t % d`. -/
def dlogStep (p k tail g d u : ℕ) (s : (ℕ × ℕ) × (Bool × ℕ)) :
    (ℕ × ℕ) × (Bool × ℕ) :=
  let hit := decide (s.1.2 = u)
  ((s.1.1 + 1, polyMulModCode p k tail s.1.2 g),
    (s.2.1 || hit, if !s.2.1 && hit then s.1.1 % d else s.2.2))

/-- Discrete logarithm modulo `d` of `u` base `g` in `AdjoinRoot (codeMonic p k tail)` (`0` when
`u = 0`). -/
def dlogModDCode (p k tail g d u : ℕ) : ℕ :=
  if u = 0 then 0 else ((dlogStep p k tail g d u)^[p ^ k - 1] ((0, 1), (false, 0))).2.2

/-- Unfolding equation for `addStep`. -/
theorem addStep_eq (p : ℕ) (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    addStep p s = ((s.1.1 / p, s.1.2 / p),
      (s.2.1 * p, s.2.2 + ((s.1.1 % p + s.1.2 % p) % p) * s.2.1)) := by
  rfl

/-- Unfolding equation for `polyAddCode`. -/
theorem polyAddCode_eq (p k a b : ℕ) :
    polyAddCode p k a b = ((addStep p)^[k] ((a, b), (1, 0))).2.2 := by
  rfl

/-- Unfolding equation for `subStep`. -/
theorem subStep_eq (p : ℕ) (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    subStep p s = ((s.1.1 / p, s.1.2 / p),
      (s.2.1 * p, s.2.2 + ((s.1.1 % p + (p - s.1.2 % p)) % p) * s.2.1)) := by
  rfl

/-- Unfolding equation for `polySubCode`. -/
theorem polySubCode_eq (p k a b : ℕ) :
    polySubCode p k a b = ((subStep p)^[k] ((a, b), (1, 0))).2.2 := by
  rfl

/-- Unfolding equation for `smulStep`. -/
theorem smulStep_eq (p c : ℕ) (s : ℕ × (ℕ × ℕ)) :
    smulStep p c s = (s.1 / p, (s.2.1 * p, s.2.2 + ((c % p * (s.1 % p)) % p) * s.2.1)) := by
  rfl

/-- Unfolding equation for `polyScalarMulCode`. -/
theorem polyScalarMulCode_eq (p k c a : ℕ) :
    polyScalarMulCode p k c a = ((smulStep p c)^[k] (a, (1, 0))).2.2 := by
  rfl

/-- Unfolding equation for `polyMulXModCode`. -/
theorem polyMulXModCode_eq (p k tail a : ℕ) :
    polyMulXModCode p k tail a =
      polyAddCode p k ((a % p ^ (k - 1)) * p)
        (polyScalarMulCode p k ((p - (a / p ^ (k - 1)) % p) % p) tail) := by
  rfl

/-- Unfolding equation for `mulModStep`. -/
theorem mulModStep_eq (p k tail a b : ℕ) (s : ℕ × ℕ) :
    mulModStep p k tail a b s =
      (s.1 - 1, polyAddCode p k (polyMulXModCode p k tail s.2)
        (polyScalarMulCode p k ((b / p ^ (s.1 - 1)) % p) a)) := by
  rfl

/-- Unfolding equation for `polyMulModCode`. -/
theorem polyMulModCode_eq (p k tail a b : ℕ) :
    polyMulModCode p k tail a b = ((mulModStep p k tail a b)^[k] (k, 0)).2 := by
  rfl

/-- Unfolding equation for `modStep`. -/
theorem modStep_eq (p dQ tail qTail : ℕ) (s : ℕ × ℕ) :
    modStep p dQ tail qTail s =
      (s.1 - 1, polyAddCode p dQ (polyMulXModCode p dQ qTail s.2)
        ((tail / p ^ (s.1 - 1)) % p)) := by
  rfl

/-- Unfolding equation for `polyModCode`. -/
theorem polyModCode_eq (p k tail dQ qTail : ℕ) :
    polyModCode p k tail dQ qTail = ((modStep p dQ tail qTail)^[k] (k, 1)).2 := by
  rfl

/-- Unfolding equation for `divDegStep`. -/
theorem divDegStep_eq (p k tail dQ : ℕ) (s : ℕ × Bool) :
    divDegStep p k tail dQ s =
      (s.1 + 1, s.2 || decide (polyModCode p k tail dQ s.1 = 0)) := by
  rfl

/-- Unfolding equation for `hasDivisorOfDeg`. -/
theorem hasDivisorOfDeg_eq (p k tail dQ : ℕ) :
    hasDivisorOfDeg p k tail dQ = ((divDegStep p k tail dQ)^[p ^ dQ] (0, false)).2 := by
  rfl

/-- Unfolding equation for `irredStep`. -/
theorem irredStep_eq (p k tail : ℕ) (s : ℕ × Bool) :
    irredStep p k tail s = (s.1 + 1, s.2 && !hasDivisorOfDeg p k tail s.1) := by
  rfl

/-- Unfolding equation for `isIrredCode`. -/
theorem isIrredCode_eq (p k tail : ℕ) :
    isIrredCode p k tail = ((irredStep p k tail)^[k / 2] (1, true)).2 := by
  rfl

/-- Unfolding equation for `leastIrredStep`. -/
theorem leastIrredStep_eq (p k : ℕ) (s : ℕ × (Bool × ℕ)) :
    leastIrredStep p k s =
      (s.1 + 1, (s.2.1 || isIrredCode p k s.1,
        if !s.2.1 && isIrredCode p k s.1 then s.1 else s.2.2)) := by
  rfl

/-- Unfolding equation for `leastIrredCode`. -/
theorem leastIrredCode_eq (p k : ℕ) :
    leastIrredCode p k = ((leastIrredStep p k)^[p ^ k] (0, (false, 0))).2.2 := by
  rfl

/-- Unfolding equation for `primGenStep`. -/
theorem primGenStep_eq (p k tail g : ℕ) (s : ℕ × Bool) :
    primGenStep p k tail g s =
      (polyMulModCode p k tail s.1 g, s.2 && decide (s.1 ≠ 1)) := by
  rfl

/-- Unfolding equation for `isPrimGenCode`. -/
theorem isPrimGenCode_eq (p k tail g : ℕ) :
    isPrimGenCode p k tail g =
      (decide (1 ≤ g) && decide (g < p ^ k) &&
        ((primGenStep p k tail g)^[p ^ k - 2] (g, true)).2) := by
  rfl

/-- Unfolding equation for `leastPrimGenStep`. -/
theorem leastPrimGenStep_eq (p k tail : ℕ) (s : ℕ × (Bool × ℕ)) :
    leastPrimGenStep p k tail s =
      (s.1 + 1, (s.2.1 || isPrimGenCode p k tail s.1,
        if !s.2.1 && isPrimGenCode p k tail s.1 then s.1 else s.2.2)) := by
  rfl

/-- Unfolding equation for `leastPrimGenCode`. -/
theorem leastPrimGenCode_eq (p k tail : ℕ) :
    leastPrimGenCode p k tail =
      ((leastPrimGenStep p k tail)^[p ^ k] (0, (false, 0))).2.2 := by
  rfl

/-- Unfolding equation for `dlogStep`. -/
theorem dlogStep_eq (p k tail g d u : ℕ) (s : (ℕ × ℕ) × (Bool × ℕ)) :
    dlogStep p k tail g d u s =
      ((s.1.1 + 1, polyMulModCode p k tail s.1.2 g),
        (s.2.1 || decide (s.1.2 = u),
          if !s.2.1 && decide (s.1.2 = u) then s.1.1 % d else s.2.2)) := by
  rfl

/-- Unfolding equation for `dlogModDCode`. -/
theorem dlogModDCode_eq (p k tail g d u : ℕ) :
    dlogModDCode p k tail g d u =
      if u = 0 then 0 else ((dlogStep p k tail g d u)^[p ^ k - 1] ((0, 1), (false, 0))).2.2 := by
  rfl

theorem divDegStep_iter (p k tail dQ t q0 : ℕ) (b0 : Bool) :
    (divDegStep p k tail dQ)^[t] (q0, b0) =
      (q0 + t,
        b0 || ((List.range t).any fun i ↦ decide (polyModCode p k tail dQ (q0 + i) = 0))) := by
  induction t generalizing q0 b0 with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, divDegStep, ih, List.range_succ_eq_map, List.any_cons,
      List.any_map]
    refine Prod.ext (by omega) ?_
    simp only [Nat.add_zero, Bool.or_assoc]
    congr 2
    refine List.any_congr rfl fun i ↦ ?_
    simp only [Function.comp_apply, show q0 + 1 + i = q0 + (i + 1) by omega]

theorem hasDivisorOfDeg_eq_true_iff (p k tail dQ : ℕ) :
    hasDivisorOfDeg p k tail dQ = true ↔
      ∃ qTail < p ^ dQ, polyModCode p k tail dQ qTail = 0 := by
  unfold hasDivisorOfDeg
  rw [divDegStep_iter]
  simp [List.any_eq_true]

theorem irredStep_iter (p k tail t d0 : ℕ) (b0 : Bool) :
    (irredStep p k tail)^[t] (d0, b0) =
      (d0 + t, b0 && ((List.range t).all fun i ↦ !hasDivisorOfDeg p k tail (d0 + i))) := by
  induction t generalizing d0 b0 with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, irredStep, ih, List.range_succ_eq_map, List.all_cons,
      List.all_map]
    refine Prod.ext (by omega) ?_
    simp only [Nat.add_zero, Bool.and_assoc]
    congr 2
    refine List.all_congr rfl fun i ↦ ?_
    simp only [Function.comp_apply, show d0 + 1 + i = d0 + (i + 1) by omega]

theorem isIrredCode_eq_true_iff (p k tail : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    isIrredCode p k tail = true ↔ Irreducible (codeMonic p k tail) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set P := codeMonic p k tail
  have hP_mon : P.Monic := codeMonic_monic p k tail (by omega)
  have hP_deg : P.natDegree = k := natDegree_codeMonic p k tail (by omega) hp
  have hbool : isIrredCode p k tail = true ↔
      ∀ dQ, 1 ≤ dQ → dQ ≤ k / 2 → ∀ qTail < p ^ dQ, polyModCode p k tail dQ qTail ≠ 0 := by
    unfold isIrredCode
    rw [irredStep_iter]
    simp only [Bool.true_and, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, hasDivisorOfDeg_eq_true_iff, not_exists, not_and]
    constructor
    · intro h dQ hd1 hd2 qTail hq
      have := h (dQ - 1) (by omega) qTail
      rw [show 1 + (dQ - 1) = dQ by omega] at this
      exact this hq
    · intro h i hi qTail hq
      exact h (1 + i) (by omega) (by omega) qTail hq
  rw [hbool]
  constructor
  · intro hnodiv
    have hnu : ¬IsUnit P := by
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      have : P.degree = k := by rw [Polynomial.degree_eq_natDegree hP_mon.ne_zero, hP_deg]
      rw [this]; exact_mod_cast (by omega : k ≠ 0)
    refine ⟨hnu, fun A B hAB ↦ ?_⟩
    have hA0 : A ≠ 0 := fun h ↦ hP_mon.ne_zero (by simp [hAB, h])
    have hB0 : B ≠ 0 := fun h ↦ hP_mon.ne_zero (by simp [hAB, h])
    have hdeg_add : A.natDegree + B.natDegree = k := by
      rw [← hP_deg, hAB, Polynomial.natDegree_mul hA0 hB0]
    by_contra hnot
    push Not at hnot
    have hA_pos : 1 ≤ A.natDegree := by
      by_contra h0
      have hAd0 : A.natDegree = 0 := by omega
      exact hnot.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hA0, hAd0]; rfl))
    have hB_pos : 1 ≤ B.natDegree := by
      by_contra h0
      have hBd0 : B.natDegree = 0 := by omega
      exact hnot.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hB0, hBd0]; rfl))
    have hsmall : ∃ F : Polynomial (ZMod p), F ∣ P ∧ 1 ≤ F.natDegree ∧ F.natDegree ≤ k / 2 := by
      rcases le_or_gt A.natDegree B.natDegree with hle | hgt
      · exact ⟨A, ⟨B, hAB⟩, hA_pos, by omega⟩
      · exact ⟨B, ⟨A, by rw [mul_comm]; exact hAB⟩, hB_pos, by omega⟩
    obtain ⟨F, hFP, hF1, hF2⟩ := hsmall
    have hF0 : F ≠ 0 := fun h ↦
      hP_mon.ne_zero (by obtain ⟨C, hC⟩ := hFP; rw [hC, h, zero_mul])
    set Q := Polynomial.C F.leadingCoeff⁻¹ * F
    have hQ_mon : Q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hF0)]
    have hQ_deg : Q.natDegree = F.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hF0))]
    have hQP : Q ∣ P := by
      obtain ⟨C, hC⟩ := hFP
      refine ⟨Polynomial.C F.leadingCoeff * C, ?_⟩
      have hinv : Polynomial.C F.leadingCoeff⁻¹ * Polynomial.C F.leadingCoeff = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hF0), map_one]
      calc P = F * C := hC
        _ = (Polynomial.C F.leadingCoeff⁻¹ * Polynomial.C F.leadingCoeff) * (F * C) := by
            rw [hinv, one_mul]
        _ = Q * (Polynomial.C F.leadingCoeff * C) := by dsimp only [Q]; ring
    obtain ⟨qTail, hq_lt, hq_eq⟩ := exists_tail_codeMonic p F.natDegree Q hQ_mon hQ_deg
    rw [← hq_eq] at hQP
    exact hnodiv F.natDegree hF1 hF2 qTail hq_lt
      ((polyModCode_eq_zero_iff_dvd p k tail F.natDegree qTail (by omega)).mpr hQP)
  · intro hirr dQ hd1 hd2 qTail _ hmod0
    have hdvd := (polyModCode_eq_zero_iff_dvd p k tail dQ qTail (by omega)).mp hmod0
    obtain ⟨B, hB⟩ := hdvd
    have hQ_mon : (codeMonic p dQ qTail).Monic := codeMonic_monic p dQ qTail (by omega)
    have hQ_deg : (codeMonic p dQ qTail).natDegree = dQ :=
      natDegree_codeMonic p dQ qTail (by omega) hp
    have hB0 : B ≠ 0 := fun h ↦
      hP_mon.ne_zero (by change codeMonic p k tail = 0; rw [hB, h, mul_zero])
    have hB_deg : B.natDegree = k - dQ := by
      have := Polynomial.natDegree_mul hQ_mon.ne_zero hB0
      rw [← hB, hP_deg, hQ_deg] at this
      omega
    rcases hirr.isUnit_or_isUnit hB with hQ_u | hB_u
    · rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hQ_mon.ne_zero,
        hQ_deg] at hQ_u
      exact (by omega : dQ ≠ 0) (Nat.cast_injective (R := WithBot ℕ) hQ_u)
    · rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hB0, hB_deg] at hB_u
      exact (by omega : k - dQ ≠ 0) (Nat.cast_injective (R := WithBot ℕ) hB_u)

/-- Over any prime field `ZMod p` and any `k ≥ 1`, there exists a monic irreducible polynomial of
degree `k` (extracted as the minimal polynomial of a cyclic generator of `(GaloisField p k)ˣ`). -/
theorem exists_monic_irreducible_natDegree (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ∃ P : Polynomial (ZMod p), P.Monic ∧ Irreducible P ∧ P.natDegree = k := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p k)ˣ)
  let α : GaloisField p k := (g : GaloisField p k)
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly (ZMod p) α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  have hadj_top : IntermediateField.adjoin (ZMod p) ({α} : Set (GaloisField p k)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    · obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx))
      have hxm : x = α ^ m := by
        simpa [α] using (congrArg Units.val hm).symm
      rw [hxm]
      exact pow_mem (IntermediateField.subset_adjoin (ZMod p) _ (Set.mem_singleton α)) m
  have hfin : Module.finrank (ZMod p)
      (IntermediateField.adjoin (ZMod p) ({α} : Set (GaloisField p k))) =
      (minpoly (ZMod p) α).natDegree :=
    IntermediateField.adjoin.finrank hint
  have htop_fin : Module.finrank (ZMod p)
      (IntermediateField.adjoin (ZMod p) ({α} : Set (GaloisField p k))) = k := by
    rw [hadj_top,
      (IntermediateField.topEquiv (F := ZMod p) (E := GaloisField p k)).toLinearEquiv.finrank_eq,
      GaloisField.finrank p hk0]
  omega

theorem leastSearch_spec (P : ℕ → Bool) (N : ℕ) :
    let step : ℕ × (Bool × ℕ) → ℕ × (Bool × ℕ) :=
      fun s ↦ (s.1 + 1, (s.2.1 || P s.1, if !s.2.1 && P s.1 then s.1 else s.2.2))
    ∀ t ≤ N,
      (step^[t] (0, (false, 0))).1 = t ∧
      ((step^[t] (0, (false, 0))).2.1 = true ↔ ∃ i < t, P i = true) ∧
      ((step^[t] (0, (false, 0))).2.1 = true →
        (step^[t] (0, (false, 0))).2.2 < t ∧ P (step^[t] (0, (false, 0))).2.2 = true) := by
  intro step t
  have hstep : ∀ s : ℕ × (Bool × ℕ), step s =
      (s.1 + 1, (s.2.1 || P s.1, if !s.2.1 && P s.1 then s.1 else s.2.2)) := fun _ ↦ rfl
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', hstep]
    simp only [h1]
    refine ⟨trivial, ?_, ?_⟩
    · simp only [Bool.or_eq_true, h2]
      constructor
      · rintro (⟨i, hi, hPi⟩ | hPt)
        · exact ⟨i, by omega, hPi⟩
        · exact ⟨t, Nat.lt_succ_self t, hPt⟩
      · rintro ⟨i, hi, hPi⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact Or.inl ⟨i, hlt, hPi⟩
        · exact Or.inr hPi
    · intro hor
      cases hprev : (step^[t] (0, (false, 0))).2.1
      · simp only [hprev, Bool.false_or] at hor
        simp only [Bool.not_false, Bool.true_and, hor, ↓reduceIte]
        exact ⟨Nat.lt_succ_self t, trivial⟩
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlt, hP⟩ := h3 hprev
        exact ⟨by omega, hP⟩

/-- `leastIrredCode p k < p ^ k` and `codeMonic p k (leastIrredCode p k)` is irreducible. -/
theorem leastIrredCode_spec (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    leastIrredCode p k < p ^ k ∧ Irreducible (codeMonic p k (leastIrredCode p k)) := by
  obtain ⟨P, hmon, hirr, hdeg⟩ := exists_monic_irreducible_natDegree p k hk
  obtain ⟨t0, ht0_lt, ht0_eq⟩ := exists_tail_codeMonic p k P hmon hdeg
  have h0_ok : isIrredCode p k t0 = true :=
    (isIrredCode_eq_true_iff p k t0 hk).mpr (ht0_eq.symm ▸ hirr)
  obtain ⟨-, hfound, hspec⟩ := leastSearch_spec (isIrredCode p k) (p ^ k) (p ^ k) le_rfl
  have hf : ((leastIrredStep p k)^[p ^ k] (0, (false, 0))).2.1 = true :=
    hfound.mpr ⟨t0, ht0_lt, h0_ok⟩
  obtain ⟨hlt, hok⟩ := hspec hf
  exact ⟨hlt, (isIrredCode_eq_true_iff p k _ hk).mp hok⟩

/-- Cardinality of `AdjoinRoot (codeMonic p k tail)` equals `p ^ k` when `codeMonic p k tail` is
irreducible (`k ≥ 1`). -/
noncomputable def adjoinRootCodeEquiv (p k tail : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Fin (p ^ k) ≃ AdjoinRoot (codeMonic p k tail) := by
  set P := codeMonic p k tail
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hP_mon : P.Monic := codeMonic_monic p k tail (by omega)
  have hP_deg : P.natDegree = k := natDegree_codeMonic p k tail (by omega) hp
  refine
    { toFun := fun a ↦ AdjoinRoot.mk P (codePoly p k a.val)
      invFun := fun x ↦ ⟨polyCode p k (AdjoinRoot.modByMonicHom hP_mon x), polyCode_lt p k _⟩
      left_inv := fun a ↦ by
        apply Fin.ext
        dsimp only
        have hlt : (codePoly p k a.val).degree < P.degree := by
          by_cases h0 : codePoly p k a.val = 0
          · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hP_mon.ne_zero]
            exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hP_mon.ne_zero,
              hP_deg]
            exact WithBot.coe_lt_coe.mpr (natDegree_codePoly_lt p k a.val (by omega))
        rw [AdjoinRoot.modByMonicHom_mk, Polynomial.modByMonic_eq_self_iff hP_mon |>.mpr hlt,
          polyCode_codePoly p k a.val a.isLt]
      right_inv := fun x ↦ by
        dsimp only
        have hdeg_lt : (AdjoinRoot.modByMonicHom hP_mon x).degree < P.degree := by
          obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
          rw [AdjoinRoot.modByMonicHom_mk]
          exact Polynomial.degree_modByMonic_lt q hP_mon
        have hzero : ∀ i ≥ k, (AdjoinRoot.modByMonicHom hP_mon x).coeff i = 0 := by
          intro i hi
          rw [Polynomial.degree_eq_natDegree hP_mon.ne_zero, hP_deg] at hdeg_lt
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hdeg_lt (WithBot.coe_le_coe.mpr hi))
        rw [codePoly_polyCode p k _ hzero]
        obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
        rw [AdjoinRoot.modByMonicHom_mk]
        have hdiv := Polynomial.modByMonic_add_div q P
        calc AdjoinRoot.mk P (q %ₘ P)
            = AdjoinRoot.mk P (q %ₘ P) + AdjoinRoot.mk P P * AdjoinRoot.mk P (q /ₘ P) := by
                rw [AdjoinRoot.mk_self, zero_mul, add_zero]
          _ = AdjoinRoot.mk P (q %ₘ P + P * (q /ₘ P)) := by rw [map_add, map_mul]
          _ = AdjoinRoot.mk P q := by rw [hdiv] }

/-- Evaluation formula for `adjoinRootCodeEquiv`. -/
theorem adjoinRootCodeEquiv_apply (p k tail : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (a : Fin (p ^ k)) :
    adjoinRootCodeEquiv p k tail hk a =
      AdjoinRoot.mk (codeMonic p k tail) (codePoly p k a.val) := by
  rfl

theorem primGenStep_iter (p k tail g t cur : ℕ) [NeZero p] (hk : 0 < k) (b : Bool) :
    let P := codeMonic p k tail
    AdjoinRoot.mk P (codePoly p k ((primGenStep p k tail g)^[t] (cur, b)).1) =
      AdjoinRoot.mk P (codePoly p k cur) * (AdjoinRoot.mk P (codePoly p k g)) ^ t ∧
    (((primGenStep p k tail g)^[t] (cur, b)).2 = true ↔
      b = true ∧ ∀ i < t,
        ((primGenStep p k tail g)^[i] (cur, b)).1 ≠ 1) := by
  intro P
  induction t generalizing cur b with
  | zero => simp
  | succ t ih =>
    have hstep := ih (polyMulModCode p k tail cur g) (b && decide (cur ≠ 1))
    rw [Function.iterate_succ_apply, primGenStep]
    refine ⟨?_, ?_⟩
    · rw [hstep.1, adjoinRoot_mk_polyMulModCode p k tail cur g hk, pow_succ']
      ring
    · rw [hstep.2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hb, hne0⟩, hall⟩
        refine ⟨hb, fun i hi ↦ ?_⟩
        cases i with
        | zero => exact hne0
        | succ i =>
          rw [Function.iterate_succ_apply, primGenStep]
          exact hall i (by omega)
      · rintro ⟨hb, hall⟩
        refine ⟨⟨hb, hall 0 (Nat.succ_pos t)⟩, fun i hi ↦ ?_⟩
        have := hall (i + 1) (by omega)
        rwa [Function.iterate_succ_apply, primGenStep] at this

theorem primGenStep_iter_snd_lt (p k tail g t cur : ℕ) [NeZero p] (hcur : cur < p ^ k) (b : Bool) :
    ((primGenStep p k tail g)^[t] (cur, b)).1 < p ^ k := by
  induction t generalizing cur b with
  | zero => exact hcur
  | succ t ih =>
    rw [Function.iterate_succ_apply, primGenStep]
    exact ih _ (polyMulModCode_lt p k tail cur g) _

private theorem exists_pow_eq_of_mem_zpowers_of_orderOf {G : Type*} [Group G] {a b : G} {m : ℕ}
    (hb : b ∈ Subgroup.zpowers a) (hm : orderOf a = m) (hm_pos : 0 < m) :
    ∃ t < m, a ^ t = b := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  refine ⟨(k % (m : ℤ)).toNat, ?_, ?_⟩
  · have h1 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm_ne
    have h2 : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k (by omega)
    omega
  · have h1 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm_ne
    rw [← zpow_natCast, Int.toNat_of_nonneg h1]
    have hdiv : k = (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) := (Int.mul_ediv_add_emod k m).symm
    have hpow : a ^ (m : ℤ) = 1 := by rw [zpow_natCast, ← hm, pow_orderOf_eq_one]
    conv_rhs => rw [hdiv, zpow_add, zpow_mul, hpow, one_zpow, one_mul]

/-- `leastPrimGenCode p k tail` is a valid code `< p ^ k` whose image in
`AdjoinRoot (codeMonic p k tail)` generates the cyclic unit group `(AdjoinRoot P)ˣ`. -/
theorem leastPrimGenCode_spec (p k tail : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hirr : Irreducible (codeMonic p k tail)) :
    let P := codeMonic p k tail
    let g := leastPrimGenCode p k tail
    1 ≤ g ∧ g < p ^ k ∧
      AdjoinRoot.mk P (codePoly p k g) ≠ 0 ∧
      ∀ x : AdjoinRoot P, x ≠ 0 →
        ∃ t < p ^ k - 1, (AdjoinRoot.mk P (codePoly p k g)) ^ t = x := by
  intro P g
  have : Fact (Irreducible P) := ⟨hirr⟩
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hq2 : 2 ≤ p ^ k := lt_of_lt_of_le hp (Nat.le_self_pow (by omega) p)
  let e := adjoinRootCodeEquiv p k tail hk
  have : Fintype (AdjoinRoot P) := Fintype.ofEquiv (Fin (p ^ k)) e
  have hcard : Fintype.card (AdjoinRoot P) = p ^ k := by
    rw [Fintype.card_congr e.symm, Fintype.card_fin]
  have hcard_units : Fintype.card (AdjoinRoot P)ˣ = p ^ k - 1 := by
    rw [Fintype.card_units, hcard]
  have hmk_eq_iff (a b : ℕ) (ha : a < p ^ k) (hb : b < p ^ k) :
      AdjoinRoot.mk P (codePoly p k a) = AdjoinRoot.mk P (codePoly p k b) ↔ a = b := by
    change e ⟨a, ha⟩ = e ⟨b, hb⟩ ↔ a = b
    rw [e.injective.eq_iff, Fin.ext_iff]
  have hprim_iff (c : ℕ) :
      isPrimGenCode p k tail c = true ↔
        1 ≤ c ∧ c < p ^ k ∧ ∀ t, 1 ≤ t → t ≤ p ^ k - 2 →
          (AdjoinRoot.mk P (codePoly p k c)) ^ t ≠ 1 := by
    unfold isPrimGenCode
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    constructor
    · rintro ⟨hc1, hc2, hrun⟩
      refine ⟨hc1, hc2, fun t ht1 ht2 hpow1 ↦ ?_⟩
      have hspec := (primGenStep_iter p k tail c (p ^ k - 2) c (by omega) true).2.mp hrun
      have hne1 := hspec.2 (t - 1) (by omega)
      have hmk_t := (primGenStep_iter p k tail c (t - 1) c (by omega) true).1
      have hlt_t := primGenStep_iter_snd_lt p k tail c (t - 1) c hc2 true
      rw [show (AdjoinRoot.mk P (codePoly p k c)) * (AdjoinRoot.mk P (codePoly p k c)) ^ (t - 1) =
          (AdjoinRoot.mk P (codePoly p k c)) ^ t by
            rw [← pow_succ', show t - 1 + 1 = t by omega], hpow1] at hmk_t
      have h1_mk : (1 : AdjoinRoot P) = AdjoinRoot.mk P (codePoly p k 1) := by
        rw [codePoly_one_eq p k (by omega) hp, map_one]
      rw [h1_mk, hmk_eq_iff _ 1 hlt_t (by omega)] at hmk_t
      exact hne1 hmk_t
    · rintro ⟨hc1, hc2, hpow⟩
      refine ⟨hc1, hc2, (primGenStep_iter p k tail c (p ^ k - 2) c (by omega) true).2.mpr
        ⟨rfl, fun i hi heq1 ↦ ?_⟩⟩
      have hmk_i := (primGenStep_iter p k tail c i c (by omega) true).1
      rw [heq1, codePoly_one_eq p k (by omega) hp, map_one, ← pow_succ'] at hmk_i
      exact hpow (i + 1) (by omega) (by omega) hmk_i.symm
  -- Existence of a cyclic generator in `(AdjoinRoot P)ˣ`.
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (AdjoinRoot P)ˣ)
  have hu_ord : orderOf u = p ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, hcard_units]
  set c0 := (e.symm (u : AdjoinRoot P)).val
  have hc0_lt : c0 < p ^ k := (e.symm (u : AdjoinRoot P)).isLt
  have hc0_mk : AdjoinRoot.mk P (codePoly p k c0) = (u : AdjoinRoot P) := e.apply_symm_apply _
  have hc0_pos : 1 ≤ c0 := by
    by_contra h0
    have hc0_0 : c0 = 0 := by omega
    rw [hc0_0, codePoly_zero_eq, map_zero] at hc0_mk
    exact u.ne_zero hc0_mk.symm
  have hc0_ok : isPrimGenCode p k tail c0 = true := by
    rw [hprim_iff]
    refine ⟨hc0_pos, hc0_lt, fun t ht1 ht2 hpow1 ↦ ?_⟩
    rw [hc0_mk, ← Units.val_pow_eq_pow_val] at hpow1
    have hut : u ^ t = 1 := Units.ext hpow1
    have hdvd : orderOf u ∣ t := orderOf_dvd_of_pow_eq_one hut
    have hle : orderOf u ≤ t := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨-, hfound, hspec⟩ := leastSearch_spec (isPrimGenCode p k tail) (p ^ k) (p ^ k) le_rfl
  have hf : ((leastPrimGenStep p k tail)^[p ^ k] (0, (false, 0))).2.1 = true :=
    hfound.mpr ⟨c0, hc0_lt, hc0_ok⟩
  obtain ⟨-, hok⟩ := hspec hf
  obtain ⟨hg1, hg2, hg_pow⟩ := (hprim_iff g).mp hok
  have hg_ne0 : AdjoinRoot.mk P (codePoly p k g) ≠ 0 := by
    intro h0
    have h0' : (0 : AdjoinRoot P) = AdjoinRoot.mk P (codePoly p k 0) := by
      rw [codePoly_zero_eq, map_zero]
    rw [h0', hmk_eq_iff g 0 hg2 (by omega)] at h0
    omega
  refine ⟨hg1, hg2, hg_ne0, fun x hx ↦ ?_⟩
  let ug : (AdjoinRoot P)ˣ := Units.mk0 (AdjoinRoot.mk P (codePoly p k g)) hg_ne0
  have hug_ord : orderOf ug = p ^ k - 1 := by
    have hdvd : orderOf ug ∣ p ^ k - 1 := hcard_units ▸ orderOf_dvd_card
    have hpos : 0 < orderOf ug := orderOf_pos ug
    have hle : orderOf ug ≤ p ^ k - 1 := Nat.le_of_dvd (by omega) hdvd
    rcases eq_or_lt_of_le hle with hEq | hLt
    · exact hEq
    · exfalso
      have hp1 : (AdjoinRoot.mk P (codePoly p k g)) ^ orderOf ug = 1 := by
        have h := congrArg Units.val (pow_orderOf_eq_one ug)
        rw [Units.val_pow_eq_pow_val, Units.val_one] at h
        exact h
      exact hg_pow (orderOf ug) hpos (by omega) hp1
  have hmem : Units.mk0 x hx ∈ Subgroup.zpowers ug := by
    have htop : Subgroup.zpowers ug = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      rw [Nat.card_zpowers, hug_ord, Nat.card_eq_fintype_card, hcard_units]
    rw [htop]; exact Subgroup.mem_top _
  obtain ⟨t, ht_lt, ht_eq⟩ := exists_pow_eq_of_mem_zpowers_of_orderOf hmem hug_ord (by omega)
  exact ⟨t, ht_lt, by
    have h := congrArg Units.val ht_eq
    rw [Units.val_pow_eq_pow_val] at h
    exact h⟩

theorem dlogStep_iter (p k tail g d u t : ℕ) [NeZero p] (hp : 1 < p) (hk : 0 < k) :
    let P := codeMonic p k tail
    let st := (dlogStep p k tail g d u)^[t] ((0, 1), (false, 0))
    st.1.1 = t ∧
    st.1.2 < p ^ k ∧
    AdjoinRoot.mk P (codePoly p k st.1.2) = (AdjoinRoot.mk P (codePoly p k g)) ^ t ∧
    (st.2.1 = true ↔ ∃ i < t, ((dlogStep p k tail g d u)^[i] ((0, 1), (false, 0))).1.2 = u) ∧
    (st.2.1 = true → ∃ i < t,
      ((dlogStep p k tail g d u)^[i] ((0, 1), (false, 0))).1.2 = u ∧ st.2.2 = i % d) := by
  intro P
  induction t with
  | zero =>
    dsimp only
    refine ⟨rfl, lt_of_lt_of_le hp (Nat.le_self_pow hk.ne' p), ?_, by simp, by simp⟩
    change AdjoinRoot.mk P (codePoly p k 1) = (AdjoinRoot.mk P (codePoly p k g)) ^ 0
    rw [codePoly_one_eq p k hk hp, map_one, pow_zero]
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [Function.iterate_succ_apply']
    dsimp only [dlogStep]
    rw [h1]
    refine ⟨rfl, polyMulModCode_lt p k tail _ g, ?_, ?_, ?_⟩
    · rw [adjoinRoot_mk_polyMulModCode p k tail _ g hk, h3, pow_succ]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, h4]
      constructor
      · rintro (⟨i, hi, heq⟩ | hhit)
        · exact ⟨i, by omega, heq⟩
        · exact ⟨t, Nat.lt_succ_self t, hhit⟩
      · rintro ⟨i, hi, heq⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact Or.inl ⟨i, hlt, heq⟩
        · exact Or.inr heq
    · intro hor
      cases hprev : ((dlogStep p k tail g d u)^[t] ((0, 1), (false, 0))).2.1
      · simp only [hprev, Bool.false_or, decide_eq_true_eq] at hor
        simp only [Bool.not_false, Bool.true_and, hor, decide_true, ↓reduceIte]
        exact ⟨t, Nat.lt_succ_self t, hor, rfl⟩
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i, hi, heq, hans⟩ := h5 hprev
        exact ⟨i, by omega, heq, hans⟩

/-- Exact discrete-logarithm specification for `dlogModDCode`: for every nonzero code `u < p ^ k`,
there exists `t < p ^ k - 1` with `g ^ t = u` in `AdjoinRoot (codeMonic p k tail)` and
`dlogModDCode p k tail g d u = t % d`. -/
theorem dlogModDCode_spec (p k tail d u : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hirr : Irreducible (codeMonic p k tail)) (hu0 : u ≠ 0) (hu : u < p ^ k) :
    let P := codeMonic p k tail
    let g := leastPrimGenCode p k tail
    ∃ t < p ^ k - 1,
      (AdjoinRoot.mk P (codePoly p k g)) ^ t = AdjoinRoot.mk P (codePoly p k u) ∧
      dlogModDCode p k tail g d u = t % d := by
  intro P g
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let e := adjoinRootCodeEquiv p k tail hk
  have hmk_eq_iff (a b : ℕ) (ha : a < p ^ k) (hb : b < p ^ k) :
      AdjoinRoot.mk P (codePoly p k a) = AdjoinRoot.mk P (codePoly p k b) ↔ a = b := by
    change e ⟨a, ha⟩ = e ⟨b, hb⟩ ↔ a = b
    rw [e.injective.eq_iff, Fin.ext_iff]
  have hu_ne0 : AdjoinRoot.mk P (codePoly p k u) ≠ 0 := by
    intro h0
    have h0' : (0 : AdjoinRoot P) = AdjoinRoot.mk P (codePoly p k 0) := by
      rw [codePoly_zero_eq, map_zero]
    rw [h0', hmk_eq_iff u 0 hu (Nat.pow_pos (NeZero.pos p))] at h0
    exact hu0 h0
  obtain ⟨-, -, -, hsurj⟩ := leastPrimGenCode_spec p k tail hk hirr
  obtain ⟨t0, ht0_lt, ht0_eq⟩ := hsurj (AdjoinRoot.mk P (codePoly p k u)) hu_ne0
  have ht0_hit : ((dlogStep p k tail g d u)^[t0] ((0, 1), (false, 0))).1.2 = u := by
    obtain ⟨-, hlt, hmk, -, -⟩ := dlogStep_iter p k tail g d u t0 hp (by omega)
    exact (hmk_eq_iff _ u hlt hu).mp (hmk.trans ht0_eq)
  obtain ⟨-, -, -, hfound, hspec⟩ :=
    dlogStep_iter p k tail g d u (p ^ k - 1) hp (by omega)
  have hf : ((dlogStep p k tail g d u)^[p ^ k - 1] ((0, 1), (false, 0))).2.1 = true :=
    hfound.mpr ⟨t0, ht0_lt, ht0_hit⟩
  obtain ⟨i, hi_lt, hi_eq, hi_ans⟩ := hspec hf
  obtain ⟨-, -, hi_mk, -, -⟩ := dlogStep_iter p k tail g d u i hp (by omega)
  rw [hi_eq] at hi_mk
  refine ⟨i, hi_lt, hi_mk.symm, ?_⟩
  simp [dlogModDCode, hu0, hi_ans]

end IrredAndDlog

end Papers.arxiv_0909_5313
