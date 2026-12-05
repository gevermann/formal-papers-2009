module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Yu. Mogilnykh, "On weak isometries of
   Preparata codes", arXiv:0902.2316 (v1), https://arxiv.org/abs/0902.2316. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_0902_2316.JohnsonDesign

/-!
# Preparata Codes, Baker–van Lint–Wilson Construction, and Lemmas 1 and 5

This module formalizes the Baker–van Lint–Wilson construction of extended Preparata codes over
finite fields `GF(2^{m-1})` for all even `m ≥ 4`, the definitions of Preparata codes (`C^n` of
length `n = 2^m`, minimum distance `6`, and maximum cardinality `2^{n-2m}`) and punctured Preparata
codes (`P^n` of length `n = 2^m - 1`, minimum distance `5`, and maximum cardinality
`2^{n+1-2m}`), their translation and puncturing/extension properties, and **Lemma 1** and
**Lemma 5** from Sections 1–3 of Ivan Yu. Mogilnykh, *"On weak isometries of Preparata codes"*
(`arXiv:0902.2316v1`).

## Main definitions and results

* `Papers.«arxiv-0902.2316».exists_preparataCode_of_even`: for every even `m ≥ 4` and `n = 2 ^ m`,
  there exists a reduced binary code `C ⊆ E^n` with minimum distance `6` and cardinality
  `2 ^ (n - 2 * m)` (constructed via the Baker–van Lint–Wilson finite-field syndrome description
  over `GaloisField 2 (m - 1)`).
* `Papers.«arxiv-0902.2316».exists_puncturedPreparataCode_of_even`: for every even `m ≥ 4` and
  `n = 2 ^ m - 1`, there exists a reduced binary code `P ⊆ E^n` with minimum distance `5` and
  cardinality `2 ^ (n + 1 - 2 * m)`.
* `Papers.«arxiv-0902.2316».IsPreparataCode`, `isPreparataCode_iff_card_eq`: Preparata codes of
  length `n = 2 ^ m` (`Even m`, `4 ≤ m`) and their cardinality equivalence `C.card = 2 ^ (n - 2*m)`.
* `Papers.«arxiv-0902.2316».IsPuncturedPreparataCode`, `isPuncturedPreparataCode_iff_card_eq`:
  punctured Preparata codes of length `n = 2 ^ m - 1` (`Even m`, `4 ≤ m`) and their cardinality
  equivalence `P.card = 2 ^ (n + 1 - 2 * m)`.
* `Papers.«arxiv-0902.2316».lemma1_puncturedPreparata_weightFive_isTDesign`: **Lemma 1** — the
  weight-`5` codewords of a reduced punctured Preparata code `P^n` form a `2`-(n, 5, (n-3)/3)
  design.
* `Papers.«arxiv-0902.2316».lemma5_preparata_weightSix_isTDesign`: **Lemma 5** — the weight-`6`
  codewords of a reduced Preparata code `C^n` form a `3`-(n, 6, (n-4)/3) design.
-/

public section

namespace Papers.arxiv_0902_2316

open Finset

/-! ### 1. Characteristic-2 Finite Field Identities for Odd-Degree Extensions -/

section FiniteFieldCharTwo

private lemma zmod2_ne_iff_add_eq_one (a b : ZMod 2) : (a ≠ b) ↔ a + b = 1 := by
  revert a b
  decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma fun_zmod2_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 :=
  funext fun x ↦ zmod2_add_self (u x)

private lemma fun_zmod2_add_cancel_right {α : Type*} (u v : α → ZMod 2) : u + v + v = u := by
  rw [add_assoc, fun_zmod2_add_self, add_zero]

variable {F : Type*} [Field F] [CharP F 2]

private lemma charTwo_add_self (x : F) : x + x = 0 := by
  have h2 : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  calc
    x + x = ((2 : ℕ) : F) * x := by push_cast; ring
    _ = 0 := by rw [h2, zero_mul]

private lemma charTwo_neg (x : F) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (charTwo_add_self x)

private lemma charTwo_sub (x y : F) : x - y = x + y := by
  rw [sub_eq_add_neg, charTwo_neg]

private lemma charTwo_add_cancel_right (x y : F) : x + y + y = x := by
  rw [add_assoc, charTwo_add_self, add_zero]

private lemma charTwo_add_eq_zero_iff (x y : F) : x + y = 0 ↔ x = y := by
  rw [← charTwo_sub, sub_eq_zero]

private lemma charTwo_sq_add (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [charTwo_add_self, add_zero]

private lemma charTwo_cube_add (x y : F) :
    (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
  let T := x ^ 2 * y + x * y ^ 2
  calc
    (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 + (T + T) := by ring
    _ = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by rw [charTwo_add_self, add_zero]

private lemma charTwo_four_cubes_factor (a b c : F) :
    a ^ 3 + b ^ 3 + c ^ 3 + (a + b + c) ^ 3 = (a + b) * (a + c) * (b + c) := by
  let T := a ^ 3 + b ^ 3 + c ^ 3 + (a + b) * (a + c) * (b + c)
  calc
    a ^ 3 + b ^ 3 + c ^ 3 + (a + b + c) ^ 3
      = (a + b) * (a + c) * (b + c) + (T + T) := by ring
    _ = (a + b) * (a + c) * (b + c) := by rw [charTwo_add_self, add_zero]

private lemma zmod2_ite_add (a b : ZMod 2) (y : F) :
    (if a + b = 1 then y else 0) = (if a = 1 then y else 0) + (if b = 1 then y else 0) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [charTwo_add_self]

variable [Fintype F]

/-- In a characteristic-`2` finite field `F` of odd degree `2 * k + 1` over `GF(2)`, the equation
`z ^ 2 + z = 1` has no solution in `F`. -/
private lemma sq_add_self_ne_one_of_card_odd_pow {k : ℕ}
    (hcard : Fintype.card F = 2 ^ (2 * k + 1)) (z : F) :
    z ^ 2 + z ≠ 1 := by
  intro hz
  have hz2 : z ^ 2 = z + 1 := by
    calc
      z ^ 2 = z ^ 2 + z + z := (charTwo_add_cancel_right (z ^ 2) z).symm
      _ = 1 + z := by rw [hz]
      _ = z + 1 := add_comm 1 z
  have hz4 : z ^ 4 = z := by
    calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (z + 1) ^ 2 := by rw [hz2]
      _ = z ^ 2 + 1 := by rw [charTwo_sq_add, one_pow]
      _ = z + 1 + 1 := by rw [hz2]
      _ = z := charTwo_add_cancel_right z 1
  have hpow : ∀ j : ℕ, z ^ (2 ^ (2 * j)) = z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hexp : 2 ^ (2 * (j + 1)) = 2 ^ (2 * j) * 4 := by ring
      rw [hexp, pow_mul, ih, hz4]
  have hq : z ^ Fintype.card F = z + 1 := by
    have hexp : 2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := by ring
    rw [hcard, hexp, pow_mul, hpow k, hz2]
  rw [FiniteField.pow_card] at hq
  have h01 : (0 : F) = 1 := by
    calc
      (0 : F) = z + z := (charTwo_add_self z).symm
      _ = z + 1 + z := by nth_rw 1 [hq]
      _ = 1 := by
        rw [add_comm z 1, charTwo_add_cancel_right]
  exact zero_ne_one h01

omit [CharP F 2] in
/-- In a finite field `F` of cardinality `2 ^ (2 * k + 1)`, the exponent
`e = (2 * (Fintype.card F - 1) + 1) / 3` satisfies `3 * e = 2 * (Fintype.card F - 1) + 1` and
inverts `x ↦ x ^ 3`. -/
private lemma cube_inv_pow_of_card_odd_pow {k : ℕ}
    (hcard : Fintype.card F = 2 ^ (2 * k + 1)) :
    let e := (2 * (Fintype.card F - 1) + 1) / 3
    (∀ x : F, (x ^ 3) ^ e = x) ∧ (∀ x : F, (x ^ e) ^ 3 = x) := by
  intro e
  have hdvd : 3 ∣ 2 ^ (2 * k) - 1 := three_dvd_two_pow_sub_one_of_even ⟨k, by ring⟩
  rcases hdvd with ⟨r, hr⟩
  have hpow : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have hq : Fintype.card F = 2 * 2 ^ (2 * k) := by
    rw [hcard]; ring
  have h3e : 3 * e = 2 * (Fintype.card F - 1) + 1 := by
    dsimp [e]
    omega
  have he_pos : 0 < e := by omega
  have hleft : ∀ x : F, (x ^ 3) ^ e = x := by
    intro x
    rw [← pow_mul, h3e]
    by_cases hx : x = 0
    · subst hx
      exact zero_pow (by omega)
    · calc
        x ^ (2 * (Fintype.card F - 1) + 1)
          = (x ^ (Fintype.card F - 1)) ^ 2 * x := by ring
        _ = 1 ^ 2 * x := by rw [FiniteField.pow_card_sub_one_eq_one x hx]
        _ = x := by ring
  refine ⟨hleft, fun x ↦ ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact hleft x

end FiniteFieldCharTwo

/-! ### 2. Baker–van Lint–Wilson Syndrome Construction over `F` -/

section BVLWConstruction

variable {F : Type*} [Fintype F]

private def suppF (u : F → ZMod 2) : Finset F :=
  Finset.univ.filter fun x ↦ u x = 1

private def wtF (u : F → ZMod 2) : ℕ :=
  #(suppF u)

private lemma mem_suppF {u : F → ZMod 2} {x : F} :
    x ∈ suppF u ↔ u x = 1 := by
  simp [suppF]

private lemma notMem_suppF {u : F → ZMod 2} {x : F} :
    x ∉ suppF u ↔ u x = 0 := by
  rw [mem_suppF, ← ne_eq, zmod2_ne_one_iff]

@[simp]
private lemma suppF_zero : suppF (0 : F → ZMod 2) = ∅ := by
  ext x; simp [suppF]

@[simp]
private lemma wtF_zero : wtF (0 : F → ZMod 2) = 0 := by
  simp [wtF]

private lemma wtF_eq_zero_iff {u : F → ZMod 2} :
    wtF u = 0 ↔ u = 0 := by
  rw [wtF, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ funext fun x ↦ notMem_suppF.mp (h x), fun h x ↦ ?_⟩
  subst h
  simp [suppF]

private def parityBit (u : F → ZMod 2) : ZMod 2 :=
  ∑ x : F, u x

private lemma parityBit_add (u v : F → ZMod 2) :
    parityBit (u + v) = parityBit u + parityBit v := by
  unfold parityBit
  simp [Finset.sum_add_distrib]

@[simp]
private lemma parityBit_zero : parityBit (0 : F → ZMod 2) = 0 := by
  simp [parityBit]

private lemma parityBit_eq_cast_wtF (u : F → ZMod 2) :
    parityBit u = (wtF u : ZMod 2) := by
  unfold parityBit wtF suppF
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases zmod2_eq_zero_or_one (u x) with h | h <;> simp [h]

private lemma even_wtF_of_parityBit_eq_zero {u : F → ZMod 2} (h : parityBit u = 0) :
    Even (wtF u) := by
  rw [parityBit_eq_cast_wtF] at h
  rwa [ZMod.natCast_eq_zero_iff_even] at h

private noncomputable def deltaWord (a : F) : F → ZMod 2 := by
  classical
  exact fun x ↦ if x = a then 1 else 0

@[simp]
private lemma parityBit_deltaWord (a : F) :
    parityBit (deltaWord a) = 1 := by
  classical
  simp [parityBit, deltaWord]

variable [Field F]

private def momentSum (f : F → F) (u : F → ZMod 2) : F :=
  ∑ x : F, if u x = 1 then f x else 0

private def firstMoment (u : F → ZMod 2) : F :=
  momentSum id u

private def thirdMoment (u : F → ZMod 2) : F :=
  momentSum (· ^ 3) u

@[simp]
private lemma momentSum_zero (f : F → F) :
    momentSum f (0 : F → ZMod 2) = 0 := by
  simp [momentSum]

private lemma momentSum_eq_sum_suppF (f : F → F) (u : F → ZMod 2) :
    momentSum f u = ∑ x ∈ suppF u, f x := by
  unfold momentSum suppF
  rw [Finset.sum_filter]

@[simp]
private lemma firstMoment_zero : firstMoment (0 : F → ZMod 2) = 0 :=
  momentSum_zero id

private lemma firstMoment_eq_sum_suppF (u : F → ZMod 2) :
    firstMoment u = ∑ x ∈ suppF u, x :=
  momentSum_eq_sum_suppF id u

@[simp]
private lemma thirdMoment_zero : thirdMoment (0 : F → ZMod 2) = 0 :=
  momentSum_zero (· ^ 3)

private lemma thirdMoment_eq_sum_suppF (u : F → ZMod 2) :
    thirdMoment u = ∑ x ∈ suppF u, x ^ 3 :=
  momentSum_eq_sum_suppF (· ^ 3) u

@[simp]
private lemma momentSum_deltaWord (f : F → F) (a : F) :
    momentSum f (deltaWord a) = f a := by
  classical
  unfold momentSum deltaWord
  have h : ∀ x : F, (if (if x = a then (1 : ZMod 2) else 0) = 1 then f x else 0) =
      if x = a then f a else 0 := by
    intro x
    by_cases hxa : x = a <;> simp [hxa]
  simp_rw [h]
  simp

@[simp]
private lemma firstMoment_deltaWord (a : F) :
    firstMoment (deltaWord a) = a :=
  momentSum_deltaWord id a

@[simp]
private lemma thirdMoment_deltaWord (a : F) :
    thirdMoment (deltaWord a) = a ^ 3 :=
  momentSum_deltaWord (· ^ 3) a

/-- Section map `σ : ZMod 2 → F → (F → ZMod 2)` for `(parityBit, firstMoment)`. -/
private noncomputable def sectionWord (p : ZMod 2) (α : F) : F → ZMod 2 :=
  (if p = 1 then deltaWord 0 else 0) + (deltaWord 0 + deltaWord α)

@[simp]
private lemma parityBit_sectionWord (p : ZMod 2) (α : F) :
    parityBit (sectionWord p α) = p := by
  unfold sectionWord
  rw [parityBit_add, parityBit_add, parityBit_deltaWord, parityBit_deltaWord]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, add_zero]
  by_cases hp : p = 1
  · subst hp; simp
  · have hp0 : p = 0 := by
      rcases Fin.exists_fin_two.mp ⟨p, rfl⟩ with h | h
      · exact h
      · exact False.elim (hp h)
    subst hp0
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp [h01]

variable (F) in
/-- The extended Hamming code `H ⊆ (F → ZMod 2)` of words with `parityBit = 0` and
`firstMoment = 0`. -/
private noncomputable def extHammingF : Finset (F → ZMod 2) := by
  classical
  exact Finset.univ.filter fun c ↦ parityBit c = 0 ∧ firstMoment c = 0

@[simp]
private lemma mem_extHammingF {c : F → ZMod 2} :
    c ∈ extHammingF F ↔ parityBit c = 0 ∧ firstMoment c = 0 := by
  unfold extHammingF
  simp

variable (F) in
/-- The Baker–van Lint–Wilson extended Preparata code on `(F → ZMod 2) × (F → ZMod 2)`. -/
private noncomputable def bvlwPairCode : Finset ((F → ZMod 2) × (F → ZMod 2)) := by
  classical
  exact Finset.univ.filter fun p ↦
    parityBit p.1 = 0 ∧ parityBit p.2 = 0 ∧
      firstMoment p.1 = firstMoment p.2 ∧
      thirdMoment p.2 = thirdMoment p.1 + (firstMoment p.1) ^ 3

@[simp]
private lemma mem_bvlwPairCode {p : (F → ZMod 2) × (F → ZMod 2)} :
    p ∈ bvlwPairCode F ↔
      parityBit p.1 = 0 ∧ parityBit p.2 = 0 ∧
        firstMoment p.1 = firstMoment p.2 ∧
        thirdMoment p.2 = thirdMoment p.1 + (firstMoment p.1) ^ 3 := by
  unfold bvlwPairCode
  simp

private lemma zero_mem_bvlwPairCode :
    ((0 : F → ZMod 2), (0 : F → ZMod 2)) ∈ bvlwPairCode F := by
  simp

variable [CharP F 2]

private lemma momentSum_add (f : F → F) (u v : F → ZMod 2) :
    momentSum f (u + v) = momentSum f u + momentSum f v := by
  unfold momentSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ zmod2_ite_add (u x) (v x) (f x)

private lemma firstMoment_add (u v : F → ZMod 2) :
    firstMoment (u + v) = firstMoment u + firstMoment v :=
  momentSum_add id u v

private lemma thirdMoment_add (u v : F → ZMod 2) :
    thirdMoment (u + v) = thirdMoment u + thirdMoment v :=
  momentSum_add (· ^ 3) u v

@[simp]
private lemma firstMoment_sectionWord (p : ZMod 2) (α : F) :
    firstMoment (sectionWord p α) = α := by
  unfold sectionWord
  rw [firstMoment_add, firstMoment_add, firstMoment_deltaWord, firstMoment_deltaWord, zero_add]
  by_cases hp : p = 1 <;> simp [hp]

@[simp]
private lemma thirdMoment_sectionWord_zero (α : F) :
    thirdMoment (sectionWord 0 α) = α ^ 3 := by
  unfold sectionWord
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [h01, thirdMoment_add]

private lemma card_extHammingF_mul :
    #(extHammingF F) * (2 * Fintype.card F) = 2 ^ Fintype.card F := by
  let _ := Classical.decEq F
  have hbij : #(extHammingF F ×ˢ (Finset.univ : Finset (ZMod 2 × F))) =
      #(Finset.univ : Finset (F → ZMod 2)) := by
    refine Finset.card_bij (fun (x : (F → ZMod 2) × (ZMod 2 × F)) _ ↦
        x.1 + sectionWord x.2.1 x.2.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rintro ⟨c₁, p₁, α₁⟩ h₁ ⟨c₂, p₂, α₂⟩ h₂ heq
      rcases Finset.mem_product.mp h₁ with ⟨hc₁, _⟩
      rcases Finset.mem_product.mp h₂ with ⟨hc₂, _⟩
      rcases mem_extHammingF.mp hc₁ with ⟨hp₁, hf₁⟩
      rcases mem_extHammingF.mp hc₂ with ⟨hp₂, hf₂⟩
      have hp_eq : p₁ = p₂ := by
        have := congrArg parityBit heq
        simpa [parityBit_add, hp₁, hp₂] using this
      have hα_eq : α₁ = α₂ := by
        have := congrArg firstMoment heq
        simpa [firstMoment_add, hf₁, hf₂] using this
      subst hp_eq hα_eq
      have hc_eq : c₁ = c₂ := by
        have := congrArg (· + sectionWord p₁ α₁) heq
        simpa [fun_zmod2_add_cancel_right] using this
      subst hc_eq
      rfl
    · intro u _
      let p := parityBit u
      let α := firstMoment u
      let c := u + sectionWord p α
      have hcH : c ∈ extHammingF F := by
        rw [mem_extHammingF]
        refine ⟨?_, ?_⟩
        · simp [c, parityBit_add, p, zmod2_add_self]
        · simp [c, firstMoment_add, α, charTwo_add_self]
      refine ⟨(c, (p, α)), Finset.mem_product.mpr ⟨hcH, Finset.mem_univ _⟩, ?_⟩
      exact fun_zmod2_add_cancel_right u (sectionWord p α)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, ZMod.card, Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card] at hbij
  exact hbij

private lemma card_bvlwPairCode_eq {k : ℕ}
    (hcard : Fintype.card F = 2 ^ (2 * k + 1)) :
    #(bvlwPairCode F) = #(extHammingF F) * #(extHammingF F) := by
  let e := (2 * (Fintype.card F - 1) + 1) / 3
  rcases cube_inv_pow_of_card_odd_pow hcard with ⟨hcube_e, he_cube⟩
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun (p : (F → ZMod 2) × (F → ZMod 2)) _ ↦
      let α := (thirdMoment p.1 + thirdMoment p.2) ^ e
      (p.1 + sectionWord 0 α, p.2 + sectionWord 0 α))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun uv huv ↦ ?_)).symm
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases mem_extHammingF.mp hp1 with ⟨hpar1, hfm1⟩
    rcases mem_extHammingF.mp hp2 with ⟨hpar2, hfm2⟩
    let α := (thirdMoment p.1 + thirdMoment p.2) ^ e
    have hα3 : α ^ 3 = thirdMoment p.1 + thirdMoment p.2 := he_cube _
    rw [mem_bvlwPairCode]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [parityBit_add, hpar1]
    · simp [parityBit_add, hpar2]
    · simp [firstMoment_add, hfm1, hfm2]
    · simp only [thirdMoment_add, thirdMoment_sectionWord_zero, firstMoment_add, hfm1, zero_add,
        firstMoment_sectionWord]
      rw [charTwo_add_cancel_right, hα3, add_comm (thirdMoment p.2), charTwo_add_cancel_right]
  · rcases Finset.mem_product.mp hp₁ with ⟨hp₁1, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hp₂1, _⟩
    rcases mem_extHammingF.mp hp₁1 with ⟨_, hfm₁1⟩
    rcases mem_extHammingF.mp hp₂1 with ⟨_, hfm₂1⟩
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp at h1 h2
    let α₁ := (thirdMoment p₁.1 + thirdMoment p₁.2) ^ e
    let α₂ := (thirdMoment p₂.1 + thirdMoment p₂.2) ^ e
    have hα : α₁ = α₂ := by
      have := congrArg firstMoment h1
      simpa [firstMoment_add, hfm₁1, hfm₂1, α₁, α₂] using this
    have hc1 : p₁.1 = p₂.1 := by
      change p₁.1 + sectionWord 0 α₁ = p₂.1 + sectionWord 0 α₂ at h1
      rw [hα] at h1
      have := congrArg (· + sectionWord 0 α₂) h1
      simpa [fun_zmod2_add_cancel_right] using this
    have hc2 : p₁.2 = p₂.2 := by
      change p₁.2 + sectionWord 0 α₁ = p₂.2 + sectionWord 0 α₂ at h2
      rw [hα] at h2
      have := congrArg (· + sectionWord 0 α₂) h2
      simpa [fun_zmod2_add_cancel_right] using this
    exact Prod.ext hc1 hc2
  · rcases mem_bvlwPairCode.mp huv with ⟨hpar1, hpar2, hfm, htm⟩
    let α := firstMoment uv.1
    let c₁ := uv.1 + sectionWord 0 α
    let c₂ := uv.2 + sectionWord 0 α
    have hc₁H : c₁ ∈ extHammingF F := by
      rw [mem_extHammingF]
      refine ⟨?_, ?_⟩
      · simp [c₁, parityBit_add, hpar1]
      · simp [c₁, firstMoment_add, α, charTwo_add_self]
    have hc₂H : c₂ ∈ extHammingF F := by
      rw [mem_extHammingF]
      refine ⟨?_, ?_⟩
      · simp [c₂, parityBit_add, hpar2]
      · simp [c₂, firstMoment_add, ← hfm, α, charTwo_add_self]
    have htm_sum : thirdMoment c₁ + thirdMoment c₂ = α ^ 3 := by
      simp only [c₁, c₂, thirdMoment_add, thirdMoment_sectionWord_zero]
      calc
        thirdMoment uv.1 + α ^ 3 + (thirdMoment uv.2 + α ^ 3)
          = thirdMoment uv.1 + thirdMoment uv.2 + (α ^ 3 + α ^ 3) := by ring
        _ = thirdMoment uv.1 + (thirdMoment uv.1 + α ^ 3) := by
          rw [charTwo_add_self, add_zero, htm]
        _ = α ^ 3 := by
          rw [← add_assoc, charTwo_add_self, zero_add]
    have hα_recover : (thirdMoment c₁ + thirdMoment c₂) ^ e = α := by
      rw [htm_sum, hcube_e]
    refine ⟨(c₁, c₂), Finset.mem_product.mpr ⟨hc₁H, hc₂H⟩, ?_⟩
    dsimp
    rw [hα_recover]
    exact Prod.ext (fun_zmod2_add_cancel_right uv.1 (sectionWord 0 α))
      (fun_zmod2_add_cancel_right uv.2 (sectionWord 0 α))

/-! #### Small-weight obstructions on `F → ZMod 2` -/

private lemma firstMoment_ne_zero_of_wtF_eq_two {w : F → ZMod 2} (hw : wtF w = 2) :
    firstMoment w ≠ 0 := by
  classical
  rcases Finset.card_eq_two.mp hw with ⟨a, b, hab, hsupp⟩
  rw [firstMoment_eq_sum_suppF, hsupp, Finset.sum_pair hab]
  exact fun h ↦ hab ((charTwo_add_eq_zero_iff a b).mp h)

private lemma exists_two_of_wtF_eq_two {w : F → ZMod 2} (hw : wtF w = 2) :
    ∃ a : F, firstMoment w ≠ 0 ∧
      thirdMoment w = a ^ 2 * firstMoment w + a * (firstMoment w) ^ 2 + (firstMoment w) ^ 3 := by
  classical
  rcases Finset.card_eq_two.mp hw with ⟨a, b, hab, hsupp⟩
  have hfm : firstMoment w = a + b := by
    rw [firstMoment_eq_sum_suppF, hsupp, Finset.sum_pair hab]
  have htm : thirdMoment w = a ^ 3 + b ^ 3 := by
    rw [thirdMoment_eq_sum_suppF, hsupp, Finset.sum_pair hab]
  let s := firstMoment w
  have hb : b = a + s := by
    dsimp [s]
    rw [hfm, ← add_assoc, charTwo_add_self, zero_add]
  refine ⟨a, firstMoment_ne_zero_of_wtF_eq_two hw, ?_⟩
  change thirdMoment w = a ^ 2 * s + a * s ^ 2 + s ^ 3
  rw [htm, hb, charTwo_cube_add]
  calc
    a ^ 3 + (a ^ 3 + a ^ 2 * s + a * s ^ 2 + s ^ 3)
      = a ^ 2 * s + a * s ^ 2 + s ^ 3 + (a ^ 3 + a ^ 3) := by ring
    _ = a ^ 2 * s + a * s ^ 2 + s ^ 3 := by rw [charTwo_add_self, add_zero]

private lemma not_firstMoment_and_thirdMoment_zero_of_wtF_eq_four
    {w : F → ZMod 2} (hw : wtF w = 4) (hfm : firstMoment w = 0) :
    thirdMoment w ≠ 0 := by
  classical
  have hpos0 : 0 < #(suppF w) := by rw [← wtF, hw]; decide
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos0
  let S₁ := (suppF w).erase a
  have haS₁ : a ∉ S₁ := Finset.notMem_erase a _
  have hS₀ : suppF w = insert a S₁ := (Finset.insert_erase ha).symm
  have hcard1 : #S₁ = 3 := by
    have := congrArg Finset.card hS₀
    rw [Finset.card_insert_of_notMem haS₁] at this
    change wtF w = #S₁ + 1 at this
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < #S₁)
  let S₂ := S₁.erase b
  have hbS₂ : b ∉ S₂ := Finset.notMem_erase b _
  have hS₁ : S₁ = insert b S₂ := (Finset.insert_erase hb).symm
  have hcard2 : #S₂ = 2 := by
    have := congrArg Finset.card hS₁
    rw [Finset.card_insert_of_notMem hbS₂] at this
    omega
  rcases Finset.card_eq_two.mp hcard2 with ⟨c, d, hcd, hS₂⟩
  have hab : a ≠ b := fun h ↦ haS₁ (h ▸ hb)
  have hac : a ≠ c := by
    intro h
    apply haS₁
    rw [h, hS₁, hS₂]
    simp
  have hbc : b ≠ c := by
    intro h
    apply hbS₂
    rw [h, hS₂]
    simp
  have hsum1 : firstMoment w = a + b + c + d := by
    rw [firstMoment_eq_sum_suppF, hS₀, Finset.sum_insert haS₁, hS₁, Finset.sum_insert hbS₂,
      hS₂, Finset.sum_pair hcd]
    ring
  have hsum3 : thirdMoment w = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
    rw [thirdMoment_eq_sum_suppF, hS₀, Finset.sum_insert haS₁, hS₁, Finset.sum_insert hbS₂,
      hS₂, Finset.sum_pair hcd]
    ring
  have hd : d = a + b + c := by
    have h0 : a + b + c + d = 0 := hsum1.symm.trans hfm
    calc
      d = a + b + c + d + (a + b + c) := by
        rw [add_comm (a + b + c) d, charTwo_add_cancel_right]
      _ = a + b + c := by rw [h0, zero_add]
  rw [hsum3, hd, charTwo_four_cubes_factor]
  have hab0 : a + b ≠ 0 := mt (charTwo_add_eq_zero_iff a b).mp hab
  have hac0 : a + c ≠ 0 := mt (charTwo_add_eq_zero_iff a c).mp hac
  have hbc0 : b + c ≠ 0 := mt (charTwo_add_eq_zero_iff b c).mp hbc
  exact mul_ne_zero (mul_ne_zero hab0 hac0) hbc0

/-- Any two distinct codewords `(u₁, v₁), (u₂, v₂) ∈ bvlwPairCode F` satisfy
`6 ≤ wtF (u₁ + u₂) + wtF (v₁ + v₂)`. -/
private lemma six_le_wtF_add_of_mem_bvlwPairCode {k : ℕ}
    (hcard : Fintype.card F = 2 ^ (2 * k + 1))
    {p₁ p₂ : (F → ZMod 2) × (F → ZMod 2)}
    (hp₁ : p₁ ∈ bvlwPairCode F) (hp₂ : p₂ ∈ bvlwPairCode F) (hne : p₁ ≠ p₂) :
    6 ≤ wtF (p₁.1 + p₂.1) + wtF (p₁.2 + p₂.2) := by
  rcases mem_bvlwPairCode.mp hp₁ with ⟨hpar₁1, hpar₁2, hfm₁, htm₁⟩
  rcases mem_bvlwPairCode.mp hp₂ with ⟨hpar₂1, hpar₂2, hfm₂, htm₂⟩
  let Δu := p₁.1 + p₂.1
  let Δv := p₁.2 + p₂.2
  have hnot_both_zero : ¬ (wtF Δu = 0 ∧ wtF Δv = 0) := by
    rintro ⟨hu0, hv0⟩
    rw [wtF_eq_zero_iff] at hu0 hv0
    have h1 : p₁.1 = p₂.1 := by
      have := congrArg (· + p₂.1) hu0
      simpa [Δu, fun_zmod2_add_cancel_right] using this
    have h2 : p₁.2 = p₂.2 := by
      have := congrArg (· + p₂.2) hv0
      simpa [Δv, fun_zmod2_add_cancel_right] using this
    exact hne (Prod.ext h1 h2)
  have heven_u : Even (wtF Δu) := by
    apply even_wtF_of_parityBit_eq_zero
    simp [Δu, parityBit_add, hpar₁1, hpar₂1]
  have heven_v : Even (wtF Δv) := by
    apply even_wtF_of_parityBit_eq_zero
    simp [Δv, parityBit_add, hpar₁2, hpar₂2]
  have hfm_eq : firstMoment Δu = firstMoment Δv := by
    simp [Δu, Δv, firstMoment_add, hfm₁, hfm₂]
  let α₁ := firstMoment p₁.1
  let α₂ := firstMoment p₂.1
  have hfm_u : firstMoment Δu = α₁ + α₂ := firstMoment_add p₁.1 p₂.1
  have htm_eq : thirdMoment Δv = thirdMoment Δu + (α₁ ^ 3 + α₂ ^ 3) := by
    calc
      thirdMoment Δv = thirdMoment p₁.2 + thirdMoment p₂.2 := thirdMoment_add _ _
      _ = (thirdMoment p₁.1 + α₁ ^ 3) + (thirdMoment p₂.1 + α₂ ^ 3) := by rw [htm₁, htm₂]
      _ = (thirdMoment p₁.1 + thirdMoment p₂.1) + (α₁ ^ 3 + α₂ ^ 3) := by ring
      _ = thirdMoment Δu + (α₁ ^ 3 + α₂ ^ 3) := by rw [← thirdMoment_add]
  by_contra hlt6
  change ¬ 6 ≤ wtF Δu + wtF Δv at hlt6
  rcases heven_u with ⟨ku, hku⟩
  rcases heven_v with ⟨kv, hkv⟩
  have hcases : (wtF Δu = 2 ∧ wtF Δv = 0) ∨ (wtF Δu = 0 ∧ wtF Δv = 2) ∨
      (wtF Δu = 4 ∧ wtF Δv = 0) ∨ (wtF Δu = 0 ∧ wtF Δv = 4) ∨
      (wtF Δu = 2 ∧ wtF Δv = 2) := by
    omega
  rcases hcases with ⟨hu2, hv0⟩ | ⟨hu0, hv2⟩ | ⟨hu4, hv0⟩ | ⟨hu0, hv4⟩ | ⟨hu2, hv2⟩
  · have hdv : Δv = 0 := wtF_eq_zero_iff.mp hv0
    have hfm0 : firstMoment Δu = 0 := by rw [hfm_eq, hdv, firstMoment_zero]
    exact firstMoment_ne_zero_of_wtF_eq_two hu2 hfm0
  · have hdu : Δu = 0 := wtF_eq_zero_iff.mp hu0
    have hfm0 : firstMoment Δv = 0 := by rw [← hfm_eq, hdu, firstMoment_zero]
    exact firstMoment_ne_zero_of_wtF_eq_two hv2 hfm0
  · have hdv : Δv = 0 := wtF_eq_zero_iff.mp hv0
    have hfm0 : firstMoment Δu = 0 := by rw [hfm_eq, hdv, firstMoment_zero]
    have hα : α₁ = α₂ := (charTwo_add_eq_zero_iff α₁ α₂).mp (hfm_u.symm.trans hfm0)
    have htm0 : thirdMoment Δu = 0 := by
      have := htm_eq
      rw [hdv, thirdMoment_zero, hα, charTwo_add_self, add_zero] at this
      exact this.symm
    exact not_firstMoment_and_thirdMoment_zero_of_wtF_eq_four hu4 hfm0 htm0
  · have hdu : Δu = 0 := wtF_eq_zero_iff.mp hu0
    have hfm0 : firstMoment Δv = 0 := by rw [← hfm_eq, hdu, firstMoment_zero]
    have hα : α₁ = α₂ := by
      apply (charTwo_add_eq_zero_iff α₁ α₂).mp
      rw [← hfm_u, hdu, firstMoment_zero]
    have htm0 : thirdMoment Δv = 0 := by
      rw [htm_eq, hdu, thirdMoment_zero, hα, charTwo_add_self, add_zero]
    exact not_firstMoment_and_thirdMoment_zero_of_wtF_eq_four hv4 hfm0 htm0
  · rcases exists_two_of_wtF_eq_two hu2 with ⟨a, hs_ne, htmu⟩
    rcases exists_two_of_wtF_eq_two hv2 with ⟨c, _, htmv⟩
    let s := firstMoment Δu
    rw [← hfm_eq] at htmv
    change thirdMoment Δu = a ^ 2 * s + a * s ^ 2 + s ^ 3 at htmu
    change thirdMoment Δv = c ^ 2 * s + c * s ^ 2 + s ^ 3 at htmv
    have hα2 : α₂ = α₁ + s := by
      change α₂ = α₁ + firstMoment Δu
      rw [hfm_u, ← add_assoc, charTwo_add_self, zero_add]
    have hα_cubes : α₁ ^ 3 + α₂ ^ 3 = α₁ ^ 2 * s + α₁ * s ^ 2 + s ^ 3 := by
      rw [hα2, charTwo_cube_add]
      calc
        α₁ ^ 3 + (α₁ ^ 3 + α₁ ^ 2 * s + α₁ * s ^ 2 + s ^ 3)
          = α₁ ^ 2 * s + α₁ * s ^ 2 + s ^ 3 + (α₁ ^ 3 + α₁ ^ 3) := by ring
        _ = α₁ ^ 2 * s + α₁ * s ^ 2 + s ^ 3 := by rw [charTwo_add_self, add_zero]
    let w := a + c + α₁
    have hpoly : w ^ 2 * s + w * s ^ 2 = s ^ 3 := by
      have hw2 : w ^ 2 = a ^ 2 + c ^ 2 + α₁ ^ 2 := by
        dsimp [w]
        rw [charTwo_sq_add, charTwo_sq_add]
      calc
        w ^ 2 * s + w * s ^ 2
          = (a ^ 2 + c ^ 2 + α₁ ^ 2) * s + (a + c + α₁) * s ^ 2 + (s ^ 3 + s ^ 3) := by
            rw [hw2, charTwo_add_self, add_zero]
        _ = ((a ^ 2 * s + a * s ^ 2 + s ^ 3) + (α₁ ^ 2 * s + α₁ * s ^ 2 + s ^ 3)) +
              (c ^ 2 * s + c * s ^ 2) := by ring
        _ = (thirdMoment Δu + (α₁ ^ 3 + α₂ ^ 3)) + (c ^ 2 * s + c * s ^ 2) := by
          rw [← htmu, ← hα_cubes]
        _ = (c ^ 2 * s + c * s ^ 2 + s ^ 3) + (c ^ 2 * s + c * s ^ 2) := by
          rw [← htm_eq, htmv]
        _ = s ^ 3 + ((c ^ 2 * s + c * s ^ 2) + (c ^ 2 * s + c * s ^ 2)) := by ring
        _ = s ^ 3 := by rw [charTwo_add_self, add_zero]
    let z := w / s
    have hz : z ^ 2 + z = 1 := by
      dsimp [z]
      have hs3_ne : s ^ 3 ≠ 0 := pow_ne_zero 3 hs_ne
      calc
        (w / s) ^ 2 + w / s = (w ^ 2 * s + w * s ^ 2) / s ^ 3 := by
          field_simp [hs_ne]
        _ = s ^ 3 / s ^ 3 := by rw [hpoly]
        _ = 1 := div_self hs3_ne
    exact sq_add_self_ne_one_of_card_odd_pow hcard z hz

end BVLWConstruction

/-! #### Reindexing `(F → ZMod 2) × (F → ZMod 2)` to `BinaryWord n` -/

section ReindexPair

variable {F : Type*}

private def pairToBinaryWord {n : ℕ} (e : Fin n ≃ F ⊕ F)
    (p : (F → ZMod 2) × (F → ZMod 2)) : BinaryWord n :=
  fun i ↦ Sum.elim p.1 p.2 (e i)

private lemma pairToBinaryWord_zero {n : ℕ} (e : Fin n ≃ F ⊕ F) :
    pairToBinaryWord e ((0 : F → ZMod 2), (0 : F → ZMod 2)) = 0 := by
  ext i
  rcases h : e i with x | y <;> simp [pairToBinaryWord, h]

private lemma pairToBinaryWord_injective {n : ℕ} (e : Fin n ≃ F ⊕ F) :
    Function.Injective (pairToBinaryWord (F := F) e) := by
  intro p₁ p₂ h
  refine Prod.ext (funext fun x ↦ ?_) (funext fun y ↦ ?_)
  · have := congrFun h (e.symm (Sum.inl x))
    simpa [pairToBinaryWord] using this
  · have := congrFun h (e.symm (Sum.inr y))
    simpa [pairToBinaryWord] using this

private lemma hammingDist_pairToBinaryWord [Fintype F]
    {n : ℕ} (e : Fin n ≃ F ⊕ F)
    (p₁ p₂ : (F → ZMod 2) × (F → ZMod 2)) :
    hammingDist (pairToBinaryWord e p₁) (pairToBinaryWord e p₂) =
      wtF (p₁.1 + p₂.1) + wtF (p₁.2 + p₂.2) := by
  have h1 : hammingDist (pairToBinaryWord e p₁) (pairToBinaryWord e p₂) =
      #(Finset.univ.filter fun z : F ⊕ F ↦ Sum.elim p₁.1 p₁.2 z ≠ Sum.elim p₂.1 p₂.2 z) := by
    unfold hammingDist pairToBinaryWord
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ e.injective h)
      (fun z hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩)
    · simpa using (Finset.mem_filter.mp hi).2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
      exact (Finset.mem_filter.mp hz).2
  rw [h1]
  have hsum : #(Finset.univ.filter fun z : F ⊕ F ↦ Sum.elim p₁.1 p₁.2 z ≠ Sum.elim p₂.1 p₂.2 z) =
      #(Finset.univ.filter fun x : F ↦ p₁.1 x ≠ p₂.1 x) +
        #(Finset.univ.filter fun y : F ↦ p₁.2 y ≠ p₂.2 y) := by
    simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  rw [hsum]
  have hne_iff : ∀ (u v : F → ZMod 2) (x : F), (u x ≠ v x) ↔ (u + v) x = 1 :=
    fun u v x ↦ zmod2_ne_iff_add_eq_one (u x) (v x)
  congr 1 <;>
    · unfold wtF suppF
      congr 1
      ext x
      simp [hne_iff]

end ReindexPair

/-! ### 3. Existence and Definitions of Preparata and Punctured Preparata Codes -/

section PreparataDefinitions

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma two_mul_add_one_le_two_pow {m : ℕ} (hm4 : 4 ≤ m) : 2 * m + 1 ≤ 2 ^ m := by
  induction m, hm4 using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    linarith

/-- **Baker–van Lint–Wilson Existence Theorem for Extended Preparata Codes**: for every even
`m ≥ 4` and `n = 2 ^ m`, there exists a reduced binary code `C ⊆ E^n` with minimum Hamming distance
`6` and cardinality `2 ^ (n - 2 * m)`. -/
theorem exists_preparataCode_of_even {m n : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hn : n = 2 ^ m) :
    ∃ C : Finset (BinaryWord n),
      IsReducedCode C ∧ (C : Set (BinaryWord n)).hammingMinDist = 6 ∧
        C.card = 2 ^ (n - 2 * m) := by
  rcases hm with ⟨k₀, rfl⟩
  have hk₀ : 2 ≤ k₀ := by omega
  obtain ⟨k, rfl⟩ : ∃ k, k₀ = k + 1 := ⟨k₀ - 1, by omega⟩
  have hm_eq : k + 1 + (k + 1) = 2 * k + 2 := by ring
  let F := GaloisField 2 (2 * k + 1)
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ (2 * k + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (2 * k + 1) (by omega)
  have hcard_sum : Fintype.card (Fin n) = Fintype.card (F ⊕ F) := by
    rw [Fintype.card_fin, Fintype.card_sum, hcardF, hn, hm_eq]
    ring
  let e : Fin n ≃ F ⊕ F := Fintype.equivOfCardEq hcard_sum
  let C : Finset (BinaryWord n) := (bvlwPairCode F).image (pairToBinaryWord e)
  have hred : IsReducedCode C := by
    rw [isReducedCode_iff]
    exact Finset.mem_image.mpr ⟨(0, 0), zero_mem_bvlwPairCode, pairToBinaryWord_zero e⟩
  have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨p₂, hp₂, rfl⟩
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hxy (h ▸ rfl)
    rw [hammingDist_pairToBinaryWord]
    exact six_le_wtF_add_of_mem_bvlwPairCode hcardF hp₁ hp₂ hp_ne
  have hcardC : C.card = 2 ^ (n - 2 * (k + 1 + (k + 1))) := by
    have h1 : C.card = #(bvlwPairCode F) :=
      Finset.card_image_of_injective _ (pairToBinaryWord_injective e)
    rw [h1, card_bvlwPairCode_eq hcardF]
    have hH := card_extHammingF_mul (F := F)
    rw [hcardF] at hH
    have h2F : 2 * 2 ^ (2 * k + 1) = 2 ^ (2 * k + 2) := by ring
    rw [h2F] at hH
    have hsq : #(extHammingF F) * #(extHammingF F) * 2 ^ (2 * (2 * k + 2)) = 2 ^ n := by
      calc
        #(extHammingF F) * #(extHammingF F) * 2 ^ (2 * (2 * k + 2))
          = (#(extHammingF F) * 2 ^ (2 * k + 2)) *
              (#(extHammingF F) * 2 ^ (2 * k + 2)) := by ring
        _ = 2 ^ (2 ^ (2 * k + 1)) * 2 ^ (2 ^ (2 * k + 1)) := by rw [hH]
        _ = 2 ^ (2 ^ (2 * k + 1) + 2 ^ (2 * k + 1)) := (pow_add 2 _ _).symm
        _ = 2 ^ n := by
          congr 1
          rw [hn, hm_eq]
          ring
    have h2m_le : 2 * (k + 1 + (k + 1)) ≤ n := by
      rw [hn]
      exact two_mul_le_two_pow hm4
    have hpow_split : 2 ^ n =
        2 ^ (n - 2 * (k + 1 + (k + 1))) * 2 ^ (2 * (2 * k + 2)) := by
      rw [← hm_eq, ← pow_add, Nat.sub_add_cancel h2m_le]
    rw [hpow_split] at hsq
    exact (Nat.mul_left_inj (by positivity : 2 ^ (2 * (2 * k + 2)) ≠ 0)).mp hsq
  have hdes := isTDesign_weightSupportBlocks_six_of_card_eq ⟨k + 1, rfl⟩ hm4 hn hred hdist hcardC
  have hn16 : 16 ≤ n := by
    rw [hn]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hm4
  let T : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  have hT3 : #T = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff])]
  have hpos_l : 0 < (n - 4) / 3 := by omega
  have hfilter_card := hdes.card_filter_subset_eq hT3
  have hne_blocks : ((weightSupportBlocks C 6).filter (T ⊆ ·)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨β, hβ⟩ := hne_blocks
  rcases mem_weightSupportBlocks.mp (Finset.mem_filter.mp hβ).1 with ⟨c, hcW, _⟩
  rcases mem_weightSubcode.mp hcW with ⟨hcC, hwc⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hwc
  have hd_eq6 : (C : Set (BinaryWord n)).hammingMinDist = 6 := by
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinDist_le (C := (C : Set (BinaryWord n)))
        (isReducedCode_iff.mp hred) hcC hc0.symm
      simpa [hammingDist_zero_left, hwc] using hle
    · rw [Set.le_hammingMinDist_iff ⟨0, isReducedCode_iff.mp hred, c, hcC, hc0.symm⟩]
      intro x hx y hy hxy
      exact hdist x hx y hy hxy
  exact ⟨C, hred, hd_eq6, hcardC⟩

/-- **Existence of Punctured Preparata Codes**: for every even `m ≥ 4` and `n = 2 ^ m - 1`, there
exists a reduced binary code `P ⊆ E^n` with minimum Hamming distance `5` and cardinality
`2 ^ (n + 1 - 2 * m)`. -/
theorem exists_puncturedPreparataCode_of_even {m n : ℕ}
    (hm : Even m) (hm4 : 4 ≤ m) (hn : n = 2 ^ m - 1) :
    ∃ P : Finset (BinaryWord n),
      IsReducedCode P ∧ (P : Set (BinaryWord n)).hammingMinDist = 5 ∧
        P.card = 2 ^ (n + 1 - 2 * m) := by
  have hn1 : n + 1 = 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  obtain ⟨C, hredC, hdC, hcardC⟩ := exists_preparataCode_of_even hm hm4 hn1
  have hdistC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y := by
    intro x hx y hy hxy
    rw [← hdC]
    exact Set.hammingMinDist_le hx hy hxy
  let p : Fin (n + 1) := 0
  let P := punctureCodeAt p C
  have hredP : IsReducedCode P := hredC.punctureCodeAt p
  have hdistP := five_le_dist_punctureCodeAt_of_six_le_dist p hdistC
  have hcardP : P.card = 2 ^ (n + 1 - 2 * m) := by
    rw [card_punctureCodeAt_eq_of_two_le_dist p fun x hx y hy hxy ↦
      le_trans (by decide) (hdistC x hx y hy hxy), hcardC]
  have hdes := isTDesign_weightSupportBlocks_five_of_card_eq hm hm4 hn hredP hdistP hcardP
  rcases punctured_length_props hm hm4 hn with ⟨hn15, _, _, hpos_l⟩
  let T : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hT2 : #T = 2 := Finset.card_pair (by simp [Fin.ext_iff])
  have hfilter_card := hdes.card_filter_subset_eq hT2
  obtain ⟨β, hβ⟩ := Finset.card_pos.mp (by omega : 0 < #((weightSupportBlocks P 5).filter (T ⊆ ·)))
  rcases mem_weightSupportBlocks.mp (Finset.mem_filter.mp hβ).1 with ⟨c, hcW, _⟩
  rcases mem_weightSubcode.mp hcW with ⟨hcP, hwc⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hwc
  have hdP : (P : Set (BinaryWord n)).hammingMinDist = 5 := by
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinDist_le (C := (P : Set (BinaryWord n)))
        (isReducedCode_iff.mp hredP) hcP hc0.symm
      simpa [hammingDist_zero_left, hwc] using hle
    · rw [Set.le_hammingMinDist_iff ⟨0, isReducedCode_iff.mp hredP, c, hcP, hc0.symm⟩]
      intro x hx y hy hxy
      exact hdistP x hx y hy hxy
  exact ⟨P, hredP, hdP, hcardP⟩

private lemma pow_two_inj {a b : ℕ} (h : 2 ^ a = 2 ^ b) : a = b :=
  le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.le)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.symm.le)

private lemma pairwise_dist_of_hammingMinDist_eq {n d : ℕ} {C : Finset (BinaryWord n)}
    (hd : (C : Set (BinaryWord n)).hammingMinDist = d) :
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  intro x hx y hy hxy
  rw [← hd]
  exact Set.hammingMinDist_le hx hy hxy

/-- A binary code `C ⊆ E^n` is a **Preparata code** (`main.tex` line 174) if `n = 2 ^ m` for some
even `m ≥ 4`, `C` has minimum Hamming distance `6`, and `C` has maximum cardinality among all
codes of length `n` and minimum Hamming distance `6`. -/
def IsPreparataCode {n : ℕ} (C : Finset (BinaryWord n)) : Prop :=
  (∃ m : ℕ, Even m ∧ 4 ≤ m ∧ n = 2 ^ m) ∧
    (C : Set (BinaryWord n)).hammingMinDist = 6 ∧
    ∀ C' : Finset (BinaryWord n), (C' : Set (BinaryWord n)).hammingMinDist = 6 →
      C'.card ≤ C.card

/-- Definitional expansion of `IsPreparataCode`. -/
theorem isPreparataCode_def {n : ℕ} (C : Finset (BinaryWord n)) :
    IsPreparataCode C ↔
      (∃ m : ℕ, Even m ∧ 4 ≤ m ∧ n = 2 ^ m) ∧
        (C : Set (BinaryWord n)).hammingMinDist = 6 ∧
        ∀ C' : Finset (BinaryWord n), (C' : Set (BinaryWord n)).hammingMinDist = 6 →
          C'.card ≤ C.card := Iff.rfl

/-- Characterization of `IsPreparataCode`. -/
theorem isPreparataCode_iff {n : ℕ} {C : Finset (BinaryWord n)} :
    IsPreparataCode C ↔
      (∃ m : ℕ, Even m ∧ 4 ≤ m ∧ n = 2 ^ m) ∧
        (C : Set (BinaryWord n)).hammingMinDist = 6 ∧
        ∀ C' : Finset (BinaryWord n), (C' : Set (BinaryWord n)).hammingMinDist = 6 →
          C'.card ≤ C.card := Iff.rfl

/-- Parameter witness for a Preparata code. -/
theorem IsPreparataCode.exists_params {n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) : ∃ m : ℕ, Even m ∧ 4 ≤ m ∧ n = 2 ^ m :=
  hC.1

/-- Every Preparata code has minimum Hamming distance `6`. -/
theorem IsPreparataCode.hammingMinDist_eq {n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) : (C : Set (BinaryWord n)).hammingMinDist = 6 :=
  hC.2.1

/-- Distinct codewords of a Preparata code are at Hamming distance at least `6`. -/
theorem IsPreparataCode.le_hammingDist {n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) {x y : BinaryWord n} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    6 ≤ hammingDist x y :=
  pairwise_dist_of_hammingMinDist_eq hC.hammingMinDist_eq x hx y hy hxy

/-- Every code of length `n` with minimum distance `6` has cardinality at most `C.card` for any
Preparata code `C` of length `n`. -/
theorem IsPreparataCode.card_le {n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) {C' : Finset (BinaryWord n)}
    (hd' : (C' : Set (BinaryWord n)).hammingMinDist = 6) : C'.card ≤ C.card :=
  hC.2.2 C' hd'

/-- A binary code `C ⊆ E^n` is a Preparata code if and only if `n = 2 ^ m` for some even `m ≥ 4`,
`C` has minimum distance `6`, and `C.card = 2 ^ (n - 2 * m)`. -/
theorem isPreparataCode_iff_card_eq {n : ℕ} {C : Finset (BinaryWord n)} :
    IsPreparataCode C ↔
      ∃ m : ℕ, Even m ∧ 4 ≤ m ∧ n = 2 ^ m ∧
        (C : Set (BinaryWord n)).hammingMinDist = 6 ∧ C.card = 2 ^ (n - 2 * m) := by
  refine ⟨fun ⟨⟨m, hm, hm4, hn⟩, hd, hmax⟩ ↦ ⟨m, hm, hm4, hn, hd, ?_⟩,
    fun ⟨m, hm, hm4, hn, hd, hcard⟩ ↦ ⟨⟨m, hm, hm4, hn⟩, hd, fun C' hd' ↦ ?_⟩⟩
  · obtain ⟨C₀, _, hd₀, hcard₀⟩ := exists_preparataCode_of_even hm hm4 hn
    exact le_antisymm (card_le_preparata_bound hm hm4 hn (pairwise_dist_of_hammingMinDist_eq hd))
      (hcard₀ ▸ hmax C₀ hd₀)
  · rw [hcard]
    exact card_le_preparata_bound hm hm4 hn (pairwise_dist_of_hammingMinDist_eq hd')

/-- Specialization of `isPreparataCode_iff_card_eq` when `n = 2 ^ m` (`Even m`, `4 ≤ m`) is
given. -/
theorem isPreparataCode_iff_card_eq_of_eq {m n : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hn : n = 2 ^ m) {C : Finset (BinaryWord n)} :
    IsPreparataCode C ↔
      (C : Set (BinaryWord n)).hammingMinDist = 6 ∧ C.card = 2 ^ (n - 2 * m) := by
  rw [isPreparataCode_iff_card_eq]
  refine ⟨?_, fun ⟨hd, hcard⟩ ↦ ⟨m, hm, hm4, hn, hd, hcard⟩⟩
  rintro ⟨m', _, _, hn', hd, hcard⟩
  have hm_eq : m' = m := pow_two_inj (hn'.symm.trans hn)
  subst hm_eq
  exact ⟨hd, hcard⟩

/-- Cardinality of a Preparata code of length `n = 2 ^ m`. -/
theorem IsPreparataCode.card_eq {m n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (hn : n = 2 ^ m) : C.card = 2 ^ (n - 2 * m) := by
  rcases isPreparataCode_iff_card_eq.mp hC with ⟨m', _, _, hn', _, hcard⟩
  have hm_eq : m' = m := pow_two_inj (hn'.symm.trans hn)
  subst hm_eq
  exact hcard

/-- Every Preparata code has cardinality at least `2` (in particular, is nonempty). -/
theorem IsPreparataCode.two_le_card {n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) : 2 ≤ C.card := by
  rcases isPreparataCode_iff_card_eq.mp hC with ⟨m, _, hm4, hn, _, hcard⟩
  rw [hcard]
  have h2m : 2 * m + 1 ≤ n := hn ▸ two_mul_add_one_le_two_pow hm4
  have : 2 ^ 1 ≤ 2 ^ (n - 2 * m) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  simpa using this

/-- Translating a binary code by `c₀ : BinaryWord n` preserves its cardinality and minimum
distance. -/
theorem hammingMinDist_translate {n : ℕ} (C : Finset (BinaryWord n)) (c₀ : BinaryWord n) :
    ((C.image (· + c₀) : Finset (BinaryWord n)) : Set (BinaryWord n)).hammingMinDist =
      (C : Set (BinaryWord n)).hammingMinDist := by
  rw [Finset.coe_image]
  exact Set.hammingMinDist_image (· + c₀) fun x _ y _ _ ↦ hammingDist_add_right x y c₀

/-- Translating a Preparata code by any vector `c₀ : BinaryWord n` yields a Preparata code. -/
theorem IsPreparataCode.translate {n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (c₀ : BinaryWord n) :
    IsPreparataCode (C.image (· + c₀)) := by
  rw [isPreparataCode_iff_card_eq] at hC ⊢
  rcases hC with ⟨m, hm, hm4, hn, hd, hcard⟩
  refine ⟨m, hm, hm4, hn, ?_, ?_⟩
  · rw [hammingMinDist_translate, hd]
  · rw [Finset.card_image_of_injective _ (add_left_injective c₀), hcard]

/-- **Lemma 5** (`main.tex` line 402): The words of weight `6` in a reduced Preparata code `C^n`
form a `3`-(n, 6, (n - 4) / 3)-design. -/
theorem lemma5_preparata_weightSix_isTDesign {n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (hred : IsReducedCode C) :
    (weightSupportBlocks C 6).IsTDesign 3 n 6 ((n - 4) / 3) := by
  rcases isPreparataCode_iff_card_eq.mp hC with ⟨m, hm, hm4, hn, hd, hcard⟩
  exact isTDesign_weightSupportBlocks_six_of_card_eq hm hm4 hn hred
    (pairwise_dist_of_hammingMinDist_eq hd) hcard

/-- Corollary form of **Lemma 5**: a reduced Preparata code `C^n` contains a
`3`-(n, 6, (n - 4) / 3)-design in its weight-`6` words. -/
theorem lemma5_preparata_containsTDesign {n : ℕ} {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (hred : IsReducedCode C) :
    ContainsTDesign 3 n 6 ((n - 4) / 3) C := by
  rcases hC.exists_params with ⟨_, _, hm4, hn⟩
  have hn16 : 16 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm4
  exact containsTDesign_of_weightSupportBlocks (by decide) (by omega)
    (lemma5_preparata_weightSix_isTDesign hC hred)

/-- A binary code `P ⊆ E^n` is a **punctured Preparata code** (`main.tex` line 175) if it is
obtained from a Preparata code `C ⊆ E^{n+1}` by deleting one coordinate `p : Fin (n + 1)`. -/
def IsPuncturedPreparataCode {n : ℕ} (P : Finset (BinaryWord n)) : Prop :=
  ∃ (C : Finset (BinaryWord (n + 1))) (p : Fin (n + 1)),
    IsPreparataCode C ∧ P = punctureCodeAt p C

/-- Definitional expansion of `IsPuncturedPreparataCode`. -/
theorem isPuncturedPreparataCode_def {n : ℕ} (P : Finset (BinaryWord n)) :
    IsPuncturedPreparataCode P ↔
      ∃ (C : Finset (BinaryWord (n + 1))) (p : Fin (n + 1)),
        IsPreparataCode C ∧ P = punctureCodeAt p C := Iff.rfl

/-- Characterization of `IsPuncturedPreparataCode`. -/
theorem isPuncturedPreparataCode_iff {n : ℕ} {P : Finset (BinaryWord n)} :
    IsPuncturedPreparataCode P ↔
      ∃ (C : Finset (BinaryWord (n + 1))) (p : Fin (n + 1)),
        IsPreparataCode C ∧ P = punctureCodeAt p C := Iff.rfl

/-- A binary code `P ⊆ E^n` is a punctured Preparata code if and only if `n = 2 ^ m - 1` for some
even `m ≥ 4`, `P` has minimum Hamming distance `5`, and `P` has maximum cardinality among all
codes of length `n` and minimum Hamming distance `5`. -/
theorem isPuncturedPreparataCode_iff_maximal {n : ℕ} {P : Finset (BinaryWord n)} :
    IsPuncturedPreparataCode P ↔
      (∃ m : ℕ, Even m ∧ 4 ≤ m ∧ n = 2 ^ m - 1) ∧
        (P : Set (BinaryWord n)).hammingMinDist = 5 ∧
        ∀ P' : Finset (BinaryWord n), (P' : Set (BinaryWord n)).hammingMinDist = 5 →
          P'.card ≤ P.card := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, p, hC, rfl⟩
    rcases isPreparataCode_iff_card_eq.mp hC with ⟨m, hm, hm4, hnC, hdC, hcardC⟩
    have hnP : n = 2 ^ m - 1 := by omega
    rcases punctured_length_props hm hm4 hnP with ⟨hn15, _, _, hpos_l⟩
    have hdistC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y :=
      pairwise_dist_of_hammingMinDist_eq hdC
    have hdistP : ∀ u ∈ punctureCodeAt p C, ∀ v ∈ punctureCodeAt p C, u ≠ v → 5 ≤ hammingDist u v :=
      five_le_dist_punctureCodeAt_of_six_le_dist p hdistC
    have hneC : C.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hC.two_le_card)
    obtain ⟨c₀, hc₀⟩ := hneC
    let C₀ := C.image (· + c₀)
    have hC₀ : IsPreparataCode C₀ := hC.translate c₀
    have hred₀ : IsReducedCode C₀ := by
      rw [isReducedCode_iff, Finset.mem_image]
      exact ⟨c₀, hc₀, binaryWord_add_self c₀⟩
    have hdes₀ := lemma5_preparata_weightSix_isTDesign hC₀ hred₀
    have hcard_erase : 2 ≤ (Finset.univ.erase p : Finset (Fin (n + 1))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hS_sub, hS2⟩ := Finset.exists_subset_card_eq hcard_erase
    have hpS : p ∉ S := fun hp ↦ (Finset.mem_erase.mp (hS_sub hp)).1 rfl
    let T : Finset (Fin (n + 1)) := insert p S
    have hT3 : #T = 3 := by rw [Finset.card_insert_of_notMem hpS, hS2]
    have hfilter_card : #((weightSupportBlocks C₀ 6).filter (T ⊆ ·)) = (n + 1 - 4) / 3 :=
      hdes₀.card_filter_subset_eq hT3
    have hfilter_pos : 0 < #((weightSupportBlocks C₀ 6).filter (T ⊆ ·)) := by
      rw [hfilter_card]
      omega
    obtain ⟨β, hβ⟩ := Finset.card_pos.mp hfilter_pos
    rcases Finset.mem_filter.mp hβ with ⟨hβW, hTβ⟩
    rcases mem_weightSupportBlocks.mp hβW with ⟨x, hxW, hsupp⟩
    rcases mem_weightSubcode.mp hxW with ⟨hxC₀, hwx6⟩
    have hpx1 : x p = 1 := by
      have hpβ : p ∈ β := hTβ (Finset.mem_insert_self p S)
      exact mem_wordSupport_iff_eq_one.mp (hsupp ▸ hpβ)
    let P₀ := punctureCodeAt p C₀
    have hP₀_eq : P₀ = (punctureCodeAt p C).image (· + punctureWordAt p c₀) :=
      punctureCodeAt_translate p C c₀
    have hredP₀ : IsReducedCode P₀ := (isReducedCode_iff.mpr (by
      rw [Finset.mem_image]; exact ⟨c₀, hc₀, binaryWord_add_self c₀⟩)).punctureCodeAt p
    have hu_mem : punctureWordAt p x ∈ P₀ := mem_punctureCodeAt.mpr ⟨x, hxC₀, rfl⟩
    have hu_norm : hammingNorm (punctureWordAt p x) = 5 := by
      have hsplit := hammingNorm_eq_hammingNorm_punctureWordAt_add p x
      simp only [hpx1, ↓reduceIte] at hsplit
      omega
    have hu_ne0 : punctureWordAt p x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hu_norm
      omega
    have hdistP₀ : ∀ u ∈ P₀, ∀ v ∈ P₀, u ≠ v → 5 ≤ hammingDist u v := by
      intro u hu v hv huv
      rw [hP₀_eq] at hu hv
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      rw [hammingDist_add_right]
      exact hdistP a ha b hb (fun h ↦ huv (h ▸ rfl))
    have hdP₀ : (P₀ : Set (BinaryWord n)).hammingMinDist = 5 := by
      refine le_antisymm ?_ ?_
      · have hle := Set.hammingMinDist_le (C := (P₀ : Set (BinaryWord n)))
          (isReducedCode_iff.mp hredP₀) hu_mem hu_ne0.symm
        simpa [hammingDist_zero_left, hu_norm] using hle
      · rw [Set.le_hammingMinDist_iff
          ⟨0, isReducedCode_iff.mp hredP₀, punctureWordAt p x, hu_mem, hu_ne0.symm⟩]
        exact hdistP₀
    have hdP : (punctureCodeAt p C : Set (BinaryWord n)).hammingMinDist = 5 := by
      rwa [← hammingMinDist_translate (punctureCodeAt p C) (punctureWordAt p c₀), ← hP₀_eq]
    have hcardP : (punctureCodeAt p C).card = 2 ^ (n + 1 - 2 * m) := by
      rw [card_punctureCodeAt_eq_of_two_le_dist p fun x hx y hy hxy ↦
        le_trans (by decide) (hdistC x hx y hy hxy), hcardC]
    refine ⟨⟨m, hm, hm4, hnP⟩, hdP, fun P' hd' ↦ ?_⟩
    rw [hcardP]
    exact card_le_puncturedPreparata_bound hm hm4 hnP (pairwise_dist_of_hammingMinDist_eq hd')
  · rintro ⟨⟨m, hm, hm4, hnP⟩, hdP, hmax⟩
    have hnC : n + 1 = 2 ^ m := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    obtain ⟨P₀, _, hd₀, hcard₀⟩ := exists_puncturedPreparataCode_of_even hm hm4 hnP
    have hcardP : P.card = 2 ^ (n + 1 - 2 * m) :=
      le_antisymm
        (card_le_puncturedPreparata_bound hm hm4 hnP (pairwise_dist_of_hammingMinDist_eq hdP))
        (hcard₀ ▸ hmax P₀ hd₀)
    let C := extendParityCode 0 P
    have hdistP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y :=
      pairwise_dist_of_hammingMinDist_eq hdP
    have hdistC := six_le_dist_extendParityCode_of_five_le_dist 0 hdistP
    have hPnontriv : (P : Set (BinaryWord n)).Nontrivial :=
      Set.hammingMinDist_pos_iff.mp (by rw [hdP]; decide)
    obtain ⟨x, hxP, y, hyP, hxy, hdxy⟩ := Set.exists_hammingDist_eq_hammingMinDist hPnontriv
    rw [hdP] at hdxy
    let u := extendParityWord 0 x
    let v := extendParityWord 0 y
    have huC : u ∈ C := mem_extendParityCode.mpr ⟨x, hxP, rfl⟩
    have hvC : v ∈ C := mem_extendParityCode.mpr ⟨y, hyP, rfl⟩
    have huv : u ≠ v := by
      intro h
      apply hxy
      have := congrArg (punctureWordAt (Fin.last n)) h
      simpa [u, v] using this
    have hduv_le6 : hammingDist u v ≤ 6 := by
      have hsplit := hammingDist_eq_hammingDist_punctureWordAt_add (Fin.last n) u v
      rw [show punctureWordAt (Fin.last n) u = x from punctureWordAt_last_extendParityWord 0 x,
        show punctureWordAt (Fin.last n) v = y from punctureWordAt_last_extendParityWord 0 y,
        hdxy] at hsplit
      by_cases hlast : u (Fin.last n) = v (Fin.last n) <;> simp [hlast] at hsplit <;> omega
    have hdC : (C : Set (BinaryWord (n + 1))).hammingMinDist = 6 := by
      refine le_antisymm ?_ ?_
      · exact (Set.hammingMinDist_le huC hvC huv).trans hduv_le6
      · rw [Set.le_hammingMinDist_iff ⟨u, huC, v, hvC, huv⟩]
        exact hdistC
    have hcardC : C.card = 2 ^ (n + 1 - 2 * m) := by
      rw [card_extendParityCode, hcardP]
    have hC : IsPreparataCode C :=
      (isPreparataCode_iff_card_eq_of_eq hm hm4 hnC).mpr ⟨hdC, hcardC⟩
    exact ⟨C, Fin.last n, hC, (punctureCodeAt_last_extendParityCode 0 P).symm⟩

/-- A binary code `P ⊆ E^n` is a punctured Preparata code if and only if `n = 2 ^ m - 1` for some
even `m ≥ 4`, `P` has minimum distance `5`, and `P.card = 2 ^ (n + 1 - 2 * m)`. -/
theorem isPuncturedPreparataCode_iff_card_eq {n : ℕ} {P : Finset (BinaryWord n)} :
    IsPuncturedPreparataCode P ↔
      ∃ m : ℕ, Even m ∧ 4 ≤ m ∧ n = 2 ^ m - 1 ∧
        (P : Set (BinaryWord n)).hammingMinDist = 5 ∧ P.card = 2 ^ (n + 1 - 2 * m) := by
  rw [isPuncturedPreparataCode_iff_maximal]
  refine ⟨fun ⟨⟨m, hm, hm4, hn⟩, hd, hmax⟩ ↦ ⟨m, hm, hm4, hn, hd, ?_⟩,
    fun ⟨m, hm, hm4, hn, hd, hcard⟩ ↦ ⟨⟨m, hm, hm4, hn⟩, hd, fun P' hd' ↦ ?_⟩⟩
  · obtain ⟨P₀, _, hd₀, hcard₀⟩ := exists_puncturedPreparataCode_of_even hm hm4 hn
    exact le_antisymm
      (card_le_puncturedPreparata_bound hm hm4 hn (pairwise_dist_of_hammingMinDist_eq hd))
      (hcard₀ ▸ hmax P₀ hd₀)
  · rw [hcard]
    exact card_le_puncturedPreparata_bound hm hm4 hn (pairwise_dist_of_hammingMinDist_eq hd')

/-- Specialization of `isPuncturedPreparataCode_iff_card_eq` when `n = 2 ^ m - 1` (`Even m`,
`4 ≤ m`) is given. -/
theorem isPuncturedPreparataCode_iff_card_eq_of_eq {m n : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hn : n = 2 ^ m - 1) {P : Finset (BinaryWord n)} :
    IsPuncturedPreparataCode P ↔
      (P : Set (BinaryWord n)).hammingMinDist = 5 ∧ P.card = 2 ^ (n + 1 - 2 * m) := by
  rw [isPuncturedPreparataCode_iff_card_eq]
  refine ⟨?_, fun ⟨hd, hcard⟩ ↦ ⟨m, hm, hm4, hn, hd, hcard⟩⟩
  rintro ⟨m', _, hm'4, hn', hd, hcard⟩
  have h16 : 16 ≤ 2 ^ m' := Nat.pow_le_pow_right (by decide : 0 < 2) hm'4
  have hm_eq : m' = m := pow_two_inj (by omega)
  subst hm_eq
  exact ⟨hd, hcard⟩

/-- Parameter witness for a punctured Preparata code. -/
theorem IsPuncturedPreparataCode.exists_params {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) : ∃ m : ℕ, Even m ∧ 4 ≤ m ∧ n = 2 ^ m - 1 :=
  (isPuncturedPreparataCode_iff_maximal.mp hP).1

/-- Every punctured Preparata code has minimum Hamming distance `5`. -/
theorem IsPuncturedPreparataCode.hammingMinDist_eq {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) : (P : Set (BinaryWord n)).hammingMinDist = 5 :=
  (isPuncturedPreparataCode_iff_maximal.mp hP).2.1

/-- Distinct codewords of a punctured Preparata code are at Hamming distance at least `5`. -/
theorem IsPuncturedPreparataCode.le_hammingDist {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) {x y : BinaryWord n}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    5 ≤ hammingDist x y :=
  pairwise_dist_of_hammingMinDist_eq hP.hammingMinDist_eq x hx y hy hxy

/-- Every code of length `n` with minimum distance `5` has cardinality at most `P.card` for any
punctured Preparata code `P` of length `n`. -/
theorem IsPuncturedPreparataCode.card_le {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) {P' : Finset (BinaryWord n)}
    (hd' : (P' : Set (BinaryWord n)).hammingMinDist = 5) : P'.card ≤ P.card :=
  (isPuncturedPreparataCode_iff_maximal.mp hP).2.2 P' hd'

/-- Cardinality of a punctured Preparata code of length `n = 2 ^ m - 1`. -/
theorem IsPuncturedPreparataCode.card_eq {m n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) (hn : n = 2 ^ m - 1) : P.card = 2 ^ (n + 1 - 2 * m) := by
  rcases isPuncturedPreparataCode_iff_card_eq.mp hP with ⟨m', _, hm'4, hn', _, hcard⟩
  have h16 : 16 ≤ 2 ^ m' := Nat.pow_le_pow_right (by decide : 0 < 2) hm'4
  have hm_eq : m' = m := pow_two_inj (by omega)
  subst hm_eq
  exact hcard

/-- Every punctured Preparata code has cardinality at least `2` (in particular, is nonempty). -/
theorem IsPuncturedPreparataCode.two_le_card {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) : 2 ≤ P.card := by
  rcases isPuncturedPreparataCode_iff_card_eq.mp hP with ⟨m, _, hm4, hn, _, hcard⟩
  rw [hcard]
  have hn1 : n + 1 = 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have h2m : 2 * m + 1 ≤ n + 1 := hn1 ▸ two_mul_add_one_le_two_pow hm4
  have : 2 ^ 1 ≤ 2 ^ (n + 1 - 2 * m) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  simpa using this

/-- Translating a punctured Preparata code by any vector `c₀ : BinaryWord n` yields a punctured
Preparata code. -/
theorem IsPuncturedPreparataCode.translate {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) (c₀ : BinaryWord n) :
    IsPuncturedPreparataCode (P.image (· + c₀)) := by
  rw [isPuncturedPreparataCode_iff_card_eq] at hP ⊢
  rcases hP with ⟨m, hm, hm4, hn, hd, hcard⟩
  refine ⟨m, hm, hm4, hn, ?_, ?_⟩
  · rw [hammingMinDist_translate, hd]
  · rw [Finset.card_image_of_injective _ (add_left_injective c₀), hcard]

/-! ### 4. Lemma 1 (Semakov–Zinoviev–Zaitsev Design Theorem for $d = 5$) -/

/-- **Lemma 1** (`main.tex` line 194): The words of weight `5` in a reduced punctured Preparata
code `P^n` form a `2`-(n, 5, (n - 3) / 3)-design. -/
theorem lemma1_puncturedPreparata_weightFive_isTDesign {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) (hred : IsReducedCode P) :
    (weightSupportBlocks P 5).IsTDesign 2 n 5 ((n - 3) / 3) := by
  rcases isPuncturedPreparataCode_iff_card_eq.mp hP with ⟨m, hm, hm4, hn, hd, hcard⟩
  exact isTDesign_weightSupportBlocks_five_of_card_eq hm hm4 hn hred
    (pairwise_dist_of_hammingMinDist_eq hd) hcard

/-- Corollary form of **Lemma 1**: a reduced punctured Preparata code `P^n` contains a
`2`-(n, 5, (n - 3) / 3)-design in its weight-`5` words. -/
theorem lemma1_puncturedPreparata_containsTDesign {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) (hred : IsReducedCode P) :
    ContainsTDesign 2 n 5 ((n - 3) / 3) P := by
  rcases hP.exists_params with ⟨m, hm, hm4, hn⟩
  rcases punctured_length_props hm hm4 hn with ⟨hn15, _, _, _⟩
  exact containsTDesign_of_weightSupportBlocks (by decide) (by omega)
    (lemma1_puncturedPreparata_weightFive_isTDesign hP hred)

end PreparataDefinitions

end Papers.arxiv_0902_2316
