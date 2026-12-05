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

public import Papers.arxiv_0909_5313.Defs

import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spectral Expansion of Abelian Cayley Multigraphs and Small-Bias Spaces

This module formalizes Lemma `lemma_e_bias_exp` (`Arvind.tex:788-792`, Alon–Roichman) for any
finite Abelian group `A` (and in particular `G ^ n`): for a nonempty symmetric multiset `S` in `A`,
the characters `χ : A →* Circle` form an orthogonal eigenbasis of the Cayley walk operator of
`C(A, S)` with real eigenvalues `𝔼_{s ∈ S} χ(s)`. Consequently, the spectral expansion of
`C(A, S)` equals `sup_{χ ≠ 1} ‖𝔼_{s ∈ S} χ(s)‖`, so `C(A, S)` is an `(|A|, |S|, α)`-graph if
and only if `S` is an `α`-biased space (for `α ≥ 0`).
-/

public section

namespace Papers.arxiv_0909_5313

open Finset
open scoped BigOperators

section CharExpectProperties

variable {A : Type*} [CommGroup A]

/-- For a symmetric multiset `S`, `charExpect S χ` is real (`conj = self`). -/
theorem conj_charExpect (S : SymmetricMultiset A) (χ : A →* Circle) :
    starRingEnd ℂ (charExpect S χ) = charExpect S χ := by
  rw [charExpect_eq, map_div₀, map_sum, Complex.conj_natCast]
  congr 1
  rw [← Equiv.sum_comp (Equiv.ofBijective S.inv S.inv_involutive.bijective)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change starRingEnd ℂ (χ (S.val (S.inv i)) : ℂ) = (χ (S.val i) : ℂ)
  rw [S.val_inv, map_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]

/-- Real part of `charExpect S χ` equals `charExpect S χ` as a complex number. -/
theorem ofReal_re_charExpect (S : SymmetricMultiset A) (χ : A →* Circle) :
    ((charExpect S χ).re : ℂ) = charExpect S χ :=
  Complex.conj_eq_iff_re.mp (conj_charExpect S χ)

/-- Norm of `charExpect S χ` equals `|(charExpect S χ).re|`. -/
theorem norm_charExpect_eq_abs_re (S : SymmetricMultiset A) (χ : A →* Circle) :
    ‖charExpect S χ‖ = |(charExpect S χ).re| := by
  have h := congrArg norm (ofReal_re_charExpect S χ)
  simpa [Complex.norm_real, Real.norm_eq_abs] using h.symm

/-- Complexified walk action on a character: `𝔼_{i} χ(x * s_i) = charExpect S χ * χ(x)`. -/
theorem expect_char_mul (S : SymmetricMultiset A) (χ : A →* Circle) (x : A) :
    𝔼 i : S.Index, (χ (x * S.val i) : ℂ) = charExpect S χ * (χ x : ℂ) := by
  rw [Fintype.expect_eq_sum_div_card, charExpect_eq, SymmetricMultiset.card_eq]
  have hmul : ∀ i : S.Index, (χ (x * S.val i) : ℂ) = (χ (S.val i) : ℂ) * (χ x : ℂ) := fun i ↦ by
    rw [map_mul, Circle.coe_mul, mul_comm]
  simp_rw [hmul, ← Finset.sum_mul, div_mul_eq_mul_div]

private theorem re_div_natCast (z : ℂ) (m : ℕ) : (z / (m : ℂ)).re = z.re / (m : ℝ) := by
  rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, mul_comm,
    Complex.re_ofReal_mul, mul_comm, div_eq_mul_inv]

private theorem im_div_natCast (z : ℂ) (m : ℕ) : (z / (m : ℂ)).im = z.im / (m : ℝ) := by
  rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, mul_comm,
    Complex.im_ofReal_mul, mul_comm, div_eq_mul_inv]

/-- The real and imaginary parts of `χ` are real eigenfunctions of `S.cayleyGraph.walk` with
eigenvalue `(charExpect S χ).re`. -/
private theorem walk_re_im_char (S : SymmetricMultiset A) (χ : A →* Circle) :
    S.cayleyGraph.walk (fun x ↦ (χ x : ℂ).re) =
        (fun x ↦ (charExpect S χ).re * (χ x : ℂ).re) ∧
      S.cayleyGraph.walk (fun x ↦ (χ x : ℂ).im) =
        (fun x ↦ (charExpect S χ).re * (χ x : ℂ).im) := by
  have hpt (x : A) :
      (𝔼 i : S.Index, (χ (x * S.val i) : ℂ)) =
        ((charExpect S χ).re : ℂ) * (χ x : ℂ) := by
    rw [expect_char_mul, ofReal_re_charExpect]
  constructor
  · funext x
    rw [Cslib.RotationMap.walk_apply]
    have hre := congrArg Complex.re (hpt x)
    simp only [Complex.re_ofReal_mul] at hre
    rw [← hre, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      re_div_natCast, Complex.re_sum]
    simp only [SymmetricMultiset.cayleyGraph_neighbor]
  · funext x
    rw [Cslib.RotationMap.walk_apply]
    have him := congrArg Complex.im (hpt x)
    simp only [Complex.im_ofReal_mul] at him
    rw [← him, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      im_div_natCast, Complex.im_sum]
    simp only [SymmetricMultiset.cayleyGraph_neighbor]

end CharExpectProperties

section AbelianCayleySpectrum

variable {A : Type*} [CommGroup A] [Fintype A]

/-- Transport a character `χ : A →* Circle` to an additive character on `Additive A`. -/
private noncomputable def toAddChar (χ : A →* Circle) : AddChar (Additive A) ℂ :=
  AddChar.circleEquivComplex
    { toFun := fun a ↦ χ (Additive.toMul a)
      map_zero_eq_one' := χ.map_one
      map_add_eq_mul' := fun a b ↦ χ.map_mul (Additive.toMul a) (Additive.toMul b) }

/-- Transport an additive character on `Additive A` to a multiplicative character `A →* Circle`. -/
private noncomputable def ofAddChar (ψ : AddChar (Additive A) ℂ) : A →* Circle where
  toFun a := (AddChar.circleEquivComplex.symm ψ) (Additive.ofMul a)
  map_one' := (AddChar.circleEquivComplex.symm ψ).map_zero_eq_one'
  map_mul' a b := (AddChar.circleEquivComplex.symm ψ).map_add_eq_mul'
    (Additive.ofMul a) (Additive.ofMul b)

private theorem toAddChar_apply (χ : A →* Circle) (a : A) :
    toAddChar χ (Additive.ofMul a) = (χ a : ℂ) :=
  rfl

private theorem ofAddChar_apply (ψ : AddChar (Additive A) ℂ) (a : A) :
    (ofAddChar ψ a : ℂ) = ψ (Additive.ofMul a) := by
  change (AddChar.circleEquivComplex (AddChar.circleEquivComplex.symm ψ)) (Additive.ofMul a) = _
  simp

private theorem ofAddChar_eq_one_iff (ψ : AddChar (Additive A) ℂ) :
    ofAddChar ψ = 1 ↔ ψ = 0 := by
  constructor
  · intro h
    ext a
    have ha := congrArg (fun z : Circle ↦ (z : ℂ)) (DFunLike.congr_fun h (Additive.toMul a))
    rw [ofAddChar_apply] at ha
    simpa using ha
  · rintro rfl
    ext a
    have ha := ofAddChar_apply (0 : AddChar (Additive A) ℂ) a
    rw [AddChar.zero_apply] at ha
    exact ha

private theorem toAddChar_eq_zero_iff (χ : A →* Circle) :
    toAddChar χ = 0 ↔ χ = 1 := by
  constructor
  · intro h
    ext a
    have ha := DFunLike.congr_fun h (Additive.ofMul a)
    simpa [toAddChar_apply] using ha
  · intro h
    ext a
    rw [h]
    rfl

/-- The real and imaginary parts of any non-trivial character `χ : A →* Circle` have zero
expectation over `A`. -/
private theorem expect_re_im_char_eq_zero (χ : A →* Circle) (hχ : χ ≠ 1) :
    (𝔼 x : A, (χ x : ℂ).re) = 0 ∧ (𝔼 x : A, (χ x : ℂ).im) = 0 := by
  have h0 : 𝔼 x : A, (χ x : ℂ) = 0 := by
    have hne : toAddChar χ ≠ 0 := mt (toAddChar_eq_zero_iff χ).mp hχ
    have hsum : ∑ a : Additive A, toAddChar χ a = 0 :=
      (AddChar.sum_eq_zero_iff_ne_zero (ψ := toAddChar χ)).mpr hne
    rw [Fintype.expect_eq_sum_div_card]
    have hsum' : ∑ x : A, (χ x : ℂ) = 0 := by
      simpa [toAddChar_apply] using
        (Equiv.sum_comp Additive.ofMul (fun a : Additive A ↦ toAddChar χ a)).trans hsum
    rw [hsum', zero_div]
  have hre : (𝔼 x : A, (χ x : ℂ)).re = 𝔼 x : A, (χ x : ℂ).re := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      re_div_natCast, Complex.re_sum]
  have him : (𝔼 x : A, (χ x : ℂ)).im = 𝔼 x : A, (χ x : ℂ).im := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      im_div_natCast, Complex.im_sum]
  exact ⟨by rw [← hre, h0, Complex.zero_re], by rw [← him, h0, Complex.zero_im]⟩

/-- Every non-trivial character bias `‖charExpect S χ‖` is bounded by the spectral expansion of
`C(A, S)`. -/
theorem norm_charExpect_le_spectralExpansion (S : SymmetricMultiset A)
    (χ : A →* Circle) (hχ : χ ≠ 1) :
    ‖charExpect S χ‖ ≤ S.cayleyGraph.spectralExpansion := by
  have ⟨hre0, him0⟩ := expect_re_im_char_eq_zero χ hχ
  have ⟨hwre, hwim⟩ := walk_re_im_char S χ
  have h1 := Cslib.RotationMap.expect_walk_sq_le_spectralExpansion_sq_mul
    (G := S.cayleyGraph) hre0
  have h2 := Cslib.RotationMap.expect_walk_sq_le_spectralExpansion_sq_mul
    (G := S.cayleyGraph) him0
  rw [hwre] at h1
  rw [hwim] at h2
  have hadd : (charExpect S χ).re ^ 2 * 𝔼 x : A, ((χ x : ℂ).re ^ 2 + (χ x : ℂ).im ^ 2) ≤
      S.cayleyGraph.spectralExpansion ^ 2 *
        𝔼 x : A, ((χ x : ℂ).re ^ 2 + (χ x : ℂ).im ^ 2) := by
    simp only [Finset.expect_add_distrib, mul_add]
    have h1' : (charExpect S χ).re ^ 2 * 𝔼 x : A, (χ x : ℂ).re ^ 2 =
        𝔼 x : A, ((charExpect S χ).re * (χ x : ℂ).re) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_expect]
    have h2' : (charExpect S χ).re ^ 2 * 𝔼 x : A, (χ x : ℂ).im ^ 2 =
        𝔼 x : A, ((charExpect S χ).re * (χ x : ℂ).im) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_expect]
    linarith
  have hnorm1 : ∀ x : A, (χ x : ℂ).re ^ 2 + (χ x : ℂ).im ^ 2 = 1 := fun x ↦ by
    have hsq : Complex.normSq (χ x : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    simpa [Complex.normSq_apply, sq] using hsq
  simp_rw [hnorm1, Fintype.expect_const, mul_one] at hadd
  rw [norm_charExpect_eq_abs_re]
  exact (sq_le_sq₀ (abs_nonneg _) S.cayleyGraph.spectralExpansion_nonneg).mp
    (by simpa [sq_abs] using hadd)

/-- Fourier coefficient of `f : A → ℂ` at an additive character `ψ : AddChar (Additive A) ℂ`. -/
private noncomputable def fourierHat (f : A → ℂ) (ψ : AddChar (Additive A) ℂ) : ℂ :=
  𝔼 x : A, f x * starRingEnd ℂ (ψ (Additive.ofMul x))

/-- Parseval identity for functions `f : A → ℝ` expanded in characters of `Additive A`. -/
private theorem expect_sq_eq_sum_norm_fourierHat_sq (f : A → ℝ) :
    𝔼 x : A, f x ^ 2 = ∑ ψ : AddChar (Additive A) ℂ, ‖fourierHat (fun x ↦ (f x : ℂ)) ψ‖ ^ 2 := by
  classical
  have hcardC : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hparsevalC :
      (∑ ψ : AddChar (Additive A) ℂ,
          fourierHat (fun x ↦ (f x : ℂ)) ψ * starRingEnd ℂ (fourierHat (fun x ↦ (f x : ℂ)) ψ)) =
        (𝔼 x : A, (f x ^ 2 : ℂ)) := by
    simp only [fourierHat, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul,
      Complex.conj_conj, Complex.conj_ofReal, Complex.conj_natCast]
    have hswap :
        ∑ ψ : AddChar (Additive A) ℂ,
          ((∑ x : A, (f x : ℂ) * starRingEnd ℂ (ψ (Additive.ofMul x))) / (Fintype.card A : ℂ)) *
          ((∑ y : A, (f y : ℂ) * ψ (Additive.ofMul y)) / (Fintype.card A : ℂ)) =
        (∑ x : A, ∑ y : A, (f x : ℂ) * (f y : ℂ) *
            ∑ ψ : AddChar (Additive A) ℂ, ψ (Additive.ofMul (x⁻¹ * y))) /
          ((Fintype.card A : ℂ) * (Fintype.card A : ℂ)) := by
      simp_rw [div_mul_div_comm, ← Finset.sum_div]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      have hconj : starRingEnd ℂ (ψ (Additive.ofMul x)) = ψ (Additive.ofMul x⁻¹) := by
        rw [← ofAddChar_apply, ← ofAddChar_apply, map_inv, Circle.coe_inv_eq_conj]
      have hmul : ψ (Additive.ofMul (x⁻¹ * y)) =
          ψ (Additive.ofMul x⁻¹) * ψ (Additive.ofMul y) := by
        rw [ofMul_mul, AddChar.map_add_eq_mul]
      rw [hconj, hmul]
      ring
    rw [hswap]
    have horth (x y : A) :
        ∑ ψ : AddChar (Additive A) ℂ, ψ (Additive.ofMul (x⁻¹ * y)) =
          if y = x then (Fintype.card A : ℂ) else 0 := by
      rw [AddChar.sum_apply_eq_ite]
      have hiff : Additive.ofMul (x⁻¹ * y) = 0 ↔ y = x := by
        constructor
        · intro h
          have : x⁻¹ * y = 1 := Additive.ofMul.injective h
          exact (eq_of_inv_mul_eq_one this).symm
        · rintro rfl
          simp
      rw [if_congr hiff rfl rfl, Fintype.card_congr Additive.ofMul.symm]
    simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_mul, sq]
    field_simp [hcardC]
  have hre := congrArg Complex.re hparsevalC
  have hlhs :
      (∑ ψ : AddChar (Additive A) ℂ,
          fourierHat (fun x ↦ (f x : ℂ)) ψ *
            starRingEnd ℂ (fourierHat (fun x ↦ (f x : ℂ)) ψ)).re =
        ∑ ψ : AddChar (Additive A) ℂ, ‖fourierHat (fun x ↦ (f x : ℂ)) ψ‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hrhs : (𝔼 x : A, ((f x : ℂ) ^ 2)).re = 𝔼 x : A, f x ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      re_div_natCast, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hrhs, ← hre, hlhs]

/-- The Cayley walk operator multiplies each Fourier coefficient `fourierHat f ψ` by
`charExpect S (ofAddChar ψ)`. -/
private theorem fourierHat_walk (S : SymmetricMultiset A)
    (f : A → ℝ) (ψ : AddChar (Additive A) ℂ) :
    fourierHat (fun x ↦ (S.cayleyGraph.walk f x : ℂ)) ψ =
      charExpect S (ofAddChar ψ) * fourierHat (fun x ↦ (f x : ℂ)) ψ := by
  simp only [fourierHat, Cslib.RotationMap.walk_apply, SymmetricMultiset.cayleyGraph_neighbor]
  have hcast (x : A) :
      ((𝔼 i : S.Index, f (x * S.val i) : ℝ) : ℂ) = 𝔼 i : S.Index, (f (x * S.val i) : ℂ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hcast, Finset.expect_mul]
  rw [Finset.expect_comm]
  have hinner (i : S.Index) :
      𝔼 x : A, (f (x * S.val i) : ℂ) * starRingEnd ℂ (ψ (Additive.ofMul x)) =
        (ofAddChar ψ (S.val i) : ℂ) *
          𝔼 y : A, (f y : ℂ) * starRingEnd ℂ (ψ (Additive.ofMul y)) := by
    rw [Fintype.expect_equiv (Equiv.mulRight (S.val i)) _
      (fun y ↦ (f y : ℂ) * starRingEnd ℂ (ψ (Additive.ofMul (y * (S.val i)⁻¹))))
      (fun x ↦ by simp)]
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    have hsplit : starRingEnd ℂ (ψ (Additive.ofMul (y * (S.val i)⁻¹))) =
        (ofAddChar ψ (S.val i) : ℂ) * starRingEnd ℂ (ψ (Additive.ofMul y)) := by
      rw [← ofAddChar_apply, ← ofAddChar_apply, map_mul, map_inv, Circle.coe_mul,
        Circle.coe_inv_eq_conj, map_mul, Complex.conj_conj, mul_comm]
    rw [hsplit]
    ring
  simp_rw [hinner, ← Finset.expect_mul]
  congr 1
  rw [Fintype.expect_eq_sum_div_card, charExpect_eq, SymmetricMultiset.card_eq]

/-- If `S` is `α`-biased (with `α ≥ 0`), the spectral expansion of `C(A, S)` is at most `α`. -/
theorem spectralExpansion_cayleyGraph_le (S : SymmetricMultiset A)
    {α : ℝ} (hα : 0 ≤ α) (hS : IsEpsBiasedSpace α S) :
    S.cayleyGraph.spectralExpansion ≤ α := by
  refine Cslib.RotationMap.spectralExpansion_le hα fun f hf ↦ ?_
  rw [expect_sq_eq_sum_norm_fourierHat_sq (S.cayleyGraph.walk f),
    expect_sq_eq_sum_norm_fourierHat_sq f, Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ ↦ ?_
  rw [fourierHat_walk, norm_mul, mul_pow]
  by_cases hψ : ψ = 0
  · subst hψ
    have h0 : fourierHat (fun x ↦ (f x : ℂ)) 0 = 0 := by
      simp only [fourierHat, AddChar.zero_apply, map_one, mul_one,
        Fintype.expect_eq_sum_div_card]
      rw [Fintype.expect_eq_sum_div_card] at hf
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, hf,
        Complex.ofReal_zero]
    simp [h0]
  · have hne : ofAddChar ψ ≠ 1 := mt (ofAddChar_eq_one_iff ψ).mp hψ
    have hb : ‖charExpect S (ofAddChar ψ)‖ ≤ α := (isEpsBiasedSpace_iff.mp hS).2 (ofAddChar ψ) hne
    have hsq : ‖charExpect S (ofAddChar ψ)‖ ^ 2 ≤ α ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Lemma `lemma_e_bias_exp` (`Arvind.tex:788-792`, Alon–Roichman)**:
For any finite Abelian group `A`, any nonempty symmetric multiset `S` in `A`, and `α ≥ 0`,
the Cayley graph `C(A, S)` is an `(|A|, |S|, α)`-graph if and only if `S` is an `α`-biased
space. -/
theorem lemma_e_bias_exp (S : SymmetricMultiset A) {α : ℝ} (hα : 0 ≤ α) :
    IsExpanderGraph S.cayleyGraph (Fintype.card A) S.card α ↔ IsEpsBiasedSpace α S := by
  rw [isExpanderGraph_iff, isEpsBiasedSpace_iff]
  constructor
  · rintro ⟨-, -, hpos, hspec⟩
    exact ⟨hpos, fun χ hχ ↦ (norm_charExpect_le_spectralExpansion S χ hχ).trans hspec⟩
  · intro hS
    exact ⟨rfl, S.card_eq.symm, hS.1,
      spectralExpansion_cayleyGraph_le S hα (isEpsBiasedSpace_iff.mpr hS)⟩

/-- Specialization of `lemma_e_bias_exp` to product groups `G ^ n` for finite Abelian `G`. -/
theorem lemma_e_bias_exp_pow {G : Type*} [CommGroup G] [Fintype G] (n : ℕ)
    (S : SymmetricMultiset (Fin n → G)) {α : ℝ} (hα : 0 ≤ α) :
    IsExpanderGraph S.cayleyGraph (Fintype.card G ^ n) S.card α ↔ IsEpsBiasedSpace α S := by
  have hcard : Fintype.card (Fin n → G) = Fintype.card G ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [← hcard]
  exact lemma_e_bias_exp S hα

end AbelianCayleySpectrum

end Papers.arxiv_0909_5313
