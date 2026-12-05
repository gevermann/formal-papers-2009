module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett, "Unconditional Pseudorandom
   Generators for Low-Degree Polynomials", toc-v005a003, DOI:
   https://doi.org/10.4086/toc.2009.v005a003. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Papers.toc_v005a003.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Preliminaries, Observation 3.4, and Observation 4.6

This module proves the Section 2 preliminaries of Shachar Lovett,
"Unconditional Pseudorandom Generators for Low-Degree Polynomials"
(Theory of Computing, 2009, `doi:10.4086/toc.2009.v005a003`), together with
Observation 3.4 (adding an independent distribution preserves pseudorandomness) and
Observation 4.6 (degree bounds for the derivation polynomial `Δp`).

## Main results

* `Papers.«toc-v005a003».lemma_2_4`: statistical distance bound `(1/2) ε √(|F| - 1)` from
  pseudorandomness against degree-`d` polynomials (Lemma 2.4 / Bogdanov–Viola Lemma 33).
* `Papers.«toc-v005a003».remark_2_5`: Definition 2.2 is independent of the choice of
  non-trivial additive character `e` (Remark 2.5).
* `Papers.«toc-v005a003».claim_2_6`: complex Cauchy–Schwarz `‖𝔼[Z]‖² ≤ 𝔼[‖Z‖²]` (Claim 2.6).
* `Papers.«toc-v005a003».hermitianInner_char_eq`, `Papers.«toc-v005a003».fourier_inversion`,
  `Papers.«toc-v005a003».parseval`, `Papers.«toc-v005a003».fact_2_8`: orthonormality, Fourier
  expansion, Parseval's identity, and Fact 2.8 (`∑_α ‖p̂_α‖² = 1`).
* `Papers.«toc-v005a003».isSmallBiasDist_iff_isPseudorandomDeg_one`: equivalence between
  small-bias distributions (Definition 2.9) and degree-1 pseudorandomness.
* `Papers.«toc-v005a003».observation_3_4`: adding an independent distribution preserves
  pseudorandomness against degree-`d` polynomials (Observation 3.4).
* `Papers.«toc-v005a003».totalDegree_shiftPoly_sub_le`,
  `Papers.«toc-v005a003».observation_4_6`: discrete derivative degree drop and
  Observation 4.6 on `derivationPoly p`.
-/

public section

namespace Papers.toc_v005a003

open Finset Cslib.Probability.PMF
open scoped BigOperators Cslib.Probability.PMF

private theorem totalDegree_C_mul_le {σ R : Type*} [CommRing R] (c : R)
    (p : MvPolynomial σ R) : (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

section AddCharLemmas

/-- Every finite field has positive characteristic. -/
private theorem ringChar_pos_of_fintype_field {F : Type*} [Field F] [Finite F] : 0 < ringChar F :=
  Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite F (ringChar F))

/-- Every value of a complex-valued additive character on a finite field has unit modulus. -/
theorem norm_addChar_eq_one {F : Type*} [Field F] [Finite F] (e : AddChar F ℂ) (a : F) :
    ‖e a‖ = 1 := by
  have hpos : 0 < ringChar F := ringChar_pos_of_fintype_field
  have hpow : e a ^ ringChar F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul,
      AddChar.map_zero_eq_one]
  have hnorm_pow : ‖e a‖ ^ ringChar F = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have h1 : ‖e a‖ ^ ringChar F = (1 : ℝ) ^ ringChar F := by rw [hnorm_pow, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hpos.ne').mp h1

/-- Complex conjugation of a complex-valued additive character on a finite field negates the
argument. -/
theorem star_addChar_apply {F : Type*} [Field F] [Finite F] (e : AddChar F ℂ) (a : F) :
    starRingEnd ℂ (e a) = e (-a) := by
  have hne : e a ≠ 0 := by
    intro h0
    have := norm_addChar_eq_one e a
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have h1 : e a * starRingEnd ℂ (e a) = 1 := by
    rw [Complex.mul_conj', norm_addChar_eq_one]
    simp
  have h2 : e a * e (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- The sum over all values of a non-trivial complex additive character on a finite additive
group vanishes. -/
theorem sum_addChar_eq_zero_of_ne_one {G : Type*} [AddGroup G] [Fintype G]
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 1) : ∑ a : G, ψ a = 0 := by
  obtain ⟨b, hb⟩ : ∃ b : G, ψ b ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hψ (by ext x; exact hall x)
  have h1 : ψ b * ∑ a : G, ψ a = ∑ a : G, ψ a := by
    rw [Finset.mul_sum]
    simp_rw [← AddChar.map_add_eq_mul]
    exact Fintype.sum_bijective (b + ·) (AddGroup.addLeft_bijective b) _ _ fun _ ↦ rfl
  exact eq_zero_of_mul_eq_self_left hb h1

/-- Character sum over a multiplicative shift: `∑ x, e(x * b)` is `|F|` if `b = 0` and `0`
otherwise. -/
theorem sum_addChar_mulShift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e ≠ 1) (b : F) :
    ∑ x : F, e (x * b) = if b = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hb
  · subst hb
    simp
  · have hne : e.mulShift b ≠ 1 := by
      intro h
      apply he
      ext y
      have hy := congrArg (fun φ : AddChar F ℂ ↦ φ (y * b⁻¹)) h
      simp only [AddChar.mulShift_apply, one_apply] at hy
      rw [show b * (y * b⁻¹) = y by field_simp [hb]] at hy
      simpa [one_apply] using hy
    have hcomm : ∑ x : F, e (x * b) = ∑ x : F, e.mulShift b x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [AddChar.mulShift_apply, mul_comm]
    rw [hcomm]
    exact sum_addChar_eq_zero_of_ne_one hne

private theorem addChar_map_sum {G : Type*} [AddCommMonoid G] {ι : Type*}
    (e : AddChar G ℂ) (s : Finset ι) (f : ι → G) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, Finset.prod_insert ha, ih]

/-- Orthogonality sum for an additive character evaluated on inner products over `Fⁿ`. -/
theorem sum_addChar_dotProduct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {e : AddChar F ℂ} (he : e ≠ 1) (α : Fin n → F) :
    ∑ x : Fin n → F, e (dotProduct α x) =
      if α = 0 then (Fintype.card (Fin n → F) : ℂ) else 0 := by
  have hprod : ∑ x : Fin n → F, e (dotProduct α x) =
      ∏ i : Fin n, ∑ y : F, e (y * α i) := by
    have h1 : ∑ x : Fin n → F, e (dotProduct α x) =
        ∑ x : Fin n → F, ∏ i : Fin n, e (x i * α i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [dotProduct, addChar_map_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
    rw [h1]
    exact (Fintype.prod_sum (fun i y ↦ e (y * α i))).symm
  rw [hprod]
  simp_rw [sum_addChar_mulShift he]
  split_ifs with hα
  · subst hα
    simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Uniform expectation of `x ↦ e(⟨α, x⟩)` is `1` when `α = 0` and `0` otherwise. -/
theorem expect_addChar_dotProduct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {e : AddChar F ℂ} (he : e ≠ 1) (α : Fin n → F) :
    pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ e (dotProduct α x)) =
      if α = 0 then 1 else 0 := by
  rw [pmfExpect_uniformOfFintype, sum_addChar_dotProduct he]
  split_ifs
  · push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := Fin n → F)).ne')
  · simp

/-- Every complex-valued additive character on a finite field is a multiplicative shift of any
fixed non-trivial additive character. -/
theorem exists_mulShift_eq_of_ne_one {F : Type*} [Field F] [Finite F]
    {e₁ : AddChar F ℂ} (h₁ : e₁ ≠ 1) (e₂ : AddChar F ℂ) :
    ∃ c : F, e₂ = e₁.mulShift c := by
  classical
  let _ := Fintype.ofFinite F
  have hdouble : ∑ c : F, ∑ y : F, e₂ y * e₁ (-(y * c)) = (Fintype.card F : ℂ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ y : F, ∑ c : F, e₂ y * e₁ (-(y * c)) =
        if y = 0 then (Fintype.card F : ℂ) else 0 := by
      intro y
      rw [← Finset.mul_sum]
      have hneg : ∑ c : F, e₁ (-(y * c)) = ∑ c : F, e₁ (c * (-y)) :=
        Finset.sum_congr rfl fun c _ ↦ by ring_nf
      rw [hneg, sum_addChar_mulShift h₁ (-y)]
      by_cases hy : y = 0
      · simp [hy]
      · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
        simp [hy, hny]
    simp_rw [hinner]
    simp
  have hcard : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := F)).ne'
  have hex : ∃ c : F, ∑ y : F, e₂ y * e₁ (-(y * c)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ c : F, ∑ y : F, e₂ y * e₁ (-(y * c)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hall c
    exact hcard (hdouble.symm.trans hzero)
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, ?_⟩
  let χ : AddChar F ℂ := e₂ * (e₁.mulShift c)⁻¹
  have hχ_apply : ∀ y : F, χ y = e₂ y * e₁ (-(y * c)) := by
    intro y
    simp only [χ, mul_apply, AddChar.inv_apply', ← AddChar.map_neg_eq_inv,
      AddChar.mulShift_apply]
    congr 2
    ring
  have hχ_sum : ∑ y : F, χ y ≠ 0 := by
    simpa [hχ_apply] using hc
  have hχ_eq_one : χ = 1 := by
    by_contra hne
    exact hχ_sum (sum_addChar_eq_zero_of_ne_one hne)
  ext y
  have hy := congrArg (fun φ : AddChar F ℂ ↦ φ y) hχ_eq_one
  simp only [χ, mul_apply, AddChar.inv_apply', one_apply] at hy
  exact eq_of_mul_inv_eq_one hy

end AddCharLemmas

section Section2Results

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- **Remark 2.5**: Pseudorandomness against degree-`d` polynomials (Definition 2.2) does not
depend on which non-trivial additive character `e` is chosen. -/
theorem remark_2_5 {e₁ e₂ : AddChar F ℂ} (h₁ : e₁ ≠ 1) (h₂ : e₂ ≠ 1)
    (D : PMF (Fin n → F)) (d : ℕ) (ε : ℝ) :
    IsPseudorandomDeg e₁ D d ε ↔ IsPseudorandomDeg e₂ D d ε := by
  have hmp : ∀ {a b : AddChar F ℂ}, a ≠ 1 →
      IsPseudorandomDeg a D d ε → IsPseudorandomDeg b D d ε := by
    intro a b ha hD
    rw [isPseudorandomDeg_iff] at hD ⊢
    intro p hp
    obtain ⟨c, rfl⟩ := exists_mulShift_eq_of_ne_one ha b
    have hdeg : (MvPolynomial.C c * p).totalDegree ≤ d :=
      (totalDegree_C_mul_le c p).trans hp
    have hpa := hD (MvPolynomial.C c * p) hdeg
    rw [isPseudorandomAgainst_iff] at hpa ⊢
    have hfn : (fun x ↦ a.mulShift c (MvPolynomial.eval x p)) =
        fun x ↦ a (MvPolynomial.eval x (MvPolynomial.C c * p)) := by
      funext x
      rw [AddChar.mulShift_apply, MvPolynomial.eval_mul, MvPolynomial.eval_C]
    simpa only [hfn] using hpa
  exact ⟨hmp h₁, hmp h₂⟩

/-- **Claim 2.6** (Complex Cauchy–Schwarz): for any complex-valued random variable `Z` under a
finite distribution `D`, `‖𝔼[Z]‖² ≤ 𝔼[‖Z‖²]`. -/
theorem claim_2_6 {α : Type*} [Fintype α] (D : PMF α) (Z : α → ℂ) :
    ‖pmfExpect D Z‖ ^ 2 ≤ ∑ a : α, (D a).toReal * ‖Z a‖ ^ 2 := by
  set μ : ℂ := pmfExpect D Z
  have hsum1 : ∑ a : α, (D a).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← D.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ D.apply_ne_top a]
  have hre : ∑ a : α, (D a).toReal * (Z a).re = μ.re := (re_pmfExpect D Z).symm
  have him : ∑ a : α, (D a).toReal * (Z a).im = μ.im := (im_pmfExpect D Z).symm
  have hre_sq : μ.re ^ 2 ≤ ∑ a : α, (D a).toReal * (Z a).re ^ 2 := by
    have h0 : 0 ≤ ∑ a : α, (D a).toReal * ((Z a).re - μ.re) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hexp : ∑ a : α, (D a).toReal * ((Z a).re - μ.re) ^ 2 =
        (∑ a : α, (D a).toReal * (Z a).re ^ 2) - μ.re ^ 2 := by
      have hterm : ∀ a : α, (D a).toReal * ((Z a).re - μ.re) ^ 2 =
          (D a).toReal * (Z a).re ^ 2 - 2 * μ.re * ((D a).toReal * (Z a).re) +
            μ.re ^ 2 * (D a).toReal := fun a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hre, hsum1]
      ring
    linarith
  have him_sq : μ.im ^ 2 ≤ ∑ a : α, (D a).toReal * (Z a).im ^ 2 := by
    have h0 : 0 ≤ ∑ a : α, (D a).toReal * ((Z a).im - μ.im) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hexp : ∑ a : α, (D a).toReal * ((Z a).im - μ.im) ^ 2 =
        (∑ a : α, (D a).toReal * (Z a).im ^ 2) - μ.im ^ 2 := by
      have hterm : ∀ a : α, (D a).toReal * ((Z a).im - μ.im) ^ 2 =
          (D a).toReal * (Z a).im ^ 2 - 2 * μ.im * ((D a).toReal * (Z a).im) +
            μ.im ^ 2 * (D a).toReal := fun a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        him, hsum1]
      ring
    linarith
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm_sq μ]
  calc μ.re ^ 2 + μ.im ^ 2
      ≤ (∑ a : α, (D a).toReal * (Z a).re ^ 2) + ∑ a : α, (D a).toReal * (Z a).im ^ 2 :=
        add_le_add hre_sq him_sq
    _ = ∑ a : α, (D a).toReal * ‖Z a‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hnorm_sq (Z a)]; ring

/-- Orthonormality of the Fourier basis `{x ↦ e(⟨α, x⟩)}` under `hermitianInner`
(Section 2, after Definition 2.7). -/
theorem hermitianInner_char_eq [DecidableEq F] {e : AddChar F ℂ} (he : e ≠ 1) (α β : Fin n → F) :
    hermitianInner (fun x ↦ e (dotProduct α x)) (fun x ↦ e (dotProduct β x)) =
      if α = β then 1 else 0 := by
  rw [hermitianInner_eq_pmfExpect]
  have hfun : (fun x : Fin n → F ↦
      starRingEnd ℂ (e (dotProduct α x)) * e (dotProduct β x)) =
      fun x ↦ e (dotProduct (β - α) x) := by
    funext x
    rw [star_addChar_apply, ← AddChar.map_add_eq_mul, sub_dotProduct,
      neg_add_eq_sub]
  rw [hfun, expect_addChar_dotProduct he]
  by_cases h : α = β
  · subst h
    simp
  · have hne : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hne]

/-- Fourier inversion formula on `Fⁿ` (Section 2, after Definition 2.7):
`f(x) = ∑_{α ∈ Fⁿ} f̂_α e(⟨α, x⟩)`. -/
theorem fourier_inversion {e : AddChar F ℂ} (he : e ≠ 1) (f : (Fin n → F) → ℂ)
    (x : Fin n → F) :
    f x = ∑ α : Fin n → F, fourierCoeff e f α * e (dotProduct α x) := by
  classical
  have hrhs : ∑ α : Fin n → F, fourierCoeff e f α * e (dotProduct α x) =
      ∑ y : Fin n → F, f y *
        pmfExpect (uniformOfFintype (Fin n → F)) (fun α ↦ e (dotProduct (x - y) α)) := by
    simp_rw [fourierCoeff_eq_pmfExpect, pmfExpect_uniformOfFintype, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hexp : e (-(dotProduct α y)) * e (dotProduct α x) = e (dotProduct (x - y) α) := by
      rw [← AddChar.map_add_eq_mul, neg_add_eq_sub, dotProduct_comm α x, dotProduct_comm α y,
        sub_dotProduct]
    calc (((Fintype.card (Fin n → F) : ℝ) : ℂ)⁻¹ * (f y * e (-(dotProduct α y)))) *
          e (dotProduct α x)
        = f y * (((Fintype.card (Fin n → F) : ℝ) : ℂ)⁻¹ *
            (e (-(dotProduct α y)) * e (dotProduct α x))) := by ring
      _ = f y * (((Fintype.card (Fin n → F) : ℝ) : ℂ)⁻¹ * e (dotProduct (x - y) α)) := by
          rw [hexp]
  rw [hrhs]
  simp_rw [expect_addChar_dotProduct he]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
    simp [hne]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Parseval's identity on `Fⁿ`: `∑_α ‖f̂_α‖² = 𝔼_{x ∈ U}[‖f(x)‖²]`. -/
theorem parseval {e : AddChar F ℂ} (he : e ≠ 1) (f : (Fin n → F) → ℂ) :
    ∑ α : Fin n → F, ‖fourierCoeff e f α‖ ^ 2 =
      ∑ x : Fin n → F, (uniformOfFintype (Fin n → F) x).toReal * ‖f x‖ ^ 2 := by
  classical
  have hc : (∑ α : Fin n → F, ((‖fourierCoeff e f α‖ ^ 2 : ℝ) : ℂ)) =
      pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := fun z ↦ by
      rw [Complex.ofReal_pow, mul_comm, Complex.mul_conj']
    simp_rw [hnorm]
    calc ∑ α : Fin n → F, starRingEnd ℂ (fourierCoeff e f α) * fourierCoeff e f α
        = ∑ α : Fin n → F, ∑ β : Fin n → F,
            starRingEnd ℂ (fourierCoeff e f α) * fourierCoeff e f β *
              hermitianInner (fun x ↦ e (dotProduct α x)) (fun x ↦ e (dotProduct β x)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp_rw [hermitianInner_char_eq he]
          rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hβα
            simp [Ne.symm hβα]
          · intro hα
            exact absurd (Finset.mem_univ α) hα
      _ = pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦
            starRingEnd ℂ (∑ α : Fin n → F, fourierCoeff e f α * e (dotProduct α x)) *
              (∑ β : Fin n → F, fourierCoeff e f β * e (dotProduct β x))) := by
          simp_rw [hermitianInner_eq_pmfExpect, ← pmfExpect_mul_left, ← pmfExpect_sum]
          refine pmfExpect_congr fun x ↦ ?_
          simp only [map_sum, map_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ by ring
      _ = pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ starRingEnd ℂ (f x) * f x) := by
          refine pmfExpect_congr fun x ↦ ?_
          rw [← fourier_inversion he f x]
  rw [pmfExpect_ofReal, ← Complex.ofReal_sum] at hc
  exact Complex.ofReal_injective hc

/-- **Fact 2.8**: For any polynomial `p ∈ F[x₁, ..., xₙ]` and non-trivial additive character `e`,
`∑_{α ∈ Fⁿ} ‖p̂_α‖² = 1`. -/
theorem fact_2_8 {e : AddChar F ℂ} (he : e ≠ 1) (p : MvPolynomial (Fin n) F) :
    ∑ α : Fin n → F, ‖polyFourierCoeff e p α‖ ^ 2 = 1 := by
  simp_rw [polyFourierCoeff_eq_fourierCoeff]
  rw [parseval he]
  have h1 : ∀ x : Fin n → F, ‖e (MvPolynomial.eval x p)‖ ^ 2 = 1 := fun x ↦ by
    rw [norm_addChar_eq_one, one_pow]
  simp_rw [h1, mul_one]
  rw [← ENNReal.toReal_one, ← (uniformOfFintype (Fin n → F)).tsum_coe, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ (uniformOfFintype (Fin n → F)).apply_ne_top x]

/-- **Lemma 2.4** (Bogdanov–Viola Lemma 33): If `D` is pseudorandom against degree-`d`
polynomials with error `ε`, and `p` has total degree at most `d`, then the statistical
(variation) distance between `p(D)` and `p(U)` is at most `(1 / 2) * ε * √(|F| - 1)`. -/
theorem lemma_2_4 {e : AddChar F ℂ} (he : e ≠ 1) {D : PMF (Fin n → F)} {d : ℕ} {ε : ℝ}
    (hD : IsPseudorandomDeg e D d ε) {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ d) :
    dist (D.map fun x ↦ MvPolynomial.eval x p)
        ((uniformOfFintype (Fin n → F)).map fun x ↦ MvPolynomial.eval x p) ≤
      (1 / 2 : ℝ) * ε * Real.sqrt ((Fintype.card F : ℝ) - 1) := by
  classical
  have hε_pos : 0 < ε := by
    have h0 := (isPseudorandomDeg_iff e D d ε).mp hD 0 (by simp)
    rw [isPseudorandomAgainst_iff] at h0
    exact lt_of_le_of_lt (norm_nonneg _) h0
  set μ : PMF F := D.map fun x ↦ MvPolynomial.eval x p
  set ν : PMF F := (uniformOfFintype (Fin n → F)).map fun x ↦ MvPolynomial.eval x p
  set g : F → ℝ := fun a ↦ (μ a).toReal - (ν a).toReal
  set S : F → ℂ := fun b ↦ ∑ a : F, (g a : ℂ) * e (b * a)
  have hg_sum : ∑ a : F, g a = 0 := by
    have hμ : ∑ a : F, (μ a).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← μ.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦ μ.apply_ne_top a]
    have hν : ∑ a : F, (ν a).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← ν.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦ ν.apply_ne_top a]
    simp only [g, Finset.sum_sub_distrib, hμ, hν, sub_self]
  have hS0 : S 0 = 0 := by
    simp only [S, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum, hg_sum,
      Complex.ofReal_zero]
  have hSb : ∀ b : F, ‖S b‖ < ε := by
    intro b
    have hS_eq : S b = pmfExpect D (fun x ↦ e (MvPolynomial.eval x (MvPolynomial.C b * p))) -
        pmfExpect (uniformOfFintype (Fin n → F))
          (fun x ↦ e (MvPolynomial.eval x (MvPolynomial.C b * p))) := by
      have hμ_exp : pmfExpect μ (fun a ↦ e (b * a)) =
          pmfExpect D (fun x ↦ e (MvPolynomial.eval x (MvPolynomial.C b * p))) := by
        rw [pmfExpect_map]
        exact pmfExpect_congr fun x ↦ by simp
      have hν_exp : pmfExpect ν (fun a ↦ e (b * a)) =
          pmfExpect (uniformOfFintype (Fin n → F))
            (fun x ↦ e (MvPolynomial.eval x (MvPolynomial.C b * p))) := by
        rw [pmfExpect_map]
        exact pmfExpect_congr fun x ↦ by simp
      rw [← hμ_exp, ← hν_exp, pmfExpect_eq_sum, pmfExpect_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [g, Complex.ofReal_sub, sub_mul]
    rw [hS_eq]
    exact (isPseudorandomAgainst_iff ..).mp
      ((isPseudorandomDeg_iff ..).mp hD (MvPolynomial.C b * p)
        ((totalDegree_C_mul_le b p).trans hp))
  have hparseval1D : ∑ b : F, ‖S b‖ ^ 2 = (Fintype.card F : ℝ) * ∑ a : F, (g a) ^ 2 := by
    have hc : (∑ b : F, ((‖S b‖ ^ 2 : ℝ) : ℂ)) =
        (Fintype.card F : ℂ) * ∑ a : F, (((g a) ^ 2 : ℝ) : ℂ) := by
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
        rw [Complex.ofReal_pow, Complex.mul_conj']
      simp_rw [hnorm, S, map_sum, map_mul, Complex.conj_ofReal, star_addChar_apply]
      calc ∑ b : F, (∑ a₁ : F, (g a₁ : ℂ) * e (b * a₁)) *
              (∑ a₂ : F, (g a₂ : ℂ) * e (-(b * a₂)))
          = ∑ a₁ : F, ∑ a₂ : F, (g a₁ : ℂ) * (g a₂ : ℂ) *
              ∑ b : F, e (b * (a₁ - a₂)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hexp : e (b * a₁) * e (-(b * a₂)) = e (b * (a₁ - a₂)) := by
              rw [← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
            calc (g a₁ : ℂ) * e (b * a₁) * ((g a₂ : ℂ) * e (-(b * a₂)))
                = (g a₁ : ℂ) * (g a₂ : ℂ) * (e (b * a₁) * e (-(b * a₂))) := by ring
              _ = (g a₁ : ℂ) * (g a₂ : ℂ) * e (b * (a₁ - a₂)) := by rw [hexp]
        _ = ∑ a₁ : F, (g a₁ : ℂ) * (g a₁ : ℂ) * (Fintype.card F : ℂ) := by
            refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
            simp_rw [sum_addChar_mulShift he]
            rw [Finset.sum_eq_single a₁]
            · simp
            · intro a₂ _ hne
              have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
              simp [hsub]
            · intro ha₁
              exact absurd (Finset.mem_univ a₁) ha₁
        _ = (Fintype.card F : ℂ) * ∑ a : F, (((g a) ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
    have hc' : ((∑ b : F, ‖S b‖ ^ 2 : ℝ) : ℂ) =
        (((Fintype.card F : ℝ) * ∑ a : F, (g a) ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hc
    exact Complex.ofReal_injective hc'
  have hS_bound : ∑ b : F, ‖S b‖ ^ 2 ≤ ((Fintype.card F : ℝ) - 1) * ε ^ 2 := by
    have hsplit : ∑ b : F, ‖S b‖ ^ 2 = ∑ b ∈ Finset.univ.erase (0 : F), ‖S b‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ ‖S b‖ ^ 2) (Finset.mem_univ (0 : F)),
        hS0, norm_zero, zero_pow two_ne_zero, zero_add]
    rw [hsplit]
    calc ∑ b ∈ Finset.univ.erase (0 : F), ‖S b‖ ^ 2
        ≤ ∑ _b ∈ Finset.univ.erase (0 : F), ε ^ 2 := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hSb b).le 2
      _ = ((Finset.univ.erase (0 : F)).card : ℝ) * ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card F : ℝ) - 1) * ε ^ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
          have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
          rw [Nat.cast_sub h1, Nat.cast_one]
  have hcs : (∑ a : F, |g a|) ^ 2 ≤ (Fintype.card F : ℝ) * ∑ a : F, (g a) ^ 2 := by
    have hclaim := claim_2_6 (uniformOfFintype F) (fun a ↦ ((|g a| : ℝ) : ℂ))
    have hcard_pos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    have hlhs : ‖pmfExpect (uniformOfFintype F) (fun a ↦ ((|g a| : ℝ) : ℂ))‖ ^ 2 =
        ((∑ a : F, |g a|) / (Fintype.card F : ℝ)) ^ 2 := by
      rw [pmfExpect_uniformOfFintype, ← Complex.ofReal_sum, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by
          exact mul_nonneg (inv_nonneg.mpr hcard_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)), inv_mul_eq_div]
    have hrhs : ∑ a : F, (uniformOfFintype F a).toReal * ‖((|g a| : ℝ) : ℂ)‖ ^ 2 =
        (∑ a : F, (g a) ^ 2) / (Fintype.card F : ℝ) := by
      simp_rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _), sq_abs, ← Finset.mul_sum,
        inv_mul_eq_div]
    rw [hlhs, hrhs, div_pow, div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos] at hclaim
    nlinarith
  have hcard_ge : (0 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    linarith
  have hsum_sq : (∑ a : F, |g a|) ^ 2 ≤ (ε * Real.sqrt ((Fintype.card F : ℝ) - 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcard_ge, mul_comm (ε ^ 2)]
    exact hcs.trans (hparseval1D.symm.trans_le hS_bound)
  have hsum_le : ∑ a : F, |g a| ≤ ε * Real.sqrt ((Fintype.card F : ℝ) - 1) := by
    have hnonneg1 : 0 ≤ ∑ a : F, |g a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hnonneg2 : 0 ≤ ε * Real.sqrt ((Fintype.card F : ℝ) - 1) := by positivity
    nlinarith [hsum_sq]
  rw [dist_eq]
  change (∑ a : F, |g a|) / 2 ≤ (1 / 2 : ℝ) * ε * Real.sqrt ((Fintype.card F : ℝ) - 1)
  linarith

/-- Any multivariate polynomial of total degree `0` is a constant polynomial. -/
theorem eq_C_of_totalDegree_eq_zero {R : Type*} [CommRing R] {p : MvPolynomial (Fin n) R}
    (hp : p.totalDegree = 0) : p = MvPolynomial.C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
    by_contra hne
    have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : m.sum (fun _ k ↦ k) ≤ 0 := hp ▸ MvPolynomial.le_totalDegree hmem
    have hzero : m.sum (fun _ k ↦ k) = 0 := Nat.eq_zero_of_le_zero hle
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finsupp.ext hall)
    have hpos : 0 < m.sum (fun _ k ↦ k) :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
    omega

/-- Any multivariate polynomial of total degree at most `1` is affine: `C c + linearPoly a`. -/
theorem eq_C_add_linearPoly_of_totalDegree_le_one {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin n) R} (hp : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (p.coeff 0) + linearPoly (fun i ↦ p.coeff (Finsupp.single i 1)) := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, linearPoly_eq_sum,
    MvPolynomial.coeff_sum]
  have hlin : ∀ i : Fin n,
      (MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i).coeff m =
        if m = Finsupp.single i 1 then p.coeff (Finsupp.single i 1) else 0 := by
    intro i
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases h : m = Finsupp.single i 1
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hlin]
  by_cases hm0 : m = 0
  · subst hm0
    have hne : ∀ i : Fin n, (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun i h ↦ by
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
      simp at this
    simp [hne]
  · rw [ite_eq_right (Ne.symm hm0), zero_add]
    by_cases hsingle : ∃ i : Fin n, m = Finsupp.single i 1
    · obtain ⟨i₀, rfl⟩ := hsingle
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        have hne : Finsupp.single i₀ 1 ≠ Finsupp.single j 1 := fun h ↦ by
          have := congrArg (fun f : Fin n →₀ ℕ ↦ f i₀) h
          simp [Ne.symm hji] at this
        simp [hne]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    · push Not at hsingle
      rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hsingle i)]
      by_contra hne
      have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : m.sum (fun _ k ↦ k) ≤ 1 := (MvPolynomial.le_totalDegree hmem).trans hp
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm0 (Finsupp.ext hall)
      have hmi_pos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr hi
      have himem : i ∈ m.support := Finsupp.mem_support_iff.mpr hi
      have hmi_le : m i ≤ m.sum (fun _ k ↦ k) :=
        Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) himem
      have hmi_eq : m i = 1 := le_antisymm (hmi_le.trans hle) hmi_pos
      have hrest : ∀ j, j ≠ i → m j = 0 := by
        intro j hji
        by_contra hj
        have hjmem : j ∈ m.support := Finsupp.mem_support_iff.mpr hj
        have hpair : m i + m j ≤ m.sum (fun _ k ↦ k) := by
          have hsub : ({i, j} : Finset (Fin n)) ⊆ m.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsum_le := Finset.sum_le_sum_of_subset (f := fun k ↦ m k) hsub
          rwa [Finset.sum_pair (Ne.symm hji)] at hsum_le
        omega
      refine hsingle i (Finsupp.ext fun j ↦ ?_)
      by_cases hji : j = i
      · subst hji; simp [hmi_eq]
      · simp [hji, hrest j hji]

/-- Pseudorandomness against degree-`0` polynomials holds iff `0 < ε`. -/
theorem isPseudorandomDeg_zero_iff (e : AddChar F ℂ) (D : PMF (Fin n → F)) (ε : ℝ) :
    IsPseudorandomDeg e D 0 ε ↔ 0 < ε := by
  rw [isPseudorandomDeg_iff]
  constructor
  · intro hD
    have h0 := hD 0 (by simp)
    rw [isPseudorandomAgainst_iff] at h0
    exact lt_of_le_of_lt (norm_nonneg _) h0
  · intro hε p hp
    rw [isPseudorandomAgainst_iff]
    rw [eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    simp [hε]

/-- Small-bias distributions (Definition 2.9) are equivalent to distributions pseudorandom
against all degree-`1` polynomials (Definition 2.2 with `d = 1`). -/
theorem isSmallBiasDist_iff_isPseudorandomDeg_one (e : AddChar F ℂ) (D : PMF (Fin n → F))
    (δ : ℝ) :
    IsSmallBiasDist e D δ ↔ IsPseudorandomDeg e D 1 δ := by
  rw [isSmallBiasDist_iff, isPseudorandomDeg_iff]
  constructor
  · intro hD p hp
    rw [eq_C_add_linearPoly_of_totalDegree_le_one hp, isPseudorandomAgainst_iff]
    set c := p.coeff 0
    set a := fun i ↦ p.coeff (Finsupp.single i 1)
    have hshift : ∀ μ : PMF (Fin n → F),
        pmfExpect μ (fun x ↦ e (MvPolynomial.eval x (MvPolynomial.C c + linearPoly a))) =
          e c * pmfExpect μ (fun x ↦ e (MvPolynomial.eval x (linearPoly a))) := by
      intro μ
      rw [← pmfExpect_mul_left]
      exact pmfExpect_congr fun x ↦ by
        rw [map_add, MvPolynomial.eval_C, AddChar.map_add_eq_mul]
    rw [hshift D, hshift (uniformOfFintype (Fin n → F)), ← mul_sub, norm_mul,
      norm_addChar_eq_one, one_mul]
    exact (isPseudorandomAgainst_iff ..).mp (hD a)
  · intro hD a
    exact hD (linearPoly a) (totalDegree_linearPoly_le a)

/-- Adding an independent distribution `D'` preserves pseudorandomness against a polynomial `p`
whenever `D` is pseudorandom against every translate `shiftPoly p y`. -/
theorem isPseudorandomAgainst_addDist_of_forall_shift {e : AddChar F ℂ}
    {D D' : PMF (Fin n → F)} {p : MvPolynomial (Fin n) F} {ε : ℝ}
    (h : ∀ y : Fin n → F, IsPseudorandomAgainst e D (shiftPoly p y) ε) :
    IsPseudorandomAgainst e (addDist D D') p ε := by
  rw [isPseudorandomAgainst_iff]
  have h1 : pmfExpect (addDist D D') (fun x ↦ e (MvPolynomial.eval x p)) =
      pmfExpect D' (fun y ↦ pmfExpect D (fun x ↦ e (MvPolynomial.eval x (shiftPoly p y)))) := by
    rw [pmfExpect_addDist, pmfExpect_eq_sum]
    simp_rw [pmfExpect_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_shiftPoly]
    ring
  have h2 : pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ e (MvPolynomial.eval x p)) =
      pmfExpect D' (fun y ↦
        pmfExpect (uniformOfFintype (Fin n → F))
          (fun x ↦ e (MvPolynomial.eval x (shiftPoly p y)))) := by
    have hunif : ∀ y : Fin n → F,
        pmfExpect (uniformOfFintype (Fin n → F))
            (fun x ↦ e (MvPolynomial.eval x (shiftPoly p y))) =
          pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ e (MvPolynomial.eval x p)) := by
      intro y
      have heq := pmfExpect_uniformOfFintype_equiv (Equiv.addRight y)
        (fun z ↦ e (MvPolynomial.eval z p))
      rw [← heq]
      exact pmfExpect_congr fun x ↦ by simp [eval_shiftPoly]
    simp_rw [hunif, pmfExpect_const]
  rw [h1, h2, ← pmfExpect_sub]
  exact norm_pmfExpect_lt_of_lt D' fun y ↦ (isPseudorandomAgainst_iff ..).mp (h y)

/-- Translating a polynomial preserves the modulus of every Fourier coefficient. -/
theorem norm_polyFourierCoeff_shiftPoly (e : AddChar F ℂ) (p : MvPolynomial (Fin n) F)
    (y α : Fin n → F) :
    ‖polyFourierCoeff e (shiftPoly p y) α‖ = ‖polyFourierCoeff e p α‖ := by
  have hcoeff : polyFourierCoeff e (shiftPoly p y) α =
      e (dotProduct α y) * polyFourierCoeff e p α := by
    rw [polyFourierCoeff_eq_pmfExpect, polyFourierCoeff_eq_pmfExpect, ← pmfExpect_mul_left]
    have heq := pmfExpect_uniformOfFintype_equiv (Equiv.addRight y)
      (fun z ↦ e (dotProduct α y) * e (MvPolynomial.eval z p - dotProduct α z))
    rw [← heq]
    refine pmfExpect_congr fun x ↦ ?_
    change e (MvPolynomial.eval x (shiftPoly p y) - dotProduct α x) =
      e (dotProduct α y) * e (MvPolynomial.eval (x + y) p - dotProduct α (x + y))
    rw [eval_shiftPoly, ← AddChar.map_add_eq_mul]
    congr 1
    rw [dotProduct_add]
    ring
  rw [hcoeff, norm_mul, norm_addChar_eq_one, one_mul]

end Section2Results

section PolyDegreeDrop

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem totalDegree_X_le_one {σ : Type*} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have h0 : (MvPolynomial.X i : MvPolynomial σ R) = 0 := Subsingleton.elim _ _
    simp [h0]
  · simp [MvPolynomial.totalDegree_X]

private theorem monomial_single_add_eq {σ : Type*} (i : σ) (k : ℕ) (e : σ →₀ ℕ) (r : R) :
    MvPolynomial.monomial (Finsupp.single i k + e) r =
      (MvPolynomial.X i) ^ k * MvPolynomial.monomial e r := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem finsupp_sum_single_add {σ : Type*} (i : σ) (k : ℕ) (e : σ →₀ ℕ) :
    (Finsupp.single i k + e).sum (fun _ c ↦ c) = k + e.sum (fun _ c ↦ c) := by
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

private theorem totalDegree_bind₁_le {σ τ : Type*} (f : σ → MvPolynomial τ R)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ p.totalDegree := by
  classical
  have hmon : ∀ (e : σ →₀ ℕ) (r : R),
      (MvPolynomial.bind₁ f (MvPolynomial.monomial e r)).totalDegree ≤ e.sum (fun _ c ↦ c) := by
    intro e r
    induction e using Finsupp.induction with
    | zero =>
      have h0 : MvPolynomial.monomial (0 : σ →₀ ℕ) r = MvPolynomial.C r := rfl
      rw [h0, MvPolynomial.bind₁_C_right, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    | single_add i k e hi hk ih =>
      rw [monomial_single_add_eq, finsupp_sum_single_add, map_mul, map_pow,
        MvPolynomial.bind₁_X_right]
      calc ((f i) ^ k * MvPolynomial.bind₁ f (MvPolynomial.monomial e r)).totalDegree
          ≤ ((f i) ^ k).totalDegree +
              (MvPolynomial.bind₁ f (MvPolynomial.monomial e r)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ k * 1 + e.sum (fun _ c ↦ c) :=
            Nat.add_le_add ((MvPolynomial.totalDegree_pow _ k).trans
              (Nat.mul_le_mul_left k (hf i))) ih
        _ = k + e.sum (fun _ c ↦ c) := by rw [mul_one]
  conv_lhs => rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun e he ↦ ?_
  exact (hmon e (p.coeff e)).trans (MvPolynomial.le_totalDegree he)

private theorem shiftPoly_eq_bind₁ (p : MvPolynomial (Fin n) R) (a : Fin n → R) :
    shiftPoly p a = MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [shiftPoly_C, MvPolynomial.bind₁_C_right]
  | add p q hp hq => rw [shiftPoly_add, map_add, hp, hq]
  | mul_X p i hp => rw [shiftPoly_mul, shiftPoly_X, map_mul, MvPolynomial.bind₁_X_right, hp]

/-- Shifting variables does not increase total degree. -/
theorem totalDegree_shiftPoly_le (p : MvPolynomial (Fin n) R) (a : Fin n → R) :
    (shiftPoly p a).totalDegree ≤ p.totalDegree := by
  rw [shiftPoly_eq_bind₁]
  exact totalDegree_bind₁_le _ (fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one i) (by simp))) p

/-- Discrete derivative degree drop: `p(x + a) - p(x)` has total degree at most `deg(p) - 1`. -/
theorem totalDegree_shiftPoly_sub_le (p : MvPolynomial (Fin n) R) (a : Fin n → R) :
    (shiftPoly p a - p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  have hstep : ∀ (i : Fin n) (q : MvPolynomial (Fin n) R) (m : ℕ),
      q.totalDegree ≤ m →
      (shiftPoly q a - q).totalDegree ≤ m - 1 →
      (shiftPoly (MvPolynomial.X i * q) a - MvPolynomial.X i * q).totalDegree ≤ m := by
    intro i q m hq hsub
    have hid : shiftPoly (MvPolynomial.X i * q) a - MvPolynomial.X i * q =
        MvPolynomial.X i * (shiftPoly q a - q) + MvPolynomial.C (a i) * shiftPoly q a := by
      rw [shiftPoly_mul, shiftPoly_X]
      ring
    rw [hid]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · cases m with
      | zero =>
        have hq0 : q = MvPolynomial.C (q.coeff 0) :=
          eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
        have hzero : shiftPoly q a - q = 0 := by
          rw [hq0, shiftPoly_C, sub_self]
        simp [hzero]
      | succ m' =>
        have hX : (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
          rcases subsingleton_or_nontrivial R with _ | _
          · have h0 : (MvPolynomial.X i : MvPolynomial (Fin n) R) = 0 := Subsingleton.elim _ _
            simp [h0]
          · simp [MvPolynomial.totalDegree_X]
        calc (MvPolynomial.X i * (shiftPoly q a - q)).totalDegree
            ≤ (MvPolynomial.X i).totalDegree + (shiftPoly q a - q).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + m' := Nat.add_le_add hX (by simpa using hsub)
          _ = m' + 1 := Nat.add_comm 1 m'
    · exact (totalDegree_C_mul_le _ _).trans
        ((totalDegree_shiftPoly_le q a).trans hq)
  have hpow : ∀ (i : Fin n) (k : ℕ) (q : MvPolynomial (Fin n) R) (m : ℕ),
      q.totalDegree ≤ m →
      (shiftPoly q a - q).totalDegree ≤ m - 1 →
      (shiftPoly ((MvPolynomial.X i) ^ k * q) a - (MvPolynomial.X i) ^ k * q).totalDegree ≤
        k + m - 1 := by
    intro i k
    induction k with
    | zero =>
      intro q m _ hsub
      simpa using hsub
    | succ k ih =>
      intro q m hq hsub
      have hkq : ((MvPolynomial.X i) ^ k * q).totalDegree ≤ k + m := by
        have hX : (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
          rcases subsingleton_or_nontrivial R with _ | _
          · have h0 : (MvPolynomial.X i : MvPolynomial (Fin n) R) = 0 := Subsingleton.elim _ _
            simp [h0]
          · simp [MvPolynomial.totalDegree_X]
        calc ((MvPolynomial.X i) ^ k * q).totalDegree
            ≤ ((MvPolynomial.X i) ^ k).totalDegree + q.totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ k * 1 + m := Nat.add_le_add ((MvPolynomial.totalDegree_pow _ k).trans
              (Nat.mul_le_mul_left k hX)) hq
          _ = k + m := by rw [mul_one]
      have hrew : (MvPolynomial.X i) ^ (k + 1) * q =
          MvPolynomial.X i * ((MvPolynomial.X i) ^ k * q) := by
        rw [pow_succ', mul_assoc]
      rw [hrew]
      have hs := hstep i ((MvPolynomial.X i) ^ k * q) (k + m) hkq (ih q m hq hsub)
      simpa [Nat.succ_add] using hs
  have hmon : ∀ (e : Fin n →₀ ℕ) (r : R),
      (shiftPoly (MvPolynomial.monomial e r) a - MvPolynomial.monomial e r).totalDegree ≤
        e.sum (fun _ k ↦ k) - 1 := by
    intro e r
    induction e using Finsupp.induction with
    | zero =>
      have h0 : MvPolynomial.monomial (0 : Fin n →₀ ℕ) r = MvPolynomial.C r := rfl
      rw [h0, shiftPoly_C, sub_self, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    | single_add i k e hi hk ih =>
      rw [monomial_single_add_eq, finsupp_sum_single_add]
      exact hpow i k (MvPolynomial.monomial e r) (e.sum fun _ c ↦ c)
        (MvPolynomial.totalDegree_monomial_le e r) ih
  have hdecomp : shiftPoly p a - p =
      ∑ e ∈ p.support, (shiftPoly (MvPolynomial.monomial e (p.coeff e)) a -
        MvPolynomial.monomial e (p.coeff e)) := by
    conv_lhs => rw [p.as_sum, shiftPoly_sum]
    rw [← Finset.sum_sub_distrib]
  rw [hdecomp]
  refine MvPolynomial.totalDegree_finsetSum_le fun e he ↦ ?_
  exact (hmon e (p.coeff e)).trans (Nat.sub_le_sub_right (MvPolynomial.le_totalDegree he) 1)

/-- Degree drop in the reversed subtraction order: `p(x) - p(x + a)` has total degree at most
`deg(p) - 1`. -/
theorem totalDegree_sub_shiftPoly_le (p : MvPolynomial (Fin n) R) (a : Fin n → R) :
    (p - shiftPoly p a).totalDegree ≤ p.totalDegree - 1 := by
  have hneg : p - shiftPoly p a = -(shiftPoly p a - p) := by ring
  rw [hneg, MvPolynomial.totalDegree_neg]
  exact totalDegree_shiftPoly_sub_le p a

/-- **Observation 3.4**: Adding any independent distribution `D'` to a distribution `D` that is
pseudorandom against degree-`d` polynomials preserves pseudorandomness against degree-`d`
polynomials with the same error `ε`. -/
theorem observation_3_4 {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ}
    {D D' : PMF (Fin n → F)} {d : ℕ} {ε : ℝ} (hD : IsPseudorandomDeg e D d ε) :
    IsPseudorandomDeg e (addDist D D') d ε := by
  rw [isPseudorandomDeg_iff] at hD ⊢
  intro p hp
  exact isPseudorandomAgainst_addDist_of_forall_shift fun y ↦
    hD (shiftPoly p y) ((totalDegree_shiftPoly_le p y).trans hp)

/-- Block degree of a `4n`-variate polynomial in block `k : Fin 4`: maximum total degree of the
variables `(k, i)` across all monomials in the support. -/
noncomputable def blockDegree (k : Fin 4) (q : MvPolynomial (Fin 4 × Fin n) R) : ℕ :=
  q.support.sup fun m ↦ ∑ i : Fin n, m (k, i)

private theorem blockDegree_le_iff {k : Fin 4} {q : MvPolynomial (Fin 4 × Fin n) R} {d : ℕ} :
    blockDegree k q ≤ d ↔ ∀ m ∈ q.support, ∑ i : Fin n, m (k, i) ≤ d :=
  Finset.sup_le_iff

private theorem blockDegree_zero (k : Fin 4) :
    blockDegree k (0 : MvPolynomial (Fin 4 × Fin n) R) = 0 := by
  simp [blockDegree]

private theorem blockDegree_C (k : Fin 4) (r : R) :
    blockDegree k (MvPolynomial.C r : MvPolynomial (Fin 4 × Fin n) R) = 0 := by
  refine Nat.eq_zero_of_le_zero (blockDegree_le_iff.mpr fun m hm ↦ ?_)
  have hC : (MvPolynomial.C r : MvPolynomial (Fin 4 × Fin n) R) = MvPolynomial.monomial 0 r := rfl
  rw [hC] at hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm0
  simp

private theorem blockDegree_add_le (k : Fin 4) (q₁ q₂ : MvPolynomial (Fin 4 × Fin n) R) :
    blockDegree k (q₁ + q₂) ≤ max (blockDegree k q₁) (blockDegree k q₂) := by
  classical
  refine blockDegree_le_iff.mpr fun m hm ↦ ?_
  have hmem := Finset.mem_union.mp (MvPolynomial.support_add hm)
  rcases hmem with h1 | h2
  · exact le_max_of_le_left (Finset.le_sup (f := fun s : Fin 4 × Fin n →₀ ℕ ↦ ∑ i, s (k, i)) h1)
  · exact le_max_of_le_right (Finset.le_sup (f := fun s : Fin 4 × Fin n →₀ ℕ ↦ ∑ i, s (k, i)) h2)

private theorem blockDegree_neg (k : Fin 4) (q : MvPolynomial (Fin 4 × Fin n) R) :
    blockDegree k (-q) = blockDegree k q := by
  simp [blockDegree, MvPolynomial.support_neg]

private theorem blockDegree_sub_le (k : Fin 4) (q₁ q₂ : MvPolynomial (Fin 4 × Fin n) R) :
    blockDegree k (q₁ - q₂) ≤ max (blockDegree k q₁) (blockDegree k q₂) := by
  rw [sub_eq_add_neg]
  simpa [blockDegree_neg] using blockDegree_add_le k q₁ (-q₂)

private theorem blockDegree_finsetSum_le {ι : Type*} (k : Fin 4) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4 × Fin n) R) (d : ℕ)
    (hf : ∀ i ∈ s, blockDegree k (f i) ≤ d) :
    blockDegree k (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockDegree_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (blockDegree_add_le k _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem blockDegree_mul_le (k : Fin 4) (q₁ q₂ : MvPolynomial (Fin 4 × Fin n) R) :
    blockDegree k (q₁ * q₂) ≤ blockDegree k q₁ + blockDegree k q₂ := by
  classical
  refine blockDegree_le_iff.mpr fun m hm ↦ ?_
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul q₁ q₂ hm)
  have hsplit : ∑ i : Fin n, (m₁ + m₂) (k, i) =
      (∑ i : Fin n, m₁ (k, i)) + ∑ i : Fin n, m₂ (k, i) := by
    simp [Finset.sum_add_distrib]
  rw [hsplit]
  exact Nat.add_le_add
    (Finset.le_sup (f := fun s : Fin 4 × Fin n →₀ ℕ ↦ ∑ i, s (k, i)) hm₁)
    (Finset.le_sup (f := fun s : Fin 4 × Fin n →₀ ℕ ↦ ∑ i, s (k, i)) hm₂)

private theorem blockDegree_X_le (k a : Fin 4) (i : Fin n) :
    blockDegree k (MvPolynomial.X (a, i) : MvPolynomial (Fin 4 × Fin n) R) ≤
      if a = k then 1 else 0 := by
  classical
  refine blockDegree_le_iff.mpr fun m hm ↦ ?_
  have hm_eq : m = Finsupp.single (a, i) 1 := by
    have hsub := MvPolynomial.support_monomial_subset (s := Finsupp.single (a, i) 1) (a := (1 : R))
    exact Finset.mem_singleton.mp (hsub hm)
  subst hm_eq
  split_ifs with h
  · subst h
    have h1 : ∑ j : Fin n, Finsupp.single (a, i) (1 : ℕ) (a, j) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Finsupp.single_eq_of_ne (show (a, j) ≠ (a, i) from fun eq ↦ hji (Prod.mk.inj eq).2)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    omega
  · have h0 : ∑ j : Fin n, Finsupp.single (a, i) (1 : ℕ) (k, j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Finsupp.single_eq_of_ne (show (k, j) ≠ (a, i) from fun eq ↦ h (Prod.mk.inj eq).1.symm)]
    omega

private noncomputable def addBlockPoly (a b : Fin 4) (p : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin 4 × Fin n) R :=
  MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (a, i) + MvPolynomial.X (b, i)) p

private theorem addBlockPoly_comm (a b : Fin 4) (p : MvPolynomial (Fin n) R) :
    addBlockPoly a b p = addBlockPoly b a p := by
  simp only [addBlockPoly, add_comm]

private theorem totalDegree_addBlockPoly_le (a b : Fin 4) (p : MvPolynomial (Fin n) R) :
    (addBlockPoly a b p).totalDegree ≤ p.totalDegree :=
  totalDegree_bind₁_le _ (fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (totalDegree_X_le_one (a, i)) (totalDegree_X_le_one (b, i)))) p

private theorem blockDegree_addBlockPoly_le (k a b : Fin 4) (p : MvPolynomial (Fin n) R) :
    blockDegree k (addBlockPoly a b p) ≤ if k = a ∨ k = b then p.totalDegree else 0 := by
  classical
  have hstep : ∀ i : Fin n,
      blockDegree k (MvPolynomial.X (a, i) + MvPolynomial.X (b, i) :
        MvPolynomial (Fin 4 × Fin n) R) ≤ if k = a ∨ k = b then 1 else 0 := by
    intro i
    refine (blockDegree_add_le k _ _).trans (max_le ?_ ?_)
    · refine (blockDegree_X_le k a i).trans ?_
      split_ifs <;> omega
    · refine (blockDegree_X_le k b i).trans ?_
      split_ifs <;> omega
  have hmon : ∀ (e : Fin n →₀ ℕ) (r : R),
      blockDegree k (addBlockPoly a b (MvPolynomial.monomial e r)) ≤
        if k = a ∨ k = b then e.sum (fun _ c ↦ c) else 0 := by
    intro e r
    induction e using Finsupp.induction with
    | zero =>
      have h0 : MvPolynomial.monomial (0 : Fin n →₀ ℕ) r = MvPolynomial.C r := rfl
      rw [h0, addBlockPoly, MvPolynomial.bind₁_C_right, blockDegree_C]
      exact Nat.zero_le _
    | single_add i c e hi hc ih =>
      have hmul : MvPolynomial.monomial (Finsupp.single i c + e) r =
          (MvPolynomial.X i) ^ c * MvPolynomial.monomial e r := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hsum : (Finsupp.single i c + e).sum (fun _ t ↦ t) =
          c + e.sum (fun _ t ↦ t) := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      rw [hmul, hsum, addBlockPoly, map_mul, map_pow, MvPolynomial.bind₁_X_right]
      have hpow : ∀ t : ℕ, blockDegree k
          ((MvPolynomial.X (a, i) + MvPolynomial.X (b, i) :
            MvPolynomial (Fin 4 × Fin n) R) ^ t) ≤ t * (if k = a ∨ k = b then 1 else 0) := by
        intro t
        induction t with
        | zero =>
          simpa using (blockDegree_C (R := R) (n := n) k 1).le
        | succ t iht =>
          rw [pow_succ]
          calc blockDegree k (_ * _)
              ≤ blockDegree k _ + blockDegree k _ := blockDegree_mul_le k _ _
            _ ≤ t * (if k = a ∨ k = b then 1 else 0) + (if k = a ∨ k = b then 1 else 0) :=
                Nat.add_le_add iht (hstep i)
            _ = (t + 1) * (if k = a ∨ k = b then 1 else 0) := by ring
      calc blockDegree k (_ * addBlockPoly a b (MvPolynomial.monomial e r))
          ≤ blockDegree k _ + blockDegree k (addBlockPoly a b (MvPolynomial.monomial e r)) :=
            blockDegree_mul_le k _ _
        _ ≤ c * (if k = a ∨ k = b then 1 else 0) +
              (if k = a ∨ k = b then e.sum (fun _ t ↦ t) else 0) :=
            Nat.add_le_add (hpow c) ih
        _ = if k = a ∨ k = b then c + e.sum (fun _ t ↦ t) else 0 := by
            split_ifs <;> ring
  conv_lhs => rw [p.as_sum, addBlockPoly, map_sum]
  refine blockDegree_finsetSum_le k _ _ _ fun e he ↦ ?_
  refine (hmon e (p.coeff e)).trans ?_
  split_ifs
  · exact MvPolynomial.le_totalDegree he
  · exact le_rfl

private theorem blockDegree_addBlockPoly_sub_le {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (p : MvPolynomial (Fin n) R) :
    blockDegree a (addBlockPoly a b p - addBlockPoly a c p) ≤ p.totalDegree - 1 := by
  classical
  have hXb : ∀ i : Fin n, blockDegree a (MvPolynomial.X (b, i) :
      MvPolynomial (Fin 4 × Fin n) R) = 0 := fun i ↦
    Nat.eq_zero_of_le_zero ((blockDegree_X_le a b i).trans (by simp [Ne.symm hab]))
  have hXc : ∀ i : Fin n, blockDegree a (MvPolynomial.X (c, i) :
      MvPolynomial (Fin 4 × Fin n) R) = 0 := fun i ↦
    Nat.eq_zero_of_le_zero ((blockDegree_X_le a c i).trans (by simp [Ne.symm hac]))
  have hstep : ∀ (i : Fin n) (q : MvPolynomial (Fin n) R) (m : ℕ),
      q.totalDegree ≤ m →
      blockDegree a (addBlockPoly a b q - addBlockPoly a c q) ≤ m - 1 →
      blockDegree a (addBlockPoly a b (MvPolynomial.X i * q) -
        addBlockPoly a c (MvPolynomial.X i * q)) ≤ m := by
    intro i q m hq hsub
    have hid : addBlockPoly a b (MvPolynomial.X i * q) -
        addBlockPoly a c (MvPolynomial.X i * q) =
        MvPolynomial.X (a, i) * (addBlockPoly a b q - addBlockPoly a c q) +
          (MvPolynomial.X (b, i) * addBlockPoly a b q -
            MvPolynomial.X (c, i) * addBlockPoly a c q) := by
      simp only [addBlockPoly, map_mul, MvPolynomial.bind₁_X_right]
      ring
    rw [hid]
    refine (blockDegree_add_le a _ _).trans
      (max_le ?_ ((blockDegree_sub_le a _ _).trans (max_le ?_ ?_)))
    · cases m with
      | zero =>
        have hq0 : q = MvPolynomial.C (q.coeff 0) :=
          eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
        have hzero : addBlockPoly a b q - addBlockPoly a c q = 0 := by
          rw [hq0, addBlockPoly, addBlockPoly, MvPolynomial.bind₁_C_right,
            MvPolynomial.bind₁_C_right, sub_self]
        simp [hzero, blockDegree_zero]
      | succ m' =>
        calc blockDegree a (MvPolynomial.X (a, i) * (addBlockPoly a b q - addBlockPoly a c q))
            ≤ blockDegree a (MvPolynomial.X (a, i)) +
                blockDegree a (addBlockPoly a b q - addBlockPoly a c q) :=
              blockDegree_mul_le a _ _
          _ ≤ 1 + m' := Nat.add_le_add
              ((blockDegree_X_le a a i).trans (by simp)) (by simpa using hsub)
          _ = m' + 1 := Nat.add_comm 1 m'
    · calc blockDegree a (MvPolynomial.X (b, i) * addBlockPoly a b q)
          ≤ blockDegree a (MvPolynomial.X (b, i)) + blockDegree a (addBlockPoly a b q) :=
            blockDegree_mul_le a _ _
        _ ≤ 0 + q.totalDegree := by
            rw [hXb i]
            exact Nat.add_le_add_left
              ((blockDegree_addBlockPoly_le a a b q).trans (by simp)) 0
        _ ≤ m := by simpa using hq
    · calc blockDegree a (MvPolynomial.X (c, i) * addBlockPoly a c q)
          ≤ blockDegree a (MvPolynomial.X (c, i)) + blockDegree a (addBlockPoly a c q) :=
            blockDegree_mul_le a _ _
        _ ≤ 0 + q.totalDegree := by
            rw [hXc i]
            exact Nat.add_le_add_left
              ((blockDegree_addBlockPoly_le a a c q).trans (by simp)) 0
        _ ≤ m := by simpa using hq
  have hpow : ∀ (i : Fin n) (k : ℕ) (q : MvPolynomial (Fin n) R) (m : ℕ),
      q.totalDegree ≤ m →
      blockDegree a (addBlockPoly a b q - addBlockPoly a c q) ≤ m - 1 →
      blockDegree a (addBlockPoly a b ((MvPolynomial.X i) ^ k * q) -
        addBlockPoly a c ((MvPolynomial.X i) ^ k * q)) ≤ k + m - 1 := by
    intro i k
    induction k with
    | zero =>
      intro q m _ hsub
      simpa using hsub
    | succ k ih =>
      intro q m hq hsub
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
        rcases subsingleton_or_nontrivial R with _ | _
        · have h0 : (MvPolynomial.X i : MvPolynomial (Fin n) R) = 0 := Subsingleton.elim _ _
          simp [h0]
        · simp [MvPolynomial.totalDegree_X]
      have hkq : ((MvPolynomial.X i) ^ k * q).totalDegree ≤ k + m := by
        calc ((MvPolynomial.X i) ^ k * q).totalDegree
            ≤ ((MvPolynomial.X i) ^ k).totalDegree + q.totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ k * 1 + m := Nat.add_le_add ((MvPolynomial.totalDegree_pow _ k).trans
              (Nat.mul_le_mul_left k hX)) hq
          _ = k + m := by rw [mul_one]
      have hrew : (MvPolynomial.X i) ^ (k + 1) * q =
          MvPolynomial.X i * ((MvPolynomial.X i) ^ k * q) := by
        rw [pow_succ', mul_assoc]
      rw [hrew]
      have hs := hstep i ((MvPolynomial.X i) ^ k * q) (k + m) hkq (ih q m hq hsub)
      simpa [Nat.succ_add] using hs
  have hmon : ∀ (e : Fin n →₀ ℕ) (r : R),
      blockDegree a (addBlockPoly a b (MvPolynomial.monomial e r) -
        addBlockPoly a c (MvPolynomial.monomial e r)) ≤ e.sum (fun _ k ↦ k) - 1 := by
    intro e r
    induction e using Finsupp.induction with
    | zero =>
      have h0 : MvPolynomial.monomial (0 : Fin n →₀ ℕ) r = MvPolynomial.C r := rfl
      rw [h0, addBlockPoly, addBlockPoly, MvPolynomial.bind₁_C_right,
        MvPolynomial.bind₁_C_right, sub_self, blockDegree_zero]
      exact Nat.zero_le _
    | single_add i k e hi hk ih =>
      have hmul : MvPolynomial.monomial (Finsupp.single i k + e) r =
          (MvPolynomial.X i) ^ k * MvPolynomial.monomial e r := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hsum : (Finsupp.single i k + e).sum (fun _ t ↦ t) =
          k + e.sum (fun _ t ↦ t) := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      rw [hmul, hsum]
      exact hpow i k (MvPolynomial.monomial e r) (e.sum fun _ t ↦ t)
        (MvPolynomial.totalDegree_monomial_le e r) ih
  have hdecomp : addBlockPoly a b p - addBlockPoly a c p =
      ∑ e ∈ p.support, (addBlockPoly a b (MvPolynomial.monomial e (p.coeff e)) -
        addBlockPoly a c (MvPolynomial.monomial e (p.coeff e))) := by
    conv_lhs => rw [p.as_sum]
    rw [addBlockPoly, addBlockPoly, map_sum, map_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [hdecomp]
  refine blockDegree_finsetSum_le a _ _ _ fun e he ↦ ?_
  exact (hmon e (p.coeff e)).trans (Nat.sub_le_sub_right (MvPolynomial.le_totalDegree he) 1)

/-- **Observation 4.6**: The derivation polynomial `Δp(x', x'', y', y'')` has total degree at most
`deg(p)`, and for each of the four variable blocks `x'`, `x''`, `y'`, `y''`, the total degree of
variables from that block in every monomial is at most `deg(p) - 1`. -/
theorem observation_4_6 (p : MvPolynomial (Fin n) R) :
    (derivationPoly p).totalDegree ≤ p.totalDegree ∧
      ∀ k : Fin 4, blockDegree k (derivationPoly p) ≤ p.totalDegree - 1 := by
  have hdp : derivationPoly p =
      addBlockPoly 0 2 p - addBlockPoly 1 2 p - addBlockPoly 0 3 p + addBlockPoly 1 3 p :=
    derivationPoly_eq p
  constructor
  · rw [hdp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_addBlockPoly_le 1 3 p))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_addBlockPoly_le 0 3 p))
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (totalDegree_addBlockPoly_le 0 2 p) (totalDegree_addBlockPoly_le 1 2 p))
  · intro k
    fin_cases k
    · have h0 : derivationPoly p =
          (addBlockPoly 0 2 p - addBlockPoly 0 3 p) -
            (addBlockPoly 1 2 p - addBlockPoly 1 3 p) := by rw [hdp]; ring
      rw [h0]
      refine (blockDegree_sub_le 0 _ _).trans (max_le
        (blockDegree_addBlockPoly_sub_le (by decide) (by decide) p) ?_)
      refine (blockDegree_sub_le 0 _ _).trans (max_le ?_ ?_)
      · exact (blockDegree_addBlockPoly_le 0 1 2 p).trans (by simp)
      · exact (blockDegree_addBlockPoly_le 0 1 3 p).trans (by simp)
    · have h1 : derivationPoly p =
          (addBlockPoly 0 2 p - addBlockPoly 0 3 p) +
            (addBlockPoly 1 3 p - addBlockPoly 1 2 p) := by rw [hdp]; ring
      rw [h1]
      refine (blockDegree_add_le 1 _ _).trans (max_le ?_
        (blockDegree_addBlockPoly_sub_le (by decide) (by decide) p))
      refine (blockDegree_sub_le 1 _ _).trans (max_le ?_ ?_)
      · exact (blockDegree_addBlockPoly_le 1 0 2 p).trans (by simp)
      · exact (blockDegree_addBlockPoly_le 1 0 3 p).trans (by simp)
    · have h2 : derivationPoly p =
          (addBlockPoly 2 0 p - addBlockPoly 2 1 p) -
            (addBlockPoly 3 0 p - addBlockPoly 3 1 p) := by
        rw [hdp, addBlockPoly_comm 0 2, addBlockPoly_comm 1 2, addBlockPoly_comm 0 3,
          addBlockPoly_comm 1 3]
        ring
      rw [h2]
      refine (blockDegree_sub_le 2 _ _).trans (max_le
        (blockDegree_addBlockPoly_sub_le (by decide) (by decide) p) ?_)
      refine (blockDegree_sub_le 2 _ _).trans (max_le ?_ ?_)
      · exact (blockDegree_addBlockPoly_le 2 3 0 p).trans (by simp)
      · exact (blockDegree_addBlockPoly_le 2 3 1 p).trans (by simp)
    · have h3 : derivationPoly p =
          (addBlockPoly 2 0 p - addBlockPoly 2 1 p) +
            (addBlockPoly 3 1 p - addBlockPoly 3 0 p) := by
        rw [hdp, addBlockPoly_comm 0 2, addBlockPoly_comm 1 2, addBlockPoly_comm 0 3,
          addBlockPoly_comm 1 3]
        ring
      rw [h3]
      refine (blockDegree_add_le 3 _ _).trans (max_le ?_
        (blockDegree_addBlockPoly_sub_le (by decide) (by decide) p))
      refine (blockDegree_sub_le 3 _ _).trans (max_le ?_ ?_)
      · exact (blockDegree_addBlockPoly_le 3 2 0 p).trans (by simp)
      · exact (blockDegree_addBlockPoly_le 3 2 1 p).trans (by simp)

private theorem totalDegree_finset_prod_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Specializing `derivationPoly p` by fixing three of the four input blocks leaves a polynomial
in the remaining block of total degree at most `deg(p) - 1` (consequence of Observation 4.6). -/
theorem totalDegree_derivation_slice_le (p : MvPolynomial (Fin n) R) (k : Fin 4)
    (fixed : Fin 4 → Fin n → R) :
    (MvPolynomial.bind₁
      (fun j : Fin 4 × Fin n ↦
        if j.1 = k then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2))
      (derivationPoly p)).totalDegree ≤ p.totalDegree - 1 := by
  classical
  have hmon : ∀ (m : Fin 4 × Fin n →₀ ℕ) (r : R),
      (MvPolynomial.bind₁
        (fun j : Fin 4 × Fin n ↦
          if j.1 = k then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2))
        (MvPolynomial.monomial m r)).totalDegree ≤ ∑ i : Fin n, m (k, i) := by
    intro m r
    rw [MvPolynomial.bind₁_monomial]
    refine (totalDegree_C_mul_le _ _).trans ?_
    calc (∏ j ∈ m.support,
            (if j.1 = k then MvPolynomial.X j.2
              else MvPolynomial.C (fixed j.1 j.2)) ^ m j).totalDegree
        ≤ ∑ j ∈ m.support,
            ((if j.1 = k then MvPolynomial.X j.2
              else MvPolynomial.C (fixed j.1 j.2)) ^ m j).totalDegree :=
          totalDegree_finset_prod_le _ _
      _ ≤ ∑ j ∈ m.support, if j.1 = k then m j else 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with hjk
          · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
            rcases subsingleton_or_nontrivial R with _ | _
            · have h0 : (MvPolynomial.X j.2 : MvPolynomial (Fin n) R) = 0 := Subsingleton.elim _ _
              simp [h0]
            · simp [MvPolynomial.totalDegree_X]
          · rw [← map_pow, MvPolynomial.totalDegree_C]
      _ ≤ ∑ j : Fin 4 × Fin n, if j.1 = k then m j else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ∑ i : Fin n, m (k, i) := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk
            simp [hbk]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [(derivationPoly p).as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  refine (hmon m ((derivationPoly p).coeff m)).trans ?_
  exact blockDegree_le_iff.mp ((observation_4_6 p).2 k) m hm

end PolyDegreeDrop

end Papers.toc_v005a003
