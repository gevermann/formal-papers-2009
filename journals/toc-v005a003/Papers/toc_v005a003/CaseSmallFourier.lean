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

public import Papers.toc_v005a003.Prelims
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Case I — Polynomials with No Large Fourier Coefficients

This module proves Lemma 3.2 and all Section 4 lemmas of Shachar Lovett,
"Unconditional Pseudorandom Generators for Low-Degree Polynomials"
(Theory of Computing, 2009, `doi:10.4086/toc.2009.v005a003`).

## Main definitions

* `Papers.«toc-v005a003».derivExpect`: four-fold expectation
  `𝔼_{x' ∈ D₁, x'' ∈ D₂, y' ∈ D₃, y'' ∈ D₄}[e(Δp(x', x'', y', y''))]`.

## Main results

* `Papers.«toc-v005a003».lemma_4_2`: `‖𝔼_{x,y ∈ D}[e(p(x + y))]‖⁴ ≤ 𝔼_{x',x'',y',y'' ∈ D}[e(Δp)]`
  (Lemma 4.2).
* `Papers.«toc-v005a003».corollary_4_3`: `𝔼_{x',x'',y',y'' ∈ D}[e(Δp)]` is real and nonnegative
  (Corollary 4.3).
* `Papers.«toc-v005a003».lemma_4_4`: `𝔼_{x',x'',y',y'' ∈ U}[e(Δp)] = ∑_α ‖p̂_α‖⁴` (Lemma 4.4).
* `Papers.«toc-v005a003».lemma_4_5`: `‖𝔼_{U⁴}[e(Δp)]‖ < ε⁴ / 100` when `∀ α, ‖p̂_α‖ < ε² / 10`
  (Lemma 4.5).
* `Papers.«toc-v005a003».lemma_4_7`: hybrid bound `‖𝔼_{D⁴}[e(Δp)] - 𝔼_{U⁴}[e(Δp)]‖ < 4 δ`
  (Lemma 4.7).
* `Papers.«toc-v005a003».lemma_3_2`: if all Fourier coefficients of `p` satisfy `‖p̂_α‖ < ε² / 10`
  and `D` is pseudorandom against degree-`(d - 1)` polynomials with error `ε⁴ / 400`, then `D + D`
  is pseudorandom against `p` with error `ε` (Lemma 3.2).
-/

public section

namespace Papers.toc_v005a003

open Finset Cslib.Probability.PMF
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Four-fold expectation `𝔼_{x' ∈ D₁, x'' ∈ D₂, y' ∈ D₃, y'' ∈ D₄}[e(Δp(x', x'', y', y''))]`. -/
noncomputable def derivExpect (e : AddChar F ℂ) (D₁ D₂ D₃ D₄ : PMF (Fin n → F))
    (p : MvPolynomial (Fin n) F) : ℂ :=
  pmfExpect D₁ fun x' ↦
    pmfExpect D₂ fun x'' ↦
      pmfExpect D₃ fun y' ↦
        pmfExpect D₄ fun y'' ↦
          e (derivationFun p x' x'' y' y'')

/-- Expansion of `derivExpect` as a four-fold iterated expectation. -/
theorem derivExpect_eq_pmfExpect (e : AddChar F ℂ) (D₁ D₂ D₃ D₄ : PMF (Fin n → F))
    (p : MvPolynomial (Fin n) F) :
    derivExpect e D₁ D₂ D₃ D₄ p =
      pmfExpect D₁ fun x' ↦
        pmfExpect D₂ fun x'' ↦
          pmfExpect D₃ fun y' ↦
            pmfExpect D₄ fun y'' ↦
              e (derivationFun p x' x'' y' y'') := by
  rw [derivExpect]

private theorem pmfExpect_comm {α β : Type*} [Fintype α] [Fintype β]
    (D₁ : PMF α) (D₂ : PMF β) (f : α → β → ℂ) :
    pmfExpect D₁ (fun a ↦ pmfExpect D₂ (fun b ↦ f a b)) =
      pmfExpect D₂ (fun b ↦ pmfExpect D₁ (fun a ↦ f a b)) := by
  simp_rw [pmfExpect_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private theorem derivExpect_diag_eq_norm_sq (e : AddChar F ℂ) (D : PMF (Fin n → F))
    (p : MvPolynomial (Fin n) F) :
    derivExpect e D D D D p =
      ((∑ y' : Fin n → F, ∑ y'' : Fin n → F,
          (D y').toReal * (D y'').toReal *
            ‖pmfExpect D (fun x ↦
              e (MvPolynomial.eval (x + y') p - MvPolynomial.eval (x + y'') p))‖ ^ 2 : ℝ) : ℂ) := by
  have hreorder : derivExpect e D D D D p =
      pmfExpect D fun y' ↦ pmfExpect D fun y'' ↦
        pmfExpect D fun x' ↦ pmfExpect D fun x'' ↦
          e (derivationFun p x' x'' y' y'') := by
    rw [derivExpect_eq_pmfExpect]
    calc pmfExpect D (fun x' ↦ pmfExpect D fun x'' ↦ pmfExpect D fun y' ↦
            pmfExpect D fun y'' ↦ e (derivationFun p x' x'' y' y''))
        = pmfExpect D (fun x' ↦ pmfExpect D fun y' ↦ pmfExpect D fun x'' ↦
            pmfExpect D fun y'' ↦ e (derivationFun p x' x'' y' y'')) :=
          pmfExpect_congr fun x' ↦ pmfExpect_comm D D _
      _ = pmfExpect D (fun y' ↦ pmfExpect D fun x' ↦ pmfExpect D fun x'' ↦
            pmfExpect D fun y'' ↦ e (derivationFun p x' x'' y' y'')) :=
          pmfExpect_comm D D _
      _ = pmfExpect D (fun y' ↦ pmfExpect D fun x' ↦ pmfExpect D fun y'' ↦
            pmfExpect D fun x'' ↦ e (derivationFun p x' x'' y' y'')) :=
          pmfExpect_congr fun y' ↦ pmfExpect_congr fun x' ↦ pmfExpect_comm D D _
      _ = pmfExpect D (fun y' ↦ pmfExpect D fun y'' ↦ pmfExpect D fun x' ↦
            pmfExpect D fun x'' ↦ e (derivationFun p x' x'' y' y'')) :=
          pmfExpect_congr fun y' ↦ pmfExpect_comm D D _
  have hinner : ∀ y' y'' : Fin n → F,
      (pmfExpect D fun x' ↦ pmfExpect D fun x'' ↦ e (derivationFun p x' x'' y' y'')) =
        ((‖pmfExpect D (fun x ↦
            e (MvPolynomial.eval (x + y') p - MvPolynomial.eval (x + y'') p))‖ ^ 2 : ℝ) : ℂ) := by
    intro y' y''
    have hsplit : ∀ x' x'' : Fin n → F,
        e (derivationFun p x' x'' y' y'') =
          e (MvPolynomial.eval (x' + y') p - MvPolynomial.eval (x' + y'') p) *
            starRingEnd ℂ
              (e (MvPolynomial.eval (x'' + y') p - MvPolynomial.eval (x'' + y'') p)) := by
      intro x' x''
      rw [star_addChar_apply, ← AddChar.map_add_eq_mul, derivationFun_eq]
      congr 1
      ring
    simp_rw [hsplit, pmfExpect_mul_left, pmfExpect_mul_right, pmfExpect_star]
    rw [Complex.ofReal_pow, Complex.mul_conj']
  rw [hreorder]
  simp_rw [hinner, pmfExpect_eq_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y'' _ ↦ ?_
  ring

/-- **Corollary 4.3**: For any distribution `D` over `Fⁿ` and any polynomial `p`,
`𝔼_{x', x'', y', y'' ∈ D}[e(Δp(x', x'', y', y''))]` is real and nonnegative. -/
theorem corollary_4_3 (e : AddChar F ℂ) (D : PMF (Fin n → F)) (p : MvPolynomial (Fin n) F) :
    (derivExpect e D D D D p).im = 0 ∧ 0 ≤ (derivExpect e D D D D p).re := by
  rw [derivExpect_diag_eq_norm_sq]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact Finset.sum_nonneg fun y' _ ↦ Finset.sum_nonneg fun y'' _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _)

/-- **Lemma 4.2**: For any distribution `D` over `Fⁿ` and any polynomial `p`,
`‖𝔼_{x, y ∈ D}[e(p(x + y))]‖⁴ ≤ 𝔼_{x', x'', y', y'' ∈ D}[e(Δp(x', x'', y', y''))]`. -/
theorem lemma_4_2 (e : AddChar F ℂ) (D : PMF (Fin n → F)) (p : MvPolynomial (Fin n) F) :
    ‖pmfExpect (addDist D D) (fun z ↦ e (MvPolynomial.eval z p))‖ ^ 4 ≤
      (derivExpect e D D D D p).re := by
  let mid : ℂ :=
    pmfExpect D fun x ↦ pmfExpect D fun y' ↦ pmfExpect D fun y'' ↦
      e (MvPolynomial.eval (x + y') p - MvPolynomial.eval (x + y'') p)
  have hmid_eq : mid =
      ((∑ x : Fin n → F, (D x).toReal *
          ‖pmfExpect D (fun y ↦ e (MvPolynomial.eval (x + y) p))‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ x : Fin n → F,
        (pmfExpect D fun y' ↦ pmfExpect D fun y'' ↦
            e (MvPolynomial.eval (x + y') p - MvPolynomial.eval (x + y'') p)) =
          ((‖pmfExpect D (fun y ↦ e (MvPolynomial.eval (x + y) p))‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hsplit : ∀ y' y'' : Fin n → F,
          e (MvPolynomial.eval (x + y') p - MvPolynomial.eval (x + y'') p) =
            e (MvPolynomial.eval (x + y') p) *
              starRingEnd ℂ (e (MvPolynomial.eval (x + y'') p)) := by
        intro y' y''
        rw [star_addChar_apply, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
      simp_rw [hsplit, pmfExpect_mul_left, pmfExpect_mul_right, pmfExpect_star]
      rw [Complex.ofReal_pow, Complex.mul_conj']
    simp_rw [mid, hinner, pmfExpect_ofReal]
  have hstep1 : ‖pmfExpect (addDist D D) (fun z ↦ e (MvPolynomial.eval z p))‖ ^ 2 ≤ mid.re := by
    rw [pmfExpect_addDist, hmid_eq, Complex.ofReal_re]
    exact claim_2_6 D (fun x ↦ pmfExpect D (fun y ↦ e (MvPolynomial.eval (x + y) p)))
  have hmid_re_nonneg : 0 ≤ mid.re := le_trans (sq_nonneg _) hstep1
  have hmid_norm : ‖mid‖ = mid.re := by
    rw [hmid_eq, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hmid_prod : mid =
      pmfExpect (prodDist D D) (fun q : (Fin n → F) × (Fin n → F) ↦
        pmfExpect D (fun x ↦
          e (MvPolynomial.eval (x + q.1) p - MvPolynomial.eval (x + q.2) p))) := by
    rw [pmfExpect_prodDist]
    dsimp only [mid]
    calc pmfExpect D (fun x ↦ pmfExpect D fun y' ↦ pmfExpect D fun y'' ↦
            e (MvPolynomial.eval (x + y') p - MvPolynomial.eval (x + y'') p))
        = pmfExpect D (fun y' ↦ pmfExpect D fun x ↦ pmfExpect D fun y'' ↦
            e (MvPolynomial.eval (x + y') p - MvPolynomial.eval (x + y'') p)) :=
          pmfExpect_comm D D _
      _ = pmfExpect D (fun y' ↦ pmfExpect D fun y'' ↦ pmfExpect D fun x ↦
            e (MvPolynomial.eval (x + y') p - MvPolynomial.eval (x + y'') p)) :=
          pmfExpect_congr fun y' ↦ pmfExpect_comm D D _
  have hstep2 : ‖mid‖ ^ 2 ≤ (derivExpect e D D D D p).re := by
    rw [hmid_prod]
    have hcs := claim_2_6 (prodDist D D)
      (fun q : (Fin n → F) × (Fin n → F) ↦
        pmfExpect D (fun x ↦
          e (MvPolynomial.eval (x + q.1) p - MvPolynomial.eval (x + q.2) p)))
    refine hcs.trans_eq ?_
    rw [derivExpect_diag_eq_norm_sq, Complex.ofReal_re, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun y'' _ ↦ ?_
    rw [prodDist_apply_toReal]
  have hpow4 : ‖pmfExpect (addDist D D) (fun z ↦ e (MvPolynomial.eval z p))‖ ^ 4 =
      (‖pmfExpect (addDist D D) (fun z ↦ e (MvPolynomial.eval z p))‖ ^ 2) ^ 2 := by ring
  rw [hpow4]
  calc (‖pmfExpect (addDist D D) (fun z ↦ e (MvPolynomial.eval z p))‖ ^ 2) ^ 2
      ≤ mid.re ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
    _ = ‖mid‖ ^ 2 := by rw [hmid_norm]
    _ ≤ (derivExpect e D D D D p).re := hstep2

/-- **Lemma 4.4**: Under uniform independent inputs `x', x'', y', y'' ∈ U`,
`𝔼[e(Δp(x', x'', y', y''))] = ∑_{α ∈ Fⁿ} ‖p̂_α‖⁴`. -/
theorem lemma_4_4 {e : AddChar F ℂ} (he : e ≠ 1) (p : MvPolynomial (Fin n) F) :
    derivExpect e (uniformOfFintype (Fin n → F)) (uniformOfFintype (Fin n → F))
        (uniformOfFintype (Fin n → F)) (uniformOfFintype (Fin n → F)) p =
      ((∑ α : Fin n → F, ‖polyFourierCoeff e p α‖ ^ 4 : ℝ) : ℂ) := by
  classical
  set U := uniformOfFintype (Fin n → F)
  have hpos_exp : ∀ z : Fin n → F,
      e (MvPolynomial.eval z p) =
        ∑ α : Fin n → F, polyFourierCoeff e p α * e (dotProduct α z) := fun z ↦ by
    simp_rw [polyFourierCoeff_eq_fourierCoeff]
    exact fourier_inversion he (fun x ↦ e (MvPolynomial.eval x p)) z
  have hneg_exp : ∀ z : Fin n → F,
      e (-(MvPolynomial.eval z p)) =
        ∑ α : Fin n → F, starRingEnd ℂ (polyFourierCoeff e p α) * e (-(dotProduct α z)) := by
    intro z
    rw [← star_addChar_apply, hpos_exp z, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_mul, star_addChar_apply]
  have hexpand : ∀ x' x'' y' y'' : Fin n → F,
      e (derivationFun p x' x'' y' y'') =
        ∑ α₁ : Fin n → F, ∑ α₂ : Fin n → F, ∑ α₃ : Fin n → F, ∑ α₄ : Fin n → F,
          (polyFourierCoeff e p α₁ * starRingEnd ℂ (polyFourierCoeff e p α₂) *
              starRingEnd ℂ (polyFourierCoeff e p α₃) * polyFourierCoeff e p α₄) *
            (e (dotProduct (α₁ - α₃) x') * e (dotProduct (α₄ - α₂) x'') *
              e (dotProduct (α₁ - α₂) y') * e (dotProduct (α₄ - α₃) y'')) := by
    intro x' x'' y' y''
    have hprod : e (derivationFun p x' x'' y' y'') =
        e (MvPolynomial.eval (x' + y') p) *
          e (-(MvPolynomial.eval (x'' + y') p)) *
          e (-(MvPolynomial.eval (x' + y'') p)) *
          e (MvPolynomial.eval (x'' + y'') p) := by
      rw [derivationFun_eq, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hprod, hpos_exp (x' + y'), hneg_exp (x'' + y'), hneg_exp (x' + y''), hpos_exp (x'' + y'')]
    have h4sum : ∀ (f₁ f₂ f₃ f₄ : (Fin n → F) → ℂ),
        (∑ α₁, f₁ α₁) * (∑ α₂, f₂ α₂) * (∑ α₃, f₃ α₃) * (∑ α₄, f₄ α₄) =
          ∑ α₁, ∑ α₂, ∑ α₃, ∑ α₄, f₁ α₁ * f₂ α₂ * f₃ α₃ * f₄ α₄ := by
      intro f₁ f₂ f₃ f₄
      calc (∑ α₁, f₁ α₁) * (∑ α₂, f₂ α₂) * (∑ α₃, f₃ α₃) * (∑ α₄, f₄ α₄)
          = (∑ α₁, f₁ α₁) * ((∑ α₂, f₂ α₂) * ((∑ α₃, f₃ α₃) * (∑ α₄, f₄ α₄))) := by ring
        _ = ∑ α₁, f₁ α₁ * ((∑ α₂, f₂ α₂) * ((∑ α₃, f₃ α₃) * (∑ α₄, f₄ α₄))) := by
            rw [Finset.sum_mul]
        _ = ∑ α₁, ∑ α₂, f₁ α₁ * (f₂ α₂ * ((∑ α₃, f₃ α₃) * (∑ α₄, f₄ α₄))) := by
            refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ α₁, ∑ α₂, ∑ α₃, f₁ α₁ * (f₂ α₂ * (f₃ α₃ * (∑ α₄, f₄ α₄))) := by
            refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        _ = ∑ α₁, ∑ α₂, ∑ α₃, ∑ α₄, f₁ α₁ * f₂ α₂ * f₃ α₃ * f₄ α₄ := by
            refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦
              Finset.sum_congr rfl fun α₃ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α₄ _ ↦ by ring
    rw [h4sum]
    refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦
      Finset.sum_congr rfl fun α₃ _ ↦ Finset.sum_congr rfl fun α₄ _ ↦ ?_
    have hchar : e (dotProduct α₁ (x' + y')) * e (-(dotProduct α₂ (x'' + y'))) *
        e (-(dotProduct α₃ (x' + y''))) * e (dotProduct α₄ (x'' + y'')) =
        e (dotProduct (α₁ - α₃) x') * e (dotProduct (α₄ - α₂) x'') *
          e (dotProduct (α₁ - α₂) y') * e (dotProduct (α₄ - α₃) y'') := by
      simp_rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [dotProduct_add, sub_dotProduct]
      ring
    calc polyFourierCoeff e p α₁ * e (dotProduct α₁ (x' + y')) *
          (starRingEnd ℂ (polyFourierCoeff e p α₂) * e (-(dotProduct α₂ (x'' + y')))) *
          (starRingEnd ℂ (polyFourierCoeff e p α₃) * e (-(dotProduct α₃ (x' + y'')))) *
          (polyFourierCoeff e p α₄ * e (dotProduct α₄ (x'' + y'')))
        = (polyFourierCoeff e p α₁ * starRingEnd ℂ (polyFourierCoeff e p α₂) *
            starRingEnd ℂ (polyFourierCoeff e p α₃) * polyFourierCoeff e p α₄) *
          (e (dotProduct α₁ (x' + y')) * e (-(dotProduct α₂ (x'' + y'))) *
            e (-(dotProduct α₃ (x' + y''))) * e (dotProduct α₄ (x'' + y''))) := by ring
      _ = _ := by rw [hchar]
  rw [derivExpect_eq_pmfExpect]
  simp_rw [hexpand, pmfExpect_sum]
  have hterm : ∀ α₁ α₂ α₃ α₄ : Fin n → F,
      (pmfExpect U fun x' ↦ pmfExpect U fun x'' ↦ pmfExpect U fun y' ↦ pmfExpect U fun y'' ↦
        (polyFourierCoeff e p α₁ * starRingEnd ℂ (polyFourierCoeff e p α₂) *
            starRingEnd ℂ (polyFourierCoeff e p α₃) * polyFourierCoeff e p α₄) *
          (e (dotProduct (α₁ - α₃) x') * e (dotProduct (α₄ - α₂) x'') *
            e (dotProduct (α₁ - α₂) y') * e (dotProduct (α₄ - α₃) y''))) =
        (polyFourierCoeff e p α₁ * starRingEnd ℂ (polyFourierCoeff e p α₂) *
            starRingEnd ℂ (polyFourierCoeff e p α₃) * polyFourierCoeff e p α₄) *
          ((if α₁ - α₃ = 0 then (1 : ℂ) else 0) * (if α₄ - α₂ = 0 then 1 else 0) *
            (if α₁ - α₂ = 0 then 1 else 0) * (if α₄ - α₃ = 0 then 1 else 0)) := by
    intro α₁ α₂ α₃ α₄
    simp only [U, pmfExpect_mul_left, pmfExpect_mul_right, expect_addChar_dotProduct he]
  simp_rw [hterm]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  rw [Finset.sum_eq_single α₁]
  · rw [Finset.sum_eq_single α₁]
    · rw [Finset.sum_eq_single α₁]
      · simp only [sub_self, ↓reduceIte, mul_one]
        have hsq : polyFourierCoeff e p α₁ * starRingEnd ℂ (polyFourierCoeff e p α₁) =
            ((‖polyFourierCoeff e p α₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow, Complex.mul_conj']
        calc polyFourierCoeff e p α₁ * starRingEnd ℂ (polyFourierCoeff e p α₁) *
              starRingEnd ℂ (polyFourierCoeff e p α₁) * polyFourierCoeff e p α₁
            = (polyFourierCoeff e p α₁ * starRingEnd ℂ (polyFourierCoeff e p α₁)) *
              (polyFourierCoeff e p α₁ * starRingEnd ℂ (polyFourierCoeff e p α₁)) := by ring
          _ = ((‖polyFourierCoeff e p α₁‖ ^ 2 : ℝ) : ℂ) *
              ((‖polyFourierCoeff e p α₁‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
          _ = ((‖polyFourierCoeff e p α₁‖ ^ 4 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]
              congr 1
              ring
      · intro α₄ _ hne
        have hsub : α₄ - α₁ ≠ 0 := sub_ne_zero.mpr hne
        simp [hsub]
      · intro h; exact absurd (Finset.mem_univ α₁) h
    · intro α₃ _ hne
      refine Finset.sum_eq_zero fun α₄ _ ↦ ?_
      have hsub : α₁ - α₃ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      simp [hsub]
    · intro h; exact absurd (Finset.mem_univ α₁) h
  · intro α₂ _ hne
    refine Finset.sum_eq_zero fun α₃ _ ↦ Finset.sum_eq_zero fun α₄ _ ↦ ?_
    have hsub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    simp [hsub]
  · intro h; exact absurd (Finset.mem_univ α₁) h

/-- **Lemma 4.5**: If all Fourier coefficients of `p` satisfy `‖p̂_α‖ < ε² / 10`, then
`‖𝔼_{x', x'', y', y'' ∈ U}[e(Δp(x', x'', y', y''))]‖ < ε⁴ / 100`. -/
theorem lemma_4_5 {e : AddChar F ℂ} (he : e ≠ 1) {p : MvPolynomial (Fin n) F} {ε : ℝ}
    (hsmall : ∀ α : Fin n → F, ‖polyFourierCoeff e p α‖ < ε ^ 2 / 10) :
    ‖derivExpect e (uniformOfFintype (Fin n → F)) (uniformOfFintype (Fin n → F))
        (uniformOfFintype (Fin n → F)) (uniformOfFintype (Fin n → F)) p‖ <
      ε ^ 4 / 100 := by
  rw [lemma_4_4 he p, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hparseval := fact_2_8 he p
  have hsq_lt : ∀ α : Fin n → F, ‖polyFourierCoeff e p α‖ ^ 2 < ε ^ 4 / 100 := by
    intro α
    have hlt := hsmall α
    have h0 : 0 ≤ ‖polyFourierCoeff e p α‖ := norm_nonneg _
    have hsq := sq_lt_sq' (by linarith) hlt
    nlinarith
  have hex : ∃ α₀ : Fin n → F, 0 < ‖polyFourierCoeff e p α₀‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ α : Fin n → F, ‖polyFourierCoeff e p α‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun α _ ↦ le_antisymm (hall α) (sq_nonneg _)
    linarith
  obtain ⟨α₀, hα₀⟩ := hex
  have hdiff : ε ^ 4 / 100 - ∑ α : Fin n → F, ‖polyFourierCoeff e p α‖ ^ 4 =
      ∑ α : Fin n → F,
        ‖polyFourierCoeff e p α‖ ^ 2 * (ε ^ 4 / 100 - ‖polyFourierCoeff e p α‖ ^ 2) := by
    have h1 : ε ^ 4 / 100 = ∑ α : Fin n → F, ‖polyFourierCoeff e p α‖ ^ 2 * (ε ^ 4 / 100) := by
      rw [← Finset.sum_mul, hparseval, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hpos : 0 < ∑ α : Fin n → F,
      ‖polyFourierCoeff e p α‖ ^ 2 * (ε ^ 4 / 100 - ‖polyFourierCoeff e p α‖ ^ 2) :=
    Finset.sum_pos'
      (fun α _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hsq_lt α).le))
      ⟨α₀, Finset.mem_univ α₀, mul_pos hα₀ (sub_pos.mpr (hsq_lt α₀))⟩
  linarith

omit [Fintype F] in
private theorem deriv_slice_eval_0 (p : MvPolynomial (Fin n) F) (x' x'' y' y'' : Fin n → F) :
    MvPolynomial.eval x'
        (MvPolynomial.bind₁
          (fun j : Fin 4 × Fin n ↦
            if j.1 = 0 then MvPolynomial.X j.2
            else MvPolynomial.C (match j.1 with
              | ⟨0, _⟩ => 0
              | ⟨1, _⟩ => x'' j.2
              | ⟨2, _⟩ => y' j.2
              | ⟨3, _⟩ => y'' j.2))
          (derivationPoly p)) =
      derivationFun p x' x'' y' y'' := by
  rw [← eval_derivationPoly, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.eval]
  exact congrArg (fun g ↦ MvPolynomial.eval₂Hom (RingHom.id F) g (derivationPoly p))
    (funext fun ⟨k, i⟩ ↦ by fin_cases k <;> simp)

omit [Fintype F] in
private theorem deriv_slice_eval_1 (p : MvPolynomial (Fin n) F) (x' x'' y' y'' : Fin n → F) :
    MvPolynomial.eval x''
        (MvPolynomial.bind₁
          (fun j : Fin 4 × Fin n ↦
            if j.1 = 1 then MvPolynomial.X j.2
            else MvPolynomial.C (match j.1 with
              | ⟨0, _⟩ => x' j.2
              | ⟨1, _⟩ => 0
              | ⟨2, _⟩ => y' j.2
              | ⟨3, _⟩ => y'' j.2))
          (derivationPoly p)) =
      derivationFun p x' x'' y' y'' := by
  rw [← eval_derivationPoly, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.eval]
  exact congrArg (fun g ↦ MvPolynomial.eval₂Hom (RingHom.id F) g (derivationPoly p))
    (funext fun ⟨k, i⟩ ↦ by fin_cases k <;> simp)

omit [Fintype F] in
private theorem deriv_slice_eval_2 (p : MvPolynomial (Fin n) F) (x' x'' y' y'' : Fin n → F) :
    MvPolynomial.eval y'
        (MvPolynomial.bind₁
          (fun j : Fin 4 × Fin n ↦
            if j.1 = 2 then MvPolynomial.X j.2
            else MvPolynomial.C (match j.1 with
              | ⟨0, _⟩ => x' j.2
              | ⟨1, _⟩ => x'' j.2
              | ⟨2, _⟩ => 0
              | ⟨3, _⟩ => y'' j.2))
          (derivationPoly p)) =
      derivationFun p x' x'' y' y'' := by
  rw [← eval_derivationPoly, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.eval]
  exact congrArg (fun g ↦ MvPolynomial.eval₂Hom (RingHom.id F) g (derivationPoly p))
    (funext fun ⟨k, i⟩ ↦ by fin_cases k <;> simp)

omit [Fintype F] in
private theorem deriv_slice_eval_3 (p : MvPolynomial (Fin n) F) (x' x'' y' y'' : Fin n → F) :
    MvPolynomial.eval y''
        (MvPolynomial.bind₁
          (fun j : Fin 4 × Fin n ↦
            if j.1 = 3 then MvPolynomial.X j.2
            else MvPolynomial.C (match j.1 with
              | ⟨0, _⟩ => x' j.2
              | ⟨1, _⟩ => x'' j.2
              | ⟨2, _⟩ => y' j.2
              | ⟨3, _⟩ => 0))
          (derivationPoly p)) =
      derivationFun p x' x'' y' y'' := by
  rw [← eval_derivationPoly, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.eval]
  exact congrArg (fun g ↦ MvPolynomial.eval₂Hom (RingHom.id F) g (derivationPoly p))
    (funext fun ⟨k, i⟩ ↦ by fin_cases k <;> simp)

/-- **Lemma 4.7** (Hybrid argument): If `D` is pseudorandom against degree-`(d - 1)` polynomials
with error `δ` and `p` has total degree at most `d`, then
`‖𝔼_{D⁴}[e(Δp)] - 𝔼_{U⁴}[e(Δp)]‖ < 4 δ`. -/
theorem lemma_4_7 {e : AddChar F ℂ} {D : PMF (Fin n → F)} {d : ℕ} {δ : ℝ}
    (hD : IsPseudorandomDeg e D (d - 1) δ) {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ d) :
    ‖derivExpect e D D D D p -
        derivExpect e (uniformOfFintype (Fin n → F)) (uniformOfFintype (Fin n → F))
          (uniformOfFintype (Fin n → F)) (uniformOfFintype (Fin n → F)) p‖ < 4 * δ := by
  set U := uniformOfFintype (Fin n → F)
  have hstep1 : ‖derivExpect e D U U U p - derivExpect e U U U U p‖ < δ := by
    have hdiff : derivExpect e D U U U p - derivExpect e U U U U p =
        pmfExpect U fun x'' ↦ pmfExpect U fun y' ↦ pmfExpect U fun y'' ↦
          (pmfExpect D (fun x' ↦ e (derivationFun p x' x'' y' y'')) -
            pmfExpect U (fun x' ↦ e (derivationFun p x' x'' y' y''))) := by
      have hcomm : ∀ A : PMF (Fin n → F),
          derivExpect e A U U U p =
            pmfExpect U fun x'' ↦ pmfExpect U fun y' ↦ pmfExpect U fun y'' ↦
              pmfExpect A fun x' ↦ e (derivationFun p x' x'' y' y'') := by
        intro A
        rw [derivExpect_eq_pmfExpect]
        calc pmfExpect A (fun x' ↦ pmfExpect U fun x'' ↦ pmfExpect U fun y' ↦
                pmfExpect U fun y'' ↦ e (derivationFun p x' x'' y' y''))
            = pmfExpect U (fun x'' ↦ pmfExpect A fun x' ↦ pmfExpect U fun y' ↦
                pmfExpect U fun y'' ↦ e (derivationFun p x' x'' y' y'')) :=
              pmfExpect_comm A U _
          _ = pmfExpect U (fun x'' ↦ pmfExpect U fun y' ↦ pmfExpect A fun x' ↦
                pmfExpect U fun y'' ↦ e (derivationFun p x' x'' y' y'')) :=
              pmfExpect_congr fun x'' ↦ pmfExpect_comm A U _
          _ = pmfExpect U (fun x'' ↦ pmfExpect U fun y' ↦ pmfExpect U fun y'' ↦
                pmfExpect A fun x' ↦ e (derivationFun p x' x'' y' y'')) :=
              pmfExpect_congr fun x'' ↦ pmfExpect_congr fun y' ↦ pmfExpect_comm A U _
      rw [hcomm D, hcomm U, ← pmfExpect_sub]
      refine pmfExpect_congr fun x'' ↦ ?_
      rw [← pmfExpect_sub]
      refine pmfExpect_congr fun y' ↦ ?_
      rw [← pmfExpect_sub]
    rw [hdiff]
    refine norm_pmfExpect_lt_of_lt U fun x'' ↦ norm_pmfExpect_lt_of_lt U fun y' ↦
      norm_pmfExpect_lt_of_lt U fun y'' ↦ ?_
    let fixed : Fin 4 → Fin n → F := fun k ↦
      match k with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => x''
      | ⟨2, _⟩ => y'
      | ⟨3, _⟩ => y''
    let q : MvPolynomial (Fin n) F :=
      MvPolynomial.bind₁
        (fun j : Fin 4 × Fin n ↦
          if j.1 = 0 then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2))
        (derivationPoly p)
    have hq_deg : q.totalDegree ≤ d - 1 :=
      (totalDegree_derivation_slice_le p 0 fixed).trans (Nat.sub_le_sub_right hp 1)
    have hq_eval : ∀ x' : Fin n → F, MvPolynomial.eval x' q = derivationFun p x' x'' y' y'' :=
      fun x' ↦ by
        have hfun : (fun j : Fin 4 × Fin n ↦
            if j.1 = 0 then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2)) =
            (fun j : Fin 4 × Fin n ↦
              if j.1 = 0 then MvPolynomial.X j.2
              else MvPolynomial.C (match j.1 with
                | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x'' j.2 | ⟨2, _⟩ => y' j.2 | ⟨3, _⟩ => y'' j.2)) := by
          funext ⟨k, i⟩; fin_cases k <;> rfl
        dsimp only [q]
        rw [hfun]
        exact deriv_slice_eval_0 p x' x'' y' y''
    simpa only [isPseudorandomAgainst_iff, hq_eval] using
      (isPseudorandomDeg_iff ..).mp hD q hq_deg
  have hstep2 : ‖derivExpect e D D U U p - derivExpect e D U U U p‖ < δ := by
    have hdiff : derivExpect e D D U U p - derivExpect e D U U U p =
        pmfExpect D fun x' ↦ pmfExpect U fun y' ↦ pmfExpect U fun y'' ↦
          (pmfExpect D (fun x'' ↦ e (derivationFun p x' x'' y' y'')) -
            pmfExpect U (fun x'' ↦ e (derivationFun p x' x'' y' y''))) := by
      have hcomm : ∀ A : PMF (Fin n → F),
          derivExpect e D A U U p =
            pmfExpect D fun x' ↦ pmfExpect U fun y' ↦ pmfExpect U fun y'' ↦
              pmfExpect A fun x'' ↦ e (derivationFun p x' x'' y' y'') := by
        intro A
        rw [derivExpect_eq_pmfExpect]
        refine pmfExpect_congr fun x' ↦ ?_
        calc pmfExpect A (fun x'' ↦ pmfExpect U fun y' ↦ pmfExpect U fun y'' ↦
                e (derivationFun p x' x'' y' y''))
            = pmfExpect U (fun y' ↦ pmfExpect A fun x'' ↦ pmfExpect U fun y'' ↦
                e (derivationFun p x' x'' y' y'')) := pmfExpect_comm A U _
          _ = pmfExpect U (fun y' ↦ pmfExpect U fun y'' ↦ pmfExpect A fun x'' ↦
                e (derivationFun p x' x'' y' y'')) :=
              pmfExpect_congr fun y' ↦ pmfExpect_comm A U _
      rw [hcomm D, hcomm U, ← pmfExpect_sub]
      refine pmfExpect_congr fun x' ↦ ?_
      rw [← pmfExpect_sub]
      refine pmfExpect_congr fun y' ↦ ?_
      rw [← pmfExpect_sub]
    rw [hdiff]
    refine norm_pmfExpect_lt_of_lt D fun x' ↦ norm_pmfExpect_lt_of_lt U fun y' ↦
      norm_pmfExpect_lt_of_lt U fun y'' ↦ ?_
    let fixed : Fin 4 → Fin n → F := fun k ↦
      match k with
      | ⟨0, _⟩ => x'
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => y'
      | ⟨3, _⟩ => y''
    let q : MvPolynomial (Fin n) F :=
      MvPolynomial.bind₁
        (fun j : Fin 4 × Fin n ↦
          if j.1 = 1 then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2))
        (derivationPoly p)
    have hq_deg : q.totalDegree ≤ d - 1 :=
      (totalDegree_derivation_slice_le p 1 fixed).trans (Nat.sub_le_sub_right hp 1)
    have hq_eval : ∀ x'' : Fin n → F, MvPolynomial.eval x'' q = derivationFun p x' x'' y' y'' :=
      fun x'' ↦ by
        have hfun : (fun j : Fin 4 × Fin n ↦
            if j.1 = 1 then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2)) =
            (fun j : Fin 4 × Fin n ↦
              if j.1 = 1 then MvPolynomial.X j.2
              else MvPolynomial.C (match j.1 with
                | ⟨0, _⟩ => x' j.2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => y' j.2 | ⟨3, _⟩ => y'' j.2)) := by
          funext ⟨k, i⟩; fin_cases k <;> rfl
        dsimp only [q]
        rw [hfun]
        exact deriv_slice_eval_1 p x' x'' y' y''
    simpa only [isPseudorandomAgainst_iff, hq_eval] using
      (isPseudorandomDeg_iff ..).mp hD q hq_deg
  have hstep3 : ‖derivExpect e D D D U p - derivExpect e D D U U p‖ < δ := by
    have hdiff : derivExpect e D D D U p - derivExpect e D D U U p =
        pmfExpect D fun x' ↦ pmfExpect D fun x'' ↦ pmfExpect U fun y'' ↦
          (pmfExpect D (fun y' ↦ e (derivationFun p x' x'' y' y'')) -
            pmfExpect U (fun y' ↦ e (derivationFun p x' x'' y' y''))) := by
      have hcomm : ∀ A : PMF (Fin n → F),
          derivExpect e D D A U p =
            pmfExpect D fun x' ↦ pmfExpect D fun x'' ↦ pmfExpect U fun y'' ↦
              pmfExpect A fun y' ↦ e (derivationFun p x' x'' y' y'') := by
        intro A
        rw [derivExpect_eq_pmfExpect]
        exact pmfExpect_congr fun x' ↦ pmfExpect_congr fun x'' ↦ pmfExpect_comm A U _
      rw [hcomm D, hcomm U, ← pmfExpect_sub]
      refine pmfExpect_congr fun x' ↦ ?_
      rw [← pmfExpect_sub]
      refine pmfExpect_congr fun x'' ↦ ?_
      rw [← pmfExpect_sub]
    rw [hdiff]
    refine norm_pmfExpect_lt_of_lt D fun x' ↦ norm_pmfExpect_lt_of_lt D fun x'' ↦
      norm_pmfExpect_lt_of_lt U fun y'' ↦ ?_
    let fixed : Fin 4 → Fin n → F := fun k ↦
      match k with
      | ⟨0, _⟩ => x'
      | ⟨1, _⟩ => x''
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => y''
    let q : MvPolynomial (Fin n) F :=
      MvPolynomial.bind₁
        (fun j : Fin 4 × Fin n ↦
          if j.1 = 2 then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2))
        (derivationPoly p)
    have hq_deg : q.totalDegree ≤ d - 1 :=
      (totalDegree_derivation_slice_le p 2 fixed).trans (Nat.sub_le_sub_right hp 1)
    have hq_eval : ∀ y' : Fin n → F, MvPolynomial.eval y' q = derivationFun p x' x'' y' y'' :=
      fun y' ↦ by
        have hfun : (fun j : Fin 4 × Fin n ↦
            if j.1 = 2 then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2)) =
            (fun j : Fin 4 × Fin n ↦
              if j.1 = 2 then MvPolynomial.X j.2
              else MvPolynomial.C (match j.1 with
                | ⟨0, _⟩ => x' j.2 | ⟨1, _⟩ => x'' j.2 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => y'' j.2)) := by
          funext ⟨k, i⟩; fin_cases k <;> rfl
        dsimp only [q]
        rw [hfun]
        exact deriv_slice_eval_2 p x' x'' y' y''
    simpa only [isPseudorandomAgainst_iff, hq_eval] using
      (isPseudorandomDeg_iff ..).mp hD q hq_deg
  have hstep4 : ‖derivExpect e D D D D p - derivExpect e D D D U p‖ < δ := by
    have hdiff : derivExpect e D D D D p - derivExpect e D D D U p =
        pmfExpect D fun x' ↦ pmfExpect D fun x'' ↦ pmfExpect D fun y' ↦
          (pmfExpect D (fun y'' ↦ e (derivationFun p x' x'' y' y'')) -
            pmfExpect U (fun y'' ↦ e (derivationFun p x' x'' y' y''))) := by
      rw [derivExpect_eq_pmfExpect, derivExpect_eq_pmfExpect, ← pmfExpect_sub]
      refine pmfExpect_congr fun x' ↦ ?_
      rw [← pmfExpect_sub]
      refine pmfExpect_congr fun x'' ↦ ?_
      rw [← pmfExpect_sub]
    rw [hdiff]
    refine norm_pmfExpect_lt_of_lt D fun x' ↦ norm_pmfExpect_lt_of_lt D fun x'' ↦
      norm_pmfExpect_lt_of_lt D fun y' ↦ ?_
    let fixed : Fin 4 → Fin n → F := fun k ↦
      match k with
      | ⟨0, _⟩ => x'
      | ⟨1, _⟩ => x''
      | ⟨2, _⟩ => y'
      | ⟨3, _⟩ => 0
    let q : MvPolynomial (Fin n) F :=
      MvPolynomial.bind₁
        (fun j : Fin 4 × Fin n ↦
          if j.1 = 3 then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2))
        (derivationPoly p)
    have hq_deg : q.totalDegree ≤ d - 1 :=
      (totalDegree_derivation_slice_le p 3 fixed).trans (Nat.sub_le_sub_right hp 1)
    have hq_eval : ∀ y'' : Fin n → F, MvPolynomial.eval y'' q = derivationFun p x' x'' y' y'' :=
      fun y'' ↦ by
        have hfun : (fun j : Fin 4 × Fin n ↦
            if j.1 = 3 then MvPolynomial.X j.2 else MvPolynomial.C (fixed j.1 j.2)) =
            (fun j : Fin 4 × Fin n ↦
              if j.1 = 3 then MvPolynomial.X j.2
              else MvPolynomial.C (match j.1 with
                | ⟨0, _⟩ => x' j.2 | ⟨1, _⟩ => x'' j.2 | ⟨2, _⟩ => y' j.2 | ⟨3, _⟩ => 0)) := by
          funext ⟨k, i⟩; fin_cases k <;> rfl
        dsimp only [q]
        rw [hfun]
        exact deriv_slice_eval_3 p x' x'' y' y''
    simpa only [isPseudorandomAgainst_iff, hq_eval] using
      (isPseudorandomDeg_iff ..).mp hD q hq_deg
  have htel : derivExpect e D D D D p - derivExpect e U U U U p =
      (derivExpect e D D D D p - derivExpect e D D D U p) +
        (derivExpect e D D D U p - derivExpect e D D U U p) +
        (derivExpect e D D U U p - derivExpect e D U U U p) +
        (derivExpect e D U U U p - derivExpect e U U U U p) := by ring
  have htri1 := norm_add_le
    ((derivExpect e D D D D p - derivExpect e D D D U p) +
      (derivExpect e D D D U p - derivExpect e D D U U p) +
      (derivExpect e D D U U p - derivExpect e D U U U p))
    (derivExpect e D U U U p - derivExpect e U U U U p)
  have htri2 := norm_add_le
    ((derivExpect e D D D D p - derivExpect e D D D U p) +
      (derivExpect e D D D U p - derivExpect e D D U U p))
    (derivExpect e D D U U p - derivExpect e D U U U p)
  have htri3 := norm_add_le
    (derivExpect e D D D D p - derivExpect e D D D U p)
    (derivExpect e D D D U p - derivExpect e D D U U p)
  rw [htel]
  linarith

/-- **Lemma 3.2**: Let `p` be a degree-`d` polynomial over `Fⁿ` whose Fourier coefficients all
satisfy `‖p̂_α‖ < ε² / 10`. If `D` is pseudorandom against degree-`(d - 1)` polynomials with
error `ε⁴ / 400`, then the independent sum `D + D` is pseudorandom against `p` with error `ε`. -/
theorem lemma_3_2 {e : AddChar F ℂ} (he : e ≠ 1) {p : MvPolynomial (Fin n) F} {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hp : p.totalDegree ≤ d)
    (hsmall : ∀ α : Fin n → F, ‖polyFourierCoeff e p α‖ < ε ^ 2 / 10)
    {D : PMF (Fin n → F)} (hD : IsPseudorandomDeg e D (d - 1) (ε ^ 4 / 400)) :
    IsPseudorandomAgainst e (addDist D D) p ε := by
  set U := uniformOfFintype (Fin n → F)
  have hU_deriv := lemma_4_5 he hsmall
  have hU_re_le : (derivExpect e U U U U p).re ≤ ‖derivExpect e U U U U p‖ :=
    Complex.re_le_norm _
  have hU_pow4 : ‖pmfExpect U (fun x ↦ e (MvPolynomial.eval x p))‖ ^ 4 < (ε / 2) ^ 4 := by
    have hUU := lemma_4_2 e U p
    rw [addDist_uniformOfFintype_self] at hUU
    have h100 : ε ^ 4 / 100 < (ε / 2) ^ 4 := by
      have hε4 : 0 < ε ^ 4 := by positivity
      linarith [show (ε / 2) ^ 4 = ε ^ 4 / 16 by ring]
    linarith
  have hU_half : ‖pmfExpect U (fun x ↦ e (MvPolynomial.eval x p))‖ < ε / 2 := by
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ε / 2) hge 4
    linarith
  have hhyb := lemma_4_7 hD hp
  have hD_deriv : ‖derivExpect e D D D D p‖ < ε ^ 4 / 50 := by
    have htri : ‖derivExpect e D D D D p‖ ≤
        ‖derivExpect e U U U U p‖ + ‖derivExpect e D D D D p - derivExpect e U U U U p‖ := by
      calc ‖derivExpect e D D D D p‖
          = ‖derivExpect e U U U U p + (derivExpect e D D D D p - derivExpect e U U U U p)‖ := by
            ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hD_pow4 : ‖pmfExpect (addDist D D) (fun x ↦ e (MvPolynomial.eval x p))‖ ^ 4 <
      (ε / 2) ^ 4 := by
    have hDD := lemma_4_2 e D p
    have hre := Complex.re_le_norm (derivExpect e D D D D p)
    have h50 : ε ^ 4 / 50 < (ε / 2) ^ 4 := by
      have hε4 : 0 < ε ^ 4 := by positivity
      linarith [show (ε / 2) ^ 4 = ε ^ 4 / 16 by ring]
    linarith
  have hD_half : ‖pmfExpect (addDist D D) (fun x ↦ e (MvPolynomial.eval x p))‖ < ε / 2 := by
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ε / 2) hge 4
    linarith
  rw [isPseudorandomAgainst_iff]
  calc ‖pmfExpect (addDist D D) (fun x ↦ e (MvPolynomial.eval x p)) -
          pmfExpect U (fun x ↦ e (MvPolynomial.eval x p))‖
      ≤ ‖pmfExpect (addDist D D) (fun x ↦ e (MvPolynomial.eval x p))‖ +
          ‖pmfExpect U (fun x ↦ e (MvPolynomial.eval x p))‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hD_half hU_half
    _ = ε := add_halves ε

end Papers.toc_v005a003
