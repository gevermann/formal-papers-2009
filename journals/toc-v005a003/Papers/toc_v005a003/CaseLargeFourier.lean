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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.toc_v005a003.Prelims
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Case II — Polynomials with a Large Fourier Coefficient

This module proves Lemma 3.3 and all Section 5 lemmas of Shachar Lovett,
"Unconditional Pseudorandom Generators for Low-Degree Polynomials"
(Theory of Computing, 2009, `doi:10.4086/toc.2009.v005a003`), together with a
concrete degree-1 boundary counterexample demonstrating the sharpness of `2 ≤ d`
in Lemma 3.3.

## Main definitions

* `Papers.«toc-v005a003».approxEta`: `η = conj(p̂_α) = 𝔼_{x ∈ U}[e(⟨x, α⟩ - p(x))]`.
* `Papers.«toc-v005a003».shiftedDiffPoly`: `q_a(x) = p(x) - p(x + a) + ⟨x + a, α⟩`.
* `Papers.«toc-v005a003».approxEstimator`: `v_x(a) = η⁻¹ * e(q_a(x))`.

## Main results

* `Papers.«toc-v005a003».totalDegree_shiftedDiffPoly_le`: for `2 ≤ d` and `deg(p) ≤ d`,
  `deg(q_a) ≤ d - 1`.
* `Papers.«toc-v005a003».lemma_5_1`: `𝔼_{a ∈ U}[v_x(a)] = e(p(x))` for every `x ∈ Fⁿ` (Lemma 5.1).
* `Papers.«toc-v005a003».lemma_5_2`: `‖𝔼_{x ∈ D}[v_x(a)] - 𝔼_{x ∈ U}[v_x(a)]‖ < δ / ‖η‖`
  for every `a ∈ Fⁿ` (Lemma 5.2).
* `Papers.«toc-v005a003».lemma_3_3`: if `2 ≤ d`, `‖p̂_α‖ ≥ ε² / 10` for some `α`, and `D` is
  pseudorandom against degree-`(d - 1)` polynomials with error `ε³ / 10`, then `D` is
  pseudorandom against `p` with error `ε` (Lemma 3.3).
* `Papers.«toc-v005a003».lemma_3_3_counterexample_deg_one`: concrete witness over `ZMod 2`
  showing that `d = 1` does not satisfy Lemma 3.3 without `2 ≤ d`.
-/

public section

namespace Papers.toc_v005a003

open Finset Cslib.Probability.PMF
open scoped BigOperators

section Section5

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Correlation parameter `η = conj(p̂_α)` measuring the agreement between `p(x)` and `⟨x, α⟩`. -/
noncomputable def approxEta (e : AddChar F ℂ) (p : MvPolynomial (Fin n) F)
    (α : Fin n → F) : ℂ :=
  starRingEnd ℂ (polyFourierCoeff e p α)

/-- `approxEta e p α` equals `𝔼_{x ∈ U}[e(⟨x, α⟩ - p(x))]`. -/
theorem approxEta_eq_pmfExpect (e : AddChar F ℂ) (p : MvPolynomial (Fin n) F)
    (α : Fin n → F) :
    approxEta e p α =
      pmfExpect (uniformOfFintype (Fin n → F))
        (fun x ↦ e (dotProduct x α - MvPolynomial.eval x p)) := by
  rw [approxEta, polyFourierCoeff_eq_pmfExpect, ← pmfExpect_star]
  refine pmfExpect_congr fun x ↦ ?_
  rw [star_addChar_apply, dotProduct_comm α x]
  congr 1
  ring

/-- `‖approxEta e p α‖ = ‖polyFourierCoeff e p α‖`. -/
@[simp]
theorem norm_approxEta (e : AddChar F ℂ) (p : MvPolynomial (Fin n) F) (α : Fin n → F) :
    ‖approxEta e p α‖ = ‖polyFourierCoeff e p α‖ := by
  rw [approxEta, Complex.norm_conj]

/-- The randomized lower-degree approximating polynomial
`q_a(x) = p(x) - p(x + a) + ⟨x + a, α⟩`. -/
noncomputable def shiftedDiffPoly (p : MvPolynomial (Fin n) F) (α a : Fin n → F) :
    MvPolynomial (Fin n) F :=
  p - shiftPoly p a + shiftPoly (linearPoly α) a

omit [Fintype F] in
/-- Evaluating `shiftedDiffPoly p α a` at `x` yields `p(x) - p(x + a) + ⟨x + a, α⟩`. -/
@[simp]
theorem eval_shiftedDiffPoly (p : MvPolynomial (Fin n) F) (α a x : Fin n → F) :
    MvPolynomial.eval x (shiftedDiffPoly p α a) =
      MvPolynomial.eval x p - MvPolynomial.eval (x + a) p + dotProduct (x + a) α := by
  simp [shiftedDiffPoly, dotProduct_comm]

omit [Fintype F] in
/-- For `2 ≤ d` and `deg(p) ≤ d`, the polynomial `q_a(x)` has total degree at most `d - 1`. -/
theorem totalDegree_shiftedDiffPoly_le {p : MvPolynomial (Fin n) F} {d : ℕ}
    (hd : 2 ≤ d) (hp : p.totalDegree ≤ d) (α a : Fin n → F) :
    (shiftedDiffPoly p α a).totalDegree ≤ d - 1 := by
  rw [shiftedDiffPoly]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_sub_shiftPoly_le p a).trans (Nat.sub_le_sub_right hp 1)
  · exact (totalDegree_shiftPoly_le (linearPoly α) a).trans
      ((totalDegree_linearPoly_le α).trans (by omega))

/-- Unbiased estimator `v_x(a) = η⁻¹ * e(q_a(x))` for `e(p(x))`. -/
noncomputable def approxEstimator (e : AddChar F ℂ) (p : MvPolynomial (Fin n) F)
    (α x a : Fin n → F) : ℂ :=
  (approxEta e p α)⁻¹ * e (MvPolynomial.eval x (shiftedDiffPoly p α a))

/-- **Lemma 5.1**: For every `x ∈ Fⁿ`, `𝔼_{a ∈ U}[v_x(a)] = e(p(x))` whenever `η ≠ 0`. -/
theorem lemma_5_1 {e : AddChar F ℂ} {p : MvPolynomial (Fin n) F} {α : Fin n → F}
    (hη : approxEta e p α ≠ 0) (x : Fin n → F) :
    pmfExpect (uniformOfFintype (Fin n → F)) (fun a ↦ approxEstimator e p α x a) =
      e (MvPolynomial.eval x p) := by
  have hfactor : ∀ a : Fin n → F,
      approxEstimator e p α x a =
        ((approxEta e p α)⁻¹ * e (MvPolynomial.eval x p)) *
          e (dotProduct (x + a) α - MvPolynomial.eval (x + a) p) := by
    intro a
    rw [approxEstimator, eval_shiftedDiffPoly, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hfactor, pmfExpect_mul_left]
  have hshift :
      pmfExpect (uniformOfFintype (Fin n → F))
          (fun a ↦ e (dotProduct (x + a) α - MvPolynomial.eval (x + a) p)) =
        approxEta e p α := by
    rw [approxEta_eq_pmfExpect]
    exact pmfExpect_uniformOfFintype_equiv (Equiv.addLeft x)
      (fun z ↦ e (dotProduct z α - MvPolynomial.eval z p))
  rw [hshift]
  field_simp [hη]

/-- **Lemma 5.2**: If `2 ≤ d`, `deg(p) ≤ d`, `η ≠ 0`, and `D` is pseudorandom against
degree-`(d - 1)` polynomials with error `δ`, then for every `a ∈ Fⁿ`,
`‖𝔼_{x ∈ D}[v_x(a)] - 𝔼_{x ∈ U}[v_x(a)]‖ < δ / ‖η‖`. -/
theorem lemma_5_2 {e : AddChar F ℂ} {p : MvPolynomial (Fin n) F} {d : ℕ}
    (hd : 2 ≤ d) (hp : p.totalDegree ≤ d) {α : Fin n → F} (hη : approxEta e p α ≠ 0)
    {D : PMF (Fin n → F)} {δ : ℝ} (hD : IsPseudorandomDeg e D (d - 1) δ) (a : Fin n → F) :
    ‖pmfExpect D (fun x ↦ approxEstimator e p α x a) -
        pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ approxEstimator e p α x a)‖ <
      δ / ‖approxEta e p α‖ := by
  have hpull : ∀ μ : PMF (Fin n → F),
      pmfExpect μ (fun x ↦ approxEstimator e p α x a) =
        (approxEta e p α)⁻¹ *
          pmfExpect μ (fun x ↦ e (MvPolynomial.eval x (shiftedDiffPoly p α a))) := fun μ ↦ by
    simp only [approxEstimator, pmfExpect_mul_left]
  rw [hpull D, hpull (uniformOfFintype (Fin n → F)), ← mul_sub, norm_mul, norm_inv,
    inv_mul_eq_div]
  have hη_pos : 0 < ‖approxEta e p α‖ := norm_pos_iff.mpr hη
  exact div_lt_div_of_pos_right
    ((isPseudorandomAgainst_iff ..).mp
      ((isPseudorandomDeg_iff ..).mp hD (shiftedDiffPoly p α a)
        (totalDegree_shiftedDiffPoly_le hd hp α a)))
    hη_pos

/-- **Lemma 3.3**: Let `p` be a polynomial of degree at most `d` (`2 ≤ d`) over `Fⁿ` such that
`‖p̂_α‖ ≥ ε² / 10` for some `α ∈ Fⁿ`. If `D` is pseudorandom against degree-`(d - 1)` polynomials
with error `ε³ / 10`, then `D` is pseudorandom against `p` with error `ε`. -/
theorem lemma_3_3 {e : AddChar F ℂ} {p : MvPolynomial (Fin n) F} {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hd : 2 ≤ d) (hp : p.totalDegree ≤ d)
    (hlarge : ∃ α : Fin n → F, ε ^ 2 / 10 ≤ ‖polyFourierCoeff e p α‖)
    {D : PMF (Fin n → F)} (hD : IsPseudorandomDeg e D (d - 1) (ε ^ 3 / 10)) :
    IsPseudorandomAgainst e D p ε := by
  obtain ⟨α, hα⟩ := hlarge
  have hη_norm : ε ^ 2 / 10 ≤ ‖approxEta e p α‖ := by simpa [norm_approxEta] using hα
  have hη_pos : 0 < ‖approxEta e p α‖ := lt_of_lt_of_le (by positivity) hη_norm
  have hη : approxEta e p α ≠ 0 := norm_pos_iff.mp hη_pos
  set U := uniformOfFintype (Fin n → F)
  have hswap : ∀ μ : PMF (Fin n → F),
      pmfExpect μ (fun x ↦ e (MvPolynomial.eval x p)) =
        pmfExpect U (fun a ↦ pmfExpect μ (fun x ↦ approxEstimator e p α x a)) := by
    intro μ
    have h1 : pmfExpect μ (fun x ↦ e (MvPolynomial.eval x p)) =
        pmfExpect μ (fun x ↦ pmfExpect U (fun a ↦ approxEstimator e p α x a)) :=
      pmfExpect_congr fun x ↦ (lemma_5_1 hη x).symm
    rw [h1]
    simp_rw [pmfExpect_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [isPseudorandomAgainst_iff, hswap D, hswap U, ← pmfExpect_sub]
  have hbound : (ε ^ 3 / 10) / ‖approxEta e p α‖ ≤ ε := by
    rw [div_le_iff₀ hη_pos]
    have hmul : ε * (ε ^ 2 / 10) ≤ ε * ‖approxEta e p α‖ :=
      mul_le_mul_of_nonneg_left hη_norm hε.le
    linarith [show ε * (ε ^ 2 / 10) = ε ^ 3 / 10 by ring]
  exact (norm_pmfExpect_lt_of_lt U fun a ↦ lemma_5_2 hd hp hη hD a).trans_le hbound

private def zmod2Char : AddChar (ZMod 2) ℂ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
      simp [h10, h11]

/-- Degree-`1` boundary counterexample for Lemma 3.3: over `ZMod 2` (`n = 1`), the degree-`1`
polynomial `p(x) = x₀` has `‖p̂_1‖ = 1 ≥ (1/2)² / 10`, and the point mass `D = PMF.pure 0` is
pseudorandom against degree-`0` polynomials with error `(1/2)³ / 10`, yet `D` is not pseudorandom
against `p` with error `1/2`. This confirms that the hypothesis `2 ≤ d` (used in Section 5 so
that `deg(ℓ) < d`) is sharp. -/
theorem lemma_3_3_counterexample_deg_one :
    ∃ (e : AddChar (ZMod 2) ℂ) (p : MvPolynomial (Fin 1) (ZMod 2))
      (D : PMF (Fin 1 → ZMod 2)),
      e ≠ 1 ∧ p.totalDegree ≤ 1 ∧
      (∃ α : Fin 1 → ZMod 2, (1 / 2 : ℝ) ^ 2 / 10 ≤ ‖polyFourierCoeff e p α‖) ∧
      IsPseudorandomDeg e D (1 - 1) ((1 / 2 : ℝ) ^ 3 / 10) ∧
      ¬ IsPseudorandomAgainst e D p (1 / 2 : ℝ) := by
  let e : AddChar (ZMod 2) ℂ := zmod2Char
  let p : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
  let D : PMF (Fin 1 → ZMod 2) := PMF.pure 0
  have he1 : e 1 = -1 := by
    change (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1
    simp
  have he_ne : e ≠ 1 := by
    intro h
    have h1 := congrArg (fun φ : AddChar (ZMod 2) ℂ ↦ φ 1) h
    rw [he1] at h1
    norm_num at h1
  refine ⟨e, p, D, he_ne, by simp [p, MvPolynomial.totalDegree_X], ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ (1 : ZMod 2), ?_⟩
    have hcoeff : polyFourierCoeff e p (fun _ ↦ 1) = 1 := by
      rw [polyFourierCoeff_eq_pmfExpect]
      have hzero : ∀ x : Fin 1 → ZMod 2,
          e (MvPolynomial.eval x p - dotProduct (fun _ ↦ (1 : ZMod 2)) x) = 1 := by
        intro x
        simp [p, dotProduct]
      simp_rw [hzero, pmfExpect_const]
    rw [hcoeff, norm_one]
    norm_num
  · rw [Nat.sub_self, isPseudorandomDeg_zero_iff]
    norm_num
  · rw [isPseudorandomAgainst_iff]
    have hD_eval : pmfExpect D (fun x ↦ e (MvPolynomial.eval x p)) = 1 := by
      simp [D, p]
    have hU_eval :
        pmfExpect (uniformOfFintype (Fin 1 → ZMod 2)) (fun x ↦ e (MvPolynomial.eval x p)) = 0 := by
      have hdot : (fun x : Fin 1 → ZMod 2 ↦ e (MvPolynomial.eval x p)) =
          fun x ↦ e (dotProduct (fun _ ↦ (1 : ZMod 2)) x) := by
        funext x
        simp [p, dotProduct]
      rw [hdot, expect_addChar_dotProduct he_ne]
      have hne : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ by
        have := congrFun h 0
        norm_num at this
      simp [hne]
    rw [hD_eval, hU_eval, sub_zero, norm_one]
    norm_num

end Section5

end Papers.toc_v005a003
