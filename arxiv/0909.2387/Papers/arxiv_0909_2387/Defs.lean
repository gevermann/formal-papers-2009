module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Juan Li, "On the
   transcendence of some infinite sums", arXiv:0909.2387, https://arxiv.org/abs/0909.2387, DOI:
   https://doi.org/10.1112/jlms/jdp029. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.PeriodicSum.PartialFraction
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical Series, Partial-Fraction Setup, GCD Reduction, and Zero Evaluations

Definitions and foundational lemmas for Pingzhi Yuan and Juan Li's paper
*On the transcendence of some infinite sums* (`arXiv:0909.2387`), covering:

- Canonical rational series `generalRatSum`, quadratic numerator polynomials `deg4NumPoly`,
  degree-4 series `deg4Series`, permutation and scaling symmetries, and the exceptional-case
  predicate `IsDeg4Exceptional` (`arXiv:0909.2387`, eqs. (1)–(3), Theorem 1.1).
- The Lagrange partial-fraction and Tijdeman periodic-function setup (`arXiv:0909.2387`,
  Section 3), bridging `generalRatSum` and `deg4Series` to `NumberTheory.periodicHarmonicSum`,
  characterizing `f` on `{1, ..., q}`, establishing `ℚ(f(1), ..., f(q)) = ℚ(α, β, γ)` and
  cyclotomic irreducibility transfer, and defining the coprimality count `coprimeCount` ($\rho$).
- Common-GCD reduction for `generalRatSum`, `periodicHarmonicSum`, and linear partial-fraction
  sums, together with prime-divisor characterization of `(Finset.univ.gcd r).Coprime q`.
- Elementary evaluations of the canonical exceptional $q = 4$ and $q = 6$ zero series and their
  arbitrary-permutation / nonzero-scalar-multiple corollaries (`arXiv:0909.2387`, eqs. (2)–(3),
  Section 3), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0909_2387

open Filter Polynomial PaperLib
open scoped Topology

/-! ### Canonical Series, Numerators, and Exceptional Cases -/

/-- The general rational series `∑' n : ℕ, P(n) / ∏ i : Fin m, (q * n + r i)`. -/
noncomputable def generalRatSum (P : Polynomial ℂ) (q : ℕ) {m : ℕ} (r : Fin m → ℕ) : ℂ :=
  ∑' n : ℕ, P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (r i : ℂ))

/-- Definitional unfolding of `generalRatSum`. -/
theorem generalRatSum_def (P : Polynomial ℂ) (q : ℕ) {m : ℕ} (r : Fin m → ℕ) :
    generalRatSum P q r =
      ∑' n : ℕ, P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (r i : ℂ)) := by rfl

/-- `generalRatSum` vanishes for the zero numerator polynomial. -/
@[simp, grind =]
theorem generalRatSum_zero (q : ℕ) {m : ℕ} (r : Fin m → ℕ) :
    generalRatSum 0 q r = 0 := by simp [generalRatSum_def]

private lemma tsum_const_mul_uncond (c : ℂ) (f : ℕ → ℂ) :
    c * ∑' n : ℕ, f n = ∑' n : ℕ, c * f n := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : Summable f
    · exact (hf.tsum_mul_left c).symm
    · have hcf : ¬ Summable (fun n ↦ c * f n) := fun h ↦ hf <| by
        simpa [inv_mul_cancel_left₀ hc] using h.mul_left c⁻¹
      rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hcf, mul_zero]

/-- Multiplying `generalRatSum` by a scalar `c : ℂ` multiplies the numerator polynomial by
`Polynomial.C c`. -/
theorem generalRatSum_C_mul (c : ℂ) (P : Polynomial ℂ) (q : ℕ) {m : ℕ} (r : Fin m → ℕ) :
    c * generalRatSum P q r = generalRatSum (Polynomial.C c * P) q r := by
  rw [generalRatSum_def, generalRatSum_def, tsum_const_mul_uncond]
  congr 1; ext n; simp [mul_div_assoc]

/-- `generalRatSum` is invariant under permuting the denominator shift tuple `r : Fin m → ℕ`. -/
theorem generalRatSum_perm (P : Polynomial ℂ) (q : ℕ) {m : ℕ} (r : Fin m → ℕ)
    (σ : Equiv.Perm (Fin m)) :
    generalRatSum P q (r ∘ σ) = generalRatSum P q r := by
  rw [generalRatSum_def, generalRatSum_def]
  congr 1; ext n; congr 1
  exact Equiv.prod_comp σ fun i ↦ (q : ℂ) * (n : ℂ) + (r i : ℂ)

/-- Summability of the terms of `generalRatSum P q r` whenever `0 < q` and either `P = 0` or
`2 ≤ m ∧ P.natDegree ≤ m - 2`. -/
theorem summable_generalRatSum {P : Polynomial ℂ} {q : ℕ} (hq : 0 < q) {m : ℕ}
    (r : Fin m → ℕ) (hP : P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)) :
    Summable (fun n : ℕ ↦ P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (r i : ℂ))) := by
  rw [← summable_nat_add_iff 1]
  let P₁ : Polynomial ℂ := P.comp (Polynomial.X + 1)
  let s₁ : Fin m → ℤ := fun i ↦ ((q + r i : ℕ) : ℤ)
  have hne : ∀ (n : ℕ) (i : Fin m), (q : ℂ) * (n : ℂ) + (s₁ i : ℂ) ≠ 0 := fun n i ↦ by
    have hnat : ((q * n + (q + r i) : ℕ) : ℂ) = (q : ℂ) * (n : ℂ) + (s₁ i : ℂ) := by
      dsimp only [s₁]; push_cast; rfl
    rw [← hnat, Nat.cast_ne_zero]; omega
  have hP₁ : P₁ = 0 ∨ (2 ≤ m ∧ P₁.natDegree ≤ m - 2) := by
    rcases hP with rfl | ⟨hm, hdeg⟩
    · exact Or.inl (by simp [P₁])
    · refine Or.inr ⟨hm, le_trans (Polynomial.natDegree_comp_le.trans ?_) hdeg⟩
      rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
  refine ((NumberTheory.summable_eval_div_prod_iff hq hne P₁).mpr hP₁).congr fun n ↦ ?_
  have hden : ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s₁ i : ℂ)) =
      ∏ i : Fin m, ((q : ℂ) * ((n + 1 : ℕ) : ℂ) + (r i : ℂ)) :=
    Finset.prod_congr rfl fun i _ ↦ by dsimp only [s₁]; push_cast; ring
  simp [P₁, Polynomial.eval_comp, Nat.cast_add, Nat.cast_one, hden]

/-- Additivity of `generalRatSum` in the numerator polynomial when `0 < q` and both numerators
satisfy the convergence degree bound. -/
theorem generalRatSum_add {P₁ P₂ : Polynomial ℂ} {q : ℕ} (hq : 0 < q) {m : ℕ} (r : Fin m → ℕ)
    (hP₁ : P₁ = 0 ∨ (2 ≤ m ∧ P₁.natDegree ≤ m - 2))
    (hP₂ : P₂ = 0 ∨ (2 ≤ m ∧ P₂.natDegree ≤ m - 2)) :
    generalRatSum (P₁ + P₂) q r = generalRatSum P₁ q r + generalRatSum P₂ q r := by
  rw [generalRatSum_def, generalRatSum_def, generalRatSum_def,
    ← (summable_generalRatSum hq r hP₁).tsum_add (summable_generalRatSum hq r hP₂)]
  congr 1; ext n; simp [add_div]

/-- The quadratic numerator polynomial `α * X^2 + β * X + γ` in `ℂ[X]`. -/
noncomputable def deg4NumPoly (α β γ : ℂ) : Polynomial ℂ :=
  Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ

/-- Definitional unfolding of `deg4NumPoly`. -/
theorem deg4NumPoly_def (α β γ : ℂ) :
    deg4NumPoly α β γ =
      Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ := by rfl

/-- Evaluation of `deg4NumPoly α β γ` at `x : ℂ`. -/
@[simp, grind =]
theorem deg4NumPoly_eval (α β γ x : ℂ) :
    (deg4NumPoly α β γ).eval x = α * x ^ 2 + β * x + γ := by simp [deg4NumPoly_def]

/-- Constant coefficient of `deg4NumPoly α β γ`. -/
@[simp, grind =]
theorem deg4NumPoly_coeff_zero (α β γ : ℂ) :
    (deg4NumPoly α β γ).coeff 0 = γ := by simp [deg4NumPoly_def]

/-- Linear coefficient of `deg4NumPoly α β γ`. -/
@[simp, grind =]
theorem deg4NumPoly_coeff_one (α β γ : ℂ) :
    (deg4NumPoly α β γ).coeff 1 = β := by simp [deg4NumPoly_def]

/-- Quadratic coefficient of `deg4NumPoly α β γ`. -/
@[simp, grind =]
theorem deg4NumPoly_coeff_two (α β γ : ℂ) :
    (deg4NumPoly α β γ).coeff 2 = α := by simp [deg4NumPoly_def]

/-- Coefficients of `deg4NumPoly α β γ` of degree at least `3` vanish. -/
@[simp]
theorem deg4NumPoly_coeff_of_three_le (α β γ : ℂ) {k : ℕ} (hk : 3 ≤ k) :
    (deg4NumPoly α β γ).coeff k = 0 := by
  rw [deg4NumPoly_def, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]

/-- `deg4NumPoly α β γ` has `natDegree ≤ 2`. -/
theorem deg4NumPoly_natDegree_le (α β γ : ℂ) :
    (deg4NumPoly α β γ).natDegree ≤ 2 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ deg4NumPoly_coeff_of_three_le α β γ hn

/-- `deg4NumPoly α β γ` satisfies `(deg4NumPoly α β γ).degree + 1 < 4`. -/
theorem deg4NumPoly_degree_add_one_lt (α β γ : ℂ) :
    (deg4NumPoly α β γ).degree + 1 < (4 : WithBot ℕ) :=
  (NumberTheory.polynomial_degree_add_one_lt_iff _ 4).mpr
    (Or.inr ⟨by norm_num, deg4NumPoly_natDegree_le α β γ⟩)

/-- `deg4NumPoly α β γ` satisfies `(deg4NumPoly α β γ).degree < 4`. -/
theorem deg4NumPoly_degree_lt (α β γ : ℂ) :
    (deg4NumPoly α β γ).degree < (4 : WithBot ℕ) :=
  lt_of_le_of_lt Polynomial.degree_le_natDegree
    (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt (deg4NumPoly_natDegree_le α β γ) (by norm_num)))

/-- Scalar multiplication law for `deg4NumPoly`. -/
@[simp, grind =]
theorem deg4NumPoly_C_mul (c α β γ : ℂ) :
    Polynomial.C c * deg4NumPoly α β γ = deg4NumPoly (c * α) (c * β) (c * γ) := by
  simp only [deg4NumPoly_def, mul_add, ← mul_assoc, ← Polynomial.C_mul]

/-- Two `deg4NumPoly` polynomials are equal if and only if their coefficients match. -/
theorem deg4NumPoly_eq_iff (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ) :
    deg4NumPoly α₁ β₁ γ₁ = deg4NumPoly α₂ β₂ γ₂ ↔ α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (·.coeff 2) h, by simpa using congrArg (·.coeff 1) h,
    by simpa using congrArg (·.coeff 0) h⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

/-- `deg4NumPoly 0 0 0` is the zero polynomial. -/
@[simp]
theorem deg4NumPoly_zero : deg4NumPoly 0 0 0 = 0 := by simp [deg4NumPoly_def]

/-- `deg4NumPoly α β γ = 0` if and only if `α = 0 ∧ β = 0 ∧ γ = 0`. -/
theorem deg4NumPoly_eq_zero_iff (α β γ : ℂ) :
    deg4NumPoly α β γ = 0 ↔ α = 0 ∧ β = 0 ∧ γ = 0 := by
  simpa using deg4NumPoly_eq_iff α β γ 0 0 0

/-- The field generated over `ℚ` by the coefficients of `deg4NumPoly α β γ` equals
`ℚ(α, β, γ)`. -/
theorem adjoin_range_coeff_deg4NumPoly (α β γ : ℂ) :
    IntermediateField.adjoin ℚ (Set.range (deg4NumPoly α β γ).coeff) =
      IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr ?_)
  · rintro _ ⟨k, rfl⟩; rcases lt_or_ge k 3 with hk | hk
    · interval_cases k
      · rw [deg4NumPoly_coeff_zero]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
      · rw [deg4NumPoly_coeff_one]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
      · rw [deg4NumPoly_coeff_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · rw [deg4NumPoly_coeff_of_three_le α β γ hk]
      exact (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ)).zero_mem
  · intro x hx; rcases hx with rfl | rfl | rfl
    · exact IntermediateField.subset_adjoin ℚ _ ⟨2, deg4NumPoly_coeff_two _ _ _⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨1, deg4NumPoly_coeff_one _ _ _⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨0, deg4NumPoly_coeff_zero _ _ _⟩

/-- The canonical degree-4 infinite series
`∑' n : ℕ, (α * n^2 + β * n + γ) / ∏ i : Fin 4, (q * n + s i)` (`arXiv:0909.2387`, eq. (1)). -/
noncomputable def deg4Series (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) : ℂ :=
  ∑' n : ℕ, (α * (n : ℂ) ^ 2 + β * (n : ℂ) + γ) / ∏ i : Fin 4, ((q : ℂ) * (n : ℂ) + (s i : ℂ))

/-- Definitional unfolding of `deg4Series`. -/
theorem deg4Series_def (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) :
    deg4Series α β γ q s =
      ∑' n : ℕ, (α * (n : ℂ) ^ 2 + β * (n : ℂ) + γ) /
        ∏ i : Fin 4, ((q : ℂ) * (n : ℂ) + (s i : ℂ)) := by rfl

/-- Bridge expressing `deg4Series` as `generalRatSum (deg4NumPoly α β γ) q s`. -/
theorem deg4Series_eq_generalRatSum (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) :
    deg4Series α β γ q s = generalRatSum (deg4NumPoly α β γ) q s := by
  simp [deg4Series_def, generalRatSum_def]

/-- `deg4Series` is invariant under permuting the denominator tuple `s : Fin 4 → ℕ`. -/
theorem deg4Series_perm (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    deg4Series α β γ q (s ∘ σ) = deg4Series α β γ q s := by
  rw [deg4Series_eq_generalRatSum, deg4Series_eq_generalRatSum, generalRatSum_perm]

/-- Multiplying `deg4Series` by a scalar `c : ℂ` scales `(α, β, γ)` by `c`. -/
theorem deg4Series_C_mul (c α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) :
    c * deg4Series α β γ q s = deg4Series (c * α) (c * β) (c * γ) q s := by
  rw [deg4Series_eq_generalRatSum, deg4Series_eq_generalRatSum, generalRatSum_C_mul,
    deg4NumPoly_C_mul]

/-- Summability of the terms of `deg4Series α β γ q s` for every `0 < q`. -/
theorem summable_deg4Series (α β γ : ℂ) {q : ℕ} (hq : 0 < q) (s : Fin 4 → ℕ) :
    Summable (fun n : ℕ ↦ (α * (n : ℂ) ^ 2 + β * (n : ℂ) + γ) /
        ∏ i : Fin 4, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) := by
  simpa using summable_generalRatSum (P := deg4NumPoly α β γ) hq s
    (Or.inr ⟨by norm_num, deg4NumPoly_natDegree_le α β γ⟩)

/-- Predicate characterizing the two exceptional vanishing families in `arXiv:0909.2387`,
Theorem 1.1 (eqs. (2) and (3)), up to permuting `s` and scaling `(α, β, γ)` by a nonzero complex
constant `c`. -/
def IsDeg4Exceptional (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) : Prop :=
  (q = 4 ∧ Set.range s = {1, 2, 3, 4} ∧
    ∃ c : ℂ, c ≠ 0 ∧ deg4NumPoly α β γ = Polynomial.C c * deg4NumPoly 16 12 (-1)) ∨
  (q = 6 ∧ Set.range s = {1, 2, 4, 5} ∧
    ∃ c : ℂ, c ≠ 0 ∧ deg4NumPoly α β γ = Polynomial.C c * deg4NumPoly 36 36 (-1))

/-- Definitional characterization of `IsDeg4Exceptional`. -/
theorem isDeg4Exceptional_iff (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) :
    IsDeg4Exceptional α β γ q s ↔
      (q = 4 ∧ Set.range s = {1, 2, 3, 4} ∧
        ∃ c : ℂ, c ≠ 0 ∧ deg4NumPoly α β γ = Polynomial.C c * deg4NumPoly 16 12 (-1)) ∨
      (q = 6 ∧ Set.range s = {1, 2, 4, 5} ∧
        ∃ c : ℂ, c ≠ 0 ∧ deg4NumPoly α β γ = Polynomial.C c * deg4NumPoly 36 36 (-1)) := Iff.rfl

/-- `IsDeg4Exceptional` is invariant under permuting `s : Fin 4 → ℕ`. -/
theorem isDeg4Exceptional_perm (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    IsDeg4Exceptional α β γ q (s ∘ σ) ↔ IsDeg4Exceptional α β γ q s := by
  have hrange : Set.range (s ∘ σ) = Set.range s := σ.surjective.range_comp s
  simp [isDeg4Exceptional_iff, hrange]

/-- `IsDeg4Exceptional` is invariant under scaling `(α, β, γ)` by a nonzero constant `c`. -/
theorem isDeg4Exceptional_C_mul {c : ℂ} (hc : c ≠ 0) (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) :
    IsDeg4Exceptional (c * α) (c * β) (c * γ) q s ↔ IsDeg4Exceptional α β γ q s := by
  have hmul : ∀ α₀ β₀ γ₀ : ℂ,
      (∃ d : ℂ, d ≠ 0 ∧ deg4NumPoly (c * α) (c * β) (c * γ) =
        Polynomial.C d * deg4NumPoly α₀ β₀ γ₀) ↔
      (∃ d : ℂ, d ≠ 0 ∧ deg4NumPoly α β γ = Polynomial.C d * deg4NumPoly α₀ β₀ γ₀) :=
    fun α₀ β₀ γ₀ ↦ ⟨fun ⟨d, hd, h⟩ ↦ ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by
      rw [← deg4NumPoly_C_mul] at h
      have h' := congrArg (Polynomial.C c⁻¹ * ·) h
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one, one_mul,
        ← mul_assoc, ← Polynomial.C_mul] at h'
      exact h'⟩,
    fun ⟨d, hd, h⟩ ↦ ⟨c * d, mul_ne_zero hc hd, by
      rw [← deg4NumPoly_C_mul, h, ← mul_assoc, ← Polynomial.C_mul]⟩⟩
  simp only [isDeg4Exceptional_iff, hmul]

/-! ### Partial-Fraction Setup and Periodic-Function Characterization -/

private lemma res_nat_of_mem_Icc {q x : ℕ} (hx1 : 1 ≤ x) (hxq : x ≤ q) :
    (((x : ℤ) - 1) % (q : ℤ)).toNat + 1 = x := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Bridge from `generalRatSum P q r` to `NumberTheory.periodicHarmonicSum` when `0 < q`, `r` is
injective with `1 ≤ r i ≤ q`, and `P.degree + 1 < m` (`arXiv:0909.2387`, Section 3). -/
theorem generalRatSum_eq_periodicHarmonicSum {P : Polynomial ℂ} {q : ℕ} (hq : 0 < q) {m : ℕ}
    {r : Fin m → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hP : P.degree + 1 < (m : WithBot ℕ)) :
    generalRatSum P q r =
      NumberTheory.periodicHarmonicSum
        (NumberTheory.tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
          (NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)) := by
  have hrZ : Function.Injective (fun i : Fin m ↦ (r i : ℤ)) :=
    fun _ _ hij ↦ hr (Int.ofNat.inj hij)
  have hrZ_range : ∀ i : Fin m, 1 ≤ (r i : ℤ) ∧ (r i : ℤ) ≤ (q : ℤ) :=
    fun i ↦ by exact_mod_cast hr_range i
  simpa [generalRatSum_def] using
    NumberTheory.tsum_eval_div_prod_eq_periodicHarmonicSum_of_mem_Icc hq hrZ hrZ_range
      ((NumberTheory.polynomial_degree_add_one_lt_iff P m).mp hP)

/-- Specialization of `generalRatSum_eq_periodicHarmonicSum` to `deg4Series`. -/
theorem deg4Series_eq_periodicHarmonicSum (α β γ : ℂ) {q : ℕ} (hq : 0 < q)
    {s : Fin 4 → ℕ} (hs : Function.Injective s) (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) :
    deg4Series α β γ q s =
      NumberTheory.periodicHarmonicSum
        (NumberTheory.tijdemanPeriodicFun q (fun i ↦ (s i : ℤ))
          (NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (s i : ℤ))
            (deg4NumPoly α β γ))) := by
  rw [deg4Series_eq_generalRatSum]
  exact generalRatSum_eq_periodicHarmonicSum hq hs hs_range (deg4NumPoly_degree_add_one_lt α β γ)

/-- Value of `tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) A` at `r i` when `r` is injective with
`1 ≤ r j ≤ q`. -/
theorem tijdemanPeriodicFun_nat_apply_eq {F : Type*} [AddCommMonoid F] {m q : ℕ} (hq : 0 < q)
    {r : Fin m → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (A : Fin m → F) (i : Fin m) :
    NumberTheory.tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) A (r i) = A i := by
  rw [NumberTheory.tijdemanPeriodicFun_apply_Icc hq _ A (hr_range i).1 (hr_range i).2,
    show Finset.univ.filter (fun j : Fin m ↦ (((r j : ℤ) - 1) % (q : ℤ)).toNat + 1 = r i) =
        {i} from by
      ext j; simp [res_nat_of_mem_Icc (hr_range j).1 (hr_range j).2, hr.eq_iff],
    Finset.sum_singleton]

/-- Vanishing of `tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) A x` for `x ∈ {1, ..., q}` outside
the image of `r`. -/
theorem tijdemanPeriodicFun_nat_eq_zero_of_forall_ne {F : Type*} [AddCommMonoid F] {m q : ℕ}
    (hq : 0 < q) {r : Fin m → ℕ} (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) (A : Fin m → F)
    {x : ℕ} (hx1 : 1 ≤ x) (hxq : x ≤ q) (hnone : ∀ i, r i ≠ x) :
    NumberTheory.tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) A x = 0 :=
  NumberTheory.tijdemanPeriodicFun_eq_zero_of_forall_ne hq _ A hx1 hxq fun i ↦ by
    rw [res_nat_of_mem_Icc (hr_range i).1 (hr_range i).2]; exact hnone i

/-- Congruence invariance of `tijdemanPeriodicFun`: `a ≡ b [MOD q]` implies `f a = f b`. -/
theorem tijdemanPeriodicFun_eq_of_modEq {F : Type*} [AddCommMonoid F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (A : Fin m → F) {a b : ℕ} (hab : a ≡ b [MOD q]) :
    NumberTheory.tijdemanPeriodicFun q s A a = NumberTheory.tijdemanPeriodicFun q s A b := by
  have hmod : (a : ℤ) % (q : ℤ) = (b : ℤ) % (q : ℤ) := by
    rw [← Int.natCast_emod, ← Int.natCast_emod]; exact congrArg (fun k : ℕ ↦ (k : ℤ)) hab
  simp_rw [NumberTheory.tijdemanPeriodicFun_def, hmod]

/-- Nonvanishing of `f (r i)` at every node `r i` whenever `P` is coprime to the denominator
polynomial `∏ i, (C q * X + C (r i))`. -/
theorem tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime {F : Type*} [Field F] [CharZero F]
    {m q : ℕ} (hq : 0 < q) {r : Fin m → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial F}
    (hcop : IsCoprime P
      (∏ i : Fin m, (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (r i : F))))
    (i : Fin m) :
    NumberTheory.tijdemanPeriodicFun q (fun j ↦ (r j : ℤ))
      (NumberTheory.lagrangePartialFractionCoeff q (fun j ↦ (r j : ℤ)) P) (r i) ≠ 0 := by
  rw [tijdemanPeriodicFun_nat_apply_eq hq hr hr_range]
  have hrZ : Function.Injective (fun j : Fin m ↦ (r j : ℤ)) :=
    fun _ _ hab ↦ hr (Int.ofNat.inj hab)
  exact (NumberTheory.isCoprime_prod_iff_forall_lagrangePartialFractionCoeff_ne_zero hq hrZ P).mp
    (by simpa only [Int.cast_natCast] using hcop) i

/-- On `x ∈ {1, ..., q}`, under the coprimality hypothesis `hcop`, `f x ≠ 0` holds if and only
if `x ∈ Set.range r`. -/
theorem tijdemanPeriodicFun_nat_ne_zero_iff_mem_range {F : Type*} [Field F] [CharZero F]
    {m q : ℕ} (hq : 0 < q) {r : Fin m → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial F}
    (hcop : IsCoprime P
      (∏ i : Fin m, (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (r i : F))))
    {x : ℕ} (hx1 : 1 ≤ x) (hxq : x ≤ q) :
    NumberTheory.tijdemanPeriodicFun q (fun j ↦ (r j : ℤ))
        (NumberTheory.lagrangePartialFractionCoeff q (fun j ↦ (r j : ℤ)) P) x ≠ 0 ↔
      x ∈ Set.range r := by
  refine ⟨fun hne ↦ by_contra fun hx ↦ hne ?_, fun ⟨i, hi⟩ ↦ hi ▸
    tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop i⟩
  exact tijdemanPeriodicFun_nat_eq_zero_of_forall_ne hq hr_range _ hx1 hxq fun i hi ↦ hx ⟨i, hi⟩

/-- The sum of the values `f (r i)` vanishes whenever `P.degree + 1 < m`. -/
theorem sum_tijdemanPeriodicFun_nat_eq_zero {F : Type*} [Field F] [CharZero F] {m q : ℕ}
    (hq : 0 < q) {r : Fin m → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial F}
    (hP : P.degree + 1 < (m : WithBot ℕ)) :
    ∑ i : Fin m,
      NumberTheory.tijdemanPeriodicFun q (fun j ↦ (r j : ℤ))
        (NumberTheory.lagrangePartialFractionCoeff q (fun j ↦ (r j : ℤ)) P) (r i) = 0 := by
  simp_rw [tijdemanPeriodicFun_nat_apply_eq hq hr hr_range]
  exact NumberTheory.sum_lagrangePartialFractionCoeff_eq_zero hq
    (fun _ _ hab ↦ hr (Int.ofNat.inj hab)) hP

/-- The period sum `∑ x ∈ Finset.Icc 1 q, f x` vanishes whenever `P.degree + 1 < m`. -/
theorem sum_tijdemanPeriodicFun_Icc_nat_eq_zero {F : Type*} [Field F] [CharZero F] {m q : ℕ}
    (hq : 0 < q) {r : Fin m → ℕ} (hr : Function.Injective r)
    {P : Polynomial F} (hP : P.degree + 1 < (m : WithBot ℕ)) :
    ∑ x ∈ Finset.Icc 1 q,
      NumberTheory.tijdemanPeriodicFun q (fun j ↦ (r j : ℤ))
        (NumberTheory.lagrangePartialFractionCoeff q (fun j ↦ (r j : ℤ)) P) x = 0 :=
  NumberTheory.sum_tijdemanPeriodicFun_Icc_eq_zero hq _
    (NumberTheory.sum_lagrangePartialFractionCoeff_eq_zero hq
      (fun _ _ hab ↦ hr (Int.ofNat.inj hab)) hP)

/-- Expressing a mean-zero linear partial-fraction series
`∑' n, ∑ i, c i / (q * n + r i)` as `NumberTheory.periodicHarmonicSum`. -/
theorem tsum_sum_div_linear_eq_periodicHarmonicSum {m q : ℕ} (hq : 0 < q) {r : Fin m → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {c : Fin m → ℂ}
    (hc : ∑ i : Fin m, c i = 0) :
    (∑' n : ℕ, ∑ i : Fin m, c i / ((q : ℂ) * (n : ℂ) + (r i : ℂ))) =
      NumberTheory.periodicHarmonicSum
        (NumberTheory.tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) c) := by
  rw [NumberTheory.periodicHarmonicSum_eq_tsum_block hq
    (NumberTheory.tijdemanPeriodicFun_add_period q _ c)
    (NumberTheory.sum_tijdemanPeriodicFun_Icc_eq_zero hq _ hc)]
  congr 1; ext n
  have hsub : Finset.image r Finset.univ ⊆ Finset.Icc 1 q :=
    Finset.image_subset_iff.mpr fun i _ ↦ Finset.mem_Icc.mpr (hr_range i)
  rw [← Finset.sum_subset hsub fun x hx hx_not ↦ ?_,
    Finset.sum_image (fun a _ b _ hab ↦ hr hab)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tijdemanPeriodicFun_nat_apply_eq hq hr hr_range c i]
    push_cast; rfl
  · have hnone : ∀ i : Fin m, r i ≠ x := fun i hi ↦
      hx_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    rw [tijdemanPeriodicFun_nat_eq_zero_of_forall_ne hq hr_range c
      (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2 hnone, zero_div]

/-- Each Lagrange partial-fraction coefficient lies in the field generated over `ℚ` by the
coefficients of `P`. -/
theorem lagrangePartialFractionCoeff_mem_adjoin_coeff {F : Type*} [Field F] [Algebra ℚ F]
    {m : ℕ} (q : ℕ) (s : Fin m → ℤ) (P : Polynomial F) (i : Fin m) :
    NumberTheory.lagrangePartialFractionCoeff q s P i ∈
      IntermediateField.adjoin ℚ (Set.range P.coeff) := by
  let L : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range P.coeff)
  rw [NumberTheory.lagrangePartialFractionCoeff_def, Polynomial.eval_eq_sum_range]
  have hsiL : (s i : F) ∈ L := by simpa only [map_intCast] using L.algebraMap_mem (s i : ℚ)
  have hxL : -(s i : F) / (q : F) ∈ L := L.div_mem (L.neg_mem hsiL)
    (by simpa only [map_natCast] using L.algebraMap_mem (q : ℚ))
  refine L.div_mem (L.sum_mem fun k _ ↦ L.mul_mem
    (IntermediateField.subset_adjoin ℚ (Set.range P.coeff) ⟨k, rfl⟩)
    (L.toSubalgebra.pow_mem hxL k))
    (L.prod_mem fun j _ ↦ L.sub_mem
      (by simpa only [map_intCast] using L.algebraMap_mem (s j : ℚ)) hsiL)

/-- `ℚ(f(1), ..., f(q)) ≤ ℚ(P.coeff)` for the Tijdeman periodic function `f` attached to `P`. -/
theorem adjoin_range_tijdemanPeriodicFun_le {F : Type*} [Field F] [Algebra ℚ F] {m : ℕ}
    (q : ℕ) (r : Fin m → ℕ) (P : Polynomial F) :
    IntermediateField.adjoin ℚ
        (Set.range (fun a : Fin q ↦
          NumberTheory.tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
            (NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) (a.1 + 1))) ≤
      IntermediateField.adjoin ℚ (Set.range P.coeff) := by
  let A : Fin m → F := NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P
  have hA : IntermediateField.adjoin ℚ (Set.range A) ≤
      IntermediateField.adjoin ℚ (Set.range P.coeff) :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ lagrangePartialFractionCoeff_mem_adjoin_coeff q (fun i ↦ (r i : ℤ)) P i
  exact le_trans (IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ ↦
    ha ▸ NumberTheory.tijdemanPeriodicFun_mem_adjoin q (fun i ↦ (r i : ℤ)) A (a.1 + 1)) hA

/-- Specialization of `adjoin_range_tijdemanPeriodicFun_le` to `deg4NumPoly α β γ`. -/
theorem adjoin_range_tijdemanPeriodicFun_deg4_le (α β γ : ℂ) (q : ℕ) (s : Fin 4 → ℕ) :
    IntermediateField.adjoin ℚ
        (Set.range (fun a : Fin q ↦
          NumberTheory.tijdemanPeriodicFun q (fun i ↦ (s i : ℤ))
            (NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (s i : ℤ))
              (deg4NumPoly α β γ)) (a.1 + 1))) ≤
      IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ) := by
  rw [← adjoin_range_coeff_deg4NumPoly α β γ]
  exact adjoin_range_tijdemanPeriodicFun_le q s (deg4NumPoly α β γ)

/-- Field equality `ℚ(A₁, ..., Aₘ) = ℚ(P.coeff)` when `0 < q`, `r` is injective, and
`P.degree < m`. -/
theorem adjoin_range_lagrangePartialFractionCoeff_nat_eq {F : Type*} [Field F] [Algebra ℚ F]
    {m q : ℕ} (hq : 0 < q) {r : Fin m → ℕ} (hr : Function.Injective r) {P : Polynomial F}
    (hP : P.degree < (m : WithBot ℕ)) :
    IntermediateField.adjoin ℚ
        (Set.range (NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)) =
      IntermediateField.adjoin ℚ (Set.range P.coeff) :=
  NumberTheory.adjoin_range_lagrangePartialFractionCoeff_eq hq
    (fun _ _ hab ↦ hr (Int.ofNat.inj hab)) hP

/-- Field equality `ℚ(f(1), ..., f(q)) = ℚ(P.coeff)` when `0 < q`, `r` is injective with
`1 ≤ r i ≤ q`, and `P.degree < m` (`arXiv:0909.2387`, Section 3). -/
theorem adjoin_range_tijdemanPeriodicFun_eq {F : Type*} [Field F] [Algebra ℚ F] {m q : ℕ}
    (hq : 0 < q) {r : Fin m → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial F} (hP : P.degree < (m : WithBot ℕ)) :
    IntermediateField.adjoin ℚ
        (Set.range (fun a : Fin q ↦
          NumberTheory.tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
            (NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) (a.1 + 1))) =
      IntermediateField.adjoin ℚ (Set.range P.coeff) := by
  refine le_antisymm (adjoin_range_tijdemanPeriodicFun_le q r P) ?_
  rw [← adjoin_range_lagrangePartialFractionCoeff_nat_eq hq hr hP]
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  let a : Fin q := ⟨r i - 1, by have := (hr_range i).2; omega⟩
  have ha : a.1 + 1 = r i := by have := (hr_range i).1; dsimp [a]; omega
  exact IntermediateField.subset_adjoin ℚ _ ⟨a, by
    dsimp only; rw [ha, tijdemanPeriodicFun_nat_apply_eq hq hr hr_range]⟩

/-- Field equality `ℚ(f(1), ..., f(q)) = ℚ(α, β, γ)` for `deg4NumPoly α β γ`. -/
theorem adjoin_range_tijdemanPeriodicFun_deg4_eq (α β γ : ℂ) {q : ℕ} (hq : 0 < q)
    {s : Fin 4 → ℕ} (hs : Function.Injective s) (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) :
    IntermediateField.adjoin ℚ
        (Set.range (fun a : Fin q ↦
          NumberTheory.tijdemanPeriodicFun q (fun i ↦ (s i : ℤ))
            (NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (s i : ℤ))
              (deg4NumPoly α β γ)) (a.1 + 1))) =
      IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ) := by
  rw [adjoin_range_tijdemanPeriodicFun_eq hq hs hs_range (deg4NumPoly_degree_lt α β γ),
    adjoin_range_coeff_deg4NumPoly]

private lemma isUnit_of_isUnit_map {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (ι : F₁ →+* F₂) (hinj : Function.Injective ι) {a : Polynomial F₁}
    (ha : IsUnit (a.map ι)) : IsUnit a := by
  rw [Polynomial.isUnit_iff] at ha ⊢
  rcases ha with ⟨u, hu_ne, hu_eq⟩
  have hdeg : a.natDegree = 0 := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, ← hu_eq, Polynomial.natDegree_C]
  have ha0 : a ≠ 0 := fun ha0 ↦ hu_ne.ne_zero
    (by rw [ha0, Polynomial.map_zero, Polynomial.C_eq_zero] at hu_eq; exact hu_eq)
  refine ⟨a.coeff 0, isUnit_iff_ne_zero.mpr fun hc0 ↦ ha0 ?_,
    (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc0, map_zero]

/-- If the cyclotomic polynomial `Φ_q` is irreducible over a larger intermediate field `L₂`, then
`Φ_q` is also irreducible over any smaller intermediate field `L₁ ≤ L₂`. -/
theorem irreducible_cyclotomic_of_le {K : Type*} [Field K] [Algebra ℚ K]
    {L₁ L₂ : IntermediateField ℚ K} (hL : L₁ ≤ L₂) {q : ℕ}
    (hirr : Irreducible (Polynomial.cyclotomic q L₂)) :
    Irreducible (Polynomial.cyclotomic q L₁) := by
  let ι : L₁ →+* L₂ :=
    { toFun := fun x ↦ ⟨x.1, hL x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (fun z : L₂ ↦ (z : K)) h)
  have hmap : (Polynomial.cyclotomic q L₁).map ι = Polynomial.cyclotomic q L₂ :=
    Polynomial.map_cyclotomic q ι
  refine ⟨fun hu ↦ hirr.not_isUnit (hmap ▸ hu.map (Polynomial.mapRingHom ι)), fun a b hab ↦ ?_⟩
  have hmul := congrArg (Polynomial.map ι) hab
  rw [hmap, Polynomial.map_mul] at hmul
  exact (hirr.isUnit_or_isUnit hmul).imp
    (isUnit_of_isUnit_map ι hinj) (isUnit_of_isUnit_map ι hinj)

/-- If `Φ_q` is irreducible over `ℚ(P.coeff)`, then `Φ_q` is irreducible over
`ℚ(f(1), ..., f(q))`. -/
theorem irreducible_cyclotomic_tijdemanPeriodicFun {F : Type*} [Field F] [Algebra ℚ F] {m : ℕ}
    (q : ℕ) (r : Fin m → ℕ) (P : Polynomial F)
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range P.coeff)))) :
    Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ
        (Set.range (fun a : Fin q ↦
          NumberTheory.tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
            (NumberTheory.lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)
              (a.1 + 1))))) :=
  irreducible_cyclotomic_of_le (adjoin_range_tijdemanPeriodicFun_le q r P) hirr

/-- Number of entries of `r : Fin m → ℕ` coprime to `q` (denoted `ρ` in `arXiv:0909.2387`,
Section 3). -/
def coprimeCount (q : ℕ) {m : ℕ} (r : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ (r i).Coprime q).card

/-- Definitional unfolding of `coprimeCount`. -/
theorem coprimeCount_def (q : ℕ) {m : ℕ} (r : Fin m → ℕ) :
    coprimeCount q r = (Finset.univ.filter fun i : Fin m ↦ (r i).Coprime q).card := by rfl

/-- `coprimeCount q r` is at most `m`. -/
theorem coprimeCount_le (q : ℕ) {m : ℕ} (r : Fin m → ℕ) : coprimeCount q r ≤ m := by
  simpa [coprimeCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i ↦ (r i).Coprime q)

/-- `coprimeCount` is invariant under permuting `r : Fin m → ℕ`. -/
theorem coprimeCount_perm (q : ℕ) {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    coprimeCount q (r ∘ σ) = coprimeCount q r := by
  simp only [coprimeCount_def]
  refine Finset.card_nbij (fun i ↦ σ i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ hab ↦ σ.injective hab) (fun j hj ↦ ⟨σ.symm j, by simpa using hj, by simp⟩)

/-- `coprimeCount q r = 0` if and only if no entry `r i` is coprime to `q`. -/
theorem coprimeCount_eq_zero_iff (q : ℕ) {m : ℕ} (r : Fin m → ℕ) :
    coprimeCount q r = 0 ↔ ∀ i : Fin m, ¬ (r i).Coprime q := by
  simp [coprimeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- `coprimeCount q r = m` if and only if every entry `r i` is coprime to `q`. -/
theorem coprimeCount_eq_card_iff (q : ℕ) {m : ℕ} (r : Fin m → ℕ) :
    coprimeCount q r = m ↔ ∀ i : Fin m, (r i).Coprime q := by
  rw [coprimeCount_def]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hsub := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun j : Fin m ↦ (r j).Coprime q) Finset.univ)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact h.ge)
    have hi : i ∈ Finset.univ.filter (fun j : Fin m ↦ (r j).Coprime q) := by
      rw [hsub]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · have hfilt : (Finset.univ.filter fun j : Fin m ↦ (r j).Coprime q) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact h j
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- If `coprimeCount q r < m`, then some `r i` is not coprime to `q`. -/
theorem exists_not_coprime_of_coprimeCount_lt {q m : ℕ} {r : Fin m → ℕ}
    (hlt : coprimeCount q r < m) : ∃ i : Fin m, ¬ (r i).Coprime q := by
  by_contra h; push Not at h; exact hlt.ne ((coprimeCount_eq_card_iff q r).mpr h)

/-- If `0 < coprimeCount q r`, then some `r i` is coprime to `q`. -/
theorem exists_coprime_of_pos_coprimeCount {q m : ℕ} {r : Fin m → ℕ}
    (hpos : 0 < coprimeCount q r) : ∃ i : Fin m, (r i).Coprime q := by
  by_contra h; push Not at h; exact hpos.ne' ((coprimeCount_eq_zero_iff q r).mpr h)

/-! ### Common-GCD Reduction -/

/-- `(Finset.univ.gcd r).Coprime q` holds if and only if no prime factor of `q` divides every
`r i`. -/
theorem gcd_finset_coprime_iff {m : ℕ} (r : Fin m → ℕ) (q : ℕ) :
    (Finset.univ.gcd r).Coprime q ↔ ∀ p : ℕ, p.Prime → p ∣ q → ∃ i : Fin m, ¬ p ∣ r i := by
  refine ⟨fun hcop p hp hpq ↦ by_contra fun hall ↦ ?_, fun hall ↦ by_contra fun hnc ↦ ?_⟩
  · push Not at hall
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Finset.dvd_gcd fun i _ ↦ hall i) hpq)
  · rw [Nat.Coprime] at hnc
    set d : ℕ := Nat.gcd (Finset.univ.gcd r) q
    rcases eq_or_ne d 0 with hd0 | hd_ne0
    · obtain ⟨i, hi⟩ := hall 2 Nat.prime_two ((Nat.gcd_eq_zero_iff.mp hd0).2 ▸ dvd_zero 2)
      have hdvd : Finset.univ.gcd r ∣ r i := Finset.gcd_dvd (Finset.mem_univ i)
      rw [(Nat.gcd_eq_zero_iff.mp hd0).1, zero_dvd_iff] at hdvd; exact hi (hdvd ▸ dvd_zero 2)
    · have h1lt : 1 < d := by omega
      obtain ⟨i, hi⟩ := hall d.minFac (Nat.minFac_prime h1lt.ne')
        ((Nat.minFac_dvd d).trans (Nat.gcd_dvd_right _ _))
      exact hi (((Nat.minFac_dvd d).trans (Nat.gcd_dvd_left _ _)).trans
        (Finset.gcd_dvd (Finset.mem_univ i)))

/-- Dividing `q` and every `r i` by `g = gcd(Finset.univ.gcd r, q)` leaves a coprime tuple. -/
theorem gcd_div_common_gcd_coprime {m : ℕ} (r : Fin m → ℕ) {q : ℕ} (hq : 0 < q) :
    let g := Nat.gcd (Finset.univ.gcd r) q
    (Finset.univ.gcd (fun i : Fin m ↦ r i / g)).Coprime (q / g) := by
  intro g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hgq : g ∣ q := Nat.gcd_dvd_right _ _
  have hgr : ∀ i : Fin m, g ∣ r i := fun i ↦
    (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
  rw [gcd_finset_coprime_iff]
  intro p hp hpq'; by_contra hall; push Not at hall
  have hpg_q : g * p ∣ q := by
    obtain ⟨k, hk⟩ := hpq'; exact ⟨k, by rw [← Nat.mul_div_cancel' hgq, hk]; ring⟩
  have hpg_r : ∀ i : Fin m, g * p ∣ r i := fun i ↦ by
    obtain ⟨k, hk⟩ := hall i; exact ⟨k, by rw [← Nat.mul_div_cancel' (hgr i), hk]; ring⟩
  have hp1 : p ∣ 1 := (Nat.mul_dvd_mul_iff_left hg_pos).mp
    (by simpa only [mul_one] using Nat.dvd_gcd (Finset.dvd_gcd fun i _ ↦ hpg_r i) hpg_q)
  exact hp.ne_one (Nat.eq_one_of_dvd_one hp1)

/-- Factoring out a common divisor `g ∣ q, r i` from `generalRatSum P q r` scales the series by
`(g ^ m)⁻¹`. -/
theorem generalRatSum_div_common_gcd {P : Polynomial ℂ} {q g m : ℕ} (hgq : g ∣ q)
    {r : Fin m → ℕ} (hgr : ∀ i, g ∣ r i) :
    generalRatSum P q r = ((g : ℂ) ^ m)⁻¹ * generalRatSum P (q / g) (fun i ↦ r i / g) := by
  rw [generalRatSum_def, generalRatSum_def, tsum_const_mul_uncond]
  congr 1; ext n
  have hden : ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (r i : ℂ)) =
      (g : ℂ) ^ m * ∏ i : Fin m, (((q / g : ℕ) : ℂ) * (n : ℂ) + ((r i / g : ℕ) : ℂ)) := by
    rw [show (g : ℂ) ^ m = ∏ _i : Fin m, (g : ℂ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [(Nat.mul_div_cancel' hgq).symm, (Nat.mul_div_cancel' (hgr i)).symm]
    push_cast; ring
  rw [hden, div_mul_eq_div_div]; ring

private lemma hasOrderedHarmonicSum_scale {g q' : ℕ} (hg : 0 < g) (hq' : 0 < q') {h : ℕ → ℂ}
    (hper : ∀ n, h (n + q') = h n) (hsum : ∑ r ∈ Finset.Icc 1 q', h r = 0) {f : ℕ → ℂ}
    (hf : ∀ n, 1 ≤ n → f n = if g ∣ n then h (n / g) else 0) :
    NumberTheory.HasOrderedHarmonicSum f ((g : ℂ)⁻¹ * NumberTheory.periodicHarmonicSum h) := by
  have hh := NumberTheory.hasOrderedHarmonicSum_of_periodic hq' hper hsum
  rw [hh.periodicHarmonicSum_eq]
  rw [NumberTheory.hasOrderedHarmonicSum_def] at hh ⊢
  have hdiv : Tendsto (fun N : ℕ ↦ N / g) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨g * b, fun N hN ↦ (Nat.le_div_iff_mul_le hg).mpr (by simpa [mul_comm] using hN)⟩
  refine ((hh.comp hdiv).const_mul (g : ℂ)⁻¹).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  have hfilter : ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ g ∣ n), h (n / g) / (n : ℂ) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n hn ↦ by
      rw [hf n (Finset.mem_Icc.mp hn).1]; split_ifs <;> simp
  rw [hfilter, Finset.mul_sum]
  refine Finset.sum_nbij (fun k ↦ g * k) ?_ (fun _ _ _ _ hab ↦ mul_left_cancel₀ hg.ne' hab) ?_ ?_
  · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg hk1,
      mul_comm k g ▸ (Nat.le_div_iff_mul_le hg).mp hkN⟩, dvd_mul_right g k⟩
  · intro n hn
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnI, hgn⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
    exact ⟨n / g, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hn1 hgn) hg, Nat.div_le_div_right hnN⟩),
      Nat.mul_div_cancel' hgn⟩
  · intro k _; rw [Nat.mul_div_cancel_left k hg, Nat.cast_mul, div_mul_eq_div_div]; ring

/-- Scaling a mean-zero `q'`-periodic harmonic series by inserting zeros at non-multiples of `g`
scales `periodicHarmonicSum` by `g⁻¹`. -/
theorem periodicHarmonicSum_scale {g q' : ℕ} (hg : 0 < g) (hq' : 0 < q') {h : ℕ → ℂ}
    (hper : ∀ n, h (n + q') = h n) (hsum : ∑ r ∈ Finset.Icc 1 q', h r = 0) {f : ℕ → ℂ}
    (hf : ∀ n, 1 ≤ n → f n = if g ∣ n then h (n / g) else 0) :
    NumberTheory.periodicHarmonicSum f = (g : ℂ)⁻¹ * NumberTheory.periodicHarmonicSum h :=
  (hasOrderedHarmonicSum_scale hg hq' hper hsum hf).periodicHarmonicSum_eq

/-- Pointwise scaling identity for `tijdemanPeriodicFun` under multiplying period and nodes by
`g > 0`. -/
theorem tijdemanPeriodicFun_scale_mul {F : Type*} [AddCommMonoid F] {m g q' : ℕ}
    (hg : 0 < g) (r' : Fin m → ℕ) (A : Fin m → F) (n : ℕ) :
    NumberTheory.tijdemanPeriodicFun (g * q') (fun i ↦ ((g * r' i : ℕ) : ℤ)) A n =
      if g ∣ n then
        NumberTheory.tijdemanPeriodicFun q' (fun i ↦ (r' i : ℤ)) A (n / g)
      else 0 := by
  have hgZ : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg
  simp only [NumberTheory.tijdemanPeriodicFun_def]
  split_ifs with hgn
  · obtain ⟨k, rfl⟩ := hgn
    rw [Nat.mul_div_cancel_left k hg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq_iff :
        ((g * k : ℕ) : ℤ) % ((g * q' : ℕ) : ℤ) = ((g * r' i : ℕ) : ℤ) % ((g * q' : ℕ) : ℤ) ↔
          (k : ℤ) % (q' : ℤ) = (r' i : ℤ) % (q' : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
      push_cast; rw [← mul_sub, Int.mul_dvd_mul_iff_left hgZ.ne']
    simp only [heq_iff]
  · refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hgn ?_)
    have hdvd : ((g * q' : ℕ) : ℤ) ∣ (n : ℤ) - ((g * r' i : ℕ) : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, heq, sub_self, Int.zero_emod]
    have hgdvd : (g : ℤ) ∣ (n : ℤ) - (g : ℤ) * (r' i : ℤ) :=
      (by push_cast; exact dvd_mul_right (g : ℤ) (q' : ℤ) :
        (g : ℤ) ∣ ((g * q' : ℕ) : ℤ)).trans (by simpa [Nat.cast_mul] using hdvd)
    exact Int.natCast_dvd_natCast.mp
      (by simpa using dvd_add hgdvd (dvd_mul_right (g : ℤ) (r' i : ℤ)))

/-- Factoring out a common divisor `g ∣ q, r i` from a `tijdemanPeriodicFun` harmonic sum
scales `periodicHarmonicSum` by `g⁻¹`. -/
theorem periodicHarmonicSum_tijdemanPeriodicFun_div_gcd {m q g : ℕ} (hg : 0 < g) (hgq : g ∣ q)
    (hq' : 0 < q / g) {r : Fin m → ℕ} (hgr : ∀ i, g ∣ r i) {A : Fin m → ℂ}
    (hA : ∑ i : Fin m, A i = 0) :
    NumberTheory.periodicHarmonicSum
        (NumberTheory.tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) =
      (g : ℂ)⁻¹ *
        NumberTheory.periodicHarmonicSum
          (NumberTheory.tijdemanPeriodicFun (q / g) (fun i ↦ ((r i / g : ℕ) : ℤ)) A) := by
  let r' : Fin m → ℕ := fun i ↦ r i / g
  have hr_eq : (fun i ↦ (r i : ℤ)) = (fun i ↦ ((g * r' i : ℕ) : ℤ)) := by
    ext i; exact_mod_cast (Nat.mul_div_cancel' (hgr i)).symm
  refine periodicHarmonicSum_scale hg hq'
    (NumberTheory.tijdemanPeriodicFun_add_period (q / g) (fun i ↦ (r' i : ℤ)) A)
    (NumberTheory.sum_tijdemanPeriodicFun_Icc_eq_zero hq' (fun i ↦ (r' i : ℤ)) hA)
    fun n _ ↦ ?_
  conv_lhs => rw [(Nat.mul_div_cancel' hgq).symm, hr_eq]
  exact tijdemanPeriodicFun_scale_mul hg r' A n

/-- Factoring out a common divisor `g ∣ q, r i` from a mean-zero linear partial-fraction series
scales the series by `g⁻¹` (`arXiv:0909.2387`, Section 3). -/
theorem tsum_sum_div_linear_div_common_gcd {m q g : ℕ} (hq : 0 < q) (hg : 0 < g) (hgq : g ∣ q)
    {r : Fin m → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hgr : ∀ i, g ∣ r i) {c : Fin m → ℂ} (hc : ∑ i : Fin m, c i = 0) :
    (∑' n : ℕ, ∑ i : Fin m, c i / ((q : ℂ) * (n : ℂ) + (r i : ℂ))) =
      (g : ℂ)⁻¹ *
        (∑' n : ℕ,
          ∑ i : Fin m, c i / (((q / g : ℕ) : ℂ) * (n : ℂ) + ((r i / g : ℕ) : ℂ))) := by
  have hq' : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hgq) hg
  have hr'_inj : Function.Injective (fun i ↦ r i / g) := fun a b hab ↦ hr <| by
    dsimp only at hab; rw [← Nat.mul_div_cancel' (hgr a), ← Nat.mul_div_cancel' (hgr b), hab]
  have hr'_range : ∀ i, 1 ≤ r i / g ∧ r i / g ≤ q / g := fun i ↦
    ⟨Nat.div_pos (Nat.le_of_dvd (hr_range i).1 (hgr i)) hg, Nat.div_le_div_right (hr_range i).2⟩
  rw [tsum_sum_div_linear_eq_periodicHarmonicSum hq hr hr_range hc,
    tsum_sum_div_linear_eq_periodicHarmonicSum hq' hr'_inj hr'_range hc]
  exact periodicHarmonicSum_tijdemanPeriodicFun_div_gcd hg hgq hq' hgr hc

/-! ### Canonical $q = 4$ and $q = 6$ Exceptional Zero Evaluations -/

private lemma hasOrderedHarmonicSum_doublePeriodEven_sub {p : ℕ} (hp : 0 < p) {g : ℕ → ℂ}
    (hg_per : ∀ n, g (n + p) = g n) (hg_sum : ∑ r ∈ Finset.Icc 1 p, g r = 0) :
    NumberTheory.HasOrderedHarmonicSum
      (fun n : ℕ ↦ 2 * (if n % 2 = 0 then g (n / 2) else 0) - g n) 0 := by
  have hg_ord := NumberTheory.hasOrderedHarmonicSum_of_periodic hp hg_per hg_sum
  set S : ℂ := NumberTheory.periodicHarmonicSum g
  have hh_ord : NumberTheory.HasOrderedHarmonicSum
      (fun n : ℕ ↦ if n % 2 = 0 then g (n / 2) else 0) ((1 / 2 : ℂ) * S) := by
    simpa [one_div] using hasOrderedHarmonicSum_scale (g := 2) (q' := p) (by norm_num) hp
      hg_per hg_sum (fun n _ ↦ by simp [Nat.dvd_iff_mod_eq_zero])
  have hsub := (hh_ord.const_mul 2).sub (hg_ord.periodicHarmonicSum_eq ▸ hg_ord)
  rwa [show 2 * ((1 / 2 : ℂ) * S) - S = 0 by ring] at hsub

private lemma fin4_vec1234_inj : Function.Injective (![1, 2, 3, 4] : Fin 4 → ℕ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

private lemma fin4_vec1234_range : Set.range (![1, 2, 3, 4] : Fin 4 → ℕ) = {1, 2, 3, 4} := by
  ext x; simp; tauto

private lemma fin4_vec1245_inj : Function.Injective (![1, 2, 4, 5] : Fin 4 → ℕ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

private lemma fin4_vec1245_range : Set.range (![1, 2, 4, 5] : Fin 4 → ℕ) = {1, 2, 4, 5} := by
  ext x; simp; tauto

private lemma fin4_erase_eq_filter (k : Fin 4) :
    Finset.univ.erase k = Finset.univ.filter (· ≠ k) := by ext j; simp [ne_comm]

/-- Canonical `q = 4` zero evaluation (`arXiv:0909.2387`, eq. (2), Section 3):
`∑' n, (16n^2 + 12n - 1) / ((4n + 1)(4n + 2)(4n + 3)(4n + 4)) = 0`. -/
theorem canonicalDeg4Q4Series_eq_zero :
    deg4Series 16 12 (-1) 4 ![1, 2, 3, 4] = 0 := by
  let r₄ : Fin 4 → ℕ := ![1, 2, 3, 4]
  change deg4Series 16 12 (-1) 4 r₄ = 0
  rw [deg4Series_eq_periodicHarmonicSum 16 12 (-1) (by norm_num : 0 < 4)
    fin4_vec1234_inj (fun i ↦ by fin_cases i <;> decide)]
  let A := NumberTheory.lagrangePartialFractionCoeff 4
    (fun i : Fin 4 ↦ (r₄ i : ℤ)) (deg4NumPoly 16 12 (-1))
  have hA : ∀ i : Fin 4, A i = ![(-1 / 2 : ℂ), 3 / 2, -1 / 2, -1 / 2] i := fun i ↦ by
    fin_cases i <;> simp [A, r₄, NumberTheory.lagrangePartialFractionCoeff_def,
      fin4_erase_eq_filter, Finset.prod_filter, Fin.prod_univ_four] <;> norm_num
  let g : ℕ → ℂ := fun n ↦ if n % 2 = 1 then 1 else -1
  have hord := (@hasOrderedHarmonicSum_doublePeriodEven_sub 2 (by norm_num) g
    (fun n ↦ by simp [g, Nat.add_mod_right])
    (by rw [show Finset.Icc 1 2 = {1, 2} by decide]; norm_num [g])).const_mul (1 / 2 : ℂ)
  rw [mul_zero] at hord
  change NumberTheory.periodicHarmonicSum
    (NumberTheory.tijdemanPeriodicFun 4 (fun i : Fin 4 ↦ (r₄ i : ℤ)) A) = 0
  refine (hord.congr fun n _ ↦ ?_).periodicHarmonicSum_eq
  rw [NumberTheory.tijdemanPeriodicFun_def, Fin.sum_univ_four, hA 0, hA 1, hA 2, hA 3]
  dsimp only [g, r₄]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  rw [show (n : ℤ) % ((4 : ℕ) : ℤ) = ((n % 4 : ℕ) : ℤ) by exact_mod_cast Int.natCast_emod n 4,
    show n % 2 = (n % 4) % 2 by omega, show (n / 2) % 2 = ((n % 4) / 2) % 2 by omega]
  interval_cases h : n % 4 <;> norm_num

/-- Canonical `q = 6` zero evaluation (`arXiv:0909.2387`, eq. (3), Section 3):
`∑' n, (36n^2 + 36n - 1) / ((6n + 1)(6n + 2)(6n + 4)(6n + 5)) = 0`. -/
theorem canonicalDeg4Q6Series_eq_zero :
    deg4Series 36 36 (-1) 6 ![1, 2, 4, 5] = 0 := by
  let r₆ : Fin 4 → ℕ := ![1, 2, 4, 5]
  change deg4Series 36 36 (-1) 6 r₆ = 0
  rw [deg4Series_eq_periodicHarmonicSum 36 36 (-1) (by norm_num : 0 < 6)
    fin4_vec1245_inj (fun i ↦ by fin_cases i <;> decide)]
  let A := NumberTheory.lagrangePartialFractionCoeff 6
    (fun i : Fin 4 ↦ (r₆ i : ℤ)) (deg4NumPoly 36 36 (-1))
  have hA : ∀ i : Fin 4, A i = ![(-1 / 2 : ℂ), 3 / 2, -3 / 2, 1 / 2] i := fun i ↦ by
    fin_cases i <;> simp [A, r₆, NumberTheory.lagrangePartialFractionCoeff_def,
      fin4_erase_eq_filter, Finset.prod_filter, Fin.prod_univ_four] <;> norm_num
  let g : ℕ → ℂ := fun n ↦ if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
  have hord := (@hasOrderedHarmonicSum_doublePeriodEven_sub 3 (by norm_num) g
    (fun n ↦ by simp [g, Nat.add_mod_right])
    (by rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; norm_num [g])).const_mul (1 / 2 : ℂ)
  rw [mul_zero] at hord
  change NumberTheory.periodicHarmonicSum
    (NumberTheory.tijdemanPeriodicFun 6 (fun i : Fin 4 ↦ (r₆ i : ℤ)) A) = 0
  refine (hord.congr fun n _ ↦ ?_).periodicHarmonicSum_eq
  rw [NumberTheory.tijdemanPeriodicFun_def, Fin.sum_univ_four, hA 0, hA 1, hA 2, hA 3]
  dsimp only [g, r₆]
  have hlt : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  rw [show (n : ℤ) % ((6 : ℕ) : ℤ) = ((n % 6 : ℕ) : ℤ) by exact_mod_cast Int.natCast_emod n 6,
    show n % 2 = (n % 6) % 2 by omega, show n % 3 = (n % 6) % 3 by omega,
    show (n / 2) % 3 = ((n % 6) / 2) % 3 by omega]
  interval_cases h : n % 6 <;> norm_num

private lemma exists_perm_of_range_eq_of_injective {α : Type*} {n : ℕ} {f g : Fin n → α}
    (hg : Function.Injective g) (hfg : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm (Fin n), f = g ∘ σ := by
  let σ₀ : Fin n → Fin n := fun i ↦
    Classical.choose (Set.mem_range.mp (hfg ▸ Set.mem_range_self i))
  have hσ₀ : ∀ i : Fin n, g (σ₀ i) = f i := fun i ↦
    Classical.choose_spec (Set.mem_range.mp (hfg ▸ Set.mem_range_self i))
  exact ⟨Equiv.ofBijective σ₀ ((Fintype.bijective_iff_surjective_and_card σ₀).mpr ⟨fun j ↦
    let ⟨i, hi⟩ := Set.mem_range.mp (hfg.symm ▸ Set.mem_range_self j)
    ⟨i, hg ((hσ₀ i).trans hi)⟩, rfl⟩), funext fun i ↦ (hσ₀ i).symm⟩

/-- Every permutation and nonzero scalar multiple of the canonical `q = 4` series vanishes. -/
theorem deg4Series_eq_zero_of_isDeg4Exceptional_q4 {α β γ : ℂ} {s : Fin 4 → ℕ}
    (hs : Set.range s = {1, 2, 3, 4})
    (hnum : ∃ c : ℂ, c ≠ 0 ∧ deg4NumPoly α β γ = Polynomial.C c * deg4NumPoly 16 12 (-1)) :
    deg4Series α β γ 4 s = 0 := by
  rcases hnum with ⟨c, _, hc⟩
  rw [deg4NumPoly_C_mul, deg4NumPoly_eq_iff] at hc; rcases hc with ⟨rfl, rfl, rfl⟩
  obtain ⟨σ, rfl⟩ :=
    exists_perm_of_range_eq_of_injective fin4_vec1234_inj (hs.trans fin4_vec1234_range.symm)
  rw [← deg4Series_C_mul, deg4Series_perm, canonicalDeg4Q4Series_eq_zero, mul_zero]

/-- Every permutation and nonzero scalar multiple of the canonical `q = 6` series vanishes. -/
theorem deg4Series_eq_zero_of_isDeg4Exceptional_q6 {α β γ : ℂ} {s : Fin 4 → ℕ}
    (hs : Set.range s = {1, 2, 4, 5})
    (hnum : ∃ c : ℂ, c ≠ 0 ∧ deg4NumPoly α β γ = Polynomial.C c * deg4NumPoly 36 36 (-1)) :
    deg4Series α β γ 6 s = 0 := by
  rcases hnum with ⟨c, _, hc⟩
  rw [deg4NumPoly_C_mul, deg4NumPoly_eq_iff] at hc; rcases hc with ⟨rfl, rfl, rfl⟩
  obtain ⟨σ, rfl⟩ :=
    exists_perm_of_range_eq_of_injective fin4_vec1245_inj (hs.trans fin4_vec1245_range.symm)
  rw [← deg4Series_C_mul, deg4Series_perm, canonicalDeg4Q6Series_eq_zero, mul_zero]

/-- Any series satisfying `IsDeg4Exceptional α β γ q s` evaluates to `0`. -/
theorem deg4Series_eq_zero_of_isDeg4Exceptional {α β γ : ℂ} {q : ℕ} {s : Fin 4 → ℕ}
    (hex : IsDeg4Exceptional α β γ q s) : deg4Series α β γ q s = 0 := by
  rcases (isDeg4Exceptional_iff α β γ q s).mp hex with ⟨rfl, hs, hnum⟩ | ⟨rfl, hs, hnum⟩
  · exact deg4Series_eq_zero_of_isDeg4Exceptional_q4 hs hnum
  · exact deg4Series_eq_zero_of_isDeg4Exceptional_q6 hs hnum

end Papers.arxiv_0909_2387
