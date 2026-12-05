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

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Low-Degree Polynomial PRGs

This module introduces the core definitions from Shachar Lovett,
"Unconditional Pseudorandom Generators for Low-Degree Polynomials"
(Theory of Computing, 2009, `doi:10.4086/toc.2009.v005a003`), together with
finite complex expectations and convolution of distributions on `Fin n → F`.

## Main definitions

* `Papers.«toc-v005a003».pmfExpect`: complex-valued expectation of a function under a finite `PMF`.
* `Papers.«toc-v005a003».prodDist`, `Papers.«toc-v005a003».addDist`: independent product and sum
  of probability distributions.
* `Papers.«toc-v005a003».sumCopiesGen`: sum of `k` independent copies of a bit-string generator.
* `Papers.«toc-v005a003».IsPseudorandomAgainst`, `Papers.«toc-v005a003».IsPseudorandomDeg`,
  `Papers.«toc-v005a003».IsPRGDeg`: Definitions 2.1–2.3 of pseudorandomness against polynomials.
* `Papers.«toc-v005a003».fourierCoeff`, `Papers.«toc-v005a003».polyFourierCoeff`,
  `Papers.«toc-v005a003».hermitianInner`: Definition 2.7 (Fourier coefficients over `Fⁿ`).
* `Papers.«toc-v005a003».linearPoly`, `Papers.«toc-v005a003».IsSmallBiasDist`,
  `Papers.«toc-v005a003».IsSmallBiasGen`: Definition 2.9 (small-bias distributions and generators).
* `Papers.«toc-v005a003».shiftPoly`, `Papers.«toc-v005a003».derivationPoly`,
  `Papers.«toc-v005a003».derivationFun`: Definition 4.1 (the derivation polynomial `Δp`).
-/

public section

namespace Papers.toc_v005a003

open Finset Cslib.Probability.PMF
open scoped BigOperators

section Expectation

variable {α β γ : Type*}

/-- Complex-valued expectation of `f : α → ℂ` under a `PMF` on a finite type `α`. -/
noncomputable def pmfExpect [Fintype α] (D : PMF α) (f : α → ℂ) : ℂ :=
  ∑ a : α, ((D a).toReal : ℂ) * f a

/-- Expansion of `pmfExpect` as a finite weighted sum. -/
theorem pmfExpect_eq_sum [Fintype α] (D : PMF α) (f : α → ℂ) :
    pmfExpect D f = ∑ a : α, ((D a).toReal : ℂ) * f a := by
  rw [pmfExpect]

/-- Congruence for `pmfExpect`. -/
theorem pmfExpect_congr [Fintype α] {D : PMF α} {f g : α → ℂ} (h : ∀ a, f a = g a) :
    pmfExpect D f = pmfExpect D g := by
  simp only [pmfExpect, h]

private theorem sum_pmf_toReal_eq_one [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  rw [← ENNReal.toReal_one, ← D.tsum_coe, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ D.apply_ne_top a]

/-- The expectation of a constant complex function equals that constant. -/
@[simp]
theorem pmfExpect_const [Fintype α] (D : PMF α) (c : ℂ) :
    pmfExpect D (fun _ ↦ c) = c := by
  rw [pmfExpect, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_pmf_toReal_eq_one,
    Complex.ofReal_one, one_mul]

/-- The expectation of the zero function is zero. -/
theorem pmfExpect_zero [Fintype α] (D : PMF α) :
    pmfExpect D (fun _ ↦ (0 : ℂ)) = 0 :=
  pmfExpect_const D 0

/-- Additivity of `pmfExpect`. -/
theorem pmfExpect_add [Fintype α] (D : PMF α) (f g : α → ℂ) :
    pmfExpect D (fun a ↦ f a + g a) = pmfExpect D f + pmfExpect D g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

/-- Linearity of `pmfExpect` with respect to subtraction. -/
theorem pmfExpect_sub [Fintype α] (D : PMF α) (f g : α → ℂ) :
    pmfExpect D (fun a ↦ f a - g a) = pmfExpect D f - pmfExpect D g := by
  simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]

/-- Negation pulls out of `pmfExpect`. -/
theorem pmfExpect_neg [Fintype α] (D : PMF α) (f : α → ℂ) :
    pmfExpect D (fun a ↦ -f a) = -pmfExpect D f := by
  simp only [pmfExpect, mul_neg, Finset.sum_neg_distrib]

/-- Left scalar multiplication pulls out of `pmfExpect`. -/
theorem pmfExpect_mul_left [Fintype α] (D : PMF α) (c : ℂ) (f : α → ℂ) :
    pmfExpect D (fun a ↦ c * f a) = c * pmfExpect D f := by
  simp only [pmfExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar multiplication pulls out of `pmfExpect`. -/
theorem pmfExpect_mul_right [Fintype α] (D : PMF α) (f : α → ℂ) (c : ℂ) :
    pmfExpect D (fun a ↦ f a * c) = pmfExpect D f * c := by
  simp only [pmfExpect, Finset.sum_mul, mul_assoc]

/-- Finite sums commute with `pmfExpect`. -/
theorem pmfExpect_sum [Fintype α] {ι : Type*} (D : PMF α) (s : Finset ι) (f : ι → α → ℂ) :
    pmfExpect D (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect D (f i) := by
  simp only [pmfExpect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Complex conjugation commutes with `pmfExpect`. -/
theorem pmfExpect_star [Fintype α] (D : PMF α) (f : α → ℂ) :
    pmfExpect D (fun a ↦ starRingEnd ℂ (f a)) = starRingEnd ℂ (pmfExpect D f) := by
  simp only [pmfExpect, map_sum, map_mul, Complex.conj_ofReal]

/-- Expectation under a point mass evaluates the function at that point. -/
@[simp]
theorem pmfExpect_pure [Fintype α] (a : α) (f : α → ℂ) :
    pmfExpect (PMF.pure a) f = f a := by
  classical
  simp only [pmfExpect, PMF.pure_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Expectation under a pushed-forward distribution `D.map g`. -/
theorem pmfExpect_map [Fintype α] [Fintype β] (D : PMF α) (g : α → β) (f : β → ℂ) :
    pmfExpect (D.map g) f = pmfExpect D (fun a ↦ f (g a)) := by
  classical
  simp only [pmfExpect]
  have hmap : ∀ b : β, ((D.map g b).toReal : ℂ) =
      ∑ a : α, if b = g a then ((D a).toReal : ℂ) else 0 := by
    intro b
    rw [map_apply_toReal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Expectation under a monadic bind `D.bind k`. -/
theorem pmfExpect_bind [Fintype α] [Fintype β] (D : PMF α) (k : α → PMF β) (f : β → ℂ) :
    pmfExpect (D.bind k) f = pmfExpect D (fun a ↦ pmfExpect (k a) f) := by
  simp only [pmfExpect]
  have hbind : ∀ b : β, ((D.bind k b).toReal : ℂ) =
      ∑ a : α, ((D a).toReal : ℂ) * ((k a b).toReal : ℂ) := by
    intro b
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (D.apply_ne_top a) ((k a).apply_ne_top b),
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [ENNReal.toReal_mul, Complex.ofReal_mul]
  simp_rw [hbind, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Expectation under the uniform distribution on a finite nonempty type. -/
theorem pmfExpect_uniformOfFintype [Fintype α] [Nonempty α] (f : α → ℂ) :
    pmfExpect (uniformOfFintype α) f =
      (((Fintype.card α : ℝ) : ℂ)⁻¹) * ∑ a : α, f a := by
  simp only [pmfExpect, uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum]

/-- Uniform expectation is invariant under reindexing by a bijection. -/
theorem pmfExpect_uniformOfFintype_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (f : β → ℂ) :
    pmfExpect (uniformOfFintype α) (fun a ↦ f (e a)) =
      pmfExpect (uniformOfFintype β) f := by
  rw [← pmfExpect_map, uniformOfFintype_map_equiv]

/-- Expectation of a real-valued function embedded in `ℂ`. -/
theorem pmfExpect_ofReal [Fintype α] (D : PMF α) (f : α → ℝ) :
    pmfExpect D (fun a ↦ (f a : ℂ)) = ((∑ a : α, (D a).toReal * f a : ℝ) : ℂ) := by
  simp only [pmfExpect, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Real part of `pmfExpect`. -/
theorem re_pmfExpect [Fintype α] (D : PMF α) (f : α → ℂ) :
    (pmfExpect D f).re = ∑ a : α, (D a).toReal * (f a).re := by
  simp only [pmfExpect, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Imaginary part of `pmfExpect`. -/
theorem im_pmfExpect [Fintype α] (D : PMF α) (f : α → ℂ) :
    (pmfExpect D f).im = ∑ a : α, (D a).toReal * (f a).im := by
  simp only [pmfExpect, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]

/-- Triangle inequality for `pmfExpect`. -/
theorem norm_pmfExpect_le [Fintype α] (D : PMF α) (f : α → ℂ) :
    ‖pmfExpect D f‖ ≤ ∑ a : α, (D a).toReal * ‖f a‖ := by
  rw [pmfExpect]
  calc ‖∑ a : α, ((D a).toReal : ℂ) * f a‖
      ≤ ∑ a : α, ‖((D a).toReal : ℂ) * f a‖ := norm_sum_le _ _
    _ = ∑ a : α, (D a).toReal * ‖f a‖ := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]

/-- Pointwise norm upper bound yields the same upper bound on `‖pmfExpect D f‖`. -/
theorem norm_pmfExpect_le_of_le [Fintype α] (D : PMF α) {f : α → ℂ} {B : ℝ}
    (h : ∀ a, ‖f a‖ ≤ B) : ‖pmfExpect D f‖ ≤ B := by
  calc ‖pmfExpect D f‖
      ≤ ∑ a : α, (D a).toReal * ‖f a‖ := norm_pmfExpect_le D f
    _ ≤ ∑ a : α, (D a).toReal * B :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- Strict pointwise real upper bound yields a strict expectation upper bound. -/
theorem sum_pmf_mul_lt_of_lt [Fintype α] (D : PMF α) {f : α → ℝ} {B : ℝ}
    (h : ∀ a, f a < B) : ∑ a : α, (D a).toReal * f a < B := by
  have hdiff : B - ∑ a : α, (D a).toReal * f a =
      ∑ a : α, (D a).toReal * (B - f a) := by
    have h1 : B = ∑ a : α, (D a).toReal * B := by
      rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hpos : 0 < ∑ a : α, (D a).toReal * (B - f a) := by
    have hex : ∃ a : α, 0 < (D a).toReal := by
      by_contra hall
      push Not at hall
      have hzero : ∑ a : α, (D a).toReal = 0 :=
        Finset.sum_eq_zero fun a _ ↦ le_antisymm (hall a) ENNReal.toReal_nonneg
      linarith [sum_pmf_toReal_eq_one D]
    obtain ⟨a₀, ha₀⟩ := hex
    exact Finset.sum_pos'
      (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (h a).le))
      ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (sub_pos.mpr (h a₀))⟩
  linarith

/-- Strict pointwise norm upper bound yields a strict bound on `‖pmfExpect D f‖`. -/
theorem norm_pmfExpect_lt_of_lt [Fintype α] (D : PMF α) {f : α → ℂ} {B : ℝ}
    (h : ∀ a, ‖f a‖ < B) : ‖pmfExpect D f‖ < B :=
  (norm_pmfExpect_le D f).trans_lt (sum_pmf_mul_lt_of_lt D h)

/-- Independent product of two probability mass functions. -/
noncomputable def prodDist (D₁ : PMF α) (D₂ : PMF β) : PMF (α × β) :=
  D₁.bind fun x ↦ D₂.map fun y ↦ (x, y)

/-- Expectation under an independent product distribution factors as an iterated expectation. -/
theorem pmfExpect_prodDist [Fintype α] [Fintype β] (D₁ : PMF α) (D₂ : PMF β)
    (f : α × β → ℂ) :
    pmfExpect (prodDist D₁ D₂) f = pmfExpect D₁ (fun x ↦ pmfExpect D₂ (fun y ↦ f (x, y))) := by
  rw [prodDist, pmfExpect_bind]
  exact pmfExpect_congr fun x ↦ pmfExpect_map D₂ (fun y ↦ (x, y)) f

/-- Independent product of two uniform distributions is uniform on the product type. -/
theorem prodDist_uniformOfFintype [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    prodDist (uniformOfFintype α) (uniformOfFintype β) =
      uniformOfFintype (α × β) :=
  uniformOfFintype_prod α β

/-- Pointwise real probability mass of an independent product distribution. -/
theorem prodDist_apply_toReal [Finite α] [Finite β] (D₁ : PMF α) (D₂ : PMF β)
    (x : α) (y : β) :
    (prodDist D₁ D₂ (x, y)).toReal = (D₁ x).toReal * (D₂ y).toReal := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [prodDist, PMF.bind_apply, tsum_fintype]
  have hsingle : ∑ a : α, D₁ a * (D₂.map fun b ↦ (a, b)) (x, y) = D₁ x * D₂ y := by
    rw [Finset.sum_eq_single x]
    · congr 1
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
      · simp
      · intro b _ hb
        have hne : (x, y) ≠ (x, b) := fun h ↦ hb (Prod.mk.inj h).2.symm
        simp [hne]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    · intro a _ ha
      have h0 : (D₂.map fun b ↦ (a, b)) (x, y) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : (x, y) ≠ (a, b) := fun h ↦ ha (Prod.mk.inj h).1.symm
        simp [hne]
      simp [h0]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  rw [hsingle, ENNReal.toReal_mul]

/-- Distribution of the sum `x + y` of independent samples `x ~ D₁` and `y ~ D₂`. -/
noncomputable def addDist [Add α] (D₁ D₂ : PMF α) : PMF α :=
  D₁.bind fun x ↦ D₂.map fun y ↦ x + y

/-- Expectation under the sum of two independent distributions. -/
theorem pmfExpect_addDist [Fintype α] [Add α] (D₁ D₂ : PMF α) (f : α → ℂ) :
    pmfExpect (addDist D₁ D₂) f = pmfExpect D₁ (fun x ↦ pmfExpect D₂ (fun y ↦ f (x + y))) := by
  rw [addDist, pmfExpect_bind]
  exact pmfExpect_congr fun x ↦ pmfExpect_map D₂ (fun y ↦ x + y) f

/-- Translating a uniform distribution on a finite additive group by an independent sample stays
uniform. -/
theorem addDist_uniformOfFintype_right {G : Type*} [AddGroup G] [Fintype G]
    (D : PMF G) :
    addDist D (uniformOfFintype G) = uniformOfFintype G := by
  have hshift : ∀ x : G, (uniformOfFintype G).map (fun y ↦ x + y) =
      uniformOfFintype G := fun x ↦
    uniformOfFintype_map_equiv (Equiv.addLeft x)
  simp only [addDist, hshift]
  ext z
  rw [PMF.bind_apply, tsum_fintype]
  simp only [← Finset.sum_mul]
  have hsum : ∑ x : G, D x = 1 := by
    simpa [tsum_fintype] using D.tsum_coe
  rw [hsum, one_mul]

/-- The sum of two independent uniform samples on a finite additive group is uniform. -/
theorem addDist_uniformOfFintype_self {G : Type*} [AddGroup G] [Fintype G] :
    addDist (uniformOfFintype G) (uniformOfFintype G) = uniformOfFintype G :=
  addDist_uniformOfFintype_right (uniformOfFintype G)

/-- Sum of `k` independent copies of a bit-string generator `G : (Fin r → Bool) → (Fin n → F)`,
consuming a seed of length `r * k`. -/
def sumCopiesGen {F : Type*} [AddCommMonoid F] {r n : ℕ}
    (G : (Fin r → Bool) → (Fin n → F)) (k : ℕ) : (Fin (r * k) → Bool) → (Fin n → F) :=
  fun s ↦ ∑ j : Fin k, G (fun i : Fin r ↦ s (finProdFinEquiv (i, j)))

/-- A single copy `sumCopiesGen G 1` has the same output distribution as `G`. -/
theorem map_sumCopiesGen_one {F : Type*} [AddCommMonoid F] {r n : ℕ}
    (G : (Fin r → Bool) → (Fin n → F)) :
    (uniformOfFintype (Fin (r * 1) → Bool)).map (sumCopiesGen G 1) =
      (uniformOfFintype (Fin r → Bool)).map G := by
  let eIdx : Fin r ≃ Fin (r * 1) :=
    (Equiv.prodPUnit (Fin r)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin r)) (finOneEquiv.symm)).trans finProdFinEquiv)
  let eSeed : (Fin (r * 1) → Bool) ≃ (Fin r → Bool) :=
    Equiv.arrowCongr eIdx.symm (Equiv.refl Bool)
  have hcomp : sumCopiesGen G 1 = G ∘ eSeed := by
    funext s
    simp only [sumCopiesGen, Function.comp_apply, eSeed, Fin.sum_univ_one]
    congr 1
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv eSeed]

/-- The output distribution of `sumCopiesGen G (a + b)` is the independent sum of
`sumCopiesGen G a` and `sumCopiesGen G b`. -/
theorem map_sumCopiesGen_add {F : Type*} [AddCommMonoid F] {r n : ℕ}
    (G : (Fin r → Bool) → (Fin n → F)) (a b : ℕ) :
    (uniformOfFintype (Fin (r * (a + b)) → Bool)).map (sumCopiesGen G (a + b)) =
      addDist
        ((uniformOfFintype (Fin (r * a) → Bool)).map (sumCopiesGen G a))
        ((uniformOfFintype (Fin (r * b) → Bool)).map (sumCopiesGen G b)) := by
  let eIdx : Fin (r * a) ⊕ Fin (r * b) ≃ Fin (r * (a + b)) :=
    (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
      ((Equiv.prodSumDistrib (Fin r) (Fin a) (Fin b)).symm.trans
        ((Equiv.prodCongr (Equiv.refl (Fin r)) finSumFinEquiv).trans finProdFinEquiv))
  let eSeed : (Fin (r * (a + b)) → Bool) ≃
      (Fin (r * a) → Bool) × (Fin (r * b) → Bool) :=
    (Equiv.arrowCongr eIdx.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (Fin (r * a)) (Fin (r * b)) Bool)
  have hcomp : sumCopiesGen G (a + b) =
      (fun p : (Fin (r * a) → Bool) × (Fin (r * b) → Bool) ↦
        sumCopiesGen G a p.1 + sumCopiesGen G b p.2) ∘ eSeed := by
    funext s
    simp only [sumCopiesGen, Function.comp_apply]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ congrArg G (funext fun i ↦ ?_)
      simp [eSeed, eIdx, Equiv.sumArrowEquivProdArrow]
    · refine Finset.sum_congr rfl fun j _ ↦ congrArg G (funext fun i ↦ ?_)
      simp [eSeed, eIdx, Equiv.sumArrowEquivProdArrow]
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv eSeed,
    ← prodDist_uniformOfFintype, prodDist, addDist, PMF.bind_map, PMF.map_bind]
  congr 1
  funext s₁
  rw [Function.comp_apply, PMF.map_comp, PMF.map_comp]
  rfl

end Expectation

section PolyDefs

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The homogeneous linear polynomial `∑ i, a i * X i` associated with `a ∈ Rⁿ`. -/
noncomputable def linearPoly (a : Fin n → R) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i

/-- Expansion of `linearPoly a` as a sum of linear terms. -/
theorem linearPoly_eq_sum (a : Fin n → R) :
    linearPoly a = ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i := by
  rw [linearPoly]

/-- Evaluating `linearPoly a` at `x` gives the dot product `⟨a, x⟩`. -/
@[simp]
theorem eval_linearPoly (a x : Fin n → R) :
    MvPolynomial.eval x (linearPoly a) = dotProduct a x := by
  simp [linearPoly, dotProduct, map_sum]

/-- Every homogeneous linear polynomial has total degree at most `1`. -/
theorem totalDegree_linearPoly_le (a : Fin n → R) :
    (linearPoly a).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  rcases subsingleton_or_nontrivial R with hsub | _
  · have h0 : (MvPolynomial.X i : MvPolynomial (Fin n) R) = 0 := Subsingleton.elim _ _
    simp [h0]
  · simp [MvPolynomial.totalDegree_X]

/-- The shifted polynomial `x ↦ p(x + a)` as an element of `MvPolynomial (Fin n) R`. -/
noncomputable def shiftPoly (p : MvPolynomial (Fin n) R) (a : Fin n → R) :
    MvPolynomial (Fin n) R :=
  MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) p

/-- Shifting a constant polynomial leaves it unchanged. -/
@[simp]
theorem shiftPoly_C (r : R) (a : Fin n → R) :
    shiftPoly (MvPolynomial.C r) a = MvPolynomial.C r := by
  rw [shiftPoly, MvPolynomial.bind₁_C_right]

/-- Shifting a single coordinate `X i` produces `X i + C (a i)`. -/
@[simp]
theorem shiftPoly_X (i : Fin n) (a : Fin n → R) :
    shiftPoly (MvPolynomial.X i) a = MvPolynomial.X i + MvPolynomial.C (a i) := by
  rw [shiftPoly, MvPolynomial.bind₁_X_right]

/-- `shiftPoly · a` preserves sums. -/
theorem shiftPoly_add (p q : MvPolynomial (Fin n) R) (a : Fin n → R) :
    shiftPoly (p + q) a = shiftPoly p a + shiftPoly q a := by
  rw [shiftPoly, map_add, shiftPoly, shiftPoly]

/-- `shiftPoly · a` preserves products. -/
theorem shiftPoly_mul (p q : MvPolynomial (Fin n) R) (a : Fin n → R) :
    shiftPoly (p * q) a = shiftPoly p a * shiftPoly q a := by
  rw [shiftPoly, map_mul, shiftPoly, shiftPoly]

/-- `shiftPoly · a` preserves powers. -/
theorem shiftPoly_pow (p : MvPolynomial (Fin n) R) (k : ℕ) (a : Fin n → R) :
    shiftPoly (p ^ k) a = (shiftPoly p a) ^ k := by
  rw [shiftPoly, map_pow, shiftPoly]

/-- `shiftPoly · a` preserves finite sums. -/
theorem shiftPoly_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (a : Fin n → R) :
    shiftPoly (∑ i ∈ s, f i) a = ∑ i ∈ s, shiftPoly (f i) a := by
  rw [shiftPoly, map_sum]
  rfl

/-- Evaluating `shiftPoly p a` at `x` equals `p(x + a)`. -/
@[simp]
theorem eval_shiftPoly (p : MvPolynomial (Fin n) R) (a x : Fin n → R) :
    MvPolynomial.eval x (shiftPoly p a) = MvPolynomial.eval (x + a) p := by
  rw [shiftPoly, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.eval]
  exact congrArg (fun g ↦ MvPolynomial.eval₂Hom (RingHom.id R) g p)
    (funext fun i ↦ by simp)

/-- **Definition 4.1** (Derivation polynomial): given `p ∈ R[x₁, ..., xₙ]`, the `4n`-variate
polynomial `Δp(x', x'', y', y'') = p(x' + y') - p(x'' + y') - p(x' + y'') + p(x'' + y'')`. -/
noncomputable def derivationPoly (p : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin 4 × Fin n) R :=
  MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (0, i) + MvPolynomial.X (2, i)) p -
    MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (1, i) + MvPolynomial.X (2, i)) p -
    MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (0, i) + MvPolynomial.X (3, i)) p +
    MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (1, i) + MvPolynomial.X (3, i)) p

/-- Expansion of `derivationPoly p` into its four `bind₁` summands. -/
theorem derivationPoly_eq (p : MvPolynomial (Fin n) R) :
    derivationPoly p =
      MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (0, i) + MvPolynomial.X (2, i)) p -
        MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (1, i) + MvPolynomial.X (2, i)) p -
        MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (0, i) + MvPolynomial.X (3, i)) p +
        MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (1, i) + MvPolynomial.X (3, i)) p := by
  rw [derivationPoly]

/-- Pointwise evaluation form of the derivation polynomial `Δp(x', x'', y', y'')`. -/
noncomputable def derivationFun (p : MvPolynomial (Fin n) R)
    (x' x'' y' y'' : Fin n → R) : R :=
  MvPolynomial.eval (x' + y') p - MvPolynomial.eval (x'' + y') p -
    MvPolynomial.eval (x' + y'') p + MvPolynomial.eval (x'' + y'') p

/-- Expansion of `derivationFun p`. -/
theorem derivationFun_eq (p : MvPolynomial (Fin n) R) (x' x'' y' y'' : Fin n → R) :
    derivationFun p x' x'' y' y'' =
      MvPolynomial.eval (x' + y') p - MvPolynomial.eval (x'' + y') p -
        MvPolynomial.eval (x' + y'') p + MvPolynomial.eval (x'' + y'') p := by
  rw [derivationFun]

/-- Evaluation of `derivationPoly p` on four blocks `(x', x'', y', y'')` equals
`derivationFun p x' x'' y' y''`. -/
theorem eval_derivationPoly (p : MvPolynomial (Fin n) R) (x' x'' y' y'' : Fin n → R) :
    MvPolynomial.eval
        (fun k : Fin 4 × Fin n ↦
          match k.1 with
          | ⟨0, _⟩ => x' k.2
          | ⟨1, _⟩ => x'' k.2
          | ⟨2, _⟩ => y' k.2
          | ⟨3, _⟩ => y'' k.2)
        (derivationPoly p) =
      derivationFun p x' x'' y' y'' := by
  let v : Fin 4 × Fin n → R := fun k ↦
    match k.1 with
    | ⟨0, _⟩ => x' k.2
    | ⟨1, _⟩ => x'' k.2
    | ⟨2, _⟩ => y' k.2
    | ⟨3, _⟩ => y'' k.2
  change MvPolynomial.eval v (derivationPoly p) = derivationFun p x' x'' y' y''
  have hterm : ∀ (a b : Fin 4) (u w : Fin n → R),
      (∀ i, v (a, i) = u i) → (∀ i, v (b, i) = w i) →
      MvPolynomial.eval v (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (a, i) +
        MvPolynomial.X (b, i)) p) = MvPolynomial.eval (u + w) p := by
    intro a b u w hu hw
    rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.eval]
    exact congrArg (fun g ↦ MvPolynomial.eval₂Hom (RingHom.id R) g p)
      (funext fun i ↦ by simp [hu i, hw i])
  rw [derivationPoly, derivationFun, map_add, map_sub, map_sub,
    hterm 0 2 x' y' (fun _ ↦ rfl) (fun _ ↦ rfl),
    hterm 1 2 x'' y' (fun _ ↦ rfl) (fun _ ↦ rfl),
    hterm 0 3 x' y'' (fun _ ↦ rfl) (fun _ ↦ rfl),
    hterm 1 3 x'' y'' (fun _ ↦ rfl) (fun _ ↦ rfl)]

end PolyDefs

section PaperDefs

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- **Definition 2.1**: A distribution `D` over `Fⁿ` is pseudorandom against a multivariate
polynomial `p` with error `ε` (with respect to an additive character `e : AddChar F ℂ`) if
`‖𝔼_{x ∈ D}[e(p(x))] - 𝔼_{x ∈ U}[e(p(x))]‖ < ε`. -/
def IsPseudorandomAgainst (e : AddChar F ℂ) (D : PMF (Fin n → F))
    (p : MvPolynomial (Fin n) F) (ε : ℝ) : Prop :=
  ‖pmfExpect D (fun x ↦ e (MvPolynomial.eval x p)) -
      pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ e (MvPolynomial.eval x p))‖ < ε

/-- Characterization of `IsPseudorandomAgainst`. -/
theorem isPseudorandomAgainst_iff (e : AddChar F ℂ) (D : PMF (Fin n → F))
    (p : MvPolynomial (Fin n) F) (ε : ℝ) :
    IsPseudorandomAgainst e D p ε ↔
      ‖pmfExpect D (fun x ↦ e (MvPolynomial.eval x p)) -
          pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ e (MvPolynomial.eval x p))‖ <
        ε := by
  rw [IsPseudorandomAgainst]

/-- Monotonicity of `IsPseudorandomAgainst` in the error parameter. -/
theorem IsPseudorandomAgainst.mono {e : AddChar F ℂ} {D : PMF (Fin n → F)}
    {p : MvPolynomial (Fin n) F} {ε₁ ε₂ : ℝ} (h : IsPseudorandomAgainst e D p ε₁)
    (hε : ε₁ ≤ ε₂) : IsPseudorandomAgainst e D p ε₂ :=
  lt_of_lt_of_le h hε

/-- **Definition 2.2**: A distribution `D` over `Fⁿ` is pseudorandom against degree-`d`
polynomials with error `ε` if it is pseudorandom against every `n`-variate polynomial over `F`
of total degree at most `d` with error `ε`. -/
def IsPseudorandomDeg (e : AddChar F ℂ) (D : PMF (Fin n → F)) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin n) F, p.totalDegree ≤ d → IsPseudorandomAgainst e D p ε

/-- Characterization of `IsPseudorandomDeg`. -/
theorem isPseudorandomDeg_iff (e : AddChar F ℂ) (D : PMF (Fin n → F)) (d : ℕ) (ε : ℝ) :
    IsPseudorandomDeg e D d ε ↔
      ∀ p : MvPolynomial (Fin n) F, p.totalDegree ≤ d → IsPseudorandomAgainst e D p ε := by
  rw [IsPseudorandomDeg]

/-- Monotonicity of `IsPseudorandomDeg` in the error parameter. -/
theorem IsPseudorandomDeg.mono {e : AddChar F ℂ} {D : PMF (Fin n → F)} {d : ℕ}
    {ε₁ ε₂ : ℝ} (h : IsPseudorandomDeg e D d ε₁) (hε : ε₁ ≤ ε₂) :
    IsPseudorandomDeg e D d ε₂ :=
  fun p hp ↦ (h p hp).mono hε

/-- Antitonicity of `IsPseudorandomDeg` in the degree bound. -/
theorem IsPseudorandomDeg.anti_deg {e : AddChar F ℂ} {D : PMF (Fin n → F)} {d₁ d₂ : ℕ}
    {ε : ℝ} (h : IsPseudorandomDeg e D d₂ ε) (hd : d₁ ≤ d₂) :
    IsPseudorandomDeg e D d₁ ε :=
  fun p hp ↦ h p (hp.trans hd)

/-- **Definition 2.3**: A function `G : {0, 1}ʳ → Fⁿ` is a pseudorandom generator (PRG) against
degree-`d` polynomials with error `ε` if its output distribution on a uniform `r`-bit seed is
pseudorandom against degree-`d` polynomials with error `ε`. -/
def IsPRGDeg (e : AddChar F ℂ) {r : ℕ} (G : (Fin r → Bool) → (Fin n → F))
    (d : ℕ) (ε : ℝ) : Prop :=
  IsPseudorandomDeg e ((uniformOfFintype (Fin r → Bool)).map G) d ε

/-- Characterization of `IsPRGDeg`. -/
theorem isPRGDeg_iff (e : AddChar F ℂ) {r : ℕ} (G : (Fin r → Bool) → (Fin n → F))
    (d : ℕ) (ε : ℝ) :
    IsPRGDeg e G d ε ↔ IsPseudorandomDeg e ((uniformOfFintype (Fin r → Bool)).map G) d ε := by
  rw [IsPRGDeg]

/-- **Definition 2.7** (Hermitian inner product): normalized inner product on functions
`Fⁿ → ℂ`, defined by `f · g = (1 / |Fⁿ|) ∑_{x ∈ Fⁿ} conj(f x) * g x`. -/
noncomputable def hermitianInner (f g : (Fin n → F) → ℂ) : ℂ :=
  pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ starRingEnd ℂ (f x) * g x)

/-- Expansion of `hermitianInner` as an expectation. -/
theorem hermitianInner_eq_pmfExpect (f g : (Fin n → F) → ℂ) :
    hermitianInner f g =
      pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ starRingEnd ℂ (f x) * g x) := by
  rw [hermitianInner]

/-- **Definition 2.7** (Fourier coefficient): for `f : Fⁿ → ℂ` and `α ∈ Fⁿ`,
`f̂_α = 𝔼_{x ∈ U}[f(x) e(-⟨α, x⟩)]`. -/
noncomputable def fourierCoeff (e : AddChar F ℂ) (f : (Fin n → F) → ℂ)
    (α : Fin n → F) : ℂ :=
  pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ f x * e (-(dotProduct α x)))

/-- Expansion of `fourierCoeff` as an expectation. -/
theorem fourierCoeff_eq_pmfExpect (e : AddChar F ℂ) (f : (Fin n → F) → ℂ)
    (α : Fin n → F) :
    fourierCoeff e f α =
      pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ f x * e (-(dotProduct α x))) := by
  rw [fourierCoeff]

/-- **Definition 2.7** (Polynomial Fourier coefficient): for a polynomial `p ∈ F[x₁, ..., xₙ]`,
`p̂_α` is the `α`-th Fourier coefficient of `x ↦ e(p(x))`, i.e.
`𝔼_{x ∈ U}[e(p(x) - ⟨α, x⟩)]`. -/
noncomputable def polyFourierCoeff (e : AddChar F ℂ) (p : MvPolynomial (Fin n) F)
    (α : Fin n → F) : ℂ :=
  fourierCoeff e (fun x ↦ e (MvPolynomial.eval x p)) α

/-- `polyFourierCoeff e p α` is the `α`-th Fourier coefficient of `x ↦ e(p(x))`. -/
theorem polyFourierCoeff_eq_fourierCoeff (e : AddChar F ℂ) (p : MvPolynomial (Fin n) F)
    (α : Fin n → F) :
    polyFourierCoeff e p α = fourierCoeff e (fun x ↦ e (MvPolynomial.eval x p)) α := by
  rw [polyFourierCoeff]

/-- `polyFourierCoeff e p α` equals `𝔼_{x ∈ U}[e(p(x) - ⟨α, x⟩)]`. -/
theorem polyFourierCoeff_eq_pmfExpect (e : AddChar F ℂ) (p : MvPolynomial (Fin n) F)
    (α : Fin n → F) :
    polyFourierCoeff e p α =
      pmfExpect (uniformOfFintype (Fin n → F))
        (fun x ↦ e (MvPolynomial.eval x p - dotProduct α x)) := by
  simp only [polyFourierCoeff, fourierCoeff]
  refine pmfExpect_congr fun x ↦ ?_
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]

/-- **Definition 2.9** (Small-bias distribution): a distribution `D` over `Fⁿ` has error `δ`
if it is pseudorandom against every homogeneous linear polynomial `a₁ x₁ + ... + aₙ xₙ`
with error `δ`. -/
def IsSmallBiasDist (e : AddChar F ℂ) (D : PMF (Fin n → F)) (δ : ℝ) : Prop :=
  ∀ a : Fin n → F, IsPseudorandomAgainst e D (linearPoly a) δ

/-- Characterization of `IsSmallBiasDist`. -/
theorem isSmallBiasDist_iff (e : AddChar F ℂ) (D : PMF (Fin n → F)) (δ : ℝ) :
    IsSmallBiasDist e D δ ↔ ∀ a : Fin n → F, IsPseudorandomAgainst e D (linearPoly a) δ := by
  rw [IsSmallBiasDist]

/-- **Definition 2.9** (Small-bias generator): a generator `G : {0, 1}ʳ → Fⁿ` is a small-bias
generator with error `δ` if its output distribution on a uniform `r`-bit seed is a small-bias
distribution with error `δ`. -/
def IsSmallBiasGen (e : AddChar F ℂ) {r : ℕ} (G : (Fin r → Bool) → (Fin n → F))
    (δ : ℝ) : Prop :=
  IsSmallBiasDist e ((uniformOfFintype (Fin r → Bool)).map G) δ

/-- Characterization of `IsSmallBiasGen`. -/
theorem isSmallBiasGen_iff (e : AddChar F ℂ) {r : ℕ} (G : (Fin r → Bool) → (Fin n → F))
    (δ : ℝ) :
    IsSmallBiasGen e G δ ↔ IsSmallBiasDist e ((uniformOfFintype (Fin r → Bool)).map G) δ := by
  rw [IsSmallBiasGen]

/-- Monotonicity of `IsSmallBiasDist` in the error bound. -/
theorem IsSmallBiasDist.mono {e : AddChar F ℂ} {D : PMF (Fin n → F)} {δ₁ δ₂ : ℝ}
    (h : IsSmallBiasDist e D δ₁) (hδ : δ₁ ≤ δ₂) : IsSmallBiasDist e D δ₂ :=
  fun a ↦ (h a).mono hδ

/-- Monotonicity of `IsSmallBiasGen` in the error bound. -/
theorem IsSmallBiasGen.mono {e : AddChar F ℂ} {r : ℕ} {G : (Fin r → Bool) → (Fin n → F)}
    {δ₁ δ₂ : ℝ} (h : IsSmallBiasGen e G δ₁) (hδ : δ₁ ≤ δ₂) : IsSmallBiasGen e G δ₂ := by
  rw [isSmallBiasGen_iff] at h ⊢
  exact h.mono hδ

end PaperDefs

end Papers.toc_v005a003
