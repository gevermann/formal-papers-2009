module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh, "Two Fixed-Point Theorems For Special
Mappings", arXiv:0903.1504, https://arxiv.org/abs/0903.1504. Original paper copyright (c) 2009
the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_0903_1504.ErrataWitnesses

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_0903_1504.MainTheorems

/-!
# Examples and Sharpness Counterexamples for $T$-Contractions

Formalization of all examples and hypothesis-sharpness notes from Sections 2 and 3 of
A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh, *Two Fixed-Point Theorems For Special
Mappings* (`arXiv:0903.1504`, 2009), working on the exact subtype metric spaces of $\mathbb{R}$.

## Main declarations

- **Non-contraction $T$-contraction on $[1, \infty)$**: `invAddOneIciOne`,
  `coe_invAddOneIciOne`, `mulTwoIciOne`, `coe_mulTwoIciOne`, `not_contraction_mulTwoIciOne`,
  `not_isTContraction_id_mulTwoIciOne`, `isTContractionWith_half_invAddOne_mulTwo`,
  `isTContraction_invAddOne_mulTwo`.
- **Non-contractive $T$-contractive map on $[0, 1]$**: `sqDivSqrtTwoIcc`,
  `coe_sqDivSqrtTwoIcc`, `sqIcc`, `coe_sqIcc`, `not_contractive_sqDivSqrtTwoIcc`,
  `injective_sqIcc`, `continuous_sqIcc`, `isTContractive_sqIcc_sqDivSqrtTwoIcc`,
  `sqDivSqrtTwoIcc_unique_fixedPt`, `sqDivSqrtTwoIcc_fixedPt_eq_zero`.
- **Non-contraction $T$-contraction on $[0, 1]$**: `halfSqrtOneSubSqIcc`,
  `coe_halfSqrtOneSubSqIcc`, `not_contraction_halfSqrtOneSubSqIcc`,
  `isTContractionWith_quarter_sqIcc_halfSqrtOneSubSqIcc`,
  `isTContraction_sqIcc_halfSqrtOneSubSqIcc`, `isTContractive_sqIcc_halfSqrtOneSubSqIcc`,
  `halfSqrtOneSubSqIcc_unique_fixedPt`, `halfSqrtOneSubSqIcc_fixedPt_eq`.
- **Logarithmic $T$-contraction for $x \mapsto 2\sqrt{x}$ on $[1, \infty)$**:
  `logAddOneIciOne`, `coe_logAddOneIciOne`, `injective_logAddOneIciOne`,
  `continuous_logAddOneIciOne`, `isSequentiallyConvergent_logAddOneIciOne`,
  `isSubsequentiallyConvergent_logAddOneIciOne`, `continuous_twoSqrtIciOne`,
  `isTContractionWith_half_logAddOne_twoSqrt`, `isTContraction_logAddOne_twoSqrt`,
  `twoSqrtIciOne_unique_fixedPt`, `twoSqrtIciOne_fixedPt_eq_four`.
- **Sharpness of injectivity of $T$ on $\{0, 1 / 2, 1\}$**: `threePtMapT`,
  `coe_threePtMapT`, `threePtMapS₁`, `coe_threePtMapS₁`, `threePtMapS₂`,
  `coe_threePtMapS₂`, `isSubsequentiallyConvergent_threePtMapT`,
  `not_injective_threePtMapT`, `isTContractionWith_half_threePtMapT_S₁`,
  `continuous_threePtMapS₁`, `isFixedPt_threePtMapS₁_zero`, `isFixedPt_threePtMapS₁_one`,
  `threePtMapS₁_two_distinct_fixedPts`, `isTContractionWith_half_threePtMapT_S₂`,
  `continuous_threePtMapS₂`, `not_exists_fixedPt_threePtMapS₂`.
- **Sharpness of subsequential convergence of $T$ on $[0, \infty)$**: `twoAddOneIciZero`,
  `coe_twoAddOneIciZero`, `expNegIciZero`, `coe_expNegIciZero`, `injective_expNegIciZero`,
  `continuous_expNegIciZero`, `continuous_twoAddOneIciZero`,
  `isTContractionWith_expNeg_twoAddOne`, `not_isSubsequentiallyConvergent_expNegIciZero`,
  `not_exists_fixedPt_twoAddOneIciZero`.

## Source correspondence

- Source file: `main.tex` (`arXiv:0903.1504`, Sections 2–3,
  lines 170–178 and 354–453).
- Example 2.2 (lines 170–178): `invAddOneIciOne`, `mulTwoIciOne`, `not_contraction_mulTwoIciOne`,
  `not_isTContraction_id_mulTwoIciOne`, `isTContractionWith_half_invAddOne_mulTwo`,
  `isTContraction_invAddOne_mulTwo`.
- Example 3.1 (lines 360–368): `sqDivSqrtTwoIcc`, `sqIcc`, `not_contractive_sqDivSqrtTwoIcc`,
  `injective_sqIcc`, `continuous_sqIcc`, `isTContractive_sqIcc_sqDivSqrtTwoIcc`,
  `sqDivSqrtTwoIcc_unique_fixedPt`, `sqDivSqrtTwoIcc_fixedPt_eq_zero`.
- Example 3.2 (lines 370–377): `halfSqrtOneSubSqIcc`, `not_contraction_halfSqrtOneSubSqIcc`,
  `isTContractionWith_quarter_sqIcc_halfSqrtOneSubSqIcc`,
  `isTContraction_sqIcc_halfSqrtOneSubSqIcc`, `isTContractive_sqIcc_halfSqrtOneSubSqIcc`,
  `halfSqrtOneSubSqIcc_unique_fixedPt`, `halfSqrtOneSubSqIcc_fixedPt_eq`.
- Example 3.3 (lines 379–391): `twoSqrtIciOne` (imported from
  `Papers.arxiv_0903_1504.ErrataWitnesses`), `logAddOneIciOne`, `injective_logAddOneIciOne`,
  `continuous_logAddOneIciOne`, `isSequentiallyConvergent_logAddOneIciOne`,
  `isSubsequentiallyConvergent_logAddOneIciOne`, `continuous_twoSqrtIciOne`,
  `isTContractionWith_half_logAddOne_twoSqrt`, `isTContraction_logAddOne_twoSqrt`,
  `twoSqrtIciOne_unique_fixedPt`, `twoSqrtIciOne_fixedPt_eq_four`.
- Note 2 (lines 401–434): `threePtMapT`, `threePtMapS₁`, `threePtMapS₂`,
  `isSubsequentiallyConvergent_threePtMapT`, `not_injective_threePtMapT`,
  `isTContractionWith_half_threePtMapT_S₁`, `continuous_threePtMapS₁`,
  `isFixedPt_threePtMapS₁_zero`, `isFixedPt_threePtMapS₁_one`,
  `threePtMapS₁_two_distinct_fixedPts`, `isTContractionWith_half_threePtMapT_S₂`,
  `continuous_threePtMapS₂`, `not_exists_fixedPt_threePtMapS₂`.
- Example 3.4 (lines 440–453): `twoAddOneIciZero`, `expNegIciZero`, `injective_expNegIciZero`,
  `continuous_expNegIciZero`, `continuous_twoAddOneIciZero`,
  `isTContractionWith_expNeg_twoAddOne`, `not_isSubsequentiallyConvergent_expNegIciZero`,
  `not_exists_fixedPt_twoAddOneIciZero`.

## Formalization notes

- Example 3.3 (`main.tex`, lines 383–384): the text asserts that no
  iterate of `twoSqrtIciOne` ($x \mapsto 2\sqrt{x}$ on $[1, \infty)$) is a contraction. In fact,
  `twoSqrtIciOne` fails to be a contraction for $n = 0$ and $n = 1$, whereas every iterate
  $n \ge 2$ is a contraction with constant $\sqrt{2} / 2$ (formalized in
  `Papers.arxiv_0903_1504.ErrataWitnesses`). Additionally, Example 3.2 cites "Theorem 2.8" and
  Example 3.3 cites "Theorem 2.5" where the fixed-point theorems are Theorems 2.9 and 2.6.
-/

public section

namespace Papers.arxiv_0903_1504

open Filter Function
open scoped Topology

section Example22

/-- Auxiliary map $x \mapsto 1 / x + 1$ on $[1, \infty) \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def invAddOneIciOne (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨1 / x.1 + 1, Set.mem_Ici.mpr (by
    have hx : 1 ≤ x.1 := x.2
    have hpos : 0 < 1 / x.1 := by positivity
    linarith)⟩

/-- Underlying real value of `invAddOneIciOne x`. -/
@[simp, grind =]
lemma coe_invAddOneIciOne (x : Set.Ici (1 : ℝ)) : (invAddOneIciOne x : ℝ) = 1 / x.1 + 1 :=
  rfl

/-- Doubling self-map $x \mapsto 2x$ on $[1, \infty) \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def mulTwoIciOne (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨2 * x.1, Set.mem_Ici.mpr (by have hx : 1 ≤ x.1 := x.2; linarith)⟩

/-- Underlying real value of `mulTwoIciOne x`. -/
@[simp, grind =]
lemma coe_mulTwoIciOne (x : Set.Ici (1 : ℝ)) : (mulTwoIciOne x : ℝ) = 2 * x.1 :=
  rfl

/-- `mulTwoIciOne` fails to be a contraction on $[1, \infty)$ for every constant $k < 1$. -/
theorem not_contraction_mulTwoIciOne :
    ∀ k : ℝ, k < 1 →
      ¬ ∀ x y : Set.Ici (1 : ℝ), dist (mulTwoIciOne x) (mulTwoIciOne y) ≤ k * dist x y := by
  intro k hk h
  let x : Set.Ici (1 : ℝ) := ⟨2, by norm_num⟩
  let y : Set.Ici (1 : ℝ) := ⟨1, by norm_num⟩
  have hxy := h x y
  simp only [Subtype.dist_eq, coe_mulTwoIciOne, Real.dist_eq] at hxy
  have hx : (x : ℝ) = 2 := rfl
  have hy : (y : ℝ) = 1 := rfl
  rw [hx, hy] at hxy
  norm_num at hxy
  linarith

/-- `mulTwoIciOne` is not an $\mathrm{id}$-contraction on $[1, \infty)$. -/
theorem not_isTContraction_id_mulTwoIciOne : ¬ IsTContraction id mulTwoIciOne := by
  rintro ⟨k, _, hk1, h⟩
  exact not_contraction_mulTwoIciOne k hk1 (by simpa using h)

/-- `mulTwoIciOne` is an `invAddOneIciOne`-contraction with constant $1 / 2$ on $[1, \infty)$. -/
theorem isTContractionWith_half_invAddOne_mulTwo :
    IsTContractionWith (1 / 2) invAddOneIciOne mulTwoIciOne := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, coe_invAddOneIciOne, coe_mulTwoIciOne, Real.dist_eq]
  rw [show (1 / (2 * x.1) + 1) - (1 / (2 * y.1) + 1) =
    (1 / 2 : ℝ) * ((1 / x.1 + 1) - (1 / y.1 + 1)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `mulTwoIciOne` is an `invAddOneIciOne`-contraction on $[1, \infty)$. -/
theorem isTContraction_invAddOne_mulTwo : IsTContraction invAddOneIciOne mulTwoIciOne :=
  isTContractionWith_half_invAddOne_mulTwo.isTContraction

end Example22

section Example31

/-- Self-map $x \mapsto x^2 / \sqrt{2}$ on $[0, 1] \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def sqDivSqrtTwoIcc (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 ^ 2 / Real.sqrt 2, Set.mem_Icc.mpr ⟨by positivity, by
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx1 : x.1 ≤ 1 := x.2.2
    have hx2 : x.1 ^ 2 ≤ 1 := by nlinarith
    have hs : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_one_of_le₀ (hx2.trans hs) (Real.sqrt_nonneg 2)⟩⟩

/-- Underlying real value of `sqDivSqrtTwoIcc x`. -/
@[simp, grind =]
lemma coe_sqDivSqrtTwoIcc (x : Set.Icc (0 : ℝ) 1) :
    (sqDivSqrtTwoIcc x : ℝ) = x.1 ^ 2 / Real.sqrt 2 :=
  rfl

/-- Squaring self-map $x \mapsto x^2$ on $[0, 1] \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def sqIcc (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 ^ 2, Set.mem_Icc.mpr ⟨by positivity, by nlinarith [x.2.1, x.2.2]⟩⟩

/-- Underlying real value of `sqIcc x`. -/
@[simp, grind =]
lemma coe_sqIcc (x : Set.Icc (0 : ℝ) 1) : (sqIcc x : ℝ) = x.1 ^ 2 :=
  rfl

/-- `sqDivSqrtTwoIcc` is not strictly contractive on $[0, 1]$, witnessed at $x = 1$ and
$y = 4 / 5$. -/
theorem not_contractive_sqDivSqrtTwoIcc :
    ¬ ∀ ⦃x y : Set.Icc (0 : ℝ) 1⦄, x ≠ y →
      dist (sqDivSqrtTwoIcc x) (sqDivSqrtTwoIcc y) < dist x y := by
  intro h
  let x : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let y : Set.Icc (0 : ℝ) 1 := ⟨4 / 5, by norm_num⟩
  have hne : x ≠ y := fun heq ↦ by norm_num [x, y, Subtype.ext_iff] at heq
  have hxy := h hne
  simp only [Subtype.dist_eq, coe_sqDivSqrtTwoIcc, Real.dist_eq] at hxy
  have hx : (x : ℝ) = 1 := rfl
  have hy : (y : ℝ) = 4 / 5 := rfl
  rw [hx, hy] at hxy
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5s : 5 * Real.sqrt 2 < 9 := by nlinarith
  have hleft :
      |(1 : ℝ) ^ 2 / Real.sqrt 2 - (4 / 5) ^ 2 / Real.sqrt 2| = 9 / (25 * Real.sqrt 2) := by
    rw [show (1 : ℝ) ^ 2 / Real.sqrt 2 - (4 / 5) ^ 2 / Real.sqrt 2 = 9 / (25 * Real.sqrt 2) by
      ring, abs_of_pos (by positivity)]
  have hright : |(1 : ℝ) - 4 / 5| = 1 / 5 := by norm_num
  rw [hleft, hright] at hxy
  have hgt : (1 / 5 : ℝ) < 9 / (25 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-- `sqIcc` is injective on $[0, 1]$. -/
theorem injective_sqIcc : Function.Injective sqIcc := by
  intro x y hxy
  have hval : x.1 ^ 2 = y.1 ^ 2 := by simpa [coe_sqIcc] using congrArg Subtype.val hxy
  exact Subtype.ext ((sq_eq_sq₀ x.2.1 y.2.1).mp hval)

/-- `sqIcc` is continuous on $[0, 1]$. -/
theorem continuous_sqIcc : Continuous sqIcc :=
  (continuous_subtype_val.pow 2).subtype_mk _

/-- `sqDivSqrtTwoIcc` is `sqIcc`-contractive on $[0, 1]$. -/
theorem isTContractive_sqIcc_sqDivSqrtTwoIcc : IsTContractive sqIcc sqDivSqrtTwoIcc := by
  intro x y hxy
  have hx0 : 0 ≤ x.1 := x.2.1
  have hy0 : 0 ≤ y.1 := y.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  have hy1 : y.1 ≤ 1 := y.2.2
  have hx2 : x.1 ^ 2 ≤ 1 := by nlinarith
  have hy2 : y.1 ^ 2 ≤ 1 := by nlinarith
  have hne : x.1 ^ 2 ≠ y.1 ^ 2 := fun heq ↦ hxy (Subtype.ext heq)
  have hsum_lt : x.1 ^ 2 + y.1 ^ 2 < 2 := by
    by_contra hge
    push Not at hge
    have hx_eq : x.1 ^ 2 = 1 := by linarith
    have hy_eq : y.1 ^ 2 = 1 := by linarith
    exact hne (hx_eq.trans hy_eq.symm)
  have hhalf_lt : (x.1 ^ 2 + y.1 ^ 2) / 2 < 1 := by linarith
  have hhalf_nonneg : 0 ≤ (x.1 ^ 2 + y.1 ^ 2) / 2 := by positivity
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff :
      (x.1 ^ 2 / Real.sqrt 2) ^ 2 - (y.1 ^ 2 / Real.sqrt 2) ^ 2 =
        ((x.1 ^ 2 + y.1 ^ 2) / 2) * (x.1 ^ 2 - y.1 ^ 2) := by
    rw [div_pow, div_pow, hsqrt2_sq]
    ring
  simp only [Subtype.dist_eq, coe_sqIcc, coe_sqDivSqrtTwoIcc, Real.dist_eq]
  rw [hdiff, abs_mul, abs_of_nonneg hhalf_nonneg]
  have habs_pos : 0 < |x.1 ^ 2 - y.1 ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact mul_lt_of_lt_one_left habs_pos hhalf_lt

/-- `sqDivSqrtTwoIcc` has a unique fixed point in $[0, 1]$ and all Picard iterates converge to it.
-/
theorem sqDivSqrtTwoIcc_unique_fixedPt :
    ∃ x : Set.Icc (0 : ℝ) 1, IsFixedPt sqDivSqrtTwoIcc x ∧
      (∀ y : Set.Icc (0 : ℝ) 1, IsFixedPt sqDivSqrtTwoIcc y → y = x) ∧
      ∀ x₀ : Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ sqDivSqrtTwoIcc^[n] x₀) atTop (𝓝 x) := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact tContractive_fixedPoint_theorem injective_sqIcc continuous_sqIcc
    isTContractive_sqIcc_sqDivSqrtTwoIcc

/-- The unique fixed point of `sqDivSqrtTwoIcc` in $[0, 1]$ is $0$. -/
theorem sqDivSqrtTwoIcc_fixedPt_eq_zero {x : Set.Icc (0 : ℝ) 1}
    (hx : IsFixedPt sqDivSqrtTwoIcc x) : x = ⟨0, by norm_num⟩ := by
  obtain ⟨_, _, huniq, _⟩ := sqDivSqrtTwoIcc_unique_fixedPt
  have h0 : IsFixedPt sqDivSqrtTwoIcc ⟨0, by norm_num⟩ := by
    simp [IsFixedPt, Subtype.ext_iff]
  exact (huniq x hx).trans (huniq ⟨0, by norm_num⟩ h0).symm

end Example31

section Example32

/-- Self-map $x \mapsto \frac{1}{2}\sqrt{1 - x^2}$ on $[0, 1] \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def halfSqrtOneSubSqIcc (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 / 2) * Real.sqrt (1 - x.1 ^ 2), Set.mem_Icc.mpr ⟨by positivity, by
    have hle1 : 1 - x.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.1]
    have hsqrt_le : Real.sqrt (1 - x.1 ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hle1
    linarith⟩⟩

/-- Underlying real value of `halfSqrtOneSubSqIcc x`. -/
@[simp, grind =]
lemma coe_halfSqrtOneSubSqIcc (x : Set.Icc (0 : ℝ) 1) :
    (halfSqrtOneSubSqIcc x : ℝ) = (1 / 2) * Real.sqrt (1 - x.1 ^ 2) :=
  rfl

/-- `halfSqrtOneSubSqIcc` is not a contraction on $[0, 1]$, witnessed at $x = 1$ and $y = 3 / 4$. -/
theorem not_contraction_halfSqrtOneSubSqIcc :
    ∀ k : ℝ, k < 1 →
      ¬ ∀ x y : Set.Icc (0 : ℝ) 1,
        dist (halfSqrtOneSubSqIcc x) (halfSqrtOneSubSqIcc y) ≤ k * dist x y := by
  intro k hk h
  let x : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let y : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num⟩
  have hxy := h x y
  simp only [Subtype.dist_eq, coe_halfSqrtOneSubSqIcc, Real.dist_eq] at hxy
  have hx : (x : ℝ) = 1 := rfl
  have hy : (y : ℝ) = 3 / 4 := rfl
  rw [hx, hy] at hxy
  have h1 : 1 - (1 : ℝ) ^ 2 = 0 := by norm_num
  have h2 : 1 - (3 / 4 : ℝ) ^ 2 = 7 / 16 := by norm_num
  rw [h1, h2, Real.sqrt_zero, mul_zero, zero_sub, abs_neg] at hxy
  have hs_pos : 0 ≤ Real.sqrt (7 / 16) := Real.sqrt_nonneg _
  rw [abs_of_nonneg (by positivity)] at hxy
  have hs_sq : Real.sqrt (7 / 16) ^ 2 = 7 / 16 := Real.sq_sqrt (by norm_num)
  have hs_gt : (1 / 2 : ℝ) < Real.sqrt (7 / 16) := by nlinarith
  have hdx : |(1 : ℝ) - 3 / 4| = 1 / 4 := by norm_num
  rw [hdx] at hxy
  linarith

/-- `halfSqrtOneSubSqIcc` is a `sqIcc`-contraction with constant $1 / 4$ on $[0, 1]$. -/
theorem isTContractionWith_quarter_sqIcc_halfSqrtOneSubSqIcc :
    IsTContractionWith (1 / 4) sqIcc halfSqrtOneSubSqIcc := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hx_nonneg : 0 ≤ 1 - x.1 ^ 2 := by nlinarith [x.2.1, x.2.2]
  have hy_nonneg : 0 ≤ 1 - y.1 ^ 2 := by nlinarith [y.2.1, y.2.2]
  have hsx : ((1 / 2 : ℝ) * Real.sqrt (1 - x.1 ^ 2)) ^ 2 = (1 / 4) * (1 - x.1 ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hx_nonneg]
    ring
  have hsy : ((1 / 2 : ℝ) * Real.sqrt (1 - y.1 ^ 2)) ^ 2 = (1 / 4) * (1 - y.1 ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hy_nonneg]
    ring
  simp only [Subtype.dist_eq, coe_sqIcc, coe_halfSqrtOneSubSqIcc, Real.dist_eq]
  rw [hsx, hsy, show (1 / 4 : ℝ) * (1 - x.1 ^ 2) - (1 / 4) * (1 - y.1 ^ 2) =
    -(1 / 4) * (x.1 ^ 2 - y.1 ^ 2) by ring, abs_mul,
    abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0)]
  norm_num

/-- `halfSqrtOneSubSqIcc` is a `sqIcc`-contraction on $[0, 1]$. -/
theorem isTContraction_sqIcc_halfSqrtOneSubSqIcc :
    IsTContraction sqIcc halfSqrtOneSubSqIcc :=
  isTContractionWith_quarter_sqIcc_halfSqrtOneSubSqIcc.isTContraction

/-- `halfSqrtOneSubSqIcc` is `sqIcc`-contractive on $[0, 1]$. -/
theorem isTContractive_sqIcc_halfSqrtOneSubSqIcc :
    IsTContractive sqIcc halfSqrtOneSubSqIcc :=
  isTContractionWith_quarter_sqIcc_halfSqrtOneSubSqIcc.isTContractive

/-- `halfSqrtOneSubSqIcc` has a unique fixed point in $[0, 1]$ and all Picard iterates converge to
it. -/
theorem halfSqrtOneSubSqIcc_unique_fixedPt :
    ∃ x : Set.Icc (0 : ℝ) 1, IsFixedPt halfSqrtOneSubSqIcc x ∧
      (∀ y : Set.Icc (0 : ℝ) 1, IsFixedPt halfSqrtOneSubSqIcc y → y = x) ∧
      ∀ x₀ : Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ halfSqrtOneSubSqIcc^[n] x₀) atTop (𝓝 x) := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact tContractive_fixedPoint_theorem injective_sqIcc continuous_sqIcc
    isTContractive_sqIcc_halfSqrtOneSubSqIcc

/-- The unique fixed point of `halfSqrtOneSubSqIcc` in $[0, 1]$ is $1 / \sqrt{5}$. -/
theorem halfSqrtOneSubSqIcc_fixedPt_eq {x : Set.Icc (0 : ℝ) 1}
    (hx : IsFixedPt halfSqrtOneSubSqIcc x) :
    x = ⟨1 / Real.sqrt 5, Set.mem_Icc.mpr ⟨by positivity, div_le_one_of_le₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      (Real.sqrt_nonneg 5)⟩⟩ := by
  obtain ⟨_, _, huniq, _⟩ := halfSqrtOneSubSqIcc_unique_fixedPt
  let p : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / Real.sqrt 5, Set.mem_Icc.mpr ⟨by positivity, div_le_one_of_le₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      (Real.sqrt_nonneg 5)⟩⟩
  have hp : IsFixedPt halfSqrtOneSubSqIcc p := by
    rw [IsFixedPt, Subtype.ext_iff, coe_halfSqrtOneSubSqIcc]
    have hpv : (p : ℝ) = 1 / Real.sqrt 5 := rfl
    rw [hpv, one_div_pow, Real.sq_sqrt (by norm_num)]
    have h45 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    rw [h45, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  exact (huniq x hx).trans (huniq p hp).symm

end Example32

section Example33

/-- Auxiliary map $x \mapsto \ln x + 1$ on $[1, \infty) \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def logAddOneIciOne (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨Real.log x.1 + 1, Set.mem_Ici.mpr (by linarith [Real.log_nonneg x.2])⟩

/-- Underlying real value of `logAddOneIciOne x`. -/
@[simp, grind =]
lemma coe_logAddOneIciOne (x : Set.Ici (1 : ℝ)) : (logAddOneIciOne x : ℝ) = Real.log x.1 + 1 :=
  rfl

/-- `logAddOneIciOne` is injective on $[1, \infty)$. -/
theorem injective_logAddOneIciOne : Function.Injective logAddOneIciOne := by
  intro x y hxy
  have hlog : Real.log x.1 = Real.log y.1 := by
    have hval := congrArg Subtype.val hxy
    simp only [coe_logAddOneIciOne] at hval
    linarith
  have hxpos : 0 < x.1 := lt_of_lt_of_le zero_lt_one x.2
  have hypos : 0 < y.1 := lt_of_lt_of_le zero_lt_one y.2
  exact Subtype.ext (Real.log_injOn_pos hxpos hypos hlog)

/-- `logAddOneIciOne` is continuous on $[1, \infty)$. -/
theorem continuous_logAddOneIciOne : Continuous logAddOneIciOne := by
  have hlog : Continuous (fun x : Set.Ici (1 : ℝ) ↦ Real.log x.1) :=
    Real.continuousOn_log.comp_continuous continuous_subtype_val
      (fun x ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one x.2))
  exact (hlog.add continuous_const).subtype_mk _

/-- `logAddOneIciOne` is sequentially convergent on $[1, \infty)$. -/
theorem isSequentiallyConvergent_logAddOneIciOne : IsSequentiallyConvergent logAddOneIciOne := by
  intro y ⟨z, hz⟩
  have hz_log : Tendsto (fun n ↦ Real.log (y n).1) atTop (𝓝 (z.1 - 1)) := by
    have h1 := (continuous_subtype_val.tendsto z).comp hz
    simpa only [Function.comp_def, coe_logAddOneIciOne, add_sub_cancel_right] using h1.sub_const 1
  have hy_exp : Tendsto (fun n ↦ (y n : ℝ)) atTop (𝓝 (Real.exp (z.1 - 1))) := by
    have h2 : Tendsto (fun n ↦ Real.exp (Real.log (y n).1)) atTop (𝓝 (Real.exp (z.1 - 1))) :=
      (Real.continuous_exp.tendsto _).comp hz_log
    have heq : (fun n ↦ Real.exp (Real.log (y n).1)) = fun n ↦ (y n : ℝ) := by
      ext n
      exact Real.exp_log (lt_of_lt_of_le zero_lt_one (y n).2)
    rwa [heq] at h2
  have hz1 : 1 ≤ z.1 := z.2
  have hw_mem : Real.exp (z.1 - 1) ∈ Set.Ici (1 : ℝ) :=
    Set.mem_Ici.mpr (Real.one_le_exp (by linarith))
  exact ⟨⟨Real.exp (z.1 - 1), hw_mem⟩, tendsto_subtype_rng.mpr hy_exp⟩

/-- `logAddOneIciOne` is subsequentially convergent on $[1, \infty)$. -/
theorem isSubsequentiallyConvergent_logAddOneIciOne :
    IsSubsequentiallyConvergent logAddOneIciOne :=
  isSequentiallyConvergent_logAddOneIciOne.isSubsequentiallyConvergent

/-- `twoSqrtIciOne` is continuous on $[1, \infty)$. -/
theorem continuous_twoSqrtIciOne : Continuous twoSqrtIciOne := by
  refine continuous_induced_rng.mpr ?_
  have heq : Subtype.val ∘ twoSqrtIciOne = fun x : Set.Ici (1 : ℝ) ↦ 2 * Real.sqrt x.1 := by
    ext x
    simp
  rw [heq]
  exact continuous_const.mul (Real.continuous_sqrt.comp continuous_subtype_val)

/-- `twoSqrtIciOne` is a `logAddOneIciOne`-contraction with constant $1 / 2$ on $[1, \infty)$. -/
theorem isTContractionWith_half_logAddOne_twoSqrt :
    IsTContractionWith (1 / 2) logAddOneIciOne twoSqrtIciOne := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hxpos : 0 < Real.sqrt x.1 := by
    have : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt x.2
    linarith
  have hypos : 0 < Real.sqrt y.1 := by
    have : 1 ≤ Real.sqrt y.1 := by simpa using Real.sqrt_le_sqrt y.2
    linarith
  have hx0 : 0 ≤ x.1 := le_trans (by norm_num) x.2
  have hy0 : 0 ≤ y.1 := le_trans (by norm_num) y.2
  simp only [Subtype.dist_eq, coe_logAddOneIciOne, coe_twoSqrtIciOne, Real.dist_eq]
  rw [Real.log_mul (by norm_num) hxpos.ne', Real.log_mul (by norm_num) hypos.ne',
    Real.log_sqrt hx0, Real.log_sqrt hy0]
  rw [show (Real.log 2 + Real.log x.1 / 2 + 1) - (Real.log 2 + Real.log y.1 / 2 + 1) =
    (1 / 2 : ℝ) * ((Real.log x.1 + 1) - (Real.log y.1 + 1)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `twoSqrtIciOne` is a `logAddOneIciOne`-contraction on $[1, \infty)$. -/
theorem isTContraction_logAddOne_twoSqrt : IsTContraction logAddOneIciOne twoSqrtIciOne :=
  isTContractionWith_half_logAddOne_twoSqrt.isTContraction

/-- `twoSqrtIciOne` has a unique fixed point in $[1, \infty)$ and all Picard iterates converge to
it. -/
theorem twoSqrtIciOne_unique_fixedPt :
    ∃ x : Set.Ici (1 : ℝ), IsFixedPt twoSqrtIciOne x ∧
      (∀ y : Set.Ici (1 : ℝ), IsFixedPt twoSqrtIciOne y → y = x) ∧
      ∀ x₀ : Set.Ici (1 : ℝ), Tendsto (fun n ↦ twoSqrtIciOne^[n] x₀) atTop (𝓝 x) := by
  have : CompleteSpace (Set.Ici (1 : ℝ)) := isClosed_Ici.completeSpace_coe
  have : Nonempty (Set.Ici (1 : ℝ)) := ⟨⟨1, by norm_num⟩⟩
  obtain ⟨x, hx, huniq, hconv⟩ := tContraction_fixedPoint_theorem
    injective_logAddOneIciOne continuous_logAddOneIciOne
    isSubsequentiallyConvergent_logAddOneIciOne
    isTContraction_logAddOne_twoSqrt continuous_twoSqrtIciOne
  exact ⟨x, hx, huniq, hconv isSequentiallyConvergent_logAddOneIciOne⟩

/-- The unique fixed point of `twoSqrtIciOne` in $[1, \infty)$ is $4$. -/
theorem twoSqrtIciOne_fixedPt_eq_four {x : Set.Ici (1 : ℝ)}
    (hx : IsFixedPt twoSqrtIciOne x) : x = ⟨4, by norm_num⟩ := by
  obtain ⟨_, _, huniq, _⟩ := twoSqrtIciOne_unique_fixedPt
  have h4 : IsFixedPt twoSqrtIciOne ⟨4, by norm_num⟩ := by
    rw [IsFixedPt, Subtype.ext_iff, coe_twoSqrtIciOne]
    change 2 * Real.sqrt 4 = 4
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact (huniq x hx).trans (huniq ⟨4, by norm_num⟩ h4).symm

end Example33

section Note2

/-- Auxiliary non-injective map on $\{0, 1 / 2, 1\}$ sending $0, 1 \mapsto 0$ and
$1 / 2 \mapsto 1 / 2$. -/
@[expose]
noncomputable def threePtMapT (x : ({0, (1 / 2 : ℝ), 1} : Set ℝ)) :
    ({0, (1 / 2 : ℝ), 1} : Set ℝ) :=
  if x.1 = 1 / 2 then ⟨1 / 2, by simp⟩ else ⟨0, by simp⟩

/-- Underlying real value of `threePtMapT x`. -/
@[simp, grind =]
lemma coe_threePtMapT (x : ({0, (1 / 2 : ℝ), 1} : Set ℝ)) :
    (threePtMapT x : ℝ) = if (x : ℝ) = 1 / 2 then 1 / 2 else 0 := by
  dsimp [threePtMapT]
  split_ifs <;> rfl

/-- First self-map on $\{0, 1 / 2, 1\}$ sending $0, 1 / 2 \mapsto 0$ and $1 \mapsto 1$. -/
@[expose]
noncomputable def threePtMapS₁ (x : ({0, (1 / 2 : ℝ), 1} : Set ℝ)) :
    ({0, (1 / 2 : ℝ), 1} : Set ℝ) :=
  if x.1 = 1 then ⟨1, by simp⟩ else ⟨0, by simp⟩

/-- Underlying real value of `threePtMapS₁ x`. -/
@[simp, grind =]
lemma coe_threePtMapS₁ (x : ({0, (1 / 2 : ℝ), 1} : Set ℝ)) :
    (threePtMapS₁ x : ℝ) = if (x : ℝ) = 1 then 1 else 0 := by
  dsimp [threePtMapS₁]
  split_ifs <;> rfl

/-- Second self-map on $\{0, 1 / 2, 1\}$ sending $0, 1 / 2 \mapsto 1$ and $1 \mapsto 0$. -/
@[expose]
noncomputable def threePtMapS₂ (x : ({0, (1 / 2 : ℝ), 1} : Set ℝ)) :
    ({0, (1 / 2 : ℝ), 1} : Set ℝ) :=
  if x.1 = 1 then ⟨0, by simp⟩ else ⟨1, by simp⟩

/-- Underlying real value of `threePtMapS₂ x`. -/
@[simp, grind =]
lemma coe_threePtMapS₂ (x : ({0, (1 / 2 : ℝ), 1} : Set ℝ)) :
    (threePtMapS₂ x : ℝ) = if (x : ℝ) = 1 then 0 else 1 := by
  dsimp [threePtMapS₂]
  split_ifs <;> rfl

private lemma compactSpace_threePt : CompactSpace ({0, (1 / 2 : ℝ), 1} : Set ℝ) := by
  have hfin : ({0, (1 / 2 : ℝ), 1} : Set ℝ).Finite :=
    ((Set.finite_singleton (1 : ℝ)).insert (1 / 2 : ℝ)).insert (0 : ℝ)
  exact isCompact_iff_compactSpace.mp hfin.isCompact

private lemma discreteTopology_threePt : DiscreteTopology ({0, (1 / 2 : ℝ), 1} : Set ℝ) := by
  have hfin : ({0, (1 / 2 : ℝ), 1} : Set ℝ).Finite :=
    ((Set.finite_singleton (1 : ℝ)).insert (1 / 2 : ℝ)).insert (0 : ℝ)
  have : Finite ({0, (1 / 2 : ℝ), 1} : Set ℝ) := hfin.to_subtype
  infer_instance

/-- `threePtMapT` is subsequentially convergent on $\{0, 1 / 2, 1\}$. -/
theorem isSubsequentiallyConvergent_threePtMapT : IsSubsequentiallyConvergent threePtMapT := by
  have : CompactSpace ({0, (1 / 2 : ℝ), 1} : Set ℝ) := compactSpace_threePt
  exact isSubsequentiallyConvergent_of_seqCompactSpace threePtMapT

/-- `threePtMapT` is not injective on $\{0, 1 / 2, 1\}$. -/
theorem not_injective_threePtMapT : ¬ Function.Injective threePtMapT := by
  intro hinj
  have h01 : threePtMapT ⟨0, by simp⟩ = threePtMapT ⟨1, by simp⟩ := by
    rw [Subtype.ext_iff, coe_threePtMapT, coe_threePtMapT]
    norm_num
  have heq := congrArg Subtype.val (hinj h01)
  norm_num at heq

/-- `threePtMapS₁` is a `threePtMapT`-contraction with constant $1 / 2$ on $\{0, 1 / 2, 1\}$. -/
theorem isTContractionWith_half_threePtMapT_S₁ :
    IsTContractionWith (1 / 2) threePtMapT threePtMapS₁ := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hzero : ∀ z : ({0, (1 / 2 : ℝ), 1} : Set ℝ),
      (threePtMapT (threePtMapS₁ z) : ℝ) = 0 := fun z ↦ by
    rw [coe_threePtMapT, coe_threePtMapS₁]
    split_ifs <;> norm_num at *
  simp only [Subtype.dist_eq, Real.dist_eq, hzero x, hzero y, sub_self, abs_zero]
  positivity

/-- `threePtMapS₁` is continuous on $\{0, 1 / 2, 1\}$. -/
theorem continuous_threePtMapS₁ : Continuous threePtMapS₁ := by
  have : DiscreteTopology ({0, (1 / 2 : ℝ), 1} : Set ℝ) := discreteTopology_threePt
  exact continuous_of_discreteTopology

/-- $0$ is a fixed point of `threePtMapS₁`. -/
theorem isFixedPt_threePtMapS₁_zero : IsFixedPt threePtMapS₁ ⟨0, by simp⟩ := by
  rw [IsFixedPt, Subtype.ext_iff, coe_threePtMapS₁]
  norm_num

/-- $1$ is a fixed point of `threePtMapS₁`. -/
theorem isFixedPt_threePtMapS₁_one : IsFixedPt threePtMapS₁ ⟨1, by simp⟩ := by
  rw [IsFixedPt, Subtype.ext_iff, coe_threePtMapS₁]
  norm_num

/-- `threePtMapS₁` admits two distinct fixed points in $\{0, 1 / 2, 1\}$. -/
theorem threePtMapS₁_two_distinct_fixedPts :
    ∃ x y : ({0, (1 / 2 : ℝ), 1} : Set ℝ),
      x ≠ y ∧ IsFixedPt threePtMapS₁ x ∧ IsFixedPt threePtMapS₁ y :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h,
    isFixedPt_threePtMapS₁_zero, isFixedPt_threePtMapS₁_one⟩

/-- `threePtMapS₂` is a `threePtMapT`-contraction with constant $1 / 2$ on $\{0, 1 / 2, 1\}$. -/
theorem isTContractionWith_half_threePtMapT_S₂ :
    IsTContractionWith (1 / 2) threePtMapT threePtMapS₂ := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hzero : ∀ z : ({0, (1 / 2 : ℝ), 1} : Set ℝ),
      (threePtMapT (threePtMapS₂ z) : ℝ) = 0 := fun z ↦ by
    rw [coe_threePtMapT, coe_threePtMapS₂]
    split_ifs <;> norm_num at *
  simp only [Subtype.dist_eq, Real.dist_eq, hzero x, hzero y, sub_self, abs_zero]
  positivity

/-- `threePtMapS₂` is continuous on $\{0, 1 / 2, 1\}$. -/
theorem continuous_threePtMapS₂ : Continuous threePtMapS₂ := by
  have : DiscreteTopology ({0, (1 / 2 : ℝ), 1} : Set ℝ) := discreteTopology_threePt
  exact continuous_of_discreteTopology

/-- `threePtMapS₂` has no fixed point in $\{0, 1 / 2, 1\}$. -/
theorem not_exists_fixedPt_threePtMapS₂ :
    ¬ ∃ x : ({0, (1 / 2 : ℝ), 1} : Set ℝ), IsFixedPt threePtMapS₂ x := by
  rintro ⟨x, hx⟩
  have hval := congrArg Subtype.val hx
  rw [coe_threePtMapS₂] at hval
  split_ifs at hval with h1
  · linarith
  · exact h1 hval.symm

end Note2

section Example34

/-- Self-map $x \mapsto 2x + 1$ on $[0, \infty) \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def twoAddOneIciZero (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨2 * x.1 + 1, Set.mem_Ici.mpr (by have hx : 0 ≤ x.1 := x.2; linarith)⟩

/-- Underlying real value of `twoAddOneIciZero x`. -/
@[simp, grind =]
lemma coe_twoAddOneIciZero (x : Set.Ici (0 : ℝ)) : (twoAddOneIciZero x : ℝ) = 2 * x.1 + 1 :=
  rfl

/-- Auxiliary map $x \mapsto \exp(-x)$ on $[0, \infty) \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def expNegIciZero (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨Real.exp (-x.1), Set.mem_Ici.mpr (Real.exp_nonneg _)⟩

/-- Underlying real value of `expNegIciZero x`. -/
@[simp, grind =]
lemma coe_expNegIciZero (x : Set.Ici (0 : ℝ)) : (expNegIciZero x : ℝ) = Real.exp (-x.1) :=
  rfl

/-- `expNegIciZero` is injective on $[0, \infty)$. -/
theorem injective_expNegIciZero : Function.Injective expNegIciZero := by
  intro x y hxy
  have hval : Real.exp (-x.1) = Real.exp (-y.1) := by
    simpa [coe_expNegIciZero] using congrArg Subtype.val hxy
  exact Subtype.ext (neg_inj.mp (Real.exp_injective hval))

/-- `expNegIciZero` is continuous on $[0, \infty)$. -/
theorem continuous_expNegIciZero : Continuous expNegIciZero :=
  (Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _

/-- `twoAddOneIciZero` is continuous on $[0, \infty)$. -/
theorem continuous_twoAddOneIciZero : Continuous twoAddOneIciZero :=
  ((continuous_const.mul continuous_subtype_val).add continuous_const).subtype_mk _

/-- `twoAddOneIciZero` is an `expNegIciZero`-contraction with constant $2 / e$ on $[0, \infty)$.
-/
theorem isTContractionWith_expNeg_twoAddOne :
    IsTContractionWith (2 / Real.exp 1) expNegIciZero twoAddOneIciZero := by
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine ⟨by positivity, (div_lt_one he1_pos).mpr h2_lt_e, fun x y ↦ ?_⟩
  have hx_exp : Real.exp (-(2 * x.1 + 1)) = (Real.exp 1)⁻¹ * (Real.exp (-x.1)) ^ 2 := by
    rw [show -(2 * x.1 + 1) = (-1 : ℝ) + (-x.1 + -x.1) by ring, Real.exp_add, Real.exp_add,
      Real.exp_neg, sq]
  have hy_exp : Real.exp (-(2 * y.1 + 1)) = (Real.exp 1)⁻¹ * (Real.exp (-y.1)) ^ 2 := by
    rw [show -(2 * y.1 + 1) = (-1 : ℝ) + (-y.1 + -y.1) by ring, Real.exp_add, Real.exp_add,
      Real.exp_neg, sq]
  have hx0 : 0 ≤ x.1 := x.2
  have hy0 : 0 ≤ y.1 := y.2
  have hx_le : Real.exp (-x.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hy_le : Real.exp (-y.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsum_nonneg : 0 ≤ (Real.exp 1)⁻¹ * (Real.exp (-x.1) + Real.exp (-y.1)) := by positivity
  have hsum_le : (Real.exp 1)⁻¹ * (Real.exp (-x.1) + Real.exp (-y.1)) ≤ 2 / Real.exp 1 := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  simp only [Subtype.dist_eq, coe_expNegIciZero, coe_twoAddOneIciZero, Real.dist_eq]
  rw [hx_exp, hy_exp, show (Real.exp 1)⁻¹ * (Real.exp (-x.1)) ^ 2 -
    (Real.exp 1)⁻¹ * (Real.exp (-y.1)) ^ 2 =
    ((Real.exp 1)⁻¹ * (Real.exp (-x.1) + Real.exp (-y.1))) *
      (Real.exp (-x.1) - Real.exp (-y.1)) by ring,
    abs_mul, abs_of_nonneg hsum_nonneg]
  exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)

/-- `expNegIciZero` is not subsequentially convergent on $[0, \infty)$, witnessed by
$y_n = n$. -/
theorem not_isSubsequentiallyConvergent_expNegIciZero :
    ¬ IsSubsequentiallyConvergent expNegIciZero := by
  intro h
  let y : ℕ → Set.Ici (0 : ℝ) := fun n ↦ ⟨(n : ℝ), Set.mem_Ici.mpr (Nat.cast_nonneg n)⟩
  have hlim_real : Tendsto (fun n : ℕ ↦ (expNegIciZero (y n) : ℝ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, coe_expNegIciZero, y] using
      Real.tendsto_exp_atBot.comp hneg
  have hlim : Tendsto (fun n ↦ expNegIciZero (y n)) atTop (𝓝 ⟨0, by norm_num⟩) :=
    tendsto_subtype_rng.mpr hlim_real
  obtain ⟨w, φ, hφ, hw⟩ := h y ⟨⟨0, by norm_num⟩, hlim⟩
  have hsub_nhds : Tendsto (fun k : ℕ ↦ (φ k : ℝ)) atTop (𝓝 w.1) := by
    simpa only [Function.comp_def, y] using (continuous_subtype_val.tendsto w).comp hw
  have hsub_top : Tendsto (fun k : ℕ ↦ (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨N₁, hN₁⟩ := (hsub_nhds.eventually (Iio_mem_nhds (lt_add_one w.1))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (hsub_top.eventually_ge_atTop (w.1 + 1)).exists_forall_of_atTop
  have hlt := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  have hge := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  linarith

/-- `twoAddOneIciZero` has no fixed point in $[0, \infty)$. -/
theorem not_exists_fixedPt_twoAddOneIciZero :
    ∀ x : Set.Ici (0 : ℝ), ¬ IsFixedPt twoAddOneIciZero x := by
  intro x hx
  have hx0 : 0 ≤ x.1 := x.2
  have hval := congrArg Subtype.val hx
  rw [coe_twoAddOneIciZero] at hval
  linarith

end Example34

end Papers.arxiv_0903_1504
