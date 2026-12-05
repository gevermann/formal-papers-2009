module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh, "Two Fixed-Point Theorems For Special
Mappings", arXiv:0903.1504, https://arxiv.org/abs/0903.1504. Original paper copyright (c) 2009
the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.TContraction
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Topology.Sequences

/-!
# Counterexamples and Repairs for Statement Discrepancies in arXiv:0903.1504

Formalization of three statement discrepancies in Beiranvand--Moradi--Omid--Pazandeh
(*Two Fixed-Point Theorems For Special Mappings*, `main.tex`),
together with explicit counterexamples on the exact underlying metric spaces and sharp repaired
statements.

## Main declarations

- **Compact sequential convergence counterexample and repair**: `constZeroIcc`,
  `coe_constZeroIcc`, `constZeroIcc_compact_nontrivial_counterexample`,
  `continuous_constZeroIcc`, `not_isSequentiallyConvergent_constZeroIcc`,
  `isSequentiallyConvergent_of_compact_continuous_injective`.
- **$T$-contractive versus $T$-contraction on $[1, \infty)$**: `sqrtIciOne`,
  `coe_sqrtIciOne`, `isTContractionWith_half_id_sqrtIciOne`,
  `exists_strict_tContraction_id_sqrtIciOne`, `isTContraction_id_sqrtIciOne`,
  `isTContractive_id_sqrtIciOne`, `addInvIciOne`, `coe_addInvIciOne`,
  `isTContractive_id_addInvIciOne`, `not_isTContraction_id_addInvIciOne`.
- **Iterates of $x \mapsto 2\sqrt{x}$ on $[1, \infty)$**: `twoSqrtIciOne`,
  `coe_twoSqrtIciOne`, `not_contraction_twoSqrtIciOne`,
  `not_contraction_iterate_zero_twoSqrtIciOne`, `lipschitzWith_one_twoSqrtIciOne`,
  `isContraction_iterate_two_twoSqrtIciOne`, `isContraction_iterate_ge_two_twoSqrtIciOne`,
  `not_forall_not_contraction_iterate_twoSqrtIciOne`, `not_isTContraction_id_twoSqrtIciOne`,
  `isTContraction_id_iterate_ge_two_twoSqrtIciOne`.

## Source correspondence

- `main.tex`, lines 193--198 (compactness and sequential convergence):
  `constZeroIcc`, `continuous_constZeroIcc`, `not_isSequentiallyConvergent_constZeroIcc`,
  `constZeroIcc_compact_nontrivial_counterexample`,
  `isSequentiallyConvergent_of_compact_continuous_injective`.
- `main.tex`, lines 274--277 (claimed separating example after the
  definition of $T$-contractive mappings): `sqrtIciOne`,
  `isTContractionWith_half_id_sqrtIciOne`, `exists_strict_tContraction_id_sqrtIciOne`,
  `isTContraction_id_sqrtIciOne`, `isTContractive_id_sqrtIciOne`, `addInvIciOne`,
  `isTContractive_id_addInvIciOne`, `not_isTContraction_id_addInvIciOne`.
- `main.tex`, lines 379--391 (iterated square-root example):
  `twoSqrtIciOne`, `not_contraction_twoSqrtIciOne`,
  `not_contraction_iterate_zero_twoSqrtIciOne`, `lipschitzWith_one_twoSqrtIciOne`,
  `isContraction_iterate_two_twoSqrtIciOne`, `isContraction_iterate_ge_two_twoSqrtIciOne`,
  `not_forall_not_contraction_iterate_twoSqrtIciOne`, `not_isTContraction_id_twoSqrtIciOne`,
  `isTContraction_id_iterate_ge_two_twoSqrtIciOne`.

## Formalization notes

1. **Lines 193--198**: The text asserts that on any compact metric space, every continuous
   self-map is sequentially convergent. On $[0, 1]$, `constZeroIcc` is continuous yet fails to be
   sequentially convergent (`not_isSequentiallyConvergent_constZeroIcc`). Adding injectivity
   yields the true criterion `isSequentiallyConvergent_of_compact_continuous_injective`.
2. **Lines 274--277**: The text asserts that on $[1, \infty)$ with $T = \mathrm{id}$,
   $S(x) = \sqrt{x}$ is $T$-contractive but not a $T$-contraction. In fact,
   $|\sqrt{x} - \sqrt{y}| = |x - y| / (\sqrt{x} + \sqrt{y}) \le \frac{1}{2}|x - y|$ on
   $[1, \infty)$, so `sqrtIciOne` is an $\mathrm{id}$-contraction
   (`isTContractionWith_half_id_sqrtIciOne`). A valid separating map on $[1, \infty)$ with
   $T = \mathrm{id}$ is `addInvIciOne` ($x \mapsto x + 1 / x$).
3. **Lines 383--384**: For $S(x) = 2\sqrt{x}$ on $[1, \infty)$, the text asserts that no iterate
   $S^n$ ($n \in \mathbb{N}$) is a contraction. While $S^0 = \mathrm{id}$ and $S^1 = S$ are not
   contractions, $S^2(x) = 2\sqrt{2}\, x^{1/4}$ is a contraction with constant $\sqrt{2}/2 < 1$,
   and every iterate $S^n$ for $n \ge 2$ is a contraction with constant $\sqrt{2}/2$.
-/

public section

namespace Papers.arxiv_0903_1504

section CompactSequentialConvergence

open Filter
open scoped Topology

/-- Constant zero self-map $x \mapsto 0$ on $[0, 1] \subseteq \mathbb{R}$. -/
@[expose]
def constZeroIcc : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  fun _ ↦ ⟨0, by norm_num⟩

/-- Underlying real value of `constZeroIcc x`. -/
@[simp, grind =]
lemma coe_constZeroIcc (x : Set.Icc (0 : ℝ) 1) : (constZeroIcc x : ℝ) = 0 :=
  rfl

/-- `constZeroIcc` is continuous on $[0, 1]$. -/
theorem continuous_constZeroIcc : Continuous constZeroIcc :=
  continuous_const

/-- `constZeroIcc` is not sequentially convergent on $[0, 1]$, witnessed by the alternating
sequence $0, 1, 0, 1, \dots$. -/
theorem not_isSequentiallyConvergent_constZeroIcc :
    ¬ IsSequentiallyConvergent constZeroIcc := by
  intro h
  let a0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let a1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let y : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ if Even n then a0 else a1
  have hlim : Tendsto (fun n ↦ constZeroIcc (y n)) atTop (𝓝 a0) := by
    have hconst : (fun n ↦ constZeroIcc (y n)) = fun _ ↦ a0 := by
      ext n
      simp [a0]
    rw [hconst]
    exact tendsto_const_nhds
  obtain ⟨w, hw⟩ := h y ⟨a0, hlim⟩
  have h0 : Tendsto (fun k : ℕ ↦ y (2 * k)) atTop (𝓝 w) :=
    hw.comp (tendsto_atTop_mono (fun k : ℕ ↦ by dsimp; omega) tendsto_id)
  have h1 : Tendsto (fun k : ℕ ↦ y (2 * k + 1)) atTop (𝓝 w) :=
    hw.comp (tendsto_atTop_mono (fun k : ℕ ↦ by dsimp; omega) tendsto_id)
  have hy0 : (fun k : ℕ ↦ y (2 * k)) = fun _ ↦ a0 := by
    ext k
    simp [y]
  have hy1 : (fun k : ℕ ↦ y (2 * k + 1)) = fun _ ↦ a1 := by
    ext k
    simp [y]
  rw [hy0] at h0
  rw [hy1] at h1
  have ha01 : a0 = a1 :=
    (tendsto_nhds_unique tendsto_const_nhds h0).trans
      (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hval : (a0 : ℝ) = (a1 : ℝ) := congrArg Subtype.val ha01
  norm_num [a0, a1] at hval

/-- The interval $[0, 1] \subseteq \mathbb{R}$ is a nontrivial compact metric space admitting the
continuous non-sequentially-convergent map `constZeroIcc`. -/
theorem constZeroIcc_compact_nontrivial_counterexample :
    CompactSpace (Set.Icc (0 : ℝ) 1) ∧ Nontrivial (Set.Icc (0 : ℝ) 1) ∧
      Continuous constZeroIcc ∧ ¬ IsSequentiallyConvergent constZeroIcc := by
  have hcomp : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  exact ⟨hcomp, hnt, continuous_constZeroIcc, not_isSequentiallyConvergent_constZeroIcc⟩

/-- Sharp repair of the compact sequential convergence claim: every continuous injective self-map on
a compact metric space is sequentially convergent. -/
theorem isSequentiallyConvergent_of_compact_continuous_injective {X : Type*}
    [MetricSpace X] [CompactSpace X] {T : X → X} (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) : IsSequentiallyConvergent T :=
  isSequentiallyConvergent_of_continuous_injective hT_cont hT_inj

end CompactSequentialConvergence

section TContractiveVsTContraction

/-- Square-root self-map $x \mapsto \sqrt{x}$ on $[1, \infty) \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def sqrtIciOne (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨Real.sqrt x.1, Set.mem_Ici.mpr (by simpa using Real.sqrt_le_sqrt x.2)⟩

/-- Underlying real value of `sqrtIciOne x`. -/
@[simp, grind =]
lemma coe_sqrtIciOne (x : Set.Ici (1 : ℝ)) : (sqrtIciOne x : ℝ) = Real.sqrt x.1 :=
  rfl

/-- `sqrtIciOne` is an $\mathrm{id}$-contraction with constant $1 / 2$ on $[1, \infty)$. -/
theorem isTContractionWith_half_id_sqrtIciOne :
    IsTContractionWith (1 / 2) id sqrtIciOne := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hx0 : 0 ≤ x.1 := le_trans (by norm_num) x.2
  have hy0 : 0 ≤ y.1 := le_trans (by norm_num) y.2
  have hsx : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt x.2
  have hsy : 1 ≤ Real.sqrt y.1 := by simpa using Real.sqrt_le_sqrt y.2
  have hsum : 2 ≤ Real.sqrt x.1 + Real.sqrt y.1 := by linarith
  have hsum_pos : 0 < Real.sqrt x.1 + Real.sqrt y.1 := by linarith
  have hdiff :
      Real.sqrt x.1 - Real.sqrt y.1 = (x.1 - y.1) / (Real.sqrt x.1 + Real.sqrt y.1) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  simp only [id_eq, Subtype.dist_eq, coe_sqrtIciOne, Real.dist_eq]
  rw [hdiff, abs_div, abs_of_pos hsum_pos, div_eq_mul_one_div, mul_comm]
  have hinv : 1 / (Real.sqrt x.1 + Real.sqrt y.1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hsum
  exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)

/-- `sqrtIciOne` satisfies the strict-constant $\mathrm{id}$-contraction inequality with
$k = 1 / 2 \in (0, 1)$, refuting the claim that it is not an $\mathrm{id}$-contraction. -/
theorem exists_strict_tContraction_id_sqrtIciOne :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧
      ∀ x y : Set.Ici (1 : ℝ),
        dist (id (sqrtIciOne x)) (id (sqrtIciOne y)) ≤ k * dist (id x) (id y) :=
  ⟨1 / 2, by norm_num, by norm_num, isTContractionWith_half_id_sqrtIciOne.dist_le_mul⟩

/-- `sqrtIciOne` is an $\mathrm{id}$-contraction on $[1, \infty)$. -/
theorem isTContraction_id_sqrtIciOne : IsTContraction id sqrtIciOne :=
  isTContractionWith_half_id_sqrtIciOne.isTContraction

/-- `sqrtIciOne` is $\mathrm{id}$-contractive on $[1, \infty)$. -/
theorem isTContractive_id_sqrtIciOne : IsTContractive id sqrtIciOne :=
  isTContractionWith_half_id_sqrtIciOne.isTContractive

/-- Genuine separating map $x \mapsto x + 1 / x$ on $[1, \infty) \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def addInvIciOne (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨x.1 + 1 / x.1, Set.mem_Ici.mpr (by
    have hx : 1 ≤ x.1 := x.2
    have hpos : 0 < 1 / x.1 := by positivity
    linarith)⟩

/-- Underlying real value of `addInvIciOne x`. -/
@[simp, grind =]
lemma coe_addInvIciOne (x : Set.Ici (1 : ℝ)) : (addInvIciOne x : ℝ) = x.1 + 1 / x.1 :=
  rfl

/-- `addInvIciOne` is $\mathrm{id}$-contractive on $[1, \infty)$. -/
theorem isTContractive_id_addInvIciOne : IsTContractive id addInvIciOne := by
  intro x y hxy
  have hx1 : 1 ≤ x.1 := x.2
  have hy1 : 1 ≤ y.1 := y.2
  have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hprod : 1 < x.1 * y.1 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
  have hinv_pos : 0 < 1 / (x.1 * y.1) := by positivity
  have hinv_lt : 1 / (x.1 * y.1) < 1 := (div_lt_one (by positivity)).mpr hprod
  have hdiff :
      (x.1 + 1 / x.1) - (y.1 + 1 / y.1) = (x.1 - y.1) * (1 - 1 / (x.1 * y.1)) := by
    field_simp
    ring
  simp only [id_eq, Subtype.dist_eq, coe_addInvIciOne, Real.dist_eq]
  rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hinv_lt)]
  have habs : 0 < |x.1 - y.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- `addInvIciOne` is not an $\mathrm{id}$-contraction on $[1, \infty)$. -/
theorem not_isTContraction_id_addInvIciOne : ¬ IsTContraction id addInvIciOne := by
  rintro ⟨k, hk0, hk1, hdist⟩
  have hk_pos : 0 < 1 - k := sub_pos.mpr hk1
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - k))
  let m : ℕ := n + 1
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hm_gt : 1 / (1 - k) < (m : ℝ) := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
  let x : Set.Ici (1 : ℝ) := ⟨(m : ℝ) + 1, Set.mem_Ici.mpr (by linarith)⟩
  let y : Set.Ici (1 : ℝ) := ⟨(m : ℝ), Set.mem_Ici.mpr hm_ge⟩
  have hxy_dist := hdist x y
  simp only [id_eq, Subtype.dist_eq, coe_addInvIciOne, Real.dist_eq] at hxy_dist
  have hx_val : (x : ℝ) = (m : ℝ) + 1 := rfl
  have hy_val : (y : ℝ) = (m : ℝ) := rfl
  rw [hx_val, hy_val] at hxy_dist
  have hdx : |((m : ℝ) + 1) - (m : ℝ)| = 1 := by norm_num
  have hdiff :
      ((m : ℝ) + 1 + 1 / ((m : ℝ) + 1)) - ((m : ℝ) + 1 / (m : ℝ)) =
        1 - 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
    field_simp
    ring
  have hm_prod : (m : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
  have hinv_lt : 1 / ((m : ℝ) * ((m : ℝ) + 1)) < 1 - k := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : 1 < (1 - k) * (m : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hk_pos).mp hm_gt
    nlinarith
  have hnonneg : 0 ≤ 1 - 1 / ((m : ℝ) * ((m : ℝ) + 1)) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  rw [hdx, mul_one, hdiff, abs_of_nonneg hnonneg] at hxy_dist
  linarith

end TContractiveVsTContraction

section TwoSqrtIterates

/-- Self-map $x \mapsto 2\sqrt{x}$ on $[1, \infty) \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def twoSqrtIciOne (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨2 * Real.sqrt x.1, Set.mem_Ici.mpr (by
    have hsqrt : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt x.2
    linarith)⟩

/-- Underlying real value of `twoSqrtIciOne x`. -/
@[simp, grind =]
lemma coe_twoSqrtIciOne (x : Set.Ici (1 : ℝ)) : (twoSqrtIciOne x : ℝ) = 2 * Real.sqrt x.1 :=
  rfl

/-- `twoSqrtIciOne` is not a contraction on $[1, \infty)$ for any constant $k \in (0, 1)$. -/
theorem not_contraction_twoSqrtIciOne :
    ∀ k : ℝ, 0 < k → k < 1 →
      ¬ ∀ x y : Set.Ici (1 : ℝ), dist (twoSqrtIciOne x) (twoSqrtIciOne y) ≤ k * dist x y := by
  intro k hk0 hk1 h
  have hk_inv : 1 < 1 / k := one_lt_one_div hk0 hk1
  have hx_ge : 1 ≤ (1 / k) ^ 2 := by nlinarith
  let x : Set.Ici (1 : ℝ) := ⟨(1 / k) ^ 2, Set.mem_Ici.mpr hx_ge⟩
  let y : Set.Ici (1 : ℝ) := ⟨1, Set.mem_Ici.mpr le_rfl⟩
  have hxy := h x y
  simp only [Subtype.dist_eq, coe_twoSqrtIciOne, Real.dist_eq] at hxy
  have hx_val : (x : ℝ) = (1 / k) ^ 2 := rfl
  have hy_val : (y : ℝ) = 1 := rfl
  rw [hx_val, hy_val, Real.sqrt_sq (by positivity), Real.sqrt_one] at hxy
  have hleft : 0 ≤ 2 * (1 / k) - 2 * 1 := by linarith
  have hright : 0 ≤ (1 / k) ^ 2 - 1 := by linarith
  rw [abs_of_nonneg hleft, abs_of_nonneg hright] at hxy
  have hmul : (2 * (1 / k) - 2 * 1) * k ≤ k * ((1 / k) ^ 2 - 1) * k :=
    mul_le_mul_of_nonneg_right hxy hk0.le
  have hsimp1 : (2 * (1 / k) - 2 * 1) * k = 2 * (1 - k) := by field_simp
  have hsimp2 : k * ((1 / k) ^ 2 - 1) * k = (1 - k) * (1 + k) := by field_simp; ring
  rw [hsimp1, hsimp2] at hmul
  nlinarith

/-- The zeroth iterate `twoSqrtIciOne^[0]` is not a contraction on $[1, \infty)$ for any
constant $k < 1$. -/
theorem not_contraction_iterate_zero_twoSqrtIciOne :
    ∀ k : ℝ, k < 1 →
      ¬ ∀ x y : Set.Ici (1 : ℝ),
        dist (twoSqrtIciOne^[0] x) (twoSqrtIciOne^[0] y) ≤ k * dist x y := by
  intro k hk1 h
  let x : Set.Ici (1 : ℝ) := ⟨2, by norm_num⟩
  let y : Set.Ici (1 : ℝ) := ⟨1, by norm_num⟩
  have hxy := h x y
  simp only [Function.iterate_zero, id_eq, Subtype.dist_eq, Real.dist_eq] at hxy
  have hx_val : (x : ℝ) = 2 := rfl
  have hy_val : (y : ℝ) = 1 := rfl
  rw [hx_val, hy_val] at hxy
  norm_num at hxy
  linarith

/-- `twoSqrtIciOne` is $1$-Lipschitz on $[1, \infty)$. -/
theorem lipschitzWith_one_twoSqrtIciOne :
    ∀ x y : Set.Ici (1 : ℝ), dist (twoSqrtIciOne x) (twoSqrtIciOne y) ≤ dist x y := by
  intro x y
  have hx0 : 0 ≤ x.1 := le_trans (by norm_num) x.2
  have hy0 : 0 ≤ y.1 := le_trans (by norm_num) y.2
  have hsx : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt x.2
  have hsy : 1 ≤ Real.sqrt y.1 := by simpa using Real.sqrt_le_sqrt y.2
  have hsum : 2 ≤ Real.sqrt x.1 + Real.sqrt y.1 := by linarith
  have hsum_pos : 0 < Real.sqrt x.1 + Real.sqrt y.1 := by linarith
  have hdiff :
      2 * Real.sqrt x.1 - 2 * Real.sqrt y.1 =
        2 * (x.1 - y.1) / (Real.sqrt x.1 + Real.sqrt y.1) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  simp only [Subtype.dist_eq, coe_twoSqrtIciOne, Real.dist_eq]
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hsum_pos]
  have hle : 2 / (Real.sqrt x.1 + Real.sqrt y.1) ≤ 1 :=
    (div_le_one hsum_pos).mpr hsum
  calc
    2 * |x.1 - y.1| / (Real.sqrt x.1 + Real.sqrt y.1)
        = (2 / (Real.sqrt x.1 + Real.sqrt y.1)) * |x.1 - y.1| := by rw [mul_div_right_comm]
    _ ≤ 1 * |x.1 - y.1| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = |x.1 - y.1| := one_mul _

private lemma dist_iterate_le_of_dist_le {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : ∀ x y : X, dist (f x) (f y) ≤ dist x y) (m : ℕ) (x y : X) :
    dist (f^[m] x) (f^[m] y) ≤ dist x y := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hf _ _).trans ih

/-- The second iterate `twoSqrtIciOne^[2]` is a contraction on $[1, \infty)$ with constant
$\sqrt{2} / 2 \in (0, 1)$. -/
theorem isContraction_iterate_two_twoSqrtIciOne :
    0 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 ∧
      ∀ x y : Set.Ici (1 : ℝ),
        dist (twoSqrtIciOne^[2] x) (twoSqrtIciOne^[2] y) ≤ (Real.sqrt 2 / 2) * dist x y := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨by positivity, by linarith, fun x y ↦ ?_⟩
  have hx0 : 0 ≤ x.1 := le_trans (by norm_num) x.2
  have hy0 : 0 ≤ y.1 := le_trans (by norm_num) y.2
  have hsx : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt x.2
  have hsy : 1 ≤ Real.sqrt y.1 := by simpa using Real.sqrt_le_sqrt y.2
  let u : ℝ := Real.sqrt (Real.sqrt x.1)
  let v : ℝ := Real.sqrt (Real.sqrt y.1)
  have hu : 1 ≤ u := by simpa [u] using Real.sqrt_le_sqrt hsx
  have hv : 1 ≤ v := by simpa [v] using Real.sqrt_le_sqrt hsy
  have hu2 : u ^ 2 = Real.sqrt x.1 := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = Real.sqrt y.1 := Real.sq_sqrt (by linarith)
  have hu4 : u ^ 4 = x.1 := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x.1) ^ 2 := by rw [hu2]
      _ = x.1 := Real.sq_sqrt hx0
  have hv4 : v ^ 4 = y.1 := by
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = (Real.sqrt y.1) ^ 2 := by rw [hv2]
      _ = y.1 := Real.sq_sqrt hy0
  let D : ℝ := u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3
  have hD_ge : 4 ≤ D := by
    have h1 : 1 ≤ u ^ 3 := by nlinarith
    have h2 : 1 ≤ u ^ 2 * v := by nlinarith
    have h3 : 1 ≤ u * v ^ 2 := by nlinarith
    have h4 : 1 ≤ v ^ 3 := by nlinarith
    dsimp [D]
    linarith
  have hD_pos : 0 < D := by linarith
  have hxy_factor : x.1 - y.1 = (u - v) * D := by
    rw [← hu4, ← hv4]
    dsimp [D]
    ring
  have hiter_x :
      (twoSqrtIciOne^[2] x : ℝ) = 2 * Real.sqrt 2 * u := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    simp only [coe_twoSqrtIciOne]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hiter_y :
      (twoSqrtIciOne^[2] y : ℝ) = 2 * Real.sqrt 2 * v := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    simp only [coe_twoSqrtIciOne]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp only [Subtype.dist_eq, Real.dist_eq]
  rw [hiter_x, hiter_y, show 2 * Real.sqrt 2 * u - 2 * Real.sqrt 2 * v =
    (2 * Real.sqrt 2 / D) * (x.1 - y.1) by rw [hxy_factor]; field_simp]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hcoeff : 2 * Real.sqrt 2 / D ≤ Real.sqrt 2 / 2 := by
    rw [div_le_div_iff₀ hD_pos (by norm_num)]
    nlinarith
  exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

/-- Every iterate `twoSqrtIciOne^[n]` with $n \ge 2$ is a contraction on $[1, \infty)$ with
constant $\sqrt{2} / 2 \in (0, 1)$. -/
theorem isContraction_iterate_ge_two_twoSqrtIciOne :
    ∀ n : ℕ, 2 ≤ n → ∃ k : ℝ, 0 < k ∧ k < 1 ∧
      ∀ x y : Set.Ici (1 : ℝ), dist (twoSqrtIciOne^[n] x) (twoSqrtIciOne^[n] y) ≤ k * dist x y := by
  intro n hn
  obtain ⟨hk0, hk1, h2⟩ := isContraction_iterate_two_twoSqrtIciOne
  refine ⟨Real.sqrt 2 / 2, hk0, hk1, fun x y ↦ ?_⟩
  have hdecomp : n = (n - 2) + 2 := (Nat.sub_add_cancel hn).symm
  rw [hdecomp, Function.iterate_add_apply, Function.iterate_add_apply]
  exact (dist_iterate_le_of_dist_le lipschitzWith_one_twoSqrtIciOne (n - 2)
    (twoSqrtIciOne^[2] x) (twoSqrtIciOne^[2] y)).trans (h2 x y)

/-- Refutation of the claim that no iterate of `twoSqrtIciOne` is a contraction on
$[1, \infty)$. -/
theorem not_forall_not_contraction_iterate_twoSqrtIciOne :
    ¬ ∀ n : ℕ, ¬ ∃ k : ℝ, 0 < k ∧ k < 1 ∧
      ∀ x y : Set.Ici (1 : ℝ), dist (twoSqrtIciOne^[n] x) (twoSqrtIciOne^[n] y) ≤ k * dist x y :=
  fun h ↦ h 2 (isContraction_iterate_ge_two_twoSqrtIciOne 2 le_rfl)

/-- `twoSqrtIciOne` is not an $\mathrm{id}$-contraction on $[1, \infty)$. -/
theorem not_isTContraction_id_twoSqrtIciOne : ¬ IsTContraction id twoSqrtIciOne := by
  rw [isTContraction_iff_exists_pos]
  rintro ⟨k, hk0, hk1, h⟩
  exact not_contraction_twoSqrtIciOne k hk0 hk1 h

/-- Every iterate `twoSqrtIciOne^[n]` with $n \ge 2$ is an $\mathrm{id}$-contraction on
$[1, \infty)$. -/
theorem isTContraction_id_iterate_ge_two_twoSqrtIciOne :
    ∀ n : ℕ, 2 ≤ n → IsTContraction id (twoSqrtIciOne^[n]) := by
  intro n hn
  rw [isTContraction_iff_exists_pos]
  exact isContraction_iterate_ge_two_twoSqrtIciOne n hn

end TwoSqrtIterates

end Papers.arxiv_0903_1504
