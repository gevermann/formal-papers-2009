module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Moradi, A. Beiranvand, "A Fixed-Point
   Theorem For Mapping Satisfying a General Contractive Condition Of Integral Type Depended an
   Another Function", arXiv:0903.1569 (v1), https://arxiv.org/abs/0903.1569. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_1569.Defs

import Mathlib.Topology.Sequences

/-!
# Main Fixed-Point Theorem and Consequences (`arXiv:0903.1569v1`, Sections 2–3)

Complete formalization of Steps 1–7 of Theorem 2.5 and its corollaries in Section 3 (Remarks 3.1
and 3.2, and Theorem 3.3) from S. Moradi and A. Beiranvand, *"A Fixed-Point Theorem For Mapping
Satisfying a General Contractive Condition Of Integral Type Depended an Another Function"*
(`arXiv:0903.1569v1`).

## Main declarations

- `IsTIntegralContractionWith.lt_of_integral_le_mul`,
  `IsTIntegralContractionWith.le_of_integral_le_mul`: Step 1 strict and non-strict comparison
  lemmas from $\int_0^a \phi(t)\,dt \le \alpha \int_0^b \phi(t)\,dt$.
- `IsTIntegralContractionWith.continuous`: Step 2 automatic continuity of $f$ when $T$ is
  injective, continuous, and subsequentially convergent.
- `IsTIntegralContractionWith.integral_iterate_step_le`,
  `IsTIntegralContractionWith.tendsto_integral_iterate_step`,
  `IsTIntegralContractionWith.tendsto_dist_iterate_step`: Step 3 geometric integral decay and
  vanishing consecutive $T$-distances $\lim_{n \to \infty} d(Tf^{n+1}x, Tf^n x) = 0$.
- `IsTIntegralContractionWith.isBounded_range_comp_iterate`: Step 4 boundedness of the orbit
  $\{Tf^n x\}_{n \in \mathbb{N}}$.
- `IsTIntegralContractionWith.integral_dist_comp_iterate_le`,
  `IsTIntegralContractionWith.cauchySeq_comp_iterate`: Step 5 Cauchy property of $\{Tf^n x\}$.
- `IsTIntegralContractionWith.exists_isFixedPt`, `IsTIntegralContractionWith.eq_of_isFixedPt`,
  `IsTIntegralContractionWith.existsUnique_fixedPt`, `IsTIntegralContractionWith.fixedPoint`,
  `IsTIntegralContractionWith.tendsto_iterate_of_isFixedPt`, `theorem_2_5`: Steps 6–7 and
  Theorem 2.5 (existence, uniqueness, and Picard orbit convergence under sequential convergence
  of $T$).
- `remark_3_1_banach`, `remark_3_2_branciari`, `theorem_3_3`: deduction of Banach's contraction
  principle (Theorem 1.1), Branciari's theorem (Theorem 1.3), and the $T$-contraction fixed-point
  theorem (Theorem 3.3) from Theorem 2.5.

## Source correspondence

- Source file: `main.tex` (`arXiv:0903.1569v1`, Section 2–3)
- Theorem 2.5, Step 1 (`main.tex:235-241`): `IsTIntegralContractionWith.lt_of_integral_le_mul`,
  `IsTIntegralContractionWith.le_of_integral_le_mul`
- Theorem 2.5, Step 2 (`main.tex:242-254`): `IsTIntegralContractionWith.continuous`
- Theorem 2.5, Step 3 (`main.tex:255-268`): `IsTIntegralContractionWith.integral_iterate_step_le`,
  `IsTIntegralContractionWith.tendsto_integral_iterate_step`,
  `IsTIntegralContractionWith.tendsto_dist_iterate_step`
- Theorem 2.5, Step 4 (`main.tex:269-313`):
  `IsTIntegralContractionWith.isBounded_range_comp_iterate`
- Theorem 2.5, Step 5 (`main.tex:316-327`):
  `IsTIntegralContractionWith.integral_dist_comp_iterate_le`,
  `IsTIntegralContractionWith.cauchySeq_comp_iterate`
- Theorem 2.5, Step 6 (`main.tex:328-342`): `IsTIntegralContractionWith.exists_isFixedPt`
- Theorem 2.5, Step 7 & full statement (`main.tex:221-232, 343-345`):
  `IsTIntegralContractionWith.eq_of_isFixedPt`, `IsTIntegralContractionWith.existsUnique_fixedPt`,
  `IsTIntegralContractionWith.fixedPoint`,
  `IsTIntegralContractionWith.tendsto_iterate_of_isFixedPt`, `theorem_2_5`
- Remark 3.1 (`main.tex:353-362`): `remark_3_1_banach`
- Remark 3.2 (`main.tex:363-373`): `remark_3_2_branciari`
- Theorem 3.3 (`main.tex:377-391`): `theorem_3_3`

## Formalization notes

None in this module; see `Papers/arxiv-0903.1569/README.md` (`## Formalization Notes`) for notes on
Section 3 examples.
-/

@[expose] public section

namespace Papers.arxiv_0903_1569

open Filter Function MeasureTheory Set
open scoped Topology

namespace IsTIntegralContractionWith

section PseudoMetricSteps

variable {X Y : Type*} [PseudoMetricSpace Y] {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X}

/-- **Theorem 2.5, Step 1** (`main.tex:235-241`): if $b > 0$ and
$\int_0^a \phi(t)\,dt \le \alpha \int_0^b \phi(t)\,dt$ with $\alpha \in (0, 1)$, then $a < b$. -/
theorem lt_of_integral_le_mul (h : IsTIntegralContractionWith φ α T f) {a b : ℝ}
    (hb : 0 < b)
    (hle : (∫ t in (0 : ℝ)..a, φ t) ≤ α * ∫ t in (0 : ℝ)..b, φ t) : a < b := by
  have hb_int : 0 < ∫ t in (0 : ℝ)..b, φ t := h.isPositiveIntegralKernel.integral_pos hb
  have hlt : (∫ t in (0 : ℝ)..a, φ t) < ∫ t in (0 : ℝ)..b, φ t :=
    hle.trans_lt ((mul_lt_mul_of_pos_right h.alpha_lt_one hb_int).trans_eq (one_mul _))
  exact h.isPositiveIntegralKernel.lt_of_integral_lt hb.le hlt

/-- Non-strict corollary of Step 1: if $a, b \ge 0$ and
$\int_0^a \phi(t)\,dt \le \alpha \int_0^b \phi(t)\,dt$, then $a \le b$. -/
theorem le_of_integral_le_mul (h : IsTIntegralContractionWith φ α T f) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hle : (∫ t in (0 : ℝ)..a, φ t) ≤ α * ∫ t in (0 : ℝ)..b, φ t) : a ≤ b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · exact hb
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simp only [intervalIntegral.integral_same, mul_zero] at hle
      have heq0 : (∫ t in (0 : ℝ)..a, φ t) = 0 :=
        le_antisymm hle (h.isPositiveIntegralKernel.integral_nonneg ha_pos.le)
      exact ((h.isPositiveIntegralKernel.integral_eq_zero_iff ha_pos.le).mp heq0).le
    · exact (h.lt_of_integral_le_mul hb_pos hle).le

/-- **Theorem 2.5, Step 3 (integral decay)** (`main.tex:255-258`): for every $n \in \mathbb{N}$ and
$x \in X$,
$\int_0^{d(Tf^{n+1}x, Tf^n x)} \phi(t)\,dt \le \alpha^n \int_0^{d(Tfx, Tx)} \phi(t)\,dt$. -/
theorem integral_iterate_step_le (h : IsTIntegralContractionWith φ α T f) (x : X) (n : ℕ) :
    (∫ t in (0 : ℝ)..dist (T (f^[n + 1] x)) (T (f^[n] x)), φ t) ≤
      α ^ n * ∫ t in (0 : ℝ)..dist (T (f x)) (T x), φ t := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply' f (m + 1) x, iterate_succ_apply' f m x, pow_succ', mul_assoc]
    rw [iterate_succ_apply' f m x] at ih
    exact (h.integral_dist_le (f (f^[m] x)) (f^[m] x)).trans
      (mul_le_mul_of_nonneg_left ih h.alpha_nonneg)

/-- **Theorem 2.5, Step 3 (integral convergence to zero)** (`main.tex:259-262`):
$\lim_{n \to \infty} \int_0^{d(Tf^{n+1}x, Tf^n x)} \phi(t)\,dt = 0$. -/
theorem tendsto_integral_iterate_step (h : IsTIntegralContractionWith φ α T f) (x : X) :
    Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..dist (T (f^[n + 1] x)) (T (f^[n] x)), φ t) atTop
      (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ α ^ n * ∫ t in (0 : ℝ)..dist (T (f x)) (T x), φ t) atTop
      (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h.alpha_nonneg h.alpha_lt_one).mul_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ h.isPositiveIntegralKernel.integral_nonneg dist_nonneg)
    (h.integral_iterate_step_le x)

/-- **Theorem 2.5, Step 3 (consecutive distance convergence)** (`main.tex:263-268`):
$\lim_{n \to \infty} d(Tf^{n+1}x, Tf^n x) = 0$. -/
theorem tendsto_dist_iterate_step (h : IsTIntegralContractionWith φ α T f) (x : X) :
    Tendsto (fun n : ℕ ↦ dist (T (f^[n + 1] x)) (T (f^[n] x))) atTop (𝓝 0) :=
  (h.isPositiveIntegralKernel.tendsto_integral_zero_iff fun _ ↦ dist_nonneg).mp
    (h.tendsto_integral_iterate_step x)

/-- **Theorem 2.5, Step 4** (`main.tex:269-313`): for every $x \in X$, the image sequence
$\{Tf^n x\}_{n \in \mathbb{N}}$ is bounded in $Y$. -/
theorem isBounded_range_comp_iterate (h : IsTIntegralContractionWith φ α T f) (x : X) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ T (f^[n] x)) := by
  classical
  let seq : ℕ → Y := fun n ↦ T (f^[n] x)
  by_contra hunb
  have hex : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ 1 < dist (seq m) (seq N) := by
    intro N
    by_contra! hle
    have hfin : Bornology.IsBounded (seq '' {m : ℕ | m ≤ N}) :=
      ((Set.finite_le_nat N).image seq).isBounded
    have htail : Bornology.IsBounded (seq '' {m : ℕ | N < m}) := by
      refine (Metric.isBounded_closedBall (x := seq N) (r := 1)).subset ?_
      rintro _ ⟨m, hm, rfl⟩
      exact Metric.mem_closedBall.mpr (hle m hm)
    have hcov : Set.range seq ⊆ (seq '' {m : ℕ | m ≤ N}) ∪ (seq '' {m : ℕ | N < m}) := by
      rintro _ ⟨m, rfl⟩
      rcases le_or_gt m N with hm | hm
      · exact Or.inl ⟨m, hm, rfl⟩
      · exact Or.inr ⟨m, hm, rfl⟩
    exact hunb ((hfin.union htail).subset hcov)
  let μ : ℕ → ℕ := fun N ↦ Nat.find (hex N)
  let n : ℕ → ℕ := fun j ↦ μ^[j] 1
  have hn_succ : ∀ j, n (j + 1) = μ (n j) := fun j ↦ iterate_succ_apply' μ j 1
  have hn_lt : ∀ j, n j < n (j + 1) := fun j ↦ by
    rw [hn_succ]; exact (Nat.find_spec (hex (n j))).1
  have hn_gt_dist : ∀ j, 1 < dist (seq (n (j + 1))) (seq (n j)) := fun j ↦ by
    rw [hn_succ]; exact (Nat.find_spec (hex (n j))).2
  have hn_pred_le : ∀ j, dist (seq (n (j + 1) - 1)) (seq (n j)) ≤ 1 := fun j ↦ by
    have hlt := hn_lt j
    rcases (Nat.le_sub_one_of_lt hlt).eq_or_lt with heq | hgt
    · rw [← heq, dist_self]; norm_num
    · have hlt' : n j < μ (n j) := by simpa only [hn_succ] using hlt
      rw [hn_succ] at hgt ⊢
      have hmin := Nat.find_min (hex (n j)) (Nat.sub_lt (Nat.zero_lt_of_lt hlt') zero_lt_one)
      push Not at hmin
      exact hmin hgt
  have hn_ge : ∀ j, j + 1 ≤ n j := fun j ↦ by
    induction j with
    | zero => simp [n]
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hn_lt i))
  have hpred_tend_a : Tendsto (fun j ↦ n j) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ Nat.le_of_add_right_le (hn_ge j)) tendsto_id
  have hpred_tend_b : Tendsto (fun j ↦ n (j + 1) - 1) atTop atTop :=
    tendsto_atTop_mono
      (fun j ↦ Nat.le_trans (Nat.le_succ j)
        (Nat.le_sub_one_of_lt (lt_of_le_of_lt (hn_ge j) (hn_lt j))))
      tendsto_id
  have hstep : Tendsto (fun m ↦ dist (seq (m + 1)) (seq m)) atTop (𝓝 0) :=
    h.tendsto_dist_iterate_step x
  have hda : Tendsto (fun j ↦ dist (seq (n j + 1)) (seq (n j))) atTop (𝓝 0) :=
    hstep.comp hpred_tend_a
  have hdb : Tendsto (fun j ↦ dist (seq (n (j + 1))) (seq (n (j + 1) - 1))) atTop (𝓝 0) := by
    refine (hstep.comp hpred_tend_b).congr fun j ↦ ?_
    dsimp
    have h1 : 1 ≤ n (j + 1) :=
      Nat.le_trans (Nat.le_add_left 1 (j + 1)) (hn_ge (j + 1))
    rw [Nat.sub_add_cancel h1]
  have hd_main_tend : Tendsto (fun j ↦ dist (seq (n (j + 1))) (seq (n j))) atTop (𝓝 1) := by
    have hupp : Tendsto (fun j ↦ dist (seq (n (j + 1))) (seq (n (j + 1) - 1)) + 1) atTop
        (𝓝 1) := by
      simpa using hdb.add tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun j ↦ (hn_gt_dist j).le) fun j ↦ ?_
    have htri := dist_triangle (seq (n (j + 1))) (seq (n (j + 1) - 1)) (seq (n j))
    linarith [hn_pred_le j]
  have hT_b : ∀ j, T (f (f^[n (j + 1) - 1] x)) = seq (n (j + 1)) := fun j ↦ by
    have h1 : 1 ≤ n (j + 1) := Nat.le_trans (Nat.le_add_left 1 (j + 1)) (hn_ge (j + 1))
    have hf_eq : f (f^[n (j + 1) - 1] x) = f^[n (j + 1)] x := by
      rw [← iterate_succ_apply' f (n (j + 1) - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
    exact congrArg T hf_eq
  have hT_a : ∀ j, T (f (f^[n j] x)) = seq (n j + 1) := fun j ↦
    congrArg T (iterate_succ_apply' f (n j) x).symm
  have hint_step : ∀ j,
      (∫ t in (0 : ℝ)..dist (seq (n (j + 1))) (seq (n j + 1)), φ t) ≤
        α * ∫ t in (0 : ℝ)..dist (seq (n (j + 1) - 1)) (seq (n j)), φ t := fun j ↦ by
    have hcontr := h.integral_dist_le (f^[n (j + 1) - 1] x) (f^[n j] x)
    rwa [hT_b j, hT_a j] at hcontr
  have hd_shift_le : ∀ j,
      dist (seq (n (j + 1))) (seq (n j + 1)) ≤ dist (seq (n (j + 1) - 1)) (seq (n j)) := fun j ↦
    h.le_of_integral_le_mul dist_nonneg dist_nonneg (hint_step j)
  have hd_shift_tend : Tendsto (fun j ↦ dist (seq (n (j + 1))) (seq (n j + 1))) atTop (𝓝 1) := by
    have hlow : Tendsto (fun j ↦
        dist (seq (n (j + 1))) (seq (n j)) - dist (seq (n j + 1)) (seq (n j))) atTop (𝓝 1) := by
      simpa using hd_main_tend.sub hda
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun j ↦ ?_) (fun j ↦ (hd_shift_le j).trans (hn_pred_le j))
    have htri := dist_triangle (seq (n (j + 1))) (seq (n j + 1)) (seq (n j))
    linarith
  have hint_ub : ∀ j,
      (∫ t in (0 : ℝ)..dist (seq (n (j + 1))) (seq (n j + 1)), φ t) ≤
        α * ∫ t in (0 : ℝ)..1, φ t := fun j ↦
    (hint_step j).trans (mul_le_mul_of_nonneg_left
      (h.isPositiveIntegralKernel.integral_mono dist_nonneg (hn_pred_le j)) h.alpha_nonneg)
  have hlhs_tend : Tendsto
      (fun j ↦ ∫ t in (0 : ℝ)..dist (seq (n (j + 1))) (seq (n j + 1)), φ t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, φ t)) :=
    h.isPositiveIntegralKernel.tendsto_integral zero_le_one
      (Eventually.of_forall fun _ ↦ dist_nonneg) hd_shift_tend
  have h1_le : (∫ t in (0 : ℝ)..1, φ t) ≤ α * ∫ t in (0 : ℝ)..1, φ t :=
    le_of_tendsto_of_tendsto hlhs_tend tendsto_const_nhds (Eventually.of_forall hint_ub)
  have h1_pos : 0 < ∫ t in (0 : ℝ)..1, φ t := h.isPositiveIntegralKernel.integral_pos zero_lt_one
  nlinarith [h.alpha_lt_one]

/-- **Theorem 2.5, Step 5 (geometric double-index integral estimate)** (`main.tex:316-321`):
for all $n \le m$ in $\mathbb{N}$ and $x \in X$,
$\int_0^{d(Tf^m x, Tf^n x)} \phi(t)\,dt \le \alpha^n \int_0^{d(Tf^{m - n}x, Tx)} \phi(t)\,dt$. -/
theorem integral_dist_comp_iterate_le (h : IsTIntegralContractionWith φ α T f) (x : X)
    {n m : ℕ} (hnm : n ≤ m) :
    (∫ t in (0 : ℝ)..dist (T (f^[m] x)) (T (f^[n] x)), φ t) ≤
      α ^ n * ∫ t in (0 : ℝ)..dist (T (f^[m - n] x)) (T x), φ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : k + 1 + d = (k + d) + 1 := by ring
    rw [h1, iterate_succ_apply' f (k + d) x, iterate_succ_apply' f k x, pow_succ', mul_assoc]
    exact (h.integral_dist_le (f^[k + d] x) (f^[k] x)).trans
      (mul_le_mul_of_nonneg_left ih h.alpha_nonneg)

/-- **Theorem 2.5, Step 5 (Cauchy property)** (`main.tex:321-326`): for every $x \in X$,
$\{Tf^n x\}_{n \in \mathbb{N}}$ is a Cauchy sequence in $Y$. -/
theorem cauchySeq_comp_iterate (h : IsTIntegralContractionWith φ α T f) (x : X) :
    CauchySeq (fun n : ℕ ↦ T (f^[n] x)) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (h.isBounded_range_comp_iterate x)
  let D : ℝ := max C 0
  have hD0 : 0 ≤ D := le_max_right C 0
  have hdist_le : ∀ r : ℕ, dist (T (f^[r] x)) (T x) ≤ D := fun r ↦ by
    simpa only [iterate_zero_apply] using
      (hC (Set.mem_range_self r) (Set.mem_range_self 0)).trans (le_max_left C 0)
  have hpow : Tendsto (fun n : ℕ ↦ α ^ n * ∫ t in (0 : ℝ)..D, φ t) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h.alpha_nonneg h.alpha_lt_one).mul_const _
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε_int : 0 < ∫ t in (0 : ℝ)..ε, φ t := h.isPositiveIntegralKernel.integral_pos hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hpow).2 (∫ t in (0 : ℝ)..ε, φ t) hε_int)
  have hlt_of : ∀ {n m : ℕ}, N ≤ n → n ≤ m → dist (T (f^[m] x)) (T (f^[n] x)) < ε := by
    intro n m hNn hnm
    have hle_D : (∫ t in (0 : ℝ)..dist (T (f^[m] x)) (T (f^[n] x)), φ t) ≤
        α ^ N * ∫ t in (0 : ℝ)..D, φ t := by
      calc (∫ t in (0 : ℝ)..dist (T (f^[m] x)) (T (f^[n] x)), φ t)
          ≤ α ^ n * ∫ t in (0 : ℝ)..dist (T (f^[m - n] x)) (T x), φ t :=
            h.integral_dist_comp_iterate_le x hnm
        _ ≤ α ^ n * ∫ t in (0 : ℝ)..D, φ t :=
            mul_le_mul_of_nonneg_left
              (h.isPositiveIntegralKernel.integral_mono dist_nonneg (hdist_le (m - n)))
              (pow_nonneg h.alpha_nonneg n)
        _ ≤ α ^ N * ∫ t in (0 : ℝ)..D, φ t :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one h.alpha_nonneg h.alpha_lt_one.le hNn)
              (h.isPositiveIntegralKernel.integral_nonneg hD0)
    exact h.isPositiveIntegralKernel.lt_of_integral_lt hε.le (hle_D.trans_lt (hN N le_rfl))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · exact hlt_of hn hnm
  · rw [dist_comm]; exact hlt_of hm hmn

end PseudoMetricSteps

section ContinuityAndFixedPoint

variable {X Y : Type*} [MetricSpace Y] {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X}

/-- **Theorem 2.5, Step 2** (`main.tex:242-254`): if $X$ is first-countable, $Y$ is a metric
space, and $T : X \to Y$ is injective, continuous, and subsequentially convergent, then every
$T_{\int \phi}$-contraction $f : X \to X$ is continuous. -/
theorem continuous [TopologicalSpace X] [FirstCountableTopology X]
    (h : IsTIntegralContractionWith φ α T f) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) : Continuous f := by
  refine SeqContinuous.continuous fun u x hu ↦ ?_
  have hTu : Tendsto (fun n ↦ dist (T (u n)) (T x)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((hT_cont.tendsto x).comp hu)
  have hTfu : Tendsto (fun n ↦ dist (T (f (u n))) (T (f x))) atTop (𝓝 0) := by
    refine (h.isPositiveIntegralKernel.tendsto_integral_zero_iff fun _ ↦ dist_nonneg).mp ?_
    have hrhs : Tendsto (fun n ↦ α * ∫ t in (0 : ℝ)..dist (T (u n)) (T x), φ t) atTop (𝓝 0) := by
      have hint0 : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..dist (T (u n)) (T x), φ t) atTop (𝓝 0) :=
        (h.isPositiveIntegralKernel.tendsto_integral_zero_iff fun _ ↦ dist_nonneg).mpr hTu
      simpa only [mul_zero] using hint0.const_mul α
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ h.isPositiveIntegralKernel.integral_nonneg dist_nonneg)
      (fun n ↦ h.integral_dist_le (u n) x)
  by_contra hnot
  rw [(nhds_basis_opens (f x)).tendsto_right_iff] at hnot
  push Not at hnot
  obtain ⟨U, ⟨hfxU, hU_open⟩, hfreq⟩ := hnot
  obtain ⟨ψ, hψ, hψ_mem⟩ := extraction_of_frequently_atTop hfreq
  have hT_subseq : Tendsto (fun k ↦ T (f (u (ψ k)))) atTop (𝓝 (T (f x))) :=
    tendsto_iff_dist_tendsto_zero.mpr (hTfu.comp hψ.tendsto_atTop)
  obtain ⟨y, χ, hχ, hχ_lim⟩ := hT_sub.tendsto_subseq hT_subseq
  have hy_mem : y ∈ Uᶜ := hU_open.isClosed_compl.mem_of_tendsto hχ_lim
    (Eventually.of_forall fun k ↦ hψ_mem (χ k))
  have hne : y ≠ f x := fun heq ↦ hy_mem (heq ▸ hfxU)
  have hTy : T y = T (f x) :=
    tendsto_nhds_unique ((hT_cont.tendsto y).comp hχ_lim) (hT_subseq.comp hχ.tendsto_atTop)
  exact hne (hT_inj hTy)

/-- **Theorem 2.5, Step 7** (`main.tex:343-345`): if $T$ is injective into a metric space, a
$T_{\int \phi}$-contraction $f$ admits at most one fixed point. -/
theorem eq_of_isFixedPt (h : IsTIntegralContractionWith φ α T f) (hT_inj : Function.Injective T)
    {b c : X} (hb : IsFixedPt f b) (hc : IsFixedPt f c) : b = c := by
  have hle : (∫ t in (0 : ℝ)..dist (T b) (T c), φ t) ≤
      α * ∫ t in (0 : ℝ)..dist (T b) (T c), φ t := by
    have hcontr := h.integral_dist_le b c
    rwa [hb.eq, hc.eq] at hcontr
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..dist (T b) (T c), φ t :=
    h.isPositiveIntegralKernel.integral_nonneg dist_nonneg
  have heq0 : (∫ t in (0 : ℝ)..dist (T b) (T c), φ t) = 0 := by nlinarith [h.alpha_lt_one]
  exact hT_inj (dist_eq_zero.mp
    ((h.isPositiveIntegralKernel.integral_eq_zero_iff dist_nonneg).mp heq0))

/-- **Theorem 2.5, Step 6** (`main.tex:328-342`): if $X$ is nonempty and first-countable, $Y$ is a
complete metric space, and $T : X \to Y$ is injective, continuous, and subsequentially convergent,
then $f$ has a fixed point in $X$. -/
theorem exists_isFixedPt [TopologicalSpace X] [FirstCountableTopology X] [CompleteSpace Y]
    [Nonempty X] (h : IsTIntegralContractionWith φ α T f) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) :
    ∃ b : X, IsFixedPt f b := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_comp_iterate x₀)
  obtain ⟨b, ψ, hψ, hψ_lim⟩ := hT_sub.tendsto_subseq ha
  have hTb : T b = a :=
    tendsto_nhds_unique ((hT_cont.tendsto b).comp hψ_lim) (ha.comp hψ.tendsto_atTop)
  have hf_cont : Continuous f := h.continuous hT_inj hT_cont hT_sub
  have hTfb_lim : Tendsto (fun k ↦ T (f^[ψ k + 1] x₀)) atTop (𝓝 (T (f b))) := by
    simpa only [Function.comp_def, iterate_succ_apply'] using
      ((hT_cont.comp hf_cont).tendsto b).comp hψ_lim
  have hTfb : T (f b) = a :=
    tendsto_nhds_unique hTfb_lim (ha.comp ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop))
  exact ⟨b, hT_inj (hTfb.trans hTb.symm)⟩

/-- **Theorem 2.5 (unique fixed point)** (`main.tex:221-232`): under the assumptions of Step 6,
$f$ admits a unique fixed point in $X$. -/
theorem existsUnique_fixedPt [TopologicalSpace X] [FirstCountableTopology X] [CompleteSpace Y]
    [Nonempty X] (h : IsTIntegralContractionWith φ α T f) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) :
    ∃! b : X, IsFixedPt f b := by
  obtain ⟨b, hb⟩ := h.exists_isFixedPt hT_inj hT_cont hT_sub
  exact ⟨b, hb, fun c hc ↦ h.eq_of_isFixedPt hT_inj hc hb⟩

/-- Distinguished unique fixed point of a $T_{\int \phi}$-contraction (`main.tex`, Theorem 2.5). -/
noncomputable def fixedPoint [TopologicalSpace X] [FirstCountableTopology X] [CompleteSpace Y]
    [Nonempty X] (h : IsTIntegralContractionWith φ α T f) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) : X :=
  (h.existsUnique_fixedPt hT_inj hT_cont hT_sub).choose

/-- Explicit definition of `IsTIntegralContractionWith.fixedPoint`. -/
lemma fixedPoint_def [TopologicalSpace X] [FirstCountableTopology X] [CompleteSpace Y]
    [Nonempty X] (h : IsTIntegralContractionWith φ α T f) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) :
    h.fixedPoint hT_inj hT_cont hT_sub =
      (h.existsUnique_fixedPt hT_inj hT_cont hT_sub).choose :=
  rfl

/-- `IsTIntegralContractionWith.fixedPoint` is a fixed point of $f$. -/
theorem isFixedPt_fixedPoint [TopologicalSpace X] [FirstCountableTopology X] [CompleteSpace Y]
    [Nonempty X] (h : IsTIntegralContractionWith φ α T f) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) :
    IsFixedPt f (h.fixedPoint hT_inj hT_cont hT_sub) :=
  (h.existsUnique_fixedPt hT_inj hT_cont hT_sub).choose_spec.1

/-- Uniqueness characterization of `IsTIntegralContractionWith.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt [TopologicalSpace X] [FirstCountableTopology X] [CompleteSpace Y]
    [Nonempty X] (h : IsTIntegralContractionWith φ α T f) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T) {c : X}
    (hc : IsFixedPt f c) : c = h.fixedPoint hT_inj hT_cont hT_sub :=
  (h.existsUnique_fixedPt hT_inj hT_cont hT_sub).choose_spec.2 c hc

/-- **Theorem 2.5 (Picard orbit convergence)** (`main.tex:228-230`): if $T$ is sequentially
convergent, then for every initial point $x_0 \in X$, $\{f^n x_0\}_{n \in \mathbb{N}}$ converges
to any fixed point $b$ of $f$. -/
theorem tendsto_iterate_of_isFixedPt [TopologicalSpace X] (h : IsTIntegralContractionWith φ α T f)
    (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_seq : IsSequentiallyConvergent T) {b : X} (hb : IsFixedPt f b) (x₀ : X) :
    Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 b) := by
  have hint_iter : ∀ n : ℕ,
      (∫ t in (0 : ℝ)..dist (T (f^[n] x₀)) (T b), φ t) ≤
        α ^ n * ∫ t in (0 : ℝ)..dist (T x₀) (T b), φ t := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply' f m x₀, pow_succ', mul_assoc]
      calc (∫ t in (0 : ℝ)..dist (T (f (f^[m] x₀))) (T b), φ t)
          = ∫ t in (0 : ℝ)..dist (T (f (f^[m] x₀))) (T (f b)), φ t := by rw [hb.eq]
        _ ≤ α * ∫ t in (0 : ℝ)..dist (T (f^[m] x₀)) (T b), φ t := h.integral_dist_le _ b
        _ ≤ α * (α ^ m * ∫ t in (0 : ℝ)..dist (T x₀) (T b), φ t) :=
            mul_le_mul_of_nonneg_left ih h.alpha_nonneg
  have hint_zero :
      Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..dist (T (f^[n] x₀)) (T b), φ t) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ α ^ n * ∫ t in (0 : ℝ)..dist (T x₀) (T b), φ t) atTop
        (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one h.alpha_nonneg h.alpha_lt_one).mul_const _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ ↦ h.isPositiveIntegralKernel.integral_nonneg dist_nonneg) hint_iter
  have hTlim : Tendsto (fun n : ℕ ↦ T (f^[n] x₀)) atTop (𝓝 (T b)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      ((h.isPositiveIntegralKernel.tendsto_integral_zero_iff fun _ ↦ dist_nonneg).mp hint_zero)
  obtain ⟨w, hw⟩ := hT_seq.tendsto hTlim
  have hTw : T w = T b := tendsto_nhds_unique ((hT_cont.tendsto w).comp hw) hTlim
  exact (hT_inj hTw) ▸ hw

end ContinuityAndFixedPoint

end IsTIntegralContractionWith

section MainTheoremAndCorollaries

/-- **Main Theorem (Theorem 2.5)** (`main.tex:221-232`): let $(X, d)$ be a nonempty complete metric
space, $\alpha \in (0, 1)$, $T, f : X \to X$ mappings such that $T$ is continuous, one-to-one, and
subsequentially convergent, and $f$ is a $T_{\int \phi}$-contraction where $\phi$ is a positive
integral kernel on $[0, \infty)$. Then $f$ has a unique fixed point $a \in X$; moreover, if $T$ is
sequentially convergent, then for each $x_0 \in X$, $\{f^n x_0\}$ converges to $a$. -/
theorem theorem_2_5 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T f : X → X} {φ : ℝ → ℝ} {α : ℝ}
    (hT_cont : Continuous T) (hT_inj : Function.Injective T)
    (hT_sub : IsSubsequentiallyConvergent T)
    (hf : IsTIntegralContractionWith φ α T f) :
    (∃! a : X, IsFixedPt f a) ∧
      (IsSequentiallyConvergent T →
        ∃ a : X, IsFixedPt f a ∧ ∀ x₀ : X, Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 a)) := by
  refine ⟨hf.existsUnique_fixedPt hT_inj hT_cont hT_sub, fun hT_seq ↦ ?_⟩
  let a := hf.fixedPoint hT_inj hT_cont hT_sub
  have ha : IsFixedPt f a := hf.isFixedPt_fixedPoint hT_inj hT_cont hT_sub
  exact ⟨a, ha, fun x₀ ↦ hf.tendsto_iterate_of_isFixedPt hT_inj hT_cont hT_seq ha x₀⟩

/-- **Remark 3.1** (`main.tex:353-362`): Theorem 2.5 generalizes Banach's contraction principle
(Theorem 1.1) by taking $Tx = x$ and $\phi(t) = 1$. -/
theorem remark_3_1_banach {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ α * dist x y) :
    ∃! a : X, IsFixedPt f a ∧ ∀ x₀ : X, Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 a) := by
  have hcontr : IsTIntegralContractionWith (fun _ ↦ (1 : ℝ)) α (id : X → X) f :=
    isTIntegralContractionWith_id_const_one_iff.mpr ⟨hα₀, hα₁, hf⟩
  obtain ⟨⟨a, ha, huniq⟩, hseq⟩ := theorem_2_5 continuous_id Function.injective_id
    isSubsequentiallyConvergent_id hcontr
  obtain ⟨b, hb, hconv⟩ := hseq isSequentiallyConvergent_id
  have hba : b = a := huniq b hb
  refine ⟨a, ⟨ha, hba ▸ hconv⟩, ?_⟩
  rintro c ⟨hc, _⟩
  exact huniq c hc

/-- **Remark 3.2** (`main.tex:363-373`): Theorem 2.5 generalizes Branciari's fixed-point theorem
(Theorem 1.3) by taking $Tx = x$. -/
theorem remark_3_2_branciari {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {φ : ℝ → ℝ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hφ : IsPositiveIntegralKernel φ)
    (hf : ∀ x y : X, (∫ t in (0 : ℝ)..dist (f x) (f y), φ t) ≤
      α * ∫ t in (0 : ℝ)..dist x y, φ t) :
    ∃! a : X, IsFixedPt f a ∧ ∀ x₀ : X, Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 a) := by
  have hcontr : IsTIntegralContractionWith φ α (id : X → X) f := ⟨hα₀, hα₁, hφ, hf⟩
  obtain ⟨⟨a, ha, huniq⟩, hseq⟩ := theorem_2_5 continuous_id Function.injective_id
    isSubsequentiallyConvergent_id hcontr
  obtain ⟨b, hb, hconv⟩ := hseq isSequentiallyConvergent_id
  have hba : b = a := huniq b hb
  refine ⟨a, ⟨ha, hba ▸ hconv⟩, ?_⟩
  rintro c ⟨hc, _⟩
  exact huniq c hc

/-- **Theorem 3.3** (`main.tex:377-391`): if $(X, d)$ is a nonempty complete metric space and
$T : X \to X$ is injective, continuous, and subsequentially convergent, then every $T$-contraction
$f : X \to X$ has a unique fixed point; if $T$ is sequentially convergent, $\{f^n x_0\}$ converges
to this fixed point for every $x_0 \in X$ (deduced from Theorem 2.5 with $\phi \equiv 1$). -/
theorem theorem_3_3 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T f : X → X}
    (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_sub : IsSubsequentiallyConvergent T)
    (hf : IsTContraction T f) :
    (∃! a : X, IsFixedPt f a) ∧
      (IsSequentiallyConvergent T →
        ∃ a : X, IsFixedPt f a ∧ ∀ x₀ : X, Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 a)) := by
  obtain ⟨α, hα₀, hα₁, hdist⟩ := isTContraction_iff_exists_pos.mp hf
  have hcontr : IsTIntegralContractionWith (fun _ ↦ (1 : ℝ)) α T f := by
    refine ⟨hα₀, hα₁, isPositiveIntegralKernel_const_one, fun x y ↦ ?_⟩
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] using hdist x y
  exact theorem_2_5 hT_cont hT_inj hT_sub hcontr

end MainTheoremAndCorollaries

end Papers.arxiv_0903_1569
