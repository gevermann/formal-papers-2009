module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh, "Two Fixed-Point Theorems For Special
Mappings", arXiv:0903.1504, https://arxiv.org/abs/0903.1504. Original paper copyright (c) 2009
the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.TContraction

import Mathlib.Topology.Sequences
import Papers.arxiv_0903_1504.Defs

/-!
# Fixed-Point Theorems for $T$-Contractions and $T$-Contractive Mappings

Main results from Section 2 of A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh,
*Two Fixed-Point Theorems For Special Mappings* (`arXiv:0903.1504`, 2009), covering
compact-domain sequential and subsequential convergence, the $T$-contraction distance estimates
and fixed-point theorem on complete metric spaces, recovery of Banach's contraction principle,
automatic continuity and the $T$-contractive fixed-point theorem on compact metric spaces, recovery
of Edelstein's fixed-point theorem, and iterate-lifting extensions.

## Main declarations

- `Papers.arxiv_0903_1504.isSubsequentiallyConvergent_of_compact_metric`: every self-map on a
  compact metric space is subsequentially convergent.
- `Papers.arxiv_0903_1504.isSequentiallyConvergent_of_compact_metric_of_injective`: every
  continuous injective self-map on a compact metric space is sequentially convergent.
- `Papers.arxiv_0903_1504.tContraction_dist_le_add_div_one_sub`: two-point $T$-distance estimate
  for $T$-contractions.
- `Papers.arxiv_0903_1504.tContraction_dist_iterate_le`: double-index iterate $T$-distance
  estimate.
- `Papers.arxiv_0903_1504.tContraction_fixedPoint_theorem`: existence and uniqueness of a fixed
  point for continuous $T$-contractions on nonempty complete metric spaces, together with iterate
  convergence when $T$ is sequentially convergent.
- `Papers.arxiv_0903_1504.banach_contraction_of_tContraction_theorem`: Banach's contraction
  principle derived directly by specializing $T = \mathrm{id}$ in the $T$-contraction fixed-point
  theorem.
- `Papers.arxiv_0903_1504.continuous_of_isTContractive_of_compactSpace`: automatic continuity of
  $T$-contractive maps on compact metric spaces when $T$ is continuous and injective.
- `Papers.arxiv_0903_1504.tContractive_fixedPoint_theorem`: existence, uniqueness, and full-orbit
  convergence for $T$-contractive self-maps on nonempty compact metric spaces.
- `Papers.arxiv_0903_1504.edelstein_of_tContractive_theorem`: Edelstein's fixed-point theorem
  derived directly by specializing $T = \mathrm{id}$ in the $T$-contractive fixed-point theorem.
- `Papers.arxiv_0903_1504.tContraction_iterate_existsUnique_fixedPt`,
  `Papers.arxiv_0903_1504.tContraction_iterate_fixedPoint_theorem`,
  `Papers.arxiv_0903_1504.tContractive_iterate_existsUnique_fixedPt`,
  `Papers.arxiv_0903_1504.tContractive_iterate_fixedPoint_theorem`: iterate-lifting existence,
  uniqueness, and orbit convergence when an iterate $S^{[n]}$ is a $T$-contraction or
  $T$-contractive.

## Source correspondence

- Source file: `main.tex` (`arXiv:0903.1504`, Section 2,
  lines 193–348).
- Proposition 2.5 (lines 193–198):
  `Papers.arxiv_0903_1504.isSubsequentiallyConvergent_of_compact_metric` (Part 1) and
  `Papers.arxiv_0903_1504.isSequentiallyConvergent_of_compact_metric_of_injective` (repaired
  Part 2).
- Theorem 2.6, inequality `(2.0.1)`, and inequality `(2.0.2)` (lines 200–259):
  `Papers.arxiv_0903_1504.tContraction_dist_le_add_div_one_sub`,
  `Papers.arxiv_0903_1504.tContraction_dist_iterate_le`, and
  `Papers.arxiv_0903_1504.tContraction_fixedPoint_theorem`.
- Remark 2.7 (lines 261–264): `Papers.arxiv_0903_1504.banach_contraction_of_tContraction_theorem`.
- Theorem 2.9 and Step 1 (lines 280–335):
  `Papers.arxiv_0903_1504.continuous_of_isTContractive_of_compactSpace`,
  `Papers.arxiv_0903_1504.tContractive_fixedPoint_theorem`, and
  `Papers.arxiv_0903_1504.edelstein_of_tContractive_theorem` (line 335).
- Remark 2.10 (lines 337–342):
  `Papers.arxiv_0903_1504.tContraction_iterate_existsUnique_fixedPt`,
  `Papers.arxiv_0903_1504.tContraction_iterate_fixedPoint_theorem`,
  `Papers.arxiv_0903_1504.tContractive_iterate_existsUnique_fixedPt`, and
  `Papers.arxiv_0903_1504.tContractive_iterate_fixedPoint_theorem`.

## Formalization notes

- Proposition 2.5, second clause (`main.tex`, lines 195–197): the
  text states that on a compact metric space $(X, d)$, every continuous map $T : X \to X$ is
  sequentially convergent. Without injectivity of $T$, this does not hold (for instance, a
  constant map on $[0, 1]$ maps an alternating sequence $0, 1, 0, 1, \dots$ to a convergent
  sequence). `Papers.arxiv_0903_1504.isSequentiallyConvergent_of_compact_metric_of_injective`
  formalizes the sharp repaired statement assuming injectivity of $T$, which holds in all
  subsequent applications in Section 2.
-/

public section

namespace Papers.arxiv_0903_1504

open Filter Function
open scoped Topology

/-- Every self-map on a compact metric space is subsequentially convergent. -/
theorem isSubsequentiallyConvergent_of_compact_metric {X : Type*} [MetricSpace X]
    [CompactSpace X] (T : X → X) : IsSubsequentiallyConvergent T :=
  isSubsequentiallyConvergent_of_seqCompactSpace T

/-- Every continuous injective self-map on a compact metric space is sequentially convergent. -/
theorem isSequentiallyConvergent_of_compact_metric_of_injective {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT_cont : Continuous T) (hT_inj : Function.Injective T) :
    IsSequentiallyConvergent T :=
  isSequentiallyConvergent_of_continuous_injective hT_cont hT_inj

/-- Two-point $T$-distance bound on a pseudometric space: if $k \in (0, 1)$ satisfies
$d(T(Sx), T(Sy)) \le k \, d(Tx, Ty)$ for all $x, y$, then
$d(Tx_1, Tx_2) \le (d(Tx_1, T(Sx_1)) + d(T(Sx_2), Tx_2)) / (1 - k)$. -/
theorem tContraction_dist_le_add_div_one_sub {X : Type*} [PseudoMetricSpace X] {T S : X → X}
    {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hS : ∀ x y : X, dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y)) (x₁ x₂ : X) :
    dist (T x₁) (T x₂) ≤ (dist (T x₁) (T (S x₁)) + dist (T (S x₂)) (T x₂)) / (1 - k) :=
  (isTContractionWith_iff.mpr ⟨hk₀.le, hk₁, hS⟩).dist_le_add_div_one_sub x₁ x₂

/-- Double-index iterate $T$-distance bound on a pseudometric space for a $T$-contractive
inequality with factor $k \in (0, 1)$. -/
theorem tContraction_dist_iterate_le {X : Type*} [PseudoMetricSpace X] {T S : X → X} {k : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1)
    (hS : ∀ x y : X, dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y)) (x₀ : X) (n m : ℕ) :
    dist (T (S^[n] x₀)) (T (S^[m] x₀)) ≤ (k ^ n + k ^ m) / (1 - k) * dist (T x₀) (T (S x₀)) :=
  (isTContractionWith_iff.mpr ⟨hk₀.le, hk₁, hS⟩).dist_iterate_le_add_pow x₀ n m

/-- Fixed-point theorem for $T$-contractions: on a nonempty complete metric space, if $T$ is
injective, continuous, and subsequentially convergent and $S$ is a continuous $T$-contraction,
then $S$ admits a unique fixed point, and every Picard orbit converges to it whenever $T$ is
sequentially convergent. -/
theorem tContraction_fixedPoint_theorem {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T S : X → X} (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hT_sub : IsSubsequentiallyConvergent T) (hS_contr : IsTContraction T S)
    (hS_cont : Continuous S) :
    ∃ x : X, IsFixedPt S x ∧ (∀ y : X, IsFixedPt S y → y = x) ∧
      (IsSequentiallyConvergent T → ∀ x₀ : X, Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 x)) :=
  ⟨hS_contr.fixedPoint hT_inj hT_cont hT_sub hS_cont,
    hS_contr.isFixedPt_fixedPoint hT_inj hT_cont hT_sub hS_cont,
    fun y hy ↦ hS_contr.eq_fixedPoint_of_isFixedPt hT_inj hT_cont hT_sub hS_cont (q := y) hy,
    fun hT_seq x₀ ↦ hS_contr.tendsto_iterate_of_isFixedPt hT_inj hT_cont hT_seq
      (hS_contr.isFixedPt_fixedPoint hT_inj hT_cont hT_sub hS_cont) x₀⟩

/-- Banach's contraction principle for strict factor $k \in (0, 1)$ on a nonempty complete metric
space, obtained by applying the $T$-contraction fixed-point theorem with $T = \mathrm{id}$. -/
theorem banach_contraction_of_tContraction_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {S : X → X}
    (hS : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ x y : X, dist (S x) (S y) ≤ k * dist x y) :
    ∃ x : X, IsFixedPt S x ∧ (∀ y : X, IsFixedPt S y → y = x) ∧
      ∀ x₀ : X, Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 x) := by
  have hS_contr : IsTContraction (id : X → X) S := isTContraction_id_iff_contraction.mpr hS
  obtain ⟨k, hk0, _, hdist⟩ := hS
  have hS_cont : Continuous S := (LipschitzWith.of_dist_le_mul (K := ⟨k, hk0.le⟩) hdist).continuous
  obtain ⟨x, hx, huniq, hconv⟩ := tContraction_fixedPoint_theorem injective_id continuous_id
    isSubsequentiallyConvergent_id hS_contr hS_cont
  exact ⟨x, hx, huniq, hconv isSequentiallyConvergent_id⟩

/-- Automatic continuity of $T$-contractive self-maps on a compact metric space when $T$ is
injective and continuous. -/
theorem continuous_of_isTContractive_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    {T S : X → X} (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hS : IsTContractive T S) : Continuous S :=
  hS.continuous_of_seqCompactSpace hT_inj hT_cont

/-- Fixed-point theorem for $T$-contractive mappings: on a nonempty compact metric space, if $T$ is
injective and continuous and $S$ is $T$-contractive, then $S$ admits a unique fixed point and
every Picard orbit converges to it. -/
theorem tContractive_fixedPoint_theorem {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {T S : X → X} (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hS : IsTContractive T S) :
    ∃ x : X, IsFixedPt S x ∧ (∀ y : X, IsFixedPt S y → y = x) ∧
      ∀ x₀ : X, Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 x) :=
  ⟨hS.fixedPoint hT_inj hT_cont, hS.isFixedPt_fixedPoint hT_inj hT_cont,
    fun y hy ↦ hS.eq_fixedPoint_of_isFixedPt hT_inj hT_cont (q := y) hy,
    hS.tendsto_iterate_of_compactSpace hT_inj hT_cont⟩

/-- Edelstein's fixed-point theorem on a nonempty compact metric space, obtained by applying the
$T$-contractive fixed-point theorem with $T = \mathrm{id}$. -/
theorem edelstein_of_tContractive_theorem {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {S : X → X} (hS : ∀ ⦃x y : X⦄, x ≠ y → dist (S x) (S y) < dist x y) :
    ∃ x : X, IsFixedPt S x ∧ (∀ y : X, IsFixedPt S y → y = x) ∧
      ∀ x₀ : X, Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 x) :=
  tContractive_fixedPoint_theorem injective_id continuous_id (isTContractive_id_iff.mpr hS)

/-- If an iterate $S^{[n]}$ on a nonempty complete metric space is a continuous $T$-contraction for
an injective, continuous, subsequentially convergent map $T$, then $S$ admits a unique fixed point.
-/
theorem tContraction_iterate_existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T S : X → X} {n : ℕ} (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T)
    (hSn_contr : IsTContraction T (S^[n])) (hSn_cont : Continuous (S^[n])) :
    ∃! x : X, IsFixedPt S x :=
  hSn_contr.existsUnique_fixedPt_of_iterate hT_inj hT_cont hT_sub hSn_cont

/-- If $n > 0$ and $S^{[n]}$ on a nonempty complete metric space is a continuous $T$-contraction
for an injective, continuous, subsequentially convergent map $T$, then $S$ admits a unique fixed
point, and every Picard orbit of $S$ converges to it whenever $T$ is sequentially convergent. -/
theorem tContraction_iterate_fixedPoint_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T S : X → X} {n : ℕ} (hn : 0 < n) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hT_sub : IsSubsequentiallyConvergent T)
    (hSn_contr : IsTContraction T (S^[n])) (hSn_cont : Continuous (S^[n])) :
    ∃ x : X, IsFixedPt S x ∧ (∀ y : X, IsFixedPt S y → y = x) ∧
      (IsSequentiallyConvergent T → ∀ x₀ : X, Tendsto (fun m ↦ S^[m] x₀) atTop (𝓝 x)) := by
  obtain ⟨x, hx_iter, huniq_iter, hconv_iter⟩ :=
    tContraction_fixedPoint_theorem hT_inj hT_cont hT_sub hSn_contr hSn_cont
  obtain ⟨x', hx', huniq'⟩ :=
    Function.existsUnique_isFixedPt_of_iterate ⟨x, hx_iter, huniq_iter⟩
  have hxx' : x' = x := huniq_iter x' (Function.iterate_fixed hx' n)
  subst hxx'
  exact ⟨x', hx', huniq',
    fun hT_seq x₀ ↦ Function.tendsto_iterate_of_iterate hn (hconv_iter hT_seq) x₀⟩

/-- If an iterate $S^{[n]}$ on a nonempty compact metric space is $T$-contractive for an injective
continuous map $T$, then $S$ admits a unique fixed point. -/
theorem tContractive_iterate_existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {T S : X → X} {n : ℕ} (hT_inj : Function.Injective T) (hT_cont : Continuous T)
    (hSn : IsTContractive T (S^[n])) : ∃! x : X, IsFixedPt S x :=
  hSn.existsUnique_fixedPt_of_iterate_of_compactSpace hT_inj hT_cont

/-- If $n > 0$ and $S^{[n]}$ on a nonempty compact metric space is $T$-contractive for an injective
continuous map $T$, then $S$ admits a unique fixed point and every Picard orbit of $S$ converges to
it. -/
theorem tContractive_iterate_fixedPoint_theorem {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {T S : X → X} {n : ℕ} (hn : 0 < n) (hT_inj : Function.Injective T)
    (hT_cont : Continuous T) (hSn : IsTContractive T (S^[n])) :
    ∃ x : X, IsFixedPt S x ∧ (∀ y : X, IsFixedPt S y → y = x) ∧
      ∀ x₀ : X, Tendsto (fun m ↦ S^[m] x₀) atTop (𝓝 x) := by
  obtain ⟨x, hx_iter, huniq_iter, hconv_iter⟩ :=
    tContractive_fixedPoint_theorem hT_inj hT_cont hSn
  obtain ⟨x', hx', huniq'⟩ :=
    Function.existsUnique_isFixedPt_of_iterate ⟨x, hx_iter, huniq_iter⟩
  have hxx' : x' = x := huniq_iter x' (Function.iterate_fixed hx' n)
  subst hxx'
  exact ⟨x', hx', huniq', fun x₀ ↦ Function.tendsto_iterate_of_iterate hn hconv_iter x₀⟩

end Papers.arxiv_0903_1504
