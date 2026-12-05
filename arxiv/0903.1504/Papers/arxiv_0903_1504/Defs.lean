module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh, "Two Fixed-Point Theorems For Special
Mappings", arXiv:0903.1504, https://arxiv.org/abs/0903.1504. Original paper copyright (c) 2009
the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.TContraction

import PaperLib.Topology.FixedPoint.Edelstein

/-!
# Preliminaries on Banach, Edelstein, and $T$-Contraction Mappings

Classical fixed-point preliminaries and strict-parameter / identity bridges for $T$-contractions
and $T$-contractive mappings from A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh,
*Two Fixed-Point Theorems For Special Mappings* (`arXiv:0903.1504`, 2009), built over
`PaperLib.Topology.FixedPoint.TContraction` and `PaperLib.Topology.FixedPoint.Edelstein`.

## Main declarations

- `Papers.arxiv_0903_1504.banach_contraction_principle`: Banach's contraction principle for strict
  contraction factors $k \in (0, 1)$ on a nonempty complete metric space.
- `Papers.arxiv_0903_1504.edelstein_fixed_point_theorem`: Edelstein's fixed-point theorem for
  strictly contractive mappings on a nonempty compact metric space.
- `Papers.arxiv_0903_1504.isTContraction_iff_strict`: equivalence between `IsTContraction T S`
  and existence of a strict contraction factor $k \in (0, 1)$.
- `Papers.arxiv_0903_1504.isTContraction_id_iff_contraction`: equivalence between
  `IsTContraction (id : X → X) S` and ordinary contraction mappings with factor $k \in (0, 1)$.
- `Papers.arxiv_0903_1504.isTContractive_of_isTContraction`: implication from `IsTContraction T S`
  to `IsTContractive T S` for metric-valued $T$.

## Source correspondence

- Source file: `main.tex` (`arXiv:0903.1504`, Sections 1–2,
  lines 93–278).
- Theorem 1.1 (lines 102–108): `Papers.arxiv_0903_1504.banach_contraction_principle`.
- Theorem 1.2 (lines 126–131): `Papers.arxiv_0903_1504.edelstein_fixed_point_theorem`.
- Definition 2.1 (lines 158–163): `IsTContraction` (with strict $k \in (0, 1)$ equivalence
  `Papers.arxiv_0903_1504.isTContraction_iff_strict`).
- Note 1 (lines 164–165): `Papers.arxiv_0903_1504.isTContraction_id_iff_contraction`.
- Definition 2.8 and implication (lines 268–274): `IsTContractive` and
  `Papers.arxiv_0903_1504.isTContractive_of_isTContraction`.
-/

public section

namespace Papers.arxiv_0903_1504

open Filter Function
open scoped Topology NNReal

/-- Banach's contraction principle: on a nonempty complete metric space $(X, d)$, every self-map
$S : X \to X$ satisfying $d(S x, S y) \le k \, d(x, y)$ for some $k \in (0, 1)$ and all
$x, y \in X$ admits a unique fixed point $x \in X$, and every sequence of iterates
$(S^{[n]} x_0)_{n \ge 0}$ converges to $x$. -/
theorem banach_contraction_principle {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {S : X → X} (hS : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ x y : X, dist (S x) (S y) ≤ k * dist x y) :
    ∃ x : X, IsFixedPt S x ∧ (∀ y : X, IsFixedPt S y → y = x) ∧
      ∀ x₀ : X, Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 x) := by
  obtain ⟨k, hk0, hk1, hdist⟩ := hS
  let K : ℝ≥0 := ⟨k, hk0.le⟩
  have hK : ContractingWith K S :=
    ⟨NNReal.coe_lt_one.mp hk1, LipschitzWith.of_dist_le_mul hdist⟩
  exact ⟨hK.fixedPoint S, hK.fixedPoint_isFixedPt,
    fun y hy ↦ hK.fixedPoint_unique hy, hK.tendsto_iterate_fixedPoint⟩

/-- Edelstein's fixed-point theorem on compact metric spaces: on a nonempty compact metric space
$(X, d)$, every self-map $S : X \to X$ satisfying $d(S x, S y) < d(x, y)$ whenever $x \ne y$ admits
a unique fixed point $x \in X$, and every sequence of iterates $(S^{[n]} x_0)_{n \ge 0}$ converges
to $x$. -/
theorem edelstein_fixed_point_theorem {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {S : X → X} (hS : ∀ ⦃x y : X⦄, x ≠ y → dist (S x) (S y) < dist x y) :
    ∃ x : X, IsFixedPt S x ∧ (∀ y : X, IsFixedPt S y → y = x) ∧
      ∀ x₀ : X, Tendsto (fun n ↦ S^[n] x₀) atTop (𝓝 x) := by
  have hE : IsEdelsteinContractive S := isEdelsteinContractive_iff.mpr hS
  exact ⟨hE.fixedPoint, hE.isFixedPt_fixedPoint,
    fun y hy ↦ hE.eq_fixedPoint_of_isFixedPt hy, hE.tendsto_iterate_of_compactSpace⟩

/-- A map $S : X \to X$ is a $T$-contraction into a pseudometric space $Y$ if and only if there
exists a strictly positive constant $k \in (0, 1)$ such that
$d(T(S x), T(S y)) \le k \, d(T x, T y)$ for all $x, y \in X$. -/
theorem isTContraction_iff_strict {X Y : Type*} [PseudoMetricSpace Y] {T : X → Y} {S : X → X} :
    IsTContraction T S ↔
      ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ x y : X, dist (T (S x)) (T (S y)) ≤ k * dist (T x) (T y) :=
  isTContraction_iff_exists_pos

/-- Taking $T = \mathrm{id}$ on a pseudometric space $X$, `IsTContraction id S` is equivalent to
$S$ being a contraction with some constant $k \in (0, 1)$. -/
theorem isTContraction_id_iff_contraction {X : Type*} [PseudoMetricSpace X] {S : X → X} :
    IsTContraction (id : X → X) S ↔
      ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ x y : X, dist (S x) (S y) ≤ k * dist x y := by
  simpa only [id_eq] using isTContraction_iff_strict (T := (id : X → X)) (S := S)

/-- Every $T$-contraction valued in a metric space $Y$ is $T$-contractive. -/
theorem isTContractive_of_isTContraction {X Y : Type*} [MetricSpace Y] {T : X → Y} {S : X → X}
    (h : IsTContraction T S) : IsTContractive T S :=
  h.isTContractive

end Papers.arxiv_0903_1504
