module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gady Kozma, "The triangle and the open triangle", arXiv:0907.1959 (v1),
https://arxiv.org/abs/0907.1959v1. Original paper copyright (c) 2009 Gady Kozma, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Probability.Percolation.PhaseDichotomy

/-!
# The Triangle Diagram, the Bond Triangle Condition, and $\ell^2(V)$ Column Vectors

Foundational definitions, symmetry and isomorphism invariance, vertex-transitivity invariance, and
$\ell^2(V)$ vector embeddings for Gady Kozma, *The triangle and the open triangle*
(`arXiv:0907.1959v1`), formalized on `SimpleGraph V` over the homogeneous Bernoulli bond
percolation model (`SimpleGraph.bondMeasure`, `SimpleGraph.bondTwoPoint`).

## Main declarations

- `Papers.arxiv_0907_1959.bondTwoPoint_symm`, `Papers.arxiv_0907_1959.bondTwoPoint_nonneg`,
  `Papers.arxiv_0907_1959.bondTwoPoint_le_one`,
  `Papers.arxiv_0907_1959.bondTwoPoint_eq_zero_of_not_reachable`: symmetry, unit-interval bounds,
  and component locality of $B(u, v) = \mathbb{P}_p(u \leftrightarrow v)$.
- `Papers.arxiv_0907_1959.bondTriangleDiagram`, `Papers.arxiv_0907_1959.bondTriangleReal`,
  `Papers.arxiv_0907_1959.summable_bondTwoPoint_triple_iff`,
  `Papers.arxiv_0907_1959.bondTriangleReal_eq_tsum`,
  `Papers.arxiv_0907_1959.bondTriangleDiagram_iso`: extended-real (`ℝ≥0∞`) and real-valued
  triangle diagram kernels $Q(v, w) = \sum_{x, y} B(v, x)\,B(x, y)\,B(y, w)$, avoiding real-sum
  divergence junk values, together with summability and graph-isomorphism invariance.
- `Papers.arxiv_0907_1959.HasBondTriangleAt`, `Papers.arxiv_0907_1959.HasBondTriangle`,
  `Papers.arxiv_0907_1959.bondTriangleDiagram_self_eq_of_isVertexTransitive`,
  `Papers.arxiv_0907_1959.hasBondTriangle_iff_forall_of_isVertexTransitive`: vertex-level and
  graph-level bond triangle conditions and their vertex-transitivity invariance.
- `Papers.arxiv_0907_1959.tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram`,
  `Papers.arxiv_0907_1959.memℓp_bondTwoPoint_of_hasBondTriangleAt`,
  `Papers.arxiv_0907_1959.bondTwoPointL2`, `Papers.arxiv_0907_1959.norm_sq_bondTwoPointL2_le`:
  square-summability of the two-point column $B \mathbf{1}_w$ under the triangle condition and its
  bundled vector in $\ell^2(V) = \mathrm{lp}\;(\mathrm{fun}\;\_ : V \mapsto \mathbb{R})\;2$.

## Source correspondence

`main.tex` (`arXiv:0907.1959v1`):
- Section 1 (eq. (1), lines 46–54) and Section 2 (eq. (2), eq. (3), lines 103–112):
  `bondTwoPoint_symm`, `bondTriangleDiagram`, `bondTriangleReal`, `HasBondTriangleAt`,
  `HasBondTriangle`, `bondTriangleDiagram_self_eq_of_isVertexTransitive`,
  `hasBondTriangle_iff_forall_of_isVertexTransitive`.
- Section 2 ($B \mathbf{1}_w \in \ell^2(G)$, lines 194–198):
  `tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram`, `memℓp_bondTwoPoint_of_hasBondTriangleAt`,
  `bondTwoPointL2`, `norm_sq_bondTwoPointL2_le`.
-/

@[expose] public section

namespace Papers.arxiv_0907_1959

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### 1. Two-point symmetry and the triangle diagram kernel $Q(v, w)$ -/

section ENNRealSummabilityHelpers

private lemma summable_iff_tsum_ofReal_lt_top {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    Summable f ↔ (∑' a, ENNReal.ofReal (f a)) < ⊤ := by
  refine ⟨Summable.tsum_ofReal_lt_top, fun hlt ↦ ?_⟩
  have hnn : Summable (fun a ↦ (f a).toNNReal) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    exact hlt.ne
  exact (NNReal.summable_coe.mpr hnn).congr fun a ↦ Real.coe_toNNReal (f a) (hf a)

private lemma toReal_tsum_ofReal_eq_tsum {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hlt : (∑' a, ENNReal.ofReal (f a)) < ⊤) :
    (∑' a, ENNReal.ofReal (f a)).toReal = ∑' a, f a := by
  have hsum : Summable f := (summable_iff_tsum_ofReal_lt_top hf).mpr hlt
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum, ENNReal.toReal_ofReal (tsum_nonneg hf)]

end ENNRealSummabilityHelpers

section TriangleDiagram

variable {V : Type*} (G : SimpleGraph V)

/-- Two-point bond connectivity events are symmetric in their endpoints. -/
theorem bondConnEvent_symm (u v : V) : G.bondConnEvent u v = G.bondConnEvent v u := by
  ext ω
  simp only [mem_bondConnEvent]
  exact ⟨Reachable.symm, Reachable.symm⟩

/-- Symmetry of the bond two-point connectivity function:
$\mathbb{P}_p(u \leftrightarrow v) = \mathbb{P}_p(v \leftrightarrow u)$. -/
theorem bondTwoPoint_symm (p : unitInterval) (u v : V) :
    G.bondTwoPoint p u v = G.bondTwoPoint p v u := by
  rw [bondTwoPoint_def, bondTwoPoint_def, bondConnEvent_symm G u v]

/-- Nonnegativity of the bond two-point connectivity function:
$0 \le \mathbb{P}_p(u \leftrightarrow v)$. -/
theorem bondTwoPoint_nonneg (p : unitInterval) (u v : V) : 0 ≤ G.bondTwoPoint p u v := by
  rw [bondTwoPoint_def]
  exact measureReal_nonneg

/-- Upper bound $\mathbb{P}_p(u \leftrightarrow v) \le 1$ on the bond two-point connectivity
function. -/
theorem bondTwoPoint_le_one (p : unitInterval) (u v : V) : G.bondTwoPoint p u v ≤ 1 := by
  rw [bondTwoPoint_def]
  exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

/-- If $u$ and $v$ lie in distinct connected components of $G$, their bond two-point connectivity
probability vanishes. -/
theorem bondTwoPoint_eq_zero_of_not_reachable (p : unitInterval) {u v : V}
    (h : ¬ G.Reachable u v) : G.bondTwoPoint p u v = 0 := by
  have hempty : G.bondConnEvent u v = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦ h (Reachable.mono (G.bondOpenGraph_le ω) hω)
  rw [bondTwoPoint_def, hempty, measureReal_empty]

/-- Extended-real bond percolation triangle diagram kernel
$Q_{G, p}(v, w) = \sum_{x \in V} \sum_{y \in V} B(v, x)\,B(x, y)\,B(y, w) \in [0, \infty]$.
Valuing the series in `ℝ≥0∞` avoids real-valued `tsum` junk zeros when the diagram diverges. -/
noncomputable def bondTriangleDiagram (p : unitInterval) (v w : V) : ℝ≥0∞ :=
  ∑' x : V, ∑' y : V,
    ENNReal.ofReal (G.bondTwoPoint p v x) *
      ENNReal.ofReal (G.bondTwoPoint p x y) *
      ENNReal.ofReal (G.bondTwoPoint p y w)

/-- Definitional expansion of `bondTriangleDiagram`. -/
theorem bondTriangleDiagram_def (p : unitInterval) (v w : V) :
    bondTriangleDiagram G p v w =
      ∑' x : V, ∑' y : V,
        ENNReal.ofReal (G.bondTwoPoint p v x) *
          ENNReal.ofReal (G.bondTwoPoint p x y) *
          ENNReal.ofReal (G.bondTwoPoint p y w) := rfl

/-- Single-series representation of `bondTriangleDiagram` over $V \times V$ via Tonelli's theorem
for `ℝ≥0∞`. -/
theorem bondTriangleDiagram_eq_tsum_prod (p : unitInterval) (v w : V) :
    bondTriangleDiagram G p v w =
      ∑' xy : V × V,
        ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
          ENNReal.ofReal (G.bondTwoPoint p xy.1 xy.2) *
          ENNReal.ofReal (G.bondTwoPoint p xy.2 w) := by
  rw [bondTriangleDiagram_def, tsum_prod']

/-- Representation of `bondTriangleDiagram` as the `ℝ≥0∞` series of `ENNReal.ofReal` applied to the
triple product $B(v, x)\,B(x, y)\,B(y, w)$. -/
theorem bondTriangleDiagram_eq_tsum_ofReal (p : unitInterval) (v w : V) :
    bondTriangleDiagram G p v w =
      ∑' xy : V × V,
        ENNReal.ofReal (G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 *
          G.bondTwoPoint p xy.2 w) := by
  rw [bondTriangleDiagram_eq_tsum_prod]
  refine tsum_congr fun xy ↦ ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (bondTwoPoint_nonneg G p v xy.1)
    (bondTwoPoint_nonneg G p xy.1 xy.2)), ENNReal.ofReal_mul (bondTwoPoint_nonneg G p v xy.1)]

/-- Symmetry of the triangle diagram kernel: $Q_{G, p}(v, w) = Q_{G, p}(w, v)$. -/
theorem bondTriangleDiagram_symm (p : unitInterval) (v w : V) :
    bondTriangleDiagram G p v w = bondTriangleDiagram G p w v := by
  rw [bondTriangleDiagram_eq_tsum_prod, bondTriangleDiagram_eq_tsum_prod,
    ← (Equiv.prodComm V V).tsum_eq]
  refine tsum_congr fun xy ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [bondTwoPoint_symm G p v xy.2, bondTwoPoint_symm G p xy.2 xy.1,
    bondTwoPoint_symm G p xy.1 w]
  ring

/-- On the diagonal, $1 \le Q_{G, p}(v, v)$ from the $(x, y) = (v, v)$ summand. -/
theorem one_le_bondTriangleDiagram_self (p : unitInterval) (v : V) :
    1 ≤ bondTriangleDiagram G p v v := by
  rw [bondTriangleDiagram_eq_tsum_prod]
  refine le_trans ?_ (le_tsum
    (fun xy : V × V ↦ ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
      ENNReal.ofReal (G.bondTwoPoint p xy.1 xy.2) *
      ENNReal.ofReal (G.bondTwoPoint p xy.2 v)) (v, v))
  simp

/-- If $v$ and $w$ lie in distinct connected components of $G$, the triangle diagram kernel
$Q_{G, p}(v, w)$ vanishes. -/
theorem bondTriangleDiagram_eq_zero_of_not_reachable (p : unitInterval) {v w : V}
    (h : ¬ G.Reachable v w) : bondTriangleDiagram G p v w = 0 := by
  rw [bondTriangleDiagram_eq_tsum_prod]
  refine tsum_eq_zero_iff.mpr fun ⟨x, y⟩ ↦ ?_
  by_cases hvx : G.Reachable v x
  · by_cases hxy : G.Reachable x y
    · have hyw : ¬ G.Reachable y w := fun hyw ↦ h ((hvx.trans hxy).trans hyw)
      simp [bondTwoPoint_eq_zero_of_not_reachable G p hyw]
    · simp [bondTwoPoint_eq_zero_of_not_reachable G p hxy]
  · simp [bondTwoPoint_eq_zero_of_not_reachable G p hvx]

/-- Real-valued triangle diagram kernel
$Q_{G, p}^{\mathbb{R}}(v, w) = (Q_{G, p}(v, w)).\mathrm{toReal}$, agreeing with the real
triple-product series whenever $Q_{G, p}(v, w) < \infty$. -/
noncomputable def bondTriangleReal (p : unitInterval) (v w : V) : ℝ :=
  (bondTriangleDiagram G p v w).toReal

/-- Definitional expansion of `bondTriangleReal`. -/
theorem bondTriangleReal_def (p : unitInterval) (v w : V) :
    bondTriangleReal G p v w = (bondTriangleDiagram G p v w).toReal := rfl

/-- Nonnegativity of `bondTriangleReal`. -/
theorem bondTriangleReal_nonneg (p : unitInterval) (v w : V) : 0 ≤ bondTriangleReal G p v w :=
  ENNReal.toReal_nonneg

/-- Symmetry of `bondTriangleReal`: $Q_{G, p}^{\mathbb{R}}(v, w) = Q_{G, p}^{\mathbb{R}}(w, v)$. -/
theorem bondTriangleReal_symm (p : unitInterval) (v w : V) :
    bondTriangleReal G p v w = bondTriangleReal G p w v := by
  rw [bondTriangleReal_def, bondTriangleReal_def, bondTriangleDiagram_symm]

/-- Real summability of $(x, y) \mapsto B(v, x)\,B(x, y)\,B(y, w)$ over $V \times V$ is equivalent
to finiteness $Q_{G, p}(v, w) < \infty$ of the extended-real triangle diagram. -/
theorem summable_bondTwoPoint_triple_iff (p : unitInterval) (v w : V) :
    Summable (fun xy : V × V ↦
      G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 w) ↔
      bondTriangleDiagram G p v w < ⊤ := by
  rw [bondTriangleDiagram_eq_tsum_ofReal]
  exact summable_iff_tsum_ofReal_lt_top fun xy ↦
    mul_nonneg (mul_nonneg (bondTwoPoint_nonneg G p v xy.1) (bondTwoPoint_nonneg G p xy.1 xy.2))
      (bondTwoPoint_nonneg G p xy.2 w)

/-- When $Q_{G, p}(v, w) < \infty$, `bondTriangleReal` equals the real series
$\sum_{(x, y) \in V \times V} B(v, x)\,B(x, y)\,B(y, w)$. -/
theorem bondTriangleReal_eq_tsum {p : unitInterval} {v w : V}
    (h : bondTriangleDiagram G p v w < ⊤) :
    bondTriangleReal G p v w =
      ∑' xy : V × V,
        G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 w := by
  rw [bondTriangleReal_def, bondTriangleDiagram_eq_tsum_ofReal]
  rw [bondTriangleDiagram_eq_tsum_ofReal] at h
  exact toReal_tsum_ofReal_eq_tsum
    (fun xy ↦ mul_nonneg (mul_nonneg (bondTwoPoint_nonneg G p v xy.1)
      (bondTwoPoint_nonneg G p xy.1 xy.2)) (bondTwoPoint_nonneg G p xy.2 w)) h

end TriangleDiagram

section TriangleDiagramCountable

variable {V : Type*} [Countable V] (G : SimpleGraph V)

/-- At $p = 0$ over countable $V$, the diagonal triangle diagram $Q_{G, 0}(v, v)$ equals $1$. -/
@[simp]
theorem bondTriangleDiagram_zero_self (v : V) : bondTriangleDiagram G 0 v v = 1 := by
  rw [bondTriangleDiagram_eq_tsum_prod, tsum_eq_single (v, v)]
  · simp
  · rintro ⟨x, y⟩ hne
    by_cases hvx : v = x
    · subst hvx
      have hvy : v ≠ y := fun hvy ↦ hne (Prod.ext rfl hvy.symm)
      simp [G.bondTwoPoint_zero_of_ne hvy]
    · simp [G.bondTwoPoint_zero_of_ne hvx]

/-- At $p = 0$ over countable $V$, distinct vertices have zero triangle diagram kernel. -/
theorem bondTriangleDiagram_zero_of_ne {v w : V} (hvw : v ≠ w) :
    bondTriangleDiagram G 0 v w = 0 := by
  rw [bondTriangleDiagram_eq_tsum_prod]
  refine tsum_eq_zero_iff.mpr fun ⟨x, y⟩ ↦ ?_
  by_cases hvx : v = x
  · subst hvx
    by_cases hvy : v = y
    · subst hvy
      simp [G.bondTwoPoint_zero_of_ne hvw]
    · simp [G.bondTwoPoint_zero_of_ne hvy]
  · simp [G.bondTwoPoint_zero_of_ne hvx]

/-- `bondTriangleDiagram` is monotone in $p \in [0, 1]$ over countable $V$. -/
theorem bondTriangleDiagram_mono {p q : unitInterval} (hpq : p ≤ q) (v w : V) :
    bondTriangleDiagram G p v w ≤ bondTriangleDiagram G q v w := by
  rw [bondTriangleDiagram_eq_tsum_prod, bondTriangleDiagram_eq_tsum_prod]
  refine tsum_le_tsum fun xy ↦ ?_
  gcongr <;> exact G.bondTwoPoint_mono hpq _ _

end TriangleDiagramCountable

section TriangleDiagramIso

variable {V W : Type*} [Countable V] [Countable W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve the extended-real triangle diagram kernel. -/
theorem bondTriangleDiagram_iso (e : G ≃g H) (p : unitInterval) (v w : V) :
    bondTriangleDiagram H p (e v) (e w) = bondTriangleDiagram G p v w := by
  rw [bondTriangleDiagram_eq_tsum_prod, bondTriangleDiagram_eq_tsum_prod,
    ← (e.toEquiv.prodCongr e.toEquiv).tsum_eq]
  refine tsum_congr fun xy ↦ ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, RelIso.coe_fn_toEquiv]
  rw [e.bondTwoPoint_eq p v xy.1, e.bondTwoPoint_eq p xy.1 xy.2, e.bondTwoPoint_eq p xy.2 w]

/-- Graph isomorphisms preserve the real-valued triangle diagram kernel. -/
theorem bondTriangleReal_iso (e : G ≃g H) (p : unitInterval) (v w : V) :
    bondTriangleReal H p (e v) (e w) = bondTriangleReal G p v w := by
  rw [bondTriangleReal_def, bondTriangleReal_def, bondTriangleDiagram_iso e]

end TriangleDiagramIso

/-! ### 2. The (closed) bond triangle condition and vertex-transitivity invariance -/

section BondTriangleCondition

variable {V : Type*} (G : SimpleGraph V)

/-- Vertex-level bond percolation triangle condition at `v`, asserting that the extended-real
triangle diagram $Q_{G, p}(v, v)$ is finite. -/
def HasBondTriangleAt (p : unitInterval) (v : V) : Prop :=
  bondTriangleDiagram G p v v < ⊤

/-- Definitional expansion of `HasBondTriangleAt`. -/
theorem hasBondTriangleAt_def (p : unitInterval) (v : V) :
    HasBondTriangleAt G p v = (bondTriangleDiagram G p v v < ⊤) := rfl

/-- Logical characterization of `HasBondTriangleAt`. -/
@[simp, grind =]
theorem hasBondTriangleAt_iff (p : unitInterval) (v : V) :
    HasBondTriangleAt G p v ↔ bondTriangleDiagram G p v v < ⊤ := Iff.rfl

/-- `HasBondTriangleAt` is equivalent to $Q_{G, p}(v, v) \ne \infty$. -/
theorem hasBondTriangleAt_iff_ne_top (p : unitInterval) (v : V) :
    HasBondTriangleAt G p v ↔ bondTriangleDiagram G p v v ≠ ⊤ :=
  lt_top_iff_ne_top

/-- Equivalence of `HasBondTriangleAt` with real summability of
$(x, y) \mapsto B(v, x)\,B(x, y)\,B(y, v)$ over $V \times V$. -/
theorem hasBondTriangleAt_iff_summable (p : unitInterval) (v : V) :
    HasBondTriangleAt G p v ↔
      Summable (fun xy : V × V ↦
        G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 v) :=
  (summable_bondTwoPoint_triple_iff G p v v).symm

/-- Graph-level bond percolation triangle condition at parameter `p`, asserting that some vertex
`v` of `G` satisfies `HasBondTriangleAt G p v`. -/
def HasBondTriangle (p : unitInterval) : Prop :=
  ∃ v : V, HasBondTriangleAt G p v

/-- Definitional expansion of `HasBondTriangle`. -/
theorem hasBondTriangle_def (p : unitInterval) :
    HasBondTriangle G p = ∃ v : V, HasBondTriangleAt G p v := rfl

/-- Logical characterization of `HasBondTriangle`. -/
@[grind =]
theorem hasBondTriangle_iff (p : unitInterval) :
    HasBondTriangle G p ↔ ∃ v : V, HasBondTriangleAt G p v := Iff.rfl

/-- If `G` satisfies the bond triangle condition at `v`, then `G` satisfies the graph-level bond
triangle condition. -/
theorem HasBondTriangleAt.hasBondTriangle {G : SimpleGraph V} {p : unitInterval} {v : V}
    (hv : HasBondTriangleAt G p v) : HasBondTriangle G p :=
  ⟨v, hv⟩

/-- On any finite vertex set $V$, every vertex satisfies `HasBondTriangleAt` for all $p \in [0, 1]$.
-/
theorem hasBondTriangleAt_of_finite [Finite V] (p : unitInterval) (v : V) :
    HasBondTriangleAt G p v :=
  (hasBondTriangleAt_iff_summable G p v).mpr Summable.of_finite

end BondTriangleCondition

section BondTriangleTransitive

variable {V W : Type*} [Countable V] [Countable W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve `HasBondTriangleAt`. -/
theorem hasBondTriangleAt_iso_iff (e : G ≃g H) (p : unitInterval) (v : V) :
    HasBondTriangleAt H p (e v) ↔ HasBondTriangleAt G p v := by
  rw [hasBondTriangleAt_iff, hasBondTriangleAt_iff, bondTriangleDiagram_iso e]

/-- Graph isomorphisms preserve `HasBondTriangle`. -/
theorem hasBondTriangle_iso_iff (e : G ≃g H) (p : unitInterval) :
    HasBondTriangle H p ↔ HasBondTriangle G p := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨e.symm w, (hasBondTriangleAt_iso_iff e p (e.symm w)).mp ?_⟩
    simpa using hw
  · rintro ⟨v, hv⟩
    exact ⟨e v, (hasBondTriangleAt_iso_iff e p v).mpr hv⟩

end BondTriangleTransitive

section BondTriangleVertexTransitive

variable {V : Type*} [Countable V] {G : SimpleGraph V}

/-- At $p = 0$ over countable $V$, every vertex satisfies `HasBondTriangleAt`. -/
theorem hasBondTriangleAt_zero (G : SimpleGraph V) (v : V) : HasBondTriangleAt G 0 v := by
  simp [hasBondTriangleAt_iff]

/-- On a countable vertex-transitive graph, the diagonal triangle diagram $Q_{G, p}(u, u)$ is
independent of the vertex $u$. -/
theorem bondTriangleDiagram_self_eq_of_isVertexTransitive (hvt : G.IsVertexTransitive)
    (p : unitInterval) (u v : V) :
    bondTriangleDiagram G p u u = bondTriangleDiagram G p v v := by
  obtain ⟨φ, rfl⟩ := hvt u v
  exact (bondTriangleDiagram_iso φ p u u).symm

/-- On a countable vertex-transitive graph, the real diagonal triangle diagram
$Q_{G, p}^{\mathbb{R}}(u, u)$ is independent of the vertex $u$. -/
theorem bondTriangleReal_self_eq_of_isVertexTransitive (hvt : G.IsVertexTransitive)
    (p : unitInterval) (u v : V) :
    bondTriangleReal G p u u = bondTriangleReal G p v v := by
  rw [bondTriangleReal_def, bondTriangleReal_def,
    bondTriangleDiagram_self_eq_of_isVertexTransitive hvt p u v]

/-- On a countable vertex-transitive graph, `HasBondTriangleAt` at `u` is equivalent to
`HasBondTriangleAt` at `v`. -/
theorem hasBondTriangleAt_iff_of_isVertexTransitive (hvt : G.IsVertexTransitive)
    (p : unitInterval) (u v : V) :
    HasBondTriangleAt G p u ↔ HasBondTriangleAt G p v := by
  rw [hasBondTriangleAt_iff, hasBondTriangleAt_iff,
    bondTriangleDiagram_self_eq_of_isVertexTransitive hvt p u v]

/-- On a countable vertex-transitive graph, the graph-level triangle condition `HasBondTriangle G p`
is equivalent to `HasBondTriangleAt G p v` at any chosen vertex `v`. -/
theorem hasBondTriangle_iff_hasBondTriangleAt_of_isVertexTransitive (hvt : G.IsVertexTransitive)
    (p : unitInterval) (v : V) :
    HasBondTriangle G p ↔ HasBondTriangleAt G p v :=
  ⟨fun ⟨u, hu⟩ ↦ (hasBondTriangleAt_iff_of_isVertexTransitive hvt p u v).mp hu, fun hv ↦ ⟨v, hv⟩⟩

/-- On a nonempty countable vertex-transitive graph, the existential (`HasBondTriangle`) and
universal (`∀ v, HasBondTriangleAt`) forms of the bond triangle condition coincide. -/
theorem hasBondTriangle_iff_forall_of_isVertexTransitive [Nonempty V] (hvt : G.IsVertexTransitive)
    (p : unitInterval) :
    HasBondTriangle G p ↔ ∀ v : V, HasBondTriangleAt G p v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨fun ⟨u, hu⟩ v ↦ (hasBondTriangleAt_iff_of_isVertexTransitive hvt p u v).mp hu,
    fun hall ↦ ⟨v₀, hall v₀⟩⟩

end BondTriangleVertexTransitive

/-! ### 3. Square-summability of the two-point column $B \mathbf{1}_w \in \ell^2(V)$ -/

section BondTwoPointL2

variable {V : Type*} (G : SimpleGraph V)

/-- Retaining the diagonal $x = y$ terms bounds $\sum_{y \in V} B(y, w)^2$ above by the triangle
diagram $Q_{G, p}(w, w)$ in `ℝ≥0∞`. -/
theorem tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram (p : unitInterval) (w : V) :
    (∑' y : V, ENNReal.ofReal (G.bondTwoPoint p y w ^ 2)) ≤ bondTriangleDiagram G p w w := by
  rw [bondTriangleDiagram_def]
  refine tsum_le_tsum fun y ↦ le_trans ?_ (le_tsum
    (fun z : V ↦ ENNReal.ofReal (G.bondTwoPoint p w y) *
      ENNReal.ofReal (G.bondTwoPoint p y z) *
      ENNReal.ofReal (G.bondTwoPoint p z w)) y)
  rw [G.bondTwoPoint_self, ENNReal.ofReal_one, mul_one, bondTwoPoint_symm G p w y,
    ← ENNReal.ofReal_mul (bondTwoPoint_nonneg G p y w), sq]

/-- Under the bond triangle condition at `w`, the two-point connectivity column
$y \mapsto \mathbb{P}_p(y \leftrightarrow w)$ belongs to $\ell^2(V)$ (`Memℓp ... 2`). -/
theorem memℓp_bondTwoPoint_of_hasBondTriangleAt {G : SimpleGraph V} {p : unitInterval} {w : V}
    (hw : HasBondTriangleAt G p w) :
    Memℓp (fun y : V ↦ G.bondTwoPoint p y w) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hsq : Summable (fun y : V ↦ G.bondTwoPoint p y w ^ 2) :=
    (summable_iff_tsum_ofReal_lt_top fun y ↦ sq_nonneg _).mpr
      ((tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram G p w).trans_lt hw)
  refine hsq.congr fun y ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (bondTwoPoint_nonneg G p y w)]

/-- The two-point connectivity column $B \mathbf{1}_w = (y \mapsto B(y, w))$ bundled as a vector in
$\ell^2(V) = \mathrm{lp}\;(\mathrm{fun}\;\_ : V \mapsto \mathbb{R})\;2$ whenever `G` satisfies the
bond triangle condition at `w`. -/
noncomputable def bondTwoPointL2 {p : unitInterval} {w : V}
    (hw : HasBondTriangleAt G p w) : lp (fun _ : V ↦ ℝ) 2 :=
  ⟨fun y ↦ G.bondTwoPoint p y w, memℓp_bondTwoPoint_of_hasBondTriangleAt hw⟩

/-- Definitional expansion of `bondTwoPointL2`. -/
theorem bondTwoPointL2_def {p : unitInterval} {w : V} (hw : HasBondTriangleAt G p w) :
    bondTwoPointL2 G hw =
      ⟨fun y ↦ G.bondTwoPoint p y w, memℓp_bondTwoPoint_of_hasBondTriangleAt hw⟩ := rfl

/-- Coordinate evaluation of `bondTwoPointL2`. -/
@[simp, grind =]
theorem bondTwoPointL2_apply {p : unitInterval} {w : V} (hw : HasBondTriangleAt G p w) (y : V) :
    bondTwoPointL2 G hw y = G.bondTwoPoint p y w := rfl

/-- The squared $\ell^2$-norm of `bondTwoPointL2 G hw` equals $\sum_{y \in V} B(y, w)^2$. -/
theorem norm_sq_bondTwoPointL2 {p : unitInterval} {w : V} (hw : HasBondTriangleAt G p w) :
    ‖bondTwoPointL2 G hw‖ ^ 2 = ∑' y : V, G.bondTwoPoint p y w ^ 2 := by
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (bondTwoPointL2 G hw)
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  refine hnorm.trans (tsum_congr fun y ↦ ?_)
  rw [bondTwoPointL2_apply, Real.rpow_two, Real.norm_of_nonneg (bondTwoPoint_nonneg G p y w)]

/-- Squared $\ell^2$-norm bound $\|B \mathbf{1}_w\|_2^2 \le Q_{G, p}^{\mathbb{R}}(w, w)$ under the
bond triangle condition at `w`. -/
theorem norm_sq_bondTwoPointL2_le {p : unitInterval} {w : V} (hw : HasBondTriangleAt G p w) :
    ‖bondTwoPointL2 G hw‖ ^ 2 ≤ bondTriangleReal G p w w := by
  rw [norm_sq_bondTwoPointL2 G hw, bondTriangleReal_def]
  have hlt : (∑' y : V, ENNReal.ofReal (G.bondTwoPoint p y w ^ 2)) < ⊤ :=
    (tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram G p w).trans_lt hw
  rw [← toReal_tsum_ofReal_eq_tsum (fun y ↦ sq_nonneg _) hlt]
  exact ENNReal.toReal_mono hw.ne (tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram G p w)

end BondTwoPointL2

end Papers.arxiv_0907_1959
