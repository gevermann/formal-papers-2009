module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gady Kozma, "The triangle and the open triangle", arXiv:0907.1959 (v1),
https://arxiv.org/abs/0907.1959v1. Original paper copyright (c) 2009 Gady Kozma, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_0907_1959.Defs
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Probability.Percolation.PhaseDichotomy

/-!
# Closed Graph Balls, the Open Triangle Condition, and FKG Comparison

Closed graph-metric balls $B_G(v, R)$, the open bond percolation triangle condition
$\lim_{R \to \infty} \sup_{w \notin B_G(v, R)} Q_{G, p}(v, w) = 0$, the FKG neighbor comparison
inequality proving that the open triangle condition implies the closed triangle condition on
connected locally finite countable graphs, and a sharpness counterexample on the infinite star
graph $K_{1, \infty}$.

## Main declarations

- `Papers.arxiv_0907_1959.closedBall`, `Papers.arxiv_0907_1959.finite_closedBall`,
  `Papers.arxiv_0907_1959.HasOpenBondTriangleAt`, `Papers.arxiv_0907_1959.HasOpenBondTriangle`,
  `Papers.arxiv_0907_1959.hasOpenBondTriangleAt_iff_forall_closedBall`,
  `Papers.arxiv_0907_1959.hasOpenBondTriangleAt_iff_real`,
  `Papers.arxiv_0907_1959.hasOpenBondTriangleAt_iff_forall_ball`,
  `Papers.arxiv_0907_1959.hasOpenBondTriangle_iff_exists_of_isVertexTransitive`: closed
  graph-metric balls, the extended-real open triangle condition, its real summability and open-ball
  characterizations, and vertex-transitivity invariance.
- `Papers.arxiv_0907_1959.pow_dist_mul_bondTwoPoint_le`,
  `Papers.arxiv_0907_1959.mul_bondTwoPoint_le_of_adj`,
  `Papers.arxiv_0907_1959.hasOpenBondTriangleAt_implies_hasBondTriangleAt`,
  `Papers.arxiv_0907_1959.hasOpenBondTriangle_implies_hasBondTriangle`,
  `Papers.arxiv_0907_1959.starGraph_none_open_not_closed_half`: FKG neighbor comparison
  inequality, proof that the open triangle condition implies the closed triangle condition on
  connected locally finite countable graphs, and a sharpness witness on $K_{1, \infty}$ over
  `Option ℕ` at $p = 1 / 2$ showing that local finiteness cannot be dropped.

## Source correspondence

`main.tex` (`arXiv:0907.1959v1`):
- Section 1 (open triangle condition, lines 65–69) and Section 2 (line 251): `closedBall`,
  `HasOpenBondTriangleAt`, `HasOpenBondTriangle`,
  `hasOpenBondTriangleAt_iff_forall_closedBall`, `hasOpenBondTriangleAt_iff_real`,
  `hasOpenBondTriangleAt_iff_forall_ball`, `hasOpenBondTriangle_iff_exists_of_isVertexTransitive`.
- Section 1 (open triangle implies closed triangle and FKG neighbor bound, lines 69–73):
  `pow_dist_mul_bondTwoPoint_le`, `mul_bondTwoPoint_le_of_adj`,
  `hasOpenBondTriangleAt_implies_hasBondTriangleAt`,
  `hasOpenBondTriangle_implies_hasBondTriangle`, `starGraph_none_open_not_closed_half`.
-/

@[expose] public section

namespace Papers.arxiv_0907_1959

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### 1. Closed graph balls $B(v, R)$ and the open triangle condition -/

section ClosedBall

variable {V W : Type*} (G : SimpleGraph V)

/-- Closed ball $B_G(c, r) = \{v \in V \mid \mathrm{edist}_G(v, c) \le r\}$ of radius
$r \in \mathbb{N}_\infty$ centered at vertex $c$ in the graph extended metric. -/
def closedBall (c : V) (r : ℕ∞) : Set V :=
  {v | G.edist v c ≤ r}

/-- Definitional expansion of `closedBall`. -/
theorem closedBall_def (c : V) (r : ℕ∞) :
    closedBall G c r = {v | G.edist v c ≤ r} := rfl

variable {G} {c v : V} {r r₁ r₂ : ℕ∞}

/-- Membership characterization of `closedBall`. -/
@[simp, grind =]
theorem mem_closedBall : v ∈ closedBall G c r ↔ G.edist v c ≤ r := Iff.rfl

/-- Symmetry of `closedBall` membership in center and point. -/
theorem mem_closedBall_comm : v ∈ closedBall G c r ↔ c ∈ closedBall G v r := by
  simp [edist_comm]

/-- Membership in `closedBall G c r` written with `G.edist c v ≤ r`. -/
theorem mem_closedBall_iff_edist_comm : v ∈ closedBall G c r ↔ G.edist c v ≤ r := by
  simp [edist_comm]

/-- Every vertex belongs to the closed ball centered at itself of any radius $r$. -/
theorem self_mem_closedBall (G : SimpleGraph V) (c : V) (r : ℕ∞) : c ∈ closedBall G c r := by
  simp

/-- The closed ball of radius $0$ around $c$ is the singleton $\{c\}$. -/
@[simp]
theorem closedBall_zero (G : SimpleGraph V) (c : V) : closedBall G c 0 = {c} := by
  ext u
  simp

/-- The closed ball of radius `⊤` around $c$ is all of $V$. -/
@[simp]
theorem closedBall_top (G : SimpleGraph V) (c : V) : closedBall G c ⊤ = Set.univ := by
  ext u
  simp

/-- Every open graph ball `G.ball c r` is contained in the closed graph ball `closedBall G c r`. -/
theorem ball_subset_closedBall (G : SimpleGraph V) (c : V) (r : ℕ∞) :
    G.ball c r ⊆ closedBall G c r :=
  fun _ hv ↦ mem_closedBall.mpr (mem_ball.mp hv).le

/-- Closed graph balls are monotone with respect to the radius. -/
@[gcongr]
theorem closedBall_mono (h : r₁ ≤ r₂) : closedBall G c r₁ ⊆ closedBall G c r₂ :=
  fun _ hv ↦ hv.trans h

/-- For a finite natural radius $r \in \mathbb{N}$, the closed ball `closedBall G c r` coincides
with the open ball `G.ball c (r + 1)` of radius $r + 1$. -/
theorem closedBall_eq_ball_add_one (G : SimpleGraph V) (c : V) (r : ℕ) :
    closedBall G c r = G.ball c ((r : ℕ∞) + 1) := by
  ext u
  simp [ENat.lt_add_one_iff (ENat.natCast_ne_top r)]

/-- Graph isomorphisms preserve closed-ball membership. -/
theorem iso_mem_closedBall_iff {H : SimpleGraph W} (e : G ≃g H) (c v : V) (r : ℕ∞) :
    e v ∈ closedBall H (e c) r ↔ v ∈ closedBall G c r := by
  simp

/-- In a locally finite graph, every closed ball of finite radius $R \in \mathbb{N}$ is finite. -/
theorem finite_closedBall (G : SimpleGraph V) [G.LocallyFinite] (c : V) :
    ∀ R : ℕ, (closedBall G c R).Finite
  | 0 => by simp
  | R + 1 => by
    have ih := finite_closedBall G c R
    refine (ih.union (ih.biUnion fun x _ ↦ Set.toFinite (G.neighborSet x))).subset fun u hu ↦ ?_
    rw [mem_closedBall] at hu
    rcases lt_or_eq_of_le hu with hlt | heq
    · rw [Nat.cast_add_one, ENat.lt_add_one_iff (ENat.natCast_ne_top R)] at hlt
      exact Or.inl hlt
    · obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe heq
      cases w with
      | nil => simp at hw
      | @cons _ x _ hadj rest =>
        simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hw
        refine Or.inr (Set.mem_biUnion ?_ hadj.symm)
        rw [mem_closedBall, ← hw]
        exact rest.edist_le

end ClosedBall

section OpenBondTriangleCondition

variable {V : Type*} (G : SimpleGraph V)

/-- Vertex-level open bond percolation triangle condition at `v` and parameter `p`, asserting that
$\sup_{w \notin B_G(v, R)} Q_{G, p}(v, w) \to 0$ in `ℝ≥0∞` as $R \to \infty$. -/
def HasOpenBondTriangleAt (p : unitInterval) (v : V) : Prop :=
  Tendsto (fun R : ℕ ↦ ⨆ w ∈ (closedBall G v R)ᶜ, bondTriangleDiagram G p v w) atTop (𝓝 0)

/-- Definitional expansion of `HasOpenBondTriangleAt`. -/
theorem hasOpenBondTriangleAt_def (p : unitInterval) (v : V) :
    HasOpenBondTriangleAt G p v =
      Tendsto (fun R : ℕ ↦ ⨆ w ∈ (closedBall G v R)ᶜ, bondTriangleDiagram G p v w) atTop (𝓝 0) :=
  rfl

/-- Logical characterization of `HasOpenBondTriangleAt`. -/
@[grind =]
theorem hasOpenBondTriangleAt_iff (p : unitInterval) (v : V) :
    HasOpenBondTriangleAt G p v ↔
      Tendsto (fun R : ℕ ↦ ⨆ w ∈ (closedBall G v R)ᶜ, bondTriangleDiagram G p v w) atTop (𝓝 0) :=
  Iff.rfl

/-- Graph-level open bond percolation triangle condition at parameter `p`, asserting that every
vertex `v` of `G` satisfies `HasOpenBondTriangleAt G p v`. -/
def HasOpenBondTriangle (p : unitInterval) : Prop :=
  ∀ v : V, HasOpenBondTriangleAt G p v

/-- Definitional expansion of `HasOpenBondTriangle`. -/
theorem hasOpenBondTriangle_def (p : unitInterval) :
    HasOpenBondTriangle G p = ∀ v : V, HasOpenBondTriangleAt G p v := rfl

/-- Logical characterization of `HasOpenBondTriangle`. -/
@[grind =]
theorem hasOpenBondTriangle_iff (p : unitInterval) :
    HasOpenBondTriangle G p ↔ ∀ v : V, HasOpenBondTriangleAt G p v := Iff.rfl

private lemma antitone_iSup_compl_closedBall (p : unitInterval) (v : V) :
    Antitone (fun R : ℕ ↦ ⨆ w ∈ (closedBall G v R)ᶜ, bondTriangleDiagram G p v w) :=
  fun _ _ hR ↦ biSup_mono (Set.compl_subset_compl.mpr (closedBall_mono (Nat.cast_le.mpr hR)))

/-- Quantitative `ℝ≥0∞` characterization of the open triangle condition at `v`: for every real
$\varepsilon > 0$ there exists $R \in \mathbb{N}$ such that $Q_{G, p}(v, w) \le \varepsilon$ for all
$w \notin B_G(v, R)$. -/
theorem hasOpenBondTriangleAt_iff_forall_closedBall (p : unitInterval) (v : V) :
    HasOpenBondTriangleAt G p v ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ w ∉ closedBall G v R,
        bondTriangleDiagram G p v w ≤ ENNReal.ofReal ε := by
  rw [hasOpenBondTriangleAt_iff, ENNReal.tendsto_atTop_zero]
  constructor
  · intro h ε hε
    obtain ⟨R, hR⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    exact ⟨R, fun w hw ↦ iSup₂_le_iff.mp (hR R le_rfl) w hw⟩
  · intro h δ hδ
    let δ' : ℝ≥0∞ := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'_ne_top : δ' ≠ ⊤ := (min_le_right δ 1).trans_lt ENNReal.one_lt_top |>.ne
    have hε : 0 < δ'.toReal := ENNReal.toReal_pos hδ'_pos.ne' hδ'_ne_top
    obtain ⟨R, hR⟩ := h δ'.toReal hε
    refine ⟨R, fun n hn ↦ (antitone_iSup_compl_closedBall G p v hn).trans ?_⟩
    refine (iSup₂_le hR).trans ?_
    rw [ENNReal.ofReal_toReal hδ'_ne_top]
    exact min_le_left δ 1

/-- Pointwise equivalence between $Q_{G, p}(v, w) \le \mathrm{ofReal}(\varepsilon)$ and real
summability with sum $\le \varepsilon$ when $0 \le \varepsilon$. -/
theorem bondTriangleDiagram_le_ofReal_iff {p : unitInterval} {v w : V} {ε : ℝ} (hε : 0 ≤ ε) :
    bondTriangleDiagram G p v w ≤ ENNReal.ofReal ε ↔
      Summable (fun xy : V × V ↦
        G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 w) ∧
      (∑' xy : V × V,
        G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 w) ≤ ε := by
  constructor
  · intro hle
    have hlt : bondTriangleDiagram G p v w < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
    refine ⟨(summable_bondTwoPoint_triple_iff G p v w).mpr hlt, ?_⟩
    rw [← bondTriangleReal_eq_tsum G hlt, bondTriangleReal_def, ← ENNReal.toReal_ofReal hε]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  · rintro ⟨hsum, htsum⟩
    have hnn : ∀ xy : V × V,
        0 ≤ G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 w :=
      fun xy ↦ mul_nonneg
        (mul_nonneg (bondTwoPoint_nonneg G p v xy.1) (bondTwoPoint_nonneg G p xy.1 xy.2))
        (bondTwoPoint_nonneg G p xy.2 w)
    rw [bondTriangleDiagram_eq_tsum_ofReal]
    exact (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm.trans_le (ENNReal.ofReal_le_ofReal htsum)

/-- Real-series characterization of the open triangle condition at `v`: for every $\varepsilon > 0$
there exists $R \in \mathbb{N}$ such that outside $B_G(v, R)$ the triple-product series is summable
and bounded above by $\varepsilon$. -/
theorem hasOpenBondTriangleAt_iff_real (p : unitInterval) (v : V) :
    HasOpenBondTriangleAt G p v ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ w ∉ closedBall G v R,
        Summable (fun xy : V × V ↦
          G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 w) ∧
        (∑' xy : V × V,
          G.bondTwoPoint p v xy.1 * G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 w) ≤ ε := by
  rw [hasOpenBondTriangleAt_iff_forall_closedBall]
  constructor
  · intro h ε hε
    obtain ⟨R, hR⟩ := h ε hε
    exact ⟨R, fun w hw ↦ (bondTriangleDiagram_le_ofReal_iff G hε.le).mp (hR w hw)⟩
  · intro h ε hε
    obtain ⟨R, hR⟩ := h ε hε
    exact ⟨R, fun w hw ↦ (bondTriangleDiagram_le_ofReal_iff G hε.le).mpr (hR w hw)⟩

/-- Equivalence of `HasOpenBondTriangleAt` with convergence to $0$ over open graph balls
`G.ball v R` (`edist < R`) instead of closed graph balls `closedBall G v R` (`edist ≤ R`). -/
theorem hasOpenBondTriangleAt_iff_tendsto_ball (p : unitInterval) (v : V) :
    HasOpenBondTriangleAt G p v ↔
      Tendsto (fun R : ℕ ↦ ⨆ w ∈ (G.ball v R)ᶜ, bondTriangleDiagram G p v w) atTop (𝓝 0) := by
  rw [hasOpenBondTriangleAt_iff,
    ← tendsto_add_atTop_iff_nat (f := fun R : ℕ ↦ ⨆ w ∈ (G.ball v R)ᶜ, bondTriangleDiagram G p v w)
      1]
  refine tendsto_congr fun R ↦ ?_
  rw [Nat.cast_add_one, ← closedBall_eq_ball_add_one G v R]

/-- Quantitative open-ball (`G.ball v R`) characterization of `HasOpenBondTriangleAt`. -/
theorem hasOpenBondTriangleAt_iff_forall_ball (p : unitInterval) (v : V) :
    HasOpenBondTriangleAt G p v ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ w ∉ G.ball v R,
        bondTriangleDiagram G p v w ≤ ENNReal.ofReal ε := by
  rw [hasOpenBondTriangleAt_iff_forall_closedBall]
  refine forall₂_congr fun ε _ ↦ ⟨fun ⟨R, hR⟩ ↦ ⟨R + 1, fun w hw ↦ hR w ?_⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, fun w hw ↦ hR w fun hmem ↦ hw (ball_subset_closedBall G v R hmem)⟩⟩
  rwa [closedBall_eq_ball_add_one G v R, ← Nat.cast_add_one]

end OpenBondTriangleCondition

section OpenBondTriangleIsoAndTransitive

variable {V W : Type*} [Countable V] [Countable W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve the exterior supremum of `bondTriangleDiagram` outside closed balls.
-/
theorem iSup_compl_closedBall_bondTriangleDiagram_iso (e : G ≃g H) (p : unitInterval)
    (v : V) (R : ℕ∞) :
    (⨆ w' ∈ (closedBall H (e v) R)ᶜ, bondTriangleDiagram H p (e v) w') =
      ⨆ w ∈ (closedBall G v R)ᶜ, bondTriangleDiagram G p v w := by
  simp only [Set.mem_compl_iff]
  exact (e.toEquiv.iSup_congr fun w ↦ iSup_congr_Prop
    (not_congr (iso_mem_closedBall_iff e v w R)) fun _ ↦ bondTriangleDiagram_iso e p v w).symm

/-- Graph isomorphisms preserve `HasOpenBondTriangleAt`. -/
theorem hasOpenBondTriangleAt_iso_iff (e : G ≃g H) (p : unitInterval) (v : V) :
    HasOpenBondTriangleAt H p (e v) ↔ HasOpenBondTriangleAt G p v := by
  simp only [hasOpenBondTriangleAt_iff, iSup_compl_closedBall_bondTriangleDiagram_iso e]

/-- Graph isomorphisms preserve `HasOpenBondTriangle`. -/
theorem hasOpenBondTriangle_iso_iff (e : G ≃g H) (p : unitInterval) :
    HasOpenBondTriangle H p ↔ HasOpenBondTriangle G p :=
  ⟨fun hH v ↦ (hasOpenBondTriangleAt_iso_iff e p v).mp (hH (e v)),
   fun hG w ↦ by simpa using (hasOpenBondTriangleAt_iso_iff e p (e.symm w)).mpr (hG (e.symm w))⟩

/-- On a countable vertex-transitive graph, `HasOpenBondTriangleAt` at `u` is equivalent to
`HasOpenBondTriangleAt` at `v`. -/
theorem hasOpenBondTriangleAt_iff_of_isVertexTransitive (hvt : G.IsVertexTransitive)
    (p : unitInterval) (u v : V) :
    HasOpenBondTriangleAt G p u ↔ HasOpenBondTriangleAt G p v := by
  obtain ⟨φ, rfl⟩ := hvt u v
  exact (hasOpenBondTriangleAt_iso_iff φ p u).symm

/-- On a countable vertex-transitive graph, `HasOpenBondTriangle G p` is equivalent to
`HasOpenBondTriangleAt G p v` at any chosen vertex `v`. -/
theorem hasOpenBondTriangle_iff_hasOpenBondTriangleAt_of_isVertexTransitive
    (hvt : G.IsVertexTransitive) (p : unitInterval) (v : V) :
    HasOpenBondTriangle G p ↔ HasOpenBondTriangleAt G p v :=
  ⟨fun hall ↦ hall v, fun hv u ↦ (hasOpenBondTriangleAt_iff_of_isVertexTransitive hvt p v u).mp hv⟩

/-- On a nonempty countable vertex-transitive graph, the universal (`HasOpenBondTriangle`) and
existential (`∃ v, HasOpenBondTriangleAt`) forms of the open triangle condition coincide. -/
theorem hasOpenBondTriangle_iff_exists_of_isVertexTransitive [Nonempty V]
    (hvt : G.IsVertexTransitive) (p : unitInterval) :
    HasOpenBondTriangle G p ↔ ∃ v : V, HasOpenBondTriangleAt G p v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨fun hall ↦ ⟨v₀, hall v₀⟩,
    fun ⟨u, hu⟩ v ↦ (hasOpenBondTriangleAt_iff_of_isVertexTransitive hvt p u v).mp hu⟩

end OpenBondTriangleIsoAndTransitive

/-! ### 2. FKG neighbor inequality, open-implies-closed, and $K_{1, \infty}$ sharpness -/

section FKGNeighborAndOpenImpliesClosed

variable {V : Type*} [Countable V] (G : SimpleGraph V)

/-- **FKG graph-distance comparison for two-point connectivity**: if $y$ reaches $y'$ in $G$, then
$p^{\mathrm{dist}_G(y, y')}\,\mathbb{P}_p(x \leftrightarrow y') \le
\mathbb{P}_p(x \leftrightarrow y)$. -/
theorem pow_dist_mul_bondTwoPoint_le (p : unitInterval) (x : V) {y y' : V}
    (h : G.Reachable y y') :
    (p : ℝ) ^ G.dist y y' * G.bondTwoPoint p x y' ≤ G.bondTwoPoint p x y := by
  calc
    (p : ℝ) ^ G.dist y y' * G.bondTwoPoint p x y'
      = G.bondTwoPoint p x y' * (p : ℝ) ^ G.dist y' y := by rw [mul_comm, dist_comm]
    _ ≤ G.bondTwoPoint p x y' * G.bondTwoPoint p y' y :=
        mul_le_mul_of_nonneg_left (G.pow_dist_le_bondTwoPoint p h.symm)
          (bondTwoPoint_nonneg G p x y')
    _ ≤ G.bondTwoPoint p x y := G.bondTwoPoint_mul_le p x y' y

/-- **FKG neighbor comparison for two-point connectivity**: if $y$ and $y'$ are adjacent in $G$,
then $p\,\mathbb{P}_p(x \leftrightarrow y') \le \mathbb{P}_p(x \leftrightarrow y)$. -/
theorem mul_bondTwoPoint_le_of_adj (p : unitInterval) (x : V) {y y' : V} (h : G.Adj y y') :
    (p : ℝ) * G.bondTwoPoint p x y' ≤ G.bondTwoPoint p x y := by
  simpa [dist_eq_one_iff_adj.mpr h] using pow_dist_mul_bondTwoPoint_le G p x h.reachable

/-- Graph-distance lower comparison for the extended-real triangle diagram kernel: if $w$ reaches
$w'$ in $G$, then $\mathrm{ofReal}(p^{\mathrm{dist}_G(w, w')})\,Q_{G, p}(v, w') \le Q_{G, p}(v, w)$.
-/
theorem ofReal_pow_dist_mul_bondTriangleDiagram_le (p : unitInterval) (v : V) {w w' : V}
    (h : G.Reachable w w') :
    ENNReal.ofReal ((p : ℝ) ^ G.dist w w') * bondTriangleDiagram G p v w' ≤
      bondTriangleDiagram G p v w := by
  rw [bondTriangleDiagram_eq_tsum_prod, bondTriangleDiagram_eq_tsum_prod,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun xy ↦ ?_
  calc
    ENNReal.ofReal ((p : ℝ) ^ G.dist w w') *
        (ENNReal.ofReal (G.bondTwoPoint p v xy.1) * ENNReal.ofReal (G.bondTwoPoint p xy.1 xy.2) *
          ENNReal.ofReal (G.bondTwoPoint p xy.2 w'))
      = ENNReal.ofReal (G.bondTwoPoint p v xy.1) * ENNReal.ofReal (G.bondTwoPoint p xy.1 xy.2) *
          (ENNReal.ofReal ((p : ℝ) ^ G.dist w w') * ENNReal.ofReal (G.bondTwoPoint p xy.2 w')) := by
        ring
    _ = ENNReal.ofReal (G.bondTwoPoint p v xy.1) * ENNReal.ofReal (G.bondTwoPoint p xy.1 xy.2) *
          ENNReal.ofReal ((p : ℝ) ^ G.dist w w' * G.bondTwoPoint p xy.2 w') := by
        rw [← ENNReal.ofReal_mul (pow_nonneg p.2.1 _)]
    _ ≤ ENNReal.ofReal (G.bondTwoPoint p v xy.1) * ENNReal.ofReal (G.bondTwoPoint p xy.1 xy.2) *
          ENNReal.ofReal (G.bondTwoPoint p xy.2 w) := by
        gcongr
        exact pow_dist_mul_bondTwoPoint_le G p xy.2 h

/-- **Open triangle condition implies closed triangle condition (vertex level)**: on a connected
locally finite countable graph $G$, if `G` satisfies the open bond triangle condition at `v`, then
`G` satisfies the closed bond triangle condition at `v`. -/
theorem hasOpenBondTriangleAt_implies_hasBondTriangleAt {G : SimpleGraph V} (hconn : G.Connected)
    [G.LocallyFinite] {p : unitInterval} {v : V} (hopen : HasOpenBondTriangleAt G p v) :
    HasBondTriangleAt G p v := by
  by_cases hp0 : p = 0
  · subst hp0
    exact hasBondTriangleAt_zero G v
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 fun h0 ↦ hp0 (Subtype.ext h0.symm)
    obtain ⟨R, hR⟩ := (hasOpenBondTriangleAt_iff_forall_closedBall G p v).mp hopen 1 zero_lt_one
    rcases ((closedBall G v R)ᶜ).eq_empty_or_nonempty with hempty | ⟨w, hw⟩
    · have huniv : closedBall G v R = Set.univ := Set.compl_empty_iff.mp hempty
      have hfin : Finite V := Set.finite_univ_iff.mp (huniv ▸ finite_closedBall G v R)
      exact hasBondTriangleAt_of_finite G p v
    · have hle : ENNReal.ofReal ((p : ℝ) ^ G.dist w v) * bondTriangleDiagram G p v v ≤ 1 := by
        simpa using (ofReal_pow_dist_mul_bondTriangleDiagram_le G p v (hconn w v)).trans (hR w hw)
      have hc_ne_zero : ENNReal.ofReal ((p : ℝ) ^ G.dist w v) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (pow_pos hp_pos _)).ne'
      rw [hasBondTriangleAt_iff_ne_top]
      intro htop
      rw [htop, ENNReal.mul_top hc_ne_zero] at hle
      exact absurd hle (by simp)

/-- **Open triangle condition implies closed triangle condition (graph level)**: on a connected
locally finite countable graph $G$, `HasOpenBondTriangle G p` implies `HasBondTriangle G p`. -/
theorem hasOpenBondTriangle_implies_hasBondTriangle {G : SimpleGraph V} (hconn : G.Connected)
    [G.LocallyFinite] {p : unitInterval} (hopen : HasOpenBondTriangle G p) :
    HasBondTriangle G p := by
  obtain ⟨v⟩ := hconn.nonempty
  exact ⟨v, hasOpenBondTriangleAt_implies_hasBondTriangleAt hconn (hopen v)⟩

end FKGNeighborAndOpenImpliesClosed

section StarGraphSharpness

/-- On the countably infinite star graph $K_{1, \infty}$ (`starGraph none` on `Option ℕ`), the
closed ball of radius $2$ around the center `none` is all of `Option ℕ`. -/
theorem starGraph_none_closedBall_two :
    closedBall (starGraph (none : Option ℕ)) none 2 = Set.univ := by
  ext u
  simp only [mem_closedBall, Set.mem_univ, iff_true]
  cases u with
  | none => simp
  | some n =>
    have hadj : (starGraph (none : Option ℕ)).Adj (some n) none :=
      starGraph_center_adj' nofun
    rw [edist_eq_one_iff_adj.mpr hadj]
    exact one_le_two

/-- The countably infinite star graph $K_{1, \infty}$ (`starGraph none` on `Option ℕ`) has an
infinite neighbor set at `none`, and therefore admits no `LocallyFinite` instance. -/
theorem starGraph_none_not_locallyFinite :
    IsEmpty (starGraph (none : Option ℕ)).LocallyFinite := by
  refine ⟨fun hloc ↦ ?_⟩
  refine Set.infinite_range_of_injective (Option.some_injective ℕ) ?_
  refine (Set.toFinite ((starGraph (none : Option ℕ)).neighborSet none)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact starGraph_center_adj nofun

/-- On $K_{1, \infty}$ (`starGraph none` on `Option ℕ`), the open bond triangle condition holds
vacuously at the center `none` for every $p \in [0, 1]$ because `closedBall none R = Set.univ` for
all $R \ge 2$. -/
theorem starGraph_none_hasOpenBondTriangleAt (p : unitInterval) :
    HasOpenBondTriangleAt (starGraph (none : Option ℕ)) p none := by
  rw [hasOpenBondTriangleAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  have huniv : closedBall (starGraph (none : Option ℕ)) none R = Set.univ :=
    Set.eq_univ_of_subset
      (closedBall_mono (by exact_mod_cast hR : (2 : ℕ∞) ≤ R))
      starGraph_none_closedBall_two
  simp [huniv]

/-- On $K_{1, \infty}$ (`starGraph none` on `Option ℕ`), the diagonal triangle diagram diverges
($Q(c, c) = \infty$) for every strictly positive bond probability $p > 0$. -/
theorem starGraph_none_bondTriangleDiagram_eq_top {p : unitInterval} (hp : 0 < (p : ℝ)) :
    bondTriangleDiagram (starGraph (none : Option ℕ)) p none none = ⊤ := by
  let G := starGraph (none : Option ℕ)
  refine top_unique ?_
  have hconst_top : (∑' _ : ℕ, ENNReal.ofReal ((p : ℝ) ^ 2)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp)).ne'
  rw [← hconst_top]
  calc
    (∑' _ : ℕ, ENNReal.ofReal ((p : ℝ) ^ 2))
      ≤ ∑' n : ℕ, ENNReal.ofReal (G.bondTwoPoint p (some n) none ^ 2) := by
        refine tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
        have hadj : G.Adj (some n) none := starGraph_center_adj' nofun
        have hbp : (p : ℝ) ≤ G.bondTwoPoint p (some n) none := by
          simpa [dist_eq_one_iff_adj.mpr hadj] using G.pow_dist_le_bondTwoPoint p hadj.reachable
        exact pow_le_pow_left₀ hp.le hbp 2
    _ ≤ ∑' y : Option ℕ, ENNReal.ofReal (G.bondTwoPoint p y none ^ 2) :=
        tsum_comp_le_tsum_of_injective (Option.some_injective ℕ)
          (fun y : Option ℕ ↦ ENNReal.ofReal (G.bondTwoPoint p y none ^ 2))
    _ ≤ bondTriangleDiagram G p none none :=
        tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram G p none

/-- **Sharpness of `[G.LocallyFinite]` in open-implies-closed**: on the connected countable infinite
star graph $K_{1, \infty}$ (`starGraph none` over `Option ℕ`) at $p = 1 / 2$, `closedBall none 2 =
Set.univ` so the open bond triangle condition holds at `none`, whereas the closed bond triangle
condition fails ($Q_{G, 1/2}(\mathrm{none}, \mathrm{none}) = \infty$). -/
theorem starGraph_none_open_not_closed_half :
    let G := starGraph (none : Option ℕ)
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    G.Connected ∧ IsEmpty G.LocallyFinite ∧ closedBall G none 2 = Set.univ ∧
      HasOpenBondTriangleAt G half none ∧ bondTriangleDiagram G half none none = ⊤ ∧
      ¬ HasBondTriangleAt G half none := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have htop : bondTriangleDiagram (starGraph (none : Option ℕ)) half none none = ⊤ :=
    starGraph_none_bondTriangleDiagram_eq_top (by norm_num [half])
  refine ⟨connected_starGraph none, starGraph_none_not_locallyFinite, starGraph_none_closedBall_two,
    starGraph_none_hasOpenBondTriangleAt half, htop, ?_⟩
  rw [hasBondTriangleAt_iff, htop]
  exact lt_irrefl ⊤

end StarGraphSharpness

end Papers.arxiv_0907_1959
