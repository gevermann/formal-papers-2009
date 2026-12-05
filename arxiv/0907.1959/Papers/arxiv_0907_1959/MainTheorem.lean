module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gady Kozma, "The triangle and the open triangle", arXiv:0907.1959 (v1),
https://arxiv.org/abs/0907.1959v1. Original paper copyright (c) 2009 Gady Kozma, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_0907_1959.ClusterOperator
public import Papers.arxiv_0907_1959.OpenTriangle
public import Papers.arxiv_0907_1959.OperatorSqrt

/-!
# Kozma's Theorem: The Triangle Condition Implies the Open Triangle Condition

Complete proof of the main theorem of Gady Kozma, *The triangle and the open triangle*
(`arXiv:0907.1959v1`): on every countable connected vertex-transitive graph $G$, the bond
percolation triangle condition at $p \in [0, 1]$ implies the open bond percolation triangle
condition at $p$.

## Main declarations

- `Papers.arxiv_0907_1959.clusterCardSqrtOp`,
  `Papers.arxiv_0907_1959.clusterCardSqrtOp_isPositive`,
  `Papers.arxiv_0907_1959.clusterCardSqrtOp_sq`,
  `Papers.arxiv_0907_1959.clusterCardSqrtOp_commute_l2Isometry`,
  `Papers.arxiv_0907_1959.l2Isometry_bondTwoPointL2`,
  `Papers.arxiv_0907_1959.clusterCardSqrtOp_bondTwoPointL2_iso`: positive square-root
  operators $S_n = \sqrt{B_n}$ on $\ell^2(V)$ and their equivariance under graph automorphisms.
- `Papers.arxiv_0907_1959.bondTriangleFiniteDiagram`,
  `Papers.arxiv_0907_1959.bondTriangleInfDiagram`,
  `Papers.arxiv_0907_1959.bondTriangleDiagram_eq_finite_add_inf`,
  `Papers.arxiv_0907_1959.ofReal_inner_clusterCardSqrtOp_eq`,
  `Papers.arxiv_0907_1959.summable_norm_sq_clusterCardSqrtOp`,
  `Papers.arxiv_0907_1959.bondTriangleFiniteDiagram_toReal_eq_tsum`,
  `Papers.arxiv_0907_1959.exists_radius_bondTriangleFiniteDiagram_toReal_le`: decomposition of
  $Q(v, w)$ into finite-cluster and infinite-cluster contributions, the $\ell^2$ quadratic-form
  identity $Q^{\mathrm{fin}}(v, w) = \sum_{n=1}^\infty \langle S_n B\mathbf{1}_v,
  S_n B\mathbf{1}_w \rangle$, and the finite-cluster exterior decay bound.
- `Papers.arxiv_0907_1959.finset_double_sum_bondInfTwoPoint_nonneg`,
  `Papers.arxiv_0907_1959.finset_double_sum_bondInfTwoPoint_cauchy_schwarz`,
  `Papers.arxiv_0907_1959.exists_radius_bondTriangleInfDiagram_toReal_le`: Aizenman–Newman
  positivity and Cauchy–Schwarz for the infinite-cluster two-point kernel $B_\infty(x, y)$ and the
  infinite-cluster exterior decay bound.
- `Papers.arxiv_0907_1959.hasOpenBondTriangleAt_of_hasBondTriangleAt`,
  `Papers.arxiv_0907_1959.hasOpenBondTriangle_of_hasBondTriangle`,
  `Papers.arxiv_0907_1959.hasBondTriangle_iff_hasOpenBondTriangle`,
  `Papers.arxiv_0907_1959.hasOpenBondTriangle_zero_of_isVertexTransitive`: vertex-level and
  graph-level forms of Kozma's main theorem, the equivalence of closed and open triangle
  conditions on locally finite countable connected vertex-transitive graphs, and concrete
  instantiation at $p = 0$.

## Source correspondence

`main.tex` (`arXiv:0907.1959v1`):
- Section 2 ($S_n = \sqrt{B_n}$, lines 216–223): `clusterCardSqrtOp`,
  `clusterCardSqrtOp_isPositive`, `clusterCardSqrtOp_sq`, `clusterCardSqrtOp_commute_l2Isometry`,
  `l2Isometry_bondTwoPointL2`, `clusterCardSqrtOp_bondTwoPointL2_iso`.
- Section 2 (eqs. (8)–(14), lines 190–252): `bondTriangleFiniteDiagram`,
  `bondTriangleInfDiagram`, `bondTriangleDiagram_eq_finite_add_inf`,
  `ofReal_inner_clusterCardSqrtOp_eq`, `summable_norm_sq_clusterCardSqrtOp`,
  `bondTriangleFiniteDiagram_toReal_eq_tsum`, `exists_radius_bondTriangleFiniteDiagram_toReal_le`,
  `exists_radius_bondTriangleInfDiagram_toReal_le`.
- Section 1 (unnumbered Theorem, lines 78–82): `hasOpenBondTriangleAt_of_hasBondTriangleAt`,
  `hasOpenBondTriangle_of_hasBondTriangle`, `hasBondTriangle_iff_hasOpenBondTriangle`,
  `hasOpenBondTriangle_zero_of_isVertexTransitive`.
-/

public section

namespace Papers.arxiv_0907_1959

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct InnerProductSpace Topology

section PrivateHelpers

private lemma summable_of_tsum_ofReal_lt_top {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hlt : (∑' a, ENNReal.ofReal (f a)) < ⊤) : Summable f := by
  have hnn : Summable (fun a ↦ (f a).toNNReal) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]; exact hlt.ne
  exact (NNReal.summable_coe.mpr hnn).congr fun a ↦ Real.coe_toNNReal (f a) (hf a)

private lemma toReal_tsum_ofReal_eq {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hlt : (∑' a, ENNReal.ofReal (f a)) < ⊤) :
    (∑' a, ENNReal.ofReal (f a)).toReal = ∑' a, f a := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hf (summable_of_tsum_ofReal_lt_top hf hlt),
    ENNReal.toReal_ofReal (tsum_nonneg hf)]

private lemma summable_lp_sq {V : Type*} (u : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun y : V ↦ (u y) ^ 2) :=
  ((lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun _ ↦ by simp

private lemma summable_bondTwoPoint_sq {V : Type*} {G : SimpleGraph V}
    {p : unitInterval} {x : V} (hx : HasBondTriangleAt G p x) :
    Summable (fun y : V ↦ G.bondTwoPoint p x y ^ 2) :=
  (summable_lp_sq (bondTwoPointL2 G hx)).congr fun y ↦ by
    rw [bondTwoPointL2_apply, bondTwoPoint_symm G p y x]

private lemma exists_finset_sdiff_sum_le {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hsum : Summable f) {η : ℝ} (hη : 0 < η) :
    ∃ S₀ : Finset α, ∀ U : Finset α, ∑ a ∈ U \ S₀, f a ≤ η := by
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum.hasSum η hη)
  refine ⟨S₀, fun U ↦ ?_⟩
  have hd := hS₀ S₀ le_rfl
  rw [Real.dist_eq, abs_lt] at hd
  have hunion : ∑ a ∈ (U \ S₀) ∪ S₀, f a = ∑ a ∈ U \ S₀, f a + ∑ a ∈ S₀, f a :=
    Finset.sum_union Finset.sdiff_disjoint
  have hle : ∑ a ∈ (U \ S₀) ∪ S₀, f a ≤ ∑' a, f a := hsum.sum_le_tsum _ fun a _ ↦ hf a
  linarith [hd.1]

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end PrivateHelpers

/-! ### 1. Positive square-root operators $S_n = \sqrt{B_n}$ and automorphism equivariance -/

section ClusterCardSqrt

/-- Positive self-adjoint square root operator $S_n = \sqrt{B_n}$ on $\ell^2(V)$ associated with
the cluster-size restricted bond percolation operator $B_n$. -/
@[expose] noncomputable def clusterCardSqrtOp {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (n : ℕ) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  posOpSqrt (clusterCardOp G p n)

/-- Definitional expansion of `clusterCardSqrtOp`. -/
theorem clusterCardSqrtOp_def {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (n : ℕ) :
    clusterCardSqrtOp G p n = posOpSqrt (clusterCardOp G p n) := rfl

/-- `clusterCardSqrtOp G p n` is a positive bounded operator on $\ell^2(V)$. -/
theorem clusterCardSqrtOp_isPositive {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (n : ℕ) :
    (clusterCardSqrtOp G p n).IsPositive := by
  rw [clusterCardSqrtOp_def]; exact posOpSqrt_isPositive (clusterCardOp G p n)

/-- Squaring `clusterCardSqrtOp G p n` recovers `clusterCardOp G p n`: $S_n^2 = B_n$. -/
theorem clusterCardSqrtOp_sq {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (n : ℕ) :
    clusterCardSqrtOp G p n ^ 2 = clusterCardOp G p n := by
  rw [clusterCardSqrtOp_def]; exact posOpSqrt_sq (isPositive_clusterCardOp G p n)

/-- Over a countable vertex set $V$, $S_n = \sqrt{B_n}$ commutes with the unitary isometry
`l2Isometry φ` induced by any graph automorphism `φ : G ≃g G`. -/
theorem clusterCardSqrtOp_commute_l2Isometry {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (n : ℕ) (φ : G ≃g G) :
    Commute (clusterCardSqrtOp G p n)
      (l2Isometry φ : lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) := by
  rw [clusterCardSqrtOp_def]
  exact posOpSqrt_commute (isPositive_clusterCardOp G p n)
    (clusterCardOp_commute_l2Isometry G p n φ)

private lemma iso_bondTwoPoint_eq {V : Type*} [Countable V] {G : SimpleGraph V}
    (φ : G ≃g G) (p : unitInterval) (u v : V) :
    G.bondTwoPoint p (φ u) (φ v) = G.bondTwoPoint p u v := by
  rw [bondTwoPoint_eq_tsum_add_inf, bondTwoPoint_eq_tsum_add_inf,
    bondInfTwoPoint_iso φ p u v]
  congr 1; exact tsum_congr fun n ↦ bondClusterTwoPoint_iso φ p (n + 1) u v

/-- A graph automorphism `φ : G ≃g G` maps the two-point column vector $B \mathbf{1}_v$ to
$B \mathbf{1}_{\varphi(v)}$. -/
theorem l2Isometry_bondTwoPointL2 {V : Type*} [Countable V] {G : SimpleGraph V}
    (φ : G ≃g G) {p : unitInterval} {v : V} (hv : HasBondTriangleAt G p v) :
    l2Isometry φ (bondTwoPointL2 G hv) =
      bondTwoPointL2 G ((hasBondTriangleAt_iso_iff φ p v).mpr hv) := by
  ext u
  rw [l2Isometry_apply, bondTwoPointL2_apply, bondTwoPointL2_apply]
  have hiso := iso_bondTwoPoint_eq φ p (φ.symm u) v
  simpa only [φ.apply_symm_apply] using hiso.symm

/-- Automorphism equivariance of $S_n B \mathbf{1}_v$: if $\varphi \in \mathrm{Aut}(G)$ sends $v$
to $w$, then $S_n B \mathbf{1}_w = \Phi_\varphi (S_n B \mathbf{1}_v)$. -/
theorem clusterCardSqrtOp_bondTwoPointL2_iso {V : Type*} [Countable V] {G : SimpleGraph V}
    (φ : G ≃g G) {p : unitInterval} (n : ℕ) {v w : V}
    (hv : HasBondTriangleAt G p v) (hw : HasBondTriangleAt G p w) (hφ : φ v = w) :
    clusterCardSqrtOp G p n (bondTwoPointL2 G hw) =
      l2Isometry φ (clusterCardSqrtOp G p n (bondTwoPointL2 G hv)) := by
  subst hφ
  rw [(l2Isometry_bondTwoPointL2 φ hv).symm]
  exact congrArg (fun T : lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 ↦
    T (bondTwoPointL2 G hv)) (clusterCardSqrtOp_commute_l2Isometry G p n φ)

/-- If $\varphi \in \mathrm{Aut}(G)$ sends $v$ to $w$, then
$\|S_n B \mathbf{1}_w\|_2 = \|S_n B \mathbf{1}_v\|_2$. -/
theorem norm_clusterCardSqrtOp_bondTwoPointL2_eq {V : Type*} [Countable V] {G : SimpleGraph V}
    (φ : G ≃g G) {p : unitInterval} (n : ℕ) {v w : V}
    (hv : HasBondTriangleAt G p v) (hw : HasBondTriangleAt G p w) (hφ : φ v = w) :
    ‖clusterCardSqrtOp G p n (bondTwoPointL2 G hw)‖ =
      ‖clusterCardSqrtOp G p n (bondTwoPointL2 G hv)‖ := by
  rw [clusterCardSqrtOp_bondTwoPointL2_iso φ n hv hw hφ, (l2Isometry φ).norm_map]

/-- If $\varphi \in \mathrm{Aut}(G)$ sends $v$ to $w$, then
$\langle S_n B \mathbf{1}_v, S_n B \mathbf{1}_w \rangle =
\langle \Phi_\varphi S_n B \mathbf{1}_v, S_n B \mathbf{1}_v \rangle$. -/
theorem inner_clusterCardSqrtOp_bondTwoPointL2_eq {V : Type*} [Countable V] {G : SimpleGraph V}
    (φ : G ≃g G) {p : unitInterval} (n : ℕ) {v w : V}
    (hv : HasBondTriangleAt G p v) (hw : HasBondTriangleAt G p w) (hφ : φ v = w) :
    ⟪clusterCardSqrtOp G p n (bondTwoPointL2 G hv),
      clusterCardSqrtOp G p n (bondTwoPointL2 G hw)⟫_ℝ =
    ⟪l2Isometry φ (clusterCardSqrtOp G p n (bondTwoPointL2 G hv)),
      clusterCardSqrtOp G p n (bondTwoPointL2 G hv)⟫_ℝ := by
  rw [clusterCardSqrtOp_bondTwoPointL2_iso φ n hv hw hφ, real_inner_comm]

end ClusterCardSqrt

/-! ### 2. Quadratic-form series `eq:QSBSB`, `eq:sumSnB`, and finite-cluster tail bound -/

section FiniteClusterSeries

/-- Finite-cluster contribution to the extended-real triangle diagram kernel:
$Q_{G, p}^{\mathrm{fin}}(v, w) = \sum_{(x, y) \in V \times V}
B(v, x)\left(\sum_{n=1}^\infty B_n(x, y)\right) B(y, w) \in [0, \infty]$. -/
@[expose] noncomputable def bondTriangleFiniteDiagram {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (v w : V) : ℝ≥0∞ :=
  ∑' xy : V × V,
    ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
      (∑' n : ℕ, ENNReal.ofReal (bondClusterTwoPoint G p (n + 1) xy.1 xy.2)) *
      ENNReal.ofReal (G.bondTwoPoint p xy.2 w)

/-- Definitional expansion of `bondTriangleFiniteDiagram`. -/
theorem bondTriangleFiniteDiagram_def {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (v w : V) :
    bondTriangleFiniteDiagram G p v w =
      ∑' xy : V × V,
        ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
          (∑' n : ℕ, ENNReal.ofReal (bondClusterTwoPoint G p (n + 1) xy.1 xy.2)) *
          ENNReal.ofReal (G.bondTwoPoint p xy.2 w) := rfl

/-- Infinite-cluster contribution to the extended-real triangle diagram kernel:
$Q_{G, p}^{\infty}(v, w) = \sum_{(x, y) \in V \times V}
B(v, x)\,B_\infty(x, y)\,B(y, w) \in [0, \infty]$. -/
@[expose] noncomputable def bondTriangleInfDiagram {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (v w : V) : ℝ≥0∞ :=
  ∑' xy : V × V,
    ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
      ENNReal.ofReal (bondInfTwoPoint G p xy.1 xy.2) *
      ENNReal.ofReal (G.bondTwoPoint p xy.2 w)

/-- Definitional expansion of `bondTriangleInfDiagram`. -/
theorem bondTriangleInfDiagram_def {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (v w : V) :
    bondTriangleInfDiagram G p v w =
      ∑' xy : V × V,
        ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
          ENNReal.ofReal (bondInfTwoPoint G p xy.1 xy.2) *
          ENNReal.ofReal (G.bondTwoPoint p xy.2 w) := rfl

/-- Exact decomposition of the triangle diagram kernel into finite-cluster and infinite-cluster
contributions over countable $V$. -/
theorem bondTriangleDiagram_eq_finite_add_inf {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (v w : V) :
    bondTriangleDiagram G p v w =
      bondTriangleFiniteDiagram G p v w + bondTriangleInfDiagram G p v w := by
  rw [bondTriangleDiagram_eq_tsum_prod, bondTriangleFiniteDiagram_def,
    bondTriangleInfDiagram_def, ← tsum_add]
  refine tsum_congr fun xy ↦ ?_
  have hnn : ∀ n : ℕ, 0 ≤ bondClusterTwoPoint G p (n + 1) xy.1 xy.2 :=
    fun n ↦ bondClusterTwoPoint_nonneg G p (n + 1) xy.1 xy.2
  rw [bondTwoPoint_eq_tsum_add_inf G p xy.1 xy.2,
    ENNReal.ofReal_add (tsum_nonneg hnn) (bondInfTwoPoint_nonneg G p xy.1 xy.2),
    ENNReal.ofReal_tsum_of_nonneg hnn (hasSum_bondClusterTwoPoint G p xy.1 xy.2).summable]
  ring

private lemma bondTriangleFiniteDiagram_le_bondTriangleDiagram {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (v w : V) :
    bondTriangleFiniteDiagram G p v w ≤ bondTriangleDiagram G p v w := by
  rw [bondTriangleDiagram_eq_finite_add_inf]; exact le_self_add

private lemma bondTriangleInfDiagram_le_bondTriangleDiagram {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (v w : V) :
    bondTriangleInfDiagram G p v w ≤ bondTriangleDiagram G p v w := by
  rw [bondTriangleDiagram_eq_finite_add_inf]; exact le_add_self

private lemma inner_clusterCardSqrtOp_bondTwoPointL2_nonneg {V : Type*} [Countable V]
    {G : SimpleGraph V} {p : unitInterval} (n : ℕ)
    {v w : V} (hv : HasBondTriangleAt G p v) (hw : HasBondTriangleAt G p w) :
    0 ≤ ⟪clusterCardSqrtOp G p n (bondTwoPointL2 G hv),
      clusterCardSqrtOp G p n (bondTwoPointL2 G hw)⟫_ℝ := by
  rw [clusterCardSqrtOp_def, inner_posOpSqrt_self (isPositive_clusterCardOp G p n),
    lp.inner_eq_tsum]
  refine tsum_nonneg fun y ↦ ?_
  simp only [RCLike.inner_apply, RCLike.conj_to_real, clusterCardOp_apply, bondTwoPointL2_apply]
  exact mul_nonneg (bondTwoPoint_nonneg G p y w)
    (tsum_nonneg fun x ↦ mul_nonneg (bondClusterTwoPoint_nonneg G p n y x)
      (bondTwoPoint_nonneg G p x v))

/-- Single-cluster quadratic-form identity in `ℝ≥0∞`:
$\mathrm{ofReal}\langle S_n B\mathbf{1}_v, S_n B\mathbf{1}_w \rangle =
\sum_{(x, y) \in V \times V} B(v, x)\,B_n(x, y)\,B(y, w)$. -/
theorem ofReal_inner_clusterCardSqrtOp_eq {V : Type*} [Countable V] {G : SimpleGraph V}
    {p : unitInterval} (n : ℕ) {v w : V}
    (hv : HasBondTriangleAt G p v) (hw : HasBondTriangleAt G p w) :
    ENNReal.ofReal ⟪clusterCardSqrtOp G p n (bondTwoPointL2 G hv),
      clusterCardSqrtOp G p n (bondTwoPointL2 G hw)⟫_ℝ =
      ∑' xy : V × V,
        ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
          ENNReal.ofReal (bondClusterTwoPoint G p n xy.1 xy.2) *
          ENNReal.ofReal (G.bondTwoPoint p xy.2 w) := by
  rw [clusterCardSqrtOp_def, inner_posOpSqrt_self (isPositive_clusterCardOp G p n),
    lp.inner_eq_tsum]
  have hrow_sum : ∀ y : V, Summable (fun x : V ↦
      G.bondTwoPoint p v x * bondClusterTwoPoint G p n x y * G.bondTwoPoint p y w) := fun y ↦
    Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (mul_nonneg (bondTwoPoint_nonneg G p v x)
        (bondClusterTwoPoint_nonneg G p n x y)) (bondTwoPoint_nonneg G p y w))
      (fun x ↦ by
        rw [bondClusterTwoPoint_symm G p n x y]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (bondClusterTwoPoint_nonneg G p n y x)
            (bondTwoPoint_le_one G p v x)) (bondTwoPoint_nonneg G p y w))
      ((summable_bondClusterTwoPoint G p n y).mul_right (G.bondTwoPoint p y w))
  have houter_sum : Summable (fun y : V ↦
      ⟪(clusterCardOp G p n (bondTwoPointL2 G hv) : V → ℝ) y,
        (bondTwoPointL2 G hw : V → ℝ) y⟫_ℝ) := by
    refine Summable.of_norm_bounded
      (((summable_lp_sq (clusterCardOp G p n (bondTwoPointL2 G hv))).add
        (summable_lp_sq (bondTwoPointL2 G hw))).div_const 2) fun y ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Real.norm_eq_abs, abs_mul]
    linarith [sq_nonneg (|(bondTwoPointL2 G hw : V → ℝ) y| -
      |(clusterCardOp G p n (bondTwoPointL2 G hv) : V → ℝ) y|),
      sq_abs ((bondTwoPointL2 G hw : V → ℝ) y),
      sq_abs ((clusterCardOp G p n (bondTwoPointL2 G hv) : V → ℝ) y)]
  have houter_nn : ∀ y : V, 0 ≤ ⟪(clusterCardOp G p n (bondTwoPointL2 G hv) : V → ℝ) y,
      (bondTwoPointL2 G hw : V → ℝ) y⟫_ℝ := fun y ↦ by
    simp only [RCLike.inner_apply, RCLike.conj_to_real, clusterCardOp_apply, bondTwoPointL2_apply]
    exact mul_nonneg (bondTwoPoint_nonneg G p y w)
      (tsum_nonneg fun x ↦ mul_nonneg (bondClusterTwoPoint_nonneg G p n y x)
        (bondTwoPoint_nonneg G p x v))
  rw [ENNReal.ofReal_tsum_of_nonneg houter_nn houter_sum]
  have hyx :
      (∑' y : V, ENNReal.ofReal ⟪(clusterCardOp G p n (bondTwoPointL2 G hv) : V → ℝ) y,
        (bondTwoPointL2 G hw : V → ℝ) y⟫_ℝ) =
      ∑' y : V, ∑' x : V, ENNReal.ofReal (G.bondTwoPoint p v x) *
        ENNReal.ofReal (bondClusterTwoPoint G p n x y) * ENNReal.ofReal (G.bondTwoPoint p y w) := by
    refine tsum_congr fun y ↦ ?_
    have hterm : ⟪(clusterCardOp G p n (bondTwoPointL2 G hv) : V → ℝ) y,
        (bondTwoPointL2 G hw : V → ℝ) y⟫_ℝ =
        ∑' x : V, G.bondTwoPoint p v x * bondClusterTwoPoint G p n x y * G.bondTwoPoint p y w := by
      simp only [RCLike.inner_apply, RCLike.conj_to_real, clusterCardOp_apply, bondTwoPointL2_apply]
      rw [← tsum_mul_left]
      exact tsum_congr fun x ↦ by
        rw [bondClusterTwoPoint_symm G p n y x, bondTwoPoint_symm G p x v]; ring
    rw [hterm, ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (mul_nonneg (bondTwoPoint_nonneg G p v x)
        (bondClusterTwoPoint_nonneg G p n x y)) (bondTwoPoint_nonneg G p y w)) (hrow_sum y)]
    exact tsum_congr fun x ↦ by
      rw [ENNReal.ofReal_mul (mul_nonneg (bondTwoPoint_nonneg G p v x)
          (bondClusterTwoPoint_nonneg G p n x y)),
        ENNReal.ofReal_mul (bondTwoPoint_nonneg G p v x)]
  rw [hyx, tsum_comm]
  exact (tsum_prod' (f := fun xy : V × V ↦ ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
    ENNReal.ofReal (bondClusterTwoPoint G p n xy.1 xy.2) *
    ENNReal.ofReal (G.bondTwoPoint p xy.2 w))).symm

private lemma bondTriangleFiniteDiagram_eq_tsum_ofReal {V : Type*} [Countable V]
    {G : SimpleGraph V} {p : unitInterval}
    {v w : V} (hv : HasBondTriangleAt G p v) (hw : HasBondTriangleAt G p w) :
    bondTriangleFiniteDiagram G p v w =
      ∑' n : ℕ, ENNReal.ofReal ⟪clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv),
        clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hw)⟫_ℝ := by
  rw [bondTriangleFiniteDiagram_def]
  have h1 :
      (∑' xy : V × V, ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
        (∑' n : ℕ, ENNReal.ofReal (bondClusterTwoPoint G p (n + 1) xy.1 xy.2)) *
        ENNReal.ofReal (G.bondTwoPoint p xy.2 w)) =
      ∑' xy : V × V, ∑' n : ℕ, ENNReal.ofReal (G.bondTwoPoint p v xy.1) *
        ENNReal.ofReal (bondClusterTwoPoint G p (n + 1) xy.1 xy.2) *
        ENNReal.ofReal (G.bondTwoPoint p xy.2 w) :=
    tsum_congr fun _ ↦ by rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [h1, tsum_comm]
  exact tsum_congr fun n ↦ (ofReal_inner_clusterCardSqrtOp_eq (n + 1) hv hw).symm

/-- Convergence and bound (eq. (11)) of the squared $\ell^2$-norms of
$S_{n+1} B\mathbf{1}_v$:
$\sum_{n=0}^\infty \|S_{n+1} B\mathbf{1}_v\|_2^2 \le Q_{G, p}^{\mathbb{R}}(v, v)$. -/
theorem summable_norm_sq_clusterCardSqrtOp {V : Type*} [Countable V] {G : SimpleGraph V}
    {p : unitInterval} {v : V} (hv : HasBondTriangleAt G p v) :
    Summable (fun n : ℕ ↦ ‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv)‖ ^ 2) ∧
    (∑' n : ℕ, ‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv)‖ ^ 2) ≤
      bondTriangleReal G p v v := by
  have heq : (∑' n : ℕ, ENNReal.ofReal
      (‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv)‖ ^ 2)) =
      bondTriangleFiniteDiagram G p v v := by
    rw [bondTriangleFiniteDiagram_eq_tsum_ofReal hv hv]
    exact tsum_congr fun n ↦ by rw [real_inner_self_eq_norm_sq]
  have hlt : (∑' n : ℕ, ENNReal.ofReal
      (‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv)‖ ^ 2)) < ⊤ := by
    rw [heq]; exact (bondTriangleFiniteDiagram_le_bondTriangleDiagram G p v v).trans_lt hv
  refine ⟨summable_of_tsum_ofReal_lt_top (fun _ ↦ sq_nonneg _) hlt, ?_⟩
  rw [← toReal_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) hlt, heq, bondTriangleReal_def]
  exact ENNReal.toReal_mono hv.ne (bondTriangleFiniteDiagram_le_bondTriangleDiagram G p v v)

/-- Quadratic-form series identity (eq. (10)) for the finite-cluster triangle diagram:
$Q_{G, p}^{\mathrm{fin}}(v, w) < \infty$ and
$(Q_{G, p}^{\mathrm{fin}}(v, w)).\mathrm{toReal} =
\sum_{n=0}^\infty \langle S_{n+1} B\mathbf{1}_v, S_{n+1} B\mathbf{1}_w \rangle$. -/
theorem bondTriangleFiniteDiagram_toReal_eq_tsum {V : Type*} [Countable V] {G : SimpleGraph V}
    {p : unitInterval} {v w : V} (hv : HasBondTriangleAt G p v) (hw : HasBondTriangleAt G p w) :
    bondTriangleFiniteDiagram G p v w < ⊤ ∧
    (bondTriangleFiniteDiagram G p v w).toReal =
      ∑' n : ℕ, ⟪clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv),
        clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hw)⟫_ℝ := by
  let f : ℕ → ℝ := fun n ↦ ⟪clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv),
    clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hw)⟫_ℝ
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ inner_clusterCardSqrtOp_bondTwoPointL2_nonneg _ hv hw
  have hf_le : ∀ n : ℕ, f n ≤ (‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv)‖ ^ 2 +
      ‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hw)‖ ^ 2) / 2 := fun n ↦ by
    have hcs := real_inner_le_norm (clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv))
      (clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hw))
    linarith [sq_nonneg (‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv)‖ -
      ‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hw)‖)]
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn hf_le
    (((summable_norm_sq_clusterCardSqrtOp hv).1.add
      (summable_norm_sq_clusterCardSqrtOp hw).1).div_const 2)
  rw [bondTriangleFiniteDiagram_eq_tsum_ofReal hv hw, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum]
  exact ⟨ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (tsum_nonneg hf_nn)⟩

/-- **Finite-cluster exterior decay bound** (`main.tex`, lines 230–250): on a countable connected
vertex-transitive graph $G$ satisfying the bond triangle condition at $v$, for every
$\varepsilon > 0$ there exists $R_1 \in \mathbb{N}$ such that
$(Q_{G, p}^{\mathrm{fin}}(v, w)).\mathrm{toReal} \le \varepsilon / 2$ for all
$w \notin B_G(v, R_1)$. -/
theorem exists_radius_bondTriangleFiniteDiagram_toReal_le {V : Type*} [Countable V]
    {G : SimpleGraph V} (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {p : unitInterval} {v : V} (hv : HasBondTriangleAt G p v) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁ : ℕ, ∀ w ∉ closedBall G v R₁,
      (bondTriangleFiniteDiagram G p v w).toReal ≤ ε / 2 := by
  let a : ℕ → ℝ := fun n ↦ ‖clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv)‖ ^ 2
  have ha_sum : Summable a := (summable_norm_sq_clusterCardSqrtOp hv).1
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp ha_sum.hasSum (ε / 4) (by linarith))
  let N : ℕ := s₀.sup (fun k ↦ k + 1)
  have htail_lt : (∑' n : ℕ, a (n + N)) < ε / 4 := by
    have hdist := hs₀ (Finset.range N) fun k hk ↦
      Finset.mem_range.mpr (Finset.le_sup (f := fun k ↦ k + 1) hk)
    rw [Real.dist_eq, abs_lt] at hdist
    have hsplit := ha_sum.sum_add_tsum_nat_add N
    linarith [hdist.2]
  let δ : ℝ := ε / (4 * ((N : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose R_fn hR_fn using fun n : ℕ ↦
    exists_radius_abs_inner_l2Isometry_lt hconn
      (clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv)) v hδ
  refine ⟨(Finset.range N).sup R_fn, fun w hw ↦ ?_⟩
  have hw_edist : (((Finset.range N).sup R_fn : ℕ) : ℕ∞) < G.edist v w := by
    rw [mem_closedBall, SimpleGraph.edist_comm, not_le] at hw; exact hw
  obtain ⟨φ, hφ⟩ := hvt v w
  have hw_tri : HasBondTriangleAt G p w :=
    (hasBondTriangleAt_iff_of_isVertexTransitive hvt p v w).mp hv
  obtain ⟨hlt, htoReal⟩ := bondTriangleFiniteDiagram_toReal_eq_tsum hv hw_tri
  let c : ℕ → ℝ := fun n ↦ ⟪clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hv),
    clusterCardSqrtOp G p (n + 1) (bondTwoPointL2 G hw_tri)⟫_ℝ
  have hc_sum : Summable c := by
    rw [bondTriangleFiniteDiagram_eq_tsum_ofReal hv hw_tri] at hlt
    exact summable_of_tsum_ofReal_lt_top
      (fun _ ↦ inner_clusterCardSqrtOp_bondTwoPointL2_nonneg _ hv hw_tri) hlt
  have hhead : ∑ n ∈ Finset.range N, c n ≤ ε / 4 := by
    have hterm : ∀ n ∈ Finset.range N, c n ≤ δ := fun n hn ↦ by
      have hRn : (R_fn n : ℕ∞) < G.edist v w :=
        (Nat.cast_le.mpr (Finset.le_sup hn)).trans_lt hw_edist
      dsimp only [c]; rw [inner_clusterCardSqrtOp_bondTwoPointL2_eq φ (n + 1) hv hw_tri hφ]
      exact (le_abs_self _).trans ((hR_fn n).2 w hRn φ hφ).le
    calc
      ∑ n ∈ Finset.range N, c n ≤ ∑ _ ∈ Finset.range N, δ := Finset.sum_le_sum hterm
      _ ≤ ((N : ℝ) + 1) * δ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; nlinarith
      _ = ε / 4 := by
          dsimp only [δ]
          have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]
  have htail : (∑' n : ℕ, c (n + N)) ≤ ε / 4 := by
    have hle : ∀ n : ℕ, c (n + N) ≤ a (n + N) := fun n ↦
      (real_inner_le_norm _ _).trans_eq (by
        rw [norm_clusterCardSqrtOp_bondTwoPointL2_eq φ (n + N + 1) hv hw_tri hφ, ← sq])
    exact (Summable.tsum_le_tsum hle (hc_sum.comp_injective (add_left_injective N))
      (ha_sum.comp_injective (add_left_injective N))).trans htail_lt.le
  rw [htoReal, ← hc_sum.sum_add_tsum_nat_add N]; linarith

end FiniteClusterSeries

/-! ### 3. Infinite-cluster Aizenman–Newman Cauchy–Schwarz and exterior tail bound -/

section InfiniteClusterTail

private lemma finset_double_sum_inf_cluster_squares {V : Type*} (H : SimpleGraph V)
    (s : Finset V) (c : V → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y *
      @ite ℝ (H.Reachable x y ∧ {u : V | H.Reachable x u}.Infinite)
        (Classical.propDecidable _) 1 0 := by
  classical
  let ind : V → V → ℝ := fun x y ↦
    @ite ℝ (H.Reachable x y ∧ {u : V | H.Reachable x u}.Infinite)
      (Classical.propDecidable _) 1 0
  let block : V → Finset V := fun x ↦ s.filter (fun y ↦ H.Reachable x y)
  let P : Finset (Finset V) := s.image block
  have hblock_eq : ∀ {x₁ x₂ : V}, H.Reachable x₁ x₂ → block x₁ = block x₂ := by
    intro x₁ x₂ h12; ext y; simp only [block, Finset.mem_filter]
    exact and_congr_right fun _ ↦ ⟨h12.symm.trans, h12.trans⟩
  have hdisj : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hB
    exact hAB (hblock_eq ((Finset.mem_filter.mp hzA).2.trans (Finset.mem_filter.mp hzB).2.symm))
  have hbiUnion : P.biUnion id = s := by
    ext x; rw [Finset.mem_biUnion]
    refine ⟨?_, fun hx ↦ ⟨block x, Finset.mem_image_of_mem block hx,
      Finset.mem_filter.mpr ⟨hx, Reachable.refl x⟩⟩⟩
    rintro ⟨A, hA, hxA⟩; rw [id_eq] at hxA
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA; exact (Finset.mem_filter.mp hxA).1
  have hbi := Finset.sum_biUnion (f := fun x : V ↦ ∑ y ∈ s, c x * c y * ind x y) hdisj
  simp only [hbiUnion, id_eq] at hbi; rw [hbi]
  refine Finset.sum_nonneg fun A hA ↦ ?_
  obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hA
  have hrow : ∀ x ∈ block x₀, (∑ y ∈ s, c x * c y * ind x y) =
      if {u : V | H.Reachable x₀ u}.Infinite then ∑ y ∈ block x₀, c x * c y else 0 := by
    intro x hx
    have hx₀x : H.Reachable x₀ x := (Finset.mem_filter.mp hx).2
    have hcl : {u : V | H.Reachable x u} = {u : V | H.Reachable x₀ u} :=
      Set.ext fun _ ↦ ⟨hx₀x.trans, hx₀x.symm.trans⟩
    by_cases hinf : {u : V | H.Reachable x₀ u}.Infinite
    · rw [ite_eq_left hinf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : H.Reachable x₀ y
      · have hxy' : H.Reachable x y := hx₀x.symm.trans hxy
        simp only [ind, hcl, hxy, hxy', hinf, and_self, ↓reduceIte, mul_one]
      · have hxy' : ¬ H.Reachable x y := fun h ↦ hxy (hx₀x.trans h)
        simp only [ind, hxy, hxy', false_and, ↓reduceIte, mul_zero]
    · rw [ite_eq_right hinf]
      exact Finset.sum_eq_zero fun y _ ↦ by
        simp only [ind, hcl, hinf, and_false, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hrow]
  by_cases hinf : {u : V | H.Reachable x₀ u}.Infinite
  · simp only [hinf, ↓reduceIte]
    have hsq : ∑ x ∈ block x₀, ∑ y ∈ block x₀, c x * c y = (∑ x ∈ block x₀, c x) ^ 2 := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsq]; exact sq_nonneg _
  · simp [hinf]

/-- Finite-support Aizenman–Newman positivity for the infinite-cluster two-point kernel
$B_\infty(x, y)$ over countable $V$:
$\sum_{x, y \in s} f(x)\,f(y)\,B_\infty(x, y) \ge 0$. -/
theorem finset_double_sum_bondInfTwoPoint_nonneg {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (s : Finset V) (f : V → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, f x * f y * bondInfTwoPoint G p x y := by
  let E : V → V → Set (G.edgeSet → Bool) := fun x y ↦
    G.bondConnEvent x y ∩ G.bondInfClusterEvent x
  have hmeas : ∀ x y : V, MeasurableSet (E x y) :=
    fun x y ↦ (G.measurableSet_bondConnEvent x y).inter (G.measurableSet_bondInfClusterEvent x)
  have hint : ∑ x ∈ s, ∑ y ∈ s, f x * f y * bondInfTwoPoint G p x y =
      ∫ ω, (∑ x ∈ s, ∑ y ∈ s, f x * f y * (E x y).indicator (fun _ ↦ (1 : ℝ)) ω)
        ∂G.bondMeasure p := by
    have h1 : ∑ x ∈ s, ∑ y ∈ s, f x * f y * bondInfTwoPoint G p x y =
        ∑ x ∈ s, ∫ ω, (∑ y ∈ s, f x * f y * (E x y).indicator (fun _ ↦ (1 : ℝ)) ω)
          ∂G.bondMeasure p := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_finset_sum_real (G.bondMeasure p) s _ fun y _ ↦
        ((integrable_const (1 : ℝ)).indicator (hmeas x y)).const_mul _]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [integral_const_mul, bondInfTwoPoint_def]; congr 1
      exact (integral_indicator_one (hmeas x y)).symm
    rw [h1, integral_finset_sum_real (G.bondMeasure p) s _ fun x _ ↦
      integrable_finset_sum_real (G.bondMeasure p) s _ fun y _ ↦
        ((integrable_const (1 : ℝ)).indicator (hmeas x y)).const_mul _]
  rw [hint]
  refine integral_nonneg fun ω ↦
    (finset_double_sum_inf_cluster_squares (G.bondOpenGraph ω) s f).trans_eq ?_
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by congr 1

private lemma sq_le_mul_of_quad_nonneg {b c : ℝ} (a : ℝ) (hc : 0 ≤ c)
    (hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · subst hc0
    have hb0 : b = 0 := by
      by_contra hb
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
      have h := hquad (-(a + 1) / (2 * b))
      have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp [h2b]; ring
      linarith
    simp [hb0]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h := hquad (-b / c)
    have hcalc : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp [hc0]; ring
    have hmul : 0 ≤ c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) := mul_nonneg hc_pos.le h
    linarith

/-- Finite-support Cauchy–Schwarz inequality for the infinite-cluster two-point kernel
$B_\infty(x, y)$ over countable $V$. -/
theorem finset_double_sum_bondInfTwoPoint_cauchy_schwarz {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (s : Finset V) (f g : V → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, f x * g y * bondInfTwoPoint G p x y) ^ 2 ≤
      (∑ x ∈ s, ∑ y ∈ s, f x * f y * bondInfTwoPoint G p x y) *
        (∑ x ∈ s, ∑ y ∈ s, g x * g y * bondInfTwoPoint G p x y) := by
  let a : ℝ := ∑ x ∈ s, ∑ y ∈ s, f x * f y * bondInfTwoPoint G p x y
  let b : ℝ := ∑ x ∈ s, ∑ y ∈ s, f x * g y * bondInfTwoPoint G p x y
  let c : ℝ := ∑ x ∈ s, ∑ y ∈ s, g x * g y * bondInfTwoPoint G p x y
  refine sq_le_mul_of_quad_nonneg a (finset_double_sum_bondInfTwoPoint_nonneg G p s g) fun t ↦ ?_
  have hquad := finset_double_sum_bondInfTwoPoint_nonneg G p s (fun x ↦ f x + t * g x)
  have hexpand :
      (∑ x ∈ s, ∑ y ∈ s, (f x + t * g x) * (f y + t * g y) * bondInfTwoPoint G p x y) =
        a + 2 * t * b + t ^ 2 * c := by
    have h1 : (∑ x ∈ s, ∑ y ∈ s, (f x + t * g x) * (f y + t * g y) * bondInfTwoPoint G p x y) =
        a + t * (∑ x ∈ s, ∑ y ∈ s, f x * g y * bondInfTwoPoint G p x y) +
          t * (∑ x ∈ s, ∑ y ∈ s, g x * f y * bondInfTwoPoint G p x y) + t ^ 2 * c := by
      simp only [a, c, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    have hsymm : (∑ x ∈ s, ∑ y ∈ s, g x * f y * bondInfTwoPoint G p x y) = b := by
      dsimp only [b]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        rw [bondInfTwoPoint_symm G p x y]; ring
    rw [h1, hsymm]; dsimp only [b]; ring
  rwa [hexpand] at hquad

private lemma bondTriangleInfDiagram_eq_tsum_ofReal {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (v w : V) :
    bondTriangleInfDiagram G p v w = ∑' xy : V × V, ENNReal.ofReal
      (G.bondTwoPoint p v xy.1 * bondInfTwoPoint G p xy.1 xy.2 * G.bondTwoPoint p xy.2 w) := by
  rw [bondTriangleInfDiagram_def]
  exact tsum_congr fun xy ↦ by
    rw [ENNReal.ofReal_mul (mul_nonneg (bondTwoPoint_nonneg G p v xy.1)
        (bondInfTwoPoint_nonneg G p xy.1 xy.2)),
      ENNReal.ofReal_mul (bondTwoPoint_nonneg G p v xy.1)]

private lemma finset_sum_bondInfTwoPoint_diag_le {V : Type*} [Countable V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {p : unitInterval} {v : V} (hv : HasBondTriangleAt G p v)
    (z : V) (s : Finset V) :
    (∑ x ∈ s, ∑ y ∈ s, G.bondTwoPoint p x z * G.bondTwoPoint p y z *
      bondInfTwoPoint G p x y) ≤ bondTriangleReal G p v v + 1 := by
  have hdiag_lt : bondTriangleDiagram G p z z < ⊤ := by
    rw [bondTriangleDiagram_self_eq_of_isVertexTransitive hvt p z v]; exact hv
  have hlt : bondTriangleInfDiagram G p z z < ⊤ :=
    (bondTriangleInfDiagram_le_bondTriangleDiagram G p z z).trans_lt hdiag_lt
  rw [bondTriangleInfDiagram_eq_tsum_ofReal] at hlt
  have hnn : ∀ xy : V × V, 0 ≤ G.bondTwoPoint p z xy.1 * bondInfTwoPoint G p xy.1 xy.2 *
      G.bondTwoPoint p xy.2 z := fun xy ↦ mul_nonneg (mul_nonneg (bondTwoPoint_nonneg G p z xy.1)
    (bondInfTwoPoint_nonneg G p xy.1 xy.2)) (bondTwoPoint_nonneg G p xy.2 z)
  have hdiag : (bondTriangleInfDiagram G p z z).toReal ≤ bondTriangleReal G p v v := by
    rw [bondTriangleReal_def, ← bondTriangleDiagram_self_eq_of_isVertexTransitive hvt p z v]
    exact ENNReal.toReal_mono hdiag_lt.ne (bondTriangleInfDiagram_le_bondTriangleDiagram G p z z)
  calc
    ∑ x ∈ s, ∑ y ∈ s, G.bondTwoPoint p x z * G.bondTwoPoint p y z * bondInfTwoPoint G p x y
      = ∑ xy ∈ s ×ˢ s, G.bondTwoPoint p z xy.1 * bondInfTwoPoint G p xy.1 xy.2 *
          G.bondTwoPoint p xy.2 z := by
          rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
            rw [bondTwoPoint_symm G p z x]; ring
    _ ≤ ∑' xy : V × V, G.bondTwoPoint p z xy.1 * bondInfTwoPoint G p xy.1 xy.2 *
          G.bondTwoPoint p xy.2 z :=
          (summable_of_tsum_ofReal_lt_top hnn hlt).sum_le_tsum (s ×ˢ s) fun xy _ ↦ hnn xy
    _ = (bondTriangleInfDiagram G p z z).toReal := by
          rw [bondTriangleInfDiagram_eq_tsum_ofReal, toReal_tsum_ofReal_eq hnn hlt]
    _ ≤ bondTriangleReal G p v v + 1 := by linarith

private lemma exists_finset_inf_tail_bound {V : Type*} [Countable V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {p : unitInterval} {v : V} (hv : HasBondTriangleAt G p v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A₁ : Finset V, ∀ (z : V) (s : Finset V),
      ∑ x ∈ s, ∑ y ∈ s,
        @ite ℝ (x ∈ A₁) (Classical.propDecidable _) 0 (G.bondTwoPoint p v x) *
          G.bondTwoPoint p y z * bondInfTwoPoint G p x y ≤ ε / 6 := by
  classical
  let K : ℝ := bondTriangleReal G p v v
  have hK_nn : 0 ≤ K := bondTriangleReal_nonneg G p v v
  let η : ℝ := (ε / 6) ^ 2 / (K + 1)
  have hη : 0 < η := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  let D : V × V → ℝ := fun xy ↦
    G.bondTwoPoint p v xy.1 * bondInfTwoPoint G p xy.1 xy.2 * G.bondTwoPoint p xy.2 v
  have hD_nn : ∀ xy : V × V, 0 ≤ D xy := fun xy ↦ mul_nonneg (mul_nonneg
    (bondTwoPoint_nonneg G p v xy.1) (bondInfTwoPoint_nonneg G p xy.1 xy.2))
    (bondTwoPoint_nonneg G p xy.2 v)
  have hinf_lt : bondTriangleInfDiagram G p v v < ⊤ :=
    (bondTriangleInfDiagram_le_bondTriangleDiagram G p v v).trans_lt hv
  rw [bondTriangleInfDiagram_eq_tsum_ofReal] at hinf_lt
  obtain ⟨S₀, hS₀⟩ :=
    exists_finset_sdiff_sum_le hD_nn (summable_of_tsum_ofReal_lt_top hD_nn hinf_lt) hη
  let A₁ : Finset V := S₀.image Prod.fst ∪ S₀.image Prod.snd
  let f_out : V → ℝ := fun x ↦ @ite ℝ (x ∈ A₁) (Classical.propDecidable _) 0 (G.bondTwoPoint p v x)
  have hf_nn : ∀ x : V, 0 ≤ f_out x := fun x ↦ by
    dsimp only [f_out]; split_ifs <;> [exact le_rfl; exact bondTwoPoint_nonneg G p v x]
  refine ⟨A₁, fun z s ↦ ?_⟩
  have hf_out_quad : ∑ x ∈ s, ∑ y ∈ s, f_out x * f_out y * bondInfTwoPoint G p x y ≤ η := by
    rw [← Finset.sum_product (s := s) (t := s)
      (f := fun xy : V × V ↦ f_out xy.1 * f_out xy.2 * bondInfTwoPoint G p xy.1 xy.2)]
    have hzero_S₀ : ∑ xy ∈ s ×ˢ s, f_out xy.1 * f_out xy.2 * bondInfTwoPoint G p xy.1 xy.2 =
        ∑ xy ∈ (s ×ˢ s) \ S₀, f_out xy.1 * f_out xy.2 * bondInfTwoPoint G p xy.1 xy.2 := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s ×ˢ s) (s₂ := S₀))]
      have hzero : ∑ xy ∈ (s ×ˢ s) ∩ S₀,
          f_out xy.1 * f_out xy.2 * bondInfTwoPoint G p xy.1 xy.2 = 0 :=
        Finset.sum_eq_zero fun xy hxy ↦ by
          have hxA : xy.1 ∈ A₁ := Finset.mem_union_left _
            (Finset.mem_image_of_mem Prod.fst (Finset.mem_inter.mp hxy).2)
          simp [f_out, hxA]
      have hsdiff_eq : (s ×ˢ s) \ ((s ×ˢ s) ∩ S₀) = (s ×ˢ s) \ S₀ := by ext xy; simp
      simp only [hzero, add_zero, hsdiff_eq]
    rw [hzero_S₀]
    refine (Finset.sum_le_sum fun xy _ ↦ ?_).trans (hS₀ (s ×ˢ s))
    have hf1 : f_out xy.1 ≤ G.bondTwoPoint p v xy.1 := by
      dsimp only [f_out]; split_ifs <;> [exact bondTwoPoint_nonneg G p v xy.1; exact le_rfl]
    have hf2 : f_out xy.2 ≤ G.bondTwoPoint p xy.2 v := by
      rw [bondTwoPoint_symm G p xy.2 v]
      dsimp only [f_out]; split_ifs <;> [exact bondTwoPoint_nonneg G p v xy.2; exact le_rfl]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hf1 hf2 (hf_nn xy.2) (bondTwoPoint_nonneg G p v xy.1))
      (bondInfTwoPoint_nonneg G p xy.1 xy.2)).trans_eq (by dsimp only [D]; ring)
  have hprod :
      (∑ x ∈ s, ∑ y ∈ s, f_out x * G.bondTwoPoint p y z * bondInfTwoPoint G p x y) ^ 2 ≤
        (ε / 6) ^ 2 := by
    calc
      (∑ x ∈ s, ∑ y ∈ s, f_out x * G.bondTwoPoint p y z * bondInfTwoPoint G p x y) ^ 2
        ≤ (∑ x ∈ s, ∑ y ∈ s, f_out x * f_out y * bondInfTwoPoint G p x y) *
            (∑ x ∈ s, ∑ y ∈ s, G.bondTwoPoint p x z * G.bondTwoPoint p y z *
              bondInfTwoPoint G p x y) :=
          finset_double_sum_bondInfTwoPoint_cauchy_schwarz G p s f_out
            (fun y ↦ G.bondTwoPoint p y z)
      _ ≤ η * (K + 1) := mul_le_mul hf_out_quad
          (finset_sum_bondInfTwoPoint_diag_le hvt hv z s)
          (finset_double_sum_bondInfTwoPoint_nonneg G p s (fun y ↦ G.bondTwoPoint p y z)) hη.le
      _ = (ε / 6) ^ 2 := by
          dsimp only [η]
          have hK1 : K + 1 ≠ 0 := by linarith
          field_simp [hK1]
  have hsum_nn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, f_out x * G.bondTwoPoint p y z *
      bondInfTwoPoint G p x y :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (hf_nn x) (bondTwoPoint_nonneg G p y z))
        (bondInfTwoPoint_nonneg G p x y)
  nlinarith

private lemma exists_finset_l2_row_tail_bound {V : Type*} [Countable V] [DecidableEq V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {p : unitInterval} {v : V}
    (hv : HasBondTriangleAt G p v) (A₁ : Finset V) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₂ : Finset V, ∀ (w : V) (s : Finset V),
      ∑ xy ∈ (s ×ˢ s).filter (fun xy ↦ xy.1 ∈ A₁ ∧ xy.2 ∉ A₂),
        G.bondTwoPoint p v xy.1 * bondInfTwoPoint G p xy.1 xy.2 *
          G.bondTwoPoint p xy.2 w ≤ ε / 6 := by
  classical
  let K : ℝ := bondTriangleReal G p v v
  have hK_nn : 0 ≤ K := bondTriangleReal_nonneg G p v v
  let δ₂ : ℝ := ε / (6 * ((A₁.card : ℝ) + 1) * (K + 1))
  have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
  choose S_fn hS_fn using fun x : V ↦
    exists_finset_sdiff_sum_le (fun _ ↦ sq_nonneg _)
      (summable_bondTwoPoint_sq ((hasBondTriangleAt_iff_of_isVertexTransitive hvt p v x).mp hv))
      (sq_pos_of_pos hδ₂)
  let A₂ : Finset V := A₁.biUnion S_fn
  refine ⟨A₂, fun w s ↦ ?_⟩
  have hsub : (s ×ˢ s).filter (fun xy ↦ xy.1 ∈ A₁ ∧ xy.2 ∉ A₂) ⊆ A₁ ×ˢ (s \ A₂) := fun xy hxy ↦ by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hxy ⊢
    exact ⟨hxy.2.1, hxy.1.2, hxy.2.2⟩
  have hw_tri : HasBondTriangleAt G p w :=
    (hasBondTriangleAt_iff_of_isVertexTransitive hvt p v w).mp hv
  have hw_sq_le : ∑ y ∈ s \ A₂, G.bondTwoPoint p y w ^ 2 ≤ (K + 1) ^ 2 := by
    have hlt_w : (∑' y : V, ENNReal.ofReal (G.bondTwoPoint p y w ^ 2)) < ⊤ :=
      (tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram G p w).trans_lt hw_tri
    calc
      ∑ y ∈ s \ A₂, G.bondTwoPoint p y w ^ 2
        ≤ ∑' y : V, G.bondTwoPoint p y w ^ 2 :=
            (summable_of_tsum_ofReal_lt_top (fun _ ↦ sq_nonneg _) hlt_w).sum_le_tsum _
              fun _ _ ↦ sq_nonneg _
      _ = (∑' y : V, ENNReal.ofReal (G.bondTwoPoint p y w ^ 2)).toReal :=
            (toReal_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) hlt_w).symm
      _ ≤ bondTriangleReal G p w w := by
            rw [bondTriangleReal_def]
            exact ENNReal.toReal_mono hw_tri.ne
              (tsum_ofReal_bondTwoPoint_sq_le_bondTriangleDiagram G p w)
      _ = K := bondTriangleReal_self_eq_of_isVertexTransitive hvt p w v
      _ ≤ (K + 1) ^ 2 := by nlinarith
  have hrow_cs : ∀ x ∈ A₁,
      ∑ y ∈ s \ A₂, G.bondTwoPoint p x y * G.bondTwoPoint p y w ≤ δ₂ * (K + 1) := by
    intro x hxA₁
    have hx_tail : ∑ y ∈ s \ A₂, G.bondTwoPoint p x y ^ 2 ≤ δ₂ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset_sdiff le_rfl (Finset.subset_biUnion_of_mem S_fn hxA₁))
        fun _ _ _ ↦ sq_nonneg _).trans (hS_fn x s)
    have hsq : (∑ y ∈ s \ A₂, G.bondTwoPoint p x y * G.bondTwoPoint p y w) ^ 2 ≤
        (δ₂ * (K + 1)) ^ 2 := by
      calc
        (∑ y ∈ s \ A₂, G.bondTwoPoint p x y * G.bondTwoPoint p y w) ^ 2
          ≤ (∑ y ∈ s \ A₂, G.bondTwoPoint p x y ^ 2) *
              (∑ y ∈ s \ A₂, G.bondTwoPoint p y w ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq (s \ A₂)
              (fun y ↦ G.bondTwoPoint p x y) (fun y ↦ G.bondTwoPoint p y w)
        _ ≤ δ₂ ^ 2 * (K + 1) ^ 2 :=
            mul_le_mul hx_tail hw_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (δ₂ * (K + 1)) ^ 2 := by ring
    have hnn : 0 ≤ ∑ y ∈ s \ A₂, G.bondTwoPoint p x y * G.bondTwoPoint p y w :=
      Finset.sum_nonneg fun y _ ↦
        mul_nonneg (bondTwoPoint_nonneg G p x y) (bondTwoPoint_nonneg G p y w)
    have hpos : 0 ≤ δ₂ * (K + 1) := by positivity
    nlinarith
  have hinf_le_bp : ∀ x y : V, bondInfTwoPoint G p x y ≤ G.bondTwoPoint p x y := fun x y ↦ by
    rw [bondTwoPoint_eq_tsum_add_inf G p x y]
    exact le_add_of_nonneg_left (tsum_nonneg fun m ↦ bondClusterTwoPoint_nonneg G p (m + 1) x y)
  calc
    ∑ xy ∈ (s ×ˢ s).filter (fun xy ↦ xy.1 ∈ A₁ ∧ xy.2 ∉ A₂),
        G.bondTwoPoint p v xy.1 * bondInfTwoPoint G p xy.1 xy.2 * G.bondTwoPoint p xy.2 w
      ≤ ∑ xy ∈ A₁ ×ˢ (s \ A₂),
          G.bondTwoPoint p v xy.1 * bondInfTwoPoint G p xy.1 xy.2 * G.bondTwoPoint p xy.2 w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun xy _ _ ↦
          mul_nonneg (mul_nonneg (bondTwoPoint_nonneg G p v xy.1)
            (bondInfTwoPoint_nonneg G p xy.1 xy.2)) (bondTwoPoint_nonneg G p xy.2 w)
    _ ≤ ∑ xy ∈ A₁ ×ˢ (s \ A₂), G.bondTwoPoint p xy.1 xy.2 * G.bondTwoPoint p xy.2 w :=
        Finset.sum_le_sum fun xy _ ↦ mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (bondInfTwoPoint_nonneg G p xy.1 xy.2)
            (bondTwoPoint_le_one G p v xy.1)).trans (hinf_le_bp xy.1 xy.2))
          (bondTwoPoint_nonneg G p xy.2 w)
    _ = ∑ x ∈ A₁, ∑ y ∈ s \ A₂, G.bondTwoPoint p x y * G.bondTwoPoint p y w :=
        Finset.sum_product A₁ (s \ A₂) _
    _ ≤ ((A₁.card : ℝ) + 1) * (δ₂ * (K + 1)) := by
        have hpos : 0 ≤ δ₂ * (K + 1) := by positivity
        calc
          ∑ x ∈ A₁, ∑ y ∈ s \ A₂, G.bondTwoPoint p x y * G.bondTwoPoint p y w
            ≤ ∑ _ ∈ A₁, δ₂ * (K + 1) := Finset.sum_le_sum hrow_cs
          _ = (A₁.card : ℝ) * (δ₂ * (K + 1)) := by simp
          _ ≤ ((A₁.card : ℝ) + 1) * (δ₂ * (K + 1)) := by nlinarith
    _ = ε / 6 := by
        dsimp only [δ₂]
        have h1 : (A₁.card : ℝ) + 1 ≠ 0 := by positivity
        have h2 : K + 1 ≠ 0 := by linarith
        field_simp [h1, h2]

private lemma exists_radius_bondTwoPoint_le {V : Type*} [Countable V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) {p : unitInterval} {v : V}
    (hv : HasBondTriangleAt G p v) (A₂ : Finset V) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ R₂ : ℕ, ∀ w ∉ closedBall G v R₂, ∀ y ∈ A₂, G.bondTwoPoint p w y ≤ δ₀ := by
  classical
  have hsq_tendsto : Tendsto (fun z : V ↦ G.bondTwoPoint p z v ^ 2) Filter.cofinite (𝓝 0) :=
    ((summable_bondTwoPoint_sq hv).congr fun z ↦
      by rw [bondTwoPoint_symm G p v z]).tendsto_cofinite_zero
  have hfin : {z : V | ¬ Dist.dist (G.bondTwoPoint p z v ^ 2) 0 < δ₀ ^ 2}.Finite :=
    Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp hsq_tendsto (δ₀ ^ 2) (sq_pos_of_pos hδ₀))
  let Bfin : Finset V := hfin.toFinset
  choose ψ hψ using fun y : V ↦ hvt y v
  let M_A : ℕ := A₂.sup (G.dist v)
  let M_B : ℕ := Bfin.sup (G.dist v)
  refine ⟨M_A + M_B + 1, fun w hw y hyA ↦ ?_⟩
  have hw_edist : ((M_A + M_B + 1 : ℕ) : ℕ∞) < G.edist v w := by
    rw [mem_closedBall, SimpleGraph.edist_comm, not_le] at hw; exact hw
  have hnotB : ψ y w ∉ Bfin := fun hmem ↦ by
    have hy_ed : G.edist v y ≤ (M_A : ℕ∞) := by
      rw [← (hconn v y).coe_dist_eq_edist]; exact Nat.cast_le.mpr (Finset.le_sup hyA)
    have hz_ed : G.edist v (ψ y w) ≤ (M_B : ℕ∞) := by
      rw [← (hconn v (ψ y w)).coe_dist_eq_edist]; exact Nat.cast_le.mpr (Finset.le_sup hmem)
    have hyw : G.edist y w = G.edist v (ψ y w) := by rw [← (ψ y).edist_eq, hψ y]
    have hvw_le : G.edist v w ≤ ((M_A + M_B : ℕ) : ℕ∞) := by
      calc
        G.edist v w ≤ G.edist v y + G.edist y w := SimpleGraph.edist_triangle
        _ = G.edist v y + G.edist v (ψ y w) := by rw [hyw]
        _ ≤ (M_A : ℕ∞) + (M_B : ℕ∞) := add_le_add hy_ed hz_ed
        _ = ((M_A + M_B : ℕ) : ℕ∞) := by norm_cast
    have hcontra := Nat.cast_le.mp (hw_edist.le.trans hvw_le); omega
  have hsq_lt : G.bondTwoPoint p (ψ y w) v ^ 2 < δ₀ ^ 2 := by
    have hnot_mem : ψ y w ∉ {x | ¬ Dist.dist (G.bondTwoPoint p x v ^ 2) 0 < δ₀ ^ 2} :=
      fun h ↦ hnotB (hfin.mem_toFinset.mpr h)
    simp only [Set.mem_ofPred_eq, not_not, Real.dist_eq, sub_zero,
      abs_of_nonneg (sq_nonneg (G.bondTwoPoint p (ψ y w) v))] at hnot_mem
    exact hnot_mem
  have heq_bp : G.bondTwoPoint p w y = G.bondTwoPoint p (ψ y w) v := by
    have hiso := iso_bondTwoPoint_eq (ψ y) p w y; rw [hψ y] at hiso; exact hiso.symm
  rw [heq_bp]; nlinarith [bondTwoPoint_nonneg G p (ψ y w) v]

private lemma exists_radius_bondTriangleInfDiagram_le_ofReal {V : Type*} [Countable V]
    {G : SimpleGraph V} (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {p : unitInterval} {v : V} (hv : HasBondTriangleAt G p v) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₂ : ℕ, ∀ w ∉ closedBall G v R₂,
      bondTriangleInfDiagram G p v w ≤ ENNReal.ofReal (ε / 2) := by
  classical
  obtain ⟨A₁, hcs_tail⟩ := exists_finset_inf_tail_bound hvt hv hε
  obtain ⟨A₂, hrow_tail⟩ := exists_finset_l2_row_tail_bound hvt hv A₁ hε
  let δ₀ : ℝ := ε / (6 * ((A₁.card : ℝ) + 1) * ((A₂.card : ℝ) + 1))
  obtain ⟨R₂, hcore_pt⟩ := exists_radius_bondTwoPoint_le hconn hvt hv A₂
    (show 0 < δ₀ from div_pos hε (by positivity))
  refine ⟨R₂, fun w hw ↦ ?_⟩
  let f_out : V → ℝ := fun x ↦ @ite ℝ (x ∈ A₁) (Classical.propDecidable _) 0 (G.bondTwoPoint p v x)
  let T : V × V → ℝ := fun xy ↦
    G.bondTwoPoint p v xy.1 * bondInfTwoPoint G p xy.1 xy.2 * G.bondTwoPoint p xy.2 w
  have hT_nn : ∀ xy : V × V, 0 ≤ T xy := fun xy ↦ mul_nonneg (mul_nonneg
    (bondTwoPoint_nonneg G p v xy.1) (bondInfTwoPoint_nonneg G p xy.1 xy.2))
    (bondTwoPoint_nonneg G p xy.2 w)
  have hfin_bound : ∀ F : Finset (V × V), ∑ xy ∈ F, T xy ≤ ε / 2 := by
    intro F; classical
    let s : Finset V := F.image Prod.fst ∪ F.image Prod.snd
    have hF_sub : F ⊆ s ×ˢ s := fun xy hxy ↦ Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hxy),
       Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hxy)⟩
    let S := s ×ˢ s
    let S₁ := S.filter (fun xy ↦ xy.1 ∉ A₁)
    let S₂ := S.filter (fun xy ↦ xy.1 ∈ A₁ ∧ xy.2 ∉ A₂)
    let S₃ := S.filter (fun xy ↦ xy.1 ∈ A₁ ∧ xy.2 ∈ A₂)
    have hsplit : ∑ xy ∈ S, T xy = (∑ xy ∈ S₁, T xy) + (∑ xy ∈ S₂, T xy) + ∑ xy ∈ S₃, T xy := by
      have h12 : (∑ xy ∈ S₁, T xy) + (∑ xy ∈ S₂, T xy) =
          ∑ xy ∈ S.filter (fun xy ↦ xy.1 ∉ A₁ ∨ (xy.1 ∈ A₁ ∧ xy.2 ∉ A₂)), T xy := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (S.filter (fun xy ↦ xy.1 ∉ A₁ ∨ (xy.1 ∈ A₁ ∧ xy.2 ∉ A₂))) (fun xy ↦ xy.1 ∉ A₁)]
        congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> ext xy <;>
          simp only [S₁, S₂, Finset.mem_filter] <;> tauto
      rw [h12, ← Finset.sum_filter_add_sum_filter_not S
        (fun xy ↦ xy.1 ∉ A₁ ∨ (xy.1 ∈ A₁ ∧ xy.2 ∉ A₂))]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext xy
      simp only [S₃, Finset.mem_filter]; tauto
    have hb1 : ∑ xy ∈ S₁, T xy ≤ ε / 6 := by
      calc
        ∑ xy ∈ S₁, T xy = ∑ xy ∈ S₁,
            f_out xy.1 * G.bondTwoPoint p xy.2 w * bondInfTwoPoint G p xy.1 xy.2 :=
          Finset.sum_congr rfl fun xy hxy ↦ by
            dsimp only [T, f_out]; rw [ite_eq_right (Finset.mem_filter.mp hxy).2]; ring
        _ ≤ ∑ x ∈ s, ∑ y ∈ s, f_out x * G.bondTwoPoint p y w * bondInfTwoPoint G p x y :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun xy _ _ ↦
            mul_nonneg (mul_nonneg (by dsimp only [f_out]; split_ifs <;>
              [exact le_rfl; exact bondTwoPoint_nonneg G p v xy.1])
              (bondTwoPoint_nonneg G p xy.2 w))
              (bondInfTwoPoint_nonneg G p xy.1 xy.2)).trans_eq (Finset.sum_product s s _)
        _ ≤ ε / 6 := hcs_tail w s
    have hb3 : ∑ xy ∈ S₃, T xy ≤ ε / 6 := by
      calc
        ∑ xy ∈ S₃, T xy ≤ ∑ xy ∈ A₁ ×ˢ A₂, T xy := Finset.sum_le_sum_of_subset_of_nonneg
          (fun xy hxy ↦ Finset.mem_product.mpr (Finset.mem_filter.mp hxy).2)
          (fun xy _ _ ↦ hT_nn xy)
        _ ≤ ∑ _ ∈ A₁ ×ˢ A₂, δ₀ := Finset.sum_le_sum fun xy hxy ↦ by
          dsimp only [T]; rw [bondTwoPoint_symm G p xy.2 w]
          have h12 : G.bondTwoPoint p v xy.1 * bondInfTwoPoint G p xy.1 xy.2 ≤ 1 := by
            nlinarith [bondTwoPoint_nonneg G p v xy.1, bondTwoPoint_le_one G p v xy.1,
              bondInfTwoPoint_nonneg G p xy.1 xy.2, bondInfTwoPoint_le_one G p xy.1 xy.2]
          exact (mul_le_of_le_one_left (bondTwoPoint_nonneg G p w xy.2) h12).trans
            (hcore_pt w hw xy.2 (Finset.mem_product.mp hxy).2)
        _ ≤ (((A₁.card : ℝ) + 1) * ((A₂.card : ℝ) + 1)) * δ₀ := by
          simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
          have hc1 : (0 : ℝ) ≤ A₁.card := Nat.cast_nonneg _
          have hc2 : (0 : ℝ) ≤ A₂.card := Nat.cast_nonneg _
          have hδ₀_nn : 0 ≤ δ₀ := div_nonneg hε.le (by positivity)
          exact mul_le_mul_of_nonneg_right (by nlinarith) hδ₀_nn
        _ = ε / 6 := by
          dsimp only [δ₀]
          have h1 : (A₁.card : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (A₂.card : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1, h2]
    calc
      ∑ xy ∈ F, T xy ≤ ∑ xy ∈ S, T xy :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun xy _ _ ↦ hT_nn xy
      _ = (∑ xy ∈ S₁, T xy) + (∑ xy ∈ S₂, T xy) + ∑ xy ∈ S₃, T xy := hsplit
      _ ≤ ε / 2 := by linarith [hrow_tail w s]
  rw [bondTriangleInfDiagram_eq_tsum_ofReal,
    ← ENNReal.ofReal_tsum_of_nonneg hT_nn (summable_of_sum_le hT_nn hfin_bound)]
  exact ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_le hT_nn hfin_bound)

/-- **Infinite-cluster exterior decay bound**: on a countable connected vertex-transitive graph
$G$ satisfying the bond triangle condition at $v$, for every $\varepsilon > 0$ there exists
$R_2 \in \mathbb{N}$ such that
$(Q_{G, p}^{\infty}(v, w)).\mathrm{toReal} \le \varepsilon / 2$ for all
$w \notin B_G(v, R_2)$. -/
theorem exists_radius_bondTriangleInfDiagram_toReal_le {V : Type*} [Countable V]
    {G : SimpleGraph V} (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {p : unitInterval} {v : V} (hv : HasBondTriangleAt G p v) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₂ : ℕ, ∀ w ∉ closedBall G v R₂,
      (bondTriangleInfDiagram G p v w).toReal ≤ ε / 2 := by
  obtain ⟨R₂, hR₂⟩ := exists_radius_bondTriangleInfDiagram_le_ofReal hconn hvt hv hε
  exact ⟨R₂, fun w hw ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hR₂ w hw)).trans_eq
      (ENNReal.toReal_ofReal (by linarith))⟩

end InfiniteClusterTail

/-! ### 4. Kozma's main theorem: triangle condition implies open triangle condition -/

section MainTheorem

/-- **Kozma's Theorem (vertex level)** (`main.tex`, Section 1, Theorem): on a countable connected
vertex-transitive graph $G$, the bond percolation triangle condition at vertex $v$ implies the
open bond percolation triangle condition at $v$. -/
theorem hasOpenBondTriangleAt_of_hasBondTriangleAt
    {V : Type*} [Countable V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {p : unitInterval} {v : V} (hv : HasBondTriangleAt G p v) :
    HasOpenBondTriangleAt G p v := by
  rw [hasOpenBondTriangleAt_iff_forall_closedBall]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := exists_radius_bondTriangleFiniteDiagram_toReal_le hconn hvt hv hε
  obtain ⟨R₂, hR₂⟩ := exists_radius_bondTriangleInfDiagram_le_ofReal hconn hvt hv hε
  refine ⟨max R₁ R₂, fun w hw ↦ ?_⟩
  have hw₁ : w ∉ closedBall G v R₁ := fun hmem ↦
    hw (closedBall_mono (Nat.cast_le.mpr (le_max_left R₁ R₂)) hmem)
  have hw₂ : w ∉ closedBall G v R₂ := fun hmem ↦
    hw (closedBall_mono (Nat.cast_le.mpr (le_max_right R₁ R₂)) hmem)
  have hw_tri : HasBondTriangleAt G p w :=
    (hasBondTriangleAt_iff_of_isVertexTransitive hvt p v w).mp hv
  have hfin_lt : bondTriangleFiniteDiagram G p v w < ⊤ :=
    (bondTriangleFiniteDiagram_toReal_eq_tsum hv hw_tri).1
  have hinf_lt : bondTriangleInfDiagram G p v w < ⊤ :=
    (hR₂ w hw₂).trans_lt ENNReal.ofReal_lt_top
  have hinf_toReal : (bondTriangleInfDiagram G p v w).toReal ≤ ε / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hR₂ w hw₂)).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  rw [bondTriangleDiagram_eq_finite_add_inf,
    ← ENNReal.ofReal_toReal hfin_lt.ne, ← ENNReal.ofReal_toReal hinf_lt.ne,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith [hR₁ w hw₁, hinf_toReal])

/-- **Kozma's Theorem (graph level)** (`main.tex`, Section 1, Theorem): on a countable connected
vertex-transitive graph $G$, the bond percolation triangle condition `HasBondTriangle G p`
implies the open bond percolation triangle condition `HasOpenBondTriangle G p`. -/
theorem hasOpenBondTriangle_of_hasBondTriangle
    {V : Type*} [Countable V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {p : unitInterval} (htri : HasBondTriangle G p) :
    HasOpenBondTriangle G p :=
  fun v ↦ hasOpenBondTriangleAt_of_hasBondTriangleAt hconn hvt
    ((hasBondTriangle_iff_hasBondTriangleAt_of_isVertexTransitive hvt p v).mp htri)

/-- **Equivalence of the closed and open bond triangle conditions**: on a countable connected
locally finite vertex-transitive graph $G$, `HasBondTriangle G p` holds if and only if
`HasOpenBondTriangle G p` holds. -/
theorem hasBondTriangle_iff_hasOpenBondTriangle
    {V : Type*} [Countable V] {G : SimpleGraph V}
    (hconn : G.Connected) [G.LocallyFinite] (hvt : G.IsVertexTransitive)
    (p : unitInterval) :
    HasBondTriangle G p ↔ HasOpenBondTriangle G p :=
  ⟨hasOpenBondTriangle_of_hasBondTriangle hconn hvt,
   hasOpenBondTriangle_implies_hasBondTriangle hconn⟩

/-- Concrete instantiation of Kozma's theorem at $p = 0$: every countable connected
vertex-transitive graph satisfies the open bond percolation triangle condition at $p = 0$. -/
theorem hasOpenBondTriangle_zero_of_isVertexTransitive
    {V : Type*} [Countable V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) :
    HasOpenBondTriangle G 0 :=
  fun v ↦ hasOpenBondTriangleAt_of_hasBondTriangleAt hconn hvt (hasBondTriangleAt_zero G v)

end MainTheorem

end Papers.arxiv_0907_1959
