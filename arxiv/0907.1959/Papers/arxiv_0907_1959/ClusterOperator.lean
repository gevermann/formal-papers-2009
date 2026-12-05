module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gady Kozma, "The triangle and the open triangle", arXiv:0907.1959 (v1),
https://arxiv.org/abs/0907.1959v1. Original paper copyright (c) 2009 Gady Kozma, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_0907_1959.AutomorphismL2
public import Papers.arxiv_0907_1959.Defs

import PaperLib.Probability.Percolation.FiniteClusterTail

/-!
# Cluster-Size Restricted Two-Point Operators $B_n$ and Aizenman–Newman Positivity

This module formalizes the cluster-size decomposition of the bond percolation two-point function
and the bounded self-adjoint positive operators $B_n$ on $\ell^2(V)$ from Section 2 of Gady Kozma,
*The triangle and the open triangle* (`arXiv:0907.1959v1`).

## Main declarations

- `Papers.arxiv_0907_1959.bondClusterSizeEvent`,
  `Papers.arxiv_0907_1959.measurableSet_bondClusterSizeEvent`,
  `Papers.arxiv_0907_1959.bondClusterTwoPoint`,
  `Papers.arxiv_0907_1959.bondClusterTwoPoint_nonneg`,
  `Papers.arxiv_0907_1959.bondClusterTwoPoint_le_one`,
  `Papers.arxiv_0907_1959.bondClusterTwoPoint_zero`,
  `Papers.arxiv_0907_1959.bondClusterTwoPoint_symm`,
  `Papers.arxiv_0907_1959.bondClusterTwoPoint_iso`: the event $\{v \leftrightarrow w,\,
  |\mathcal{C}(v)| = n\}$ and its probability kernel $B_n(v, w) \in [0, 1]$, including vanishing at
  $n = 0$, symmetry, and graph-isomorphism invariance.
- `Papers.arxiv_0907_1959.bondInfTwoPoint`,
  `Papers.arxiv_0907_1959.hasSum_bondClusterTwoPoint`,
  `Papers.arxiv_0907_1959.bondTwoPoint_eq_tsum_add_inf`: the infinite-cluster two-point kernel
  $B_\infty(v, w) = \mathbb{P}_p(v \leftrightarrow w,\, |\mathcal{C}(v)| = \infty)$ and the exact
  cluster-size identity $B(v, w) = \sum_{n=1}^\infty B_n(v, w) + B_\infty(v, w)$ over countable $V$.
- `Papers.arxiv_0907_1959.summable_bondClusterTwoPoint`,
  `Papers.arxiv_0907_1959.tsum_bondClusterTwoPoint_le`,
  `Papers.arxiv_0907_1959.clusterCardOp`,
  `Papers.arxiv_0907_1959.clusterCardOp_apply`,
  `Papers.arxiv_0907_1959.opNorm_clusterCardOp_le`,
  `Papers.arxiv_0907_1959.clusterCardOp_zero`,
  `Papers.arxiv_0907_1959.isSymmetric_clusterCardOp`: row/column sum bound
  $\sum_w B_n(v, w) \le n$ and the bounded symmetric Schur-test operator
  $B_n : \ell^2(V) \to_L \ell^2(V)$ with $\|B_n\| \le n$.
- `Papers.arxiv_0907_1959.isPositive_clusterCardOp`: Aizenman–Newman positivity
  $\langle B_n f, f \rangle \ge 0$ for all $f \in \ell^2(V)$, proved on finitely supported vectors
  by decomposing into cluster squares and extended by density of `lp.single`.
- `Papers.arxiv_0907_1959.clusterCardOp_commute_l2Isometry`: commutation of $B_n$ with every
  graph-automorphism isometry `l2Isometry φ`.

## Source correspondence

`main.tex` (`arXiv:0907.1959v1`, Section 2, Proof of Theorem):
- Lines 183–191 (eq. (7)): `bondClusterSizeEvent`, `bondClusterTwoPoint`,
  `bondInfTwoPoint`, `hasSum_bondClusterTwoPoint`, `bondTwoPoint_eq_tsum_add_inf`.
- Lines 198–202 (boundedness of $B_n$ on $\ell^2(G)$): `summable_bondClusterTwoPoint`,
  `tsum_bondClusterTwoPoint_le`, `clusterCardOp`, `opNorm_clusterCardOp_le`,
  `isSymmetric_clusterCardOp`.
- Lines 204–215 (Aizenman–Newman positivity of $B_n$): `isPositive_clusterCardOp`.
- Lines 239–241 (invariance $B_n \Phi = \Phi B_n$): `clusterCardOp_commute_l2Isometry`.
-/

public section

namespace Papers.arxiv_0907_1959

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct InnerProductSpace Topology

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

/-! ### 1. Cluster-size restricted two-point kernel $B_n(v, w)$ and $B_\infty(v, w)$ -/

section ClusterSizeEvents

variable {V : Type*} (G : SimpleGraph V)

/-- The event in bond percolation that $v$ is connected to $w$ by an open path and the open
bond cluster $\mathcal{C}(v)$ has extended cardinality $n \in \mathbb{N}_\infty$. -/
def bondClusterSizeEvent (n : ℕ) (v w : V) : Set (G.edgeSet → Bool) :=
  {ω | (G.bondOpenGraph ω).Reachable v w ∧ (G.bondCluster ω v).encard = (n : ℕ∞)}

/-- Definitional expansion of `bondClusterSizeEvent`. -/
theorem bondClusterSizeEvent_def (n : ℕ) (v w : V) :
    bondClusterSizeEvent G n v w =
      {ω | (G.bondOpenGraph ω).Reachable v w ∧ (G.bondCluster ω v).encard = (n : ℕ∞)} := by
  rfl

/-- Membership characterization of `bondClusterSizeEvent`. -/
@[simp, grind =]
theorem mem_bondClusterSizeEvent (n : ℕ) (v w : V) (ω : G.edgeSet → Bool) :
    ω ∈ bondClusterSizeEvent G n v w ↔
      (G.bondOpenGraph ω).Reachable v w ∧ (G.bondCluster ω v).encard = (n : ℕ∞) := by
  rfl

/-- Over a countable vertex set $V$, every cluster-size restricted connectivity event
`bondClusterSizeEvent G n v w` is measurable. -/
theorem measurableSet_bondClusterSizeEvent [Countable V] (n : ℕ) (v w : V) :
    MeasurableSet (bondClusterSizeEvent G n v w) := by
  have hcard :
      {ω : G.edgeSet → Bool | (G.bondCluster ω v).encard = (n : ℕ∞)} =
        {ω : G.edgeSet → Bool | (n : ℕ∞) ≤ (G.bondCluster ω v).encard} \
          {ω : G.edgeSet → Bool | ((n + 1 : ℕ) : ℕ∞) ≤ (G.bondCluster ω v).encard} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Nat.cast_add, Nat.cast_one]
    constructor
    · intro h
      refine ⟨h.ge, fun hle ↦ ?_⟩
      rw [h] at hle
      exact absurd (ENat.add_one_le_iff (ENat.natCast_ne_top n) |>.mp hle) (lt_irrefl _)
    · rintro ⟨hle, hnot⟩
      refine le_antisymm ?_ hle
      by_contra! hlt
      exact hnot (ENat.add_one_le_iff (ENat.natCast_ne_top n) |>.mpr hlt)
  have hrew :
      bondClusterSizeEvent G n v w =
        G.bondConnEvent v w ∩
          {ω : G.edgeSet → Bool | (G.bondCluster ω v).encard = (n : ℕ∞)} := by
    rfl
  rw [hrew, hcard]
  exact (G.measurableSet_bondConnEvent v w).inter
    ((PaperLib.SimpleGraph.measurableSet_encard_bondCluster_ge G v n).diff
      (PaperLib.SimpleGraph.measurableSet_encard_bondCluster_ge G v (n + 1)))

/-- Cluster-size restricted two-point bond connectivity probability
$B_{G, p, n}(v, w) = \mathbb{P}_{G, p}(v \leftrightarrow w,\, |\mathcal{C}(v)| = n)$. -/
noncomputable def bondClusterTwoPoint (p : unitInterval) (n : ℕ) (v w : V) : ℝ :=
  (G.bondMeasure p).real (bondClusterSizeEvent G n v w)

/-- Definitional expansion of `bondClusterTwoPoint`. -/
theorem bondClusterTwoPoint_def (p : unitInterval) (n : ℕ) (v w : V) :
    bondClusterTwoPoint G p n v w = (G.bondMeasure p).real (bondClusterSizeEvent G n v w) := by
  rfl

/-- Nonnegativity of the cluster-size restricted two-point kernel $B_n(v, w) \ge 0$. -/
theorem bondClusterTwoPoint_nonneg (p : unitInterval) (n : ℕ) (v w : V) :
    0 ≤ bondClusterTwoPoint G p n v w :=
  measureReal_nonneg

/-- Upper bound $B_n(v, w) \le 1$ on the cluster-size restricted two-point kernel. -/
theorem bondClusterTwoPoint_le_one (p : unitInterval) (n : ℕ) (v w : V) :
    bondClusterTwoPoint G p n v w ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans (by simp)

/-- At cluster size $n = 0$, $B_0(v, w) = 0$ because $v \in \mathcal{C}(v)$ forces
$|\mathcal{C}(v)| \ge 1$. -/
@[simp]
theorem bondClusterTwoPoint_zero (p : unitInterval) (v w : V) :
    bondClusterTwoPoint G p 0 v w = 0 := by
  have hempty : bondClusterSizeEvent G 0 v w = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    have hle : (1 : ℕ∞) ≤ (G.bondCluster ω v).encard := by
      simpa using Set.encard_le_encard (Set.singleton_subset_iff.mpr (G.self_mem_bondCluster ω v))
    rw [hω.2] at hle
    exact not_le_of_gt (by decide : ((0 : ℕ) : ℕ∞) < 1) hle
  rw [bondClusterTwoPoint_def, hempty, measureReal_empty]

private lemma reachable_symm_iff_bondCluster_eq {H : SimpleGraph V} {v w : V}
    (hvw : H.Reachable v w) : {u : V | H.Reachable v u} = {u : V | H.Reachable w u} :=
  Set.ext fun _ ↦ ⟨hvw.symm.trans, hvw.trans⟩

/-- Symmetry of the cluster-size restricted two-point kernel: $B_n(v, w) = B_n(w, v)$. -/
theorem bondClusterTwoPoint_symm (p : unitInterval) (n : ℕ) (v w : V) :
    bondClusterTwoPoint G p n v w = bondClusterTwoPoint G p n w v := by
  have heq : bondClusterSizeEvent G n v w = bondClusterSizeEvent G n w v := by
    ext ω
    simp only [mem_bondClusterSizeEvent]
    refine ⟨fun ⟨hvw, hcard⟩ ↦ ⟨hvw.symm, ?_⟩, fun ⟨hwv, hcard⟩ ↦ ⟨hwv.symm, ?_⟩⟩
    · rwa [bondCluster_def, ← reachable_symm_iff_bondCluster_eq hvw]
    · rwa [bondCluster_def, ← reachable_symm_iff_bondCluster_eq hwv]
  rw [bondClusterTwoPoint_def, bondClusterTwoPoint_def, heq]

/-- Infinite-cluster two-point bond connectivity probability
$B_{G, p, \infty}(v, w) = \mathbb{P}_{G, p}(v \leftrightarrow w,\, |\mathcal{C}(v)| = \infty)$. -/
noncomputable def bondInfTwoPoint (p : unitInterval) (v w : V) : ℝ :=
  (G.bondMeasure p).real
    {ω | (G.bondOpenGraph ω).Reachable v w ∧ (G.bondCluster ω v).Infinite}

/-- Definitional expansion of `bondInfTwoPoint`. -/
theorem bondInfTwoPoint_def (p : unitInterval) (v w : V) :
    bondInfTwoPoint G p v w =
      (G.bondMeasure p).real
        {ω | (G.bondOpenGraph ω).Reachable v w ∧ (G.bondCluster ω v).Infinite} := by
  rfl

/-- Nonnegativity of the infinite-cluster two-point kernel $B_\infty(v, w) \ge 0$. -/
theorem bondInfTwoPoint_nonneg (p : unitInterval) (v w : V) :
    0 ≤ bondInfTwoPoint G p v w :=
  measureReal_nonneg

/-- Upper bound $B_\infty(v, w) \le 1$ on the infinite-cluster two-point kernel. -/
theorem bondInfTwoPoint_le_one (p : unitInterval) (v w : V) :
    bondInfTwoPoint G p v w ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans (by simp)

/-- Symmetry of the infinite-cluster two-point kernel: $B_\infty(v, w) = B_\infty(w, v)$. -/
theorem bondInfTwoPoint_symm (p : unitInterval) (v w : V) :
    bondInfTwoPoint G p v w = bondInfTwoPoint G p w v := by
  have heq :
      {ω : G.edgeSet → Bool |
        (G.bondOpenGraph ω).Reachable v w ∧ (G.bondCluster ω v).Infinite} =
      {ω : G.edgeSet → Bool |
        (G.bondOpenGraph ω).Reachable w v ∧ (G.bondCluster ω w).Infinite} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hvw, hinf⟩ ↦ ⟨hvw.symm, ?_⟩, fun ⟨hwv, hinf⟩ ↦ ⟨hwv.symm, ?_⟩⟩
    · rwa [bondCluster_def, ← reachable_symm_iff_bondCluster_eq hvw]
    · rwa [bondCluster_def, ← reachable_symm_iff_bondCluster_eq hwv]
  rw [bondInfTwoPoint_def, bondInfTwoPoint_def, heq]

end ClusterSizeEvents

section ClusterTwoPointIso

private lemma bondOpenGraph_precomp_iso_reachable_iff {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (η : H.edgeSet → Bool) (u v : V) :
    (G.bondOpenGraph (fun edge ↦ η (e.toHom.mapEdgeSet edge))).Reachable u v ↔
      (H.bondOpenGraph η).Reachable (e u) (e v) := by
  refine ⟨fun hr ↦ Reachable.map
    (⟨e.toHom, fun ⟨h, hω⟩ ↦ ⟨e.toHom.map_adj h, hω⟩⟩ : G.bondOpenGraph _ →g _) hr,
    fun hr ↦ ?_⟩
  have hr' := Reachable.map
    (⟨e.symm.toHom, fun {x y} ⟨h, hη⟩ ↦ ⟨e.symm.toHom.map_adj h, by
      change η (e.toHom.mapEdgeSet (e.symm.toHom.mapEdgeSet ⟨s(x, y), H.mem_edgeSet.mpr h⟩)) =
        true
      have hedge :
          e.toHom.mapEdgeSet (e.symm.toHom.mapEdgeSet ⟨s(x, y), H.mem_edgeSet.mpr h⟩) =
            ⟨s(x, y), H.mem_edgeSet.mpr h⟩ := by
        ext
        simp
      rw [hedge]
      exact hη⟩⟩ :
      H.bondOpenGraph η →g G.bondOpenGraph (fun edge ↦ η (e.toHom.mapEdgeSet edge))) hr
  simpa using hr'

private lemma bondCluster_precomp_iso_image {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (η : H.edgeSet → Bool) (v : V) :
    e '' G.bondCluster (fun edge ↦ η (e.toHom.mapEdgeSet edge)) v =
      H.bondCluster η (e v) := by
  ext y
  simp only [Set.mem_image, mem_bondCluster]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨u, hu, rfl⟩
    exact (bondOpenGraph_precomp_iso_reachable_iff e η v u).mp hu
  · exact (bondOpenGraph_precomp_iso_reachable_iff e η v (e.symm y)).mpr
      (by simpa using hy)

private lemma bondMeasure_precomp_iso_eq {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : unitInterval)
    {A : Set (G.edgeSet → Bool)} {B : Set (H.edgeSet → Bool)}
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hiff : ∀ η : H.edgeSet → Bool, (fun edge ↦ η (e.toHom.mapEdgeSet edge)) ∈ A ↔ η ∈ B) :
    (G.bondMeasure p).real A = (H.bondMeasure p).real B := by
  have h1 : (G.bondMeasure p).real A ≤ (H.bondMeasure p).real B :=
    precomp_bernoulliHomMeasure_real_le (Hom.mapEdgeSet.injective e.toHom e.injective) p
      hmA fun η hη ↦ (hiff η).mp hη
  have h2 : (H.bondMeasure p).real B ≤ (G.bondMeasure p).real A := by
    refine precomp_bernoulliHomMeasure_real_le
      (Hom.mapEdgeSet.injective e.symm.toHom e.symm.injective) p hmB fun ω hω ↦ ?_
    have hback : (fun edge' ↦ (fun edge ↦ ω (e.symm.toHom.mapEdgeSet edge))
        (e.toHom.mapEdgeSet edge')) = ω := by
      ext edge'
      dsimp only
      have hedge : e.symm.toHom.mapEdgeSet (e.toHom.mapEdgeSet edge') = edge' := by
        ext
        simp
      rw [hedge]
    rw [← hback]
    exact (hiff (fun edge ↦ ω (e.symm.toHom.mapEdgeSet edge))).mpr hω
  exact le_antisymm h1 h2

/-- Graph isomorphisms preserve the cluster-size restricted two-point kernel $B_n(v, w)$. -/
theorem bondClusterTwoPoint_iso {V W : Type*} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (p : unitInterval) (n : ℕ) (v w : V) :
    bondClusterTwoPoint H p n (e v) (e w) = bondClusterTwoPoint G p n v w := by
  symm
  refine bondMeasure_precomp_iso_eq e p
    (measurableSet_bondClusterSizeEvent G n v w)
    (measurableSet_bondClusterSizeEvent H n (e v) (e w)) fun η ↦ ?_
  simp only [mem_bondClusterSizeEvent]
  rw [bondOpenGraph_precomp_iso_reachable_iff e η v w,
    ← bondCluster_precomp_iso_image e η v, e.injective.encard_image]

/-- Graph isomorphisms preserve the infinite-cluster two-point kernel $B_\infty(v, w)$. -/
theorem bondInfTwoPoint_iso {V W : Type*} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (p : unitInterval) (v w : V) :
    bondInfTwoPoint H p (e v) (e w) = bondInfTwoPoint G p v w := by
  symm
  refine bondMeasure_precomp_iso_eq e p
    ((G.measurableSet_bondConnEvent v w).inter (G.measurableSet_bondInfClusterEvent v))
    ((H.measurableSet_bondConnEvent (e v) (e w)).inter
      (H.measurableSet_bondInfClusterEvent (e v))) fun η ↦ ?_
  simp only [Set.mem_ofPred_eq]
  rw [bondOpenGraph_precomp_iso_reachable_iff e η v w,
    ← bondCluster_precomp_iso_image e η v, Set.infinite_image_iff e.injective.injOn]

end ClusterTwoPointIso

section ClusterSizePartition

variable {V : Type*} [Countable V] (G : SimpleGraph V)

/-- Over a countable vertex set $V$, the cluster-size restricted two-point probabilities
$B_n(v, w)$ ($n \ge 1$) are summable with sum $B(v, w) - B_\infty(v, w)$. Note that `main.tex`
eq. (7) assumes the non-percolating regime `G.bondTheta p v = 0`, where `bondInfTwoPoint`
vanishes. -/
theorem hasSum_bondClusterTwoPoint (p : unitInterval) (v w : V) :
    HasSum (fun n : ℕ ↦ bondClusterTwoPoint G p (n + 1) v w)
      (G.bondTwoPoint p v w - bondInfTwoPoint G p v w) := by
  let E : Set (G.edgeSet → Bool) := G.bondConnEvent v w
  let Einf : Set (G.edgeSet → Bool) :=
    {ω | (G.bondOpenGraph ω).Reachable v w ∧ (G.bondCluster ω v).Infinite}
  let En : ℕ → Set (G.edgeSet → Bool) := fun n ↦ bondClusterSizeEvent G (n + 1) v w
  have hmeas_inf : MeasurableSet Einf :=
    (G.measurableSet_bondConnEvent v w).inter (G.measurableSet_bondInfClusterEvent v)
  have hmeas_n : ∀ n : ℕ, MeasurableSet (En n) :=
    fun n ↦ measurableSet_bondClusterSizeEvent G (n + 1) v w
  have hdisj : Pairwise (Function.onFun Disjoint En) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ω hωm hωn ↦ hmn ?_
    have hcast : ((m + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := hωm.2.symm.trans hωn.2
    exact Nat.add_right_cancel (Nat.cast_injective hcast)
  have hunion : (⋃ n : ℕ, En n) = E \ Einf := by
    ext ω
    simp only [En, E, Einf, Set.mem_iUnion, mem_bondClusterSizeEvent, Set.mem_sdiff,
      mem_bondConnEvent, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hvw, hcard⟩
      refine ⟨hvw, fun hinf ↦ hinf.2 (Set.encard_lt_top_iff.mp ?_)⟩
      rw [hcard]
      exact ENat.natCast_lt_top (n + 1)
    · intro h
      have hfin : (G.bondCluster ω v).Finite :=
        Set.not_infinite.mp fun hinf ↦ h.2 ⟨h.1, hinf⟩
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.encard_lt_top.ne
      cases k with
      | zero =>
        have hle : (1 : ℕ∞) ≤ (G.bondCluster ω v).encard := by
          simpa using Set.encard_le_encard
            (Set.singleton_subset_iff.mpr (G.self_mem_bondCluster ω v))
        rw [← hk] at hle
        exact absurd hle (by decide)
      | succ n =>
        exact ⟨n, h.1, hk.symm⟩
  have hmeas_union : G.bondMeasure p (⋃ n : ℕ, En n) = ∑' n : ℕ, G.bondMeasure p (En n) :=
    measure_iUnion hdisj hmeas_n
  have hne_top : (∑' n : ℕ, G.bondMeasure p (En n)) ≠ ∞ := by
    rw [← hmeas_union]
    exact measure_ne_top _ _
  have hsum : HasSum (fun n : ℕ ↦ (G.bondMeasure p).real (En n))
      ((G.bondMeasure p).real (⋃ n : ℕ, En n)) := by
    have h1 : HasSum (fun n : ℕ ↦ (G.bondMeasure p (En n)).toReal)
        (∑' n : ℕ, (G.bondMeasure p (En n)).toReal) := ENNReal.hasSum_toReal hne_top
    have heq_tsum : (∑' n : ℕ, (G.bondMeasure p (En n)).toReal) =
        (G.bondMeasure p (⋃ n : ℕ, En n)).toReal := by
      refine (ENNReal.ofReal_eq_ofReal_iff
        (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).mp ?_
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _), hmeas_union,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) h1.summable]
      exact tsum_congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [heq_tsum] at h1
    exact h1
  have hsub : Einf ⊆ E := fun _ h ↦ h.1
  rw [hunion, measureReal_sdiff hsub hmeas_inf (measure_ne_top _ _)] at hsum
  dsimp only [E, Einf, En] at hsum
  rw [bondTwoPoint_def, bondInfTwoPoint_def]
  exact hsum

/-- Exact cluster-size partition of the bond two-point function over countable $V$:
$B(v, w) = \sum_{n=1}^\infty B_n(v, w) + B_\infty(v, w)$. In the regime `G.bondTheta p v = 0`,
`bondInfTwoPoint G p v w = 0`, recovering `main.tex` eq. (7). -/
theorem bondTwoPoint_eq_tsum_add_inf (p : unitInterval) (v w : V) :
    G.bondTwoPoint p v w =
      (∑' n : ℕ, bondClusterTwoPoint G p (n + 1) v w) + bondInfTwoPoint G p v w := by
  rw [(hasSum_bondClusterTwoPoint G p v w).tsum_eq, sub_add_cancel]

end ClusterSizePartition

/-! ### 2. Row/column sum bound and the bounded operator $B_n$ on $\ell^2(V)$ -/

section BoundedClusterOperator

variable {V : Type*} [Countable V] (G : SimpleGraph V)

private lemma finset_sum_bondClusterTwoPoint_le (p : unitInterval) (n : ℕ) (v : V)
    (s : Finset V) :
    ∑ w ∈ s, bondClusterTwoPoint G p n v w ≤ (n : ℝ) := by
  classical
  have hint :
      ∑ w ∈ s, bondClusterTwoPoint G p n v w =
        ∫ ω, (∑ w ∈ s, (bondClusterSizeEvent G n v w).indicator (fun _ ↦ (1 : ℝ)) ω)
          ∂G.bondMeasure p := by
    rw [integral_finset_sum_real (G.bondMeasure p) s _ fun w _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_bondClusterSizeEvent G n v w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [bondClusterTwoPoint_def]
    exact (integral_indicator_one (measurableSet_bondClusterSizeEvent G n v w)).symm
  rw [hint]
  have hpt :
      ∀ ω : G.edgeSet → Bool,
        ∑ w ∈ s, (bondClusterSizeEvent G n v w).indicator (fun _ ↦ (1 : ℝ)) ω ≤ (n : ℝ) := by
    intro ω
    by_cases hcard : (G.bondCluster ω v).encard = (n : ℕ∞)
    · have hfin : (G.bondCluster ω v).Finite :=
        Set.encard_lt_top_iff.mp (hcard ▸ ENat.natCast_lt_top n)
      have hncard : (G.bondCluster ω v).ncard = n := by
        rw [Set.ncard_def, hcard, ENat.toNat_natCast]
      let sw : Finset V := s.filter (fun w ↦ w ∈ G.bondCluster ω v)
      have hsum_eq :
          ∑ w ∈ s, (bondClusterSizeEvent G n v w).indicator (fun _ ↦ (1 : ℝ)) ω =
            (sw.card : ℝ) := by
        have hrew :
            ∑ w ∈ s, (bondClusterSizeEvent G n v w).indicator (fun _ ↦ (1 : ℝ)) ω =
              ∑ w ∈ s, if w ∈ G.bondCluster ω v then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : w ∈ G.bondCluster ω v
          · have hmem : ω ∈ bondClusterSizeEvent G n v w := ⟨hw, hcard⟩
            rw [Set.indicator_of_mem hmem, ite_eq_left hw]
          · have hnot : ω ∉ bondClusterSizeEvent G n v w := fun h ↦ hw h.1
            rw [Set.indicator_of_notMem hnot, ite_eq_right hw]
        rw [hrew, Finset.sum_boole]
      have hsub : (sw : Set V) ⊆ G.bondCluster ω v := fun w hw ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      have hcard_le : sw.card ≤ n := by
        rw [← Set.ncard_coe_finset sw, ← hncard]
        exact Set.ncard_le_ncard hsub hfin
      rw [hsum_eq]
      exact Nat.cast_le.mpr hcard_le
    · have hzero :
          ∑ w ∈ s, (bondClusterSizeEvent G n v w).indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hnot : ω ∉ bondClusterSizeEvent G n v w := fun h ↦ hcard h.2
        rw [Set.indicator_of_notMem hnot]
      rw [hzero]
      exact Nat.cast_nonneg n
  calc
    ∫ ω, (∑ w ∈ s, (bondClusterSizeEvent G n v w).indicator (fun _ ↦ (1 : ℝ)) ω)
        ∂G.bondMeasure p
      ≤ ∫ _ : G.edgeSet → Bool, (n : ℝ) ∂G.bondMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦
          Finset.sum_nonneg fun w _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
          (integrable_const (n : ℝ)) (Filter.Eventually.of_forall hpt)
    _ = (n : ℝ) := by simp

/-- Over a countable vertex set $V$, each row $w \mapsto B_n(v, w)$ of the cluster-size
restricted two-point kernel is summable. -/
theorem summable_bondClusterTwoPoint (p : unitInterval) (n : ℕ) (v : V) :
    Summable (fun w : V ↦ bondClusterTwoPoint G p n v w) :=
  summable_of_sum_le (fun w ↦ bondClusterTwoPoint_nonneg G p n v w)
    (finset_sum_bondClusterTwoPoint_le G p n v)

/-- Over a countable vertex set $V$, each row and column sum of $B_n$ is bounded above by $n$:
$\sum_{w \in V} B_n(v, w) \le n$. -/
theorem tsum_bondClusterTwoPoint_le (p : unitInterval) (n : ℕ) (v : V) :
    ∑' w : V, bondClusterTwoPoint G p n v w ≤ (n : ℝ) :=
  Real.tsum_le_of_sum_le (fun w ↦ bondClusterTwoPoint_nonneg G p n v w)
    (finset_sum_bondClusterTwoPoint_le G p n v)

omit [Countable V] in
private lemma summable_sq_lp (f : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun w : V ↦ ((f : V → ℝ) w) ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  refine ((lp.memℓp f).summable hp).congr fun w ↦ ?_
  simp

omit [Countable V] in
private lemma tsum_sq_lp_eq_norm_sq (f : lp (fun _ : V ↦ ℝ) 2) :
    ∑' w : V, ((f : V → ℝ) w) ^ 2 = ‖f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_rpow_eq_tsum hp f
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  refine tsum_congr fun w ↦ ?_
  simp

omit [Countable V] in
private lemma summable_bondClusterTwoPoint_mul_sq (p : unitInterval) (n : ℕ) (v : V)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun w : V ↦ bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun w ↦ mul_nonneg (bondClusterTwoPoint_nonneg G p n v w) (sq_nonneg _))
    (fun w ↦ ?_) (summable_sq_lp f)
  calc
    bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2
      ≤ 1 * ((f : V → ℝ) w) ^ 2 :=
        mul_le_mul_of_nonneg_right (bondClusterTwoPoint_le_one G p n v w) (sq_nonneg _)
    _ = ((f : V → ℝ) w) ^ 2 := one_mul _

private lemma summable_bondClusterTwoPoint_mul (p : unitInterval) (n : ℕ) (v : V)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun w : V ↦ bondClusterTwoPoint G p n v w * (f : V → ℝ) w) := by
  have hmaj :
      Summable (fun w : V ↦
        (1 / 2 : ℝ) * bondClusterTwoPoint G p n v w +
          (1 / 2 : ℝ) * (bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2)) :=
    ((summable_bondClusterTwoPoint G p n v).mul_left (1 / 2)).add
      ((summable_bondClusterTwoPoint_mul_sq G p n v f).mul_left (1 / 2))
  refine Summable.of_norm_bounded hmaj fun w ↦ ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (bondClusterTwoPoint_nonneg G p n v w)]
  have habs : |(f : V → ℝ) w| ≤ (1 + ((f : V → ℝ) w) ^ 2) / 2 := by
    linarith [sq_nonneg (|(f : V → ℝ) w| - 1), sq_abs ((f : V → ℝ) w)]
  calc
    bondClusterTwoPoint G p n v w * |(f : V → ℝ) w|
      ≤ bondClusterTwoPoint G p n v w * ((1 + ((f : V → ℝ) w) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left habs (bondClusterTwoPoint_nonneg G p n v w)
    _ = (1 / 2 : ℝ) * bondClusterTwoPoint G p n v w +
          (1 / 2 : ℝ) * (bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2) := by
        ring

private lemma sq_tsum_bondClusterTwoPoint_mul_le (p : unitInterval) (n : ℕ) (v : V)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    (∑' w : V, bondClusterTwoPoint G p n v w * (f : V → ℝ) w) ^ 2 ≤
      (n : ℝ) * ∑' w : V, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2 := by
  have ht :
      Tendsto (fun s : Finset V ↦
        (∑ w ∈ s, bondClusterTwoPoint G p n v w * (f : V → ℝ) w) ^ 2)
        atTop (nhds ((∑' w : V, bondClusterTwoPoint G p n v w * (f : V → ℝ) w) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp
      (summable_bondClusterTwoPoint_mul G p n v f).hasSum
  refine le_of_tendsto' ht fun s ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun w ↦ Real.sqrt (bondClusterTwoPoint G p n v w))
    (fun w ↦ Real.sqrt (bondClusterTwoPoint G p n v w) * (f : V → ℝ) w)
  have h1 :
      (∑ w ∈ s, Real.sqrt (bondClusterTwoPoint G p n v w) *
        (Real.sqrt (bondClusterTwoPoint G p n v w) * (f : V → ℝ) w)) =
        ∑ w ∈ s, bondClusterTwoPoint G p n v w * (f : V → ℝ) w := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (bondClusterTwoPoint_nonneg G p n v w)]
  have h2 :
      (∑ w ∈ s, Real.sqrt (bondClusterTwoPoint G p n v w) ^ 2) =
        ∑ w ∈ s, bondClusterTwoPoint G p n v w :=
    Finset.sum_congr rfl fun w _ ↦
      Real.sq_sqrt (bondClusterTwoPoint_nonneg G p n v w)
  have h3 :
      (∑ w ∈ s, (Real.sqrt (bondClusterTwoPoint G p n v w) * (f : V → ℝ) w) ^ 2) =
        ∑ w ∈ s, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (bondClusterTwoPoint_nonneg G p n v w)]
  rw [h1, h2, h3] at hcs
  have hrow : ∑ w ∈ s, bondClusterTwoPoint G p n v w ≤ (n : ℝ) :=
    (Summable.sum_le_tsum s (fun w _ ↦ bondClusterTwoPoint_nonneg G p n v w)
      (summable_bondClusterTwoPoint G p n v)).trans (tsum_bondClusterTwoPoint_le G p n v)
  have hcol :
      ∑ w ∈ s, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2 ≤
        ∑' w : V, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2 :=
    Summable.sum_le_tsum s
      (fun w _ ↦ mul_nonneg (bondClusterTwoPoint_nonneg G p n v w) (sq_nonneg _))
      (summable_bondClusterTwoPoint_mul_sq G p n v f)
  exact hcs.trans (mul_le_mul hrow hcol
    (Finset.sum_nonneg fun w _ ↦
      mul_nonneg (bondClusterTwoPoint_nonneg G p n v w) (sq_nonneg _))
    (Nat.cast_nonneg n))

private lemma summable_prod_bondClusterTwoPoint_mul_sq (p : unitInterval) (n : ℕ)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun vw : V × V ↦
      bondClusterTwoPoint G p n vw.1 vw.2 * ((f : V → ℝ) vw.2) ^ 2) := by
  have hswap :
      Summable (fun wv : V × V ↦
        bondClusterTwoPoint G p n wv.2 wv.1 * ((f : V → ℝ) wv.1) ^ 2) := by
    refine (summable_prod_of_nonneg
      (fun wv : V × V ↦
        mul_nonneg (bondClusterTwoPoint_nonneg G p n wv.2 wv.1) (sq_nonneg _))).mpr
      ⟨fun w ↦ ?_, ?_⟩
    · simpa [bondClusterTwoPoint_symm G p n _ w] using
        (summable_bondClusterTwoPoint G p n w).mul_right (((f : V → ℝ) w) ^ 2)
    · refine Summable.of_nonneg_of_le
        (fun w ↦ tsum_nonneg fun v ↦
          mul_nonneg (bondClusterTwoPoint_nonneg G p n v w) (sq_nonneg _))
        (fun w ↦ ?_) ((summable_sq_lp f).mul_left (n : ℝ))
      have hsymm :
          (∑' v : V, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2) =
            (∑' v : V, bondClusterTwoPoint G p n w v) * ((f : V → ℝ) w) ^ 2 := by
        simp_rw [bondClusterTwoPoint_symm G p n _ w]
        exact tsum_mul_right
      rw [hsymm]
      exact mul_le_mul_of_nonneg_right (tsum_bondClusterTwoPoint_le G p n w) (sq_nonneg _)
  exact ((Equiv.prodComm V V).summable_iff (f := fun vw : V × V ↦
    bondClusterTwoPoint G p n vw.1 vw.2 * ((f : V → ℝ) vw.2) ^ 2)).mp hswap

private lemma summable_outer_bondClusterTwoPoint_mul_sq (p : unitInterval) (n : ℕ)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun v : V ↦
      ∑' w : V, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2) :=
  ((summable_prod_of_nonneg (fun vw : V × V ↦
    mul_nonneg (bondClusterTwoPoint_nonneg G p n vw.1 vw.2) (sq_nonneg _))).mp
    (summable_prod_bondClusterTwoPoint_mul_sq G p n f)).2

private lemma tsum_bondClusterTwoPoint_mul_sq_le (p : unitInterval) (n : ℕ)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    (∑' v : V, ∑' w : V, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2) ≤
      (n : ℝ) * ‖f‖ ^ 2 := by
  have hprod :
      Summable (Function.uncurry fun v w : V ↦
        bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2) :=
    summable_prod_bondClusterTwoPoint_mul_sq G p n f
  rw [hprod.tsum_comm.symm]
  calc
    ∑' w : V, ∑' v : V, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2
      = ∑' w : V, (∑' v : V, bondClusterTwoPoint G p n w v) * ((f : V → ℝ) w) ^ 2 := by
        refine tsum_congr fun w ↦ ?_
        simp_rw [bondClusterTwoPoint_symm G p n _ w]
        exact tsum_mul_right
    _ ≤ ∑' w : V, (n : ℝ) * ((f : V → ℝ) w) ^ 2 := by
        refine Summable.tsum_le_tsum (fun w ↦ ?_) ?_ ((summable_sq_lp f).mul_left (n : ℝ))
        · exact mul_le_mul_of_nonneg_right (tsum_bondClusterTwoPoint_le G p n w) (sq_nonneg _)
        · refine Summable.of_nonneg_of_le
            (fun w ↦ mul_nonneg (tsum_nonneg fun v ↦ bondClusterTwoPoint_nonneg G p n w v)
              (sq_nonneg _))
            (fun w ↦ mul_le_mul_of_nonneg_right (tsum_bondClusterTwoPoint_le G p n w) (sq_nonneg _))
            ((summable_sq_lp f).mul_left (n : ℝ))
    _ = (n : ℝ) * ∑' w : V, ((f : V → ℝ) w) ^ 2 := tsum_mul_left
    _ = (n : ℝ) * ‖f‖ ^ 2 := by rw [tsum_sq_lp_eq_norm_sq]

private lemma memℓp_clusterCardOp (p : unitInterval) (n : ℕ) (f : lp (fun _ : V ↦ ℝ) 2) :
    Memℓp (fun v : V ↦ ∑' w : V, bondClusterTwoPoint G p n v w * (f : V → ℝ) w) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp]
  have houter := (summable_outer_bondClusterTwoPoint_mul_sq G p n f).mul_left (n : ℝ)
  have hsq :
      Summable (fun v : V ↦
        (∑' w : V, bondClusterTwoPoint G p n v w * (f : V → ℝ) w) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun v ↦ sq_tsum_bondClusterTwoPoint_mul_le G p n v f) houter
  refine hsq.congr fun v ↦ ?_
  simp

private noncomputable def clusterCardOpLinear (p : unitInterval) (n : ℕ) :
    lp (fun _ : V ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : V ↦ ℝ) 2 where
  toFun f := ⟨fun v ↦ ∑' w : V, bondClusterTwoPoint G p n v w * (f : V → ℝ) w,
    memℓp_clusterCardOp G p n f⟩
  map_add' f g := by
    ext v
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    exact (summable_bondClusterTwoPoint_mul G p n v f).tsum_add
      (summable_bondClusterTwoPoint_mul G p n v g)
  map_smul' c f := by
    ext v
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hmul :
        (fun w : V ↦ bondClusterTwoPoint G p n v w * (c * (f : V → ℝ) w)) =
          fun w : V ↦ c * (bondClusterTwoPoint G p n v w * (f : V → ℝ) w) := by
      ext w
      ring
    rw [hmul, tsum_mul_left]

private lemma norm_clusterCardOpLinear_le (p : unitInterval) (n : ℕ)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    ‖clusterCardOpLinear G p n f‖ ≤ (n : ℝ) * ‖f‖ := by
  have hsq_le : ‖clusterCardOpLinear G p n f‖ ^ 2 ≤ ((n : ℝ) * ‖f‖) ^ 2 := by
    rw [← tsum_sq_lp_eq_norm_sq]
    have houter := (summable_outer_bondClusterTwoPoint_mul_sq G p n f).mul_left (n : ℝ)
    calc
      ∑' v : V, (∑' w : V, bondClusterTwoPoint G p n v w * (f : V → ℝ) w) ^ 2
        ≤ ∑' v : V,
            (n : ℝ) * ∑' w : V, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2 :=
          Summable.tsum_le_tsum (fun v ↦ sq_tsum_bondClusterTwoPoint_mul_le G p n v f)
            (summable_sq_lp (clusterCardOpLinear G p n f)) houter
      _ = (n : ℝ) * ∑' v : V,
            ∑' w : V, bondClusterTwoPoint G p n v w * ((f : V → ℝ) w) ^ 2 := tsum_mul_left
      _ ≤ (n : ℝ) * ((n : ℝ) * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_bondClusterTwoPoint_mul_sq_le G p n f)
            (Nat.cast_nonneg n)
      _ = ((n : ℝ) * ‖f‖) ^ 2 := by ring
  by_contra! hlt
  have hprod_nn : 0 ≤ (n : ℝ) * ‖f‖ := mul_nonneg (Nat.cast_nonneg n) (norm_nonneg f)
  have hsum_pos : 0 < ‖clusterCardOpLinear G p n f‖ + (n : ℝ) * ‖f‖ := by
    linarith [norm_nonneg (clusterCardOpLinear G p n f), hprod_nn]
  nlinarith

/-- The bounded linear operator $B_n : \ell^2(V) \to_L \ell^2(V)$ with kernel
$B_n(v, w) = \mathbb{P}_{G, p}(v \leftrightarrow w,\, |\mathcal{C}(v)| = n)$, constructed via
Schur's test from $\sum_{w \in V} B_n(v, w) \le n$. -/
noncomputable def clusterCardOp (p : unitInterval) (n : ℕ) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  (clusterCardOpLinear G p n).mkContinuous (n : ℝ) (norm_clusterCardOpLinear_le G p n)

/-- Coordinate evaluation of `clusterCardOp G p n f`. -/
@[simp, grind =]
theorem clusterCardOp_apply (p : unitInterval) (n : ℕ)
    (f : lp (fun _ : V ↦ ℝ) 2) (v : V) :
    (clusterCardOp G p n f : V → ℝ) v =
      ∑' w : V, bondClusterTwoPoint G p n v w * (f : V → ℝ) w := by
  rfl

/-- Schur-test operator norm bound $\|B_n\| \le n$ on $\ell^2(V)$. -/
theorem opNorm_clusterCardOp_le (p : unitInterval) (n : ℕ) :
    ‖clusterCardOp G p n‖ ≤ (n : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg n) _

/-- At cluster size $n = 0$, `clusterCardOp G p 0` is the zero operator. -/
@[simp]
theorem clusterCardOp_zero (p : unitInterval) :
    clusterCardOp G p 0 = 0 := by
  ext f v
  simp

private lemma summable_prod_bondClusterTwoPoint_mul_mul (p : unitInterval) (n : ℕ)
    (f g : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun vw : V × V ↦
      bondClusterTwoPoint G p n vw.1 vw.2 * (f : V → ℝ) vw.2 * (g : V → ℝ) vw.1) := by
  have h1 :
      Summable (fun vw : V × V ↦
        (1 / 2 : ℝ) * (bondClusterTwoPoint G p n vw.1 vw.2 * ((f : V → ℝ) vw.2) ^ 2)) :=
    (summable_prod_bondClusterTwoPoint_mul_sq G p n f).mul_left (1 / 2)
  have h2 :
      Summable (fun vw : V × V ↦
        (1 / 2 : ℝ) * (bondClusterTwoPoint G p n vw.1 vw.2 * ((g : V → ℝ) vw.1) ^ 2)) := by
    have hswap :
        Summable (fun vw : V × V ↦
          bondClusterTwoPoint G p n vw.2 vw.1 * ((g : V → ℝ) vw.1) ^ 2) :=
      ((Equiv.prodComm V V).summable_iff (f := fun vw : V × V ↦
        bondClusterTwoPoint G p n vw.2 vw.1 * ((g : V → ℝ) vw.1) ^ 2)).mp
        (summable_prod_bondClusterTwoPoint_mul_sq G p n g)
    refine (hswap.mul_left (1 / 2 : ℝ)).congr fun vw ↦ ?_
    simp [bondClusterTwoPoint_symm G p n vw.1 vw.2]
  refine Summable.of_norm_bounded (h1.add h2) fun vw ↦ ?_
  rw [Real.norm_eq_abs, mul_assoc, abs_mul,
    abs_of_nonneg (bondClusterTwoPoint_nonneg G p n vw.1 vw.2)]
  have habs :
      |(f : V → ℝ) vw.2 * (g : V → ℝ) vw.1| ≤
        (((f : V → ℝ) vw.2) ^ 2 + ((g : V → ℝ) vw.1) ^ 2) / 2 := by
    rw [abs_mul]
    linarith [sq_nonneg (|(f : V → ℝ) vw.2| - |(g : V → ℝ) vw.1|),
      sq_abs ((f : V → ℝ) vw.2), sq_abs ((g : V → ℝ) vw.1)]
  calc
    bondClusterTwoPoint G p n vw.1 vw.2 * |(f : V → ℝ) vw.2 * (g : V → ℝ) vw.1|
      ≤ bondClusterTwoPoint G p n vw.1 vw.2 *
          ((((f : V → ℝ) vw.2) ^ 2 + ((g : V → ℝ) vw.1) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left habs (bondClusterTwoPoint_nonneg G p n vw.1 vw.2)
    _ = (1 / 2 : ℝ) * (bondClusterTwoPoint G p n vw.1 vw.2 * ((f : V → ℝ) vw.2) ^ 2) +
          (1 / 2 : ℝ) * (bondClusterTwoPoint G p n vw.1 vw.2 * ((g : V → ℝ) vw.1) ^ 2) := by
        ring

/-- Symmetry of the bounded operator `clusterCardOp G p n` on $\ell^2(V)$:
$\langle B_n f, g \rangle = \langle f, B_n g \rangle$. -/
theorem isSymmetric_clusterCardOp (p : unitInterval) (n : ℕ) :
    (clusterCardOp G p n : lp (fun _ : V ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : V ↦ ℝ) 2).IsSymmetric := by
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hprod :
      Summable (Function.uncurry fun v w : V ↦
        bondClusterTwoPoint G p n v w * (f : V → ℝ) w * (g : V → ℝ) v) :=
    summable_prod_bondClusterTwoPoint_mul_mul G p n f g
  calc
    ∑' v : V, ⟪(clusterCardOp G p n f : V → ℝ) v, (g : V → ℝ) v⟫_ℝ
      = ∑' v : V, (∑' w : V, bondClusterTwoPoint G p n v w * (f : V → ℝ) w) * (g : V → ℝ) v := by
        refine tsum_congr fun v ↦ ?_
        simp [clusterCardOp_apply, mul_comm]
    _ = ∑' v : V, ∑' w : V,
          bondClusterTwoPoint G p n v w * (f : V → ℝ) w * (g : V → ℝ) v :=
        tsum_congr fun _ ↦ tsum_mul_right.symm
    _ = ∑' w : V, ∑' v : V,
          bondClusterTwoPoint G p n v w * (f : V → ℝ) w * (g : V → ℝ) v :=
        hprod.tsum_comm.symm
    _ = ∑' w : V, (f : V → ℝ) w *
          ∑' v : V, bondClusterTwoPoint G p n w v * (g : V → ℝ) v := by
        refine tsum_congr fun w ↦ ?_
        rw [← tsum_mul_left]
        refine tsum_congr fun v ↦ ?_
        rw [bondClusterTwoPoint_symm G p n v w]
        ring
    _ = ∑' w : V, ⟪(f : V → ℝ) w, (clusterCardOp G p n g : V → ℝ) w⟫_ℝ := by
        refine tsum_congr fun w ↦ ?_
        simp [clusterCardOp_apply, mul_comm]

end BoundedClusterOperator

/-! ### 3. Aizenman–Newman positivity of $B_n$ -/

section AizenmanNewmanPositivity

private lemma finset_double_sum_cluster_squares {V : Type*} (H : SimpleGraph V) (n : ℕ)
    (s : Finset V) (c : V → ℝ) :
    0 ≤ ∑ v ∈ s, ∑ w ∈ s,
      c v * c w *
        @ite ℝ (H.Reachable v w ∧ {u : V | H.Reachable v u}.encard = (n : ℕ∞))
          (Classical.propDecidable _) 1 0 := by
  classical
  let block : V → Finset V := fun v ↦ s.filter (fun w ↦ H.Reachable v w)
  let P : Finset (Finset V) := s.image block
  have hblock_eq : ∀ {v₁ v₂ : V}, H.Reachable v₁ v₂ → block v₁ = block v₂ := by
    intro v₁ v₂ h12
    ext w
    simp only [block, Finset.mem_filter]
    exact and_congr_right fun _ ↦ ⟨h12.symm.trans, h12.trans⟩
  have hdisj : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hB
    have hx1 : H.Reachable v₁ x := (Finset.mem_filter.mp hxA).2
    have hx2 : H.Reachable v₂ x := (Finset.mem_filter.mp hxB).2
    exact hAB (hblock_eq (hx1.trans hx2.symm))
  have hbiUnion : P.biUnion id = s := by
    ext v
    rw [Finset.mem_biUnion]
    refine ⟨?_, fun hv ↦ ⟨block v, Finset.mem_image_of_mem block hv,
      Finset.mem_filter.mpr ⟨hv, Reachable.refl v⟩⟩⟩
    rintro ⟨A, hA, hvA⟩
    rw [id_eq] at hvA
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
    exact (Finset.mem_filter.mp hvA).1
  have houter :
      (∑ v ∈ s, ∑ w ∈ s,
        c v * c w *
          @ite ℝ (H.Reachable v w ∧ {u : V | H.Reachable v u}.encard = (n : ℕ∞))
            (Classical.propDecidable _) 1 0) =
        ∑ A ∈ P, ∑ v ∈ A, ∑ w ∈ s,
          c v * c w *
            @ite ℝ (H.Reachable v w ∧ {u : V | H.Reachable v u}.encard = (n : ℕ∞))
              (Classical.propDecidable _) 1 0 := by
    have hbi := Finset.sum_biUnion (f := fun v : V ↦ ∑ w ∈ s,
      c v * c w *
        @ite ℝ (H.Reachable v w ∧ {u : V | H.Reachable v u}.encard = (n : ℕ∞))
          (Classical.propDecidable _) 1 0) hdisj
    rw [hbiUnion] at hbi
    exact hbi
  rw [houter]
  refine Finset.sum_nonneg fun A hA ↦ ?_
  obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hA
  have hinner :
      ∑ v ∈ block v₀, ∑ w ∈ s,
        c v * c w *
          @ite ℝ (H.Reachable v w ∧ {u : V | H.Reachable v u}.encard = (n : ℕ∞))
            (Classical.propDecidable _) 1 0 =
        if {u : V | H.Reachable v₀ u}.encard = (n : ℕ∞) then
          (∑ v ∈ block v₀, c v) ^ 2
        else 0 := by
    have hrow :
        ∀ v ∈ block v₀,
          (∑ w ∈ s,
            c v * c w *
              @ite ℝ (H.Reachable v w ∧ {u : V | H.Reachable v u}.encard = (n : ℕ∞))
                (Classical.propDecidable _) 1 0) =
            if {u : V | H.Reachable v₀ u}.encard = (n : ℕ∞) then
              ∑ w ∈ block v₀, c v * c w
            else 0 := by
      intro v hv
      have hv₀v : H.Reachable v₀ v := (Finset.mem_filter.mp hv).2
      have hcl : {u : V | H.Reachable v u} = {u : V | H.Reachable v₀ u} :=
        reachable_symm_iff_bondCluster_eq hv₀v.symm
      rw [hcl]
      by_cases hcard : {u : V | H.Reachable v₀ u}.encard = (n : ℕ∞)
      · rw [ite_eq_left hcard, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hvw : H.Reachable v₀ w
        · have hvw' : H.Reachable v w := hv₀v.symm.trans hvw
          simp [hvw, hvw', hcard]
        · have hvw' : ¬ H.Reachable v w := fun h ↦ hvw (hv₀v.trans h)
          simp [hvw, hvw']
      · rw [ite_eq_right hcard]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        simp [hcard]
    rw [Finset.sum_congr rfl hrow]
    by_cases hcard : {u : V | H.Reachable v₀ u}.encard = (n : ℕ∞)
    · simp only [hcard, ↓reduceIte, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    · simp [hcard]
  rw [hinner]
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma inner_clusterCardOp_finset_single_nonneg {V : Type*} [Countable V] [DecidableEq V]
    (G : SimpleGraph V) (p : unitInterval) (n : ℕ) (s : Finset V) (c : V → ℝ) :
    0 ≤ ⟪clusterCardOp G p n (∑ v ∈ s, lp.single 2 v (c v)),
      ∑ v ∈ s, lp.single 2 v (c v)⟫_ℝ := by
  have hexpand :
      ⟪clusterCardOp G p n (∑ v ∈ s, lp.single 2 v (c v)),
        ∑ w ∈ s, lp.single 2 w (c w)⟫_ℝ =
      ∑ v ∈ s, ∑ w ∈ s, c v * c w * bondClusterTwoPoint G p n v w := by
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [lp.inner_single_right, clusterCardOp_apply, tsum_eq_single v]
    · simp only [lp.single_apply, Pi.single_eq_same, RCLike.inner_apply, RCLike.conj_to_real]
      rw [bondClusterTwoPoint_symm G p n w v]
      ring
    · intro u huv
      simp [lp.single_apply, Pi.single_eq_of_ne huv]
  rw [hexpand]
  have hint :
      ∑ v ∈ s, ∑ w ∈ s, c v * c w * bondClusterTwoPoint G p n v w =
        ∫ ω,
          (∑ v ∈ s, ∑ w ∈ s,
            c v * c w * (bondClusterSizeEvent G n v w).indicator (fun _ ↦ (1 : ℝ)) ω)
          ∂G.bondMeasure p := by
    have h1 :
        ∑ v ∈ s, ∑ w ∈ s, c v * c w * bondClusterTwoPoint G p n v w =
          ∑ v ∈ s, ∫ ω, (∑ w ∈ s,
            c v * c w * (bondClusterSizeEvent G n v w).indicator (fun _ ↦ (1 : ℝ)) ω)
            ∂G.bondMeasure p := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [integral_finset_sum_real (G.bondMeasure p) s _ fun w _ ↦
        ((integrable_const (1 : ℝ)).indicator
          (measurableSet_bondClusterSizeEvent G n v w)).const_mul _]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [integral_const_mul, bondClusterTwoPoint_def]
      congr 1
      exact (integral_indicator_one (measurableSet_bondClusterSizeEvent G n v w)).symm
    rw [h1, integral_finset_sum_real (G.bondMeasure p) s _ fun v _ ↦
      integrable_finset_sum_real (G.bondMeasure p) s _ fun w _ ↦
        ((integrable_const (1 : ℝ)).indicator
          (measurableSet_bondClusterSizeEvent G n v w)).const_mul _]
  rw [hint]
  refine integral_nonneg fun ω ↦ ?_
  have hpt := finset_double_sum_cluster_squares (G.bondOpenGraph ω) n s c
  refine hpt.trans_eq ?_
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1

/-- **Aizenman–Newman positivity** (`main.tex`, lines 204–215): over a countable vertex set $V$,
each cluster-size restricted operator `clusterCardOp G p n` is a positive bounded operator on
$\ell^2(V)$, i.e. it is symmetric and $\langle B_n f, f \rangle \ge 0$ for all $f \in \ell^2(V)$. -/
theorem isPositive_clusterCardOp {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (n : ℕ) :
    (clusterCardOp G p n).IsPositive := by
  classical
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨isSymmetric_clusterCardOp G p n, fun f ↦ ?_⟩
  have hsum : HasSum (fun v : V ↦ lp.single 2 v ((f : V → ℝ) v)) f :=
    lp.hasSum_single (by simp) f
  have hcont : Continuous (fun g : lp (fun _ : V ↦ ℝ) 2 ↦ ⟪clusterCardOp G p n g, g⟫_ℝ) :=
    (clusterCardOp G p n).continuous.inner continuous_id
  exact isClosed_Ici.mem_of_tendsto (hcont.continuousAt.tendsto.comp hsum)
    (Filter.Eventually.of_forall fun s ↦
      inner_clusterCardOp_finset_single_nonneg G p n s (fun v ↦ (f : V → ℝ) v))

end AizenmanNewmanPositivity

/-! ### 4. Automorphism commutation -/

section AutomorphismCommutation

/-- Over a countable vertex set $V$, `clusterCardOp G p n` commutes with the unitary operator
`l2Isometry φ` induced by any graph automorphism `φ : G ≃g G`. -/
theorem clusterCardOp_commute_l2Isometry {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (n : ℕ) (φ : G ≃g G) :
    Commute (clusterCardOp G p n)
      (l2Isometry φ : lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) := by
  ext f v
  change (clusterCardOp G p n (l2Isometry φ f) : V → ℝ) v =
    (l2Isometry φ (clusterCardOp G p n f) : V → ℝ) v
  rw [clusterCardOp_apply, l2Isometry_apply, clusterCardOp_apply, ← φ.toEquiv.tsum_eq]
  refine tsum_congr fun u ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, l2Isometry_apply, φ.symm_apply_apply]
  have hiso := bondClusterTwoPoint_iso φ p n (φ.symm v) u
  simp only [φ.apply_symm_apply] at hiso
  rw [hiso]

end AutomorphismCommutation

end Papers.arxiv_0907_1959
