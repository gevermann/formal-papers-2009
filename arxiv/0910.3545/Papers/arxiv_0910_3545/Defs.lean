module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Zlatanov, Ljupco Kocarev, "Random
   walks on networks: cumulative distribution of cover time", arXiv:0910.3545 (v1),
   https://arxiv.org/abs/0910.3545, DOI: https://doi.org/10.1103/PhysRevE.80.041102. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.MarkovChain.AbsorbingMarkovChain.Basic
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core Definitions for Random Walk Hitting, Commute, and Cover Distributions

Shared finite-state simple random walk transition matrices, path laws over
`SimpleGraph.randomWalkKernel`, hitting/commute/cover time observables, absorbing-state matrix
modifications, and two-copy commute-time block matrices for `arXiv:0910.3545v1`
("Random walks on networks: cumulative distribution of cover time", N. Zlatanov & L. Kocarev).

## Main declarations

* `Papers.«arxiv-0910.3545».walkMatrix`, `Papers.«arxiv-0910.3545».walkLaw`: simple random walk
  transition matrix `M` and coordinate-path probability law over `SimpleGraph.randomWalkKernel`.
* `Papers.«arxiv-0910.3545».hittingTime`, `Papers.«arxiv-0910.3545».hittingEvent`,
  `Papers.«arxiv-0910.3545».coverEvent`, `Papers.«arxiv-0910.3545».commuteTime`: pathwise
  first-passage, covering, and round-trip commute times and finite-horizon events.
* `Papers.«arxiv-0910.3545».absorbingMatrix`, `Papers.«arxiv-0910.3545».hittingCdfMatrix`,
  `Papers.«arxiv-0910.3545».hittingPmfMatrix`: absorbing-row modification `D_S` and matrix-power
  CDF and PMF formulas.
* `Papers.«arxiv-0910.3545».zeroRowMatrix`, `Papers.«arxiv-0910.3545».singleOneMatrix`,
  `Papers.«arxiv-0910.3545».commuteBlockMatrix`: two-copy block matrix `C` for commute times.
* `Papers.«arxiv-0910.3545».walkLaw_ae_zero`, `Papers.«arxiv-0910.3545».walkLaw_ae_adj`,
  `Papers.«arxiv-0910.3545».matrix_pow_apply_eq_walkLaw`: pathwise adjacency support and
  finite-horizon transition probability identities.

## Source correspondence

* `cov-time-final.tex:152-245` (Section II, Eqs. (1)–(2)): random walk matrix `M`,
  hitting time `h_{ij}`, union hitting time `h_{ix}`, absorbing matrices `D_j` and `D_{\mathbf{x}}`,
  commute time `\kappa_{ij}`, block matrix `C`, and cover time.

## Formalization notes

None in definitions; prose index slip in `cov-time-final.tex:182` (`k \neq j` vs `i \neq j`) is
clarified in the immediately following sentence of the source as replacing row `j` by `e_j`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_0910_3545

section WalkMatrix

private lemma walkMatrix_entry_congr {V : Type*} (G : SimpleGraph V) (x y : V)
    (d₁ d₂ : Decidable (x = y)) (r₁ r₂ : Decidable (G.Adj x y))
    (h₁ h₂ : Fintype (G.neighborSet x)) :
    (if @degree V G x h₁ = 0 then (@ite _ (x = y) d₁ (1 : ℝ) 0)
      else @ite _ (G.Adj x y) r₁ ((@degree V G x h₁ : ℝ)⁻¹) 0) =
    (if @degree V G x h₂ = 0 then (@ite _ (x = y) d₂ (1 : ℝ) 0)
      else @ite _ (G.Adj x y) r₂ ((@degree V G x h₂ : ℝ)⁻¹) 0) := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  have hr : r₁ = r₂ := Subsingleton.elim _ _
  have hh : h₁ = h₂ := Subsingleton.elim _ _
  subst hd hr hh; rfl

variable {V : Type*} [Fintype V]

/-- Simple random walk transition matrix `M` on a finite simple graph `G`: entry `(x, y)` is
`d(x)⁻¹` when `G.Adj x y`, `0` otherwise when `0 < d(x)`, and `1_{x = y}` at isolated vertices. -/
noncomputable def walkMatrix (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun x y ↦
    if G.degree x = 0 then (if x = y then 1 else 0)
    else if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0

lemma walkMatrix_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    [G.LocallyFinite] :
    walkMatrix G = Matrix.of fun x y ↦
      if G.degree x = 0 then (if x = y then 1 else 0)
      else if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0 := by
  ext x y
  simp only [walkMatrix, Matrix.of_apply]
  exact walkMatrix_entry_congr G x y _ _ _ _ _ _

lemma walkMatrix_apply_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
    {x : V} (hx : 0 < G.degree x) (y : V) :
    walkMatrix G x y = if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0 := by
  classical
  rw [walkMatrix_def, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne']

@[simp, grind =]
lemma walkMatrix_apply_of_adj (G : SimpleGraph V) [G.LocallyFinite] {x y : V} (hadj : G.Adj x y) :
    walkMatrix G x y = (G.degree x : ℝ)⁻¹ := by
  classical
  have hx : 0 < G.degree x := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G x y).mpr hadj⟩
  rw [walkMatrix_apply_of_degree_pos G hx y, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]

@[simp, grind =]
lemma walkMatrix_apply_of_not_adj_of_degree_pos (G : SimpleGraph V) [G.LocallyFinite]
    {x y : V} (hx : 0 < G.degree x) (hnadj : ¬ G.Adj x y) :
    walkMatrix G x y = 0 := by
  classical
  rw [walkMatrix_apply_of_degree_pos G hx y, ite_eq_right_iff.mpr fun h ↦ absurd h hnadj]

/-- Every vertex in a connected finite simple graph with `2 ≤ |V|` has positive degree. -/
lemma degree_pos_of_connected {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (x : V) : 0 < G.degree x := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨w⟩ := hG.preconnected x y
  cases w with
  | nil => exact absurd rfl hyx
  | cons hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset G x _).mpr hadj⟩

/-- For any finite simple graph `G`, `walkMatrix G` is row-stochastic. -/
theorem isStochasticMatrix_walkMatrix (G : SimpleGraph V) :
    IsStochasticMatrix (walkMatrix G) := by
  classical
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [walkMatrix_def, Matrix.of_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [walkMatrix_def]
    simp only [Matrix.of_apply]
    by_cases h0 : G.degree x = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hset : Finset.univ.filter (fun y : V ↦ G.Adj x y) = G.neighborFinset x := by
        ext y; simp [mem_neighborFinset]
      rw [hset, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0)]

/-- The Markov kernel induced by `walkMatrix G` coincides with `G.randomWalkKernel`. -/
theorem rowStochastic_walkMatrix_toKernel_eq [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) :
    Matrix.rowStochastic.toKernel (isStochasticMatrix_walkMatrix G).toRowStochastic =
      G.randomWalkKernel := by
  classical
  apply (Kernel.toMatrix_inj _ _).mp
  ext x y
  have h1 : (Matrix.rowStochastic.toKernel
      (isStochasticMatrix_walkMatrix G).toRowStochastic).toMatrix x y =
      (isStochasticMatrix_walkMatrix G).toRowStochastic.val x y := by simp
  rw [h1]
  change ((isStochasticMatrix_walkMatrix G).toRowStochastic.val x y : ℝ) =
    ((G.randomWalkKernel.toMatrix x y : ℝ≥0) : ℝ)
  rw [IsStochasticMatrix.coe_toRowStochastic_apply]
  have hreal : ((G.randomWalkKernel.toMatrix x y : ℝ≥0) : ℝ) = (G.randomWalkKernel x).real {y} := by
    rw [Kernel.toMatrix_apply, Measure.real_def]
    rfl
  rw [hreal, SimpleGraph.randomWalkKernel_def]
  have hvc : vertexConductance G.unitConductance x = (G.degree x : ℝ) := by
    rw [SimpleGraph.vertexConductance_unitConductance, G.ncard_neighborSet x]
  by_cases h0 : G.degree x = 0
  · have hvc0 : vertexConductance G.unitConductance x = 0 := by rw [hvc, h0, Nat.cast_zero]
    rw [conductanceKernel_apply_of_eq_zero hvc0, Measure.real_def,
      Measure.dirac_apply' _ (measurableSet_singleton _), walkMatrix_def,
      Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    split_ifs <;> simp
  · have hpos : 0 < G.degree x := Nat.pos_of_ne_zero h0
    have hvc_pos : 0 < vertexConductance G.unitConductance x := by
      rw [hvc]; exact Nat.cast_pos.mpr hpos
    rw [conductanceKernel_real_singleton_of_pos hvc_pos y, hvc,
      walkMatrix_apply_of_degree_pos G hpos y]
    by_cases hadj : G.Adj x y
    · rw [SimpleGraph.unitConductance_of_adj hadj,
        ite_eq_left_iff.mpr fun h ↦ absurd hadj h, NNReal.coe_one, one_div]
    · rw [SimpleGraph.unitConductance_of_not_adj hadj,
        ite_eq_right_iff.mpr fun h ↦ absurd h hadj, NNReal.coe_zero, zero_div]

end WalkMatrix

section WalkLaw

private lemma markovChainLaw_kernel_congr {V : Type*} [MeasurableSpace V] (ν : Measure V)
    {κ₁ κ₂ : Kernel V V} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) :
    markovChainLaw ν κ₁ = markovChainLaw ν κ₂ := by
  subst h; congr

variable {V : Type*}

/-- Canonical coordinate-path probability law of the simple random walk on `G` starting at `z`. -/
noncomputable def walkLaw [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (z : V) : Measure (ℕ → V) :=
  let _ := Fintype.ofFinite V
  markovChainLaw (Measure.dirac z) G.randomWalkKernel

lemma walkLaw_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (z : V) :
    walkLaw G z = markovChainLaw (Measure.dirac z) G.randomWalkKernel := by
  dsimp [walkLaw]
  congr
  exact Subsingleton.elim _ _

/-- Probability measure instance for `walkLaw G z`. -/
scoped instance instIsProbabilityMeasureWalkLaw [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (z : V) :
    IsProbabilityMeasure (walkLaw G z) := by
  let _ := Fintype.ofFinite V
  rw [walkLaw_def]
  infer_instance

lemma walkLaw_measure_ne_top [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (z : V) (A : Set (ℕ → V)) : walkLaw G z A ≠ ⊤ :=
  measure_ne_top (walkLaw G z) A

/-- Real-valued coordinate marginal identity for an arbitrary stochastic matrix `P`. -/
theorem markovChainLaw_eval_singleton_toReal [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {P : Matrix V V ℝ} (hP : IsStochasticMatrix P)
    (z y : V) (t : ℕ) :
    (markovChainLaw (Measure.dirac z) (Matrix.rowStochastic.toKernel hP.toRowStochastic)
      {ω : ℕ → V | ω t = y}).toReal = (P ^ t) z y := by
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  have hmem : markovChainLaw (Measure.dirac z) κ {ω : ℕ → V | ω t = y} =
      ENNReal.ofReal ((P ^ t) z y) := by
    rw [show {ω : ℕ → V | ω t = y} = (fun ω : ℕ → V ↦ ω t) ⁻¹' {y} from rfl,
      ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton y),
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ t).measurable,
      ← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ← ENNReal.ofReal_coe_nnreal,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply]
  rw [hmem, ENNReal.toReal_ofReal ((IsStochasticMatrix.pow hP t).nonneg z y)]

/-- Single-step distribution identity: the probability under `walkLaw G z` of being at `y` at
time `t` equals the `(z, y)` entry of `walkMatrix G ^ t`. -/
theorem walkLaw_eval_singleton [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (z y : V) (t : ℕ) :
    walkLaw G z {ω : ℕ → V | ω t = y} = ENNReal.ofReal ((walkMatrix G ^ t) z y) := by
  let hP := isStochasticMatrix_walkMatrix G
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  rw [walkLaw_def, markovChainLaw_kernel_congr _ (rowStochastic_walkMatrix_toKernel_eq G).symm,
    show {ω : ℕ → V | ω t = y} = (fun ω : ℕ → V ↦ ω t) ⁻¹' {y} from rfl,
    ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton y),
    Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ t).measurable,
    ← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ← ENNReal.ofReal_coe_nnreal,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply]

/-- Real-valued matrix power entry as a coordinate marginal probability under `walkLaw G z`. -/
theorem matrix_pow_apply_eq_walkLaw [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (z y : V) (t : ℕ) :
    (walkMatrix G ^ t) z y = (walkLaw G z {ω : ℕ → V | ω t = y}).toReal := by
  rw [walkLaw_eval_singleton,
    ENNReal.toReal_ofReal ((isStochasticMatrix_walkMatrix G).pow t |>.nonneg z y)]

/-- Almost surely under `walkLaw G z`, the trajectory begins at `z`. -/
theorem walkLaw_ae_zero [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (z : V) : ∀ᵐ ω ∂walkLaw G z, ω 0 = z := by
  let _ := Fintype.ofFinite V
  rw [walkLaw_def]
  exact markovChainLaw_dirac_ae_apply_zero G.randomWalkKernel z

/-- On a connected finite simple graph with `2 ≤ |V|`, almost every path under `walkLaw G z`
follows edges of `G` at every time step. -/
theorem walkLaw_ae_adj [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (z : V) :
    ∀ᵐ ω ∂walkLaw G z, ∀ t : ℕ, G.Adj (ω t) (ω (t + 1)) := by
  classical
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  have hnot : {ω : ℕ → V | ¬ G.Adj (ω t) (ω (t + 1))} =
      (fun ω : ℕ → V ↦ (ω t, ω (t + 1))) ⁻¹' {p : V × V | ¬ G.Adj p.1 p.2} := rfl
  rw [hnot, ← Measure.map_apply ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
    (Set.toFinite _).measurableSet, walkLaw_def, markovChainLaw_map_pair_succ]
  have hcomp : (((markovChainLaw (Measure.dirac z) G.randomWalkKernel).map fun x ↦ x t) ⊗ₘ
      G.randomWalkKernel) {p : V × V | ¬ G.Adj p.1 p.2} =
      ∫⁻ x, G.randomWalkKernel x {y | ¬ G.Adj x y} ∂
        ((markovChainLaw (Measure.dirac z) G.randomWalkKernel).map fun x ↦ x t) := by
    rw [Measure.compProd_apply (Set.toFinite _).measurableSet]
    rfl
  rw [hcomp]
  have hzero : ∀ x : V, G.randomWalkKernel x {y | ¬ G.Adj x y} = 0 := by
    intro x
    have hdx : 0 < G.degree x := degree_pos_of_connected hG hcard x
    have hs : {y : V | ¬ G.Adj x y} = ⋃ y ∈ (Finset.univ.filter (fun y : V ↦ ¬ G.Adj x y)),
        ({y} : Set V) := by
      ext y; simp
    rw [hs, ← le_zero_iff]
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq (Finset.sum_eq_zero fun y hy ↦ ?_))
    have hna : ¬ G.Adj x y := (Finset.mem_filter.mp hy).2
    rw [← rowStochastic_walkMatrix_toKernel_eq G, Matrix.rowStochastic.toKernel_apply_singleton,
      ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply,
      walkMatrix_apply_of_not_adj_of_degree_pos G hdx hna, ENNReal.ofReal_zero]
  simp [hzero]

end WalkLaw

section TimesAndEvents

variable {V : Type*}

/-- Pathwise first hitting time of a target subset `S : Set V` from time `0`. -/
noncomputable def hittingTime (S : Set V) (ω : ℕ → V) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun k w ↦ w k) S 0 ω

lemma hittingTime_def (S : Set V) (ω : ℕ → V) :
    hittingTime S ω = MeasureTheory.hittingAfter (fun k w ↦ w k) S 0 ω := by
  rfl

@[simp, grind =]
lemma hittingAfter_coord_le_iff {S : Set V} {n t : ℕ} {ω : ℕ → V} :
    MeasureTheory.hittingAfter (fun k w ↦ w k) S n ω ≤ (t : WithTop ℕ) ↔
      ∃ k ∈ Set.Icc n t, ω k ∈ S :=
  @MeasureTheory.hittingAfter_le_iff (ℕ → V) V ℕ _ (fun k w ↦ w k) S n t ω _

@[simp, grind =]
lemma hittingTime_le_coe_iff {S : Set V} {ω : ℕ → V} {t : ℕ} :
    hittingTime S ω ≤ (t : WithTop ℕ) ↔ ∃ k ≤ t, ω k ∈ S := by
  rw [hittingTime_def, hittingAfter_coord_le_iff]
  simp

lemma hittingTime_eq_coe_iff {S : Set V} {ω : ℕ → V} {t : ℕ} :
    hittingTime S ω = (t : WithTop ℕ) ↔ ω t ∈ S ∧ ∀ k < t, ω k ∉ S := by
  constructor
  · intro h
    have hle : hittingTime S ω ≤ (t : WithTop ℕ) := h.le
    obtain ⟨k, hk_le, hk_mem⟩ := hittingTime_le_coe_iff.mp hle
    have hlt_false : ∀ r < t, ω r ∉ S := by
      intro r hr hrmem
      have hrle : hittingTime S ω ≤ (r : WithTop ℕ) := hittingTime_le_coe_iff.mpr ⟨r, le_rfl, hrmem⟩
      rw [h] at hrle
      exact absurd (WithTop.coe_le_coe.mp hrle) (not_le_of_gt hr)
    have hkt : k = t := by
      by_contra hne
      exact hlt_false k (lt_of_le_of_ne hk_le hne) hk_mem
    exact ⟨hkt ▸ hk_mem, hlt_false⟩
  · rintro ⟨ht, hlt⟩
    refine le_antisymm (hittingTime_le_coe_iff.mpr ⟨t, le_rfl, ht⟩) ?_
    by_contra hnot
    push Not at hnot
    have hle : hittingTime S ω ≤ (t : WithTop ℕ) := hittingTime_le_coe_iff.mpr ⟨t, le_rfl, ht⟩
    cases hval : hittingTime S ω with
    | top => rw [hval] at hle; simp at hle
    | coe r =>
      rw [hval] at hnot
      have hr : r < t := WithTop.coe_lt_coe.mp hnot
      obtain ⟨k, hk_le, hk_mem⟩ := hittingTime_le_coe_iff.mp hval.le
      exact hlt k (lt_of_le_of_lt hk_le hr) hk_mem

/-- Event `E_S^t` that the trajectory visits `S` on or before step `t`. -/
def hittingEvent (S : Set V) (t : ℕ) : Set (ℕ → V) :=
  {ω : ℕ → V | hittingTime S ω ≤ (t : WithTop ℕ)}

lemma hittingEvent_def (S : Set V) (t : ℕ) :
    hittingEvent S t = {ω : ℕ → V | hittingTime S ω ≤ (t : WithTop ℕ)} := by
  rfl

@[simp, grind =]
lemma mem_hittingEvent_iff {S : Set V} {t : ℕ} {ω : ℕ → V} :
    ω ∈ hittingEvent S t ↔ ∃ k ≤ t, ω k ∈ S :=
  hittingTime_le_coe_iff

lemma hittingEvent_union (S₁ S₂ : Set V) (t : ℕ) :
    hittingEvent (S₁ ∪ S₂) t = hittingEvent S₁ t ∪ hittingEvent S₂ t := by
  ext ω
  simp only [mem_hittingEvent_iff, mem_union]
  constructor
  · rintro ⟨k, hk, h1 | h2⟩
    · exact Or.inl ⟨k, hk, h1⟩
    · exact Or.inr ⟨k, hk, h2⟩
  · rintro (⟨k, hk, h1⟩ | ⟨k, hk, h2⟩)
    · exact ⟨k, hk, Or.inl h1⟩
    · exact ⟨k, hk, Or.inr h2⟩

lemma hittingEvent_biUnion_finset {α : Type*} (I : Finset α) (f : α → Set V) (t : ℕ) :
    hittingEvent (⋃ a ∈ I, f a) t = ⋃ a ∈ I, hittingEvent (f a) t := by
  ext ω
  simp only [mem_hittingEvent_iff, mem_iUnion]
  constructor
  · rintro ⟨k, hk, a, ha, hfa⟩
    exact ⟨a, ha, k, hk, hfa⟩
  · rintro ⟨a, ha, k, hk, hfa⟩
    exact ⟨k, hk, a, ha, hfa⟩

lemma measurableSet_hittingEvent [MeasurableSpace V]
    (S : Set V) (hS : MeasurableSet S) (t : ℕ) :
    MeasurableSet (hittingEvent S t) := by
  have heq : hittingEvent S t = ⋃ k ∈ Finset.range (t + 1), (fun ω : ℕ → V ↦ ω k) ⁻¹' S := by
    ext ω
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ hS.preimage (measurable_pi_apply k)

/-- Event that the trajectory covers every vertex of `V` on or before step `t`. -/
def coverEvent (t : ℕ) : Set (ℕ → V) :=
  {ω : ℕ → V | MeasureTheory.coverTime (fun k (w : ℕ → V) ↦ w k) ω ≤ (t : WithTop ℕ)}

lemma coverEvent_def (t : ℕ) :
    coverEvent t =
      {ω : ℕ → V | MeasureTheory.coverTime (fun k (w : ℕ → V) ↦ w k) ω ≤ (t : WithTop ℕ)} := by
  rfl

@[simp, grind =]
lemma mem_coverEvent_iff {t : ℕ} {ω : ℕ → V} :
    ω ∈ (coverEvent t : Set (ℕ → V)) ↔ ∀ y : V, ∃ k ≤ t, ω k = y :=
  coverTime_le_coe_iff

lemma coverEvent_eq_iInter (t : ℕ) :
    (coverEvent t : Set (ℕ → V)) = ⋂ y : V, hittingEvent {y} t := by
  ext ω; simp

lemma measurableSet_coverEvent [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (t : ℕ) : MeasurableSet (coverEvent (V := V) t) := by
  rw [coverEvent_eq_iInter]
  exact MeasurableSet.iInter fun y ↦ measurableSet_hittingEvent {y} (measurableSet_singleton y) t

/-- Pathwise commute time `\kappa_{ij}`: first visit `j` (starting from time `0`), then visit
`i` from that hitting time onward (`⊤` if `j` is never visited). -/
noncomputable def commuteTime (i j : V) (ω : ℕ → V) : WithTop ℕ :=
  match hittingTime {j} ω with
  | ⊤ => ⊤
  | (t₁ : ℕ) => MeasureTheory.hittingAfter (fun k w ↦ w k) {i} t₁ ω

lemma commuteTime_def (i j : V) (ω : ℕ → V) :
    commuteTime i j ω =
      match hittingTime {j} ω with
      | ⊤ => ⊤
      | (t₁ : ℕ) => MeasureTheory.hittingAfter (fun k w ↦ w k) {i} t₁ ω := by
  rfl

@[simp, grind =]
lemma commuteTime_self_of_apply_zero {i : V} {ω : ℕ → V} (h0 : ω 0 = i) :
    commuteTime i i ω = 0 := by
  have ht : hittingTime {i} ω = (0 : ℕ) := hittingTime_eq_coe_iff.mpr ⟨h0, fun k hk ↦ by omega⟩
  rw [commuteTime_def, ht]
  dsimp only
  refine le_antisymm ?_ zero_le
  rw [show (0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) from rfl, hittingAfter_coord_le_iff]
  exact ⟨0, ⟨le_rfl, le_rfl⟩, h0⟩

lemma commuteTime_le_coe_iff {i j : V} {ω : ℕ → V} {t : ℕ} :
    commuteTime i j ω ≤ (t : WithTop ℕ) ↔
      ∃ t₁ ≤ t, hittingTime {j} ω = (t₁ : WithTop ℕ) ∧
        MeasureTheory.hittingAfter (fun k w ↦ w k) {i} t₁ ω ≤ (t : WithTop ℕ) := by
  rw [commuteTime_def]
  cases h : hittingTime {j} ω with
  | top => simp
  | coe t₁ =>
    constructor
    · intro hle
      have ht₁ : t₁ ≤ t := by
        have hle' := (le_hittingAfter (u := fun k (w : ℕ → V) ↦ w k) (s := {i}) (n := t₁) ω).trans
          hle
        exact WithTop.coe_le_coe.mp hle'
      exact ⟨t₁, ht₁, rfl, hle⟩
    · rintro ⟨t₁', _, h1, hle⟩
      cases h1
      exact hle

lemma commuteTime_eq_coe_iff {i j : V} {ω : ℕ → V} {t : ℕ} :
    commuteTime i j ω = (t : WithTop ℕ) ↔
      ∃ t₁ ≤ t, hittingTime {j} ω = (t₁ : WithTop ℕ) ∧
        MeasureTheory.hittingAfter (fun k w ↦ w k) {i} t₁ ω = (t : WithTop ℕ) := by
  rw [commuteTime_def]
  cases h : hittingTime {j} ω with
  | top => simp
  | coe t₁ =>
    constructor
    · intro heq
      have ht₁ : t₁ ≤ t := by
        have hle' := (le_hittingAfter (u := fun k (w : ℕ → V) ↦ w k) (s := {i}) (n := t₁) ω).trans
          heq.le
        exact WithTop.coe_le_coe.mp hle'
      exact ⟨t₁, ht₁, rfl, heq⟩
    · rintro ⟨t₁', _, h1, heq⟩
      cases h1
      exact heq

lemma measurableSet_commuteTime_le [MeasurableSpace V] [MeasurableSingletonClass V]
    (i j : V) (t : ℕ) :
    MeasurableSet {ω : ℕ → V | commuteTime i j ω ≤ (t : WithTop ℕ)} := by
  have heq : {ω : ℕ → V | commuteTime i j ω ≤ (t : WithTop ℕ)} =
      ⋃ t₁ ∈ Finset.range (t + 1),
        ({ω : ℕ → V | ω t₁ = j} ∩ (⋂ r ∈ Finset.range t₁, {ω : ℕ → V | ω r ≠ j}) ∩
          ⋃ k ∈ Finset.Icc t₁ t, {ω : ℕ → V | ω k = i}) := by
    ext ω
    simp only [mem_ofPred_eq, commuteTime_le_coe_iff, mem_iUnion, mem_inter_iff, Finset.mem_range,
      Nat.lt_succ_iff, mem_iInter, Finset.mem_Icc]
    constructor
    · rintro ⟨t₁, ht₁, h1, h2⟩
      obtain ⟨hw, hprev⟩ := hittingTime_eq_coe_iff.mp h1
      rw [hittingAfter_coord_le_iff] at h2
      obtain ⟨k, ⟨hk1, hk2⟩, hki⟩ := h2
      exact ⟨t₁, ht₁, ⟨⟨hw, hprev⟩, k, ⟨hk1, hk2⟩, hki⟩⟩
    · rintro ⟨t₁, ht₁, ⟨⟨hw, hprev⟩, k, ⟨hk1, hk2⟩, hki⟩⟩
      refine ⟨t₁, ht₁, hittingTime_eq_coe_iff.mpr ⟨hw, hprev⟩, ?_⟩
      rw [hittingAfter_coord_le_iff]
      exact ⟨k, ⟨hk1, hk2⟩, hki⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun t₁ _ ↦ ?_
  refine ((measurableSet_singleton j).preimage (measurable_pi_apply t₁)).inter ?_ |>.inter ?_
  · refine Finset.measurableSet_biInter _ fun r _ ↦ ?_
    exact (measurableSet_singleton j).compl.preimage (measurable_pi_apply r)
  · refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
    exact (measurableSet_singleton i).preimage (measurable_pi_apply k)

lemma measurableSet_commuteTime_eq [MeasurableSpace V] [MeasurableSingletonClass V]
    (i j : V) (t : ℕ) :
    MeasurableSet {ω : ℕ → V | commuteTime i j ω = (t : WithTop ℕ)} := by
  have heq : {ω : ℕ → V | commuteTime i j ω = (t : WithTop ℕ)} =
      {ω : ℕ → V | commuteTime i j ω ≤ (t : WithTop ℕ)} \
        (⋃ s ∈ Finset.range t, {ω : ℕ → V | commuteTime i j ω ≤ (s : WithTop ℕ)}) := by
    ext ω
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_iUnion, Finset.mem_range, not_exists]
    constructor
    · intro h
      refine ⟨h.le, fun s hs hle ↦ ?_⟩
      rw [h] at hle
      exact absurd (WithTop.coe_le_coe.mp hle) (not_le_of_gt hs)
    · rintro ⟨hle, hlt⟩
      cases hval : commuteTime i j ω with
      | top => rw [hval] at hle; simp at hle
      | coe r =>
        have hr_le : r ≤ t := WithTop.coe_le_coe.mp (hval ▸ hle)
        rcases eq_or_lt_of_le hr_le with rfl | hr_lt
        · rfl
        · exact absurd le_rfl (hlt r hr_lt ∘ fun h ↦ hval ▸ h)
  rw [heq]
  exact (measurableSet_commuteTime_le i j t).diff
    (Finset.measurableSet_biUnion _ fun s _ ↦ measurableSet_commuteTime_le i j s)

end TimesAndEvents

section MatrixModifications

variable {V : Type*}

/-- Absorbing-state modification `D_S` of a transition matrix `P`: rows `i ∈ S` are replaced by
standard basis row vectors `e_i`, leaving all rows `i ∉ S` unchanged. -/
noncomputable def absorbingMatrix (P : Matrix V V ℝ) (S : Finset V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i k ↦ if i ∈ S then (if i = k then 1 else 0) else P i k

lemma absorbingMatrix_def (P : Matrix V V ℝ) (S : Finset V) [DecidableEq V] :
    absorbingMatrix P S =
      Matrix.of fun i k ↦ if i ∈ S then (if i = k then 1 else 0) else P i k := by
  ext i k
  simp only [absorbingMatrix, Matrix.of_apply]
  split_ifs <;> rfl

lemma absorbingMatrix_apply [DecidableEq V] (P : Matrix V V ℝ) (S : Finset V) (i k : V) :
    absorbingMatrix P S i k = if i ∈ S then (if i = k then 1 else 0) else P i k := by
  rw [absorbingMatrix_def, Matrix.of_apply]

@[simp, grind =]
lemma absorbingMatrix_apply_self (P : Matrix V V ℝ) {S : Finset V} {i : V} (hi : i ∈ S) :
    absorbingMatrix P S i i = 1 := by
  classical
  simp [absorbingMatrix_apply, hi]

@[simp, grind =]
lemma absorbingMatrix_apply_mem_ne (P : Matrix V V ℝ) {S : Finset V} {i k : V} (hi : i ∈ S)
    (hik : i ≠ k) : absorbingMatrix P S i k = 0 := by
  classical
  simp [absorbingMatrix_apply, hi, hik]

@[simp, grind =]
lemma absorbingMatrix_apply_notMem (P : Matrix V V ℝ) {S : Finset V} {i k : V} (hi : i ∉ S) :
    absorbingMatrix P S i k = P i k := by
  classical
  simp [absorbingMatrix_apply, hi]

/-- The absorbing-state modification `absorbingMatrix P S` of a row-stochastic matrix `P` is
again row-stochastic. -/
theorem isStochasticMatrix_absorbingMatrix [Fintype V] {P : Matrix V V ℝ}
    (hP : IsStochasticMatrix P) (S : Finset V) :
    IsStochasticMatrix (absorbingMatrix P S) := by
  classical
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [absorbingMatrix_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact hP.nonneg i k
  · by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single i]
      · exact absorbingMatrix_apply_self P hi
      · intro k _ hki
        exact absorbingMatrix_apply_mem_ne P hi hki.symm
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · simp_rw [absorbingMatrix_apply_notMem P hi]
      exact hP.row_sum i

/-- Cumulative hitting-time distribution function computed via absorbing matrix powers:
`F_S(i, t) = ∑ x ∈ S, ((absorbingMatrix P S) ^ t) i x`. -/
noncomputable def hittingCdfMatrix [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S : Finset V)
    (i : V) (t : ℕ) : ℝ :=
  ∑ x ∈ S, (absorbingMatrix P S ^ t) i x

lemma hittingCdfMatrix_def [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S : Finset V)
    (i : V) (t : ℕ) :
    hittingCdfMatrix P S i t = ∑ x ∈ S, (absorbingMatrix P S ^ t) i x := by
  rfl

@[simp, grind =]
lemma hittingCdfMatrix_singleton [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (i j : V)
    (t : ℕ) : hittingCdfMatrix P {j} i t = (absorbingMatrix P {j} ^ t) i j := by
  simp [hittingCdfMatrix_def]

/-- Probability mass function of hitting `S` from `i` at step `t` via `absorbingMatrix`. -/
noncomputable def hittingPmfMatrix [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S : Finset V)
    (i : V) (t : ℕ) : ℝ :=
  if t = 0 then hittingCdfMatrix P S i 0
  else hittingCdfMatrix P S i t - hittingCdfMatrix P S i (t - 1)

lemma hittingPmfMatrix_zero [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S : Finset V)
    (i : V) : hittingPmfMatrix P S i 0 = hittingCdfMatrix P S i 0 := by
  simp [hittingPmfMatrix]

@[simp, grind =]
lemma hittingPmfMatrix_succ [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S : Finset V)
    (i : V) (t : ℕ) :
    hittingPmfMatrix P S i (t + 1) = hittingCdfMatrix P S i (t + 1) - hittingCdfMatrix P S i t := by
  simp [hittingPmfMatrix]

/-- Matrix `D_j^*` obtained from `P` by zeroing out row `j`. -/
noncomputable def zeroRowMatrix (P : Matrix V V ℝ) (j : V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i k ↦ if i = j then 0 else P i k

lemma zeroRowMatrix_def (P : Matrix V V ℝ) (j : V) [DecidableEq V] :
    zeroRowMatrix P j = Matrix.of fun i k ↦ if i = j then 0 else P i k := by
  ext i k
  simp only [zeroRowMatrix, Matrix.of_apply]
  split_ifs <;> rfl

lemma zeroRowMatrix_apply [DecidableEq V] (P : Matrix V V ℝ) (j i k : V) :
    zeroRowMatrix P j i k = if i = j then 0 else P i k := by
  rw [zeroRowMatrix_def, Matrix.of_apply]

@[simp, grind =]
lemma zeroRowMatrix_apply_self (P : Matrix V V ℝ) (j k : V) :
    zeroRowMatrix P j j k = 0 := by
  classical
  simp [zeroRowMatrix_apply]

@[simp, grind =]
lemma zeroRowMatrix_apply_ne (P : Matrix V V ℝ) {j i : V} (hij : i ≠ j) (k : V) :
    zeroRowMatrix P j i k = P i k := by
  classical
  simp [zeroRowMatrix_apply, hij]

/-- Bridge matrix `O_j` having `1` at `(j, j)` and `0` elsewhere. -/
noncomputable def singleOneMatrix (j : V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i k ↦ if i = j ∧ k = j then 1 else 0

lemma singleOneMatrix_def (j : V) [DecidableEq V] :
    singleOneMatrix j = Matrix.of fun i k ↦ if i = j ∧ k = j then 1 else 0 := by
  ext i k
  simp only [singleOneMatrix, Matrix.of_apply]
  split_ifs <;> rfl

lemma singleOneMatrix_apply [DecidableEq V] (j i k : V) :
    singleOneMatrix j i k = if i = j ∧ k = j then 1 else 0 := by
  rw [singleOneMatrix_def, Matrix.of_apply]

@[simp, grind =]
lemma singleOneMatrix_apply_self (j : V) :
    singleOneMatrix j j j = 1 := by
  classical
  simp [singleOneMatrix_apply]

@[simp, grind =]
lemma singleOneMatrix_apply_ne {j i k : V} (h : ¬ (i = j ∧ k = j)) :
    singleOneMatrix j i k = 0 := by
  classical
  simp [singleOneMatrix_apply, h]

/-- Two-copy block transition matrix `C = [[D_j^*, O_j], [0, D_i]]` on `V ⊕ V` associated with
commute time `\kappa_{ij}`. -/
noncomputable def commuteBlockMatrix (P : Matrix V V ℝ) (i j : V) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks (zeroRowMatrix P j) (singleOneMatrix j) 0 (absorbingMatrix P {i})

lemma commuteBlockMatrix_def (P : Matrix V V ℝ) (i j : V) :
    commuteBlockMatrix P i j =
      Matrix.fromBlocks (zeroRowMatrix P j) (singleOneMatrix j) 0 (absorbingMatrix P {i}) := by
  rfl

/-- The two-copy block matrix `commuteBlockMatrix P i j` is row-stochastic whenever `P` is
row-stochastic. -/
theorem isStochasticMatrix_commuteBlockMatrix [Fintype V] {P : Matrix V V ℝ}
    (hP : IsStochasticMatrix P) (i j : V) :
    IsStochasticMatrix (commuteBlockMatrix P i j) := by
  classical
  have hD : IsStochasticMatrix (absorbingMatrix P {i}) := isStochasticMatrix_absorbingMatrix hP {i}
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rcases x with a | a <;> rcases y with b | b
    · rw [commuteBlockMatrix_def, Matrix.fromBlocks_apply₁₁, zeroRowMatrix_apply]
      split_ifs
      · exact le_rfl
      · exact hP.nonneg a b
    · rw [commuteBlockMatrix_def, Matrix.fromBlocks_apply₁₂, singleOneMatrix_apply]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · rw [commuteBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [commuteBlockMatrix_def, Matrix.fromBlocks_apply₂₂]
      exact hD.nonneg a b
  · rcases x with a | a
    · rw [commuteBlockMatrix_def, Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
      by_cases ha : a = j
      · subst ha
        simp only [zeroRowMatrix_apply_self, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single a]
        · exact singleOneMatrix_apply_self a
        · intro b _ hba
          exact singleOneMatrix_apply_ne fun h ↦ hba h.2
        · intro hmem; exact absurd (Finset.mem_univ a) hmem
      · simp_rw [zeroRowMatrix_apply_ne P ha]
        have hzero : ∑ b : V, singleOneMatrix j a b = 0 :=
          Finset.sum_eq_zero fun b _ ↦ singleOneMatrix_apply_ne fun h ↦ ha h.1
        rw [hzero, add_zero]
        exact hP.row_sum a
    · rw [commuteBlockMatrix_def, Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Finset.sum_const_zero,
        Matrix.fromBlocks_apply₂₂, zero_add]
      exact hD.row_sum a

/-- Exact block power formula for `commuteBlockMatrix P i j`. -/
theorem commuteBlockMatrix_pow [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (i j : V) (t : ℕ) :
    commuteBlockMatrix P i j ^ t =
      Matrix.fromBlocks (zeroRowMatrix P j ^ t)
        (∑ τ ∈ Finset.range t,
          zeroRowMatrix P j ^ τ * singleOneMatrix j * absorbingMatrix P {i} ^ (t - 1 - τ))
        0 (absorbingMatrix P {i} ^ t) := by
  induction t with
  | zero =>
    simp [commuteBlockMatrix_def]
  | succ t ih =>
    rw [pow_succ', ih, commuteBlockMatrix_def, Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_zero, add_zero, pow_succ']
    · have hsum : (∑ τ ∈ Finset.range (t + 1),
          zeroRowMatrix P j ^ τ * singleOneMatrix j * absorbingMatrix P {i} ^ (t - τ)) =
          singleOneMatrix j * absorbingMatrix P {i} ^ t +
          zeroRowMatrix P j * ∑ τ ∈ Finset.range t,
            zeroRowMatrix P j ^ τ * singleOneMatrix j * absorbingMatrix P {i} ^ (t - 1 - τ) := by
        rw [Finset.sum_range_succ', pow_zero, Matrix.one_mul, Nat.sub_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hlt : τ < t := Finset.mem_range.mp hτ
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ']
        have hsub : t - (τ + 1) = t - 1 - τ := by omega
        rw [hsub]
      simp_rw [Nat.add_sub_cancel]
      rw [add_comm]
      exact hsum.symm
    · simp
    · rw [Matrix.zero_mul, zero_add, pow_succ']

/-- Explicit convolution expression for the `(inl i, inr i)` entry of
`commuteBlockMatrix P i j ^ t`:
`(C ^ t) (inl i) (inr i) = ∑ τ < t, (D_j^* ^ τ) i j * (D_i ^ (t - 1 - τ)) j i`. -/
theorem commuteBlockMatrix_pow_inl_inr [Fintype V] [DecidableEq V] (P : Matrix V V ℝ)
    (i j : V) (t : ℕ) :
    (commuteBlockMatrix P i j ^ t) (Sum.inl i) (Sum.inr i) =
      ∑ τ ∈ Finset.range t,
        (zeroRowMatrix P j ^ τ) i j * (absorbingMatrix P {i} ^ (t - 1 - τ)) j i := by
  rw [commuteBlockMatrix_pow, Matrix.fromBlocks_apply₁₂, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp
    · intro x _ hxj
      rw [singleOneMatrix_apply_ne fun h ↦ hxj h.1, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · intro x _ hxj
    rw [Matrix.mul_apply]
    have hzero : ∑ y : V, (zeroRowMatrix P j ^ τ) i y * singleOneMatrix j y x = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        rw [singleOneMatrix_apply_ne fun h ↦ hxj h.2, mul_zero]
    rw [hzero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

end MatrixModifications

end Papers.arxiv_0910_3545
