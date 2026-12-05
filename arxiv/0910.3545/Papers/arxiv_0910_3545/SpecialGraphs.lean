module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Zlatanov, Ljupco Kocarev, "Random
   walks on networks: cumulative distribution of cover time", arXiv:0910.3545 (v1),
   https://arxiv.org/licenses/0910.3545, DOI: https://doi.org/10.1103/PhysRevE.80.041102. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0910_3545.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Cover Time Distributions for Complete, Cycle, and Path Graphs

Formalization of Section 2.5 (and Figures 5--6) of `arXiv:0910.3545v1` ("Random walks on
networks: cumulative distribution of cover time", N. Zlatanov & L. Kocarev), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-0910.3545».walkLaw_map_iso`,
  `Papers.«arxiv-0910.3545».walkLaw_coverEvent_iso`: graph-isomorphism equivariance of
  `walkLaw` and invariance of `coverEvent` probabilities.
* `Papers.«arxiv-0910.3545».completeGraph_degree_eq`,
  `Papers.«arxiv-0910.3545».completeGraph_edgeFinset_card`,
  `Papers.«arxiv-0910.3545».completeGraph_hittingCdfMatrix_union`,
  `Papers.«arxiv-0910.3545».completeGraph_hittingCdf_walkLaw`,
  `Papers.«arxiv-0910.3545».completeGraph_coverCdf`,
  `Papers.«arxiv-0910.3545».completeGraph_coverPmf_zero`,
  `Papers.«arxiv-0910.3545».completeGraph_coverPmf_succ`,
  `Papers.«arxiv-0910.3545».completeGraph_coverPmf_paper_counterexample`: exact hitting/cover
  distributions for `K_n`, repaired cover PMF, and explicit `K_3, t = 1` disproof of the paper's
  cover-PMF exponent.
* `Papers.«arxiv-0910.3545».cycleGraph_degree_eq`,
  `Papers.«arxiv-0910.3545».cycleGraph_edgeFinset_card`,
  `Papers.«arxiv-0910.3545».cycleGraph_coverEvent_indicator_euler`,
  `Papers.«arxiv-0910.3545».cycleGraph_coverCdf`,
  `Papers.«arxiv-0910.3545».cycleGraph_coverEvent_start_invariant`,
  `Papers.«arxiv-0910.3545».cycleGraph_coverCdf_any_start`: degree, edge count, discrete
  interval Euler-characteristic proof of the cycle cover CDF, and starting-vertex invariance.
* `Papers.«arxiv-0910.3545».pathGraph_degree_endpoints`,
  `Papers.«arxiv-0910.3545».pathGraph_degree_interior`,
  `Papers.«arxiv-0910.3545».pathGraph_edgeFinset_card`,
  `Papers.«arxiv-0910.3545».pathGraph_coverEvent_eq_ae`,
  `Papers.«arxiv-0910.3545».pathGraph_coverCdf`,
  `Papers.«arxiv-0910.3545».pathGraph_coverCdf_start_zero`,
  `Papers.«arxiv-0910.3545».pathGraph_coverCdf_start_last`: degree characterization, discrete IVT,
  and endpoint cover-CDF identities for `P_n`.

## Source correspondence

* `cov-time-final.tex:404-434`: complete graph `K_n` degree/edges, union hitting CDF, cover
  CDF (factorial / Gamma form), and cover PMF (Formalization Note 4).
* `cov-time-final.tex:435-460`, Fig. 5 (`circle_graph_5.eps`): cycle graph `C_n` degree/edges,
  arbitrary starting node, and Naiman--Wynn / Dohmen path-interval cover CDF.
* `cov-time-final.tex:462-482`, Fig. 6 (`path_graph_6.eps`): path graph `P_n` endpoint/interior
  degrees and cover CDF reduction to endpoint hitting times.

## Formalization notes

* `cov-time-final.tex:432`: the displayed cover-time PMF for `K_n` uses exponent `t` instead of
  `t - 1` on `(1 - γ / (n - 1))`. Disproved at `K_3`, `t = 1` in
  `completeGraph_coverPmf_paper_counterexample` (`1 / 2 ≠ 0`) and repaired in
  `completeGraph_coverPmf_zero` and `completeGraph_coverPmf_succ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal Matrix Nat NNReal Topology

namespace Papers.arxiv_0910_3545

section GraphIsoInvariance

private lemma randomWalkKernel_apply_singleton {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) (x y : V) :
    G.randomWalkKernel x {y} = ENNReal.ofReal (walkMatrix G x y) := by
  classical
  rw [← rowStochastic_walkMatrix_toKernel_eq G, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]

private lemma walkMatrix_iso_apply {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (x y : V) :
    walkMatrix G' (e x) (e y) = walkMatrix G x y := by
  classical
  have hdeg : G'.degree (e x) = G.degree x := e.degree_eq x
  rw [walkMatrix_def, walkMatrix_def, Matrix.of_apply, Matrix.of_apply, hdeg]
  have heq : (e x = e y) ↔ (x = y) := e.apply_eq_iff_eq
  have hadj : G'.Adj (e x) (e y) ↔ G.Adj x y := e.map_adj_iff
  simp only [heq, hadj]

private lemma randomWalkKernel_map_iso {V W : Type*} [Fintype V] [Fintype W]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (x : V) :
    (G.randomWalkKernel x).map e = G'.randomWalkKernel (e x) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hmeas : Measurable (e : V → W) := measurable_of_finite e
  rw [Measure.map_apply hmeas (measurableSet_singleton y)]
  obtain ⟨u, rfl⟩ := e.surjective y
  have hpre : (e : V → W) ⁻¹' {e u} = {u} := by
    ext v
    simp [e.apply_eq_iff_eq]
  rw [hpre, randomWalkKernel_apply_singleton, randomWalkKernel_apply_singleton,
    walkMatrix_iso_apply]

/-- Pushing `walkLaw G x` forward coordinatewise along a graph isomorphism `e : G ≃g G'` yields
`walkLaw G' (e x)`. -/
theorem walkLaw_map_iso {V W : Type*} [Finite V] [Finite W]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (x : V) :
    (walkLaw G x).map (fun ω k ↦ e (ω k)) = walkLaw G' (e x) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have hmeas : Measurable (e : V → W) := measurable_of_finite e
  rw [walkLaw_def, walkLaw_def,
    Measure.markovChainLaw_map_comp (Measure.dirac x) G.randomWalkKernel G'.randomWalkKernel
      hmeas (fun s ↦ randomWalkKernel_map_iso e s),
    Measure.map_dirac x]

/-- The cover-time cumulative distribution is invariant under graph isomorphism. -/
theorem walkLaw_coverEvent_iso {V W : Type*} [Finite V] [Finite W]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (x : V) (t : ℕ) :
    walkLaw G x (coverEvent t) = walkLaw G' (e x) (coverEvent t) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have hmeas : Measurable (fun ω : ℕ → V ↦ fun k ↦ e (ω k)) :=
    Measurable.of_eval fun k ↦ (measurable_of_finite e).comp (measurable_pi_apply k)
  rw [← walkLaw_map_iso e x, Measure.map_apply hmeas (measurableSet_coverEvent t)]
  congr 1
  ext ω
  simp only [mem_preimage, mem_coverEvent_iff]
  constructor
  · intro h y
    obtain ⟨u, rfl⟩ := e.surjective y
    obtain ⟨k, hk, hku⟩ := h u
    exact ⟨k, hk, congrArg e hku⟩
  · intro h y
    obtain ⟨k, hk, hky⟩ := h (e y)
    exact ⟨k, hk, e.injective hky⟩

end GraphIsoInvariance

section CompleteGraph

/-- Every vertex in `completeGraph (Fin n)` has degree `n - 1`. -/
theorem completeGraph_degree_eq {n : ℕ} (x : Fin n) :
    (completeGraph (Fin n)).degree x = n - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnf : (completeGraph (Fin n)).neighborFinset x = Finset.univ.erase x := by
    ext y
    simp
  rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]

/-- The complete graph on `n` vertices has `n * (n - 1) / 2` edges. -/
theorem completeGraph_edgeFinset_card (n : ℕ) :
    (completeGraph (Fin n)).edgeFinset.card = n * (n - 1) / 2 := by
  have hsum := sum_degrees_eq_twice_card_edges (completeGraph (Fin n))
  simp only [completeGraph_degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

private lemma absorbingMatrix_pow_mem_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (S : Finset V) (t : ℕ) {w v : V} (hw : w ∈ S) (hv : v ∉ S) :
    (absorbingMatrix P S ^ t) w v = 0 := by
  induction t generalizing w with
  | zero =>
    have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
    simp [hne]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single w]
    · rw [absorbingMatrix_apply_self P hw, one_mul]
      exact ih hw
    · intro u _ huw
      rw [absorbingMatrix_apply_mem_ne P hw huw.symm, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ w) hmem

private lemma completeGraph_walkMatrix_compl_sum {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S) :
    ∑ v ∈ Sᶜ, walkMatrix (completeGraph (Fin n)) u v =
      ((n : ℝ) - (S.card : ℝ) - 1) / ((n : ℝ) - 1) := by
  have hS_le : S.card ≤ n - 1 := by
    have hsub : S ⊆ Finset.univ.erase u := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hu (h ▸ hx), Finset.mem_univ x⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ u)] using Finset.card_le_card hsub
  have hu_mem : u ∈ Sᶜ := Finset.mem_compl.mpr hu
  have hdeg : 0 < (completeGraph (Fin n)).degree u := by
    rw [completeGraph_degree_eq]; omega
  rw [← Finset.add_sum_erase Sᶜ _ hu_mem]
  have huu : walkMatrix (completeGraph (Fin n)) u u = 0 :=
    walkMatrix_apply_of_not_adj_of_degree_pos _ hdeg ((completeGraph (Fin n)).loopless.irrefl u)
  have hterm : ∀ v ∈ Sᶜ.erase u,
      walkMatrix (completeGraph (Fin n)) u v = ((n : ℝ) - 1)⁻¹ := by
    intro v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    have hadj : (completeGraph (Fin n)).Adj u v := huv
    rw [walkMatrix_apply_of_adj _ hadj, completeGraph_degree_eq,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [huu, zero_add, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem hu_mem, Finset.card_compl, Fintype.card_fin]
  have hcast : ((n - S.card - 1 : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) - 1 := by
    have h1 : S.card ≤ n := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub h1, Nat.cast_one]
  rw [hcast, div_eq_mul_inv]

private lemma completeGraph_absorbingMatrix_pow_compl_sum {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n)) (t : ℕ) {u : Fin n} (hu : u ∉ S) :
    ∑ v ∈ Sᶜ, (absorbingMatrix (walkMatrix (completeGraph (Fin n))) S ^ t) u v =
      (((n : ℝ) - (S.card : ℝ) - 1) / ((n : ℝ) - 1)) ^ t := by
  induction t generalizing u with
  | zero =>
    simp only [pow_zero]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu
      simp [hvu.symm]
    · intro hmem
      exact absurd (Finset.mem_compl.mpr hu) hmem
  | succ t ih =>
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hsplit : ∀ w : Fin n,
        ∑ v ∈ Sᶜ, absorbingMatrix (walkMatrix (completeGraph (Fin n))) S u w *
          (absorbingMatrix (walkMatrix (completeGraph (Fin n))) S ^ t) w v =
        if w ∈ Sᶜ then walkMatrix (completeGraph (Fin n)) u w *
          (((n : ℝ) - (S.card : ℝ) - 1) / ((n : ℝ) - 1)) ^ t else 0 := by
      intro w
      by_cases hw : w ∈ Sᶜ
      · have hwS : w ∉ S := Finset.mem_compl.mp hw
        simp only [hw, ↓reduceIte]
        rw [absorbingMatrix_apply_notMem _ hu, ← Finset.mul_sum, ih hwS]
      · have hwS : w ∈ S := Finset.notMem_compl.mp hw
        simp only [hw, ↓reduceIte]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [absorbingMatrix_pow_mem_notMem _ S t hwS (Finset.mem_compl.mp hv), mul_zero]
    simp_rw [hsplit, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_mul, completeGraph_walkMatrix_compl_sum hn hu]

/-- Union hitting-time CDF for `completeGraph (Fin n)` computed via absorbing matrix powers. -/
theorem completeGraph_hittingCdfMatrix_union {n : ℕ} (hn : 2 ≤ n) {z : Fin n}
    {S : Finset (Fin n)} (hz : z ∉ S) (t : ℕ) :
    hittingCdfMatrix (walkMatrix (completeGraph (Fin n))) S z t =
      1 - ((n - S.card - 1 : ℝ) ^ t) / ((n - 1 : ℝ) ^ t) := by
  have hstoch : IsStochasticMatrix
      (absorbingMatrix (walkMatrix (completeGraph (Fin n))) S ^ t) :=
    (isStochasticMatrix_absorbingMatrix (isStochasticMatrix_walkMatrix _) S).pow t
  have hrow : ∑ x ∈ S, (absorbingMatrix (walkMatrix (completeGraph (Fin n))) S ^ t) z x +
      ∑ x ∈ Sᶜ, (absorbingMatrix (walkMatrix (completeGraph (Fin n))) S ^ t) z x = 1 := by
    simpa [Finset.sum_add_sum_compl] using hstoch.row_sum z
  have hcdf : hittingCdfMatrix (walkMatrix (completeGraph (Fin n))) S z t =
      1 - ∑ x ∈ Sᶜ, (absorbingMatrix (walkMatrix (completeGraph (Fin n))) S ^ t) z x := by
    rw [hittingCdfMatrix_def]
    linarith
  rw [hcdf, completeGraph_absorbingMatrix_pow_compl_sum hn S t hz, div_pow]

private def avoidEvent {V : Type*} (S : Set V) (t : ℕ) : Set (ℕ → V) :=
  {ω : ℕ → V | ∀ k ≤ t, ω k ∉ S}

private lemma avoidEvent_eq_compl_hittingEvent {V : Type*} (S : Set V) (t : ℕ) :
    avoidEvent S t = (hittingEvent S t)ᶜ := by
  ext ω
  simp [avoidEvent, mem_hittingEvent_iff]

private lemma measurableSet_piLE_avoidEvent {V : Type*} [MeasurableSpace V]
    {S : Set V} (hS : MeasurableSet S) (t : ℕ) :
    MeasurableSet[Filtration.piLE t] (avoidEvent S t) := by
  have heq : avoidEvent S t =
      ⋂ k ∈ Finset.range (t + 1), (fun ω : ℕ → V ↦ ω k) ⁻¹' Sᶜ := by
    ext ω
    simp [avoidEvent]
  rw [heq, Filtration.piLE_eq_comap_prefix t]
  refine Finset.measurableSet_biInter _ fun k hk ↦ ?_
  have hk' : k < t + 1 := Finset.mem_range.mp hk
  have hkm : Measurable[MeasurableSpace.comap (fun (x : ℕ → V) (i : Fin (t + 1)) ↦ x i.1)
      inferInstance] (fun ω : ℕ → V ↦ ω k) :=
    (measurable_pi_apply (⟨k, hk'⟩ : Fin (t + 1))).comp
      (Measurable.of_comap_le (f := fun (x : ℕ → V) (i : Fin (t + 1)) ↦ x i.1) le_rfl)
  exact hS.compl.preimage hkm

private lemma completeGraph_randomWalkKernel_compl {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S) :
    (completeGraph (Fin n)).randomWalkKernel u (Sᶜ : Set (Fin n)) =
      ENNReal.ofReal (((n : ℝ) - (S.card : ℝ) - 1) / ((n : ℝ) - 1)) := by
  have hS_set : (Sᶜ : Set (Fin n)) = ⋃ y ∈ Sᶜ, ({y} : Set (Fin n)) := by
    ext y
    simp
  rw [hS_set, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun y _ ↦ measurableSet_singleton y)]
  simp_rw [randomWalkKernel_apply_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ (isStochasticMatrix_walkMatrix _).nonneg u y),
    completeGraph_walkMatrix_compl_sum hn hu]

private lemma completeGraph_walkLaw_avoidEvent {n : ℕ} (hn : 2 ≤ n) {z : Fin n}
    {S : Finset (Fin n)} (hz : z ∉ S) (t : ℕ) :
    walkLaw (completeGraph (Fin n)) z (avoidEvent (S : Set (Fin n)) t) =
      ENNReal.ofReal ((((n : ℝ) - (S.card : ℝ) - 1) / ((n : ℝ) - 1)) ^ t) := by
  have hS_le : S.card ≤ n - 1 := by
    have hsub : S ⊆ Finset.univ.erase z := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hz (h ▸ hx), Finset.mem_univ x⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ z)] using Finset.card_le_card hsub
  have hnonneg : 0 ≤ ((n : ℝ) - (S.card : ℝ) - 1) / ((n : ℝ) - 1) := by
    refine div_nonneg ?_ ?_
    · have : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : S.card + 1 ≤ n)
      linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
  induction t with
  | zero =>
    rw [pow_zero, ENNReal.ofReal_one]
    have hae : ∀ᵐ ω ∂walkLaw (completeGraph (Fin n)) z,
        ω ∈ avoidEvent (S : Set (Fin n)) 0 := by
      filter_upwards [walkLaw_ae_zero (completeGraph (Fin n)) z] with ω h0 k hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa [h0] using hz
    have hm0 : MeasurableSet (avoidEvent (S : Set (Fin n)) 0) :=
      Filtration.piLE.le 0 _ (measurableSet_piLE_avoidEvent (Set.toFinite _).measurableSet 0)
    rw [← compl_compl (avoidEvent (S : Set (Fin n)) 0), prob_compl_eq_one_iff hm0.compl]
    exact ae_iff.mp hae
  | succ t ih =>
    have hinter : avoidEvent (S : Set (Fin n)) (t + 1) =
        avoidEvent (S : Set (Fin n)) t ∩
          (fun ω : ℕ → Fin n ↦ ω (t + 1)) ⁻¹' (Sᶜ : Set (Fin n)) := by
      ext ω
      simp only [avoidEvent, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
        Finset.mem_coe]
      constructor
      · intro h
        exact ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (t + 1) le_rfl⟩
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact h1 k (Nat.lt_succ_iff.mp hlt)
        · exact h2
    have hB : MeasurableSet[Filtration.piLE t] (avoidEvent (S : Set (Fin n)) t) :=
      measurableSet_piLE_avoidEvent (Set.toFinite _).measurableSet t
    have hC : MeasurableSet (Sᶜ : Set (Fin n)) := (Set.toFinite _).measurableSet
    rw [hinter, walkLaw_def, Measure.markovChainLaw_inter_preimage_eval_succ _ _ t hB hC,
      ← walkLaw_def]
    have hcongr : ∫⁻ ω in avoidEvent (S : Set (Fin n)) t,
        (completeGraph (Fin n)).randomWalkKernel (ω t) (Sᶜ : Set (Fin n))
          ∂walkLaw (completeGraph (Fin n)) z =
        ∫⁻ _ in avoidEvent (S : Set (Fin n)) t,
          ENNReal.ofReal (((n : ℝ) - (S.card : ℝ) - 1) / ((n : ℝ) - 1))
          ∂walkLaw (completeGraph (Fin n)) z := by
      refine setLIntegral_congr_fun (Filtration.piLE.le t _ hB) fun ω hω ↦ ?_
      exact completeGraph_randomWalkKernel_compl hn (hω t le_rfl)
    rw [hcongr, setLIntegral_const, ih, ← ENNReal.ofReal_mul hnonneg, pow_succ']

/-- Union hitting-time CDF under `walkLaw` for `completeGraph (Fin n)`. -/
theorem completeGraph_hittingCdf_walkLaw {n : ℕ} (hn : 2 ≤ n) {z : Fin n}
    {S : Finset (Fin n)} (hz : z ∉ S) (t : ℕ) :
    (walkLaw (completeGraph (Fin n)) z (hittingEvent (S : Set (Fin n)) t)).toReal =
      1 - ((n - S.card - 1 : ℝ) ^ t) / ((n - 1 : ℝ) ^ t) := by
  have hS_le : S.card ≤ n - 1 := by
    have hsub : S ⊆ Finset.univ.erase z := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hz (h ▸ hx), Finset.mem_univ x⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ z)] using Finset.card_le_card hsub
  have hpow_nonneg : 0 ≤ ((((n : ℝ) - (S.card : ℝ) - 1) / ((n : ℝ) - 1)) ^ t) := by
    refine pow_nonneg (div_nonneg ?_ ?_) t
    · have : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : S.card + 1 ≤ n)
      linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
  have hm : MeasurableSet (avoidEvent (S : Set (Fin n)) t) :=
    Filtration.piLE.le t _ (measurableSet_piLE_avoidEvent (Set.toFinite _).measurableSet t)
  have hcompl : hittingEvent (S : Set (Fin n)) t = (avoidEvent (S : Set (Fin n)) t)ᶜ := by
    rw [avoidEvent_eq_compl_hittingEvent, compl_compl]
  rw [hcompl, prob_compl_eq_one_sub hm,
    ENNReal.toReal_sub_of_le prob_le_one (by simp),
    ENNReal.toReal_one, completeGraph_walkLaw_avoidEvent hn hz t,
    ENNReal.toReal_ofReal hpow_nonneg, div_pow]

/-- Equivalence of the absorbing-matrix union hitting CDF and the path-law hitting probability on
`completeGraph (Fin n)`. -/
theorem completeGraph_hittingCdfMatrix_eq_walkLaw {n : ℕ} (hn : 2 ≤ n) {z : Fin n}
    {S : Finset (Fin n)} (hz : z ∉ S) (t : ℕ) :
    hittingCdfMatrix (walkMatrix (completeGraph (Fin n))) S z t =
      (walkLaw (completeGraph (Fin n)) z (hittingEvent (S : Set (Fin n)) t)).toReal := by
  rw [completeGraph_hittingCdfMatrix_union hn hz t, completeGraph_hittingCdf_walkLaw hn hz t]

private lemma sum_powerset_nonempty_neg_one_pow {α : Type*}
    {J : Finset α} (hJ : J.Nonempty) :
    ∑ S ∈ J.powerset with S.Nonempty, (-1 : ℝ) ^ (S.card + 1) = 1 := by
  classical
  have hdecomp : J.powerset = insert ∅ (J.powerset.filter (fun S ↦ S.Nonempty)) := by
    ext S
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hS
      by_cases hne : S.Nonempty
      · exact Or.inr ⟨hS, hne⟩
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    · rintro (rfl | ⟨hS, _⟩)
      · exact Finset.empty_subset J
      · exact hS
  have hnot : (∅ : Finset α) ∉ J.powerset.filter (fun S ↦ S.Nonempty) := by simp
  have htot : ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card = 0 := by
    have hbi : J.powerset = (Finset.Icc 0 J.card).biUnion fun γ ↦ J.powersetCard γ := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
        zero_le, true_and]
      constructor
      · intro hS
        exact ⟨S.card, Finset.card_le_card hS, hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩
        exact hS
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 J.card : Set ℕ) fun γ ↦ J.powersetCard γ := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro S hSa hSb
      exact hab ((Finset.mem_powersetCard.mp hSa).2.symm.trans (Finset.mem_powersetCard.mp hSb).2)
    rw [hbi, Finset.sum_biUnion hdisj]
    have hterm : ∀ γ ∈ Finset.Icc 0 J.card,
        ∑ S ∈ J.powersetCard γ, (-1 : ℝ) ^ S.card =
          (-1 : ℝ) ^ γ * (Nat.choose J.card γ : ℝ) := by
      intro γ _
      rw [Finset.sum_powersetCard γ J (fun k ↦ (-1 : ℝ) ^ k), nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hterm, show Finset.Icc 0 J.card = Finset.range (J.card + 1) by
      ext γ; simp]
    have hInt : ∑ γ ∈ Finset.range (J.card + 1), (-1 : ℤ) ^ γ * (Nat.choose J.card γ : ℤ) = 0 :=
      Int.alternating_sum_range_choose_of_ne hJ.card_pos.ne'
    exact_mod_cast hInt
  rw [hdecomp, Finset.sum_insert hnot, Finset.card_empty, pow_zero] at htot
  have hneg : ∑ S ∈ J.powerset with S.Nonempty, (-1 : ℝ) ^ (S.card + 1) =
      -(∑ S ∈ J.powerset with S.Nonempty, (-1 : ℝ) ^ S.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [pow_succ', neg_one_mul]
  rw [hneg]
  linarith

private lemma completeGraph_coverEvent_dual_ie_indicator {n : ℕ} (hn : 2 ≤ n) (z : Fin n)
    (t : ℕ) {ω : ℕ → Fin n} (h0 : ω 0 = z) :
    (coverEvent t : Set (ℕ → Fin n)).indicator (fun _ ↦ (1 : ℝ)) ω =
      ∑ S ∈ (Finset.univ.erase z).powerset with S.Nonempty,
        (-1 : ℝ) ^ (S.card - 1) *
          (hittingEvent (S : Set (Fin n)) t).indicator (fun _ ↦ (1 : ℝ)) ω := by
  let J : Finset (Fin n) := Finset.univ.erase z
  have hJ : J.Nonempty := by
    have hcard : 0 < J.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  have hcov : ω ∈ coverEvent t ↔ ω ∉ ⋃ y ∈ J, (hittingEvent ({y} : Set (Fin n)) t)ᶜ := by
    simp only [mem_coverEvent_iff, mem_iUnion, mem_compl_iff, mem_hittingEvent_iff,
      mem_singleton_iff, not_exists, not_and, not_forall, not_not, Finset.mem_erase,
      Finset.mem_univ, and_true, J]
    constructor
    · intro h y _
      obtain ⟨k, hk, hky⟩ := h y
      exact ⟨k, hk, hky⟩
    · intro h y
      by_cases hyz : y = z
      · exact ⟨0, Nat.zero_le t, h0.trans hyz.symm⟩
      · obtain ⟨k, hk, hky⟩ := h y hyz
        exact ⟨k, hk, hky⟩
  have hleft : (coverEvent t : Set (ℕ → Fin n)).indicator (fun _ ↦ (1 : ℝ)) ω =
      1 - (⋃ y ∈ J, (hittingEvent ({y} : Set (Fin n)) t)ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hmem : ω ∈ coverEvent t
    · have hnot : ω ∉ ⋃ y ∈ J, (hittingEvent ({y} : Set (Fin n)) t)ᶜ := hcov.mp hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, sub_zero]
    · have hmemU : ω ∈ ⋃ y ∈ J, (hittingEvent ({y} : Set (Fin n)) t)ᶜ := by
        simpa [hcov] using hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hmemU, sub_self]
  rw [hleft, Finset.indicator_biUnion_eq_sum_powerset J
    (fun y ↦ (hittingEvent ({y} : Set (Fin n)) t)ᶜ) (fun _ ↦ (1 : ℝ)) ω]
  have hsum1 : ∑ S ∈ J.powerset with S.Nonempty, (-1 : ℝ) ^ (S.card + 1) = 1 :=
    sum_powerset_nonempty_neg_one_pow hJ
  have hrewrite :
      (∑ S ∈ J.powerset with S.Nonempty,
        (-1 : ℤ) ^ (S.card + 1) •
          (⋂ y ∈ S, (hittingEvent ({y} : Set (Fin n)) t)ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω) =
      ∑ S ∈ J.powerset with S.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) *
          (1 - (hittingEvent (S : Set (Fin n)) t).indicator (fun _ ↦ (1 : ℝ)) ω) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hcap : (⋂ y ∈ S, (hittingEvent ({y} : Set (Fin n)) t)ᶜ) =
        (hittingEvent (S : Set (Fin n)) t)ᶜ := by
      ext w
      simp only [mem_iInter, mem_compl_iff, mem_hittingEvent_iff, mem_singleton_iff,
        Finset.mem_coe, not_exists, not_and]
      exact ⟨fun h k hk hS ↦ h (w k) hS k hk rfl, fun h y hy k hk hky ↦ h k hk (hky ▸ hy)⟩
    rw [hcap, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 1
    by_cases hw : ω ∈ hittingEvent (S : Set (Fin n)) t
    · simp [hw]
    · simp [hw]
  have hsplit : (∑ S ∈ J.powerset with S.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) *
          (1 - (hittingEvent (S : Set (Fin n)) t).indicator (fun _ ↦ (1 : ℝ)) ω)) =
      (∑ S ∈ J.powerset with S.Nonempty, (-1 : ℝ) ^ (S.card + 1)) -
        ∑ S ∈ J.powerset with S.Nonempty,
          (-1 : ℝ) ^ (S.card + 1) *
            (hittingEvent (S : Set (Fin n)) t).indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hrewrite, hsplit, hsum1, sub_sub_cancel]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hne : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hpow : (-1 : ℝ) ^ (S.card + 1) = (-1 : ℝ) ^ (S.card - 1) := by
    have hpos : 1 ≤ S.card := hne.card_pos
    rw [show S.card + 1 = (S.card - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  rw [hpow]

/-- Dual inclusion-exclusion matrix expression for the cover-time CDF on `completeGraph (Fin n)`. -/
theorem completeGraph_coverCdf_matrixForm {n : ℕ} (hn : 2 ≤ n) (z : Fin n) (t : ℕ) :
    (walkLaw (completeGraph (Fin n)) z (coverEvent t)).toReal =
      ∑ S ∈ (Finset.univ.erase z).powerset with S.Nonempty,
        (-1 : ℝ) ^ (S.card - 1) *
          hittingCdfMatrix (walkMatrix (completeGraph (Fin n))) S z t := by
  let μ := walkLaw (completeGraph (Fin n)) z
  have hcov_int : (μ (coverEvent t)).toReal =
      ∫ ω, (coverEvent t : Set (ℕ → Fin n)).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    rw [← Measure.real_def, ← integral_indicator_one (measurableSet_coverEvent t)]
    rfl
  have hae : (fun ω ↦ (coverEvent t : Set (ℕ → Fin n)).indicator (fun _ ↦ (1 : ℝ)) ω) =ᵐ[μ]
      fun ω ↦ ∑ S ∈ (Finset.univ.erase z).powerset with S.Nonempty,
        (-1 : ℝ) ^ (S.card - 1) *
          (hittingEvent (S : Set (Fin n)) t).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [walkLaw_ae_zero (completeGraph (Fin n)) z] with ω h0
    exact completeGraph_coverEvent_dual_ie_indicator hn z t h0
  have hint_sum : ∀ S ∈ (Finset.univ.erase z).powerset.filter (fun S ↦ S.Nonempty),
      Integrable (fun ω ↦ (-1 : ℝ) ^ (S.card - 1) *
        (hittingEvent (S : Set (Fin n)) t).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    intro S _
    refine Integrable.const_mul ?_ _
    exact (integrable_indicator_iff
      (measurableSet_hittingEvent _ (Set.toFinite _).measurableSet t)).mpr integrableOn_const
  rw [hcov_int, integral_congr_ae hae, integral_finsetSum _ hint_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hz : z ∉ S := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp
    (Finset.mem_filter.mp hS).1) h)).1 rfl
  have hhit_int : ∫ ω, (hittingEvent (S : Set (Fin n)) t).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      (μ (hittingEvent (S : Set (Fin n)) t)).toReal := by
    rw [← Measure.real_def, ← integral_indicator_one
      (measurableSet_hittingEvent _ (Set.toFinite _).measurableSet t)]
    rfl
  rw [integral_const_mul, hhit_int]
  change (-1 : ℝ) ^ (S.card - 1) * (μ (hittingEvent (S : Set (Fin n)) t)).toReal = _
  rw [completeGraph_hittingCdfMatrix_eq_walkLaw hn hz t]

/-- Exact cover-time CDF on the complete graph `completeGraph (Fin n)`. -/
theorem completeGraph_coverCdf {n : ℕ} (hn : 2 ≤ n) (z : Fin n) (t : ℕ) :
    (walkLaw (completeGraph (Fin n)) z (coverEvent t)).toReal =
      ∑ γ ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ (γ - 1) * (Nat.choose (n - 1) γ : ℝ) *
          (1 - ((n - γ - 1 : ℝ) ^ t) / ((n - 1 : ℝ) ^ t)) := by
  rw [completeGraph_coverCdf_matrixForm hn z t]
  let J : Finset (Fin n) := Finset.univ.erase z
  have hJcard : J.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_fin]
  have hbi : J.powerset.filter (fun S ↦ S.Nonempty) =
      (Finset.Icc 1 (n - 1)).biUnion fun γ ↦ J.powersetCard γ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨hSJ, hne⟩
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle : S.card ≤ n - 1 := hJcard ▸ Finset.card_le_card hSJ
      exact ⟨S.card, ⟨hpos, hle⟩, hSJ, rfl⟩
    · rintro ⟨γ, ⟨hγ1, _⟩, hSJ, hcard⟩
      exact ⟨hSJ, Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (hcard ▸ hγ1))⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (n - 1) : Set ℕ) fun γ ↦ J.powersetCard γ := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSa hSb
    exact hab ((Finset.mem_powersetCard.mp hSa).2.symm.trans (Finset.mem_powersetCard.mp hSb).2)
  change ∑ S ∈ J.powerset.filter (fun S ↦ S.Nonempty), _ = _
  rw [hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hterm : ∀ S ∈ J.powersetCard γ,
      (-1 : ℝ) ^ (S.card - 1) * hittingCdfMatrix (walkMatrix (completeGraph (Fin n))) S z t =
        (-1 : ℝ) ^ (γ - 1) * (1 - ((n - γ - 1 : ℝ) ^ t) / ((n - 1 : ℝ) ^ t)) := by
    intro S hS
    obtain ⟨hSJ, hcard⟩ := Finset.mem_powersetCard.mp hS
    have hz : z ∉ S := fun h ↦ (Finset.mem_erase.mp (hSJ h)).1 rfl
    rw [completeGraph_hittingCdfMatrix_union hn hz t, hcard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hJcard, nsmul_eq_mul]
  ring

/-- Binomial / factorial coefficient identity relating `Nat.choose (n - 1) γ` to
`(n - 1)! / (γ! * (n - 1 - γ)!)`. -/
theorem completeGraph_choose_eq_factorial_div {n γ : ℕ}
    (hγ : γ ∈ Finset.Icc 1 (n - 1)) :
    Nat.choose (n - 1) γ = (n - 1)! / (γ ! * (n - 1 - γ)!) ∧
      (Nat.choose (n - 1) γ : ℝ) = ((n - 1)! : ℝ) / ((γ ! : ℝ) * ((n - 1 - γ)! : ℝ)) := by
  have hle : γ ≤ n - 1 := (Finset.mem_Icc.mp hγ).2
  have hmul : Nat.choose (n - 1) γ * (γ ! * (n - 1 - γ)!) = (n - 1)! := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hle
  have hpos : 0 < γ ! * (n - 1 - γ)! := mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine ⟨?_, ?_⟩
  · exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm
  · have hposR : ((γ ! : ℝ) * ((n - 1 - γ)! : ℝ)) ≠ 0 := by exact_mod_cast hpos.ne'
    have hmulR : (Nat.choose (n - 1) γ : ℝ) * ((γ ! : ℝ) * ((n - 1 - γ)! : ℝ)) =
        ((n - 1)! : ℝ) := by
      exact_mod_cast hmul
    exact eq_div_of_mul_eq hposR hmulR

/-- Factorial / Gamma form of the complete-graph cover-time CDF. -/
theorem completeGraph_coverCdf_factorial {n : ℕ} (hn : 2 ≤ n) (z : Fin n) (t : ℕ) :
    (walkLaw (completeGraph (Fin n)) z (coverEvent t)).toReal =
      ∑ γ ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ (γ - 1) * (((n - 1)! : ℝ) / ((γ ! : ℝ) * ((n - γ - 1)! : ℝ))) *
          (1 - ((n - γ - 1 : ℝ) ^ t) / ((n - 1 : ℝ) ^ t)) := by
  rw [completeGraph_coverCdf hn z t]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hchoose := (completeGraph_choose_eq_factorial_div hγ).2
  rw [Nat.sub_right_comm n 1 γ] at hchoose
  rw [hchoose]

/-- At time `t = 0`, the cover-time PMF of `completeGraph (Fin n)` (`n ≥ 2`) vanishes. -/
theorem completeGraph_coverPmf_zero {n : ℕ} (hn : 2 ≤ n) (z : Fin n) :
    (walkLaw (completeGraph (Fin n)) z
      {ω : ℕ → Fin n | MeasureTheory.coverTime (fun k w ↦ w k) ω = (0 : WithTop ℕ)}).toReal =
      0 := by
  have hempty : {ω : ℕ → Fin n |
      MeasureTheory.coverTime (fun k w ↦ w k) ω = (0 : WithTop ℕ)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h
    have hmem : ω ∈ coverEvent (V := Fin n) 0 := by
      rw [coverEvent_def]
      exact h.le
    have hle := mem_coverEvent_iff.mp hmem
    let y : Fin n := if ω 0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    obtain ⟨k, hk, hky⟩ := hle y
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    dsimp [y] at hky
    split_ifs at hky with h0
    · exact absurd (congrArg Fin.val hky) (by simp [h0])
    · exact h0 hky
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- Exact cover-time PMF for `completeGraph (Fin n)` (`2 ≤ n`) at `t ≥ 1` with exponent `t - 1`. -/
theorem completeGraph_coverPmf_succ {n : ℕ} (hn : 2 ≤ n) (z : Fin n) {t : ℕ} (ht : 1 ≤ t) :
    (walkLaw (completeGraph (Fin n)) z
      {ω : ℕ → Fin n | MeasureTheory.coverTime (fun k w ↦ w k) ω = (t : WithTop ℕ)}).toReal =
      ∑ γ ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ (γ - 1) * (Nat.choose (n - 2) (γ - 1) : ℝ) *
          (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ (t - 1) := by
  have heq : {ω : ℕ → Fin n |
      MeasureTheory.coverTime (fun k w ↦ w k) ω = (t : WithTop ℕ)} =
      coverEvent t \ coverEvent (t - 1) := by
    ext ω
    simp only [Set.mem_sdiff, mem_ofPred_eq, coverEvent_def]
    constructor
    · intro h
      refine ⟨h.le, ?_⟩
      intro hle
      rw [h] at hle
      have h' : t ≤ t - 1 := Nat.cast_le.mp hle
      omega
    · rintro ⟨hle, hnot⟩
      cases hval : MeasureTheory.coverTime (fun k (w : ℕ → Fin n) ↦ w k) ω with
      | top =>
        rw [hval] at hle
        simp at hle
      | coe s =>
        have hs1 : s ≤ t := Nat.cast_le.mp (hval ▸ hle)
        have hs2 : ¬ (s ≤ t - 1) := fun h ↦ hnot (hval ▸ Nat.cast_le.mpr h)
        have hst : s = t := by omega
        simp [hst]
  have hsub : coverEvent (V := Fin n) (t - 1) ⊆ coverEvent (V := Fin n) t := by
    intro ω hω
    rw [mem_coverEvent_iff] at hω ⊢
    intro y
    obtain ⟨k, hk, hky⟩ := hω y
    exact ⟨k, hk.trans (Nat.sub_le t 1), hky⟩
  have hm_prev : MeasurableSet (coverEvent (V := Fin n) (t - 1)) := measurableSet_coverEvent (t - 1)
  let μ := walkLaw (completeGraph (Fin n)) z
  rw [heq, measure_sdiff hsub hm_prev.nullMeasurableSet (walkLaw_measure_ne_top _ _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (walkLaw_measure_ne_top _ _ _)]
  change (μ (coverEvent t)).toReal - (μ (coverEvent (t - 1))).toReal = _
  rw [completeGraph_coverCdf hn z t, completeGraph_coverCdf hn z (t - 1), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  obtain ⟨hγ1, hγn⟩ := Finset.mem_Icc.mp hγ
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbase : ((n - γ - 1 : ℝ) / (n - 1 : ℝ)) = 1 - (γ : ℝ) / (n - 1 : ℝ) := by
    field_simp [hn1]
    ring
  have hchoose_nat : γ * Nat.choose (n - 1) γ = (n - 1) * Nat.choose (n - 2) (γ - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hγ1
    have hmul := Nat.add_one_mul_choose_eq m k
    simpa [Nat.add_sub_cancel, mul_comm] using hmul.symm
  have hchoose_real : (Nat.choose (n - 1) γ : ℝ) * ((γ : ℝ) / (n - 1 : ℝ)) =
      (Nat.choose (n - 2) (γ - 1) : ℝ) := by
    have hmulR : (γ : ℝ) * (Nat.choose (n - 1) γ : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (γ - 1) : ℝ) := by
      exact_mod_cast hchoose_nat
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hmulR
    field_simp [hn1]
    linarith
  have hpow : (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ (t - 1) - (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ t =
      (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ (t - 1) * ((γ : ℝ) / (n - 1 : ℝ)) := by
    conv_lhs => rhs; rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  rw [← div_pow, ← div_pow, hbase]
  calc
    (-1 : ℝ) ^ (γ - 1) * (Nat.choose (n - 1) γ : ℝ) *
        (1 - (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ t) -
      (-1 : ℝ) ^ (γ - 1) * (Nat.choose (n - 1) γ : ℝ) *
        (1 - (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ (t - 1))
      = (-1 : ℝ) ^ (γ - 1) * (Nat.choose (n - 1) γ : ℝ) *
          ((1 - (γ : ℝ) / (n - 1 : ℝ)) ^ (t - 1) - (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ t) := by ring
    _ = (-1 : ℝ) ^ (γ - 1) * ((Nat.choose (n - 1) γ : ℝ) * ((γ : ℝ) / (n - 1 : ℝ))) *
          (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ (t - 1) := by rw [hpow]; ring
    _ = (-1 : ℝ) ^ (γ - 1) * (Nat.choose (n - 2) (γ - 1) : ℝ) *
          (1 - (γ : ℝ) / (n - 1 : ℝ)) ^ (t - 1) := by rw [hchoose_real]

/-- Factorial / Gamma identity for the complete-graph cover-time PMF coefficients. -/
theorem completeGraph_coverPmf_paper_factorial_eq {n γ : ℕ} (hn : 2 ≤ n)
    (hγ : γ ∈ Finset.Icc 1 (n - 1)) :
    ((n - 2)! : ℝ) / (((γ - 1)! : ℝ) * ((n - γ - 1)! : ℝ)) =
      (Nat.choose (n - 2) (γ - 1) : ℝ) := by
  obtain ⟨hγ1, hγn⟩ := Finset.mem_Icc.mp hγ
  have hle : γ - 1 ≤ n - 2 := by omega
  have hsub : n - 2 - (γ - 1) = n - γ - 1 := by omega
  have hmul : Nat.choose (n - 2) (γ - 1) * ((γ - 1)! * (n - γ - 1)!) = (n - 2)! := by
    rw [← hsub]
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hle
  have hpos : (((γ - 1)! : ℝ) * ((n - γ - 1)! : ℝ)) ≠ 0 := by
    exact_mod_cast (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  have hmulR : (Nat.choose (n - 2) (γ - 1) : ℝ) * (((γ - 1)! : ℝ) * ((n - γ - 1)! : ℝ)) =
      ((n - 2)! : ℝ) := by
    exact_mod_cast hmul
  exact (eq_div_of_mul_eq hpos hmulR).symm

/-- Counterexample on `completeGraph (Fin 3)` at `t = 1`: replacing exponent `t - 1` by `t` in the
cover-time PMF formula evaluates to `1 / 2`, whereas the true cover-time PMF is `0`. -/
theorem completeGraph_coverPmf_paper_counterexample :
    (∑ γ ∈ Finset.Icc 1 2,
      (-1 : ℝ) ^ (γ - 1) * (Nat.choose 1 (γ - 1) : ℝ) * (1 - (γ : ℝ) / 2) ^ 1) = 1 / 2 ∧
      (walkLaw (completeGraph (Fin 3)) (0 : Fin 3)
        {ω : ℕ → Fin 3 |
          MeasureTheory.coverTime (fun k w ↦ w k) ω = (1 : WithTop ℕ)}).toReal = 0 ∧
      (∑ γ ∈ Finset.Icc 1 2,
        (-1 : ℝ) ^ (γ - 1) * (Nat.choose 1 (γ - 1) : ℝ) * (1 - (γ : ℝ) / 2) ^ 1) ≠
      (walkLaw (completeGraph (Fin 3)) (0 : Fin 3)
        {ω : ℕ → Fin 3 |
          MeasureTheory.coverTime (fun k w ↦ w k) ω = (1 : WithTop ℕ)}).toReal := by
  have hpaper : (∑ γ ∈ Finset.Icc 1 2,
      (-1 : ℝ) ^ (γ - 1) * (Nat.choose 1 (γ - 1) : ℝ) * (1 - (γ : ℝ) / 2) ^ 1) = 1 / 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  have htrue : (walkLaw (completeGraph (Fin 3)) (0 : Fin 3)
      {ω : ℕ → Fin 3 | MeasureTheory.coverTime (fun k w ↦ w k) ω = (1 : WithTop ℕ)}).toReal =
      0 := by
    rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl,
      completeGraph_coverPmf_succ (by decide) (0 : Fin 3) (by decide)]
    rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  refine ⟨hpaper, htrue, ?_⟩
  rw [hpaper, htrue]
  norm_num

end CompleteGraph

section CycleGraph

/-- Every vertex in `cycleGraph n` (`3 ≤ n`) has degree `2`. -/
theorem cycleGraph_degree_eq {n : ℕ} (hn : 3 ≤ n) (x : Fin n) : (cycleGraph n).degree x = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact cycleGraph_degree_three_le

/-- The cycle graph `cycleGraph n` (`3 ≤ n`) has `n` edges. -/
theorem cycleGraph_edgeFinset_card {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).edgeFinset.card = n := by
  have hsum := sum_degrees_eq_twice_card_edges (cycleGraph n)
  have hdeg : ∑ v : Fin n, (cycleGraph n).degree v = 2 * n := by
    simp [cycleGraph_degree_eq hn]
    ring
  omega

/-- Discrete order-convexity on `cycleGraph n`: along any path starting at `0`, if neither `i₁` nor
`i₃` (`1 ≤ i₁ < i₂ < i₃ < n`) is visited by time `t`, then `i₂` is not visited by time `t`. -/
theorem cycleGraph_unvisited_orderConvex {n : ℕ} {t : ℕ} {ω : ℕ → Fin n}
    (h0 : (ω 0).val = 0) (hadj : ∀ k : ℕ, (cycleGraph n).Adj (ω k) (ω (k + 1)))
    {i₁ i₂ i₃ : ℕ} (hi₁ : 1 ≤ i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) (hi₃ : i₃ < n)
    (hnot1 : ∀ k ≤ t, (ω k).val ≠ i₁) (hnot3 : ∀ k ≤ t, (ω k).val ≠ i₃) :
    ∀ k ≤ t, (ω k).val ≠ i₂ := by
  have hsplit : ∀ k ≤ t, (ω k).val < i₁ ∨ i₃ < (ω k).val := by
    intro k hk
    induction k with
    | zero =>
      exact Or.inl (by omega)
    | succ k ih =>
      have hk_le : k ≤ t := Nat.le_of_succ_le hk
      have ihk := ih hk_le
      have hk1_ne1 : (ω (k + 1)).val ≠ i₁ := hnot1 (k + 1) hk
      have hk1_ne3 : (ω (k + 1)).val ≠ i₃ := hnot3 (k + 1) hk
      have hstep := (cycleGraph_adj').mp (hadj k)
      have hlt_k : (ω k).val < n := (ω k).isLt
      have hlt_k1 : (ω (k + 1)).val < n := (ω (k + 1)).isLt
      have hsub_val : ∀ a b : Fin n,
          (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
        intro a b
        by_cases hba : b ≤ a
        · have hle : b.val ≤ a.val := hba
          simp only [hle, ↓reduceIte, Fin.coe_sub_iff_le.mpr hba]
        · have hlt : a < b := lt_of_not_ge hba
          have hnotle : ¬ (b.val ≤ a.val) := fun h ↦ hba h
          simp only [hnotle, ↓reduceIte, Fin.coe_sub_iff_lt.mpr hlt]
      rw [hsub_val (ω k) (ω (k + 1)), hsub_val (ω (k + 1)) (ω k)] at hstep
      split_ifs at hstep <;> omega
  intro k hk
  rcases hsplit k hk with hlt | hgt <;> omega

private lemma interval_euler_indicator {n : ℕ} (hn : 3 ≤ n) (U : Finset ℕ)
    (hU_sub : U ⊆ Finset.Ico 1 n)
    (hU_conv : ∀ i₁ ∈ U, ∀ i₃ ∈ U, ∀ i₂, i₁ ≤ i₂ → i₂ ≤ i₃ → i₂ ∈ U) :
    (if U = ∅ then (1 : ℝ) else 0) =
      (∑ i ∈ Finset.Ico 1 n, if i ∉ U then (1 : ℝ) else 0) -
        ∑ i ∈ Finset.Ico 1 (n - 1), if i ∉ U ∨ i + 1 ∉ U then (1 : ℝ) else 0 := by
  let E : Finset ℕ := (Finset.Ico 1 (n - 1)).filter fun i ↦ i ∈ U ∧ i + 1 ∈ U
  have hsum1 : ∑ i ∈ Finset.Ico 1 n, (if i ∉ U then (1 : ℝ) else 0) =
      ((Finset.Ico 1 n).card : ℝ) - (U.card : ℝ) := by
    have hsplit : ∀ i ∈ Finset.Ico 1 n,
        (if i ∉ U then (1 : ℝ) else 0) = (1 : ℝ) - (if i ∈ U then (1 : ℝ) else 0) := by
      intro i _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_comm, Finset.inter_eq_left.mpr hU_sub, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum2 : ∑ i ∈ Finset.Ico 1 (n - 1), (if i ∉ U ∨ i + 1 ∉ U then (1 : ℝ) else 0) =
      ((Finset.Ico 1 (n - 1)).card : ℝ) - (E.card : ℝ) := by
    have hsplit : ∀ i ∈ Finset.Ico 1 (n - 1),
        (if i ∉ U ∨ i + 1 ∉ U then (1 : ℝ) else 0) =
          (1 : ℝ) - (if i ∈ U ∧ i + 1 ∈ U then (1 : ℝ) else 0) := by
      intro i _
      by_cases hi : i ∈ U <;> by_cases hi1 : i + 1 ∈ U <;> simp [hi, hi1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcards : ((Finset.Ico 1 n).card : ℝ) - ((Finset.Ico 1 (n - 1)).card : ℝ) = 1 := by
    rw [Nat.card_Ico, Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    norm_num
  rw [hsum1, hsum2]
  by_cases hne : U.Nonempty
  · have hnotE : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
    simp only [hnotE, ↓reduceIte]
    let L := U.min' hne
    let R := U.max' hne
    have hL_mem : L ∈ U := Finset.min'_mem U hne
    have hR_mem : R ∈ U := Finset.max'_mem U hne
    have hLR : L ≤ R := Finset.min'_le U R hR_mem
    have hU_eq : U = Finset.Icc L R := by
      ext i
      simp only [Finset.mem_Icc]
      exact ⟨fun hi ↦ ⟨Finset.min'_le U i hi, Finset.le_max' U i hi⟩,
        fun ⟨h1, h2⟩ ↦ hU_conv L hL_mem R hR_mem i h1 h2⟩
    have hE_eq : E = Finset.Ico L R := by
      ext i
      simp only [E, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨_, hi1, hi2⟩
        rw [hU_eq, Finset.mem_Icc] at hi1 hi2
        exact ⟨hi1.1, by omega⟩
      · rintro ⟨hiL, hiR⟩
        have hL1 : 1 ≤ L := (Finset.mem_Ico.mp (hU_sub hL_mem)).1
        have hRn : R < n := (Finset.mem_Ico.mp (hU_sub hR_mem)).2
        have hiU : i ∈ U := hU_eq ▸ Finset.mem_Icc.mpr ⟨hiL, by omega⟩
        have hi1U : i + 1 ∈ U := hU_eq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact ⟨⟨by omega, by omega⟩, hiU, hi1U⟩
    have hUE : (U.card : ℝ) - (E.card : ℝ) = 1 := by
      rw [hU_eq, hE_eq, Nat.card_Icc, Nat.card_Ico, Nat.cast_sub (by omega),
        Nat.cast_sub hLR]
      norm_num
    linarith
  · obtain rfl : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hE_empty : E = ∅ := by
      ext i
      simp [E]
    simp only [↓reduceIte, hE_empty, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Discrete Euler-characteristic pointwise identity for the cover indicator on `cycleGraph n`
(Naiman--Wynn / Dohmen path-interval identity). -/
theorem cycleGraph_coverEvent_indicator_euler {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : ℕ)
    {ω : ℕ → Fin n} (h0 : ω 0 = 0) (hadj : ∀ k : ℕ, (cycleGraph n).Adj (ω k) (ω (k + 1))) :
    (coverEvent t : Set (ℕ → Fin n)).indicator (fun _ ↦ (1 : ℝ)) ω =
      (∑ i ∈ Finset.Ico 1 n,
        (hittingEvent {Fin.ofNat n i} t).indicator (fun _ ↦ (1 : ℝ)) ω) -
      ∑ i ∈ Finset.Ico 1 (n - 1),
        (hittingEvent {Fin.ofNat n i, Fin.ofNat n (i + 1)} t).indicator (fun _ ↦ (1 : ℝ)) ω := by
  let U : Finset ℕ := (Finset.Ico 1 n).filter fun i ↦ ∀ k ≤ t, (ω k).val ≠ i
  have hU_sub : U ⊆ Finset.Ico 1 n := Finset.filter_subset _ _
  have hU_conv : ∀ i₁ ∈ U, ∀ i₃ ∈ U, ∀ i₂, i₁ ≤ i₂ → i₂ ≤ i₃ → i₂ ∈ U := by
    intro i₁ hi₁ i₃ hi₃ i₂ h12 h23
    rcases eq_or_lt_of_le h12 with rfl | h12lt
    · exact hi₁
    rcases eq_or_lt_of_le h23 with rfl | h23lt
    · exact hi₃
    obtain ⟨hi₁_ico, hnot1⟩ := Finset.mem_filter.mp hi₁
    obtain ⟨hi₃_ico, hnot3⟩ := Finset.mem_filter.mp hi₃
    have hi₁_1 : 1 ≤ i₁ := (Finset.mem_Ico.mp hi₁_ico).1
    have hi₃_n : i₃ < n := (Finset.mem_Ico.mp hi₃_ico).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    exact cycleGraph_unvisited_orderConvex (by simp [h0]) hadj hi₁_1 h12lt h23lt hi₃_n
      hnot1 hnot3
  have hcov_iff : ω ∈ coverEvent t ↔ U = ∅ := by
    simp only [mem_coverEvent_iff, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter,
      Finset.mem_Ico, not_and, not_forall, not_not, U]
    constructor
    · intro h i ⟨_, hin⟩
      obtain ⟨k, hk, hki⟩ := h ⟨i, hin⟩
      exact ⟨k, hk, congrArg Fin.val hki⟩
    · intro h y
      by_cases hy0 : y = 0
      · exact ⟨0, Nat.zero_le t, h0.trans hy0.symm⟩
      · have hy1 : 1 ≤ y.val := Nat.pos_of_ne_zero (fun hv ↦ hy0 (Fin.ext (by simp [hv])))
        obtain ⟨k, hk, hkv⟩ := h y.val ⟨hy1, y.isLt⟩
        exact ⟨k, hk, Fin.ext hkv⟩
  have hhit1 : ∀ i ∈ Finset.Ico 1 n,
      (hittingEvent {Fin.ofNat n i} t).indicator (fun _ ↦ (1 : ℝ)) ω =
        if i ∉ U then (1 : ℝ) else 0 := by
    intro i hi
    have hin : i < n := (Finset.mem_Ico.mp hi).2
    have hmem_iff : ω ∈ hittingEvent {Fin.ofNat n i} t ↔ i ∉ U := by
      simp only [mem_hittingEvent_iff, mem_singleton_iff, Finset.mem_filter, hi, true_and,
        not_forall, not_not, U]
      constructor
      · rintro ⟨k, hk, hki⟩
        refine ⟨k, hk, ?_⟩
        simpa [Nat.mod_eq_of_lt hin] using congrArg Fin.val hki
      · rintro ⟨k, hk, hkv⟩
        refine ⟨k, hk, Fin.ext ?_⟩
        simpa [Nat.mod_eq_of_lt hin] using hkv
    by_cases h : ω ∈ hittingEvent {Fin.ofNat n i} t
    · rw [Set.indicator_of_mem h, ite_eq_left_iff.mpr fun h' ↦ absurd (hmem_iff.mp h) h']
    · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun h' ↦ absurd (hmem_iff.mpr h') h]
  have hhit2 : ∀ i ∈ Finset.Ico 1 (n - 1),
      (hittingEvent {Fin.ofNat n i, Fin.ofNat n (i + 1)} t).indicator (fun _ ↦ (1 : ℝ)) ω =
        if i ∉ U ∨ i + 1 ∉ U then (1 : ℝ) else 0 := by
    intro i hi
    have hin : i < n - 1 := (Finset.mem_Ico.mp hi).2
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hico1 : i ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hi1, by omega⟩
    have hico2 : i + 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hmem_iff : ω ∈ hittingEvent {Fin.ofNat n i, Fin.ofNat n (i + 1)} t ↔
        i ∉ U ∨ i + 1 ∉ U := by
      simp only [mem_hittingEvent_iff, mem_insert_iff, mem_singleton_iff, Finset.mem_filter,
        hico1, hico2, true_and, not_forall, not_not, U]
      constructor
      · rintro ⟨k, hk, hk1 | hk2⟩
        · left; refine ⟨k, hk, ?_⟩
          simpa [Nat.mod_eq_of_lt (by omega : i < n)] using congrArg Fin.val hk1
        · right; refine ⟨k, hk, ?_⟩
          simpa [Nat.mod_eq_of_lt (by omega : i + 1 < n)] using congrArg Fin.val hk2
      · rintro (⟨k, hk, hkv⟩ | ⟨k, hk, hkv⟩)
        · refine ⟨k, hk, Or.inl (Fin.ext ?_)⟩
          simpa [Nat.mod_eq_of_lt (by omega : i < n)] using hkv
        · refine ⟨k, hk, Or.inr (Fin.ext ?_)⟩
          simpa [Nat.mod_eq_of_lt (by omega : i + 1 < n)] using hkv
    by_cases h : ω ∈ hittingEvent {Fin.ofNat n i, Fin.ofNat n (i + 1)} t
    · rw [Set.indicator_of_mem h, ite_eq_left_iff.mpr fun h' ↦ absurd (hmem_iff.mp h) h']
    · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun h' ↦ absurd (hmem_iff.mpr h') h]
  rw [Finset.sum_congr rfl hhit1, Finset.sum_congr rfl hhit2]
  by_cases hcov : ω ∈ coverEvent t
  · rw [Set.indicator_of_mem hcov, ← interval_euler_indicator hn U hU_sub hU_conv,
      ite_eq_left_iff.mpr fun h' ↦ absurd (hcov_iff.mp hcov) h']
  · rw [Set.indicator_of_notMem hcov, ← interval_euler_indicator hn U hU_sub hU_conv,
      ite_eq_right_iff.mpr fun h' ↦ absurd (hcov_iff.mpr h') hcov]

/-- Exact cover-time CDF on the cycle graph `cycleGraph n` (`3 ≤ n`) starting at `0`. -/
theorem cycleGraph_coverCdf {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : ℕ) :
    (walkLaw (cycleGraph n) (0 : Fin n) (coverEvent t)).toReal =
      (∑ i ∈ Finset.Ico 1 n,
        (walkLaw (cycleGraph n) (0 : Fin n) (hittingEvent {Fin.ofNat n i} t)).toReal) -
      ∑ i ∈ Finset.Ico 1 (n - 1),
        (walkLaw (cycleGraph n) (0 : Fin n)
          (hittingEvent {Fin.ofNat n i, Fin.ofNat n (i + 1)} t)).toReal := by
  let μ := walkLaw (cycleGraph n) (0 : Fin n)
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    exact connected_cycleGraph_add_one
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  have hae : (fun ω ↦ (coverEvent t : Set (ℕ → Fin n)).indicator (fun _ ↦ (1 : ℝ)) ω) =ᵐ[μ]
      fun ω ↦
        (∑ i ∈ Finset.Ico 1 n,
          (hittingEvent {Fin.ofNat n i} t).indicator (fun _ ↦ (1 : ℝ)) ω) -
        ∑ i ∈ Finset.Ico 1 (n - 1),
          (hittingEvent {Fin.ofNat n i, Fin.ofNat n (i + 1)} t).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [walkLaw_ae_zero (cycleGraph n) (0 : Fin n),
      walkLaw_ae_adj hconn hcard (0 : Fin n)] with ω h0 hadj
    exact cycleGraph_coverEvent_indicator_euler hn t h0 hadj
  have hint1 : Integrable (fun ω ↦ ∑ i ∈ Finset.Ico 1 n,
      (hittingEvent {Fin.ofNat n i} t).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    exact (integrable_indicator_iff
      (measurableSet_hittingEvent _ (measurableSet_singleton _) t)).mpr integrableOn_const
  have hint2 : Integrable (fun ω ↦ ∑ i ∈ Finset.Ico 1 (n - 1),
      (hittingEvent {Fin.ofNat n i, Fin.ofNat n (i + 1)} t).indicator
        (fun _ ↦ (1 : ℝ)) ω) μ := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    exact (integrable_indicator_iff
      (measurableSet_hittingEvent _ (Set.toFinite _).measurableSet t)).mpr integrableOn_const
  have hcov_int : (μ (coverEvent t)).toReal =
      ∫ ω, (coverEvent t : Set (ℕ → Fin n)).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    rw [← Measure.real_def, ← integral_indicator_one (measurableSet_coverEvent t)]
    rfl
  rw [hcov_int, integral_congr_ae hae, integral_sub hint1 hint2,
    integral_finsetSum _ (fun i _ ↦ (integrable_indicator_iff
      (measurableSet_hittingEvent _ (measurableSet_singleton _) t)).mpr integrableOn_const),
    integral_finsetSum _ (fun i _ ↦ (integrable_indicator_iff
      (measurableSet_hittingEvent _ (Set.toFinite _).measurableSet t)).mpr integrableOn_const)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Measure.real_def, ← integral_indicator_one
      (measurableSet_hittingEvent _ (measurableSet_singleton _) t)]
    rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Measure.real_def, ← integral_indicator_one
      (measurableSet_hittingEvent _ (Set.toFinite _).measurableSet t)]
    rfl

private def cycleShiftIso (n : ℕ) [NeZero n] (d : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun x := x + d
  invFun x := x - d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d
  map_rel_iff' {u v} := by
    simp only [cycleGraph_adj', Equiv.coe_fn_mk, add_sub_add_right_eq_sub]

/-- Cover-time law invariance under choice of starting vertex on `cycleGraph n`. -/
theorem cycleGraph_coverEvent_start_invariant (n : ℕ) (z w : Fin n) (t : ℕ) :
    walkLaw (cycleGraph n) z (coverEvent t) = walkLaw (cycleGraph n) w (coverEvent t) := by
  cases n with
  | zero => exact Fin.elim0 z
  | succ m =>
    have h := walkLaw_coverEvent_iso (cycleShiftIso (m + 1) (w - z)) z t
    simpa [cycleShiftIso, add_sub_cancel] using h

/-- Cycle-graph cover-time CDF starting from an arbitrary vertex `z : Fin n`. -/
theorem cycleGraph_coverCdf_any_start {n : ℕ} [NeZero n] (hn : 3 ≤ n) (z : Fin n) (t : ℕ) :
    (walkLaw (cycleGraph n) z (coverEvent t)).toReal =
      (∑ i ∈ Finset.Ico 1 n,
        (walkLaw (cycleGraph n) (0 : Fin n) (hittingEvent {Fin.ofNat n i} t)).toReal) -
      ∑ i ∈ Finset.Ico 1 (n - 1),
        (walkLaw (cycleGraph n) (0 : Fin n)
          (hittingEvent {Fin.ofNat n i, Fin.ofNat n (i + 1)} t)).toReal := by
  rw [cycleGraph_coverEvent_start_invariant n z (0 : Fin n) t, cycleGraph_coverCdf hn t]

end CycleGraph

section PathGraph

private lemma pathGraph_neighborFinset_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset (0 : Fin n) = {Fin.ofNat n 1} := by
  ext y
  rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton]
  have h0val : ((0 : Fin n)).val = 0 := Fin.val_zero n
  have h1val : (Fin.ofNat n 1).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  constructor
  · rintro (h | h)
    · exact Fin.ext (by omega)
    · omega
  · intro hy
    rw [hy]
    exact Or.inl (by omega)

private lemma pathGraph_neighborFinset_last {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset (Fin.ofNat n (n - 1)) = {Fin.ofNat n (n - 2)} := by
  ext y
  rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton]
  have hl : (Fin.ofNat n (n - 1)).val = n - 1 := by
    simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  have hp : (Fin.ofNat n (n - 2)).val = n - 2 := by
    simp [Nat.mod_eq_of_lt (by omega : n - 2 < n)]
  have hylt : y.val < n := y.isLt
  constructor
  · rintro (h | h)
    · omega
    · exact Fin.ext (by omega)
  · intro hy
    rw [hy]
    exact Or.inr (by omega)

/-- Both endpoints `0` and `n - 1` of `pathGraph n` (`2 ≤ n`) have degree `1`. -/
theorem pathGraph_degree_endpoints {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (pathGraph n).degree (0 : Fin n) = 1 ∧
      (pathGraph n).degree (Fin.ofNat n (n - 1)) = 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    pathGraph_neighborFinset_zero hn, pathGraph_neighborFinset_last hn,
    Finset.card_singleton, Finset.card_singleton]
  exact ⟨rfl, rfl⟩

/-- Every interior vertex `x : Fin n` (`0 < x.val` and `x.val + 1 < n`) of `pathGraph n` has
degree `2`. -/
theorem pathGraph_degree_interior {n : ℕ} (x : Fin n) (hx0 : 0 < x.val) (hxn : x.val + 1 < n) :
    (pathGraph n).degree x = 2 := by
  let left : Fin n := ⟨x.val - 1, by omega⟩
  let right : Fin n := ⟨x.val + 1, hxn⟩
  have hnf : (pathGraph n).neighborFinset x = {left, right} := by
    ext y
    rw [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inr (Fin.ext h.symm)
      · exact Or.inl (Fin.ext (by dsimp [left]; omega))
    · rintro (rfl | rfl)
      · exact Or.inr (by dsimp [left]; omega)
      · exact Or.inl (by dsimp [right])
  have hne : left ≠ right := by
    intro h
    have := congrArg Fin.val h
    simp [left, right] at this
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair hne]

/-- The path graph `pathGraph n` (`2 ≤ n`) has `n - 1` edges. -/
theorem pathGraph_edgeFinset_card {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).edgeFinset.card = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hsum := sum_degrees_eq_twice_card_edges (pathGraph n)
  let z0 : Fin n := 0
  let zl : Fin n := Fin.ofNat n (n - 1)
  have hne0l : z0 ≠ zl := by
    intro h
    have hv := congrArg Fin.val h
    simp only [z0, zl, Fin.val_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv
    omega
  have hcompl : ((Finset.univ.erase z0).erase zl) =
      Finset.univ.filter fun x : Fin n ↦ 0 < x.val ∧ x.val + 1 < n := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true,
      z0, zl]
    constructor
    · rintro ⟨hxl, hx0⟩
      refine ⟨Nat.pos_of_ne_zero (fun hv ↦ hx0 (Fin.ext (by rw [Fin.val_zero n, hv]))), ?_⟩
      have hne' : x.val ≠ n - 1 := fun hv ↦ hxl (Fin.ext (by
        simp [Nat.mod_eq_of_lt (by omega : n - 1 < n), hv]))
      omega
    · rintro ⟨hx0, hxn⟩
      refine ⟨?_, ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv
        omega
      · intro h
        have hv := congrArg Fin.val h
        rw [Fin.val_zero n] at hv
        omega
  have hdeg_sum : ∑ x : Fin n, (pathGraph n).degree x = 2 * (n - 1) := by
    have hz0 : z0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hzl : zl ∈ (Finset.univ : Finset (Fin n)).erase z0 :=
      Finset.mem_erase.mpr ⟨hne0l.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hz0, ← Finset.add_sum_erase _ _ hzl, hcompl]
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin n ↦ 0 < x.val ∧ x.val + 1 < n),
        (pathGraph n).degree x = 2 := fun x hx ↦
      pathGraph_degree_interior x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hcard_int : (Finset.univ.filter fun x : Fin n ↦ 0 < x.val ∧ x.val + 1 < n).card =
        n - 2 := by
      rw [← hcompl, Finset.card_erase_of_mem hzl, Finset.card_erase_of_mem hz0, Finset.card_fin]
      omega
    have hend := pathGraph_degree_endpoints hn
    rw [hcard_int, hend.1, hend.2]
    omega
  omega

/-- Discrete intermediate value property on `pathGraph n`: any edge-following trajectory visiting
endpoints at times `k₁` and `k₂` visits every intermediate vertex between `(ω k₁).val` and
`(ω k₂).val`. -/
theorem pathGraph_discrete_ivt {n : ℕ} {ω : ℕ → Fin n}
    (hadj : ∀ k : ℕ, (pathGraph n).Adj (ω k) (ω (k + 1))) {a b : ℕ} (hab : a ≤ b) {y : ℕ}
    (hlo : min (ω a).val (ω b).val ≤ y) (hhi : y ≤ max (ω a).val (ω b).val) :
    ∃ k ∈ Set.Icc a b, (ω k).val = y := by
  induction d : b - a generalizing a with
  | zero =>
    have heq : a = b := by omega
    subst heq
    refine ⟨a, ⟨le_rfl, le_rfl⟩, ?_⟩
    simp only [min_self, max_self] at hlo hhi
    omega
  | succ d ih =>
    by_cases hya : (ω a).val = y
    · exact ⟨a, ⟨le_rfl, hab⟩, hya⟩
    have hstep := (pathGraph_adj).mp (hadj a)
    have hlo' : min (ω (a + 1)).val (ω b).val ≤ y := by omega
    have hhi' : y ≤ max (ω (a + 1)).val (ω b).val := by omega
    obtain ⟨k, ⟨hka, hkb⟩, hky⟩ := ih (by omega) hlo' hhi' (by omega)
    exact ⟨k, ⟨by omega, hkb⟩, hky⟩

/-- On `pathGraph n` (`2 ≤ n`), covering all vertices by time `t` is almost surely equivalent
under `walkLaw` to visiting both endpoints `0` and `n - 1` by time `t`. -/
theorem pathGraph_coverEvent_eq_ae {n : ℕ} [NeZero n] (hn : 2 ≤ n) (z : Fin n) (t : ℕ) :
    walkLaw (pathGraph n) z (coverEvent t) =
      walkLaw (pathGraph n) z
        (hittingEvent {(0 : Fin n)} t ∩ hittingEvent {Fin.ofNat n (n - 1)} t) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  refine measure_congr ?_
  filter_upwards [walkLaw_ae_adj hconn hcard z] with ω hadj
  simp only [mem_coverEvent_iff, mem_inter_iff, mem_hittingEvent_iff, mem_singleton_iff]
  constructor
  · intro h
    exact ⟨h (0 : Fin n), h (Fin.ofNat n (n - 1))⟩
  · rintro ⟨⟨k₀, hk₀, h0⟩, ⟨kl, hkl, hl⟩⟩ y
    have h0v : (ω k₀).val = 0 := by simp [h0]
    have hlv : (ω kl).val = n - 1 := by
      simp [hl, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have hy : y.val ≤ n - 1 := Nat.le_pred_of_lt y.isLt
    rcases le_total k₀ kl with hle | hle
    · obtain ⟨k, ⟨_, hkb⟩, hky⟩ := pathGraph_discrete_ivt hadj hle
        (by omega : min (ω k₀).val (ω kl).val ≤ y.val)
        (by omega : y.val ≤ max (ω k₀).val (ω kl).val)
      exact ⟨k, hkb.trans hkl, Fin.ext hky⟩
    · obtain ⟨k, ⟨_, hkb⟩, hky⟩ := pathGraph_discrete_ivt hadj hle
        (by omega : min (ω kl).val (ω k₀).val ≤ y.val)
        (by omega : y.val ≤ max (ω kl).val (ω k₀).val)
      exact ⟨k, hkb.trans hk₀, Fin.ext hky⟩

/-- Exact cover-time CDF on the path graph `pathGraph n` (`2 ≤ n`). -/
theorem pathGraph_coverCdf {n : ℕ} [NeZero n] (hn : 2 ≤ n) (z : Fin n) (t : ℕ) :
    (walkLaw (pathGraph n) z (coverEvent t)).toReal =
      (walkLaw (pathGraph n) z (hittingEvent {(0 : Fin n)} t)).toReal +
        (walkLaw (pathGraph n) z (hittingEvent {Fin.ofNat n (n - 1)} t)).toReal -
        (walkLaw (pathGraph n) z (hittingEvent {(0 : Fin n), Fin.ofNat n (n - 1)} t)).toReal := by
  let μ := walkLaw (pathGraph n) z
  let A : Set (ℕ → Fin n) := hittingEvent {(0 : Fin n)} t
  let B : Set (ℕ → Fin n) := hittingEvent {Fin.ofNat n (n - 1)} t
  have hB : MeasurableSet B := measurableSet_hittingEvent _ (measurableSet_singleton _) t
  have hAB : A ∪ B = hittingEvent {(0 : Fin n), Fin.ofNat n (n - 1)} t := by
    rw [← hittingEvent_union]
    rfl
  have hsum := measure_union_add_inter (μ := μ) A hB
  rw [hAB] at hsum
  have hreal : (μ (hittingEvent {(0 : Fin n), Fin.ofNat n (n - 1)} t)).toReal +
      (μ (A ∩ B)).toReal = (μ A).toReal + (μ B).toReal := by
    rw [← ENNReal.toReal_add (walkLaw_measure_ne_top _ _ _) (walkLaw_measure_ne_top _ _ _),
      ← ENNReal.toReal_add (walkLaw_measure_ne_top _ _ _) (walkLaw_measure_ne_top _ _ _), hsum]
  rw [pathGraph_coverEvent_eq_ae hn z t]
  change (μ (A ∩ B)).toReal = _
  linarith

/-- Specialization of the path-graph cover-time CDF when starting at endpoint `0`. -/
theorem pathGraph_coverCdf_start_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℕ) :
    (walkLaw (pathGraph n) (0 : Fin n) (coverEvent t)).toReal =
      (walkLaw (pathGraph n) (0 : Fin n) (hittingEvent {Fin.ofNat n (n - 1)} t)).toReal := by
  rw [pathGraph_coverEvent_eq_ae hn (0 : Fin n) t]
  congr 1
  refine measure_congr ?_
  filter_upwards [walkLaw_ae_zero (pathGraph n) (0 : Fin n)] with ω h0
  simp only [mem_inter_iff, mem_hittingEvent_iff, mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨0, Nat.zero_le t, h0⟩, h⟩⟩

/-- Specialization of the path-graph cover-time CDF when starting at endpoint `n - 1`. -/
theorem pathGraph_coverCdf_start_last {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℕ) :
    (walkLaw (pathGraph n) (Fin.ofNat n (n - 1)) (coverEvent t)).toReal =
      (walkLaw (pathGraph n) (Fin.ofNat n (n - 1)) (hittingEvent {(0 : Fin n)} t)).toReal := by
  rw [pathGraph_coverEvent_eq_ae hn (Fin.ofNat n (n - 1)) t]
  congr 1
  refine measure_congr ?_
  filter_upwards [walkLaw_ae_zero (pathGraph n) (Fin.ofNat n (n - 1))] with ω h0
  simp only [mem_inter_iff, mem_hittingEvent_iff, mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨0, Nat.zero_le t, h0⟩⟩⟩

end PathGraph

end Papers.arxiv_0910_3545
