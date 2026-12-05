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

public import Papers.arxiv_0910_3545.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.NumberTheory.FrobeniusNumber
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Hitting, Commute, and Cover Time Distributions on Finite Graphs

Formalization of Sections 2 and 2.1–2.3 of `arXiv:0910.3545v1` (Nikola Zlatanov & Ljupco Kocarev,
"Random walks on networks: cumulative distribution of cover time") under standard Lean axioms.

## Main results

* **Stationary distribution & ergodic limit**: `stationaryDist`, `isProbDist_stationaryDist`,
  `isStationaryMeasure_stationaryDist_walkMatrix`, `isIrreducible_walkMatrix_of_connected`,
  `isAperiodic_walkMatrix_of_not_isBipartite`, `tendsto_walkMatrix_pow_of_isAperiodic`,
  `tendsto_walkMatrix_pow_of_not_isBipartite`, and bipartite counterexample
  `stationaryLimit_bipartite_counterexample`.
* **Hitting time via absorbing matrices**: `hittingCdfMatrix_eq_walkLaw`,
  `hittingCdfMatrix_singleton_eq_walkLaw`, `hittingPmfMatrix_eq_walkLaw`,
  `hittingPmfMatrix_singleton_eq_walkLaw`, and `tendsto_hittingCdfMatrix_one`.
* **Commute time convolution & block matrix**: `zeroRowMatrix_pow_eq_walkLaw`,
  `walkLaw_commuteTime_eq_convolution`, `walkLaw_commuteTime_eq_convolution_Icc`,
  `commuteBlockMatrix_pow_inl_inr_eq_walkLaw`, `tendsto_commuteBlockMatrix_pow_inl_inr_one`,
  and the `\kappa_{ij} - 1` counterexample `commuteBlockMatrix_cdf_sub_one_counterexample`.
* **Cover time dual inclusion–exclusion & complexity**: `coverEvent_eq_ae_iInter_erase`,
  `coverCdf_eq_dual_inclusion_exclusion`, `coverCdf_eq_sum_powersetCard`,
  `coverCdf_complexity_card`, `coverCdf_last_term_sign_counterexample`, and
  `coverCdf_complexity_sum_counterexample`.

## Source correspondence

* `cov-time-final.tex:152-272` (Section II, Eqs. (1)–(3)):
  stationary distribution limit, absorbing-matrix hitting CDF/PMF, commute-time convolution and
  two-copy block matrix `C`, cover-time dual inclusion–exclusion, and term count `2^{n-1} - 1`.

## Formalization notes

* `cov-time-final.tex:170`: `m_{ij}^t \to d(j)/(2m)` requires non-bipartiteness (aperiodicity);
  see `stationaryLimit_bipartite_counterexample`.
* `cov-time-final.tex:228`: `c_{i,i+n}^t` equals
  `P(\kappa_{ij} + 1 \le t) = P(\kappa_{ij} \le t - 1)`, not the CDF of `\kappa_{ij} - 1`; see
  `commuteBlockMatrix_pow_inl_inr_eq_walkLaw` and `commuteBlockMatrix_cdf_sub_one_counterexample`.
* `cov-time-final.tex:254,261,270`: Eq. (3) runs over the `n - 1` vertices `V \ {z}` with
  final sign `(-1)^{n-2}` (not `(-1)^{n-1}` and not all `n` nodes), and the complexity sum is
  `\sum_{j=1}^{n-1} \binom{n-1}{j} = 2^{n-1} - 1`; see
  `coverCdf_last_term_sign_counterexample` and `coverCdf_complexity_sum_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_0910_3545

/-! ### 1. Stationary Distribution and Aperiodic Convergence -/

section StationaryDistribution

private lemma exists_odd_closedWalk_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ v₀ : V, ∃ w : G.Walk v₀ v₀, Odd w.length := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  let p : ∀ v : V, G.Walk v₀ v := fun v ↦ Classical.choice (hG.preconnected v₀ v)
  let c : V → Fin 2 := fun v ↦ if Even (p v).length then 0 else 1
  have hnot_col : ¬ ∀ u v : V, G.Adj u v → c u ≠ c v :=
    fun h ↦ hnb ⟨Coloring.mk c fun {u v} ↦ h u v⟩
  push Not at hnot_col
  obtain ⟨u, v, huv, heq⟩ := hnot_col
  have hpar : Even (p u).length ↔ Even (p v).length := by
    by_cases hu : Even (p u).length <;> by_cases hv : Even (p v).length <;>
      simp [c, hu, hv] at heq ⊢
  refine ⟨v₀, (p u).append (Walk.cons huv (p v).reverse), ?_⟩
  rw [Walk.length_append, Walk.length_cons, Walk.length_reverse]
  have heven : Even ((p u).length + (p v).length) := by
    rcases Nat.even_or_odd (p u).length with hu | hu
    · exact hu.add (hpar.mp hu)
    · exact hu.add_odd (Nat.not_even_iff_odd.mp fun hv ↦
        Nat.not_even_iff_odd.mpr hu (hpar.mpr hv))
  rw [show (p u).length + ((p v).length + 1) = ((p u).length + (p v).length) + 1 by omega]
  exact heven.add_one

private lemma stationaryDist_entry_congr {V : Type*} (G : SimpleGraph V) (j : V)
    (h₁ h₂ : Fintype (G.neighborSet j)) (e₁ e₂ : Fintype G.edgeSet) :
    (@degree V G j h₁ : ℝ) / (2 * (@edgeFinset V G e₁).card : ℝ) =
      (@degree V G j h₂ : ℝ) / (2 * (@edgeFinset V G e₂).card : ℝ) := by
  have hh : h₁ = h₂ := Subsingleton.elim _ _
  have he : e₁ = e₂ := Subsingleton.elim _ _
  subst hh he; rfl

variable {V : Type*} [Fintype V]

/-- Stationary degree distribution `\pi(j) = d(j) / (2 m)` of the simple random walk on `G`. -/
noncomputable def stationaryDist (G : SimpleGraph V) (j : V) : ℝ := by
  classical
  exact (G.degree j : ℝ) / (2 * G.edgeFinset.card : ℝ)

lemma stationaryDist_def (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] :
    stationaryDist G = fun j ↦ (G.degree j : ℝ) / (2 * G.edgeFinset.card : ℝ) := by
  ext j; simp only [stationaryDist]; exact stationaryDist_entry_congr G j _ _ _ _

@[simp, grind =]
lemma stationaryDist_apply (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] (j : V) :
    stationaryDist G j = (G.degree j : ℝ) / (2 * G.edgeFinset.card : ℝ) := by
  rw [stationaryDist_def]

private lemma card_edgeFinset_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) : 0 < G.edgeFinset.card := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hdeg : 0 < G.degree v₀ := degree_pos_of_connected hG hcard v₀
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    sum_degrees_eq_twice_card_edges G
  have hpos : 0 < ∑ v : V, G.degree v := lt_of_lt_of_le hdeg
    (Finset.single_le_sum (f := fun v ↦ G.degree v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀))
  omega

/-- On a connected finite simple graph with `2 ≤ |V|`, `stationaryDist G` is a probability
distribution. -/
theorem isProbDist_stationaryDist {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : IsProbDist (stationaryDist G) := by
  classical
  refine isProbDist_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [stationaryDist_apply]; positivity
  · simp_rw [stationaryDist_apply]
    rw [← Finset.sum_div]
    have hsum : (∑ j : V, (G.degree j : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast sum_degrees_eq_twice_card_edges G
    have hpos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
      have hm : 0 < G.edgeFinset.card := card_edgeFinset_pos_of_connected hG hcard
      positivity
    rw [hsum, div_self hpos.ne']

/-- On a connected finite simple graph with `2 ≤ |V|`, `walkMatrix G` is reversible with respect
to `stationaryDist G`. -/
theorem isReversibleMeasure_stationaryDist_walkMatrix {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : IsReversibleMeasure (walkMatrix G) (stationaryDist G) := by
  classical
  intro x y
  rw [stationaryDist_apply, stationaryDist_apply]
  have hx_pos : 0 < G.degree x := degree_pos_of_connected hG hcard x
  have hy_pos : 0 < G.degree y := degree_pos_of_connected hG hcard y
  by_cases hadj : G.Adj x y
  · have hadj' : G.Adj y x := hadj.symm
    rw [walkMatrix_apply_of_adj G hadj, walkMatrix_apply_of_adj G hadj']
    have hx_ne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx_pos.ne'
    have hy_ne : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy_pos.ne'
    field_simp [hx_ne, hy_ne]
  · have hadj' : ¬ G.Adj y x := fun h ↦ hadj h.symm
    rw [walkMatrix_apply_of_not_adj_of_degree_pos G hx_pos hadj,
      walkMatrix_apply_of_not_adj_of_degree_pos G hy_pos hadj', mul_zero, mul_zero]

/-- On a connected finite simple graph with `2 ≤ |V|`, `stationaryDist G` is a stationary
distribution for `walkMatrix G`. -/
theorem isStationaryMeasure_stationaryDist_walkMatrix {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : IsStationaryMeasure (walkMatrix G) (stationaryDist G) :=
  (isReversibleMeasure_stationaryDist_walkMatrix hG hcard).isStationaryMeasure
    (isStochasticMatrix_walkMatrix G)

private lemma walkMatrix_pow_pos_of_walk {G : SimpleGraph V} [DecidableEq V] {i j : V}
    (w : G.Walk i j) : 0 < (walkMatrix G ^ w.length) i j := by
  classical
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    rw [Walk.length_cons, Nat.add_comm, pow_add, pow_one, Matrix.mul_apply]
    have hterm : 0 < walkMatrix G u v * (walkMatrix G ^ w'.length) v z := by
      have huv : 0 < walkMatrix G u v := by
        rw [walkMatrix_apply_of_adj G hadj]
        have hdeg : 0 < G.degree u := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hadj⟩
        positivity
      exact mul_pos huv ih
    refine lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun k ↦ walkMatrix G u k * (walkMatrix G ^ w'.length) k z)
      (fun k _ ↦ mul_nonneg ((isStochasticMatrix_walkMatrix G).nonneg u k)
        (((isStochasticMatrix_walkMatrix G).pow w'.length).nonneg k z)) (Finset.mem_univ v))

private lemma exists_closedWalk_length_two {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (x : V) : ∃ w : G.Walk x x, w.length = 2 := by
  classical
  have hdeg : 0 < G.degree x := degree_pos_of_connected hG hcard x
  rw [← card_neighborFinset_eq_degree] at hdeg
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hdeg
  have hxy : G.Adj x y := (mem_neighborFinset G x y).mp hy
  exact ⟨Walk.cons hxy (Walk.cons hxy.symm Walk.nil), rfl⟩

/-- On a connected finite simple graph with `2 ≤ |V|`, `walkMatrix G` is irreducible. -/
theorem isIrreducible_walkMatrix_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : (walkMatrix G).IsIrreducible := by
  classical
  refine (Matrix.isIrreducible_iff_exists_pow_pos
    (isStochasticMatrix_walkMatrix G).nonneg).mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    obtain ⟨w, hw⟩ := exists_closedWalk_length_two hG hcard i
    exact ⟨2, by omega, hw ▸ walkMatrix_pow_pos_of_walk w⟩
  · obtain ⟨w⟩ := hG.preconnected i j
    have hw_pos : 0 < w.length := by
      cases w with
      | nil => exact absurd rfl hij
      | cons _ _ => simp
    exact ⟨w.length, hw_pos, walkMatrix_pow_pos_of_walk w⟩

/-- On a connected non-bipartite finite simple graph with `2 ≤ |V|`, `walkMatrix G` is
aperiodic. -/
theorem isAperiodic_walkMatrix_of_not_isBipartite [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (hnb : ¬ G.IsBipartite) :
    (walkMatrix G).IsAperiodic := by
  obtain ⟨v₀, w₀, hw₀_odd⟩ := exists_odd_closedWalk_of_not_isBipartite hG hnb
  refine (Matrix.isAperiodic_iff (walkMatrix G)).mpr fun x ↦ ?_
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ 0 < (walkMatrix G ^ k) x x}
  have hS_add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := fun a ha b hb ↦
    ⟨le_add_of_le_left ha.1, Matrix.pow_apply_add_pos_of_pos
      (isStochasticMatrix_walkMatrix G).nonneg ha.2 hb.2⟩
  obtain ⟨w₂, hw₂⟩ := exists_closedWalk_length_two hG hcard x
  have h2_mem : 2 ∈ S := ⟨by omega, hw₂ ▸ walkMatrix_pow_pos_of_walk w₂⟩
  obtain ⟨q⟩ := hG.preconnected x v₀
  let w_x : G.Walk x x := q.append (w₀.append q.reverse)
  have hwx_len : w_x.length = 2 * q.length + w₀.length := by
    simp only [w_x, Walk.length_append, Walk.length_reverse]; omega
  have hwx_odd : Odd w_x.length := by
    rw [hwx_len]; exact (even_two_mul q.length).add_odd hw₀_odd
  have hwx_pos : 1 ≤ w_x.length := Nat.succ_le_of_lt (Odd.pos hwx_odd)
  have hwx_mem : w_x.length ∈ S := ⟨hwx_pos, walkMatrix_pow_pos_of_walk w_x⟩
  have hgcd1 : Nat.setGcd S ∣ 1 := (Nat.coprime_two_left.mpr hwx_odd) ▸
    Nat.dvd_gcd (Nat.setGcd_dvd_of_mem h2_mem) (Nat.setGcd_dvd_of_mem hwx_mem)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Nat.eventually_mem_of_setGcd_dvd hS_add)
  exact ⟨N, fun k hk ↦ (hN k hk (dvd_trans hgcd1 (one_dvd k))).2⟩

/-- Ergodic convergence of `walkMatrix G ^ t` to `stationaryDist G` under aperiodicity. -/
theorem tendsto_walkMatrix_pow_of_isAperiodic [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hAp : (walkMatrix G).IsAperiodic) (i j : V) :
    Tendsto (fun t : ℕ ↦ (walkMatrix G ^ t) i j) atTop
      (𝓝 ((G.degree j : ℝ) / (2 * G.edgeFinset.card : ℝ))) := by
  have : Nonempty V := hG.nonempty
  have hIrr : (walkMatrix G).IsIrreducible := isIrreducible_walkMatrix_of_connected hG hcard
  have hUni : (walkMatrix G).IsUnichain := hIrr.isUnichain (isStochasticMatrix_walkMatrix G)
  have hStat : stationaryDist G = hUni.stationary :=
    hUni.eq_stationary (isProbDist_stationaryDist hG hcard)
      (isStationaryMeasure_stationaryDist_walkMatrix hG hcard)
  have hlim := hUni.tendsto_pow_of_isAperiodic hAp i j
  rwa [← hStat, stationaryDist_apply] at hlim

/-- Ergodic convergence of `walkMatrix G ^ t` to `stationaryDist G` for connected non-bipartite
graphs (`cov-time-final.tex:170`). -/
theorem tendsto_walkMatrix_pow_of_not_isBipartite [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hnb : ¬ G.IsBipartite) (i j : V) :
    Tendsto (fun t : ℕ ↦ (walkMatrix G ^ t) i j) atTop
      (𝓝 ((G.degree j : ℝ) / (2 * G.edgeFinset.card : ℝ))) :=
  tendsto_walkMatrix_pow_of_isAperiodic hG hcard
    (isAperiodic_walkMatrix_of_not_isBipartite hG hcard hnb) i j

private lemma walkMatrix_completeGraph_fin_two_pow_even (k : ℕ) :
    (walkMatrix (completeGraph (Fin 2)) ^ (2 * k)) 0 0 = 1 := by
  have hsq : walkMatrix (completeGraph (Fin 2)) ^ 2 = 1 := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [completeGraph]
  rw [pow_mul, hsq, one_pow, Matrix.one_apply_eq]

/-- **Formalization Note 1 counterexample (`cov-time-final.tex:170`)**: on the connected
bipartite graph `K_2 = completeGraph (Fin 2)` (`m = 1`, `d(0)/(2m) = 1/2`), `(M ^ t) 0 0`
oscillates between `1` and `0` and does not converge to `1 / 2`. -/
theorem stationaryLimit_bipartite_counterexample :
    (completeGraph (Fin 2)).Connected ∧ 2 ≤ Fintype.card (Fin 2) ∧
      (completeGraph (Fin 2)).IsBipartite ∧
      stationaryDist (completeGraph (Fin 2)) 0 = (1 / 2 : ℝ) ∧
      ¬ Tendsto (fun t : ℕ ↦ (walkMatrix (completeGraph (Fin 2)) ^ t) 0 0) atTop
        (𝓝 (1 / 2 : ℝ)) := by
  have hconn : (completeGraph (Fin 2)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil⟩
    · exact ⟨Walk.cons huv Walk.nil⟩
  have hbip : (completeGraph (Fin 2)).IsBipartite :=
    ⟨Coloring.mk (fun v : Fin 2 ↦ v) fun {u v} huv ↦ huv⟩
  have hstat : stationaryDist (completeGraph (Fin 2)) 0 = (1 / 2 : ℝ) := by
    rw [stationaryDist_apply]
    have hdeg : (completeGraph (Fin 2)).degree 0 = 1 := by decide
    have hedge : (completeGraph (Fin 2)).edgeFinset.card = 1 := by decide
    rw [hdeg, hedge]; norm_num
  refine ⟨hconn, by simp, hbip, hstat, fun htend ↦ ?_⟩
  have heven : Tendsto (fun k : ℕ ↦ (walkMatrix (completeGraph (Fin 2)) ^ (2 * k)) 0 0)
      atTop (𝓝 (1 / 2 : ℝ)) :=
    htend.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  rw [show (fun k : ℕ ↦ (walkMatrix (completeGraph (Fin 2)) ^ (2 * k)) 0 0) = fun _ ↦ (1 : ℝ)
    from funext walkMatrix_completeGraph_fin_two_pow_even] at heven
  have h12 : (1 : ℝ) = 1 / 2 := tendsto_const_nhds_iff.mp heven
  norm_num at h12

end StationaryDistribution

/-! ### 2. Hitting Time CDF and PMF via Absorbing Matrices -/

section HittingTimeMatrix

private lemma markovChainLaw_kernel_congr {V : Type*} [MeasurableSpace V] (ν : Measure V)
    {κ₁ κ₂ : Kernel V V} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) :
    markovChainLaw ν κ₁ = markovChainLaw ν κ₂ := by
  subst h; congr

variable {V : Type*}

private def avoidSet (S : Finset V) (t : ℕ) (y : V) : Set (ℕ → V) :=
  {ω : ℕ → V | (∀ k ≤ t, ω k ∉ S) ∧ ω t = y}

private lemma measurableSet_avoidSet_piLE [MeasurableSpace V] [MeasurableSingletonClass V]
    (S : Finset V) (t : ℕ) (y : V) :
    MeasurableSet[Filtration.piLE t] (avoidSet S t y) := by
  rw [Filtration.piLE_eq_comap_prefix]
  refine ⟨{v : Fin (t + 1) → V | (∀ k : Fin (t + 1), v k ∉ S) ∧ v (Fin.last t) = y}, ?_, ?_⟩
  · have hS : MeasurableSet (S : Set V)ᶜ := S.measurableSet.compl
    have heq : {v : Fin (t + 1) → V | (∀ k : Fin (t + 1), v k ∉ S) ∧ v (Fin.last t) = y} =
        (⋂ k : Fin (t + 1), (fun v : Fin (t + 1) → V ↦ v k) ⁻¹' (S : Set V)ᶜ) ∩
          ((fun v : Fin (t + 1) → V ↦ v (Fin.last t)) ⁻¹' {y}) := by
      ext v; simp
    rw [heq]
    exact (MeasurableSet.iInter fun k ↦ hS.preimage (measurable_pi_apply k)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply (Fin.last t)))
  · ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, avoidSet]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 ⟨k, Nat.lt_succ_of_le hk⟩, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ h1 k.1 (Nat.lt_succ_iff.mp k.2), h2⟩⟩

private lemma absorbingMatrix_pow_apply_eq_markovChainLaw [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {P : Matrix V V ℝ}
    (hP : IsStochasticMatrix P) (S : Finset V) (i : V) (t : ℕ) {y : V} (hy : y ∉ S) :
    (absorbingMatrix P S ^ t) i y =
      (markovChainLaw (Measure.dirac i)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic) (avoidSet S t y)).toReal := by
  classical
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let μ := markovChainLaw (Measure.dirac i) κ
  have hae0 : ∀ᵐ ω ∂μ, ω 0 = i := markovChainLaw_dirac_ae_apply_zero κ i
  induction t generalizing y with
  | zero =>
    rw [pow_zero]
    by_cases hiy : i = y
    · subst hiy
      have hcongr : avoidSet S 0 i =ᵐ[μ] Set.univ := by
        filter_upwards [hae0] with ω hω
        simp [avoidSet, hω, hy]
      rw [Matrix.one_apply_eq, measure_congr hcongr, measure_univ, ENNReal.toReal_one]
    · have hcongr : avoidSet S 0 y =ᵐ[μ] (∅ : Set (ℕ → V)) := by
        filter_upwards [hae0] with ω hω
        simp [avoidSet, hω, hiy]
      rw [Matrix.one_apply_ne hiy, measure_congr hcongr, measure_empty, ENNReal.toReal_zero]
  | succ t ih =>
    have hsplit : avoidSet S (t + 1) y =
        ⋃ x ∈ Finset.univ.filter (· ∉ S),
          (avoidSet S t x ∩ (fun ω : ℕ → V ↦ ω (t + 1)) ⁻¹' {y}) := by
      ext ω
      simp only [avoidSet, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hk, hωy⟩
        exact ⟨ω t, hk t (Nat.le_succ t), ⟨fun k hkt ↦ hk k (Nat.le_succ_of_le hkt), rfl⟩, hωy⟩
      · rintro ⟨x, hx, ⟨hk, hωx⟩, hωy⟩
        refine ⟨fun k hk_le ↦ ?_, hωy⟩
        rcases Nat.lt_or_eq_of_le hk_le with hlt | rfl
        · exact hk k (Nat.lt_succ_iff.mp hlt)
        · exact hωy ▸ hy
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (· ∉ S)) : Set V)
        (fun x ↦ avoidSet S t x ∩ (fun ω : ℕ → V ↦ ω (t + 1)) ⁻¹' {y}) := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
      exact hne (h1.symm.trans h2)
    have hmeas (x : V) :
        MeasurableSet (avoidSet S t x ∩ (fun ω : ℕ → V ↦ ω (t + 1)) ⁻¹' {y}) :=
      ((Filtration.piLE (X := fun _ : ℕ ↦ V)).le t _
        (measurableSet_avoidSet_piLE S t x)).inter
        ((measurableSet_singleton y).preimage (measurable_pi_apply (t + 1)))
    have hstep (x : V) :
        μ (avoidSet S t x ∩ (fun ω : ℕ → V ↦ ω (t + 1)) ⁻¹' {y}) =
          ENNReal.ofReal (P x y) * μ (avoidSet S t x) := by
      rw [show μ = markovChainLaw (Measure.dirac i) κ from rfl,
        Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac i) κ t
          (measurableSet_avoidSet_piLE S t x) (measurableSet_singleton y)]
      have hint : ∫⁻ ω in avoidSet S t x, κ (ω t) {y} ∂μ =
          ∫⁻ _ in avoidSet S t x, ENNReal.ofReal (P x y) ∂μ := by
        refine setLIntegral_congr_fun ((Filtration.piLE (X := fun _ : ℕ ↦ V)).le t _
          (measurableSet_avoidSet_piLE S t x)) fun ω hω ↦ ?_
        rw [hω.2, Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
          IsStochasticMatrix.coe_toRowStochastic_apply hP]
      rw [hint, setLIntegral_const]
    rw [hsplit, measure_biUnion_finset hdisj (fun x _ ↦ hmeas x),
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ _)]
    simp_rw [hstep, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.nonneg _ y)]
    rw [pow_succ, Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ S)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x ∉ S),
        (absorbingMatrix P S ^ t) i x * absorbingMatrix P S x y = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxS : x ∈ S := not_not.mp (Finset.mem_filter.mp hx).2
      have hxy : x ≠ y := fun h ↦ hy (h ▸ hxS)
      rw [absorbingMatrix_apply_mem_ne P hxS hxy, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxS : x ∉ S := (Finset.mem_filter.mp hx).2
    rw [ih hxS, absorbingMatrix_apply_notMem P hxS, mul_comm]

/-- Exact absorbing-matrix cumulative distribution formula for hitting time
(`cov-time-final.tex:196`, Eq. (2)). -/
theorem hittingCdfMatrix_eq_walkLaw [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Finset V) (i : V) (t : ℕ) :
    hittingCdfMatrix (walkMatrix G) S i t =
      (walkLaw G i (hittingEvent (S : Set V) t)).toReal := by
  let hP := isStochasticMatrix_walkMatrix G
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let μ := markovChainLaw (Measure.dirac i) κ
  have hμ_eq : walkLaw G i = μ := by
    rw [walkLaw_def]
    exact markovChainLaw_kernel_congr _ (rowStochastic_walkMatrix_toKernel_eq G).symm
  have hstoch : IsStochasticMatrix (absorbingMatrix (walkMatrix G) S ^ t) :=
    (isStochasticMatrix_absorbingMatrix hP S).pow t
  have hsum_mat : hittingCdfMatrix (walkMatrix G) S i t =
      1 - ∑ y ∈ Sᶜ, (absorbingMatrix (walkMatrix G) S ^ t) i y := by
    have hrow : ∑ x ∈ S, (absorbingMatrix (walkMatrix G) S ^ t) i x +
        ∑ y ∈ Sᶜ, (absorbingMatrix (walkMatrix G) S ^ t) i y = 1 := by
      rw [Finset.sum_add_sum_compl]; exact hstoch.row_sum i
    rw [hittingCdfMatrix_def]; linarith
  have hcompl : (hittingEvent (S : Set V) t)ᶜ = ⋃ y ∈ Sᶜ, avoidSet S t y := by
    ext ω
    simp only [Set.mem_compl_iff, mem_hittingEvent_iff, not_exists, not_and,
      Set.mem_iUnion, Finset.mem_compl, Finset.mem_coe, avoidSet, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨ω t, h t le_rfl, h, rfl⟩, fun ⟨_, _, hk, _⟩ ↦ hk⟩
  have hdisj : Set.PairwiseDisjoint (↑(Sᶜ) : Set V) (fun y ↦ avoidSet S t y) := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hmeas_ev : MeasurableSet (hittingEvent (S : Set V) t) :=
    measurableSet_hittingEvent (S : Set V) S.measurableSet t
  have hprob_compl : (μ (hittingEvent (S : Set V) t)).toReal =
      1 - (μ (hittingEvent (S : Set V) t)ᶜ).toReal := by
    have hadd := measure_add_measure_compl hmeas_ev (μ := μ)
    rw [measure_univ] at hadd
    have haddR := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at haddR
    linarith
  rw [hμ_eq, hprob_compl, hcompl, measure_biUnion_finset hdisj (fun y _ ↦
      (Filtration.piLE (X := fun _ : ℕ ↦ V)).le t _ (measurableSet_avoidSet_piLE S t y)),
    ENNReal.toReal_sum (fun y _ ↦ measure_ne_top μ _), hsum_mat]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  exact absorbingMatrix_pow_apply_eq_markovChainLaw hP S i t (Finset.mem_compl.mp hy)

/-- Singleton absorbing-matrix cumulative hitting distribution (`cov-time-final.tex:184`). -/
theorem hittingCdfMatrix_singleton_eq_walkLaw [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (i j : V) (t : ℕ) :
    (absorbingMatrix (walkMatrix G) {j} ^ t) i j =
      (walkLaw G i (hittingEvent {j} t)).toReal := by
  simpa using hittingCdfMatrix_eq_walkLaw G {j} i t

/-- Exact absorbing-matrix probability mass function for the hitting time of `S`
(`cov-time-final.tex:202`). -/
theorem hittingPmfMatrix_eq_walkLaw [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Finset V) (i : V) (t : ℕ) :
    hittingPmfMatrix (walkMatrix G) S i t =
      (walkLaw G i {ω : ℕ → V | hittingTime (S : Set V) ω = (t : WithTop ℕ)}).toReal := by
  cases t with
  | zero =>
    rw [hittingPmfMatrix_zero, hittingCdfMatrix_eq_walkLaw]
    congr 2
    ext ω
    simp only [mem_hittingEvent_iff, Nat.le_zero, exists_eq_left, Set.mem_ofPred_eq,
      hittingTime_eq_coe_iff, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true,
      Finset.mem_coe]
  | succ t =>
    rw [hittingPmfMatrix_succ, hittingCdfMatrix_eq_walkLaw, hittingCdfMatrix_eq_walkLaw]
    have hsub : hittingEvent (S : Set V) t ⊆ hittingEvent (S : Set V) (t + 1) := by
      intro ω hω; rw [mem_hittingEvent_iff] at hω ⊢
      obtain ⟨k, hk, hkm⟩ := hω; exact ⟨k, Nat.le_succ_of_le hk, hkm⟩
    have hdiff : hittingEvent (S : Set V) (t + 1) \ hittingEvent (S : Set V) t =
        {ω : ℕ → V | hittingTime (S : Set V) ω = ((t + 1 : ℕ) : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_sdiff, mem_hittingEvent_iff, not_exists, not_and, Set.mem_ofPred_eq,
        hittingTime_eq_coe_iff, Nat.lt_succ_iff]
      constructor
      · rintro ⟨⟨k, hk, hkm⟩, hprev⟩
        have hkt : k = t + 1 := by
          by_contra hne
          exact hprev k (by omega) hkm
        exact ⟨hkt ▸ hkm, hprev⟩
      · rintro ⟨ht1, hprev⟩
        exact ⟨⟨t + 1, le_rfl, ht1⟩, hprev⟩
    have hmeas1 : MeasurableSet (hittingEvent (S : Set V) t) :=
      measurableSet_hittingEvent (S : Set V) S.measurableSet t
    rw [← hdiff, measure_sdiff hsub hmeas1.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]

/-- Singleton absorbing-matrix PMF for `h_{ij}` (`cov-time-final.tex:186`). -/
theorem hittingPmfMatrix_singleton_eq_walkLaw [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (i j : V) (t : ℕ) :
    hittingPmfMatrix (walkMatrix G) {j} i t =
      (walkLaw G i {ω : ℕ → V | hittingTime {j} ω = (t : WithTop ℕ)}).toReal := by
  simpa using hittingPmfMatrix_eq_walkLaw G {j} i t

private lemma absorbingMatrix_reaches_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x z : V} (hz : z ∈ S) (w : G.Walk x z) :
    ∃ y ∈ S, ∃ n : ℕ, 0 < (absorbingMatrix (walkMatrix G) S ^ n) x y := by
  classical
  induction w with
  | nil => exact ⟨_, hz, 0, by simp⟩
  | @cons u v _ hadj w' ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, hu, 0, by simp⟩
    · obtain ⟨y, hy, n, hn⟩ := ih hz
      refine ⟨y, hy, n + 1, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      have huv : 0 < absorbingMatrix (walkMatrix G) S u v := by
        rw [absorbingMatrix_apply_notMem _ hu, walkMatrix_apply_of_adj G hadj]
        have hdeg : 0 < G.degree u := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hadj⟩
        positivity
      have hstoch := isStochasticMatrix_absorbingMatrix (isStochasticMatrix_walkMatrix G) S
      exact lt_of_lt_of_le (mul_pos huv hn) (Finset.single_le_sum
        (f := fun k ↦ absorbingMatrix (walkMatrix G) S u k *
          (absorbingMatrix (walkMatrix G) S ^ n) k y)
        (fun k _ ↦ mul_nonneg (hstoch.nonneg u k) ((hstoch.pow n).nonneg k y))
        (Finset.mem_univ v))

private lemma absorbingMatrix_pow_mem_self {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) {S : Finset V} {y : V} (hy : y ∈ S) (t : ℕ) :
    (absorbingMatrix P S ^ t) y y = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [absorbingMatrix_apply_self P hy, one_mul, ih]
    · intro k _ hky; rw [absorbingMatrix_apply_mem_ne P hy hky.symm, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem

private lemma absorbingMatrix_pow_mem_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) {S : Finset V} {w v : V} (hw : w ∈ S) (hv : v ∉ S) (t : ℕ) :
    (absorbingMatrix P S ^ t) w v = 0 := by
  induction t with
  | zero =>
    have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
    simp [hne]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single w]
    · rw [absorbingMatrix_apply_self P hw, one_mul, ih]
    · intro k _ hkw; rw [absorbingMatrix_apply_mem_ne P hw hkw.symm, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ w) hmem

/-- On a connected finite simple graph, the hitting-time CDF of any nonempty target `S` converges
to `1` as `t → ∞` (`cov-time-final.tex:184`). -/
theorem tendsto_hittingCdfMatrix_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) (i : V) :
    Tendsto (fun t : ℕ ↦ hittingCdfMatrix (walkMatrix G) S i t) atTop (𝓝 1) := by
  classical
  let P := absorbingMatrix (walkMatrix G) S
  have hP_stoch : IsStochasticMatrix P :=
    isStochasticMatrix_absorbingMatrix (isStochasticMatrix_walkMatrix G) S
  let q (t : ℕ) (x : V) : ℝ := ∑ y ∈ Sᶜ, (P ^ t) x y
  have hq_nonneg (t : ℕ) (x : V) : 0 ≤ q t x :=
    Finset.sum_nonneg fun y _ ↦ (hP_stoch.pow t).nonneg x y
  have hq_le_one (t : ℕ) (x : V) : q t x ≤ 1 := by
    calc q t x ≤ ∑ y : V, (P ^ t) x y :=
          Finset.sum_le_univ_sum_of_nonneg fun y ↦ (hP_stoch.pow t).nonneg x y
      _ = 1 := (hP_stoch.pow t).row_sum x
  have hq_add (a b : ℕ) (x : V) : q (a + b) x = ∑ z ∈ Sᶜ, (P ^ a) x z * q b z := by
    simp only [q, pow_add, Matrix.mul_apply]
    rw [Finset.sum_comm, ← Finset.sum_add_sum_compl S]
    have hS0 : ∑ z ∈ S, ∑ y ∈ Sᶜ, (P ^ a) x z * (P ^ b) z y = 0 :=
      Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun y hy ↦ by
        rw [absorbingMatrix_pow_mem_notMem (walkMatrix G) hz (Finset.mem_compl.mp hy) b, mul_zero]
    rw [hS0, zero_add]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.mul_sum]
  have hq_succ_le (t : ℕ) (x : V) : q (t + 1) x ≤ q t x := by
    rw [hq_add t 1 x]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    simpa using mul_le_mul_of_nonneg_left (hq_le_one 1 z) ((hP_stoch.pow t).nonneg x z)
  have hq_anti (x : V) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : q t₂ x ≤ q t₁ x := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => simp
    | succ d ih => exact (hq_succ_le (t₁ + d) x).trans ih
  have hreach : ∀ x : V, ∃ y ∈ S, ∃ n : ℕ, 0 < (P ^ n) x y := by
    intro x
    obtain ⟨s₀, hs₀⟩ := hS
    obtain ⟨w⟩ := hG.preconnected x s₀
    exact absorbingMatrix_reaches_of_walk hs₀ w
  choose y_x hy_x n_x hn_x using hreach
  let k : ℕ := max 1 (Finset.univ.sup n_x)
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hpos_k (x : V) : 0 < (P ^ k) x (y_x x) := by
    have hle : n_x x ≤ k := (Finset.le_sup (Finset.mem_univ x)).trans (le_max_right _ _)
    rw [show k = n_x x + (k - n_x x) by omega, pow_add, Matrix.mul_apply]
    have hterm : 0 < (P ^ n_x x) x (y_x x) * (P ^ (k - n_x x)) (y_x x) (y_x x) := by
      rw [absorbingMatrix_pow_mem_self (walkMatrix G) (hy_x x) (k - n_x x), mul_one]
      exact hn_x x
    refine lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun z _ ↦ mul_nonneg ((hP_stoch.pow (n_x x)).nonneg x z)
        ((hP_stoch.pow (k - n_x x)).nonneg z (y_x x)))
      (Finset.mem_univ (y_x x)))
  have hq_lt_one (x : V) : q k x < 1 := by
    have hrow := (hP_stoch.pow k).row_sum x
    rw [← Finset.sum_add_sum_compl S (fun y ↦ (P ^ k) x y)] at hrow
    have hS_pos : 0 < ∑ y ∈ S, (P ^ k) x y := lt_of_lt_of_le (hpos_k x)
      (Finset.single_le_sum (fun y _ ↦ (hP_stoch.pow k).nonneg x y) (hy_x x))
    change ∑ y ∈ S, (P ^ k) x y + q k x = 1 at hrow
    linarith
  let r : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun x ↦ q k x)
  have hr_nonneg : 0 ≤ r :=
    (hq_nonneg k i).trans (Finset.le_sup' (fun x ↦ q k x) (Finset.mem_univ i))
  have hr_lt : r < 1 :=
    (Finset.sup'_lt_iff ⟨i, Finset.mem_univ i⟩).mpr fun x _ ↦ hq_lt_one x
  have hq_mul (m : ℕ) (x : V) : q (m * k) x ≤ r ^ m := by
    induction m generalizing x with
    | zero => simpa using hq_le_one 0 x
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, hq_add k (m * k) x]
      calc ∑ z ∈ Sᶜ, (P ^ k) x z * q (m * k) z
          ≤ ∑ z ∈ Sᶜ, (P ^ k) x z * r ^ m :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (ih z) ((hP_stoch.pow k).nonneg x z)
        _ = q k x * r ^ m := by rw [← Finset.sum_mul]
        _ ≤ r * r ^ m :=
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun x ↦ q k x) (Finset.mem_univ x))
              (pow_nonneg hr_nonneg m)
        _ = r ^ (m + 1) := (pow_succ' r m).symm
  have hq_le_r (t : ℕ) : q t i ≤ r ^ (t / k) :=
    (hq_anti i (Nat.div_mul_le_self t k)).trans (hq_mul (t / k) i)
  have hdiv_top : Tendsto (fun t : ℕ ↦ t / k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * k, fun t ht ↦ (Nat.le_div_iff_mul_le hk_pos).mpr ht⟩
  have hpow_lim : Tendsto (fun t : ℕ ↦ r ^ (t / k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hr_lt⟩)).comp hdiv_top
  have hq_lim : Tendsto (fun t : ℕ ↦ q t i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
      (fun t ↦ hq_nonneg t i) hq_le_r
  have hcdf_eq (t : ℕ) : hittingCdfMatrix (walkMatrix G) S i t = 1 - q t i := by
    have hrow := (hP_stoch.pow t).row_sum i
    rw [← Finset.sum_add_sum_compl S (fun x ↦ (P ^ t) i x)] at hrow
    rw [hittingCdfMatrix_def]
    change ∑ x ∈ S, (P ^ t) i x = 1 - q t i
    linarith
  simp_rw [hcdf_eq]
  simpa using tendsto_const_nhds.sub hq_lim

end HittingTimeMatrix

/-! ### 3. Commute Time Convolution and 2n × 2n Block Matrix -/

section CommuteTimeMatrix

variable {V : Type*}

private def firstHitAux (j : V) (τ : ℕ) (y : V) : Set (ℕ → V) :=
  {ω : ℕ → V | (∀ k < τ, ω k ≠ j) ∧ ω τ = y}

private lemma measurableSet_firstHitAux_piLE [MeasurableSpace V] [MeasurableSingletonClass V]
    (j : V) (τ : ℕ) (y : V) :
    MeasurableSet[Filtration.piLE τ] (firstHitAux j τ y) := by
  rw [Filtration.piLE_eq_comap_prefix]
  refine ⟨{v : Fin (τ + 1) → V | (∀ k : Fin (τ + 1), k.1 < τ → v k ≠ j) ∧ v (Fin.last τ) = y},
      ?_, ?_⟩
  · have hne : MeasurableSet ({j} : Set V)ᶜ := (measurableSet_singleton j).compl
    have heq : {v : Fin (τ + 1) → V |
          (∀ k : Fin (τ + 1), k.1 < τ → v k ≠ j) ∧ v (Fin.last τ) = y} =
        (⋂ k ∈ Finset.univ.filter (fun k : Fin (τ + 1) ↦ k.1 < τ),
          (fun v : Fin (τ + 1) → V ↦ v k) ⁻¹' ({j} : Set V)ᶜ) ∩
          ((fun v : Fin (τ + 1) → V ↦ v (Fin.last τ)) ⁻¹' {y}) := by
      ext v; simp
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun k _ ↦
      hne.preimage (measurable_pi_apply k)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply (Fin.last τ)))
  · ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, firstHitAux]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 ⟨k, Nat.lt_succ_of_lt hk⟩ hk, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 k.1 hk, h2⟩⟩

private lemma zeroRowMatrix_pow_apply_eq_markovChainLaw [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {P : Matrix V V ℝ}
    (hP : IsStochasticMatrix P) (j i y : V) (τ : ℕ) :
    (zeroRowMatrix P j ^ τ) i y =
      (markovChainLaw (Measure.dirac i)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic) (firstHitAux j τ y)).toReal := by
  classical
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let μ := markovChainLaw (Measure.dirac i) κ
  have hae0 : ∀ᵐ ω ∂μ, ω 0 = i := markovChainLaw_dirac_ae_apply_zero κ i
  induction τ generalizing y with
  | zero =>
    rw [pow_zero]
    by_cases hiy : i = y
    · subst hiy
      have hcongr : firstHitAux j 0 i =ᵐ[μ] Set.univ := by
        filter_upwards [hae0] with ω hω
        simp [firstHitAux, hω]
      rw [Matrix.one_apply_eq, measure_congr hcongr, measure_univ, ENNReal.toReal_one]
    · have hcongr : firstHitAux j 0 y =ᵐ[μ] (∅ : Set (ℕ → V)) := by
        filter_upwards [hae0] with ω hω
        simp [firstHitAux, hω, hiy]
      rw [Matrix.one_apply_ne hiy, measure_congr hcongr, measure_empty, ENNReal.toReal_zero]
  | succ τ ih =>
    have hsplit : firstHitAux j (τ + 1) y =
        ⋃ x ∈ Finset.univ.erase j,
          (firstHitAux j τ x ∩ (fun ω : ℕ → V ↦ ω (τ + 1)) ⁻¹' {y}) := by
      ext ω
      simp only [firstHitAux, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_erase,
        Finset.mem_univ, and_true, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hk, hωy⟩
        exact ⟨ω τ, hk τ (Nat.lt_succ_self τ),
          ⟨fun k hkτ ↦ hk k (Nat.lt_succ_of_lt hkτ), rfl⟩, hωy⟩
      · rintro ⟨x, hx, ⟨hk, hωx⟩, hωy⟩
        refine ⟨fun k hk_lt ↦ ?_, hωy⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | rfl
        · exact hk k hlt
        · exact hωx ▸ hx
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase j) : Set V)
        (fun x ↦ firstHitAux j τ x ∩ (fun ω : ℕ → V ↦ ω (τ + 1)) ⁻¹' {y}) := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
      exact hne (h1.symm.trans h2)
    have hmeas (x : V) :
        MeasurableSet (firstHitAux j τ x ∩ (fun ω : ℕ → V ↦ ω (τ + 1)) ⁻¹' {y}) :=
      ((Filtration.piLE (X := fun _ : ℕ ↦ V)).le τ _
        (measurableSet_firstHitAux_piLE j τ x)).inter
        ((measurableSet_singleton y).preimage (measurable_pi_apply (τ + 1)))
    have hstep (x : V) :
        μ (firstHitAux j τ x ∩ (fun ω : ℕ → V ↦ ω (τ + 1)) ⁻¹' {y}) =
          ENNReal.ofReal (P x y) * μ (firstHitAux j τ x) := by
      rw [show μ = markovChainLaw (Measure.dirac i) κ from rfl,
        Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac i) κ τ
          (measurableSet_firstHitAux_piLE j τ x) (measurableSet_singleton y)]
      have hint : ∫⁻ ω in firstHitAux j τ x, κ (ω τ) {y} ∂μ =
          ∫⁻ _ in firstHitAux j τ x, ENNReal.ofReal (P x y) ∂μ := by
        refine setLIntegral_congr_fun ((Filtration.piLE (X := fun _ : ℕ ↦ V)).le τ _
          (measurableSet_firstHitAux_piLE j τ x)) fun ω hω ↦ ?_
        rw [hω.2, Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
          IsStochasticMatrix.coe_toRowStochastic_apply hP]
      rw [hint, setLIntegral_const]
    rw [hsplit, measure_biUnion_finset hdisj (fun x _ ↦ hmeas x),
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ _)]
    simp_rw [hstep, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.nonneg _ y)]
    rw [pow_succ, Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      zeroRowMatrix_apply_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
    rw [ih x, zeroRowMatrix_apply_ne P hxj, mul_comm]

/-- Entry `(i, j)` of `zeroRowMatrix (walkMatrix G) j ^ τ` equals the probability that the first
hit of `j` starting from `i` occurs at step `τ`. -/
theorem zeroRowMatrix_pow_eq_walkLaw [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (i j : V) (τ : ℕ) :
    (zeroRowMatrix (walkMatrix G) j ^ τ) i j =
      (walkLaw G i {ω : ℕ → V | hittingTime {j} ω = (τ : WithTop ℕ)}).toReal := by
  have hP := isStochasticMatrix_walkMatrix G
  rw [zeroRowMatrix_pow_apply_eq_markovChainLaw hP j i j τ, walkLaw_def,
    markovChainLaw_kernel_congr _ (rowStochastic_walkMatrix_toKernel_eq G).symm]
  congr 2
  ext ω
  simp only [firstHitAux, Set.mem_ofPred_eq, hittingTime_eq_coe_iff]
  tauto

/-- Equality `(zeroRowMatrix (walkMatrix G) j ^ τ) i j = hittingPmfMatrix (walkMatrix G) {j} i τ`.
-/
theorem zeroRowMatrix_pow_eq_hittingPmfMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i j : V) (τ : ℕ) :
    (zeroRowMatrix (walkMatrix G) j ^ τ) i j =
      hittingPmfMatrix (walkMatrix G) {j} i τ := by
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  rw [zeroRowMatrix_pow_eq_walkLaw, hittingPmfMatrix_singleton_eq_walkLaw]

private lemma hittingAfter_eq_coe_iff_shift {V : Type*} (i : V) {τ t : ℕ} (hτ : τ ≤ t)
    (ω : ℕ → V) :
    MeasureTheory.hittingAfter (fun k w ↦ w k) {i} τ ω = (t : WithTop ℕ) ↔
      hittingTime {i} ((shift V)^[τ] ω) = ((t - τ : ℕ) : WithTop ℕ) := by
  have hle_iff (m : ℕ) :
      MeasureTheory.hittingAfter (fun k w ↦ w k) {i} τ ω ≤ ((τ + m : ℕ) : WithTop ℕ) ↔
        hittingTime {i} ((shift V)^[τ] ω) ≤ (m : WithTop ℕ) := by
    rw [hittingAfter_coord_le_iff, hittingTime_le_coe_iff]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, hki⟩
      refine ⟨k - τ, by omega, ?_⟩
      simpa [shift_iterate_apply, Nat.sub_add_cancel hk1] using hki
    · rintro ⟨r, hr, hri⟩
      refine ⟨r + τ, ⟨by omega, by omega⟩, ?_⟩
      simpa [shift_iterate_apply] using hri
  have hτ_le := MeasureTheory.le_hittingAfter (u := fun k (w : ℕ → V) ↦ w k) (s := {i}) (n := τ) ω
  constructor
  · intro h
    rw [hittingTime_eq_coe_iff]
    have hle : MeasureTheory.hittingAfter (fun k w ↦ w k) {i} τ ω ≤
        ((τ + (t - τ) : ℕ) : WithTop ℕ) := by
      rw [Nat.add_sub_cancel' hτ]; exact h.le
    have hmem : ∃ r ≤ t - τ, ((shift V)^[τ] ω) r = i :=
      hittingTime_le_coe_iff.mp ((hle_iff (t - τ)).mp hle)
    have hlt_false : ∀ r < t - τ, ((shift V)^[τ] ω) r ≠ i := by
      intro r hr hri
      have hrle : hittingTime {i} ((shift V)^[τ] ω) ≤ (r : WithTop ℕ) :=
        hittingTime_le_coe_iff.mpr ⟨r, le_rfl, hri⟩
      have hle' := (hle_iff r).mpr hrle
      rw [h] at hle'
      have hle'' : t ≤ τ + r := WithTop.coe_le_coe.mp hle'
      omega
    obtain ⟨r, hr_le, hri⟩ := hmem
    have hrt : r = t - τ := by
      by_contra hne
      exact hlt_false r (lt_of_le_of_ne hr_le hne) hri
    exact ⟨hrt ▸ hri, hlt_false⟩
  · intro h
    rw [hittingTime_eq_coe_iff] at h
    have hle : MeasureTheory.hittingAfter (fun k w ↦ w k) {i} τ ω ≤ (t : WithTop ℕ) := by
      rw [← Nat.add_sub_cancel' hτ]
      exact (hle_iff (t - τ)).mpr (hittingTime_le_coe_iff.mpr ⟨t - τ, le_rfl, h.1⟩)
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    cases hval : MeasureTheory.hittingAfter (fun k w ↦ w k) {i} τ ω with
    | top => rw [hval] at hle; simp at hle
    | coe s =>
      rw [hval] at hτ_le hlt
      have hτs : τ ≤ s := WithTop.coe_le_coe.mp hτ_le
      have hst : s < t := WithTop.coe_lt_coe.mp hlt
      have hs_le : MeasureTheory.hittingAfter (fun k w ↦ w k) {i} τ ω ≤
          ((τ + (s - τ) : ℕ) : WithTop ℕ) := by
        rw [Nat.add_sub_cancel' hτs, hval]
        exact le_rfl
      obtain ⟨r, hr_le, hri⟩ := hittingTime_le_coe_iff.mp ((hle_iff (s - τ)).mp hs_le)
      exact h.2 r (by omega) hri

/-- Convolution formula for the commute-time PMF (`cov-time-final.tex:213`):
`P(\kappa_{ij} = t) = \sum_{\tau = 0}^t p_{h_{ij}}(\tau) p_{h_{ji}}(t - \tau)`. -/
theorem walkLaw_commuteTime_eq_convolution [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (i j : V) (t : ℕ) :
    (walkLaw G i {ω : ℕ → V | commuteTime i j ω = (t : WithTop ℕ)}).toReal =
      ∑ τ ∈ Finset.range (t + 1),
        hittingPmfMatrix (walkMatrix G) {j} i τ *
          hittingPmfMatrix (walkMatrix G) {i} j (t - τ) := by
  have hsplit : {ω : ℕ → V | commuteTime i j ω = (t : WithTop ℕ)} =
      ⋃ τ ∈ Finset.range (t + 1),
        (firstHitAux j τ j ∩
          ((shift V)^[τ] ⁻¹' {ω' : ℕ → V | hittingTime {i} ω' = ((t - τ : ℕ) : WithTop ℕ)})) := by
    ext ω
    simp only [Set.mem_ofPred_eq, commuteTime_eq_coe_iff, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, Set.mem_inter_iff, firstHitAux, Set.mem_preimage]
    constructor
    · rintro ⟨τ, hτ, hhit, hafter⟩
      refine ⟨τ, hτ, ?_, (hittingAfter_eq_coe_iff_shift i hτ ω).mp hafter⟩
      obtain ⟨h1, h2⟩ := hittingTime_eq_coe_iff.mp hhit
      exact ⟨h2, h1⟩
    · rintro ⟨τ, hτ, ⟨h2, h1⟩, hshift⟩
      exact ⟨τ, hτ, hittingTime_eq_coe_iff.mpr ⟨h1, h2⟩,
        (hittingAfter_eq_coe_iff_shift i hτ ω).mpr hshift⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (t + 1)) : Set ℕ)
      (fun τ ↦ firstHitAux j τ j ∩
        ((shift V)^[τ] ⁻¹' {ω' : ℕ → V | hittingTime {i} ω' = ((t - τ : ℕ) : WithTop ℕ)})) := by
    intro τ₁ _ τ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    have e1 : hittingTime {j} ω = (τ₁ : WithTop ℕ) := hittingTime_eq_coe_iff.mpr ⟨h1.2, h1.1⟩
    have e2 : hittingTime {j} ω = (τ₂ : WithTop ℕ) := hittingTime_eq_coe_iff.mpr ⟨h2.2, h2.1⟩
    exact hne (WithTop.coe_injective (e1.symm.trans e2))
  let B (τ : ℕ) : Set (ℕ → V) := {ω' : ℕ → V | hittingTime {i} ω' = ((t - τ : ℕ) : WithTop ℕ)}
  have hB_meas (τ : ℕ) : MeasurableSet (B τ) := by
    have heq : B τ = {ω' : ℕ → V | ω' (t - τ) = i} ∩
        ⋂ k ∈ Finset.range (t - τ), {ω' : ℕ → V | ω' k ≠ i} := by
      ext ω'; simp [B, hittingTime_eq_coe_iff]
    rw [heq]
    exact ((measurableSet_singleton i).preimage (measurable_pi_apply (t - τ))).inter
      (Finset.measurableSet_biInter _ fun k _ ↦
        (measurableSet_singleton i).compl.preimage (measurable_pi_apply k))
  have hmeas_term (τ : ℕ) :
      MeasurableSet (firstHitAux j τ j ∩ ((shift V)^[τ] ⁻¹' B τ)) :=
    ((Filtration.piLE (X := fun _ : ℕ ↦ V)).le τ _
      (measurableSet_firstHitAux_piLE j τ j)).inter
        ((hB_meas τ).preimage (measurable_shift_iterate τ))
  have hterm (τ : ℕ) (_hτ : τ ∈ Finset.range (t + 1)) :
      (walkLaw G i (firstHitAux j τ j ∩ ((shift V)^[τ] ⁻¹' B τ))).toReal =
        hittingPmfMatrix (walkMatrix G) {j} i τ *
          hittingPmfMatrix (walkMatrix G) {i} j (t - τ) := by
    let H := firstHitAux j τ j
    have hH_piLE : MeasurableSet[Filtration.piLE τ] H := measurableSet_firstHitAux_piLE j τ j
    rw [Filtration.piLE_eq_comap_prefix] at hH_piLE
    obtain ⟨A, hA, hHA⟩ := hH_piLE
    have hrestrict :
        walkLaw G i (H ∩ ((shift V)^[τ] ⁻¹' B τ)) =
          ((walkLaw G i).restrict H) ((shift V)^[τ] ⁻¹' B τ) := by
      rw [Measure.restrict_apply ((hB_meas τ).preimage (measurable_shift_iterate τ)),
        Set.inter_comm]
    rw [hrestrict, ← Measure.map_apply (measurable_shift_iterate τ) (hB_meas τ),
      walkLaw_def, ← hHA,
      Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac i) G.randomWalkKernel τ hA,
      hHA]
    have hmap_eval :
        ((markovChainLaw (Measure.dirac i) G.randomWalkKernel).restrict H).map (fun x ↦ x τ) =
          (markovChainLaw (Measure.dirac i) G.randomWalkKernel H) • Measure.dirac j := by
      refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
      rw [Measure.map_apply (measurable_pi_apply τ) (measurableSet_singleton y),
        Measure.restrict_apply ((measurableSet_singleton y).preimage (measurable_pi_apply τ)),
        smul_apply, Measure.dirac_apply' _ (measurableSet_singleton y), smul_eq_mul]
      by_cases hyj : y = j
      · subst hyj
        have hsub : H ⊆ (fun x : ℕ → V ↦ x τ) ⁻¹' {y} := fun ω hω ↦ hω.2
        rw [Set.inter_eq_right.mpr hsub, Set.indicator_of_mem (Set.mem_singleton y),
          Pi.one_apply, mul_one]
      · have hdisj' : (fun x : ℕ → V ↦ x τ) ⁻¹' {y} ∩ H = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hωy hωH
          exact hyj (hωy.symm.trans hωH.2)
        rw [hdisj', measure_empty,
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hyj)), mul_zero]
    rw [hmap_eval, Measure.markovChainLaw_eq_comp,
      Measure.bind_smul _ _ (Kernel.measurable _).aemeasurable,
      ← Measure.markovChainLaw_eq_comp, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ← walkLaw_def, ← walkLaw_def]
    have hH_eq : H = {ω : ℕ → V | hittingTime {j} ω = (τ : WithTop ℕ)} := by
      ext ω
      simp only [H, firstHitAux, Set.mem_ofPred_eq, hittingTime_eq_coe_iff]
      tauto
    rw [hH_eq, ← hittingPmfMatrix_singleton_eq_walkLaw G i j τ,
      ← hittingPmfMatrix_singleton_eq_walkLaw G j i (t - τ)]
  rw [hsplit, measure_biUnion_finset hdisj (fun τ _ ↦ hmeas_term τ),
    ENNReal.toReal_sum (fun τ _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl hterm

/-- Off-diagonal convolution formula indexed by `\tau \in \{1, \dots, t\}` when `i ≠ j` and
`1 ≤ t` (`cov-time-final.tex:213`). -/
theorem walkLaw_commuteTime_eq_convolution_Icc [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) {i j : V} (hij : i ≠ j) {t : ℕ}
    (ht : 1 ≤ t) :
    (walkLaw G i {ω : ℕ → V | commuteTime i j ω = (t : WithTop ℕ)}).toReal =
      ∑ τ ∈ Finset.Icc 1 t,
        hittingPmfMatrix (walkMatrix G) {j} i τ *
          hittingPmfMatrix (walkMatrix G) {i} j (t - τ) := by
  rw [walkLaw_commuteTime_eq_convolution]
  have hrange : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
    ext τ
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : hittingPmfMatrix (walkMatrix G) {j} i 0 = 0 := by
    rw [hittingPmfMatrix_zero, hittingCdfMatrix_singleton, pow_zero, Matrix.one_apply_ne hij]
  rw [h0, zero_mul, zero_add]

/-- **Formalization Note 2 (`cov-time-final.tex:228`)**: the `(inl i, inr i)` entry of `C ^ t`
equals `P(\kappa_{ij} \le t - 1)` for `1 \le t` (and `0` for `t = 0`), i.e.
`P(\kappa_{ij} + 1 \le t)`. -/
theorem commuteBlockMatrix_pow_inl_inr_eq_walkLaw [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (i j : V) (t : ℕ) :
    (commuteBlockMatrix (walkMatrix G) i j ^ t) (Sum.inl i) (Sum.inr i) =
      if t = 0 then 0
      else (walkLaw G i {ω : ℕ → V | commuteTime i j ω ≤ ((t - 1 : ℕ) : WithTop ℕ)}).toReal := by
  cases t with
  | zero =>
    simp
  | succ s =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero s)), Nat.add_sub_cancel,
      commuteBlockMatrix_pow_inl_inr]
    have hterm (τ : ℕ) (hτ : τ ∈ Finset.range (s + 1)) :
        (zeroRowMatrix (walkMatrix G) j ^ τ) i j *
            (absorbingMatrix (walkMatrix G) {i} ^ (s + 1 - 1 - τ)) j i =
          ∑ k ∈ Finset.range (s - τ + 1),
            hittingPmfMatrix (walkMatrix G) {j} i τ *
              hittingPmfMatrix (walkMatrix G) {i} j k := by
      have hsub : s + 1 - 1 - τ = s - τ := by omega
      rw [hsub, zeroRowMatrix_pow_eq_hittingPmfMatrix, ← hittingCdfMatrix_singleton]
      have hcdf : hittingCdfMatrix (walkMatrix G) {i} j (s - τ) =
          ∑ k ∈ Finset.range (s - τ + 1), hittingPmfMatrix (walkMatrix G) {i} j k := by
        clear hτ hsub
        induction (s - τ) with
        | zero => simp [hittingPmfMatrix_zero]
        | succ m ih => rw [Finset.sum_range_succ, ← ih, hittingPmfMatrix_succ]; ring
      rw [hcdf, Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm]
    have hsigma :
        ∑ τ ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (s - τ + 1),
            hittingPmfMatrix (walkMatrix G) {j} i τ * hittingPmfMatrix (walkMatrix G) {i} j k =
          ∑ m ∈ Finset.range (s + 1), ∑ τ ∈ Finset.range (m + 1),
            hittingPmfMatrix (walkMatrix G) {j} i τ *
              hittingPmfMatrix (walkMatrix G) {i} j (m - τ) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨τ, k⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · rintro ⟨τ₁, k₁⟩ _ ⟨τ₂, k₂⟩ _ h
        have h1 : τ₁ = τ₂ := by simpa using congrArg Sigma.snd h
        have h2 : τ₁ + k₁ = τ₂ + k₂ := by simpa using congrArg Sigma.fst h
        exact Sigma.ext h1 (heq_of_eq (by dsimp; omega))
      · rintro ⟨m, τ⟩ hm
        simp only [Finset.mem_sigma, Finset.mem_range] at hm
        refine ⟨⟨τ, m - τ⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · exact Sigma.ext (by dsimp; omega) HEq.rfl
      · rintro ⟨τ, k⟩ _; dsimp; rw [Nat.add_sub_cancel_left]
    rw [hsigma]
    have hconv :
        ∑ m ∈ Finset.range (s + 1), ∑ τ ∈ Finset.range (m + 1),
            hittingPmfMatrix (walkMatrix G) {j} i τ *
              hittingPmfMatrix (walkMatrix G) {i} j (m - τ) =
          ∑ m ∈ Finset.range (s + 1),
            (walkLaw G i {ω : ℕ → V | commuteTime i j ω = (m : WithTop ℕ)}).toReal :=
      Finset.sum_congr rfl fun m _ ↦ (walkLaw_commuteTime_eq_convolution G i j m).symm
    rw [hconv]
    have hunion : {ω : ℕ → V | commuteTime i j ω ≤ (s : WithTop ℕ)} =
        ⋃ m ∈ Finset.range (s + 1), {ω : ℕ → V | commuteTime i j ω = (m : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · intro hle
        cases hval : commuteTime i j ω with
        | top => rw [hval] at hle; simp at hle
        | coe m => exact ⟨m, WithTop.coe_le_coe.mp (hval ▸ hle), rfl⟩
      · rintro ⟨m, hm, heq⟩; exact heq ▸ WithTop.coe_le_coe.mpr hm
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (s + 1)) : Set ℕ)
        (fun m ↦ {ω : ℕ → V | commuteTime i j ω = (m : WithTop ℕ)}) := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω h1 h2
      exact hne (WithTop.coe_injective (Eq.trans (by exact h1.symm) h2))
    rw [hunion, measure_biUnion_finset hdisj (fun m _ ↦ measurableSet_commuteTime_eq i j m),
      ENNReal.toReal_sum (fun m _ ↦ measure_ne_top _ _)]

/-- Equivalent shifted form of `commuteBlockMatrix_pow_inl_inr_eq_walkLaw` for `t : ℕ`:
`(C ^ t) (inl i) (inr i) = P(\kappa_{ij} + 1 \le t)`. -/
theorem commuteBlockMatrix_pow_inl_inr_eq_walkLaw_add_one [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) (i j : V) (t : ℕ) :
    (commuteBlockMatrix (walkMatrix G) i j ^ t) (Sum.inl i) (Sum.inr i) =
      (walkLaw G i {ω : ℕ → V | commuteTime i j ω + 1 ≤ (t : WithTop ℕ)}).toReal := by
  rw [commuteBlockMatrix_pow_inl_inr_eq_walkLaw]
  cases t with
  | zero =>
    have hempty : {ω : ℕ → V | commuteTime i j ω + 1 ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      cases commuteTime i j ω <;> simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hempty, measure_empty, ENNReal.toReal_zero]
  | succ s =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero s)), Nat.add_sub_cancel]
    congr 2; ext ω; simp only [Set.mem_ofPred_eq]
    cases commuteTime i j ω <;> simp

/-- On a connected finite simple graph,
`(commuteBlockMatrix (walkMatrix G) i j ^ t) (inl i) (inr i)` converges to `1` as `t → ∞`. -/
theorem tendsto_commuteBlockMatrix_pow_inl_inr_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (i j : V) :
    Tendsto (fun t : ℕ ↦ (commuteBlockMatrix (walkMatrix G) i j ^ t) (Sum.inl i) (Sum.inr i))
      atTop (𝓝 1) := by
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  have hle_one (t : ℕ) :
      (commuteBlockMatrix (walkMatrix G) i j ^ t) (Sum.inl i) (Sum.inr i) ≤ 1 := by
    rw [commuteBlockMatrix_pow_inl_inr_eq_walkLaw_add_one]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one)
  have hnonneg (t : ℕ) :
      0 ≤ (commuteBlockMatrix (walkMatrix G) i j ^ t) (Sum.inl i) (Sum.inr i) := by
    rw [commuteBlockMatrix_pow_inl_inr_eq_walkLaw_add_one]; exact ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min ε 1 / 2 with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by linarith [min_le_right ε 1]
  have hlim1 := Metric.tendsto_atTop.mp
    (tendsto_hittingCdfMatrix_one hG (Finset.singleton_nonempty j) i) δ hδ_pos
  have hlim2 := Metric.tendsto_atTop.mp
    (tendsto_hittingCdfMatrix_one hG (Finset.singleton_nonempty i) j) δ hδ_pos
  obtain ⟨T₁, hT₁⟩ := hlim1
  obtain ⟨T₂, hT₂⟩ := hlim2
  refine ⟨T₁ + T₂ + 1, fun t ht ↦ ?_⟩
  have ht0 : t ≠ 0 := by omega
  set s := t - 1
  have hs : T₁ + T₂ ≤ s := by omega
  have hF1 : 1 - δ ≤ hittingCdfMatrix (walkMatrix G) {j} i T₁ := by
    have := (Real.dist_eq _ _ ▸ hT₁ T₁ le_rfl)
    linarith [(abs_sub_lt_iff.mp this).2]
  have hF2 (k : ℕ) (hk : T₂ ≤ k) : 1 - δ ≤ hittingCdfMatrix (walkMatrix G) {i} j k := by
    have := (Real.dist_eq _ _ ▸ hT₂ k hk)
    linarith [(abs_sub_lt_iff.mp this).2]
  have hsum_F1 :
      hittingCdfMatrix (walkMatrix G) {j} i T₁ =
        ∑ τ ∈ Finset.range (T₁ + 1), (zeroRowMatrix (walkMatrix G) j ^ τ) i j := by
    rw [hittingCdfMatrix_eq_walkLaw, Finset.coe_singleton]
    have hunion : hittingEvent ({j} : Set V) T₁ =
        ⋃ τ ∈ Finset.range (T₁ + 1), {ω : ℕ → V | hittingTime {j} ω = (τ : WithTop ℕ)} := by
      ext ω
      simp only [mem_hittingEvent_iff, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨k, hk, hkj⟩
        cases hval : hittingTime {j} ω with
        | top =>
          exfalso
          have hle := hittingTime_le_coe_iff.mpr ⟨k, hk, hkj⟩
          rw [hval] at hle; simp at hle
        | coe τ =>
          have hτ_le : τ ≤ k := by
            have := hittingTime_le_coe_iff.mpr ⟨k, le_rfl, hkj⟩
            rw [hval] at this
            exact WithTop.coe_le_coe.mp this
          exact ⟨τ, hτ_le.trans hk, hval⟩
      · rintro ⟨τ, hτ, heq⟩
        exact hittingTime_le_coe_iff.mp (heq ▸ WithTop.coe_le_coe.mpr hτ)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (T₁ + 1)) : Set ℕ)
        (fun τ ↦ {ω : ℕ → V | hittingTime {j} ω = (τ : WithTop ℕ)}) := by
      intro τ₁ _ τ₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω h1 h2
      exact hne (WithTop.coe_injective (Eq.trans (by exact h1.symm) h2))
    have hmeas (τ : ℕ) : MeasurableSet {ω : ℕ → V | hittingTime {j} ω = (τ : WithTop ℕ)} := by
      have heq : {ω : ℕ → V | hittingTime {j} ω = (τ : WithTop ℕ)} =
          {ω : ℕ → V | ω τ = j} ∩ ⋂ k ∈ Finset.range τ, {ω : ℕ → V | ω k ≠ j} := by
        ext ω; simp [hittingTime_eq_coe_iff]
      rw [heq]
      exact ((measurableSet_singleton j).preimage (measurable_pi_apply τ)).inter
        (Finset.measurableSet_biInter _ fun k _ ↦
          (measurableSet_singleton j).compl.preimage (measurable_pi_apply k))
    rw [hunion, measure_biUnion_finset hdisj (fun τ _ ↦ hmeas τ),
      ENNReal.toReal_sum (fun τ _ ↦ measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun τ _ ↦ (zeroRowMatrix_pow_eq_walkLaw G i j τ).symm
  have hterm_nn (τ : ℕ) : 0 ≤ (zeroRowMatrix (walkMatrix G) j ^ τ) i j := by
    rw [zeroRowMatrix_pow_eq_walkLaw]; exact ENNReal.toReal_nonneg
  have hterm2_nn (k : ℕ) : 0 ≤ (absorbingMatrix (walkMatrix G) {i} ^ k) j i := by
    rw [← hittingCdfMatrix_singleton, hittingCdfMatrix_eq_walkLaw]; exact ENNReal.toReal_nonneg
  have hpow_ge : (1 - δ) * (1 - δ) ≤
      (commuteBlockMatrix (walkMatrix G) i j ^ t) (Sum.inl i) (Sum.inr i) := by
    rw [commuteBlockMatrix_pow_inl_inr]
    have hsub_rng : Finset.range (T₁ + 1) ⊆ Finset.range t := Finset.range_mono (by omega)
    calc (1 - δ) * (1 - δ)
        ≤ hittingCdfMatrix (walkMatrix G) {j} i T₁ * (1 - δ) :=
          mul_le_mul_of_nonneg_right hF1 (by linarith)
      _ = ∑ τ ∈ Finset.range (T₁ + 1), (zeroRowMatrix (walkMatrix G) j ^ τ) i j * (1 - δ) := by
          rw [hsum_F1, Finset.sum_mul]
      _ ≤ ∑ τ ∈ Finset.range (T₁ + 1),
            (zeroRowMatrix (walkMatrix G) j ^ τ) i j *
              (absorbingMatrix (walkMatrix G) {i} ^ (t - 1 - τ)) j i := by
          refine Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ (hterm_nn τ)
          have hτ_le : τ ≤ T₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
          rw [← hittingCdfMatrix_singleton]
          exact hF2 (t - 1 - τ) (by omega)
      _ ≤ ∑ τ ∈ Finset.range t,
            (zeroRowMatrix (walkMatrix G) j ^ τ) i j *
              (absorbingMatrix (walkMatrix G) {i} ^ (t - 1 - τ)) j i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun τ _ _ ↦
            mul_nonneg (hterm_nn τ) (hterm2_nn (t - 1 - τ))
  have h1mε : 1 - ε < (commuteBlockMatrix (walkMatrix G) i j ^ t) (Sum.inl i) (Sum.inr i) := by
    have hsq : 1 - 2 * δ < (1 - δ) * (1 - δ) := by nlinarith [mul_pos hδ_pos hδ_pos]
    have h2δ : 2 * δ ≤ ε := by linarith [min_le_left ε 1]
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_one t)), neg_sub]
  linarith

/-- **Formalization Note 2 counterexample (`cov-time-final.tex:228`)**: on
`K_2 = completeGraph (Fin 2)` with `i = 0`, `j = 1`, `t = 1`, `(C ^ 1) (inl 0) (inr 0) = 0`,
whereas `P(\kappa_{01} - 1 \le 1) = P(\kappa_{01} \le 2) = 1`. -/
theorem commuteBlockMatrix_cdf_sub_one_counterexample :
    (completeGraph (Fin 2)).Connected ∧ 2 ≤ Fintype.card (Fin 2) ∧
      (commuteBlockMatrix (walkMatrix (completeGraph (Fin 2))) 0 1 ^ 1)
          (Sum.inl 0) (Sum.inr 0) = 0 ∧
      (walkLaw (completeGraph (Fin 2)) 0
          {ω : ℕ → Fin 2 | commuteTime 0 1 ω ≤ ((1 + 1 : ℕ) : WithTop ℕ)}).toReal = 1 ∧
      (commuteBlockMatrix (walkMatrix (completeGraph (Fin 2))) 0 1 ^ 1)
          (Sum.inl 0) (Sum.inr 0) ≠
        (walkLaw (completeGraph (Fin 2)) 0
          {ω : ℕ → Fin 2 | commuteTime 0 1 ω ≤ ((1 + 1 : ℕ) : WithTop ℕ)}).toReal := by
  have hconn : (completeGraph (Fin 2)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil⟩
    · exact ⟨Walk.cons huv Walk.nil⟩
  have h1 : (commuteBlockMatrix (walkMatrix (completeGraph (Fin 2))) 0 1 ^ 1)
      (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [commuteBlockMatrix_pow_inl_inr, Finset.sum_range_one, pow_zero, Matrix.one_apply_ne]
    · simp
    · decide
  have h3 : (walkLaw (completeGraph (Fin 2)) 0
      {ω : ℕ → Fin 2 | commuteTime 0 1 ω ≤ ((1 + 1 : ℕ) : WithTop ℕ)}).toReal = 1 := by
    have heq := commuteBlockMatrix_pow_inl_inr_eq_walkLaw (completeGraph (Fin 2)) 0 1 3
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub] at heq
    rw [show (1 + 1 : ℕ) = 2 by rfl, ← heq, commuteBlockMatrix_pow_inl_inr,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hz0 : (zeroRowMatrix (walkMatrix (completeGraph (Fin 2))) 1 ^ 0) 0 1 = 0 := by simp
    have hz1 : (zeroRowMatrix (walkMatrix (completeGraph (Fin 2))) 1 ^ 1) 0 1 = 1 := by simp
    have hz2 : (zeroRowMatrix (walkMatrix (completeGraph (Fin 2))) 1 ^ 2) 0 1 = 0 := by
      rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; simp
    have ha1 : (absorbingMatrix (walkMatrix (completeGraph (Fin 2))) {0} ^ 1) 1 0 = 1 := by simp
    rw [hz0, hz1, hz2]; norm_num [ha1]
  refine ⟨hconn, by simp, h1, h3, ?_⟩
  rw [h1, h3]; norm_num

end CommuteTimeMatrix

/-! ### 4. Cover Time Dual Inclusion–Exclusion and Computational Complexity -/

section CoverTimeInclusionExclusion

variable {V : Type*}

/-- Starting from `z`, the event `coverEvent t` agrees almost surely with the intersection over
`y ∈ Finset.univ.erase z` of `hittingEvent {y} t`. -/
theorem coverEvent_eq_ae_iInter_erase [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (z : V) (t : ℕ) :
    walkLaw G z (coverEvent t) =
      walkLaw G z (⋂ y ∈ Finset.univ.erase z, hittingEvent {y} t) := by
  refine measure_congr ?_
  filter_upwards [walkLaw_ae_zero G z] with ω hω
  simp only [coverEvent_eq_iInter, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true,
    mem_hittingEvent_iff, Set.mem_singleton_iff]
  refine ⟨fun h y _ ↦ h y, fun h y ↦ ?_⟩
  by_cases hyz : y = z
  · exact ⟨0, Nat.zero_le t, hω.trans hyz.symm⟩
  · exact h y hyz

/-- **Formalization Note 3 — Eq. (3) (`cov-time-final.tex:254,262`)**: for `2 ≤ |V|`, the
cover-time CDF equals the alternating sum over nonempty subsets `S ⊆ V \ {z}` of
`(-1)^{|S| - 1} F_S(z, t)`. -/
theorem coverCdf_eq_dual_inclusion_exclusion [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V)
    (z : V) (t : ℕ) :
    (walkLaw G z (coverEvent t)).toReal =
      ∑ S ∈ (Finset.univ.erase z).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card - 1) * hittingCdfMatrix (walkMatrix G) S z t := by
  let I : Finset V := Finset.univ.erase z
  have hI_nonempty : I.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  have hcompl_eq : (⋂ y ∈ I, hittingEvent {y} t)ᶜ = ⋃ y ∈ I, (hittingEvent {y} t)ᶜ := by
    ext ω; simp
  have hsum_alt : ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card = 0 := by
    have hpow := (add_pow (-1 : ℝ) (1 : ℝ) I.card).symm
    have hzero_pow : (-1 + (1 : ℝ)) ^ I.card = 0 := by
      have : I.card ≠ 0 := (Finset.card_pos.mpr hI_nonempty).ne'
      simp [this]
    rw [hzero_pow] at hpow
    simp only [one_pow, mul_one] at hpow
    have hbin : ∑ m ∈ Finset.range (I.card + 1),
        (-1 : ℝ) ^ m * (I.card.choose m : ℝ) =
        ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card := by
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := I.powerset) (t := Finset.range (I.card + 1)) (g := Finset.card)
        (fun S hS ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))
        (fun S ↦ (-1 : ℝ) ^ S.card)
      rw [← hpart]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.powersetCard_eq_filter, Finset.sum_powersetCard, nsmul_eq_mul, mul_comm]
    rw [← hbin, hpow]
  have hsum_nonempty :
      1 - ∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card + 1) = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not I.powerset Finset.Nonempty
      (fun S ↦ (-1 : ℝ) ^ S.card)
    have hzero_filter :
        ∑ S ∈ I.powerset.filter (fun S ↦ ¬ S.Nonempty), (-1 : ℝ) ^ S.card = 1 := by
      have hfilt : I.powerset.filter (fun S ↦ ¬ S.Nonempty) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset I, h⟩⟩
      rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero]
    rw [hsum_alt, hzero_filter] at hsplit
    have hneg : ∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card + 1) =
        - ∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ S.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ by rw [pow_succ, mul_neg, mul_one]
    rw [hneg]
    linarith
  have hpointwise (ω : ℕ → V) :
      Set.indicator (⋂ y ∈ I, hittingEvent {y} t) 1 ω =
        ∑ S ∈ I.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (S.card - 1) *
            Set.indicator (hittingEvent (S : Set V) t) 1 ω := by
    have hcomp :
        Set.indicator (⋂ y ∈ I, hittingEvent {y} t) (1 : (ℕ → V) → ℝ) ω =
          (1 : ℝ) - Set.indicator (⋃ y ∈ I, (hittingEvent {y} t)ᶜ) (1 : (ℕ → V) → ℝ) ω := by
      rw [← hcompl_eq]
      by_cases hω : ω ∈ ⋂ y ∈ I, hittingEvent {y} t
      · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]
        simp
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω)]
        simp
    rw [hcomp]
    have hie := Finset.indicator_biUnion_eq_sum_powerset I (fun y ↦ (hittingEvent {y} t)ᶜ)
      (1 : (ℕ → V) → ℝ) ω
    rw [hie]
    have hinter (S : Finset V) (_hS : S ∈ I.powerset.filter Finset.Nonempty) :
        (-1 : ℤ) ^ (S.card + 1) •
            Set.indicator (⋂ y ∈ S, (hittingEvent {y} t)ᶜ) (1 : (ℕ → V) → ℝ) ω =
          (-1 : ℝ) ^ (S.card + 1) *
            (1 - Set.indicator (hittingEvent (S : Set V) t) 1 ω) := by
      have hU : (⋂ y ∈ S, (hittingEvent {y} t)ᶜ) = (hittingEvent (S : Set V) t)ᶜ := by
        have hS_set : (S : Set V) = ⋃ y ∈ S, ({y} : Set V) := by
          ext y; simp
        rw [hS_set, hittingEvent_biUnion_finset]
        ext ω'; simp
      rw [hU, Set.indicator_compl, zsmul_eq_mul]
      simp [Int.cast_pow]
    have hrew :
        (∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (S.card + 1) •
            Set.indicator (⋂ y ∈ S, (hittingEvent {y} t)ᶜ) (1 : (ℕ → V) → ℝ) ω) =
          ∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card + 1) *
            (1 - Set.indicator (hittingEvent (S : Set V) t) 1 ω) :=
      Finset.sum_congr rfl fun S hS ↦ hinter S hS
    rw [hrew]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hpow_eq (S : Finset V) (hS : S ∈ I.powerset.filter Finset.Nonempty) :
        (-1 : ℝ) ^ (S.card + 1) = (-1 : ℝ) ^ (S.card - 1) := by
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.mem_filter.mp hS).2
      rw [show S.card + 1 = (S.card - 1) + 2 by omega, pow_add]
      norm_num
    calc 1 - (∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card + 1) -
          ∑ S ∈ I.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 1) *
              Set.indicator (hittingEvent (S : Set V) t) 1 ω)
        = (1 - ∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card + 1)) +
            ∑ S ∈ I.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) *
                Set.indicator (hittingEvent (S : Set V) t) 1 ω := by ring
      _ = ∑ S ∈ I.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card - 1) *
              Set.indicator (hittingEvent (S : Set V) t) 1 ω := by
          rw [hsum_nonempty, zero_add]
          exact Finset.sum_congr rfl fun S hS ↦ by rw [hpow_eq S hS]
  have hint_lhs :
      (walkLaw G z (coverEvent t)).toReal =
        ∫ ω, Set.indicator (⋂ y ∈ I, hittingEvent {y} t) 1 ω ∂walkLaw G z := by
    rw [coverEvent_eq_ae_iInter_erase]
    have hmeas_inter : MeasurableSet (⋂ y ∈ I, hittingEvent {y} t) :=
      Finset.measurableSet_biInter _ fun y _ ↦
        measurableSet_hittingEvent {y} (measurableSet_singleton y) t
    rw [MeasureTheory.integral_indicator_one hmeas_inter, Measure.real_def]
  have hint_rhs :
      (∫ ω, (∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card - 1) *
          Set.indicator (hittingEvent (S : Set V) t) 1 ω) ∂walkLaw G z) =
        ∑ S ∈ I.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (S.card - 1) * hittingCdfMatrix (walkMatrix G) S z t := by
    have : IsProbabilityMeasure (walkLaw G z) := instIsProbabilityMeasureWalkLaw G z
    have hintegrable (S : Finset V) :
        Integrable (fun ω ↦ (-1 : ℝ) ^ (S.card - 1) *
          Set.indicator (hittingEvent (S : Set V) t) 1 ω) (walkLaw G z) :=
      ((integrable_const (1 : ℝ)).indicator
        (measurableSet_hittingEvent (S : Set V) S.measurableSet t)).const_mul _
    rw [MeasureTheory.integral_finsetSum _ fun S _ ↦ hintegrable S]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hmeasS : MeasurableSet (hittingEvent (S : Set V) t) :=
      measurableSet_hittingEvent (S : Set V) S.measurableSet t
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_one hmeasS,
      Measure.real_def, hittingCdfMatrix_eq_walkLaw]
  rw [hint_lhs]
  calc (∫ ω, Set.indicator (⋂ y ∈ I, hittingEvent {y} t) 1 ω ∂walkLaw G z)
      = ∫ ω, (∑ S ∈ I.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card - 1) *
          Set.indicator (hittingEvent (S : Set V) t) 1 ω) ∂walkLaw G z :=
        integral_congr_ae (ae_of_all _ hpointwise)
    _ = ∑ S ∈ I.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (S.card - 1) * hittingCdfMatrix (walkMatrix G) S z t := hint_rhs

/-- Cardinality-grouped form of the cover-time dual inclusion–exclusion formula
(`cov-time-final.tex:262`). -/
theorem coverCdf_eq_sum_powersetCard [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V)
    (z : V) (t : ℕ) :
    (walkLaw G z (coverEvent t)).toReal =
      ∑ j ∈ Finset.Icc 1 (Fintype.card V - 1),
        (-1 : ℝ) ^ (j - 1) *
          ∑ S ∈ (Finset.univ.erase z).powersetCard j, hittingCdfMatrix (walkMatrix G) S z t := by
  rw [coverCdf_eq_dual_inclusion_exclusion G hcard z t]
  let I : Finset V := Finset.univ.erase z
  have hI_card : I.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := I.powerset.filter Finset.Nonempty)
    (t := Finset.Icc 1 (Fintype.card V - 1))
    (g := Finset.card)
    (fun S hS ↦ by
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact ⟨Finset.card_pos.mpr hS.2, hI_card ▸ Finset.card_le_card hS.1⟩)
    (fun S ↦ (-1 : ℝ) ^ (S.card - 1) * hittingCdfMatrix (walkMatrix G) S z t)
  rw [← hpart]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hfilt : (I.powerset.filter Finset.Nonempty).filter (fun S ↦ S.card = j) =
      I.powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcard_S⟩; exact ⟨hsub, hcard_S⟩
    · rintro ⟨hsub, hcard_S⟩
      exact ⟨⟨hsub, Finset.card_pos.mp (hcard_S ▸ hj1)⟩, hcard_S⟩
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

/-- Exact term count of the repaired cover-time inclusion–exclusion sum (`cov-time-final.tex:270`):
there are `2^{n - 1} - 1` nonempty subsets of `V \ {z}` and
`\sum_{j=1}^{n-1} \binom{n-1}{j} = 2^{n-1} - 1`. -/
theorem coverCdf_complexity_card [Fintype V] [DecidableEq V] (z : V) :
    ((Finset.univ.erase z).powerset.filter Finset.Nonempty).card = 2 ^ (Fintype.card V - 1) - 1 ∧
      ∑ j ∈ Finset.Icc 1 (Fintype.card V - 1), Nat.choose (Fintype.card V - 1) j =
        2 ^ (Fintype.card V - 1) - 1 := by
  let I : Finset V := Finset.univ.erase z
  have hI_card : I.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have h1 : (I.powerset.filter Finset.Nonempty).card = 2 ^ (Fintype.card V - 1) - 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not Finset.Nonempty (s := I.powerset)
    have hfilt : I.powerset.filter (fun S ↦ ¬ S.Nonempty) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset I, h⟩⟩
    rw [hfilt, Finset.card_singleton, Finset.card_powerset, hI_card] at hsplit
    omega
  have h2 : ∑ j ∈ Finset.Icc 1 (Fintype.card V - 1), Nat.choose (Fintype.card V - 1) j =
      2 ^ (Fintype.card V - 1) - 1 := by
    have hbin := Nat.sum_range_choose (Fintype.card V - 1)
    have hrng : Finset.range (Fintype.card V - 1 + 1) =
        insert 0 (Finset.Icc 1 (Fintype.card V - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrng, Finset.sum_insert (by simp), Nat.choose_zero_right] at hbin; omega
  exact ⟨h1, h2⟩

/-- **Formalization Note 3a counterexample (`cov-time-final.tex:254,261`)**: on
`K_2 = completeGraph (Fin 2)` (`n = 2`, `z = 0`, `t = 1`), the paper's last term with sign
`(-1)^{2-1} = -1` and full union `{0, 1}` gives `F_1(1) - F_{0,1}(1) = 1 - 1 = 0`, whereas the
cover-time CDF is `1`. -/
theorem coverCdf_last_term_sign_counterexample :
    (completeGraph (Fin 2)).Connected ∧ Fintype.card (Fin 2) = 2 ∧
      hittingCdfMatrix (walkMatrix (completeGraph (Fin 2))) {1} 0 1 +
          (-1 : ℝ) ^ (2 - 1) *
            hittingCdfMatrix (walkMatrix (completeGraph (Fin 2))) Finset.univ 0 1 = 0 ∧
      (walkLaw (completeGraph (Fin 2)) 0 (coverEvent 1)).toReal = 1 ∧
      hittingCdfMatrix (walkMatrix (completeGraph (Fin 2))) {1} 0 1 +
          (-1 : ℝ) ^ (2 - 1) *
            hittingCdfMatrix (walkMatrix (completeGraph (Fin 2))) Finset.univ 0 1 ≠
        (walkLaw (completeGraph (Fin 2)) 0 (coverEvent 1)).toReal := by
  have hconn : (completeGraph (Fin 2)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil⟩
    · exact ⟨Walk.cons huv Walk.nil⟩
  have hF1 : hittingCdfMatrix (walkMatrix (completeGraph (Fin 2))) {1} 0 1 = 1 := by simp
  have hFall : hittingCdfMatrix (walkMatrix (completeGraph (Fin 2))) Finset.univ 0 1 = 1 := by
    rw [hittingCdfMatrix_def, Fin.sum_univ_two]; simp
  have hcov : (walkLaw (completeGraph (Fin 2)) 0 (coverEvent 1)).toReal = 1 := by
    rw [coverCdf_eq_dual_inclusion_exclusion (completeGraph (Fin 2)) (by simp) 0 1]
    have hfilt : (Finset.univ.erase (0 : Fin 2)).powerset.filter Finset.Nonempty = {{1}} := by
      decide
    rw [hfilt, Finset.sum_singleton, Finset.card_singleton, hF1]; norm_num
  have hbad : hittingCdfMatrix (walkMatrix (completeGraph (Fin 2))) {1} 0 1 +
      (-1 : ℝ) ^ (2 - 1) *
        hittingCdfMatrix (walkMatrix (completeGraph (Fin 2))) Finset.univ 0 1 = 0 := by
    rw [hF1, hFall]; norm_num
  refine ⟨hconn, rfl, hbad, hcov, ?_⟩
  rw [hbad, hcov]; norm_num

/-- **Formalization Note 3b counterexample (`cov-time-final.tex:270`)**: at `n = 2`, the paper's
complexity sum `\sum_{j=1}^n \binom{n}{j}` evaluates to `3`, not `2^{n-1} - 1 = 1`. -/
theorem coverCdf_complexity_sum_counterexample :
    ∑ j ∈ Finset.Icc 1 2, Nat.choose 2 j = 3 ∧
      2 ^ (2 - 1) - 1 = 1 ∧
      ∑ j ∈ Finset.Icc 1 2, Nat.choose 2 j ≠ 2 ^ (2 - 1) - 1 := by
  decide

end CoverTimeInclusionExclusion

end Papers.arxiv_0910_3545
