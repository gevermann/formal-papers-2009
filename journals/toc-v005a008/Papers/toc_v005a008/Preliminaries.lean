module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Holenstein, "Parallel Repetition:
   Simplifications and the No-Signaling Case", toc-v005a008, DOI:
   https://doi.org/10.4086/toc.2009.v005a008. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v005a008.Defs
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.ProductConditioning
public import CslibFrontier.Probability.ProductConditioning.SideInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.CorrelatedSampling
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Algebra.Order.Chebyshev

/-!
# Preliminaries: Statistical Distance, Conditioning, Embeddings, and Markov Chains

Formalizes Sections 2, 4, 5, and Claims 6.1–6.3 of Thomas Holenstein's *Parallel Repetition:
Simplifications and the No-Signaling Case* (Theory of Computing, 2009;
`doi:10.4086/toc.2009.v005a008`).

## Main results

* `lemma_2_1_distinguisher`, `lemma_2_1_coupling`: characterizations of statistical distance as
  maximum distinguishing advantage and minimum coupling disagreement (Lemma 2.1, (2.3)–(2.4)).
* `shared_randomness_le_value`: shared randomness does not increase the game value (Eq. (2.5)).
* `lemma_4_2`, `lemma_4_2_klDiv`: superadditivity of relative entropy from a product distribution
  (Lemma 4.2).
* `lemma_4_1`, `lemma_4_1_sum`: conditioning a product distribution on an event (Lemma 4.1,
  (4.1)–(4.2)).
* `sum_dist_filter_sideJoint_support_le`, `corollary_4_3`: conditioning a conditionally
  independent product distribution with side information, tracking the support `V*` of `V` under
  `W` (Corollary 4.3).
* `sum_dist_filter_hidden_le`: conditioning a conditionally independent product distribution on
  an event depending on hidden auxiliary variables (used for the no-signaling case).
* `lemma_5_2`, `corollary_5_3`, `corollary_5_3_symm`, `lemma_5_4`: consistent sampling and
  Markov-chain local embeddings (Lemma 5.2, Corollary 5.3 with exact `3 ε₁ + 2 ε₂` and symmetric
  `2 ε₁ + 2 ε₂ + min ε₁ ε₂`, and Lemma 5.4).
* `claim_6_1`, `claim_6_2`, `claim_6_3`: conditioning on probability-`1/2` events and Markov
  chain lemmas (Claims 6.1, 6.2, and 6.3).
-/

public section

namespace Papers.toc_v005a008

open Finset
open Cslib.PCP
open Cslib.Probability.PMF
  (pi conditionalSnd sideJoint sliceEvent dist_bind_pair dist_bind_pair_sq_le
   dist_map_le dist_bind_le dist_map_map_le toOuterMeasure_toReal_pos_iff
   toOuterMeasure_toReal_le_one toOuterMeasure_apply_toReal sum_toReal
   sum_sq_dist_map_filter_le)
open Cslib.Probability.CorrelatedSampling (condX condY withKernel shared sample map_sample
  disagree_le)
open scoped Cslib.Probability.PMF

/-! ### Section 2: Statistical Distance (Lemma 2.1) and Shared Randomness (Eq. (2.5)) -/

/-- **Lemma 2.1, Equation (2.3)** (distinguisher characterization of statistical distance):
for distributions `p` and `q` on a finite set `α`,
`max_{f : α → Bool} (Pr[f(X₀) = false] - Pr[f(X₁) = false]) = ‖p - q‖`. -/
theorem lemma_2_1_distinguisher {α : Type*} [Fintype α] (p q : PMF α) :
    (∀ f : α → Bool,
      (p.toOuterMeasure {x | f x = false}).toReal -
        (q.toOuterMeasure {x | f x = false}).toReal ≤ dist p q) ∧
    (∃ f : α → Bool,
      (p.toOuterMeasure {x | f x = false}).toReal -
        (q.toOuterMeasure {x | f x = false}).toReal = dist p q) := by
  classical
  constructor
  · intro f
    exact (le_abs_self _).trans
      (Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist p q {x | f x = false})
  · refine ⟨fun x ↦ decide ((p x).toReal ≤ (q x).toReal), ?_⟩
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.dist_eq_sum_filter_lt, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : (q a).toReal < (p a).toReal
    · simp [h]
    · simp [h]

/-- **Lemma 2.1, Equation (2.3)** in `⨆` form. -/
theorem dist_eq_iSup_bool {α : Type*} [Fintype α] (p q : PMF α) :
    (⨆ f : α → Bool,
      (p.toOuterMeasure {x | f x = false}).toReal -
        (q.toOuterMeasure {x | f x = false}).toReal) = dist p q := by
  obtain ⟨hub, f₀, hf₀⟩ := lemma_2_1_distinguisher p q
  refine le_antisymm (ciSup_le hub) ?_
  rw [← hf₀]
  exact le_ciSup ⟨dist p q, by rintro _ ⟨f, rfl⟩; exact hub f⟩ f₀

/-- **Lemma 2.1, Equation (2.4)** (coupling characterization of statistical distance):
for distributions `p` and `q` on a finite set `α`, every coupling `ω` has disagreement
probability at least `dist p q`, and an optimal coupling attains equality. -/
theorem lemma_2_1_coupling {α : Type*} [Fintype α] (p q : PMF α) :
    (∀ ω : PMF (α × α), ω.map Prod.fst = p → ω.map Prod.snd = q →
      dist p q ≤ (ω.toOuterMeasure {z | z.1 ≠ z.2}).toReal) ∧
    (∃ ω : PMF (α × α), ω.map Prod.fst = p ∧ ω.map Prod.snd = q ∧
      (ω.toOuterMeasure {z | z.1 ≠ z.2}).toReal = dist p q) := by
  refine ⟨fun ω h1 h2 ↦ ?_, Cslib.Probability.PMF.exists_coupling_toReal_eq_dist p q⟩
  have hc : Cslib.Probability.PMF.CoupledWithin p q (ω.toOuterMeasure {z | z.1 ≠ z.2}) :=
    ⟨ω, h1, h2, le_rfl⟩
  exact hc.dist_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)

/-- **Equation (2.5)**: shared randomness does not increase the winning probability beyond
`v(G)`, recalling `Cslib.PCP.TwoProverGame.winProb_shared_le_value`. -/
theorem shared_randomness_le_value {X Y A B R : Type*} [Finite X] [Finite Y]
    [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (ρ : PMF R) (ha : X → R → A) (hb : Y → R → B) :
    ((ρ.bind fun r ↦ G.questions.map fun q ↦ (q, ha q.1 r, hb q.2 r)).toOuterMeasure
      {z | G.accepts z.1.1 z.1.2 z.2.1 z.2.2}).toReal ≤ gameValue G :=
  G.winProb_shared_le_value ρ ha hb

/-! ### Section 4: Conditioned Distributions (Lemmas 4.1–4.2 and Corollary 4.3) -/

/-- Base-2 relative entropy (Kullback–Leibler divergence) of discrete distributions `p` and `q`
on a finite set `α` (Equation (4.3), when `p.support ⊆ q.support`). -/
noncomputable def klDivBits {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal)

/-- **Lemma 4.2** (base-2 form): relative entropy from a product distribution is superadditive
over coordinates: `∑ j, D(P_{V_j} ‖ P_{U_j}) ≤ D(P_{V^k} ‖ P_{U^k})`. -/
theorem lemma_4_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (P : PMF (∀ i, β i)) (p : ∀ i, PMF (β i)) (h : P.support ⊆ (pi p).support) :
    ∑ j, klDivBits (P.map fun u ↦ u j) (p j) ≤ klDivBits P (pi p) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnat := Cslib.Probability.PMF.sum_sum_mul_log_div_map_le P p h
  simp only [klDivBits, Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hnat hln2.le

/-- **Lemma 4.2** (extended-nonnegative `InformationTheory.klDiv` form, including `⊤` when the
support condition fails). -/
theorem lemma_4_2_klDiv {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (P : PMF (∀ i, β i)) (p : ∀ i, PMF (β i)) :
    ∑ j, InformationTheory.klDiv (P.map fun u ↦ u j).toMeasure (p j).toMeasure ≤
      InformationTheory.klDiv P.toMeasure (pi p).toMeasure := by
  classical
  have (i : ι) := Fintype.ofFinite (β i)
  by_cases h : P.support ⊆ (pi p).support
  · have hm : ∀ j, (P.map fun u ↦ u j).support ⊆ (p j).support := fun j a ha ↦ by
      rw [PMF.support_map] at ha
      obtain ⟨u, hu, rfl⟩ := ha
      exact (Cslib.Probability.PMF.mem_support_pi_iff p u).mp (h hu) j
    have hnn : ∀ j, 0 ≤ ∑ a, ((P.map fun u ↦ u j) a).toReal *
        Real.log (((P.map fun u ↦ u j) a).toReal / (p j a).toReal) := fun j ↦
      Cslib.Probability.PMF.sum_mul_log_div_nonneg (hm j)
    rw [Cslib.Probability.PMF.klDiv_toMeasure_eq_ofReal h]
    simp_rw [fun j ↦ Cslib.Probability.PMF.klDiv_toMeasure_eq_ofReal (hm j)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j)]
    exact ENNReal.ofReal_le_ofReal (Cslib.Probability.PMF.sum_sum_mul_log_div_map_le P p h)
  · have htop : InformationTheory.klDiv P.toMeasure (pi p).toMeasure = ⊤ := by
      by_contra hne
      exact h (Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mp hne)
    rw [htop]
    exact le_top

/-- **Lemma 4.1, Equation (4.1)**: conditioning a product distribution on an event `W` satisfies
`Pr[W] ≤ 2 ^ (-∑ j, ‖P_{U_j | W} - P_{U_j}‖²)`, recalling
`Cslib.Probability.PMF.toOuterMeasure_toReal_le_two_rpow`. -/
theorem lemma_4_1 {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (p : ∀ i, PMF (β i)) (W : Set (∀ i, β i)) (hW : ∃ u ∈ W, u ∈ (pi p).support) :
    ((pi p).toOuterMeasure W).toReal ≤
      (2 : ℝ) ^ (-∑ j, dist (((pi p).filter W hW).map fun u ↦ u j) (p j) ^ 2) :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_two_rpow p W hW

/-- Helper inequality: `Real.log x ≤ Real.logb 2 x` for `1 ≤ x`. -/
theorem log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  exact mul_le_of_le_one_right (Real.log_nonneg hx)
    ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))

/-- Helper inequality: `Real.log x / 2 ≤ Real.logb 2 x` for `1 ≤ x`. -/
theorem log_div_two_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x / 2 ≤ Real.logb 2 x :=
  (half_le_self (Real.log_nonneg hx)).trans (log_le_logb_two hx)

/-- **Lemma 4.1, Equation (4.2)**: Cauchy–Schwarz consequence of Lemma 4.1 in base-2
logarithms: `∑ j, ‖P_{U_j | W} - P_{U_j}‖ ≤ √(k · log₂ (1 / Pr[W]))`. -/
theorem lemma_4_1_sum {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (p : ∀ i, PMF (β i)) (W : Set (∀ i, β i)) (hW : ∃ u ∈ W, u ∈ (pi p).support) :
    ∑ j, dist (((pi p).filter W hW).map fun u ↦ u j) (p j) ≤
      Real.sqrt (Fintype.card ι * Real.logb 2 (1 / ((pi p).toOuterMeasure W).toReal)) := by
  have hw0 : 0 < ((pi p).toOuterMeasure W).toReal := (toOuterMeasure_toReal_pos_iff _ W).mpr hW
  have hw1 : ((pi p).toOuterMeasure W).toReal ≤ 1 := toOuterMeasure_toReal_le_one _ W
  have h1 : 1 ≤ 1 / ((pi p).toOuterMeasure W).toReal := (one_le_div hw0).mpr hw1
  refine (Cslib.Probability.PMF.sum_dist_map_filter_pi_le p W hW).trans ?_
  gcongr
  exact log_le_logb_two h1

/-- **Support-restricted Corollary 4.3 (in nats, with Pinsker's factor `1 / 2`)**:
replaces `Fintype.card V` in `Cslib.Probability.PMF.sum_dist_filter_sideJoint_le` by the
cardinality of the conditioned support `V* = {v ∈ V | P_{V | W}(v) > 0}`. -/
theorem sum_dist_filter_sideJoint_support_le {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] {T V : Type*} [Fintype T] [Fintype V]
    (μ : PMF T) (K : ∀ i, T → PMF (β i)) (J : T → PMF ((∀ i, β i) × V))
    (hJ : ∀ t, (J t).map Prod.fst = pi fun i ↦ K i t)
    (W : Set ((T × V) × (∀ i, β i))) (hW : ∃ x ∈ W, x ∈ (sideJoint μ J).support)
    (Vstar : Finset V)
    (hVstar : ∀ v, v ∈ (((sideJoint μ J).filter W hW).map fun z ↦ z.1.2).support → v ∈ Vstar) :
    ∑ j, dist (((sideJoint μ J).filter W hW).map fun z ↦ (z.1, z.2 j))
        ((((sideJoint μ J).filter W hW).map Prod.fst).bind fun s ↦ (K j s.1).map (s, ·)) ≤
      Real.sqrt (Fintype.card ι *
        Real.log (#Vstar / ((sideJoint μ J).toOuterMeasure W).toReal) / 2) := by
  classical
  set Q := (sideJoint μ J).filter W hW
  set Pw := ((sideJoint μ J).toOuterMeasure W).toReal
  have hPw : 0 < Pw := (toOuterMeasure_toReal_pos_iff _ W).mpr hW
  set w : T × V → ℝ := fun s ↦ ((Q.map Prod.fst) s).toReal
  set c : T × V → ℝ := fun s ↦ ((J s.1).toOuterMeasure (sliceEvent W s.1 s.2)).toReal
  set d : T × V → ι → ℝ := fun s j ↦ dist ((conditionalSnd Q s).map fun u ↦ u j) (K j s.1)
  set D : ι → ℝ := fun j ↦ dist (Q.map fun z ↦ (z.1, z.2 j))
    ((Q.map Prod.fst).bind fun s ↦ (K j s.1).map (s, ·))
  have hw : ∀ s, w s = (μ s.1).toReal * c s / Pw := fun s ↦
    Cslib.Probability.PMF.map_fst_filter_sideJoint_toReal μ J W hW s.1 s.2
  have hw0 : ∀ s, 0 ≤ w s := fun _ ↦ ENNReal.toReal_nonneg
  have hwsum : ∑ s, w s = 1 := sum_toReal _
  have hcpos : ∀ s, 0 < w s → 0 < c s := fun s hpos ↦ by
    rw [hw, div_pos_iff_of_pos_right hPw] at hpos
    exact pos_of_mul_pos_right hpos ENNReal.toReal_nonneg
  have hmem_Vstar : ∀ s : T × V, 0 < w s → s.2 ∈ Vstar := fun s hpos ↦ by
    have hs : s ∈ (Q.map Prod.fst).support :=
      (PMF.mem_support_iff _ _).mpr fun h ↦ by
        simp only [w, h, ENNReal.toReal_zero, lt_self_iff_false] at hpos
    apply hVstar
    rw [PMF.mem_support_map_iff] at hs ⊢
    obtain ⟨z, hz, rfl⟩ := hs
    exact ⟨z, hz, rfl⟩
  have hVpos : (0 : ℝ) < #Vstar := by
    obtain ⟨x, hxW, hxS⟩ := hW
    have hxQ : x ∈ Q.support := by
      rw [PMF.support_filter]
      exact ⟨hxW, hxS⟩
    have hv : x.1.2 ∈ Vstar := hVstar x.1.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxQ, rfl⟩)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x.1.2, hv⟩)
  have hpoint : ∀ s, w s * ∑ j, d s j ^ 2 ≤ w s * (Real.log (1 / c s) / 2) := by
    intro s
    rcases (hw0 s).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 s)
    have hs : s ∈ (Q.map Prod.fst).support :=
      (PMF.mem_support_iff _ _).mpr fun h ↦ by
        simp only [w, h, ENNReal.toReal_zero, lt_self_iff_false] at hpos
    have hWs : ∃ x ∈ sliceEvent W s.1 s.2, x ∈ (J s.1).support :=
      (toOuterMeasure_toReal_pos_iff _ _).mp (hcpos s hpos)
    have hcond := Cslib.Probability.PMF.conditionalSnd_filter_sideJoint μ J W hW s.1 s.2 hs hWs
    have hside := sum_sq_dist_map_filter_le (fun i ↦ K i s.1) (J s.1) (hJ s.1) _ hWs
    have hmap : ∀ j, (conditionalSnd Q s).map (fun u ↦ u j) =
        ((J s.1).filter (sliceEvent W s.1 s.2) hWs).map fun x ↦ x.1 j := fun j ↦ by
      rw [hcond, PMF.map_comp]; rfl
    simpa only [d, hmap] using hside
  have hsq : ∀ j, D j ^ 2 ≤ ∑ s, w s * d s j ^ 2 := by
    intro j
    dsimp only [D, d]
    nth_rewrite 1 [← Cslib.Probability.PMF.bind_conditionalSnd Q]
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using
      dist_bind_pair_sq_le (Q.map Prod.fst)
        (fun s ↦ (conditionalSnd Q s).map fun u ↦ u j) (fun s ↦ K j s.1)
  have hlog : ∑ s, w s * Real.log (1 / c s) ≤ Real.log (#Vstar / Pw) := by
    have hsub_sum : ∑ s : T × V, w s * Real.log (1 / c s) =
        ∑ s ∈ (univ : Finset T) ×ˢ Vstar, w s * Real.log (1 / c s) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      have hws : w s = 0 := by
        by_contra hne
        exact hs (Finset.mem_product.mpr
          ⟨Finset.mem_univ _, hmem_Vstar s ((hw0 s).lt_of_ne' hne)⟩)
      simp [hws]
    have hwsum_sub : ∑ s ∈ (univ : Finset T) ×ˢ Vstar, w s = 1 := by
      rw [← hwsum]
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      by_contra hne
      exact hs (Finset.mem_product.mpr
        ⟨Finset.mem_univ _, hmem_Vstar s ((hw0 s).lt_of_ne' hne)⟩)
    rw [hsub_sum]
    calc
      _ ≤ ∑ s ∈ (univ : Finset T) ×ˢ Vstar,
          (w s * Real.log (#Vstar / Pw) + (μ s.1).toReal / #Vstar - w s) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rcases (hw0 s).eq_or_lt with h0 | hpos
        · simp only [← h0, zero_mul, zero_add, sub_zero]
          exact div_nonneg ENNReal.toReal_nonneg hVpos.le
        have hc := hcpos s hpos
        have hratio : w s * ((1 / c s) / (#Vstar / Pw)) = (μ s.1).toReal / #Vstar := by
          rw [hw]
          field_simp [hc.ne', hPw.ne', hVpos.ne']
        have htangent := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hc) (div_pos hVpos hPw)))
          (hw0 s)
        rw [Real.log_div (one_div_ne_zero hc.ne') (div_ne_zero hVpos.ne' hPw.ne')] at htangent
        simp only [mul_sub, mul_one, hratio] at htangent
        linarith
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hwsum_sub, one_mul,
          ← sum_div, Finset.sum_product]
        simp only [sum_const, nsmul_eq_mul, ← mul_sum, sum_toReal, mul_one, div_self hVpos.ne',
          add_sub_cancel_right]
  have hsum : ∑ j, D j ^ 2 ≤ Real.log (#Vstar / Pw) / 2 := by
    calc
      _ ≤ ∑ j, ∑ s, w s * d s j ^ 2 := sum_le_sum fun j _ ↦ hsq j
      _ = ∑ s, w s * ∑ j, d s j ^ 2 := by rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ s, w s * (Real.log (1 / c s) / 2) := sum_le_sum fun s _ ↦ hpoint s
      _ = (∑ s, w s * Real.log (1 / c s)) / 2 := by simp only [sum_div, mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right hlog (by norm_num)
  refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := univ) (f := D)).trans ?_)
  rw [card_univ, mul_div_assoc]
  gcongr

/-- **Corollary 4.3** (exact base-2 statement with conditioned support `V*`):
`∑ j, ‖P_{T U_j V | W} - P_{T V | W} P_{U_j | T}‖ ≤ √k √(log₂ |V*| + log₂ (1 / Pr[W]))`. -/
theorem corollary_4_3 {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] {T V : Type*} [Fintype T] [Fintype V]
    (μ : PMF T) (K : ∀ i, T → PMF (β i)) (J : T → PMF ((∀ i, β i) × V))
    (hJ : ∀ t, (J t).map Prod.fst = pi fun i ↦ K i t)
    (W : Set ((T × V) × (∀ i, β i))) (hW : ∃ x ∈ W, x ∈ (sideJoint μ J).support) :
    ∑ j, dist (((sideJoint μ J).filter W hW).map fun z ↦ (z.1, z.2 j))
        ((((sideJoint μ J).filter W hW).map Prod.fst).bind fun s ↦ (K j s.1).map (s, ·)) ≤
      Real.sqrt (Fintype.card ι) *
        Real.sqrt (Real.logb 2
            (Nat.card (((sideJoint μ J).filter W hW).map fun z ↦ z.1.2).support) +
          Real.logb 2 (1 / ((sideJoint μ J).toOuterMeasure W).toReal)) := by
  classical
  set S : Set V := (((sideJoint μ J).filter W hW).map fun z ↦ z.1.2).support
  set Vstar : Finset V := univ.filter fun v ↦ v ∈ S
  have hcard_eq : Nat.card S = #Vstar := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  have hVstar : ∀ v, v ∈ S → v ∈ Vstar := fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hbase := sum_dist_filter_sideJoint_support_le μ K J hJ W hW Vstar hVstar
  set Pw := ((sideJoint μ J).toOuterMeasure W).toReal
  have hPw0 : 0 < Pw := (toOuterMeasure_toReal_pos_iff _ W).mpr hW
  have hPw1 : Pw ≤ 1 := toOuterMeasure_toReal_le_one _ W
  have hV1 : (1 : ℝ) ≤ #Vstar := by
    have ⟨x, hxW, hxS⟩ := hW
    have hxQ : x ∈ ((sideJoint μ J).filter W hW).support := by
      rw [PMF.support_filter]; exact ⟨hxW, hxS⟩
    have hv : x.1.2 ∈ Vstar := hVstar x.1.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxQ, rfl⟩)
    exact_mod_cast Finset.one_le_card.mpr ⟨x.1.2, hv⟩
  have hge1 : 1 ≤ (#Vstar : ℝ) / Pw := (one_le_div hPw0).mpr (hPw1.trans hV1)
  have hlog : Real.log ((#Vstar : ℝ) / Pw) / 2 ≤ Real.logb 2 #Vstar + Real.logb 2 (1 / Pw) := by
    refine (log_div_two_le_logb_two hge1).trans (le_of_eq ?_)
    rw [div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity)]
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine hbase.trans (Real.sqrt_le_sqrt ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

/-- Conditioning a conditionally independent product distribution `P_{T U^k E} = P_T P_{U^k E | T}`
(with `P_{U^k | T} = ∏_i K_i(T)` and hidden auxiliary variable `E`) on an event `W` depending on
`(T, U^k, E)`: `∑ j, ‖P_{T U_j | W} - P_{T | W} P_{U_j | T}‖ ≤ √(k · ln (1 / Pr[W]) / 2)`. -/
theorem sum_dist_filter_hidden_le {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] {T E : Type*} [Fintype T] [Finite E]
    (μ : PMF T) (K : ∀ i, T → PMF (β i)) (J : T → PMF ((∀ i, β i) × E))
    (hJ : ∀ t, (J t).map Prod.fst = pi fun i ↦ K i t)
    (W : Set (T × ((∀ i, β i) × E)))
    (hW : ∃ x ∈ W, x ∈ (μ.bind fun t ↦ (J t).map (t, ·)).support) :
    let P := μ.bind fun t ↦ (J t).map (t, ·)
    ∑ j, dist ((P.filter W hW).map fun z ↦ (z.1, z.2.1 j))
        (((P.filter W hW).map Prod.fst).bind fun t ↦ (K j t).map (t, ·)) ≤
      Real.sqrt (Fintype.card ι * Real.log (1 / (P.toOuterMeasure W).toReal) / 2) := by
  classical
  have := Fintype.ofFinite E
  intro P
  set Q := P.filter W hW
  set Pw := (P.toOuterMeasure W).toReal
  have hPw : 0 < Pw := (toOuterMeasure_toReal_pos_iff P W).mpr hW
  set slice : T → Set ((∀ i, β i) × E) := fun t ↦ {ue | (t, ue) ∈ W}
  set w : T → ℝ := fun t ↦ ((Q.map Prod.fst) t).toReal
  set c : T → ℝ := fun t ↦ ((J t).toOuterMeasure (slice t)).toReal
  set d : T → ι → ℝ := fun t j ↦ dist ((conditionalSnd Q t).map fun ue ↦ ue.1 j) (K j t)
  set D : ι → ℝ := fun j ↦ dist (Q.map fun z ↦ (z.1, z.2.1 j))
    ((Q.map Prod.fst).bind fun t ↦ (K j t).map (t, ·))
  have hw : ∀ t, w t = (μ t).toReal * c t / Pw := fun t ↦ by
    dsimp only [w, c]
    rw [Cslib.Probability.PMF.map_apply_toReal, Fintype.sum_prod_type,
      toOuterMeasure_apply_toReal]
    rw [Finset.sum_eq_single t]
    · rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ue _ ↦ ?_
      rw [ite_eq_left rfl, Cslib.Probability.PMF.filter_apply_toReal,
        Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
      by_cases hmem : (t, ue) ∈ W
      · simp [slice, hmem, mul_div_assoc, Pw]
      · simp [slice, hmem]
    · intro t' _ ht'
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (Ne.symm ht')
    · intro h; exact absurd (Finset.mem_univ t) h
  have hw0 : ∀ t, 0 ≤ w t := fun _ ↦ ENNReal.toReal_nonneg
  have hwsum : ∑ t, w t = 1 := sum_toReal _
  have hcpos : ∀ t, 0 < w t → 0 < c t := fun t hpos ↦ by
    rw [hw, div_pos_iff_of_pos_right hPw] at hpos
    exact pos_of_mul_pos_right hpos ENNReal.toReal_nonneg
  have hcond : ∀ t (ht : t ∈ (Q.map Prod.fst).support)
      (hWt : ∃ ue ∈ slice t, ue ∈ (J t).support),
      conditionalSnd Q t = (J t).filter (slice t) hWt := by
    intro t ht hWt
    have hct : 0 < c t := (toOuterMeasure_toReal_pos_iff _ _).mpr hWt
    have hμt : 0 < (μ t).toReal := by
      have hwt : 0 < w t := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ht)
        (PMF.apply_ne_top _ _)
      rw [hw, div_pos_iff_of_pos_right hPw] at hwt
      exact pos_of_mul_pos_left hwt hct.le
    ext ue
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      Cslib.Probability.PMF.conditionalSnd_apply _ _ ht ue, ENNReal.toReal_div,
      show ((Q.map Prod.fst) t).toReal = w t from rfl, hw,
      Cslib.Probability.PMF.filter_apply_toReal, Cslib.Probability.PMF.filter_apply_toReal,
      Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
    by_cases hmem : (t, ue) ∈ W
    · rw [ite_eq_left hmem, ite_eq_left (show ue ∈ slice t from hmem),
        show (P.toOuterMeasure W).toReal = Pw from rfl,
        show ((J t).toOuterMeasure (slice t)).toReal = c t from rfl]
      field_simp [hPw.ne', hct.ne', hμt.ne']
    · rw [ite_eq_right hmem, ite_eq_right (show ue ∉ slice t from hmem)]
      simp
  have hpoint : ∀ t, w t * ∑ j, d t j ^ 2 ≤ w t * (Real.log (1 / c t) / 2) := by
    intro t
    rcases (hw0 t).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 t)
    have ht : t ∈ (Q.map Prod.fst).support :=
      (PMF.mem_support_iff _ _).mpr fun h ↦ by
        simp only [w, h, ENNReal.toReal_zero, lt_self_iff_false] at hpos
    have hWt : ∃ ue ∈ slice t, ue ∈ (J t).support :=
      (toOuterMeasure_toReal_pos_iff _ _).mp (hcpos t hpos)
    have hside := sum_sq_dist_map_filter_le (fun i ↦ K i t) (J t) (hJ t) (slice t) hWt
    simpa only [d, hcond t ht hWt] using hside
  have hsq : ∀ j, D j ^ 2 ≤ ∑ t, w t * d t j ^ 2 := by
    intro j
    dsimp only [D, d]
    nth_rewrite 1 [← Cslib.Probability.PMF.bind_conditionalSnd Q]
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using
      dist_bind_pair_sq_le (Q.map Prod.fst)
        (fun t ↦ (conditionalSnd Q t).map fun ue ↦ ue.1 j) (fun t ↦ K j t)
  have hlog : ∑ t, w t * Real.log (1 / c t) ≤ Real.log (1 / Pw) := by
    calc
      _ ≤ ∑ t : T, (w t * Real.log (1 / Pw) + (μ t).toReal - w t) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rcases (hw0 t).eq_or_lt with h0 | hpos
        · simp only [← h0, zero_mul, zero_add, sub_zero]
          exact ENNReal.toReal_nonneg
        have hc := hcpos t hpos
        have hratio : w t * ((1 / c t) / (1 / Pw)) = (μ t).toReal := by
          rw [hw]
          field_simp [hc.ne', hPw.ne']
        have htangent := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hc) (one_div_pos.mpr hPw)))
          (hw0 t)
        rw [Real.log_div (one_div_ne_zero hc.ne') (one_div_ne_zero hPw.ne')] at htangent
        simp only [mul_sub, mul_one, hratio] at htangent
        linarith
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hwsum, one_mul, sum_toReal,
          add_sub_cancel_right]
  have hsum : ∑ j, D j ^ 2 ≤ Real.log (1 / Pw) / 2 := by
    calc
      _ ≤ ∑ j, ∑ t, w t * d t j ^ 2 := sum_le_sum fun j _ ↦ hsq j
      _ = ∑ t, w t * ∑ j, d t j ^ 2 := by rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ t, w t * (Real.log (1 / c t) / 2) := sum_le_sum fun t _ ↦ hpoint t
      _ = (∑ t, w t * Real.log (1 / c t)) / 2 := by simp only [sum_div, mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right hlog (by norm_num)
  refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := univ) (f := D)).trans ?_)
  rw [card_univ, mul_div_assoc]
  gcongr

/-! ### Section 5: Consistent Sampling and Local Embeddings (Lemma 5.2, Corollary 5.3, Lemma 5.4) -/

/-- **Lemma 5.2** (consistent sampling / local embedding):
if `‖P_{SXY} - P_{XY} P_{S | X}‖ ≤ ε₁` and `‖P_{SXY} - P_{XY} P_{S | Y}‖ ≤ ε₂`, then
`(X, Y)` is `(1 - 2 ε₁ - 2 ε₂)`-embeddable in `(X S, Y S)`. -/
theorem lemma_5_2 {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (J : PMF ((X × Y) × S)) {ε₁ ε₂ : ℝ}
    (h₁ : dist J (withKernel (J.map Prod.fst) fun xy ↦ condX J xy.1) ≤ ε₁)
    (h₂ : dist J (withKernel (J.map Prod.fst) fun xy ↦ condY J xy.2) ≤ ε₂) :
    IsEmbeddable (J.map Prod.fst) (J.map fun z ↦ (z.1, (z.2, z.2))) (2 * ε₁ + 2 * ε₂) :=
  (Cslib.Probability.CorrelatedSampling.isEmbeddable_diag J).mono (by linarith)

/-- **Corollary 5.3 (symmetric sharpened form, Footnote 5)**:
if `‖P_{SXY} - P_{X₀ Y₀} P_{S | X}‖ ≤ ε₁` and `‖P_{SXY} - P_{X₀ Y₀} P_{S | Y}‖ ≤ ε₂`, then
`(X₀, Y₀)` is `(1 - (2 ε₁ + 2 ε₂ + min ε₁ ε₂))`-embeddable in `(X S, Y S)`. -/
theorem corollary_5_3_symm {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (J : PMF ((X × Y) × S)) (P₀ : PMF (X × Y)) {ε₁ ε₂ : ℝ}
    (h₁ : dist J (withKernel P₀ fun xy ↦ condX J xy.1) ≤ ε₁)
    (h₂ : dist J (withKernel P₀ fun xy ↦ condY J xy.2) ≤ ε₂) :
    IsEmbeddable P₀ (J.map fun z ↦ (z.1, (z.2, z.2))) (2 * ε₁ + 2 * ε₂ + min ε₁ ε₂) := by
  classical
  set KX := condX J
  set KY := condY J
  set F : X ⊕ Y → PMF S := Sum.elim KX KY
  let fA : X → List (Cslib.Probability.CorrelatedSampling.Cell F) → S :=
    fun x l ↦ sample F (.inl x) l
  let fB : Y → List (Cslib.Probability.CorrelatedSampling.Cell F) → S :=
    fun y l ↦ sample F (.inr y) l
  refine Cslib.Probability.CorrelatedSampling.IsEmbeddable.of_dist_le (shared F) fA fB ?_
  set Out := P₀.bind fun xy ↦ (shared F).map fun l ↦ (xy, (fA xy.1 l, fB xy.2 l))
  set Tgt := J.map fun z ↦ (z.1, (z.2, z.2))
  set KA := withKernel P₀ fun xy ↦ KX xy.1
  set KB := withKernel P₀ fun xy ↦ KY xy.2
  have hKAKB : dist KA KB ≤ ε₁ + ε₂ := by
    calc dist KA KB ≤ dist KA J + dist J KB := dist_triangle _ _ _
      _ = dist J KA + dist J KB := by rw [dist_comm KA J]
      _ ≤ ε₁ + ε₂ := add_le_add h₁ h₂
  -- Bound `dist Out (KA.map diag)` by `2 * dist KA KB ≤ 2 ε₁ + 2 ε₂`.
  have hOutA : dist Out (KA.map fun z ↦ (z.1, (z.2, z.2))) ≤ 2 * (ε₁ + ε₂) := by
    have hdiagA : KA.map (fun z ↦ (z.1, (z.2, z.2))) =
        P₀.bind fun xy ↦ (shared F).map fun l ↦ (xy, (fA xy.1 l, fA xy.1 l)) := by
      simp only [KA, withKernel, PMF.map_bind]
      congr 1 with xy
      have hmapA : (shared F).map (fA xy.1) = KX xy.1 := map_sample (P := F) (.inl xy.1)
      rw [← hmapA, PMF.map_comp, PMF.map_comp]
      rfl
    have hstep1 : dist Out (KA.map fun z ↦ (z.1, (z.2, z.2))) =
        ∑ xy, (P₀ xy).toReal *
          dist ((shared F).map fun l ↦ (fA xy.1 l, fB xy.2 l))
            ((shared F).map fun l ↦ (fA xy.1 l, fA xy.1 l)) := by
      rw [hdiagA]
      have hL : Out = P₀.bind fun xy ↦
          ((shared F).map fun l ↦ (fA xy.1 l, fB xy.2 l)).map (xy, ·) := by
        simp only [Out, PMF.map_comp, Function.comp_def]
      have hR : (P₀.bind fun xy ↦ (shared F).map fun l ↦ (xy, (fA xy.1 l, fA xy.1 l))) =
          P₀.bind fun xy ↦
            ((shared F).map fun l ↦ (fA xy.1 l, fA xy.1 l)).map (xy, ·) := by
        simp only [PMF.map_comp, Function.comp_def]
      rw [hL, hR, dist_bind_pair]
    rw [hstep1]
    calc ∑ xy, (P₀ xy).toReal *
            dist ((shared F).map fun l ↦ (fA xy.1 l, fB xy.2 l))
              ((shared F).map fun l ↦ (fA xy.1 l, fA xy.1 l))
        ≤ ∑ xy, (P₀ xy).toReal * (2 * dist (KX xy.1) (KY xy.2)) := by
          refine Finset.sum_le_sum fun xy _ ↦
            mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine (dist_map_map_le (shared F) _ _).trans ?_
          have hsub : {l | (fA xy.1 l, fB xy.2 l) ≠ (fA xy.1 l, fA xy.1 l)} ⊆
              {l | sample F (.inl xy.1) l ≠ sample F (.inr xy.2) l} := by
            intro l hl hEq
            exact hl (by simp [fA, fB, hEq])
          exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans
            (disagree_le (P := F) (.inl xy.1) (.inr xy.2))
      _ = 2 * dist KA KB := by
          rw [dist_bind_pair, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xy _ ↦ by ring
      _ ≤ 2 * (ε₁ + ε₂) := by linarith
  -- Symmetric bound through `KB.map diag`.
  have hOutB : dist Out (KB.map fun z ↦ (z.1, (z.2, z.2))) ≤ 2 * (ε₁ + ε₂) := by
    have hdiagB : KB.map (fun z ↦ (z.1, (z.2, z.2))) =
        P₀.bind fun xy ↦ (shared F).map fun l ↦ (xy, (fB xy.2 l, fB xy.2 l)) := by
      simp only [KB, withKernel, PMF.map_bind]
      congr 1 with xy
      have hmapB : (shared F).map (fB xy.2) = KY xy.2 := map_sample (P := F) (.inr xy.2)
      rw [← hmapB, PMF.map_comp, PMF.map_comp]
      rfl
    have hstep1 : dist Out (KB.map fun z ↦ (z.1, (z.2, z.2))) =
        ∑ xy, (P₀ xy).toReal *
          dist ((shared F).map fun l ↦ (fA xy.1 l, fB xy.2 l))
            ((shared F).map fun l ↦ (fB xy.2 l, fB xy.2 l)) := by
      rw [hdiagB]
      have hL : Out = P₀.bind fun xy ↦
          ((shared F).map fun l ↦ (fA xy.1 l, fB xy.2 l)).map (xy, ·) := by
        simp only [Out, PMF.map_comp, Function.comp_def]
      have hR : (P₀.bind fun xy ↦ (shared F).map fun l ↦ (xy, (fB xy.2 l, fB xy.2 l))) =
          P₀.bind fun xy ↦
            ((shared F).map fun l ↦ (fB xy.2 l, fB xy.2 l)).map (xy, ·) := by
        simp only [PMF.map_comp, Function.comp_def]
      rw [hL, hR, dist_bind_pair]
    rw [hstep1]
    calc ∑ xy, (P₀ xy).toReal *
            dist ((shared F).map fun l ↦ (fA xy.1 l, fB xy.2 l))
              ((shared F).map fun l ↦ (fB xy.2 l, fB xy.2 l))
        ≤ ∑ xy, (P₀ xy).toReal * (2 * dist (KX xy.1) (KY xy.2)) := by
          refine Finset.sum_le_sum fun xy _ ↦
            mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine (dist_map_map_le (shared F) _ _).trans ?_
          have hsub : {l | (fA xy.1 l, fB xy.2 l) ≠ (fB xy.2 l, fB xy.2 l)} ⊆
              {l | sample F (.inl xy.1) l ≠ sample F (.inr xy.2) l} := by
            intro l hl hEq
            exact hl (by simp [fA, fB, hEq])
          exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans
            (disagree_le (P := F) (.inl xy.1) (.inr xy.2))
      _ = 2 * dist KA KB := by
          rw [dist_bind_pair, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xy _ ↦ by ring
      _ ≤ 2 * (ε₁ + ε₂) := by linarith
  have h1' : dist Out Tgt ≤ 3 * ε₁ + 2 * ε₂ := by
    have hAT : dist (KA.map fun z ↦ (z.1, (z.2, z.2))) Tgt ≤ ε₁ :=
      (dist_map_le KA J _).trans (dist_comm KA J ▸ h₁)
    linarith [dist_triangle Out (KA.map fun z ↦ (z.1, (z.2, z.2))) Tgt]
  have h2' : dist Out Tgt ≤ 2 * ε₁ + 3 * ε₂ := by
    have hBT : dist (KB.map fun z ↦ (z.1, (z.2, z.2))) Tgt ≤ ε₂ :=
      (dist_map_le KB J _).trans (dist_comm KB J ▸ h₂)
    linarith [dist_triangle Out (KB.map fun z ↦ (z.1, (z.2, z.2))) Tgt]
  rcases le_total ε₁ ε₂ with hle | hle
  · rw [min_eq_left hle]; linarith
  · rw [min_eq_right hle]; linarith

/-- **Corollary 5.3**: if `‖P_{SXY} - P_{X₀ Y₀} P_{S | X}‖ ≤ ε₁` and
`‖P_{SXY} - P_{X₀ Y₀} P_{S | Y}‖ ≤ ε₂`, then `(X₀, Y₀)` is `(1 - 3 ε₁ - 2 ε₂)`-embeddable
in `(X S, Y S)`. -/
theorem corollary_5_3 {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (J : PMF ((X × Y) × S)) (P₀ : PMF (X × Y)) {ε₁ ε₂ : ℝ}
    (h₁ : dist J (withKernel P₀ fun xy ↦ condX J xy.1) ≤ ε₁)
    (h₂ : dist J (withKernel P₀ fun xy ↦ condY J xy.2) ≤ ε₂) :
    IsEmbeddable P₀ (J.map fun z ↦ (z.1, (z.2, z.2))) (3 * ε₁ + 2 * ε₂) :=
  (corollary_5_3_symm J P₀ h₁ h₂).mono (by linarith [min_le_left ε₁ ε₂])

/-- Helper: marginalizing the third coordinate of a Markov chain `S ↔ T ↔ (U × V)` yields
`S ↔ T ↔ U`. -/
theorem IsMarkovChain.map_right {S T U V : Type*} {P : PMF (S × T × (U × V))}
    (h : IsMarkovChain P) :
    IsMarkovChain (P.map fun (s, t, u, _) ↦ (s, t, u)) := by
  rw [isMarkovChain_iff_mul] at h ⊢
  intro s t u
  have hL : (P.map fun (s, t, u, _) ↦ (s, t, u)) (s, t, u) = ∑' v, P (s, t, (u, v)) := by
    classical
    rw [PMF.map_apply, tsum_prod', tsum_eq_single s]
    · rw [tsum_prod', tsum_eq_single t]
      · rw [tsum_prod', tsum_eq_single u]
        · simp
        · intro u' hu'
          exact tsum_eq_zero_iff.mpr fun v ↦ by simp [Ne.symm hu']
      · intro t' ht'
        exact tsum_eq_zero_iff.mpr fun uv ↦ by simp [Ne.symm ht']
    · intro s' hs'
      exact tsum_eq_zero_iff.mpr fun tuv ↦ by simp [Ne.symm hs']
  have hT : ((P.map fun (s, t, u, _) ↦ (s, t, u)).map fun z ↦ z.2.1) =
      P.map fun z ↦ z.2.1 := by
    rw [PMF.map_comp]; rfl
  have hTS : ((P.map fun (s, t, u, _) ↦ (s, t, u)).map fun z ↦ (z.2.1, z.1)) =
      P.map fun z ↦ (z.2.1, z.1) := by
    rw [PMF.map_comp]; rfl
  have hTU : ((P.map fun (s, t, u, _) ↦ (s, t, u)).map fun z ↦ (z.2.1, z.2.2)) (t, u) =
      ∑' v, (P.map fun z ↦ (z.2.1, z.2.2)) (t, (u, v)) := by
    classical
    have hcomp : ((P.map fun (s, t, u, _) ↦ (s, t, u)).map fun z ↦ (z.2.1, z.2.2)) =
        (P.map fun z ↦ (z.2.1, z.2.2)).map fun (t', u', _) ↦ (t', u') := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply]
    set Q := P.map fun z ↦ (z.2.1, z.2.2)
    rw [tsum_prod', tsum_eq_single t]
    · rw [tsum_prod', tsum_eq_single u]
      · simp
      · intro u' hu'; exact tsum_eq_zero_iff.mpr fun v ↦ by simp [Ne.symm hu']
    · intro t' ht'
      exact tsum_eq_zero_iff.mpr fun uv ↦ by simp [Ne.symm ht']
  rw [hL, hT, hTS, hTU, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun v ↦ h s t (u, v)

/-- **Lemma 5.4**: if `S ↔ X ↔ (Y, T)` and `(X, S) ↔ Y ↔ T`, then `(X, Y)` is `1`-embeddable
(distance `0`) in `(X S, Y T)`. -/
theorem lemma_5_4 {X Y S T : Type*} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    (P : PMF ((X × Y) × (S × T)))
    (h₁ : IsMarkovChain (P.map fun ((x, y), (s, t)) ↦ (s, x, (y, t))))
    (h₂ : IsMarkovChain (P.map fun ((x, y), (s, t)) ↦ ((x, s), y, t))) :
    IsEmbeddable (P.map Prod.fst) P 0 := by
  classical
  -- Marginalize `T` from `h₁` to get `S ↔ X ↔ Y`.
  have h₁' := h₁.map_right
  rw [PMF.map_comp] at h₁'
  rw [isMarkovChain_iff_mul] at h₁' h₂
  set KS : X → PMF S := conditionalSnd (P.map fun z ↦ (z.1.1, z.2.1))
  set KT : Y → PMF T := conditionalSnd (P.map fun z ↦ (z.1.2, z.2.2))
  -- Prove `P = P_{XY} P_{S | X} P_{T | Y}` (Equation (5.5)).
  have hfactor : P = (P.map Prod.fst).bind fun xy ↦
      (KS xy.1).bind fun s ↦ (KT xy.2).map fun t ↦ (xy, (s, t)) := by
    ext ⟨⟨x, y⟩, s, t⟩
    have hrhs : ((P.map Prod.fst).bind fun xy ↦
          (KS xy.1).bind fun s' ↦ (KT xy.2).map fun t' ↦ (xy, (s', t'))) ((x, y), (s, t)) =
        (P.map Prod.fst) (x, y) * (KS x s * KT y t) := by
      have hrew : (fun xy : X × Y ↦
            (KS xy.1).bind fun s' ↦ (KT xy.2).map fun t' ↦ (xy, (s', t'))) =
          fun xy ↦ ((KS xy.1).bind fun s' ↦ (KT xy.2).map (s', ·)).map (xy, ·) := by
        funext xy
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [hrew, Cslib.Probability.PMF.bind_map_prodMk_apply,
        Cslib.Probability.PMF.bind_map_prodMk_apply]
    rw [hrhs]
    -- Identify the marginals appearing in `h₁'` and `h₂`.
    have hP2_apply : (P.map fun ((x, y), (s, t)) ↦ ((x, s), y, t)) ((x, s), y, t) =
        P ((x, y), (s, t)) := by
      rw [PMF.map_apply, tsum_eq_single ((x, y), (s, t))]
      · simp
      · intro z hz
        rw [ite_eq_right]
        intro heq
        exact hz (Prod.ext (Prod.ext (congrArg (·.1.1) heq).symm (congrArg (·.2.1) heq).symm)
          (Prod.ext (congrArg (·.1.2) heq).symm (congrArg (·.2.2) heq).symm))
    have hP1_apply : (P.map (fun z : (X × Y) × (S × T) ↦ (z.2.1, z.1.1, z.1.2))) (s, x, y) =
        ((P.map fun ((x, y), (s, t)) ↦ ((x, s), y, t)).map fun z ↦ (z.2.1, z.1)) (y, (x, s)) := by
      rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun z ↦ ?_
      by_cases h : z.1.1 = x ∧ z.1.2 = y ∧ z.2.1 = s
      · obtain ⟨h1, h2, h3⟩ := h
        simp [h1, h2, h3]
      · have hL : ¬ (s, x, y) = (z.2.1, z.1.1, z.1.2) := fun heq ↦
          h ⟨(congrArg (·.2.1) heq).symm, (congrArg (·.2.2) heq).symm,
            (congrArg (·.1) heq).symm⟩
        have hR : ¬ (y, (x, s)) = (z.1.2, (z.1.1, z.2.1)) := fun heq ↦
          h ⟨(congrArg (·.2.1) heq).symm, (congrArg (·.1) heq).symm,
            (congrArg (·.2.2) heq).symm⟩
        simp [hL, hR]
    have hX : (P.map fun z ↦ (z.1.1, z.2.1)).map Prod.fst = P.map fun z ↦ z.1.1 := by
      rw [PMF.map_comp]; rfl
    have hY : (P.map fun z ↦ (z.1.2, z.2.2)).map Prod.fst = P.map fun z ↦ z.1.2 := by
      rw [PMF.map_comp]; rfl
    have hm1 := h₁' s x y
    have hm2 := h₂ (x, s) y t
    simp only [Function.comp_def, PMF.map_comp] at hm1 hm2
    have hPX_eq : (P.map fun z ↦ z.1.1) x = ((P.map fun z ↦ (z.1.1, z.2.1)).map Prod.fst) x := by
      rw [hX]
    have hPY_eq : (P.map fun z ↦ z.1.2) y = ((P.map fun z ↦ (z.1.2, z.2.2)).map Prod.fst) y := by
      rw [hY]
    have hKS_mul : (P.map fun z ↦ z.1.1) x * KS x s = (P.map fun z ↦ (z.1.1, z.2.1)) (x, s) := by
      rw [hPX_eq]
      exact Cslib.Probability.PMF.marginal_mul_conditionalSnd _ x s
    have hKT_mul : (P.map fun z ↦ z.1.2) y * KT y t = (P.map fun z ↦ (z.1.2, z.2.2)) (y, t) := by
      rw [hPY_eq]
      exact Cslib.Probability.PMF.marginal_mul_conditionalSnd _ y t
    -- Handle zero-marginal cases.
    by_cases hx0 : (P.map fun z ↦ z.1.1) x = 0
    · have hxy0 : (P.map Prod.fst) (x, y) = 0 := by
        have hle : (P.map Prod.fst) (x, y) ≤ (P.map fun z ↦ z.1.1) x := by
          have : (P.map fun z ↦ z.1.1) = (P.map Prod.fst).map Prod.fst := by
            rw [PMF.map_comp]; rfl
          rw [this]
          exact Cslib.Probability.PMF.le_map_apply (P.map Prod.fst) Prod.fst (x, y)
        rw [hx0, nonpos_iff_eq_zero] at hle; exact hle
      have hp0 : P ((x, y), (s, t)) = 0 := by
        have hle := Cslib.Probability.PMF.le_map_apply P Prod.fst ((x, y), (s, t))
        rw [hxy0, nonpos_iff_eq_zero] at hle; exact hle
      simp [hp0, hxy0]
    by_cases hy0 : (P.map fun z ↦ z.1.2) y = 0
    · have hxy0 : (P.map Prod.fst) (x, y) = 0 := by
        have hle : (P.map Prod.fst) (x, y) ≤ (P.map fun z ↦ z.1.2) y := by
          have : (P.map fun z ↦ z.1.2) = (P.map Prod.fst).map Prod.snd := by
            rw [PMF.map_comp]; rfl
          rw [this]
          exact Cslib.Probability.PMF.le_map_apply (P.map Prod.fst) Prod.snd (x, y)
        rw [hy0, nonpos_iff_eq_zero] at hle; exact hle
      have hp0 : P ((x, y), (s, t)) = 0 := by
        have hle := Cslib.Probability.PMF.le_map_apply P Prod.fst ((x, y), (s, t))
        rw [hxy0, nonpos_iff_eq_zero] at hle; exact hle
      simp [hp0, hxy0]
    have hx_top : (P.map fun z ↦ z.1.1) x ≠ ⊤ := PMF.apply_ne_top _ _
    have hy_top : (P.map fun z ↦ z.1.2) y ≠ ⊤ := PMF.apply_ne_top _ _
    have hprod_ne0 : (P.map fun z ↦ z.1.1) x * (P.map fun z ↦ z.1.2) y ≠ 0 :=
      mul_ne_zero hx0 hy0
    have hprod_top : (P.map fun z ↦ z.1.1) x * (P.map fun z ↦ z.1.2) y ≠ ⊤ :=
      ENNReal.mul_ne_top hx_top hy_top
    -- Show equality after multiplying both sides by `P_X(x) * P_Y(y)`.
    have hmul : P ((x, y), (s, t)) * ((P.map fun z ↦ z.1.1) x * (P.map fun z ↦ z.1.2) y) =
        ((P.map Prod.fst) (x, y) * (KS x s * KT y t)) *
          ((P.map fun z ↦ z.1.1) x * (P.map fun z ↦ z.1.2) y) := by
      have hm2' : P ((x, y), (s, t)) * (P.map fun z ↦ z.1.2) y =
          (P.map fun z ↦ (z.2.1, z.1.1, z.1.2)) (s, x, y) *
            (P.map fun z ↦ (z.1.2, z.2.2)) (y, t) := by
        rw [← hP2_apply, hP1_apply]
        simpa only [PMF.map_comp, Function.comp_def] using hm2
      have hm1' : (P.map fun z ↦ (z.2.1, z.1.1, z.1.2)) (s, x, y) * (P.map fun z ↦ z.1.1) x =
          (P.map fun z ↦ (z.1.1, z.2.1)) (x, s) * (P.map Prod.fst) (x, y) := by
        simpa only [PMF.map_comp, Function.comp_def] using hm1
      calc P ((x, y), (s, t)) * ((P.map fun z ↦ z.1.1) x * (P.map fun z ↦ z.1.2) y)
          = (P ((x, y), (s, t)) * (P.map fun z ↦ z.1.2) y) * (P.map fun z ↦ z.1.1) x := by ring
        _ = ((P.map fun z ↦ (z.2.1, z.1.1, z.1.2)) (s, x, y) * (P.map fun z ↦ z.1.1) x) *
              (P.map fun z ↦ (z.1.2, z.2.2)) (y, t) := by rw [hm2']; ring
        _ = (P.map Prod.fst) (x, y) *
              ((P.map fun z ↦ (z.1.1, z.2.1)) (x, s) *
                (P.map fun z ↦ (z.1.2, z.2.2)) (y, t)) := by rw [hm1']; ring
        _ = (P.map Prod.fst) (x, y) *
              (((P.map fun z ↦ z.1.1) x * KS x s) *
                ((P.map fun z ↦ z.1.2) y * KT y t)) := by rw [hKS_mul, hKT_mul]
        _ = _ := by ring
    exact (ENNReal.mul_left_inj hprod_ne0 hprod_top).mp
      (by simpa only [mul_comm] using hmul)
  nth_rewrite 2 [hfactor]
  exact Cslib.Probability.CorrelatedSampling.isEmbeddable_bind_prod (P.map Prod.fst) KS KT

/-! ### Section 6: Conditioning on Half-Probability Events and Markov Chains (Claims 6.1–6.3) -/

/-- **Claim 6.1**: conditioning two distributions on an event of probability `1 / 2` under both
at most doubles their statistical distance, recalling
`Cslib.Probability.CorrelatedSampling.dist_filter_le_two_mul`. -/
theorem claim_6_1 {Z : Type*} [Fintype Z] (p q : PMF Z) (E : Set Z)
    (hp : (p.toOuterMeasure E).toReal = 1 / 2) (hq : (q.toOuterMeasure E).toReal = 1 / 2)
    (hpE : ∃ a ∈ E, a ∈ p.support) (hqE : ∃ a ∈ E, a ∈ q.support) :
    dist (p.filter E hpE) (q.filter E hqE) ≤ 2 * dist p q :=
  Cslib.Probability.CorrelatedSampling.dist_filter_le_two_mul p q E hp hq hpE hqE

/-- Factorization criterion for `IsMarkovChain`: if `P(s, t, u) = f t s * g t u` for functions
`f` and `g`, then `S ↔ T ↔ U`. -/
theorem isMarkovChain_of_apply_eq_mul {S T U : Type*} (P : PMF (S × T × U))
    (f : T → S → ENNReal) (g : T → U → ENNReal)
    (hP : ∀ s t u, P (s, t, u) = f t s * g t u) :
    IsMarkovChain P := by
  classical
  rw [isMarkovChain_iff_mul]
  intro s t u
  have hT : (P.map fun z ↦ z.2.1) t = (∑' s', f t s') * (∑' u', g t u') := by
    rw [PMF.map_apply, tsum_prod']
    have hinner : ∀ s', (∑' tu : T × U, if t = tu.1 then P (s', tu) else 0) =
        f t s' * ∑' u', g t u' := fun s' ↦ by
      rw [tsum_prod', tsum_eq_single t]
      · simp only [↓reduceIte, hP, ENNReal.tsum_mul_left]
      · intro t' ht'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ht']
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right]
  have hTS : (P.map fun z ↦ (z.2.1, z.1)) (t, s) = f t s * ∑' u', g t u' := by
    rw [PMF.map_apply, tsum_prod', tsum_eq_single s]
    · rw [tsum_prod', tsum_eq_single t]
      · simp only [↓reduceIte, hP, ENNReal.tsum_mul_left]
      · intro t' ht'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ht']
    · intro s' hs'
      exact tsum_eq_zero_iff.mpr fun tu ↦ by
        rw [ite_eq_right]
        intro heq
        exact hs' (congrArg Prod.snd heq).symm
  have hTU : (P.map fun z ↦ (z.2.1, z.2.2)) (t, u) = (∑' s', f t s') * g t u := by
    rw [PMF.map_apply, tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun s' ↦ ?_
    rw [tsum_eq_single (t, u)]
    · simp [hP]
    · rintro ⟨t', u'⟩ htu; exact ite_eq_right (Ne.symm htu)
  rw [hP, hT, hTS, hTU]
  ring

/-- **Claim 6.2**: for an independent pair of distributions `P₀` on `X₀ × Y₀` and `P₁` on
`X₁ × Y₁` and arbitrary functions `f : X₀ × X₁ → U` and `g : Y₀ × Y₁ → V`,
`(X₀, X₁) ↔ (X₀, f(X₀, X₁), Y₁, g(Y₀, Y₁)) ↔ (Y₀, Y₁)`. -/
theorem claim_6_2 {X₀ Y₀ X₁ Y₁ U V : Type*}
    (P₀ : PMF (X₀ × Y₀)) (P₁ : PMF (X₁ × Y₁))
    (f : X₀ × X₁ → U) (g : Y₀ × Y₁ → V) :
    IsMarkovChain (P₀.bind fun p₀ ↦ P₁.map fun p₁ ↦
      ((p₀.1, p₁.1), (p₀.1, f (p₀.1, p₁.1), p₁.2, g (p₀.2, p₁.2)), (p₀.2, p₁.2))) := by
  classical
  let fA : X₀ × U × Y₁ × V → X₀ × X₁ → ENNReal := fun (x₀, u, y₁, _) (x₀', x₁) ↦
    if x₀' = x₀ ∧ f (x₀, x₁) = u then P₁ (x₁, y₁) else 0
  let gB : X₀ × U × Y₁ × V → Y₀ × Y₁ → ENNReal := fun (x₀, _, y₁, v) (y₀, y₁') ↦
    if y₁' = y₁ ∧ g (y₀, y₁) = v then P₀ (x₀, y₀) else 0
  refine isMarkovChain_of_apply_eq_mul _ fA gB fun ⟨x₀', x₁⟩ ⟨x₀, u, y₁, v⟩ ⟨y₀, y₁'⟩ ↦ ?_
  rw [PMF.bind_apply, tsum_eq_single (x₀', y₀)]
  · rw [PMF.map_apply, tsum_eq_single (x₁, y₁')]
    · dsimp only [fA, gB]
      by_cases h1 : x₀' = x₀ ∧ f (x₀, x₁) = u
      · obtain ⟨rfl, rfl⟩ := h1
        by_cases h2 : y₁' = y₁ ∧ g (y₀, y₁) = v
        · obtain ⟨rfl, rfl⟩ := h2
          simp [mul_comm]
        · rw [ite_eq_right, mul_zero, ite_eq_right h2, mul_zero]
          intro heq
          have hy : y₁' = y₁ := (congrArg (·.2.1.2.2.1) heq).symm
          subst hy
          exact h2 ⟨rfl, (congrArg (·.2.1.2.2.2) heq).symm⟩
      · rw [ite_eq_right, mul_zero, ite_eq_right h1, zero_mul]
        intro heq
        have hx : x₀' = x₀ := (congrArg (·.2.1.1) heq).symm
        subst hx
        exact h1 ⟨rfl, (congrArg (·.2.1.2.1) heq).symm⟩
    · intro p₁ hp₁
      rw [ite_eq_right]
      intro heq
      exact hp₁ (Prod.ext (congrArg (·.1.2) heq).symm (congrArg (·.2.2.2) heq).symm)
  · intro p₀ hp₀
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro p₁
    rw [ite_eq_right]
    intro heq
    exact hp₀ (Prod.ext (congrArg (·.1.1) heq).symm (congrArg (·.2.2.1) heq).symm)

/-- **Claim 6.3**: conditioning a Markov chain `T ↔ U ↔ V` on an event `W` (represented as a
Boolean random variable in `P : PMF ((T × U × V) × Bool)`) satisfying `W ↔ U ↔ (T, V)` preserves
the Markov chain property `T̃ ↔ Ũ ↔ Ṽ`. -/
theorem claim_6_3 {T U V : Type*} (P : PMF ((T × U × V) × Bool))
    (h₁ : IsMarkovChain (P.map Prod.fst))
    (h₂ : IsMarkovChain (P.map fun ((t, u, v), w) ↦ (w, u, (t, v))))
    (hW : ∃ z ∈ {z : (T × U × V) × Bool | z.2 = true}, z ∈ P.support) :
    IsMarkovChain ((P.filter {z | z.2 = true} hW).map Prod.fst) := by
  classical
  have h₂_T : IsMarkovChain (P.map fun ((t, u, _), w) ↦ (w, u, t)) := by
    simpa only [PMF.map_comp, Function.comp_def] using h₂.map_right
  have h₂_swap : IsMarkovChain (P.map fun ((t, u, v), w) ↦ (w, u, (v, t))) := by
    have hsw : (P.map fun ((t, u, v), w) ↦ (w, u, (v, t))) =
        (P.map fun ((t, u, v), w) ↦ (w, u, (t, v))).map fun (w, u, tv) ↦ (w, u, tv.swap) := by
      rw [PMF.map_comp]; rfl
    rw [hsw, isMarkovChain_iff_mul]
    rw [isMarkovChain_iff_mul] at h₂
    intro w u ⟨v, t⟩
    set Q := P.map fun ((t, u, v), w) ↦ (w, u, (t, v))
    have hA : (Q.map fun (w, u, tv) ↦ (w, u, tv.swap)) (w, u, (v, t)) = Q (w, u, (t, v)) := by
      rw [PMF.map_apply, tsum_eq_single (w, u, (t, v))]
      · simp
      · intro z hz
        rw [ite_eq_right]
        intro heq
        exact hz (Prod.ext (congrArg (·.1) heq).symm
          (Prod.ext (congrArg (·.2.1) heq).symm
            (Prod.ext (congrArg (·.2.2.2) heq).symm (congrArg (·.2.2.1) heq).symm)))
    have hB : ((Q.map fun (w, u, tv) ↦ (w, u, tv.swap)).map fun z ↦ z.2.1) =
        Q.map fun z ↦ z.2.1 := by rw [PMF.map_comp]; rfl
    have hC : ((Q.map fun (w, u, tv) ↦ (w, u, tv.swap)).map fun z ↦ (z.2.1, z.1)) =
        Q.map fun z ↦ (z.2.1, z.1) := by rw [PMF.map_comp]; rfl
    have hD : ((Q.map fun (w, u, tv) ↦ (w, u, tv.swap)).map fun z ↦ (z.2.1, z.2.2)) (u, (v, t)) =
        (Q.map fun z ↦ (z.2.1, z.2.2)) (u, (t, v)) := by
      rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ⟨w', u', t', v'⟩ ↦ ?_
      by_cases h : u' = u ∧ t' = t ∧ v' = v
      · obtain ⟨rfl, rfl, rfl⟩ := h; simp
      · have hL : ¬ (u, (v, t)) = (u', (v', t')) := fun heq ↦
          h ⟨(congrArg (·.1) heq).symm, (congrArg (·.2.2) heq).symm,
            (congrArg (·.2.1) heq).symm⟩
        have hR : ¬ (u, (t, v)) = (u', (t', v')) := fun heq ↦
          h ⟨(congrArg (·.1) heq).symm, (congrArg (·.2.1) heq).symm,
            (congrArg (·.2.2) heq).symm⟩
        simp [hL, hR]
    rw [hA, hB, hC, hD]
    exact h₂ w u (t, v)
  have h₂_V : IsMarkovChain (P.map fun ((_, u, v), w) ↦ (w, u, v)) := by
    simpa only [PMF.map_comp, Function.comp_def] using h₂_swap.map_right
  rw [isMarkovChain_iff_mul] at h₁ h₂ h₂_T h₂_V ⊢
  intro t u v
  set E : Set ((T × U × V) × Bool) := {z | z.2 = true}
  set c := (P.toOuterMeasure E)⁻¹
  have hfil : ∀ z, P.filter E hW z = (if z.2 = true then P z else 0) * c := fun z ↦ by
    rw [PMF.filter_apply, Set.indicator_apply, ← PMF.toOuterMeasure_apply]
    rfl
  -- Compute conditioned marginals in terms of unconditioned masses times `c`.
  have hQ_apply : ((P.filter E hW).map Prod.fst) (t, u, v) = P ((t, u, v), true) * c := by
    rw [PMF.map_apply, tsum_prod', tsum_eq_single (t, u, v)]
    · rw [tsum_eq_single true]
      · simp [hfil]
      · intro b hb
        have hb' : b = false := by cases b <;> simp_all
        simp [hb', hfil]
    · intro x hx; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hx]
  have hQ_U : (((P.filter E hW).map Prod.fst).map fun z ↦ z.2.1) u =
      (P.map fun z ↦ (z.1.2.1, z.2)) (u, true) * c := by
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun z ↦ ?_
    rw [hfil]
    by_cases h : z.1.2.1 = u ∧ z.2 = true
    · obtain ⟨h1, h2⟩ := h; simp [h1, h2]
    · by_cases h2 : z.2 = true
      · have h1 : z.1.2.1 ≠ u := fun heq ↦ h ⟨heq, h2⟩
        simp [Ne.symm h1, h2]
      · simp [h2]
  have hQ_UT : (((P.filter E hW).map Prod.fst).map fun z ↦ (z.2.1, z.1)) (u, t) =
      (P.map fun z ↦ (z.2, z.1.2.1, z.1.1)) (true, u, t) * c := by
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ⟨⟨t', u', v'⟩, b⟩ ↦ ?_
    rw [hfil]
    by_cases h : u' = u ∧ t' = t ∧ b = true
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · by_cases h3 : b = true
      · have hne : ¬ (u, t) = (u', t') := fun heq ↦
          h ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm, h3⟩
        simp [hne, h3]
      · simp [h3]
  have hQ_UV : (((P.filter E hW).map Prod.fst).map fun z ↦ (z.2.1, z.2.2)) (u, v) =
      (P.map fun z ↦ (z.2, z.1.2.1, z.1.2.2)) (true, u, v) * c := by
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ⟨⟨t', u', v'⟩, b⟩ ↦ ?_
    rw [hfil]
    by_cases h : u' = u ∧ v' = v ∧ b = true
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · by_cases h3 : b = true
      · have hne : ¬ (u, v) = (u', v') := fun heq ↦
          h ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm, h3⟩
        simp [hne, h3]
      · simp [h3]
  rw [hQ_apply, hQ_U, hQ_UT, hQ_UV]
  -- Extract the four unconditioned Markov identities at `(true, u, t, v)`.
  set pU := (P.map fun z ↦ z.1.2.1) u
  set pUW := (P.map fun z ↦ (z.1.2.1, z.2)) (u, true)
  set pUT := (P.map fun z ↦ (z.1.2.1, z.1.1)) (u, t)
  set pUV := (P.map fun z ↦ (z.1.2.1, z.1.2.2)) (u, v)
  set pTUV := (P.map Prod.fst) (t, u, v)
  set pUTW := (P.map fun z ↦ (z.2, z.1.2.1, z.1.1)) (true, u, t)
  set pUVW := (P.map fun z ↦ (z.2, z.1.2.1, z.1.2.2)) (true, u, v)
  have hm1 : pTUV * pU = pUT * pUV := by
    simpa only [pTUV, pU, pUT, pUV, PMF.map_comp, Function.comp_def] using h₁ t u v
  have hm2 : P ((t, u, v), true) * pU = pUW * pTUV := by
    have h := h₂ true u (t, v)
    simp only [PMF.map_comp, Function.comp_def] at h
    have hL : (P.map fun ((t, u, v), w) ↦ (w, u, (t, v))) (true, u, (t, v)) =
        P ((t, u, v), true) := by
      rw [PMF.map_apply, tsum_eq_single ((t, u, v), true)]
      · simp
      · intro z hz
        rw [ite_eq_right]
        intro heq
        exact hz (Prod.ext (Prod.ext (congrArg (·.2.2.1) heq).symm
          (Prod.ext (congrArg (·.2.1) heq).symm (congrArg (·.2.2.2) heq).symm))
          (congrArg (·.1) heq).symm)
    have hR : (P.map fun z : (T × U × V) × Bool ↦ (z.1.2.1, (z.1.1, z.1.2.2))) (u, (t, v)) =
        pTUV := by
      dsimp only [pTUV]
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ⟨⟨t', u', v'⟩, b⟩ ↦ ?_
      by_cases h : t' = t ∧ u' = u ∧ v' = v
      · obtain ⟨rfl, rfl, rfl⟩ := h; simp
      · have hL' : ¬ (u, (t, v)) = (u', (t', v')) := fun heq ↦
          h ⟨(congrArg (·.2.1) heq).symm, (congrArg (·.1) heq).symm,
            (congrArg (·.2.2) heq).symm⟩
        have hR' : ¬ (t, u, v) = (t', u', v') := fun heq ↦
          h ⟨(congrArg (·.1) heq).symm, (congrArg (·.2.1) heq).symm,
            (congrArg (·.2.2) heq).symm⟩
        simp [hL', hR']
    rw [hL, hR] at h
    exact h
  have hmT : pUTW * pU = pUW * pUT := by
    simpa only [pUTW, pU, pUW, pUT, PMF.map_comp, Function.comp_def] using h₂_T true u t
  have hmV : pUVW * pU = pUW * pUV := by
    simpa only [pUVW, pU, pUW, pUV, PMF.map_comp, Function.comp_def] using h₂_V true u v
  by_cases hpU0 : pU = 0
  · have hUW0 : pUW = 0 := by
      have hle : pUW ≤ pU := by
        have : (P.map fun z ↦ z.1.2.1) = (P.map fun z ↦ (z.1.2.1, z.2)).map Prod.fst := by
          rw [PMF.map_comp]; rfl
        dsimp only [pUW, pU]; rw [this]
        exact Cslib.Probability.PMF.le_map_apply _ Prod.fst (u, true)
      rw [hpU0, nonpos_iff_eq_zero] at hle; exact hle
    have hUTW0 : pUTW = 0 := by
      have hle : pUTW ≤ pU := by
        have : (P.map fun z ↦ z.1.2.1) =
            (P.map fun z ↦ (z.2, z.1.2.1, z.1.1)).map fun z ↦ z.2.1 := by
          rw [PMF.map_comp]; rfl
        dsimp only [pUTW, pU]; rw [this]
        exact Cslib.Probability.PMF.le_map_apply _ (fun z ↦ z.2.1) (true, u, t)
      rw [hpU0, nonpos_iff_eq_zero] at hle; exact hle
    simp [hUW0, hUTW0]
  have hpU_top : pU ≠ ⊤ := PMF.apply_ne_top _ _
  have hpU2_ne0 : pU * pU ≠ 0 := mul_ne_zero hpU0 hpU0
  have hpU2_top : pU * pU ≠ ⊤ := ENNReal.mul_ne_top hpU_top hpU_top
  have hmul : (P ((t, u, v), true) * c * (pUW * c)) * (pU * pU) =
      (pUTW * c * (pUVW * c)) * (pU * pU) := by
    calc (P ((t, u, v), true) * c * (pUW * c)) * (pU * pU)
        = (P ((t, u, v), true) * pU) * pU * pUW * (c * c) := by ring
      _ = (pUW * pTUV) * pU * pUW * (c * c) := by rw [hm2]
      _ = (pTUV * pU) * pUW * pUW * (c * c) := by ring
      _ = (pUT * pUV) * pUW * pUW * (c * c) := by rw [hm1]
      _ = (pUW * pUT) * (pUW * pUV) * (c * c) := by ring
      _ = (pUTW * pU) * (pUVW * pU) * (c * c) := by rw [hmT, hmV]
      _ = _ := by ring
  exact (ENNReal.mul_left_inj hpU2_ne0 hpU2_top).mp (by simpa only [mul_comm] using hmul)

end Papers.toc_v005a008
