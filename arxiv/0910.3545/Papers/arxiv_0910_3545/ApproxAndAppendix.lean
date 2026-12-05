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
public import Papers.arxiv_0910_3545.SpecialGraphs
public import Papers.arxiv_0910_3545.FourNodeExample
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

/-!
# Cover-Time Pairwise Approximation, Exact Special Cases, and Appendix Analysis

Formalization of Section 3 and the Appendix of `arXiv:0910.3545v1` ("Random walks on networks:
cumulative distribution of cover time", N. Zlatanov & L. Kocarev) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-0910.3545».pairIntersectionProb`, `Papers.«arxiv-0910.3545».chainApproxProb`,
  `Papers.«arxiv-0910.3545».kesslerSchiffUnionApprox`,
  `Papers.«arxiv-0910.3545».fullPairApproxProb`: pairwise intersection probability, adjacent-chain
  cover approximation, Kessler--Schiff union approximation, and full-pair intersection
  approximation.
* `Papers.«arxiv-0910.3545».kesslerSchiff_deMorgan_complement_eq`,
  `Papers.«arxiv-0910.3545».kesslerSchiff_measure_iInter_eq_one_sub_iUnion`,
  `Papers.«arxiv-0910.3545».kesslerSchiff_deMorgan_derivation`: De Morgan complement derivation of
  the full-pair approximation from the Kessler--Schiff union formula.
* `Papers.«arxiv-0910.3545».chainApproxProb_eq_of_iIndepSet`,
  `Papers.«arxiv-0910.3545».fullPairApproxProb_eq_of_iIndepSet`,
  `Papers.«arxiv-0910.3545».chainApproxProb_eq_of_nested_desc_ae`,
  `Papers.«arxiv-0910.3545».chainApproxProb_eq_of_nested_desc`,
  `Papers.«arxiv-0910.3545».chainApproxProb_eq_of_nested_asc_ae`,
  `Papers.«arxiv-0910.3545».chainApproxProb_eq_of_nested_asc`: exactness of the chain
  approximation for mutually independent events and for nested descending/ascending chains.
* `Papers.«arxiv-0910.3545».pathGraph_hittingEvent_pos`,
  `Papers.«arxiv-0910.3545».pathGraph_hittingEvent_prefix_inter`,
  `Papers.«arxiv-0910.3545».pathGraph_hittingEvent_suffix_inter`,
  `Papers.«arxiv-0910.3545».pathGraph_chainApprox_start_zero_eq`,
  `Papers.«arxiv-0910.3545».pathGraph_chainApprox_nonstart_zero_eq`,
  `Papers.«arxiv-0910.3545».pathGraph_chainApprox_start_last_eq`,
  `Papers.«arxiv-0910.3545».pathGraph_chainApprox_nonstart_last_eq`: path-graph hitting
  positivity, prefix/suffix reduction, and exactness when starting at either endpoint.
* `Papers.«arxiv-0910.3545».fullPairApproxProb_of_nested_desc`,
  `Papers.«arxiv-0910.3545».fullPairApproxProb_gt_one_witness`,
  `Papers.«arxiv-0910.3545».chainApprox_subset_of_last_not_exact_counterexample`: Appendix
  nested-event blowup formula, witness exceeding `1`, and counterexample to the Appendix
  subset-of-last claim.
* Joint non-vacuity witnesses for `diamondGraph`, `completeGraph (Fin 3)`, `cycleGraph 5`,
  `pathGraph 4`, and positive cover probabilities on `completeGraph (Fin 3)` and `pathGraph 3`.

## Source correspondence

* `cov-time-final.tex:501-525` (Section III, Eqs. (5)–(6)):
  adjacent-chain approximation, independence and path-graph endpoint exactness, and middle-node
  prefix/suffix reduction.
* `cov-time-final.tex:614-659` (Appendix, Eqs. (7)–(12)): Kessler--Schiff De Morgan
  derivation, nested-chain blowup of the full-pair approximation above `1`, and exactness claims.

## Formalization notes

* `cov-time-final.tex:657-658`: the Appendix asserts that the chain approximation is exact
  whenever `E_i ⊆ E_n` for `i = 1, ..., n - 1` (requiring only containment in the last event rather
  than full nested inclusion `E_i ⊆ E_{i+1}` or `E_{i+1} ⊆ E_i`). Disproved in
  `chainApprox_subset_of_last_not_exact_counterexample` (`1 / 3 ≠ 1 / 4`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_0910_3545

section Definitions

/-- Pairwise intersection probability expressed via marginal and union probabilities:
`P(A ∩ B) = P(A) + P(B) - P(A ∪ B)`. -/
noncomputable def pairIntersectionProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) : ℝ :=
  μ.real A + μ.real B - μ.real (A ∪ B)

lemma pairIntersectionProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    pairIntersectionProb μ = fun A B ↦ μ.real A + μ.real B - μ.real (A ∪ B) := by
  rfl

@[simp, grind =]
lemma pairIntersectionProb_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) :
    pairIntersectionProb μ A B = μ.real A + μ.real B - μ.real (A ∪ B) := by
  rfl

/-- Inclusion-exclusion equality `pairIntersectionProb μ A B = μ.real (A ∩ B)` for a finite measure
when `B` is measurable (in particular whenever both `A` and `B` are measurable). -/
theorem pairIntersectionProb_eq_inter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    pairIntersectionProb μ A B = μ.real (A ∩ B) := by
  rw [pairIntersectionProb_apply, ← measureReal_union_add_inter (s := A) hB]
  ring

/-- Adjacent-chain pairwise approximation of the intersection probability `P(⋂ i, E i)`:
`(∏ i, P(E i)) * ∏ i < n - 1, P(E i ∩ E (i + 1)) / (P(E i) * P(E (i + 1)))`. -/
noncomputable def chainApproxProb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (E : Fin n → Set Ω) : ℝ :=
  (∏ i : Fin n, μ.real (E i)) *
    ∏ i : Fin (n - 1),
      μ.real (E ⟨i.val, by omega⟩ ∩ E ⟨i.val + 1, by omega⟩) /
        (μ.real (E ⟨i.val, by omega⟩) * μ.real (E ⟨i.val + 1, by omega⟩))

lemma chainApproxProb_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω) :
    chainApproxProb (n := n) μ = fun E ↦
      (∏ i : Fin n, μ.real (E i)) *
        ∏ i : Fin (n - 1),
          μ.real (E ⟨i.val, by omega⟩ ∩ E ⟨i.val + 1, by omega⟩) /
            (μ.real (E ⟨i.val, by omega⟩) * μ.real (E ⟨i.val + 1, by omega⟩)) := by
  rfl

lemma chainApproxProb_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (E : Fin n → Set Ω) :
    chainApproxProb μ E =
      (∏ i : Fin n, μ.real (E i)) *
        ∏ i : Fin (n - 1),
          μ.real (E ⟨i.val, by omega⟩ ∩ E ⟨i.val + 1, by omega⟩) /
            (μ.real (E ⟨i.val, by omega⟩) * μ.real (E ⟨i.val + 1, by omega⟩)) := by
  rfl

@[simp, grind =]
lemma chainApproxProb_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Fin 0 → Set Ω) :
    chainApproxProb μ E = 1 := by
  simp [chainApproxProb_apply]

@[simp, grind =]
lemma chainApproxProb_succ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (E : Fin (n + 1) → Set Ω) :
    chainApproxProb μ E =
      (∏ i : Fin (n + 1), μ.real (E i)) *
        ∏ i : Fin n,
          μ.real (E i.castSucc ∩ E i.succ) / (μ.real (E i.castSucc) * μ.real (E i.succ)) := by
  rfl

/-- Equivalent formulation of `chainApproxProb` expressing each pairwise intersection probability
via `pairIntersectionProb`. -/
theorem chainApproxProb_eq_pairIntersectionProb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Fin n → Set Ω} (hE : ∀ i, MeasurableSet (E i)) :
    chainApproxProb μ E =
      (∏ i : Fin n, μ.real (E i)) *
        ∏ i : Fin (n - 1),
          pairIntersectionProb μ (E ⟨i.val, by omega⟩) (E ⟨i.val + 1, by omega⟩) /
            (μ.real (E ⟨i.val, by omega⟩) * μ.real (E ⟨i.val + 1, by omega⟩)) := by
  rw [chainApproxProb_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pairIntersectionProb_eq_inter μ (hE ⟨i.val + 1, by omega⟩)]

/-- Kessler--Schiff pairwise union approximation of `P(⋃ i, A i)`:
`1 - (∏ i, P((A i)ᶜ)) * ∏ i < j, P((A i)ᶜ ∩ (A j)ᶜ) / (P((A i)ᶜ) * P((A j)ᶜ))`. -/
noncomputable def kesslerSchiffUnionApprox {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Fin n → Set Ω) : ℝ :=
  1 - (∏ i : Fin n, μ.real (A i)ᶜ) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      μ.real ((A i)ᶜ ∩ (A j)ᶜ) / (μ.real (A i)ᶜ * μ.real (A j)ᶜ)

lemma kesslerSchiffUnionApprox_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω) :
    kesslerSchiffUnionApprox (n := n) μ = fun A ↦
      1 - (∏ i : Fin n, μ.real (A i)ᶜ) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          μ.real ((A i)ᶜ ∩ (A j)ᶜ) / (μ.real (A i)ᶜ * μ.real (A j)ᶜ) := by
  rfl

lemma kesslerSchiffUnionApprox_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Fin n → Set Ω) :
    kesslerSchiffUnionApprox μ A =
      1 - (∏ i : Fin n, μ.real (A i)ᶜ) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          μ.real ((A i)ᶜ ∩ (A j)ᶜ) / (μ.real (A i)ᶜ * μ.real (A j)ᶜ) := by
  rfl

@[simp, grind =]
lemma kesslerSchiffUnionApprox_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Fin 0 → Set Ω) :
    kesslerSchiffUnionApprox μ A = 0 := by
  simp [kesslerSchiffUnionApprox_apply]

/-- Full-pair intersection approximation of `P(⋂ i, A i)`:
`(∏ i, P(A i)) * ∏ i < j, P(A i ∩ A j) / (P(A i) * P(A j))`. -/
noncomputable def fullPairApproxProb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Fin n → Set Ω) : ℝ :=
  (∏ i : Fin n, μ.real (A i)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      μ.real (A i ∩ A j) / (μ.real (A i) * μ.real (A j))

lemma fullPairApproxProb_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω) :
    fullPairApproxProb (n := n) μ = fun A ↦
      (∏ i : Fin n, μ.real (A i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          μ.real (A i ∩ A j) / (μ.real (A i) * μ.real (A j)) := by
  rfl

lemma fullPairApproxProb_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Fin n → Set Ω) :
    fullPairApproxProb μ A =
      (∏ i : Fin n, μ.real (A i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          μ.real (A i ∩ A j) / (μ.real (A i) * μ.real (A j)) := by
  rfl

@[simp, grind =]
lemma fullPairApproxProb_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Fin 0 → Set Ω) :
    fullPairApproxProb μ A = 1 := by
  simp [fullPairApproxProb_apply]

private lemma finset_Ioi_zero_eq_image_succ (n : ℕ) :
    Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.image Fin.succ := by
  ext j
  simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hj
    refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
    simp only [Fin.val_succ]
    have hpos : 0 < j.val := hj
    omega
  · rintro ⟨k, rfl⟩
    exact Fin.succ_pos k

private lemma finset_Ioi_succ_eq_image_succ {n : ℕ} (i : Fin n) :
    Finset.Ioi i.succ = (Finset.Ioi i).image Fin.succ := by
  ext j
  simp only [Finset.mem_Ioi, Finset.mem_image]
  constructor
  · intro hj
    have hlt : i.val + 1 < j.val := hj
    refine ⟨⟨j.val - 1, by omega⟩, ?_, Fin.ext ?_⟩
    · change i.val < j.val - 1
      omega
    · simp only [Fin.val_succ]
      omega
  · rintro ⟨k, hk, rfl⟩
    exact Fin.succ_lt_succ_iff.mpr hk

private lemma prod_fin_succ_Ioi {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, g i j) =
      (∏ j : Fin n, g 0 j.succ) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i.succ j.succ := by
  rw [Fin.prod_univ_succ, finset_Ioi_zero_eq_image_succ,
    Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [finset_Ioi_succ_eq_image_succ, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]

/-- Inductive step for `fullPairApproxProb` peeling off index `0`. -/
lemma fullPairApproxProb_succ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Fin (n + 1) → Set Ω) :
    fullPairApproxProb μ A =
      μ.real (A 0) *
        (∏ j : Fin n, μ.real (A 0 ∩ A j.succ) / (μ.real (A 0) * μ.real (A j.succ))) *
        fullPairApproxProb μ (fun i : Fin n ↦ A i.succ) := by
  rw [fullPairApproxProb_apply, fullPairApproxProb_apply, Fin.prod_univ_succ, prod_fin_succ_Ioi]
  ring

/-- Inductive step for `kesslerSchiffUnionApprox` peeling off index `0`. -/
lemma kesslerSchiffUnionApprox_succ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Fin (n + 1) → Set Ω) :
    kesslerSchiffUnionApprox μ A =
      1 - μ.real (A 0)ᶜ *
        (∏ j : Fin n,
          μ.real ((A 0)ᶜ ∩ (A j.succ)ᶜ) / (μ.real (A 0)ᶜ * μ.real (A j.succ)ᶜ)) *
        (1 - kesslerSchiffUnionApprox μ (fun i : Fin n ↦ A i.succ)) := by
  rw [kesslerSchiffUnionApprox_apply, kesslerSchiffUnionApprox_apply, Fin.prod_univ_succ,
    prod_fin_succ_Ioi]
  ring

/-- Equivalent formulation of `fullPairApproxProb` expressing each pairwise intersection probability
via `pairIntersectionProb`. -/
theorem fullPairApproxProb_eq_pairIntersectionProb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] {A : Fin n → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    fullPairApproxProb μ A =
      (∏ i : Fin n, μ.real (A i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          pairIntersectionProb μ (A i) (A j) / (μ.real (A i) * μ.real (A j)) := by
  rw [fullPairApproxProb_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pairIntersectionProb_eq_inter μ (hA j)]

end Definitions

section DeMorganDerivation

/-- De Morgan complement identity relating the union of complements to the complement of the
intersection. -/
theorem kesslerSchiff_deMorgan_complement_eq {Ω ι : Type*} (A : ι → Set Ω) :
    (⋃ i, (A i)ᶜ) = (⋂ i, A i)ᶜ :=
  (Set.compl_iInter A).symm

/-- Probability identity `P(⋂ i, A i) = 1 - P(⋃ i, (A i)ᶜ)` used in the De Morgan reduction of
the Kessler--Schiff approximation. -/
theorem kesslerSchiff_measure_iInter_eq_one_sub_iUnion {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] (μ : Measure Ω) [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    μ.real (⋂ i, A i) = 1 - μ.real (⋃ i, (A i)ᶜ) := by
  rw [kesslerSchiff_deMorgan_complement_eq, probReal_compl_eq_one_sub (MeasurableSet.iInter hA)]
  ring

/-- Exact algebraic equivalence deriving `fullPairApproxProb` from `kesslerSchiffUnionApprox`
applied to the complemented family `fun i ↦ (A i)ᶜ`. -/
theorem kesslerSchiff_deMorgan_derivation {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Fin n → Set Ω) :
    1 - kesslerSchiffUnionApprox μ (fun i ↦ (A i)ᶜ) = fullPairApproxProb μ A := by
  rw [kesslerSchiffUnionApprox_apply, fullPairApproxProb_apply]
  simp only [compl_compl, sub_sub_cancel]

end DeMorganDerivation

section ExactSpecialCases

private lemma iIndepSet_measureReal_iInter {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) {E : Fin n → Set Ω} (h_indep : iIndepSet E μ) :
    μ.real (⋂ i, E i) = ∏ i : Fin n, μ.real (E i) := by
  have hInterSet : (⋂ i : Fin n, E i) = ⋂ i ∈ (Finset.univ : Finset (Fin n)), E i := by
    ext x; simp
  rw [hInterSet, Measure.real_def, h_indep.meas_biInter Finset.univ, ENNReal.toReal_prod]
  simp only [Measure.real_def]

/-- Exactness of the adjacent-chain approximation when the events are mutually independent. -/
theorem chainApproxProb_eq_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) {E : Fin n → Set Ω} (h_indep : iIndepSet E μ) :
    chainApproxProb μ E = μ.real (⋂ i, E i) := by
  rw [iIndepSet_measureReal_iInter μ h_indep, chainApproxProb_apply]
  by_cases hzero : ∃ i₀ : Fin n, μ.real (E i₀) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, zero_mul]
  · push Not at hzero
    have hprod : (∏ i : Fin (n - 1),
        μ.real (E ⟨i.val, by omega⟩ ∩ E ⟨i.val + 1, by omega⟩) /
          (μ.real (E ⟨i.val, by omega⟩) * μ.real (E ⟨i.val + 1, by omega⟩))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi := i.isLt
      have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have hpair : E ⟨i.val, by omega⟩ ∩ E ⟨i.val + 1, by omega⟩ =
          ⋂ k ∈ ({⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩} : Finset (Fin n)), E k := by
        ext x; simp
      have hij : μ.real (E ⟨i.val, by omega⟩ ∩ E ⟨i.val + 1, by omega⟩) =
          μ.real (E ⟨i.val, by omega⟩) * μ.real (E ⟨i.val + 1, by omega⟩) := by
        rw [hpair, Measure.real_def, h_indep.meas_biInter, Finset.prod_pair hne,
          ENNReal.toReal_mul, Measure.real_def, Measure.real_def]
      rw [hij, div_self (mul_ne_zero (hzero _) (hzero _))]
    rw [hprod, mul_one]

/-- Exactness of the full-pair approximation when the events are mutually independent. -/
theorem fullPairApproxProb_eq_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) {E : Fin n → Set Ω} (h_indep : iIndepSet E μ) :
    fullPairApproxProb μ E = μ.real (⋂ i, E i) := by
  rw [iIndepSet_measureReal_iInter μ h_indep, fullPairApproxProb_apply]
  by_cases hzero : ∃ i₀ : Fin n, μ.real (E i₀) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, zero_mul]
  · push Not at hzero
    have hprod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        μ.real (E i ∩ E j) / (μ.real (E i) * μ.real (E j))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      have hpair : E i ∩ E j = ⋂ k ∈ ({i, j} : Finset (Fin n)), E k := by
        ext x; simp
      have hmul : μ.real (E i ∩ E j) = μ.real (E i) * μ.real (E j) := by
        rw [hpair, Measure.real_def, h_indep.meas_biInter, Finset.prod_pair hij,
          ENNReal.toReal_mul, Measure.real_def, Measure.real_def]
      rw [hmul, div_self (mul_ne_zero (hzero i) (hzero j))]
    rw [hprod, mul_one]

private lemma ae_inter_eq_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ B → ω ∈ A) :
    (A ∩ B : Set Ω) =ᵐ[μ] B := by
  filter_upwards [h] with ω hω
  exact ⟨fun hAB ↦ hAB.2, fun hB ↦ ⟨hω hB, hB⟩⟩

private lemma measureReal_mono_ae_imp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ B → ω ∈ A) :
    μ.real B ≤ μ.real A := by
  rw [← measureReal_congr (ae_inter_eq_of_ae_imp μ h)]
  exact measureReal_mono Set.inter_subset_left

private lemma measureReal_iInter_eq_of_ae_nested {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (E : Fin n → Set Ω) (k : Fin n)
    (h : ∀ i : Fin n, ∀ᵐ ω ∂μ, ω ∈ E k → ω ∈ E i) :
    μ.real (⋂ i, E i) = μ.real (E k) := by
  refine measureReal_congr ?_
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, ω ∈ E k → ω ∈ E i := ae_all_iff.mpr h
  filter_upwards [hall] with ω hω
  exact ⟨fun hinter ↦ (Set.mem_iInter.mp hinter) k,
    fun hk ↦ Set.mem_iInter.mpr fun i ↦ hω i hk⟩

/-- Almost-everywhere descending nested-chain exactness: if `E j ⊆ E i` almost surely whenever
`i < j`, then `chainApproxProb μ E` equals both `μ.real (E ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)`
and `μ.real (⋂ i, E i)`. -/
theorem chainApproxProb_eq_of_nested_desc_ae {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) (μ : Measure Ω) [IsFiniteMeasure μ] {E : Fin n → Set Ω}
    (h_nested : ∀ i j : Fin n, i < j → ∀ᵐ ω ∂μ, ω ∈ E j → ω ∈ E i) :
    chainApproxProb μ E = μ.real (E ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
      chainApproxProb μ E = μ.real (⋂ i, E i) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    have hlast_eq : (⟨(m + 1) - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin (m + 1)) = Fin.last m := rfl
    have hlast_imp : ∀ i : Fin (m + 1), ∀ᵐ ω ∂μ, ω ∈ E (Fin.last m) → ω ∈ E i := by
      intro i
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · exact ae_of_all _ fun _ h ↦ h
      · exact h_nested i (Fin.last m) hi
    have hinter_eq : μ.real (⋂ i, E i) = μ.real (E (Fin.last m)) :=
      measureReal_iInter_eq_of_ae_nested μ E (Fin.last m) hlast_imp
    rw [hlast_eq]
    have hmain : chainApproxProb μ E = μ.real (E (Fin.last m)) := by
      rw [chainApproxProb_succ]
      by_cases hzero : μ.real (E (Fin.last m)) = 0
      · rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) hzero, zero_mul, hzero]
      · have hnonzero : ∀ i : Fin (m + 1), μ.real (E i) ≠ 0 := by
          intro i hi
          have hle := measureReal_mono_ae_imp μ (hlast_imp i)
          rw [hi] at hle
          exact hzero (le_antisymm hle measureReal_nonneg)
        have hratio : (∏ i : Fin m,
            μ.real (E i.castSucc ∩ E i.succ) / (μ.real (E i.castSucc) * μ.real (E i.succ))) =
            ∏ i : Fin m, (μ.real (E i.castSucc))⁻¹ := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hinter_step : μ.real (E i.castSucc ∩ E i.succ) = μ.real (E i.succ) :=
            measureReal_congr (ae_inter_eq_of_ae_imp μ
              (h_nested i.castSucc i.succ Fin.castSucc_lt_succ))
          rw [hinter_step]
          field_simp [hnonzero i.succ]
        rw [hratio, Fin.prod_univ_castSucc, mul_assoc, mul_comm (μ.real (E (Fin.last m))),
          ← mul_assoc, ← Finset.prod_mul_distrib]
        have hcancel : (∏ i : Fin m, μ.real (E i.castSucc) * (μ.real (E i.castSucc))⁻¹) = 1 :=
          Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hnonzero i.castSucc)
        rw [hcancel, one_mul]
    exact ⟨hmain, hmain.trans hinter_eq.symm⟩

/-- Descending nested-chain exactness: if `E j ⊆ E i` for `i < j`, then `chainApproxProb μ E`
equals both `μ.real (E ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)` and `μ.real (⋂ i, E i)`. -/
theorem chainApproxProb_eq_of_nested_desc {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) (μ : Measure Ω) [IsFiniteMeasure μ] {E : Fin n → Set Ω}
    (h_nested : ∀ i j : Fin n, i < j → E j ⊆ E i) :
    chainApproxProb μ E = μ.real (E ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
      chainApproxProb μ E = μ.real (⋂ i, E i) :=
  chainApproxProb_eq_of_nested_desc_ae hn μ fun i j hij ↦
    ae_of_all _ fun _ hω ↦ h_nested i j hij hω

/-- Almost-everywhere ascending nested-chain exactness: if `E i ⊆ E j` almost surely whenever
`i < j`, then `chainApproxProb μ E` equals both `μ.real (E ⟨0, hn⟩)` and `μ.real (⋂ i, E i)`. -/
theorem chainApproxProb_eq_of_nested_asc_ae {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) (μ : Measure Ω) [IsFiniteMeasure μ] {E : Fin n → Set Ω}
    (h_nested : ∀ i j : Fin n, i < j → ∀ᵐ ω ∂μ, ω ∈ E i → ω ∈ E j) :
    chainApproxProb μ E = μ.real (E ⟨0, hn⟩) ∧
      chainApproxProb μ E = μ.real (⋂ i, E i) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    have hzero_eq : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
    have hzero_imp : ∀ i : Fin (m + 1), ∀ᵐ ω ∂μ, ω ∈ E 0 → ω ∈ E i := by
      intro i
      rcases eq_or_lt_of_le (Fin.zero_le i) with hi | hi
      · rw [← hi]; exact ae_of_all _ fun _ h ↦ h
      · exact h_nested 0 i hi
    have hinter_eq : μ.real (⋂ i, E i) = μ.real (E 0) :=
      measureReal_iInter_eq_of_ae_nested μ E 0 hzero_imp
    rw [hzero_eq]
    have hmain : chainApproxProb μ E = μ.real (E 0) := by
      rw [chainApproxProb_succ]
      by_cases hzero : μ.real (E 0) = 0
      · rw [Finset.prod_eq_zero (Finset.mem_univ 0) hzero, zero_mul, hzero]
      · have hnonzero : ∀ i : Fin (m + 1), μ.real (E i) ≠ 0 := by
          intro i hi
          have hle := measureReal_mono_ae_imp μ (hzero_imp i)
          rw [hi] at hle
          exact hzero (le_antisymm hle measureReal_nonneg)
        have hratio : (∏ i : Fin m,
            μ.real (E i.castSucc ∩ E i.succ) / (μ.real (E i.castSucc) * μ.real (E i.succ))) =
            ∏ i : Fin m, (μ.real (E i.succ))⁻¹ := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hinter_step : μ.real (E i.castSucc ∩ E i.succ) = μ.real (E i.castSucc) := by
            rw [Set.inter_comm]
            exact measureReal_congr (ae_inter_eq_of_ae_imp μ
              (h_nested i.castSucc i.succ Fin.castSucc_lt_succ))
          rw [hinter_step]
          field_simp [hnonzero i.castSucc]
        rw [hratio, Fin.prod_univ_succ, mul_assoc, ← Finset.prod_mul_distrib]
        have hcancel : (∏ i : Fin m, μ.real (E i.succ) * (μ.real (E i.succ))⁻¹) = 1 :=
          Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hnonzero i.succ)
        rw [hcancel, mul_one]
    exact ⟨hmain, hmain.trans hinter_eq.symm⟩

/-- Ascending nested-chain exactness: if `E i ⊆ E j` for `i < j`, then `chainApproxProb μ E`
equals both `μ.real (E ⟨0, hn⟩)` and `μ.real (⋂ i, E i)`. -/
theorem chainApproxProb_eq_of_nested_asc {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) (μ : Measure Ω) [IsFiniteMeasure μ] {E : Fin n → Set Ω}
    (h_nested : ∀ i j : Fin n, i < j → E i ⊆ E j) :
    chainApproxProb μ E = μ.real (E ⟨0, hn⟩) ∧
      chainApproxProb μ E = μ.real (⋂ i, E i) :=
  chainApproxProb_eq_of_nested_asc_ae hn μ fun i j hij ↦
    ae_of_all _ fun _ hω ↦ h_nested i j hij hω

end ExactSpecialCases

section PathGraphApproximation

private lemma walkMatrix_pow_pos_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {i j : V} (w : G.Walk i j) :
    0 < (walkMatrix G ^ w.length) i j := by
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

private def pathGraphWalkZero {n : ℕ} [NeZero n] :
    ∀ (k : ℕ) (hk : k < n), (pathGraph n).Walk (0 : Fin n) ⟨k, hk⟩
  | 0, hk => Walk.nil
  | k + 1, hk =>
    (pathGraphWalkZero k (by omega)).append
      (Walk.cons (pathGraph_adj.mpr (Or.inl (by simp))) Walk.nil)

private lemma pathGraphWalkZero_length {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) :
    (pathGraphWalkZero k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [pathGraphWalkZero, ih]

/-- On `pathGraph n` (`NeZero n`) starting at `0`, every vertex `i : Fin n` has positive hitting
probability by time `t` whenever `n - 1 ≤ t`. -/
theorem pathGraph_hittingEvent_pos {n : ℕ} [NeZero n] {t : ℕ} (ht : n - 1 ≤ t) (i : Fin n) :
    0 < (walkLaw (pathGraph n) (0 : Fin n) (hittingEvent {i} t)).toReal := by
  let w : (pathGraph n).Walk (0 : Fin n) i :=
    (pathGraphWalkZero i.val i.isLt).copy rfl (Fin.ext rfl)
  have hw_len : w.length = i.val := by
    simpa [w] using pathGraphWalkZero_length i.val i.isLt
  have hpos_mat : 0 < (walkMatrix (pathGraph n) ^ i.val) (0 : Fin n) i :=
    hw_len ▸ walkMatrix_pow_pos_of_walk w
  rw [matrix_pow_apply_eq_walkLaw] at hpos_mat
  have hsub : {ω : ℕ → Fin n | ω i.val = i} ⊆ hittingEvent {i} t := fun ω hω ↦
    mem_hittingEvent_iff.mpr ⟨i.val, Nat.le_trans (Nat.le_pred_of_lt i.isLt) ht, hω⟩
  exact lt_of_lt_of_le hpos_mat
    (ENNReal.toReal_mono (walkLaw_measure_ne_top _ _ _) (measure_mono hsub))

private lemma pathGraph_ae_hitting_mono_of_ge {n : ℕ} (hn : 2 ≤ n) (z : Fin n)
    (t : ℕ) {i j : Fin n} (hzi : z ≤ i) (hij : i ≤ j) :
    ∀ᵐ ω ∂walkLaw (pathGraph n) z, ω ∈ hittingEvent {j} t → ω ∈ hittingEvent {i} t := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  filter_upwards [walkLaw_ae_zero (pathGraph n) z, walkLaw_ae_adj hconn hcard z] with ω h0 hadj hj
  obtain ⟨kⱼ, hkⱼ, hωj⟩ := mem_hittingEvent_iff.mp hj
  have h0v : (ω 0).val = z.val := congrArg Fin.val h0
  have hjv : (ω kⱼ).val = j.val := congrArg Fin.val hωj
  obtain ⟨k, ⟨_, hkb⟩, hkv⟩ := pathGraph_discrete_ivt hadj (Nat.zero_le kⱼ)
    (by omega : min (ω 0).val (ω kⱼ).val ≤ i.val)
    (by omega : i.val ≤ max (ω 0).val (ω kⱼ).val)
  exact mem_hittingEvent_iff.mpr ⟨k, hkb.trans hkⱼ, Fin.ext hkv⟩

private lemma pathGraph_ae_hitting_mono_of_le {n : ℕ} (hn : 2 ≤ n) (z : Fin n)
    (t : ℕ) {i j : Fin n} (hij : i ≤ j) (hjz : j ≤ z) :
    ∀ᵐ ω ∂walkLaw (pathGraph n) z, ω ∈ hittingEvent {i} t → ω ∈ hittingEvent {j} t := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  filter_upwards [walkLaw_ae_zero (pathGraph n) z, walkLaw_ae_adj hconn hcard z] with ω h0 hadj hi
  obtain ⟨kᵢ, hkᵢ, hωi⟩ := mem_hittingEvent_iff.mp hi
  have h0v : (ω 0).val = z.val := congrArg Fin.val h0
  have hiv : (ω kᵢ).val = i.val := congrArg Fin.val hωi
  obtain ⟨k, ⟨_, hkb⟩, hkv⟩ := pathGraph_discrete_ivt hadj (Nat.zero_le kᵢ)
    (by omega : min (ω 0).val (ω kᵢ).val ≤ j.val)
    (by omega : j.val ≤ max (ω 0).val (ω kᵢ).val)
  exact mem_hittingEvent_iff.mpr ⟨k, hkb.trans hkᵢ, Fin.ext hkv⟩

/-- Middle-node prefix reduction on `pathGraph n` (`2 ≤ n`): starting from any `z : Fin n`,
hitting every vertex `i ≤ z` by time `t` has the same probability as hitting vertex `0`. -/
theorem pathGraph_hittingEvent_prefix_inter {n : ℕ} [NeZero n] (hn : 2 ≤ n) (z : Fin n) (t : ℕ) :
    walkLaw (pathGraph n) z (⋂ i ≤ z, hittingEvent {i} t) =
      walkLaw (pathGraph n) z (hittingEvent {(0 : Fin n)} t) := by
  refine measure_congr ?_
  have hall : ∀ᵐ ω ∂walkLaw (pathGraph n) z,
      ∀ i : Fin n, i ≤ z → ω ∈ hittingEvent {(0 : Fin n)} t → ω ∈ hittingEvent {i} t :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun hiz ↦
      pathGraph_ae_hitting_mono_of_le hn z t (Fin.zero_le i) hiz
  filter_upwards [hall] with ω hω
  exact ⟨fun hinter ↦ (Set.mem_iInter₂.mp hinter) 0 (Fin.zero_le z),
    fun h0 ↦ Set.mem_iInter₂.mpr fun i hiz ↦ hω i hiz h0⟩

/-- Middle-node suffix reduction on `pathGraph n` (`2 ≤ n`): starting from any `z : Fin n`,
hitting every vertex `i ≥ z` by time `t` has the same probability as hitting vertex `n - 1`. -/
theorem pathGraph_hittingEvent_suffix_inter {n : ℕ} [NeZero n] (hn : 2 ≤ n) (z : Fin n) (t : ℕ) :
    walkLaw (pathGraph n) z (⋂ (i : Fin n) (_ : z ≤ i), hittingEvent {i} t) =
      walkLaw (pathGraph n) z (hittingEvent {Fin.ofNat n (n - 1)} t) := by
  refine measure_congr ?_
  have hlast : ∀ i : Fin n, i ≤ Fin.ofNat n (n - 1) := by
    intro i
    change i.val ≤ (Fin.ofNat n (n - 1)).val
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    exact Nat.le_pred_of_lt i.isLt
  have hall : ∀ᵐ ω ∂walkLaw (pathGraph n) z,
      ∀ i : Fin n, z ≤ i →
        ω ∈ hittingEvent {Fin.ofNat n (n - 1)} t → ω ∈ hittingEvent {i} t :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun hzi ↦
      pathGraph_ae_hitting_mono_of_ge hn z t hzi (hlast i)
  filter_upwards [hall] with ω hω
  exact ⟨fun hinter ↦ (Set.mem_iInter₂.mp hinter) (Fin.ofNat n (n - 1)) (hlast z),
    fun hl ↦ Set.mem_iInter₂.mpr fun i hzi ↦ hω i hzi hl⟩

/-- Exactness of `chainApproxProb` for `pathGraph n` (`2 ≤ n`) starting at `0` over all `n`
vertex hitting events. -/
theorem pathGraph_chainApprox_start_zero_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℕ) :
    chainApproxProb (walkLaw (pathGraph n) (0 : Fin n))
        (fun i : Fin n ↦ hittingEvent {i} t) =
      (walkLaw (pathGraph n) (0 : Fin n) (coverEvent t)).toReal := by
  have hpos : 0 < n := by omega
  have hchain := (chainApproxProb_eq_of_nested_desc_ae hpos (walkLaw (pathGraph n) (0 : Fin n))
    (fun i j hij ↦ pathGraph_ae_hitting_mono_of_ge hn 0 t (Fin.zero_le i) (le_of_lt hij))).1
  have hlast : (⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin n) = Fin.ofNat n (n - 1) := by
    ext; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  rw [hchain, hlast, Measure.real_def, pathGraph_coverCdf_start_zero hn t]

/-- Exactness of `chainApproxProb` for `pathGraph n` (`2 ≤ n`) starting at `0` over the `n - 1`
non-starting vertices `{1, ..., n - 1}`. -/
theorem pathGraph_chainApprox_nonstart_zero_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℕ) :
    chainApproxProb (walkLaw (pathGraph n) (0 : Fin n))
        (fun i : Fin (n - 1) ↦
          hittingEvent {(⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n)} t) =
      (walkLaw (pathGraph n) (0 : Fin n) (coverEvent t)).toReal := by
  have hpos : 0 < n - 1 := by omega
  have hnested : ∀ i j : Fin (n - 1), i < j →
      ∀ᵐ ω ∂walkLaw (pathGraph n) (0 : Fin n),
        ω ∈ hittingEvent {(⟨j.val + 1, by have := j.isLt; omega⟩ : Fin n)} t →
        ω ∈ hittingEvent {(⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n)} t := by
    intro i j hij
    exact pathGraph_ae_hitting_mono_of_ge hn 0 t (Fin.zero_le _)
      (show i.val + 1 ≤ j.val + 1 by omega)
  have hchain := (chainApproxProb_eq_of_nested_desc_ae hpos
    (walkLaw (pathGraph n) (0 : Fin n)) hnested).1
  have hlast : (⟨(n - 1 - 1) + 1, by
      have := Nat.sub_lt hpos zero_lt_one; omega⟩ : Fin n) = Fin.ofNat n (n - 1) := by
    ext; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  rw [hchain]
  simpa [hlast, Measure.real_def] using (pathGraph_coverCdf_start_zero hn t).symm

/-- Exactness of `chainApproxProb` for `pathGraph n` (`2 ≤ n`) starting at `n - 1` over all `n`
vertex hitting events. -/
theorem pathGraph_chainApprox_start_last_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℕ) :
    chainApproxProb (walkLaw (pathGraph n) (Fin.ofNat n (n - 1)))
        (fun i : Fin n ↦ hittingEvent {i} t) =
      (walkLaw (pathGraph n) (Fin.ofNat n (n - 1)) (coverEvent t)).toReal := by
  have hpos : 0 < n := by omega
  have hnested : ∀ i j : Fin n, i < j →
      ∀ᵐ ω ∂walkLaw (pathGraph n) (Fin.ofNat n (n - 1)),
        ω ∈ hittingEvent {i} t → ω ∈ hittingEvent {j} t := by
    intro i j hij
    have hjz : j ≤ Fin.ofNat n (n - 1) := by
      change j.val ≤ (Fin.ofNat n (n - 1)).val
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      exact Nat.le_pred_of_lt j.isLt
    exact pathGraph_ae_hitting_mono_of_le hn (Fin.ofNat n (n - 1)) t (le_of_lt hij) hjz
  have hchain := (chainApproxProb_eq_of_nested_asc_ae hpos
    (walkLaw (pathGraph n) (Fin.ofNat n (n - 1))) hnested).1
  have hzero : (⟨0, hpos⟩ : Fin n) = (0 : Fin n) := rfl
  rw [hchain, hzero, Measure.real_def, pathGraph_coverCdf_start_last hn t]

/-- Exactness of `chainApproxProb` for `pathGraph n` (`2 ≤ n`) starting at `n - 1` over the
`n - 1` non-starting vertices `{0, ..., n - 2}`. -/
theorem pathGraph_chainApprox_nonstart_last_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℕ) :
    chainApproxProb (walkLaw (pathGraph n) (Fin.ofNat n (n - 1)))
        (fun i : Fin (n - 1) ↦
          hittingEvent {(⟨i.val, by have := i.isLt; omega⟩ : Fin n)} t) =
      (walkLaw (pathGraph n) (Fin.ofNat n (n - 1)) (coverEvent t)).toReal := by
  have hpos : 0 < n - 1 := by omega
  have hnested : ∀ i j : Fin (n - 1), i < j →
      ∀ᵐ ω ∂walkLaw (pathGraph n) (Fin.ofNat n (n - 1)),
        ω ∈ hittingEvent {(⟨i.val, by have := i.isLt; omega⟩ : Fin n)} t →
        ω ∈ hittingEvent {(⟨j.val, by have := j.isLt; omega⟩ : Fin n)} t := by
    intro i j hij
    have hjz : (⟨j.val, by have := j.isLt; omega⟩ : Fin n) ≤ Fin.ofNat n (n - 1) := by
      change j.val ≤ (Fin.ofNat n (n - 1)).val
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have := j.isLt; omega
    exact pathGraph_ae_hitting_mono_of_le hn (Fin.ofNat n (n - 1)) t
      (show i.val ≤ j.val by omega) hjz
  have hchain := (chainApproxProb_eq_of_nested_asc_ae hpos
    (walkLaw (pathGraph n) (Fin.ofNat n (n - 1))) hnested).1
  have hzero : (⟨(⟨0, hpos⟩ : Fin (n - 1)).val, by
      have := (⟨0, hpos⟩ : Fin (n - 1)).isLt; omega⟩ : Fin n) = (0 : Fin n) := rfl
  rw [hchain]
  simpa [hzero, Measure.real_def] using (pathGraph_coverCdf_start_last hn t).symm

end PathGraphApproximation

section AppendixExamplesAndCounterexample

private lemma fin_card_Ioi {n : ℕ} (i : Fin n) : (Finset.Ioi i).card = n - 1 - i.val := by
  have him : (Finset.Ioi i).image Fin.val = Finset.Ico (i.val + 1) n := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Ioi, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ ⟨hj, j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨k, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injective (Finset.Ioi i) Fin.val_injective, him, Nat.card_Ico]
  omega

/-- Closed-form expression for `fullPairApproxProb` on a nested descending chain of events:
`fullPairApproxProb μ E = (∏ i, P(E i)) * ∏ i, P(E i)⁻¹ ^ (n - 1 - i)`. -/
theorem fullPairApproxProb_of_nested_desc {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) {E : Fin n → Set Ω} (h_nested : ∀ i j : Fin n, i < j → E j ⊆ E i) :
    fullPairApproxProb μ E =
      (∏ i : Fin n, μ.real (E i)) * ∏ i : Fin n, (μ.real (E i))⁻¹ ^ (n - 1 - i.val) := by
  rw [fullPairApproxProb_apply]
  by_cases hzero : ∃ i₀ : Fin n, μ.real (E i₀) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, zero_mul, zero_mul]
  · push Not at hzero
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hinner : ∀ j ∈ Finset.Ioi i,
        μ.real (E i ∩ E j) / (μ.real (E i) * μ.real (E j)) = (μ.real (E i))⁻¹ := by
      intro j hj
      rw [Set.inter_eq_right.mpr (h_nested i j (Finset.mem_Ioi.mp hj))]
      field_simp [hzero j]
    rw [Finset.prod_congr rfl hinner, Finset.prod_const, fin_card_Ioi]

private lemma isProbabilityMeasure_uniformFin4 :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply, Finset.card_fin]
  have hfilt : ∀ (p : DecidablePred fun x : Fin 4 ↦ x ∈ (Set.univ : Set (Fin 4))),
      (@Finset.filter (Fin 4) _ p Finset.univ).card = 4 := by
    intro p
    have : @Finset.filter (Fin 4) _ p Finset.univ = Finset.univ := by ext x; simp
    rw [this, Finset.card_fin]
  rw [hfilt]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma uniformFin4_real_card {S : Set (Fin 4)} (F : Finset (Fin 4)) (k : ℕ)
    (hS : ∀ x : Fin 4, x ∈ S ↔ x ∈ F) (hk : F.card = k) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))).real S = (k : ℝ) / 4 := by
  rw [show S = (F : Set (Fin 4)) from Set.ext hS, Measure.real_def, Measure.uniformOfFinset_apply,
    Finset.card_fin]
  have hfilt : ∀ (p : DecidablePred fun x : Fin 4 ↦ x ∈ (F : Set (Fin 4))),
      (@Finset.filter (Fin 4) _ p Finset.univ).card = F.card := by
    intro p
    have : @Finset.filter (Fin 4) _ p Finset.univ = F := by ext x; simp
    rw [this]
  rw [hfilt, hk, ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

/-- Appendix witness showing that `fullPairApproxProb` on a descending nested chain can exceed `1`:
under the uniform measure on `Fin 4` with `E 0 = {0, 1}` and `E 1 = E 2 = E 3 = {0}`,
`fullPairApproxProb μ E = 4 > 1`. -/
theorem fullPairApproxProb_gt_one_witness :
    let μ : Measure (Fin 4) := Measure.uniformOfFinset Finset.univ
    let E : Fin 4 → Set (Fin 4) := ![{0, 1}, {0}, {0}, {0}]
    IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (E i)) ∧
      (∀ i j : Fin 4, i < j → E j ⊆ E i) ∧ (∀ i, 0 < μ.real (E i)) ∧
      fullPairApproxProb μ E = 4 ∧ 1 < fullPairApproxProb μ E := by
  intro μ E
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFin4
  have hmeas : ∀ i : Fin 4, MeasurableSet (E i) := fun i ↦ (Set.toFinite _).measurableSet
  have hnested : ∀ i j : Fin 4, i < j → E j ⊆ E i := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [E]
  have hE0 : μ.real (E 0) = 1 / 2 := by
    rw [uniformFin4_real_card {0, 1} 2 (fun x ↦ by simp [E]) (by decide)]; norm_num
  have hE1 : μ.real (E 1) = 1 / 4 := by
    rw [uniformFin4_real_card {0} 1 (fun x ↦ by simp [E]) (by decide)]; norm_num
  have hE2 : μ.real (E 2) = 1 / 4 := by
    rw [uniformFin4_real_card {0} 1 (fun x ↦ by simp [E]) (by decide)]; norm_num
  have hE3 : μ.real (E 3) = 1 / 4 := by
    rw [uniformFin4_real_card {0} 1 (fun x ↦ by simp [E]) (by decide)]; norm_num
  have hpos : ∀ i : Fin 4, 0 < μ.real (E i) := by
    intro i; fin_cases i <;> dsimp
    · rw [hE0]; norm_num
    · rw [hE1]; norm_num
    · rw [hE2]; norm_num
    · rw [hE3]; norm_num
  have hval : fullPairApproxProb μ E = 4 := by
    rw [fullPairApproxProb_of_nested_desc μ hnested, Fin.prod_univ_four, Fin.prod_univ_four,
      hE0, hE1, hE2, hE3]
    norm_num
  refine ⟨hprob, hmeas, hnested, hpos, hval, ?_⟩
  rw [hval]; norm_num

/-- Counterexample to the Appendix claim (`cov-time-final.tex:658`) that `chainApproxProb` is
exact whenever every `E i` is a subset of `E (n - 1)`: under the uniform measure on `Fin 4`
with `E 0 = {0, 1, 2}`, `E 1 = {0, 1, 3}`, `E 2 = {0, 2, 3}`, `E 3 = {0, 1, 2, 3}`, we have
`E i ⊆ E 3` and positive event and intersection probabilities, yet
`chainApproxProb μ E = 1 / 3 ≠ 1 / 4 = μ.real (⋂ i, E i)`. -/
theorem chainApprox_subset_of_last_not_exact_counterexample :
    let μ : Measure (Fin 4) := Measure.uniformOfFinset Finset.univ
    let E : Fin 4 → Set (Fin 4) := ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 2, 3}]
    IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (E i)) ∧
      (∀ i : Fin 4, E i ⊆ E 3) ∧ (∀ i, 0 < μ.real (E i)) ∧ 0 < μ.real (⋂ i, E i) ∧
      chainApproxProb μ E = 1 / 3 ∧ μ.real (⋂ i, E i) = 1 / 4 ∧
      chainApproxProb μ E ≠ μ.real (⋂ i, E i) := by
  intro μ E
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFin4
  have hmeas : ∀ i : Fin 4, MeasurableSet (E i) := fun i ↦ (Set.toFinite _).measurableSet
  have hsub : ∀ i : Fin 4, E i ⊆ E 3 := fun i x _ ↦ by fin_cases x <;> simp [E]
  have hE0 : μ.real (E 0) = 3 / 4 := by
    rw [uniformFin4_real_card {0, 1, 2} 3 (fun x ↦ by simp [E]) (by decide)]; norm_num
  have hE1 : μ.real (E 1) = 3 / 4 := by
    rw [uniformFin4_real_card {0, 1, 3} 3 (fun x ↦ by simp [E]) (by decide)]; norm_num
  have hE2 : μ.real (E 2) = 3 / 4 := by
    rw [uniformFin4_real_card {0, 2, 3} 3 (fun x ↦ by simp [E]) (by decide)]; norm_num
  have hE3 : μ.real (E 3) = 1 := by
    rw [uniformFin4_real_card {0, 1, 2, 3} 4 (fun x ↦ by simp [E]) (by decide)]; norm_num
  have hpos : ∀ i : Fin 4, 0 < μ.real (E i) := by
    intro i; fin_cases i <;> dsimp
    · rw [hE0]; norm_num
    · rw [hE1]; norm_num
    · rw [hE2]; norm_num
    · rw [hE3]; norm_num
  have h01 : μ.real (E 0 ∩ E 1) = 1 / 2 := by
    rw [uniformFin4_real_card {0, 1} 2 (fun x ↦ by fin_cases x <;> simp [E]) (by decide)]
    norm_num
  have h12 : μ.real (E 1 ∩ E 2) = 1 / 2 := by
    rw [uniformFin4_real_card {0, 3} 2 (fun x ↦ by fin_cases x <;> simp [E]) (by decide)]
    norm_num
  have h23 : μ.real (E 2 ∩ E 3) = 3 / 4 := by
    rw [uniformFin4_real_card {0, 2, 3} 3 (fun x ↦ by fin_cases x <;> simp [E]) (by decide)]
    norm_num
  have hinter : μ.real (⋂ i, E i) = 1 / 4 := by
    rw [uniformFin4_real_card {0} 1
      (fun x ↦ by fin_cases x <;> simp [Fin.forall_fin_succ, E]) (by decide)]
    norm_num
  have hchain : chainApproxProb μ E = 1 / 3 := by
    rw [chainApproxProb_succ, Fin.prod_univ_four, Fin.prod_univ_three]
    change (μ.real (E 0) * μ.real (E 1) * μ.real (E 2) * μ.real (E 3)) *
        ((μ.real (E 0 ∩ E 1) / (μ.real (E 0) * μ.real (E 1))) *
          (μ.real (E 1 ∩ E 2) / (μ.real (E 1) * μ.real (E 2))) *
          (μ.real (E 2 ∩ E 3) / (μ.real (E 2) * μ.real (E 3)))) = 1 / 3
    rw [hE0, hE1, hE2, hE3, h01, h12, h23]; norm_num
  have hpos_inter : 0 < μ.real (⋂ i, E i) := by rw [hinter]; norm_num
  refine ⟨hprob, hmeas, hsub, hpos, hpos_inter, hchain, hinter, ?_⟩
  rw [hchain, hinter]; norm_num

end AppendixExamplesAndCounterexample

section JointNonVacuityWitnesses

/-- Standing assumptions (`Connected`, `2 ≤ |V|`, non-bipartite) hold jointly for `diamondGraph`.
-/
theorem diamondGraph_standing_assumptions :
    diamondGraph.Connected ∧ 2 ≤ Fintype.card (Fin 4) ∧ ¬ diamondGraph.IsBipartite :=
  ⟨connected_diamondGraph, by decide, not_isBipartite_diamondGraph⟩

/-- Standing assumptions (`Connected`, `2 ≤ |V|`, non-bipartite) hold jointly for
`completeGraph (Fin 3)`. -/
theorem completeGraph_three_standing_assumptions :
    (completeGraph (Fin 3)).Connected ∧ 2 ≤ Fintype.card (Fin 3) ∧
      ¬ (completeGraph (Fin 3)).IsBipartite := by
  refine ⟨⟨fun u v ↦ ?_⟩, by decide, ?_⟩
  · by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  · intro ⟨c⟩
    have h01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (c.valid (by decide))
    have h12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (by decide))
    have h02 : (c 0).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (by decide))
    omega

/-- Standing assumptions (`Connected`, `2 ≤ |V|`, non-bipartite) hold jointly for `cycleGraph 5`.
-/
theorem cycleGraph_five_standing_assumptions :
    (cycleGraph 5).Connected ∧ 2 ≤ Fintype.card (Fin 5) ∧ ¬ (cycleGraph 5).IsBipartite := by
  refine ⟨connected_cycleGraph_add_one, by decide, ?_⟩
  intro ⟨c⟩
  have h01 : (c 0).val ≠ (c 1).val :=
    Fin.val_ne_of_ne (c.valid (by rw [cycleGraph_adj']; decide))
  have h12 : (c 1).val ≠ (c 2).val :=
    Fin.val_ne_of_ne (c.valid (by rw [cycleGraph_adj']; decide))
  have h23 : (c 2).val ≠ (c 3).val :=
    Fin.val_ne_of_ne (c.valid (by rw [cycleGraph_adj']; decide))
  have h34 : (c 3).val ≠ (c 4).val :=
    Fin.val_ne_of_ne (c.valid (by rw [cycleGraph_adj']; decide))
  have h40 : (c 4).val ≠ (c 0).val :=
    Fin.val_ne_of_ne (c.valid (by rw [cycleGraph_adj']; decide))
  omega

/-- Standing assumptions (`Connected`, `2 ≤ |V|`, bipartite) hold jointly for `pathGraph 4`. -/
theorem pathGraph_four_standing_assumptions :
    (pathGraph 4).Connected ∧ 2 ≤ Fintype.card (Fin 4) ∧ (pathGraph 4).IsBipartite := by
  refine ⟨connected_pathGraph.mpr (by decide), by decide, ?_⟩
  refine ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} huv ↦ ?_⟩
  rw [pathGraph_adj] at huv
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

/-- Positive cover probability on `completeGraph (Fin 3)` by step `2`. -/
theorem completeGraph_three_coverEvent_pos :
    0 < (walkLaw (completeGraph (Fin 3)) (0 : Fin 3) (coverEvent 2)).toReal := by
  rw [completeGraph_coverCdf (by decide : 2 ≤ 3) (0 : Fin 3) 2]
  rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide)]
  norm_num

/-- Positive cover probability on `pathGraph 3` starting at `0` by step `2`. -/
theorem pathGraph_three_coverEvent_pos :
    0 < (walkLaw (pathGraph 3) (0 : Fin 3) (coverEvent 2)).toReal := by
  rw [pathGraph_coverCdf_start_zero (by decide : 2 ≤ 3) 2]
  exact pathGraph_hittingEvent_pos (by decide : 3 - 1 ≤ 2) (Fin.ofNat 3 (3 - 1))

end JointNonVacuityWitnesses

end Papers.arxiv_0910_3545
