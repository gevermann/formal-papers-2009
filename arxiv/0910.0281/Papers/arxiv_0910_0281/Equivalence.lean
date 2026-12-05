module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Jochen Koenemann,
   David Pritchard, "Hypergraphic LP Relaxations for Steiner Trees", arXiv:0910.0281,
   https://arxiv.org/abs/0910.0281. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0910_0281.PartitionUncrossing
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of `(P)`, `(P')`, and `(S)` (Sections 3.1 and 3.2)

This module formalizes Sections 3.1 and 3.2 of Deeparnab Chakrabarty, Jochen Könemann, and David
Pritchard, *"Hypergraphic LP Relaxations for Steiner Trees"* (`arXiv:0910.0281`,
`main.tex:1141-1237`).

## Main definitions

* `Papers.«arxiv-0910.0281».IsDownClosed`, `Papers.«arxiv-0910.0281».IsNonDecreasingCost`:
  down-closed hyperedge families and non-decreasing cost functions (`main.tex:1149-1153`).
* `Papers.«arxiv-0910.0281».shrink`: the shrinking operation $\mathrm{Shrink}(x, K, K', \delta)$
  (`main.tex:1167-1168`).

## Main results

* `Papers.«arxiv-0910.0281».claim_inter`: Claim `claim:inter` (`main.tex:1177-1190`).
* `Papers.«arxiv-0910.0281».optP'_eq_optP_of_downClosed`: Theorem `theorem:p-pu-app`,
  $\mathrm{OPT}(\mathcal{P}') = \mathrm{OPT}(\mathcal{P})$ for down-closed hypergraphs with
  non-decreasing costs.
* `Papers.«arxiv-0910.0281».SteinerInstance.hyperedges_isDownClosed`,
  `Papers.«arxiv-0910.0281».SteinerInstance.fullCompCost_isNonDecreasing`,
  `Papers.«arxiv-0910.0281».SteinerInstance.exists_feasibleP`: full-component pruning and
  feasibility of `(P)` on every Steiner tree instance.
* `Papers.«arxiv-0910.0281».optP'_eq_optP`: Theorem `theorem:p-pu`,
  $\mathrm{OPT}(\mathcal{P}') = \mathrm{OPT}(\mathcal{P})$ for every Steiner tree instance.
* `Papers.«arxiv-0910.0281».isFeasibleP'_iff_isFeasibleS`, `Papers.«arxiv-0910.0281».optP'_eq_optS`:
  Theorem `theorem:spe`, equality of the feasible regions and optimal values of `(P')` and `(S)`.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset Matrix SimpleGraph

/-! ### Section 3.1: Bounded and Unbounded Partition Relaxations (`theorem:p-pu`) -/

section BoundedVsUnbounded

variable {R : Type*}

/-- A collection $\mathcal{K}$ of hyperedges is *down-closed* if every nonempty subset of a
hyperedge in $\mathcal{K}$ also belongs to $\mathcal{K}$ (`main.tex:1149-1151`). -/
def IsDownClosed (𝒦 : Finset (Finset R)) : Prop :=
  ∀ S ∈ 𝒦, ∀ T : Finset R, T.Nonempty → T ⊆ S → T ∈ 𝒦

/-- A cost function $C : \mathcal{K} \to \mathbb{R}_{\ge 0}$ is *non-decreasing* if $C_S \le C_T$
whenever $S \subseteq T$ (`main.tex:1151-1153`). -/
def IsNonDecreasingCost (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) : Prop :=
  ∀ S ∈ 𝒦, ∀ T ∈ 𝒦, S ⊆ T → C S ≤ C T

/-- The shrinking operation $\mathrm{Shrink}(x, K, K', \delta)$ (`main.tex:1167-1168`): decreases
coordinate `K` by `δ` and increases coordinate `K'` by `δ`. -/
def shrink [DecidableEq R] {𝒦 : Finset (Finset R)} (x : 𝒦 → ℝ) (K K' : 𝒦) (δ : ℝ) : 𝒦 → ℝ :=
  fun S => if S = K then x K - δ else if S = K' then x K' + δ else x S

/-- Existence of an optimal solution to `(P)` minimizing $\sum_{K \in \mathcal{K}} x_K |K|$
(`main.tex:1175`). -/
theorem exists_optP_min_size [Finite R] {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (hC : ∀ K ∈ 𝒦, 0 ≤ C K) (hP : ∃ x, IsFeasibleP 𝒦 x) :
    ∃ x : 𝒦 → ℝ, IsFeasibleP 𝒦 x ∧ hyperObj 𝒦 C x = optP 𝒦 C ∧
      ∀ x' : 𝒦 → ℝ, IsFeasibleP 𝒦 x' → hyperObj 𝒦 C x' = optP 𝒦 C →
        ∑ K : 𝒦, x K * (K.1.card : ℝ) ≤ ∑ K : 𝒦, x' K * (K.1.card : ℝ) := by
  classical
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  obtain ⟨⟨x₀, hx₀, hx₀opt⟩, _, _⟩ := strongDuality_P hC hP
  let A : Matrix (𝒦 ⊕ (Setoid R ⊕ Unit)) 𝒦 ℝ := Matrix.of fun r K =>
    match r with
    | .inl K' => if K' = K then (-1 : ℝ) else 0
    | .inr (.inl π) => -(rankContrib π K.1 : ℝ)
    | .inr (.inr ()) => C K.1
  let b : 𝒦 ⊕ (Setoid R ⊕ Unit) → ℝ := fun r =>
    match r with
    | .inl _ => 0
    | .inr (.inl π) => -(rank π - 1 : ℝ)
    | .inr (.inr ()) => optP 𝒦 C
  let c : 𝒦 → ℝ := fun K => -(K.1.card : ℝ)
  have hfeas_iff : ∀ x : 𝒦 → ℝ, A *ᵥ x ≤ b ↔ IsFeasibleP 𝒦 x ∧ hyperObj 𝒦 C x ≤ optP 𝒦 C := by
    intro x
    rw [isFeasibleP_iff]
    constructor
    · intro h
      refine ⟨⟨fun K => ?_, fun π => ?_⟩, ?_⟩
      · have hK := h (.inl K)
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hK
        linarith
      · have hπ := h (.inr (.inl π))
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib] at hπ
        have : ∑ K : 𝒦, (rankContrib π K.1 : ℝ) * x K =
            ∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ) :=
          Finset.sum_congr rfl fun K _ => mul_comm _ _
        linarith
      · have hu := h (.inr (.inr ()))
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply] at hu
        rw [hyperObj_eq_sum]
        exact hu
    · rintro ⟨⟨hx0, hxP⟩, hobj⟩ r
      rcases r with K | (π | ⟨⟩)
      · simp only [A, b, mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linarith [hx0 K]
      · simp only [A, b, mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
        have : ∑ K : 𝒦, (rankContrib π K.1 : ℝ) * x K =
            ∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ) :=
          Finset.sum_congr rfl fun K _ => mul_comm _ _
        linarith [hxP π]
      · simp only [A, b, mulVec, dotProduct, Matrix.of_apply]
        rw [hyperObj_eq_sum] at hobj
        exact hobj
  have hP' : ∃ x, A *ᵥ x ≤ b := ⟨x₀, (hfeas_iff x₀).mpr ⟨hx₀, le_of_eq hx₀opt⟩⟩
  have hbdd : BddAbove ((c ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx0 := (isFeasibleP_iff.mp ((hfeas_iff x).mp hx).1).1
    have hnn : 0 ≤ ∑ K : 𝒦, (K.1.card : ℝ) * x K :=
      Finset.sum_nonneg fun K _ => mul_nonneg (Nat.cast_nonneg _) (hx0 K)
    simp only [dotProduct, c, neg_mul, Finset.sum_neg_distrib]
    linarith
  obtain ⟨x, hxA, hmax⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP' hbdd
  obtain ⟨hxfeas, hxle⟩ := (hfeas_iff x).mp hxA
  have hxopt : hyperObj 𝒦 C x = optP 𝒦 C := le_antisymm hxle (optP_le_of_feasible hC hxfeas)
  refine ⟨x, hxfeas, hxopt, fun x' hx' hx'opt => ?_⟩
  have hx'A : A *ᵥ x' ≤ b := (hfeas_iff x').mpr ⟨hx', le_of_eq hx'opt⟩
  have hle : c ⬝ᵥ x' ≤ c ⬝ᵥ x := hmax.2 ⟨x', hx'A, rfl⟩
  simp only [dotProduct, c, neg_mul, Finset.sum_neg_distrib] at hle
  have h1 : ∑ K : 𝒦, (K.1.card : ℝ) * x K = ∑ K : 𝒦, x K * (K.1.card : ℝ) :=
    Finset.sum_congr rfl fun K _ => mul_comm _ _
  have h2 : ∑ K : 𝒦, (K.1.card : ℝ) * x' K = ∑ K : 𝒦, x' K * (K.1.card : ℝ) :=
    Finset.sum_congr rfl fun K _ => mul_comm _ _
  linarith

/-- **Claim `claim:inter`** (`main.tex:1177-1190`): for an optimal solution $x$ to `(P)` minimizing
$\sum_{K \in \mathcal{K}} x_K |K|$ on a down-closed hypergraph with non-decreasing nonnegative
costs, for every $K$ with $x_K > 0$ and every $r \in K$, there exists a tight partition $\pi$ such
that the part of $\pi$ containing $r$ contains no other element of $K$. -/
theorem claim_inter [Finite R] {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (hC : ∀ K ∈ 𝒦, 0 ≤ C K) (hdown : IsDownClosed 𝒦) (hnd : IsNonDecreasingCost 𝒦 C)
    {x : 𝒦 → ℝ} (hx : IsFeasibleP 𝒦 x) (hxopt : hyperObj 𝒦 C x = optP 𝒦 C)
    (hmin : ∀ x' : 𝒦 → ℝ, IsFeasibleP 𝒦 x' → hyperObj 𝒦 C x' = optP 𝒦 C →
      ∑ K : 𝒦, x K * (K.1.card : ℝ) ≤ ∑ K : 𝒦, x' K * (K.1.card : ℝ))
    {K : 𝒦} (hKpos : 0 < x K) {r : R} (hr : r ∈ K.1) :
    ∃ π : Setoid R, IsTightP 𝒦 x π ∧ ∀ s ∈ K.1, π.r r s → s = r := by
  classical
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  obtain ⟨hx0, hxP⟩ := isFeasibleP_iff.mp hx
  have hcard2 : 2 ≤ K.1.card := by
    by_contra hlt
    have hcard1 : K.1.card = 1 := by
      have : 1 ≤ K.1.card := Finset.one_le_card.mpr ⟨r, hr⟩
      omega
    have hKeq : K.1 = {r} := Finset.card_eq_one.mp hcard1 |> fun ⟨a, ha⟩ => by
      have hra : r = a := Finset.mem_singleton.mp (ha ▸ hr)
      rw [hra, ha]
    let x' : 𝒦 → ℝ := fun S => if S = K then 0 else x S
    have hx'feas : IsFeasibleP 𝒦 x' := by
      rw [isFeasibleP_iff]
      refine ⟨fun S => by dsimp only [x']; split_ifs; exacts [le_rfl, hx0 S], fun π => ?_⟩
      have hrcK : rankContrib π K.1 = 0 := by rw [hKeq, rankContrib_singleton]
      have hsum : ∑ S : 𝒦, x' S * (rankContrib π S.1 : ℝ) =
          ∑ S : 𝒦, x S * (rankContrib π S.1 : ℝ) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        dsimp only [x']
        split_ifs with hSK
        · subst hSK; simp [hrcK]
        · rfl
      rw [hsum]
      exact hxP π
    have hx'obj : hyperObj 𝒦 C x' = optP 𝒦 C := by
      have hle : hyperObj 𝒦 C x' ≤ hyperObj 𝒦 C x := by
        rw [hyperObj_eq_sum, hyperObj_eq_sum]
        refine Finset.sum_le_sum fun S _ => ?_
        dsimp only [x']
        split_ifs with hSK
        · subst hSK; rw [mul_zero]; exact mul_nonneg (hC S.1 S.2) (hx0 S)
        · exact le_rfl
      exact le_antisymm (hle.trans_eq hxopt) (optP_le_of_feasible hC hx'feas)
    have hsize_lt : ∑ S : 𝒦, x' S * (S.1.card : ℝ) < ∑ S : 𝒦, x S * (S.1.card : ℝ) := by
      refine Finset.sum_lt_sum (fun S _ => ?_) ⟨K, Finset.mem_univ K, ?_⟩
      · dsimp only [x']
        split_ifs with hSK
        · subst hSK; rw [zero_mul]; exact mul_nonneg (hx0 S) (Nat.cast_nonneg _)
        · exact le_rfl
      · simp only [x', ↓reduceIte, hcard1, Nat.cast_one, mul_one]
        exact hKpos
    linarith [hmin x' hx'feas hx'obj]
  let K'set : Finset R := K.1.erase r
  have hK'ne : K'set.Nonempty := by
    have hcard : K'set.card = K.1.card - 1 := Finset.card_erase_of_mem hr
    exact Finset.card_pos.mp (by omega)
  have hK'sub : K'set ⊆ K.1 := Finset.erase_subset r K.1
  have hK'mem : K'set ∈ 𝒦 := hdown K.1 K.2 K'set hK'ne hK'sub
  let K' : 𝒦 := ⟨K'set, hK'mem⟩
  have hKneK' : K ≠ K' := fun h => by
    have h1 : r ∈ K'.1 := h ▸ hr
    exact (Finset.notMem_erase r K.1) h1
  by_contra hno
  push Not at hno
  have hrc_eq_tight : ∀ π : Setoid R, IsTightP 𝒦 x π → rankContrib π K'.1 = rankContrib π K.1 := by
    intro π hπ
    obtain ⟨s, hsK, hrs, hsr⟩ := hno π hπ
    have ht : touchedParts π K'.1 = touchedParts π K.1 := by
      ext c
      simp only [mem_touchedParts]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, hK'sub ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        by_cases har : a = r
        · subst har
          exact ⟨s, Finset.mem_erase.mpr ⟨hsr, hsK⟩, Quotient.sound (π.symm hrs)⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨har, ha⟩, rfl⟩
    rw [rankContrib_eq_card_touchedParts_sub_one, rankContrib_eq_card_touchedParts_sub_one, ht]
  have hrc_diff_le : ∀ π : Setoid R, rankContrib π K.1 ≤ rankContrib π K'.1 + 1 := by
    intro π
    have hsub : touchedParts π K.1 ⊆ insert (Quotient.mk π r) (touchedParts π K'.1) := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := mem_touchedParts.mp hc
      by_cases har : a = r
      · subst har; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (mem_touchedParts.mpr ⟨a, Finset.mem_erase.mpr ⟨har, ha⟩, rfl⟩)
    have hle : (touchedParts π K.1).card ≤ (touchedParts π K'.1).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [rankContrib_eq_card_touchedParts_sub_one, rankContrib_eq_card_touchedParts_sub_one]
    omega
  let bad : Finset (Setoid R) := Finset.univ.filter fun π => rankContrib π K'.1 ≠ rankContrib π K.1
  let slack : Setoid R → ℝ := fun π =>
    (∑ S : 𝒦, x S * (rankContrib π S.1 : ℝ)) - (rank π - 1 : ℝ)
  let δ : ℝ := if h : bad.Nonempty then min (x K) (bad.inf' h slack) else x K
  have hδpos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · refine lt_min hKpos ((Finset.lt_inf'_iff h).mpr fun π hπ => ?_)
      have hne : rankContrib π K'.1 ≠ rankContrib π K.1 := (Finset.mem_filter.mp hπ).2
      have hnt : ¬IsTightP 𝒦 x π := fun ht => hne (hrc_eq_tight π ht)
      rw [isTightP_iff] at hnt
      exact sub_pos.mpr (lt_of_le_of_ne (hxP π) (Ne.symm hnt))
    · exact hKpos
  have hδle_xK : δ ≤ x K := by
    dsimp only [δ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hδle_slack : ∀ π ∈ bad, δ ≤ slack π := by
    intro π hπ
    have hne : bad.Nonempty := ⟨π, hπ⟩
    simp only [δ, hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le slack hπ)
  let x' : 𝒦 → ℝ := shrink x K K' δ
  have hx'feas : IsFeasibleP 𝒦 x' := by
    rw [isFeasibleP_iff]
    refine ⟨fun S => ?_, fun π => ?_⟩
    · dsimp only [x', shrink]
      split_ifs
      · linarith
      · linarith [hx0 K']
      · exact hx0 S
    · have hsum_diff : (∑ S : 𝒦, x' S * (rankContrib π S.1 : ℝ)) =
          (∑ S : 𝒦, x S * (rankContrib π S.1 : ℝ)) -
            δ * ((rankContrib π K.1 : ℝ) - (rankContrib π K'.1 : ℝ)) := by
        have hdiff : ∑ S : 𝒦, (x' S - x S) * (rankContrib π S.1 : ℝ) =
            (-δ) * (rankContrib π K.1 : ℝ) + δ * (rankContrib π K'.1 : ℝ) := by
          have hsupp : ∀ S ∈ (Finset.univ : Finset 𝒦), S ∉ ({K, K'} : Finset 𝒦) →
              (x' S - x S) * (rankContrib π S.1 : ℝ) = 0 := by
            intro S _ hS
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
            simp [x', shrink, hS.1, hS.2]
          rw [← Finset.sum_subset (Finset.subset_univ ({K, K'} : Finset 𝒦)) hsupp,
            Finset.sum_pair hKneK']
          simp [x', shrink, hKneK'.symm]
        have hsub : ∑ S : 𝒦, (x' S - x S) * (rankContrib π S.1 : ℝ) =
            (∑ S : 𝒦, x' S * (rankContrib π S.1 : ℝ)) -
              (∑ S : 𝒦, x S * (rankContrib π S.1 : ℝ)) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        linarith
      rw [hsum_diff]
      by_cases hbad : π ∈ bad
      · have hle_d : (rankContrib π K.1 : ℝ) - (rankContrib π K'.1 : ℝ) ≤ 1 := by
          have := hrc_diff_le π
          have hcast : (rankContrib π K.1 : ℝ) ≤ (rankContrib π K'.1 : ℝ) + 1 := by
            exact_mod_cast this
          linarith
        have hδs : δ ≤ slack π := hδle_slack π hbad
        have hmul : δ * ((rankContrib π K.1 : ℝ) - (rankContrib π K'.1 : ℝ)) ≤ δ := by
          nlinarith
        dsimp only [slack] at hδs
        linarith
      · have heq : rankContrib π K'.1 = rankContrib π K.1 := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hbad
          exact hbad
        rw [heq, sub_self, mul_zero, sub_zero]
        exact hxP π
  have hx'obj : hyperObj 𝒦 C x' = optP 𝒦 C := by
    have hdiff : hyperObj 𝒦 C x' - hyperObj 𝒦 C x = δ * (C K'.1 - C K.1) := by
      rw [hyperObj_eq_sum, hyperObj_eq_sum, ← Finset.sum_sub_distrib]
      have hsupp : ∀ S ∈ (Finset.univ : Finset 𝒦), S ∉ ({K, K'} : Finset 𝒦) →
          C S.1 * x' S - C S.1 * x S = 0 := by
        intro S _ hS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        simp [x', shrink, hS.1, hS.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({K, K'} : Finset 𝒦)) hsupp,
        Finset.sum_pair hKneK']
      simp only [x', shrink, ↓reduceIte, hKneK'.symm]
      ring
    have hCle : C K'.1 ≤ C K.1 := hnd K'.1 K'.2 K.1 K.2 hK'sub
    have hle : hyperObj 𝒦 C x' ≤ optP 𝒦 C := by
      rw [← hxopt]
      have : δ * (C K'.1 - C K.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδpos) (sub_nonpos.mpr hCle)
      linarith
    exact le_antisymm hle (optP_le_of_feasible hC hx'feas)
  have hsize_diff : (∑ S : 𝒦, x' S * (S.1.card : ℝ)) - (∑ S : 𝒦, x S * (S.1.card : ℝ)) = -δ := by
    rw [← Finset.sum_sub_distrib]
    have hsupp : ∀ S ∈ (Finset.univ : Finset 𝒦), S ∉ ({K, K'} : Finset 𝒦) →
        x' S * (S.1.card : ℝ) - x S * (S.1.card : ℝ) = 0 := by
      intro S _ hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      simp [x', shrink, hS.1, hS.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({K, K'} : Finset 𝒦)) hsupp,
      Finset.sum_pair hKneK']
    simp only [x', shrink, ↓reduceIte, hKneK'.symm]
    have hcard_eq : (K'.1.card : ℝ) + 1 = (K.1.card : ℝ) := by
      have : K'set.card + 1 = K.1.card := by
        have := Finset.card_erase_add_one hr
        exact this
      exact_mod_cast this
    nlinarith
  linarith [hmin x' hx'feas hx'obj]

/-- **Theorem `theorem:p-pu-app`** (`main.tex:1155-1201`): if $\mathcal{K}$ is down-closed and
$C$ is nonnegative and non-decreasing, then $\mathrm{OPT}(\mathcal{P}') =
\mathrm{OPT}(\mathcal{P})$. -/
theorem optP'_eq_optP_of_downClosed [Fintype R] [Nonempty R] {𝒦 : Finset (Finset R)}
    {C : Finset R → ℝ} (hC : ∀ K ∈ 𝒦, 0 ≤ C K) (hdown : IsDownClosed 𝒦)
    (hnd : IsNonDecreasingCost 𝒦 C) (hP : ∃ x, IsFeasibleP 𝒦 x) :
    optP' 𝒦 C = optP 𝒦 C := by
  classical
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  obtain ⟨x, hxfeas, hxopt, hmin⟩ := exists_optP_min_size hC hP
  obtain ⟨hx0, hxP⟩ := isFeasibleP_iff.mp hxfeas
  let T : Finset (Setoid R) := Finset.univ.filter fun π => IsTightP 𝒦 x π
  have htop_tight : IsTightP 𝒦 x (⊤ : Setoid R) := by
    rw [isTightP_iff]
    have hrt : rank (⊤ : Setoid R) = 1 := rank_eq_one_iff.mpr rfl
    simp [hrt, rankContrib_top]
  have hTne : T.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop_tight⟩⟩
  have hinf_tight : ∀ F : Finset (Setoid R), (∀ π ∈ F, IsTightP 𝒦 x π) →
      IsTightP 𝒦 x (F.inf id) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      simpa using htop_tight
    | @insert π F _ ih =>
      intro hF
      rw [Finset.inf_insert]
      exact (ppty_quote hxfeas (hF π (Finset.mem_insert_self _ _))
        (ih fun σ hσ => hF σ (Finset.mem_insert_of_mem hσ))).1
  let πStar : Setoid R := T.inf id
  have hπStar_tight : IsTightP 𝒦 x πStar :=
    hinf_tight T fun π hπ => (Finset.mem_filter.mp hπ).2
  have hrc_full : ∀ K : 𝒦, x K ≠ 0 → rankContrib πStar K.1 = setRank K.1 := by
    intro K hKx
    have hKpos : 0 < x K := lt_of_le_of_ne (hx0 K) (Ne.symm hKx)
    have hinj : Set.InjOn (Quotient.mk πStar) (K.1 : Set R) := by
      intro a ha b hb heq
      obtain ⟨π, hπt, hπiso⟩ := claim_inter hC hdown hnd hxfeas hxopt hmin hKpos ha
      have hle : πStar ≤ π := Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπt⟩)
      exact (hπiso b hb (hle (Quotient.exact heq))).symm
    rw [rankContrib_eq_card_touchedParts_sub_one, touchedParts_eq_image,
      Finset.card_image_of_injOn hinj, setRank_eq_card_sub_one]
  have hsum_eq : ∑ K : 𝒦, x K * (setRank K.1 : ℝ) = (rank πStar - 1 : ℝ) := by
    rw [← isTightP_iff.mp hπStar_tight]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hKx : x K = 0
    · simp [hKx]
    · rw [hrc_full K hKx]
  have hbot_ge : (rank (⊥ : Setoid R) - 1 : ℝ) ≤ ∑ K : 𝒦, x K * (setRank K.1 : ℝ) := by
    simpa [rankContrib_bot] using hxP ⊥
  have hrank_le : rank πStar ≤ rank (⊥ : Setoid R) := rank_le_of_le bot_le
  have hrank_eq : (rank πStar : ℝ) = (rank (⊥ : Setoid R) : ℝ) := by
    have : (rank πStar : ℝ) ≤ (rank (⊥ : Setoid R) : ℝ) := by exact_mod_cast hrank_le
    linarith
  have hbot_rank : (rank (⊥ : Setoid R) - 1 : ℝ) = (setRank (Finset.univ : Finset R) : ℝ) := by
    rw [rank_bot, Nat.card_eq_fintype_card, setRank_eq_card_sub_one, Finset.card_univ]
    have hpos : 1 ≤ Fintype.card R := Fintype.card_pos
    push_cast [hpos]
    rfl
  have hxP' : IsFeasibleP' 𝒦 x := isFeasibleP'_iff.mpr ⟨hxfeas, by linarith⟩
  have hle1 : optP' 𝒦 C ≤ optP 𝒦 C := by
    rw [← hxopt, optP'_eq_sInf]
    refine csInf_le ?_ ⟨x, hxP', rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    rw [hyperObj_eq_sum]
    exact Finset.sum_nonneg fun K _ =>
      mul_nonneg (hC K.1 K.2) ((isFeasibleP_iff.mp (isFeasibleP'_iff.mp hx').1).1 K)
  have hle2 : optP 𝒦 C ≤ optP' 𝒦 C := by
    rw [optP'_eq_sInf]
    refine le_csInf ⟨hyperObj 𝒦 C x, x, hxP', rfl⟩ ?_
    rintro _ ⟨x', hx', rfl⟩
    exact optP_le_of_feasible hC (isFeasibleP'_iff.mp hx').1
  exact le_antisymm hle1 hle2

end BoundedVsUnbounded

/-! ### Full-component pruning and Theorem `theorem:p-pu` on Steiner instances -/

section SteinerPruning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pruning a full component $F$ spanning $K$ to a nonempty subset $T \subseteq K$ yields a full
component spanning $T$ whose tree is a subgraph of $F.\mathrm{tree}$ (hence of no greater cost). -/
theorem SteinerInstance.FullComponent.exists_prune {inst : SteinerInstance V}
    {K T : Finset inst.Terminal} (F : inst.FullComponent K) (hTne : T.Nonempty) (hTK : T ⊆ K) :
    ∃ F' : inst.FullComponent T, F'.tree ≤ F.tree ∧ F'.cost ≤ F.cost := by
  classical
  let V_F : Set V := (F.verts : Set V)
  obtain ⟨t₀, ht₀T⟩ := hTne
  have hmemF : ∀ t ∈ K, t.1 ∈ V_F := fun t ht =>
    F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t.1).mpr ⟨t.2, ht⟩)
  let r₀ : V_F := ⟨t₀.1, hmemF t₀ (hTK ht₀T)⟩
  let V' : Finset V :=
    F.verts.filter fun v =>
      ∃ (hv : v ∈ V_F) (t : inst.Terminal) (ht : t ∈ T),
        (⟨v, hv⟩ : V_F) ∈ (F.isTree.pathTo r₀ ⟨t.1, hmemF t (hTK ht)⟩).support
  have hV'sub : V' ⊆ F.verts := Finset.filter_subset _ _
  have hTsub : inst.liftTermSet T ⊆ V' := by
    intro v hv
    obtain ⟨hvt, htT⟩ := (inst.mem_liftTermSet T v).mp hv
    have hvF : v ∈ V_F := hmemF ⟨v, hvt⟩ (hTK htT)
    refine Finset.mem_filter.mpr ⟨hvF, hvF, ⟨v, hvt⟩, htT, ?_⟩
    exact SimpleGraph.Walk.start_mem_support _
  let H : SimpleGraph V :=
    { Adj := fun u v => F.tree.Adj u v ∧ u ∈ V' ∧ v ∈ V'
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => F.tree.loopless.irrefl u h.1⟩ }
  have hHleF : H ≤ F.tree := fun _ _ h => h.1
  have hV'_inter : V' ∩ inst.terminals = inst.liftTermSet T := by
    ext v
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hvV', hvt⟩
      have hvF : v ∈ F.verts := hV'sub hvV'
      have hvK : v ∈ inst.liftTermSet K := by
        rw [← F.verts_inter_terminals]
        exact Finset.mem_inter.mpr ⟨hvF, hvt⟩
      by_cases hK2 : 2 ≤ K.card
      · obtain ⟨_, hvF', t, htT, hmem_sup⟩ := Finset.mem_filter.mp hvV'
        let p := F.isTree.pathTo r₀ ⟨t.1, hmemF t (hTK htT)⟩
        have hp_path : p.IsPath := F.isTree.isPath_pathTo r₀ _
        have hend : (⟨v, hvF'⟩ : V_F) = r₀ ∨ (⟨v, hvF'⟩ : V_F) = ⟨t.1, hmemF t (hTK htT)⟩ := by
          by_contra hmid
          push Not at hmid
          obtain ⟨hner, hnet⟩ := hmid
          have hex_two : ∀ {a b : V_F} (q : (F.tree.induce V_F).Walk a b), q.IsPath →
              ∀ x : V_F, x ∈ q.support → x ≠ a → x ≠ b →
                ∃ u w : V_F, u ≠ w ∧ (F.tree.induce V_F).Adj x u ∧ (F.tree.induce V_F).Adj x w := by
            intro a b q hq x hx hxa hxb
            induction q with
            | nil =>
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
              exact absurd hx hxa
            | @cons a c b hac q' ih =>
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact absurd rfl hxa
              · by_cases hxc : x = c
                · subst hxc
                  cases q' with
                  | nil => exact absurd rfl hxb
                  | @cons _ d _ hcd q'' =>
                    have hnd := hq.support_nodup
                    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
                      not_or] at hnd
                    exact ⟨a, d, fun had => hnd.1.2 (had ▸ SimpleGraph.Walk.start_mem_support q''),
                      hac.symm, hcd⟩
                · exact ih hq.of_cons hx' hxc hxb
          obtain ⟨u, w, huw, hxu, hxw⟩ := hex_two p hp_path ⟨v, hvF'⟩ hmem_sup hnet hner
          have heq : u.1 = w.1 := F.terminals_are_leaves hK2 v hvK u.1 w.1 hxu hxw
          exact huw (Subtype.ext heq)
        rcases hend with hr | ht
        · have hv0 : v = t₀.1 := congrArg Subtype.val hr
          rw [hv0]
          exact (inst.mem_liftTermSet T t₀.1).mpr ⟨t₀.2, ht₀T⟩
        · have hvt' : v = t.1 := congrArg Subtype.val ht
          rw [hvt']
          exact (inst.mem_liftTermSet T t.1).mpr ⟨t.2, htT⟩
      · have hK1 : K.card = 1 := by
          have : 1 ≤ K.card := Finset.one_le_card.mpr ⟨t₀, hTK ht₀T⟩
          omega
        have hTKeq : T = K := Finset.eq_of_subset_of_card_le hTK (by
          have : 1 ≤ T.card := Finset.one_le_card.mpr ⟨t₀, ht₀T⟩
          omega)
        rw [hTKeq]
        exact hvK
    · intro hvT
      exact ⟨hTsub hvT, inst.liftTermSet_subset T hvT⟩
  have hr₀V' : t₀.1 ∈ V' := hTsub ((inst.mem_liftTermSet T t₀.1).mpr ⟨t₀.2, ht₀T⟩)
  have htree : (H.induce (V' : Set V)).IsTree := by
    have : Nonempty (V' : Set V) := ⟨⟨t₀.1, hr₀V'⟩⟩
    have hconn : (H.induce (V' : Set V)).Connected := by
      have hreach_root : ∀ v : (V' : Set V), (H.induce (V' : Set V)).Reachable ⟨t₀.1, hr₀V'⟩ v := by
        intro ⟨v, hvV'⟩
        obtain ⟨_, hvF, t, htT, hmem_sup⟩ := Finset.mem_filter.mp hvV'
        let p := F.isTree.pathTo r₀ ⟨t.1, hmemF t (hTK htT)⟩
        have hwalk_in : ∀ {a b : V_F} (q : (F.tree.induce V_F).Walk a b)
            (hq : ∀ z ∈ q.support, z.1 ∈ V') (x : V_F) (hx : x ∈ q.support),
              (H.induce (V' : Set V)).Reachable
                ⟨a.1, hq a (SimpleGraph.Walk.start_mem_support q)⟩ ⟨x.1, hq x hx⟩ := by
          intro a b q
          induction q with
          | nil =>
            intro hq x hx
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            subst hx
            exact SimpleGraph.Reachable.refl _
          | @cons a c b hac q' ih =>
            intro hq x hx
            have haV' : a.1 ∈ V' := hq a (SimpleGraph.Walk.start_mem_support _)
            have hcV' : c.1 ∈ V' :=
              hq c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact SimpleGraph.Reachable.refl _
            · have hstep : (H.induce (V' : Set V)).Adj ⟨a.1, haV'⟩ ⟨c.1, hcV'⟩ :=
                ⟨hac, haV', hcV'⟩
              exact hstep.reachable.trans (ih (fun z hz => hq z (List.mem_cons_of_mem _ hz)) x hx')
        have hp_rev_in : ∀ z ∈ p.reverse.support, z.1 ∈ V' := fun z hz => by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          exact Finset.mem_filter.mpr ⟨z.2, z.2, t, htT, hz⟩
        have hmem_rev : (⟨v, hvF⟩ : V_F) ∈ p.reverse.support := by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact hmem_sup
        exact hwalk_in p.reverse hp_rev_in ⟨v, hvF⟩ hmem_rev
      refine ⟨fun a b => (hreach_root a).symm.trans (hreach_root b)⟩
    have hacyc : (H.induce (V' : Set V)).IsAcyclic := by
      let emb : (H.induce (V' : Set V)) →g (F.tree.induce V_F) :=
        { toFun := fun v => ⟨v.1, hV'sub v.2⟩
          map_rel' := fun h => h.1 }
      have hemb_inj : Function.Injective emb := fun a b h =>
        Subtype.ext (congrArg (fun x : V_F => x.1) h)
      intro v p hp
      exact F.isTree.isAcyclic (p.map emb) (hp.map hemb_inj)
    exact ⟨hconn, hacyc⟩
  refine ⟨{
    verts := V'
    tree := H
    verts_inter_terminals := hV'_inter
    tree_le := hHleF.trans F.tree_le
    tree_supported := fun _ _ h => ⟨h.2.1, h.2.2⟩
    isTree := htree
    terminals_are_leaves := fun hT2 t ht u v htu htv => by
      have hK2 : 2 ≤ K.card := hT2.trans (Finset.card_le_card hTK)
      have htK : t ∈ inst.liftTermSet K := by
        obtain ⟨hvt, htT⟩ := (inst.mem_liftTermSet T t).mp ht
        exact (inst.mem_liftTermSet K t).mpr ⟨hvt, hTK htT⟩
      exact F.terminals_are_leaves hK2 t htK u v htu.1 htv.1 }, hHleF, ?_⟩
  rw [FullComponent.cost_eq_subgraphCost, FullComponent.cost_eq_subgraphCost]
  exact inst.subgraphCost_mono hHleF

/-- The hypergraph `inst.hyperedges` of any Steiner tree instance is down-closed
(`main.tex:1161-1162`). -/
theorem SteinerInstance.hyperedges_isDownClosed (inst : SteinerInstance V) :
    IsDownClosed inst.hyperedges := by
  intro K hK T hTne hTK
  obtain ⟨_, ⟨F⟩⟩ := SteinerInstance.mem_hyperedges.mp hK
  obtain ⟨F', _, _⟩ := F.exists_prune hTne hTK
  exact SteinerInstance.mem_hyperedges.mpr ⟨hTne, ⟨F'⟩⟩

/-- The full-component cost `inst.fullCompCost` is non-decreasing (`main.tex:1161-1162`). -/
theorem SteinerInstance.fullCompCost_isNonDecreasing (inst : SteinerInstance V) :
    IsNonDecreasingCost inst.hyperedges inst.fullCompCost := by
  intro S hS T hT hST
  obtain ⟨hSne, _⟩ := SteinerInstance.mem_hyperedges.mp hS
  obtain ⟨_, hTF⟩ := SteinerInstance.mem_hyperedges.mp hT
  obtain ⟨F, hFcost, _⟩ := inst.exists_min_fullComponent hTF
  obtain ⟨F', _, hcost_le⟩ := F.exists_prune hSne hST
  exact (inst.fullCompCost_le F').trans (hcost_le.trans_eq hFcost)

/-- Every connected Steiner tree instance has a feasible solution to `(P)` (using a 2-terminal
full component crossing every cut separating a nonempty proper subset of terminals). -/
theorem SteinerInstance.exists_feasibleP (inst : SteinerInstance V) :
    ∃ x : inst.hyperedges → ℝ, IsFeasibleP inst.hyperedges x := by
  classical
  -- Reuse a simple crossing 2-terminal component for each block of a partition.
  have hcross : ∀ (S : Finset inst.Terminal), S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, ∃ v ∉ S, ({u, v} : Finset inst.Terminal) ∈ inst.hyperedges := by
    intro S ⟨t₁, ht₁⟩ hne
    have hcomp_ne : (Finset.univ \ S).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    obtain ⟨t₂, ht₂⟩ := hcomp_ne
    have ht₂not : t₂ ∉ S := (Finset.mem_sdiff.mp ht₂).2
    obtain ⟨p, hp⟩ := (inst.connected t₁.1 t₁.2 t₂.1 t₂.2).exists_isPath
    -- Find a minimal sub-path of `p` connecting a terminal in `S` to a terminal outside `S`.
    suffices ∀ {a : V} (ha : a ∈ inst.terminals) (haS : (⟨a, ha⟩ : inst.Terminal) ∈ S)
        (q : inst.graph.Walk a t₂.1), q.IsPath →
        ∃ u ∈ S, ∃ v ∉ S, ({u, v} : Finset inst.Terminal) ∈ inst.hyperedges from
      this t₁.2 ht₁ p hp
    intro a ha haS q hq
    induction hlen : q.length using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      cases q with
      | nil =>
        have : (⟨t₂.1, ha⟩ : inst.Terminal) = t₂ := Subtype.ext rfl
        rw [this] at haS
        exact absurd haS ht₂not
      | @cons _ b _ hab q' =>
        have hsplit : ∀ {x r : V} (_hr : r ∈ inst.terminals) (w : inst.graph.Walk x r), w.IsPath →
            ∃ (y : V) (_ : y ∈ inst.terminals)
              (w₁ : inst.graph.Walk x y) (w₂ : inst.graph.Walk y r),
              w₁.IsPath ∧ w₂.IsPath ∧ w₁.length + w₂.length = w.length ∧
              (∀ z ∈ w₁.support, z ≠ y → z ∉ inst.terminals) ∧
              (∀ z ∈ w₁.support, z ∈ w.support) := by
          intro x r hr w hw
          induction w with
          | nil =>
            exact ⟨_, hr, .nil, .nil, .nil, .nil, by simp,
              fun z hz hne => absurd (by simpa using hz) hne, fun z hz => by simpa using hz⟩
          | @cons x c _ hxc w' ihw =>
            by_cases hx : x ∈ inst.terminals
            · exact ⟨x, hx, .nil, .cons hxc w', .nil, hw, by simp,
                fun z hz hne => absurd (by simpa using hz) hne,
                fun z hz => by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                  subst hz; exact SimpleGraph.Walk.start_mem_support _⟩
            · obtain ⟨y, hy, w₁, w₂, hw₁, hw₂, hsum, hinter, hsub⟩ := ihw hr hw.of_cons
              refine ⟨y, hy, .cons hxc w₁, w₂, ?_, hw₂, by simp; omega, ?_, ?_⟩
              · refine SimpleGraph.Walk.IsPath.cons hw₁ fun hmem => ?_
                have hnd := hw.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (hsub _ hmem)
              · intro z hz hne
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact hx
                · exact hinter z hz hne
              · intro z hz
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
                rcases hz with rfl | hz
                · exact Or.inl rfl
                · exact Or.inr (hsub z hz)
        obtain ⟨y, hy, w₁, w₂, hw₁, hw₂, hsum, hinter, hsub⟩ := hsplit t₂.2 q' hq.of_cons
        by_cases hyS : (⟨y, hy⟩ : inst.Terminal) ∈ S
        · exact ih w₂.length (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
            hy hyS w₂ hw₂ rfl
        · let seg : inst.graph.Walk a y := .cons hab w₁
          have hseg_path : seg.IsPath := by
            refine SimpleGraph.Walk.IsPath.cons hw₁ fun hmem => ?_
            have hnd := hq.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (hsub _ hmem)
          let H : SimpleGraph V := SimpleGraph.fromEdgeSet (seg.edges.toFinset : Set (Sym2 V))
          have hH_adj : ∀ u v, H.Adj u v ↔ s(u, v) ∈ seg.edges := fun u v => by
            simp only [H, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset,
              and_iff_left_iff_imp]
            exact fun he => (seg.adj_of_mem_edges he).ne
          have hH_conn : (H.induce (seg.support.toFinset : Set V)).Connected := by
            have hwr : ∀ {x₁ x₂ : V} (w : inst.graph.Walk x₁ x₂) {z : V} (hz : z ∈ w.support),
                ((SimpleGraph.fromEdgeSet (w.edges.toFinset : Set (Sym2 V))).induce
                  (w.support.toFinset : Set V)).Reachable
                  ⟨x₁, List.mem_toFinset.mpr w.start_mem_support⟩
                  ⟨z, List.mem_toFinset.mpr hz⟩ := by
              intro x₁ x₂ w
              induction w with
              | nil =>
                intro z hz
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                subst hz; exact SimpleGraph.Reachable.refl _
              | @cons x₁ x₂ x₃ h₁₂ w' ihw =>
                intro z hz
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact SimpleGraph.Reachable.refl _
                · have hstep : ((SimpleGraph.fromEdgeSet
                      ((SimpleGraph.Walk.cons h₁₂ w').edges.toFinset : Set (Sym2 V))).induce
                      ((SimpleGraph.Walk.cons h₁₂ w').support.toFinset : Set V)).Adj
                      ⟨x₁, List.mem_toFinset.mpr (by simp)⟩
                      ⟨x₂, List.mem_toFinset.mpr
                        (by simp [SimpleGraph.Walk.start_mem_support])⟩ := by
                    simp [SimpleGraph.fromEdgeSet_adj, h₁₂.ne]
                  let f : ((SimpleGraph.fromEdgeSet (w'.edges.toFinset : Set (Sym2 V))).induce
                      (w'.support.toFinset : Set V)) →g
                      ((SimpleGraph.fromEdgeSet
                        ((SimpleGraph.Walk.cons h₁₂ w').edges.toFinset : Set (Sym2 V))).induce
                        ((SimpleGraph.Walk.cons h₁₂ w').support.toFinset : Set V)) :=
                    { toFun := fun v => ⟨v.1, List.mem_toFinset.mpr
                        (List.mem_cons_of_mem x₁ (List.mem_toFinset.mp v.2))⟩
                      map_rel' := fun huv => by
                        simp only [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj,
                          Finset.mem_coe, List.mem_toFinset, SimpleGraph.Walk.edges_cons,
                          List.mem_cons] at huv ⊢
                        exact ⟨Or.inr huv.1, huv.2⟩ }
                  exact hstep.reachable.trans ((ihw hz).map f)
            have : Nonempty (seg.support.toFinset : Set V) :=
              ⟨⟨a, List.mem_toFinset.mpr seg.start_mem_support⟩⟩
            exact ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ =>
              (hwr seg (List.mem_toFinset.mp hu)).symm.trans (hwr seg (List.mem_toFinset.mp hv))⟩
          have hcard_v : Nat.card (seg.support.toFinset : Set V) = seg.length + 1 := by
            rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
              List.toFinset_card_of_nodup hseg_path.support_nodup, SimpleGraph.Walk.length_support]
          have hcard_e :
              Nat.card (H.induce (seg.support.toFinset : Set V)).edgeSet ≤ seg.length := by
            have hle : (H.induce (seg.support.toFinset : Set V)).edgeFinset.card ≤
                seg.edges.toFinset.card := by
              refine Finset.card_le_card_of_injOn (fun e => Sym2.map Subtype.val e) ?_
                (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
              intro e he
              induction e using Sym2.ind with
              | _ u v =>
                simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                  SimpleGraph.induce_adj] at he
                simp only [Finset.mem_coe, List.mem_toFinset]
                exact (hH_adj u.1 v.1).mp he
            calc Nat.card (H.induce (seg.support.toFinset : Set V)).edgeSet
                = (H.induce (seg.support.toFinset : Set V)).edgeFinset.card := by
                  rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
              _ ≤ seg.edges.toFinset.card := hle
              _ ≤ seg.edges.length := List.toFinset_card_le _
              _ = seg.length := SimpleGraph.Walk.length_edges seg
          have hH_tree : (H.induce (seg.support.toFinset : Set V)).IsTree := by
            have hge : Nat.card (seg.support.toFinset : Set V) ≤
                Nat.card (H.induce (seg.support.toFinset : Set V)).edgeSet + 1 := by
              obtain ⟨T, hTle, hTtree⟩ := hH_conn.exists_isTree_le
              have hTeq := (SimpleGraph.isTree_iff_connected_and_card.mp hTtree).2
              have hTe : Nat.card T.edgeSet ≤
                  Nat.card (H.induce (seg.support.toFinset : Set V)).edgeSet := by
                rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
                exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTle) (Set.toFinite _)
              omega
            rw [SimpleGraph.isTree_iff_connected_and_card]
            exact ⟨hH_conn, by omega⟩
          have hstart : ∀ {x₁ x₂ : V} (w : inst.graph.Walk x₁ x₂), w.IsPath →
              ∀ u v, s(x₁, u) ∈ w.edges → s(x₁, v) ∈ w.edges → u = v := by
            intro x₁ x₂ w hw u v hu hv
            cases w with
            | nil => simp at hu
            | @cons _ z _ hxz w' =>
              have hnd := hw.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              have hnot : ∀ e ∈ w'.edges, x₁ ∉ e := fun e he hx₁ =>
                hnd.1 (SimpleGraph.Walk.mem_support_of_mem_edges he hx₁)
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hu hv
              rcases hu with hu | hu
              · rcases hv with hv | hv
                · rw [Sym2.eq_iff] at hu hv
                  rcases hu with ⟨_, rfl⟩ | ⟨h1, _⟩
                  · rcases hv with ⟨_, rfl⟩ | ⟨h2, _⟩
                    · rfl
                    · exact absurd h2 hxz.ne
                  · exact absurd h1 hxz.ne
                · exact absurd (Sym2.mem_mk_left x₁ v) (hnot _ hv)
              · exact absurd (Sym2.mem_mk_left x₁ u) (hnot _ hu)
          let F : inst.FullComponent {⟨a, ha⟩, ⟨y, hy⟩} :=
            { verts := seg.support.toFinset
              tree := H
              verts_inter_terminals := by
                ext z
                rw [Finset.mem_inter, List.mem_toFinset, inst.mem_liftTermSet]
                constructor
                · rintro ⟨hzs, hzt⟩
                  simp only [seg, SimpleGraph.Walk.support_cons, List.mem_cons] at hzs
                  rcases hzs with rfl | hzs
                  · exact ⟨hzt, by simp⟩
                  · by_cases hzy : z = y
                    · subst hzy; exact ⟨hzt, by simp⟩
                    · exact absurd hzt (hinter z hzs hzy)
                · rintro ⟨hzt, hzmem⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hzmem
                  rcases hzmem with rfl | rfl
                  · exact ⟨seg.start_mem_support, ha⟩
                  · exact ⟨seg.end_mem_support, hy⟩
              tree_le := fun _ _ huv => seg.adj_of_mem_edges ((hH_adj _ _).mp huv)
              tree_supported := fun _ _ huv => by
                have he := (hH_adj _ _).mp huv
                exact ⟨List.mem_toFinset.mpr (seg.fst_mem_support_of_mem_edges he),
                  List.mem_toFinset.mpr (seg.snd_mem_support_of_mem_edges he)⟩
              isTree := hH_tree
              terminals_are_leaves := fun _ t ht u v htu htv => by
                obtain ⟨_, htmem⟩ := (inst.mem_liftTermSet _ t).mp ht
                simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at htmem
                rcases htmem with rfl | rfl
                · exact hstart seg hseg_path u v ((hH_adj _ _).mp htu) ((hH_adj _ _).mp htv)
                · exact hstart seg.reverse hseg_path.reverse u v
                    (by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
                        exact (hH_adj _ _).mp htu)
                    (by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
                        exact (hH_adj _ _).mp htv) }
          exact ⟨⟨a, ha⟩, haS, ⟨y, hy⟩, hyS,
            SteinerInstance.mem_hyperedges.mpr ⟨⟨⟨a, ha⟩, by simp⟩, ⟨F⟩⟩⟩
  refine ⟨fun _ => 2, isFeasibleP_iff.mpr ⟨fun _ => by norm_num, fun π => ?_⟩⟩
  by_cases htop : π = ⊤
  · subst htop
    have hrt : rank (⊤ : Setoid inst.Terminal) = 1 := rank_eq_one_iff.mpr rfl
    rw [hrt]
    simp only [Nat.cast_one, sub_self]
    exact Finset.sum_nonneg fun K _ => by positivity
  · have hq : Finite (Quotient π) := Quotient.finite π
    let _ : Fintype (Quotient π) := Fintype.ofFinite _
    have hex_edge : ∀ c : Quotient π, ∃ K : inst.hyperedges,
        K.1.card = 2 ∧ ∃ u ∈ K.1, Quotient.mk π u = c ∧ rankContrib π K.1 = 1 := by
      intro c
      have hne_univ : part π c ≠ Finset.univ := by
        intro huniv
        have hr1 : rank π = 1 := by
          rw [rank_eq_card_quotient]
          refine Fintype.card_eq_one_iff.mpr ⟨c, fun c' => ?_⟩
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c'
          have : x ∈ part π c := huniv ▸ Finset.mem_univ x
          exact (mem_part π c x).mp this
        exact htop (rank_eq_one_iff.mp hr1)
      obtain ⟨u, hu, v, hv, hmem⟩ := hcross (part π c) (part_nonempty π c) hne_univ
      have huv_ne : u ≠ v := fun h => hv (h ▸ hu)
      have hq_ne : Quotient.mk π u ≠ Quotient.mk π v := by
        intro heq
        have hvc : v ∈ part π c := (mem_part π c v).mpr (heq.symm.trans ((mem_part π c u).mp hu))
        exact hv hvc
      refine ⟨⟨{u, v}, hmem⟩, Finset.card_pair huv_ne, u, by simp, (mem_part π c u).mp hu, ?_⟩
      have ht : touchedParts π {u, v} = {Quotient.mk π u, Quotient.mk π v} := by
        rw [touchedParts_eq_image]
        simp
      rw [rankContrib_eq_card_touchedParts_sub_one, ht, Finset.card_pair hq_ne]
    choose f hf_card hf_u hf_eq hf_rc using hex_edge
    let A : Finset inst.hyperedges := Finset.univ.image f
    have hcard_le : rank π ≤ 2 * A.card := by
      rw [rank_eq_card_quotient]
      have hfib : ∀ K ∈ A, (Finset.univ.filter fun c : Quotient π => f c = K).card ≤ 2 := by
        intro K hK
        obtain ⟨c₀, _, rfl⟩ := Finset.mem_image.mp hK
        have hsub : (Finset.univ.filter fun c : Quotient π => f c = f c₀) ⊆
            touchedParts π (f c₀).1 := by
          intro c hc
          have heq : f c = f c₀ := (Finset.mem_filter.mp hc).2
          exact mem_touchedParts.mpr ⟨hf_u c, heq ▸ hf_eq c, (hf_rc c).1⟩
        calc (Finset.univ.filter fun c : Quotient π => f c = f c₀).card
            ≤ (touchedParts π (f c₀).1).card := Finset.card_le_card hsub
          _ ≤ (f c₀).1.card := by rw [touchedParts_eq_image]; exact Finset.card_image_le
          _ = 2 := hf_card c₀
      have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := A)
        (fun c _ => Finset.mem_image_of_mem f (Finset.mem_univ c))
      calc Fintype.card (Quotient π)
          = ∑ K ∈ A, (Finset.univ.filter fun c : Quotient π => f c = K).card := hpart
        _ ≤ ∑ _K ∈ A, 2 := Finset.sum_le_sum hfib
        _ = 2 * A.card := by simp [mul_comm]
    have hsum_A : (2 * A.card : ℝ) ≤ ∑ K : inst.hyperedges, (2 : ℝ) * (rankContrib π K.1 : ℝ) := by
      calc (2 * A.card : ℝ)
          = ∑ _K ∈ A, (2 : ℝ) := by simp [mul_comm]
        _ = ∑ K ∈ A, (2 : ℝ) * (rankContrib π K.1 : ℝ) := by
            refine Finset.sum_congr rfl fun K hK => ?_
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hK
            rw [(hf_rc c).2]; simp
        _ ≤ ∑ K : inst.hyperedges, (2 : ℝ) * (rankContrib π K.1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => by positivity
    have hcast : (rank π : ℝ) ≤ (2 * A.card : ℝ) := by exact_mod_cast hcard_le
    linarith

/-- **Theorem `theorem:p-pu`** (`main.tex:1143-1146`): for every Steiner tree instance,
$\mathrm{OPT}(\mathcal{P}') = \mathrm{OPT}(\mathcal{P})$. -/
theorem optP'_eq_optP (inst : SteinerInstance V) : inst.optP' = inst.optP := by
  rw [inst.optP'_eq, inst.optP_eq]
  exact optP'_eq_optP_of_downClosed (fun K _ => inst.fullCompCost_nonneg K)
    inst.hyperedges_isDownClosed inst.fullCompCost_isNonDecreasing inst.exists_feasibleP

end SteinerPruning

/-! ### Section 3.2: Partition and Subtour Elimination Relaxations (`theorem:spe`) -/

section PartitionVsSubtour

variable {R : Type*}

/-- **Theorem `theorem:spe`** (`main.tex:1205-1237`): the feasible regions of `(P')` and `(S)` are
identical. -/
theorem isFeasibleP'_iff_isFeasibleS [Fintype R] [DecidableEq R] [Nonempty R]
    (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) :
    IsFeasibleP' 𝒦 x ↔ IsFeasibleS 𝒦 x := by
  classical
  rw [isFeasibleP'_iff, isFeasibleP_iff, isFeasibleS_iff]
  constructor
  · rintro ⟨⟨hx0, hxP⟩, heq⟩
    refine ⟨hx0, heq, fun S => ?_⟩
    by_cases hS : S.Nonempty
    · let π : Setoid R := mergePartition (⊥ : Setoid R) S
      have hq : Finite (Quotient π) := Quotient.finite π
      let _ : Fintype (Quotient π) := Fintype.ofFinite _
      have hrc_K : ∀ K : Finset R, setRank K = rankContrib π K + setRank (K ∩ S) := by
        intro K
        rw [lemma_rc π K]
        congr 1
        obtain ⟨s₀, hs₀⟩ := hS
        let c₀ : Quotient π := Quotient.mk π s₀
        have hpart_c₀ : part π c₀ = S := by
          ext a
          rw [mem_part]
          simp only [c₀, Quotient.eq, π, mergePartition_rel_iff]
          constructor
          · rintro (rfl | ⟨⟨s, hs, has⟩, _⟩)
            · exact hs₀
            · exact (show a = s from has) ▸ hs
          · intro ha
            exact Or.inr ⟨⟨a, ha, rfl⟩, ⟨s₀, hs₀, rfl⟩⟩
        have hpart_other : ∀ c : Quotient π, c ≠ c₀ → (part π c).card ≤ 1 := by
          intro c hne
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          rw [mem_part] at ha hb
          have hrel := (mergePartition_rel_iff (⊥ : Setoid R) S a b).mp
            (Quotient.exact (ha.trans hb.symm))
          rcases hrel with rfl | ⟨⟨s, hs, has⟩, _⟩
          · rfl
          · have haS : a ∈ S := (show a = s from has) ▸ hs
            have hc_eq : Quotient.mk π a = c₀ :=
              Quotient.sound ((mergePartition_rel_iff (⊥ : Setoid R) S a s₀).mpr
                (Or.inr ⟨⟨a, haS, rfl⟩, ⟨s₀, hs₀, rfl⟩⟩))
            exact absurd (ha.symm.trans hc_eq) hne
        rw [Finset.sum_eq_single c₀]
        · rw [hpart_c₀]
        · intro c _ hne
          have hle : (K ∩ part π c).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (hpart_other c hne)
          rw [setRank_eq_card_sub_one]
          omega
        · intro h; exact absurd (Finset.mem_univ c₀) h
      have hrank_eq : rank π + setRank S = Fintype.card R := by
        have hdrop := rankContrib_eq_rank_sub_merge (⊥ : Setoid R) S
        rw [rankContrib_bot, rank_bot, Nat.card_eq_fintype_card] at hdrop
        exact hdrop
      have hsum_split : (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) +
          (∑ K : 𝒦, x K * (setRank (K.1 ∩ S) : ℝ)) =
          ∑ K : 𝒦, x K * (setRank K.1 : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ => ?_
        have hcast : (setRank K.1 : ℝ) = (rankContrib π K.1 : ℝ) + (setRank (K.1 ∩ S) : ℝ) := by
          exact_mod_cast hrc_K K.1
        rw [hcast, mul_add]
      have hsr_univ : (setRank (Finset.univ : Finset R) : ℝ) = (Fintype.card R : ℝ) - 1 := by
        rw [setRank_eq_card_sub_one, Finset.card_univ]
        have hpos : 1 ≤ Fintype.card R := Fintype.card_pos
        push_cast [hpos]
        rfl
      have hrank_cast : (rank π : ℝ) + (setRank S : ℝ) = (Fintype.card R : ℝ) := by
        exact_mod_cast hrank_eq
      have hπ := hxP π
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp
  · rintro ⟨hx0, heq, hsub⟩
    refine ⟨⟨hx0, fun π => ?_⟩, heq⟩
    have hq : Finite (Quotient π) := Quotient.finite π
    let _ : Fintype (Quotient π) := Fintype.ofFinite _
    have hsum_parts : ∑ c : Quotient π, ∑ K : 𝒦, x K * (setRank (K.1 ∩ part π c) : ℝ) ≤
        ∑ c : Quotient π, (setRank (part π c) : ℝ) :=
      Finset.sum_le_sum fun c _ => hsub (part π c)
    have hlhs : (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) +
        ∑ c : Quotient π, ∑ K : 𝒦, x K * (setRank (K.1 ∩ part π c) : ℝ) =
        ∑ K : 𝒦, x K * (setRank K.1 : ℝ) := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [← Finset.mul_sum, ← mul_add]
      congr 1
      have hrc := lemma_rc π K.1
      exact_mod_cast hrc.symm
    have hrhs : (rank π - 1 : ℝ) + ∑ c : Quotient π, (setRank (part π c) : ℝ) =
        (setRank (Finset.univ : Finset R) : ℝ) := by
      have hrc_univ := lemma_rc π (Finset.univ : Finset R)
      have hrc_eq : rankContrib π (Finset.univ : Finset R) = rank π - 1 := by
        have ht : touchedParts π (Finset.univ : Finset R) = Finset.univ := by
          ext c
          simp only [mem_touchedParts, Finset.mem_univ, true_and, iff_true]
          exact Quotient.exists_rep c
        rw [rankContrib_eq_card_touchedParts_sub_one, ht, Finset.card_univ, rank_eq_card_quotient]
      rw [hrc_eq] at hrc_univ
      have hpos : 1 ≤ rank π := rank_pos π
      have hcast : ((rank π - 1 : ℕ) : ℝ) +
          ∑ c : Quotient π, (setRank (Finset.univ ∩ part π c) : ℝ) =
          (setRank (Finset.univ : Finset R) : ℝ) := by
        exact_mod_cast hrc_univ.symm
      simp only [Finset.univ_inter] at hcast
      push_cast [hpos] at hcast
      exact hcast
    linarith

/-- **Theorem `theorem:spe` (optimal values)**: $\mathrm{OPT}(\mathcal{P}') =
\mathrm{OPT}(\mathcal{S})$. -/
theorem optP'_eq_optS [Fintype R] [DecidableEq R] [Nonempty R]
    (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) :
    optP' 𝒦 C = optS 𝒦 C := by
  rw [optP'_eq_sInf, optS_eq_sInf]
  congr 2
  ext x
  exact isFeasibleP'_iff_isFeasibleS 𝒦 x

/-- Instance-level corollary of Theorem `theorem:spe`: $\mathrm{OPT}(\mathcal{P}') =
\mathrm{OPT}(\mathcal{S})$ on every Steiner tree instance. -/
theorem SteinerInstance.optP'_eq_optS {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) : inst.optP' = inst.optS := by
  rw [inst.optP'_eq, inst.optS_eq]
  exact Papers.arxiv_0910_0281.optP'_eq_optS inst.hyperedges inst.fullCompCost

end PartitionVsSubtour

end Papers.arxiv_0910_0281
