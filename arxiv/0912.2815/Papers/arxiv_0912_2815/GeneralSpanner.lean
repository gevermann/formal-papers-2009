module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Peleg, Liam Roditty, "Relaxed
   spanners for directed disk graphs", arXiv:0912.2815, https://arxiv.org/abs/0912.2815.
   Original paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0912_2815.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Spanners for General Directed Disk Graphs

This module formalizes Section 3.1 (`\label{s:DG}`, `main.tex:447-656`) of
David Peleg and Liam Roditty, *Relaxed spanners for directed disk graphs* (`arXiv:0912.2815`):

## Main definitions

- `Papers.arxiv_0912_2815.levelRadius`: level threshold `M_i = Mmax / (1 + α)^i`.
- `Papers.arxiv_0912_2815.maxLevel`: maximal level `⌊log_{1+α}(Mmax / wmin)⌋`.
- `Papers.arxiv_0912_2815.scaleLevel`: unique level `ℓ(x)` with `M_{i+1} < x ≤ M_i` (or
  `maxLevel + 1` if `x ≤ M_{maxLevel + 1}`).
- `Papers.arxiv_0912_2815.pivots` and `Papers.arxiv_0912_2815.nearestPivot`: greedy
  hierarchical pivot sets `P_i` and nearest-neighbor operator `NN(x, P_i)`.
- `Papers.arxiv_0912_2815.stageEdges` and `Papers.arxiv_0912_2815.diskSpanner`: Algorithm
  `disk-spanner` (Figure 2, `main.tex:523-553`).

## Main results

- `Papers.arxiv_0912_2815.diskSpanner_edge_stretch` and
  `Papers.arxiv_0912_2815.diskSpanner_isSpanner`: **Lemma 1 (Stretch)** (`main.tex:555-560`),
  proving that `H = diskSpanner` is a `(1 + ε)`-spanner of `I(V, E, r)` whenever
  `4 * β * (1 + ε) ≤ ε` (including the paper's `α = β < ε / 6` choice for `0 < ε ≤ 1 / 4`,
  `diskSpanner_isSpanner_alpha_eq_beta`).
- `Papers.arxiv_0912_2815.stretch_ineq_counterexample`: concrete witness showing the inequality
  `1 + 4εβ + 4β + α ≤ 1 + ε` (`main.tex:602`) fails for `ε = 1, α = β = 1 / 7 < ε / 6`.
- `Papers.arxiv_0912_2815.diskSpanner_stage_inDegree_le`: **Lemma 3**
  (`main.tex:632-636`), bounding incoming stage-`i` edges of any `y ∈ V` by
  `(4 * (1 + α) / β + 5) ^ d = O(ε^{-d})`.
- `Papers.arxiv_0912_2815.diskSpanner_edgeCount_le`: total edge bound
  `n * (maxLevel + 1) * (4 * (1 + α) / β + 5) ^ d = O(n / ε^d * log M)`.
-/

public section

namespace Papers.arxiv_0912_2815

/-! ### Geometric Level Grid `M_i = Mmax / (1 + α)^i` -/

/-- The `i`-th level threshold `M_i = Mmax / (1 + α)^i`. -/
noncomputable def levelRadius (Mmax α : ℝ) (i : ℕ) : ℝ :=
  Mmax / (1 + α) ^ i

/-- `levelRadius Mmax α 0 = Mmax`. -/
@[simp]
theorem levelRadius_zero (Mmax α : ℝ) : levelRadius Mmax α 0 = Mmax := by
  simp [levelRadius]

/-- `levelRadius` is positive when `Mmax > 0` and `α > 0`. -/
theorem levelRadius_pos {Mmax α : ℝ} (hM : 0 < Mmax) (hα : 0 < α) (i : ℕ) :
    0 < levelRadius Mmax α i := by
  unfold levelRadius
  positivity

/-- Recurrence `M_i = (1 + α) * M_{i+1}`. -/
theorem levelRadius_eq_mul_succ {Mmax α : ℝ} (hα : 0 < α) (i : ℕ) :
    levelRadius Mmax α i = (1 + α) * levelRadius Mmax α (i + 1) := by
  unfold levelRadius
  have h1 : (1 + α) ≠ 0 := by linarith
  have h2 : (1 + α) ^ i ≠ 0 := pow_ne_zero i h1
  rw [pow_succ]
  field_simp

/-- Ratio between two levels `j ≤ i`: `M_j = (1 + α)^(i - j) * M_i`. -/
theorem levelRadius_eq_pow_mul {Mmax α : ℝ} (hα : 0 < α) {j i : ℕ} (hji : j ≤ i) :
    levelRadius Mmax α j = (1 + α) ^ (i - j) * levelRadius Mmax α i := by
  unfold levelRadius
  have h1 : (1 + α) ≠ 0 := by linarith
  have hi : j + (i - j) = i := by omega
  conv_rhs => rw [← hi, pow_add]
  field_simp
  rw [Nat.add_sub_cancel_left]

/-- `levelRadius` is strictly antitone in `i` when `Mmax > 0` and `α > 0`. -/
theorem levelRadius_strictAnti {Mmax α : ℝ} (hM : 0 < Mmax) (hα : 0 < α) :
    StrictAnti (levelRadius Mmax α) := by
  intro j i hji
  rw [levelRadius_eq_pow_mul hα hji.le]
  have hpos : 0 < levelRadius Mmax α i := levelRadius_pos hM hα i
  have hpow : (1 : ℝ) < (1 + α) ^ (i - j) := one_lt_pow₀ (by linarith) (by omega)
  nlinarith

/-- `levelRadius` is antitone in `i` when `Mmax > 0` and `α > 0`. -/
theorem levelRadius_anti {Mmax α : ℝ} (hM : 0 < Mmax) (hα : 0 < α) :
    Antitone (levelRadius Mmax α) :=
  (levelRadius_strictAnti hM hα).antitone

/-- Maximal level index `⌊log_{1+α}(Mmax / wmin)⌋`. -/
noncomputable def maxLevel (Mmax wmin α : ℝ) : ℕ :=
  Nat.floor (Real.log (Mmax / wmin) / Real.log (1 + α))

/-- At `maxLevel + 1`, the level threshold falls strictly below `wmin`. -/
theorem levelRadius_maxLevel_succ_lt {Mmax wmin α : ℝ} (hw : 0 < wmin) (hM : wmin ≤ Mmax)
    (hα : 0 < α) : levelRadius Mmax α (maxLevel Mmax wmin α + 1) < wmin := by
  unfold levelRadius maxLevel
  have hlog_pos : 0 < Real.log (1 + α) := Real.log_pos (by linarith)
  have hlt : Real.log (Mmax / wmin) / Real.log (1 + α) <
      (Nat.floor (Real.log (Mmax / wmin) / Real.log (1 + α)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : Real.log (Mmax / wmin) <
      ((Nat.floor (Real.log (Mmax / wmin) / Real.log (1 + α)) + 1 : ℕ) : ℝ) *
        Real.log (1 + α) := by
    push_cast
    exact (div_lt_iff₀ hlog_pos).mp hlt
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log (div_pos (hw.trans_le hM) hw), ← Real.log_pow,
    Real.exp_log (by positivity)] at hexp
  have hpow_pos : (0 : ℝ) < (1 + α) ^ (Nat.floor (Real.log (Mmax / wmin) / Real.log (1 + α)) + 1) :=
    by positivity
  rw [div_lt_iff₀ hpow_pos]
  have := (div_lt_iff₀ hw).mp hexp
  linarith

/-- Any `x ∈ [wmin, Mmax]` lies in a unique half-open level interval `(M_{i+1}, M_i]` with
`i ≤ maxLevel Mmax wmin α`. -/
theorem exists_level_of_mem_Icc {Mmax wmin α x : ℝ} (hw : 0 < wmin) (hM : wmin ≤ Mmax)
    (hα : 0 < α) (hx₁ : wmin ≤ x) (hx₂ : x ≤ Mmax) :
    ∃ i ≤ maxLevel Mmax wmin α,
      levelRadius Mmax α (i + 1) < x ∧ x ≤ levelRadius Mmax α i := by
  have hMpos : 0 < Mmax := hw.trans_le hM
  have hex : ∃ k : ℕ, levelRadius Mmax α k < x :=
    ⟨maxLevel Mmax wmin α + 1, (levelRadius_maxLevel_succ_lt hw hM hα).trans_le hx₁⟩
  classical
  let k := Nat.find hex
  have hk_lt : levelRadius Mmax α k < x := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, levelRadius_zero] at hk_lt
    linarith
  have hk_le : k ≤ maxLevel Mmax wmin α + 1 :=
    Nat.find_min' hex ((levelRadius_maxLevel_succ_lt hw hM hα).trans_le hx₁)
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · simpa [Nat.sub_add_cancel hk_pos] using hk_lt
  · have hnot := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
    exact le_of_not_gt hnot

/-- The level index `scaleLevel Mmax wmin α x`: the unique `i ≤ maxLevel` with
`M_{i+1} < x ≤ M_i`, or `maxLevel + 1` if `x ≤ M_{maxLevel + 1}`. -/
noncomputable def scaleLevel (Mmax wmin α x : ℝ) : ℕ := by
  classical
  exact if h : ∃ i ≤ maxLevel Mmax wmin α,
      levelRadius Mmax α (i + 1) < x ∧ x ≤ levelRadius Mmax α i
    then Nat.find h
    else maxLevel Mmax wmin α + 1

/-- Uniqueness of level membership: if `i ≤ maxLevel` and `M_{i+1} < x ≤ M_i`, then
`scaleLevel Mmax wmin α x = i`. -/
theorem scaleLevel_eq_of_mem {Mmax wmin α x : ℝ} {i : ℕ} (hM : 0 < Mmax) (hα : 0 < α)
    (hi : i ≤ maxLevel Mmax wmin α) (hlo : levelRadius Mmax α (i + 1) < x)
    (hhi : x ≤ levelRadius Mmax α i) :
    scaleLevel Mmax wmin α x = i := by
  classical
  have hex : ∃ j ≤ maxLevel Mmax wmin α,
      levelRadius Mmax α (j + 1) < x ∧ x ≤ levelRadius Mmax α j := ⟨i, hi, hlo, hhi⟩
  unfold scaleLevel
  simp only [hex, ↓reduceDIte]
  obtain ⟨_, hjlo, hjhi⟩ := Nat.find_spec hex
  set j := Nat.find hex
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : levelRadius Mmax α i ≤ levelRadius Mmax α (j + 1) :=
      levelRadius_anti hM hα hlt
    linarith
  · have h1 : levelRadius Mmax α j ≤ levelRadius Mmax α (i + 1) :=
      levelRadius_anti hM hα hgt
    linarith

/-- For `x ∈ [wmin, Mmax]`, `scaleLevel Mmax wmin α x` satisfies `≤ maxLevel` and
`M_{i+1} < x ≤ M_i`. -/
theorem scaleLevel_spec {Mmax wmin α x : ℝ} (hw : 0 < wmin) (hM : wmin ≤ Mmax) (hα : 0 < α)
    (hx₁ : wmin ≤ x) (hx₂ : x ≤ Mmax) :
    scaleLevel Mmax wmin α x ≤ maxLevel Mmax wmin α ∧
      levelRadius Mmax α (scaleLevel Mmax wmin α x + 1) < x ∧
      x ≤ levelRadius Mmax α (scaleLevel Mmax wmin α x) := by
  obtain ⟨i, hi, hlo, hhi⟩ := exists_level_of_mem_Icc hw hM hα hx₁ hx₂
  rw [scaleLevel_eq_of_mem (hw.trans_le hM) hα hi hlo hhi]
  exact ⟨hi, hlo, hhi⟩

/-- For any `x ≤ Mmax`, we always have `x ≤ levelRadius Mmax α (scaleLevel Mmax wmin α x)`. -/
theorem le_levelRadius_scaleLevel {Mmax wmin α x : ℝ} (hx : x ≤ Mmax) :
    x ≤ levelRadius Mmax α (scaleLevel Mmax wmin α x) := by
  classical
  unfold scaleLevel
  by_cases h : ∃ i ≤ maxLevel Mmax wmin α,
      levelRadius Mmax α (i + 1) < x ∧ x ≤ levelRadius Mmax α i
  · simp only [h, ↓reduceDIte]
    exact (Nat.find_spec h).2.2
  · simp only [h, ↓reduceDIte]
    by_contra hlt
    push Not at hlt
    have hex : ∃ k : ℕ, levelRadius Mmax α k < x := ⟨maxLevel Mmax wmin α + 1, hlt⟩
    let k := Nat.find hex
    have hk_lt : levelRadius Mmax α k < x := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, levelRadius_zero] at hk_lt
      linarith
    have hk_le : k ≤ maxLevel Mmax wmin α + 1 := Nat.find_min' hex hlt
    have hprev : x ≤ levelRadius Mmax α (k - 1) :=
      le_of_not_gt (Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos))
    exact h ⟨k - 1, by omega, by simpa [Nat.sub_add_cancel hk_pos] using hk_lt, hprev⟩

/-- If `scaleLevel Mmax wmin α x < i`, then `levelRadius Mmax α i < x`. -/
theorem levelRadius_lt_of_scaleLevel_lt {Mmax wmin α x : ℝ} {i : ℕ} (hM : 0 < Mmax)
    (hα : 0 < α) (hi : i ≤ maxLevel Mmax wmin α) (hlt : scaleLevel Mmax wmin α x < i) :
    levelRadius Mmax α i < x := by
  classical
  unfold scaleLevel at hlt
  by_cases h : ∃ j ≤ maxLevel Mmax wmin α,
      levelRadius Mmax α (j + 1) < x ∧ x ≤ levelRadius Mmax α j
  · simp only [h, ↓reduceDIte] at hlt
    have hj := (Nat.find_spec h).2.1
    have hle : levelRadius Mmax α i ≤ levelRadius Mmax α (Nat.find h + 1) :=
      levelRadius_anti hM hα hlt
    linarith
  · simp only [h, ↓reduceDIte] at hlt
    omega

/-! ### Greedy Hierarchical Pivot Sets `P_i` and Nearest Neighbor `NN(x, P_i)` -/

/-- Canonical enumeration of all vertices in a finite type. -/
noncomputable def vertexList (V : Type*) [Fintype V] : List V :=
  (Finset.univ : Finset V).toList

/-- Greedily extend a pivot set `P` over a list of candidate vertices `cand`, inserting a vertex
`v` whenever every existing pivot in `acc` is strictly further than `thresh` from `v`. -/
noncomputable def extendPivots {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (cand : List V) (thresh : ℝ) : Finset V := by
  classical
  exact cand.foldl (fun acc v ↦ if ∀ p ∈ acc, thresh < dist p v then insert v acc else acc) P

private lemma extendPivots_subset {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (cand : List V) (thresh : ℝ) :
    P ⊆ extendPivots P cand thresh := by
  classical
  unfold extendPivots
  induction cand generalizing P with
  | nil => exact Finset.Subset.rfl
  | cons v vs ih =>
    simp only [List.foldl_cons]
    refine Finset.Subset.trans ?_ (ih _)
    split_ifs
    · exact Finset.subset_insert v P
    · exact Finset.Subset.rfl

private lemma extendPivots_mem_or {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (cand : List V) (thresh : ℝ) {u : V}
    (hu : u ∈ extendPivots P cand thresh) : u ∈ P ∨ u ∈ cand := by
  classical
  unfold extendPivots at hu
  induction cand generalizing P with
  | nil => exact Or.inl hu
  | cons v vs ih =>
    simp only [List.foldl_cons] at hu
    rcases ih _ hu with hstep | htail
    · split_ifs at hstep
      · rcases Finset.mem_insert.mp hstep with rfl | hP
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl hP
      · exact Or.inl hstep
    · exact Or.inr (List.mem_cons_of_mem v htail)

private lemma extendPivots_separated {V : Type*} [PseudoMetricSpace V]
    {P : Finset V} (cand : List V) {thresh : ℝ}
    (hsep : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → thresh < dist p₁ p₂) :
    ∀ p₁ ∈ extendPivots P cand thresh, ∀ p₂ ∈ extendPivots P cand thresh,
      p₁ ≠ p₂ → thresh < dist p₁ p₂ := by
  classical
  unfold extendPivots
  induction cand generalizing P with
  | nil => exact hsep
  | cons v vs ih =>
    simp only [List.foldl_cons]
    refine ih ?_
    split_ifs with hfar
    · intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
        rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
      · exact absurd rfl hne
      · rw [dist_comm]; exact hfar p₂ hp₂'
      · exact hfar p₁ hp₁'
      · exact hsep p₁ hp₁' p₂ hp₂' hne
    · exact hsep

private lemma extendPivots_cover {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (cand : List V) {thresh : ℝ} (hth : 0 ≤ thresh)
    {v : V} (hv : v ∈ cand) :
    ∃ p ∈ extendPivots P cand thresh, dist p v ≤ thresh := by
  classical
  unfold extendPivots
  induction cand generalizing P with
  | nil => cases hv
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl | hv_tail
    · split_ifs with hfar
      · refine ⟨v, extendPivots_subset _ ws thresh (Finset.mem_insert_self v P), ?_⟩
        rw [dist_self]; exact hth
      · push Not at hfar
        obtain ⟨p, hpP, hdist⟩ := hfar
        exact ⟨p, extendPivots_subset _ ws thresh hpP, hdist⟩
    · exact ih _ hv_tail

/-- Stage-`i` pivot set `P_i` of Algorithm `disk-spanner`: monotonically extended across stages
`0, 1, ..., i` over all vertices with `r(v) ≥ M_{i+1}` and separation threshold `β * M_{i+1}`. -/
noncomputable def pivots {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) : ℕ → Finset V
  | 0 => by
    classical
    exact extendPivots ∅
      ((vertexList V).filter fun v ↦ decide (levelRadius Mmax α 1 ≤ r v))
      (β * levelRadius Mmax α 1)
  | i + 1 => by
    classical
    exact extendPivots (pivots r Mmax α β i)
      ((vertexList V).filter fun v ↦ decide (levelRadius Mmax α (i + 2) ≤ r v))
      (β * levelRadius Mmax α (i + 2))

/-- Pivot sets are monotone in the stage index: `P_i ⊆ P_j` for `i ≤ j`. -/
theorem pivots_mono {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) {i j : ℕ} (hij : i ≤ j) :
    pivots r Mmax α β i ⊆ pivots r Mmax α β j := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (extendPivots_subset _ _ _)

/-- Every two distinct pivots in `P_i` are at distance strictly greater than `β * M_{i+1}`. -/
theorem pivots_separated {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax α β : ℝ} (hM : 0 < Mmax) (hα : 0 < α) (hβ : 0 < β) (i : ℕ) :
    ∀ p₁ ∈ pivots r Mmax α β i, ∀ p₂ ∈ pivots r Mmax α β i, p₁ ≠ p₂ →
      β * levelRadius Mmax α (i + 1) < dist p₁ p₂ := by
  induction i with
  | zero =>
    refine extendPivots_separated _ ?_
    intro _ hp₁
    exact absurd hp₁ (Finset.notMem_empty _)
  | succ i ih =>
    refine extendPivots_separated _ ?_
    intro p₁ hp₁ p₂ hp₂ hne
    have hlt : β * levelRadius Mmax α (i + 2) < β * levelRadius Mmax α (i + 1) :=
      mul_lt_mul_of_pos_left (levelRadius_strictAnti hM hα (Nat.lt_succ_self (i + 1))) hβ
    exact hlt.trans (ih p₁ hp₁ p₂ hp₂ hne)

/-- Every vertex `v` with `r(v) ≥ M_{i+1}` has a pivot in `P_i` within distance `β * M_{i+1}`. -/
theorem pivots_cover {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax α β : ℝ} (hM : 0 < Mmax) (hα : 0 < α) (hβ : 0 < β) (i : ℕ)
    {v : V} (hrv : levelRadius Mmax α (i + 1) ≤ r v) :
    ∃ p ∈ pivots r Mmax α β i, dist p v ≤ β * levelRadius Mmax α (i + 1) := by
  classical
  have hmem : v ∈ (vertexList V).filter (fun w ↦ decide (levelRadius Mmax α (i + 1) ≤ r w)) := by
    rw [List.mem_filter]
    exact ⟨Finset.mem_toList.mpr (Finset.mem_univ v), decide_eq_true hrv⟩
  have hth : 0 ≤ β * levelRadius Mmax α (i + 1) :=
    mul_nonneg hβ.le (levelRadius_pos hM hα _).le
  cases i with
  | zero => exact extendPivots_cover _ _ hth hmem
  | succ i => exact extendPivots_cover _ _ hth hmem

/-- Nearest neighbor `NN(x, P)` of `x` in a finite set `P` (defaulting to `x` if `P = ∅`). -/
noncomputable def nearestPivot {V : Type*} [PseudoMetricSpace V] (P : Finset V) (x : V) : V := by
  classical
  exact if hP : P.Nonempty then (P.exists_min_image (fun p ↦ dist x p) hP).choose else x

/-- When `P` is nonempty, `nearestPivot P x ∈ P`. -/
theorem nearestPivot_mem {V : Type*} [PseudoMetricSpace V] {P : Finset V}
    (hP : P.Nonempty) (x : V) : nearestPivot P x ∈ P := by
  classical
  unfold nearestPivot
  simp only [hP, ↓reduceDIte]
  exact (P.exists_min_image (fun p ↦ dist x p) hP).choose_spec.1

/-- `nearestPivot P x` minimizes `dist x p` over all `p ∈ P`. -/
theorem dist_nearestPivot_le {V : Type*} [PseudoMetricSpace V] {P : Finset V}
    {p : V} (hp : p ∈ P) (x : V) : dist x (nearestPivot P x) ≤ dist x p := by
  classical
  have hP : P.Nonempty := ⟨p, hp⟩
  unfold nearestPivot
  simp only [hP, ↓reduceDIte]
  exact (P.exists_min_image (fun q ↦ dist x q) hP).choose_spec.2 p hp

/-- Any vertex `v` with `r(v) ≥ M_{i+1}` lies within `β * M_{i+1}` of `NN(v, P_i)`. -/
theorem dist_nearestPivot_pivots_le {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax α β : ℝ} (hM : 0 < Mmax) (hα : 0 < α) (hβ : 0 < β) (i : ℕ)
    {v : V} (hrv : levelRadius Mmax α (i + 1) ≤ r v) :
    nearestPivot (pivots r Mmax α β i) v ∈ pivots r Mmax α β i ∧
      dist v (nearestPivot (pivots r Mmax α β i) v) ≤ β * levelRadius Mmax α (i + 1) := by
  obtain ⟨p, hpP, hdist⟩ := pivots_cover r hM hα hβ i hrv
  refine ⟨nearestPivot_mem ⟨p, hpP⟩ v, ?_⟩
  exact (dist_nearestPivot_le hpP v).trans (by rwa [dist_comm])

/-! ### Stage-`i` Spanner Edge Selection and Algorithm `disk-spanner` (Figure 2) -/

/-- The level-`i` edge class `E(M_{i+1}, M_i)` of `I(V, E, r)`. -/
noncomputable def levelEdgeFinset {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α : ℝ) (i : ℕ) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V ↦
    (diskGraph r).Adj e.1 e.2 ∧
      levelRadius Mmax α (i + 1) < dist e.1 e.2 ∧
      dist e.1 e.2 ≤ levelRadius Mmax α i

/-- Membership characterization of `levelEdgeFinset`. -/
@[simp]
theorem mem_levelEdgeFinset {V : Type*} [PseudoMetricSpace V] [Fintype V]
    {r : V → ℝ} {Mmax α : ℝ} {i : ℕ} {e : V × V} :
    e ∈ levelEdgeFinset r Mmax α i ↔
      (diskGraph r).Adj e.1 e.2 ∧
        levelRadius Mmax α (i + 1) < dist e.1 e.2 ∧
        dist e.1 e.2 ≤ levelRadius Mmax α i := by
  classical
  simp [levelEdgeFinset]

/-- Edges of `E(M_{i+1}, M_i)` sorted in non-decreasing order of metric weight `dist e.1 e.2`. -/
noncomputable def sortedLevelEdges {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α : ℝ) (i : ℕ) : List (V × V) := by
  classical
  exact (levelEdgeFinset r Mmax α i).toList.mergeSort
    (fun e₁ e₂ ↦ decide (dist e₁.1 e₁.2 ≤ dist e₂.1 e₂.2))

private lemma mem_sortedLevelEdges {V : Type*} [PseudoMetricSpace V] [Fintype V]
    {r : V → ℝ} {Mmax α : ℝ} {i : ℕ} {e : V × V} :
    e ∈ sortedLevelEdges r Mmax α i ↔ e ∈ levelEdgeFinset r Mmax α i := by
  classical
  unfold sortedLevelEdges
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

private lemma sortedLevelEdges_pairwise {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α : ℝ) (i : ℕ) :
    (sortedLevelEdges r Mmax α i).Pairwise (fun e₁ e₂ ↦ dist e₁.1 e₁.2 ≤ dist e₂.1 e₂.2) := by
  classical
  unfold sortedLevelEdges
  have h := List.pairwise_mergeSort
    (le := fun e₁ e₂ : V × V ↦ decide (dist e₁.1 e₁.2 ≤ dist e₂.1 e₂.2))
    (by
      intro a b c hab hbc
      exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (by
      intro a b
      rw [Bool.or_eq_true]
      rcases le_total (dist a.1 a.2) (dist b.1 b.2) with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))
    (levelEdgeFinset r Mmax α i).toList
  exact h.imp fun {a b} hab ↦ of_decide_eq_true hab

/-- Greedy edge-filtering step of Figure 2 (`main.tex:537-545`) over a weight-sorted edge list. -/
noncomputable def stageEdgesStep {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ)
    (acc : Finset (V × V)) (e : V × V) : Finset (V × V) := by
  classical
  exact if threshR ≤ r e.2 then
    if ∃ e' ∈ acc, threshR ≤ r e'.2 ∧
        nearestPivot P e'.1 = nearestPivot P e.1 ∧
        nearestPivot P e'.2 = nearestPivot P e.2
    then acc else insert e acc
  else
    if ∃ e' ∈ acc, e'.2 = e.2 ∧ nearestPivot P e'.1 = nearestPivot P e.1
    then acc else insert e acc

/-- Fold `stageEdgesStep` across a list of candidate edges starting from `acc`. -/
noncomputable def stageEdgesFold {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ)
    (acc : Finset (V × V)) (edges : List (V × V)) : Finset (V × V) :=
  edges.foldl (stageEdgesStep P r threshR) acc

private lemma stageEdgesStep_subset {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ) (acc : Finset (V × V)) (e : V × V) :
    acc ⊆ stageEdgesStep P r threshR acc e := by
  classical
  unfold stageEdgesStep
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _

private lemma stageEdgesFold_subset_left {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ) (acc : Finset (V × V)) (edges : List (V × V)) :
    acc ⊆ stageEdgesFold P r threshR acc edges := by
  unfold stageEdgesFold
  induction edges generalizing acc with
  | nil => exact Finset.Subset.rfl
  | cons e es ih =>
    exact (stageEdgesStep_subset P r threshR acc e).trans (ih _)

private lemma stageEdgesFold_mem_or {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ) (acc : Finset (V × V)) (edges : List (V × V))
    {e : V × V} (he : e ∈ stageEdgesFold P r threshR acc edges) :
    e ∈ acc ∨ e ∈ edges := by
  classical
  unfold stageEdgesFold at he
  induction edges generalizing acc with
  | nil => exact Or.inl he
  | cons a es ih =>
    simp only [List.foldl_cons] at he
    rcases ih _ he with hstep | htail
    · unfold stageEdgesStep at hstep
      split_ifs at hstep
      · exact Or.inl hstep
      · rcases Finset.mem_insert.mp hstep with rfl | ha
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl ha
      · exact Or.inl hstep
      · rcases Finset.mem_insert.mp hstep with rfl | ha
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl ha
    · exact Or.inr (List.mem_cons_of_mem a htail)

private lemma stageEdgesFold_exists_large {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ)
    (acc : Finset (V × V)) (edges : List (V × V))
    (hacc_le : ∀ e' ∈ acc, ∀ e ∈ edges, dist e'.1 e'.2 ≤ dist e.1 e.2)
    (hsorted : edges.Pairwise (fun e₁ e₂ ↦ dist e₁.1 e₁.2 ≤ dist e₂.1 e₂.2))
    {e : V × V} (he : e ∈ edges) (hre : threshR ≤ r e.2) :
    ∃ e' ∈ stageEdgesFold P r threshR acc edges,
      threshR ≤ r e'.2 ∧
      nearestPivot P e'.1 = nearestPivot P e.1 ∧
      nearestPivot P e'.2 = nearestPivot P e.2 ∧
      dist e'.1 e'.2 ≤ dist e.1 e.2 := by
  classical
  induction edges generalizing acc with
  | nil => cases he
  | cons a es ih =>
    have hpair := List.pairwise_cons.mp hsorted
    rcases List.mem_cons.mp he with rfl | he_tail
    · unfold stageEdgesFold
      simp only [List.foldl_cons]
      have hsub := stageEdgesFold_subset_left P r threshR (stageEdgesStep P r threshR acc e) es
      by_cases hex : ∃ e' ∈ acc, threshR ≤ r e'.2 ∧
          nearestPivot P e'.1 = nearestPivot P e.1 ∧
          nearestPivot P e'.2 = nearestPivot P e.2
      · obtain ⟨e', he'acc, hre', hp1, hp2⟩ := hex
        exact ⟨e', hsub (stageEdgesStep_subset P r threshR acc e he'acc), hre', hp1, hp2,
          hacc_le e' he'acc e (List.mem_cons_self ..)⟩
      · have he_in : e ∈ stageEdgesStep P r threshR acc e := by
          unfold stageEdgesStep
          simp only [hre, hex, ↓reduceIte]
          exact Finset.mem_insert_self e acc
        exact ⟨e, hsub he_in, hre, rfl, rfl, le_rfl⟩
    · refine ih (stageEdgesStep P r threshR acc a) ?_ hpair.2 he_tail
      intro e' he' x hx
      unfold stageEdgesStep at he'
      have hmem : e' = a ∨ e' ∈ acc := by
        split_ifs at he'
        · exact Or.inr he'
        · exact Finset.mem_insert.mp he'
        · exact Or.inr he'
        · exact Finset.mem_insert.mp he'
      rcases hmem with rfl | he'acc
      · exact hpair.1 x hx
      · exact hacc_le e' he'acc x (List.mem_cons_of_mem a hx)

private lemma stageEdgesFold_exists_small {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ)
    (acc : Finset (V × V)) (edges : List (V × V))
    (hacc_le : ∀ e' ∈ acc, ∀ e ∈ edges, dist e'.1 e'.2 ≤ dist e.1 e.2)
    (hsorted : edges.Pairwise (fun e₁ e₂ ↦ dist e₁.1 e₁.2 ≤ dist e₂.1 e₂.2))
    {e : V × V} (he : e ∈ edges) (hre : r e.2 < threshR) :
    ∃ e' ∈ stageEdgesFold P r threshR acc edges,
      e'.2 = e.2 ∧
      nearestPivot P e'.1 = nearestPivot P e.1 ∧
      dist e'.1 e'.2 ≤ dist e.1 e.2 := by
  classical
  induction edges generalizing acc with
  | nil => cases he
  | cons a es ih =>
    have hpair := List.pairwise_cons.mp hsorted
    rcases List.mem_cons.mp he with rfl | he_tail
    · unfold stageEdgesFold
      simp only [List.foldl_cons]
      have hsub := stageEdgesFold_subset_left P r threshR (stageEdgesStep P r threshR acc e) es
      by_cases hex : ∃ e' ∈ acc, e'.2 = e.2 ∧ nearestPivot P e'.1 = nearestPivot P e.1
      · obtain ⟨e', he'acc, htgt, hp1⟩ := hex
        exact ⟨e', hsub (stageEdgesStep_subset P r threshR acc e he'acc), htgt, hp1,
          hacc_le e' he'acc e (List.mem_cons_self ..)⟩
      · have he_in : e ∈ stageEdgesStep P r threshR acc e := by
          unfold stageEdgesStep
          simp only [not_le.mpr hre, hex, ↓reduceIte]
          exact Finset.mem_insert_self e acc
        exact ⟨e, hsub he_in, rfl, rfl, le_rfl⟩
    · refine ih (stageEdgesStep P r threshR acc a) ?_ hpair.2 he_tail
      intro e' he' x hx
      unfold stageEdgesStep at he'
      have hmem : e' = a ∨ e' ∈ acc := by
        split_ifs at he'
        · exact Or.inr he'
        · exact Finset.mem_insert.mp he'
        · exact Or.inr he'
        · exact Finset.mem_insert.mp he'
      rcases hmem with rfl | he'acc
      · exact hpair.1 x hx
      · exact hacc_le e' he'acc x (List.mem_cons_of_mem a hx)

private lemma stageEdgesFold_inj_target {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ)
    (acc : Finset (V × V)) (edges : List (V × V))
    (hinv : ∀ e₁ ∈ acc, ∀ e₂ ∈ acc,
      e₁.2 = e₂.2 → nearestPivot P e₁.1 = nearestPivot P e₂.1 → e₁ = e₂) :
    ∀ e₁ ∈ stageEdgesFold P r threshR acc edges,
      ∀ e₂ ∈ stageEdgesFold P r threshR acc edges,
      e₁.2 = e₂.2 → nearestPivot P e₁.1 = nearestPivot P e₂.1 → e₁ = e₂ := by
  classical
  unfold stageEdgesFold
  induction edges generalizing acc with
  | nil => exact hinv
  | cons a es ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    intro e₁ he₁ e₂ he₂ htgt hsrc
    unfold stageEdgesStep at he₁ he₂
    split_ifs at he₁ he₂ with hra hcond1 hcond2
    · exact hinv e₁ he₁ e₂ he₂ htgt hsrc
    · rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · rfl
      · exfalso
        exact hcond1 ⟨e₂, he₂', by rwa [← htgt], hsrc.symm, congrArg (nearestPivot P) htgt.symm⟩
      · exfalso
        exact hcond1 ⟨e₁, he₁', by rwa [htgt], hsrc, congrArg (nearestPivot P) htgt⟩
      · exact hinv e₁ he₁' e₂ he₂' htgt hsrc
    · exact hinv e₁ he₁ e₂ he₂ htgt hsrc
    · rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · rfl
      · exfalso
        exact hcond2 ⟨e₂, he₂', htgt.symm, hsrc.symm⟩
      · exfalso
        exact hcond2 ⟨e₁, he₁', htgt, hsrc⟩
      · exact hinv e₁ he₁' e₂ he₂' htgt hsrc

private lemma stageEdgesFold_inj_large {V : Type*} [PseudoMetricSpace V]
    (P : Finset V) (r : V → ℝ) (threshR : ℝ)
    (acc : Finset (V × V)) (edges : List (V × V))
    (hinv : ∀ e₁ ∈ acc, ∀ e₂ ∈ acc,
      threshR ≤ r e₁.2 → threshR ≤ r e₂.2 →
      nearestPivot P e₁.1 = nearestPivot P e₂.1 →
      nearestPivot P e₁.2 = nearestPivot P e₂.2 → e₁ = e₂) :
    ∀ e₁ ∈ stageEdgesFold P r threshR acc edges,
      ∀ e₂ ∈ stageEdgesFold P r threshR acc edges,
      threshR ≤ r e₁.2 → threshR ≤ r e₂.2 →
      nearestPivot P e₁.1 = nearestPivot P e₂.1 →
      nearestPivot P e₁.2 = nearestPivot P e₂.2 → e₁ = e₂ := by
  classical
  unfold stageEdgesFold
  induction edges generalizing acc with
  | nil => exact hinv
  | cons a es ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    intro e₁ he₁ e₂ he₂ hr₁ hr₂ hsrc htgt
    unfold stageEdgesStep at he₁ he₂
    split_ifs at he₁ he₂ with hra hcond1 hcond2
    · exact hinv e₁ he₁ e₂ he₂ hr₁ hr₂ hsrc htgt
    · rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · rfl
      · exfalso
        exact hcond1 ⟨e₂, he₂', hr₂, hsrc.symm, htgt.symm⟩
      · exfalso
        exact hcond1 ⟨e₁, he₁', hr₁, hsrc, htgt⟩
      · exact hinv e₁ he₁' e₂ he₂' hr₁ hr₂ hsrc htgt
    · exact hinv e₁ he₁ e₂ he₂ hr₁ hr₂ hsrc htgt
    · rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · rfl
      · exact absurd hr₁ hra
      · exact absurd hr₂ hra
      · exact hinv e₁ he₁' e₂ he₂' hr₁ hr₂ hsrc htgt

/-- The set of spanner edges selected on stage `i` of Algorithm `disk-spanner`. -/
noncomputable def stageEdges {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) (i : ℕ) : Finset (V × V) :=
  stageEdgesFold (pivots r Mmax α β i) r (levelRadius Mmax α (i + 1)) ∅
    (sortedLevelEdges r Mmax α i)

/-- Every stage-`i` spanner edge belongs to `levelEdgeFinset r Mmax α i`. -/
theorem stageEdges_subset_levelEdgeFinset {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) (i : ℕ) :
    stageEdges r Mmax α β i ⊆ levelEdgeFinset r Mmax α i := by
  intro e he
  rcases stageEdgesFold_mem_or _ _ _ _ _ he with hbot | hlist
  · exact absurd hbot (Finset.notMem_empty _)
  · exact mem_sortedLevelEdges.mp hlist

/-- Representative existence in `stageEdges` when `r(y) ≥ M_{i+1}`. -/
theorem stageEdges_exists_large {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) (i : ℕ) {e : V × V}
    (he : e ∈ levelEdgeFinset r Mmax α i) (hre : levelRadius Mmax α (i + 1) ≤ r e.2) :
    ∃ e' ∈ stageEdges r Mmax α β i,
      levelRadius Mmax α (i + 1) ≤ r e'.2 ∧
      nearestPivot (pivots r Mmax α β i) e'.1 = nearestPivot (pivots r Mmax α β i) e.1 ∧
      nearestPivot (pivots r Mmax α β i) e'.2 = nearestPivot (pivots r Mmax α β i) e.2 ∧
      dist e'.1 e'.2 ≤ dist e.1 e.2 :=
  stageEdgesFold_exists_large _ _ _ ∅ _
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (sortedLevelEdges_pairwise r Mmax α i) (mem_sortedLevelEdges.mpr he) hre

/-- Representative existence in `stageEdges` when `r(y) < M_{i+1}`. -/
theorem stageEdges_exists_small {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) (i : ℕ) {e : V × V}
    (he : e ∈ levelEdgeFinset r Mmax α i) (hre : r e.2 < levelRadius Mmax α (i + 1)) :
    ∃ e' ∈ stageEdges r Mmax α β i,
      e'.2 = e.2 ∧
      nearestPivot (pivots r Mmax α β i) e'.1 = nearestPivot (pivots r Mmax α β i) e.1 ∧
      dist e'.1 e'.2 ≤ dist e.1 e.2 :=
  stageEdgesFold_exists_small _ _ _ ∅ _
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (sortedLevelEdges_pairwise r Mmax α i) (mem_sortedLevelEdges.mpr he) hre

/-- On stage `i`, incoming edges to a fixed target `y` map injectively to their source pivot. -/
theorem stageEdges_inj_target {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) (i : ℕ) {e₁ e₂ : V × V}
    (he₁ : e₁ ∈ stageEdges r Mmax α β i) (he₂ : e₂ ∈ stageEdges r Mmax α β i)
    (htgt : e₁.2 = e₂.2)
    (hsrc : nearestPivot (pivots r Mmax α β i) e₁.1 =
      nearestPivot (pivots r Mmax α β i) e₂.1) :
    e₁ = e₂ :=
  stageEdgesFold_inj_target _ _ _ ∅ _
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) e₁ he₁ e₂ he₂ htgt hsrc

/-- On stage `i`, spanner edges with `r(y) ≥ M_{i+1}` map injectively to their endpoint pivot pair
`(NN(x, P_i), NN(y, P_i))`. -/
theorem stageEdges_inj_large {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) (i : ℕ) {e₁ e₂ : V × V}
    (he₁ : e₁ ∈ stageEdges r Mmax α β i) (he₂ : e₂ ∈ stageEdges r Mmax α β i)
    (hr₁ : levelRadius Mmax α (i + 1) ≤ r e₁.2) (hr₂ : levelRadius Mmax α (i + 1) ≤ r e₂.2)
    (hsrc : nearestPivot (pivots r Mmax α β i) e₁.1 =
      nearestPivot (pivots r Mmax α β i) e₂.1)
    (htgt : nearestPivot (pivots r Mmax α β i) e₁.2 =
      nearestPivot (pivots r Mmax α β i) e₂.2) :
    e₁ = e₂ :=
  stageEdgesFold_inj_large _ _ _ ∅ _
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) e₁ he₁ e₂ he₂ hr₁ hr₂ hsrc htgt

/-- The directed spanner `H^{DIR}(V, E_{SP}^{DIR})` returned by Algorithm `disk-spanner`
(Figure 2, `main.tex:523-553`). -/
noncomputable def diskSpanner {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax wmin α β : ℝ) : Digraph V where
  Adj x y := ∃ i ≤ maxLevel Mmax wmin α, (x, y) ∈ stageEdges r Mmax α β i

/-- Adjacency characterization of `diskSpanner`. -/
theorem diskSpanner_adj {V : Type*} [PseudoMetricSpace V] [Fintype V]
    {r : V → ℝ} {Mmax wmin α β : ℝ} {x y : V} :
    (diskSpanner r Mmax wmin α β).Adj x y ↔
      ∃ i ≤ maxLevel Mmax wmin α, (x, y) ∈ stageEdges r Mmax α β i := by
  rfl

/-- `diskSpanner` is a subgraph of `diskGraph r`. -/
theorem diskSpanner_le_diskGraph {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax wmin α β : ℝ) :
    diskSpanner r Mmax wmin α β ≤ diskGraph r := by
  intro x y ⟨i, _, hmem⟩
  exact (mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r Mmax α β i hmem)).1

/-! ### Lemma 1 (Stretch, `main.tex:555-560`) -/

/-- **Lemma 1 (Stretch, edgewise walk form, `main.tex:555-560`)**: for every edge `(x, y)` of
`I(V, E, r)` with length in `[wmin, Mmax]`, if `4 * β * (1 + ε) ≤ ε`, then `H = diskSpanner`
contains a directed walk from `x` to `y` of weight at most `(1 + ε) * dist x y`. -/
theorem diskSpanner_edge_stretch {V : Type*} [MetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax wmin α β ε : ℝ}
    (hw : 0 < wmin) (hM : wmin ≤ Mmax) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hparam : 4 * β * (1 + ε) ≤ ε)
    (hscale : ∀ u v : V, (diskGraph r).Adj u v → wmin ≤ dist u v ∧ dist u v ≤ Mmax) :
    ∀ u v : V, (diskGraph r).Adj u v →
      ∃ p : DigraphWalk (diskSpanner r Mmax wmin α β) u v, p.weight ≤ (1 + ε) * dist u v := by
  classical
  let H := diskSpanner r Mmax wmin α β
  have hMpos : 0 < Mmax := hw.trans_le hM
  have h2β : 2 * β < 1 := by nlinarith
  -- Strong induction on the number of edges in `diskGraph r` strictly shorter than `(u, v)`.
  let rank : V × V → ℕ := fun e ↦
    ((digraphEdgeFinset (diskGraph r)).filter fun e' ↦ dist e'.1 e'.2 < dist e.1 e.2).card
  have hrank_lt : ∀ {a b c d : V}, (diskGraph r).Adj a b → dist a b < dist c d →
      rank (a, b) < rank (c, d) := by
    intro a b c d hab hlt
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.trans hlt⟩
    · intro hsub
      have hab_mem : (a, b) ∈ (digraphEdgeFinset (diskGraph r)).filter
          (fun e' ↦ dist e'.1 e'.2 < dist c d) := by
        simp only [Finset.mem_filter, mem_digraphEdgeFinset]
        exact ⟨hab, hlt⟩
      have hcontra := hsub hab_mem
      simp only [Finset.mem_filter] at hcontra
      exact lt_irrefl _ hcontra.2
  -- Helper: from an inductive bound on strictly shorter edges, build a walk of length `≤ (1+ε)d`
  -- between any pair `(a, b)` with `dist a b ≤ r a` and `dist a b < dist u v`.
  suffices hmain : ∀ k : ℕ, ∀ u v : V, rank (u, v) = k → (diskGraph r).Adj u v →
      ∃ p : DigraphWalk H u v, p.weight ≤ (1 + ε) * dist u v by
    intro u v huv
    exact hmain (rank (u, v)) u v rfl huv
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v hrank huv
    have hshort : ∀ a b : V, dist a b ≤ r a → dist a b < dist u v →
        ∃ p : DigraphWalk H a b, p.weight ≤ (1 + ε) * dist a b := by
      intro a b hrab hlt
      by_cases hab : a = b
      · subst hab; exact ⟨.nil, by simp⟩
      · have hadj : (diskGraph r).Adj a b := diskGraph_adj.mpr ⟨hab, hrab⟩
        exact ih (rank (a, b)) (hrank ▸ hrank_lt hadj hlt) a b rfl hadj
    obtain ⟨hlo, hhi⟩ := hscale u v huv
    obtain ⟨i, hi_le, hMi_lt, hMi_le⟩ := exists_level_of_mem_Icc hw hM hα hlo hhi
    have he_mem : (u, v) ∈ levelEdgeFinset r Mmax α i :=
      mem_levelEdgeFinset.mpr ⟨huv, hMi_lt, hMi_le⟩
    have hru : levelRadius Mmax α (i + 1) ≤ r u := hMi_lt.le.trans (diskGraph_adj.mp huv).2
    have hpu := dist_nearestPivot_pivots_le r hMpos hα hβ i hru
    have hMi_pos : 0 < levelRadius Mmax α (i + 1) := levelRadius_pos hMpos hα (i + 1)
    by_cases hrv : levelRadius Mmax α (i + 1) ≤ r v
    · -- First case: `r(v) ≥ M_{i+1}`.
      have hpv := dist_nearestPivot_pivots_le r hMpos hα hβ i hrv
      obtain ⟨⟨x, y⟩, hxy_stage, hry, hpx, hpy, hxy_le⟩ :=
        stageEdges_exists_large r Mmax α β i he_mem hrv
      have hxy_lvl := mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r Mmax α β i
        hxy_stage)
      have hrx : levelRadius Mmax α (i + 1) ≤ r x :=
        hxy_lvl.2.1.le.trans (diskGraph_adj.mp hxy_lvl.1).2
      have hpx_dist := dist_nearestPivot_pivots_le r hMpos hα hβ i hrx
      have hpy_dist := dist_nearestPivot_pivots_le r hMpos hα hβ i hry
      have hux : dist u x ≤ 2 * β * levelRadius Mmax α (i + 1) := by
        calc
          dist u x ≤ dist u (nearestPivot (pivots r Mmax α β i) u) +
              dist (nearestPivot (pivots r Mmax α β i) u) x := dist_triangle _ _ _
          _ = dist u (nearestPivot (pivots r Mmax α β i) u) +
              dist x (nearestPivot (pivots r Mmax α β i) x) := by
            rw [← hpx, dist_comm x]
          _ ≤ β * levelRadius Mmax α (i + 1) + β * levelRadius Mmax α (i + 1) :=
            add_le_add hpu.2 hpx_dist.2
          _ = 2 * β * levelRadius Mmax α (i + 1) := by ring
      have hyv : dist y v ≤ 2 * β * levelRadius Mmax α (i + 1) := by
        calc
          dist y v ≤ dist y (nearestPivot (pivots r Mmax α β i) y) +
              dist (nearestPivot (pivots r Mmax α β i) y) v := dist_triangle _ _ _
          _ = dist y (nearestPivot (pivots r Mmax α β i) y) +
              dist v (nearestPivot (pivots r Mmax α β i) v) := by
            rw [hpy, dist_comm _ v]
          _ ≤ β * levelRadius Mmax α (i + 1) + β * levelRadius Mmax α (i + 1) :=
            add_le_add hpy_dist.2 hpv.2
          _ = 2 * β * levelRadius Mmax α (i + 1) := by ring
      have h2βM_lt : 2 * β * levelRadius Mmax α (i + 1) < levelRadius Mmax α (i + 1) := by
        nlinarith
      obtain ⟨p₁, hp₁⟩ := hshort u x (hux.trans (h2βM_lt.le.trans hru))
        (hux.trans_lt (h2βM_lt.trans hMi_lt))
      obtain ⟨p₂, hp₂⟩ := hshort y v (hyv.trans (h2βM_lt.le.trans hry))
        (hyv.trans_lt (h2βM_lt.trans hMi_lt))
      have hmid : H.Adj x y := ⟨i, hi_le, hxy_stage⟩
      refine ⟨(p₁.append (DigraphWalk.single hmid)).append p₂, ?_⟩
      rw [DigraphWalk.weight_append, DigraphWalk.weight_append, DigraphWalk.weight_single]
      have h1 : (1 + ε) * dist u x + dist x y + (1 + ε) * dist y v ≤
          4 * β * (1 + ε) * levelRadius Mmax α (i + 1) + dist u v := by
        nlinarith
      have h2 : 4 * β * (1 + ε) * levelRadius Mmax α (i + 1) ≤ ε * dist u v := by
        have ha : 0 ≤ 4 * β * (1 + ε) := by positivity
        calc
          4 * β * (1 + ε) * levelRadius Mmax α (i + 1) ≤ 4 * β * (1 + ε) * dist u v :=
            mul_le_mul_of_nonneg_left hMi_lt.le ha
          _ ≤ ε * dist u v := mul_le_mul_of_nonneg_right hparam dist_nonneg
      linarith
    · -- Second case: `r(v) < M_{i+1}`.
      push Not at hrv
      obtain ⟨⟨x, y⟩, hxy_stage, hyeq, hpx, hxy_le⟩ :=
        stageEdges_exists_small r Mmax α β i he_mem hrv
      dsimp only at hyeq hpx hxy_le
      subst hyeq
      have hxy_lvl := mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r Mmax α β i
        hxy_stage)
      have hrx : levelRadius Mmax α (i + 1) ≤ r x :=
        hxy_lvl.2.1.le.trans (diskGraph_adj.mp hxy_lvl.1).2
      have hpx_dist := dist_nearestPivot_pivots_le r hMpos hα hβ i hrx
      have hux : dist u x ≤ 2 * β * levelRadius Mmax α (i + 1) := by
        calc
          dist u x ≤ dist u (nearestPivot (pivots r Mmax α β i) u) +
              dist (nearestPivot (pivots r Mmax α β i) u) x := dist_triangle _ _ _
          _ = dist u (nearestPivot (pivots r Mmax α β i) u) +
              dist x (nearestPivot (pivots r Mmax α β i) x) := by
            rw [← hpx, dist_comm x]
          _ ≤ β * levelRadius Mmax α (i + 1) + β * levelRadius Mmax α (i + 1) :=
            add_le_add hpu.2 hpx_dist.2
          _ = 2 * β * levelRadius Mmax α (i + 1) := by ring
      have h2βM_lt : 2 * β * levelRadius Mmax α (i + 1) < levelRadius Mmax α (i + 1) := by
        nlinarith
      obtain ⟨p₁, hp₁⟩ := hshort u x (hux.trans (h2βM_lt.le.trans hru))
        (hux.trans_lt (h2βM_lt.trans hMi_lt))
      have hmid : H.Adj x y := ⟨i, hi_le, hxy_stage⟩
      refine ⟨p₁.append (DigraphWalk.single hmid), ?_⟩
      rw [DigraphWalk.weight_append, DigraphWalk.weight_single]
      have h1 : (1 + ε) * dist u x + dist x y ≤
          2 * β * (1 + ε) * levelRadius Mmax α (i + 1) + dist u y := by
        nlinarith
      have h2 : 2 * β * (1 + ε) * levelRadius Mmax α (i + 1) ≤ ε * dist u y := by
        have ha : 0 ≤ 2 * β * (1 + ε) := by positivity
        have h2p : 2 * β * (1 + ε) ≤ ε := by nlinarith
        calc
          2 * β * (1 + ε) * levelRadius Mmax α (i + 1) ≤ 2 * β * (1 + ε) * dist u y :=
            mul_le_mul_of_nonneg_left hMi_lt.le ha
          _ ≤ ε * dist u y := mul_le_mul_of_nonneg_right h2p dist_nonneg
      linarith

/-- **Lemma 1 (Stretch, spanner form, `main.tex:555-560`)**: `diskSpanner` is a `(1 + ε)`-spanner
of `diskGraph r`. -/
theorem diskSpanner_isSpanner {V : Type*} [MetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax wmin α β ε : ℝ}
    (hw : 0 < wmin) (hM : wmin ≤ Mmax) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hparam : 4 * β * (1 + ε) ≤ ε)
    (hscale : ∀ u v : V, (diskGraph r).Adj u v → wmin ≤ dist u v ∧ dist u v ≤ Mmax) :
    IsSpanner (diskGraph r) (1 + ε) (diskSpanner r Mmax wmin α β) :=
  isSpanner_of_forall_adj (by linarith) (diskSpanner_le_diskGraph r Mmax wmin α β)
    (diskSpanner_edge_stretch r hw hM hα hβ hε hparam hscale)

/-- Specialization of Lemma 1 to the paper's choice `α = β < ε / 6` for `0 < ε ≤ 1 / 4`. -/
theorem diskSpanner_isSpanner_alpha_eq_beta {V : Type*} [MetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax wmin β ε : ℝ}
    (hw : 0 < wmin) (hM : wmin ≤ Mmax) (hβ : 0 < β) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4)
    (hβ_lt : β < ε / 6)
    (hscale : ∀ u v : V, (diskGraph r).Adj u v → wmin ≤ dist u v ∧ dist u v ≤ Mmax) :
    IsSpanner (diskGraph r) (1 + ε) (diskSpanner r Mmax wmin β β) :=
  diskSpanner_isSpanner r hw hM hβ hβ hε₀ (by nlinarith) hscale

/-- Counterexample witness for `## Formalization Notes`: for `ε = 1` and `α = β = 1 / 7 < ε / 6`,
the stretch inequality `1 + 4εβ + 4β + α ≤ 1 + ε` asserted in `main.tex:602` does not hold
without an upper bound on `ε` (e.g. `ε ≤ 1 / 4`). -/
theorem stretch_ineq_counterexample :
    let ε : ℝ := 1
    let α : ℝ := 1 / 7
    let β : ℝ := 1 / 7
    0 < ε ∧ α = β ∧ β < ε / 6 ∧ 1 + ε < 1 + 4 * ε * β + 4 * β + α := by
  norm_num

/-! ### Lemma 3 (`\label{L-level-size}`, `main.tex:632-636`) and Total Spanner Size -/

/-- The finite set of incoming spanner edges of `y` added on stage `i`. -/
noncomputable def stageInEdges {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax α β : ℝ) (i : ℕ) (y : V) : Finset (V × V) := by
  classical
  exact (stageEdges r Mmax α β i).filter fun e : V × V ↦ e.2 = y

/-- Membership characterization of `stageInEdges`. -/
@[simp]
theorem mem_stageInEdges {V : Type*} [PseudoMetricSpace V] [Fintype V]
    {r : V → ℝ} {Mmax α β : ℝ} {i : ℕ} {y : V} {e : V × V} :
    e ∈ stageInEdges r Mmax α β i y ↔ e ∈ stageEdges r Mmax α β i ∧ e.2 = y := by
  classical
  simp [stageInEdges]

/-- **Lemma 3 (`\label{L-level-size}`, `main.tex:632-636`)**: on any stage `i`, the number of
incoming spanner edges of any vertex `y ∈ V` added to `diskSpanner` is at most
`(4 * (1 + α) / β + 5) ^ d = O(ε^{-d})`. -/
theorem diskSpanner_stage_inDegree_le {V : Type*} [MetricSpace V] [Fintype V] {d : ℝ}
    (hd : HasDoublingDimLE V d) (r : V → ℝ) {Mmax α β : ℝ}
    (hM : 0 < Mmax) (hα : 0 < α) (hβ : 0 < β) (i : ℕ) (y : V) :
    ((stageInEdges r Mmax α β i y).card : ℝ) ≤
      (4 * (1 + α) / β + 5) ^ d := by
  classical
  let inc := stageInEdges r Mmax α β i y
  let f : V × V → V := fun e ↦ nearestPivot (pivots r Mmax α β i) e.1
  let U : Finset V := inc.image f
  have hcard_eq : inc.card = U.card := by
    symm
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hfeq ↦ ?_
    have h₁ := mem_stageInEdges.mp he₁
    have h₂ := mem_stageInEdges.mp he₂
    exact stageEdges_inj_target r Mmax α β i h₁.1 h₂.1 (h₁.2.trans h₂.2.symm) hfeq
  have hMi_pos : 0 < levelRadius Mmax α (i + 1) := levelRadius_pos hM hα (i + 1)
  let R : ℝ := levelRadius Mmax α i + β * levelRadius Mmax α (i + 1)
  let sep : ℝ := β * levelRadius Mmax α (i + 1)
  have hR : 0 ≤ R := by
    have := levelRadius_pos hM hα i
    dsimp [R]; positivity
  have hsep_pos : 0 < sep := mul_pos hβ hMi_pos
  have hU_ball : ∀ u ∈ U, u ∈ Metric.closedBall y R := by
    intro u hu
    obtain ⟨e, he_inc, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨he_stage, hey⟩ := mem_stageInEdges.mp he_inc
    have he_lvl := mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r Mmax α β i he_stage)
    have hre1 : levelRadius Mmax α (i + 1) ≤ r e.1 :=
      he_lvl.2.1.le.trans (diskGraph_adj.mp he_lvl.1).2
    have hnp := dist_nearestPivot_pivots_le r hM hα hβ i hre1
    rw [Metric.mem_closedBall]
    calc
      dist (f e) y ≤ dist (f e) e.1 + dist e.1 y := dist_triangle _ _ _
      _ = dist e.1 (f e) + dist e.1 e.2 := by rw [dist_comm (f e), ← hey]
      _ ≤ β * levelRadius Mmax α (i + 1) + levelRadius Mmax α i := add_le_add hnp.2 he_lvl.2.2
      _ = R := by dsimp [R]; ring
  have hU_sep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → sep ≤ dist u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hne
    obtain ⟨e₁, he₁_inc, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨e₂, he₂_inc, rfl⟩ := Finset.mem_image.mp hu₂
    have he₁_lvl := mem_levelEdgeFinset.mp
      (stageEdges_subset_levelEdgeFinset r Mmax α β i (mem_stageInEdges.mp he₁_inc).1)
    have he₂_lvl := mem_levelEdgeFinset.mp
      (stageEdges_subset_levelEdgeFinset r Mmax α β i (mem_stageInEdges.mp he₂_inc).1)
    have hp₁ := (dist_nearestPivot_pivots_le r hM hα hβ i
      (he₁_lvl.2.1.le.trans (diskGraph_adj.mp he₁_lvl.1).2)).1
    have hp₂ := (dist_nearestPivot_pivots_le r hM hα hβ i
      (he₂_lvl.2.1.le.trans (diskGraph_adj.mp he₂_lvl.1).2)).1
    exact (pivots_separated r hM hα hβ i _ hp₁ _ hp₂ hne).le
  have hpack := card_le_of_separated_closedBall_doubling hd hR hsep_pos hU_ball hU_sep
  have hratio : 4 * R / sep + 1 = 4 * (1 + α) / β + 5 := by
    dsimp [R, sep]
    rw [levelRadius_eq_mul_succ hα i]
    have hMne : levelRadius Mmax α (i + 1) ≠ 0 := hMi_pos.ne'
    have hβne : β ≠ 0 := hβ.ne'
    field_simp
    ring
  rw [hcard_eq, ← hratio]
  exact hpack

/-- Total edge count bound for `diskSpanner`: at most
`n * (maxLevel + 1) * (4 * (1 + α) / β + 5) ^ d` directed edges (`main.tex:651-653`). -/
theorem diskSpanner_edgeCount_le {V : Type*} [MetricSpace V] [Fintype V] {d : ℝ}
    (hd : HasDoublingDimLE V d) (r : V → ℝ) {Mmax wmin α β : ℝ}
    (hM : 0 < Mmax) (hα : 0 < α) (hβ : 0 < β) :
    (digraphEdgeCount (diskSpanner r Mmax wmin α β) : ℝ) ≤
      (Fintype.card V : ℝ) * ((maxLevel Mmax wmin α + 1 : ℕ) : ℝ) *
        (4 * (1 + α) / β + 5) ^ d := by
  classical
  let L := maxLevel Mmax wmin α
  have hsub : digraphEdgeFinset (diskSpanner r Mmax wmin α β) ⊆
      (Finset.range (L + 1)).biUnion (stageEdges r Mmax α β) := by
    intro e he
    obtain ⟨i, hi, hmem⟩ := mem_digraphEdgeFinset.mp he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hmem⟩
  have hcard1 : (digraphEdgeCount (diskSpanner r Mmax wmin α β) : ℝ) ≤
      ∑ i ∈ Finset.range (L + 1), ((stageEdges r Mmax α β i).card : ℝ) := by
    have hnat : digraphEdgeCount (diskSpanner r Mmax wmin α β) ≤
        ∑ i ∈ Finset.range (L + 1), (stageEdges r Mmax α β i).card := by
      rw [digraphEdgeCount_eq_card]
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hstage : ∀ i : ℕ, ((stageEdges r Mmax α β i).card : ℝ) ≤
      (Fintype.card V : ℝ) * (4 * (1 + α) / β + 5) ^ d := by
    intro i
    have hpart : (stageEdges r Mmax α β i).card =
        ∑ y : V, (stageInEdges r Mmax α β i y).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (s := stageEdges r Mmax α β i) (t := (Finset.univ : Finset V))
        (fun _ _ ↦ Finset.mem_univ _)
      have hEq : ∀ y : V, ((stageEdges r Mmax α β i).filter fun e ↦ e.2 = y).card =
          (stageInEdges r Mmax α β i y).card := fun _ ↦ rfl
      simpa [hEq] using h
    rw [hpart, Nat.cast_sum]
    calc
      ∑ y : V, ((stageInEdges r Mmax α β i y).card : ℝ)
          ≤ ∑ _y : V, (4 * (1 + α) / β + 5) ^ d :=
        Finset.sum_le_sum fun y _ ↦ diskSpanner_stage_inDegree_le hd r hM hα hβ i y
      _ = (Fintype.card V : ℝ) * (4 * (1 + α) / β + 5) ^ d := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    (digraphEdgeCount (diskSpanner r Mmax wmin α β) : ℝ)
        ≤ ∑ i ∈ Finset.range (L + 1), ((stageEdges r Mmax α β i).card : ℝ) := hcard1
    _ ≤ ∑ _i ∈ Finset.range (L + 1), (Fintype.card V : ℝ) * (4 * (1 + α) / β + 5) ^ d :=
      Finset.sum_le_sum fun i _ ↦ hstage i
    _ = (Fintype.card V : ℝ) * ((L + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 5) ^ d := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end Papers.arxiv_0912_2815
