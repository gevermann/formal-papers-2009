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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_0912_2815.GeneralSpanner

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Relaxed Spanners for Directed Disk Graphs

This module formalizes Section 3.2 (`main.tex:657-886`) of David Peleg and Liam Roditty,
*Relaxed spanners for directed disk graphs* (`arXiv:0912.2815`):

## Main definitions

- `Papers.arxiv_0912_2815.incomingLevelsBelow`: distinct non-empty incoming edge levels `≤ ℓ(q)`
  in the union spanner `H ∪ H'`.
- `Papers.arxiv_0912_2815.survivesPruning`: pruning predicate keeping all incoming edges of `q`
  with level `> ℓ(q)` together with those in the first `4 * γ` non-empty levels `≤ ℓ(q)`.
- `Papers.arxiv_0912_2815.relaxedDiskSpanner`: the pruned relaxed spanner `Ĥ(V, Ê)`.

## Main results

- `Papers.arxiv_0912_2815.relaxedDiskSpanner_edgeCount_le`: **Lemma 4**
  (`main.tex:699-730`), proving `|Ê| ≤ 16 n (γ + 1) (4(1+α)/β + 9)^d`, matching the paper's
  `O(γ / ε^d)` per-vertex proof bound (`main.tex:728-729`), which evaluates to
  `O((n / ε^d) log(1 / ε))` for `α = 1` and `β = Θ(ε)`.
- `Papers.arxiv_0912_2815.sequence_step_lower_bound`: **Claim** (`main.tex:761-762`),
  proving `δ(q_t, q_{t-1}) ≥ (β / 2) δ(p, q)`.
- `Papers.arxiv_0912_2815.relaxedDiskSpanner_edge_stretch`: **Lemma 5**
  (`main.tex:736-873`), proving that every edge `(p, q)` of `H` (in particular every pruned edge)
  admits a directed walk in `Ĥ` of length at most `(1 + ε₂) δ(p, q)`.
- `Papers.arxiv_0912_2815.exists_relaxed_spanner`: **Theorem 2** (`main.tex:879-886`, sharp
  repaired bound), proving that for any finite metric space `(V, δ)` of doubling dimension `≤ d`,
  any radius assignment `r : V → ℝ`, and any `0 < ε ≤ 1`, there exists a relaxed `(1 + ε)`-spanner
  `Ĥ ≤ I(V, E', r_{1+ε})` of `I(V, E, r)` with at most
  `176 * 609 ^ d * (n / ε ^ d) * log₂(2 / ε)` edges (and hence `O_{d, ε}(n)` edges independent of
  the maximal radius `M`, `exists_relaxed_spanner_linear_in_n`).
-/

public section

namespace Papers.arxiv_0912_2815

/-! ### Pruning Stage and Construction of `Ĥ` -/

/-- Set of non-empty levels `i ≤ ℓ(q)` from which `q` has an incoming edge in `H ∪ H'`. -/
noncomputable def incomingLevelsBelow {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax wmin α β ε : ℝ) (q : V) : Finset ℕ := by
  classical
  exact (Finset.range (maxLevel Mmax wmin α + 1)).filter fun i ↦
    i ≤ scaleLevel Mmax wmin α (r q) ∧
      ∃ p : V, (p, q) ∈ stageEdges r Mmax α β i ∨
        (p, q) ∈ stageEdges (relaxedRadius ε r) Mmax α β i

/-- Whether a level-`i` incoming edge to `q` survives the pruning stage: either `i > ℓ(q)`
(shorter than `r(q)`), or `i` lies among the first `4 * γ` non-empty levels `≤ ℓ(q)`. -/
def survivesPruning {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax wmin α β ε : ℝ) (γ : ℕ) (i : ℕ) (q : V) : Prop :=
  scaleLevel Mmax wmin α (r q) < i ∨
    ((incomingLevelsBelow r Mmax wmin α β ε q).filter fun j ↦ i ≤ j).card ≤ 4 * γ

/-- The pruned relaxed spanner `Ĥ = (V, Ê)` obtained from `H ∪ H'` (`main.tex:672-685`). -/
noncomputable def relaxedDiskSpanner {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) (Mmax wmin α β ε : ℝ) (γ : ℕ) : Digraph V where
  Adj p q :=
    ∃ i ≤ maxLevel Mmax wmin α,
      ((p, q) ∈ stageEdges r Mmax α β i ∨
        (p, q) ∈ stageEdges (relaxedRadius ε r) Mmax α β i) ∧
      survivesPruning r Mmax wmin α β ε γ i q

/-- Adjacency characterization of `relaxedDiskSpanner`. -/
theorem relaxedDiskSpanner_adj {V : Type*} [PseudoMetricSpace V] [Fintype V]
    {r : V → ℝ} {Mmax wmin α β ε : ℝ} {γ : ℕ} {p q : V} :
    (relaxedDiskSpanner r Mmax wmin α β ε γ).Adj p q ↔
      ∃ i ≤ maxLevel Mmax wmin α,
        ((p, q) ∈ stageEdges r Mmax α β i ∨
          (p, q) ∈ stageEdges (relaxedRadius ε r) Mmax α β i) ∧
        survivesPruning r Mmax wmin α β ε γ i q := by
  rfl

/-- `relaxedDiskSpanner` is a subgraph of `I(V, E', r_{1+ε})`. -/
theorem relaxedDiskSpanner_le_relaxed {V : Type*} [PseudoMetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax wmin α β ε : ℝ} (hε : 0 ≤ ε) (γ : ℕ) :
    relaxedDiskSpanner r Mmax wmin α β ε γ ≤ diskGraph (relaxedRadius ε r) := by
  intro p q ⟨i, hi, hmem, _⟩
  rcases hmem with hH | hH'
  · exact diskGraph_le_relaxed hε
      (diskSpanner_le_diskGraph r Mmax wmin α β (diskSpanner_adj.mpr ⟨i, hi, hH⟩))
  · exact diskSpanner_le_diskGraph (relaxedRadius ε r) Mmax wmin α β
      (diskSpanner_adj.mpr ⟨i, hi, hH'⟩)

/-! ### Lemma 4 (`\label{L-smaller}`, `main.tex:699-730`): Size of `Ĥ` -/

/-- Helper: in a single spanner `S = diskSpanner rS`, the edges across all levels `i ≤ maxLevel`
satisfying `rS(q) ≥ M_{i+1}` (in particular all edges with `ℓ(p, q) > ℓ(q)`) have total count at
most `2 * n * (2 * γ + 1) * (4 * (1 + α) / β + 9) ^ d`, via the first-pivot charging argument of
Lemma 4 (`main.tex:706-723`). -/
private lemma card_largeTarget_edges_le {V : Type*} [MetricSpace V] [Fintype V] {d : ℝ}
    (hd : HasDoublingDimLE V d) (rS : V → ℝ) {Mmax wmin α β : ℝ} {γ : ℕ}
    (hM : 0 < Mmax) (hα : 0 < α) (hβ : 0 < β) (h2β : 2 * β < 1)
    (hγ_sep : 1 + α + 2 * β ≤ β * (1 + α) ^ (2 * γ)) :
    let L := maxLevel Mmax wmin α
    let E₁ : Finset ((_ : ℕ) × (V × V)) :=
      (Finset.range (L + 1)).sigma fun i ↦
        (stageEdges rS Mmax α β i).filter fun e ↦ levelRadius Mmax α (i + 1) ≤ rS e.2
    (E₁.card : ℝ) ≤
      2 * (Fintype.card V : ℝ) * ((2 * γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
  classical
  intro L E₁
  let firstPivot : V → ℕ := fun v ↦
    if h : ∃ j ≤ L, v ∈ pivots rS Mmax α β j then Nat.find h else L + 1
  have hfirst_mem : ∀ {v : V} {i : ℕ}, i ≤ L → v ∈ pivots rS Mmax α β i →
      firstPivot v ≤ i ∧ v ∈ pivots rS Mmax α β (firstPivot v) := by
    intro v i hi hv
    have hex : ∃ j ≤ L, v ∈ pivots rS Mmax α β j := ⟨i, hi, hv⟩
    dsimp [firstPivot]
    simp only [hex, ↓reduceDIte]
    exact ⟨Nat.find_min' hex ⟨hi, hv⟩, (Nat.find_spec hex).2⟩
  -- For any `⟨i, (p, q)⟩ ∈ E₁`, let `x = NN(p, P_i)` and `y = NN(q, P_i)`.
  have hcharge : ∀ z ∈ E₁,
      let i := z.1
      let x := nearestPivot (pivots rS Mmax α β i) z.2.1
      let y := nearestPivot (pivots rS Mmax α β i) z.2.2
      x ∈ pivots rS Mmax α β i ∧ y ∈ pivots rS Mmax α β i ∧
        dist x y ≤ (1 + α + 2 * β) * levelRadius Mmax α (i + 1) ∧
        (i ≤ firstPivot x + 2 * γ ∨ i ≤ firstPivot y + 2 * γ) := by
    intro ⟨i, p, q⟩ hz
    dsimp only
    simp only [E₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hz
    obtain ⟨hi_lt, hpq_stage, hrq⟩ := hz
    have hi_le : i ≤ L := Nat.lt_succ_iff.mp hi_lt
    have hpq_lvl := mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset rS Mmax α β i
      hpq_stage)
    have hrp : levelRadius Mmax α (i + 1) ≤ rS p :=
      hpq_lvl.2.1.le.trans (diskGraph_adj.mp hpq_lvl.1).2
    have hpx := dist_nearestPivot_pivots_le rS hM hα hβ i hrp
    have hqy := dist_nearestPivot_pivots_le rS hM hα hβ i hrq
    set x := nearestPivot (pivots rS Mmax α β i) p
    set y := nearestPivot (pivots rS Mmax α β i) q
    have hMi_pos : 0 < levelRadius Mmax α (i + 1) := levelRadius_pos hM hα (i + 1)
    have hxy_ne : x ≠ y := by
      intro heq
      have h1 : dist p q ≤ dist p x + dist y q := by
        rw [heq]; exact dist_triangle p y q
      rw [dist_comm y q] at h1
      have h2 : dist p q ≤ 2 * β * levelRadius Mmax α (i + 1) := by linarith [hpx.2, hqy.2]
      have h3 : 2 * β * levelRadius Mmax α (i + 1) < levelRadius Mmax α (i + 1) := by nlinarith
      linarith [hpq_lvl.2.1]
    have hxy_le : dist x y ≤ (1 + α + 2 * β) * levelRadius Mmax α (i + 1) := by
      calc
        dist x y ≤ dist x p + dist p y := dist_triangle _ _ _
        _ ≤ dist x p + (dist p q + dist q y) := add_le_add_right (dist_triangle _ _ _) _
        _ = dist p x + dist p q + dist q y := by rw [dist_comm x p]; ring
        _ ≤ β * levelRadius Mmax α (i + 1) + levelRadius Mmax α i +
            β * levelRadius Mmax α (i + 1) := by linarith [hpx.2, hqy.2, hpq_lvl.2.2]
        _ = (1 + α + 2 * β) * levelRadius Mmax α (i + 1) := by
          rw [levelRadius_eq_mul_succ hα i]; ring
    refine ⟨hpx.1, hqy.1, hxy_le, ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨hfx, hfy⟩ := hboth
    let k : ℕ := i - 2 * γ
    have hxk : x ∈ pivots rS Mmax α β k :=
      pivots_mono rS Mmax α β (by omega : firstPivot x ≤ k) (hfirst_mem hi_le hpx.1).2
    have hyk : y ∈ pivots rS Mmax α β k :=
      pivots_mono rS Mmax α β (by omega : firstPivot y ≤ k) (hfirst_mem hi_le hqy.1).2
    have hsep := pivots_separated rS hM hα hβ k x hxk y hyk hxy_ne
    have hrad : levelRadius Mmax α (k + 1) = (1 + α) ^ (2 * γ) * levelRadius Mmax α (i + 1) := by
      have := levelRadius_eq_pow_mul (Mmax := Mmax) hα (j := k + 1) (i := i + 1) (by omega)
      simpa [show i + 1 - (k + 1) = 2 * γ by omega] using this
    rw [hrad] at hsep
    have hcontra : (1 + α + 2 * β) * levelRadius Mmax α (i + 1) ≤
        β * ((1 + α) ^ (2 * γ) * levelRadius Mmax α (i + 1)) := by
      have := mul_le_mul_of_nonneg_right hγ_sep hMi_pos.le
      linarith
    linarith
  let E₁L := E₁.filter fun z ↦
    z.1 ≤ firstPivot (nearestPivot (pivots rS Mmax α β z.1) z.2.1) + 2 * γ
  let E₁R := E₁.filter fun z ↦
    z.1 ≤ firstPivot (nearestPivot (pivots rS Mmax α β z.1) z.2.2) + 2 * γ
  have hE₁_sub : E₁ ⊆ E₁L ∪ E₁R := by
    intro z hz
    rw [Finset.mem_union]
    rcases (hcharge z hz).2.2.2 with hL | hR
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz, hL⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hz, hR⟩)
  have hpivot_ball_card : ∀ (i : ℕ) (v : V),
      (((pivots rS Mmax α β i).filter fun w ↦
        dist v w ≤ (1 + α + 2 * β) * levelRadius Mmax α (i + 1)).card : ℝ) ≤
        (4 * (1 + α) / β + 9) ^ d := by
    intro i v
    have hMi_pos : 0 < levelRadius Mmax α (i + 1) := levelRadius_pos hM hα (i + 1)
    let R : ℝ := (1 + α + 2 * β) * levelRadius Mmax α (i + 1)
    let sep : ℝ := β * levelRadius Mmax α (i + 1)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hsep_pos : 0 < sep := mul_pos hβ hMi_pos
    have hpack := card_le_of_separated_closedBall_doubling hd hR hsep_pos
      (U := (pivots rS Mmax α β i).filter fun w ↦
        dist v w ≤ (1 + α + 2 * β) * levelRadius Mmax α (i + 1))
      (x₀ := v)
      (fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_comm]
        exact (Finset.mem_filter.mp hw).2)
      (fun u hu w hw hne ↦
        (pivots_separated rS hM hα hβ i u (Finset.mem_filter.mp hu).1 w
          (Finset.mem_filter.mp hw).1 hne).le)
    have hratio : 4 * R / sep + 1 = 4 * (1 + α) / β + 9 := by
      dsimp [R, sep]
      have hMne : levelRadius Mmax α (i + 1) ≠ 0 := hMi_pos.ne'
      have hβne : β ≠ 0 := hβ.ne'
      field_simp
      ring
    rwa [hratio] at hpack
  let Kset : Finset ((_ : V) × ℕ) :=
    Finset.univ.sigma fun v : V ↦ Finset.Icc (firstPivot v) (firstPivot v + 2 * γ)
  have hKcard : Kset.card = Fintype.card V * (2 * γ + 1) := by
    have hIcc : ∀ v : V, (Finset.Icc (firstPivot v) (firstPivot v + 2 * γ)).card = 2 * γ + 1 := by
      intro v; rw [Nat.card_Icc]; omega
    simp only [Kset, Finset.card_sigma, hIcc, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Bound `E₁L.card` via fiberwise sum over `Kset`.
  have hE₁L_card : (E₁L.card : ℝ) ≤
      (Fintype.card V : ℝ) * ((2 * γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
    let key : ((_ : ℕ) × (V × V)) → ((_ : V) × ℕ) :=
      fun z ↦ ⟨nearestPivot (pivots rS Mmax α β z.1) z.2.1, z.1⟩
    have hmaps : ∀ z ∈ E₁L, key z ∈ Kset := by
      intro z hz
      obtain ⟨hzE₁, hz_hi⟩ := Finset.mem_filter.mp hz
      have hi_le : z.1 ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hzE₁).1)
      have hx_mem := (hcharge z hzE₁).1
      have hlo := (hfirst_mem hi_le hx_mem).1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hlo, hz_hi⟩⟩
    have hfib : ∀ k ∈ Kset, ((E₁L.filter fun z ↦ key z = k).card : ℝ) ≤
        (4 * (1 + α) / β + 9) ^ d := by
      rintro ⟨v, i⟩ _
      let S := E₁L.filter fun z ↦ key z = ⟨v, i⟩
      let T := (pivots rS Mmax α β i).filter fun w ↦
        dist v w ≤ (1 + α + 2 * β) * levelRadius Mmax α (i + 1)
      have hle : S.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn
          (fun z ↦ nearestPivot (pivots rS Mmax α β z.1) z.2.2) ?_ ?_
        · intro z hz
          have hzS : z ∈ S := hz
          obtain ⟨hzL, hkey⟩ := Finset.mem_filter.mp hzS
          have hzE₁ := (Finset.mem_filter.mp hzL).1
          have hveq : nearestPivot (pivots rS Mmax α β z.1) z.2.1 = v :=
            congrArg Sigma.fst hkey
          have hieq : z.1 = i := by
            have := congrArg Sigma.snd hkey
            simpa using this
          have hch := hcharge z hzE₁
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨by rw [← hieq]; exact hch.2.1, ?_⟩
          rw [← hveq, ← hieq]
          exact hch.2.2.1
        · intro z₁ hz₁ z₂ hz₂ heq
          have hz₁S : z₁ ∈ S := hz₁
          have hz₂S : z₂ ∈ S := hz₂
          obtain ⟨hz₁L, hkey₁⟩ := Finset.mem_filter.mp hz₁S
          obtain ⟨hz₂L, hkey₂⟩ := Finset.mem_filter.mp hz₂S
          have hi₁ : z₁.1 = i := by simpa using congrArg Sigma.snd hkey₁
          have hi₂ : z₂.1 = i := by simpa using congrArg Sigma.snd hkey₂
          have hsrc₁ : nearestPivot (pivots rS Mmax α β i) z₁.2.1 = v := by
            rw [← hi₁]; exact congrArg Sigma.fst hkey₁
          have hsrc₂ : nearestPivot (pivots rS Mmax α β i) z₂.2.1 = v := by
            rw [← hi₂]; exact congrArg Sigma.fst hkey₂
          have hz₁E₁ := (Finset.mem_filter.mp hz₁L).1
          have hz₂E₁ := (Finset.mem_filter.mp hz₂L).1
          have hm₁ := Finset.mem_filter.mp (Finset.mem_sigma.mp hz₁E₁).2
          have hm₂ := Finset.mem_filter.mp (Finset.mem_sigma.mp hz₂E₁).2
          have he₁₂ : z₁.2 = z₂.2 := by
            have he₁' : z₁.2 ∈ stageEdges rS Mmax α β i := by rw [← hi₁]; exact hm₁.1
            have he₂' : z₂.2 ∈ stageEdges rS Mmax α β i := by rw [← hi₂]; exact hm₂.1
            have hr₁' : levelRadius Mmax α (i + 1) ≤ rS z₁.2.2 := by rw [← hi₁]; exact hm₁.2
            have hr₂' : levelRadius Mmax α (i + 1) ≤ rS z₂.2.2 := by rw [← hi₂]; exact hm₂.2
            have htgt : nearestPivot (pivots rS Mmax α β i) z₁.2.2 =
                nearestPivot (pivots rS Mmax α β i) z₂.2.2 := by
              simpa [hi₁, hi₂] using heq
            exact stageEdges_inj_large rS Mmax α β i he₁' he₂' hr₁' hr₂'
              (hsrc₁.trans hsrc₂.symm) htgt
          exact Sigma.ext (hi₁.trans hi₂.symm) (heq_of_eq he₁₂)
      exact (Nat.cast_le.mpr hle).trans (hpivot_ball_card i v)
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart, Nat.cast_sum]
    calc
      ∑ k ∈ Kset, ((E₁L.filter fun z ↦ key z = k).card : ℝ)
          ≤ ∑ _k ∈ Kset, (4 * (1 + α) / β + 9) ^ d := Finset.sum_le_sum hfib
      _ = (Kset.card : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) * ((2 * γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
        rw [hKcard, Nat.cast_mul]
  -- Symmetrically bound `E₁R.card`.
  have hE₁R_card : (E₁R.card : ℝ) ≤
      (Fintype.card V : ℝ) * ((2 * γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
    let key : ((_ : ℕ) × (V × V)) → ((_ : V) × ℕ) :=
      fun z ↦ ⟨nearestPivot (pivots rS Mmax α β z.1) z.2.2, z.1⟩
    have hmaps : ∀ z ∈ E₁R, key z ∈ Kset := by
      intro z hz
      obtain ⟨hzE₁, hz_hi⟩ := Finset.mem_filter.mp hz
      have hi_le : z.1 ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hzE₁).1)
      have hy_mem := (hcharge z hzE₁).2.1
      have hlo := (hfirst_mem hi_le hy_mem).1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hlo, hz_hi⟩⟩
    have hfib : ∀ k ∈ Kset, ((E₁R.filter fun z ↦ key z = k).card : ℝ) ≤
        (4 * (1 + α) / β + 9) ^ d := by
      rintro ⟨v, i⟩ _
      let S := E₁R.filter fun z ↦ key z = ⟨v, i⟩
      let T := (pivots rS Mmax α β i).filter fun w ↦
        dist v w ≤ (1 + α + 2 * β) * levelRadius Mmax α (i + 1)
      have hle : S.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn
          (fun z ↦ nearestPivot (pivots rS Mmax α β z.1) z.2.1) ?_ ?_
        · intro z hz
          have hzS : z ∈ S := hz
          obtain ⟨hzR, hkey⟩ := Finset.mem_filter.mp hzS
          have hzE₁ := (Finset.mem_filter.mp hzR).1
          have hveq : nearestPivot (pivots rS Mmax α β z.1) z.2.2 = v :=
            congrArg Sigma.fst hkey
          have hieq : z.1 = i := by simpa using congrArg Sigma.snd hkey
          have hch := hcharge z hzE₁
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨by rw [← hieq]; exact hch.1, ?_⟩
          rw [← hveq, ← hieq, dist_comm]
          exact hch.2.2.1
        · intro z₁ hz₁ z₂ hz₂ heq
          have hz₁S : z₁ ∈ S := hz₁
          have hz₂S : z₂ ∈ S := hz₂
          obtain ⟨hz₁R, hkey₁⟩ := Finset.mem_filter.mp hz₁S
          obtain ⟨hz₂R, hkey₂⟩ := Finset.mem_filter.mp hz₂S
          have hi₁ : z₁.1 = i := by simpa using congrArg Sigma.snd hkey₁
          have hi₂ : z₂.1 = i := by simpa using congrArg Sigma.snd hkey₂
          have htgt₁ : nearestPivot (pivots rS Mmax α β i) z₁.2.2 = v := by
            rw [← hi₁]; exact congrArg Sigma.fst hkey₁
          have htgt₂ : nearestPivot (pivots rS Mmax α β i) z₂.2.2 = v := by
            rw [← hi₂]; exact congrArg Sigma.fst hkey₂
          have hz₁E₁ := (Finset.mem_filter.mp hz₁R).1
          have hz₂E₁ := (Finset.mem_filter.mp hz₂R).1
          have hm₁ := Finset.mem_filter.mp (Finset.mem_sigma.mp hz₁E₁).2
          have hm₂ := Finset.mem_filter.mp (Finset.mem_sigma.mp hz₂E₁).2
          have he₁₂ : z₁.2 = z₂.2 := by
            have he₁' : z₁.2 ∈ stageEdges rS Mmax α β i := by rw [← hi₁]; exact hm₁.1
            have he₂' : z₂.2 ∈ stageEdges rS Mmax α β i := by rw [← hi₂]; exact hm₂.1
            have hr₁' : levelRadius Mmax α (i + 1) ≤ rS z₁.2.2 := by rw [← hi₁]; exact hm₁.2
            have hr₂' : levelRadius Mmax α (i + 1) ≤ rS z₂.2.2 := by rw [← hi₂]; exact hm₂.2
            have hsrc : nearestPivot (pivots rS Mmax α β i) z₁.2.1 =
                nearestPivot (pivots rS Mmax α β i) z₂.2.1 := by
              simpa [hi₁, hi₂] using heq
            exact stageEdges_inj_large rS Mmax α β i he₁' he₂' hr₁' hr₂'
              hsrc (htgt₁.trans htgt₂.symm)
          exact Sigma.ext (hi₁.trans hi₂.symm) (heq_of_eq he₁₂)
      exact (Nat.cast_le.mpr hle).trans (hpivot_ball_card i v)
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart, Nat.cast_sum]
    calc
      ∑ k ∈ Kset, ((E₁R.filter fun z ↦ key z = k).card : ℝ)
          ≤ ∑ _k ∈ Kset, (4 * (1 + α) / β + 9) ^ d := Finset.sum_le_sum hfib
      _ = (Kset.card : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) * ((2 * γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
        rw [hKcard, Nat.cast_mul]
  have hunion : (E₁.card : ℝ) ≤ (E₁L.card : ℝ) + (E₁R.card : ℝ) := by
    have hnat : E₁.card ≤ E₁L.card + E₁R.card :=
      (Finset.card_le_card hE₁_sub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  linarith

/-- **Lemma 4 (`\label{L-smaller}`, `main.tex:699-730`)**: the pruned relaxed spanner `Ĥ` has at
most `16 * n * (γ + 1) * (4 * (1 + α) / β + 9) ^ d` edges (`O(n * γ / ε^d)`). -/
theorem relaxedDiskSpanner_edgeCount_le {V : Type*} [MetricSpace V] [Fintype V] {d : ℝ}
    (hd : HasDoublingDimLE V d) (r : V → ℝ) {Mmax wmin α β ε : ℝ} {γ : ℕ}
    (hM : 0 < Mmax) (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε) (h2β : 2 * β < 1)
    (hγ_sep : 1 + α + 2 * β ≤ β * (1 + α) ^ (2 * γ)) :
    (digraphEdgeCount (relaxedDiskSpanner r Mmax wmin α β ε γ) : ℝ) ≤
      16 * (Fintype.card V : ℝ) * ((γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
  classical
  by_cases hV : IsEmpty V
  · have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hE0 : digraphEdgeCount (relaxedDiskSpanner r Mmax wmin α β ε γ) = 0 := by
      rw [digraphEdgeCount_eq_card]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun e _ ↦ hV.false e.1)
    rw [hcard0, hE0]
    simp
  · rw [not_isEmpty_iff] at hV
    have hd0 : 0 ≤ d := hd.nonneg
    let L := maxLevel Mmax wmin α
    let r' := relaxedRadius ε r
    let E₁H : Finset ((_ : ℕ) × (V × V)) :=
      (Finset.range (L + 1)).sigma fun i ↦
        (stageEdges r Mmax α β i).filter fun e ↦ levelRadius Mmax α (i + 1) ≤ r e.2
    let E₁H' : Finset ((_ : ℕ) × (V × V)) :=
      (Finset.range (L + 1)).sigma fun i ↦
        (stageEdges r' Mmax α β i).filter fun e ↦ levelRadius Mmax α (i + 1) ≤ r' e.2
    let keptLevels : V → Finset ℕ := fun q ↦
      (incomingLevelsBelow r Mmax wmin α β ε q).filter fun i ↦
        ((incomingLevelsBelow r Mmax wmin α β ε q).filter fun j ↦ i ≤ j).card ≤ 4 * γ
    have hkept_card : ∀ q : V, (keptLevels q).card ≤ 4 * γ := by
      intro q
      by_cases hne : (keptLevels q).Nonempty
      · let i₀ := (keptLevels q).min' hne
        have hi₀_mem : i₀ ∈ keptLevels q := Finset.min'_mem _ hne
        have hsub : keptLevels q ⊆
            (incomingLevelsBelow r Mmax wmin α β ε q).filter fun j ↦ i₀ ≤ j := by
          intro j hj
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hj).1, Finset.min'_le _ j hj⟩
        exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hi₀_mem).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    let E₂ : Finset (V × V) :=
      (Finset.univ : Finset V).biUnion fun q ↦
        (keptLevels q).biUnion fun i ↦
          stageInEdges r Mmax α β i q ∪ stageInEdges r' Mmax α β i q
    have hcase1 : ∀ {i : ℕ} {p q : V}, i ≤ L →
        ((p, q) ∈ stageEdges r Mmax α β i ∨ (p, q) ∈ stageEdges r' Mmax α β i) →
        scaleLevel Mmax wmin α (r q) < i →
        (p, q) ∈ E₁H.image Sigma.snd ∪ E₁H'.image Sigma.snd := by
      intro i p q hi_le hmem hgt
      have hrq_gt : levelRadius Mmax α i < r q :=
        levelRadius_lt_of_scaleLevel_lt hM hα hi_le hgt
      have hrq_ge : levelRadius Mmax α (i + 1) ≤ r q :=
        (levelRadius_strictAnti hM hα (Nat.lt_succ_self i)).le.trans hrq_gt.le
      have hr'q_ge : levelRadius Mmax α (i + 1) ≤ r' q := by
        have hpos : 0 < levelRadius Mmax α (i + 1) := levelRadius_pos hM hα (i + 1)
        have hrq_nn : 0 ≤ r q := hpos.le.trans hrq_ge
        dsimp [r']
        rw [relaxedRadius_apply]
        nlinarith
      rcases hmem with hH | hH'
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, (p, q)⟩, ?_, rfl⟩)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le),
          Finset.mem_filter.mpr ⟨hH, hrq_ge⟩⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, (p, q)⟩, ?_, rfl⟩)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le),
          Finset.mem_filter.mpr ⟨hH', hr'q_ge⟩⟩
    have hcover : digraphEdgeFinset (relaxedDiskSpanner r Mmax wmin α β ε γ) ⊆
        (E₁H.image Sigma.snd ∪ E₁H'.image Sigma.snd) ∪ E₂ := by
      intro ⟨p, q⟩ hpq
      obtain ⟨i, hi_le, hmem, hsurv⟩ := mem_digraphEdgeFinset.mp hpq
      rcases hsurv with hgt | hkept
      · exact Finset.mem_union_left _ (hcase1 hi_le hmem hgt)
      · by_cases hle : i ≤ scaleLevel Mmax wmin α (r q)
        · refine Finset.mem_union_right _ ?_
          refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
            Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩⟩
          · refine Finset.mem_filter.mpr ⟨?_, hkept⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le),
              hle, ⟨p, hmem⟩⟩
          · rcases hmem with hH | hH'
            · exact Finset.mem_union_left _ (mem_stageInEdges.mpr ⟨hH, rfl⟩)
            · exact Finset.mem_union_right _ (mem_stageInEdges.mpr ⟨hH', rfl⟩)
        · push Not at hle
          exact Finset.mem_union_left _ (hcase1 hi_le hmem hle)
    have hE₁H := card_largeTarget_edges_le hd r (wmin := wmin) hM hα hβ h2β hγ_sep
    have hE₁H' := card_largeTarget_edges_le hd r' (wmin := wmin) hM hα hβ h2β hγ_sep
    have hE₂ : (E₂.card : ℝ) ≤
        8 * (Fintype.card V : ℝ) * (γ : ℝ) * (4 * (1 + α) / β + 5) ^ d := by
      have h1 : (E₂.card : ℝ) ≤ ∑ q : V,
          ∑ i ∈ keptLevels q,
            (((stageInEdges r Mmax α β i q).card : ℝ) +
              ((stageInEdges r' Mmax α β i q).card : ℝ)) := by
        have hnat : E₂.card ≤ ∑ q : V, ∑ i ∈ keptLevels q,
            ((stageInEdges r Mmax α β i q).card +
              (stageInEdges r' Mmax α β i q).card) := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ ↦ ?_)
          exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ Finset.card_union_le _ _)
        exact_mod_cast hnat
      have h2 : ∀ q : V,
          ∑ i ∈ keptLevels q,
            (((stageInEdges r Mmax α β i q).card : ℝ) +
              ((stageInEdges r' Mmax α β i q).card : ℝ)) ≤
            (4 * γ : ℕ) * (2 * (4 * (1 + α) / β + 5) ^ d) := by
        intro q
        have hinner := Finset.sum_le_sum fun i (_ : i ∈ keptLevels q) ↦
          add_le_add (diskSpanner_stage_inDegree_le hd r hM hα hβ i q)
            (diskSpanner_stage_inDegree_le hd r' hM hα hβ i q)
        rw [Finset.sum_const, nsmul_eq_mul, ← two_mul] at hinner
        have hbase : 0 ≤ 2 * (4 * (1 + α) / β + 5) ^ d := by positivity
        exact hinner.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkept_card q) hbase)
      calc
        (E₂.card : ℝ) ≤ ∑ q : V, ((4 * γ : ℕ) : ℝ) * (2 * (4 * (1 + α) / β + 5) ^ d) :=
          h1.trans (Finset.sum_le_sum fun q _ ↦ h2 q)
        _ = (Fintype.card V : ℝ) * ((4 * γ : ℕ) : ℝ) * (2 * (4 * (1 + α) / β + 5) ^ d) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        _ = 8 * (Fintype.card V : ℝ) * (γ : ℝ) * (4 * (1 + α) / β + 5) ^ d := by
          push_cast; ring
    have hpow_le : (4 * (1 + α) / β + 5) ^ d ≤ (4 * (1 + α) / β + 9) ^ d :=
      Real.rpow_le_rpow (by positivity) (by linarith) hd0
    have hpow_nn : 0 ≤ (4 * (1 + α) / β + 9) ^ d := by positivity
    have htot : (digraphEdgeCount (relaxedDiskSpanner r Mmax wmin α β ε γ) : ℝ) ≤
        (E₁H.card : ℝ) + (E₁H'.card : ℝ) + (E₂.card : ℝ) := by
      have hnat : digraphEdgeCount (relaxedDiskSpanner r Mmax wmin α β ε γ) ≤
          E₁H.card + E₁H'.card + E₂.card := by
        rw [digraphEdgeCount_eq_card]
        calc
          (digraphEdgeFinset (relaxedDiskSpanner r Mmax wmin α β ε γ)).card
              ≤ ((E₁H.image Sigma.snd ∪ E₁H'.image Sigma.snd) ∪ E₂).card :=
            Finset.card_le_card hcover
          _ ≤ (E₁H.image Sigma.snd ∪ E₁H'.image Sigma.snd).card + E₂.card :=
            Finset.card_union_le _ _
          _ ≤ (E₁H.image Sigma.snd).card + (E₁H'.image Sigma.snd).card + E₂.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ E₁H.card + E₁H'.card + E₂.card :=
            Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
      exact_mod_cast hnat
    have hE₂' : (E₂.card : ℝ) ≤
        8 * (Fintype.card V : ℝ) * (γ : ℝ) * (4 * (1 + α) / β + 9) ^ d :=
      hE₂.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hV_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
    have hγ_nn : (0 : ℝ) ≤ (γ : ℝ) := by positivity
    have hsum : 2 * (Fintype.card V : ℝ) * ((2 * γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d +
        2 * (Fintype.card V : ℝ) * ((2 * γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d +
        8 * (Fintype.card V : ℝ) * (γ : ℝ) * (4 * (1 + α) / β + 9) ^ d ≤
        16 * (Fintype.card V : ℝ) * ((γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d := by
      push_cast
      nlinarith
    linarith

/-! ### Claim (`main.tex:761-762`) and Geometric Decay Helpers -/

/-- Geometric decay sum bound along a chain `q 0, ..., q (m + 1)`. -/
private lemma geom_chain_sum_le {V : Type*} [PseudoMetricSpace V]
    (q : ℕ → V) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∀ m : ℕ,
      (∀ i < m, dist (q (i + 1)) (q i) ≤ β * dist (q (i + 2)) (q (i + 1))) →
      ∑ i ∈ Finset.range m, dist (q (i + 1)) (q i) ≤
        (β / (1 - β)) * dist (q (m + 1)) (q m)
  | 0, _ => by
    simp only [Finset.range_zero, Finset.sum_empty]
    have : 0 < 1 - β := by linarith
    positivity
  | m + 1, hstep => by
    rw [Finset.sum_range_succ]
    have ih := geom_chain_sum_le q hβ₀ hβ₁ m fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    have hlast := hstep m (Nat.lt_succ_self m)
    have h1m : 0 < 1 - β := by linarith
    have hfac : β / (1 - β) + 1 = 1 / (1 - β) := by field_simp; ring
    have hmul : (1 / (1 - β)) * (β * dist (q (m + 2)) (q (m + 1))) =
        (β / (1 - β)) * dist (q (m + 2)) (q (m + 1)) := by field_simp
    calc
      (∑ i ∈ Finset.range m, dist (q (i + 1)) (q i)) + dist (q (m + 1)) (q m)
          ≤ (β / (1 - β)) * dist (q (m + 1)) (q m) + dist (q (m + 1)) (q m) :=
        add_le_add_left ih _
      _ = (β / (1 - β) + 1) * dist (q (m + 1)) (q m) := by ring
      _ = (1 / (1 - β)) * dist (q (m + 1)) (q m) := by rw [hfac]
      _ ≤ (1 / (1 - β)) * (β * dist (q (m + 2)) (q (m + 1))) :=
        mul_le_mul_of_nonneg_left hlast (by positivity)
      _ = (β / (1 - β)) * dist (q (m + 2)) (q (m + 1)) := hmul

/-- Triangle inequality along a chain `q 0, q 1, ..., q k`. -/
private lemma dist_chain_le_sum {V : Type*} [PseudoMetricSpace V] (q : ℕ → V) :
    ∀ k : ℕ, dist (q k) (q 0) ≤ ∑ i ∈ Finset.range k, dist (q (i + 1)) (q i)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    calc
      dist (q (k + 1)) (q 0) ≤ dist (q (k + 1)) (q k) + dist (q k) (q 0) :=
        dist_triangle _ _ _
      _ ≤ dist (q (k + 1)) (q k) + ∑ i ∈ Finset.range k, dist (q (i + 1)) (q i) :=
        add_le_add_right (dist_chain_le_sum q k) _
      _ = (∑ i ∈ Finset.range k, dist (q (i + 1)) (q i)) + dist (q (k + 1)) (q k) :=
        add_comm _ _

/-- **Claim (`main.tex:761-762`)**: for a sequence `q 0, ..., q t` (`t ≥ 1`, 0-indexed so `q 0 = q`)
with step growth `dist (q (i + 1)) (q i) ≤ β * dist (q (i + 2)) (q (i + 1))`, `0 ≤ β < 1 / 2`,
and `β * D < dist (q t) (q 0)`, the last step satisfies `(β / 2) * D ≤ dist (q t) (q (t - 1))`. -/
theorem sequence_step_lower_bound {V : Type*} [PseudoMetricSpace V]
    (q : ℕ → V) {t : ℕ} (ht : 1 ≤ t) {β D : ℝ} (hβ₀ : 0 ≤ β) (hβ_half : β < 1 / 2)
    (hstep : ∀ i < t - 1, dist (q (i + 1)) (q i) ≤ β * dist (q (i + 2)) (q (i + 1)))
    (hfar : β * D < dist (q t) (q 0)) :
    (β / 2) * D ≤ dist (q t) (q (t - 1)) := by
  by_contra hlt
  push Not at hlt
  have ht_eq : (t - 1) + 1 = t := by omega
  have hsum : dist (q t) (q 0) ≤
      (∑ i ∈ Finset.range (t - 1), dist (q (i + 1)) (q i)) + dist (q t) (q (t - 1)) := by
    have htri := dist_chain_le_sum q t
    rw [← ht_eq, Finset.sum_range_succ, ht_eq] at htri
    exact htri
  have hgeom : ∑ i ∈ Finset.range (t - 1), dist (q (i + 1)) (q i) ≤
      (β / (1 - β)) * dist (q t) (q (t - 1)) := by
    have := geom_chain_sum_le q hβ₀ (by linarith) (t - 1) hstep
    rwa [ht_eq] at this
  have hratio_lt : β / (1 - β) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hnn : 0 ≤ dist (q t) (q (t - 1)) := dist_nonneg
  have hpref : ∑ i ∈ Finset.range (t - 1), dist (q (i + 1)) (q i) ≤ dist (q t) (q (t - 1)) :=
    hgeom.trans (by nlinarith)
  linarith

/-- Total chain length bound on `q 0, ..., q m`. -/
private lemma chain_total_length_le {V : Type*} [PseudoMetricSpace V]
    (q : ℕ → V) {m : ℕ} {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ3 : β < 1 / 3) (hB : 0 ≤ B)
    (hstep : ∀ i < m - 1, dist (q (i + 1)) (q i) ≤ β * dist (q (i + 2)) (q (i + 1)))
    (hdist : dist (q m) (q 0) ≤ B) :
    ∑ i ∈ Finset.range m, dist (q (i + 1)) (q i) ≤ (1 / (1 - 2 * β)) * B := by
  cases m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have : 0 < 1 - 2 * β := by linarith
    positivity
  | succ m =>
    rw [Finset.sum_range_succ]
    have hgeom := geom_chain_sum_le q hβ₀ (by linarith) m (by simpa using hstep)
    have htri : dist (q (m + 1)) (q m) ≤ dist (q (m + 1)) (q 0) + dist (q m) (q 0) := by
      calc
        dist (q (m + 1)) (q m) ≤ dist (q (m + 1)) (q 0) + dist (q 0) (q m) :=
          dist_triangle _ _ _
        _ = dist (q (m + 1)) (q 0) + dist (q m) (q 0) := by rw [dist_comm (q 0)]
    have hqm : dist (q m) (q 0) ≤ ∑ i ∈ Finset.range m, dist (q (i + 1)) (q i) :=
      dist_chain_le_sum q m
    have h1m : 0 < 1 - β := by linarith
    have h12m : 0 < 1 - 2 * β := by linarith
    have hstep_bound : (1 - β / (1 - β)) * dist (q (m + 1)) (q m) ≤ B := by
      have : dist (q (m + 1)) (q m) ≤ B + (β / (1 - β)) * dist (q (m + 1)) (q m) := by linarith
      linarith
    have hcoef1 : 1 - β / (1 - β) = (1 - 2 * β) / (1 - β) := by field_simp; ring
    have hcoef2 : β / (1 - β) + 1 = 1 / (1 - β) := by field_simp; ring
    rw [hcoef1] at hstep_bound
    have hlast_le : dist (q (m + 1)) (q m) ≤ ((1 - β) / (1 - 2 * β)) * B := by
      have hnn : 0 ≤ (1 - β) / (1 - 2 * β) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hstep_bound hnn
      have hcancel : (1 - β) / (1 - 2 * β) * ((1 - 2 * β) / (1 - β) * dist (q (m + 1)) (q m)) =
          dist (q (m + 1)) (q m) := by
        rw [← mul_assoc, div_mul_div_cancel₀ h12m.ne', div_self h1m.ne', one_mul]
      linarith
    calc
      (∑ i ∈ Finset.range m, dist (q (i + 1)) (q i)) + dist (q (m + 1)) (q m)
          ≤ (β / (1 - β) + 1) * dist (q (m + 1)) (q m) := by linarith
      _ = (1 / (1 - β)) * dist (q (m + 1)) (q m) := by rw [hcoef2]
      _ ≤ (1 / (1 - β)) * (((1 - β) / (1 - 2 * β)) * B) :=
        mul_le_mul_of_nonneg_left hlast_le (by positivity)
      _ = (1 / (1 - 2 * β)) * B := by field_simp

/-! ### Lemma 5 (`\label{L-Stretch1}`, `main.tex:736-873`): Stretch of `Ĥ` -/

/-- Pick the `(γ + 1)`-th largest element of a finite set `S : Finset ℕ` when `γ < S.card`. -/
private lemma exists_kth_largest {S : Finset ℕ} {γ : ℕ} (hcard : γ < S.card) :
    ∃ k ∈ S, (S.filter fun j ↦ k ≤ j).card = γ + 1 := by
  classical
  let L := S.sort (· ≥ ·)
  have hlen : L.length = S.card := Finset.length_sort _
  have hγL : γ < L.length := by omega
  let k := L[γ]'hγL
  have hkS : k ∈ S := (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hγL)
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hsorted : L.Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  have hbij : (S.filter fun j ↦ k ≤ j).card = (L.take (γ + 1)).length := by
    have hnd_take : (L.take (γ + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
    rw [← List.toFinset_card_of_nodup hnd_take]
    congr 1
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hxS, hkx⟩
      have hxL : x ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hxS
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxL
      have hidx_le : idx ≤ γ := by
        by_contra hgt
        push Not at hgt
        have hrel : L[γ]'hγL ≥ L[idx]'hidx :=
          List.pairwise_iff_getElem.mp hsorted γ idx hγL hidx hgt
        have hneq : L[γ]'hγL ≠ L[idx]'hidx :=
          fun h ↦ absurd ((List.Nodup.getElem_inj_iff hnd).mp h) (by omega)
        omega
      rw [List.mem_iff_getElem]
      refine ⟨idx, ?_, ?_⟩
      · rw [List.length_take]; omega
      · rw [List.getElem_take]
    · intro hxtake
      rw [List.mem_iff_getElem] at hxtake
      obtain ⟨idx, hidx, rfl⟩ := hxtake
      rw [List.length_take] at hidx
      have hidx_L : idx < L.length := by omega
      rw [List.getElem_take]
      refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hidx_L), ?_⟩
      by_cases heq : idx = γ
      · subst heq; exact le_rfl
      · have hlt : idx < γ := by omega
        exact List.pairwise_iff_getElem.mp hsorted idx γ hidx_L hγL hlt
  refine ⟨k, hkS, ?_⟩
  rw [hbij, List.length_take]
  omega

/-- Factored chain-stopping helper for Lemma 5: for any edge `(p, q)` of `I`, constructs a
stopping point `qStar` with `dist qStar q ≤ β * dist p q`, an unpruned `Hhat`-walk `qStar ⇝ q`
of weight at most `(β / (1 - 2 * β)) * dist p q`, and the survival guarantee on every incoming
`H'`-edge `(x, qStar)` of length at most `(1 + β) * dist p q`. -/
private lemma exists_stopping_point {V : Type*} [MetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax wmin α β ε : ℝ} {γ : ℕ}
    (hw : 0 < wmin) (hM : wmin ≤ Mmax) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hγ_pos : 1 ≤ γ) (hβ_third : β < 1 / 3)
    (hγ_pow : (1 + ε) / β ≤ (1 + α) ^ (γ - 1))
    (hrmax_orig : ∀ v : V, r v ≤ Mmax)
    {p q : V} (hpq_pos : 0 < dist p q) :
    ∃ qStar : V,
      dist qStar q ≤ β * dist p q ∧
      (∃ w : DigraphWalk (relaxedDiskSpanner r Mmax wmin α β ε γ) qStar q,
        w.weight ≤ (β / (1 - 2 * β)) * dist p q) ∧
      (∀ lvl ≤ maxLevel Mmax wmin α, ∀ x : V,
        (x, qStar) ∈ stageEdges (relaxedRadius ε r) Mmax α β lvl →
        dist x qStar ≤ (1 + β) * dist p q →
        survivesPruning r Mmax wmin α β ε γ lvl qStar) := by
  classical
  let Hhat := relaxedDiskSpanner r Mmax wmin α β ε γ
  let r' := relaxedRadius ε r
  let L := maxLevel Mmax wmin α
  have hMpos : 0 < Mmax := hw.trans_le hM
  let hasNext : V → Prop := fun x ↦ γ < (incomingLevelsBelow r Mmax wmin α β ε x).card
  have hex_next : ∀ x : V, hasNext x →
      ∃ s : V, ∃ k ≤ L, k ∈ incomingLevelsBelow r Mmax wmin α β ε x ∧
        ((incomingLevelsBelow r Mmax wmin α β ε x).filter fun j ↦ k ≤ j).card = γ + 1 ∧
        k + γ ≤ scaleLevel Mmax wmin α (r x) ∧
        ((s, x) ∈ stageEdges r Mmax α β k ∨ (s, x) ∈ stageEdges r' Mmax α β k) ∧
        Hhat.Adj s x := by
    intro x hx
    obtain ⟨k, hkS, hkcard⟩ := exists_kth_largest hx
    have hk_filt := Finset.mem_filter.mp hkS
    have hk_leL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_filt.1)
    obtain ⟨s, hs⟩ := hk_filt.2.2
    have hkgamma : k + γ ≤ scaleLevel Mmax wmin α (r x) := by
      have hsub : (incomingLevelsBelow r Mmax wmin α β ε x).filter (fun j ↦ k ≤ j) ⊆
          Finset.Icc k (scaleLevel Mmax wmin α (r x)) := by
        intro j hj
        obtain ⟨hjS, hkj⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Icc.mpr ⟨hkj, (Finset.mem_filter.mp hjS).2.1⟩
      have hle := Finset.card_le_card hsub
      rw [hkcard, Nat.card_Icc] at hle
      omega
    exact ⟨s, k, hk_leL, hkS, hkcard, hkgamma, hs,
      ⟨k, hk_leL, hs, Or.inr (by rw [hkcard]; omega)⟩⟩
  let stepFun : V → V := fun x ↦ if hx : hasNext x then (hex_next x hx).choose else x
  let qSeq : ℕ → V := fun k ↦ stepFun^[k] q
  have hstep_edge : ∀ k : ℕ, hasNext (qSeq k) →
      ∃ lvl ≤ L,
        lvl ∈ incomingLevelsBelow r Mmax wmin α β ε (qSeq k) ∧
        ((incomingLevelsBelow r Mmax wmin α β ε (qSeq k)).filter fun j ↦ lvl ≤ j).card = γ + 1 ∧
        lvl + γ ≤ scaleLevel Mmax wmin α (r (qSeq k)) ∧
        ((qSeq (k + 1), qSeq k) ∈ stageEdges r Mmax α β lvl ∨
          (qSeq (k + 1), qSeq k) ∈ stageEdges r' Mmax α β lvl) ∧
        Hhat.Adj (qSeq (k + 1)) (qSeq k) := by
    intro k hk
    have hsucc : qSeq (k + 1) = (hex_next (qSeq k) hk).choose := by
      simp only [qSeq, Function.iterate_succ_apply', stepFun, hk, ↓reduceDIte]
    rw [hsucc]
    exact (hex_next (qSeq k) hk).choose_spec
  have hstep_grow : ∀ i : ℕ, hasNext (qSeq i) → hasNext (qSeq (i + 1)) →
      dist (qSeq (i + 1)) (qSeq i) < β * dist (qSeq (i + 2)) (qSeq (i + 1)) := by
    intro i hi hi1
    obtain ⟨k₁, _, _, _, _, hmem₁, _⟩ := hstep_edge i hi
    obtain ⟨k₂, _, _, _, hk₂_gam, hmem₂, _⟩ := hstep_edge (i + 1) hi1
    have hdist₁ : dist (qSeq (i + 1)) (qSeq i) ≤ (1 + ε) * r (qSeq (i + 1)) := by
      rcases hmem₁ with hH | hH'
      · have hadj := (mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r Mmax α β k₁
          hH)).1
        have := (diskGraph_adj.mp (diskGraph_le_relaxed hε.le hadj)).2
        rwa [relaxedRadius_apply] at this
      · have hadj := (mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r' Mmax α β k₁
          hH')).1
        have := (diskGraph_adj.mp hadj).2
        dsimp [r'] at this
        rwa [relaxedRadius_apply] at this
    have hr_le : r (qSeq (i + 1)) ≤
        levelRadius Mmax α (scaleLevel Mmax wmin α (r (qSeq (i + 1)))) :=
      le_levelRadius_scaleLevel (hrmax_orig (qSeq (i + 1)))
    have hdist₂ : levelRadius Mmax α (k₂ + 1) < dist (qSeq (i + 2)) (qSeq (i + 1)) := by
      rcases hmem₂ with hH | hH'
      · exact (mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r Mmax α β k₂ hH)).2.1
      · exact (mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r' Mmax α β k₂ hH')).2.1
    have hrad_le : levelRadius Mmax α (scaleLevel Mmax wmin α (r (qSeq (i + 1)))) ≤
        levelRadius Mmax α (k₂ + γ) := levelRadius_anti hMpos hα hk₂_gam
    have hpow_rel : levelRadius Mmax α (k₂ + 1) =
        (1 + α) ^ (γ - 1) * levelRadius Mmax α (k₂ + γ) := by
      have := levelRadius_eq_pow_mul (Mmax := Mmax) hα (j := k₂ + 1) (i := k₂ + γ) (by omega)
      simpa [show k₂ + γ - (k₂ + 1) = γ - 1 by omega] using this
    have hM_gam_pos : 0 < levelRadius Mmax α (k₂ + γ) := levelRadius_pos hMpos hα (k₂ + γ)
    have h1e_le : (1 + ε) * levelRadius Mmax α (k₂ + γ) ≤ β * levelRadius Mmax α (k₂ + 1) := by
      rw [hpow_rel]
      have h1 : 1 + ε ≤ β * (1 + α) ^ (γ - 1) := by
        have := (div_le_iff₀ hβ).mp hγ_pow
        linarith
      nlinarith
    calc
      dist (qSeq (i + 1)) (qSeq i) ≤ (1 + ε) * r (qSeq (i + 1)) := hdist₁
      _ ≤ (1 + ε) * levelRadius Mmax α (scaleLevel Mmax wmin α (r (qSeq (i + 1)))) :=
        mul_le_mul_of_nonneg_left hr_le (by linarith)
      _ ≤ (1 + ε) * levelRadius Mmax α (k₂ + γ) :=
        mul_le_mul_of_nonneg_left hrad_le (by linarith)
      _ ≤ β * levelRadius Mmax α (k₂ + 1) := h1e_le
      _ < β * dist (qSeq (i + 2)) (qSeq (i + 1)) := mul_lt_mul_of_pos_left hdist₂ hβ
  have hchain_walk : ∀ k : ℕ, (∀ i < k, hasNext (qSeq i)) →
      ∃ w : DigraphWalk Hhat (qSeq k) q,
        w.weight = ∑ i ∈ Finset.range k, dist (qSeq (i + 1)) (qSeq i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨.nil, by simp [qSeq]⟩
    | succ k ihk =>
      intro hall
      obtain ⟨w_tail, hw_tail⟩ := ihk fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)
      obtain ⟨_, _, _, _, _, _, hadj⟩ := hstep_edge k (hall k (Nat.lt_succ_self k))
      refine ⟨DigraphWalk.cons hadj w_tail, ?_⟩
      rw [DigraphWalk.weight_cons, hw_tail, Finset.sum_range_succ, add_comm]
  have hstops : ∃ k : ℕ, ¬ hasNext (qSeq k) := by
    by_contra hall
    push Not at hall
    have hinc : StrictMono (fun i : ℕ ↦ dist (qSeq (i + 1)) (qSeq i)) := by
      refine strictMono_nat_of_lt_succ fun i ↦ ?_
      have hg := hstep_grow i (hall i) (hall (i + 1))
      have hpos : 0 < dist (qSeq (i + 2)) (qSeq (i + 1)) := by
        obtain ⟨k₂, _, _, _, _, hmem₂, _⟩ := hstep_edge (i + 1) (hall (i + 1))
        have hMpos' : 0 < levelRadius Mmax α (k₂ + 1) := levelRadius_pos hMpos hα (k₂ + 1)
        rcases hmem₂ with hH | hH'
        · exact hMpos'.trans (mem_levelEdgeFinset.mp
            (stageEdges_subset_levelEdgeFinset r Mmax α β k₂ hH)).2.1
        · exact hMpos'.trans (mem_levelEdgeFinset.mp
            (stageEdges_subset_levelEdgeFinset r' Mmax α β k₂ hH')).2.1
      nlinarith
    have hinj : Function.Injective (fun i : ℕ ↦ (qSeq (i + 1), qSeq i)) := by
      intro i j hij
      by_contra hne
      have heq : dist (qSeq (i + 1)) (qSeq i) = dist (qSeq (j + 1)) (qSeq j) :=
        congrArg (fun a : V × V ↦ dist a.1 a.2) hij
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd heq (ne_of_lt (hinc h))
      · exact absurd heq (ne_of_gt (hinc h))
    exact not_injective_infinite_finite _ hinj
  let K : ℕ := Nat.find hstops
  have hK_stop : ¬ hasNext (qSeq K) := Nat.find_spec hstops
  have hK_active : ∀ i < K, hasNext (qSeq i) := fun i hi ↦ not_not.mp (Nat.find_min hstops hi)
  have hwalk_of_le : ∀ sIdx ≤ K, dist (qSeq sIdx) q ≤ β * dist p q →
      ∃ w : DigraphWalk Hhat (qSeq sIdx) q, w.weight ≤ (β / (1 - 2 * β)) * dist p q := by
    intro sIdx hsIdx hdist
    obtain ⟨w, hw_eq⟩ := hchain_walk sIdx fun j hj ↦ hK_active j (lt_of_lt_of_le hj hsIdx)
    refine ⟨w, ?_⟩
    rw [hw_eq]
    have hbd := chain_total_length_le qSeq hβ.le hβ_third (by positivity : 0 ≤ β * dist p q)
      (fun j hj ↦ (hstep_grow j (hK_active j (by omega)) (hK_active (j + 1) (by omega))).le) hdist
    have : 1 / (1 - 2 * β) * (β * dist p q) = β / (1 - 2 * β) * dist p q := by ring
    linarith
  by_cases hCaseA : ∃ t ≤ K, β * dist p q < dist (qSeq t) q
  · let t := Nat.find hCaseA
    obtain ⟨ht_leK, ht_far⟩ := Nat.find_spec hCaseA
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      have hfar0 : β * dist p q < dist (qSeq 0) q := ht0 ▸ ht_far
      simp only [qSeq, Function.iterate_zero_apply, dist_self] at hfar0
      nlinarith
    have htm1_le : dist (qSeq (t - 1)) q ≤ β * dist p q := by
      have hnot := Nat.find_min hCaseA (show t - 1 < t by omega)
      push Not at hnot
      exact hnot (by omega)
    have hclaim : (β / 2) * dist p q ≤ dist (qSeq t) (qSeq (t - 1)) :=
      sequence_step_lower_bound qSeq ht_pos hβ.le (by linarith)
        (fun i hi ↦ (hstep_grow i (hK_active i (by omega))
          (hK_active (i + 1) (by omega))).le) ht_far
    refine ⟨qSeq (t - 1), htm1_le, hwalk_of_le (t - 1) (by omega) htm1_le, ?_⟩
    intro lvl _ x hxs hxs_dist
    by_cases hgt : scaleLevel Mmax wmin α (r (qSeq (t - 1))) < lvl
    · exact Or.inl hgt
    · push Not at hgt
      refine Or.inr ?_
      obtain ⟨k, _, _, hk_card, _, hk_mem, _⟩ := hstep_edge (t - 1) (hK_active (t - 1) (by omega))
      have hqt_eq : qSeq ((t - 1) + 1) = qSeq t := by congr 1; omega
      rw [hqt_eq] at hk_mem
      have hk_dist : dist (qSeq t) (qSeq (t - 1)) ≤ levelRadius Mmax α k := by
        rcases hk_mem with hH | hH'
        · exact (mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r Mmax α β k hH)).2.2
        · exact (mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r' Mmax α β k hH')).2.2
      have hlvl_dist : levelRadius Mmax α (lvl + 1) < dist x (qSeq (t - 1)) :=
        (mem_levelEdgeFinset.mp (stageEdges_subset_levelEdgeFinset r' Mmax α β lvl hxs)).2.1
      have hgap : k - lvl ≤ 2 * γ - 1 := by
        by_cases hlk : k ≤ lvl + 1
        · omega
        · push Not at hlk
          have hMk_pos : 0 < levelRadius Mmax α k := levelRadius_pos hMpos hα k
          have hpow_eq : levelRadius Mmax α (lvl + 1) =
              (1 + α) ^ (k - (lvl + 1)) * levelRadius Mmax α k :=
            levelRadius_eq_pow_mul hα (by omega)
          have hlt1 : (1 + α) ^ (k - (lvl + 1)) * levelRadius Mmax α k <
              (2 * (1 + β) / β) * levelRadius Mmax α k := by
            rw [← hpow_eq]
            have h1 : (β / 2) * dist p q ≤ levelRadius Mmax α k := hclaim.trans hk_dist
            have h2 : dist p q ≤ (2 / β) * levelRadius Mmax α k := by
              have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / β by positivity)
              have hc : 2 / β * (β / 2 * dist p q) = dist p q := by field_simp
              linarith
            have h3 : (1 + β) * dist p q ≤ (2 * (1 + β) / β) * levelRadius Mmax α k := by
              have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + β by linarith)
              have hc : (1 + β) * (2 / β * levelRadius Mmax α k) =
                  2 * (1 + β) / β * levelRadius Mmax α k := by ring
              linarith
            linarith
          have hlt2 : (1 + α) ^ (k - (lvl + 1)) < 2 * (1 + β) / β :=
            lt_of_mul_lt_mul_right hlt1 hMk_pos.le
          have hbound : 2 * (1 + β) / β ≤ (1 + α) ^ (2 * (γ - 1)) := by
            have hsq : ((1 + ε) / β) ^ 2 ≤ ((1 + α) ^ (γ - 1)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hγ_pow 2
            rw [← pow_mul, mul_comm (γ - 1) 2] at hsq
            have hcmp : 2 * (1 + β) / β ≤ ((1 + ε) / β) ^ 2 := by
              have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
              rw [div_pow, div_le_div_iff₀ hβ hβ2]
              have h1e2 : (1 : ℝ) ≤ (1 + ε) ^ 2 := by nlinarith
              nlinarith
            exact hcmp.trans hsq
          have hpow_lt : (1 + α) ^ (k - (lvl + 1)) < (1 + α) ^ (2 * (γ - 1)) :=
            hlt2.trans_le hbound
          have hexp_lt : k - (lvl + 1) < 2 * (γ - 1) := by
            by_contra hge
            push Not at hge
            have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + α by linarith) hge
            linarith
          omega
      have hsub : (incomingLevelsBelow r Mmax wmin α β ε (qSeq (t - 1))).filter (fun j ↦ lvl ≤ j) ⊆
          ((incomingLevelsBelow r Mmax wmin α β ε (qSeq (t - 1))).filter fun j ↦ k ≤ j) ∪
            Finset.Ico lvl k := by
        intro j hj
        obtain ⟨hjS, hlj⟩ := Finset.mem_filter.mp hj
        by_cases hkj : k ≤ j
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjS, hkj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hlj, Nat.lt_of_not_ge hkj⟩)
      calc
        ((incomingLevelsBelow r Mmax wmin α β ε (qSeq (t - 1))).filter fun j ↦ lvl ≤ j).card
            ≤ (((incomingLevelsBelow r Mmax wmin α β ε (qSeq (t - 1))).filter
                fun j ↦ k ≤ j) ∪ Finset.Ico lvl k).card := Finset.card_le_card hsub
        _ ≤ ((incomingLevelsBelow r Mmax wmin α β ε (qSeq (t - 1))).filter
                fun j ↦ k ≤ j).card + (Finset.Ico lvl k).card := Finset.card_union_le _ _
        _ = (γ + 1) + (k - lvl) := by rw [hk_card, Nat.card_Ico]
        _ ≤ 4 * γ := by omega
  · push Not at hCaseA
    refine ⟨qSeq K, hCaseA K le_rfl, hwalk_of_le K le_rfl (hCaseA K le_rfl), ?_⟩
    intro _ _ _ _ _
    refine Or.inr ?_
    have hK_le : (incomingLevelsBelow r Mmax wmin α β ε (qSeq K)).card ≤ γ :=
      Nat.le_of_not_lt hK_stop
    exact (Finset.card_filter_le _ _).trans (hK_le.trans (by omega))

/-- Helper for Scenario 2 of Lemma 5: any vertex `y` satisfying `M_{i+1} ≤ r'(y)` survives
pruning at level `i`. -/
private lemma survivesPruning_of_relaxed_ge {V : Type*} [MetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax wmin α β ε : ℝ} {γ i : ℕ} {y : V}
    (hMpos : 0 < Mmax) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hγ_pos : 1 ≤ γ) (hβ_third : β < 1 / 3) (hγ_pow : (1 + ε) / β ≤ (1 + α) ^ (γ - 1))
    (hrmax_orig : r y ≤ Mmax) (hr'y : levelRadius Mmax α (i + 1) ≤ relaxedRadius ε r y) :
    survivesPruning r Mmax wmin α β ε γ i y := by
  classical
  by_cases hgt : scaleLevel Mmax wmin α (r y) < i
  · exact Or.inl hgt
  · push Not at hgt
    refine Or.inr ?_
    set ly := scaleLevel Mmax wmin α (r y)
    have hly_gap : ly - i ≤ γ := by
      by_cases hle1 : ly ≤ i + 1
      · omega
      · push Not at hle1
        have hMly_pos : 0 < levelRadius Mmax α ly := levelRadius_pos hMpos hα ly
        have hry_le : r y ≤ levelRadius Mmax α ly := le_levelRadius_scaleLevel hrmax_orig
        have hM_le : levelRadius Mmax α (i + 1) ≤ (1 + ε) * levelRadius Mmax α ly := by
          rw [relaxedRadius_apply] at hr'y
          have := mul_le_mul_of_nonneg_left hry_le (show 0 ≤ 1 + ε by linarith)
          linarith
        have hpow_eq : levelRadius Mmax α (i + 1) =
            (1 + α) ^ (ly - (i + 1)) * levelRadius Mmax α ly :=
          levelRadius_eq_pow_mul hα (by omega)
        rw [hpow_eq] at hM_le
        have hpow_le : (1 + α) ^ (ly - (i + 1)) ≤ 1 + ε :=
          le_of_mul_le_mul_right hM_le hMly_pos
        have hlt : (1 + α) ^ (ly - (i + 1)) < (1 + α) ^ (γ - 1) := by
          have h1 : 1 + ε < (1 + ε) / β := by
            rw [lt_div_iff₀ hβ]
            exact mul_lt_of_lt_one_right (by linarith) (by linarith)
          exact (hpow_le.trans_lt h1).trans_le hγ_pow
        have hexp_lt : ly - (i + 1) < γ - 1 := by
          by_contra hge
          push Not at hge
          have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + α by linarith) hge
          linarith
        omega
    have hsub : (incomingLevelsBelow r Mmax wmin α β ε y).filter (fun j ↦ i ≤ j) ⊆
        Finset.Icc i ly := by
      intro j hj
      obtain ⟨hjS, hij⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_Icc.mpr ⟨hij, (Finset.mem_filter.mp hjS).2.1⟩
    calc
      ((incomingLevelsBelow r Mmax wmin α β ε y).filter fun j ↦ i ≤ j).card
          ≤ (Finset.Icc i ly).card := Finset.card_le_card hsub
      _ = ly + 1 - i := Nat.card_Icc i ly
      _ ≤ 4 * γ := by omega

/-- **Lemma 5 (`\label{L-Stretch1}`, `main.tex:736-873`)**: every edge `(p, q)` of `H` (and in
particular every pruned edge of `H`) admits a directed walk from `p` to `q` in the pruned spanner
`Ĥ` of weight at most `(1 + ε₂) * dist p q`. -/
theorem relaxedDiskSpanner_edge_stretch {V : Type*} [MetricSpace V] [Fintype V]
    (r : V → ℝ) {Mmax wmin α β ε ε₁ ε₂ : ℝ} {γ : ℕ}
    (hw : 0 < wmin) (hM : wmin ≤ Mmax) (hα : 0 < α) (hβ : 0 < β)
    (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hγ_pos : 1 ≤ γ)
    (hβ_H : 4 * β * (1 + ε₁) ≤ ε₁)
    (hβ_eps : β ≤ ε)
    (hβ_rad : 2 * β * (1 + ε) < 1)
    (hβ_ind : 2 * β * (1 + β) * (1 + ε₁) < 1)
    (hβ_third : β < 1 / 3)
    (hβ_stretch : (1 + ε₁) * (1 + ε₂) * (4 * β * (1 + β)) + β + β / (1 - 2 * β) ≤ ε₂)
    (hγ_pow : (1 + ε) / β ≤ (1 + α) ^ (γ - 1))
    (hrmax : ∀ v : V, relaxedRadius ε r v ≤ Mmax)
    (hscale' : ∀ u v : V, (diskGraph (relaxedRadius ε r)).Adj u v → wmin ≤ dist u v) :
    ∀ p q : V, (diskSpanner r Mmax wmin α β).Adj p q →
      ∃ w : DigraphWalk (relaxedDiskSpanner r Mmax wmin α β ε γ) p q,
        w.weight ≤ (1 + ε₂) * dist p q := by
  classical
  let H := diskSpanner r Mmax wmin α β
  let Hhat := relaxedDiskSpanner r Mmax wmin α β ε γ
  let r' := relaxedRadius ε r
  have hMpos : 0 < Mmax := hw.trans_le hM
  have hscaleI : ∀ u v : V, (diskGraph r).Adj u v → wmin ≤ dist u v ∧ dist u v ≤ Mmax := by
    intro u v huv
    have huv' := diskGraph_le_relaxed hε.le huv
    exact ⟨hscale' u v huv', (diskGraph_adj.mp huv').2.trans (hrmax u)⟩
  have hrmax_orig : ∀ v : V, r v ≤ Mmax := by
    intro v
    have hv := hrmax v
    rw [relaxedRadius_apply] at hv
    by_cases hr0 : 0 ≤ r v
    · nlinarith
    · linarith
  let rank : V × V → ℕ := fun e ↦
    ((digraphEdgeFinset H).filter fun e' ↦ dist e'.1 e'.2 < dist e.1 e.2).card
  have hrank_lt : ∀ {a b c d : V}, H.Adj a b → dist a b < dist c d →
      rank (a, b) < rank (c, d) := by
    intro a b c d hab hlt
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.trans hlt⟩
    · intro hsub
      have hab_mem : (a, b) ∈ (digraphEdgeFinset H).filter
          (fun e' ↦ dist e'.1 e'.2 < dist c d) := by
        simp only [Finset.mem_filter, mem_digraphEdgeFinset]
        exact ⟨hab, hlt⟩
      have hcontra := hsub hab_mem
      simp only [Finset.mem_filter] at hcontra
      exact lt_irrefl _ hcontra.2
  suffices hmain : ∀ m : ℕ, ∀ p q : V, rank (p, q) = m → H.Adj p q →
      ∃ w : DigraphWalk Hhat p q, w.weight ≤ (1 + ε₂) * dist p q by
    intro p q hpq
    exact hmain (rank (p, q)) p q rfl hpq
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p q hrank hpq
    by_cases hsurv : Hhat.Adj p q
    · refine ⟨DigraphWalk.single hsurv, ?_⟩
      rw [DigraphWalk.weight_single]
      have hdpq : 0 ≤ dist p q := dist_nonneg
      nlinarith only [hε₂, hdpq]
    have hroute : ∀ a b : V, dist a b ≤ r a → (1 + ε₁) * dist a b < dist p q →
        ∃ w : DigraphWalk Hhat a b, w.weight ≤ (1 + ε₁) * (1 + ε₂) * dist a b := by
      intro a b hrab hlt
      by_cases hab : a = b
      · subst hab; exact ⟨.nil, by simp⟩
      · obtain ⟨wH, hwH⟩ := diskSpanner_edge_stretch r hw hM hα hβ hε₁ hβ_H hscaleI a b
          (diskGraph_adj.mpr ⟨hab, hrab⟩)
        have hlift : ∀ {u v : V} (w0 : DigraphWalk H u v), w0.weight < dist p q →
            ∃ w1 : DigraphWalk Hhat u v, w1.weight ≤ (1 + ε₂) * w0.weight := by
          intro u v w0 hw0
          induction w0 with
          | nil => exact ⟨.nil, by simp⟩
          | cons he rest ihw =>
            rename_i u' v' _
            rw [DigraphWalk.weight_cons] at hw0 ⊢
            have hrest_nn : 0 ≤ rest.weight := DigraphWalk.weight_nonneg rest
            have hdist_nn : 0 ≤ dist u' v' := dist_nonneg
            have he_lt : dist u' v' < dist p q := by linarith only [hw0, hrest_nn]
            have hrest_lt : rest.weight < dist p q := by linarith only [hw0, hdist_nn]
            obtain ⟨w_e, hwe⟩ := ih (rank (u', v')) (hrank ▸ hrank_lt he he_lt) u' v' rfl he
            obtain ⟨w_r, hwr⟩ := ihw hrest_lt
            refine ⟨w_e.append w_r, ?_⟩
            rw [DigraphWalk.weight_append]
            linarith only [hwe, hwr]
        obtain ⟨wHat, hwHat⟩ := hlift wH (hwH.trans_lt hlt)
        refine ⟨wHat, ?_⟩
        calc
          wHat.weight ≤ (1 + ε₂) * wH.weight := hwHat
          _ ≤ (1 + ε₂) * ((1 + ε₁) * dist a b) := mul_le_mul_of_nonneg_left hwH (by linarith)
          _ = (1 + ε₁) * (1 + ε₂) * dist a b := by ring
    have hpq_I : (diskGraph r).Adj p q := diskSpanner_le_diskGraph r Mmax wmin α β hpq
    have hpq_pos : 0 < dist p q := hw.trans_le (hscaleI p q hpq_I).1
    obtain ⟨qStar, hqStar_dist, ⟨w_chain, hw_chain_le⟩, hqStar_surv⟩ :=
      exists_stopping_point r hw hM hα hβ hε hγ_pos hβ_third hγ_pow hrmax_orig hpq_pos
    have hpqStar_dist : dist p qStar ≤ (1 + β) * dist p q := by
      calc
        dist p qStar ≤ dist p q + dist q qStar := dist_triangle _ _ _
        _ = dist p q + dist qStar q := by rw [dist_comm q qStar]
        _ ≤ dist p q + β * dist p q := add_le_add_right hqStar_dist _
        _ = (1 + β) * dist p q := by ring
    have hpqStar_ne : p ≠ qStar := by
      intro heq
      have h1 : dist p q ≤ β * dist p q := heq ▸ hqStar_dist
      nlinarith only [h1, hβ_third, hpq_pos]
    have hpqStar_adj : (diskGraph r').Adj p qStar := by
      rw [diskGraph_adj]
      refine ⟨hpqStar_ne, ?_⟩
      dsimp [r']
      rw [relaxedRadius_apply]
      have hrp : dist p q ≤ r p := (diskGraph_adj.mp hpq_I).2
      exact hpqStar_dist.trans
        (mul_le_mul (by linarith only [hβ_eps]) hrp hpq_pos.le (by linarith only [hε]))
    have hpqStar_lo : wmin ≤ dist p qStar := hscale' p qStar hpqStar_adj
    have hpqStar_hi : dist p qStar ≤ Mmax := (diskGraph_adj.mp hpqStar_adj).2.trans (hrmax p)
    obtain ⟨i, hi_le, hMi_lt, hMi_le⟩ := exists_level_of_mem_Icc hw hM hα hpqStar_lo hpqStar_hi
    have he_mem : (p, qStar) ∈ levelEdgeFinset r' Mmax α i :=
      mem_levelEdgeFinset.mpr ⟨hpqStar_adj, hMi_lt, hMi_le⟩
    have hr'p : levelRadius Mmax α (i + 1) ≤ r' p :=
      hMi_lt.le.trans (diskGraph_adj.mp hpqStar_adj).2
    have hpp := dist_nearestPivot_pivots_le r' hMpos hα hβ i hr'p
    have h2β_lt : 2 * β * (1 + β) < 1 := by
      have : 2 * β * (1 + β) ≤ 2 * β * (1 + β) * (1 + ε₁) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have h12_pos : 0 < (1 + ε₁) * (1 + ε₂) := by positivity
    by_cases hr'q : levelRadius Mmax α (i + 1) ≤ r' qStar
    · -- Scenario 2: `r'(qStar) ≥ M_{i+1}`.
      have hpq' := dist_nearestPivot_pivots_le r' hMpos hα hβ i hr'q
      obtain ⟨⟨x, y⟩, hxy_stage, hr'y, hpx, hpy, hxy_le⟩ :=
        stageEdges_exists_large r' Mmax α β i he_mem hr'q
      have hxy_lvl := mem_levelEdgeFinset.mp
        (stageEdges_subset_levelEdgeFinset r' Mmax α β i hxy_stage)
      have hr'x : levelRadius Mmax α (i + 1) ≤ r' x :=
        hxy_lvl.2.1.le.trans (diskGraph_adj.mp hxy_lvl.1).2
      have hpx_dist := dist_nearestPivot_pivots_le r' hMpos hα hβ i hr'x
      have hpy_dist := dist_nearestPivot_pivots_le r' hMpos hα hβ i hr'y
      have hpx_bd : dist p x ≤ 2 * β * levelRadius Mmax α (i + 1) := by
        calc
          dist p x ≤ dist p (nearestPivot (pivots r' Mmax α β i) p) +
              dist (nearestPivot (pivots r' Mmax α β i) p) x := dist_triangle _ _ _
          _ = dist p (nearestPivot (pivots r' Mmax α β i) p) +
              dist x (nearestPivot (pivots r' Mmax α β i) x) := by rw [← hpx, dist_comm x]
          _ ≤ β * levelRadius Mmax α (i + 1) + β * levelRadius Mmax α (i + 1) :=
            add_le_add hpp.2 hpx_dist.2
          _ = 2 * β * levelRadius Mmax α (i + 1) := by ring
      have hyq_bd : dist y qStar ≤ 2 * β * levelRadius Mmax α (i + 1) := by
        calc
          dist y qStar ≤ dist y (nearestPivot (pivots r' Mmax α β i) y) +
              dist (nearestPivot (pivots r' Mmax α β i) y) qStar := dist_triangle _ _ _
          _ = dist y (nearestPivot (pivots r' Mmax α β i) y) +
              dist qStar (nearestPivot (pivots r' Mmax α β i) qStar) := by
            rw [hpy, dist_comm _ qStar]
          _ ≤ β * levelRadius Mmax α (i + 1) + β * levelRadius Mmax α (i + 1) :=
            add_le_add hpy_dist.2 hpq'.2
          _ = 2 * β * levelRadius Mmax α (i + 1) := by ring
      have h2βM_lt_pq : 2 * β * levelRadius Mmax α (i + 1) < 2 * β * (1 + β) * dist p q := by
        have h1 : levelRadius Mmax α (i + 1) < (1 + β) * dist p q := hMi_lt.trans_le hpqStar_dist
        have := mul_lt_mul_of_pos_left h1 (show 0 < 2 * β by positivity)
        linarith
      have hpx_lt : dist p x < 2 * β * (1 + β) * dist p q := hpx_bd.trans_lt h2βM_lt_pq
      have hyq_lt : dist y qStar < 2 * β * (1 + β) * dist p q := hyq_bd.trans_lt h2βM_lt_pq
      have hpx_rp : dist p x ≤ r p := by
        have h1 : dist p x < dist p q :=
          hpx_lt.trans (by nlinarith only [h2β_lt, hpq_pos])
        exact h1.le.trans (diskGraph_adj.mp hpq_I).2
      have hpx_ind : (1 + ε₁) * dist p x < dist p q := by
        calc
          (1 + ε₁) * dist p x < (1 + ε₁) * (2 * β * (1 + β) * dist p q) :=
            mul_lt_mul_of_pos_left hpx_lt (by linarith only [hε₁])
          _ = (2 * β * (1 + β) * (1 + ε₁)) * dist p q := by ring
          _ < 1 * dist p q := mul_lt_mul_of_pos_right hβ_ind hpq_pos
          _ = dist p q := one_mul _
      obtain ⟨w_px, hw_px⟩ := hroute p x hpx_rp hpx_ind
      have hyq_ry : dist y qStar ≤ r y := by
        have hMi_pos : 0 < levelRadius Mmax α (i + 1) := levelRadius_pos hMpos hα (i + 1)
        have h1 : 2 * β * levelRadius Mmax α (i + 1) < levelRadius Mmax α (i + 1) / (1 + ε) := by
          rw [lt_div_iff₀ (by linarith only [hε])]
          nlinarith only [hβ_rad, hMi_pos]
        have h2 : levelRadius Mmax α (i + 1) / (1 + ε) ≤ r y := by
          rw [div_le_iff₀ (by linarith only [hε])]
          dsimp [r'] at hr'y
          rw [relaxedRadius_apply] at hr'y
          linarith only [hr'y]
        linarith only [hyq_bd, h1, h2]
      have hyq_ind : (1 + ε₁) * dist y qStar < dist p q := by
        calc
          (1 + ε₁) * dist y qStar < (1 + ε₁) * (2 * β * (1 + β) * dist p q) :=
            mul_lt_mul_of_pos_left hyq_lt (by linarith only [hε₁])
          _ = (2 * β * (1 + β) * (1 + ε₁)) * dist p q := by ring
          _ < 1 * dist p q := mul_lt_mul_of_pos_right hβ_ind hpq_pos
          _ = dist p q := one_mul _
      obtain ⟨w_yq, hw_yq⟩ := hroute y qStar hyq_ry hyq_ind
      have hxy_surv : survivesPruning r Mmax wmin α β ε γ i y :=
        survivesPruning_of_relaxed_ge r hMpos hα hβ hε hγ_pos hβ_third hγ_pow (hrmax_orig y) hr'y
      have hxy_hat : Hhat.Adj x y := ⟨i, hi_le, Or.inr hxy_stage, hxy_surv⟩
      refine ⟨((w_px.append (DigraphWalk.single hxy_hat)).append w_yq).append w_chain, ?_⟩
      rw [DigraphWalk.weight_append, DigraphWalk.weight_append, DigraphWalk.weight_append,
        DigraphWalk.weight_single]
      have hpx_wt : w_px.weight ≤ (1 + ε₁) * (1 + ε₂) * (2 * β * (1 + β) * dist p q) :=
        hw_px.trans (mul_le_mul_of_nonneg_left hpx_lt.le h12_pos.le)
      have hyq_wt : w_yq.weight ≤ (1 + ε₁) * (1 + ε₂) * (2 * β * (1 + β) * dist p q) :=
        hw_yq.trans (mul_le_mul_of_nonneg_left hyq_lt.le h12_pos.le)
      have hxy_wt : dist x y ≤ (1 + β) * dist p q := hxy_le.trans hpqStar_dist
      have hsum_le : w_px.weight + dist x y + w_yq.weight + w_chain.weight ≤
          ((1 + ε₁) * (1 + ε₂) * (4 * β * (1 + β)) + (1 + β) + β / (1 - 2 * β)) * dist p q := by
        linarith only [hpx_wt, hyq_wt, hxy_wt, hw_chain_le]
      have hcoef_le :
          (1 + ε₁) * (1 + ε₂) * (4 * β * (1 + β)) + (1 + β) + β / (1 - 2 * β) ≤ 1 + ε₂ := by
        linarith only [hβ_stretch]
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hcoef_le hpq_pos.le)
    · -- Scenario 1: `r'(qStar) < M_{i+1}`.
      push Not at hr'q
      obtain ⟨⟨x, y⟩, hxy_stage, hyeq, hpx, hxy_le⟩ :=
        stageEdges_exists_small r' Mmax α β i he_mem hr'q
      dsimp only at hyeq hpx hxy_le
      subst hyeq
      have hxy_lvl := mem_levelEdgeFinset.mp
        (stageEdges_subset_levelEdgeFinset r' Mmax α β i hxy_stage)
      have hr'x : levelRadius Mmax α (i + 1) ≤ r' x :=
        hxy_lvl.2.1.le.trans (diskGraph_adj.mp hxy_lvl.1).2
      have hpx_dist := dist_nearestPivot_pivots_le r' hMpos hα hβ i hr'x
      have hpx_bd : dist p x ≤ 2 * β * levelRadius Mmax α (i + 1) := by
        calc
          dist p x ≤ dist p (nearestPivot (pivots r' Mmax α β i) p) +
              dist (nearestPivot (pivots r' Mmax α β i) p) x := dist_triangle _ _ _
          _ = dist p (nearestPivot (pivots r' Mmax α β i) p) +
              dist x (nearestPivot (pivots r' Mmax α β i) x) := by rw [← hpx, dist_comm x]
          _ ≤ β * levelRadius Mmax α (i + 1) + β * levelRadius Mmax α (i + 1) :=
            add_le_add hpp.2 hpx_dist.2
          _ = 2 * β * levelRadius Mmax α (i + 1) := by ring
      have h2βM_lt_pq : 2 * β * levelRadius Mmax α (i + 1) < 2 * β * (1 + β) * dist p q := by
        have h1 : levelRadius Mmax α (i + 1) < (1 + β) * dist p q := hMi_lt.trans_le hpqStar_dist
        have := mul_lt_mul_of_pos_left h1 (show 0 < 2 * β by positivity)
        linarith only [this]
      have hpx_lt : dist p x < 2 * β * (1 + β) * dist p q := hpx_bd.trans_lt h2βM_lt_pq
      have hpx_rp : dist p x ≤ r p := by
        have h1 : dist p x < dist p q := hpx_lt.trans (by nlinarith only [h2β_lt, hpq_pos])
        exact h1.le.trans (diskGraph_adj.mp hpq_I).2
      have hpx_ind : (1 + ε₁) * dist p x < dist p q := by
        calc
          (1 + ε₁) * dist p x < (1 + ε₁) * (2 * β * (1 + β) * dist p q) :=
            mul_lt_mul_of_pos_left hpx_lt (by linarith only [hε₁])
          _ = (2 * β * (1 + β) * (1 + ε₁)) * dist p q := by ring
          _ < 1 * dist p q := mul_lt_mul_of_pos_right hβ_ind hpq_pos
          _ = dist p q := one_mul _
      obtain ⟨w_px, hw_px⟩ := hroute p x hpx_rp hpx_ind
      have hx_surv : survivesPruning r Mmax wmin α β ε γ i y :=
        hqStar_surv i hi_le x hxy_stage (hxy_le.trans hpqStar_dist)
      have hxq_hat : Hhat.Adj x y := ⟨i, hi_le, Or.inr hxy_stage, hx_surv⟩
      refine ⟨(w_px.append (DigraphWalk.single hxq_hat)).append w_chain, ?_⟩
      rw [DigraphWalk.weight_append, DigraphWalk.weight_append, DigraphWalk.weight_single]
      have hpx_wt : w_px.weight ≤ (1 + ε₁) * (1 + ε₂) * (2 * β * (1 + β) * dist p q) :=
        hw_px.trans (mul_le_mul_of_nonneg_left hpx_lt.le h12_pos.le)
      have hxq_wt : dist x y ≤ (1 + β) * dist p q := hxy_le.trans hpqStar_dist
      have hnn_extra : 0 ≤ (1 + ε₁) * (1 + ε₂) * (2 * β * (1 + β) * dist p q) := by positivity
      have hsum_le : w_px.weight + dist x y + w_chain.weight ≤
          ((1 + ε₁) * (1 + ε₂) * (4 * β * (1 + β)) + (1 + β) + β / (1 - 2 * β)) * dist p q := by
        linarith only [hpx_wt, hxq_wt, hw_chain_le, hnn_extra]
      have hcoef_le :
          (1 + ε₁) * (1 + ε₂) * (4 * β * (1 + β)) + (1 + β) + β / (1 - 2 * β) ≤ 1 + ε₂ := by
        linarith only [hβ_stretch]
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hcoef_le hpq_pos.le)

/-! ### Theorem 2 (`main.tex:879-886`): Sharp Repaired Existence Theorem -/

/-- **Theorem 2 (`main.tex:879-886`, sharp repaired bound)**: for any finite metric space `(V, δ)`
of doubling dimension at most `d`, any radius assignment `r : V → ℝ`, and any `0 < ε ≤ 1`, there
exists a relaxed `(1 + ε)`-spanner `Ĥ ≤ I(V, E', r_{1+ε})` of `I(V, E, r)` with at most
`176 * 609 ^ d * (n / ε ^ d) * log₂(2 / ε)` edges (`O((n / ε^d) log(1 / ε))`). -/
theorem exists_relaxed_spanner {V : Type*} [MetricSpace V] [Fintype V] {d : ℝ}
    (hd : HasDoublingDimLE V d) (r : V → ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ Hhat : Digraph V,
      IsRelaxedSpanner r ε (1 + ε) Hhat ∧
      (digraphEdgeCount Hhat : ℝ) ≤
        176 * (609 : ℝ) ^ d * ((Fintype.card V : ℝ) / ε ^ d) * Real.logb 2 (2 / ε) := by
  classical
  by_cases hIempty : (digraphEdgeFinset (diskGraph r)).Nonempty
  · have hVne : Nonempty V := ⟨hIempty.choose.1⟩
    have hd0 : 0 ≤ d := hd.nonneg
    let E' := digraphEdgeFinset (diskGraph (relaxedRadius ε r))
    have hE'ne : E'.Nonempty := by
      obtain ⟨e, he⟩ := hIempty
      exact ⟨e, mem_digraphEdgeFinset.mpr (diskGraph_le_relaxed hε₀.le
        (mem_digraphEdgeFinset.mp he))⟩
    obtain ⟨emin, hemin_mem, hemin_le⟩ := E'.exists_min_image (fun e ↦ dist e.1 e.2) hE'ne
    let wmin : ℝ := dist emin.1 emin.2
    have hwmin_pos : 0 < wmin :=
      dist_pos.mpr (diskGraph_adj.mp (mem_digraphEdgeFinset.mp hemin_mem)).1
    have hscale' : ∀ u v : V, (diskGraph (relaxedRadius ε r)).Adj u v → wmin ≤ dist u v :=
      fun u v huv ↦ hemin_le (u, v) (mem_digraphEdgeFinset.mpr huv)
    obtain ⟨vmax, _, hvmax_ge⟩ :=
      (Finset.univ : Finset V).exists_max_image (relaxedRadius ε r)
        ⟨hVne.some, Finset.mem_univ _⟩
    let Mmax : ℝ := max wmin (relaxedRadius ε r vmax)
    have hM_ge : wmin ≤ Mmax := le_max_left _ _
    have hMpos : 0 < Mmax := hwmin_pos.trans_le hM_ge
    have hrmax : ∀ v : V, relaxedRadius ε r v ≤ Mmax :=
      fun v ↦ (hvmax_ge v (Finset.mem_univ v)).trans (le_max_right _ _)
    let α : ℝ := 1
    let ε₁ : ℝ := ε / 3
    let ε₂ : ℝ := ε / 3
    let β : ℝ := ε / 75
    let γ : ℕ := Nat.ceil (Real.logb 2 (2 / β)) + 1
    have hα : 0 < α := by norm_num
    have hβ : 0 < β := by positivity
    have hε₁_pos : 0 < ε₁ := by positivity
    have hε₂_pos : 0 < ε₂ := by positivity
    have hγ_pos : 1 ≤ γ := by omega
    have hγ_pow : (1 + ε) / β ≤ (1 + α) ^ (γ - 1) := by
      have hceil : Real.logb 2 (2 / β) ≤ ((γ - 1 : ℕ) : ℝ) := by
        have hsub : γ - 1 = Nat.ceil (Real.logb 2 (2 / β)) := by omega
        rw [hsub]
        exact Nat.le_ceil _
      have h2_le : 2 / β ≤ (2 : ℝ) ^ (γ - 1) := by
        have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          Real.rpow_natCast] at hrpow
        exact hrpow
      have h1e_le2 : (1 + ε) / β ≤ 2 / β := div_le_div_of_nonneg_right (by linarith) hβ.le
      have h1a : (1 + α : ℝ) = 2 := by dsimp [α]; norm_num
      rw [h1a]
      exact h1e_le2.trans h2_le
    have hβ_H : 4 * β * (1 + ε₁) ≤ ε₁ := by dsimp [β, ε₁]; nlinarith
    have hβ_eps : β ≤ ε := by dsimp [β]; linarith
    have hβ_rad : 2 * β * (1 + ε) < 1 := by dsimp [β]; nlinarith
    have hβ_ind : 2 * β * (1 + β) * (1 + ε₁) < 1 := by
      have h1 : 1 + β ≤ 2 := by dsimp [β]; linarith
      have h2 : 1 + ε₁ ≤ 2 := by dsimp [ε₁]; linarith
      have h3 : 2 * β ≤ 2 / 75 := by dsimp [β]; linarith
      have h4 : 2 * β * (1 + β) ≤ 4 / 75 := by nlinarith
      nlinarith
    have hβ_third : β < 1 / 3 := by dsimp [β]; linarith
    have hβ_stretch : (1 + ε₁) * (1 + ε₂) * (4 * β * (1 + β)) + β + β / (1 - 2 * β) ≤ ε₂ := by
      have h12 : 0 < 1 - 2 * β := by dsimp [β]; linarith
      have hdiv : β / (1 - 2 * β) ≤ 2 * β := by
        rw [div_le_iff₀ h12]; dsimp [β]; nlinarith
      have hprod12 : (1 + ε₁) * (1 + ε₂) ≤ 2 := by dsimp [ε₁, ε₂]; nlinarith
      have h4b : 4 * β * (1 + β) ≤ 5 * β := by dsimp [β]; nlinarith
      have hterm : (1 + ε₁) * (1 + ε₂) * (4 * β * (1 + β)) ≤ 10 * β := by
        have : 0 ≤ 4 * β * (1 + β) := by positivity
        nlinarith
      dsimp [β, ε₂] at hdiv hterm ⊢
      linarith
    let Hhat := relaxedDiskSpanner r Mmax wmin α β ε γ
    refine ⟨Hhat, ?_, ?_⟩
    · refine isRelaxedSpanner_of_forall_adj (by linarith)
        (relaxedDiskSpanner_le_relaxed r hε₀.le γ) ?_
      intro u v huv
      have hscaleI : ∀ a b : V, (diskGraph r).Adj a b → wmin ≤ dist a b ∧ dist a b ≤ Mmax :=
        fun a b hab ↦
          let hab' := diskGraph_le_relaxed hε₀.le hab
          ⟨hscale' a b hab', (diskGraph_adj.mp hab').2.trans (hrmax a)⟩
      obtain ⟨wH, hwH⟩ := diskSpanner_edge_stretch r hwmin_pos hM_ge hα hβ hε₁_pos hβ_H hscaleI
        u v huv
      have hlift := exists_walk_weight_le_of_forall_adj
        (relaxedDiskSpanner_edge_stretch r hwmin_pos hM_ge hα hβ hε₀ hε₁_pos hε₂_pos hγ_pos
          hβ_H hβ_eps hβ_rad hβ_ind hβ_third hβ_stretch hγ_pow hrmax hscale') wH
      obtain ⟨wHat, hwHat⟩ := hlift
      refine ⟨wHat, ?_⟩
      have hprod : (1 + ε₂) * (1 + ε₁) ≤ 1 + ε := by dsimp [ε₁, ε₂]; nlinarith
      calc
        wHat.weight ≤ (1 + ε₂) * wH.weight := hwHat
        _ ≤ (1 + ε₂) * ((1 + ε₁) * dist u v) := mul_le_mul_of_nonneg_left hwH (by linarith)
        _ = ((1 + ε₂) * (1 + ε₁)) * dist u v := by ring
        _ ≤ (1 + ε) * dist u v := mul_le_mul_of_nonneg_right hprod dist_nonneg
    · have hγ_sep : 1 + α + 2 * β ≤ β * (1 + α) ^ (2 * γ) := by
        have h1 : (1 + α) ^ (2 * γ) = ((1 + α) ^ (γ - 1)) ^ 2 * (1 + α) ^ 2 := by
          rw [← pow_mul, ← pow_add]
          congr 1; omega
        rw [h1]
        have hsq : ((1 + ε) / β) ^ 2 ≤ ((1 + α) ^ (γ - 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hγ_pow 2
        have hstep1 : (1 + ε) ^ 2 / β * (1 + α) ^ 2 ≤
            β * (((1 + α) ^ (γ - 1)) ^ 2 * (1 + α) ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left hsq hβ.le
          have hmul2 := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ (1 + α) ^ 2 by positivity)
          have hsimp : β * ((1 + ε) / β) ^ 2 * (1 + α) ^ 2 = (1 + ε) ^ 2 / β * (1 + α) ^ 2 := by
            field_simp
          linarith
        have hstep2 : 1 + α + 2 * β ≤ (1 + ε) ^ 2 / β * (1 + α) ^ 2 := by
          have h1a : (1 + α : ℝ) = 2 := by dsimp [α]; norm_num
          rw [h1a]
          have hA : 1 + 1 + 2 * β ≤ 4 / β := by
            rw [le_div_iff₀ hβ]; dsimp [β]; nlinarith
          have hB : 4 / β ≤ (1 + ε) ^ 2 / β * 2 ^ 2 := by
            have h4 : (4 : ℝ) ≤ (1 + ε) ^ 2 * 2 ^ 2 := by nlinarith
            have hd := div_le_div_of_nonneg_right h4 hβ.le
            have hrew : (1 + ε) ^ 2 * 2 ^ 2 / β = (1 + ε) ^ 2 / β * 2 ^ 2 := by ring
            linarith
          linarith
        exact hstep2.trans hstep1
      have hlem4 := relaxedDiskSpanner_edgeCount_le hd r (wmin := wmin) hMpos hα hβ hε₀.le
        (by linarith) hγ_sep
      have hbase_le : 4 * (1 + α) / β + 9 ≤ 609 / ε := by
        dsimp [α, β]
        have h1 : 4 * (1 + (1 : ℝ)) / (ε / 75) + 9 = (600 + 9 * ε) / ε := by field_simp; ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) hε₀.le
      have hpow_le : (4 * (1 + α) / β + 9) ^ d ≤ (609 : ℝ) ^ d / ε ^ d := by
        rw [← Real.div_rpow (by norm_num) hε₀.le]
        exact Real.rpow_le_rpow (by positivity) hbase_le hd0
      have hlog_ge1 : 1 ≤ Real.logb 2 (2 / ε) := by
        have h2e : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε₀]; linarith
        calc
          (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 (2 / ε) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2e
      have hγ_le : ((γ + 1 : ℕ) : ℝ) ≤ 11 * Real.logb 2 (2 / ε) := by
        have h2β_eq : 2 / β = 75 * (2 / ε) := by dsimp [β]; field_simp
        have hlog_split : Real.logb 2 (2 / β) = Real.logb 2 75 + Real.logb 2 (2 / ε) := by
          rw [h2β_eq, Real.logb_mul (by norm_num) (by positivity)]
        have hlog75 : Real.logb 2 75 ≤ 7 := by
          have h1 : (75 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
          calc
            Real.logb 2 75 ≤ Real.logb 2 ((2 : ℝ) ^ (7 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) h1
            _ = 7 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
        have hceil_lt : (Nat.ceil (Real.logb 2 (2 / β)) : ℝ) < Real.logb 2 (2 / β) + 1 :=
          Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by
            rw [le_div_iff₀ hβ]; dsimp [β]; linarith))
        have hγ_cast : ((γ + 1 : ℕ) : ℝ) = (Nat.ceil (Real.logb 2 (2 / β)) : ℝ) + 2 := by
          dsimp [γ]; push_cast; ring
        linarith
      calc
        (digraphEdgeCount Hhat : ℝ)
            ≤ 16 * (Fintype.card V : ℝ) * ((γ + 1 : ℕ) : ℝ) * (4 * (1 + α) / β + 9) ^ d := hlem4
        _ ≤ 16 * (Fintype.card V : ℝ) * (11 * Real.logb 2 (2 / ε)) * ((609 : ℝ) ^ d / ε ^ d) := by
          have h1 : 16 * (Fintype.card V : ℝ) * ((γ + 1 : ℕ) : ℝ) ≤
              16 * (Fintype.card V : ℝ) * (11 * Real.logb 2 (2 / ε)) :=
            mul_le_mul_of_nonneg_left hγ_le (by positivity)
          exact mul_le_mul h1 hpow_le (by positivity) (by positivity)
        _ = 176 * (609 : ℝ) ^ d * ((Fintype.card V : ℝ) / ε ^ d) * Real.logb 2 (2 / ε) := by
          ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hIempty
    refine ⟨⊥, ?_, ?_⟩
    · refine isRelaxedSpanner_of_forall_adj (by linarith) bot_le ?_
      intro u v huv
      have hmem : (u, v) ∈ digraphEdgeFinset (diskGraph r) := mem_digraphEdgeFinset.mpr huv
      rw [hIempty] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · rw [digraphEdgeCount_bot, Nat.cast_zero]
      have hlog_nn : 0 ≤ Real.logb 2 (2 / ε) :=
        Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε₀]; linarith)
      have h609 : 0 ≤ (609 : ℝ) ^ d := Real.rpow_nonneg (by norm_num) d
      have hεd : 0 ≤ ε ^ d := Real.rpow_nonneg hε₀.le d
      positivity

/-- Corollary of Theorem 2 for fixed `d` and `ε ∈ (0, 1]`: the relaxed `(1 + ε)`-spanner size is
linear in `n` (`O_{d, ε}(n)`), completely independent of the maximal radius `M`. -/
theorem exists_relaxed_spanner_linear_in_n (d : ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type*) [MetricSpace V] [Fintype V] (r : V → ℝ),
        HasDoublingDimLE V d →
        ∃ Hhat : Digraph V,
          IsRelaxedSpanner r ε (1 + ε) Hhat ∧
          (digraphEdgeCount Hhat : ℝ) ≤ C * (Fintype.card V : ℝ) := by
  refine ⟨176 * (609 : ℝ) ^ d / ε ^ d * Real.logb 2 (2 / ε), ?_, ?_⟩
  · have hlog_nn : 0 ≤ Real.logb 2 (2 / ε) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε₀]; linarith)
    have h609 : 0 ≤ (609 : ℝ) ^ d := Real.rpow_nonneg (by norm_num) d
    have hεd : 0 ≤ ε ^ d := Real.rpow_nonneg hε₀.le d
    positivity
  · intro V _ _ r hd
    obtain ⟨Hhat, hspan, hcard⟩ := exists_relaxed_spanner hd r hε₀ hε₁
    refine ⟨Hhat, hspan, ?_⟩
    calc
      (digraphEdgeCount Hhat : ℝ)
          ≤ 176 * (609 : ℝ) ^ d * ((Fintype.card V : ℝ) / ε ^ d) * Real.logb 2 (2 / ε) := hcard
      _ = 176 * (609 : ℝ) ^ d / ε ^ d * Real.logb 2 (2 / ε) * (Fintype.card V : ℝ) := by ring

end Papers.arxiv_0912_2815
