module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Chiniforooshan, Vašek Chvátal, "A de
   Bruijn - Erdős theorem and metric spaces", arXiv:0906.0123 (v1),
   https://arxiv.org/abs/0906.0123. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0906_0123.Range
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Theorem 4.1 and Corollary 4.2: metric spaces induced by graphs

Section 4 of Chiniforooshan–Chvátal (`main.tex:308–396`).

A finite connected graph `G` induces the metric `d(u, v) = G.dist u v` (the length of a shortest
path). We work with this metric as the real-valued function `fun u v ↦ (G.dist u v : ℝ)`.

## Main declarations

- `lines_ge_of_geodesic`: the core of the proof of Theorem 4.1, for any metric with values in `ℕ`
  that contains a geodesic `v₀, …, v_t` (`d(v_i, v_j) = j - i`).
- `theorem_4_1`: **Theorem 4.1** (`diam`). If no line of the metric space induced by a connected
  graph of diameter `t` equals the whole vertex set, there are at least `√(t / 2)` lines.
- `corollary_4_2`: **Corollary 4.2** (`graphs`), for graphs on `n ≥ 2` vertices: at least
  `2^{-8/7} n^{2/7}` lines (the statement is false for `n = 1`, see `corollary_4_2_fails_n_one`).
-/

public section

open Finset

namespace Papers.arxiv_0906_0123

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- The numerical core of Theorem 4.1: if `t ≤ s N` and `s ≤ 2 N`, then `N ≥ √(t / 2)`. -/
theorem real_bound_4_1 {N t s : ℝ} (hN : 0 ≤ N) (ht : 0 ≤ t) (h1 : t ≤ s * N)
    (h2 : s ≤ 2 * N) : √(t / 2) ≤ N := by
  set r := √(t / 2) with hr_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = t / 2 := Real.sq_sqrt (by linarith)
  by_contra hc
  push Not at hc
  rcases le_or_gt s (2 * r) with h | h
  · have hrN : r * N < r * r := mul_lt_mul_of_pos_left hc (hN.trans_lt hc)
    nlinarith
  · linarith

theorem lines_ge_of_geodesic {d : X → X → ℕ} (hd : IsMetric fun a b ↦ (d a b : ℝ)) {t : ℕ}
    (v : ℕ → X) (hv : ∀ i j, i ≤ j → j ≤ t → d (v i) (v j) = j - i)
    (hno : ∀ L ∈ lines (metricE fun a b ↦ (d a b : ℝ)), L ≠ univ) :
    √((t : ℝ) / 2) ≤ numLines (metricE fun a b ↦ (d a b : ℝ)) := by
  set D : X → X → ℝ := fun a b ↦ (d a b : ℝ) with hD_def
  have hsym : ∀ a b, d a b = d b a := fun a b ↦ by
    have h := hd.symm a b
    simp only [hD_def, Nat.cast_inj] at h
    exact h
  have htri : ∀ a b c, d a c ≤ d a b + d b c := fun a b c ↦ by
    have h := hd.triangle a b c
    simp only [hD_def] at h
    exact_mod_cast h
  have hzero : ∀ a b, d a b = 0 ↔ a = b := fun a b ↦ by
    have h := hd.eq_zero_iff a b
    simp only [hD_def, Nat.cast_eq_zero] at h
    exact h
  have hbtw : ∀ a b c, Btw D a b c ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ d a b + d b c = d a c := by
    intro a b c
    rw [btw_iff, hD_def]
    simp only
    norm_cast
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hvne : ∀ i j, i < j → j ≤ t → v i ≠ v j := by
    intro i j hij hjt h
    have := hv i j hij.le hjt
    rw [h, (hzero _ _).mpr rfl] at this
    omega
  set g : ℕ → Finset X := fun r ↦ mline D (v r) (v (r + 1)) with hg_def
  set A := (range t).image g
  have hA_sub : A ⊆ lines (metricE D) := by
    intro L hL
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hL
    exact mline_mem_lines (hvne r (r + 1) (by omega) (by simp at hr; omega))
  obtain ⟨L₀, hL₀A, hL₀max⟩ := A.exists_max_image (fun L ↦ #((range t).filter (g · = L)))
    ((nonempty_range_iff.mpr ht.ne').image g)
  set S := (range t).filter (g · = L₀) with hS_def
  have ht_le : #(range t) ≤ #S * #A := card_le_mul_card_image _ _ fun L hL ↦ hL₀max L hL
  have hS1 : 1 ≤ #S := by
    obtain ⟨r, hr, hgr⟩ := mem_image.mp hL₀A
    exact card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, hgr⟩⟩
  have hSlt : ∀ r ∈ S, r < t := fun r hr ↦ mem_range.mp (mem_filter.mp hr).1
  obtain ⟨u, hu⟩ : ∃ u, u ∉ L₀ := by
    by_contra h
    push Not at h
    exact hno L₀ (hA_sub hL₀A) (eq_univ_of_forall h)
  have hvL : ∀ r ∈ S, v r ∈ L₀ ∧ v (r + 1) ∈ L₀ := by
    intro r hr
    have hgr : g r = L₀ := (mem_filter.mp hr).2
    exact ⟨hgr ▸ left_mem_mline D _ _, hgr ▸ right_mem_mline D _ _⟩
  have huv : ∀ r ∈ S, u ≠ v r := fun r hr h ↦ hu (h ▸ (hvL r hr).1)
  have huv' : ∀ r ∈ S, u ≠ v (r + 1) := fun r hr h ↦ hu (h ▸ (hvL r hr).2)
  -- `d(u, v_r) = d(u, v_{r+1})` for `r ∈ S`
  have hstep : ∀ r ∈ S, d u (v r) = d u (v (r + 1)) := by
    intro r hr
    have hrt := hSlt r hr
    have hnot : u ∉ g r := by rw [(mem_filter.mp hr).2]; exact hu
    change u ∉ mline D (v r) (v (r + 1)) at hnot
    have hne := hvne r (r + 1) (by omega) (by omega)
    have hd1 : d (v r) (v (r + 1)) = 1 := by rw [hv r (r + 1) (by omega) (by omega)]; omega
    have t1 := htri u (v r) (v (r + 1))
    have t2 := htri u (v (r + 1)) (v r)
    rw [hsym (v (r + 1)) (v r)] at t2
    rw [hd1] at t1 t2
    by_contra hneq
    apply hnot
    rw [mem_mline]
    rcases Nat.lt_or_gt_of_ne hneq with hlt | hlt
    · exact Or.inl ((hbtw _ _ _).mpr ⟨huv r hr, hne, huv' r hr, by rw [hd1]; omega⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr ((hbtw _ _ _).mpr
        ⟨hne, (huv' r hr).symm, (huv r hr).symm, ?_⟩))))
      rw [hd1, hsym (v (r + 1)) u, hsym (v r) u]
      omega
  -- equal lines through `u` force `d(u, v_i) + d(u, v_j) = j - i`
  have hgap : ∀ i ∈ S, ∀ j ∈ S, i < j → mline D u (v i) = mline D u (v j) →
      d u (v i) + d u (v j) = j - i := by
    intro i hi j hj hij hL
    have hjt := hSlt j hj
    have hm : v j ∈ mline D u (v i) := hL ▸ right_mem_mline D u (v j)
    have dij := hv i j hij.le hjt.le
    have dij1 := hv (i + 1) j (by omega) hjt.le
    have hs := hstep i hi
    have t1 := htri u (v (i + 1)) (v j)
    have t2 := htri u (v j) (v (i + 1))
    rw [hsym (v j) (v (i + 1))] at t2
    rcases mem_mline.mp hm with h | h | h | h | h
    · obtain ⟨-, -, -, h⟩ := (hbtw _ _ _).mp h
      rw [hsym (v j) u, hsym (v j) (v i)] at h
      omega
    · exact absurd h.symm (huv j hj)
    · obtain ⟨-, -, -, h⟩ := (hbtw _ _ _).mp h
      rw [hsym (v j) (v i)] at h
      omega
    · exact absurd h (hvne i j hij hjt.le).symm
    · obtain ⟨-, -, -, h⟩ := (hbtw _ _ _).mp h
      omega
  set h : ℕ → Finset X := fun r ↦ mline D u (v r) with hh_def
  have hthree : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → h i = h j → h j = h k → False := by
    intro i hi j hj k hk hij hjk e1 e2
    have g1 := hgap i hi j hj hij e1
    have g2 := hgap j hj k hk hjk e2
    have hkt := hSlt k hk
    have hs := hstep k hk
    have dik := hv i (k + 1) (by omega) (by omega)
    have tr := htri (v i) u (v (k + 1))
    rw [hsym (v i) u] at tr
    omega
  have hB_sub : S.image h ⊆ lines (metricE D) := by
    intro L hL
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hL
    exact mline_mem_lines (huv r hr)
  have hS_le : #S ≤ 2 * #(S.image h) := by
    refine card_le_mul_card_image _ _ fun L _ ↦ ?_
    by_contra hc
    push Not at hc
    obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.mp hc
    obtain ⟨ha1, rfl⟩ := mem_filter.mp ha
    obtain ⟨hb1, hbe⟩ := mem_filter.mp hb
    obtain ⟨hc1, hce⟩ := mem_filter.mp hc'
    have eab : h a = h b := hbe.symm
    have ebc : h b = h c := hbe.trans hce.symm
    have eac : h a = h c := eab.trans ebc
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
    · exact hthree a ha1 b hb1 c hc1 h1 h3 eab ebc
    · exact hthree a ha1 c hc1 b hb1 h2 h3 eac ebc.symm
    · omega
    · exact hthree c hc1 a ha1 b hb1 h2 h1 eac.symm eab
    · exact hthree b hb1 a ha1 c hc1 h1 h2 eab.symm eac
    · omega
    · exact hthree b hb1 c hc1 a ha1 h3 h2 ebc eac.symm
    · exact hthree c hc1 b hb1 a ha1 h3 h1 ebc.symm eab.symm
  have hN : (0 : ℝ) ≤ numLines (metricE D) := Nat.cast_nonneg _
  have hA_le : #A ≤ numLines (metricE D) := by rw [numLines_def]; exact card_le_card hA_sub
  have hB_le : #(S.image h) ≤ numLines (metricE D) := by
    rw [numLines_def]; exact card_le_card hB_sub
  refine real_bound_4_1 (s := (#S : ℝ)) hN (Nat.cast_nonneg _) ?_ ?_
  · have : t ≤ #S * numLines (metricE D) := by
      rw [card_range] at ht_le
      exact ht_le.trans (Nat.mul_le_mul_left _ hA_le)
    exact_mod_cast this
  · have : #S ≤ 2 * numLines (metricE D) := hS_le.trans (Nat.mul_le_mul_left _ hB_le)
    exact_mod_cast this

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
/-- The metric induced by a connected graph. -/
theorem isMetric_graphDist (hG : G.Connected) : IsMetric fun a b ↦ (G.dist a b : ℝ) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ by rw [SimpleGraph.dist_comm], fun a b c ↦ ?_⟩
  · rw [Nat.cast_eq_zero]
    exact (hG.preconnected a b).dist_eq_zero_iff
  · exact_mod_cast hG.dist_triangle

omit [Fintype V] [DecidableEq V] in
/-- A connected graph of diameter `t` contains a geodesic `v₀, …, v_t`. -/
theorem exists_geodesic (hG : G.Connected) :
    ∃ w : ℕ → V, ∀ i j, i ≤ j → j ≤ G.diam → G.dist (w i) (w j) = j - i := by
  have := hG.nonempty
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := (hG.preconnected a b).exists_walk_length_eq_dist
  refine ⟨fun i ↦ p.getVert i, fun i j hij hjt ↦ ?_⟩
  change G.dist (p.getVert i) (p.getVert j) = j - i
  have hlen : p.length = G.diam := hp.trans hab
  have hup : ∀ i j, i ≤ j → j ≤ p.length → G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => rw [SimpleGraph.dist_self]; omega
    | succ j hij ih =>
      have hadj := p.adj_getVert_succ (i := j) (by omega)
      have h1 : G.dist (p.getVert j) (p.getVert (j + 1)) ≤ 1 :=
        (SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).trans (by simp)
      have := hG.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := p.getVert (j + 1))
      have := ih (by omega)
      omega
  have hjl : j ≤ p.length := by omega
  have h0 := hup 0 i (Nat.zero_le _) (by omega)
  have h1 := hup i j hij hjl
  have h2 := hup j p.length hjl le_rfl
  rw [SimpleGraph.Walk.getVert_zero] at h0
  rw [SimpleGraph.Walk.getVert_length] at h2
  have t1 := hG.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j)
  have t2 := hG.dist_triangle (u := a) (v := p.getVert j) (w := b)
  omega

/-- **Theorem 4.1** (`diam`). If, in the metric space induced by a connected graph of diameter
`t`, no line equals the whole vertex set, then there are at least `√(t / 2)` distinct lines. -/
theorem theorem_4_1 (hG : G.Connected)
    (hno : ∀ L ∈ lines (metricE fun a b ↦ (G.dist a b : ℝ)), L ≠ univ) :
    √((G.diam : ℝ) / 2) ≤ numLines (metricE fun a b ↦ (G.dist a b : ℝ)) := by
  obtain ⟨w, hw⟩ := exists_geodesic hG
  exact lines_ge_of_geodesic (isMetric_graphDist hG) w hw hno

omit [Fintype V] [DecidableEq V] in
theorem dist_le_diam_of_connected [Finite V] (hG : G.Connected) (x y : V) :
    G.dist x y ≤ G.diam := by
  have := hG.nonempty
  exact SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)

/-- **Corollary 4.2** (`graphs`), with the hypothesis `n ≥ 2` added (see
`corollary_4_2_fails_n_one`). If, in the metric space induced by a connected graph on `n ≥ 2`
vertices, no line consists of all `n` vertices, then there are at least `2^{-8/7} n^{2/7}`
distinct lines. -/
theorem corollary_4_2 (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hno : ∀ L ∈ lines (metricE fun a b ↦ (G.dist a b : ℝ)), L ≠ univ) :
    (2 : ℝ) ^ (-(8 : ℝ) / 7) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 7) ≤
      numLines (metricE fun a b ↦ (G.dist a b : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  set t := G.diam
  have hn0 : 0 < n := by rw [hn_def]; exact_mod_cast (show 0 < Fintype.card V by omega)
  have hδ : ∀ x y : V, x ≠ y → (1 : ℝ) ≤ G.dist x y := by
    intro x y hxy
    have := (hG.preconnected x y).pos_dist_of_ne hxy
    exact_mod_cast this
  have hD : ∀ x y : V, (G.dist x y : ℝ) ≤ t := fun x y ↦ by
    exact_mod_cast dist_le_diam_of_connected hG x y
  have ht1 : (1 : ℝ) ≤ t := by
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    exact (hδ x y hxy).trans (hD x y)
  have h31 := theorem_3_1 (isMetric_graphDist hG) hn one_pos hδ hD
  rw [div_one] at h31
  have h41 := theorem_4_1 hG hno
  set a : ℝ := n ^ ((1 : ℝ) / 7) with ha_def
  set b : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 7) with hb_def
  have ha : 0 < a := Real.rpow_pos_of_pos hn0 _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have ha7 : a ^ 7 = n := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hb7 : b ^ 7 = 2 := by
    rw [hb_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have htarget : (2 : ℝ) ^ (-(8 : ℝ) / 7) * n ^ ((2 : ℝ) / 7) = a ^ 2 / b ^ 8 := by
    have e1 : (2 : ℝ) ^ (-(8 : ℝ) / 7) = (b ^ 8)⁻¹ := by
      rw [hb_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg
        (by norm_num)]
      norm_num
    have e2 : n ^ ((2 : ℝ) / 7) = a ^ 2 := by
      rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [e1, e2, div_eq_mul_inv, mul_comm]
  rw [htarget]
  have hb14 : b ^ 14 = 4 := by rw [show 14 = 7 * 2 by rfl, pow_mul, hb7]; norm_num
  rcases le_or_gt ((t : ℝ) * b ^ 9) (a ^ 4) with hcase | hcase
  · -- small diameter: Theorem 3.1
    set c : ℝ := a * b ^ 3
    have hc : 0 < c := by positivity
    have hnt : c ^ 3 ≤ n / t := by
      rw [le_div_iff₀ (by linarith), ← ha7]
      have : c ^ 3 * t = a ^ 3 * (t * b ^ 9) := by ring
      rw [this]
      have : a ^ 7 = a ^ 3 * a ^ 4 := by ring
      rw [this]
      gcongr
    have hpow : (c ^ 3) ^ ((2 : ℝ) / 3) = c ^ 2 := by
      rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le]
      norm_num
    have hmono : c ^ 2 ≤ (n / t) ^ ((2 : ℝ) / 3) := by
      rw [← hpow]
      exact Real.rpow_le_rpow (by positivity) hnt (by norm_num)
    have : a ^ 2 / b ^ 8 = 0.25 * c ^ 2 := by
      rw [div_eq_iff (by positivity)]
      have : (0.25 : ℝ) * c ^ 2 * b ^ 8 = 0.25 * a ^ 2 * b ^ 14 := by ring
      rw [this, hb14]; ring
    rw [this]
    linarith
  · -- large diameter: Theorem 4.1
    refine le_trans ?_ h41
    have hsq : a ^ 2 / b ^ 8 = √((a ^ 2 / b ^ 8) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [hsq]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (t : ℝ) * b ^ (8 * 2) = (t * b ^ 9) * b ^ 7 := by ring
    rw [this, hb7, show a ^ (2 * 2) = a ^ 4 by ring]
    linarith

/-- Corollary 4.2 fails for `n = 1`: the one-vertex graph is connected, it has no lines at all
(so vacuously no line consists of all vertices), but `2^{-8/7} · 1^{2/7} > 0`. -/
theorem corollary_4_2_fails_n_one :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (∀ L ∈ lines (metricE fun a b ↦ ((⊥ : SimpleGraph (Fin 1)).dist a b : ℝ)), L ≠ univ) ∧
      (numLines (metricE fun a b ↦ ((⊥ : SimpleGraph (Fin 1)).dist a b : ℝ)) : ℝ) <
        (2 : ℝ) ^ (-(8 : ℝ) / 7) * (Fintype.card (Fin 1) : ℝ) ^ ((2 : ℝ) / 7) := by
  have hlines : lines (metricE fun a b ↦ ((⊥ : SimpleGraph (Fin 1)).dist a b : ℝ)) = ∅ := by
    refine eq_empty_of_forall_notMem fun L hL ↦ ?_
    obtain ⟨u, v, huv, -⟩ := mem_lines.mp hL
    exact huv (Subsingleton.elim u v)
  refine ⟨⟨fun u v ↦ Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u⟩, ?_, ?_⟩
  · rw [hlines]; simp
  · rw [numLines_def, hlines]
    simp only [card_empty, Nat.cast_zero, Fintype.card_fin, Nat.cast_one, Real.one_rpow,
      mul_one]
    positivity

end Papers.arxiv_0906_0123
