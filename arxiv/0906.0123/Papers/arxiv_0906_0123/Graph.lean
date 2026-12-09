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

public import Papers.arxiv_0906_0123.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_0906_0123.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Theorem 2 and Corollary 1: metric spaces induced by graphs

Section 4 of Chiniforooshan–Chvátal (`main.tex:238–301`).

A finite connected graph `G` induces the metric `d(u, v) = G.dist u v` (the length of a shortest
path). We work with this metric as the real-valued function `fun u v ↦ (G.dist u v : ℝ)`.

## Main declarations

- `lines_ge_of_geodesic`: the core of the proof of Theorem 2, for any metric with values in `ℕ`
  that contains a geodesic `v₀, …, v_t` (`d(v_i, v_j) = j - i`).
- `theorem_2`: **Theorem 2** (`diam`). If no line of the metric space induced by a connected
  graph of diameter `t` equals the whole vertex set, there are at least `√(t / 2)` lines.
- `corollary_1`: **Corollary 1** (`graphs`), for graphs on `n ≥ 2` vertices: at least
  `2^{-8/7} n^{2/7}` lines (the statement is false for `n = 1`, see `corollary_1_fails_n_one`).
-/

public section

open Finset

namespace Papers.arxiv_0906_0123

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- The numerical core of Theorem 2: if `t ≤ s N` and `s ≤ 2 N`, then `N ≥ √(t / 2)`. -/
theorem real_bound_theorem_2 {N t s : ℝ} (hN : 0 ≤ N) (ht : 0 ≤ t) (h1 : t ≤ s * N)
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

/-- In an `ℕ`-valued metric space, if `d(a, b) = 1` and `u ∉ ab`, then `d(u, a) = d(u, b)`. -/
private theorem dist_eq_of_dist_one_not_mem_mline {d : X → X → ℕ}
    (hd : IsMetric fun a b ↦ (d a b : ℝ)) {u a b : X} (hab : d a b = 1)
    (hnot : u ∉ mline (fun x y ↦ (d x y : ℝ)) a b) : d u a = d u b := by
  have hsym : ∀ x y, d x y = d y x := fun x y ↦ Nat.cast_injective (hd.symm x y)
  have htri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ by
    exact_mod_cast hd.triangle x y z
  have hne : a ≠ b := fun h ↦ by
    have : d b b = 0 := Nat.cast_eq_zero.mp ((hd.eq_zero_iff b b).mpr rfl)
    rw [h] at hab
    omega
  have hua : u ≠ a := fun h ↦ hnot (by rw [h]; exact left_mem_mline _ a b)
  have hub : u ≠ b := fun h ↦ hnot (by rw [h]; exact right_mem_mline _ a b)
  have t1 := htri u a b
  have t2 := htri u b a
  rw [hsym b a] at t2
  rw [hab] at t1 t2
  by_contra hneq
  apply hnot
  rw [mem_mline]
  rcases Nat.lt_or_gt_of_ne hneq with hlt | hlt
  · refine Or.inl (btw_iff.mpr ⟨hua, hne, hub, ?_⟩)
    exact_mod_cast (show d u a + d a b = d u b by omega)
  · refine Or.inr (Or.inr (Or.inr (Or.inr (btw_iff.mpr ⟨hne, hub.symm, hua.symm, ?_⟩))))
    have : d a b + d b u = d a u := by rw [hsym b u, hsym a u]; omega
    exact_mod_cast this

/-- Along a geodesic `v` in an `ℕ`-valued metric space, if `d(u, v_i) = d(u, v_{i+1})` and
`u v_i = u v_j` (`i < j`), then `d(u, v_i) + d(u, v_j) = j - i`. -/
private theorem dist_add_eq_sub_of_mline_eq {d : X → X → ℕ}
    (hd : IsMetric fun a b ↦ (d a b : ℝ)) {t : ℕ} {v : ℕ → X}
    (hv : ∀ i j, i ≤ j → j ≤ t → d (v i) (v j) = j - i) {u : X} {i j : ℕ}
    (hij : i < j) (hjt : j ≤ t) (huvj : u ≠ v j) (hstep : d u (v i) = d u (v (i + 1)))
    (hL : mline (fun a b ↦ (d a b : ℝ)) u (v i) = mline (fun a b ↦ (d a b : ℝ)) u (v j)) :
    d u (v i) + d u (v j) = j - i := by
  have hsym : ∀ a b, d a b = d b a := fun a b ↦ Nat.cast_injective (hd.symm a b)
  have htri : ∀ a b c, d a c ≤ d a b + d b c := fun a b c ↦ by
    exact_mod_cast hd.triangle a b c
  have hvne : v i ≠ v j := fun h ↦ by
    have h0 : d (v j) (v j) = 0 := Nat.cast_eq_zero.mp ((hd.eq_zero_iff _ _).mpr rfl)
    have := hv i j hij.le hjt
    rw [h] at this
    omega
  have hm : v j ∈ mline (fun a b ↦ (d a b : ℝ)) u (v i) := hL ▸ right_mem_mline _ u (v j)
  have dij := hv i j hij.le hjt
  have dij1 := hv (i + 1) j (by omega) hjt
  have t1 := htri u (v (i + 1)) (v j)
  have t2 := htri u (v j) (v (i + 1))
  rw [hsym (v j) (v (i + 1))] at t2
  rcases mem_mline.mp hm with h | h | h | h | h
  · obtain ⟨-, -, -, h⟩ := btw_iff.mp h
    have h' : d (v j) u + d u (v i) = d (v j) (v i) := by exact_mod_cast h
    rw [hsym (v j) u, hsym (v j) (v i)] at h'
    omega
  · exact absurd h.symm huvj
  · obtain ⟨-, -, -, h⟩ := btw_iff.mp h
    have h' : d u (v j) + d (v j) (v i) = d u (v i) := by exact_mod_cast h
    rw [hsym (v j) (v i)] at h'
    omega
  · exact absurd h hvne.symm
  · obtain ⟨-, -, -, h⟩ := btw_iff.mp h
    have h' : d u (v i) + d (v i) (v j) = d u (v j) := by exact_mod_cast h
    omega

/-- No three geodesic indices `i < j < k` in `S` can share the same line through `u`. -/
private theorem not_three_mline_eq_of_geodesic {d : X → X → ℕ}
    (hd : IsMetric fun a b ↦ (d a b : ℝ)) {t : ℕ} {v : ℕ → X}
    (hv : ∀ i j, i ≤ j → j ≤ t → d (v i) (v j) = j - i) {u : X} {S : Finset ℕ}
    (hSlt : ∀ r ∈ S, r < t) (huv : ∀ r ∈ S, u ≠ v r)
    (hstep : ∀ r ∈ S, d u (v r) = d u (v (r + 1))) {i j k : ℕ}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i < j) (hjk : j < k)
    (e1 : mline (fun a b ↦ (d a b : ℝ)) u (v i) = mline (fun a b ↦ (d a b : ℝ)) u (v j))
    (e2 : mline (fun a b ↦ (d a b : ℝ)) u (v j) = mline (fun a b ↦ (d a b : ℝ)) u (v k)) :
    False := by
  have hsym : ∀ a b, d a b = d b a := fun a b ↦ Nat.cast_injective (hd.symm a b)
  have htri : ∀ a b c, d a c ≤ d a b + d b c := fun a b c ↦ by
    exact_mod_cast hd.triangle a b c
  have hkt := hSlt k hk
  have g1 := dist_add_eq_sub_of_mline_eq hd hv hij (by omega) (huv j hj) (hstep i hi) e1
  have g2 := dist_add_eq_sub_of_mline_eq hd hv hjk (by omega) (huv k hk) (hstep j hj) e2
  have hsk := hstep k hk
  have dik := hv i (k + 1) (by omega) (by omega)
  have tr := htri (v i) u (v (k + 1))
  rw [hsym (v i) u] at tr
  omega

omit [Fintype X] [DecidableEq X] in
/-- If a map `h : ℕ → α` on a `Finset ℕ` `S` never takes the same value on three strictly
increasing elements of `S`, then `#S ≤ 2 * #(S.image h)`. -/
private theorem card_le_two_mul_card_image_of_not_three {α : Type*} [DecidableEq α]
    {S : Finset ℕ} {h : ℕ → α}
    (hthree : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → h i = h j → h j = h k → False) :
    #S ≤ 2 * #(S.image h) := by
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

theorem lines_ge_of_geodesic {d : X → X → ℕ} (hd : IsMetric fun a b ↦ (d a b : ℝ)) {t : ℕ}
    (v : ℕ → X) (hv : ∀ i j, i ≤ j → j ≤ t → d (v i) (v j) = j - i)
    (hno : ∀ L ∈ lines (metricE fun a b ↦ (d a b : ℝ)), L ≠ univ) :
    √((t : ℝ) / 2) ≤ numLines (metricE fun a b ↦ (d a b : ℝ)) := by
  set D : X → X → ℝ := fun a b ↦ (d a b : ℝ) with hD_def
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hvne : ∀ i j, i < j → j ≤ t → v i ≠ v j := by
    intro i j hij hjt h
    have h0 : d (v j) (v j) = 0 := Nat.cast_eq_zero.mp ((hd.eq_zero_iff _ _).mpr rfl)
    have := hv i j hij.le hjt
    rw [h] at this
    omega
  set g : ℕ → Finset X := fun r ↦ mline D (v r) (v (r + 1)) with hg_def
  set A := (range t).image g
  have hA_sub : A ⊆ lines (metricE D) := by
    intro L hL
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hL
    have hrt : r < t := mem_range.mp hr
    exact mline_mem_lines (hvne r (r + 1) (by omega) (by omega))
  obtain ⟨L₀, hL₀A, hL₀max⟩ := A.exists_max_image (fun L ↦ #((range t).filter (g · = L)))
    ((nonempty_range_iff.mpr ht.ne').image g)
  set S := (range t).filter (g · = L₀) with hS_def
  have ht_le : #(range t) ≤ #S * #A := card_le_mul_card_image _ _ fun L hL ↦ hL₀max L hL
  have hSlt : ∀ r ∈ S, r < t := by
    intro r hr
    obtain ⟨hr_range, -⟩ := mem_filter.mp hr
    exact mem_range.mp hr_range
  obtain ⟨u, hu⟩ : ∃ u, u ∉ L₀ := by
    by_contra h
    push Not at h
    exact hno L₀ (hA_sub hL₀A) (eq_univ_of_forall h)
  have huv : ∀ r ∈ S, u ≠ v r := by
    intro r hr h
    obtain ⟨-, hgr⟩ := mem_filter.mp hr
    exact hu (h ▸ hgr ▸ left_mem_mline D (v r) (v (r + 1)))
  have hstep : ∀ r ∈ S, d u (v r) = d u (v (r + 1)) := by
    intro r hr
    have hrt := hSlt r hr
    obtain ⟨-, hgr⟩ := mem_filter.mp hr
    have hnot : u ∉ g r := by rw [hgr]; exact hu
    rw [hg_def] at hnot
    have hd1 : d (v r) (v (r + 1)) = 1 := by rw [hv r (r + 1) (by omega) (by omega)]; omega
    exact dist_eq_of_dist_one_not_mem_mline hd hd1 hnot
  set h : ℕ → Finset X := fun r ↦ mline D u (v r) with hh_def
  have hB_sub : S.image h ⊆ lines (metricE D) := by
    intro L hL
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hL
    exact mline_mem_lines (huv r hr)
  have hS_le : #S ≤ 2 * #(S.image h) :=
    card_le_two_mul_card_image_of_not_three fun _ hi _ hj _ hk hij hjk e1 e2 ↦
      not_three_mline_eq_of_geodesic hd hv hSlt huv hstep hi hj hk hij hjk e1 e2
  have hN : (0 : ℝ) ≤ numLines (metricE D) := Nat.cast_nonneg _
  have hA_le : #A ≤ numLines (metricE D) := by rw [numLines_def]; exact card_le_card hA_sub
  have hB_le : #(S.image h) ≤ numLines (metricE D) := by
    rw [numLines_def]; exact card_le_card hB_sub
  refine real_bound_theorem_2 (s := (#S : ℝ)) hN (Nat.cast_nonneg _) ?_ ?_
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
  refine ⟨p.getVert, fun i j hij hjt ↦ ?_⟩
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

/-- **Theorem 2** (`diam`). If, in the metric space induced by a connected graph of diameter
`t`, no line equals the whole vertex set, then there are at least `√(t / 2)` distinct lines. -/
theorem theorem_2 (hG : G.Connected)
    (hno : ∀ L ∈ lines (metricE fun a b ↦ (G.dist a b : ℝ)), L ≠ univ) :
    √((G.diam : ℝ) / 2) ≤ numLines (metricE fun a b ↦ (G.dist a b : ℝ)) := by
  obtain ⟨w, hw⟩ := exists_geodesic hG
  exact lines_ge_of_geodesic (isMetric_graphDist hG) w hw hno

omit [Fintype V] [DecidableEq V] in
theorem dist_le_diam_of_connected [Finite V] (hG : G.Connected) (x y : V) :
    G.dist x y ≤ G.diam := by
  have := hG.nonempty
  exact SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)

omit [Fintype V] [DecidableEq V] in
/-- The numerical core of Corollary 1: combining `0.25 (n / t)^{2/3} ≤ N` and `√(t / 2) ≤ N`
for `n > 0` and `t > 0` yields `2^{-8/7} n^{2/7} ≤ N`. -/
theorem real_bound_corollary_1 {N n t : ℝ} (hn0 : 0 < n) (ht0 : 0 < t)
    (h1 : (0.25 : ℝ) * (n / t) ^ ((2 : ℝ) / 3) ≤ N) (h2 : √(t / 2) ≤ N) :
    (2 : ℝ) ^ (-(8 : ℝ) / 7) * n ^ ((2 : ℝ) / 7) ≤ N := by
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
  rcases le_or_gt (t * b ^ 9) (a ^ 4) with hcase | hcase
  · -- small diameter: Theorem 1
    set c : ℝ := a * b ^ 3
    have hc : 0 < c := by positivity
    have hnt : c ^ 3 ≤ n / t := by
      rw [le_div_iff₀ ht0, ← ha7]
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
  · -- large diameter: Theorem 2
    refine le_trans ?_ h2
    have hsq : a ^ 2 / b ^ 8 = √((a ^ 2 / b ^ 8) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [hsq]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : t * b ^ (8 * 2) = (t * b ^ 9) * b ^ 7 := by ring
    rw [this, hb7, show a ^ (2 * 2) = a ^ 4 by ring]
    linarith

/-- **Corollary 1** (`graphs`), with the hypothesis `n ≥ 2` added (see
`corollary_1_fails_n_one`). If, in the metric space induced by a connected graph on `n ≥ 2`
vertices, no line consists of all `n` vertices, then there are at least `2^{-8/7} n^{2/7}`
distinct lines. -/
theorem corollary_1 (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hno : ∀ L ∈ lines (metricE fun a b ↦ (G.dist a b : ℝ)), L ≠ univ) :
    (2 : ℝ) ^ (-(8 : ℝ) / 7) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 7) ≤
      numLines (metricE fun a b ↦ (G.dist a b : ℝ)) := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hδ : ∀ x y : V, x ≠ y → (1 : ℝ) ≤ G.dist x y := by
    intro x y hxy
    exact_mod_cast (hG.preconnected x y).pos_dist_of_ne hxy
  have hD : ∀ x y : V, (G.dist x y : ℝ) ≤ G.diam := fun x y ↦ by
    exact_mod_cast dist_le_diam_of_connected hG x y
  have ht0 : (0 : ℝ) < G.diam := by
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    linarith [hδ x y hxy, hD x y]
  have h1 := theorem_1 (isMetric_graphDist hG) hn one_pos hδ hD
  rw [div_one] at h1
  exact real_bound_corollary_1 hn0 ht0 h1 (theorem_2 hG hno)

/-- Corollary 1 fails for `n = 1`: the one-vertex graph is connected, it has no lines at all
(so vacuously no line consists of all vertices), but `2^{-8/7} · 1^{2/7} > 0`. -/
theorem corollary_1_fails_n_one :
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
