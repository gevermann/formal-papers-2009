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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lines in hypergraphs and in metric spaces

Sections 1–2 of Chiniforooshan–Chvátal, *A de Bruijn – Erdős theorem and metric spaces*
(`main.tex:84–260`).

A `3`-uniform hypergraph on a finite set `X` is encoded by its edge predicate
`E : X → X → X → Prop` (`E u v w` meaning `{u, v, w}` is an edge). For distinct `u, v` the
*line* `uv` is `{u, v} ∪ {w : {u, v, w} ∈ H}` (`line`); `numLines E` is the number of distinct
lines. For a metric `d` on `X`, *metric betweenness* `[abc]` means that `a, b, c` are distinct and
`d(a, b) + d(b, c) = d(a, c)` (`Btw`), and the line `uv` of the metric space is
`{p : [puv]} ∪ {u} ∪ {p : [upv]} ∪ {v} ∪ {p : [uvp]}` (`mline`, equation `def.first`).

## Main declarations

- `lemma_2_1`: **Lemma 2.1** (`sparse`). If `x ∉ T` and no `u, v, w ∈ T` make `x, u, v, w` a
  `K^3_4`, then `H` defines at least `0.25 (2|T|)^{2/3}` lines.
- `card_le_two_pow_numLines`: the observation of Chen and Chvátal recalled in Section 2: if no line
  of a metric space consists of all points, then `n ≤ 2^{#lines}`, i.e. `#lines ≥ lg n`.
-/

public section

open Finset

namespace Papers.arxiv_0906_0123

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical in
/-- The line `uv = {u, v} ∪ {w : {u, v, w} ∈ H}` of the hypergraph with edge predicate `E`. -/
noncomputable def line (E : X → X → X → Prop) (u v : X) : Finset X :=
  {w | w = u ∨ w = v ∨ E u v w}

/-- The family of all lines `uv` with `u ≠ v`. -/
noncomputable def lines (E : X → X → X → Prop) : Finset (Finset X) :=
  (univ : Finset X).offDiag.image fun p ↦ line E p.1 p.2

/-- The number of distinct lines defined by `E`. -/
noncomputable def numLines (E : X → X → X → Prop) : ℕ := #(lines E)

theorem mem_line {E : X → X → X → Prop} {u v w : X} :
    w ∈ line E u v ↔ w = u ∨ w = v ∨ E u v w := by
  classical
  simp [line]

theorem mem_lines {E : X → X → X → Prop} {L : Finset X} :
    L ∈ lines E ↔ ∃ u v, u ≠ v ∧ line E u v = L := by
  simp [lines]

theorem numLines_def (E : X → X → X → Prop) : numLines E = #(lines E) := by
  rw [numLines]

theorem line_mem_lines {E : X → X → X → Prop} {u v : X} (h : u ≠ v) : line E u v ∈ lines E :=
  mem_lines.mpr ⟨u, v, h, rfl⟩

theorem left_mem_line (E : X → X → X → Prop) (u v : X) : u ∈ line E u v :=
  mem_line.mpr (Or.inl rfl)

theorem right_mem_line (E : X → X → X → Prop) (u v : X) : v ∈ line E u v :=
  mem_line.mpr (Or.inr (Or.inl rfl))

omit [Fintype X] [DecidableEq X] in
/-- The numerical core of Lemma 2.1: if `t ≤ s N` and `s (s - 1) ≤ 2 N` for a positive integer
`s`, then `N ≥ 0.25 (2t)^{2/3}`. -/
theorem real_bound_2_1 {N t : ℝ} {s : ℕ} (hN : 0 ≤ N) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (h1 : t ≤ s * N) (h2 : (s : ℝ) * s - s ≤ 2 * N) :
    (0.25 : ℝ) * (2 * t) ^ ((2 : ℝ) / 3) ≤ N := by
  set a : ℝ := (2 * t) ^ ((1 : ℝ) / 3) with ha_def
  have h2t : (0 : ℝ) ≤ 2 * t := by linarith
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have ha3 : a ^ 3 = 2 * t := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul h2t]
    norm_num
  have ha2 : (2 * t) ^ ((2 : ℝ) / 3) = a ^ 2 := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul h2t]
    norm_num
  have ha1 : 1 < a := Real.one_lt_rpow (by linarith) (by norm_num)
  rw [ha2]
  rcases le_or_gt (s : ℝ) a with hsa | hsa
  · have : a ^ 3 / 2 ≤ a * N := by
      have := mul_le_mul_of_nonneg_right hsa hN
      linarith
    have : a ^ 2 / 2 ≤ N := by nlinarith
    nlinarith
  · have hs2 : (2 : ℝ) ≤ s := by
      have : 1 < s := by
        by_contra h
        have : s = 1 := by omega
        subst this
        norm_num at hsa
        linarith
      exact_mod_cast this
    nlinarith

/-- **Lemma 2.1** (`sparse`). Let `x` be a vertex and `T` a set of vertices with `x ∉ T` such that
no three distinct `u, v, w ∈ T` make `x, u, v, w` induce a `K^3_4` (i.e. not all of
`{x,u,v}, {x,u,w}, {x,v,w}, {u,v,w}` are edges). Then `H` defines at least `0.25 (2|T|)^{2/3}`
distinct lines. -/
theorem lemma_2_1 (E : X → X → X → Prop) (x : X) (T : Finset X) (hxT : x ∉ T)
    (hK : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u ≠ v → u ≠ w → v ≠ w →
      ¬(E x u v ∧ E x u w ∧ E x v w ∧ E u v w)) :
    (0.25 : ℝ) * (2 * #T : ℝ) ^ ((2 : ℝ) / 3) ≤ numLines E := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp only [card_empty, Nat.cast_zero, mul_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
    exact Nat.cast_nonneg _
  set f : X → Finset X := fun v ↦ line E x v
  set A := T.image f
  have hAne : A.Nonempty := hTne.image f
  obtain ⟨L₀, hL₀A, hL₀max⟩ := A.exists_max_image (fun L ↦ #(T.filter (f · = L))) hAne
  set S := T.filter (f · = L₀)
  set s := #S
  have hxv : ∀ v ∈ T, x ≠ v := fun v hv h ↦ hxT (h ▸ hv)
  -- `N ≥ |A| ≥ |T| / s`
  have hA_sub : A ⊆ lines E := by
    intro L hL
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hL
    exact line_mem_lines (hxv v hv)
  have hT_le : #T ≤ s * #A := by
    refine card_le_mul_card_image T s fun L hL ↦ hL₀max L hL
  have hs1 : 1 ≤ s := by
    obtain ⟨v, hv, hfv⟩ := mem_image.mp hL₀A
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hfv⟩⟩
  -- the lines `uv` with `u, v ∈ S` meet `S` exactly in `{u, v}`
  have hkey : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ S, w ∈ line E u v → w = u ∨ w = v := by
    intro u hu v hv huv w hw hwL
    by_contra hne
    push Not at hne
    obtain ⟨hwu, hwv⟩ := hne
    rw [mem_filter] at hu hv hw
    have hfu : f u = L₀ := hu.2
    have hfv : f v = L₀ := hv.2
    have hfw : f w = L₀ := hw.2
    have e1 : E x u v := by
      have : v ∈ line E x u := by
        change v ∈ f u
        rw [hfu, ← hfv]
        exact right_mem_line E x v
      rcases mem_line.mp this with h | h | h
      · exact absurd h.symm (hxv v hv.1)
      · exact absurd h.symm huv
      · exact h
    have e2 : E x u w := by
      have : w ∈ line E x u := by
        change w ∈ f u
        rw [hfu, ← hfw]
        exact right_mem_line E x w
      rcases mem_line.mp this with h | h | h
      · exact absurd h.symm (hxv w hw.1)
      · exact absurd h hwu
      · exact h
    have e3 : E x v w := by
      have : w ∈ line E x v := by
        change w ∈ f v
        rw [hfv, ← hfw]
        exact right_mem_line E x w
      rcases mem_line.mp this with h | h | h
      · exact absurd h.symm (hxv w hw.1)
      · exact absurd h hwv
      · exact h
    have e4 : E u v w := by
      rcases mem_line.mp hwL with h | h | h
      · exact absurd h hwu
      · exact absurd h hwv
      · exact h
    exact hK u hu.1 v hv.1 w hw.1 huv (Ne.symm hwu) (Ne.symm hwv) ⟨e1, e2, e3, e4⟩
  -- `N ≥ s (s - 1) / 2`
  set B := S.offDiag.image fun p ↦ line E p.1 p.2
  have hB_sub : B ⊆ lines E := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hL
    exact line_mem_lines (mem_offDiag.mp hp).2.2
  have hoff_le : #S.offDiag ≤ 2 * #B := by
    refine card_le_mul_card_image _ 2 fun L hL ↦ ?_
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hL
    obtain ⟨hu, hv, huv⟩ := mem_offDiag.mp hp
    refine (card_le_card (t := {(u, v), (v, u)}) ?_).trans (card_le_two)
    intro q hq
    obtain ⟨hq, hqL⟩ := mem_filter.mp hq
    obtain ⟨hq1, hq2, hq12⟩ := mem_offDiag.mp hq
    simp only at hqL
    have h1 := hkey u hu v hv huv q.1 hq1 (hqL ▸ left_mem_line E q.1 q.2)
    have h2 := hkey u hu v hv huv q.2 hq2 (hqL ▸ right_mem_line E q.1 q.2)
    rw [mem_insert, mem_singleton]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hq12
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
    · exact absurd (h1.trans h2.symm) hq12
  have hoff : #S.offDiag = s * s - s := offDiag_card S
  have hN1 : (#T : ℝ) ≤ s * numLines E := by
    have : #A ≤ numLines E := by rw [numLines_def]; exact card_le_card hA_sub
    have h : (#T : ℝ) ≤ s * #A := by exact_mod_cast hT_le
    exact h.trans (by gcongr)
  have hN2 : (s : ℝ) * s - s ≤ 2 * numLines E := by
    have hB : #B ≤ numLines E := by rw [numLines_def]; exact card_le_card hB_sub
    have h1 : s * s - s ≤ 2 * numLines E := by omega
    have h3 : s ≤ s * s := Nat.le_mul_self s
    have : ((s * s - s : ℕ) : ℝ) = (s : ℝ) * s - s := by push_cast [h3]; ring
    rw [← this]
    exact_mod_cast h1
  exact real_bound_2_1 (Nat.cast_nonneg _) (by exact_mod_cast hTne.card_pos) hs1 hN1 hN2

/-- A *metric* on `X`: `d(x, y) = 0 ↔ x = y`, symmetry and the triangle inequality. -/
structure IsMetric (d : X → X → ℝ) : Prop where
  /-- `d(x, y) = 0` iff `x = y`. -/
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  /-- Symmetry. -/
  symm : ∀ x y, d x y = d y x
  /-- The triangle inequality. -/
  triangle : ∀ x y z, d x z ≤ d x y + d y z

omit [Fintype X] [DecidableEq X] in
theorem isMetric_iff {d : X → X → ℝ} : IsMetric d ↔
    (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

omit [Fintype X] [DecidableEq X] in
/-- The distance function of a metric space is a metric. -/
theorem isMetric_dist {Y : Type*} [MetricSpace Y] : IsMetric (dist : Y → Y → ℝ) :=
  ⟨fun _ _ ↦ dist_eq_zero, dist_comm, dist_triangle⟩

/-- Metric betweenness `[abc]`: `a, b, c` are distinct and `d(a, b) + d(b, c) = d(a, c)`. -/
def Btw (d : X → X → ℝ) (a b c : X) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ d a b + d b c = d a c

omit [Fintype X] [DecidableEq X] in
theorem btw_iff {d : X → X → ℝ} {a b c : X} :
    Btw d a b c ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ d a b + d b c = d a c := Iff.rfl

omit [Fintype X] [DecidableEq X] in
theorem Btw.symm {d : X → X → ℝ} (hd : IsMetric d) {a b c : X} (h : Btw d a b c) :
    Btw d c b a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2.symm, h1.symm, h3.symm, ?_⟩
  rw [hd.symm c b, hd.symm b a, hd.symm c a]
  linarith

omit [Fintype X] [DecidableEq X] in
/-- The edge predicate of the hypergraph `H(d)`: `{u, v, w}` is an edge iff one of `u, v, w` lies
between the other two. -/
def metricE (d : X → X → ℝ) (u v w : X) : Prop := Btw d w u v ∨ Btw d u w v ∨ Btw d u v w

omit [Fintype X] [DecidableEq X] in
theorem metricE_iff {d : X → X → ℝ} {u v w : X} :
    metricE d u v w ↔ Btw d w u v ∨ Btw d u w v ∨ Btw d u v w := Iff.rfl

/-- The line `uv` of a metric space (`def.first`). -/
noncomputable def mline (d : X → X → ℝ) (u v : X) : Finset X := line (metricE d) u v

theorem left_mem_mline (d : X → X → ℝ) (u v : X) : u ∈ mline d u v := by
  rw [mline]; exact left_mem_line _ u v

theorem right_mem_mline (d : X → X → ℝ) (u v : X) : v ∈ mline d u v := by
  rw [mline]; exact right_mem_line _ u v

theorem mline_mem_lines {d : X → X → ℝ} {u v : X} (h : u ≠ v) :
    mline d u v ∈ lines (metricE d) := by
  rw [mline]; exact line_mem_lines h

/-- **`def.first`.** `p ∈ uv ↔ [puv] ∨ p = u ∨ [upv] ∨ p = v ∨ [uvp]`. -/
theorem mem_mline {d : X → X → ℝ} {u v p : X} :
    p ∈ mline d u v ↔ Btw d p u v ∨ p = u ∨ Btw d u p v ∨ p = v ∨ Btw d u v p := by
  rw [mline, mem_line, metricE_iff]
  tauto

/-- **Chen–Chvátal** (recalled in Section 2). In a metric space on `n` points in which no line
consists of all `n` points, `n ≤ 2^{#lines}`, i.e. there are at least `lg n` lines. -/
theorem card_le_two_pow_numLines {d : X → X → ℝ} (hd : IsMetric d)
    (hno : ∀ L ∈ lines (metricE d), L ≠ univ) : Fintype.card X ≤ 2 ^ numLines (metricE d) := by
  set ℒ := lines (metricE d)
  have hinj : Set.InjOn (fun x ↦ ℒ.filter (x ∈ ·)) (univ : Finset X) := by
    intro x _ y _ hxy
    by_contra hne
    simp only at hxy
    obtain ⟨z, hz⟩ : ∃ z, z ∉ mline d x y := by
      by_contra h
      push Not at h
      exact hno _ (line_mem_lines hne) (eq_univ_of_forall h)
    have hzx : z ≠ x := fun h ↦ hz (h ▸ left_mem_line _ _ _)
    have hzy : z ≠ y := fun h ↦ hz (h ▸ right_mem_line _ _ _)
    have hxL : mline d z x ∈ ℒ.filter (x ∈ ·) :=
      mem_filter.mpr ⟨line_mem_lines hzx, right_mem_line _ _ _⟩
    rw [hxy, mem_filter] at hxL
    rcases mem_line.mp hxL.2 with h | h | h
    · exact hzy h.symm
    · exact hne h.symm
    · apply hz
      refine mem_line.mpr (Or.inr (Or.inr ?_))
      rw [metricE_iff] at h ⊢
      rcases h with h | h | h
      · exact Or.inr (Or.inl (h.symm hd))
      · exact Or.inr (Or.inr (h.symm hd))
      · exact Or.inl h
  calc Fintype.card X = #(univ : Finset X) := card_univ.symm
    _ ≤ #ℒ.powerset := card_le_card_of_injOn _ (fun x _ ↦ mem_powerset.mpr (filter_subset _ _))
          hinj
    _ = 2 ^ numLines (metricE d) := by rw [card_powerset, numLines_def]

end Papers.arxiv_0906_0123
