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
import Mathlib.Tactic.Linarith

/-!
# Lemma 2: lines in `1`-`2` metric spaces

Section 5 of Chiniforooshan–Chvátal (`main.tex:303–340`).

A *`1`-`2` metric space* is a metric space in which each nonzero distance equals `1` or `2`.
Points `u, v` are *twins* if `d(u, v) = 2` and `d(u, w) = d(v, w)` for all `w ∉ {u, v}`.

## Main declarations

- `mem_mline_iff_of_isOneTwo`: in a `1`-`2` metric space, a point `w ∉ {u, v}` lies on the line
  `uv` iff `d(u, v) + d(u, w) + d(v, w) = 4`, i.e. exactly one of the three distances is `2`.
- `lemma_2_i` … `lemma_2_vi`: **Lemma 2** (`12triv`), parts (i)–(vi).
-/

public section

open Finset

namespace Papers.arxiv_0906_0123

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A `1`-`2` metric: a metric all of whose nonzero distances are `1` or `2`. -/
structure IsOneTwo (d : X → X → ℝ) : Prop where
  /-- `d` is a metric. -/
  isMetric : IsMetric d
  /-- Every nonzero distance is `1` or `2`. -/
  one_or_two : ∀ x y, x ≠ y → d x y = 1 ∨ d x y = 2

omit [Fintype X] [DecidableEq X] in
/-- `u` and `v` are *twins*: `d(u, v) = 2` and `d(u, w) = d(v, w)` for all `w ∉ {u, v}`. -/
def IsTwin (d : X → X → ℝ) (u v : X) : Prop := d u v = 2 ∧ ∀ w, w ≠ u → w ≠ v → d u w = d v w

omit [Fintype X] [DecidableEq X] in
theorem isOneTwo_iff {d : X → X → ℝ} :
    IsOneTwo d ↔ IsMetric d ∧ ∀ x y, x ≠ y → d x y = 1 ∨ d x y = 2 :=
  ⟨fun h ↦ ⟨h.isMetric, h.one_or_two⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

omit [Fintype X] [DecidableEq X] in
theorem isTwin_iff {d : X → X → ℝ} {u v : X} :
    IsTwin d u v ↔ d u v = 2 ∧ ∀ w, w ≠ u → w ≠ v → d u w = d v w := Iff.rfl

omit [Fintype X] [DecidableEq X] in
/-- A symmetric function vanishing exactly on the diagonal with all off-diagonal values in
`{1, 2}` is a `1`-`2` metric. -/
theorem isOneTwo_of {d : X → X → ℝ} (h0 : ∀ x, d x x = 0)
    (h12 : ∀ x y, x ≠ y → d x y = 1 ∨ d x y = 2) (hs : ∀ x y, d x y = d y x) : IsOneTwo d := by
  have hge : ∀ x y, x ≠ y → 1 ≤ d x y := fun x y hxy ↦ by
    rcases h12 x y hxy with e | e <;> linarith
  have hle : ∀ x y, d x y ≤ 2 := fun x y ↦ by
    by_cases hxy : x = y
    · rw [hxy, h0]; norm_num
    · rcases h12 x y hxy with e | e <;> linarith
  refine ⟨⟨fun x y ↦ ⟨fun e ↦ ?_, fun e ↦ e ▸ h0 x⟩, hs, fun x y z ↦ ?_⟩, h12⟩
  · by_contra hxy
    have := hge x y hxy
    linarith
  · by_cases hxz : x = z
    · rw [hxz, h0]
      by_cases hyz : y = z
      · rw [hyz, h0]; norm_num
      · have := hge z y (Ne.symm hyz); have := hge y z hyz; linarith
    · by_cases hxy : x = y
      · rw [hxy, h0, zero_add]
      · by_cases hyz : y = z
        · rw [hyz, h0, add_zero]
        · have := hge x y hxy; have := hge y z hyz; have := hle x z; linarith

section OneTwo

variable {d : X → X → ℝ} (h : IsOneTwo d)

include h

omit [Fintype X] [DecidableEq X] in
theorem IsOneTwo.symm (x y : X) : d x y = d y x := h.isMetric.symm x y

omit [Fintype X] [DecidableEq X] in
theorem IsOneTwo.one_le {x y : X} (hxy : x ≠ y) : 1 ≤ d x y := by
  rcases h.one_or_two x y hxy with e | e <;> linarith

omit [Fintype X] [DecidableEq X] in
theorem IsOneTwo.le_two {x y : X} (hxy : x ≠ y) : d x y ≤ 2 := by
  rcases h.one_or_two x y hxy with e | e <;> linarith

omit [Fintype X] [DecidableEq X] in
theorem IsOneTwo.self (x : X) : d x x = 0 := (h.isMetric.eq_zero_iff x x).mpr rfl

omit [Fintype X] [DecidableEq X] in
theorem IsOneTwo.isTwin_symm {u v : X} (ht : IsTwin d u v) : IsTwin d v u := by
  obtain ⟨hd, hw⟩ := isTwin_iff.mp ht
  exact isTwin_iff.mpr ⟨by rw [h.symm, hd], fun w hwv hwu ↦ (hw w hwu hwv).symm⟩

omit [Fintype X] [DecidableEq X] in
theorem IsOneTwo.ne_of_isTwin {u v : X} (ht : IsTwin d u v) : u ≠ v := by
  obtain ⟨hd, -⟩ := isTwin_iff.mp ht
  intro huv
  rw [huv, h.self] at hd
  norm_num at hd

/-- In a `1`-`2` metric space, `w ∉ {u, v}` lies on `uv` iff `d(u,v) + d(u,w) + d(v,w) = 4`. -/
theorem mem_mline_iff_of_isOneTwo {u v w : X} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    w ∈ mline d u v ↔ d u v + d u w + d v w = 4 := by
  have key : w ∈ mline d u v ↔
      (d u w + d u v = d v w ∨ d u w + d v w = d u v ∨ d u v + d v w = d u w) := by
    rw [mem_mline]
    simp only [btw_iff, h.symm w u, h.symm w v, ne_eq, huv, hwu, hwv, Ne.symm hwu,
      Ne.symm hwv, not_false_eq_true, true_and, false_or]
  rw [key]
  rcases h.one_or_two u v huv with a | a <;> rcases h.one_or_two u w (Ne.symm hwu) with b | b <;>
    rcases h.one_or_two v w (Ne.symm hwv) with c | c <;> (rw [a, b, c]; norm_num)

/-- **Lemma 2 (i).** If `u₁, u₂, u₃, u₄` are distinct with all mutual distances `1`, then
`u₁u₂ ≠ u₃u₄`. -/
theorem lemma_2_i {u₁ u₂ u₃ u₄ : X} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (_h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (_h24 : u₂ ≠ u₄) (_h34 : u₃ ≠ u₄)
    (hd : ∀ i j, i ∈ ({u₁, u₂, u₃, u₄} : Finset X) → j ∈ ({u₁, u₂, u₃, u₄} : Finset X) →
      i ≠ j → d i j = 1) :
    mline d u₁ u₂ ≠ mline d u₃ u₄ := by
  intro hL
  have hm : u₃ ∈ mline d u₁ u₂ := hL ▸ left_mem_mline d u₃ u₄
  rw [mem_mline_iff_of_isOneTwo h h12 (Ne.symm h13) (Ne.symm h23)] at hm
  rw [hd u₁ u₂ (by simp) (by simp) h12, hd u₁ u₃ (by simp) (by simp) h13,
    hd u₂ u₃ (by simp) (by simp) h23] at hm
  norm_num at hm

/-- **Lemma 2 (ii).** If `u₁, u₂, u₃, u₄` are distinct, `d(u₁,u₂) = 1` and `d(u₃,u₄) = 2`,
then `u₁u₂ ≠ u₃u₄`. -/
theorem lemma_2_ii {u₁ u₂ u₃ u₄ : X} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄) (hd12 : d u₁ u₂ = 1) (hd34 : d u₃ u₄ = 2) :
    mline d u₁ u₂ ≠ mline d u₃ u₄ := by
  intro hL
  have m3 : u₃ ∈ mline d u₁ u₂ := hL ▸ left_mem_mline d u₃ u₄
  have m1 : u₁ ∈ mline d u₃ u₄ := hL ▸ left_mem_mline d u₁ u₂
  have m2 : u₂ ∈ mline d u₃ u₄ := hL ▸ right_mem_mline d u₁ u₂
  rw [mem_mline_iff_of_isOneTwo h h12 (Ne.symm h13) (Ne.symm h23)] at m3
  rw [mem_mline_iff_of_isOneTwo h h34 h13 h14] at m1
  rw [mem_mline_iff_of_isOneTwo h h34 h23 h24] at m2
  have := h.one_le h13; have := h.one_le h23; have := h.one_le (Ne.symm h13)
  have := h.one_le (Ne.symm h14); have := h.one_le (Ne.symm h23); have := h.one_le (Ne.symm h24)
  rw [h.symm u₃ u₁, h.symm u₃ u₂] at *
  linarith

/-- **Lemma 2 (iii).** If `u₁, u₂, u₃, u₄` are distinct, `d(u₁,u₂) = d(u₃,u₄) = 2`, and `u₄`
has a twin other than `u₃`, then `u₁u₂ ≠ u₃u₄`. -/
theorem lemma_2_iii {u₁ u₂ u₃ u₄ : X} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄) (hd12 : d u₁ u₂ = 2) (hd34 : d u₃ u₄ = 2)
    (htw : ∃ z, z ≠ u₃ ∧ IsTwin d u₄ z) :
    mline d u₁ u₂ ≠ mline d u₃ u₄ := by
  obtain ⟨z, hz3, hz2, hzw⟩ := htw
  intro hL
  have m1 : u₁ ∈ mline d u₃ u₄ := hL ▸ left_mem_mline d u₁ u₂
  have m2 : u₂ ∈ mline d u₃ u₄ := hL ▸ right_mem_mline d u₁ u₂
  rw [mem_mline_iff_of_isOneTwo h h34 h13 h14] at m1
  rw [mem_mline_iff_of_isOneTwo h h34 h23 h24] at m2
  have := h.one_le (Ne.symm h13); have := h.one_le (Ne.symm h23)
  have := h.one_le (Ne.symm h14); have := h.one_le (Ne.symm h24)
  have d41 : d u₄ u₁ = 1 := by linarith
  have d42 : d u₄ u₂ = 1 := by linarith
  have hz4 : z ≠ u₄ := fun e ↦ by rw [e, h.self] at hz2; norm_num at hz2
  have hz1 : z ≠ u₁ := fun e ↦ by rw [e, d41] at hz2; norm_num at hz2
  have hz2' : z ≠ u₂ := fun e ↦ by rw [e, d42] at hz2; norm_num at hz2
  have dz1 : d u₁ z = 1 := by
    rw [h.symm, ← hzw u₁ h14 (Ne.symm hz1), d41]
  have dz2 : d u₂ z = 1 := by
    rw [h.symm, ← hzw u₂ h24 (Ne.symm hz2'), d42]
  have mz : z ∈ mline d u₁ u₂ := by
    rw [mem_mline_iff_of_isOneTwo h h12 hz1 hz2', hd12, dz1, dz2]
    norm_num
  rw [hL, mem_mline_iff_of_isOneTwo h h34 hz3 hz4, hd34, hz2] at mz
  have := h.one_le (Ne.symm hz3)
  linarith

/-- **Lemma 2 (iv).** If `u₁, u₂, u₃` are distinct, `d(u₁,u₂) = d(u₂,u₃) = 1` and `u₁, u₃`
are not twins, then `u₁u₂ ≠ u₂u₃`. -/
theorem lemma_2_iv {u₁ u₂ u₃ : X} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hd12 : d u₁ u₂ = 1) (hd23 : d u₂ u₃ = 1) (htw : ¬IsTwin d u₁ u₃) :
    mline d u₁ u₂ ≠ mline d u₂ u₃ := by
  intro hL
  have m3 : u₃ ∈ mline d u₁ u₂ := hL ▸ right_mem_mline d u₂ u₃
  rw [mem_mline_iff_of_isOneTwo h h12 (Ne.symm h13) (Ne.symm h23), hd12, hd23] at m3
  have hd13 : d u₁ u₃ = 2 := by linarith
  rw [isTwin_iff] at htw
  push Not at htw
  obtain ⟨w, hw1, hw3, hne⟩ := htw hd13
  have hw2 : w ≠ u₂ := by
    rintro rfl
    exact hne (by rw [hd12, h.symm, hd23])
  have hiff : w ∈ mline d u₁ u₂ ↔ w ∈ mline d u₂ u₃ := by rw [hL]
  rw [mem_mline_iff_of_isOneTwo h h12 hw1 hw2, mem_mline_iff_of_isOneTwo h h23 hw2 hw3, hd12,
    hd23] at hiff
  rcases h.one_or_two u₁ w (Ne.symm hw1) with a | a <;>
    rcases h.one_or_two u₂ w (Ne.symm hw2) with b | b <;>
    rcases h.one_or_two u₃ w (Ne.symm hw3) with c | c <;>
    (rw [a, b, c] at hiff; rw [a, c] at hne; revert hiff hne; norm_num)

/-- **Lemma 2 (v).** If `u₁, u₂, u₃` are distinct, `d(u₁,u₂) = 1`, `d(u₂,u₃) = 2`, and `u₃`
has a twin other than `u₂`, then `u₁u₂ ≠ u₂u₃`. -/
theorem lemma_2_v {u₁ u₂ u₃ : X} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hd12 : d u₁ u₂ = 1) (hd23 : d u₂ u₃ = 2) (htw : ∃ z, z ≠ u₂ ∧ IsTwin d u₃ z) :
    mline d u₁ u₂ ≠ mline d u₂ u₃ := by
  obtain ⟨z, hz2, hz3d, hzw⟩ := htw
  intro hL
  have m3 : u₃ ∈ mline d u₁ u₂ := hL ▸ right_mem_mline d u₂ u₃
  rw [mem_mline_iff_of_isOneTwo h h12 (Ne.symm h13) (Ne.symm h23), hd12, hd23] at m3
  have hd13 : d u₁ u₃ = 1 := by linarith
  have hz3 : z ≠ u₃ := fun e ↦ by rw [e, h.self] at hz3d; norm_num at hz3d
  have hz1 : z ≠ u₁ := fun e ↦ by rw [e, h.symm, hd13] at hz3d; norm_num at hz3d
  have dz1 : d u₁ z = 1 := by
    rw [h.symm, ← hzw u₁ h13 (Ne.symm hz1), h.symm, hd13]
  have dz2 : d u₂ z = 2 := by
    rw [h.symm, ← hzw u₂ h23 (Ne.symm hz2), h.symm, hd23]
  have mz : z ∈ mline d u₁ u₂ := by
    rw [mem_mline_iff_of_isOneTwo h h12 hz1 hz2, hd12, dz1, dz2]
    norm_num
  rw [hL, mem_mline_iff_of_isOneTwo h h23 hz2 hz3, hd23, dz2, hz3d] at mz
  norm_num at mz

/-- **Lemma 2 (vi).** If `u₁, u₂, u₃` are distinct and `d(u₁,u₂) = d(u₂,u₃) = 2`, then
`u₁u₂ ≠ u₂u₃`. -/
theorem lemma_2_vi {u₁ u₂ u₃ : X} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hd12 : d u₁ u₂ = 2) (hd23 : d u₂ u₃ = 2) :
    mline d u₁ u₂ ≠ mline d u₂ u₃ := by
  intro hL
  have m3 : u₃ ∈ mline d u₁ u₂ := hL ▸ right_mem_mline d u₂ u₃
  rw [mem_mline_iff_of_isOneTwo h h12 (Ne.symm h13) (Ne.symm h23), hd12, hd23] at m3
  have := h.one_le h13
  linarith

end OneTwo

end Papers.arxiv_0906_0123
