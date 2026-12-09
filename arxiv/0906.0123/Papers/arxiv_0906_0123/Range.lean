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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Theorem 1: lines in metric spaces with bounded distance ratio

Section 3 of Chiniforooshan–Chvátal (`main.tex:200–236`).

## Main declarations

- `theorem_1`: **Theorem 1** (`range`). In a metric space on `n ≥ 2` points, if every nonzero
  distance is at least `δ > 0` and every distance is at most `D`, then there are at least
  `0.25 (n / ρ)^{2/3}` lines, where `ρ = D / δ`. Taking `δ` the smallest nonzero distance and
  `D` the largest distance gives the paper's statement.
-/

public section

open Finset

namespace Papers.arxiv_0906_0123

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- If `u, v` lie in the same annular shell `[iδ, (i+1)δ)` around `x`, where `δ` is a lower
bound on nonzero distances, then `{x, u, v} ∈ H(d)` forces `x` to lie between `u` and `v`. -/
private theorem dist_eq_add_of_shell_metricE {d : X → X → ℝ} (hd : IsMetric d) {δ : ℝ}
    (hδle : ∀ a b, a ≠ b → δ ≤ d a b) {x u v : X} {i : ℕ}
    (hu : (i : ℝ) * δ ≤ d x u ∧ d x u < (i + 1) * δ)
    (hv : (i : ℝ) * δ ≤ d x v ∧ d x v < (i + 1) * δ)
    (huv : u ≠ v) (he : metricE d x u v) : d u v = d x u + d x v := by
  have hsym := hd.symm
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  have hduv := hδle u v huv
  have hdvu := hδle v u huv.symm
  rcases metricE_iff.mp he with h | h | h <;> obtain ⟨-, -, -, h⟩ := btw_iff.mp h
  · rw [hsym v x, hsym v u] at h
    linarith
  · rw [hsym v u] at h
    linarith
  · linarith

omit [Fintype X] [DecidableEq X] in
/-- Any set `T` of points lying in a single annular shell `[iδ, (i+1)δ)` (`i ≥ 1`) around `x`
avoids inducing a `K^3_4` with `x` in `H(d)`. -/
private theorem metricE_shell_no_K34 {d : X → X → ℝ} (hd : IsMetric d) {δ : ℝ} (hδ : 0 < δ)
    (hδle : ∀ a b, a ≠ b → δ ≤ d a b) {x : X} {T : Finset X} {i : ℕ} (hi1 : (1 : ℝ) ≤ i)
    (hTb : ∀ u ∈ T, (i : ℝ) * δ ≤ d x u ∧ d x u < (i + 1) * δ) :
    ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u ≠ v → u ≠ w → v ≠ w →
      ¬(metricE d x u v ∧ metricE d x u w ∧ metricE d x v w ∧ metricE d u v w) := by
  have hsym := hd.symm
  have hδi : δ ≤ (i : ℝ) * δ := by nlinarith
  rintro u hu v hv w hw huv huw hvw ⟨e1, e2, e3, e4⟩
  have d1 := dist_eq_add_of_shell_metricE hd hδle (hTb u hu) (hTb v hv) huv e1
  have d2 := dist_eq_add_of_shell_metricE hd hδle (hTb u hu) (hTb w hw) huw e2
  have d3 := dist_eq_add_of_shell_metricE hd hδle (hTb v hv) (hTb w hw) hvw e3
  obtain ⟨hu1, hu2⟩ := hTb u hu
  obtain ⟨hv1, hv2⟩ := hTb v hv
  obtain ⟨hw1, hw2⟩ := hTb w hw
  rcases metricE_iff.mp e4 with h | h | h <;> obtain ⟨-, -, -, h⟩ := btw_iff.mp h
  · rw [hsym w u, hsym w v] at h
    nlinarith
  · rw [hsym w v] at h
    nlinarith
  · nlinarith

/-- **Theorem 1** (`range`). Let `d` be a metric on a set `X` of `n ≥ 2` points, let `δ > 0`
be at most every nonzero distance and `D` at least every distance, and `ρ = D / δ`. Then the
metric space defines at least `0.25 (n / ρ)^{2/3}` distinct lines. -/
theorem theorem_1 {d : X → X → ℝ} (hd : IsMetric d) (hn : 2 ≤ Fintype.card X) {δ D : ℝ}
    (hδ : 0 < δ) (hδle : ∀ x y, x ≠ y → δ ≤ d x y) (hD : ∀ x y, d x y ≤ D) :
    (0.25 : ℝ) * ((Fintype.card X : ℝ) / (D / δ)) ^ ((2 : ℝ) / 3) ≤
      numLines (metricE d) := by
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y, hyx⟩ : ∃ y, y ≠ x := by
    by_contra h
    push Not at h
    have : Fintype.card X ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
    omega
  have hδD : δ ≤ D := (hδle y x hyx).trans (hD y x)
  set ρ := D / δ with hρ_def
  have hρ1 : 1 ≤ ρ := (one_le_div hδ).mpr hδD
  set m := ⌊ρ⌋₊ with hm_def
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hρ1)
  have hmρ : (m : ℝ) ≤ ρ := Nat.floor_le (by linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set s := univ.erase x with hs_def
  set b : X → ℕ := fun u ↦ ⌊d x u / δ⌋₊ with hb_def
  have hb : ∀ u ∈ s, b u ∈ Icc 1 m := by
    intro u hu
    have hux : u ≠ x := ne_of_mem_erase hu
    have h1 : 1 ≤ d x u / δ := (one_le_div hδ).mpr (hδle x u hux.symm)
    refine mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast h1), Nat.floor_le_floor ?_⟩
    exact div_le_div_of_nonneg_right (hD x u) hδ.le
  have hscard : (#s : ℝ) = Fintype.card X - 1 := by
    rw [hs_def, card_erase_of_mem (mem_univ x), card_univ, Nat.cast_sub (by omega)]
    simp
  have hsum : ∑ _i ∈ Icc 1 m, ((#s : ℝ) / m) ≤ ∑ i ∈ Icc 1 m, (#(s.filter (b · = i)) : ℝ) := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_div_cancel₀ _ hm0.ne']
    exact_mod_cast (card_eq_sum_card_fiberwise hb).le
  obtain ⟨i, hi, hT⟩ := exists_le_of_sum_le (nonempty_Icc.mpr hm1) hsum
  set T := s.filter (b · = i) with hT_def
  obtain ⟨hi1_nat, -⟩ := mem_Icc.mp hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1_nat
  have hTb : ∀ u ∈ T, (i : ℝ) * δ ≤ d x u ∧ d x u < (i + 1) * δ := by
    intro u hu
    obtain ⟨hus, hbu⟩ := mem_filter.mp hu
    have h0 : 0 ≤ d x u / δ := div_nonneg ((hδle x u (ne_of_mem_erase hus).symm).trans' hδ.le) hδ.le
    have hle : (i : ℝ) ≤ d x u / δ := hbu ▸ Nat.floor_le h0
    have hlt : d x u / δ < i + 1 := hbu ▸ Nat.lt_floor_add_one _
    exact ⟨(le_div_iff₀ hδ).mp hle, (div_lt_iff₀ hδ).mp hlt⟩
  have hTx : ∀ u ∈ T, u ≠ x := by
    intro u hu
    obtain ⟨hus, -⟩ := mem_filter.mp hu
    exact ne_of_mem_erase hus
  have hK := metricE_shell_no_K34 hd hδ hδle hi1 hTb
  have hlem := lemma_1 (metricE d) x T (fun h ↦ hTx x h rfl) hK
  have hcard : (Fintype.card X : ℝ) / ρ ≤ 2 * #T := by
    have hρ0 : 0 < ρ := by linarith
    have h1 : (#s : ℝ) / ρ ≤ #s / m :=
      div_le_div_of_nonneg_left (by positivity) hm0 hmρ
    have hn2 : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hn
    have h2 : (Fintype.card X : ℝ) / ρ ≤ 2 * (#s / ρ) := by
      rw [hscard, ← mul_div_assoc, div_le_div_iff_of_pos_right hρ0]
      linarith
    linarith
  calc (0.25 : ℝ) * ((Fintype.card X : ℝ) / ρ) ^ ((2 : ℝ) / 3)
      ≤ 0.25 * (2 * #T : ℝ) ^ ((2 : ℝ) / 3) := by
        gcongr
    _ ≤ numLines (metricE d) := hlem

end Papers.arxiv_0906_0123
