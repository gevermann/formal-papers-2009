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

public import Papers.arxiv_0906_0123.OneTwo
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 3 (upper bound): group-partition `1`-`2` metric spaces

Upper-bound construction for **Theorem 3** (`4/3`) in Section 5 of Chiniforooshan–Chvátal
(`main.tex:344–354`): partitioning `n` points into `⌈2^{-1/3} n^{2/3}⌉` nearly equal groups with
distance `2` within groups and `1` across groups produces at most
`(1 + o(1)) · (3 · 2^{-5/3}) · n^{4/3}` distinct lines.
-/

public section

open Finset Filter

namespace Papers.arxiv_0906_0123

private theorem mline_eq_line {X : Type*} [Fintype X] [DecidableEq X] {d : X → X → ℝ} (u v : X) :
    mline d u v = line (metricE d) u v := by
  ext w
  rw [mem_mline, mem_line, metricE_iff]
  tauto

private theorem mline_comm_upper {X : Type*} [Fintype X] [DecidableEq X] {d : X → X → ℝ}
    (hd : IsMetric d) (u v : X) : mline d u v = mline d v u := by
  ext p
  rw [mem_mline, mem_mline]
  constructor <;> rintro (h | rfl | h | rfl | h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.symm hd))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (h.symm hd)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (h.symm hd)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.symm hd))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (h.symm hd)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (h.symm hd)

/-- The `1`-`2` metric on `Fin n` with `k` nearly equal groups (`u.val % k`): distance `2`
inside a group and `1` across distinct groups. -/
def groupMetric {n k : ℕ} (_hk : 0 < k) (u v : Fin n) : ℝ :=
  if u = v then 0 else if u.val % k = v.val % k then 2 else 1

theorem isOneTwo_groupMetric {n k : ℕ} (hk : 0 < k) : IsOneTwo (groupMetric (n := n) hk) :=
  isOneTwo_of (fun x ↦ by simp [groupMetric])
    (fun x y h ↦ by unfold groupMetric; split_ifs <;> simp_all)
    (fun x y ↦ by unfold groupMetric; split_ifs <;> simp_all [eq_comm])

private theorem mline_groupMetric_of_mod_ne {n k : ℕ} (hk : 0 < k) {u v : Fin n}
    (hmod : u.val % k ≠ v.val % k) :
    mline (groupMetric hk) u v =
      univ.filter fun w : Fin n ↦ w.val % k = u.val % k ∨ w.val % k = v.val % k := by
  have huv : u ≠ v := fun h ↦ hmod (congrArg (fun x : Fin n ↦ x.val % k) h)
  have h12 := isOneTwo_groupMetric (n := n) hk
  ext w
  rw [mem_filter]
  simp only [mem_univ, true_and]
  by_cases hwu : w = u
  · subst hwu
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ left_mem_mline _ _ _⟩
  by_cases hwv : w = v
  · subst hwv
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ right_mem_mline _ _ _⟩
  rw [mem_mline_iff_of_isOneTwo h12 huv hwu hwv]
  have duv : groupMetric hk u v = 1 := by simp [groupMetric, huv, hmod]
  rw [duv]
  by_cases h1 : w.val % k = u.val % k
  · have h2 : w.val % k ≠ v.val % k := fun e ↦ hmod (h1.symm.trans e)
    have duw : groupMetric hk u w = 2 := by simp [groupMetric, Ne.symm hwu, h1]
    have dvw : groupMetric hk v w = 1 := by simp [groupMetric, Ne.symm hwv, Ne.symm h2]
    rw [duw, dvw]
    exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by norm_num⟩
  · by_cases h2 : w.val % k = v.val % k
    · have duw : groupMetric hk u w = 1 := by simp [groupMetric, Ne.symm hwu, Ne.symm h1]
      have dvw : groupMetric hk v w = 2 := by simp [groupMetric, Ne.symm hwv, h2]
      rw [duw, dvw]
      exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ by norm_num⟩
    · have duw : groupMetric hk u w = 1 := by simp [groupMetric, Ne.symm hwu, Ne.symm h1]
      have dvw : groupMetric hk v w = 1 := by simp [groupMetric, Ne.symm hwv, Ne.symm h2]
      rw [duw, dvw]
      exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (by push Not; exact ⟨h1, h2⟩)⟩

private theorem card_mod_fiber_le {n k : ℕ} (_hk : 0 < k) (r : ℕ) :
    #(univ.filter fun w : Fin n ↦ w.val % k = r) ≤ n / k + 1 := by
  have hinj : Set.InjOn (fun w : Fin n ↦ w.val / k)
      (univ.filter fun w : Fin n ↦ w.val % k = r) := by
    intro a ha b hb hdiv
    obtain ⟨-, hma⟩ := mem_filter.mp ha
    obtain ⟨-, hmb⟩ := mem_filter.mp hb
    apply Fin.ext
    have ea := Nat.div_add_mod a.val k
    have eb := Nat.div_add_mod b.val k
    dsimp only at hdiv
    rw [hdiv] at ea
    omega
  calc #(univ.filter fun w : Fin n ↦ w.val % k = r)
      ≤ #(range (n / k + 1)) := by
        refine card_le_card_of_injOn (fun w : Fin n ↦ w.val / k) (fun w _ ↦ ?_) hinj
        simp only [mem_coe, mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right w.isLt.le)
    _ = n / k + 1 := card_range _

theorem numLines_groupMetric_le {n k : ℕ} (hk : 0 < k) :
    (numLines (metricE (groupMetric (n := n) hk)) : ℝ) ≤
      (k : ℝ) ^ 2 / 2 + (n : ℝ) ^ 2 / (2 * k) + n / 2 := by
  classical
  set d := groupMetric (n := n) hk
  have hd : IsMetric d := (isOneTwo_groupMetric hk).isMetric
  let sLine : Sym2 (Fin n) → Finset (Fin n) := Sym2.lift ⟨mline d, mline_comm_upper hd⟩
  set kPairs : Finset (Sym2 ℕ) := (range k).offDiag.image fun ⟨a, b⟩ ↦ s(a, b)
  set cross : Finset (Finset (Fin n)) :=
    kPairs.image fun e ↦
      Sym2.lift ⟨fun r s ↦ univ.filter fun w : Fin n ↦ w.val % k = r ∨ w.val % k = s,
        fun r s ↦ by ext w; simp only [mem_filter, mem_univ, true_and]; exact or_comm⟩ e
  set sameOff : Finset (Fin n × Fin n) :=
    (univ : Finset (Fin n)).offDiag.filter fun ⟨u, v⟩ ↦ u.val % k = v.val % k
  set samePairs : Finset (Sym2 (Fin n)) := sameOff.image fun ⟨u, v⟩ ↦ s(u, v)
  set same : Finset (Finset (Fin n)) := samePairs.image sLine
  have hsub : lines (metricE d) ⊆ cross ∪ same := by
    intro L hL
    obtain ⟨u, v, huv, rfl⟩ := mem_lines.mp hL
    rw [mem_union]
    by_cases hmod : u.val % k = v.val % k
    · right
      refine mem_image.mpr ⟨s(u, v), mem_image.mpr ⟨(u, v), ?_, rfl⟩, mline_eq_line u v⟩
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ u, mem_univ v, huv⟩, hmod⟩
    · left
      refine mem_image.mpr ⟨s(u.val % k, v.val % k),
        mem_image.mpr ⟨(u.val % k, v.val % k), ?_, rfl⟩,
        (mline_groupMetric_of_mod_ne hk hmod).symm.trans (mline_eq_line u v)⟩
      exact mem_offDiag.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ hk), mem_range.mpr (Nat.mod_lt _ hk), hmod⟩
  have hcross : (#cross : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    have hfib : ∀ e ∈ kPairs, #((range k).offDiag.filter fun ⟨a, b⟩ ↦ s(a, b) = e) = 2 := by
      intro e he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
      obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hab
      have heq : ((range k).offDiag.filter fun ⟨x, y⟩ ↦ s(x, y) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_offDiag, Sym2.eq_iff, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hb, ha, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq, card_pair]
      intro h
      obtain ⟨h1, -⟩ := Prod.mk.inj h
      exact hne h1
    have hsum := card_eq_sum_card_fiberwise (f := fun ⟨a, b⟩ ↦ s(a, b))
      (s := (range k).offDiag) (t := kPairs) (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩)
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm, offDiag_card, card_range] at hsum
    have h1 : #cross ≤ #kPairs := card_image_le
    have h3 : 2 * #cross ≤ k * k := by omega
    have h4 : (2 : ℝ) * #cross ≤ (k : ℝ) * k := by exact_mod_cast h3
    linarith
  have hsame : (#same : ℝ) ≤ (n : ℝ) ^ 2 / (2 * k) + n / 2 := by
    have h1 : #same ≤ #samePairs := card_image_le
    have hcard_off : 2 * #samePairs = #sameOff := by
      have hfib : ∀ e ∈ samePairs, #(sameOff.filter fun ⟨u, v⟩ ↦ s(u, v) = e) = 2 := by
        intro e he
        obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp he
        obtain ⟨huv_off, hmod⟩ := mem_filter.mp hp
        obtain ⟨-, -, huv⟩ := mem_offDiag.mp huv_off
        have heq : (sameOff.filter fun ⟨a, b⟩ ↦ s(a, b) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [sameOff, mem_filter, mem_offDiag, mem_univ, true_and, Sym2.eq_iff,
            mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨-, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨huv, hmod⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨huv.symm, hmod.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq, card_pair]
        intro h
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact huv h1
      have hsum := card_eq_sum_card_fiberwise (f := fun ⟨u, v⟩ ↦ s(u, v))
        (s := sameOff) (t := samePairs) (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩)
      rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm] at hsum
      exact hsum.symm
    have h2 : 2 * #samePairs ≤ ∑ r ∈ range k,
        #(univ.filter fun w : Fin n ↦ w.val % k = r) *
          (#(univ.filter fun w : Fin n ↦ w.val % k = r) - 1) := by
      rw [hcard_off]
      have hpart := card_eq_sum_card_fiberwise (f := fun ⟨u, _⟩ ↦ u.val % k)
        (s := sameOff) (t := range k) (fun ⟨u, _⟩ _ ↦ mem_range.mpr (Nat.mod_lt _ hk))
      rw [hpart]
      refine sum_le_sum fun r _ ↦ ?_
      set F := univ.filter fun w : Fin n ↦ w.val % k = r
      have hsubF : (sameOff.filter fun ⟨u, _⟩ ↦ u.val % k = r) ⊆ F.offDiag := by
        intro ⟨u, v⟩ hp
        obtain ⟨hp1, hru⟩ := mem_filter.mp hp
        obtain ⟨hp2, hmod⟩ := mem_filter.mp hp1
        obtain ⟨-, -, huv⟩ := mem_offDiag.mp hp2
        exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨mem_univ u, hru⟩,
          mem_filter.mpr ⟨mem_univ v, hmod.symm.trans hru⟩, huv⟩
      calc #(sameOff.filter fun ⟨u, _⟩ ↦ u.val % k = r)
          ≤ #F.offDiag := card_le_card hsubF
        _ = #F * #F - #F := offDiag_card F
        _ = #F * (#F - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have h3 : ∑ r ∈ range k,
        (#(univ.filter fun w : Fin n ↦ w.val % k = r) : ℝ) *
          ((#(univ.filter fun w : Fin n ↦ w.val % k = r) : ℝ) - 1) ≤
        ((n : ℝ) / k) * ∑ r ∈ range k, (#(univ.filter fun w : Fin n ↦ w.val % k = r) : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun r _ ↦ ?_
      have hle : (#(univ.filter fun w : Fin n ↦ w.val % k = r) : ℝ) ≤ (n : ℝ) / k + 1 := by
        have hnat := card_mod_fiber_le (n := n) hk r
        have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
        have hnat' : (#(univ.filter fun w : Fin n ↦ w.val % k = r) : ℝ) ≤ (n / k : ℕ) + 1 := by
          exact_mod_cast hnat
        linarith
      have hnonneg : (0 : ℝ) ≤ #(univ.filter fun w : Fin n ↦ w.val % k = r) := Nat.cast_nonneg _
      nlinarith
    have hsum_n : ∑ r ∈ range k, (#(univ.filter fun w : Fin n ↦ w.val % k = r) : ℝ) = n := by
      have hnat := card_eq_sum_card_fiberwise (f := fun w : Fin n ↦ w.val % k)
        (s := univ) (t := range k) (fun w _ ↦ mem_range.mpr (Nat.mod_lt _ hk))
      rw [card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat.symm
    have h2' : (2 : ℝ) * #samePairs ≤ ∑ r ∈ range k,
        (#(univ.filter fun w : Fin n ↦ w.val % k = r) : ℝ) *
          ((#(univ.filter fun w : Fin n ↦ w.val % k = r) : ℝ) - 1) := by
      have hcast : (2 : ℝ) * #samePairs ≤ ∑ r ∈ range k,
          ((#(univ.filter fun w : Fin n ↦ w.val % k = r) *
            (#(univ.filter fun w : Fin n ↦ w.val % k = r) - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      refine hcast.trans (sum_le_sum fun r _ ↦ ?_)
      set c := #(univ.filter fun w : Fin n ↦ w.val % k = r)
      rcases Nat.eq_zero_or_pos c with hc | hc
      · simp [hc]
      · rw [Nat.cast_mul, Nat.cast_sub hc, Nat.cast_one]
    have hsame_le : (2 : ℝ) * #same ≤ (n : ℝ) ^ 2 / k := by
      have h1' : (#same : ℝ) ≤ #samePairs := by exact_mod_cast h1
      rw [hsum_n] at h3
      have : (n : ℝ) / k * n = (n : ℝ) ^ 2 / k := by ring
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (n : ℝ) ^ 2 / (2 * k) = ((n : ℝ) ^ 2 / k) / 2 := by ring
    linarith
  have htot : numLines (metricE d) ≤ #cross + #same := by
    rw [numLines_def]
    exact (card_le_card hsub).trans (card_union_le cross same)
  have htot' : (numLines (metricE d) : ℝ) ≤ #cross + #same := by exact_mod_cast htot
  linarith

theorem exists_oneTwo_numLines_le_explicit {n : ℕ} (hn : 1 ≤ n) :
    ∃ d : Fin n → Fin n → ℝ, IsOneTwo d ∧
      (numLines (metricE d) : ℝ) ≤
        (3 * (2 : ℝ) ^ (-(5 : ℝ) / 3)) * (n : ℝ) ^ ((4 : ℝ) / 3) + 2 * n + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) with hx_def
  have hx0 : 0 < x := by positivity
  set k : ℕ := ⌈x⌉₊ with hk_def
  have hk_pos : 0 < k := Nat.ceil_pos.mpr hx0
  have hxk : x ≤ k := Nat.le_ceil x
  have hkx : (k : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
  refine ⟨groupMetric (n := n) hk_pos, isOneTwo_groupMetric hk_pos, ?_⟩
  have h2 := numLines_groupMetric_le (n := n) hk_pos
  have hpow_2 : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hpow_n : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hx2 : x ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [hx_def, mul_pow, hpow_2, hpow_n]
  have hhalf_pow : (2 : ℝ) ^ (-(2 : ℝ) / 3) / 2 = (2 : ℝ) ^ (-(5 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]
    norm_num
  have hterm1 : (k : ℝ) ^ 2 / 2 ≤ (2 : ℝ) ^ (-(5 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) + x + 1 := by
    have hsq : (k : ℝ) ^ 2 ≤ (x + 1) ^ 2 := by nlinarith
    have : x ^ 2 / 2 = (2 : ℝ) ^ (-(5 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [hx2, mul_div_right_comm, hhalf_pow]
    nlinarith
  have hterm2 : (n : ℝ) ^ 2 / (2 * k) ≤ 2 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    have hdiv : (n : ℝ) ^ 2 / (2 * k) ≤ (n : ℝ) ^ 2 / (2 * x) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hsimp : (n : ℝ) ^ 2 / (2 * x) =
        2 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [hx_def, div_eq_iff (by positivity)]
      have e1 : (n : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hn0, show (4 : ℝ) / 3 + 2 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have e2 : (2 : ℝ) ^ (-(5 : ℝ) / 3) * (2 : ℝ) ^ (-(1 : ℝ) / 3) = 1 / 4 := by
        rw [← Real.rpow_add (by norm_num), show -(5 : ℝ) / 3 + -(1 : ℝ) / 3 = -2 by norm_num,
          Real.rpow_neg (by norm_num)]
        norm_num
      calc (n : ℝ) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := e1.symm
        _ = 4 * (1 / 4) * ((n : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ = 4 * ((2 : ℝ) ^ (-(5 : ℝ) / 3) * (2 : ℝ) ^ (-(1 : ℝ) / 3)) *
              ((n : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by rw [e2]
        _ = 2 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) *
              (2 * ((2 : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3))) := by ring
    linarith
  have hx_le_n : x ≤ n := by
    have h2le : (2 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hnle : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ n := by
      calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = n := Real.rpow_one n
    nlinarith [Real.rpow_nonneg hn0.le ((2 : ℝ) / 3)]
  linarith

theorem exists_oneTwo_numLines_le :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ d : Fin n → Fin n → ℝ, IsOneTwo d ∧
        (numLines (metricE d) : ℝ) ≤
          (1 + ε) * (3 * (2 : ℝ) ^ (-(5 : ℝ) / 3)) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  intro ε hε
  set β : ℝ := 3 * (2 : ℝ) ^ (-(5 : ℝ) / 3) with hβ_def
  have hβ : 0 < β := by positivity
  set N0 : ℕ := max 1 ⌈(3 / (ε * β)) ^ 3⌉₊
  refine eventually_atTop.mpr ⟨N0, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨d, hd, h1⟩ := exists_oneTwo_numLines_le_explicit hn1
  rw [← hβ_def] at h1
  refine ⟨d, hd, ?_⟩
  have hN : (3 / (ε * β)) ^ 3 ≤ (n : ℝ) := by
    have hceil : ⌈(3 / (ε * β)) ^ 3⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hcube : 3 / (ε * β) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpos : 0 ≤ 3 / (ε * β) := by positivity
    calc 3 / (ε * β) = ((3 / (ε * β)) ^ 3) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hN (by norm_num)
  have hmul : 3 ≤ ε * β * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have := (div_le_iff₀ (mul_pos hε hβ)).mp hcube
    linarith
  have hpow : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    calc (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add hn0]; norm_num
  have herr : (2 : ℝ) * n + 1 ≤ ε * β * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc (2 : ℝ) * n + 1 ≤ 3 * n := by linarith
      _ ≤ (ε * β * (n : ℝ) ^ ((1 : ℝ) / 3)) * n := by gcongr
      _ = ε * β * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ = ε * β * (n : ℝ) ^ ((4 : ℝ) / 3) := by rw [hpow]
  have hsum : (1 + ε) * β * (n : ℝ) ^ ((4 : ℝ) / 3) =
      β * (n : ℝ) ^ ((4 : ℝ) / 3) + ε * β * (n : ℝ) ^ ((4 : ℝ) / 3) := by ring
  linarith

end Papers.arxiv_0906_0123
