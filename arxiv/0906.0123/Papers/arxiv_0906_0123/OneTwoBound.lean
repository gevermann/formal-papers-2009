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
import Papers.arxiv_0906_0123.OneTwoUpper
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 3: asymptotic bounds for `1`-`2` metric spaces

Section 5 of Chiniforooshan–Chvátal (`main.tex:307–314, 344–436`).

For every `n : ℕ`, let `h(n)` (`minOneTwoLines n`) denote the smallest number of distinct lines
in a `1`-`2` metric space on `n` points.

## Main declarations

- `minOneTwoLines`: the minimum number `h(n)` of lines over all `1`-`2` metric spaces on `Fin n`.
- `theorem_3`: **Theorem 3** (`4/3`), establishing
  `(1 + o(1)) · 2^{-7/3} · n^{4/3} ≤ h(n) ≤ (1 + o(1)) · (3 · 2^{-5/3}) · n^{4/3}`.
-/

public section

open Finset Filter

namespace Papers.arxiv_0906_0123

/-- The smallest number `h(n)` of lines in a `1`-`2` metric space on `n` points. -/
noncomputable def minOneTwoLines (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ d : Fin n → Fin n → ℝ, IsOneTwo d ∧ numLines (metricE d) = k}

theorem minOneTwoLines_le {n : ℕ} {d : Fin n → Fin n → ℝ} (hd : IsOneTwo d) :
    minOneTwoLines n ≤ numLines (metricE d) :=
  Nat.sInf_le ⟨d, hd, rfl⟩

theorem le_minOneTwoLines {n k : ℕ}
    (h : ∀ d : Fin n → Fin n → ℝ, IsOneTwo d → k ≤ numLines (metricE d)) :
    k ≤ minOneTwoLines n := by
  refine le_csInf ?_ ?_
  · let d0 : Fin n → Fin n → ℝ := fun x y ↦ if x = y then 0 else 1
    refine ⟨numLines (metricE d0), d0, ?_, rfl⟩
    exact isOneTwo_of (fun x ↦ by simp [d0]) (fun x y hne ↦ Or.inl (by simp [d0, hne]))
      (fun x y ↦ by dsimp [d0]; split_ifs with h1 h2 h2 <;> simp_all)
  · rintro m ⟨d, hd, rfl⟩
    exact h d hd

/-! ### Unordered pairs and symmetric lines -/

section Sym2Helpers

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem mline_comm {d : X → X → ℝ} (hd : IsMetric d) (u v : X) :
    mline d u v = mline d v u := by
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

/-- The metric line of an unordered pair `s(u, v)`. -/
private noncomputable def sym2Line {d : X → X → ℝ} (hd : IsMetric d) : Sym2 X → Finset X :=
  Sym2.lift ⟨mline d, mline_comm hd⟩

/-- The distance between the two endpoints of an unordered pair `s(u, v)`. -/
private def sym2Dist {d : X → X → ℝ} (hd : IsMetric d) : Sym2 X → ℝ :=
  Sym2.lift ⟨d, hd.symm⟩

/-- The finset of unordered pairs of distinct elements from `A`. -/
private def pairsOf (A : Finset X) : Finset (Sym2 X) :=
  A.offDiag.image fun ⟨u, v⟩ ↦ s(u, v)

omit [Fintype X] in
private theorem mem_pairsOf {A : Finset X} {e : Sym2 X} :
    e ∈ pairsOf A ↔ ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ s(u, v) = e := by
  simp only [pairsOf, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩

omit [Fintype X] in
private theorem card_pairsOf (A : Finset X) : 2 * #(pairsOf A) = #A * #A - #A := by
  have hfib : ∀ e ∈ pairsOf A,
      #(A.offDiag.filter fun ⟨u, v⟩ ↦ s(u, v) = e) = 2 := by
    intro e he
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_pairsOf.mp he
    have heq : (A.offDiag.filter fun ⟨a, b⟩ ↦ s(a, b) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_offDiag, Sym2.eq_iff, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hv, hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [heq, card_pair]
    intro h
    obtain ⟨h1, -⟩ := Prod.mk.inj h
    exact huv h1
  have hsum := card_eq_sum_card_fiberwise (f := fun ⟨u, v⟩ ↦ s(u, v))
    (s := A.offDiag) (t := pairsOf A) (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩)
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm, offDiag_card] at hsum
  exact hsum.symm

private theorem sym2Line_mem_lines {d : X → X → ℝ} (hd : IsMetric d) {A : Finset X} {e : Sym2 X}
    (he : e ∈ pairsOf A) : sym2Line hd e ∈ lines (metricE d) := by
  obtain ⟨u, -, v, -, huv, rfl⟩ := mem_pairsOf.mp he
  exact mline_mem_lines huv

end Sym2Helpers

/-! ### Caro–Wei / Turán independent-set bound -/

section Turan

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- **Caro–Wei theorem**: every finite graph on `A` contains an independent set `S ⊆ A` with
`#S ≥ ∑ v ∈ A, (deg_A(v) + 1)⁻¹`. -/
private theorem caro_wei (adj : X → X → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬adj u u) (A : Finset X) :
    ∃ S ⊆ A, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬adj u v) ∧
      (∑ v ∈ A, ((#(A.filter (adj v)) : ℝ) + 1)⁻¹) ≤ (#S : ℝ) := by
  classical
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨∅, empty_subset _, fun _ hu ↦ absurd hu (notMem_empty _), by simp⟩
    obtain ⟨v, hvA, hvmin⟩ := A.exists_min_image (fun u ↦ #(A.filter (adj u))) hAne
    set Nv := A.filter (adj v) with hNv_def
    set B := insert v Nv with hB_def
    set A' := A \ B with hA'_def
    have hv_not_Nv : v ∉ Nv := by
      intro hv
      obtain ⟨-, hvv⟩ := mem_filter.mp hv
      exact hirr v hvv
    have hB_sub : B ⊆ A := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact hvA
      · obtain ⟨huA, -⟩ := mem_filter.mp hu'
        exact huA
    have hB_card : #B = #Nv + 1 := card_insert_of_notMem hv_not_Nv
    have hA'_lt : #A' < m := by
      rw [← hn]
      exact card_lt_card (sdiff_ssubset hB_sub (insert_nonempty v Nv))
    obtain ⟨S', hS'A', hS'ind, hS'sum⟩ := ih #A' hA'_lt A' rfl
    have hv_not_S' : v ∉ S' := fun hv ↦ by
      have hvA' := hS'A' hv
      obtain ⟨-, hvB⟩ := mem_sdiff.mp hvA'
      exact hvB (mem_insert_self v Nv)
    refine ⟨insert v S', insert_subset hvA (hS'A'.trans sdiff_subset), ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxv | hx' <;> rcases mem_insert.mp hy with hyv | hy'
      · exact absurd (hxv.trans hyv.symm) hxy
      · subst hxv
        intro hadj
        obtain ⟨hyA, hyB⟩ := mem_sdiff.mp (hS'A' hy')
        exact hyB (mem_insert_of_mem (mem_filter.mpr ⟨hyA, hadj⟩))
      · subst hyv
        intro hadj
        obtain ⟨hxA, hxB⟩ := mem_sdiff.mp (hS'A' hx')
        exact hxB (mem_insert_of_mem (mem_filter.mpr ⟨hxA, hsym x y hadj⟩))
      · exact hS'ind x hx' y hy' hxy
    · have hpart : A = B ∪ A' := (union_sdiff_of_subset hB_sub).symm
      have hdisj : Disjoint B A' := disjoint_sdiff
      have hsum_split : ∑ u ∈ A, ((#(A.filter (adj u)) : ℝ) + 1)⁻¹ =
          (∑ u ∈ B, ((#(A.filter (adj u)) : ℝ) + 1)⁻¹) +
            ∑ u ∈ A', ((#(A.filter (adj u)) : ℝ) + 1)⁻¹ := by
        rw [hpart, sum_union hdisj]
      have hB_le : ∑ u ∈ B, ((#(A.filter (adj u)) : ℝ) + 1)⁻¹ ≤ 1 := by
        calc ∑ u ∈ B, ((#(A.filter (adj u)) : ℝ) + 1)⁻¹
            ≤ ∑ _u ∈ B, ((#Nv : ℝ) + 1)⁻¹ := by
              refine sum_le_sum fun u hu ↦ ?_
              have hle : (#Nv : ℝ) ≤ #(A.filter (adj u)) := by exact_mod_cast hvmin u (hB_sub hu)
              exact inv_anti₀ (Nat.cast_add_one_pos #Nv) (by linarith)
          _ = (#B : ℝ) * ((#Nv : ℝ) + 1)⁻¹ := by rw [sum_const, nsmul_eq_mul]
          _ = 1 := by
              rw [hB_card, Nat.cast_add, Nat.cast_one]
              exact mul_inv_cancel₀ (Nat.cast_add_one_pos #Nv).ne'
      have hA'_le : ∑ u ∈ A', ((#(A.filter (adj u)) : ℝ) + 1)⁻¹ ≤
          ∑ u ∈ A', ((#(A'.filter (adj u)) : ℝ) + 1)⁻¹ := by
        refine sum_le_sum fun u _ ↦ ?_
        have hsub : A'.filter (adj u) ⊆ A.filter (adj u) :=
          filter_subset_filter _ sdiff_subset
        have hle : (#(A'.filter (adj u)) : ℝ) ≤ #(A.filter (adj u)) := by
          exact_mod_cast card_le_card hsub
        exact inv_anti₀ (Nat.cast_add_one_pos #(A'.filter (adj u))) (by linarith)
      rw [hsum_split, card_insert_of_notMem hv_not_S', Nat.cast_add, Nat.cast_one]
      linarith

omit [Fintype X] in
open scoped Classical in
/-- **Turán's bound** (via Caro–Wei and Cauchy–Schwarz): in a graph on `A` with edge set `E`,
there exists an independent set `S ⊆ A` with `(#A)^2 ≤ #S · (2 #E + #A)`. -/
private theorem turan_indep_bound (adj : X → X → Prop)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬adj u u) (A : Finset X) :
    ∃ S ⊆ A, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬adj u v) ∧
      (#A : ℝ) ^ 2 ≤ (#S : ℝ) * (2 * #((pairsOf A).filter
        (Sym2.lift ⟨adj, fun u v ↦ propext ⟨hsym u v, hsym v u⟩⟩)) + #A) := by
  classical
  obtain ⟨S, hSA, hSind, hScw⟩ := caro_wei adj hsym hirr A
  refine ⟨S, hSA, hSind, ?_⟩
  set E := (pairsOf A).filter (Sym2.lift ⟨adj, fun u v ↦ propext ⟨hsym u v, hsym v u⟩⟩)
  have hhandshake : ∑ v ∈ A, #(A.filter (adj v)) = 2 * #E := by
    set D := A.offDiag.filter fun ⟨u, v⟩ ↦ adj u v
    have hD1 : #D = ∑ v ∈ A, #(A.filter (adj v)) := by
      have hpart := card_eq_sum_card_fiberwise (f := fun ⟨u, _⟩ ↦ u)
        (s := D) (t := A) (fun ⟨u, v⟩ hp ↦ by
          obtain ⟨hp1, -⟩ := mem_filter.mp hp
          obtain ⟨hu, -, -⟩ := mem_offDiag.mp hp1
          exact hu)
      rw [hpart]
      refine sum_congr rfl fun v hv ↦ ?_
      refine card_bij (fun ⟨_, w⟩ _ ↦ w) (fun ⟨u, w⟩ hp ↦ ?_)
        (fun ⟨u1, w1⟩ h1 ⟨u2, w2⟩ h2 hw ↦ ?_) (fun w hw ↦ ?_)
      · obtain ⟨hp1, hvu⟩ := mem_filter.mp hp
        obtain ⟨hp2, hadj⟩ := mem_filter.mp hp1
        obtain ⟨-, hwA, -⟩ := mem_offDiag.mp hp2
        dsimp at hvu
        rw [hvu] at hadj
        exact mem_filter.mpr ⟨hwA, hadj⟩
      · obtain ⟨-, hu1⟩ := mem_filter.mp h1
        obtain ⟨-, hu2⟩ := mem_filter.mp h2
        dsimp at hu1 hu2 hw
        exact Prod.ext (hu1.trans hu2.symm) hw
      · obtain ⟨hwA, hadj⟩ := mem_filter.mp hw
        have hvw : v ≠ w := fun h ↦ hirr v (h ▸ hadj)
        exact ⟨(v, w), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hv, hwA, hvw⟩, hadj⟩,
          rfl⟩, rfl⟩
    have hD2 : #D = 2 * #E := by
      have hfib : ∀ e ∈ E, #(D.filter fun ⟨u, v⟩ ↦ s(u, v) = e) = 2 := by
        intro e he
        obtain ⟨heP, hadj⟩ := mem_filter.mp he
        obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_pairsOf.mp heP
        have hadj' : adj u v := hadj
        have heq : (D.filter fun ⟨a, b⟩ ↦ s(a, b) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [D, mem_filter, mem_offDiag, Sym2.eq_iff, mem_insert, mem_singleton,
            Prod.mk.injEq]
          constructor
          · rintro ⟨-, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hu, hv, huv⟩, hadj'⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hv, hu, huv.symm⟩, hsym _ _ hadj'⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq, card_pair]
        intro h
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact huv h1
      have hpart := card_eq_sum_card_fiberwise (f := fun ⟨u, v⟩ ↦ s(u, v))
        (s := D) (t := E) (fun ⟨u, v⟩ hp ↦ by
          obtain ⟨hp1, hadj⟩ := mem_filter.mp hp
          obtain ⟨hu, hv, huv⟩ := mem_offDiag.mp hp1
          exact mem_filter.mpr ⟨mem_pairsOf.mpr ⟨u, hu, v, hv, huv, rfl⟩, hadj⟩)
      rw [hpart, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
    omega
  have hcs := sum_mul_sq_le_sq_mul_sq A
    (fun v ↦ Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1))
    (fun v ↦ (Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1))⁻¹)
  have hL : (∑ v ∈ A, Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1) *
      (Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1))⁻¹) = (#A : ℝ) := by
    have h1 : ∀ v ∈ A, Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1) *
        (Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1))⁻¹ = 1 := fun v _ ↦
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  have hR1 : (∑ v ∈ A, (Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1)) ^ 2) =
      2 * (#E : ℝ) + (#A : ℝ) := by
    have h1 : ∀ v ∈ A, (Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1)) ^ 2 =
        (#(A.filter (adj v)) : ℝ) + 1 := fun v _ ↦ Real.sq_sqrt (by positivity)
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have hcast : (∑ v ∈ A, (#(A.filter (adj v)) : ℝ)) = 2 * (#E : ℝ) := by
      exact_mod_cast hhandshake
    rw [hcast]
  have hR2 : (∑ v ∈ A, ((Real.sqrt ((#(A.filter (adj v)) : ℝ) + 1))⁻¹) ^ 2) =
      ∑ v ∈ A, ((#(A.filter (adj v)) : ℝ) + 1)⁻¹ := by
    refine sum_congr rfl fun v _ ↦ ?_
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [hL, hR1, hR2] at hcs
  have hnonneg : (0 : ℝ) ≤ 2 * (#E : ℝ) + (#A : ℝ) := by positivity
  nlinarith

end Turan

/-! ### Lower bound: maximal twin-free subset, Case 1, and Case 2 -/

section LowerBound

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem exists_maximal_twin_free {d : X → X → ℝ} (h : IsOneTwo d) (U : Finset X) :
    ∃ X₁ ⊆ U, (∀ u ∈ X₁, ∀ v ∈ X₁, ¬IsTwin d u v) ∧
      ∀ y ∈ U, y ∉ X₁ → ∃ x ∈ X₁, IsTwin d y x := by
  classical
  let P : Finset X → Prop := fun A ↦ ∀ u ∈ A, ∀ v ∈ A, ¬IsTwin d u v
  set ℱ := U.powerset.filter P
  have hne : ℱ.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ hu ↦ absurd hu (notMem_empty _)⟩⟩
  obtain ⟨X₁, hX₁ℱ, hmax⟩ := ℱ.exists_max_image card hne
  obtain ⟨hX₁U, htf⟩ := mem_filter.mp hX₁ℱ
  refine ⟨X₁, mem_powerset.mp hX₁U, htf, fun y hyU hy ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hins : insert y X₁ ∈ ℱ := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hyU (mem_powerset.mp hX₁U)),
      fun u hu v hv ht ↦ ?_⟩
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact h.ne_of_isTwin ht rfl
    · exact hno v hv' ht
    · exact hno u hu' (h.isTwin_symm ht)
    · exact htf u hu' v hv' ht
  have hle := hmax (insert y X₁) hins
  rw [card_insert_of_notMem hy] at hle
  omega

/-- Two distinct pairs in a common line fiber `F` of a twin-free set `X₁` with the same distance
(`1` or `2`) must be disjoint; pairs of different distances must intersect. When `#F ≥ 5`, all
pairs in `F` therefore have the same distance and are pairwise disjoint. -/
private theorem case1_same_dist_and_disjoint {d : X → X → ℝ} (h : IsOneTwo d)
    {X₁ : Finset X} (htf : ∀ u ∈ X₁, ∀ v ∈ X₁, ¬IsTwin d u v)
    {F : Finset (Sym2 X)} (hFsub : F ⊆ pairsOf X₁) {L₀ : Finset X}
    (hFline : ∀ e ∈ F, sym2Line h.isMetric e = L₀) (hF5 : 5 ≤ #F) :
    ((∀ e ∈ F, sym2Dist h.isMetric e = 1) ∨ (∀ e ∈ F, sym2Dist h.isMetric e = 2)) ∧
      ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ∀ x, ¬(x ∈ e₁ ∧ x ∈ e₂) := by
  classical
  have hdisj_same : ∀ c : ℝ, (c = 1 ∨ c = 2) →
      ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
        sym2Dist h.isMetric e₁ = c → sym2Dist h.isMetric e₂ = c →
        ∀ x, ¬(x ∈ e₁ ∧ x ∈ e₂) := by
    intro c hc e₁ he1 e₂ he2 hne hd1 hd2 x ⟨hx1, hx2⟩
    obtain ⟨u₁, hu1, v₁, hv1, huv1, rfl⟩ := mem_pairsOf.mp (hFsub he1)
    obtain ⟨u₂, hu2, v₂, hv2, huv2, rfl⟩ := mem_pairsOf.mp (hFsub he2)
    have hL : mline d u₁ v₁ = mline d u₂ v₂ := (hFline _ he1).trans (hFline _ he2).symm
    have hpair : ∀ a b : X, a ∈ X₁ → b ∈ X₁ → a ≠ b → d a b = c →
        ∀ w ∈ X₁, w ≠ a → w ≠ b → d b w = c → mline d a b = mline d b w → False := by
      intro a b ha hb hab hdab w hw hwa hwb hdbw hLeq
      rcases hc with rfl | rfl
      · exact lemma_2_iv h hab hwa.symm hwb.symm hdab hdbw (htf a ha w hw) hLeq
      · exact lemma_2_vi h hab hwa.symm hwb.symm hdab hdbw hLeq
    have hd1' : d u₁ v₁ = c := hd1
    have hd2' : d u₂ v₂ = c := hd2
    rcases Sym2.mem_iff.mp hx1 with hxu1 | hxv1 <;> rcases Sym2.mem_iff.mp hx2 with hxu2 | hxv2
    · have hu12 : u₁ = u₂ := hxu1.symm.trans hxu2
      subst hu12
      have hv12 : v₁ ≠ v₂ := fun e ↦ hne (by rw [e])
      exact hpair v₁ u₁ hv1 hu1 huv1.symm (by rw [h.symm, hd1']) v₂ hv2 hv12.symm huv2.symm hd2'
        (by rw [mline_comm h.isMetric v₁ u₁]; exact hL)
    · have hu1v2 : u₁ = v₂ := hxu1.symm.trans hxv2
      subst hu1v2
      have hv1u2 : v₁ ≠ u₂ := fun e ↦ hne (by rw [e, Sym2.eq_swap])
      exact hpair v₁ u₁ hv1 hu1 huv1.symm (by rw [h.symm, hd1']) u₂ hu2 hv1u2.symm huv2
        (by rw [h.symm, hd2'])
        (by rw [mline_comm h.isMetric v₁ u₁, mline_comm h.isMetric u₁ u₂]; exact hL)
    · have hv1u2 : v₁ = u₂ := hxv1.symm.trans hxu2
      subst hv1u2
      have hu1v2 : u₁ ≠ v₂ := fun e ↦ hne (by rw [e, Sym2.eq_swap])
      exact hpair u₁ v₁ hu1 hv1 huv1 hd1' v₂ hv2 hu1v2.symm huv2.symm hd2' hL
    · have hv12 : v₁ = v₂ := hxv1.symm.trans hxv2
      subst hv12
      have hu1u2 : u₁ ≠ u₂ := fun e ↦ hne (by rw [e])
      exact hpair u₁ v₁ hu1 hv1 huv1 hd1' u₂ hu2 hu1u2.symm huv2 (by rw [h.symm, hd2'])
        (by rw [mline_comm h.isMetric v₁ u₂]; exact hL)
  have hmeet_diff : ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      sym2Dist h.isMetric e₁ = 1 → sym2Dist h.isMetric e₂ = 2 →
      ∃ x, x ∈ e₁ ∧ x ∈ e₂ := by
    intro e₁ he1 e₂ he2 hd1 hd2
    by_contra hno
    push Not at hno
    obtain ⟨u₁, -, v₁, -, huv1, rfl⟩ := mem_pairsOf.mp (hFsub he1)
    obtain ⟨u₂, -, v₂, -, huv2, rfl⟩ := mem_pairsOf.mp (hFsub he2)
    have h13 : u₁ ≠ u₂ := fun e ↦ hno u₁ (Sym2.mem_mk_left _ _) (e ▸ Sym2.mem_mk_left _ _)
    have h14 : u₁ ≠ v₂ := fun e ↦ hno u₁ (Sym2.mem_mk_left _ _) (e ▸ Sym2.mem_mk_right _ _)
    have h23 : v₁ ≠ u₂ := fun e ↦ hno v₁ (Sym2.mem_mk_right _ _) (e ▸ Sym2.mem_mk_left _ _)
    have h24 : v₁ ≠ v₂ := fun e ↦ hno v₁ (Sym2.mem_mk_right _ _) (e ▸ Sym2.mem_mk_right _ _)
    exact lemma_2_ii h huv1 h13 h14 h23 h24 huv2 hd1 hd2 ((hFline _ he1).trans (hFline _ he2).symm)
  set F₁ := F.filter (sym2Dist h.isMetric · = 1)
  set F₂ := F.filter (sym2Dist h.isMetric · = 2)
  have hpart : F = F₁ ∪ F₂ := by
    ext e
    simp only [F₁, F₂, mem_union, mem_filter]
    constructor
    · intro he
      obtain ⟨u, -, v, -, huv, rfl⟩ := mem_pairsOf.mp (hFsub he)
      rcases h.one_or_two u v huv with h1 | h2
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h2⟩
    · rintro (⟨he, -⟩ | ⟨he, -⟩) <;> exact he
  have hF_le_sum : #F ≤ #F₁ + #F₂ := by
    rw [hpart]; exact card_union_le F₁ F₂
  have hcard_le_two : ∀ G : Finset (Sym2 X), G ⊆ F →
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → ∀ x, ¬(x ∈ e₁ ∧ x ∈ e₂)) →
      ∀ a b : X, (∀ e ∈ G, a ∈ e ∨ b ∈ e) → #G ≤ 2 := by
    intro G _ hdisj a b hcov
    have hsub : G ⊆ G.filter (a ∈ ·) ∪ G.filter (b ∈ ·) := by
      intro e he
      rcases hcov e he with ha | hb
      · exact mem_union_left _ (mem_filter.mpr ⟨he, ha⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, hb⟩)
    have h1 : #(G.filter (a ∈ ·)) ≤ 1 := card_le_one.mpr fun e₁ h1 e₂ h2 ↦ by
      by_contra hne
      obtain ⟨he1, ha1⟩ := mem_filter.mp h1
      obtain ⟨he2, ha2⟩ := mem_filter.mp h2
      exact hdisj e₁ he1 e₂ he2 hne a ⟨ha1, ha2⟩
    have h2 : #(G.filter (b ∈ ·)) ≤ 1 := card_le_one.mpr fun e₁ h1 e₂ h2 ↦ by
      by_contra hne
      obtain ⟨he1, hb1⟩ := mem_filter.mp h1
      obtain ⟨he2, hb2⟩ := mem_filter.mp h2
      exact hdisj e₁ he1 e₂ he2 hne b ⟨hb1, hb2⟩
    calc #G ≤ #(G.filter (a ∈ ·) ∪ G.filter (b ∈ ·)) := card_le_card hsub
      _ ≤ #(G.filter (a ∈ ·)) + #(G.filter (b ∈ ·)) := card_union_le _ _
      _ ≤ 2 := by omega
  rcases F₁.eq_empty_or_nonempty with h1e | ⟨e₁, he1⟩
  · have hF2 : ∀ e ∈ F, sym2Dist h.isMetric e = 2 := by
      intro e he
      rw [hpart, h1e, empty_union] at he
      obtain ⟨-, hd⟩ := mem_filter.mp he
      exact hd
    exact ⟨Or.inr hF2, fun a ha b hb hne ↦ hdisj_same 2 (Or.inr rfl) a ha b hb hne (hF2 a ha)
      (hF2 b hb)⟩
  · rcases F₂.eq_empty_or_nonempty with h2e | ⟨e₂, he2⟩
    · have hF1 : ∀ e ∈ F, sym2Dist h.isMetric e = 1 := by
        intro e he
        rw [hpart, h2e, union_empty] at he
        obtain ⟨-, hd⟩ := mem_filter.mp he
        exact hd
      exact ⟨Or.inl hF1, fun a ha b hb hne ↦ hdisj_same 1 (Or.inl rfl) a ha b hb hne (hF1 a ha)
        (hF1 b hb)⟩
    · obtain ⟨he1F, hd1⟩ := mem_filter.mp he1
      obtain ⟨he2F, hd2⟩ := mem_filter.mp he2
      obtain ⟨a₁, -, b₁, -, -, rfl⟩ := mem_pairsOf.mp (hFsub he1F)
      obtain ⟨a₂, -, b₂, -, -, rfl⟩ := mem_pairsOf.mp (hFsub he2F)
      have hc1 : #F₁ ≤ 2 := hcard_le_two F₁ (filter_subset _ _)
        (fun x hx y hy hne ↦ by
          obtain ⟨hxF, hdx⟩ := mem_filter.mp hx
          obtain ⟨hyF, hdy⟩ := mem_filter.mp hy
          exact hdisj_same 1 (Or.inl rfl) x hxF y hyF hne hdx hdy)
        a₂ b₂ (fun e he ↦ by
          obtain ⟨heF, hde⟩ := mem_filter.mp he
          obtain ⟨x, hx1, hx2⟩ := hmeet_diff e heF _ he2F hde hd2
          rcases Sym2.mem_iff.mp hx2 with rfl | rfl
          · exact Or.inl hx1
          · exact Or.inr hx1)
      have hc2 : #F₂ ≤ 2 := hcard_le_two F₂ (filter_subset _ _)
        (fun x hx y hy hne ↦ by
          obtain ⟨hxF, hdx⟩ := mem_filter.mp hx
          obtain ⟨hyF, hdy⟩ := mem_filter.mp hy
          exact hdisj_same 2 (Or.inr rfl) x hxF y hyF hne hdx hdy)
        a₁ b₁ (fun e he ↦ by
          obtain ⟨heF, hde⟩ := mem_filter.mp he
          obtain ⟨x, hx1, hx2⟩ := hmeet_diff _ he1F e heF hd1 hde
          rcases Sym2.mem_iff.mp hx1 with rfl | rfl
          · exact Or.inl hx2
          · exact Or.inr hx2)
      omega

/-- Subcase 1.1: if `F` consists of pairwise disjoint distance-`1` pairs sharing a common line,
every pair of distinct `e₁, e₂ ∈ F` determines a line containing `e₁, e₂` and no other `e₃ ∈ F`. -/
private theorem case1_subcase1_sep {d : X → X → ℝ} (h : IsOneTwo d)
    {X₁ : Finset X} {F : Finset (Sym2 X)} (hFsub : F ⊆ pairsOf X₁) {L₀ : Finset X}
    (hFline : ∀ e ∈ F, sym2Line h.isMetric e = L₀)
    (hFdist : ∀ e ∈ F, sym2Dist h.isMetric e = 1)
    (hFdisj : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ∀ x, ¬(x ∈ e₁ ∧ x ∈ e₂))
    {e₁ e₂ : Sym2 X} (he1 : e₁ ∈ F) (he2 : e₂ ∈ F) (hne : e₁ ≠ e₂) :
    ∃ L ∈ lines (metricE d), ∀ e₃ ∈ F, (∀ x ∈ e₃, x ∈ L) ↔ e₃ = e₁ ∨ e₃ = e₂ := by
  obtain ⟨u₁, -, v₁, -, huv1, rfl⟩ := mem_pairsOf.mp (hFsub he1)
  obtain ⟨u₂, -, v₂, -, huv2, rfl⟩ := mem_pairsOf.mp (hFsub he2)
  have hd1 : d u₁ v₁ = 1 := hFdist _ he1
  have hd2 : d u₂ v₂ = 1 := hFdist _ he2
  have h1u2 : u₁ ≠ u₂ := fun e ↦
    hFdisj _ he1 _ he2 hne u₁ ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
  have h1v2 : u₁ ≠ v₂ := fun e ↦
    hFdisj _ he1 _ he2 hne u₁ ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩
  have hv1u2 : v₁ ≠ u₂ := fun e ↦
    hFdisj _ he1 _ he2 hne v₁ ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_left _ _⟩
  have hv1v2 : v₁ ≠ v₂ := fun e ↦
    hFdisj _ he1 _ he2 hne v₁ ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_right _ _⟩
  have hu1_mem : u₁ ∈ mline d u₂ v₂ := by
    have : mline d u₁ v₁ = mline d u₂ v₂ := (hFline _ he1).trans (hFline _ he2).symm
    exact this ▸ left_mem_mline d u₁ v₁
  rw [mem_mline_iff_of_isOneTwo h huv2 h1u2 h1v2, hd2] at hu1_mem
  have hpick : ∃ x y, s(u₂, v₂) = s(x, y) ∧ u₁ ≠ x ∧ u₁ ≠ y ∧ v₁ ≠ x ∧ v₁ ≠ y ∧
      x ≠ y ∧ d u₁ x = 2 ∧ d u₁ y = 1 := by
    rcases h.one_or_two u₂ u₁ h1u2.symm with hdu | hdu
    · refine ⟨v₂, u₂, Sym2.eq_swap, h1v2, h1u2, hv1v2, hv1u2, huv2.symm, ?_, ?_⟩
      · rw [h.symm]; linarith
      · rw [h.symm]; exact hdu
    · refine ⟨u₂, v₂, rfl, h1u2, h1v2, hv1u2, hv1v2, huv2, ?_, ?_⟩
      · rw [h.symm]; exact hdu
      · rw [h.symm]; linarith
  obtain ⟨x, y, hxy_eq, hu1x, hu1y, hv1x, hv1y, hxy, hdu1x, hdu1y⟩ := hpick
  have hx_mem : x ∈ mline d u₁ v₁ := by
    have : mline d x y = mline d u₁ v₁ := by
      have : sym2Line h.isMetric s(x, y) = sym2Line h.isMetric s(u₁, v₁) := by
        rw [← hxy_eq, hFline _ he2, hFline _ he1]
      exact this
    exact this ▸ left_mem_mline d x y
  rw [mem_mline_iff_of_isOneTwo h huv1 hu1x.symm hv1x.symm, hd1, hdu1x] at hx_mem
  have hdv1x : d v₁ x = 1 := by linarith
  have hdxy : d x y = 1 := by
    have : sym2Dist h.isMetric s(x, y) = 1 := hxy_eq ▸ hd2
    exact this
  refine ⟨mline d u₁ x, mline_mem_lines hu1x, fun e₃ he3 ↦ ?_⟩
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨hne1, hne2⟩ := hnot
    obtain ⟨u₃, -, v₃, -, huv3, rfl⟩ := mem_pairsOf.mp (hFsub he3)
    have hd3 : d u₃ v₃ = 1 := hFdist _ he3
    have hxu3 : x ≠ u₃ := fun e ↦ hFdisj _ he2 _ he3 hne2.symm x
      ⟨hxy_eq ▸ Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
    have hxv3 : x ≠ v₃ := fun e ↦ hFdisj _ he2 _ he3 hne2.symm x
      ⟨hxy_eq ▸ Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩
    have hu1u3 : u₁ ≠ u₃ := fun e ↦ hFdisj _ he1 _ he3 hne1.symm u₁
      ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
    have hu1v3 : u₁ ≠ v₃ := fun e ↦ hFdisj _ he1 _ he3 hne1.symm u₁
      ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩
    have hx_in3 : x ∈ mline d u₃ v₃ := by
      have : mline d x y = mline d u₃ v₃ := by
        have : sym2Line h.isMetric s(x, y) = sym2Line h.isMetric s(u₃, v₃) := by
          rw [← hxy_eq, hFline _ he2, hFline _ he3]
        exact this
      exact this ▸ left_mem_mline d x y
    rw [mem_mline_iff_of_isOneTwo h huv3 hxu3 hxv3, hd3] at hx_in3
    have hu3L := hall u₃ (Sym2.mem_mk_left _ _)
    have hv3L := hall v₃ (Sym2.mem_mk_right _ _)
    rw [mem_mline_iff_of_isOneTwo h hu1x hu1u3.symm hxu3.symm, hdu1x] at hu3L
    rw [mem_mline_iff_of_isOneTwo h hu1x hu1v3.symm hxv3.symm, hdu1x] at hv3L
    have := h.one_le hu1u3; have := h.one_le hu1v3
    rw [h.symm u₃ x, h.symm v₃ x] at hx_in3
    linarith
  · rintro (rfl | rfl)
    · intro z hz
      rcases Sym2.mem_iff.mp hz with hzu | hzv
      · rw [hzu]; exact left_mem_mline d u₁ x
      · rw [hzv, mem_mline_iff_of_isOneTwo h hu1x huv1.symm hv1x, hdu1x, hd1, h.symm x v₁, hdv1x]
        norm_num
    · intro z hz
      rw [hxy_eq] at hz
      rcases Sym2.mem_iff.mp hz with hzx | hzy
      · rw [hzx]; exact right_mem_mline d u₁ x
      · rw [hzy, mem_mline_iff_of_isOneTwo h hu1x hu1y.symm hxy.symm, hdu1x, hdu1y, hdxy]
        norm_num

/-- Subcase 1.2: if `F` consists of pairwise disjoint distance-`2` pairs sharing a common line,
every pair of distinct `e₁, e₂ ∈ F` determines a line containing `e₁, e₂` and no other `e₃ ∈ F`. -/
private theorem case1_subcase2_sep {d : X → X → ℝ} (h : IsOneTwo d)
    {X₁ : Finset X} {F : Finset (Sym2 X)} (hFsub : F ⊆ pairsOf X₁) {L₀ : Finset X}
    (hFline : ∀ e ∈ F, sym2Line h.isMetric e = L₀)
    (hFdist : ∀ e ∈ F, sym2Dist h.isMetric e = 2)
    (hFdisj : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ∀ x, ¬(x ∈ e₁ ∧ x ∈ e₂))
    {e₁ e₂ : Sym2 X} (he1 : e₁ ∈ F) (he2 : e₂ ∈ F) (hne : e₁ ≠ e₂) :
    ∃ L ∈ lines (metricE d), ∀ e₃ ∈ F, (∀ x ∈ e₃, x ∈ L) ↔ e₃ = e₁ ∨ e₃ = e₂ := by
  have hcross1 : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ p ∈ a, ∀ q ∈ b, d p q = 1 := by
    intro a ha b hb hab p hp q hq
    obtain ⟨ua, -, va, -, huva, rfl⟩ := mem_pairsOf.mp (hFsub ha)
    obtain ⟨ub, -, vb, -, huvb, rfl⟩ := mem_pairsOf.mp (hFsub hb)
    have hpL : p ∈ mline d ub vb := by
      have : mline d ua va = mline d ub vb := (hFline _ ha).trans (hFline _ hb).symm
      rcases Sym2.mem_iff.mp hp with hpua | hpva
      · rw [hpua]; exact this ▸ left_mem_mline d ua va
      · rw [hpva]; exact this ▸ right_mem_mline d ua va
    have hpub : p ≠ ub := fun e ↦ hFdisj _ ha _ hb hab p ⟨hp, e ▸ Sym2.mem_mk_left _ _⟩
    have hpvb : p ≠ vb := fun e ↦ hFdisj _ ha _ hb hab p ⟨hp, e ▸ Sym2.mem_mk_right _ _⟩
    have hdb : d ub vb = 2 := hFdist _ hb
    rw [mem_mline_iff_of_isOneTwo h huvb hpub hpvb, hdb] at hpL
    have := h.one_le hpub.symm; have := h.one_le hpvb.symm
    rcases Sym2.mem_iff.mp hq with rfl | rfl
    · rw [h.symm]; linarith
    · rw [h.symm]; linarith
  obtain ⟨u₁, -, v₁, -, huv1, rfl⟩ := mem_pairsOf.mp (hFsub he1)
  obtain ⟨u₂, -, v₂, -, huv2, rfl⟩ := mem_pairsOf.mp (hFsub he2)
  have hu1u2 : u₁ ≠ u₂ := fun e ↦ hFdisj _ he1 _ he2 hne u₁
    ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
  have hv1u2 : v₁ ≠ u₂ := fun e ↦ hFdisj _ he1 _ he2 hne v₁
    ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_left _ _⟩
  have hu1v2 : u₁ ≠ v₂ := fun e ↦ hFdisj _ he1 _ he2 hne u₁
    ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩
  have d12 : d u₁ u₂ = 1 :=
    hcross1 _ he1 _ he2 hne u₁ (Sym2.mem_mk_left _ _) u₂ (Sym2.mem_mk_left _ _)
  refine ⟨mline d u₁ u₂, mline_mem_lines hu1u2, fun e₃ he3 ↦ ?_⟩
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨hne1, hne2⟩ := hnot
    obtain ⟨u₃, -, v₃, -, -, rfl⟩ := mem_pairsOf.mp (hFsub he3)
    have hu3u1 : u₃ ≠ u₁ := fun e ↦ hFdisj _ he1 _ he3 hne1.symm u₁
      ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
    have hu3u2 : u₃ ≠ u₂ := fun e ↦ hFdisj _ he2 _ he3 hne2.symm u₂
      ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
    have hu3L := hall u₃ (Sym2.mem_mk_left _ _)
    rw [mem_mline_iff_of_isOneTwo h hu1u2 hu3u1 hu3u2, d12,
      hcross1 _ he1 _ he3 hne1.symm u₁ (Sym2.mem_mk_left _ _) u₃ (Sym2.mem_mk_left _ _),
      hcross1 _ he2 _ he3 hne2.symm u₂ (Sym2.mem_mk_left _ _) u₃ (Sym2.mem_mk_left _ _)] at hu3L
    norm_num at hu3L
  · rintro (rfl | rfl)
    · intro z hz
      have hd1 : d u₁ v₁ = 2 := hFdist _ he1
      rcases Sym2.mem_iff.mp hz with hzu | hzv
      · rw [hzu]; exact left_mem_mline d u₁ u₂
      · rw [hzv, mem_mline_iff_of_isOneTwo h hu1u2 huv1.symm hv1u2, d12, hd1,
          hcross1 _ he2 _ he1 hne.symm u₂ (Sym2.mem_mk_left _ _) v₁ (Sym2.mem_mk_right _ _)]
        norm_num
    · intro z hz
      have hd2 : d u₂ v₂ = 2 := hFdist _ he2
      rcases Sym2.mem_iff.mp hz with hzu | hzv
      · rw [hzu]; exact right_mem_mline d u₁ u₂
      · rw [hzv, mem_mline_iff_of_isOneTwo h hu1u2 hu1v2.symm huv2.symm, d12, hd2,
          hcross1 _ he1 _ he2 hne u₁ (Sym2.mem_mk_left _ _) v₂ (Sym2.mem_mk_right _ _)]
        norm_num

/-- In Case 1, if a line fiber `F ⊆ pairsOf X₁` has size `s ≥ 5`, then `s (s - 1) / 2 ≤ N`. -/
private theorem case1_fiber_lines_bound {d : X → X → ℝ} (h : IsOneTwo d)
    {X₁ : Finset X} (htf : ∀ u ∈ X₁, ∀ v ∈ X₁, ¬IsTwin d u v)
    {F : Finset (Sym2 X)} (hFsub : F ⊆ pairsOf X₁) {L₀ : Finset X}
    (hFline : ∀ e ∈ F, sym2Line h.isMetric e = L₀) (hF5 : 5 ≤ #F) :
    (#F : ℝ) * (#F - 1) / 2 ≤ numLines (metricE d) := by
  obtain ⟨hdist, hdisj⟩ := case1_same_dist_and_disjoint h htf hFsub hFline hF5
  have hsep : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
      ∃ L ∈ lines (metricE d), ∀ e₃ ∈ F, (∀ x ∈ e₃, x ∈ L) ↔ e₃ = e₁ ∨ e₃ = e₂ := by
    intro e₁ he1 e₂ he2 hne
    rcases hdist with hd1 | hd2
    · exact case1_subcase1_sep h hFsub hFline hd1 hdisj he1 he2 hne
    · exact case1_subcase2_sep h hFsub hFline hd2 hdisj he1 he2 hne
  classical
  let φ : Sym2 X × Sym2 X → Finset X := fun ⟨e₁, e₂⟩ ↦
    if hcond : e₁ ∈ F ∧ e₂ ∈ F ∧ e₁ ≠ e₂ then
      let ⟨he1, he2, hne⟩ := hcond
      (hsep e₁ he1 e₂ he2 hne).choose
    else ∅
  have hφ_spec : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
      φ (e₁, e₂) ∈ lines (metricE d) ∧
        ∀ e₃ ∈ F, (∀ x ∈ e₃, x ∈ φ (e₁, e₂)) ↔ e₃ = e₁ ∨ e₃ = e₂ := by
    intro e₁ he1 e₂ he2 hne
    dsimp only [φ]
    rw [dite_eq_left_of_eq_true (eq_true ⟨he1, he2, hne⟩)]
    exact (hsep e₁ he1 e₂ he2 hne).choose_spec
  set B := F.offDiag.image φ
  have hB_sub : B ⊆ lines (metricE d) := by
    intro L hL
    obtain ⟨⟨e₁, e₂⟩, hp, rfl⟩ := mem_image.mp hL
    obtain ⟨he1, he2, hne⟩ := mem_offDiag.mp hp
    obtain ⟨hmem, -⟩ := hφ_spec e₁ he1 e₂ he2 hne
    exact hmem
  have hoff_le : #F.offDiag ≤ 2 * #B := by
    refine card_le_mul_card_image _ 2 fun L hL ↦ ?_
    obtain ⟨⟨e₁, e₂⟩, hp, rfl⟩ := mem_image.mp hL
    obtain ⟨he1, he2, hne⟩ := mem_offDiag.mp hp
    obtain ⟨-, hspec1⟩ := hφ_spec e₁ he1 e₂ he2 hne
    refine (card_le_card (t := {(e₁, e₂), (e₂, e₁)}) ?_).trans card_le_two
    intro ⟨a, b⟩ hq
    obtain ⟨hq1, hqL⟩ := mem_filter.mp hq
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hq1
    obtain ⟨-, hspec2⟩ := hφ_spec a ha b hb hab
    have ha' : a = e₁ ∨ a = e₂ := (hspec1 a ha).mp (hqL ▸ (hspec2 a ha).mpr (Or.inl rfl))
    have hb' : b = e₁ ∨ b = e₂ := (hspec1 b hb).mp (hqL ▸ (hspec2 b hb).mpr (Or.inr rfl))
    rw [mem_insert, mem_singleton]
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hab
  have hB_le : #B ≤ numLines (metricE d) := by rw [numLines_def]; exact card_le_card hB_sub
  have hnat : #F * #F - #F ≤ 2 * numLines (metricE d) := by
    rw [← offDiag_card F]; omega
  have hle : #F ≤ #F * #F := Nat.le_mul_self #F
  have hreal : (#F : ℝ) * #F - #F ≤ 2 * numLines (metricE d) := by
    have : ((#F * #F - #F : ℕ) : ℝ) = (#F : ℝ) * #F - #F := by push_cast [hle]; ring
    rw [← this]
    exact_mod_cast hnat
  linarith

/-- **Case 1** (`|X₁| ≥ n / 2`): for `n ≥ 16`, `N ≥ 2^{-7/3} n^{4/3} - n^{2/3}`. -/
private theorem case1_lower_bound {d : X → X → ℝ} (h : IsOneTwo d)
    {X₁ : Finset X} (htf : ∀ u ∈ X₁, ∀ v ∈ X₁, ¬IsTwin d u v)
    (hn16 : 16 ≤ Fintype.card X) (hX1 : Fintype.card X ≤ 2 * #X₁) :
    (2 : ℝ) ^ (-(7 : ℝ) / 3) * (Fintype.card X : ℝ) ^ ((4 : ℝ) / 3) -
        (Fintype.card X : ℝ) ^ ((2 : ℝ) / 3) ≤ numLines (metricE d) := by
  set n : ℝ := (Fintype.card X : ℝ) with hn_def
  have hn0 : 0 < n := by rw [hn_def]; exact_mod_cast (show 0 < Fintype.card X by omega)
  have hn16' : (16 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn16
  have hX1_ge : n / 2 ≤ (#X₁ : ℝ) := by
    have : n ≤ 2 * (#X₁ : ℝ) := by rw [hn_def]; exact_mod_cast hX1
    linarith
  have hX1_2 : 2 ≤ #X₁ := by omega
  set P := pairsOf X₁
  have hPne : P.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < #X₁)
    exact ⟨s(u, v), mem_pairsOf.mpr ⟨u, hu, v, hv, huv, rfl⟩⟩
  set A := P.image (sym2Line h.isMetric)
  obtain ⟨L₀, hL₀A, hL₀max⟩ := A.exists_max_image
    (fun L ↦ #(P.filter (sym2Line h.isMetric · = L))) (hPne.image _)
  set F := P.filter (sym2Line h.isMetric · = L₀)
  set s := #F
  have hA_sub : A ⊆ lines (metricE d) := by
    intro L hL
    obtain ⟨e, he, rfl⟩ := mem_image.mp hL
    exact sym2Line_mem_lines h.isMetric he
  have hP_le : #P ≤ s * numLines (metricE d) := by
    have h1 := card_le_mul_card_image P s fun L hL ↦ hL₀max L hL
    have h2 : #A ≤ numLines (metricE d) := by rw [numLines_def]; exact card_le_card hA_sub
    exact h1.trans (Nat.mul_le_mul_left s h2)
  have hP_card : (#X₁ : ℝ) * (#X₁ - 1) / 2 ≤ s * numLines (metricE d) := by
    have hc := card_pairsOf X₁
    have hle : #X₁ ≤ #X₁ * #X₁ := Nat.le_mul_self #X₁
    have hcast : (#X₁ : ℝ) * #X₁ - #X₁ = 2 * (#P : ℝ) := by
      have : ((#X₁ * #X₁ - #X₁ : ℕ) : ℝ) = (#X₁ : ℝ) * #X₁ - #X₁ := by push_cast [hle]; ring
      rw [← this, ← hc]
      push_cast
      rfl
    have hP_le' : (#P : ℝ) ≤ s * numLines (metricE d) := by exact_mod_cast hP_le
    linarith
  set s₀ : ℝ := (n / 2) ^ ((2 : ℝ) / 3) with hs₀_def
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₀_sq : s₀ ^ 2 / 2 = (2 : ℝ) ^ (-(7 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) := by
    have hpow : s₀ ^ 2 = (n / 2) ^ ((4 : ℝ) / 3) := by
      rw [hs₀_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow, Real.div_rpow hn0.le (by norm_num), div_div]
    have e2 : (2 : ℝ) ^ ((4 : ℝ) / 3) * 2 = ((2 : ℝ) ^ (-(7 : ℝ) / 3))⁻¹ := by
      rw [show -(7 : ℝ) / 3 = -((7 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num), inv_inv]
      calc (2 : ℝ) ^ ((4 : ℝ) / 3) * 2 = (2 : ℝ) ^ ((4 : ℝ) / 3) * (2 : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ ((7 : ℝ) / 3) := by rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [e2, div_inv_eq_mul, mul_comm]
  have hs₀_le_n23 : s₀ ≤ n ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rcases le_or_gt (s : ℝ) s₀ with hle | hgt
  · have hN0 : (0 : ℝ) ≤ numLines (metricE d) := Nat.cast_nonneg _
    have h1 : (n / 2) * (n / 2 - 1) / 2 ≤ s₀ * numLines (metricE d) := by
      have hprod : (n / 2) * (n / 2 - 1) / 2 ≤ (#X₁ : ℝ) * (#X₁ - 1) / 2 := by nlinarith
      have hmul : (s : ℝ) * numLines (metricE d) ≤ s₀ * numLines (metricE d) :=
        mul_le_mul_of_nonneg_right hle hN0
      linarith
    have hdiv : ((n / 2) * (n / 2 - 1) / 2) / s₀ ≤ numLines (metricE d) :=
      (div_le_iff₀ hs₀_pos).mpr (by linarith)
    have hs₀_cube : s₀ * (n / 2) ^ ((4 : ℝ) / 3) = (n / 2) ^ 2 := by
      rw [hs₀_def, ← Real.rpow_add (by positivity),
        show (2 : ℝ) / 3 + 4 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hquot : (n / 2) ^ 2 / (2 * s₀) = (2 : ℝ) ^ (-(7 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) := by
      rw [← hs₀_sq, div_eq_iff (by positivity)]
      have h3 : s₀ ^ 2 / 2 * (2 * s₀) = s₀ ^ 3 := by ring
      rw [h3, hs₀_def, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have herr : (n / 2) / (2 * s₀) ≤ n ^ ((2 : ℝ) / 3) := by
      rw [div_le_iff₀ (by positivity)]
      have h1' : (n / 2) ^ ((1 : ℝ) / 3) ≤ s₀ := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2' : n / 2 ≤ s₀ * s₀ := by
        have h3 : (n / 2) ^ ((1 : ℝ) / 3) * s₀ = n / 2 := by
          rw [hs₀_def, ← Real.rpow_add (by positivity)]
          norm_num
        nlinarith
      nlinarith
    have hsplit : ((n / 2) * (n / 2 - 1) / 2) / s₀ =
        (n / 2) ^ 2 / (2 * s₀) - (n / 2) / (2 * s₀) := by ring
    linarith
  · have hs₀_ge4 : (4 : ℝ) ≤ s₀ := by
      calc (4 : ℝ) = (8 : ℝ) ^ ((2 : ℝ) / 3) := by
            have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ s₀ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hs5 : 5 ≤ s := by
      by_contra hlt
      have : (s : ℝ) ≤ 4 := by exact_mod_cast (show s ≤ 4 by omega)
      linarith
    have hfib := case1_fiber_lines_bound h htf (filter_subset _ _)
      (fun e he ↦ by obtain ⟨-, hL⟩ := mem_filter.mp he; exact hL) hs5
    have hmono : s₀ * (s₀ - 1) / 2 ≤ (s : ℝ) * (s - 1) / 2 := by nlinarith
    have : s₀ * (s₀ - 1) / 2 = s₀ ^ 2 / 2 - s₀ / 2 := by ring
    linarith

/-- In Case 2, every vertex of `X₂` has a twin outside `X₂`. With `S ⊆ X₂` a clique of
distance `1`, `E₁ = pairsOf S`, and `E₂ = {e ∈ pairsOf X₂ | dist e = 2}`, `sym2Line` is
injective on `E₁ ∪ E₂` and `E₁, E₂` are disjoint, so `#E₁ + #E₂ ≤ N`. -/
private theorem case2_lines_bound {d : X → X → ℝ} (h : IsOneTwo d)
    {X₂ S : Finset X} (hSX2 : S ⊆ X₂)
    (htwin : ∀ v ∈ X₂, ∃ z, z ∉ X₂ ∧ IsTwin d v z)
    (hS1 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d u v = 1) :
    #(pairsOf S) + #((pairsOf X₂).filter (sym2Dist h.isMetric · = 2)) ≤
      numLines (metricE d) := by
  classical
  set E₁ := pairsOf S
  set E₂ := (pairsOf X₂).filter (sym2Dist h.isMetric · = 2)
  have hdisj : Disjoint E₁ E₂ := by
    rw [disjoint_left]
    intro e he1 he2
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_pairsOf.mp he1
    obtain ⟨-, hd2⟩ := mem_filter.mp he2
    have h1 : d u v = 1 := hS1 u hu v hv huv
    have h2 : d u v = 2 := hd2
    linarith
  have hsub : (E₁ ∪ E₂).image (sym2Line h.isMetric) ⊆ lines (metricE d) := by
    intro L hL
    obtain ⟨e, he, rfl⟩ := mem_image.mp hL
    rcases mem_union.mp he with he1 | he2
    · exact sym2Line_mem_lines h.isMetric he1
    · obtain ⟨he2P, -⟩ := mem_filter.mp he2
      exact sym2Line_mem_lines h.isMetric he2P
  have hinj : Set.InjOn (sym2Line h.isMetric) (E₁ ∪ E₂ : Finset (Sym2 X)) := by
    have hne_pair : ∀ e₁ ∈ E₁ ∪ E₂, ∀ e₂ ∈ E₁ ∪ E₂, e₁ ≠ e₂ →
        sym2Line h.isMetric e₁ ≠ sym2Line h.isMetric e₂ := by
      intro e₁ he1 e₂ he2 hne hL
      have h12_case : ∀ a ∈ E₁, ∀ b ∈ E₂, sym2Line h.isMetric a ≠ sym2Line h.isMetric b := by
        intro a ha b hb hLab
        obtain ⟨u₁, hu1, v₁, hv1, huv1, rfl⟩ := mem_pairsOf.mp ha
        obtain ⟨hbP, hdb⟩ := mem_filter.mp hb
        obtain ⟨u₂, hu2, v₂, hv2, huv2, rfl⟩ := mem_pairsOf.mp hbP
        have hd1 : d u₁ v₁ = 1 := hS1 u₁ hu1 v₁ hv1 huv1
        have hd2 : d u₂ v₂ = 2 := hdb
        have hLab' : mline d u₁ v₁ = mline d u₂ v₂ := hLab
        by_cases h13 : u₁ = u₂
        · subst h13
          have hv12 : v₁ ≠ v₂ := fun e ↦ by rw [e] at hd1; linarith
          obtain ⟨z, hzX2, htz⟩ := htwin v₂ hv2
          exact lemma_2_v h huv1.symm hv12 huv2 (by rw [h.symm, hd1]) hd2
            ⟨z, fun e ↦ hzX2 (e ▸ hSX2 hu1), htz⟩
            (by rw [mline_comm h.isMetric v₁ u₁]; exact hLab')
        by_cases h14 : u₁ = v₂
        · subst h14
          have hv1u2 : v₁ ≠ u₂ := fun e ↦ by rw [e, h.symm] at hd1; linarith
          obtain ⟨z, hzX2, htz⟩ := htwin u₂ hu2
          exact lemma_2_v h huv1.symm hv1u2 huv2.symm (by rw [h.symm, hd1]) (by rw [h.symm, hd2])
            ⟨z, fun e ↦ hzX2 (e ▸ hSX2 hu1), htz⟩
            (by rw [mline_comm h.isMetric v₁ u₁, mline_comm h.isMetric u₁ u₂]; exact hLab')
        by_cases h23 : v₁ = u₂
        · subst h23
          have hu1v2 : u₁ ≠ v₂ := fun e ↦ by rw [e, h.symm] at hd1; linarith
          obtain ⟨z, hzX2, htz⟩ := htwin v₂ hv2
          exact lemma_2_v h huv1 hu1v2 huv2 hd1 hd2 ⟨z, fun e ↦ hzX2 (e ▸ hSX2 hv1), htz⟩ hLab'
        by_cases h24 : v₁ = v₂
        · subst h24
          have hu1u2 : u₁ ≠ u₂ := fun e ↦ by rw [e] at hd1; linarith
          obtain ⟨z, hzX2, htz⟩ := htwin u₂ hu2
          exact lemma_2_v h huv1 hu1u2 huv2.symm hd1 (by rw [h.symm, hd2])
            ⟨z, fun e ↦ hzX2 (e ▸ hSX2 hv1), htz⟩ (by rw [mline_comm h.isMetric v₁ u₂]; exact hLab')
        exact lemma_2_ii h huv1 h13 h14 h23 h24 huv2 hd1 hd2 hLab'
      rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
      · obtain ⟨u₁, hu1, v₁, hv1, huv1, rfl⟩ := mem_pairsOf.mp h1
        obtain ⟨u₂, hu2, v₂, hv2, huv2, rfl⟩ := mem_pairsOf.mp h2
        have hL' : mline d u₁ v₁ = mline d u₂ v₂ := hL
        have hshared : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            mline d a b = mline d b c → False := by
          intro a ha b hb c hc hab hac hbc hEq
          have hnt : ¬IsTwin d a c := fun ht ↦ by
            obtain ⟨hd2, -⟩ := isTwin_iff.mp ht
            have := hS1 a ha c hc hac
            linarith
          exact lemma_2_iv h hab hac hbc (hS1 a ha b hb hab) (hS1 b hb c hc hbc) hnt hEq
        by_cases h13 : u₁ = u₂
        · subst h13
          have hv12 : v₁ ≠ v₂ := fun e ↦ hne (by rw [e])
          exact hshared v₁ hv1 u₁ hu1 v₂ hv2 huv1.symm hv12 huv2
            (by rw [mline_comm h.isMetric v₁ u₁]; exact hL')
        by_cases h14 : u₁ = v₂
        · subst h14
          have hv1u2 : v₁ ≠ u₂ := fun e ↦ hne (by rw [e, Sym2.eq_swap])
          exact hshared v₁ hv1 u₁ hu1 u₂ hu2 huv1.symm hv1u2 huv2.symm
            (by rw [mline_comm h.isMetric v₁ u₁, mline_comm h.isMetric u₁ u₂]; exact hL')
        by_cases h23 : v₁ = u₂
        · subst h23
          have hu1v2 : u₁ ≠ v₂ := fun e ↦ hne (by rw [e, Sym2.eq_swap])
          exact hshared u₁ hu1 v₁ hv1 v₂ hv2 huv1 hu1v2 huv2 hL'
        by_cases h24 : v₁ = v₂
        · subst h24
          have hu1u2 : u₁ ≠ u₂ := fun e ↦ hne (by rw [e])
          exact hshared u₁ hu1 v₁ hv1 u₂ hu2 huv1 hu1u2 huv2.symm
            (by rw [mline_comm h.isMetric v₁ u₂]; exact hL')
        exact lemma_2_i h huv1 h13 h14 h23 h24 huv2 (fun a b ha hb hab ↦ by
          have haS : a ∈ S := by
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> assumption
          have hbS : b ∈ S := by
            simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> assumption
          exact hS1 a haS b hbS hab) hL'
      · exact h12_case e₁ h1 e₂ h2 hL
      · exact h12_case e₂ h2 e₁ h1 hL.symm
      · obtain ⟨h1P, hd1⟩ := mem_filter.mp h1
        obtain ⟨h2P, hd2⟩ := mem_filter.mp h2
        obtain ⟨u₁, hu1, v₁, hv1, huv1, rfl⟩ := mem_pairsOf.mp h1P
        obtain ⟨u₂, hu2, v₂, hv2, huv2, rfl⟩ := mem_pairsOf.mp h2P
        have hL' : mline d u₁ v₁ = mline d u₂ v₂ := hL
        have hd1' : d u₁ v₁ = 2 := hd1
        have hd2' : d u₂ v₂ = 2 := hd2
        by_cases h13 : u₁ = u₂
        · subst h13
          have hv12 : v₁ ≠ v₂ := fun e ↦ hne (by rw [e])
          exact lemma_2_vi h huv1.symm hv12 huv2 (by rw [h.symm, hd1']) hd2'
            (by rw [mline_comm h.isMetric v₁ u₁]; exact hL')
        by_cases h14 : u₁ = v₂
        · subst h14
          have hv1u2 : v₁ ≠ u₂ := fun e ↦ hne (by rw [e, Sym2.eq_swap])
          exact lemma_2_vi h huv1.symm hv1u2 huv2.symm (by rw [h.symm, hd1'])
            (by rw [h.symm, hd2'])
            (by rw [mline_comm h.isMetric v₁ u₁, mline_comm h.isMetric u₁ u₂]; exact hL')
        by_cases h23 : v₁ = u₂
        · subst h23
          have hu1v2 : u₁ ≠ v₂ := fun e ↦ hne (by rw [e, Sym2.eq_swap])
          exact lemma_2_vi h huv1 hu1v2 huv2 hd1' hd2' hL'
        by_cases h24 : v₁ = v₂
        · subst h24
          have hu1u2 : u₁ ≠ u₂ := fun e ↦ hne (by rw [e])
          exact lemma_2_vi h huv1 hu1u2 huv2.symm hd1' (by rw [h.symm, hd2'])
            (by rw [mline_comm h.isMetric v₁ u₂]; exact hL')
        obtain ⟨z, hzX2, htz⟩ := htwin v₂ hv2
        exact lemma_2_iii h huv1 h13 h14 h23 h24 huv2 hd1' hd2'
          ⟨z, fun e ↦ hzX2 (e ▸ hu2), htz⟩ hL'
    intro e₁ he1 e₂ he2 hL
    by_contra hne
    exact hne_pair e₁ he1 e₂ he2 hne hL
  calc #E₁ + #E₂ = #(E₁ ∪ E₂) := (card_union_of_disjoint hdisj).symm
    _ = #((E₁ ∪ E₂).image (sym2Line h.isMetric)) := (card_image_of_injOn hinj).symm
    _ ≤ #(lines (metricE d)) := card_le_card hsub
    _ = numLines (metricE d) := (numLines_def _).symm

/-- Numerical core of Case 2: if `m ≥ n / 2`, `m ≤ n`, `s (2 e₂ + m) ≥ m^2`, and
`N ≥ s (s - 1) / 2 + e₂`, then for `n` large enough (depending only on `ε > 0`),
`N ≥ (1 - ε) · 2^{-7/3} · n^{4/3}`. -/
private theorem case2_real_bound {ε n m s e₂ N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn0 : 0 < n) (hm_lo : n / 2 ≤ m) (hm_hi : m ≤ n) (hs0 : 0 ≤ s) (he20 : 0 ≤ e₂)
    (hturan : m ^ 2 ≤ s * (2 * e₂ + m)) (hN : s * (s - 1) / 2 + e₂ ≤ N)
    (hn_large : (24 / ε) ^ 3 ≤ n) :
    (1 - ε) * (2 : ℝ) ^ (-(7 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) ≤ N := by
  set α : ℝ := (2 : ℝ) ^ (-(7 : ℝ) / 3)
  have hα : 0 < α := by positivity
  rcases le_or_gt (α * n ^ ((4 : ℝ) / 3)) e₂ with he2_big | he2_small
  · have hcube : 24 / ε ≤ n ^ ((1 : ℝ) / 3) := by
      calc 24 / ε = ((24 / ε) ^ 3) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ n ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
    have hεn : 1 ≤ ε * α * n ^ ((4 : ℝ) / 3) := by
      have hn1 : (1 : ℝ) ≤ n := by
        have : (24 : ℝ) ≤ 24 / ε := le_div_self (by norm_num) hε hε1
        have : (24 : ℝ) ^ 3 ≤ n := le_trans (by gcongr) hn_large
        linarith
      have hα_ge : (1 : ℝ) / 8 ≤ α := by
        have : (1 : ℝ) / 8 = (2 : ℝ) ^ (-(3 : ℝ)) := by norm_num
        rw [this]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hn13_le : n ^ ((1 : ℝ) / 3) ≤ n ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have hmul : 24 ≤ ε * n ^ ((1 : ℝ) / 3) := by linarith [(div_le_iff₀ hε).mp hcube]
      have h3 : 3 ≤ ε * α * n ^ ((1 : ℝ) / 3) := by nlinarith
      nlinarith [Real.rpow_nonneg hn0.le ((1 : ℝ) / 3)]
    have : -(1 : ℝ) / 8 ≤ s * (s - 1) / 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
    linarith
  · -- `e₂ < α n^{4/3}`: bound `s` from below via Turán
    set δ : ℝ := ε / 6 with hδ_def
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 6 := by linarith
    have hcube : 24 / ε ≤ n ^ ((1 : ℝ) / 3) := by
      calc 24 / ε = ((24 / ε) ^ 3) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ n ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
    have h243 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
      calc (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hdenom_aux : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ δ * n ^ ((1 : ℝ) / 3) := by
      have : 4 / δ = 24 / ε := by rw [hδ_def]; ring
      have h4le : 4 / δ ≤ n ^ ((1 : ℝ) / 3) := by linarith
      have : 4 ≤ δ * n ^ ((1 : ℝ) / 3) := by linarith [(div_le_iff₀ hδ).mp h4le]
      linarith
    have h2α : 2 * α = (2 : ℝ) ^ (-(4 : ℝ) / 3) := by
      calc 2 * α = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(7 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (-(4 : ℝ) / 3) := by rw [← Real.rpow_add (by norm_num)]; norm_num
    have hdenom : 2 * e₂ + m ≤ (1 + δ) * (2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) := by
      have h2m : m ≤ δ * (2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) := by
        have hpow : (2 : ℝ) ^ (-(4 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        have hn43 : n * n ^ ((1 : ℝ) / 3) = n ^ ((4 : ℝ) / 3) := by
          calc n * n ^ ((1 : ℝ) / 3) = n ^ (1 : ℝ) * n ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
            _ = n ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add hn0]; norm_num
        calc m ≤ n := hm_hi
          _ = n * ((2 : ℝ) ^ (-(4 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3)) := by rw [hpow, mul_one]
          _ ≤ n * ((2 : ℝ) ^ (-(4 : ℝ) / 3) * (δ * n ^ ((1 : ℝ) / 3))) := by gcongr
          _ = δ * (2 : ℝ) ^ (-(4 : ℝ) / 3) * (n * n ^ ((1 : ℝ) / 3)) := by ring
          _ = δ * (2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) := by rw [hn43]
      have h2e : 2 * e₂ ≤ (2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) := by
        rw [← h2α]; linarith
      linarith
    have hs_ge : (2 : ℝ) ^ (-(2 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) / (1 + δ) ≤ s := by
      rw [div_le_iff₀ (by positivity)]
      have hprod : (2 : ℝ) ^ (-(2 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) *
          ((2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3)) = (n / 2) ^ 2 := by
        have e2 : (2 : ℝ) ^ (-(2 : ℝ) / 3) * (2 : ℝ) ^ (-(4 : ℝ) / 3) = 1 / 4 := by
          rw [← Real.rpow_add (by norm_num), show -(2 : ℝ) / 3 + -(4 : ℝ) / 3 = -2 by norm_num,
            Real.rpow_neg (by norm_num)]; norm_num
        have en : n ^ ((2 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) = n ^ 2 := by
          rw [← Real.rpow_add hn0, show (2 : ℝ) / 3 + 4 / 3 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
        calc (2 : ℝ) ^ (-(2 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) *
              ((2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3))
            = ((2 : ℝ) ^ (-(2 : ℝ) / 3) * (2 : ℝ) ^ (-(4 : ℝ) / 3)) *
                (n ^ ((2 : ℝ) / 3) * n ^ ((4 : ℝ) / 3)) := by ring
          _ = (1 / 4) * n ^ 2 := by rw [e2, en]
          _ = (n / 2) ^ 2 := by ring
      have hden_pos : 0 < (2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3) := by positivity
      have hmul1 : (n / 2) ^ 2 ≤ s * ((1 + δ) * (2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3)) :=
        calc (n / 2) ^ 2 ≤ m ^ 2 := by nlinarith
          _ ≤ s * (2 * e₂ + m) := hturan
          _ ≤ s * ((1 + δ) * (2 : ℝ) ^ (-(4 : ℝ) / 3) * n ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hdenom hs0
      nlinarith
    set t : ℝ := (2 : ℝ) ^ (-(2 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) / (1 + δ)
    have ht_pos : 0 < t := by positivity
    have ht_ge : 1 ≤ δ * t := by
      have h2m23 : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
        have : (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
        rw [this]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hn1 : (1 : ℝ) ≤ n := by
        have : (24 : ℝ) ≤ 24 / ε := le_div_self (by norm_num) hε hε1
        have : (24 : ℝ) ^ 3 ≤ n := le_trans (by gcongr) hn_large
        linarith
      have hn13_le : n ^ ((1 : ℝ) / 3) ≤ n ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h4 : 4 ≤ δ * n ^ ((1 : ℝ) / 3) := by
        have : 4 / δ = 24 / ε := by rw [hδ_def]; ring
        linarith [(div_le_iff₀ hδ).mp (by linarith : 4 / δ ≤ n ^ ((1 : ℝ) / 3))]
      rw [show δ * t = (δ * ((2 : ℝ) ^ (-(2 : ℝ) / 3) * n ^ ((2 : ℝ) / 3))) / (1 + δ) by ring,
        one_le_div (by positivity)]
      have h4' : 4 ≤ δ * n ^ ((2 : ℝ) / 3) := by nlinarith
      nlinarith [Real.rpow_nonneg hn0.le ((2 : ℝ) / 3)]
    have ht_sq : t ^ 2 / 2 = α * n ^ ((4 : ℝ) / 3) / (1 + δ) ^ 2 := by
      have e2 : ((2 : ℝ) ^ (-(2 : ℝ) / 3)) ^ 2 / 2 = α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]
        congr 1; norm_num
      have en : (n ^ ((2 : ℝ) / 3)) ^ 2 = n ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      calc t ^ 2 / 2 = (((2 : ℝ) ^ (-(2 : ℝ) / 3)) ^ 2 / 2) * (n ^ ((2 : ℝ) / 3)) ^ 2 /
            (1 + δ) ^ 2 := by dsimp [t]; field_simp
        _ = α * n ^ ((4 : ℝ) / 3) / (1 + δ) ^ 2 := by rw [e2, en]
    have hE1 : (1 - δ) * (t ^ 2 / 2) ≤ s * (s - 1) / 2 := by
      have h1 : t * (t - 1) / 2 ≤ s * (s - 1) / 2 := by
        have ht1 : 1 ≤ t := by nlinarith
        nlinarith
      have h2 : (1 - δ) * (t ^ 2 / 2) ≤ t * (t - 1) / 2 := by nlinarith
      linarith
    have hratio : 1 - ε ≤ (1 - δ) / (1 + δ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : 0 ≤ δ ^ 2 := sq_nonneg δ
      have h4 : 0 ≤ δ ^ 3 := pow_nonneg hδ.le 3
      have hexp : (1 - ε) * (1 + δ) ^ 2 = 1 - δ - (3 * δ + 11 * δ ^ 2 + 6 * δ ^ 3) := by
        rw [hδ_def]; ring
      linarith only [hexp, hδ, h3, h4]
    have hfinal : (1 - ε) * (α * n ^ ((4 : ℝ) / 3)) ≤ (1 - δ) * (t ^ 2 / 2) := by
      rw [ht_sq, show (1 - δ) * (α * n ^ ((4 : ℝ) / 3) / (1 + δ) ^ 2) =
        ((1 - δ) / (1 + δ) ^ 2) * (α * n ^ ((4 : ℝ) / 3)) by ring]
      exact mul_le_mul_of_nonneg_right hratio (by positivity)
    linarith only [hN, hE1, hfinal, he20]

/-- Lower bound of Theorem 3 for any `1`-`2` metric space on `n` points. -/
private theorem theorem_3_lower_of_isOneTwo {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {d : X → X → ℝ} (h : IsOneTwo d)
    (hn : max 16 ⌈(24 / ε) ^ 3⌉₊ ≤ Fintype.card X) :
    (1 - ε) * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (Fintype.card X : ℝ) ^ ((4 : ℝ) / 3) ≤
      numLines (metricE d) := by
  obtain ⟨X₁, -, htf, hmax⟩ := exists_maximal_twin_free h (univ : Finset X)
  have hn16 : 16 ≤ Fintype.card X := le_trans (le_max_left _ _) hn
  have hn_large : (24 / ε) ^ 3 ≤ (Fintype.card X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast (show 0 < Fintype.card X by omega)
  by_cases hcase : Fintype.card X ≤ 2 * #X₁
  · have h1 := case1_lower_bound h htf hn16 hcase
    have hcube : 24 / ε ≤ (Fintype.card X : ℝ) ^ ((1 : ℝ) / 3) := by
      calc 24 / ε = ((24 / ε) ^ 3) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (Fintype.card X : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
    have hα_ge : (1 : ℝ) / 8 ≤ (2 : ℝ) ^ (-(7 : ℝ) / 3) := by
      have : (1 : ℝ) / 8 = (2 : ℝ) ^ (-(3 : ℝ)) := by norm_num
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h13_le_23 : (Fintype.card X : ℝ) ^ ((1 : ℝ) / 3) ≤ (Fintype.card X : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Fintype.card X by omega))
        (by norm_num)
    have hpow : (Fintype.card X : ℝ) ^ ((2 : ℝ) / 3) * (Fintype.card X : ℝ) ^ ((2 : ℝ) / 3) =
        (Fintype.card X : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hmul : 24 ≤ ε * (Fintype.card X : ℝ) ^ ((2 : ℝ) / 3) := by
      have : 24 ≤ ε * (Fintype.card X : ℝ) ^ ((1 : ℝ) / 3) := by
        linarith [(div_le_iff₀ hε).mp hcube]
      nlinarith
    have herr : (Fintype.card X : ℝ) ^ ((2 : ℝ) / 3) ≤
        ε * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (Fintype.card X : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← hpow]
      have h3 : 3 ≤ ε * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (Fintype.card X : ℝ) ^ ((2 : ℝ) / 3) := by
        nlinarith
      nlinarith [Real.rpow_nonneg hn0.le ((2 : ℝ) / 3)]
    linarith
  · set X₂ := (univ : Finset X) \ X₁
    have hX2_card : #X₂ = Fintype.card X - #X₁ := by
      rw [card_sdiff, inter_univ, card_univ]
    have hm_lo : (Fintype.card X : ℝ) / 2 ≤ (#X₂ : ℝ) := by
      have : Fintype.card X ≤ 2 * #X₂ := by omega
      have : (Fintype.card X : ℝ) ≤ 2 * (#X₂ : ℝ) := by exact_mod_cast this
      linarith
    have hm_hi : (#X₂ : ℝ) ≤ Fintype.card X := by
      exact_mod_cast (card_le_univ X₂)
    have htwin : ∀ v ∈ X₂, ∃ z, z ∉ X₂ ∧ IsTwin d v z := by
      intro v hv
      obtain ⟨-, hv1⟩ := mem_sdiff.mp hv
      obtain ⟨z, hz1, htz⟩ := hmax v (mem_univ v) hv1
      exact ⟨z, fun hz2 ↦ by obtain ⟨-, hz1'⟩ := mem_sdiff.mp hz2; exact hz1' hz1, htz⟩
    classical
    let adj : X → X → Prop := fun u v ↦ d u v = 2
    have hsym : ∀ u v, adj u v → adj v u := fun u v huv ↦ by
      dsimp [adj] at huv ⊢; rw [h.symm, huv]
    have hirr : ∀ u, ¬adj u u := fun u hu ↦ by
      dsimp [adj] at hu; rw [h.self] at hu; norm_num at hu
    obtain ⟨S, hSX2, hSind, hturan⟩ := turan_indep_bound adj hsym hirr X₂
    have hS1 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d u v = 1 := by
      intro u hu v hv huv
      rcases h.one_or_two u v huv with h1 | h2
      · exact h1
      · exact absurd h2 (hSind u hu v hv huv)
    have hbound := case2_lines_bound h hSX2 htwin hS1
    set E₂ := (pairsOf X₂).filter (sym2Dist h.isMetric · = 2)
    have hE₂_eq : E₂ = (pairsOf X₂).filter
        (Sym2.lift ⟨adj, fun u v ↦ propext ⟨hsym u v, hsym v u⟩⟩) := by
      ext e
      simp only [E₂, mem_filter]
      refine and_congr_right fun _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => rfl
    rw [← hE₂_eq] at hturan
    have hE1_card : (#S : ℝ) * (#S - 1) / 2 = (#(pairsOf S) : ℝ) := by
      have hc := card_pairsOf S
      have hle : #S ≤ #S * #S := Nat.le_mul_self #S
      have hcast : (#S : ℝ) * #S - #S = 2 * (#(pairsOf S) : ℝ) := by
        have : ((#S * #S - #S : ℕ) : ℝ) = (#S : ℝ) * #S - #S := by push_cast [hle]; ring
        rw [← this, ← hc]
        push_cast
        rfl
      linarith
    have hN : (#S : ℝ) * (#S - 1) / 2 + (#E₂ : ℝ) ≤ numLines (metricE d) := by
      rw [hE1_card]
      exact_mod_cast hbound
    exact case2_real_bound hε hε1 hn0 hm_lo hm_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hturan hN hn_large

private theorem theorem_3_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
        (minOneTwoLines n : ℝ) := by
  intro ε hε
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  refine eventually_atTop.mpr ⟨max 16 ⌈(24 / ε') ^ 3⌉₊, fun n hn ↦ ?_⟩
  have hle_all : ∀ d : Fin n → Fin n → ℝ, IsOneTwo d →
      (1 - ε') * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
        (numLines (metricE d) : ℝ) := by
    intro d hd
    have h := theorem_3_lower_of_isOneTwo hε' hε'1 hd (by rwa [Fintype.card_fin])
    rwa [Fintype.card_fin] at h
  have hnat : ⌈(1 - ε') * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3)⌉₊ ≤
      minOneTwoLines n :=
    le_minOneTwoLines fun d hd ↦ Nat.ceil_le.mpr (hle_all d hd)
  have hreal : (1 - ε') * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
      (minOneTwoLines n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hmono : (1 - ε) * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
      (1 - ε') * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    have hnonneg : 0 ≤ (2 : ℝ) ^ (-(7 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) := by positivity
    nlinarith
  linarith

end LowerBound

/-- **Theorem 3** (`4/3`). The smallest number `h(n)` (`minOneTwoLines n`) of lines in a `1`-`2`
metric space on `n` points satisfies
`(1 + o(1)) · 2^{-7/3} · n^{4/3} ≤ h(n) ≤ (1 + o(1)) · (3 · 2^{-5/3}) · n^{4/3}`. -/
theorem theorem_3 :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (-(7 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (minOneTwoLines n : ℝ) ∧
      (minOneTwoLines n : ℝ) ≤
        (1 + ε) * (3 * (2 : ℝ) ^ (-(5 : ℝ) / 3)) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  intro ε hε
  refine (theorem_3_lower ε hε).and ((exists_oneTwo_numLines_le ε hε).mono fun n h ↦ ?_)
  obtain ⟨d, hd, hle⟩ := h
  have hmin : (minOneTwoLines n : ℝ) ≤ numLines (metricE d) := by
    exact_mod_cast minOneTwoLines_le hd
  exact hmin.trans hle

end Papers.arxiv_0906_0123
