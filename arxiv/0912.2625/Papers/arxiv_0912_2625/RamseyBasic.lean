module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "Is Ramsey's theorem
   omega-automatic?", arXiv:0912.2625, https://arxiv.org/abs/0912.2625. Original paper copyright
   (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0912_2625.Defs
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Ordinal
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Infinite Ramsey's Theorem, Sierpiński's Theorem, and the Listing Lemma

This module proves the foundational set-theoretic and Ramsey-theoretic results from
Sections 1.1 and 3.1 of Dietrich Kuske, *"Is Ramsey's theorem ω-automatic?"* (`arXiv:0912.2625`):

## Main results

- `infinite_hypergraph_ramsey`: Ramsey's theorem for infinite `k`-uniform hypergraphs with
  finitely many colors.
- `ramsey_theorem` (Section 1.1, Ramsey 1930): `ℵ₀ → (ℵ₀)^k_ℓ` for all `k, ℓ ≥ 2`.
- `sierpinski_theorem` (Theorem `T-S`, Sierpiński 1933): `2^ℵ₀ ↛ (ℵ₁)^k_ℓ` and
  `2^ℵ₀ ↛ (2^ℵ₀)^k_ℓ` for all `k, ℓ ≥ 2`.
- `listing_lemma` (Lemma `L-listing`): transfinite extraction of `(x_α)_{α < 2^ℵ₀}` with
  `[x_α]_∼ ∩ [x_β]_≈ = ∅` for all `α < β`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Set
open scoped Cardinal

/-! ### Infinite Hypergraph Ramsey's Theorem (Ramsey 1930) -/

/-- Step state for the inductive proof of infinite hypergraph Ramsey's theorem. -/
private structure HyperRamseyStep (V C : Type*) where
  rem : Set V
  inf : rem.Infinite
  pt : V
  col : C

/-- Infinite hypergraph Ramsey's theorem: every coloring of `k`-element subsets of an infinite
set `S` with finitely many colors admits an infinite monochromatic subset `H ⊆ S`. -/
theorem infinite_hypergraph_ramsey :
    ∀ (k : ℕ) {V C : Type*} [Finite C] (c : Finset V → C) (S : Set V),
      S.Infinite →
      ∃ (col : C) (H : Set V), H.Infinite ∧ H ⊆ S ∧
        ∀ s : Finset V, s.card = k → (↑s : Set V) ⊆ H → c s = col
  | 0, V, C, _, c, S, hS =>
    ⟨c ∅, S, hS, Subset.rfl, fun s hs _ => by
      rw [Finset.card_eq_zero.mp hs]⟩
  | k + 1, V, C, _, c, S, hS => by
    classical
    have step : ∀ (T : Set V), T.Infinite →
        ∃ st : HyperRamseyStep V C,
          st.rem ⊆ T ∧ st.pt ∈ T \ st.rem ∧
          ∀ e : Finset V, e.card = k → (↑e : Set V) ⊆ st.rem → c (insert st.pt e) = st.col := by
      intro T hT
      obtain ⟨v, hv⟩ := hT.nonempty
      have hT' : (T \ {v}).Infinite := hT.sdiff (finite_singleton v)
      obtain ⟨col, T', hT'_inf, hT'_sub, hcol⟩ :=
        infinite_hypergraph_ramsey k (fun e => c (insert v e)) (T \ {v}) hT'
      refine ⟨⟨T', hT'_inf, v, col⟩, hT'_sub.trans sdiff_subset,
        ⟨hv, fun hmem => (hT'_sub hmem).2 rfl⟩, hcol⟩
    let seq : ℕ → HyperRamseyStep V C :=
      Nat.rec
        (step S hS).choose
        (fun _ prev => (step prev.rem prev.inf).choose)
    have hsub0 : (seq 0).rem ⊆ S := (step S hS).choose_spec.1
    have hpt0 : (seq 0).pt ∈ S \ (seq 0).rem := (step S hS).choose_spec.2.1
    have hcol0 : ∀ e : Finset V, e.card = k → (↑e : Set V) ⊆ (seq 0).rem →
        c (insert (seq 0).pt e) = (seq 0).col := (step S hS).choose_spec.2.2
    have hsub_step : ∀ n, (seq (n + 1)).rem ⊆ (seq n).rem := fun n =>
      (step (seq n).rem (seq n).inf).choose_spec.1
    have hpt_step : ∀ n, (seq (n + 1)).pt ∈ (seq n).rem \ (seq (n + 1)).rem := fun n =>
      (step (seq n).rem (seq n).inf).choose_spec.2.1
    have hcol_step : ∀ n (e : Finset V), e.card = k → (↑e : Set V) ⊆ (seq (n + 1)).rem →
        c (insert (seq (n + 1)).pt e) = (seq (n + 1)).col := fun n =>
      (step (seq n).rem (seq n).inf).choose_spec.2.2
    have hrem_anti : ∀ {m n}, m ≤ n → (seq n).rem ⊆ (seq m).rem := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | @step d _ ih => exact (hsub_step d).trans ih
    have hpt_mem_rem : ∀ {m n}, m < n → (seq n).pt ∈ (seq m).rem := by
      intro m n hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
      have h1 : (seq (m + d + 1)).pt ∈ (seq (m + d)).rem := (hpt_step (m + d)).1
      exact hrem_anti (Nat.le_add_right m d) h1
    have hpt_not_mem_rem : ∀ n, (seq n).pt ∉ (seq n).rem := by
      intro n
      cases n with
      | zero => exact hpt0.2
      | succ n => exact (hpt_step n).2
    have hpt_mem_S : ∀ n, (seq n).pt ∈ S := by
      intro n
      cases n with
      | zero => exact hpt0.1
      | succ n => exact hsub0 (hrem_anti (Nat.zero_le n) (hpt_step n).1)
    have hpt_inj : Function.Injective (fun n => (seq n).pt) := by
      intro m n hmn
      dsimp only at hmn
      rcases lt_trichotomy m n with h | h | h
      · have hmem : (seq n).pt ∈ (seq m).rem := hpt_mem_rem h
        rw [← hmn] at hmem
        exact absurd hmem (hpt_not_mem_rem m)
      · exact h
      · have hmem : (seq m).pt ∈ (seq n).rem := hpt_mem_rem h
        rw [hmn] at hmem
        exact absurd hmem (hpt_not_mem_rem n)
    have hcol_all : ∀ n (e : Finset V), e.card = k → (↑e : Set V) ⊆ (seq n).rem →
        c (insert (seq n).pt e) = (seq n).col := by
      intro n
      cases n with
      | zero => exact hcol0
      | succ n => exact hcol_step n
    obtain ⟨col, I, hI_inf, _, hI_col⟩ :=
      infinite_pigeonhole_principle (fun n => (seq n).col) infinite_univ
    refine ⟨col, (fun n => (seq n).pt) '' I, hI_inf.image hpt_inj.injOn, ?_, ?_⟩
    · rintro _ ⟨n, _, rfl⟩
      exact hpt_mem_S n
    · intro s hs hsub
      have hpre : ∀ x ∈ s, ∃ n ∈ I, (seq n).pt = x := fun x hx => hsub hx
      let t : Finset ℕ := s.attach.image fun x => (hpre x.1 x.2).choose
      have ht_mem : ∀ n ∈ t, n ∈ I := by
        intro n hn
        simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hn
        rcases hn with ⟨x, hx, rfl⟩
        exact (hpre x hx).choose_spec.1
      have ht_img : t.image (fun n => (seq n).pt) = s := by
        ext x
        simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [(hpre y hy).choose_spec.2]
        · intro hx
          exact ⟨(hpre x hx).choose, ⟨x, hx, rfl⟩, (hpre x hx).choose_spec.2⟩
      have ht_card : t.card = k + 1 := by
        have h1 : (t.image (fun n => (seq n).pt)).card = t.card :=
          Finset.card_image_of_injective t hpt_inj
        rw [ht_img, hs] at h1
        exact h1.symm
      have ht_nonempty : t.Nonempty := Finset.card_pos.mp (by omega)
      let m := t.min' ht_nonempty
      have hm_mem : m ∈ t := Finset.min'_mem t ht_nonempty
      let e' := t.erase m
      have he'_card : e'.card = k := by
        rw [Finset.card_erase_of_mem hm_mem, ht_card]
        omega
      let e := e'.image (fun n => (seq n).pt)
      have he_card : e.card = k := by
        rw [Finset.card_image_of_injective e' hpt_inj, he'_card]
      have he_sub : (↑e : Set V) ⊆ (seq m).rem := by
        intro x hx
        simp only [e, Finset.coe_image, mem_image, Finset.mem_coe] at hx
        rcases hx with ⟨n, hn, rfl⟩
        have hne : n ≠ m := (Finset.mem_erase.mp hn).1
        have hle : m ≤ n := Finset.min'_le t n (Finset.mem_erase.mp hn).2
        exact hpt_mem_rem (lt_of_le_of_ne hle hne.symm)
      have hs_eq : s = insert (seq m).pt e := by
        rw [← ht_img]
        ext x
        simp only [e, e', Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨n, hn, rfl⟩
          by_cases hnm : n = m
          · left; rw [hnm]
          · right; exact ⟨n, ⟨hnm, hn⟩, rfl⟩
        · rintro (rfl | ⟨n, ⟨_, hn⟩, rfl⟩)
          · exact ⟨m, hm_mem, rfl⟩
          · exact ⟨n, hn, rfl⟩
      rw [hs_eq, hcol_all m e he_card he_sub, hI_col m (ht_mem m hm_mem)]

/-- Theorem (Ramsey 1930, Section 1.1 of `arXiv:0912.2625`):
for all `k : ℕ` and `ℓ ≥ 1` (in particular all `k, ℓ ≥ 2`), `ℵ₀ → (ℵ₀)^k_ℓ`. -/
theorem ramsey_theorem {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    PartitionArrow ℵ₀ ℵ₀ k ℓ := by
  rw [partitionArrow_iff]
  intro V G hV
  have hinfV : (Set.univ : Set V).Infinite := by
    rw [Set.infinite_univ_iff]
    rw [← Cardinal.aleph0_le_mk_iff, hV]
  let c : Finset V → Fin ℓ := fun s =>
    if hs : s.card = k then G.colorOf s hs else ⟨0, by omega⟩
  obtain ⟨col, H, hH_inf, _, hH_col⟩ :=
    infinite_hypergraph_ramsey k c Set.univ hinfV
  refine ⟨H, Partition.isHomogeneous_iff.mpr ⟨col, Partition.isHomogeneousFor_iff.mpr
    fun s hs hsub => ?_⟩, ?_⟩
  · have hcs : c s = col := hH_col s hs hsub
    simp only [c, hs, ↓reduceDIte] at hcs
    rw [← hcs]
    exact G.mem_edges_colorOf s hs
  · apply le_antisymm
    · calc #H ≤ #V := Cardinal.mk_set_le H
        _ = ℵ₀ := hV
    · have : Infinite H := hH_inf.to_subtype
      exact Cardinal.aleph0_le_mk H

/-! ### Sierpiński's Theorem (Theorem `T-S`, Sierpiński 1933) -/

/-- Any subset of `ℝ` that is well-ordered by `<` is countable. -/
private theorem countable_of_wellFounded_lt {A : Set ℝ}
    (hwf : WellFounded (fun x y : A => x.1 < y.1)) : A.Countable := by
  classical
  let nonMax : Set A := { x | ∃ y : A, x.1 < y.1 }
  have hnonMax_count : nonMax.Countable := by
    let succPt : nonMax → A := fun x =>
      hwf.min { y : A | x.1.1 < y.1 } x.2
    have hsucc_gt : ∀ x : nonMax, x.1.1 < (succPt x).1 := fun x =>
      hwf.min_mem { y : A | x.1.1 < y.1 } x.2
    have hsucc_min : ∀ (x : nonMax) (y : A), x.1.1 < y.1 → (succPt x).1 ≤ y.1 := by
      intro x y hxy
      by_contra hlt
      push Not at hlt
      exact hwf.not_lt_min { z : A | x.1.1 < z.1 } hxy hlt
    let q : nonMax → ℚ := fun x => (exists_rat_btwn (hsucc_gt x)).choose
    have hq_spec : ∀ x : nonMax, x.1.1 < (q x : ℝ) ∧ ((q x : ℝ) < (succPt x).1) := fun x =>
      (exists_rat_btwn (hsucc_gt x)).choose_spec
    have hq_inj : Function.Injective q := by
      intro x y hxy
      by_contra hne
      have hne' : x.1.1 ≠ y.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have h1 : (q x : ℝ) < (succPt x).1 := (hq_spec x).2
        have h2 : (succPt x).1 ≤ y.1.1 := hsucc_min x y.1 hlt
        have h3 : y.1.1 < (q y : ℝ) := (hq_spec y).1
        rw [hxy] at h1
        linarith
      · have h1 : (q y : ℝ) < (succPt y).1 := (hq_spec y).2
        have h2 : (succPt y).1 ≤ x.1.1 := hsucc_min y x.1 hlt
        have h3 : x.1.1 < (q x : ℝ) := (hq_spec x).1
        rw [hxy] at h3
        linarith
    exact Set.countable_coe_iff.mp (Function.Injective.countable hq_inj)
  have hmax_sub : (nonMaxᶜ : Set A).Subsingleton := by
    intro x hx y hy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact hx ⟨y, hlt⟩
    · exact hy ⟨x, hlt⟩
  have huniv : (Set.univ : Set A).Countable := by
    rw [← Set.union_compl_self nonMax]
    exact hnonMax_count.union hmax_sub.countable
  have hrange : (Subtype.val '' (Set.univ : Set A)) = A := by
    ext x
    simp
  rw [← hrange]
  exact huniv.image Subtype.val

/-- Any subset of `ℝ` that is well-ordered by `>` is countable. -/
private theorem countable_of_wellFounded_gt {A : Set ℝ}
    (hwf : WellFounded (fun x y : A => y.1 < x.1)) : A.Countable := by
  let B : Set ℝ := Neg.neg '' A
  let f : B → A := fun x =>
    ⟨-x.1, by
      rcases x.2 with ⟨a, ha, hax⟩
      have : -x.1 = a := by linarith
      rwa [this]⟩
  have hwfB : WellFounded (fun x y : B => x.1 < y.1) := by
    refine Subrelation.wf (r := fun x y : B => (f y).1 < (f x).1) ?_ (InvImage.wf f hwf)
    intro x y hxy
    exact neg_lt_neg hxy
  have hB : B.Countable := countable_of_wellFounded_lt hwfB
  have hA : A = Neg.neg '' B := by
    ext x
    simp [B]
  rw [hA]
  exact hB.image Neg.neg

/-- Removing at most `m` largest elements from a linearly ordered set leaves at most `m`
elements behind. -/
private theorem finite_compl_has_larger {α : Type*} [LinearOrder α] (W : Set α) (m : ℕ) :
    (W \ { x ∈ W | ∃ T : Finset α, T.card = m ∧ (↑T : Set α) ⊆ W ∧ ∀ y ∈ T, x < y }).Finite := by
  classical
  set B : Set α := W \ { x ∈ W | ∃ T : Finset α, T.card = m ∧ (↑T : Set α) ⊆ W ∧ ∀ y ∈ T, x < y }
  by_contra hinf
  have hinf' : B.Infinite := hinf
  obtain ⟨S, hS_sub, hS_card⟩ := hinf'.exists_subset_card_eq (m + 1)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let x := S.min' hS_ne
  have hx_S : x ∈ S := Finset.min'_mem S hS_ne
  have hx_B : x ∈ B := hS_sub hx_S
  let T := S.erase x
  have hT_card : T.card = m := by
    rw [Finset.card_erase_of_mem hx_S, hS_card]
    omega
  have hT_sub : (↑T : Set α) ⊆ W := by
    intro y hy
    exact (hS_sub (Finset.mem_erase.mp hy).2).1
  have hT_gt : ∀ y ∈ T, x < y := by
    intro y hy
    exact lt_of_le_of_ne (Finset.min'_le S y (Finset.mem_erase.mp hy).2)
      (Ne.symm (Finset.mem_erase.mp hy).1)
  exact hx_B.2 ⟨hx_B.1, T, hT_card, hT_sub, hT_gt⟩

/-- Helper for Sierpiński's theorem at universe `0`. -/
private theorem sierpinski_not_arrow_zero {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) :
    ¬ PartitionArrow.{0} 𝔠 (Cardinal.aleph 1) k ℓ := by
  classical
  intro harrow
  rw [partitionArrow_iff] at harrow
  let c : Finset ℝ → Fin ℓ := fun s =>
    if hs : 2 ≤ s.card then
      let x := s.min' (Finset.card_pos.mp (by omega))
      let s' := s.erase x
      let y := s'.min' (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.min'_mem s _)]
        omega))
      if WellOrderingRel x y then ⟨0, by omega⟩ else ⟨1, by omega⟩
    else ⟨0, by omega⟩
  let G : Partition ℝ k ℓ := Partition.ofColoring c
  obtain ⟨W, hW_hom, hW_card⟩ := harrow ℝ G Cardinal.mk_real
  obtain ⟨i, hi⟩ := Partition.isHomogeneous_iff.mp hW_hom
  rw [Partition.isHomogeneousFor_iff] at hi
  have hW_uncount : ¬ W.Countable := by
    intro hcount
    have hle : #W ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcount
    rw [hW_card] at hle
    have hlt : ℵ₀ < Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero]
      exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
    exact not_lt_of_ge hle hlt
  let W' : Set ℝ :=
    { x ∈ W | ∃ T : Finset ℝ, T.card = k - 2 ∧ (↑T : Set ℝ) ⊆ W ∧ ∀ y ∈ T, x < y }
  have hW'_uncount : ¬ W'.Countable := by
    intro hW'c
    have hdiff : (W \ W').Countable := (finite_compl_has_larger W (k - 2)).countable
    have hsub : W ⊆ W' ∪ (W \ W') := fun x hx => by
      by_cases h : x ∈ W'
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    exact hW_uncount ((hW'c.union hdiff).mono hsub)
  have hpair_col : ∀ x ∈ W', ∀ y ∈ W', x < y →
      (if WellOrderingRel x y then (⟨0, by omega⟩ : Fin ℓ) else ⟨1, by omega⟩) = i := by
    intro x hx y hy hxy
    rcases hy.2 with ⟨T, hT_card, hT_sub, hT_gt⟩
    have hx_not_T : x ∉ T := fun h => lt_irrefl x (lt_trans hxy (hT_gt x h))
    have hy_not_T : y ∉ T := fun h => lt_irrefl y (hT_gt y h)
    let s : Finset ℝ := insert x (insert y T)
    have hs_card : s.card = k := by
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hxy, hx_not_T]),
        Finset.card_insert_of_notMem hy_not_T, hT_card]
      omega
    have hs_sub : (↑s : Set ℝ) ⊆ W := by
      intro z hz
      simp only [s, Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hz
      rcases hz with rfl | rfl | hz
      · exact hx.1
      · exact hy.1
      · exact hT_sub hz
    have hmem := hi s hs_card hs_sub
    rw [Partition.mem_ofColoring_edges] at hmem
    have hcs : c s = i := hmem.2
    have h2 : 2 ≤ s.card := by omega
    have hs_pos : s.Nonempty := Finset.card_pos.mp (by omega)
    have hmin1 : s.min' hs_pos = x := by
      apply le_antisymm
      · exact Finset.min'_le s x (by simp [s])
      · apply Finset.le_min'
        intro z hz
        simp only [s, Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · exact le_rfl
        · exact hxy.le
        · exact (lt_trans hxy (hT_gt z hz)).le
    have herase : s.erase x = insert y T := by
      ext z
      simp only [s, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hne, rfl | rfl | hz⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr hz
      · rintro (rfl | hz)
        · exact ⟨ne_of_gt hxy, Or.inr (Or.inl rfl)⟩
        · exact ⟨ne_of_gt (lt_trans hxy (hT_gt z hz)), Or.inr (Or.inr hz)⟩
    have hmin2_pos : (s.erase (s.min' hs_pos)).Nonempty := by
      rw [hmin1, herase]
      exact Finset.insert_nonempty y T
    have hmin2 : (s.erase (s.min' hs_pos)).min' hmin2_pos = y := by
      have heq : s.erase (s.min' hs_pos) = insert y T := by rw [hmin1, herase]
      apply le_antisymm
      · exact Finset.min'_le _ y (by rw [heq]; exact Finset.mem_insert_self y T)
      · apply Finset.le_min'
        intro z hz
        rw [heq, Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact le_rfl
        · exact (hT_gt z hz).le
    have hcs' : c s =
        if WellOrderingRel x y then (⟨0, by omega⟩ : Fin ℓ) else ⟨1, by omega⟩ := by
      simp only [c, h2, ↓reduceDIte]
      have h1' : s.min' (Finset.card_pos.mp (by omega)) = x := hmin1
      have h2' : (s.erase (s.min' (Finset.card_pos.mp (by omega)))).min' (Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.min'_mem s _)]
          omega)) = y := hmin2
      rw [h2', h1']
    exact hcs'.symm.trans hcs
  have hW'_inf : W'.Infinite := fun hfin => hW'_uncount hfin.countable
  obtain ⟨a, ha⟩ := hW'_inf.nonempty
  obtain ⟨b, hb⟩ := (hW'_inf.sdiff (finite_singleton a)).nonempty
  have hne : a ≠ b := fun h => hb.2 h.symm
  have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hpair_col a ha b hb.1 hlt
      split_ifs at this <;> [exact Or.inl this.symm; exact Or.inr this.symm]
    · have := hpair_col b hb.1 a ha hlt
      split_ifs at this <;> [exact Or.inl this.symm; exact Or.inr this.symm]
  have hwo_wf : WellFounded (@WellOrderingRel ℝ) :=
    (inferInstance : IsWellOrder ℝ WellOrderingRel).wf
  rcases hi01 with rfl | rfl
  · have hwf : WellFounded (fun x y : W' => x.1 < y.1) := by
      refine Subrelation.wf (r := fun x y : W' => WellOrderingRel x.1 y.1) ?_
        (InvImage.wf Subtype.val hwo_wf)
      intro x y hxy
      have h := hpair_col x.1 x.2 y.1 y.2 hxy
      by_contra hwo
      simp [hwo] at h
    exact hW'_uncount (countable_of_wellFounded_lt hwf)
  · have hwf : WellFounded (fun x y : W' => y.1 < x.1) := by
      refine Subrelation.wf (r := fun x y : W' => WellOrderingRel x.1 y.1) ?_
        (InvImage.wf Subtype.val hwo_wf)
      intro x y hxy
      have h := hpair_col y.1 y.2 x.1 x.2 hxy
      have hnot : ¬ WellOrderingRel y.1 x.1 := by
        intro hwo
        simp [hwo] at h
      rcases trichotomous_of WellOrderingRel y.1 x.1 with h1 | h1 | h1
      · exact absurd h1 hnot
      · exact absurd h1 (ne_of_lt hxy)
      · exact h1
    exact hW'_uncount (countable_of_wellFounded_gt hwf)

/-- Theorem `T-S` (Sierpiński 1933, Section 1.1 of `arXiv:0912.2625`):
if `k, ℓ ≥ 2`, then `2^ℵ₀ ↛ (ℵ₁)^k_ℓ` and in particular `2^ℵ₀ ↛ (2^ℵ₀)^k_ℓ`. -/
theorem sierpinski_theorem.{u} {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) :
    ¬ PartitionArrow.{u} 𝔠 (Cardinal.aleph 1) k ℓ ∧ ¬ PartitionArrow.{u} 𝔠 𝔠 k ℓ := by
  have h1 : ¬ PartitionArrow.{u} 𝔠 (Cardinal.aleph 1) k ℓ := by
    intro harrow
    apply sierpinski_not_arrow_zero hk hℓ
    rw [partitionArrow_iff] at harrow ⊢
    intro V G hV
    let G' : Partition (ULift.{u} V) k ℓ :=
      { edges := fun i => { s | s.map ⟨ULift.down, ULift.down_injective⟩ ∈ G.edges i }
        card_eq := fun i s hs => by
          have := G.card_eq i _ hs
          simpa using this
        pairwise_disjoint := fun i j hij =>
          Set.disjoint_left.mpr fun s hs₁ hs₂ =>
            Set.disjoint_left.mp (G.pairwise_disjoint hij) hs₁ hs₂
        covers := fun s hs =>
          G.covers (s.map ⟨ULift.down, ULift.down_injective⟩) (by simpa using hs) }
    have hV' : #(ULift.{u} V) = 𝔠 := by
      rw [Cardinal.mk_uLift, hV, Cardinal.lift_continuum]
    obtain ⟨W', hW'_hom, hW'_card⟩ := harrow (ULift.{u} V) G' hV'
    obtain ⟨i, hi⟩ := Partition.isHomogeneous_iff.mp hW'_hom
    rw [Partition.isHomogeneousFor_iff] at hi
    let W : Set V := ULift.down '' W'
    refine ⟨W, Partition.isHomogeneous_iff.mpr ⟨i, Partition.isHomogeneousFor_iff.mpr
      fun s hs hsub => ?_⟩, ?_⟩
    · let s' : Finset (ULift.{u} V) := s.map ⟨ULift.up, ULift.up_injective⟩
      have hs'_card : s'.card = k := by simpa [s'] using hs
      have hs'_sub : (↑s' : Set (ULift.{u} V)) ⊆ W' := by
        intro x hx
        simp only [s', Finset.coe_map, mem_image, Finset.mem_coe] at hx
        rcases hx with ⟨v, hv, rfl⟩
        rcases hsub hv with ⟨y, hy, rfl⟩
        exact hy
      have hmem := hi s' hs'_card hs'_sub
      have hmap : s'.map ⟨ULift.down, ULift.down_injective⟩ = s := by
        ext v
        simp [s']
      simpa [G', hmap] using hmem
    · have heq : W ≃ W' :=
        { toFun := fun x => ⟨ULift.up x.1, by
            rcases x.2 with ⟨⟨y⟩, hy, hyx⟩
            dsimp only at hyx
            rwa [← hyx]⟩
          invFun := fun y => ⟨y.1.down, ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_⟩, _⟩ => rfl }
      have hlift : Cardinal.lift.{u, 0} #W = #W' := by
        simpa using Cardinal.lift_mk_eq'.mpr ⟨heq⟩
      rw [hW'_card] at hlift
      have h1 : Cardinal.lift.{u, 0} (Cardinal.aleph.{0} 1) = Cardinal.aleph.{u} 1 := by simp
      rw [← h1] at hlift
      exact Cardinal.lift_inj.mp hlift
  refine ⟨h1, fun harrow => h1 ?_⟩
  rw [partitionArrow_iff] at harrow ⊢
  intro V G hV
  obtain ⟨W, hW_hom, hW_card⟩ := harrow V G hV
  have hle : Cardinal.aleph 1 ≤ #W := by
    rw [hW_card]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨W₀, hW₀_sub, hW₀_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hle
  exact ⟨W₀, hW_hom.mono hW₀_sub, hW₀_card⟩

/-! ### Lemma `L-listing` (Section 3.1) -/

/-- Lemma `L-listing` (Section 3.1 of `arXiv:0912.2625`):
given a binary relation `R₁` (`∼`) with countable fibers `{ y | R₁ x y }` and an equivalence
relation `R₂` (`≈`) on `L` with `2^ℵ₀` equivalence classes, there exists a transfinite sequence
`(x_α)_{α < 2^ℵ₀}` in `L` such that `[x_α]_{R₁} ∩ [x_β]_{R₂} = ∅` for all `α < β`. -/
theorem listing_lemma {L : Type} {R₁ R₂ : L → L → Prop}
    (hR₂ : Equivalence R₂)
    (hcount : ∀ x : L, { y : L | R₁ x y }.Countable)
    (hcard : #(Quotient (Setoid.mk R₂ hR₂)) = 𝔠) :
    ∃ x : { α : Ordinal.{0} // α < Cardinal.ord 𝔠 } → L,
      ∀ α β : { α : Ordinal.{0} // α < Cardinal.ord 𝔠 }, α.1 < β.1 →
        Disjoint { z : L | R₁ (x α) z } { z : L | R₂ (x β) z } := by
  classical
  let s₂ : Setoid L := Setoid.mk R₂ hR₂
  let q : L → Quotient s₂ := Quotient.mk s₂
  have hstep : ∀ (α : Ordinal.{0}), α < Cardinal.ord 𝔠 →
      ∀ (prev : ∀ β : Ordinal.{0}, β < α → L),
        ∃ y : L, ∀ (β : Ordinal.{0}) (hβα : β < α),
          Disjoint { z : L | R₁ (prev β hβα) z } { z : L | R₂ y z } := by
    intro α hα prev
    let U : Set L := ⋃ (β : Set.Iio α), { z : L | R₁ (prev β.1 β.2) z }
    have hU_lt : #U < 𝔠 := by
      let f : Set.Iio α → Set (ULift.{1} L) :=
        fun β => ULift.up '' { z : L | R₁ (prev β.1 β.2) z }
      have hU_eq : (ULift.up '' U : Set (ULift.{1} L)) = ⋃ β : Set.Iio α, f β := by
        ext ⟨z⟩
        simp [U, f]
      have hlift_set : ∀ S : Set L,
          #(ULift.up '' S : Set (ULift.{1} L)) = Cardinal.lift.{1, 0} #S := by
        intro S
        have h := Cardinal.lift_mk_eq'.mpr ⟨Equiv.Set.image ULift.up S ULift.up_injective⟩
        simpa using h.symm
      have h1 : Cardinal.lift.{1, 0} #U ≤ Cardinal.sum (fun β : Set.Iio α => #(f β)) := by
        rw [← hlift_set U, hU_eq]
        exact Cardinal.mk_iUnion_le_sum_mk
      have h2 : Cardinal.sum (fun β : Set.Iio α => #(f β)) ≤
          #(Set.Iio α) * Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) := by
        calc Cardinal.sum (fun β : Set.Iio α => #(f β))
            ≤ Cardinal.sum (fun _ : Set.Iio α => Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0})) :=
              Cardinal.sum_le_sum _ _ fun β => by
                rw [hlift_set]
                exact Cardinal.lift_le.{1, 0}.mpr
                  (Cardinal.le_aleph0_iff_set_countable.mpr (hcount (prev β.1 β.2)))
          _ = #(Set.Iio α) * Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) := by
              simp [Cardinal.sum_const]
      have h3 : #(Set.Iio α) * Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) <
          Cardinal.lift.{1, 0} (𝔠 : Cardinal.{0}) := by
        rw [Ordinal.cardinalMk_Iio, ← Cardinal.lift_mul]
        exact Cardinal.lift_lt.mpr
          (Cardinal.mul_lt_of_lt (le_of_lt Cardinal.aleph0_lt_continuum)
            (Cardinal.lt_ord.mp hα) Cardinal.aleph0_lt_continuum)
      exact Cardinal.lift_lt.mp (lt_of_le_of_lt (h1.trans h2) h3)
    have hqU_lt : #(q '' U) < #(Quotient s₂) := by
      rw [hcard]
      exact lt_of_le_of_lt Cardinal.mk_image_le hU_lt
    have hne : (Set.univ \ (q '' U)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle : #(Quotient s₂) ≤ #(q '' U) := by
        calc #(Quotient s₂) = #(Set.univ : Set (Quotient s₂)) := (Cardinal.mk_univ).symm
          _ ≤ #(q '' U) := Cardinal.mk_le_mk_of_subset hempty
      exact not_lt_of_ge hle hqU_lt
    obtain ⟨c, _, hc_not⟩ := hne
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    refine ⟨y, fun β hβα => Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_⟩
    apply hc_not
    refine ⟨z, Set.mem_iUnion.mpr ⟨⟨β, hβα⟩, hz₁⟩, ?_⟩
    exact Quotient.sound (hR₂.symm hz₂)
  let fallback : L :=
    (Quotient.exists_rep (Nonempty.some (Cardinal.mk_ne_zero_iff.mp (by
      rw [hcard]; exact ne_of_gt Cardinal.continuum_pos)))).choose
  let f : Ordinal.{0} → L :=
    WellFoundedLT.fix fun α rec =>
      if hα : α < Cardinal.ord 𝔠 then (hstep α hα rec).choose else fallback
  refine ⟨fun α => f α.1, fun α β hαβ => ?_⟩
  dsimp only
  have hβ_eq : f β.1 = (hstep β.1 β.2 (fun γ _ => f γ)).choose := by
    have := WellFoundedLT.fix_eq (fun α rec =>
      if hα : α < Cardinal.ord 𝔠 then (hstep α hα rec).choose else fallback) β.1
    simpa [f, β.2] using this
  rw [hβ_eq]
  exact (hstep β.1 β.2 (fun γ _ => f γ)).choose_spec α.1 hαβ

/-- Finite corollary of `listing_lemma`: for any `n : ℕ`, there exist `n` elements
`x₀, …, x_{n-1} ∈ L` with `[x_i]_{R₁} ∩ [x_j]_{R₂} = ∅` for all `i < j`. -/
theorem listing_lemma_fin {L : Type} {R₁ R₂ : L → L → Prop}
    (hR₂ : Equivalence R₂)
    (hcount : ∀ x : L, { y : L | R₁ x y }.Countable)
    (hcard : #(Quotient (Setoid.mk R₂ hR₂)) = 𝔠) (n : ℕ) :
    ∃ x : Fin n → L, ∀ i j : Fin n, i < j →
      Disjoint { z : L | R₁ (x i) z } { z : L | R₂ (x j) z } := by
  obtain ⟨seq, hseq⟩ := listing_lemma hR₂ hcount hcard
  have hlt_ord : ∀ m : ℕ, (m : Ordinal.{0}) < Cardinal.ord 𝔠 := fun m => by
    rw [Cardinal.lt_ord]
    simpa using Cardinal.nat_lt_continuum m
  exact ⟨fun i => seq ⟨(i.1 : Ordinal.{0}), hlt_ord i.1⟩, fun i j hij =>
    hseq ⟨(i.1 : Ordinal.{0}), hlt_ord i.1⟩ ⟨(j.1 : Ordinal.{0}), hlt_ord j.1⟩
      (Nat.cast_lt.mpr hij)⟩

end Papers.arxiv_0912_2625
