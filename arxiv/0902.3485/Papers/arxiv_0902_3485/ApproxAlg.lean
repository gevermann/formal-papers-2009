module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Arthur, Rajeev Motwani, Aneesh
   Sharma, Ying Xu, "Pricing strategies for viral marketing on Social Networks",
   arXiv:0902.3485, https://arxiv.org/abs/0902.3485. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0902_3485.GoodVertices
public import Papers.arxiv_0902_3485.Percolation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `StrategyMaxLeaf`, Approximation Guarantee, and Adaptivity Gap (Section 4)

This module formalizes **Lemma 5**, **Lemma 6**, **Theorem 1**, **Corollary 1**, and the
cashback net-profit corollary (`main.tex:795-800`) of Arthur,
Motwani, Sharma, and Xu, *"Pricing strategies for viral marketing on Social Networks"*
(`arXiv:0902.3485`).

## Main definitions

* `Papers.arxiv_0902_3485.HasPaidAction`: Condition 5 specification for a paid action `a` with
  price `c` and adoption probability lower bound `q` above neighbor fraction `f`.
* `Papers.arxiv_0902_3485.strategyMaxLeafRealization`: deterministic non-adaptive strategy
  realized by `StrategyMaxLeaf` for a given subset `S` of coin-flip-free leaves.
* `Papers.arxiv_0902_3485.strategyMaxLeafExpectedRevenue`: expected revenue of the randomized
  non-adaptive strategy `StrategyMaxLeaf` over its independent coin flips on `leaves T \ {s}`.

## Main results

* `Papers.arxiv_0902_3485.strategyMaxLeaf_expectedRevenue_ge`: **Lemma 5** — `StrategyMaxLeaf`
  earns at least `(max g 1 / 300) * (1 - f) * c * q`.
* `Papers.arxiv_0902_3485.optAdaptiveRevenue_le`: **Lemma 6** — every adaptive strategy earns at
  most `2 * max g 1 * L`.
* `Papers.arxiv_0902_3485.strategyMaxLeaf_competitive`: **Theorem 1** — `StrategyMaxLeaf` is
  `600 * K`-competitive against the optimal adaptive strategy.
* `Papers.arxiv_0902_3485.adaptivityGap_le`: **Corollary 1** — the adaptivity gap is at most
  `600 * K`.
* `Papers.arxiv_0902_3485.strategyMaxLeaf_cashback_competitive`: cashback net-profit guarantee
  preserving the constant-factor competitive ratio up to `1 / (1 - z)`.
* `Papers.arxiv_0902_3485.lemma6_literal_fails_zero_good` and
  `Papers.arxiv_0902_3485.lemma6_literal_fails_small_L`: witnesses documenting the two edge-case
  repairs in Lemma 6 (`g = 0` and `L ≥ 1`).
-/

public section

namespace Papers.arxiv_0902_3485

open SimpleGraph MeasureTheory Cslib.GameTheory.Network

universe u

/-! ### `StrategyMaxLeaf` Definition -/

/-- Condition 5 specification for a concrete paid action `a : M.Action` at price `c`. -/
def HasPaidAction (M : BuyerModel.{u}) (f c q : ℝ) (a : M.Action) : Prop :=
  M.price a = c ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
      (σ : NonAdaptiveStrategy V M.Action) (v : V),
      v ∉ S₀ → σ v = a →
      ∀ S : Finset V, S ⊆ G.neighborFinset v →
        (∀ u ∈ S, FreeReachable G S₀ (fun w ↦ σ w = M.freeAction) u) →
        f * (G.degree v : ℝ) < (S.card : ℝ) →
        q ≤ (M.sampleMeasure V).real
          {ω | v ∈ finalActive M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω}

theorem HasModelComplexity.exists_hasPaidAction {M : BuyerModel.{u}} {L f c q : ℝ}
    (hM : HasModelComplexity M L f c q) : ∃ a : M.Action, HasPaidAction M f c q a :=
  hM.exists_paidAction

/-- Deterministic non-adaptive realization of `StrategyMaxLeaf` when the subset `S ⊆ leaves T \ {s}`
of non-seed leaves is chosen to receive the product for free, and all other non-seed leaves are
offered the paid action `a` (`main.tex:548-560`). -/
@[expose] noncomputable def strategyMaxLeafRealization (M : BuyerModel.{u}) {V : Type u}
    [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (s : V)
    (a : M.Action) (S : Finset V) : NonAdaptiveStrategy V M.Action :=
  fun v ↦ if v ∈ (leaves T).erase s \ S then a else M.freeAction

/-- Bernoulli probability weight `((1 + f) / 2)^|S| * ((1 - f) / 2)^(|U| - |S|)` of choosing `S ⊆ U`
as free under independent coins with probability `(1 + f) / 2` (`main.tex:553-556`). -/
@[expose] noncomputable def strategyMaxLeafWeight {V : Type u} (f : ℝ) (U S : Finset V) : ℝ :=
  ((1 + f) / 2) ^ S.card * ((1 - f) / 2) ^ (U.card - S.card)

/-- Expected revenue of the randomized non-adaptive strategy `StrategyMaxLeaf`
(`main.tex:548-560`). -/
@[expose] noncomputable def strategyMaxLeafExpectedRevenue (M : BuyerModel.{u}) {V : Type u}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : SimpleGraph V) [DecidableRel T.Adj] (s : V) (f : ℝ) (a : M.Action) : ℝ :=
  ∑ S ∈ ((leaves T).erase s).powerset,
    strategyMaxLeafWeight f ((leaves T).erase s) S *
      expectedRevenue M G {s}
        (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S))

/-! ### Finite Bernoulli Helpers for Lemma 5 -/

private lemma strategyMaxLeafWeight_nonneg {V : Type u} {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1)
    (U S : Finset V) : 0 ≤ strategyMaxLeafWeight f U S := by
  unfold strategyMaxLeafWeight
  have h1 : 0 ≤ (1 + f) / 2 := by linarith
  have h2 : 0 ≤ (1 - f) / 2 := by linarith
  positivity

private lemma sum_strategyMaxLeafWeight {V : Type u} (f : ℝ) (U : Finset V) :
    ∑ S ∈ U.powerset, strategyMaxLeafWeight f U S = 1 := by
  classical
  have hsub : (1 - f) / 2 = 1 - (1 + f) / 2 := by ring
  unfold strategyMaxLeafWeight
  simp_rw [hsub]
  exact sum_bernoulli_powerset ((1 + f) / 2) U

/-- Expected number of paid elements in `N` under `strategyMaxLeafWeight f N` is
`((1 - f) / 2) * N.card`. -/
private lemma sum_strategyMaxLeafWeight_card_sdiff {V : Type u} [DecidableEq V] (f : ℝ)
    (N : Finset V) :
    ∑ S ∈ N.powerset, strategyMaxLeafWeight f N S * ((N \ S).card : ℝ) =
      ((1 - f) / 2) * (N.card : ℝ) := by
  have hcard : ∀ S ∈ N.powerset,
      ((N \ S).card : ℝ) = ∑ u ∈ N, if u ∉ S then (1 : ℝ) else 0 := fun S _ ↦ by
    rw [Finset.sum_boole, Finset.filter_notMem_eq_sdiff]
  calc ∑ S ∈ N.powerset, strategyMaxLeafWeight f N S * ((N \ S).card : ℝ)
      = ∑ S ∈ N.powerset, ∑ u ∈ N,
          strategyMaxLeafWeight f N S * (if u ∉ S then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [hcard S hS, Finset.mul_sum]
    _ = ∑ u ∈ N, ∑ S ∈ N.powerset,
          strategyMaxLeafWeight f N S * (if u ∉ S then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ u ∈ N, ((1 - f) / 2) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hfilt : ∑ S ∈ N.powerset,
              strategyMaxLeafWeight f N S * (if u ∉ S then (1 : ℝ) else 0) =
            ∑ S ∈ (N.erase u).powerset, strategyMaxLeafWeight f N S := by
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [← Finset.sum_filter]
          have hfeq : N.powerset.filter (fun S ↦ u ∉ S) = (N.erase u).powerset := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
          rw [hfeq]
        rw [hfilt]
        have hfac : ∑ S ∈ (N.erase u).powerset, strategyMaxLeafWeight f N S =
            ((1 - f) / 2) * ∑ S ∈ (N.erase u).powerset, strategyMaxLeafWeight f (N.erase u) S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          unfold strategyMaxLeafWeight
          have hle : S.card ≤ (N.erase u).card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          have hNcard : N.card = (N.erase u).card + 1 :=
            (Finset.card_erase_add_one hu).symm
          have hsub : N.card - S.card = ((N.erase u).card - S.card) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hfac, sum_strategyMaxLeafWeight, mul_one]
    _ = ((1 - f) / 2) * (N.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Finite Markov inequality: the probability that at most fraction `1 - f` of `N` are paid is
at least `1 / 2`. -/
private lemma sum_strategyMaxLeafWeight_good_ge_half {V : Type u} [DecidableEq V]
    {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (N : Finset V) :
    (1 / 2 : ℝ) ≤
      ∑ S ∈ N.powerset.filter (fun S ↦ ((N \ S).card : ℝ) ≤ (1 - f) * (N.card : ℝ)),
        strategyMaxLeafWeight f N S := by
  let good := N.powerset.filter (fun S ↦ ((N \ S).card : ℝ) ≤ (1 - f) * (N.card : ℝ))
  let bad := N.powerset.filter (fun S ↦ ¬(((N \ S).card : ℝ) ≤ (1 - f) * (N.card : ℝ)))
  have hsum_one : (∑ S ∈ good, strategyMaxLeafWeight f N S) +
      (∑ S ∈ bad, strategyMaxLeafWeight f N S) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_strategyMaxLeafWeight]
  by_cases hN : N = ∅
  · subst hN
    have hbad : bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS; simp [bad] at hS
    rw [hbad, Finset.sum_empty, add_zero] at hsum_one
    linarith
  · have hNpos : (0 : ℝ) < (N.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN))
    have h1f : 0 < 1 - f := sub_pos.mpr hf1
    have hmarkov : (∑ S ∈ bad, strategyMaxLeafWeight f N S) * ((1 - f) * (N.card : ℝ)) ≤
        ((1 - f) / 2) * (N.card : ℝ) := by
      rw [← sum_strategyMaxLeafWeight_card_sdiff f N, Finset.sum_mul]
      calc ∑ S ∈ bad, strategyMaxLeafWeight f N S * ((1 - f) * (N.card : ℝ))
          ≤ ∑ S ∈ bad, strategyMaxLeafWeight f N S * ((N \ S).card : ℝ) := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hlt : (1 - f) * (N.card : ℝ) < ((N \ S).card : ℝ) :=
              lt_of_not_ge (Finset.mem_filter.mp hS).2
            exact mul_le_mul_of_nonneg_left hlt.le (strategyMaxLeafWeight_nonneg hf0 hf1 N S)
        _ ≤ ∑ S ∈ N.powerset, strategyMaxLeafWeight f N S * ((N \ S).card : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ ↦ ?_
            exact mul_nonneg (strategyMaxLeafWeight_nonneg hf0 hf1 N S) (Nat.cast_nonneg _)
    have hbad_le : ∑ S ∈ bad, strategyMaxLeafWeight f N S ≤ 1 / 2 := by
      have hpos : 0 < (1 - f) * (N.card : ℝ) := mul_pos h1f hNpos
      nlinarith
    linarith

/-- Product factorization of `strategyMaxLeafWeight` over a disjoint union `A ∪ B`. -/
private lemma sum_strategyMaxLeafWeight_union {V : Type u} [DecidableEq V]
    (f : ℝ) {A B : Finset V} (hdisj : Disjoint A B) (g : Finset V → ℝ) :
    ∑ S ∈ (A ∪ B).powerset, strategyMaxLeafWeight f (A ∪ B) S * g (S ∩ A) =
      ∑ S₁ ∈ A.powerset, strategyMaxLeafWeight f A S₁ * g S₁ := by
  have hbij : ∑ S ∈ (A ∪ B).powerset, strategyMaxLeafWeight f (A ∪ B) S * g (S ∩ A) =
      ∑ p ∈ A.powerset ×ˢ B.powerset,
        strategyMaxLeafWeight f (A ∪ B) (p.1 ∪ p.2) * g p.1 := by
    refine (Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_powerset.mpr
        (Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁
      obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
      have hsub1a := Finset.mem_powerset.mp h1a
      have hsub1b := Finset.mem_powerset.mp h1b
      have hsub2a := Finset.mem_powerset.mp h2a
      have hsub2b := Finset.mem_powerset.mp h2b
      ext x
      · constructor
        · intro hx
          have : x ∈ p₂.1 ∪ p₂.2 := heq ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp this with h | h
          · exact h
          · exact (Finset.disjoint_left.mp hdisj (hsub1a hx) (hsub2b h)).elim
        · intro hx
          have : x ∈ p₁.1 ∪ p₁.2 := heq.symm ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp this with h | h
          · exact h
          · exact (Finset.disjoint_left.mp hdisj (hsub2a hx) (hsub1b h)).elim
      · constructor
        · intro hx
          have : x ∈ p₂.1 ∪ p₂.2 := heq ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp this with h | h
          · exact (Finset.disjoint_left.mp hdisj (hsub2a h) (hsub1b hx)).elim
          · exact h
        · intro hx
          have : x ∈ p₁.1 ∪ p₁.2 := heq.symm ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp this with h | h
          · exact (Finset.disjoint_left.mp hdisj (hsub1a h) (hsub2b hx)).elim
          · exact h
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      refine ⟨(S ∩ A, S ∩ B), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ (Finset.mem_union.mp (hsub hx)).elim (fun ha ↦ Or.inl ⟨hx, ha⟩)
          (fun hb ↦ Or.inr ⟨hx, hb⟩)⟩
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have hsub1 := Finset.mem_powerset.mp h1
      have hsub2 := Finset.mem_powerset.mp h2
      congr 2
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun hx ↦ ⟨Or.inl hx, hsub1 hx⟩,
        fun ⟨h12, hxA⟩ ↦ h12.elim id (fun h ↦ (Finset.disjoint_left.mp hdisj hxA (hsub2 h)).elim)⟩
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
  have hle1 : S₁.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hS₁)
  have hfac : ∀ S₂ ∈ B.powerset,
      strategyMaxLeafWeight f (A ∪ B) (S₁ ∪ S₂) =
        strategyMaxLeafWeight f A S₁ * strategyMaxLeafWeight f B S₂ := fun S₂ hS₂ ↦ by
    have hle2 : S₂.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hS₂)
    have hdisj12 : Disjoint S₁ S₂ :=
      Disjoint.mono (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂) hdisj
    unfold strategyMaxLeafWeight
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj12]
    have hsub :
        A.card + B.card - (S₁.card + S₂.card) = (A.card - S₁.card) + (B.card - S₂.card) := by
      omega
    rw [hsub, pow_add, pow_add]; ring
  calc ∑ S₂ ∈ B.powerset, strategyMaxLeafWeight f (A ∪ B) (S₁ ∪ S₂) * g S₁
      = ∑ S₂ ∈ B.powerset,
          (strategyMaxLeafWeight f A S₁ * g S₁) * strategyMaxLeafWeight f B S₂ := by
        refine Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
        rw [hfac S₂ hS₂]; ring
    _ = (strategyMaxLeafWeight f A S₁ * g S₁) * ∑ S₂ ∈ B.powerset, strategyMaxLeafWeight f B S₂ :=
        (Finset.mul_sum ..).symm
    _ = strategyMaxLeafWeight f A S₁ * g S₁ := by rw [sum_strategyMaxLeafWeight, mul_one]

/-! ### Lemma 5: Revenue Lower Bound for `StrategyMaxLeaf` -/

/-- Every vertex outside `leaves T \ {s}` is `FreeReachable` from `{s}` under every realization of
`StrategyMaxLeaf`. -/
private lemma freeReachable_of_notMem_payLeaves (M : BuyerModel.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] {G T : SimpleGraph V} [DecidableRel T.Adj]
    (hTle : T ≤ G) (hTtree : T.IsTree) (s : V) (a : M.Action) (S : Finset V)
    {u : V} (hu : u ∉ (leaves T).erase s) :
    FreeReachable G {s}
      (fun w ↦ strategyMaxLeafRealization M T s a S w = M.freeAction) u := by
  classical
  obtain ⟨p, hp⟩ := hTtree.connected.exists_isPath s u
  have hinter : ∀ x ∈ p.support, x ≠ s → x ∉ (leaves T).erase s := by
    intro x hx hxs
    by_cases hxu : x = u
    · exact hxu ▸ hu
    · intro hmem
      have hdeg1 : T.degree x = 1 := mem_leaves.mp (Finset.mem_erase.mp hmem).2
      let q₁ := p.takeUntil x hx
      let q₂ := p.dropUntil x hx
      have hqeq : q₁.append q₂ = p := p.take_spec hx
      have hq₁_ne : ¬q₁.Nil := fun hn ↦ hxs (Walk.Nil.eq hn).symm
      have hq₂_ne : ¬q₂.Nil := fun hn ↦ hxu (Walk.Nil.eq hn)
      have hadj1 : T.Adj x q₁.penultimate := (q₁.adj_penultimate hq₁_ne).symm
      have hadj2 : T.Adj x q₂.snd := q₂.adj_snd hq₂_ne
      have hne_nb : q₁.penultimate ≠ q₂.snd := by
        intro heq
        have hnodup := hp.support_nodup
        rw [← hqeq, Walk.support_append] at hnodup
        have hmem1 : q₁.penultimate ∈ q₁.support := Walk.getVert_mem_support q₁ (q₁.length - 1)
        have hmem2 : q₂.snd ∈ q₂.support.tail := by
          cases hq₂ : q₂ with
          | nil => exact (hq₂_ne (hq₂ ▸ Walk.Nil.nil)).elim
          | cons _ r => simp [Walk.snd]
        exact List.disjoint_of_nodup_append hnodup hmem1 (heq ▸ hmem2)
      have hsub : ({q₁.penultimate, q₂.snd} : Finset V) ⊆ T.neighborFinset x := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl <;> assumption
      have h2 : 2 ≤ T.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_pair hne_nb) ▸ Finset.card_le_card hsub
      omega
  have hwalk : ∀ {x y : V} (q : T.Walk x y),
      (∀ z ∈ q.support, z ≠ s → z ∉ (leaves T).erase s) →
      FreeReachable G {s} (fun w ↦ strategyMaxLeafRealization M T s a S w = M.freeAction) x →
      FreeReachable G {s} (fun w ↦ strategyMaxLeafRealization M T s a S w = M.freeAction) y := by
    intro x y q
    induction q with
    | nil => intro _ hx; exact hx
    | @cons x y z hxy r ih =>
      intro hq hx
      have hy : FreeReachable G {s}
          (fun w ↦ strategyMaxLeafRealization M T s a S w = M.freeAction) y := by
        by_cases hys : y = s
        · subst hys; exact .seed (Finset.mem_singleton_self y)
        · have hnot : y ∉ (leaves T).erase s := hq y (by simp) hys
          refine .step hx (hTle hxy) ?_
          simp [strategyMaxLeafRealization, hnot]
      exact ih (fun w hw ↦ hq w (List.mem_cons_of_mem _ hw)) hy
  exact hwalk p hinter (.seed (Finset.mem_singleton_self s))

/-- Every non-seed leaf `v ∈ leaves T \ {s}` of a tree `T` has a `T`-neighbor outside
`leaves T \ {s}`. -/
private lemma exists_tree_nbr_notMem_payLeaves {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hTtree : T.IsTree) (s v : V)
    (hv : v ∈ (leaves T).erase s) :
    ∃ u : V, T.Adj v u ∧ u ∉ (leaves T).erase s := by
  classical
  have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
  have hdv : T.degree v = 1 := mem_leaves.mp (Finset.mem_erase.mp hv).2
  obtain ⟨u, hvu, huniq_v⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdv
  refine ⟨u, hvu, fun hu ↦ ?_⟩
  have hus : u ≠ s := (Finset.mem_erase.mp hu).1
  have hdu : T.degree u = 1 := mem_leaves.mp (Finset.mem_erase.mp hu).2
  obtain ⟨_, _, huniq_u⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdu
  have hproper : ({v, u} : Finset V) ≠ Finset.univ := fun heq ↦ by
    have hs : s ∈ ({v, u} : Finset V) := heq ▸ Finset.mem_univ s
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    exact hs.elim hvs.symm hus.symm
  obtain ⟨e, heT, x, hx, y, hy, heq⟩ :=
    SimpleGraph.exists_isOutgoingEdge hTtree.connected ⟨v, by simp⟩ hproper
  have hxy : T.Adj x y := T.mem_edgeSet.mp (heq ▸ heT)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl
  · exact hy (Or.inr (huniq_v y hxy))
  · exact hy (Or.inl ((huniq_u y hxy).trans (huniq_u v hvu.symm).symm))

/-- **Lemma 5** (`\label{lem:strategybound}`, `main.tex:714-749`): on any finite connected graph `G`
(`|V| ≥ 2`) with `g = (goodVertices G).card` good vertices and any `2`-approximate max-leaf
spanning tree `T`, `StrategyMaxLeaf` achieves expected revenue at least
`(max g 1 / 300) * (1 - f) * c * q`. -/
theorem strategyMaxLeaf_expectedRevenue_ge {M : BuyerModel.{u}} {L f c q : ℝ}
    (hM : HasModelComplexity M L f c q) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : IsTwoApproxMaxLeaf G T) (s : V)
    (a : M.Action) (ha : HasPaidAction M f c q a) :
    ((max (goodVertices G).card 1 : ℕ) : ℝ) / 300 * ((1 - f) * c * q) ≤
      strategyMaxLeafExpectedRevenue M G T s f a := by
  classical
  let U : Finset V := (leaves T).erase s
  have hf0 : 0 ≤ f := hM.f_nonneg
  have hf1 : f < 1 := hM.f_lt_one
  have hc0 : 0 < c := hM.c_pos
  have hq0 : 0 < q := hM.q_pos
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  -- Step 1: swap sums and lower-bound by the sum over `v ∈ U`.
  have hsum_swap : strategyMaxLeafExpectedRevenue M G T s f a =
      ∑ v : V, ∑ S ∈ U.powerset,
        strategyMaxLeafWeight f U S *
          expectedVertexRevenue M G {s}
            (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S)) v := by
    unfold strategyMaxLeafExpectedRevenue
    simp_rw [expectedRevenue_eq_sum_expectedVertexRevenue, Finset.mul_sum]
    exact Finset.sum_comm
  have hge_U : ∑ v ∈ U, ((1 / 4 : ℝ) * (1 - f) * c * q) ≤
      strategyMaxLeafExpectedRevenue M G T s f a := by
    rw [hsum_swap]
    have hsub : ∑ v ∈ U, ∑ S ∈ U.powerset,
          strategyMaxLeafWeight f U S *
            expectedVertexRevenue M G {s}
              (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S)) v ≤
        ∑ v : V, ∑ S ∈ U.powerset,
          strategyMaxLeafWeight f U S *
            expectedVertexRevenue M G {s}
              (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S)) v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun v _ _ ↦
        Finset.sum_nonneg fun S _ ↦
          mul_nonneg (strategyMaxLeafWeight_nonneg hf0 hf1 U S)
            (expectedVertexRevenue_nonneg M G {s} _ v)
    refine (Finset.sum_le_sum fun v hv ↦ ?_).trans hsub
    -- Step 2: fix `v ∈ U` and bound its expected revenue by `(1 / 4) * (1 - f) * c * q`.
    have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
    let N : Finset V := G.neighborFinset v ∩ U
    have hvN : v ∉ N := fun hm ↦
      G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp (Finset.mem_inter.mp hm).1)
    have hN_lt_deg : N.card < G.degree v := by
      obtain ⟨u₀, hvu₀, hu₀U⟩ := exists_tree_nbr_notMem_payLeaves hT.1.2 s v hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
      intro heq
      have hm : u₀ ∈ N := heq ▸ (SimpleGraph.mem_neighborFinset G v u₀).mpr (hT.1.1 hvu₀)
      exact hu₀U (Finset.mem_inter.mp hm).2
    let P : Finset V := insert v N
    have hPU : P ⊆ U := Finset.insert_subset_iff.mpr ⟨hv, Finset.inter_subset_right⟩
    let R : Finset V := U \ P
    have hdisj_PR : Disjoint P R := disjoint_sdiff_self_right
    have hunion_PR : P ∪ R = U := Finset.union_sdiff_of_subset hPU
    let g : Finset V → ℝ := fun S_P ↦
      if v ∉ S_P ∧ ((N \ S_P).card : ℝ) ≤ (1 - f) * (N.card : ℝ) then c * q else 0
    have hpt : ∀ S ∈ U.powerset,
        g (S ∩ P) ≤ expectedVertexRevenue M G {s}
          (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S)) v := by
      intro S _
      dsimp only [g]
      split_ifs with hcond
      · rcases hcond with ⟨hvSP, hcard_le⟩
        have hvS : v ∉ S := fun hm ↦ hvSP (Finset.mem_inter.mpr ⟨hm, Finset.mem_insert_self v N⟩)
        let σ := strategyMaxLeafRealization M T s a S
        have hvL : v ∈ leaves T := (Finset.mem_erase.mp hv).2
        have hσv : σ v = a := by simp [σ, strategyMaxLeafRealization, hvs, hvL, hvS]
        let FreeNbrs : Finset V := G.neighborFinset v \ (N \ S)
        have hFreeNbrs_sub : FreeNbrs ⊆ G.neighborFinset v := Finset.sdiff_subset
        have hFreeNbrs_reach :
            ∀ u ∈ FreeNbrs, FreeReachable G {s} (fun w ↦ σ w = M.freeAction) u := by
          intro u hu
          have hu_nb : u ∈ G.neighborFinset v := (Finset.mem_sdiff.mp hu).1
          have hu_not_NS : u ∉ N \ S := (Finset.mem_sdiff.mp hu).2
          by_cases huU : u ∈ U
          · have huS : u ∈ S := by
              by_contra huS
              exact hu_not_NS (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hu_nb, huU⟩, huS⟩)
            obtain ⟨w₀, huw₀, hw₀U⟩ := exists_tree_nbr_notMem_payLeaves hT.1.2 s u huU
            have hw₀_reach := freeReachable_of_notMem_payLeaves M hT.1.1 hT.1.2 s a S hw₀U
            refine .step hw₀_reach (hT.1.1 huw₀.symm) ?_
            simp [σ, strategyMaxLeafRealization, huS]
          · exact freeReachable_of_notMem_payLeaves M hT.1.1 hT.1.2 s a S huU
        have hNS_eq : N \ (S ∩ P) = N \ S := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, P, Finset.mem_insert]
          exact ⟨fun ⟨hxN, h⟩ ↦ ⟨hxN, fun hxS ↦ h ⟨hxS, Or.inr hxN⟩⟩,
            fun ⟨hxN, hxS⟩ ↦ ⟨hxN, fun h ↦ hxS h.1⟩⟩
        rw [hNS_eq] at hcard_le
        have hNS_sub : N \ S ⊆ G.neighborFinset v :=
          Finset.sdiff_subset.trans Finset.inter_subset_left
        have hFree_card : (FreeNbrs.card : ℝ) + ((N \ S).card : ℝ) = (G.degree v : ℝ) := by
          have := Finset.card_sdiff_add_card_eq_card hNS_sub
          rw [SimpleGraph.card_neighborFinset_eq_degree] at this
          exact_mod_cast this
        have hstrict : f * (G.degree v : ℝ) < (FreeNbrs.card : ℝ) := by
          have hN_lt_real : (N.card : ℝ) < (G.degree v : ℝ) := Nat.cast_lt.mpr hN_lt_deg
          nlinarith
        have hq_le := ha.2 G {s} σ v (by simp [hvs]) hσv FreeNbrs hFreeNbrs_sub hFreeNbrs_reach
          hstrict
        rw [expectedVertexRevenue_nonAdaptive_eq]
        simp only [Finset.mem_singleton, hvs, ↓reduceIte]
        rw [show strategyMaxLeafRealization M T s a S = σ from rfl, hσv, ha.1]
        exact mul_le_mul_of_nonneg_left hq_le hc0.le
      · exact expectedVertexRevenue_nonneg M G {s} _ v
    have hstep1 : ∑ S ∈ P.powerset, strategyMaxLeafWeight f P S * g S ≤
        ∑ S ∈ U.powerset, strategyMaxLeafWeight f U S *
          expectedVertexRevenue M G {s}
            (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S)) v := by
      rw [← sum_strategyMaxLeafWeight_union f hdisj_PR g, hunion_PR]
      exact Finset.sum_le_sum fun S hS ↦
        mul_le_mul_of_nonneg_left (hpt S hS) (strategyMaxLeafWeight_nonneg hf0 hf1 U S)
    have hstep2 : (1 / 4 : ℝ) * (1 - f) * c * q ≤
        ∑ S ∈ P.powerset, strategyMaxLeafWeight f P S * g S := by
      rw [show P = insert v N from rfl, Finset.sum_powerset_insert hvN]
      have hzero_ins : ∑ S ∈ N.powerset,
            strategyMaxLeafWeight f (insert v N) (insert v S) * g (insert v S) = 0 :=
        Finset.sum_eq_zero fun S _ ↦ by simp [g]
      rw [hzero_ins, add_zero]
      have hfac : ∑ S ∈ N.powerset, strategyMaxLeafWeight f (insert v N) S * g S =
          ((1 - f) / 2) * (c * q) *
            ∑ S ∈ N.powerset.filter (fun S ↦ ((N \ S).card : ℝ) ≤ (1 - f) * (N.card : ℝ)),
              strategyMaxLeafWeight f N S := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hvS : v ∉ S := fun hm ↦ hvN (Finset.mem_powerset.mp hS hm)
        dsimp only [g]
        by_cases hle : ((N \ S).card : ℝ) ≤ (1 - f) * (N.card : ℝ)
        · simp only [hvS, not_false_eq_true, hle, and_self, ↓reduceIte]
          unfold strategyMaxLeafWeight
          have hcard_le : S.card ≤ N.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          rw [Finset.card_insert_of_notMem hvN]
          have hsub : N.card + 1 - S.card = (N.card - S.card) + 1 := by omega
          rw [hsub, pow_succ]; ring
        · simp only [hvS, not_false_eq_true, hle, and_false, ↓reduceIte, mul_zero]
      rw [hfac]
      have hhalf := sum_strategyMaxLeafWeight_good_ge_half hf0 hf1 N
      have hpos : 0 ≤ ((1 - f) / 2) * (c * q) := by positivity
      nlinarith
    exact hstep2.trans hstep1
  -- Step 3: lower-bound `U.card ≥ max g 1 / 75` from Lemma 4.
  have hL4 := twoApproxMaxLeaf_leaves_ge G hconn hcard hT
  have hUcard : ((max (goodVertices G).card 1 : ℕ) : ℝ) / 75 ≤ (U.card : ℝ) := by
    have hU_ge : ((leaves T).card : ℝ) - 1 ≤ (U.card : ℝ) := by
      have h1 : (leaves T).card - 1 ≤ U.card := by
        by_cases hsL : s ∈ leaves T
        · rw [show U = (leaves T).erase s from rfl, Finset.card_erase_of_mem hsL]
        · rw [show U = (leaves T).erase s from rfl, Finset.erase_eq_of_notMem hsL]; omega
      have h2 : 1 ≤ (leaves T).card := by
        have : (2 : ℝ) ≤ ((leaves T).card : ℝ) := le_trans (le_max_right _ _) hL4
        exact_mod_cast (by linarith : (1 : ℝ) ≤ ((leaves T).card : ℝ))
      have hcast : (((leaves T).card - 1 : ℕ) : ℝ) = ((leaves T).card : ℝ) - 1 := by
        simpa using Nat.cast_sub h2
      linarith [show (((leaves T).card - 1 : ℕ) : ℝ) ≤ (U.card : ℝ) from Nat.cast_le.mpr h1]
    have hU1 : (1 : ℝ) ≤ (U.card : ℝ) := by
      have h2 : (2 : ℝ) ≤ ((leaves T).card : ℝ) := le_trans (le_max_right _ _) hL4
      linarith
    have hUg : ((goodVertices G).card : ℝ) / 50 - 1 / 2 ≤ (U.card : ℝ) := by
      have h1 : ((goodVertices G).card : ℝ) / 50 + 1 / 2 ≤ ((leaves T).card : ℝ) :=
        le_trans (le_max_left _ _) hL4
      linarith
    by_cases hg : (goodVertices G).card ≤ 75
    · have hmax : (max (goodVertices G).card 1 : ℕ) ≤ 75 := by omega
      have hmaxR : ((max (goodVertices G).card 1 : ℕ) : ℝ) ≤ 75 := Nat.cast_le.mpr hmax
      linarith
    · have hmax : max (goodVertices G).card 1 = (goodVertices G).card := by omega
      rw [hmax]
      have hgR : (75 : ℝ) ≤ ((goodVertices G).card : ℝ) := by exact_mod_cast (by omega : 75 ≤ _)
      linarith
  have hUsum : ∑ _v ∈ U, ((1 / 4 : ℝ) * (1 - f) * c * q) =
      (U.card : ℝ) * ((1 / 4 : ℝ) * (1 - f) * c * q) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hUsum] at hge_U
  have hprod_nonneg : 0 ≤ (1 - f) * c * q := by positivity
  have hfinal : ((max (goodVertices G).card 1 : ℕ) : ℝ) / 300 * ((1 - f) * c * q) ≤
      (U.card : ℝ) * ((1 / 4 : ℝ) * (1 - f) * c * q) := by
    nlinarith
  exact hfinal.trans hge_U

/-! ### Lemma 6: Optimal Adaptive Revenue Upper Bound -/

/-- Cover-sum inequality: if `f ≥ 0` and every `v ∈ R` appears in some list in `paths`, then
`∑ v ∈ R, f v ≤ (paths.map fun ps ↦ ∑ v ∈ ps.toFinset, f v).sum`. -/
private lemma sum_le_list_sum_toFinset {V : Type u} [DecidableEq V] (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v) (paths : List (List V)) :
    ∀ R : Finset V, (∀ v ∈ R, ∃ ps ∈ paths, v ∈ ps) →
      ∑ v ∈ R, f v ≤ (paths.map fun ps ↦ ∑ v ∈ ps.toFinset, f v).sum := by
  induction paths with
  | nil =>
    intro R hR
    have hRemp : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      obtain ⟨_, h, _⟩ := hR v hv; exact List.not_mem_nil h
    subst hRemp; simp
  | cons p rest ih =>
    intro R hR
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ∑ v ∈ R, f v = (∑ v ∈ R ∩ p.toFinset, f v) + (∑ v ∈ R \ p.toFinset, f v) := by
      have hunion : R ∩ p.toFinset ∪ R \ p.toFinset = R := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), hunion]
    rw [hsplit]
    refine add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ ↦ hf v)
      (ih (R \ p.toFinset) fun v hv ↦ ?_)
    obtain ⟨hvR, hvp⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨ps, hps, hvps⟩ := hR v hvR
    rcases List.mem_cons.mp hps with rfl | hrest
    · exact (hvp (List.mem_toFinset.mpr hvps)).elim
    · exact ⟨ps, hrest, hvps⟩

/-- **Lemma 6** (`\label{lem:optbound}`, `main.tex:754-773`, repaired for `g = 0` and `L ≥ 1`):
on any finite connected graph `G`, every adaptive strategy achieves expected revenue at most
`2 * max g 1 * L`. -/
theorem optAdaptiveRevenue_le {M : BuyerModel.{u}} {L f c q : ℝ}
    (hM : HasModelComplexity M L f c q) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (s : V) :
    optAdaptiveRevenue M G {s} ≤ 2 * ((max (goodVertices G).card 1 : ℕ) : ℝ) * L := by
  classical
  refine optAdaptiveRevenue_le_of_forall M G {s} fun π ↦ ?_
  obtain ⟨paths, hseg, hcov, hlen_ne, hlen_emp⟩ := exists_primitivePath_decomp G hconn s
  let A : Finset V := deg3Vertices G
  let R : Finset V := Finset.univ \ (A ∪ {s})
  have hpart : expectedRevenue M G {s} π =
      (∑ v ∈ A ∪ {s}, expectedVertexRevenue M G {s} π v) +
        (∑ v ∈ R, expectedVertexRevenue M G {s} π v) := by
    rw [expectedRevenue_eq_sum_expectedVertexRevenue,
      ← Finset.sum_union (disjoint_sdiff_self_right : Disjoint (A ∪ {s}) R),
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hA_bound : ∑ v ∈ A ∪ {s}, expectedVertexRevenue M G {s} π v ≤ (A.card : ℝ) := by
    have hs0 : expectedVertexRevenue M G {s} π s = 0 := by
      rw [expectedVertexRevenue_eq_integral]
      have hzero : (fun ω ↦ vertexRevenue M G {s} π ω s) = fun _ ↦ (0 : ℝ) := by
        ext ω
        exact vertexRevenue_eq_zero_of_mem_seed M G {s} π ω (Finset.mem_singleton_self s)
      rw [hzero, integral_zero]
    have hAs : ∑ v ∈ A ∪ {s}, expectedVertexRevenue M G {s} π v =
        ∑ v ∈ A, expectedVertexRevenue M G {s} π v := by
      by_cases hsA : s ∈ A
      · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hsA)]
      · rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hsA), Finset.sum_singleton, hs0,
          add_zero]
    rw [hAs]
    calc ∑ v ∈ A, expectedVertexRevenue M G {s} π v
        ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ expectedVertexRevenue_le_one M G {s} π v
      _ = (A.card : ℝ) := by simp
  have hR_bound : ∑ v ∈ R, expectedVertexRevenue M G {s} π v ≤ (paths.length : ℝ) * L := by
    have hcovR : ∀ v ∈ R, ∃ ps ∈ paths, v ∈ ps := fun v hv ↦ by
      have hnot := (Finset.mem_sdiff.mp hv).2
      rw [Finset.mem_union, Finset.mem_singleton, not_or] at hnot
      exact hcov v hnot.1 hnot.2
    have h1 := sum_le_list_sum_toFinset (expectedVertexRevenue M G {s} π)
      (expectedVertexRevenue_nonneg M G {s} π) paths R hcovR
    have h2 : (paths.map fun ps ↦ ∑ v ∈ ps.toFinset, expectedVertexRevenue M G {s} π v).sum ≤
        (paths.length : ℝ) * L := by
      have hle : ∀ x ∈ paths.map (fun ps ↦ ∑ v ∈ ps.toFinset, expectedVertexRevenue M G {s} π v),
          x ≤ L := by
        intro x hx
        obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp hx
        exact hM.path_revenue_le G {s} ps (hseg ps hps) π
      have hsum := List.sum_le_length_nsmul
        (paths.map fun ps ↦ ∑ v ∈ ps.toFinset, expectedVertexRevenue M G {s} π v) L hle
      simpa [nsmul_eq_mul] using hsum
    exact h1.trans h2
  have hL1 : 1 ≤ L := hM.one_le_L
  rw [hpart]
  by_cases hA : A = ∅
  · have hA0 : A.card = 0 := Finset.card_eq_zero.mpr hA
    have hlen2 : (paths.length : ℝ) ≤ 2 := Nat.cast_le.mpr (hlen_emp hA)
    have hmax1 : (1 : ℝ) ≤ ((max (goodVertices G).card 1 : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (le_max_right _ _)
    rw [hA0, Nat.cast_zero] at hA_bound
    nlinarith
  · have hAne : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have hAg : A.card ≤ (goodVertices G).card :=
      Finset.card_le_card (deg3Vertices_subset_goodVertices G)
    have hg1 : 1 ≤ (goodVertices G).card := hAne.trans hAg
    have hlen : paths.length ≤ (goodVertices G \ A).card + 1 :=
      hlen_ne (Finset.nonempty_iff_ne_empty.mpr hA)
    have hsdiff : (goodVertices G \ A).card + A.card = (goodVertices G).card :=
      Finset.card_sdiff_add_card_eq_card (deg3Vertices_subset_goodVertices G)
    have hlenR : (paths.length : ℝ) ≤ ((goodVertices G).card : ℝ) - (A.card : ℝ) + 1 := by
      have : paths.length + A.card ≤ (goodVertices G).card + 1 := by omega
      have hcast : (paths.length : ℝ) + (A.card : ℝ) ≤ ((goodVertices G).card : ℝ) + 1 := by
        exact_mod_cast this
      linarith
    have hmax : max (goodVertices G).card 1 = (goodVertices G).card := by omega
    rw [hmax]
    have hgR : (1 : ℝ) ≤ ((goodVertices G).card : ℝ) := Nat.one_le_cast.mpr hg1
    have hAR : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-! ### Theorem 1, Corollary 1, and Cashback Corollary -/

/-- **Theorem 1** (`\label{thm:approx}`, `main.tex:778-788`): `StrategyMaxLeaf` is `600 * K`-
competitive against the optimal adaptive strategy on every finite connected social network
(`|V| ≥ 2`). -/
theorem strategyMaxLeaf_competitive {M : BuyerModel.{u}} {L f c q : ℝ}
    (hM : HasModelComplexity M L f c q) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : IsTwoApproxMaxLeaf G T) (s : V)
    (a : M.Action) (ha : HasPaidAction M f c q a) :
    optAdaptiveRevenue M G {s} ≤
      600 * modelComplexity L f c q * strategyMaxLeafExpectedRevenue M G T s f a := by
  have h5 := strategyMaxLeaf_expectedRevenue_ge hM G hconn hcard T hT s a ha
  have h6 := optAdaptiveRevenue_le hM G hconn s
  have hden : 0 < (1 - f) * c * q := by
    have := sub_pos.mpr hM.f_lt_one; have := hM.c_pos; have := hM.q_pos; positivity
  have hK : 0 < modelComplexity L f c q := hM.modelComplexity_pos
  have hmul : 600 * modelComplexity L f c q *
      (((max (goodVertices G).card 1 : ℕ) : ℝ) / 300 * ((1 - f) * c * q)) =
      2 * ((max (goodVertices G).card 1 : ℕ) : ℝ) * L := by
    rw [modelComplexity_eq]
    have h1f : (1 - f) ≠ 0 := (sub_pos.mpr hM.f_lt_one).ne'
    have hc : c ≠ 0 := hM.c_pos.ne'
    have hq : q ≠ 0 := hM.q_pos.ne'
    field_simp [h1f, hc, hq]
    ring
  calc optAdaptiveRevenue M G {s}
      ≤ 2 * ((max (goodVertices G).card 1 : ℕ) : ℝ) * L := h6
    _ = 600 * modelComplexity L f c q *
          (((max (goodVertices G).card 1 : ℕ) : ℝ) / 300 * ((1 - f) * c * q)) := hmul.symm
    _ ≤ 600 * modelComplexity L f c q * strategyMaxLeafExpectedRevenue M G T s f a :=
        mul_le_mul_of_nonneg_left h5 (by positivity)

/-- `StrategyMaxLeaf` expected revenue is a convex combination of deterministic non-adaptive
strategies, hence bounded above by `optNonAdaptiveRevenue`. -/
theorem strategyMaxLeafExpectedRevenue_le_optNonAdaptive (M : BuyerModel.{u}) {V : Type u}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : SimpleGraph V) [DecidableRel T.Adj] (s : V) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1)
    (a : M.Action) :
    strategyMaxLeafExpectedRevenue M G T s f a ≤ optNonAdaptiveRevenue M G {s} := by
  unfold strategyMaxLeafExpectedRevenue
  calc ∑ S ∈ ((leaves T).erase s).powerset,
          strategyMaxLeafWeight f ((leaves T).erase s) S *
            expectedRevenue M G {s}
              (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S))
      ≤ ∑ S ∈ ((leaves T).erase s).powerset,
          strategyMaxLeafWeight f ((leaves T).erase s) S * optNonAdaptiveRevenue M G {s} :=
        Finset.sum_le_sum fun S _ ↦
          mul_le_mul_of_nonneg_left (expectedRevenue_le_optNonAdaptiveRevenue M G {s} _)
            (strategyMaxLeafWeight_nonneg hf0 hf1 _ S)
    _ = (∑ S ∈ ((leaves T).erase s).powerset,
          strategyMaxLeafWeight f ((leaves T).erase s) S) * optNonAdaptiveRevenue M G {s} :=
        (Finset.sum_mul ..).symm
    _ = optNonAdaptiveRevenue M G {s} := by rw [sum_strategyMaxLeafWeight, one_mul]

/-- **Corollary 1** (`\label{adaptGap}`, `main.tex:790-793`): the adaptivity gap of any buyer model
with complexity `K = modelComplexity L f c q` is at most `600 * K` on every finite connected graph
(`|V| ≥ 2`). -/
theorem adaptivityGap_le {M : BuyerModel.{u}} {L f c q : ℝ}
    (hM : HasModelComplexity M L f c q) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (s : V) :
    optAdaptiveRevenue M G {s} ≤
      600 * modelComplexity L f c q * optNonAdaptiveRevenue M G {s} := by
  classical
  obtain ⟨T, _, hT⟩ := exists_twoApproxMaxLeaf G hconn
  obtain ⟨a, ha⟩ := hM.exists_hasPaidAction
  have h1 := strategyMaxLeaf_competitive hM G hconn hcard T hT s a ha
  have h2 := strategyMaxLeafExpectedRevenue_le_optNonAdaptive M G T s hM.f_nonneg hM.f_lt_one a
  have hK : 0 < modelComplexity L f c q := hM.modelComplexity_pos
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Cashback net-profit corollary (`main.tex:795-800`): paying referral cashback
`r = z * (expectedRev / |V|)` (`0 ≤ z < 1`) preserves the constant-factor competitive ratio up to
`1 / (1 - z)` via a deterministic non-adaptive realization of `StrategyMaxLeaf`. -/
theorem strategyMaxLeaf_cashback_competitive {M : BuyerModel.{u}} {L f c q : ℝ}
    (hM : HasModelComplexity M L f c q) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : IsTwoApproxMaxLeaf G T) (s : V)
    (a : M.Action) (ha : HasPaidAction M f c q a) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∃ σ : NonAdaptiveStrategy V M.Action,
      (1 - z) * optAdaptiveRevenue M G {s} ≤
        600 * modelComplexity L f c q *
          expectedNetProfit M G {s}
            (z * (expectedRevenue M G {s} (NonAdaptiveStrategy.toAdaptive σ) /
              (Fintype.card V : ℝ)))
            (NonAdaptiveStrategy.toAdaptive σ) := by
  classical
  let U : Finset V := (leaves T).erase s
  let revS : Finset V → ℝ := fun S ↦
    expectedRevenue M G {s}
      (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S))
  obtain ⟨S₀, -, hS₀_max⟩ := Finset.exists_max_image U.powerset revS
    ⟨∅, Finset.empty_mem_powerset U⟩
  refine ⟨strategyMaxLeafRealization M T s a S₀, ?_⟩
  have hml_le : strategyMaxLeafExpectedRevenue M G T s f a ≤ revS S₀ := by
    unfold strategyMaxLeafExpectedRevenue
    calc ∑ S ∈ U.powerset, strategyMaxLeafWeight f U S * revS S
        ≤ ∑ S ∈ U.powerset, strategyMaxLeafWeight f U S * revS S₀ :=
          Finset.sum_le_sum fun S hS ↦
            mul_le_mul_of_nonneg_left (hS₀_max S hS)
              (strategyMaxLeafWeight_nonneg hM.f_nonneg hM.f_lt_one U S)
      _ = (∑ S ∈ U.powerset, strategyMaxLeafWeight f U S) * revS S₀ := (Finset.sum_mul ..).symm
      _ = revS S₀ := by rw [sum_strategyMaxLeafWeight, one_mul]
  have hcomp := strategyMaxLeaf_competitive hM G hconn hcard T hT s a ha
  have hnet := expectedNetProfit_ge_of_cashback M G {s} (by omega : 0 < Fintype.card V) hz0
    (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S₀))
  have hK : 0 < modelComplexity L f c q := hM.modelComplexity_pos
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1.le
  calc (1 - z) * optAdaptiveRevenue M G {s}
      ≤ (1 - z) * (600 * modelComplexity L f c q * revS S₀) :=
        mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_mul_of_nonneg_left hml_le (by positivity)))
          h1z
    _ = 600 * modelComplexity L f c q * ((1 - z) * revS S₀) := by ring
    _ ≤ 600 * modelComplexity L f c q *
          expectedNetProfit M G {s}
            (z * (revS S₀ / (Fintype.card V : ℝ)))
            (NonAdaptiveStrategy.toAdaptive (strategyMaxLeafRealization M T s a S₀)) :=
        mul_le_mul_of_nonneg_left hnet (by positivity)

/-! ### Source Discrepancy Witnesses for Lemma 6 (`## Formalization Notes`) -/

/-- Witness showing the literal `O(L · g)` phrasing of Lemma 6 (`main.tex:754-758`) fails when
`g = 0`: on the connected 2-vertex graph `K₂`, `goodVertices K₂ = ∅` (`g = 0`), yet positive
expected revenue `1/2` is achieved under the two-coupon `ICM` (`p = 1/2`). -/
theorem lemma6_literal_fails_zero_good :
    let M := icmBuyerModel.{0} (twoCouponCostFn (1 / 2) (by norm_num) (by norm_num))
    let G : SimpleGraph (Fin 2) := ⊤
    G.Connected ∧ (goodVertices G).card = 0 ∧
      0 < optAdaptiveRevenue M G {0} := by
  let M := icmBuyerModel.{0} (twoCouponCostFn (1 / 2) (by norm_num) (by norm_num))
  let G : SimpleGraph (Fin 2) := ⊤
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hab
  · decide
  · let σ : NonAdaptiveStrategy (Fin 2) (Set.Icc (0 : ℝ) 1) :=
      twoCouponStrategy (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ false)
    have hrev_pos : (1 / 2 : ℝ) ≤ expectedRevenue M G {0}
        (NonAdaptiveStrategy.toAdaptive σ) := by
      rw [expectedRevenue_eq_sum_expectedVertexRevenue]
      have h1 : expectedVertexRevenue M G {0} (NonAdaptiveStrategy.toAdaptive σ) 1 =
          1 / 2 := by
        rw [expectedVertexRevenue_nonAdaptive_eq]
        simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
        have hprice : M.price (σ 1) = 1 := by
          dsimp only [σ]
          rw [show M.price _ =
            (icmBuyerModel.{0} (twoCouponCostFn (1 / 2) (by norm_num) (by norm_num))).price _
            from rfl, twoCouponStrategy_price]
          simp
        rw [hprice, one_mul]
        have hset : {ω : Fin 2 × Fin 2 → ℝ |
            (1 : Fin 2) ∈ finalActive M G {0} (NonAdaptiveStrategy.toAdaptive σ) ω} =
            {ω | ∃ e ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)), ω e ≤ 1 / 2} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left]
          rw [mem_finalActive_icm_iff_liveReachable]
          constructor
          · intro hr
            cases hr with
            | seed h => exact absurd (Finset.mem_singleton.mp h) (by decide)
            | @step u _ _ hu1 hlive =>
              have hu0 : u = 0 := by have := hu1.ne; omega
              subst hu0
              rcases hlive with h1 | hle
              · dsimp only [σ] at h1
                rw [twoCouponStrategy_val] at h1
                norm_num at h1
              · exact hle
          · intro hle
            exact .step (.seed (Finset.mem_singleton_self 0)) (by decide) (Or.inr hle)
        rw [show M.sampleMeasure (Fin 2) = thresholdMeasure (Fin 2 × Fin 2) from rfl,
          hset, thresholdMeasure_real_exists_le (by norm_num) (by norm_num)]
        norm_num
      have h0 : 0 ≤ expectedVertexRevenue M G {0}
          (NonAdaptiveStrategy.toAdaptive σ) 0 := expectedVertexRevenue_nonneg _ _ _ _ _
      rw [Fin.sum_univ_two]
      linarith
    have hle := expectedRevenue_le_optAdaptiveRevenue M G {0}
      (NonAdaptiveStrategy.toAdaptive σ)
    linarith

private def star4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelStar4Graph : DecidableRel star4Graph.Adj :=
  fun u v ↦ by dsimp only [star4Graph]; infer_instance

/-- Witness showing Lemma 6's `n₃ + (g - n₃) L = O(L · g)` bound (`main.tex:771-772`) requires
`L ≥ 1`: for any `C > 0`, there is a valid `BuyerModel` with path-segment bound `L > 0`
arbitrarily small (all degree-`≤ 2` vertices pay `0`, degree-`≥ 3` vertices pay `1`
deterministically)
on the 4-vertex star `K_{1,3}` (`g = 4`) whose optimal revenue `1` exceeds `C * (L * g)`. -/
theorem lemma6_literal_fails_small_L (C : ℝ) (hC : 0 < C) :
    ∃ (M : BuyerModel.{0}) (L : ℝ), 0 < L ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (S₀ : Finset V) (ps : List V), IsPathSegment G S₀ ps →
        ∀ π : AdaptiveStrategy V M.Action,
          ∑ v ∈ ps.toFinset, expectedVertexRevenue M G S₀ π v ≤ L) ∧
      ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (s : Fin 4),
        G.Connected ∧ C * (L * ((goodVertices G).card : ℝ)) < optAdaptiveRevenue M G {s} := by
  let M : BuyerModel.{0} :=
    { Action := Bool
      price := fun b ↦ if b then 0 else 1
      price_nonneg := fun b ↦ by cases b <;> norm_num
      price_le_one := fun b ↦ by cases b <;> norm_num
      freeAction := true
      price_freeAction := rfl
      Sample := fun _ _ ↦ Unit
      instMeasurableSpace := fun _ _ ↦ ⊤
      sampleMeasure := fun _ _ ↦ Measure.dirac ()
      instIsProbabilityMeasure := fun _ _ ↦ inferInstance
      accepts := fun G _ v _ _ frontier a ↦
        (a = true ∨ 3 ≤ G.degree v) ∧ ∃ u ∈ frontier, G.Adj u v
      measurableSet_accepts := fun {_ _ _} _ _ _ _ _ _ ↦ trivial
      accepts_free := fun _ _ _ _ _ _ hrec ↦ ⟨Or.inl rfl, hrec⟩ }
  let L : ℝ := 1 / (8 * C)
  have hL : 0 < L := by positivity
  refine ⟨M, L, hL, ?_, ?_⟩
  · intro V _ _ G _ S₀ ps hps π
    have hzero : ∀ v ∈ ps.toFinset, expectedVertexRevenue M G S₀ π v = 0 := fun v hv ↦ by
      have hdeg2 : G.degree v ≤ 2 := hps.deg_le_two v (List.mem_toFinset.mp hv)
      rw [expectedVertexRevenue_eq_integral]
      have hpt : (fun ω ↦ vertexRevenue M G S₀ π ω v) = fun _ ↦ (0 : ℝ) := by
        ext ω
        rw [vertexRevenue_eq_cascadeState_rev]
        have hstep : ∀ t : ℕ, (cascadeState M G S₀ π ω t).rev v = 0 := by
          intro t
          induction t with
          | zero => simp [cascadeState_zero]
          | succ k ih =>
            rw [cascadeState_succ, cascadeStep_rev, ih]
            split_ifs with hfr
            · rw [mem_cascadeStep_frontier] at hfr
              rcases hfr.2.2.1 with htrue | h3
              · simp [M, htrue]
              · omega
            · rfl
        exact hstep (Fintype.card V)
      rw [hpt, integral_zero]
    rw [Finset.sum_eq_zero hzero]
    exact hL.le
  · refine ⟨star4Graph, inferInstance, 1, ?_, ?_⟩
    · refine ⟨fun a b ↦ ?_⟩
      have hto0 : ∀ x : Fin 4, star4Graph.Reachable x 0 := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hx⟩)
      exact (hto0 a).trans (hto0 b).symm
    · have hg4 : (goodVertices star4Graph).card = 4 := by decide
      rw [hg4]
      let σ : NonAdaptiveStrategy (Fin 4) M.Action := fun _ ↦ false
      have hrev1 :
          (1 : ℝ) ≤ expectedRevenue M star4Graph {1} (NonAdaptiveStrategy.toAdaptive σ) := by
        rw [expectedRevenue_eq_sum_expectedVertexRevenue]
        have h0 : expectedVertexRevenue M star4Graph {1}
            (NonAdaptiveStrategy.toAdaptive σ) 0 = 1 := by
          rw [expectedVertexRevenue_nonAdaptive_eq]
          simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
          have hp : M.price (σ 0) = 1 := rfl
          rw [hp, one_mul]
          have hmem : (0 : Fin 4) ∈
              finalActive M star4Graph {1} (NonAdaptiveStrategy.toAdaptive σ) () := by
            have hfr1 : (0 : Fin 4) ∈
                (cascadeState M star4Graph {1}
                  (NonAdaptiveStrategy.toAdaptive σ) () 1).frontier := by
              rw [cascadeState_succ, mem_cascadeStep_frontier, cascadeState_zero]
              refine ⟨by decide, ⟨1, Finset.mem_singleton_self 1, by decide⟩,
                Or.inr (by decide), ⟨1, Finset.mem_singleton_self 1, by decide⟩⟩
            exact cascadeState_active_mono M star4Graph {1} _ ()
              (by decide : 1 ≤ Fintype.card (Fin 4))
              (cascadeState_frontier_subset_active M star4Graph {1} _ () 1 hfr1)
          have hset : {ω : M.Sample (Fin 4) |
              (0 : Fin 4) ∈
                finalActive M star4Graph {1} (NonAdaptiveStrategy.toAdaptive σ) ω} = Set.univ := by
            ext ω; cases ω; simp [hmem]
          rw [hset]
          simp [M, Measure.real]
        have hsub := Finset.single_le_sum (f := expectedVertexRevenue M star4Graph {1}
            (NonAdaptiveStrategy.toAdaptive σ))
          (fun v _ ↦ expectedVertexRevenue_nonneg M star4Graph {1} _ v)
          (Finset.mem_univ (0 : Fin 4))
        linarith
      have hle := expectedRevenue_le_optAdaptiveRevenue M star4Graph {1}
        (NonAdaptiveStrategy.toAdaptive σ)
      have hCL : C * (L * ((4 : ℕ) : ℝ)) = 1 / 2 := by
        dsimp only [L]; push_cast; field_simp [hC.ne']; ring
      rw [hCL]
      linarith

end Papers.arxiv_0902_3485
