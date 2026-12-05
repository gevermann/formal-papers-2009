module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikraman Arvind, Srikanth Srinivasan, "The
   Remote Point Problem, Small Bias Space, and Expanding Generator Sets", arXiv:0909.5313,
   https://arxiv.org/abs/0909.5313. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0909_5313.Defs
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk

import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expanding Cayley Graphs, Covering Subgroups, and Hitting Sets

This module formalizes Section 3 and Corollary 1 of Section 6 of V. Arvind and S. Srinivasan,
*"The Remote Point Problem, Small Bias Spaces, and Expanding Generator Sets"* (`arXiv:0909.5313`):

* `lemma_exp_walk` (`Arvind.tex:444-449`, Hoory–Linial–Wigderson Theorem 3.6): random walk
  hitting bound `(β + α) ^ t` derived from `Cslib.RotationMap.dens_filter_forall_walkAt_mem_le`.
* `lemma_exp_set_subgps` (`Arvind.tex:466-473`): an expanding symmetric generating multiset `S`
  of `G ^ n` with `α ≤ n ^ (-d)` puts at most (in fact strictly less than) a `n ^ (-d / 2)`
  fraction of its elements into any subgroup `H ≤ G ^ n` of dimension `δ(H) ≤ 2n / 3`.
* `lemma_cover_subgroups_exists` (`Arvind.tex:533-544`, combinatorial core): covering
  `B(H, c log₂ n)` by at most `n ^ (10 c)` subgroups `H_i` of dimension `≤ 2n / 3`.
* `lemma_exp_hitting_set` (`Arvind.tex:599-607`) and `corollary_exp_hitting_set`
  (`Arvind.tex:940-946`): any expanding symmetric multiset with `λ(C(G ^ n, S)) < n ^ (-20 c)`
  contains a point outside any `m ≤ n ^ (10 c)` subgroups of dimension `≤ 2n / 3`, and hence a
  point `(c log₂ n)`-far from any subgroup of dimension `≤ n / 2`.
-/

public section

namespace Papers.arxiv_0909_5313

open Finset Filter
open scoped BigOperators Pointwise Topology

/-! ### Lemma `lemma_exp_walk` (`Arvind.tex:444-449`) -/

section ExpanderWalk

/-- **Lemma `lemma_exp_walk` (`Arvind.tex:444-449`, HLW06 Theorem 3.6)**:
In an `(N, d, α)`-graph `G` on a nonempty vertex set `V`, if `B ⊆ V` has `|B| ≤ β * N`, then the
fraction of length-`t` random walks `(v₀, v₁, …, v_t)` remaining entirely inside `B` is at most
`(β + α) ^ t`. -/
theorem lemma_exp_walk {V D : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype D]
    (G : Cslib.RotationMap V D) {N d : ℕ} {α β : ℝ}
    (hG : IsExpanderGraph G N d α) (B : Finset V) (hB : (B.card : ℝ) ≤ β * N) (t : ℕ) :
    (dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B} : ℝ) ≤ (β + α) ^ t := by
  classical
  obtain ⟨hV, hD, hdpos, hspec⟩ := isExpanderGraph_iff.mp hG
  have : Nonempty D := Fintype.card_pos_iff.mp (hD ▸ hdpos)
  have hNpos_nat : 0 < N := hV ▸ Fintype.card_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
  have hα0 : 0 ≤ α := G.spectralExpansion_nonneg.trans hspec
  have hβ0 : 0 ≤ β := by nlinarith [Nat.cast_nonneg (α := ℝ) B.card]
  have hdensB : (dens B : ℝ) ≤ β := by
    rw [dens]
    push_cast
    rw [hV, div_le_iff₀ hNpos]
    exact hB
  rcases le_or_gt β 1 with hβ1 | hβ1
  · have hhit := G.dens_filter_forall_walkAt_mem_le (B := fun _ ↦ B) (μ := β)
      (fun _ ↦ hdensB) t
    have hbase : β + G.spectralExpansion * (1 - β) ≤ β + α := by
      have h1 : G.spectralExpansion * (1 - β) ≤ G.spectralExpansion :=
        mul_le_of_le_one_right G.spectralExpansion_nonneg (by linarith)
      linarith
    have hbase_nn : 0 ≤ β + G.spectralExpansion * (1 - β) := by
      have := G.spectralExpansion_nonneg
      nlinarith
    calc (dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B} : ℝ)
        ≤ β * (β + G.spectralExpansion * (1 - β)) ^ t := hhit
      _ ≤ 1 * (β + α) ^ t :=
          mul_le_mul hβ1 (pow_le_pow_left₀ hbase_nn hbase t) (pow_nonneg hbase_nn t) zero_le_one
      _ = (β + α) ^ t := one_mul _
  · have hdens1 : (dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B} : ℝ) ≤ 1 := by
      exact_mod_cast dens_le_one
    exact hdens1.trans (one_le_pow₀ (by linarith))

end ExpanderWalk

/-! ### Lemma `lemma_exp_set_subgps` (`Arvind.tex:466-473`) -/

section ExpanderSubgroupIntersection

/-- Along a Cayley walk `S.cayleyGraph.walkAt (x₀, steps)`, if every step lies in a subgroup `H`,
then every vertex of the walk lies in the left coset `x₀ • H`. -/
private theorem walkAt_mem_coset_of_steps_mem {H_grp : Type*} [Group H_grp]
    (S : SymmetricMultiset H_grp) (H : Subgroup H_grp) {t : ℕ}
    (x₀ : H_grp) (steps : Fin t → S.Index) (hsteps : ∀ j : Fin t, S.val (steps j) ∈ H) :
    ∀ k ≤ t, x₀⁻¹ * S.cayleyGraph.walkAt (x₀, steps) k ∈ H := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [Cslib.RotationMap.walkAt_zero, H.one_mem]
  | succ k ih =>
    intro hk
    have hlt : k < t := by omega
    rw [Cslib.RotationMap.walkAt_succ_of_lt _ _ hlt, SymmetricMultiset.cayleyGraph_neighbor,
      ← mul_assoc]
    exact H.mul_mem (ih (by omega)) (hsteps ⟨k, hlt⟩)

/-- For any subgroup `H ≤ G ^ n` with `δ(H) ≤ 2n / 3`, and any nonempty symmetric multiset `S`
in `G ^ n` with `λ(C(G ^ n, S)) ≤ α`, the fraction `η = |S ∩ H| / |S|` satisfies
`η ^ t ≤ |G| ^ n * (2 ^ (-(n : ℝ) / 3) + α) ^ t` for every `t : ℕ`. -/
private theorem subgroup_fraction_pow_le {G : Type*} [Group G] [Fintype G]
    (hG : 2 ≤ Fintype.card G) {n : ℕ} (S : SymmetricMultiset (Fin n → G))
    {α : ℝ} (hS : IsExpanderGraph S.cayleyGraph (Fintype.card G ^ n) S.card α)
    (H : Subgroup (Fin n → G)) (hH : subgroupDim H ≤ 2 * (n : ℝ) / 3) (t : ℕ) :
    ((S.countIn H : ℝ) / S.card) ^ t ≤
      (Fintype.card G : ℝ) ^ n * ((2 : ℝ) ^ (-(n : ℝ) / 3) + α) ^ t := by
  classical
  obtain ⟨hV, hD, hSpos, hspec⟩ := isExpanderGraph_iff.mp hS
  have : Nonempty S.Index := Fintype.card_pos_iff.mp (hD ▸ hSpos)
  set V := Fin n → G
  set B_ev : Finset (V × (Fin t → S.Index)) :=
    Finset.univ.filter fun p ↦ ∃ y : V, ∀ k ≤ t, S.cayleyGraph.walkAt p k ∈ y • (H : Set V)
  set S' : Finset S.Index := Finset.univ.filter fun i : S.Index ↦ S.val i ∈ (H : Set V)
  have hS'_card : S'.card = S.countIn H := by
    rw [SymmetricMultiset.countIn_eq]
  set Good : Finset (V × (Fin t → S.Index)) :=
    Finset.univ.filter fun p ↦ ∀ j : Fin t, p.2 j ∈ S'
  have hGood_sub : Good ⊆ B_ev := by
    intro p hp
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, S'] at hp
    simp only [B_ev, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p.1, fun k hk ↦ ?_⟩
    have hmem := walkAt_mem_coset_of_steps_mem S H p.1 p.2 hp k hk
    exact ⟨p.1⁻¹ * S.cayleyGraph.walkAt p k, hmem, by simp⟩
  have hGood_card : Good.card = Fintype.card V * S'.card ^ t := by
    have hbij : Good = Finset.univ ×ˢ (Fintype.piFinset fun _ : Fin t ↦ S') := by
      ext ⟨x₀, steps⟩
      simp [Good]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_total : Fintype.card (V × (Fin t → S.Index)) = Fintype.card V * S.card ^ t := by
    rw [Fintype.card_prod, Fintype.card_fun (α := Fin t), Fintype.card_fin,
      SymmetricMultiset.card_eq]
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hlower : ((S.countIn H : ℝ) / S.card) ^ t ≤ (dens B_ev : ℝ) := by
    have hle : (dens Good : ℝ) ≤ (dens B_ev : ℝ) := by
      exact_mod_cast dens_mono hGood_sub
    have hGood_dens : (dens Good : ℝ) = ((S.countIn H : ℝ) / S.card) ^ t := by
      rw [dens]
      push_cast
      rw [hGood_card, hcard_total, ← hS'_card]
      push_cast
      rw [mul_div_mul_left _ _ hVpos.ne', div_pow]
    rwa [hGood_dens] at hle
  let CosetEv (y : V) : Finset (V × (Fin t → S.Index)) :=
    Finset.univ.filter fun p ↦ ∀ k ≤ t, S.cayleyGraph.walkAt p k ∈ (y • (H : Set V)).toFinset
  have hB_sub : B_ev ⊆ Finset.univ.biUnion CosetEv := by
    intro p hp
    simp only [B_ev, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨y, hy⟩ := hp
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, ?_⟩
    simp only [CosetEv, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    exact hy
  have hcoset_bound (y : V) :
      (dens (CosetEv y) : ℝ) ≤ ((2 : ℝ) ^ (-(n : ℝ) / 3) + α) ^ t := by
    have hH_card : (Nat.card H : ℝ) ≤ (Fintype.card G : ℝ) ^ (2 * (n : ℝ) / 3) :=
      (subgroupDim_le_iff_card_le_rpow hG H _).mp hH
    have hcoset_card : ((y • (H : Set V)).toFinset.card : ℝ) ≤
        (2 : ℝ) ^ (-(n : ℝ) / 3) * (Fintype.card G ^ n : ℕ) := by
      have hcard_eq : (y • (H : Set V)).toFinset.card = Nat.card H := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
        have heq : (y • (H : Set V)) = (fun x : V ↦ y * x) '' (H : Set V) := rfl
        rw [heq, Nat.card_image_of_injective (mul_right_injective y)]
        rfl
      rw [hcard_eq, Nat.cast_pow, ← Real.rpow_natCast (Fintype.card G : ℝ) n]
      have hG2 : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
      have hGpos : (0 : ℝ) < Fintype.card G := by linarith
      have hpow_split : (Fintype.card G : ℝ) ^ (2 * (n : ℝ) / 3) =
          (Fintype.card G : ℝ) ^ (-(n : ℝ) / 3) * (Fintype.card G : ℝ) ^ (n : ℝ) := by
        rw [← Real.rpow_add hGpos]
        congr 1
        ring
      have hbase_le : (Fintype.card G : ℝ) ^ (-(n : ℝ) / 3) ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) := by
        have hneg : -(n : ℝ) / 3 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact Real.rpow_le_rpow_of_nonpos zero_lt_two hG2 hneg
      calc (Nat.card H : ℝ) ≤ (Fintype.card G : ℝ) ^ (2 * (n : ℝ) / 3) := hH_card
        _ = (Fintype.card G : ℝ) ^ (-(n : ℝ) / 3) * (Fintype.card G : ℝ) ^ (n : ℝ) := hpow_split
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) * (Fintype.card G : ℝ) ^ (n : ℝ) := by gcongr
    exact lemma_exp_walk S.cayleyGraph hS (y • (H : Set V)).toFinset hcoset_card t
  have hupper : (dens B_ev : ℝ) ≤
      (Fintype.card G : ℝ) ^ n * ((2 : ℝ) ^ (-(n : ℝ) / 3) + α) ^ t := by
    have hcard_le : (B_ev.card : ℝ) ≤ ∑ y : V, ((CosetEv y).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
    calc (dens B_ev : ℝ)
        = (B_ev.card : ℝ) / (Fintype.card (V × (Fin t → S.Index)) : ℝ) := by
          simp [dens]
      _ ≤ (∑ y : V, ((CosetEv y).card : ℝ)) /
            (Fintype.card (V × (Fin t → S.Index)) : ℝ) := by gcongr
      _ = ∑ y : V, (dens (CosetEv y) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [dens]
      _ ≤ ∑ _y : V, ((2 : ℝ) ^ (-(n : ℝ) / 3) + α) ^ t :=
          Finset.sum_le_sum fun y _ ↦ hcoset_bound y
      _ = (Fintype.card G : ℝ) ^ n * ((2 : ℝ) ^ (-(n : ℝ) / 3) + α) ^ t := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hV, Nat.cast_pow]
  exact hlower.trans hupper

/-- Asymptotic threshold lemma: for fixed `d > 0`, for sufficiently large `n`,
`2 ^ (-n / 3) ≤ n ^ (-d)` and `(d / 2) * log n > log 2 + 1`. -/
private theorem exists_threshold_exp_set_subgps {d : ℝ} (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 2 ≤ n ∧
      (2 : ℝ) ^ (-(n : ℝ) / 3) ≤ 1 / (n : ℝ) ^ d ∧
      Real.log 2 + 1 < (d / 2) * Real.log n := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, Real.log 2 + 1 < (d / 2) * Real.log n := by
    have hmul : Tendsto (fun n : ℕ ↦ (d / 2) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hlog_tend
    exact hmul.eventually_gt_atTop (Real.log 2 + 1)
  have h2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n : ℝ) / 3) ≤ 1 / (n : ℝ) ^ d := by
    have ho := isLittleO_rpow_exp_pos_mul_atTop d (show (0 : ℝ) < Real.log 2 / 3 by positivity)
    have hzero : Tendsto (fun x : ℝ ↦ x ^ d / Real.exp (Real.log 2 / 3 * x)) atTop (𝓝 0) :=
      ho.tendsto_div_nhds_zero
    have hlt1 : ∀ᶠ x : ℝ in atTop, x ^ d / Real.exp (Real.log 2 / 3 * x) < 1 :=
      hzero.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlt1,
      eventually_ge_atTop 2] with n hn h2n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hexp_pos : 0 < Real.exp (Real.log 2 / 3 * (n : ℝ)) := Real.exp_pos _
    have hpow_le : (n : ℝ) ^ d ≤ Real.exp (Real.log 2 / 3 * (n : ℝ)) :=
      le_of_lt ((div_lt_one hexp_pos).mp hn)
    have h2eq : (2 : ℝ) ^ (-(n : ℝ) / 3) = (Real.exp (Real.log 2 / 3 * (n : ℝ)))⁻¹ := by
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
      congr 1
      ring
    rw [h2eq, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos d) hpow_le
  have hall := h1.and (h2.and (eventually_ge_atTop 2))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  exact ⟨N₀, fun n hn ↦ ⟨(hN₀ n hn).2.2, (hN₀ n hn).2.1, (hN₀ n hn).1⟩⟩

/-- **Strict form of Lemma `lemma_exp_set_subgps` (`Arvind.tex:466-473`)**:
For any fixed finite group `G` with `|G| ≥ 2` and any constant `d > 0`, for all sufficiently
large `n`, if `S` is a symmetric multiset in `G ^ n` whose Cayley graph `C(G ^ n, S)` is an
`(|G| ^ n, |S|, α)`-graph with `α ≤ 1 / n ^ d`, then for every subgroup `H ≤ G ^ n` with
`δ(H) ≤ 2n / 3`, we have `|S ∩ H| / |S| < 1 / n ^ (d / 2)`. -/
theorem lemma_exp_set_subgps_lt (G : Type*) [Group G] [Fintype G]
    (hG : 2 ≤ Fintype.card G) {d : ℝ} (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (S : SymmetricMultiset (Fin n → G)) (α : ℝ),
      IsExpanderGraph S.cayleyGraph (Fintype.card G ^ n) S.card α →
      α ≤ 1 / (n : ℝ) ^ d →
      ∀ H : Subgroup (Fin n → G), subgroupDim H ≤ 2 * (n : ℝ) / 3 →
        (S.countIn H : ℝ) / S.card < 1 / (n : ℝ) ^ (d / 2) := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_exp_set_subgps hd
  refine ⟨N₀, fun n hn S α hExp hα H hH ↦ ?_⟩
  obtain ⟨h2n, h2pow, hlog⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 0 < Fintype.card G)
  set gap : ℝ := (d / 2) * Real.log n - Real.log 2
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set t : ℕ := Nat.floor ((n : ℝ) * Real.log (Fintype.card G) / gap) + 1
  have ht_gt : (n : ℝ) * Real.log (Fintype.card G) / gap < (t : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one _
  have ht_mul : (n : ℝ) * Real.log (Fintype.card G) < (t : ℝ) * gap :=
    (div_lt_iff₀ hgap_pos).mp ht_gt
  have hmain := subgroup_fraction_pow_le hG S hExp H hH t
  have hsum_le : (2 : ℝ) ^ (-(n : ℝ) / 3) + α ≤ 2 / (n : ℝ) ^ d := by
    linarith [show 2 / (n : ℝ) ^ d = 1 / (n : ℝ) ^ d + 1 / (n : ℝ) ^ d by ring]
  have hspec := (isExpanderGraph_iff.mp hExp).2.2.2
  have hbase_nn : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) + α :=
    add_nonneg (by positivity) (S.cayleyGraph.spectralExpansion_nonneg.trans hspec)
  have hstep1 : ((S.countIn H : ℝ) / S.card) ^ t ≤
      (Fintype.card G : ℝ) ^ n * (2 / (n : ℝ) ^ d) ^ t :=
    hmain.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hsum_le t) (by positivity))
  have hstrict : (Fintype.card G : ℝ) ^ n * (2 / (n : ℝ) ^ d) ^ t <
      (1 / (n : ℝ) ^ (d / 2)) ^ t := by
    have hlhs_pos : 0 < (Fintype.card G : ℝ) ^ n * (2 / (n : ℝ) ^ d) ^ t := by positivity
    have hrhs_pos : 0 < (1 / (n : ℝ) ^ (d / 2)) ^ t := by positivity
    rw [← Real.log_lt_log_iff hlhs_pos hrhs_pos, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by positivity),
      Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_rpow hn_pos, Real.log_rpow hn_pos]
    dsimp only [gap] at ht_mul
    linarith
  have hpow_lt : ((S.countIn H : ℝ) / S.card) ^ t < (1 / (n : ℝ) ^ (d / 2)) ^ t :=
    hstep1.trans_lt hstrict
  by_contra hge
  push Not at hge
  have hpow_ge : (1 / (n : ℝ) ^ (d / 2)) ^ t ≤ ((S.countIn H : ℝ) / S.card) ^ t :=
    pow_le_pow_left₀ (by positivity) hge t
  linarith

/-- **Lemma `lemma_exp_set_subgps` (`Arvind.tex:466-473`)**:
For any fixed finite group `G` with `|G| ≥ 2` and any constant `d > 0`, for all sufficiently
large `n`, if `S` is a symmetric multiset in `G ^ n` whose Cayley graph `C(G ^ n, S)` is an
`(|G| ^ n, |S|, α)`-graph with `α ≤ 1 / n ^ d`, then for every subgroup `H ≤ G ^ n` with
`δ(H) ≤ 2n / 3`, we have `|S ∩ H| / |S| ≤ 1 / n ^ (d / 2)`. -/
theorem lemma_exp_set_subgps (G : Type*) [Group G] [Fintype G]
    (hG : 2 ≤ Fintype.card G) {d : ℝ} (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (S : SymmetricMultiset (Fin n → G)) (α : ℝ),
      IsExpanderGraph S.cayleyGraph (Fintype.card G ^ n) S.card α →
      α ≤ 1 / (n : ℝ) ^ d →
      ∀ H : Subgroup (Fin n → G), subgroupDim H ≤ 2 * (n : ℝ) / 3 →
        (S.countIn H : ℝ) / S.card ≤ 1 / (n : ℝ) ^ (d / 2) := by
  obtain ⟨N₀, hN₀⟩ := lemma_exp_set_subgps_lt G hG hd
  exact ⟨N₀, fun n hn S α hExp hα H hH ↦ (hN₀ n hn S α hExp hα H hH).le⟩

end ExpanderSubgroupIntersection

/-! ### Lemma `lemma_cover_subgroups` (Combinatorial Covering Construction, `Arvind.tex:533-588`) -/

section CoverSubgroups

/-- Rational slope denominator for `coverNumBlocks`, satisfying `b > 0` and
`(19 / 2) * c < a / b ≤ 10 * c`. -/
noncomputable def coverSlopeDen (c : ℝ) : ℕ :=
  Nat.ceil (4 / c) + 1

/-- Rational slope numerator for `coverNumBlocks`. -/
noncomputable def coverSlopeNum (c : ℝ) : ℕ :=
  Nat.floor (10 * c * coverSlopeDen c)

/-- Number of coordinate blocks `ℓ = ⌊(a * Nat.log 2 n) / b⌋` used in `lemma_cover_subgroups`. -/
def coverNumBlocks (a b n : ℕ) : ℕ :=
  (a * Nat.log 2 n) / b

theorem coverNumBlocks_eq (a b n : ℕ) : coverNumBlocks a b n = (a * Nat.log 2 n) / b := by rfl

/-- Coordinates of `Fin n` belonging to the `i`-th residue block modulo `ℓ`. -/
def coverBlock (n ℓ : ℕ) (i : Fin ℓ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.val % ℓ = i.val

/-- Union of coordinate blocks indexed by `A : Finset (Fin ℓ)`. -/
def coverCoordSet (n ℓ : ℕ) (hℓ : 0 < ℓ) (A : Finset (Fin ℓ)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (⟨j.val % ℓ, Nat.mod_lt j.val hℓ⟩ : Fin ℓ) ∈ A

theorem mem_coverCoordSet_iff {n ℓ : ℕ} (hℓ : 0 < ℓ) {A : Finset (Fin ℓ)} {j : Fin n} :
    j ∈ coverCoordSet n ℓ hℓ A ↔ (⟨j.val % ℓ, Nat.mod_lt j.val hℓ⟩ : Fin ℓ) ∈ A := by
  simp [coverCoordSet]

/-- Covering subgroup `H_A = H ⊔ G ^ n(⋃_{i ∈ A} S_i)` associated with block selection `A`. -/
def coverSubgroup {G : Type*} [Group G] {n : ℕ} (H : Subgroup (Fin n → G))
    (ℓ : ℕ) (hℓ : 0 < ℓ) (A : Finset (Fin ℓ)) : Subgroup (Fin n → G) :=
  H ⊔ coordSubgroup G (coverCoordSet n ℓ hℓ A)

theorem coverSubgroup_eq {G : Type*} [Group G] {n : ℕ} (H : Subgroup (Fin n → G))
    (ℓ : ℕ) (hℓ : 0 < ℓ) (A : Finset (Fin ℓ)) :
    coverSubgroup H ℓ hℓ A = H ⊔ coordSubgroup G (coverCoordSet n ℓ hℓ A) := by rfl

/-- Cardinality of a single residue block `coverBlock n ℓ i` is at most `n / ℓ + 1`. -/
theorem card_coverBlock_le (n ℓ : ℕ) (i : Fin ℓ) :
    (coverBlock n ℓ i).card ≤ n / ℓ + 1 := by
  have hinj : Set.InjOn (fun j : Fin n ↦ j.val / ℓ) (coverBlock n ℓ i : Set (Fin n)) := by
    intro j₁ hj₁ j₂ hj₂ hdiv
    dsimp only at hdiv
    simp only [Finset.mem_coe, coverBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    apply Fin.ext
    have h1 := Nat.div_add_mod j₁.val ℓ
    have h2 := Nat.div_add_mod j₂.val ℓ
    rw [← h1, ← h2, hdiv, hj₁, hj₂]
  have himg : (coverBlock n ℓ i).image (fun j : Fin n ↦ j.val / ℓ) ⊆ Finset.range (n / ℓ + 1) := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le))
  calc (coverBlock n ℓ i).card
      = ((coverBlock n ℓ i).image (fun j : Fin n ↦ j.val / ℓ)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (n / ℓ + 1)).card := Finset.card_le_card himg
    _ = n / ℓ + 1 := Finset.card_range _

/-- Cardinality of `coverCoordSet n ℓ hℓ A` is at most `A.card * (n / ℓ + 1)`. -/
theorem card_coverCoordSet_le (n ℓ : ℕ) (hℓ : 0 < ℓ) (A : Finset (Fin ℓ)) :
    (coverCoordSet n ℓ hℓ A).card ≤ A.card * (n / ℓ + 1) := by
  have hsub : coverCoordSet n ℓ hℓ A ⊆ A.biUnion (coverBlock n ℓ) := by
    intro j hj
    simp only [coverCoordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_biUnion.mpr ⟨⟨j.val % ℓ, Nat.mod_lt j.val hℓ⟩, hj, ?_⟩
    simp [coverBlock]
  calc (coverCoordSet n ℓ hℓ A).card
      ≤ (A.biUnion (coverBlock n ℓ)).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ A, (coverBlock n ℓ i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, (n / ℓ + 1) := Finset.sum_le_sum fun i _ ↦ card_coverBlock_le n ℓ i
    _ = A.card * (n / ℓ + 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Cardinality of `H ⊔ K` is at most `|H| * |K|` when `K` is normal in `G ^ n`. -/
private theorem card_sup_normal_le {G : Type*} [Group G] [Finite G] {n : ℕ}
    (H K : Subgroup (Fin n → G)) [K.Normal] :
    Nat.card (H ⊔ K : Subgroup (Fin n → G)) ≤ Nat.card H * Nat.card K := by
  have hmul : ((H ⊔ K : Subgroup (Fin n → G)) : Set (Fin n → G)) =
      (H : Set (Fin n → G)) * (K : Set (Fin n → G)) :=
    Subgroup.mul_normal H K
  let f : H × K → (H ⊔ K : Subgroup (Fin n → G)) := fun p ↦
    ⟨p.1.1 * p.2.1, Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2)
      (Subgroup.mem_sup_right p.2.2)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ (H : Set (Fin n → G)) * (K : Set (Fin n → G)) := hmul ▸ hx
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx'
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
  calc Nat.card (H ⊔ K : Subgroup (Fin n → G))
      ≤ Nat.card (H × K) := Nat.card_le_card_of_surjective f hsurj
    _ = Nat.card H * Nat.card K := Nat.card_prod H K

/-- Logarithmic dimension of `H ⊔ K` is at most `δ(H) + δ(K)` when `K` is normal. -/
theorem subgroupDim_sup_normal_le {G : Type*} [Group G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {n : ℕ} (H K : Subgroup (Fin n → G)) [K.Normal] :
    subgroupDim (H ⊔ K) ≤ subgroupDim H + subgroupDim K := by
  have hG1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hHpos : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos (α := H)
  have hKpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos (α := K)
  have hHKpos : (0 : ℝ) < Nat.card (H ⊔ K : Subgroup (Fin n → G)) := by
    exact_mod_cast Nat.card_pos (α := (H ⊔ K : Subgroup (Fin n → G)))
  rw [subgroupDim_eq, subgroupDim_eq, subgroupDim_eq, ← Real.logb_mul hHpos.ne' hKpos.ne']
  refine Real.logb_le_logb_of_le hG1 hHKpos ?_
  exact_mod_cast card_sup_normal_le H K

/-- Every `x ∈ B(H, r)` belongs to `coverSubgroup H ℓ hℓ A` for some `A : Finset (Fin ℓ)` of
cardinality `s`, provided `r ≤ s` and `s ≤ ℓ`. -/
theorem mem_coverSubgroup_of_mem_subsetBall {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (H : Subgroup (Fin n → G)) {ℓ s : ℕ} (hℓ : 0 < ℓ) (hsℓ : s ≤ ℓ) {r : ℝ} (hrs : r ≤ s)
    {x : Fin n → G} (hx : x ∈ subsetBall (H : Set (Fin n → G)) r) :
    ∃ A ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard s, x ∈ coverSubgroup H ℓ hℓ A := by
  obtain ⟨h, hh, hdist⟩ := mem_subsetBall_iff.mp hx
  set y : Fin n → G := h⁻¹ * x
  have hxy : x = h * y := by simp [y]
  have hy : (hammingWeight y : ℝ) ≤ r := by
    simpa only [y, hammingDist_eq_hammingWeight_inv_mul] using hdist
  set supp : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ y j ≠ 1
  have hsupp_le : supp.card ≤ s := by
    have hwt : (hammingWeight y : ℝ) ≤ s := hy.trans hrs
    rw [hammingWeight_eq_card_filter] at hwt
    exact_mod_cast hwt
  set A₀ : Finset (Fin ℓ) := supp.image fun j : Fin n ↦ ⟨j.val % ℓ, Nat.mod_lt j.val hℓ⟩
  have hA₀_le : A₀.card ≤ s := Finset.card_image_le.trans hsupp_le
  obtain ⟨A, hA₀A, hAcard⟩ := Finset.exists_superset_card_eq hA₀_le (by simpa using hsℓ)
  refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩, ?_⟩
  rw [hxy]
  refine Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right ?_)
  rw [mem_coordSubgroup_iff]
  intro j hj
  by_contra hyj
  have hj_supp : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩
  have hj_A₀ : (⟨j.val % ℓ, Nat.mod_lt j.val hℓ⟩ : Fin ℓ) ∈ A₀ :=
    Finset.mem_image_of_mem _ hj_supp
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA₀A hj_A₀⟩)

/-- Slope bounds for `coverSlopeNum c` and `coverSlopeDen c`. -/
theorem coverSlope_bounds {c : ℝ} (hc : 0 < c) :
    0 < coverSlopeDen c ∧
      (19 / 2 : ℝ) * c < (coverSlopeNum c : ℝ) / coverSlopeDen c ∧
      (coverSlopeNum c : ℝ) / coverSlopeDen c ≤ 10 * c := by
  have hb_pos : 0 < coverSlopeDen c := Nat.succ_pos _
  have hb_posR : (0 : ℝ) < coverSlopeDen c := Nat.cast_pos.mpr hb_pos
  have hb_ge : 4 / c ≤ (coverSlopeDen c : ℝ) := by
    have := Nat.le_ceil (4 / c)
    unfold coverSlopeDen
    push_cast
    linarith
  have hcb : 4 ≤ c * (coverSlopeDen c : ℝ) := by
    have := (div_le_iff₀ hc).mp hb_ge
    linarith
  have hfl_le : (coverSlopeNum c : ℝ) ≤ 10 * c * coverSlopeDen c :=
    Nat.floor_le (by positivity)
  have hfl_gt : 10 * c * coverSlopeDen c - 1 < (coverSlopeNum c : ℝ) := by
    unfold coverSlopeNum
    linarith [Nat.lt_floor_add_one (10 * c * coverSlopeDen c)]
  refine ⟨hb_pos, ?_, (div_le_iff₀ hb_posR).mpr hfl_le⟩
  rw [lt_div_iff₀ hb_posR]
  linarith

/-- Threshold for `lemma_cover_subgroups`: for any `c > 0`, for all sufficiently large `n`,
the block count `ℓ = coverNumBlocks (coverSlopeNum c) (coverSlopeDen c) n` and target size
`s = ⌈c log₂ n⌉` satisfy `0 < ℓ`, `s ≤ ℓ`, `2 ^ ℓ ≤ n ^ (10 c)`, and
`s * (n / ℓ + 1) < n / 9`. -/
theorem exists_threshold_cover_subgroups {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let ℓ := coverNumBlocks (coverSlopeNum c) (coverSlopeDen c) n
      let s := Nat.ceil (c * Real.logb 2 n)
      2 ≤ n ∧ 0 < ℓ ∧ s ≤ ℓ ∧
        ((2 ^ ℓ : ℕ) : ℝ) ≤ (n : ℝ) ^ (10 * c) ∧
        ((s * (n / ℓ + 1) : ℕ) : ℝ) < (n : ℝ) / 9 := by
  obtain ⟨hb_pos, hslope_gt, hslope_le⟩ := coverSlope_bounds hc
  set a := coverSlopeNum c
  set b := coverSlopeDen c
  have hb_posR : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hlog2_tend : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
    have : (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) = fun n : ℕ ↦ Real.log (n : ℝ) / Real.log 2 := rfl
    rw [this]
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos one_lt_two)
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using ho.tendsto_div_nhds_zero
    have h0' : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) / Real.log 2) atTop (𝓝 0) := by
      simpa using (h0.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
    refine h0'.congr fun n ↦ ?_
    rw [Real.logb, div_div, mul_comm (n : ℝ) (Real.log 2), ← div_div]
  have hev1 : ∀ᶠ n : ℕ in atTop,
      (100 : ℝ) * (1 / c + 1) < Real.logb 2 (n : ℝ) :=
    hlog2_tend.eventually_gt_atTop _
  have hev2 : ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (n : ℝ) / (n : ℝ) < 1 / (1000 * (c + 1)) :=
    hlog_div_n.eventually (gt_mem_nhds (by positivity))
  have hall := hev1.and (hev2.and (eventually_ge_atTop 400))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hbig_log, hsmall_ratio, h400⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2n : 2 ≤ n := by omega
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL_gt100 : 100 < L := by
    have : (0 : ℝ) < 1 / c := by positivity
    linarith
  have hL_pos : 0 < L := by linarith
  have hnatlog_le : (Nat.log 2 n : ℝ) ≤ L := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnatlog_gt : L - 1 < (Nat.log 2 n : ℝ) := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1 : ℕ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
    have hloglt : L < (Nat.log 2 n + 1 : ℕ) := by
      rw [Real.logb_lt_iff_lt_rpow one_lt_two hn_pos, Real.rpow_natCast]
      exact hlt
    push_cast at hloglt
    linarith
  set ℓ : ℕ := coverNumBlocks a b n
  set s : ℕ := Nat.ceil (c * L)
  have hℓ_le_real : (ℓ : ℝ) ≤ 10 * c * L := by
    have h1 : (ℓ : ℝ) ≤ ((a * Nat.log 2 n : ℕ) : ℝ) / b := Nat.cast_div_le
    push_cast at h1
    calc (ℓ : ℝ) ≤ ((a : ℝ) / b) * (Nat.log 2 n : ℝ) := by
            simpa only [mul_div_right_comm] using h1
      _ ≤ (10 * c) * L := mul_le_mul hslope_le hnatlog_le (Nat.cast_nonneg _) (by positivity)
      _ = 10 * c * L := by ring
  have hcL_big : 100 < c * L := by
    have h1 : 100 * (1 / c) < L := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hc
    field_simp at h2
    linarith
  have hℓ_ge_real : (9.3 : ℝ) * c * L ≤ (ℓ : ℝ) := by
    have hdiv_gt : ((a * Nat.log 2 n : ℕ) : ℝ) / b - 1 < (ℓ : ℝ) := by
      have hnat : a * Nat.log 2 n < (ℓ + 1) * b := by
        have hlt := Nat.lt_div_mul_add (a := a * Nat.log 2 n) hb_pos
        dsimp only [ℓ, coverNumBlocks]
        linarith
      have hreal : ((a * Nat.log 2 n : ℕ) : ℝ) < ((ℓ : ℝ) + 1) * b := by exact_mod_cast hnat
      have := (div_lt_iff₀ hb_posR).mpr hreal
      linarith
    have h1 : (19 / 2 : ℝ) * c * (L - 1) ≤ ((a * Nat.log 2 n : ℕ) : ℝ) / b := by
      push_cast
      rw [mul_div_right_comm]
      exact mul_le_mul hslope_gt.le hnatlog_gt.le (by linarith) (by positivity)
    have hc_small : c < 0.01 * (c * L) := by nlinarith
    linarith
  have hℓ_pos : 0 < ℓ := by
    have : (0 : ℝ) < (ℓ : ℝ) := by nlinarith
    exact_mod_cast this
  have hs_le_real : (s : ℝ) ≤ c * L + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hs_le_ℓ : s ≤ ℓ := by
    have : (s : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hpow2_le : ((2 ^ ℓ : ℕ) : ℝ) ≤ (n : ℝ) ^ (10 * c) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) ℓ]
    have hrhs : (n : ℝ) ^ (10 * c) = (2 : ℝ) ^ (10 * c * L) := by
      rw [mul_comm (10 * c) L, Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos]
    rw [hrhs]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hℓ_le_real
  have hdim_lt : ((s * (n / ℓ + 1) : ℕ) : ℝ) < (n : ℝ) / 9 := by
    have hdiv_le : ((n / ℓ : ℕ) : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := Nat.cast_div_le
    have hdiv_le' : (n : ℝ) / (ℓ : ℝ) ≤ (n : ℝ) / ((9.3 : ℝ) * c * L) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) hℓ_ge_real
    have hs_le_101 : (s : ℝ) ≤ 1.01 * (c * L) := by linarith
    have hterm1 : (s : ℝ) * ((n / ℓ : ℕ) : ℝ) ≤ (1.01 / 9.3 : ℝ) * (n : ℝ) := by
      calc (s : ℝ) * ((n / ℓ : ℕ) : ℝ)
          ≤ (1.01 * (c * L)) * ((n : ℝ) / ((9.3 : ℝ) * c * L)) :=
            mul_le_mul hs_le_101 (hdiv_le.trans hdiv_le') (Nat.cast_nonneg _) (by positivity)
        _ = (1.01 / 9.3 : ℝ) * (n : ℝ) := by
            have hne : c * L ≠ 0 := by positivity
            field_simp [hne]
    have hs_small : (s : ℝ) < (0.002 : ℝ) * (n : ℝ) := by
      have hL_lt : L < (n : ℝ) / (1000 * (c + 1)) := by
        have hlt := (div_lt_iff₀ hn_pos).mp hsmall_ratio
        linarith [show (1 / (1000 * (c + 1)) : ℝ) * (n : ℝ) = (n : ℝ) / (1000 * (c + 1)) by ring]
      have h1 : c * L < (0.001 : ℝ) * (n : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hL_lt hc
        have hc_div : c / (1000 * (c + 1)) ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        calc c * L < c * ((n : ℝ) / (1000 * (c + 1))) := hmul
          _ = (c / (1000 * (c + 1))) * (n : ℝ) := by ring
          _ ≤ (1 / 1000 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hc_div hn_pos.le
          _ = 0.001 * (n : ℝ) := by norm_num
      have hn400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h400
      linarith
    push_cast
    linarith
  exact ⟨h2n, hℓ_pos, hs_le_ℓ, hpow2_le, hdim_lt⟩

/-- **Combinatorial core of Lemma `lemma_cover_subgroups` (`Arvind.tex:533-544`)**:
For any fixed finite group `G` with `|G| ≥ 2` and any constant `c > 0`, for all sufficiently
large `n` and every subgroup `H ≤ G ^ n` with `δ(H) ≤ n / 2`, there exist `m ≤ n ^ (10 c)`
subgroups `H₁, …, H_m ≤ G ^ n` such that `B(H, c log₂ n) ⊆ ⋃ i, H_i` and `δ(H_i) ≤ 2n / 3`
for each `i`. (The deterministic logspace generator algorithm is certified in `UniformNC`.) -/
theorem lemma_cover_subgroups_exists (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : Subgroup (Fin n → G), subgroupDim H ≤ (n : ℝ) / 2 →
      ∃ (m : ℕ) (Hs : Fin m → Subgroup (Fin n → G)),
        (m : ℝ) ≤ (n : ℝ) ^ (10 * c) ∧
        subsetBall (H : Set (Fin n → G)) (c * Real.logb 2 n) ⊆
          ⋃ i : Fin m, (Hs i : Set (Fin n → G)) ∧
        ∀ i : Fin m, subgroupDim (Hs i) ≤ 2 * (n : ℝ) / 3 := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_cover_subgroups hc
  refine ⟨N₀, fun n hn H hH ↦ ?_⟩
  obtain ⟨h2n, hℓ_pos, hs_le_ℓ, hpow2_le, hdim_lt⟩ := hN₀ n hn
  set ℓ := coverNumBlocks (coverSlopeNum c) (coverSlopeDen c) n
  set s := Nat.ceil (c * Real.logb 2 n)
  set F : Finset (Finset (Fin ℓ)) := (Finset.univ : Finset (Fin ℓ)).powersetCard s
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i ↦ coverSubgroup H ℓ hℓ_pos (e i).1, ?_, ?_, ?_⟩
  · have hF_le : F.card ≤ 2 ^ ℓ := by
      have hsub : F ⊆ (Finset.univ : Finset (Fin ℓ)).powerset := fun A hA ↦
        Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1
      calc F.card ≤ (Finset.univ : Finset (Fin ℓ)).powerset.card := Finset.card_le_card hsub
        _ = 2 ^ ℓ := by simp
    exact (Nat.cast_le.mpr hF_le).trans hpow2_le
  · intro x hx
    obtain ⟨A, hAF, hxA⟩ := mem_coverSubgroup_of_mem_subsetBall H hℓ_pos hs_le_ℓ
      (Nat.le_ceil _) hx
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨A, hAF⟩, ?_⟩
    simpa [e] using hxA
  · intro i
    have : (coordSubgroup G (coverCoordSet n ℓ hℓ_pos (e i).1)).Normal :=
      coordSubgroup_normal _
    have hA_card : (e i).1.card = s := (Finset.mem_powersetCard.mp (e i).2).2
    have hK_dim : subgroupDim (coordSubgroup G (coverCoordSet n ℓ hℓ_pos (e i).1)) <
        (n : ℝ) / 9 := by
      rw [subgroupDim_coordSubgroup hG]
      have hle : ((coverCoordSet n ℓ hℓ_pos (e i).1).card : ℝ) ≤
          ((s * (n / ℓ + 1) : ℕ) : ℝ) := by
        have hnat := card_coverCoordSet_le n ℓ hℓ_pos (e i).1
        rw [hA_card] at hnat
        exact_mod_cast hnat
      exact hle.trans_lt hdim_lt
    have hsup := subgroupDim_sup_normal_le hG H (coordSubgroup G (coverCoordSet n ℓ hℓ_pos (e i).1))
    change subgroupDim (H ⊔ coordSubgroup G (coverCoordSet n ℓ hℓ_pos (e i).1)) ≤ 2 * (n : ℝ) / 3
    linarith

end CoverSubgroups

/-! ### `lemma_exp_hitting_set` and `corollary_exp_hitting_set` -/

section ExpanderHittingSet

/-- **Lemma `lemma_exp_hitting_set` (`Arvind.tex:599-607`)**:
For any fixed finite group `G` with `|G| ≥ 2` and any constant `c > 0`, for all sufficiently
large `n`, if `S` is a nonempty symmetric multiset in `G ^ n` with
`λ(C(G ^ n, S)) < 1 / n ^ (20 c)`, then for any `m ≤ n ^ (10 c)` subgroups `H₁, …, H_m ≤ G ^ n`
with `δ(H_i) ≤ 2n / 3` for all `i`, there exists an index `j : S.Index` such that
`S.val j ∉ ⋃ i, H_i`. -/
theorem lemma_exp_hitting_set (G : Type*) [Group G] [Fintype G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (S : SymmetricMultiset (Fin n → G)),
      0 < S.card →
      S.cayleyGraph.spectralExpansion < 1 / (n : ℝ) ^ (20 * c) →
      ∀ (m : ℕ) (Hs : Fin m → Subgroup (Fin n → G)),
        (m : ℝ) ≤ (n : ℝ) ^ (10 * c) →
        (∀ i : Fin m, subgroupDim (Hs i) ≤ 2 * (n : ℝ) / 3) →
        ∃ j : S.Index, ∀ i : Fin m, S.val j ∉ Hs i := by
  classical
  obtain ⟨N₀, hN₀⟩ := lemma_exp_set_subgps_lt G hG (d := 20 * c) (by positivity)
  refine ⟨max N₀ 2, fun n hn S hSpos hspec m Hs hm hHs ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have h2n : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hSposR : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSpos
  have hExp : IsExpanderGraph S.cayleyGraph (Fintype.card G ^ n) S.card
      (1 / (n : ℝ) ^ (20 * c)) :=
    isExpanderGraph_iff.mpr
      ⟨by rw [Fintype.card_fun, Fintype.card_fin], S.card_eq.symm, hSpos, hspec.le⟩
  have hlt_each (i : Fin m) : (S.countIn (Hs i) : ℝ) < S.card / (n : ℝ) ^ (10 * c) := by
    have h1 := hN₀ n hn0 S (1 / (n : ℝ) ^ (20 * c)) hExp le_rfl (Hs i) (hHs i)
    rw [show 20 * c / 2 = 10 * c by ring] at h1
    have h2 := (div_lt_iff₀ hSposR).mp h1
    rw [one_div, mul_comm, ← div_eq_mul_inv] at h2
    exact h2
  set Bad : Finset S.Index := Finset.univ.filter fun j : S.Index ↦ ∃ i : Fin m, S.val j ∈ Hs i
  have hBad_lt : (Bad.card : ℝ) < S.card := by
    have hsub : Bad ⊆ Finset.univ.biUnion (fun i : Fin m ↦
        Finset.univ.filter fun j : S.Index ↦ S.val j ∈ (Hs i : Set (Fin n → G))) := by
      intro j hj
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩⟩
    have hsum_le : (Bad.card : ℝ) ≤ ∑ i : Fin m, (S.countIn (Hs i) : ℝ) := by
      have hnat : Bad.card ≤ ∑ i : Fin m, S.countIn (Hs i) := by
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [SymmetricMultiset.countIn_eq]
      exact_mod_cast hnat
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum_le
      linarith
    · have : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
      have hsum_lt : ∑ i : Fin m, (S.countIn (Hs i) : ℝ) <
          ∑ _i : Fin m, (S.card / (n : ℝ) ^ (10 * c)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt_each i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      have hleS : (m : ℝ) * (S.card / (n : ℝ) ^ (10 * c)) ≤ S.card := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm (S.card : ℝ)]
        exact mul_le_mul_of_nonneg_right hm hSposR.le
      linarith
  have hBad_lt_nat : Bad.card < Fintype.card S.Index := by
    rw [SymmetricMultiset.card_eq] at hBad_lt
    exact_mod_cast hBad_lt
  have hBad_lt_univ : Bad.card < (Finset.univ : Finset S.Index).card := by
    rwa [Finset.card_univ]
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt_univ
  refine ⟨j, fun i hi ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hi⟩⟩)⟩

/-- **Corollary `corollary_exp_hitting_set` (`Arvind.tex:940-946`)**:
For any fixed finite group `G` with `|G| ≥ 2` and any constant `c > 0`, for all sufficiently
large `n` and any nonempty symmetric multiset `S` in `G ^ n` with
`λ(C(G ^ n, S)) < 1 / n ^ (20 c)`, every subgroup `H ≤ G ^ n` with `δ(H) ≤ n / 2` admits an
element `S.val j ∉ B(H, c log₂ n)`. -/
theorem corollary_exp_hitting_set (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (S : SymmetricMultiset (Fin n → G)),
      0 < S.card →
      S.cayleyGraph.spectralExpansion < 1 / (n : ℝ) ^ (20 * c) →
      ∀ H : Subgroup (Fin n → G), subgroupDim H ≤ (n : ℝ) / 2 →
        ∃ j : S.Index, IsRFar (S.val j) (H : Set (Fin n → G)) (c * Real.logb 2 n) := by
  obtain ⟨N₁, hN₁⟩ := lemma_cover_subgroups_exists G hG hc
  obtain ⟨N₂, hN₂⟩ := lemma_exp_hitting_set G hG hc
  refine ⟨max N₁ N₂, fun n hn S hSpos hspec H hH ↦ ?_⟩
  obtain ⟨m, Hs, hm, hcov, hHs⟩ := hN₁ n (le_trans (le_max_left _ _) hn) H hH
  obtain ⟨j, hj⟩ := hN₂ n (le_trans (le_max_right _ _) hn) S hSpos hspec m Hs hm hHs
  refine ⟨j, isRFar_iff_notMem_subsetBall.mpr fun hmem ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hmem)
  exact hj i hi

end ExpanderHittingSet

end Papers.arxiv_0909_5313
