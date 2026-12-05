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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_0909_5313.AbelianRPP
public import Papers.arxiv_0909_5313.GroupEncodings

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.PolyTime.PessimisticEstimator
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0909_5313.AffineSlice
import Papers.arxiv_0909_5313.CoverSubgroupsLogSpace

/-!
# Polynomial-Time Algorithms for the Remote Point Problem over General Finite Groups

This module proves the two main deterministic polynomial-time algorithmic theorems for arbitrary
(possibly non-Abelian) finite groups `G` (`|G| ≥ 2`) in Section 5 of V. Arvind and S. Srinivasan,
*"The Remote Point Problem, Small Bias Spaces, and Expanding Generator Sets"* (`arXiv:0909.5313`),
together with unconditional non-degenerate intended-domain witnesses confirming joint satisfiability
of the theorem hypotheses on both Abelian and non-Abelian finite groups.

## Main results
* `thm_rpp_non_abelian`: Theorem `thm_rpp_non_abelian` (`Arvind.tex:873-876`) — for any fixed
  finite group `G` (`|G| ≥ 2`) and constant `c > 0`, the RPP over `G` admits a deterministic
  polynomial-time `(n / 2, c log₂ n)`-algorithm (for all sufficiently large `n`).
* `thm_arb_k`: Theorem `thm_arb_k` (`Arvind.tex:918-922`) — for any fixed finite group `G`
  (`|G| ≥ 2`) and constant `c > 0`, the RPP over `G` admits a deterministic polynomial-time
  `(k, c n log₂ k / k)`-algorithm for all sufficiently large `k ≥ K₀` with `2 * k ≤ n`.
* `witness_abelian_rpp_intended`, `witness_nonabelian_rpp_intended`: unconditional non-degenerate
  intended-domain witnesses over `Multiplicative (ZMod 2)` and the non-Abelian symmetric group
  `Equiv.Perm (Fin 3)`.
-/

public section

namespace Papers.arxiv_0909_5313

open Filter Topology Cslib.Computability Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Prefix-Slice Averaging and Asymptotic Counting Threshold -/

section GeneralRPPHelpers

/-- Explicit enumeration of all elements of a fixed finite group `G`. -/
private noncomputable def groupChoiceList (G : Type) [Fintype G] : List G :=
  List.ofFn (Fintype.equivFin G).symm

private theorem mem_groupChoiceList {G : Type} [Fintype G] (g : G) : g ∈ groupChoiceList G := by
  unfold groupChoiceList
  rw [List.mem_ofFn]
  exact ⟨Fintype.equivFin G g, by simp⟩

/-- Exact partitioning of `prefixSlice H y` across the next coordinate `g : G` when `y.length < n`.
-/
private theorem sum_card_prefixSlice_snoc {G : Type} [Group G] [Fintype G]
    {n : ℕ} (H : Subgroup (Fin n → G)) {y : List G} (hy : y.length < n) :
    ∑ g : G, Nat.card (prefixSlice H (y ++ [g])) = Nat.card (prefixSlice H y) := by
  classical
  have hget_lt (g : G) (j : ℕ) (hj : j < y.length) : (y ++ [g]).getD j 1 = y.getD j 1 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  have hget_eq (g : G) : (y ++ [g]).getD y.length 1 = g := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp
  let e : (Σ g : G, prefixSlice H (y ++ [g])) ≃ prefixSlice H y :=
    { toFun := fun ⟨g, x, hx⟩ ↦
        ⟨x, mem_prefixSlice_iff.mpr ⟨(mem_prefixSlice_iff.mp hx).1, fun j hj ↦ by
          have h1 := (mem_prefixSlice_iff.mp hx).2 j (by simp; omega)
          rwa [hget_lt g j.val hj] at h1⟩⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨x ⟨y.length, hy⟩, ⟨x, mem_prefixSlice_iff.mpr ⟨(mem_prefixSlice_iff.mp hx).1, fun j hj ↦ by
          simp only [List.length_append, List.length_singleton] at hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
          · rw [hget_lt _ j.val hlt]
            exact (mem_prefixSlice_iff.mp hx).2 j hlt
          · have hj_eq : j = ⟨y.length, hy⟩ := Fin.ext heq
            rw [heq, hget_eq, hj_eq]⟩⟩⟩
      left_inv := fun ⟨g, x, hx⟩ ↦ by
        have hgx : x ⟨y.length, hy⟩ = g := by
          have h1 := (mem_prefixSlice_iff.mp hx).2 ⟨y.length, hy⟩ (by simp)
          simpa [hget_eq] using h1
        exact Sigma.ext hgx
          ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hgx])).mpr rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
  calc ∑ g : G, Nat.card (prefixSlice H (y ++ [g]))
      = ∑ g : G, Fintype.card (prefixSlice H (y ++ [g])) := by
          simp only [Nat.card_eq_fintype_card]
    _ = Fintype.card (Σ g : G, prefixSlice H (y ++ [g])) := (Fintype.card_sigma).symm
    _ = Nat.card (Σ g : G, prefixSlice H (y ++ [g])) := (Nat.card_eq_fintype_card).symm
    _ = Nat.card (prefixSlice H y) := Nat.card_congr e

/-- Asymptotic threshold: for `|G| ≥ 2` and `c > 0`, `n ^ (10 * c) * |G| ^ (2n / 3) < |G| ^ n`
for all sufficiently large `n`. -/
private theorem exists_threshold_general_rpp {G : Type} [Fintype G]
    (hG : 2 ≤ Fintype.card G) (c : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (n : ℝ) ^ (10 * c) * (Fintype.card G : ℝ) ^ (2 * (n : ℝ) / 3) <
        ((Fintype.card G ^ n : ℕ) : ℝ) := by
  have hG1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hG0 : (0 : ℝ) < Fintype.card G := by linarith
  let r : ℝ := (Fintype.card G : ℝ) ^ ((1 : ℝ) / 3)
  have hr1 : 1 < r := Real.one_lt_rpow hG1 (by norm_num)
  let d : ℕ := Nat.ceil (10 * c)
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d / r ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hr1
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ d / r ^ n < 1 :=
    htend.eventually (gt_mem_nhds one_pos)
  have hall := hev.and (eventually_ge_atTop 1)
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hlt, hn1⟩ := hN₀ n hn
  have hr_pos : 0 < r ^ n := pow_pos (by linarith) n
  have hnd_lt : (n : ℝ) ^ d < r ^ n := (div_lt_one hr_pos).mp hlt
  have hpow_le : (n : ℝ) ^ (10 * c) ≤ (n : ℝ) ^ d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (Nat.le_ceil _)
  have hnc_lt : (n : ℝ) ^ (10 * c) < (Fintype.card G : ℝ) ^ ((n : ℝ) / 3) := by
    have hrn_eq : r ^ n = (Fintype.card G : ℝ) ^ ((n : ℝ) / 3) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG0.le]
      congr 1; ring
    rw [← hrn_eq]
    exact hpow_le.trans_lt hnd_lt
  have hmul := mul_lt_mul_of_pos_right hnc_lt
    (Real.rpow_pos_of_pos hG0 (2 * (n : ℝ) / 3))
  have hadd : (Fintype.card G : ℝ) ^ ((n : ℝ) / 3) *
      (Fintype.card G : ℝ) ^ (2 * (n : ℝ) / 3) = ((Fintype.card G ^ n : ℕ) : ℝ) := by
    rw [← Real.rpow_add hG0, show (n : ℝ) / 3 + 2 * (n : ℝ) / 3 = (n : ℝ) by ring,
      Real.rpow_natCast, Nat.cast_pow]
  rwa [hadd] at hmul

end GeneralRPPHelpers

/-! ### Theorem `thm_rpp_non_abelian` (`Arvind.tex:873-876`) -/

section NonAbelianRPP

/-- **Theorem `thm_rpp_non_abelian` (`Arvind.tex:873-876`)**:
For any fixed finite group `G` with `|G| ≥ 2` and any constant `c > 0`, the Remote Point Problem
over `G` has a deterministic polynomial-time `(n / 2, c log₂ n)`-algorithm: for all sufficiently
large `n` and every subgroup `H ≤ G ^ n` with `δ(H) ≤ n / 2`, the algorithm outputs a point
`x ∈ G ^ n` that is `c log₂ n`-far from `H`. -/
theorem thm_rpp_non_abelian (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c) :
    ∃ alg : ℕ × List (List G) → List G,
      ComputableInPolyTime alg (encSubgroupInput G) (encList (encGroup G)) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ gens : List (List G),
        let H := subgroupOfGens G n gens
        subgroupDim H ≤ (n : ℝ) / 2 →
          (alg (n, gens)).length = n ∧
          IsRFar (vecOfList G n (alg (n, gens))) (H : Set (Fin n → G)) (c * Real.logb 2 n) := by
  obtain ⟨covAlg, hcov_ls, _, N₁, hcov_spec⟩ := lemma_cover_subgroups G hG hc
  obtain ⟨sliceAlg, hslice_pt, hslice_spec⟩ := corollary_affine_xn G
  obtain ⟨N₂, hN₂⟩ := exists_threshold_general_rpp (G := G) hG c
  have hcov_pt : ComputableInPolyTime covAlg (encSubgroupInput G) (encSubgroupCollection G) :=
    ComputableInLogSpace.computableInPolyTime hcov_ls
  let b := Fintype.card G
  let gr : PolyTimeChoiceGreedyInput (ℕ × List (List G)) ℕ G (List G) ℕ :=
    { rounds := fun inp ↦ List.range inp.1
      choices := fun _ _ ↦ groupChoiceList G
      init := fun _ ↦ []
      branch := fun _ _ g y ↦ y ++ [g]
      estimate := fun inp y ↦
        b ^ y.length * ((covAlg inp).map fun gH ↦ sliceAlg ((inp.1, gH), y)).sum }
  -- Polynomial-time computability of `gr.run` via `computableInPolyTime_run_nat`.
  have hrun_pt : ComputableInPolyTime gr.run (encSubgroupInput G) (encList (encGroup G)) := by
    let encI := encSubgroupInput G
    let encS := encList (encGroup G)
    have hrounds : ComputableInPolyTime gr.rounds encI (encList encUnary) :=
      unary_range' (fst encUnary (encList (encList (encGroup G))))
    have hchoices : ComputableInPolyTime (fun p : (ℕ × List (List G)) × ℕ ↦ gr.choices p.1 p.2)
        (encPair encI encUnary) (encList (encGroup G)) :=
      const (groupChoiceList G)
    have hinit : ComputableInPolyTime gr.init encI encS := const []
    have hbranch : ComputableInPolyTime
        (fun p : (((ℕ × List (List G)) × List G) × ℕ) × G ↦
          gr.branch p.1.1.1 p.1.2 p.2 p.1.1.2)
        (PolyTimeChoiceGreedyInput.encChoiceInput encI encS encUnary (encGroup G)) encS := by
      have hy := (snd encI encS).comp ((fst (encPair encI encS) encUnary).comp
        (fst (encPair (encPair encI encS) encUnary) (encGroup G)))
      have hg := snd (encPair (encPair encI encS) encUnary) (encGroup G)
      have hsing := (cons (encGroup G)).comp (hg.prod (const []))
      exact (listAppend (encGroup G)).comp (hy.prod hsing)
    have hest : ComputableInPolyTime
        (fun p : (ℕ × List (List G)) × List G ↦ gr.estimate p.1 p.2)
        (encPair encI encS) encNat := by
      have hinp := fst encI encS
      have hy := snd encI encS
      have hn := (fst encUnary (encList (encList (encGroup G)))).comp hinp
      have hpow := binary_pow' (const b) ((length_list (encGroup G)).comp hy)
      have hcov := hcov_pt.comp hinp
      have hslice_item : ComputableInPolyTime
          (fun q : (ℕ × List G) × List (List G) ↦ sliceAlg ((q.1.1, q.2), q.1.2))
          (encPair (encPair encUnary encS) (encList (encList (encGroup G)))) encNat := by
        have hq1 := fst (encPair encUnary encS) (encList (encList (encGroup G)))
        have hgH := snd (encPair encUnary encS) (encList (encList (encGroup G)))
        have hqn := (fst encUnary encS).comp hq1
        have hqy := (snd encUnary encS).comp hq1
        exact hslice_pt.comp ((hqn.prod hgH).prod hqy)
      have hsum := binary_sum.comp (mapWith hslice_item (hn.prod hy) hcov)
      exact binary_mul.comp (hpow.prod hsum)
    let B : ℕ := ((groupChoiceList G).map fun g ↦ (encGroup G g).length).sum
    let growth : ℕ × List (List G) → ℕ := fun _ ↦ 2 * B + 1
    have hpoly : PolyBounded (fun x ↦ (encI x).length) growth :=
      (const (encIn := encI) (2 * B + 1)).polyBounded
    have hgrowth : ∀ x y r g, r ∈ gr.rounds x → g ∈ gr.choices x r →
        (encS (gr.branch x r g y)).length ≤ (encS y).length + growth x := by
      intro x y _ g _ hg
      dsimp only [gr, encS, growth]
      rw [length_encList, length_encList, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hgle : (encGroup G g).length ≤ B :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
      omega
    exact gr.computableInPolyTime_run_nat hrounds hchoices hinit hbranch hest hpoly hgrowth
  -- Exact averaging step for `gr.run_spec`.
  let Inv : (ℕ × List (List G)) → List ℕ → List G → Prop :=
    fun inp rs y ↦ y.length + rs.length = inp.1
  have hrun_spec (inp : ℕ × List (List G)) :
      Inv inp [] (gr.run inp) ∧ gr.estimate inp (gr.run inp) ≤ gr.estimate inp [] := by
    refine gr.run_spec Inv (fun x ↦ by simp [Inv, gr]) ?_ ?_ inp
    · intro x r rs y g hinv _
      dsimp only [Inv, gr] at hinv ⊢
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hinv
      omega
    · intro x r rs y hinv
      dsimp only [Inv] at hinv
      simp only [List.length_cons] at hinv
      have hy_lt : y.length < x.1 := by omega
      have hsum_slice (L : List (List (List G))) :
          ∑ g : G, (L.map fun gH ↦ sliceAlg ((x.1, gH), y ++ [g])).sum =
            (L.map fun gH ↦ sliceAlg ((x.1, gH), y)).sum := by
        induction L with
        | nil => simp
        | cons gH tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          congr 1
          have h1 : ∀ g : G, sliceAlg ((x.1, gH), y ++ [g]) =
              Nat.card (prefixSlice (subgroupOfGens G x.1 gH) (y ++ [g])) :=
            fun g ↦ hslice_spec x.1 gH (y ++ [g]) (by simp; omega)
          simp_rw [h1]
          rw [sum_card_prefixSlice_snoc (subgroupOfGens G x.1 gH) hy_lt,
            hslice_spec x.1 gH y hy_lt.le]
      have hsum_est : ∑ g : G, gr.estimate x (y ++ [g]) = b * gr.estimate x y := by
        dsimp only [gr]
        simp only [List.length_append, List.length_singleton, pow_succ', mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_slice (covAlg x)]
      have hex : ∃ g : G, gr.estimate x (y ++ [g]) ≤ gr.estimate x y := by
        by_contra hnot
        push Not at hnot
        have : Nonempty G := Fintype.card_pos_iff.mp (by omega)
        have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset G))
          Finset.univ_nonempty fun g _ ↦ hnot g
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_est] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨g, hg_le⟩ := hex
      exact ⟨g, mem_groupChoiceList g, hg_le⟩
  refine ⟨gr.run, hrun_pt, max N₁ N₂, fun n hn gens hdim ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hlen_cov, hsub_cov, hdim_cov⟩ := hcov_spec n hn1 gens hdim
  obtain ⟨hinv_end, hest_le⟩ := hrun_spec (n, gens)
  have hx_len : (gr.run (n, gens)).length = n := by simpa [Inv] using hinv_end
  refine ⟨hx_len, ?_⟩
  -- Bound initial estimate `gr.estimate (n, gens) [] < |G| ^ n`.
  have hG1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hG0 : (0 : ℝ) < b := by linarith
  have hcard_bound : ∀ i : Fin (covAlg (n, gens)).length,
      (sliceAlg ((n, (covAlg (n, gens))[i.val]), []) : ℝ) ≤ (b : ℝ) ^ (2 * (n : ℝ) / 3) := by
    intro i
    rw [hslice_spec n (covAlg (n, gens))[i.val] [] (Nat.zero_le n)]
    have hps : prefixSlice (subgroupOfGens G n (covAlg (n, gens))[i.val]) [] =
        (subgroupOfGens G n (covAlg (n, gens))[i.val] : Set (Fin n → G)) := by
      ext z; simp [mem_prefixSlice_iff]
    rw [hps]
    have hdim_i := hdim_cov i
    rw [subgroupDim_eq] at hdim_i
    have hpos : (0 : ℝ) < Nat.card (subgroupOfGens G n (covAlg (n, gens))[i.val]) := by
      exact_mod_cast Nat.card_pos (α := subgroupOfGens G n (covAlg (n, gens))[i.val])
    have hle := (Real.logb_le_iff_le_rpow hG1 hpos).mp hdim_i
    simpa [b] using hle
  have hsum_init_le :
      (((covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), [])).sum : ℝ) ≤
        ((covAlg (n, gens)).length : ℝ) * (b : ℝ) ^ (2 * (n : ℝ) / 3) := by
    have hsum_fin :
        (((covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), [])).sum : ℝ) =
        ∑ i : Fin (covAlg (n, gens)).length,
          (sliceAlg ((n, (covAlg (n, gens))[i.val]), []) : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]
      change ((covAlg (n, gens)).map fun gH ↦ (sliceAlg ((n, gH), []) : ℝ)).sum = _
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rw [hsum_fin]
    calc ∑ i : Fin (covAlg (n, gens)).length,
            (sliceAlg ((n, (covAlg (n, gens))[i.val]), []) : ℝ)
        ≤ ∑ _i : Fin (covAlg (n, gens)).length, (b : ℝ) ^ (2 * (n : ℝ) / 3) :=
            Finset.sum_le_sum fun i _ ↦ hcard_bound i
      _ = ((covAlg (n, gens)).length : ℝ) * (b : ℝ) ^ (2 * (n : ℝ) / 3) := by
            simp [Finset.sum_const]
  have hest_init_lt : gr.estimate (n, gens) [] < b ^ n := by
    have hR : (gr.estimate (n, gens) [] : ℝ) < ((b ^ n : ℕ) : ℝ) := by
      have h0 : (gr.estimate (n, gens) [] : ℝ) =
          (((covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), [])).sum : ℝ) := by
        simp [gr]
      rw [h0]
      calc (((covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), [])).sum : ℝ)
          ≤ ((covAlg (n, gens)).length : ℝ) * (b : ℝ) ^ (2 * (n : ℝ) / 3) := hsum_init_le
        _ ≤ (n : ℝ) ^ (10 * c) * (b : ℝ) ^ (2 * (n : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hlen_cov (Real.rpow_nonneg hG0.le _)
        _ < ((b ^ n : ℕ) : ℝ) := hN₂ n hn2
    exact_mod_cast hR
  have hsum_end_zero :
      ((covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), gr.run (n, gens))).sum = 0 := by
    have hlt : b ^ n * ((covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), gr.run (n, gens))).sum <
        b ^ n := by
      have h1 : gr.estimate (n, gens) (gr.run (n, gens)) < b ^ n :=
        lt_of_le_of_lt hest_le hest_init_lt
      simpa [gr, hx_len] using h1
    by_contra hne
    have hpos : 1 ≤ ((covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), gr.run (n, gens))).sum :=
      Nat.pos_of_ne_zero hne
    have hge : b ^ n ≤ b ^ n *
        ((covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), gr.run (n, gens))).sum :=
      Nat.le_mul_of_pos_right (b ^ n) hpos
    omega
  -- Conclude `vecOfList G n (gr.run (n, gens)) ∉ ⋃ i, H_i ⊇ subsetBall H (c log₂ n)`.
  rw [isRFar_iff_notMem_subsetBall]
  intro hxBall
  obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp (hsub_cov hxBall)
  have hmem_slice : vecOfList G n (gr.run (n, gens)) ∈
      prefixSlice (subgroupOfGens G n (covAlg (n, gens))[i.val]) (gr.run (n, gens)) :=
    mem_prefixSlice_iff.mpr ⟨hi_mem, fun j _ ↦ vecOfList_apply (gr.run (n, gens)) j⟩
  have hcard_pos : 0 < Nat.card
      (prefixSlice (subgroupOfGens G n (covAlg (n, gens))[i.val]) (gr.run (n, gens))) := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨⟨vecOfList G n (gr.run (n, gens)), hmem_slice⟩⟩
  have hterm_mem : sliceAlg ((n, (covAlg (n, gens))[i.val]), gr.run (n, gens)) ∈
      (covAlg (n, gens)).map fun gH ↦ sliceAlg ((n, gH), gr.run (n, gens)) :=
    List.mem_map.mpr ⟨(covAlg (n, gens))[i.val], List.getElem_mem i.isLt, rfl⟩
  have hterm_le := List.le_sum_of_mem hterm_mem
  rw [hsum_end_zero, hslice_spec n (covAlg (n, gens))[i.val] (gr.run (n, gens)) hx_len.le]
    at hterm_le
  omega

end NonAbelianRPP

/-! ### Theorem `thm_arb_k` (`Arvind.tex:918-922`) -/

section ArbitraryKGeneralRPP

/-- Indexing into a flattened list of blocks of lengths `L 0, L 1, …, L (r - 1)`. -/
private theorem flatMap_range_getD {α : Type*} (d : α) (f : ℕ → List α)
    (m k n : ℕ) (hm : 0 < m) (h2km : m * (2 * k) ≤ n)
    (hlen : ∀ i < m, (f i).length = if i + 1 < m then 2 * k else n - i * (2 * k)) :
    ((List.range m).flatMap f).length = n ∧
    ∀ (i : Fin m) (t : ℕ),
      t < (if i.val + 1 < m then 2 * k else n - i.val * (2 * k)) →
      ((List.range m).flatMap f).getD (i.val * (2 * k) + t) d = (f i.val).getD t d := by
  have hpref : ∀ r ≤ m,
      ((List.range r).flatMap f).length =
        if r < m then r * (2 * k) else n := by
    intro r
    induction r with
    | zero => intro _; simp [hm]
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih (by omega), hlen r (by omega)]
      simp only [show r < m by omega, ↓reduceIte]
      split_ifs with hlt
      · ring
      · have hrm : r * (2 * k) ≤ n := by
          have : r * (2 * k) ≤ m * (2 * k) := Nat.mul_le_mul_right _ (by omega)
          omega
        omega
  refine ⟨by simpa using hpref m le_rfl, fun i t ht ↦ ?_⟩
  have hsplit : List.range m = List.range i.val ++ [i.val] ++
      (List.range (m - (i.val + 1))).map (i.val + 1 + ·) := by
    have h1 : List.range m = List.range (i.val + 1) ++
        (List.range (m - (i.val + 1))).map (i.val + 1 + ·) := by
      rw [← List.range_add, show i.val + 1 + (m - (i.val + 1)) = m by omega]
    rw [h1, List.range_succ]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hleft_len : ((List.range i.val).flatMap f).length = i.val * (2 * k) := by
    have := hpref i.val i.isLt.le
    simpa [i.isLt] using this
  have hmid_len : (f i.val).length = if i.val + 1 < m then 2 * k else n - i.val * (2 * k) :=
    hlen i.val i.isLt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [List.length_append, hleft_len, hmid_len]; omega)]
  rw [List.getElem?_append_right (by rw [hleft_len]; omega)]
  rw [hleft_len, Nat.add_sub_cancel_left]

/-- **Theorem `thm_arb_k` (`Arvind.tex:918-922`)**:
For any fixed finite group `G` with `|G| ≥ 2` and any constant `c > 0`, the Remote Point Problem
over `G` has a deterministic polynomial-time `(k, c n log₂ k / k)`-algorithm for all sufficiently
large `k ≥ K₀` with `2 * k ≤ n`. -/
theorem thm_arb_k (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c) :
    ∃ alg : (ℕ × ℕ) × List (List G) → List G,
      ComputableInPolyTime alg (encSubgroupKInput G) (encList (encGroup G)) ∧
      ∃ K₀ : ℕ, ∀ n k : ℕ, K₀ ≤ k → 2 * k ≤ n → ∀ gens : List (List G),
        let H := subgroupOfGens G n gens
        subgroupDim H ≤ (k : ℝ) →
          (alg ((n, k), gens)).length = n ∧
          IsRFar (vecOfList G n (alg ((n, k), gens))) (H : Set (Fin n → G))
            (c * (n : ℝ) * Real.logb 2 k / (k : ℝ)) := by
  obtain ⟨alg₁, halg₁_pt, N₀, halg₁_spec⟩ := thm_rpp_non_abelian G hG (show 0 < 4 * c by positivity)
  let mOf (inp : (ℕ × ℕ) × List (List G)) : ℕ :=
    if 0 < inp.1.2 ∧ 2 * inp.1.2 ≤ inp.1.1 then inp.1.1 / (2 * inp.1.2) else 0
  let blkLen (inp : (ℕ × ℕ) × List (List G)) (i : ℕ) : ℕ :=
    if i + 1 < mOf inp then 2 * inp.1.2 else inp.1.1 - i * (2 * inp.1.2)
  let blkGens (inp : (ℕ × ℕ) × List (List G)) (i : ℕ) : List (List G) :=
    inp.2.map fun v ↦ (List.range (blkLen inp i)).map fun t ↦ v.getD (i * (2 * inp.1.2) + t) 1
  let alg (inp : (ℕ × ℕ) × List (List G)) : List G :=
    (List.range (mOf inp)).flatMap fun i ↦ alg₁ (blkLen inp i, blkGens inp i)
  have hm_pt : ComputableInPolyTime mOf (encSubgroupKInput G) encUnary := by
    apply ComputableInLogSpace.computableInPolyTime
    have hnk := ComputableInLogSpace.fst (encPair encUnary encUnary)
      (encList (encList (encGroup G)))
    have hn := (ComputableInLogSpace.fst encUnary encUnary).comp hnk
    have hk := (ComputableInLogSpace.snd encUnary encUnary).comp hnk
    have h2k := ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 2) hk
    have hcond := ComputableInLogSpace.bool_and
      (ComputableInLogSpace.unaryLt (ComputableInLogSpace.const 0) hk)
      (ComputableInLogSpace.unaryLe h2k hn)
    exact (ComputableInLogSpace.ite hcond (ComputableInLogSpace.unaryDiv hn h2k)
      (ComputableInLogSpace.const 0)).congr_fun fun inp ↦ by
        simp only [mOf, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  have halg_pt : ComputableInPolyTime alg (encSubgroupKInput G) (encList (encGroup G)) := by
    let encIn := encSubgroupKInput G
    have hblkLen_pt : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (List G)) × ℕ ↦ blkLen p.1 p.2)
        (encPair encIn encUnary) encUnary := by
      have hp1 := fst encIn encUnary
      have hi := snd encIn encUnary
      have hnk := (fst (encPair encUnary encUnary) (encList (encList (encGroup G)))).comp hp1
      have hn := (fst encUnary encUnary).comp hnk
      have hk := (snd encUnary encUnary).comp hnk
      have h2k := unary_mul' (const 2) hk
      have hcond := unary_lt' (unary_add' hi (const 1)) (hm_pt.comp hp1)
      have hrem := unary_sub' hn (unary_mul' hi h2k)
      suffices h : ComputableInPolyTime
          (fun p : ((ℕ × ℕ) × List (List G)) × ℕ ↦
            if decide (p.2 + 1 < mOf p.1) = true then 2 * p.1.1.2
            else p.1.1.1 - p.2 * (2 * p.1.1.2))
          (encPair encIn encUnary) encUnary by
        have heq : (fun p : ((ℕ × ℕ) × List (List G)) × ℕ ↦
            if decide (p.2 + 1 < mOf p.1) = true then 2 * p.1.1.2
            else p.1.1.1 - p.2 * (2 * p.1.1.2)) =
            (fun p ↦ blkLen p.1 p.2) := by
          funext p; simp only [blkLen, decide_eq_true_eq]
        exact heq ▸ h
      exact ite' hcond h2k hrem
    have hblkGens_pt : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (List G)) × ℕ ↦ blkGens p.1 p.2)
        (encPair encIn encUnary) (encList (encList (encGroup G))) := by
      have hp1 := fst encIn encUnary
      have hi := snd encIn encUnary
      have hnk := (fst (encPair encUnary encUnary) (encList (encList (encGroup G)))).comp hp1
      have hk := (snd encUnary encUnary).comp hnk
      have hgens := (snd (encPair encUnary encUnary) (encList (encList (encGroup G)))).comp hp1
      have hstart := unary_mul' hi (unary_mul' (const 2) hk)
      have hrow : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × List G ↦
            (List.range q.1.2).map fun t ↦ q.2.getD (q.1.1 + t) 1)
          (encPair (encPair encUnary encUnary) (encList (encGroup G))) (encList (encGroup G)) := by
        let encQ := encPair (encPair encUnary encUnary) (encList (encGroup G))
        have hq1 := fst (encPair encUnary encUnary) (encList (encGroup G))
        have hqstart := (fst encUnary encUnary).comp hq1
        have hqL := (snd encUnary encUnary).comp hq1
        have hqv := snd (encPair encUnary encUnary) (encList (encGroup G))
        have hcell : ComputableInPolyTime
            (fun r : ((ℕ × ℕ) × List G) × ℕ ↦ r.1.2.getD (r.1.1.1 + r.2) 1)
            (encPair encQ encUnary) (encGroup G) :=
          listGetDWithInput (hqv.comp (fst encQ encUnary))
            (unary_add' (hqstart.comp (fst encQ encUnary)) (snd encQ encUnary)) (1 : G)
        exact mapWith hcell id' (unary_range' hqL)
      exact mapWith hrow (hstart.prod hblkLen_pt) hgens
    exact flatMapWithInput (unary_range' hm_pt)
      (halg₁_pt.comp (hblkLen_pt.prod hblkGens_pt))
  refine ⟨alg, halg_pt, max ((N₀ + 1) / 2) 2, fun n k hk h2kn gens hdim ↦ ?_⟩
  have hk_ge2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have h2k_ge : N₀ ≤ 2 * k := by
    have : (N₀ + 1) / 2 ≤ k := le_trans (le_max_left _ _) hk
    omega
  set m := n / (2 * k)
  have hm_pos : 0 < m := Nat.div_pos h2kn (by omega)
  have hmOf_eq : mOf ((n, k), gens) = m := by
    simp [mOf, show 0 < k by omega, h2kn, m]
  have h2km_le : m * (2 * k) ≤ n := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le n (2 * k)
  have h2km_gt : n < (m + 1) * (2 * k) := by
    have := Nat.lt_div_mul_add (a := n) (show 0 < 2 * k by omega)
    rw [Nat.succ_mul]; omega
  let L_of (i : Fin m) : ℕ := blkLen ((n, k), gens) i.val
  have hLi_bounds (i : Fin m) : 2 * k ≤ L_of i ∧ i.val * (2 * k) + L_of i ≤ n := by
    dsimp only [L_of, blkLen]
    rw [hmOf_eq]
    split_ifs with hlt
    · have h1 : (i.val + 1) * (2 * k) ≤ m * (2 * k) := Nat.mul_le_mul_right _ hlt.le
      rw [Nat.succ_mul] at h1
      omega
    · have h1 : i.val = m - 1 := by omega
      have h2 : (m - 1) * (2 * k) + 2 * k = m * (2 * k) := by
        cases hm_eq : m with
        | zero => omega
        | succ m' => simp [Nat.succ_mul]
      rw [h1]; omega
  have hproj_sub (i : Fin m) :
      let πi : (Fin n → G) →* (Fin (L_of i) → G) :=
        { toFun := fun f t ↦ f ⟨i.val * (2 * k) + t.val,
            lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (hLi_bounds i).2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      subgroupOfGens G (L_of i) (blkGens ((n, k), gens) i.val) =
        (subgroupOfGens G n gens).map πi := by
    intro πi
    rw [subgroupOfGens_eq, subgroupOfGens_eq, MonoidHom.map_closure]
    congr 1; ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, hv, rfl⟩
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hv
      refine ⟨vecOfList G n v, ⟨v, hv', rfl⟩, ?_⟩
      funext t
      have ht : t.val < blkLen ((n, k), gens) i.val := t.isLt
      simp only [πi, MonoidHom.coe_mk, OneHom.coe_mk, vecOfList_apply,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
        Option.map_some, Option.getD_some]
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨(List.range (L_of i)).map fun t ↦ v.getD (i.val * (2 * k) + t) 1,
        List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
      funext t
      simp only [πi, MonoidHom.coe_mk, OneHom.coe_mk, vecOfList_apply,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range t.isLt,
        Option.map_some, Option.getD_some]
  have hdim_blk (i : Fin m) :
      subgroupDim (subgroupOfGens G (L_of i) (blkGens ((n, k), gens) i.val)) ≤
        (L_of i : ℝ) / 2 := by
    let πi : (Fin n → G) →* (Fin (L_of i) → G) :=
      { toFun := fun f t ↦ f ⟨i.val * (2 * k) + t.val,
          lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (hLi_bounds i).2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hmap := hproj_sub i
    have hcard_le :
        Nat.card (subgroupOfGens G (L_of i) (blkGens ((n, k), gens) i.val)) ≤
          Nat.card (subgroupOfGens G n gens) := by
      rw [hmap]
      exact Nat.card_le_card_of_surjective (fun x : subgroupOfGens G n gens ↦
        (⟨πi x.1, ⟨x.1, x.2, rfl⟩⟩ : (subgroupOfGens G n gens).map πi))
        (fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)
    have hdim_le : subgroupDim (subgroupOfGens G (L_of i) (blkGens ((n, k), gens) i.val)) ≤
        subgroupDim (subgroupOfGens G n gens) := by
      have hG1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
      have hpos : (0 : ℝ) <
          Nat.card (subgroupOfGens G (L_of i) (blkGens ((n, k), gens) i.val)) := by
        exact_mod_cast Nat.card_pos
          (α := subgroupOfGens G (L_of i) (blkGens ((n, k), gens) i.val))
      rw [subgroupDim_eq, subgroupDim_eq]
      exact Real.logb_le_logb_of_le hG1 hpos (by exact_mod_cast hcard_le)
    have hk_le_L2 : (k : ℝ) ≤ (L_of i : ℝ) / 2 := by
      have h1 : (2 * k : ℝ) ≤ (L_of i : ℝ) := by exact_mod_cast (hLi_bounds i).1
      linarith
    exact hdim_le.trans (hdim.trans hk_le_L2)
  have hblk_res (i : Fin m) :
      (alg₁ (L_of i, blkGens ((n, k), gens) i.val)).length = L_of i ∧
      IsRFar (vecOfList G (L_of i) (alg₁ (L_of i, blkGens ((n, k), gens) i.val)))
        (subgroupOfGens G (L_of i) (blkGens ((n, k), gens) i.val) : Set (Fin (L_of i) → G))
        (4 * c * Real.logb 2 (L_of i)) :=
    halg₁_spec (L_of i) (h2k_ge.trans (hLi_bounds i).1) (blkGens ((n, k), gens) i.val) (hdim_blk i)
  obtain ⟨hlen_alg, hcoord_alg⟩ := flatMap_range_getD (1 : G)
    (fun i ↦ alg₁ (blkLen ((n, k), gens) i, blkGens ((n, k), gens) i))
    m k n hm_pos h2km_le fun i hi ↦ by
      have h1 := (hblk_res ⟨i, hi⟩).1
      simpa [L_of, blkLen, hmOf_eq] using h1
  refine ⟨by simpa [alg, hmOf_eq] using hlen_alg, ?_⟩
  rw [isRFar_iff]
  intro h hh
  -- Bijection `(Σ i : Fin m, Fin (L_of i)) ≃ Fin n`.
  let blockToFin (p : Σ i : Fin m, Fin (L_of i)) : Fin n :=
    ⟨p.1.val * (2 * k) + p.2.val,
      lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (hLi_bounds p.1).2⟩
  let ePart : (Σ i : Fin m, Fin (L_of i)) ≃ Fin n :=
    { toFun := blockToFin
      invFun := fun j ↦
        let bi := min (j.val / (2 * k)) (m - 1)
        have hbi : bi < m := lt_of_le_of_lt (min_le_right _ _) (by omega)
        ⟨⟨bi, hbi⟩, ⟨j.val - bi * (2 * k), by
          dsimp only [L_of, blkLen]
          rw [hmOf_eq]
          split_ifs with hlt
          · have hmin : bi = j.val / (2 * k) := by
              by_cases hle : j.val / (2 * k) ≤ m - 1
              · exact min_eq_left hle
              · have : bi = m - 1 := min_eq_right (by omega)
                omega
            rw [hmin]
            have h1 := Nat.div_add_mod j.val (2 * k)
            have h2 := Nat.mod_lt j.val (show 0 < 2 * k by omega)
            rw [Nat.mul_comm] at h1; omega
          · have hmin : bi = m - 1 := by omega
            have hge : (m - 1) * (2 * k) ≤ j.val := by
              by_contra hlt2
              have hdiv_lt : j.val / (2 * k) < m - 1 :=
                Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              have : bi = j.val / (2 * k) := min_eq_left hdiv_lt.le
              omega
            rw [hmin]
            have := j.isLt; omega⟩⟩
      left_inv := fun ⟨i, t⟩ ↦ by
        have howner : min ((i.val * (2 * k) + t.val) / (2 * k)) (m - 1) = i.val := by
          by_cases hlast : i.val + 1 < m
          · have ht : t.val < 2 * k := by
              have := t.isLt; dsimp only [L_of, blkLen] at this
              simpa only [hmOf_eq, hlast, ↓reduceIte] using this
            have hdiv : (i.val * (2 * k) + t.val) / (2 * k) = i.val := by
              rw [show i.val * (2 * k) + t.val = t.val + (2 * k) * i.val by ring,
                Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
            rw [hdiv, min_eq_left (by omega)]
          · have hi_last : i.val = m - 1 := by omega
            have hdiv_ge : m - 1 ≤ (i.val * (2 * k) + t.val) / (2 * k) :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [hi_last]; omega)
            rw [min_eq_right hdiv_ge, hi_last]
        exact Sigma.ext (Fin.ext howner) ((Fin.heq_ext_iff (congrArg L_of (Fin.ext howner))).mpr (by
          change (i.val * (2 * k) + t.val) -
            min ((i.val * (2 * k) + t.val) / (2 * k)) (m - 1) * (2 * k) = t.val
          rw [howner]; omega))
      right_inv := fun j ↦ by
        apply Fin.ext
        dsimp only [blockToFin]
        have hle : min (j.val / (2 * k)) (m - 1) * (2 * k) ≤ j.val := by
          calc min (j.val / (2 * k)) (m - 1) * (2 * k)
              ≤ (j.val / (2 * k)) * (2 * k) := Nat.mul_le_mul_right _ (min_le_left _ _)
            _ ≤ j.val := by rw [Nat.mul_comm]; exact Nat.mul_div_le j.val (2 * k)
        omega }
  let x := vecOfList G n (alg ((n, k), gens))
  have hdist_sum : (hammingDist x h : ℝ) =
      ∑ i : Fin m, (hammingDist
        (vecOfList G (L_of i) (alg₁ (L_of i, blkGens ((n, k), gens) i.val)))
        (fun t : Fin (L_of i) ↦ h (blockToFin ⟨i, t⟩)) : ℝ) := by
    have hnat : hammingDist x h =
        ∑ i : Fin m, hammingDist
          (vecOfList G (L_of i) (alg₁ (L_of i, blkGens ((n, k), gens) i.val)))
          (fun t : Fin (L_of i) ↦ h (blockToFin ⟨i, t⟩)) := by
      simp only [hammingDist, Finset.card_filter]
      rw [← Fintype.sum_equiv ePart (fun p ↦ if x (ePart p) ≠ h (ePart p) then 1 else 0)
        (fun j ↦ if x j ≠ h j then 1 else 0) (fun _ ↦ rfl), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have hx_eq : x (ePart ⟨i, t⟩) =
          vecOfList G (L_of i) (alg₁ (L_of i, blkGens ((n, k), gens) i.val)) t := by
        dsimp only [x, ePart, Equiv.coe_fn_mk, blockToFin]
        rw [vecOfList_apply, vecOfList_apply]
        have ht' : t.val < if i.val + 1 < m then 2 * k else n - i.val * (2 * k) := by
          simpa [L_of, blkLen, hmOf_eq] using t.isLt
        simpa [alg, hmOf_eq] using hcoord_alg i t.val ht'
      rw [hx_eq]; rfl
    rw [hnat]; push_cast; rfl
  have hblk_gt (i : Fin m) :
      4 * c * Real.logb 2 (k : ℝ) <
        (hammingDist (vecOfList G (L_of i) (alg₁ (L_of i, blkGens ((n, k), gens) i.val)))
          (fun t : Fin (L_of i) ↦ h (blockToFin ⟨i, t⟩)) : ℝ) := by
    have hproj_mem : (fun t : Fin (L_of i) ↦ h (blockToFin ⟨i, t⟩)) ∈
        subgroupOfGens G (L_of i) (blkGens ((n, k), gens) i.val) := by
      rw [hproj_sub i]
      exact ⟨h, hh, rfl⟩
    have hgt_L := isRFar_iff.mp (hblk_res i).2 _ hproj_mem
    have hlog_le : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (L_of i : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk_le : (k : ℝ) ≤ (L_of i : ℝ) := by
        have := (hLi_bounds i).1; exact_mod_cast (by omega : k ≤ L_of i)
      exact Real.logb_le_logb_of_le one_lt_two hk_pos hk_le
    have hmul_le : 4 * c * Real.logb 2 (k : ℝ) ≤ 4 * c * Real.logb 2 (L_of i : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    exact lt_of_le_of_lt hmul_le hgt_L
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hsum_gt : (m : ℝ) * (4 * c * Real.logb 2 (k : ℝ)) < (hammingDist x h : ℝ) := by
    rw [hdist_sum]
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
      Finset.univ_nonempty fun i _ ↦ hblk_gt i
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have hm_gt_ratio : (n : ℝ) / (4 * (k : ℝ)) < (m : ℝ) := by
    have hnat : n < 4 * k * m := by
      have h1 : n < m * (2 * k) + 2 * k := by rw [Nat.succ_mul] at h2km_gt; exact h2km_gt
      have h2 : 2 * k ≤ m * (2 * k) := Nat.le_mul_of_pos_left _ hm_pos
      nlinarith
    have hreal : (n : ℝ) < (4 * (k : ℝ)) * (m : ℝ) := by
      have : (n : ℝ) < ((4 * k * m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this; linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hlog_pos : 0 < Real.logb 2 (k : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < k))
  have hfinal : c * (n : ℝ) * Real.logb 2 (k : ℝ) / (k : ℝ) <
      (m : ℝ) * (4 * c * Real.logb 2 (k : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hm_gt_ratio
      (show 0 < 4 * c * Real.logb 2 (k : ℝ) by positivity)
    have hne : (k : ℝ) ≠ 0 := by positivity
    have heq : (n : ℝ) / (4 * (k : ℝ)) * (4 * c * Real.logb 2 (k : ℝ)) =
        c * (n : ℝ) * Real.logb 2 (k : ℝ) / (k : ℝ) := by field_simp [hne]
    linarith
  exact hfinal.trans hsum_gt

end ArbitraryKGeneralRPP

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- Non-degenerate intended-domain witness for the Abelian RPP theorems (`thm_rpp_abelian`,
`thm_arb_k_abelian`): over `G = Multiplicative (ZMod 2)` (`|G| = 2`), for every `n ≥ 2` the
non-trivial subgroup `H = subgroupOfGens G n [[ofAdd 1]]` satisfies `H ≠ ⊥` and
`subgroupDim H ≤ n / 2`. -/
theorem witness_abelian_rpp_intended (n : ℕ) (hn : 2 ≤ n) :
    let G := Multiplicative (ZMod 2)
    let gens : List (List G) := [[Multiplicative.ofAdd (1 : ZMod 2)]]
    let H := subgroupOfGens G n gens
    2 ≤ Fintype.card G ∧ H ≠ ⊥ ∧ subgroupDim H ≤ (n : ℝ) / 2 := by
  let G := Multiplicative (ZMod 2)
  let gens : List (List G) := [[Multiplicative.ofAdd (1 : ZMod 2)]]
  let H := subgroupOfGens G n gens
  have hcardG : Fintype.card G = 2 := by
    change Fintype.card (Multiplicative (ZMod 2)) = 2
    rw [Fintype.card_multiplicative, ZMod.card]
  have hne : H ≠ ⊥ := by
    intro hbot
    have hmem : vecOfList G n [Multiplicative.ofAdd (1 : ZMod 2)] ∈ H :=
      mem_subgroupOfGens_of_mem List.mem_cons_self
    rw [hbot, Subgroup.mem_bot] at hmem
    have h0 := congrFun hmem ⟨0, by omega⟩
    simp only [vecOfList_apply, List.getD_cons_zero, Pi.one_apply] at h0
    have h1 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h0
    exact one_ne_zero h1
  have hle_coord : H ≤ coordSubgroup G ({⟨0, by omega⟩} : Finset (Fin n)) := by
    rw [show H = subgroupOfGens G n gens from rfl, subgroupOfGens_eq, Subgroup.closure_le]
    rintro x ⟨v, hv, rfl⟩
    rw [List.mem_singleton] at hv; subst hv
    rw [SetLike.mem_coe, mem_coordSubgroup_iff]
    intro i hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Finset.mem_singleton.mpr (Fin.ext h))
    cases hval : i.val with
    | zero => exact absurd hval hi0
    | succ k => simp [vecOfList_apply, hval]
  have hdim_le : subgroupDim H ≤ 1 := by
    have hG1 : (1 : ℝ) < Fintype.card G := by rw [hcardG]; norm_num
    have hpos : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos (α := H)
    have hcard_le : Nat.card H ≤ Nat.card (coordSubgroup G ({⟨0, by omega⟩} : Finset (Fin n))) :=
      Subgroup.card_le_of_le hle_coord
    have hcard_leR : (Nat.card H : ℝ) ≤
        (Nat.card (coordSubgroup G ({⟨0, by omega⟩} : Finset (Fin n))) : ℝ) := by
      exact_mod_cast hcard_le
    have hlog := Real.logb_le_logb_of_le hG1 hpos hcard_leR
    rw [← subgroupDim_eq, ← subgroupDim_eq, subgroupDim_coordSubgroup (by omega)] at hlog
    simpa using hlog
  have h1_le : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact ⟨by change 2 ≤ Fintype.card G; omega, hne, hdim_le.trans h1_le⟩

/-- Non-degenerate intended-domain witness for the general (non-Abelian) RPP theorems
(`thm_rpp_non_abelian`, `thm_arb_k`): over the non-Abelian symmetric group `G = Equiv.Perm (Fin 3)`
(`|G| = 6`), there exist non-commuting elements `a, b ∈ G`, and for every `n ≥ 2` the non-trivial
subgroup `H = subgroupOfGens G n [[swap 0 1]]` satisfies `H ≠ ⊥` and `subgroupDim H ≤ n / 2`. -/
theorem witness_nonabelian_rpp_intended (n : ℕ) (hn : 2 ≤ n) :
    let G := Equiv.Perm (Fin 3)
    let gens : List (List G) := [[Equiv.swap (0 : Fin 3) 1]]
    let H := subgroupOfGens G n gens
    2 ≤ Fintype.card G ∧ (∃ a b : G, a * b ≠ b * a) ∧ H ≠ ⊥ ∧ subgroupDim H ≤ (n : ℝ) / 2 := by
  let G := Equiv.Perm (Fin 3)
  let gens : List (List G) := [[Equiv.swap (0 : Fin 3) 1]]
  let H := subgroupOfGens G n gens
  have hcardG : Fintype.card G = 6 := by
    change Fintype.card (Equiv.Perm (Fin 3)) = 6
    simp [Fintype.card_perm, Nat.factorial]
  have hnonab : ∃ a b : G, a * b ≠ b * a := by
    refine ⟨Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2, ?_⟩
    intro h
    have h0 := Equiv.Perm.congr_fun h (0 : Fin 3)
    revert h0; decide
  have hne : H ≠ ⊥ := by
    intro hbot
    have hmem : vecOfList G n [Equiv.swap (0 : Fin 3) 1] ∈ H :=
      mem_subgroupOfGens_of_mem List.mem_cons_self
    rw [hbot, Subgroup.mem_bot] at hmem
    have h0 := congrFun hmem ⟨0, by omega⟩
    have hsw : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by
      intro h1
      have := Equiv.Perm.congr_fun h1 (0 : Fin 3)
      revert this; decide
    simp [vecOfList_apply, hsw] at h0
  have hle_coord : H ≤ coordSubgroup G ({⟨0, by omega⟩} : Finset (Fin n)) := by
    rw [show H = subgroupOfGens G n gens from rfl, subgroupOfGens_eq, Subgroup.closure_le]
    rintro x ⟨v, hv, rfl⟩
    rw [List.mem_singleton] at hv; subst hv
    rw [SetLike.mem_coe, mem_coordSubgroup_iff]
    intro i hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Finset.mem_singleton.mpr (Fin.ext h))
    cases hval : i.val with
    | zero => exact absurd hval hi0
    | succ k => simp [vecOfList_apply, hval]
  have hdim_le : subgroupDim H ≤ 1 := by
    have hG1 : (1 : ℝ) < Fintype.card G := by rw [hcardG]; norm_num
    have hpos : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos (α := H)
    have hcard_le : Nat.card H ≤ Nat.card (coordSubgroup G ({⟨0, by omega⟩} : Finset (Fin n))) :=
      Subgroup.card_le_of_le hle_coord
    have hcard_leR : (Nat.card H : ℝ) ≤
        (Nat.card (coordSubgroup G ({⟨0, by omega⟩} : Finset (Fin n))) : ℝ) := by
      exact_mod_cast hcard_le
    have hlog := Real.logb_le_logb_of_le hG1 hpos hcard_leR
    rw [← subgroupDim_eq, ← subgroupDim_eq, subgroupDim_coordSubgroup (by omega)] at hlog
    simpa using hlog
  have h1_le : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact ⟨by change 2 ≤ Fintype.card G; omega, hnonab, hne, hdim_le.trans h1_le⟩

end IntendedDomainWitnesses

end Papers.arxiv_0909_5313
