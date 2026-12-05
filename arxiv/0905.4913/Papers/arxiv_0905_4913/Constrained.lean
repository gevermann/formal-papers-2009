module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter L. Erdős, István Miklós, Zoltán
   Toroczkai, "A simple Havel-Hakimi type algorithm to realize graphical degree sequences of
   directed graphs", arXiv:0905.4913 (v2), https://arxiv.org/abs/0905.4913v2. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0905_4913.BiGraphical

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Greedy Directed Havel--Hakimi Realizations, Figure 1 Witness, and Constrained Degree Sequences

This module formalizes the recursive greedy directed Havel--Hakimi (DHH) realization procedure,
the non-exhaustiveness counterexample showing that not all realizations of a bi-graphical sequence
are obtainable by DHH, and the $F$-restricted out-neighborhood characterization (Theorem 9) of
Section 5 of Péter L. Erdős, István Miklós, and Zoltán Toroczkai,
*A simple Havel--Hakimi type algorithm to realize graphical degree sequences of directed graphs*
(`arXiv:0905.4913v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0905_4913.IsDHHObtainable`,
  `Papers.arxiv_0905_4913.IsDHHObtainable.isRealization`,
  `Papers.arxiv_0905_4913.IsDHHObtainable.mapEquiv`,
  `Papers.arxiv_0905_4913.isBiGraphical_iff_exists_isDHHObtainable`,
  `Papers.arxiv_0905_4913.isDHHObtainable_removeZero_iff`
- `Papers.arxiv_0905_4913.nonDHHDOut`, `Papers.arxiv_0905_4913.nonDHHDIn`,
  `Papers.arxiv_0905_4913.nonDHHDigraph`,
  `Papers.arxiv_0905_4913.isRealization_nonDHHDigraph`,
  `Papers.arxiv_0905_4913.exists_common_pred_of_isDHHObtainable_nonDHH`,
  `Papers.arxiv_0905_4913.not_isDHHObtainable_nonDHHDigraph`,
  `Papers.arxiv_0905_4913.exists_realization_not_isDHHObtainable_fin8`
- `Papers.arxiv_0905_4913.IsFRestrictedRealization`,
  `Papers.arxiv_0905_4913.IsFRestrictedBiGraphical`,
  `Papers.arxiv_0905_4913.IsFRestrictedBiGraphical.card_add_one_add_dOut_last_le`,
  `Papers.arxiv_0905_4913.IsFNormalOrder`,
  `Papers.arxiv_0905_4913.exists_perm_fixing_last_isFNormalOrder`,
  `Papers.arxiv_0905_4913.fRestricted_inDegree_bound_counterexample_fin3`,
  `Papers.arxiv_0905_4913.IsFRestrictedPON`, `Papers.arxiv_0905_4913.firstVertices`,
  `Papers.arxiv_0905_4913.isBiGraphicalZ_reduced_firstVertices_of_isFRestrictedPON`,
  `Papers.arxiv_0905_4913.isFRestrictedBiGraphical_iff_firstVertices`,
  `Papers.arxiv_0905_4913.isFRestrictedBiGraphical_iff_firstVertices_of_le`,
  `Papers.arxiv_0905_4913.isFRestrictedBiGraphical_iff_firstVertices_nonzeroActiveVerts`,
  `Papers.arxiv_0905_4913.fRestricted_firstVertices_spillover_counterexample_fin4`,
  `Papers.arxiv_0905_4913.fRestricted_intended_domain_witness_fin5`

## Source correspondence

- `EMT-directedHH09v2.tex` (`arXiv:0905.4913v2`):
  - Section 3, lines 134--137: `IsDHHObtainable`, `IsDHHObtainable.isRealization`,
    `isBiGraphical_iff_exists_isDHHObtainable`, `isDHHObtainable_removeZero_iff`.
  - Section 5, Figure 1 (`\label{fig:nonghhD}`, lines 264--273):
    `nonDHHDOut`, `nonDHHDIn`, `nonDHHDigraph`, `isRealization_nonDHHDigraph`,
    `exists_common_pred_of_isDHHObtainable_nonDHH`, `not_isDHHObtainable_nonDHHDigraph`,
    `exists_realization_not_isDHHObtainable_fin8`.
  - Section 5, Definition 8 (`\label{reduced}`, lines 280--292): `IsFRestrictedRealization`,
    `IsFRestrictedBiGraphical`, `IsFRestrictedBiGraphical.card_add_one_add_dOut_last_le`,
    `IsFNormalOrder`, `exists_perm_fixing_last_isFNormalOrder`, `IsFRestrictedPON`, `firstVertices`.
  - Section 5, Theorem 9 (`\label{tm:kim}`, lines 293--303):
    `isBiGraphicalZ_reduced_firstVertices_of_isFRestrictedPON`,
    `isFRestrictedBiGraphical_iff_firstVertices`,
    `isFRestrictedBiGraphical_iff_firstVertices_of_le`,
    `isFRestrictedBiGraphical_iff_firstVertices_nonzeroActiveVerts`,
    `fRestricted_firstVertices_spillover_counterexample_fin4`.

## Formalization notes

- In Section 5 (`arXiv:0905.4913v2`, line 281), the necessary condition for the existence of an
  $F$-restricted realization of $(d^+, d^-)$ (forbidding out-neighbors of $v_n$ inside $F$) is
  stated as $|F| + 1 + d_n^- \le n$ (using the in-degree $d_n^-$ of $v_n$ rather than its
  out-degree $d_n^+$). On $n = 3$ (`Fin 3`, 0-based `n = 2`) with $F = \{1\}$,
  $d^+ = (1, 1, 1)$, and $d^- = (1, 0, 2)$, the digraph with arcs $0 \to 2$, $1 \to 2$, $2 \to 0$
  is an $F$-restricted realization in $F$-normal order with all vertex total degrees strictly
  positive, yet $|F| + 1 + d_2^- = 4 > 3$ (`fRestricted_inDegree_bound_counterexample_fin3`). The
  sharp necessary bound governs the out-degree $d_n^+$: $|F| + 1 + d_n^+ \le n$
  (`IsFRestrictedBiGraphical.card_add_one_add_dOut_last_le`).
- In Section 5 (`arXiv:0905.4913v2`, lines 300--303), the greedy equivalence following Theorem 9
  states that to decide whether an $F$-restricted bi-degree sequence $(d^+, d^-)$ in $F$-normal
  order admits a realization, it suffices to check only whether the $F[d_n^+]$-reduced sequence
  $(d^+|_{F[d_n^+]}, d^-|_{F[d_n^+]})$ is bi-graphical. Without the cardinality bound
  $|F| + 1 + d_n^+ \le n$ (`#F + 1 + dOut (Fin.last n) ≤ n + 1`), the prefix $F[d_n^+]$ of the
  first $d_n^+$ vertices in $F$-normal order spills into the forbidden block $F$, so
  $(d^+|_{F[d_n^+]}, d^-|_{F[d_n^+]})$ can be bi-graphical even when no $F$-restricted
  realization exists (for instance on $n = 4$ (`Fin 4`) with $F = \{1, 2\}$,
  $d^+ = (1, 1, 1, 2)$, and $d^- = (2, 1, 0, 2)$, formalized in
  `fRestricted_firstVertices_spillover_counterexample_fin4`). Under $|F| + 1 + d_n^+ \le n$, the
  equivalence holds (`isFRestrictedBiGraphical_iff_firstVertices_of_le`), and unconditionally
  after conjoining $|F| + 1 + d_n^+ \le n$ (`isFRestrictedBiGraphical_iff_firstVertices` and
  `isFRestrictedBiGraphical_iff_firstVertices_nonzeroActiveVerts`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_0905_4913

/-! ### 1. Greedy Directed Havel--Hakimi Procedure and Soundness/Completeness -/

section GreedyDHH

/-- Inductive characterization of digraphs `D` obtainable by the greedy directed Havel--Hakimi
(DHH) procedure on `(dOut, dIn)`: at each step, pick any vertex `e (Fin.last n)` of positive
out-degree `dOut (e (Fin.last n)) ≤ n`, arrange the remaining vertices in normal order, connect
`e (Fin.last n)` to the first `dOut (e (Fin.last n))` vertices (requiring each to have positive
in-degree), and recurse on the reduced degrees until all degrees reach zero. -/
inductive IsDHHObtainable {V : Type*} [Fintype V] : (V → ℕ) → (V → ℕ) → Digraph V → Prop
  | zero {dOut dIn : V → ℕ} (hout : ∀ v, dOut v = 0) (hin : ∀ v, dIn v = 0) :
      IsDHHObtainable dOut dIn ⊥
  | step {dOut dIn : V → ℕ} {n : ℕ} (e : Fin (n + 1) ≃ V) (D₀ : Digraph V)
      (hpos : 0 < dOut (e (Fin.last n)))
      (hle : dOut (e (Fin.last n)) ≤ n)
      (hnorm : IsNormalOrder (dOut ∘ e) (dIn ∘ e))
      (hin_pos : ∀ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) → 1 ≤ dIn (e k))
      (hD₀ : IsDHHObtainable
        (fun v ↦ if e.symm v = Fin.last n then 0 else dOut v)
        (fun v ↦ if (e.symm v).1 < dOut (e (Fin.last n)) then dIn v - 1 else dIn v)
        D₀) :
      IsDHHObtainable dOut dIn
        (addOutStar D₀ (e (Fin.last n))
          {w : V | ∃ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) ∧ e k = w})

/-- Alternative step constructor for `IsDHHObtainable` phrased directly with vertex-level
`if v = e (Fin.last n)` and `∃ k, ...` reductions. -/
theorem IsDHHObtainable.step' {V : Type*} [Fintype V] [DecidableEq V]
    {dOut dIn : V → ℕ} {n : ℕ} (e : Fin (n + 1) ≃ V) (D₀ : Digraph V)
    (hpos : 0 < dOut (e (Fin.last n)))
    (hle : dOut (e (Fin.last n)) ≤ n)
    (hnorm : IsNormalOrder (dOut ∘ e) (dIn ∘ e))
    (hin_pos : ∀ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) → 1 ≤ dIn (e k))
    (hD₀ : IsDHHObtainable
      (fun v ↦ if v = e (Fin.last n) then 0 else dOut v)
      (fun v ↦ if ∃ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) ∧ e k = v
        then dIn v - 1 else dIn v)
      D₀) :
    IsDHHObtainable dOut dIn
      (addOutStar D₀ (e (Fin.last n))
        {w : V | ∃ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) ∧ e k = w}) := by
  classical
  have hout_eq :
      (fun v ↦ if v = e (Fin.last n) then 0 else dOut v) =
        (fun v ↦ if e.symm v = Fin.last n then 0 else dOut v) := by
    ext v; simp [Equiv.symm_apply_eq]
  have hin_eq :
      (fun v ↦ if ∃ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) ∧ e k = v
        then dIn v - 1 else dIn v) =
        (fun v ↦ if (e.symm v).1 < dOut (e (Fin.last n)) then dIn v - 1 else dIn v) := by
    ext v
    have hiff : (∃ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) ∧ e k = v) ↔
        (e.symm v).1 < dOut (e (Fin.last n)) :=
      ⟨fun ⟨k, hk, hkv⟩ ↦ by subst hkv; simpa using hk, fun hv ↦ ⟨e.symm v, hv, by simp⟩⟩
    simp only [hiff]
  rw [hout_eq, hin_eq] at hD₀
  exact .step e D₀ hpos hle hnorm hin_pos hD₀

/-- Transporting `IsDHHObtainable` along a vertex equivalence `e₀ : V ≃ W`. -/
theorem IsDHHObtainable.mapEquiv {V W : Type*} [Fintype V] [Fintype W]
    {dOut dIn : V → ℕ} {D : Digraph V} (h : IsDHHObtainable dOut dIn D) (e₀ : V ≃ W) :
    IsDHHObtainable (dOut ∘ e₀.symm) (dIn ∘ e₀.symm) (D.mapEquiv e₀) := by
  induction h with
  | zero hout hin =>
    have hbot : (⊥ : Digraph V).mapEquiv e₀ = ⊥ := by ext x y; simp
    rw [hbot]
    exact .zero (fun w ↦ hout (e₀.symm w)) (fun w ↦ hin (e₀.symm w))
  | @step dOut dIn n e D₀ hpos hle hnorm hin_pos _ ih =>
    let e' : Fin (n + 1) ≃ W := e.trans e₀
    have he' : ∀ k, e' k = e₀ (e k) := fun _ ↦ rfl
    have hsymm : ∀ w, e'.symm w = e.symm (e₀.symm w) := fun _ ↦ rfl
    have hout_eq :
        (fun w ↦ if e'.symm w = Fin.last n then 0 else (dOut ∘ e₀.symm) w) =
          ((fun v ↦ if e.symm v = Fin.last n then 0 else dOut v) ∘ e₀.symm) := by
      ext w; simp [hsymm]
    have hin_eq :
        (fun w ↦ if (e'.symm w).1 < (dOut ∘ e₀.symm) (e' (Fin.last n))
          then (dIn ∘ e₀.symm) w - 1 else (dIn ∘ e₀.symm) w) =
          ((fun v ↦ if (e.symm v).1 < dOut (e (Fin.last n)) then dIn v - 1 else dIn v) ∘
            e₀.symm) := by
      ext w; simp [hsymm, he']
    have hadj_eq :
        (addOutStar D₀ (e (Fin.last n))
            {w : V | ∃ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) ∧ e k = w}).mapEquiv e₀ =
          addOutStar (D₀.mapEquiv e₀) (e' (Fin.last n))
            {w : W | ∃ k : Fin (n + 1), k.1 < (dOut ∘ e₀.symm) (e' (Fin.last n)) ∧
              e' k = w} := by
      ext x y
      simp only [Digraph.mapEquiv_adj, addOutStar_adj, Set.mem_ofPred_eq, he',
        Function.comp_apply, Equiv.symm_apply_apply]
      constructor
      · rintro (h | ⟨hx, k, hk, hky⟩)
        · exact .inl h
        · refine .inr ⟨?_, k, hk, ?_⟩
          · rw [← hx, Equiv.apply_symm_apply]
          · rw [hky, Equiv.apply_symm_apply]
      · rintro (h | ⟨hx, k, hk, hky⟩)
        · exact .inl h
        · refine .inr ⟨?_, k, hk, ?_⟩
          · rw [hx, Equiv.symm_apply_apply]
          · rw [← hky, Equiv.symm_apply_apply]
    rw [hadj_eq]
    refine .step e' (D₀.mapEquiv e₀) (by simpa [he'] using hpos) (by simpa [he'] using hle)
      (by simpa [Function.comp_def, he'] using hnorm)
      (fun k hk ↦ by
        simp only [Function.comp_apply, he', Equiv.symm_apply_apply] at hk
        simpa [he'] using hin_pos k hk)
      ?_
    rw [hout_eq, hin_eq]
    exact ih

/-- **Soundness of the greedy DHH procedure**: every digraph obtainable by `IsDHHObtainable`
from `(dOut, dIn)` is a loopless realization of `(dOut, dIn)`. -/
theorem IsDHHObtainable.isRealization {V : Type*} [Fintype V]
    {dOut dIn : V → ℕ} {D : Digraph V} (h : IsDHHObtainable dOut dIn D) :
    IsRealization D dOut dIn := by
  classical
  induction h with
  | zero hout hin =>
    exact ⟨Digraph.isLoopless_bot, fun v ↦ (Digraph.outDegree_bot v).trans (hout v).symm,
      fun v ↦ (Digraph.inDegree_bot v).trans (hin v).symm⟩
  | @step dOut dIn n e D₀ _ hle _ hin_pos _ ih =>
    let v₀ : V := e (Fin.last n)
    have hv₀_le : dOut v₀ ≤ n := hle
    let S : Set V := {w : V | ∃ k : Fin (n + 1), k.1 < dOut v₀ ∧ e k = w}
    let SF : Finset V := Finset.univ.filter fun w ↦ ∃ k : Fin (n + 1), k.1 < dOut v₀ ∧ e k = w
    have hno_v₀ : ∀ w, ¬ D₀.Adj v₀ w := by
      rw [← Digraph.outDegree_eq_zero_iff, ih.outDegree_eq v₀]
      simp [v₀]
    have hv₀_not_S : v₀ ∉ S := by
      rintro ⟨k, hk, hke⟩
      have heq : k = Fin.last n := e.injective hke
      subst heq; simp at hk; omega
    have hloop : (addOutStar D₀ v₀ S).IsLoopless := fun v hv ↦ by
      rw [addOutStar_adj] at hv
      rcases hv with hvv | ⟨rfl, hvS⟩
      · exact ih.isLoopless v hvv
      · exact hv₀_not_S hvS
    have hSF_card : #SF = dOut v₀ := by
      let emb : Fin (dOut v₀) ↪ V :=
        ⟨fun j ↦ e ⟨j.1, by omega⟩, fun a b hab ↦ by
          have := e.injective hab; injection this with hv; exact Fin.ext hv⟩
      have heq : SF = Finset.univ.map emb := by
        ext w
        simp only [SF, mem_filter, mem_univ, true_and, mem_map, emb]
        exact ⟨fun ⟨k, hk, hke⟩ ↦ ⟨⟨k.1, hk⟩, hke⟩,
          fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by omega⟩, j.2, hj⟩⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    refine ⟨hloop, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [Digraph.outDegree_eq_card_filter]
      by_cases hv : v = v₀
      · subst hv
        have hfilt : (Finset.univ.filter fun w ↦ (addOutStar D₀ v₀ S).Adj v₀ w) = SF := by
          ext w; simp [SF, S, hno_v₀ w]
        rw [hfilt, hSF_card]
      · have hfilt : (Finset.univ.filter fun w ↦ (addOutStar D₀ v₀ S).Adj v w) =
            Finset.univ.filter fun w ↦ D₀.Adj v w := by
          ext w; simp [hv]
        rw [hfilt, ← Digraph.outDegree_eq_card_filter, ih.outDegree_eq v]
        have hne : e.symm v ≠ Fin.last n := fun heq ↦ hv (by simpa [v₀] using congrArg e heq)
        simp [hne]
    · rw [Digraph.inDegree_eq_card_filter]
      by_cases hv : (e.symm v).1 < dOut (e (Fin.last n))
      · have hvS : v ∈ S := ⟨e.symm v, hv, by simp⟩
        have hfilt : (Finset.univ.filter fun u ↦ (addOutStar D₀ v₀ S).Adj u v) =
            insert v₀ (Finset.univ.filter fun u ↦ D₀.Adj u v) := by
          ext u; simp [hvS, or_comm]
        rw [hfilt, Finset.card_insert_of_notMem (by simp [hno_v₀ v]),
          ← D₀.inDegree_eq_card_filter v, ih.inDegree_eq v]
        have hd_pos : 1 ≤ dIn v := by simpa using hin_pos (e.symm v) hv
        simp only [hv, ↓reduceIte]; omega
      · have hvS : v ∉ S := by
          rintro ⟨k, hk, rfl⟩; exact hv (by simpa [v₀] using hk)
        have hfilt : (Finset.univ.filter fun u ↦ (addOutStar D₀ v₀ S).Adj u v) =
            Finset.univ.filter fun u ↦ D₀.Adj u v := by
          ext u; simp [hvS]
        rw [hfilt, ← D₀.inDegree_eq_card_filter v, ih.inDegree_eq v]
        simp [hv]

/-- **Completeness of the greedy DHH procedure**: a bi-degree sequence `(dOut, dIn)` on a finite
vertex type `V` is bi-graphical if and only if some digraph realizing it is obtainable by
`IsDHHObtainable`. -/
theorem isBiGraphical_iff_exists_isDHHObtainable {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    IsBiGraphical dOut dIn ↔ ∃ D : Digraph V, IsDHHObtainable dOut dIn D := by
  refine ⟨fun h ↦ ?_, fun ⟨D, hD⟩ ↦ ⟨D, hD.isRealization⟩⟩
  suffices ∀ m : ℕ, ∀ (dOut dIn : V → ℕ), ∑ v, dOut v = m → IsBiGraphical dOut dIn →
      ∃ D : Digraph V, IsDHHObtainable dOut dIn D from
    this (∑ v, dOut v) dOut dIn rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro dOut dIn hm hBG
    by_cases hm0 : m = 0
    · have hout : ∀ v, dOut v = 0 := fun v ↦
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)).trans
          (by omega))
      obtain ⟨D, hD⟩ := hBG
      have hsum_in : ∑ v, dIn v = 0 := by rw [← hD.sum_out_eq_sum_in, hm, hm0]
      have hin : ∀ v, dIn v = 0 := fun v ↦
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)).trans
          hsum_in.le)
      exact ⟨⊥, .zero hout hin⟩
    · have hm_pos : 0 < ∑ v, dOut v := by omega
      obtain ⟨v₀, hv₀_pos⟩ : ∃ v₀ : V, 0 < dOut v₀ := by
        by_contra hzero
        push Not at hzero
        have : ∑ v, dOut v = 0 := Finset.sum_eq_zero fun v _ ↦ Nat.le_zero.mp (hzero v)
        omega
      obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card V = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨v₀⟩).ne'
      let e₁ : Fin (n + 1) ≃ V := (Fintype.equivFinOfCardEq hn).symm
      let e₀ : Fin (n + 1) ≃ V :=
        (Equiv.swap (Fin.last n) (e₁.symm v₀)).trans e₁
      have he₀_last : e₀ (Fin.last n) = v₀ := by simp [e₀]
      obtain ⟨σ, hσ_last, hnorm⟩ :=
        exists_perm_fixing_last_isNormalOrder (dOut ∘ e₀) (dIn ∘ e₀)
      let e : Fin (n + 1) ≃ V := σ.trans e₀
      have he_last : e (Fin.last n) = v₀ := by simp [e, hσ_last, he₀_last]
      have hnorm_e : IsNormalOrder (dOut ∘ e) (dIn ∘ e) := by
        simpa [e, Function.comp_assoc] using hnorm
      have hBG_e : IsBiGraphical (dOut ∘ e) (dIn ∘ e) :=
        (isBiGraphical_comp_equiv dOut dIn e).mpr hBG
      obtain ⟨hle, hGraph⟩ := (isBiGraphical_iff_le_and_newHH (dOut ∘ e) (dIn ∘ e) hnorm_e).mp hBG_e
      rw [isBiGraphicalZ_nonzeroActiveVerts_iff] at hGraph
      have hin_pos : ∀ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) → 1 ≤ dIn (e k) := by
        intro k hk
        have hnn := (hGraph.nonneg k).2
        simp only [newHHIn_apply, Function.comp_apply, hk, ↓reduceIte] at hnn
        omega
      let dOut' : V → ℕ := fun v ↦ if e.symm v = Fin.last n then 0 else dOut v
      let dIn' : V → ℕ := fun v ↦
        if (e.symm v).1 < dOut (e (Fin.last n)) then dIn v - 1 else dIn v
      have hBG'_e : IsBiGraphical (dOut' ∘ e) (dIn' ∘ e) := by
        rw [← isBiGraphicalZ_natCast_iff]
        have hout_eq : (fun k ↦ ((dOut' ∘ e) k : ℤ)) = newHHOut (dOut ∘ e) := by
          ext k; simp only [dOut', Function.comp_apply, Equiv.symm_apply_apply, newHHOut_apply]
          split_ifs <;> rfl
        have hin_eq : (fun k ↦ ((dIn' ∘ e) k : ℤ)) = newHHIn (dOut ∘ e) (dIn ∘ e) := by
          ext k; simp only [dIn', Function.comp_apply, Equiv.symm_apply_apply, newHHIn_apply]
          split_ifs with hk
          · have := hin_pos k hk; omega
          · rfl
        rwa [hout_eq, hin_eq]
      have hBG' : IsBiGraphical dOut' dIn' := (isBiGraphical_comp_equiv dOut' dIn' e).mp hBG'_e
      have hsum' : ∑ v, dOut' v + dOut v₀ = ∑ v, dOut v := by
        rw [← e.sum_comp dOut', ← e.sum_comp dOut]
        have hsum_step : ∑ k : Fin (n + 1), dOut' (e k) + dOut (e (Fin.last n)) =
            ∑ k : Fin (n + 1), dOut (e k) := by
          have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1)))
            (fun k ↦ dOut' (e k)) (mem_univ (Fin.last n))
          have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1)))
            (fun k ↦ dOut (e k)) (mem_univ (Fin.last n))
          have hcong : ∑ k ∈ Finset.univ.erase (Fin.last n), dOut' (e k) =
              ∑ k ∈ Finset.univ.erase (Fin.last n), dOut (e k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp [dOut', (mem_erase.mp hk).1]
          have hlast0 : dOut' (e (Fin.last n)) = 0 := by simp [dOut']
          omega
        simpa [he_last] using hsum_step
      have hlt' : ∑ v, dOut' v < m := by omega
      obtain ⟨D₀, hD₀⟩ := ih (∑ v, dOut' v) hlt' dOut' dIn' rfl hBG'
      exact ⟨addOutStar D₀ (e (Fin.last n))
        {w : V | ∃ k : Fin (n + 1), k.1 < dOut (e (Fin.last n)) ∧ e k = w},
        .step e D₀ (he_last ▸ hv₀_pos) hle hnorm_e hin_pos hD₀⟩

/-- Existence of a greedy DHH realization is invariant under removing isolated `(0, 0)`
vertices. -/
theorem isDHHObtainable_removeZero_iff {V : Type*} [Fintype V] (dOut dIn : V → ℕ)
    [Fintype {v : V // ¬ (dOut v = 0 ∧ dIn v = 0)}] :
    (∃ D₀ : Digraph {v : V // ¬ (dOut v = 0 ∧ dIn v = 0)},
        IsDHHObtainable (fun x ↦ dOut x.1) (fun x ↦ dIn x.1) D₀) ↔
      ∃ D : Digraph V, IsDHHObtainable dOut dIn D := by
  rw [← isBiGraphical_iff_exists_isDHHObtainable, ← isBiGraphical_iff_exists_isDHHObtainable,
    ← isBiGraphicalZ_natCast_iff, ← isBiGraphicalZ_natCast_iff]
  have heq :
      {v : V // ¬ ((dOut v : ℤ) = 0 ∧ (dIn v : ℤ) = 0)} =
        {v : V // ¬ (dOut v = 0 ∧ dIn v = 0)} := by
    simp [Int.natCast_eq_zero]
  let e : {v : V // ¬ (dOut v = 0 ∧ dIn v = 0)} ≃
      {v : V // ¬ ((dOut v : ℤ) = 0 ∧ (dIn v : ℤ) = 0)} :=
    { toFun := fun x ↦ ⟨x.1, by simpa [Int.natCast_eq_zero] using x.2⟩
      invFun := fun x ↦ ⟨x.1, by simpa [Int.natCast_eq_zero] using x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let hfin : Fintype {v : V // ¬ ((dOut v : ℤ) = 0 ∧ (dIn v : ℤ) = 0)} :=
    Fintype.ofEquiv _ e
  rw [← @isBiGraphicalZ_removeZero_iff V _ (fun v ↦ (dOut v : ℤ)) (fun v ↦ (dIn v : ℤ)) hfin]
  exact @isBiGraphicalZ_comp_equiv {v : V // ¬ (dOut v = 0 ∧ dIn v = 0)}
    {v : V // ¬ ((dOut v : ℤ) = 0 ∧ (dIn v : ℤ) = 0)} _ hfin
    (fun x ↦ (dOut x.1 : ℤ)) (fun x ↦ (dIn x.1 : ℤ)) e

end GreedyDHH

/-! ### 2. Non-Exhaustiveness Witness on `Fin 8` -/

section NonDHHWitness

/-- Out-degree vector of the 8-vertex non-DHH realization witness: six vertices of out-degree `2`
and two sink vertices of out-degree `0`. -/
def nonDHHDOut : Fin 8 → ℕ := ![2, 2, 2, 2, 2, 2, 0, 0]

/-- In-degree vector of the 8-vertex non-DHH realization witness: six vertices of in-degree `1`
and two sink vertices of in-degree `3`. -/
def nonDHHDIn : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 1, 3, 3]

/-- Disjoint two-component 8-vertex loopless digraph realizing `(nonDHHDOut, nonDHHDIn)`: two
directed 3-cycles `{0, 1, 2}` and `{3, 4, 5}` feeding sinks `6` and `7` separately. -/
def nonDHHDigraph : Digraph (Fin 8) where
  Adj u w :=
    (u = 0 ∧ (w = 1 ∨ w = 6)) ∨
    (u = 1 ∧ (w = 2 ∨ w = 6)) ∨
    (u = 2 ∧ (w = 0 ∨ w = 6)) ∨
    (u = 3 ∧ (w = 4 ∨ w = 7)) ∨
    (u = 4 ∧ (w = 5 ∨ w = 7)) ∨
    (u = 5 ∧ (w = 3 ∨ w = 7))

/-- Decidable adjacency relation on `nonDHHDigraph`. -/
instance instDecidableRelNonDHHDigraph : DecidableRel nonDHHDigraph.Adj := fun u w ↦ by
  dsimp only [nonDHHDigraph]
  infer_instance

/-- `nonDHHDigraph` is a loopless realization of `(nonDHHDOut, nonDHHDIn)`. -/
theorem isRealization_nonDHHDigraph :
    IsRealization nonDHHDigraph nonDHHDOut nonDHHDIn := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · revert v; decide
  · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
  · rw [Digraph.inDegree_eq_card_filter]; revert v; decide

private lemma nonDHH_out_in_of_out_pos {u : Fin 8} (h : 0 < nonDHHDOut u) :
    nonDHHDOut u = 2 ∧ nonDHHDIn u = 1 := by
  revert u h; decide

private lemma nonDHH_eq_six_or_seven_of_three_le_in {v : Fin 8} (h : 3 ≤ nonDHHDIn v) :
    v = 6 ∨ v = 7 := by
  revert v h; decide

/-- Every digraph obtainable from `(nonDHHDOut, nonDHHDIn)` by the greedy DHH procedure must
connect its first chosen pivot `u` to both sink vertices `6` and `7`. -/
theorem exists_common_pred_of_isDHHObtainable_nonDHH {D : Digraph (Fin 8)}
    (h : IsDHHObtainable nonDHHDOut nonDHHDIn D) :
    ∃ u : Fin 8, D.Adj u 6 ∧ D.Adj u 7 := by
  cases h with
  | zero hout _ =>
    have h0 : nonDHHDOut 0 = 0 := hout 0
    simp [nonDHHDOut] at h0
  | @step _ _ n e D₀ hpos _ hnorm _ _ =>
    have hn_eq : n = 7 := by
      have hcard := Fintype.card_congr e
      simp only [Fintype.card_fin] at hcard
      omega
    subst hn_eq
    let u : Fin 8 := e (Fin.last 7)
    obtain ⟨hu_out, hu_in⟩ := nonDHH_out_in_of_out_pos (u := u) hpos
    have hlt_two : ∀ x : Fin 8, nonDHHDIn x = 3 → (e.symm x).1 < 2 := by
      intro x hx
      by_contra hnot
      push Not at hnot
      have hx_ne : e.symm x ≠ Fin.last 7 := by
        intro heq
        have hxe : x = u := by simpa [u] using congrArg e heq
        rw [hxe, hu_in] at hx
        omega
      have hk0 : (⟨0, by omega⟩ : Fin 8) < e.symm x := by
        rw [Fin.lt_def]; simp; omega
      have hk1 : (⟨1, by omega⟩ : Fin 8) < e.symm x := by
        rw [Fin.lt_def]; simp; omega
      have hnorm_lt := isNormalOrder_iff_forall_lt.mp hnorm
      have hd0 := (hnorm_lt ⟨0, by omega⟩ (e.symm x) hk0 hx_ne).dIn_le
      have hd1 := (hnorm_lt ⟨1, by omega⟩ (e.symm x) hk1 hx_ne).dIn_le
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hd0 hd1
      rw [hx] at hd0 hd1
      have hw0 := nonDHH_eq_six_or_seven_of_three_le_in hd0
      have hw1 := nonDHH_eq_six_or_seven_of_three_le_in hd1
      have hx67 : x = 6 ∨ x = 7 := nonDHH_eq_six_or_seven_of_three_le_in (by omega)
      have hne01 : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ := fun heq ↦ by
        have := e.injective heq; simp at this
      have hne0x : e ⟨0, by omega⟩ ≠ x := fun heq ↦ by
        have := congrArg e.symm heq; simp only [Equiv.symm_apply_apply] at this
        exact hk0.ne this
      have hne1x : e ⟨1, by omega⟩ ≠ x := fun heq ↦ by
        have := congrArg e.symm heq; simp only [Equiv.symm_apply_apply] at this
        exact hk1.ne this
      rcases hw0 with h6 | h7 <;> rcases hw1 with h6' | h7'
      · exact hne01 (h6.trans h6'.symm)
      · rcases hx67 with rfl | rfl
        · exact hne0x h6
        · exact hne1x h7'
      · rcases hx67 with rfl | rfl
        · exact hne1x h6'
        · exact hne0x h7
      · exact hne01 (h7.trans h7'.symm)
    have h6_mem : (e.symm 6).1 < nonDHHDOut u := by
      rw [hu_out]; exact hlt_two 6 (by decide)
    have h7_mem : (e.symm 7).1 < nonDHHDOut u := by
      rw [hu_out]; exact hlt_two 7 (by decide)
    refine ⟨u, ?_, ?_⟩
    · rw [addOutStar_adj]; exact .inr ⟨rfl, ⟨e.symm 6, h6_mem, by simp⟩⟩
    · rw [addOutStar_adj]; exact .inr ⟨rfl, ⟨e.symm 7, h7_mem, by simp⟩⟩

/-- `nonDHHDigraph` cannot be obtained by the greedy DHH procedure from `(nonDHHDOut, nonDHHDIn)`.
-/
theorem not_isDHHObtainable_nonDHHDigraph :
    ¬ IsDHHObtainable nonDHHDOut nonDHHDIn nonDHHDigraph := by
  intro h
  obtain ⟨u, hu6, hu7⟩ := exists_common_pred_of_isDHHObtainable_nonDHH h
  revert u hu6 hu7; decide

/-- Non-exhaustiveness of the greedy DHH procedure on `Fin 8`: there exists a bi-degree sequence
with strictly positive vertex total degrees that admits a realization not obtainable by DHH. -/
theorem exists_realization_not_isDHHObtainable_fin8 :
    ∃ dOut dIn : Fin 8 → ℕ,
      (∀ j, 0 < dOut j + dIn j) ∧
      ∃ D : Digraph (Fin 8), IsRealization D dOut dIn ∧ ¬ IsDHHObtainable dOut dIn D :=
  ⟨nonDHHDOut, nonDHHDIn, by decide, nonDHHDigraph, isRealization_nonDHHDigraph,
    not_isDHHObtainable_nonDHHDigraph⟩

end NonDHHWitness

/-! ### 3. Section 5: `F`-Restricted Realizations, `F`-Normal Order, and Theorem 9 -/

section FRestricted

/-- An `F`-restricted realization of `(dOut, dIn)` on `Fin (n + 1)` is a loopless realization `D`
in which no vertex in `F` is an out-neighbor of `Fin.last n`. -/
def IsFRestrictedRealization {n : ℕ} (D : Digraph (Fin (n + 1))) (dOut dIn : Fin (n + 1) → ℕ)
    (F : Finset (Fin (n + 1))) : Prop :=
  IsRealization D dOut dIn ∧ ∀ w ∈ F, ¬ D.Adj (Fin.last n) w

/-- Definitional unfolding of `IsFRestrictedRealization`. -/
lemma isFRestrictedRealization_def {n : ℕ} (D : Digraph (Fin (n + 1))) (dOut dIn : Fin (n + 1) → ℕ)
    (F : Finset (Fin (n + 1))) :
    IsFRestrictedRealization D dOut dIn F =
      (IsRealization D dOut dIn ∧ ∀ w ∈ F, ¬ D.Adj (Fin.last n) w) := rfl

/-- Characterization of `IsFRestrictedRealization`. -/
@[grind =]
theorem isFRestrictedRealization_iff {n : ℕ} {D : Digraph (Fin (n + 1))}
    {dOut dIn : Fin (n + 1) → ℕ} {F : Finset (Fin (n + 1))} :
    IsFRestrictedRealization D dOut dIn F ↔
      IsRealization D dOut dIn ∧ ∀ w ∈ F, ¬ D.Adj (Fin.last n) w := .rfl

/-- A bi-degree sequence `(dOut, dIn)` on `Fin (n + 1)` is `F`-restricted bi-graphical if it
admits an `F`-restricted realization. -/
def IsFRestrictedBiGraphical {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    (F : Finset (Fin (n + 1))) : Prop :=
  ∃ D : Digraph (Fin (n + 1)), IsFRestrictedRealization D dOut dIn F

/-- Definitional unfolding of `IsFRestrictedBiGraphical`. -/
lemma isFRestrictedBiGraphical_def {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    (F : Finset (Fin (n + 1))) :
    IsFRestrictedBiGraphical dOut dIn F =
      ∃ D : Digraph (Fin (n + 1)), IsFRestrictedRealization D dOut dIn F := rfl

/-- Characterization of `IsFRestrictedBiGraphical`. -/
@[grind =]
theorem isFRestrictedBiGraphical_iff {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ}
    {F : Finset (Fin (n + 1))} :
    IsFRestrictedBiGraphical dOut dIn F ↔
      ∃ D : Digraph (Fin (n + 1)), IsFRestrictedRealization D dOut dIn F := .rfl

/-- Invariance of `IsFRestrictedBiGraphical` under vertex permutations fixing `Fin.last n`. -/
theorem isFRestrictedBiGraphical_comp_equiv {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    (F : Finset (Fin (n + 1))) {σ : Equiv.Perm (Fin (n + 1))}
    (hlast : σ (Fin.last n) = Fin.last n) :
    IsFRestrictedBiGraphical (dOut ∘ σ) (dIn ∘ σ) (F.map σ.symm.toEmbedding) ↔
      IsFRestrictedBiGraphical dOut dIn F := by
  constructor
  · rintro ⟨D, hD, hnoF⟩
    refine ⟨D.mapEquiv σ, (isRealization_mapEquiv_iff σ).mpr hD, fun w hw hadj ↦ ?_⟩
    rw [Digraph.mapEquiv_adj] at hadj
    have hlast_symm : σ.symm (Fin.last n) = Fin.last n :=
      σ.symm_apply_eq.mpr hlast.symm
    rw [hlast_symm] at hadj
    exact hnoF (σ.symm w) (Finset.mem_map.mpr ⟨w, hw, rfl⟩) hadj
  · rintro ⟨D, hD, hnoF⟩
    refine ⟨D.mapEquiv σ.symm, by simpa using hD.mapEquiv σ.symm, fun i hi hadj ↦ ?_⟩
    rw [Digraph.mapEquiv_adj, Equiv.symm_symm, hlast] at hadj
    rcases Finset.mem_map.mp hi with ⟨w, hw, hwi⟩
    have hwi' : σ i = w := by
      have := congrArg σ hwi
      simpa using this.symm
    exact hnoF w hw (hwi' ▸ hadj)

/-- Sharp necessary cardinality bound for `F`-restricted bi-graphicality when `Fin.last n ∉ F`:
the forbidden set `F`, the pivot `Fin.last n`, and the `dOut (Fin.last n)` out-neighbors of
`Fin.last n` are pairwise disjoint in `Fin (n + 1)`. -/
theorem IsFRestrictedBiGraphical.card_add_one_add_dOut_last_le {n : ℕ}
    {dOut dIn : Fin (n + 1) → ℕ} {F : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∉ F) (h : IsFRestrictedBiGraphical dOut dIn F) :
    #F + 1 + dOut (Fin.last n) ≤ n + 1 := by
  classical
  rcases h with ⟨D, hD, hnoF⟩
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun w ↦ D.Adj (Fin.last n) w
  have hA_card : #A = dOut (Fin.last n) := by
    rw [← hD.outDegree_eq (Fin.last n), Digraph.outDegree_eq_card_filter]
  have hlast_notA : Fin.last n ∉ A := by
    simp [A, hD.isLoopless (Fin.last n)]
  have hdisj : Disjoint F A := Finset.disjoint_left.mpr fun w hwF hwA ↦
    hnoF w hwF (mem_filter.mp hwA).2
  have hlast_not_FA : Fin.last n ∉ F ∪ A := by
    simp [hlast, hlast_notA]
  have hcard : #(insert (Fin.last n) (F ∪ A)) = #F + 1 + dOut (Fin.last n) := by
    rw [Finset.card_insert_of_notMem hlast_not_FA, Finset.card_union_of_disjoint hdisj, hA_card]
    omega
  rw [← hcard]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1))

/-- A bi-degree sequence `(dOut, dIn)` on `Fin (n + 1)` is in `F`-normal order when `F` occupies
the block `{n - #F, …, n - 1}` directly before `Fin.last n`, and the remaining prefix
`{0, …, n - #F - 1}` is in normal order. -/
def IsFNormalOrder {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) (F : Finset (Fin (n + 1))) : Prop :=
  #F ≤ n ∧
    F = (Finset.univ.filter fun i : Fin (n + 1) ↦ n - #F ≤ i.1 ∧ i.1 < n) ∧
    IsSubsetNormalOrder dOut dIn (Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < n - #F)

/-- Definitional unfolding of `IsFNormalOrder`. -/
lemma isFNormalOrder_def {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) (F : Finset (Fin (n + 1))) :
    IsFNormalOrder dOut dIn F =
      (#F ≤ n ∧
        F = (Finset.univ.filter fun i : Fin (n + 1) ↦ n - #F ≤ i.1 ∧ i.1 < n) ∧
        IsSubsetNormalOrder dOut dIn (Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < n - #F)) :=
  rfl

/-- Characterization of `IsFNormalOrder`. -/
@[grind =]
theorem isFNormalOrder_iff {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ} {F : Finset (Fin (n + 1))} :
    IsFNormalOrder dOut dIn F ↔
      #F ≤ n ∧
        F = (Finset.univ.filter fun i : Fin (n + 1) ↦ n - #F ≤ i.1 ∧ i.1 < n) ∧
        IsSubsetNormalOrder dOut dIn (Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < n - #F) :=
  .rfl

/-- In `F`-normal order, `Fin.last n` never belongs to `F`. -/
theorem IsFNormalOrder.last_notMem {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ}
    {F : Finset (Fin (n + 1))} (h : IsFNormalOrder dOut dIn F) : Fin.last n ∉ F := by
  intro hmem
  rw [h.2.1] at hmem
  simp only [mem_filter, mem_univ, true_and, Fin.val_last] at hmem
  omega

/-- Membership characterization for `F` under `IsFNormalOrder`. -/
theorem IsFNormalOrder.mem_iff {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ} {F : Finset (Fin (n + 1))}
    (h : IsFNormalOrder dOut dIn F) {i : Fin (n + 1)} :
    i ∈ F ↔ n - #F ≤ i.1 ∧ i.1 < n := by
  conv_lhs => rw [h.2.1]
  simp only [mem_filter, mem_univ, true_and]

/-- Every `(dOut, dIn, F)` with `Fin.last n ∉ F` can be arranged into `F`-normal order by a
permutation fixing `Fin.last n`. -/
theorem exists_perm_fixing_last_isFNormalOrder {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    {F : Finset (Fin (n + 1))} (hlast : Fin.last n ∉ F) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      σ (Fin.last n) = Fin.last n ∧
      IsFNormalOrder (dOut ∘ σ) (dIn ∘ σ) (F.map σ.symm.toEmbedding) := by
  let V' : Finset (Fin (n + 1)) := (Finset.univ.erase (Fin.last n)) \ F
  have hF_sub : F ⊆ Finset.univ.erase (Fin.last n) := fun x hx ↦
    mem_erase.mpr ⟨fun heq ↦ hlast (heq ▸ hx), mem_univ x⟩
  have hF_le : #F ≤ n := (Finset.card_le_card hF_sub).trans_eq (by simp)
  have hcard_sum : #V' + #F = n := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ.erase (Fin.last n)) F
    rw [Finset.inter_eq_right.mpr hF_sub] at h
    simpa [V'] using h
  let k : ℕ := #V'
  let f : ℕ := #F
  let eV' : Fin k ≃ V' := (V'.orderIsoOfFin rfl).toEquiv
  let eF : Fin f ≃ F := (F.orderIsoOfFin rfl).toEquiv
  let key : Fin k → ℕ ×ₗ ℕ := fun i ↦ toLex (dIn (eV' i).1, dOut (eV' i).1)
  let τ : Equiv.Perm (Fin k) := Tuple.sortDesc key
  let toFun : Fin (n + 1) → Fin (n + 1) := fun i ↦
    if hi : i.1 < k then (eV' (τ ⟨i.1, hi⟩)).1
    else if hin : i.1 < n then (eF ⟨i.1 - k, by omega⟩).1
    else Fin.last n
  have hV'_mem : ∀ j : Fin k, (eV' (τ j)).1 ∈ V' := fun j ↦ (eV' (τ j)).2
  have hF_mem : ∀ j : Fin f, (eF j).1 ∈ F := fun j ↦ (eF j).2
  have hinj : Function.Injective toFun := by
    intro i j hij
    dsimp only [toFun] at hij
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hsub : eV' (τ ⟨i.1, hi⟩) = eV' (τ ⟨j.1, hj⟩) := Subtype.ext hij
      have hidx := τ.injective (eV'.injective hsub)
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · by_cases hjn : j.1 < n
      · simp only [hi, hj, hjn, ↓reduceDIte] at hij
        exact ((mem_sdiff.mp (hV'_mem _)).2 (hij ▸ hF_mem _)).elim
      · simp only [hi, hj, hjn, ↓reduceDIte] at hij
        exact ((mem_erase.mp (mem_sdiff.mp (hV'_mem _)).1).1 hij).elim
    · by_cases hin : i.1 < n
      · simp only [hi, hin, hj, ↓reduceDIte] at hij
        exact ((mem_sdiff.mp (hV'_mem _)).2 (hij.symm ▸ hF_mem _)).elim
      · simp only [hi, hin, hj, ↓reduceDIte] at hij
        exact ((mem_erase.mp (mem_sdiff.mp (hV'_mem _)).1).1 hij.symm).elim
    · by_cases hin : i.1 < n <;> by_cases hjn : j.1 < n
      · simp only [hi, hin, hj, hjn, ↓reduceDIte] at hij
        have hsub : eF ⟨i.1 - k, by omega⟩ = eF ⟨j.1 - k, by omega⟩ := Subtype.ext hij
        have hidx := congrArg Fin.val (eF.injective hsub)
        dsimp only at hidx
        exact Fin.ext (by omega)
      · simp only [hi, hin, hj, hjn, ↓reduceDIte] at hij
        exact (hlast (hij ▸ hF_mem _)).elim
      · simp only [hi, hin, hj, hjn, ↓reduceDIte] at hij
        exact (hlast (hij.symm ▸ hF_mem _)).elim
      · exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, rfl⟩)
  have hσ_app : ∀ i, σ i = toFun i := fun _ ↦ rfl
  refine ⟨σ, ?_, ?_⟩
  · simp [hσ_app, toFun, show ¬ (n < k) by omega]
  · have hF'_card : #(F.map σ.symm.toEmbedding) = f := by simp [f]
    have hnk : n - #(F.map σ.symm.toEmbedding) = k := by omega
    refine ⟨hF'_card.trans_le hF_le, ?_, fun u hu w hw huw ↦ ?_⟩
    · ext i
      simp only [mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and, hnk]
      have hiff : (∃ x ∈ F, σ.symm x = i) ↔ σ i ∈ F :=
        ⟨fun ⟨x, hx, hxi⟩ ↦ hxi ▸ by simpa using hx, fun h ↦ ⟨σ i, h, by simp⟩⟩
      rw [hiff, hσ_app]
      dsimp only [toFun]
      split_ifs with hi hin
      · exact ⟨fun h ↦ ((mem_sdiff.mp (hV'_mem _)).2 h).elim,
          fun h ↦ absurd h.1 (not_le_of_gt hi)⟩
      · exact ⟨fun _ ↦ ⟨Nat.le_of_not_lt hi, hin⟩, fun _ ↦ hF_mem _⟩
      · exact ⟨fun h ↦ (hlast h).elim, fun h ↦ (hin h.2).elim⟩
    · simp only [mem_filter, mem_univ, true_and] at hu hw
      rw [hnk] at hu hw
      let a : Fin k := ⟨u.1, hu⟩
      let b : Fin k := ⟨w.1, hw⟩
      have hle : key (τ b) ≤ key (τ a) := Tuple.antitone_sortDesc key (Fin.le_def.mpr huw.le)
      have hσu : σ u = (eV' (τ a)).1 := by simp only [hσ_app, toFun, hu, ↓reduceDIte]; rfl
      have hσw : σ w = (eV' (τ b)).1 := by simp only [hσ_app, toFun, hw, ↓reduceDIte]; rfl
      change DegOrderLe (dOut ∘ σ) (dIn ∘ σ) u w
      simp only [Function.comp_apply, hσu, hσw, degOrderLe_iff]
      exact (Prod.Lex.le_iff.mp hle).imp id fun ⟨heq, hout⟩ ↦ ⟨heq.symm, hout⟩

/-- Counterexample on `Fin 3` (`n = 2`) showing that replacing `dOut (Fin.last n)` by
`dIn (Fin.last n)` in the necessary cardinality bound yields a false inequality: with `F = {1}`,
`dOut = ![1, 1, 1]`, and `dIn = ![1, 0, 2]`, every vertex has positive total degree, `(dOut, dIn)`
is in `F`-normal order and is `F`-restricted bi-graphical, yet `#F + 1 + dIn (Fin.last 2) = 4 > 3`.
-/
theorem fRestricted_inDegree_bound_counterexample_fin3 :
    let F : Finset (Fin 3) := {1}
    let dOut : Fin 3 → ℕ := ![1, 1, 1]
    let dIn : Fin 3 → ℕ := ![1, 0, 2]
    (∀ j, 0 < dOut j + dIn j) ∧
      IsFNormalOrder dOut dIn F ∧
      IsFRestrictedBiGraphical dOut dIn F ∧
      ¬ (#F + 1 + dIn (Fin.last 2) ≤ 3) := by
  dsimp only
  refine ⟨by decide, ⟨by decide, by decide, fun u hu w hw huw ↦ ?_⟩, ?_, by decide⟩
  · simp only [degOrderLe_iff]
    revert u hu w hw huw; decide
  · let D : Digraph (Fin 3) :=
      ⟨fun u w ↦ (u = 0 ∧ w = 2) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 0)⟩
    refine ⟨D, ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩, fun w hw ↦ ?_⟩
    · revert v; decide
    · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
    · rw [Digraph.inDegree_eq_card_filter]; revert v; decide
    · revert w hw; decide

/-- An `F`-restricted possible out-neighborhood (PON) of `Fin.last n` is a PON `A` disjoint from
the forbidden set `F`. -/
def IsFRestrictedPON {n : ℕ} (dOut : Fin (n + 1) → ℕ) (F A : Finset (Fin (n + 1))) : Prop :=
  IsPON dOut A ∧ Disjoint A F

/-- Definitional unfolding of `IsFRestrictedPON`. -/
lemma isFRestrictedPON_def {n : ℕ} (dOut : Fin (n + 1) → ℕ) (F A : Finset (Fin (n + 1))) :
    IsFRestrictedPON dOut F A = (IsPON dOut A ∧ Disjoint A F) := rfl

/-- Characterization of `IsFRestrictedPON`. -/
@[grind =]
theorem isFRestrictedPON_iff {n : ℕ} {dOut : Fin (n + 1) → ℕ} {F A : Finset (Fin (n + 1))} :
    IsFRestrictedPON dOut F A ↔ IsPON dOut A ∧ Disjoint A F := .rfl

/-- The set `F[k]` of the first `k` vertices `{i : Fin N | i.1 < k}` in the vertex ordering. -/
def firstVertices (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ i.1 < k

/-- Definitional unfolding of `firstVertices`. -/
lemma firstVertices_def (N k : ℕ) :
    firstVertices N k = Finset.univ.filter fun i : Fin N ↦ i.1 < k := rfl

/-- Membership characterization for `firstVertices`. -/
@[simp, grind =]
theorem mem_firstVertices_iff {N k : ℕ} {i : Fin N} :
    i ∈ firstVertices N k ↔ i.1 < k := by
  simp [firstVertices]

/-- Cardinality of `firstVertices N k`. -/
theorem card_firstVertices (N k : ℕ) : #(firstVertices N k) = min k N := by
  let emb : Fin (min k N) ↪ Fin N :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ by injection h with hv; exact Fin.ext hv⟩
  have heq : firstVertices N k = Finset.univ.map emb := by
    ext i; simp only [mem_firstVertices_iff, mem_map, mem_univ, true_and, emb]
    exact ⟨fun hi ↦ ⟨⟨i.1, by omega⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ by rw [← hj]; exact Nat.lt_of_lt_of_le j.2 (Nat.min_le_left k N)⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- `firstVertices (n + 1) (dOut (Fin.last n))` coincides with `initialPON dOut`. -/
theorem firstVertices_eq_initialPON {n : ℕ} (dOut : Fin (n + 1) → ℕ) :
    firstVertices (n + 1) (dOut (Fin.last n)) = initialPON dOut := by
  ext i; simp

/-- Under `F`-normal order and `#F + 1 + dOut (Fin.last n) ≤ n + 1`, the prefix
`firstVertices (n + 1) (dOut (Fin.last n))` is an `F`-restricted PON of `Fin.last n`. -/
theorem isFRestrictedPON_firstVertices {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ}
    {F : Finset (Fin (n + 1))} (hFNorm : IsFNormalOrder dOut dIn F)
    (hle : #F + 1 + dOut (Fin.last n) ≤ n + 1) :
    IsFRestrictedPON dOut F (firstVertices (n + 1) (dOut (Fin.last n))) := by
  rw [isFRestrictedPON_iff, firstVertices_eq_initialPON]
  refine ⟨isPON_initialPON (by omega), Finset.disjoint_left.mpr fun i hiC hiF ↦ ?_⟩
  rw [mem_initialPON_iff] at hiC
  have hiF' := hFNorm.mem_iff.mp hiF
  omega

/-- **Constrained leftward PON theorem**: if `(dOut, dIn)` is in `F`-normal order, `A` is any
`F`-restricted PON of `Fin.last n`, and the `A`-reduced sequence is bi-graphical, then the
`firstVertices (n + 1) (dOut (Fin.last n))`-reduced sequence is also bi-graphical. -/
theorem isBiGraphicalZ_reduced_firstVertices_of_isFRestrictedPON
    {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) {F A : Finset (Fin (n + 1))}
    (hFNorm : IsFNormalOrder dOut dIn F) (hA : IsFRestrictedPON dOut F A)
    (hGraphical : IsBiGraphicalZ (reducedOut dOut) (reducedIn dIn A)) :
    IsBiGraphicalZ (reducedOut dOut)
      (reducedIn dIn (firstVertices (n + 1) (dOut (Fin.last n)))) := by
  let V' : Finset (Fin (n + 1)) := firstVertices (n + 1) (n - #F)
  have hA_sub : A ⊆ V' := fun x hx ↦ by
    have hx_ne : x ≠ Fin.last n := fun heq ↦ hA.1.1 (heq ▸ hx)
    have hx_notF : x ∉ F := Finset.disjoint_left.mp hA.2 hx
    have hx_lt : x.1 < n := by have := x.2; have : x.1 ≠ n := fun heq ↦ hx_ne (Fin.ext heq); omega
    have hnot_ge : ¬ (n - #F ≤ x.1 ∧ x.1 < n) := fun h ↦ hx_notF (hFNorm.mem_iff.mpr h)
    rw [mem_firstVertices_iff]
    omega
  have hd_le_nf : dOut (Fin.last n) ≤ n - #F := by
    calc
      dOut (Fin.last n) = #A := hA.1.2.symm
      _ ≤ #V' := Finset.card_le_card hA_sub
      _ = min (n - #F) (n + 1) := card_firstVertices (n + 1) (n - #F)
      _ = n - #F := Nat.min_eq_left (by omega)
  have hd_le : dOut (Fin.last n) ≤ n := hd_le_nf.trans (Nat.sub_le n #F)
  let C : Finset (Fin (n + 1)) := firstVertices (n + 1) (dOut (Fin.last n))
  have hC_sub : C ⊆ V' := fun x hx ↦ by
    rw [mem_firstVertices_iff] at hx ⊢
    omega
  have hC_pon : IsPON dOut C := by
    rw [show C = initialPON dOut from firstVertices_eq_initialPON dOut]
    exact isPON_initialPON hd_le
  have hLeft : IsToLeftOf C A := by
    rw [show C = initialPON dOut from firstVertices_eq_initialPON dOut]
    exact isToLeftOf_initialPON hd_le hA.1
  have hNorm : IsSubsetNormalOrder dOut dIn (A ∪ C) :=
    hFNorm.2.2.mono (Finset.union_subset hA_sub hC_sub)
  exact isBiGraphicalZ_reduced_of_isToLeftOf dOut dIn hA.1 hC_pon hLeft hNorm hGraphical

/-- **Complete `F`-restricted greedy characterization**: under `F`-normal order, `(dOut, dIn)` is
`F`-restricted bi-graphical if and only if `#F + 1 + dOut (Fin.last n) ≤ n + 1` and the
`firstVertices (n + 1) (dOut (Fin.last n))`-reduced sequence is bi-graphical. -/
theorem isFRestrictedBiGraphical_iff_firstVertices
    {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) {F : Finset (Fin (n + 1))}
    (hFNorm : IsFNormalOrder dOut dIn F) :
    IsFRestrictedBiGraphical dOut dIn F ↔
      #F + 1 + dOut (Fin.last n) ≤ n + 1 ∧
        IsBiGraphicalZ (reducedOut dOut)
          (reducedIn dIn (firstVertices (n + 1) (dOut (Fin.last n)))) := by
  classical
  constructor
  · intro h
    have hle := h.card_add_one_add_dOut_last_le hFNorm.last_notMem
    rcases h with ⟨D, hD, hnoF⟩
    let A : Finset (Fin (n + 1)) := Finset.univ.filter fun w ↦ D.Adj (Fin.last n) w
    have hA_pon : IsPON dOut A := ⟨by simp [A, hD.isLoopless (Fin.last n)], by
      rw [← hD.outDegree_eq (Fin.last n), Digraph.outDegree_eq_card_filter]⟩
    have hA_disj : Disjoint A F := Finset.disjoint_left.mpr fun w hwA hwF ↦
      hnoF w hwF (mem_filter.mp hwA).2
    have hGraphA : IsBiGraphicalZ (reducedOut dOut) (reducedIn dIn A) :=
      (isBiGraphicalZ_reduced_iff_exists_realization dOut dIn hA_pon).mpr
        ⟨D, hD, fun w ↦ by simp [A]⟩
    exact ⟨hle, isBiGraphicalZ_reduced_firstVertices_of_isFRestrictedPON dOut dIn hFNorm
      ⟨hA_pon, hA_disj⟩ hGraphA⟩
  · rintro ⟨hle, hGraph⟩
    have hC := isFRestrictedPON_firstVertices hFNorm hle
    obtain ⟨D, hD, hlastC⟩ :=
      (isBiGraphicalZ_reduced_iff_exists_realization dOut dIn hC.1).mp hGraph
    refine ⟨D, hD, fun w hw hadj ↦ ?_⟩
    exact Finset.disjoint_left.mp hC.2 ((hlastC w).mp hadj) hw

/-- Under `F`-normal order and the cardinality bound `#F + 1 + dOut (Fin.last n) ≤ n + 1`, a
bi-degree sequence `(dOut, dIn)` is `F`-restricted bi-graphical if and only if the
`firstVertices (n + 1) (dOut (Fin.last n))`-reduced sequence is bi-graphical. -/
theorem isFRestrictedBiGraphical_iff_firstVertices_of_le
    {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) {F : Finset (Fin (n + 1))}
    (hFNorm : IsFNormalOrder dOut dIn F) (hle : #F + 1 + dOut (Fin.last n) ≤ n + 1) :
    IsFRestrictedBiGraphical dOut dIn F ↔
      IsBiGraphicalZ (reducedOut dOut)
        (reducedIn dIn (firstVertices (n + 1) (dOut (Fin.last n)))) := by
  rw [isFRestrictedBiGraphical_iff_firstVertices dOut dIn hFNorm, and_iff_right hle]

/-- Zero-removed `NonzeroActiveVerts` variant of the `F`-restricted greedy characterization. -/
theorem isFRestrictedBiGraphical_iff_firstVertices_nonzeroActiveVerts
    {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) {F : Finset (Fin (n + 1))}
    (hFNorm : IsFNormalOrder dOut dIn F) :
    IsFRestrictedBiGraphical dOut dIn F ↔
      #F + 1 + dOut (Fin.last n) ≤ n + 1 ∧
        IsBiGraphicalZ
          (fun x : NonzeroActiveVerts (reducedOut dOut)
              (reducedIn dIn (firstVertices (n + 1) (dOut (Fin.last n)))) ↦
            reducedOut dOut x.1)
          (fun x ↦ reducedIn dIn (firstVertices (n + 1) (dOut (Fin.last n))) x.1) := by
  rw [isFRestrictedBiGraphical_iff_firstVertices dOut dIn hFNorm,
    isBiGraphicalZ_nonzeroActiveVerts_iff]

/-- Sharpness counterexample on `Fin 4` (`n = 3`) showing that the cardinality bound
`#F + 1 + dOut (Fin.last n) ≤ n + 1` cannot be omitted when testing `F`-restricted
bi-graphicality via the `firstVertices`-reduced sequence: with `F = {1, 2}`,
`dOut = ![1, 1, 1, 2]`, and `dIn = ![2, 1, 0, 2]`, `F` is nonempty, every vertex has positive
total degree, `(dOut, dIn)` is bi-graphical and in `F`-normal order with
`0 < dOut (Fin.last 3)` and `dOut (Fin.last 3) ≤ 3`, and the
`firstVertices 4 (dOut (Fin.last 3))`-reduced sequence is bi-graphical (because
`firstVertices 4 2 = {0, 1}` spills into `F`), yet `¬ IsFRestrictedBiGraphical dOut dIn F`. -/
theorem fRestricted_firstVertices_spillover_counterexample_fin4 :
    let F : Finset (Fin 4) := {1, 2}
    let dOut : Fin 4 → ℕ := ![1, 1, 1, 2]
    let dIn : Fin 4 → ℕ := ![2, 1, 0, 2]
    F.Nonempty ∧
      (∀ j, 0 < dOut j + dIn j) ∧
      0 < dOut (Fin.last 3) ∧
      dOut (Fin.last 3) ≤ 3 ∧
      IsBiGraphical dOut dIn ∧
      IsFNormalOrder dOut dIn F ∧
      IsBiGraphicalZ (reducedOut dOut)
        (reducedIn dIn (firstVertices 4 (dOut (Fin.last 3)))) ∧
      ¬ IsFRestrictedBiGraphical dOut dIn F := by
  dsimp only
  refine ⟨⟨1, by decide⟩, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · let D : Digraph (Fin 4) :=
      ⟨fun u w ↦ (u = 0 ∧ w = 3) ∨ (u = 1 ∧ w = 3) ∨ (u = 2 ∧ w = 0) ∨
        (u = 3 ∧ (w = 0 ∨ w = 1))⟩
    refine ⟨D, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · revert v; decide
    · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
    · rw [Digraph.inDegree_eq_card_filter]; revert v; decide
  · refine ⟨by decide, by decide, fun u hu w hw huw ↦ ?_⟩
    simp only [degOrderLe_iff]
    revert u hu w hw huw; decide
  · let D₀ : Digraph (Fin 4) :=
      ⟨fun u w ↦ (u = 0 ∧ w = 3) ∨ (u = 1 ∧ w = 3) ∨ (u = 2 ∧ w = 0)⟩
    refine ⟨D₀, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · revert v; decide
    · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
    · rw [Digraph.inDegree_eq_card_filter]; revert v; decide
  · intro hF
    have hle := hF.card_add_one_add_dOut_last_le (by decide)
    revert hle; decide

/-- Non-degenerate intended-domain witness on `Fin 5` (`n = 4`) with nonempty forbidden set
`F = {2, 3}`, two remaining non-forbidden vertices `{0, 1}`, strictly positive vertex total
degrees, positive pivot out-degree, `F`-normal order, and an `F`-restricted realization. -/
theorem fRestricted_intended_domain_witness_fin5 :
    ∃ (dOut dIn : Fin 5 → ℕ) (F : Finset (Fin 5)),
      F.Nonempty ∧
      2 ≤ #(Finset.univ.filter fun i : Fin 5 ↦ i.1 < 4 - #F) ∧
      (∀ j, 0 < dOut j + dIn j) ∧
      0 < dOut (Fin.last 4) ∧
      IsFNormalOrder dOut dIn F ∧
      IsFRestrictedBiGraphical dOut dIn F := by
  let F : Finset (Fin 5) := {2, 3}
  let dOut : Fin 5 → ℕ := ![1, 2, 2, 2, 2]
  let dIn : Fin 5 → ℕ := ![3, 2, 1, 1, 2]
  refine ⟨dOut, dIn, F, ⟨2, by simp [F]⟩, by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun u hu w hw huw ↦ ?_⟩
    simp only [degOrderLe_iff]
    revert u hu w hw huw; decide
  · let D : Digraph (Fin 5) :=
      ⟨fun u w ↦
        (u = 0 ∧ w = 1) ∨
        (u = 1 ∧ (w = 2 ∨ w = 3)) ∨
        (u = 2 ∧ (w = 0 ∨ w = 4)) ∨
        (u = 3 ∧ (w = 0 ∨ w = 4)) ∨
        (u = 4 ∧ (w = 0 ∨ w = 1))⟩
    refine ⟨D, ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩, fun w hw ↦ ?_⟩
    · revert v; decide
    · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
    · rw [Digraph.inDegree_eq_card_filter]; revert v; decide
    · revert w hw; decide

end FRestricted

end Papers.arxiv_0905_4913
