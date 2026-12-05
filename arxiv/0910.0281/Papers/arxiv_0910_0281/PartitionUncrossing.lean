module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Jochen Koenemann,
   David Pritchard, "Hypergraphic LP Relaxations for Steiner Trees", arXiv:0910.0281,
   https://arxiv.org/abs/0910.0281. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0910_0281.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition Uncrossing and Sparsity of Basic Solutions (Section 2)

This module formalizes Section 2 of Deeparnab Chakrabarty, Jochen Könemann, and David Pritchard,
*"Hypergraphic LP Relaxations for Steiner Trees"* (`arXiv:0910.0281`, `main.tex:730-1105`).

## Main definitions

* `Papers.«arxiv-0910.0281».InducesPartition`: a graph induces a partition via its connected
  components (`main.tex:759-761`).
* `Papers.«arxiv-0910.0281».IsTightP`: tightness of a partition constraint in `(P)`
  (`main.tex:833-835`).
* `Papers.«arxiv-0910.0281».IsPartitionChain`, `Papers.«arxiv-0910.0281».IsMaximalTightChain`:
  chains and inclusion-maximal chains in $\mathrm{tight}(x^*) \setminus \{\underline{\pi}\}$.
* `Papers.«arxiv-0910.0281».IsBasicFeasibleP`: basic feasible solutions (extreme points) of `(P)`.

## Main results

* `Papers.«arxiv-0910.0281».part_meet_iff`, `Papers.«arxiv-0910.0281».inducesPartition_sup`:
  Definitions `definition:meet` and `definition:join`.
* `Papers.«arxiv-0910.0281».example_nonsubm`: Example `example:nonsubm` showing that
  $\mathrm{rc}_K^\pi$ is not submodular on the partition lattice.
* `Papers.«arxiv-0910.0281».rankContrib_eq_rank_sub_merge`: Equation `eq:rdrop`,
  $\mathrm{rc}_K^\pi = r(\pi) - r(m(\pi, K))$.
* `Papers.«arxiv-0910.0281».lemma_rc`: Lemma `lemma:rc`,
  $\rho(K) = \mathrm{rc}_K^\pi + \sum_i \rho(K \cap \pi_i)$.
* `Papers.«arxiv-0910.0281».partition_uncrossing_const`,
  `Papers.«arxiv-0910.0281».partition_uncrossing_coeff`: Lemma `lemma:pu` (`eq:const`, `eq:coeff`).
* `Papers.«arxiv-0910.0281».rank_supermodular`: Inequality `eq:naive1`,
  $r(\pi \vee \pi') + r(\pi \wedge \pi') \ge r(\pi) + r(\pi')$.
* `Papers.«arxiv-0910.0281».ppty_quote`: Property `ppty:quote`, closure of $\mathrm{tight}(x)$
  under meet and join.
* `Papers.«arxiv-0910.0281».claim_talon`, `Papers.«arxiv-0910.0281».theorem_1`: Claim `claim:talon`
  and Theorem `thm:1` (a maximal chain in $\mathrm{tight}(x^*) \setminus \{\underline{\pi}\}$
  uniquely defines any basic feasible solution $x^*$ of `(P)`).
* `Papers.«arxiv-0910.0281».corollary_structure`: Corollary `corollary:structure`,
  $|\mathrm{supp}(x^*)| \le |R| - 1$.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset

/-! ### Partition meet, join, and non-submodularity example -/

section LatticeBasics

variable {R : Type*}

/-- Parts of the meet $\pi \wedge \pi'$ are intersections of parts of $\pi$ and $\pi'$. -/
theorem part_meet_eq_inter [Fintype R] [DecidableEq R] (π π' : Setoid R) (x : R) :
    part (π ⊓ π') (Quotient.mk (π ⊓ π') x) =
      part π (Quotient.mk π x) ∩ part π' (Quotient.mk π' x) := by
  ext y
  simp only [mem_part, Finset.mem_inter, Quotient.eq]
  rfl

/-- **Definition `definition:meet`** (`main.tex:750-756`): the parts of $\pi \wedge \pi'$ are
precisely the nonempty intersections of parts of $\pi$ with parts of $\pi'$. -/
theorem part_meet_iff [Fintype R] [DecidableEq R] (π π' : Setoid R) (S : Finset R) :
    (∃ c : Quotient (π ⊓ π'), part (π ⊓ π') c = S) ↔
      S.Nonempty ∧ ∃ (c₁ : Quotient π) (c₂ : Quotient π'), S = part π c₁ ∩ part π' c₂ := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨part_nonempty (π ⊓ π') _, Quotient.mk π x, Quotient.mk π' x, part_meet_eq_inter π π' x⟩
  · rintro ⟨⟨x, hx⟩, c₁, c₂, rfl⟩
    rw [Finset.mem_inter, mem_part, mem_part] at hx
    refine ⟨Quotient.mk (π ⊓ π') x, ?_⟩
    rw [part_meet_eq_inter, hx.1, hx.2]

/-- A graph $G$ *induces* a partition $\pi$ if its connected components are the parts of $\pi$
(`main.tex:759-761`). -/
def InducesPartition (G : SimpleGraph R) (π : Setoid R) : Prop :=
  ∀ x y : R, π.r x y ↔ G.Reachable x y

theorem inducesPartition_iff (G : SimpleGraph R) (π : Setoid R) :
    InducesPartition G π ↔ ∀ x y : R, π.r x y ↔ G.Reachable x y := by rfl

/-- **Definition `definition:join`** (`main.tex:762-766`): if $G$ induces $\pi$ and $G'$ induces
$\pi'$, then $G \cup G'$ induces $\pi \vee \pi'$. -/
theorem inducesPartition_sup {G G' : SimpleGraph R} {π π' : Setoid R}
    (hG : InducesPartition G π) (hG' : InducesPartition G' π') :
    InducesPartition (G ⊔ G') (π ⊔ π') := by
  let σ : Setoid R :=
    { r := (G ⊔ G').Reachable
      iseqv := ⟨SimpleGraph.Reachable.refl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  have hle₁ : π ⊔ π' ≤ σ := by
    refine sup_le ?_ ?_
    · intro x y hxy
      exact ((hG x y).mp hxy).mono le_sup_left
    · intro x y hxy
      exact ((hG' x y).mp hxy).mono le_sup_right
  have hle₂ : σ ≤ π ⊔ π' := by
    intro x y hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact (π ⊔ π').refl _
    | @cons a b c hab _ ih =>
      have hab' : (π ⊔ π').r a b := by
        rcases hab with h1 | h2
        · exact (le_sup_left : π ≤ π ⊔ π') ((hG a b).mpr h1.reachable)
        · exact (le_sup_right : π' ≤ π ⊔ π') ((hG' a b).mpr h2.reachable)
      exact (π ⊔ π').trans hab' ih
  intro x y
  exact ⟨fun h => hle₁ h, fun h => hle₂ h⟩

/-- **Example `example:nonsubm`** (`main.tex:868-873`): rank contribution $\mathrm{rc}_K^\pi$ is
not submodular on the partition lattice. On $R = \mathrm{Fin}\, 4$ with
$\pi = \{\{0, 1\}, \{2, 3\}\}$, $\pi' = \{\{0, 2\}, \{1, 3\}\}$, and $K = R$,
$\mathrm{rc}_K^\pi + \mathrm{rc}_K^{\pi'} = 1 + 1 < 0 + 3 =
\mathrm{rc}_K^{\pi \vee \pi'} + \mathrm{rc}_K^{\pi \wedge \pi'}$. -/
theorem example_nonsubm :
    ∃ (π π' : Setoid (Fin 4)) (K : Finset (Fin 4)),
      rankContrib π K = 1 ∧ rankContrib π' K = 1 ∧
      rankContrib (π ⊔ π') K = 0 ∧ rankContrib (π ⊓ π') K = 3 ∧
      rankContrib π K + rankContrib π' K <
        rankContrib (π ⊔ π') K + rankContrib (π ⊓ π') K := by
  classical
  let π : Setoid (Fin 4) := Setoid.ker fun i : Fin 4 => i.1 / 2
  let π' : Setoid (Fin 4) := Setoid.ker fun i : Fin 4 => i.1 % 2
  let K : Finset (Fin 4) := Finset.univ
  have hrc1 : rankContrib π K = 1 := by
    have ht : touchedParts π K = {Quotient.mk π 0, Quotient.mk π 2} := by
      ext c
      rw [mem_touchedParts]
      simp only [K, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        fin_cases x
        · left; exact Quotient.sound (rfl : (0 : Fin 4).1 / 2 = (0 : Fin 4).1 / 2)
        · left; exact Quotient.sound (rfl : (1 : Fin 4).1 / 2 = (0 : Fin 4).1 / 2)
        · right; exact Quotient.sound (rfl : (2 : Fin 4).1 / 2 = (2 : Fin 4).1 / 2)
        · right; exact Quotient.sound (rfl : (3 : Fin 4).1 / 2 = (2 : Fin 4).1 / 2)
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
    have hne : Quotient.mk π 0 ≠ Quotient.mk π 2 := by
      intro h
      have h' : (0 : Fin 4).1 / 2 = (2 : Fin 4).1 / 2 := Quotient.exact h
      omega
    have hcard : (touchedParts π K).card = 2 := by rw [ht, Finset.card_pair hne]
    have hadd := rankContrib_add_one (π := π) (K := K) ⟨0, Finset.mem_univ _⟩
    omega
  have hrc2 : rankContrib π' K = 1 := by
    have ht : touchedParts π' K = {Quotient.mk π' 0, Quotient.mk π' 1} := by
      ext c
      rw [mem_touchedParts]
      simp only [K, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        fin_cases x
        · left; exact Quotient.sound (rfl : (0 : Fin 4).1 % 2 = (0 : Fin 4).1 % 2)
        · right; exact Quotient.sound (rfl : (1 : Fin 4).1 % 2 = (1 : Fin 4).1 % 2)
        · left; exact Quotient.sound (rfl : (2 : Fin 4).1 % 2 = (0 : Fin 4).1 % 2)
        · right; exact Quotient.sound (rfl : (3 : Fin 4).1 % 2 = (1 : Fin 4).1 % 2)
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hne : Quotient.mk π' 0 ≠ Quotient.mk π' 1 := by
      intro h
      have h' : (0 : Fin 4).1 % 2 = (1 : Fin 4).1 % 2 := Quotient.exact h
      omega
    have hcard : (touchedParts π' K).card = 2 := by rw [ht, Finset.card_pair hne]
    have hadd := rankContrib_add_one (π := π') (K := K) ⟨0, Finset.mem_univ _⟩
    omega
  have hsup : π ⊔ π' = ⊤ := by
    refine top_unique fun x y _ => ?_
    have h01 : (π ⊔ π').r 0 1 :=
      (le_sup_left : π ≤ π ⊔ π') (rfl : (0 : Fin 4).1 / 2 = (1 : Fin 4).1 / 2)
    have h02 : (π ⊔ π').r 0 2 :=
      (le_sup_right : π' ≤ π ⊔ π') (rfl : (0 : Fin 4).1 % 2 = (2 : Fin 4).1 % 2)
    have h13 : (π ⊔ π').r 1 3 :=
      (le_sup_right : π' ≤ π ⊔ π') (rfl : (1 : Fin 4).1 % 2 = (3 : Fin 4).1 % 2)
    have h0 : ∀ z : Fin 4, (π ⊔ π').r 0 z := fun z => by
      fin_cases z
      · exact (π ⊔ π').refl 0
      · exact h01
      · exact h02
      · exact (π ⊔ π').trans h01 h13
    exact (π ⊔ π').trans ((π ⊔ π').symm (h0 x)) (h0 y)
  have hinf : π ⊓ π' = ⊥ := by
    refine bot_unique fun x y hxy => ?_
    have h1 : x.1 / 2 = y.1 / 2 := hxy.1
    have h2 : x.1 % 2 = y.1 % 2 := hxy.2
    exact Fin.ext (by omega)
  have hrc_sup : rankContrib (π ⊔ π') K = 0 := by rw [hsup, rankContrib_top]
  have hrc_inf : rankContrib (π ⊓ π') K = 3 := by
    rw [hinf, rankContrib_bot, setRank_eq_card_sub_one]
    simp [K]
  exact ⟨π, π', K, hrc1, hrc2, hrc_sup, hrc_inf, by omega⟩

end LatticeBasics

/-! ### Rank drop identity (`eq:rdrop`) and Lemma `lemma:rc` -/

section RankDropAndRC

variable {R : Type*}

/-- `rank π` equals `Fintype.card (Quotient π)` for any finite `Fintype (Quotient π)`. -/
theorem rank_eq_card_quotient (π : Setoid R) [Fintype (Quotient π)] :
    rank π = Fintype.card (Quotient π) := by
  rw [rank_eq_blocks, Cslib.SetPartition.blocks, Nat.card_eq_fintype_card]

/-- Equivalence between `Quotient π` and a `Fintype` gives equality of ranks. -/
theorem rank_eq_of_equiv {R' : Type*} {π : Setoid R} {π' : Setoid R'}
    (e : Quotient π ≃ Quotient π') : rank π = rank π' := by
  rw [rank_eq_blocks, rank_eq_blocks, Cslib.SetPartition.blocks, Cslib.SetPartition.blocks]
  exact Nat.card_congr e

/-- **Equation `eq:rdrop`** (`main.tex:950-951`):
$\mathrm{rc}_K^\pi = r(\pi) - r(m(\pi, K))$, written additively in $\mathbb{N}$. -/
theorem rankContrib_eq_rank_sub_merge [Finite R] (π : Setoid R) (K : Finset R) :
    rank (mergePartition π K) + rankContrib π K = rank π := by
  classical
  have hq : Finite (Quotient π) := Quotient.finite π
  have hqm : Finite (Quotient (mergePartition π K)) := Quotient.finite _
  let _ : Fintype (Quotient π) := Fintype.ofFinite _
  let _ : Fintype (Quotient (mergePartition π K)) := Fintype.ofFinite _
  by_cases hK : K.Nonempty
  · let f : Quotient π → Quotient (mergePartition π K) := Setoid.map_of_le (le_mergePartition π K)
    have hf_surj : Function.Surjective f := Quot.map_surjective (le_mergePartition π K)
      Function.surjective_id
    let T : Finset (Quotient π) := touchedParts π K
    have hTne : T.Nonempty := touchedParts_nonempty hK
    obtain ⟨t₀, ht₀⟩ := hTne
    obtain ⟨k₀, hk₀, rfl⟩ := mem_touchedParts.mp ht₀
    have hf_on_T : ∀ c ∈ T, f c = f (Quotient.mk π k₀) := by
      intro c hc
      obtain ⟨k, hk, rfl⟩ := mem_touchedParts.mp hc
      exact Quotient.sound ((mergePartition_rel_iff π K k k₀).mpr
        (Or.inr ⟨⟨k, hk, π.refl k⟩, ⟨k₀, hk₀, π.refl k₀⟩⟩))
    have hf_inj_off : ∀ c₁ ∉ T, ∀ c₂ ∉ T, f c₁ = f c₂ → c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
      have hrel := (mergePartition_rel_iff π K x y).mp (Quotient.exact heq)
      rcases hrel with hxy | ⟨⟨s, hs, hxs⟩, _⟩
      · exact Quotient.sound hxy
      · exact absurd (mem_touchedParts.mpr ⟨s, hs, Quotient.sound (π.symm hxs)⟩) hc₁
    have hf_ne_off : ∀ c ∉ T, f c ≠ f (Quotient.mk π k₀) := by
      intro c hc heq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      have hrel := (mergePartition_rel_iff π K x k₀).mp (Quotient.exact heq)
      rcases hrel with hxk | ⟨⟨s, hs, hxs⟩, _⟩
      · exact absurd (mem_touchedParts.mpr ⟨k₀, hk₀, Quotient.sound (π.symm hxk)⟩) hc
      · exact absurd (mem_touchedParts.mpr ⟨s, hs, Quotient.sound (π.symm hxs)⟩) hc
    have huniv : (Finset.univ : Finset (Quotient (mergePartition π K))) =
        insert (f (Quotient.mk π k₀)) ((Finset.univ \ T).image f) := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff, true_and,
        true_iff]
      obtain ⟨c, rfl⟩ := hf_surj y
      by_cases hc : c ∈ T
      · exact Or.inl (hf_on_T c hc)
      · exact Or.inr ⟨c, hc, rfl⟩
    have hnotmem : f (Quotient.mk π k₀) ∉ (Finset.univ \ T).image f := by
      rw [Finset.mem_image]
      rintro ⟨c, hc, heq⟩
      rw [Finset.mem_sdiff] at hc
      exact hf_ne_off c hc.2 heq
    have hcard_m : Fintype.card (Quotient (mergePartition π K)) =
        1 + (Finset.univ \ T).card := by
      calc Fintype.card (Quotient (mergePartition π K))
          = (Finset.univ : Finset (Quotient (mergePartition π K))).card := rfl
        _ = (insert (f (Quotient.mk π k₀)) ((Finset.univ \ T).image f)).card := by rw [huniv]
        _ = ((Finset.univ \ T).image f).card + 1 := Finset.card_insert_of_notMem hnotmem
        _ = (Finset.univ \ T).card + 1 := by
            rw [Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h =>
              hf_inj_off c₁ (Finset.mem_sdiff.mp hc₁).2 c₂ (Finset.mem_sdiff.mp hc₂).2 h]
        _ = 1 + (Finset.univ \ T).card := by omega
    have hsdiff : (Finset.univ \ T).card = Fintype.card (Quotient π) - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hTle : T.card ≤ Fintype.card (Quotient π) := Finset.card_le_univ T
    have hrc : rankContrib π K + 1 = T.card := rankContrib_add_one hK
    rw [rank_eq_card_quotient (mergePartition π K), rank_eq_card_quotient π, hcard_m, hsdiff]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    subst hK
    have hm : mergePartition π (∅ : Finset R) = π := by
      refine le_antisymm ?_ (le_mergePartition π ∅)
      rw [mergePartition_le_iff]
      exact ⟨le_rfl, fun x hx => (Finset.notMem_empty x hx).elim⟩
    rw [hm, rankContrib_empty, add_zero]

/-- **Lemma `lemma:rc`** (`main.tex:988-1005`): for any partition $\pi$ and $K \subseteq R$,
$\rho(K) = \mathrm{rc}_K^\pi + \sum_{c \in R / \pi} \rho(K \cap \pi_c)$. -/
theorem lemma_rc [Fintype R] [DecidableEq R] (π : Setoid R) [Fintype (Quotient π)] (K : Finset R) :
    setRank K = rankContrib π K + ∑ c : Quotient π, setRank (K ∩ part π c) := by
  classical
  by_cases hK : K.Nonempty
  · let T : Finset (Quotient π) := touchedParts π K
    have hpart_disj : Set.PairwiseDisjoint (T : Set (Quotient π)) (fun c => K ∩ part π c) := by
      intro c₁ _ c₂ _ hne
      exact (disjoint_part π hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hbiU : T.biUnion (fun c => K ∩ part π c) = K := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter, mem_part, T, mem_touchedParts]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · intro hx
        exact ⟨Quotient.mk π x, ⟨x, hx, rfl⟩, hx, rfl⟩
    have hcard_sum : K.card = ∑ c ∈ T, (K ∩ part π c).card := by
      conv_lhs => rw [← hbiU]
      exact Finset.card_biUnion hpart_disj
    have hsum_zero_off : ∀ c : Quotient π, c ∉ T → setRank (K ∩ part π c) = 0 := by
      intro c hc
      have hemp : K ∩ part π c = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter, mem_part] at hx
        exact hc (mem_touchedParts.mpr ⟨x, hx.1, hx.2⟩)
      rw [hemp, setRank_empty]
    have hsum_eq : ∑ c : Quotient π, setRank (K ∩ part π c) =
        ∑ c ∈ T, setRank (K ∩ part π c) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun c _ hc => hsum_zero_off c hc
    have hsum_add : (∑ c ∈ T, setRank (K ∩ part π c)) + T.card = ∑ c ∈ T, (K ∩ part π c).card := by
      calc (∑ c ∈ T, setRank (K ∩ part π c)) + T.card
          = ∑ c ∈ T, (setRank (K ∩ part π c) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ c ∈ T, (K ∩ part π c).card := by
            refine Finset.sum_congr rfl fun c hc => ?_
            obtain ⟨x, hxK, rfl⟩ := mem_touchedParts.mp hc
            exact setRank_add_one_of_nonempty
              ⟨x, Finset.mem_inter.mpr ⟨hxK, (mem_part _ _ _).mpr rfl⟩⟩
    have hrc : rankContrib π K + 1 = T.card := rankContrib_add_one (π := π) hK
    have hsr := setRank_add_one_of_nonempty hK
    rw [hsum_eq]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    subst hK
    simp [rankContrib_empty]

end RankDropAndRC

/-! ### Partition Uncrossing Inequalities (`lemma:pu`) and Supermodularity (`eq:naive1`) -/

section PartitionUncrossingInequalities

variable {R : Type*}

/-- When $\pi \wedge \pi' = \bot$, `Quotient.mk π'` is injective on every part of $\pi$. -/
private theorem injOn_mk_part_of_inf_eq_bot [Fintype R] {π π' : Setoid R} (hinf : π ⊓ π' = ⊥)
    (c : Quotient π) : Set.InjOn (Quotient.mk π') (part π c : Set R) := by
  intro x hx y hy heq
  rw [Finset.mem_coe, mem_part] at hx hy
  have h1 : π.r x y := Quotient.exact (hx.trans hy.symm)
  have h2 : π'.r x y := Quotient.exact heq
  have h3 : (π ⊓ π').r x y := ⟨h1, h2⟩
  rw [hinf] at h3
  exact h3

/-- Special case of `eq:const` when $\pi \wedge \pi' = \bot$. -/
private theorem partition_uncrossing_const_of_inf_eq_bot [Fintype R] [Nonempty R]
    {π π' : Setoid R} [Fintype (Quotient π)] (hinf : π ⊓ π' = ⊥) :
    rank π * (rank π' - 1) + (rank π - 1) =
      (rank (π ⊓ π') - 1) + ∑ c : Quotient π, (rank (mergePartition π' (part π c)) - 1) := by
  classical
  have hpart_sum : ∑ c : Quotient π, (part π c).card = Fintype.card R := by
    have hdisj :
        Set.PairwiseDisjoint ((Finset.univ : Finset (Quotient π)) : Set (Quotient π)) (part π) :=
      fun _ _ _ _ hne => disjoint_part π hne
    have hbiU : (Finset.univ : Finset (Quotient π)).biUnion (part π) = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_part, iff_true]
      exact ⟨Quotient.mk π x, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_univ]
  have hterm : ∀ c : Quotient π,
      rank (mergePartition π' (part π c)) - 1 + (part π c).card = rank π' := by
    intro c
    have hdrop := rankContrib_eq_rank_sub_merge π' (part π c)
    have hinj := injOn_mk_part_of_inf_eq_bot hinf c
    have hrc_card : (touchedParts π' (part π c)).card = (part π c).card := by
      rw [touchedParts_eq_image]
      exact Finset.card_image_of_injOn hinj
    have hne : (part π c).Nonempty := part_nonempty π c
    have hrc := rankContrib_add_one (π := π') hne
    have hm_pos : 1 ≤ rank (mergePartition π' (part π c)) := rank_pos _
    omega
  have hsum_add : (∑ c : Quotient π, (rank (mergePartition π' (part π c)) - 1)) + Fintype.card R =
      rank π * rank π' := by
    rw [← hpart_sum, ← Finset.sum_add_distrib]
    calc ∑ c : Quotient π, (rank (mergePartition π' (part π c)) - 1 + (part π c).card)
        = ∑ _c : Quotient π, rank π' := Finset.sum_congr rfl fun c _ => hterm c
      _ = Fintype.card (Quotient π) * rank π' := by simp
      _ = rank π * rank π' := by rw [rank_eq_card_quotient π]
  have hinf_rank : rank (π ⊓ π') = Fintype.card R := by
    rw [hinf, rank_bot, Nat.card_eq_fintype_card]
  have hr1 : 1 ≤ rank π := rank_pos π
  have hr2 : 1 ≤ rank π' := rank_pos π'
  have hcard_pos : 1 ≤ Fintype.card R := Fintype.card_pos
  have hz : ((rank π * (rank π' - 1) + (rank π - 1) : ℕ) : ℤ) =
      (((rank (π ⊓ π') - 1) +
        ∑ c : Quotient π, (rank (mergePartition π' (part π c)) - 1) : ℕ) : ℤ) := by
    have hsum_z : ((∑ c : Quotient π, (rank (mergePartition π' (part π c)) - 1) : ℕ) : ℤ) +
        (Fintype.card R : ℤ) = (rank π : ℤ) * (rank π' : ℤ) := by
      exact_mod_cast hsum_add
    rw [hinf_rank]
    push_cast [hr1, hr2, hcard_pos]
    linarith
  exact_mod_cast hz

/-- Special case of `eq:coeff` when $\pi \wedge \pi' = \bot$. -/
private theorem partition_uncrossing_coeff_of_inf_eq_bot [Fintype R]
    {π π' : Setoid R} [Fintype (Quotient π)] (hinf : π ⊓ π' = ⊥) (K : Finset R) :
    rankContrib (π ⊓ π') K + ∑ c : Quotient π, rankContrib (mergePartition π' (part π c)) K ≤
      rank π * rankContrib π' K + rankContrib π K := by
  classical
  have hterm : ∀ c : Quotient π,
      rankContrib (mergePartition π' (part π c)) K + setRank (K ∩ part π c) ≤
        rankContrib π' K := by
    intro c
    let S := K ∩ part π c
    by_cases hS : S.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hS
      have hSne : S.Nonempty := ⟨s₀, hs₀⟩
      have hs₀K : s₀ ∈ K := (Finset.mem_inter.mp hs₀).1
      have hs₀P : s₀ ∈ part π c := (Finset.mem_inter.mp hs₀).2
      let f : Quotient π' → Quotient (mergePartition π' (part π c)) :=
        Setoid.map_of_le (le_mergePartition π' (part π c))
      let A : Finset (Quotient π') := touchedParts π' S
      let T : Finset (Quotient π') := touchedParts π' K
      have hAT : A ⊆ T := by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := mem_touchedParts.mp hq
        exact mem_touchedParts.mpr ⟨x, (Finset.mem_inter.mp hx).1, rfl⟩
      have hTm : touchedParts (mergePartition π' (part π c)) K = T.image f := by
        ext q
        simp only [mem_touchedParts, Finset.mem_image, T]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨Quotient.mk π' x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      have hsplit : T = A ∪ (T \ A) := (Finset.union_sdiff_of_subset hAT).symm
      have hA_const : ∀ a ∈ A, f a = f (Quotient.mk π' s₀) := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_touchedParts.mp ha
        have hxP : x ∈ part π c := (Finset.mem_inter.mp hx).2
        exact Quotient.sound ((mergePartition_rel_iff π' (part π c) x s₀).mpr
          (Or.inr ⟨⟨x, hxP, π'.refl x⟩, ⟨s₀, hs₀P, π'.refl s₀⟩⟩))
      have hA_img : (A.image f).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hq₂
        exact (hA_const a₁ ha₁).trans (hA_const a₂ ha₂).symm
      have hTm_le : (touchedParts (mergePartition π' (part π c)) K).card + A.card ≤ T.card + 1 := by
        have h1 : (T.image f).card ≤ (A.image f).card + ((T \ A).image f).card := by
          conv_lhs => rw [hsplit, Finset.image_union]
          exact Finset.card_union_le (A.image f) ((T \ A).image f)
        have h2 : ((T \ A).image f).card ≤ (T \ A).card := Finset.card_image_le
        have h3 : (T \ A).card + A.card = T.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAT]
          have := Finset.card_le_card hAT
          omega
        rw [hTm]
        omega
      have hA_card : A.card = S.card := by
        have hinj : Set.InjOn (Quotient.mk π') (S : Set R) :=
          (injOn_mk_part_of_inf_eq_bot hinf c).mono
            (Finset.coe_subset.mpr Finset.inter_subset_right)
        rw [show A = touchedParts π' S from rfl, touchedParts_eq_image]
        exact Finset.card_image_of_injOn hinj
      have hKne : K.Nonempty := ⟨s₀, hs₀K⟩
      have hrcK : rankContrib π' K + 1 = T.card := rankContrib_add_one (π := π') hKne
      have hrcM := rankContrib_add_one (π := mergePartition π' (part π c)) hKne
      have hsrS : setRank (K ∩ part π c) + 1 = S.card := setRank_add_one_of_nonempty hSne
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [show K ∩ part π c = ∅ from hS, setRank_empty, add_zero]
      exact rankContrib_mono_left (le_mergePartition π' (part π c)) K
  have hsum : (∑ c : Quotient π, rankContrib (mergePartition π' (part π c)) K) +
      (∑ c : Quotient π, setRank (K ∩ part π c)) ≤ rank π * rankContrib π' K := by
    rw [← Finset.sum_add_distrib]
    calc ∑ c : Quotient π, (rankContrib (mergePartition π' (part π c)) K + setRank (K ∩ part π c))
        ≤ ∑ _c : Quotient π, rankContrib π' K := Finset.sum_le_sum fun c _ => hterm c
      _ = Fintype.card (Quotient π) * rankContrib π' K := by simp
      _ = rank π * rankContrib π' K := by rw [rank_eq_card_quotient]
  have hrc := lemma_rc π K
  have hinf_rc : rankContrib (π ⊓ π') K = setRank K := by rw [hinf, rankContrib_bot]
  omega

/-- Push a coarser partition `τ ≥ σ` down to the quotient `Quotient σ`. -/
private def projSetoid {σ τ : Setoid R} (h : σ ≤ τ) : Setoid (Quotient σ) where
  r := Quotient.lift₂ (fun x y => τ.r x y) fun _ _ _ _ h1 h2 =>
    propext ⟨fun hr => τ.trans (τ.symm (h h1)) (τ.trans hr (h h2)),
      fun hr => τ.trans (h h1) (τ.trans hr (τ.symm (h h2)))⟩
  iseqv :=
    ⟨fun a => Quotient.inductionOn a fun x => τ.refl x,
     fun {a b} => Quotient.inductionOn₂ a b fun _ _ hab => τ.symm hab,
     fun {a b c} => Quotient.inductionOn₃ a b c fun _ _ _ h1 h2 => τ.trans h1 h2⟩

private theorem projSetoid_rel {σ τ : Setoid R} (h : σ ≤ τ) (x y : R) :
    (projSetoid h).r (Quotient.mk σ x) (Quotient.mk σ y) ↔ τ.r x y := Iff.rfl

/-- Canonical equivalence `Quotient (projSetoid h) ≃ Quotient τ`. -/
private def projSetoidEquiv {σ τ : Setoid R} (h : σ ≤ τ) :
    Quotient (projSetoid h) ≃ Quotient τ where
  toFun := Quotient.lift (Quotient.lift (Quotient.mk τ) fun _ _ hxy => Quotient.sound (h hxy))
    fun a b => Quotient.inductionOn₂ a b fun _ _ hab => Quotient.sound hab
  invFun := Quotient.lift (fun x => Quotient.mk (projSetoid h) (Quotient.mk σ x))
    fun _ _ hxy => Quotient.sound hxy
  left_inv a := Quotient.inductionOn a fun b => Quotient.inductionOn b fun _ => rfl
  right_inv a := Quotient.inductionOn a fun _ => rfl

private theorem projSetoid_rank {σ τ : Setoid R} (h : σ ≤ τ) :
    rank (projSetoid h) = rank τ :=
  rank_eq_of_equiv (projSetoidEquiv h)

private theorem projSetoid_rankContrib {σ τ : Setoid R} [DecidableEq (Quotient σ)]
    (h : σ ≤ τ) (K : Finset R) :
    rankContrib (projSetoid h) (K.image (Quotient.mk σ)) = rankContrib τ K := by
  classical
  let e := projSetoidEquiv h
  have himg : (touchedParts (projSetoid h) (K.image (Quotient.mk σ))).image e =
      touchedParts τ K := by
    ext c
    simp only [Finset.mem_image, mem_touchedParts]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Quotient.mk (projSetoid h) (Quotient.mk σ x),
        ⟨Quotient.mk σ x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  have hcard : (touchedParts (projSetoid h) (K.image (Quotient.mk σ))).card =
      (touchedParts τ K).card := by
    rw [← himg, Finset.card_image_of_injective _ e.injective]
  rw [rankContrib_eq_card_touchedParts_sub_one, rankContrib_eq_card_touchedParts_sub_one, hcard]

private theorem projSetoid_part [Fintype R] {σ τ : Setoid R} [Fintype (Quotient σ)]
    [DecidableEq (Quotient σ)] (h : σ ≤ τ) (c : Quotient (projSetoid h)) :
    part (projSetoid h) c = (part τ (projSetoidEquiv h c)).image (Quotient.mk σ) := by
  ext q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨y, hy⟩ := Quotient.exists_rep c
  obtain ⟨z, rfl⟩ := Quotient.exists_rep y
  subst hy
  simp only [mem_part, Finset.mem_image, projSetoidEquiv]
  constructor
  · intro hxz
    refine ⟨x, ?_, rfl⟩
    have hxz' : (projSetoid h).r (Quotient.mk σ x) (Quotient.mk σ z) := Quotient.exact hxz
    exact Quotient.sound hxz'
  · rintro ⟨w, hw, hwx⟩
    have hwx' : τ.r w x := h (Quotient.exact hwx)
    have hwz : τ.r w z := Quotient.exact hw
    exact Quotient.sound (τ.trans (τ.symm hwx') hwz)

private theorem projSetoid_mergePartition {σ τ : Setoid R} [DecidableEq (Quotient σ)]
    (h : σ ≤ τ) (S : Finset R) :
    mergePartition (projSetoid h) (S.image (Quotient.mk σ)) =
      projSetoid (h.trans (le_mergePartition τ S)) := by
  apply Setoid.ext
  intro a b
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  rw [mergePartition_rel_iff, projSetoid_rel, projSetoid_rel, mergePartition_rel_iff]
  simp only [Finset.mem_image]
  constructor
  · rintro (hxy | ⟨⟨_, ⟨s, hs, rfl⟩, hxs⟩, ⟨_, ⟨t, ht, rfl⟩, hyt⟩⟩)
    · exact Or.inl hxy
    · exact Or.inr ⟨⟨s, hs, hxs⟩, ⟨t, ht, hyt⟩⟩
  · rintro (hxy | ⟨⟨s, hs, hxs⟩, ⟨t, ht, hyt⟩⟩)
    · exact Or.inl hxy
    · exact Or.inr ⟨⟨Quotient.mk σ s, ⟨s, hs, rfl⟩, hxs⟩,
        ⟨Quotient.mk σ t, ⟨t, ht, rfl⟩, hyt⟩⟩

/-- **Lemma `lemma:pu` (`eq:const`)** (`main.tex:956-962`):
$r(\pi)[r(\pi') - 1] + [r(\pi) - 1] = [r(\pi \wedge \pi') - 1] +
\sum_{i=1}^{r(\pi)} [r(m(\pi', \pi_i)) - 1]$. -/
theorem partition_uncrossing_const [Fintype R] [Nonempty R]
    (π π' : Setoid R) [Fintype (Quotient π)] :
    rank π * (rank π' - 1) + (rank π - 1) =
      (rank (π ⊓ π') - 1) + ∑ c : Quotient π, (rank (mergePartition π' (part π c)) - 1) := by
  classical
  let σ : Setoid R := π ⊓ π'
  have hq : Finite (Quotient σ) := Quotient.finite σ
  let _ : Fintype (Quotient σ) := Fintype.ofFinite _
  have : Nonempty (Quotient σ) := ⟨Quotient.mk σ (Classical.arbitrary R)⟩
  let π₀ : Setoid (Quotient σ) := projSetoid (inf_le_left : σ ≤ π)
  let π'₀ : Setoid (Quotient σ) := projSetoid (inf_le_right : σ ≤ π')
  have hinf0 : π₀ ⊓ π'₀ = ⊥ := by
    refine bot_unique fun a b hab => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ⟨hab.1, hab.2⟩
  have hq0 : Finite (Quotient π₀) := Quotient.finite π₀
  let _ : Fintype (Quotient π₀) := Fintype.ofFinite _
  have hbase := partition_uncrossing_const_of_inf_eq_bot (π := π₀) (π' := π'₀) hinf0
  have hr1 : rank π₀ = rank π := projSetoid_rank inf_le_left
  have hr2 : rank π'₀ = rank π' := projSetoid_rank inf_le_right
  have hrinf : rank (π₀ ⊓ π'₀) = rank (π ⊓ π') := by
    rw [hinf0, rank_bot, rank_eq_blocks, Cslib.SetPartition.blocks]
  let e : Quotient π₀ ≃ Quotient π := projSetoidEquiv inf_le_left
  have hsum : ∑ c : Quotient π₀, (rank (mergePartition π'₀ (part π₀ c)) - 1) =
      ∑ c : Quotient π, (rank (mergePartition π' (part π c)) - 1) := by
    refine Fintype.sum_equiv e _ _ fun c => ?_
    rw [projSetoid_part inf_le_left c, projSetoid_mergePartition inf_le_right,
      projSetoid_rank]
  rw [hr1, hr2, hrinf, hsum] at hbase
  exact hbase

/-- **Lemma `lemma:pu` (`eq:coeff`)** (`main.tex:963-967`):
$r(\pi) \mathrm{rc}_K^{\pi'} + \mathrm{rc}_K^\pi \ge \mathrm{rc}_K^{\pi \wedge \pi'} +
\sum_{i=1}^{r(\pi)} \mathrm{rc}_K^{m(\pi', \pi_i)}$. -/
theorem partition_uncrossing_coeff [Fintype R] (π π' : Setoid R) [Fintype (Quotient π)]
    (K : Finset R) :
    rankContrib (π ⊓ π') K + ∑ c : Quotient π, rankContrib (mergePartition π' (part π c)) K ≤
      rank π * rankContrib π' K + rankContrib π K := by
  classical
  let σ : Setoid R := π ⊓ π'
  have hq : Finite (Quotient σ) := Quotient.finite σ
  let _ : Fintype (Quotient σ) := Fintype.ofFinite _
  let π₀ : Setoid (Quotient σ) := projSetoid (inf_le_left : σ ≤ π)
  let π'₀ : Setoid (Quotient σ) := projSetoid (inf_le_right : σ ≤ π')
  have hinf0 : π₀ ⊓ π'₀ = ⊥ := by
    refine bot_unique fun a b hab => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ⟨hab.1, hab.2⟩
  have hq0 : Finite (Quotient π₀) := Quotient.finite π₀
  let _ : Fintype (Quotient π₀) := Fintype.ofFinite _
  let K₀ : Finset (Quotient σ) := K.image (Quotient.mk σ)
  have hbase := partition_uncrossing_coeff_of_inf_eq_bot (π := π₀) (π' := π'₀) hinf0 K₀
  have hr1 : rank π₀ = rank π := projSetoid_rank inf_le_left
  have hrc1 : rankContrib π₀ K₀ = rankContrib π K := projSetoid_rankContrib inf_le_left K
  have hrc2 : rankContrib π'₀ K₀ = rankContrib π' K := projSetoid_rankContrib inf_le_right K
  have hrcinf : rankContrib (π₀ ⊓ π'₀) K₀ = rankContrib (π ⊓ π') K := by
    rw [hinf0, rankContrib_bot, setRank_eq_card_sub_one, rankContrib_eq_card_touchedParts_sub_one,
      touchedParts_eq_image]
  let e : Quotient π₀ ≃ Quotient π := projSetoidEquiv inf_le_left
  have hsum : ∑ c : Quotient π₀, rankContrib (mergePartition π'₀ (part π₀ c)) K₀ =
      ∑ c : Quotient π, rankContrib (mergePartition π' (part π c)) K := by
    refine Fintype.sum_equiv e _ _ fun c => ?_
    rw [projSetoid_part inf_le_left c, projSetoid_mergePartition inf_le_right,
      projSetoid_rankContrib]
  rw [hr1, hrc1, hrc2, hrcinf, hsum] at hbase
  exact hbase

/-- **Inequality `eq:naive1`** (`main.tex:853`): the rank function on the partition lattice is
supermodular, $r(\pi \vee \pi') + r(\pi \wedge \pi') \ge r(\pi) + r(\pi')$. -/
theorem rank_supermodular [Finite R] (π π' : Setoid R) :
    rank π + rank π' ≤ rank (π ⊔ π') + rank (π ⊓ π') := by
  classical
  have hq1 : Finite (Quotient π) := Quotient.finite π
  have hq2 : Finite (Quotient π') := Quotient.finite π'
  have hqinf : Finite (Quotient (π ⊓ π')) := Quotient.finite _
  let _ : Fintype (Quotient π) := Fintype.ofFinite _
  let _ : Fintype (Quotient π') := Fintype.ofFinite _
  let _ : Fintype (Quotient (π ⊓ π')) := Fintype.ofFinite _
  let p₁ : Quotient (π ⊓ π') → Quotient π := Setoid.map_of_le inf_le_left
  let p₂ : Quotient (π ⊓ π') → Quotient π' := Setoid.map_of_le inf_le_right
  let pairSet : Quotient (π ⊓ π') → Finset (Quotient π ⊕ Quotient π') :=
    fun c => {Sum.inl (p₁ c), Sum.inr (p₂ c)}
  let σ : Finset (Quotient (π ⊓ π')) → Setoid (Quotient π ⊕ Quotient π') :=
    fun F => F.sup fun c => cliqueSetoid (pairSet c)
  have hstep : ∀ F : Finset (Quotient (π ⊓ π')),
      rank π + rank π' ≤ rank (σ F) + F.card := by
    intro F
    induction F using Finset.induction with
    | empty =>
      have hbot : σ ∅ = ⊥ := by simp [σ]
      rw [hbot, rank_bot, Nat.card_eq_fintype_card, Fintype.card_sum, Finset.card_empty, add_zero,
        rank_eq_card_quotient π, rank_eq_card_quotient π']
    | @insert c F hc ih =>
      have hsup : σ (insert c F) = mergePartition (σ F) (pairSet c) := by
        rw [mergePartition_eq_sup, sup_comm]
        simp only [σ, Finset.sup_insert]
      have hdrop := rankContrib_eq_rank_sub_merge (σ F) (pairSet c)
      have hrc_le : rankContrib (σ F) (pairSet c) ≤ 1 := by
        calc rankContrib (σ F) (pairSet c)
            ≤ setRank (pairSet c) := rankContrib_le_setRank _ _
          _ ≤ 1 := by
            rw [setRank_eq_card_sub_one]
            have : (pairSet c).card ≤ 2 := Finset.card_le_two
            omega
      rw [hsup, Finset.card_insert_of_notMem hc]
      omega
  have hall := hstep Finset.univ
  have hcard_inf : (Finset.univ : Finset (Quotient (π ⊓ π'))).card = rank (π ⊓ π') := by
    rw [Finset.card_univ, rank_eq_card_quotient]
  have hequiv : Quotient (σ Finset.univ) ≃ Quotient (π ⊔ π') := by
    let φ : Quotient π ⊕ Quotient π' → Quotient (π ⊔ π') :=
      Sum.elim (Setoid.map_of_le le_sup_left) (Setoid.map_of_le le_sup_right)
    have hφ_ker : σ Finset.univ ≤ Setoid.ker φ := by
      refine Finset.sup_le fun c _ => ?_
      intro a b hab
      rw [cliqueSetoid_rel_iff] at hab
      rcases hab with rfl | ⟨ha, hb⟩
      · rfl
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
    have hker_le : Setoid.ker φ ≤ σ Finset.univ := by
      let τ : Setoid R :=
        { r := fun x y => (σ Finset.univ).r (Sum.inl (Quotient.mk π x))
            (Sum.inl (Quotient.mk π y))
          iseqv :=
            ⟨fun x => (σ Finset.univ).refl _,
             fun h => (σ Finset.univ).symm h,
             fun h1 h2 => (σ Finset.univ).trans h1 h2⟩ }
      have hcross : ∀ x : R, (σ Finset.univ).r (Sum.inl (Quotient.mk π x))
          (Sum.inr (Quotient.mk π' x)) := fun x =>
        (Finset.le_sup (f := fun c => cliqueSetoid (pairSet c))
          (Finset.mem_univ (Quotient.mk (π ⊓ π') x)))
          ((cliqueSetoid_rel_iff (pairSet (Quotient.mk (π ⊓ π') x)) _ _).mpr
            (Or.inr ⟨Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
      have hsup_le : π ⊔ π' ≤ τ := by
        refine sup_le ?_ ?_
        · intro x y hxy
          change (σ Finset.univ).r _ _
          rw [Quotient.sound hxy]
        · intro x y hxy
          change (σ Finset.univ).r _ _
          have h1 := hcross x
          have h2 := hcross y
          rw [Quotient.sound hxy] at h1
          exact (σ Finset.univ).trans h1 ((σ Finset.univ).symm h2)
      intro a b hab
      cases a with
      | inl a₁ =>
        obtain ⟨x, rfl⟩ := Quotient.exists_rep a₁
        cases b with
        | inl b₁ =>
          obtain ⟨y, rfl⟩ := Quotient.exists_rep b₁
          exact hsup_le (Quotient.exact hab)
        | inr b₂ =>
          obtain ⟨y, rfl⟩ := Quotient.exists_rep b₂
          exact (σ Finset.univ).trans (hsup_le (Quotient.exact hab)) (hcross y)
      | inr a₂ =>
        obtain ⟨x, rfl⟩ := Quotient.exists_rep a₂
        cases b with
        | inl b₁ =>
          obtain ⟨y, rfl⟩ := Quotient.exists_rep b₁
          exact (σ Finset.univ).trans ((σ Finset.univ).symm (hcross x))
            (hsup_le (Quotient.exact hab))
        | inr b₂ =>
          obtain ⟨y, rfl⟩ := Quotient.exists_rep b₂
          exact (σ Finset.univ).trans ((σ Finset.univ).symm (hcross x))
            ((σ Finset.univ).trans (hsup_le (Quotient.exact hab)) (hcross y))
    have hsurj : Function.Surjective φ := fun q => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨Sum.inl (Quotient.mk π x), rfl⟩
    have hker_eq : σ Finset.univ = Setoid.ker φ := le_antisymm hφ_ker hker_le
    rw [hker_eq]
    exact Setoid.quotientKerEquivOfSurjective φ hsurj
  rw [rank_eq_of_equiv hequiv, hcard_inf] at hall
  exact hall

end PartitionUncrossingInequalities

/-! ### Closure of tight partitions (`ppty:quote`) and Theorem 1 (`thm:1`) -/

section Theorem1

variable {R : Type*}

/-- A partition $\pi$ is *tight* for $x$ in `(P)` if
$\sum_{K \in \mathcal{K}} x_K \mathrm{rc}_K^\pi = r(\pi) - 1$ (`main.tex:833-835`). -/
def IsTightP (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) (π : Setoid R) : Prop :=
  ∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ) = (rank π - 1 : ℝ)

theorem isTightP_iff {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ} {π : Setoid R} :
    IsTightP 𝒦 x π ↔ ∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ) = (rank π - 1 : ℝ) := by rfl

/-- Core consequence of `lemma:pu`: if $\pi$ and $\pi'$ are tight for a feasible solution $x$ to
`(P)`, then $\pi \wedge \pi'$ and every $m(\pi', \pi_c)$ are tight, and `eq:coeff` holds with
equality for every $K \in \mathrm{supp}(x)$. -/
theorem tight_inf_and_merge [Fintype R] [Nonempty R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ}
    (hx : IsFeasibleP 𝒦 x) {π π' : Setoid R} [Fintype (Quotient π)]
    (hπ : IsTightP 𝒦 x π) (hπ' : IsTightP 𝒦 x π') :
    IsTightP 𝒦 x (π ⊓ π') ∧
    (∀ c : Quotient π, IsTightP 𝒦 x (mergePartition π' (part π c))) ∧
    (∀ K : 𝒦, x K ≠ 0 →
      (rank π : ℝ) * (rankContrib π' K.1 : ℝ) + (rankContrib π K.1 : ℝ) =
        (rankContrib (π ⊓ π') K.1 : ℝ) +
          ∑ c : Quotient π, (rankContrib (mergePartition π' (part π c)) K.1 : ℝ)) := by
  obtain ⟨hx0, hxP⟩ := isFeasibleP_iff.mp hx
  have hconst_nat := partition_uncrossing_const π π'
  have hr1 : 1 ≤ rank π := rank_pos π
  have hr2 : 1 ≤ rank π' := rank_pos π'
  have hrinf : 1 ≤ rank (π ⊓ π') := rank_pos _
  have hrm : ∀ c : Quotient π, 1 ≤ rank (mergePartition π' (part π c)) := fun _ => rank_pos _
  have hconst : (rank π : ℝ) * ((rank π' : ℝ) - 1) + ((rank π : ℝ) - 1) =
      ((rank (π ⊓ π') : ℝ) - 1) +
        ∑ c : Quotient π, ((rank (mergePartition π' (part π c)) : ℝ) - 1) := by
    have hz : ((rank π * (rank π' - 1) + (rank π - 1) : ℕ) : ℝ) =
        (((rank (π ⊓ π') - 1) +
          ∑ c : Quotient π, (rank (mergePartition π' (part π c)) - 1) : ℕ) : ℝ) := by
      exact_mod_cast hconst_nat
    push_cast [hr1, hr2, hrinf] at hz
    have hsum_cast : (∑ c : Quotient π, ((rank (mergePartition π' (part π c)) - 1 : ℕ) : ℝ)) =
        ∑ c : Quotient π, ((rank (mergePartition π' (part π c)) : ℝ) - 1) :=
      Finset.sum_congr rfl fun c _ => by push_cast [hrm c]; rfl
    rw [hsum_cast] at hz
    exact hz
  have hcoeff : ∀ K : 𝒦,
      (rankContrib (π ⊓ π') K.1 : ℝ) +
        ∑ c : Quotient π, (rankContrib (mergePartition π' (part π c)) K.1 : ℝ) ≤
        (rank π : ℝ) * (rankContrib π' K.1 : ℝ) + (rankContrib π K.1 : ℝ) := by
    intro K
    have hn := partition_uncrossing_coeff π π' K.1
    exact_mod_cast hn
  let LHS : ℝ := (rank π : ℝ) * ((rank π' : ℝ) - 1) + ((rank π : ℝ) - 1)
  have h1 : LHS = ∑ K : 𝒦,
      x K * ((rank π : ℝ) * (rankContrib π' K.1 : ℝ) + (rankContrib π K.1 : ℝ)) := by
    calc LHS
        = (rank π : ℝ) * (∑ K : 𝒦, x K * (rankContrib π' K.1 : ℝ)) +
            (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) := by
          rw [isTightP_iff.mp hπ, isTightP_iff.mp hπ']
      _ = ∑ K : 𝒦,
            x K * ((rank π : ℝ) * (rankContrib π' K.1 : ℝ) + (rankContrib π K.1 : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun K _ => by ring
  have h2 : ∑ K : 𝒦,
        x K * ((rankContrib (π ⊓ π') K.1 : ℝ) +
          ∑ c : Quotient π, (rankContrib (mergePartition π' (part π c)) K.1 : ℝ)) ≤
      ∑ K : 𝒦,
        x K * ((rank π : ℝ) * (rankContrib π' K.1 : ℝ) + (rankContrib π K.1 : ℝ)) :=
    Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (hcoeff K) (hx0 K)
  have h3 : ∑ K : 𝒦,
        x K * ((rankContrib (π ⊓ π') K.1 : ℝ) +
          ∑ c : Quotient π, (rankContrib (mergePartition π' (part π c)) K.1 : ℝ)) =
      (∑ K : 𝒦, x K * (rankContrib (π ⊓ π') K.1 : ℝ)) +
        ∑ c : Quotient π, ∑ K : 𝒦, x K * (rankContrib (mergePartition π' (part π c)) K.1 : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h4 : LHS ≤ (∑ K : 𝒦, x K * (rankContrib (π ⊓ π') K.1 : ℝ)) +
      ∑ c : Quotient π, ∑ K : 𝒦, x K * (rankContrib (mergePartition π' (part π c)) K.1 : ℝ) := by
    rw [show LHS = _ from hconst]
    exact add_le_add (hxP (π ⊓ π'))
      (Finset.sum_le_sum fun c _ => hxP (mergePartition π' (part π c)))
  have heq_chain : (∑ K : 𝒦, x K * (rankContrib (π ⊓ π') K.1 : ℝ)) +
      ∑ c : Quotient π, ∑ K : 𝒦, x K * (rankContrib (mergePartition π' (part π c)) K.1 : ℝ) =
      LHS := le_antisymm (by linarith) h4
  have htight_inf : IsTightP 𝒦 x (π ⊓ π') := by
    rw [isTightP_iff]
    have hge1 := hxP (π ⊓ π')
    have hge2 : ∑ c : Quotient π, ((rank (mergePartition π' (part π c)) : ℝ) - 1) ≤
        ∑ c : Quotient π, ∑ K : 𝒦, x K * (rankContrib (mergePartition π' (part π c)) K.1 : ℝ) :=
      Finset.sum_le_sum fun c _ => hxP (mergePartition π' (part π c))
    linarith
  have htight_merge : ∀ c : Quotient π, IsTightP 𝒦 x (mergePartition π' (part π c)) := by
    intro c
    rw [isTightP_iff]
    have hsum_eq : ∑ c' : Quotient π,
        (∑ K : 𝒦, x K * (rankContrib (mergePartition π' (part π c')) K.1 : ℝ) -
          ((rank (mergePartition π' (part π c')) : ℝ) - 1)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have := isTightP_iff.mp htight_inf
      linarith
    have hterm_nn : ∀ c' ∈ (Finset.univ : Finset (Quotient π)),
        0 ≤ ∑ K : 𝒦, x K * (rankContrib (mergePartition π' (part π c')) K.1 : ℝ) -
          ((rank (mergePartition π' (part π c')) : ℝ) - 1) :=
      fun c' _ => sub_nonneg.mpr (hxP (mergePartition π' (part π c')))
    have hc0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq c (Finset.mem_univ c)
    linarith
  have hcoeff_eq : ∀ K : 𝒦, x K ≠ 0 →
      (rank π : ℝ) * (rankContrib π' K.1 : ℝ) + (rankContrib π K.1 : ℝ) =
        (rankContrib (π ⊓ π') K.1 : ℝ) +
          ∑ c : Quotient π, (rankContrib (mergePartition π' (part π c)) K.1 : ℝ) := by
    intro K hK
    have hsum_zero : ∑ K' : 𝒦,
        x K' * (((rank π : ℝ) * (rankContrib π' K'.1 : ℝ) + (rankContrib π K'.1 : ℝ)) -
          ((rankContrib (π ⊓ π') K'.1 : ℝ) +
            ∑ c : Quotient π, (rankContrib (mergePartition π' (part π c)) K'.1 : ℝ))) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ K' ∈ (Finset.univ : Finset 𝒦),
        0 ≤ x K' * (((rank π : ℝ) * (rankContrib π' K'.1 : ℝ) + (rankContrib π K'.1 : ℝ)) -
          ((rankContrib (π ⊓ π') K'.1 : ℝ) +
            ∑ c : Quotient π, (rankContrib (mergePartition π' (part π c)) K'.1 : ℝ))) :=
      fun K' _ => mul_nonneg (hx0 K') (sub_nonneg.mpr (hcoeff K'))
    have hK0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero K (Finset.mem_univ K)
    rcases mul_eq_zero.mp hK0 with hxK | hdiff
    · exact absurd hxK hK
    · linarith
  exact ⟨htight_inf, htight_merge, hcoeff_eq⟩

/-- **Property `ppty:quote`** (`main.tex:840-843, 973-984`): for any feasible solution $x$ to `(P)`,
if $\pi$ and $\pi'$ are tight, then both $\pi \wedge \pi'$ and $\pi \vee \pi'$ are tight. -/
theorem ppty_quote [Finite R] [Nonempty R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ}
    (hx : IsFeasibleP 𝒦 x) {π π' : Setoid R}
    (hπ : IsTightP 𝒦 x π) (hπ' : IsTightP 𝒦 x π') :
    IsTightP 𝒦 x (π ⊓ π') ∧ IsTightP 𝒦 x (π ⊔ π') := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have hq : Finite (Quotient π) := Quotient.finite π
  let _ : Fintype (Quotient π) := Fintype.ofFinite _
  refine ⟨(tight_inf_and_merge hx hπ hπ').1, ?_⟩
  let foldMerge : Finset (Quotient π) → Setoid R :=
    fun F => π' ⊔ F.sup fun c => cliqueSetoid (part π c)
  have htight_fold : ∀ F : Finset (Quotient π), IsTightP 𝒦 x (foldMerge F) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      simpa [foldMerge] using hπ'
    | @insert c F _ ih =>
      have heq : foldMerge (insert c F) = mergePartition (foldMerge F) (part π c) := by
        rw [mergePartition_eq_sup]
        simp only [foldMerge, Finset.sup_insert]
        ac_rfl
      rw [heq]
      exact (tight_inf_and_merge hx hπ ih).2.1 c
  have hfold_univ : foldMerge Finset.univ = π ⊔ π' := by
    refine le_antisymm ?_ ?_
    · refine sup_le le_sup_right (Finset.sup_le fun c _ => ?_)
      intro a b hab
      rw [cliqueSetoid_rel_iff] at hab
      rcases hab with rfl | ⟨ha, hb⟩
      · exact (π ⊔ π').refl a
      · rw [mem_part] at ha hb
        exact (le_sup_left : π ≤ π ⊔ π') (Quotient.exact (ha.trans hb.symm))
    · refine sup_le ?_ le_sup_left
      intro a b hab
      have hc : a ∈ part π (Quotient.mk π a) ∧ b ∈ part π (Quotient.mk π a) :=
        ⟨(mem_part π _ a).mpr rfl, (mem_part π _ b).mpr (Quotient.sound (π.symm hab))⟩
      have h1 : (cliqueSetoid (part π (Quotient.mk π a))).r a b :=
        (cliqueSetoid_rel_iff _ _ _).mpr (Or.inr hc)
      have h2 := Finset.le_sup (f := fun c => cliqueSetoid (part π c))
        (Finset.mem_univ (Quotient.mk π a)) h1
      exact (le_sup_right : (Finset.univ.sup fun c => cliqueSetoid (part π c)) ≤
        foldMerge Finset.univ) h2
  rw [← hfold_univ]
  exact htight_fold Finset.univ

/-- A family of partitions forms a *chain* if no pair crosses (`main.tex:739`). -/
def IsPartitionChain (𝒞 : Finset (Setoid R)) : Prop :=
  ∀ π₁ ∈ 𝒞, ∀ π₂ ∈ 𝒞, π₁ ≤ π₂ ∨ π₂ ≤ π₁

/-- An inclusion-maximal chain in $\mathrm{tight}(x) \setminus \{\underline{\pi}\}$. -/
def IsMaximalTightChain (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) (𝒞 : Finset (Setoid R)) : Prop :=
  IsPartitionChain 𝒞 ∧
    (∀ π ∈ 𝒞, IsTightP 𝒦 x π ∧ π ≠ ⊤) ∧
    ∀ π : Setoid R, IsTightP 𝒦 x π → π ≠ ⊤ → (∀ σ ∈ 𝒞, π ≤ σ ∨ σ ≤ π) → π ∈ 𝒞

/-- Row vector $\mathrm{row}(\pi) \in \mathbb{R}^{\mathrm{supp}(x)}$ with entries
$\mathrm{rc}_K^\pi$ (`main.tex:1059-1060`). -/
noncomputable def rowVec (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) (π : Setoid R) :
    {K : 𝒦 // x K ≠ 0} → ℝ :=
  fun K => (rankContrib π K.1.1 : ℝ)

/-- **Claim `claim:talon`** (`main.tex:1074-1082`): for tight partitions $\sigma, \pi$ of a feasible
solution $x$ to `(P)`,
$\mathrm{row}(\sigma) + r(\sigma) \cdot \mathrm{row}(\pi) =
\mathrm{row}(\pi \wedge \sigma) + \sum_{c} \mathrm{row}(m(\pi, \sigma_c))$. -/
theorem claim_talon [Fintype R] [Nonempty R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ}
    (hx : IsFeasibleP 𝒦 x) {σ π : Setoid R} [Fintype (Quotient σ)]
    (hσ : IsTightP 𝒦 x σ) (hπ : IsTightP 𝒦 x π) :
    rowVec 𝒦 x σ + (rank σ : ℝ) • rowVec 𝒦 x π =
      rowVec 𝒦 x (π ⊓ σ) + ∑ c : Quotient σ, rowVec 𝒦 x (mergePartition π (part σ c)) := by
  have heq := (tight_inf_and_merge hx hσ hπ).2.2
  funext K
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, rowVec]
  have hK := heq K.1 K.2
  rw [inf_comm] at hK
  linarith

/-- **Equation `eq:lincomb`** (`main.tex:1088-1092`): restricting the sum in `claim_talon` to
crossing parts $\mathrm{cp}_\pi(\sigma) = \{c : m(\pi, \sigma_c) \neq \pi\}$. -/
theorem eq_lincomb [Fintype R] [Nonempty R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ}
    (hx : IsFeasibleP 𝒦 x) {σ π : Setoid R} [Fintype (Quotient σ)]
    [DecidablePred fun c : Quotient σ => mergePartition π (part σ c) ≠ π]
    (hσ : IsTightP 𝒦 x σ) (hπ : IsTightP 𝒦 x π) :
    let cp := Finset.univ.filter fun c : Quotient σ => mergePartition π (part σ c) ≠ π
    rowVec 𝒦 x σ + (cp.card : ℝ) • rowVec 𝒦 x π =
      rowVec 𝒦 x (π ⊓ σ) + ∑ c ∈ cp, rowVec 𝒦 x (mergePartition π (part σ c)) := by
  classical
  intro cp
  have htalon := claim_talon hx hσ hπ
  have hsplit : ∑ c : Quotient σ, rowVec 𝒦 x (mergePartition π (part σ c)) =
      (∑ c ∈ cp, rowVec 𝒦 x (mergePartition π (part σ c))) +
        ((Finset.univ \ cp).card : ℝ) • rowVec 𝒦 x π := by
    have huniv : (Finset.univ : Finset (Quotient σ)) = cp ∪ (Finset.univ \ cp) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ cp)).symm
    have hdisj : Disjoint cp (Finset.univ \ cp) := disjoint_sdiff
    conv_lhs => rw [huniv, Finset.sum_union hdisj]
    congr 1
    calc ∑ c ∈ Finset.univ \ cp, rowVec 𝒦 x (mergePartition π (part σ c))
        = ∑ _c ∈ Finset.univ \ cp, rowVec 𝒦 x π := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hnot : mergePartition π (part σ c) = π := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, cp, Finset.mem_filter,
              not_not] at hc
            exact hc
          rw [hnot]
      _ = ((Finset.univ \ cp).card : ℝ) • rowVec 𝒦 x π := by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hcard : (cp.card : ℝ) + ((Finset.univ \ cp).card : ℝ) = (rank σ : ℝ) := by
    have hnat : cp.card + (Finset.univ \ cp).card = Fintype.card (Quotient σ) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have := Finset.card_le_univ cp
      omega
    rw [rank_eq_card_quotient]
    exact_mod_cast hnat
  funext K
  have h1 := congrFun htalon K
  have h2 := congrFun hsplit K
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h1 h2 ⊢
  rw [← hcard, add_mul] at h1
  linarith

/-- Core span theorem of Section 2.3 (`main.tex:1062-1104`): for any feasible $x$ to `(P)` and
inclusion-maximal chain $\mathcal{C} \subseteq \mathrm{tight}(x) \setminus \{\underline{\pi}\}$,
every tight partition row $\mathrm{row}(\pi)$ lies in $\mathrm{span}(\mathcal{C})$. -/
theorem rowVec_mem_span_maximalTightChain [Finite R] [Nonempty R] {𝒦 : Finset (Finset R)}
    {x : 𝒦 → ℝ} (hx : IsFeasibleP 𝒦 x) {𝒞 : Finset (Setoid R)}
    (h𝒞 : IsMaximalTightChain 𝒦 x 𝒞) {π : Setoid R} (hπ : IsTightP 𝒦 x π) :
    rowVec 𝒦 x π ∈ Submodule.span ℝ (Set.range fun σ : 𝒞 => rowVec 𝒦 x σ.1) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let S := Submodule.span ℝ (Set.range fun σ : 𝒞 => rowVec 𝒦 x σ.1)
  have hmem_of_C : ∀ σ ∈ 𝒞, rowVec 𝒦 x σ ∈ S := fun σ hσ =>
    Submodule.subset_span ⟨⟨σ, hσ⟩, rfl⟩
  have htop_mem : rowVec 𝒦 x (⊤ : Setoid R) ∈ S := by
    have hz : rowVec 𝒦 x (⊤ : Setoid R) = 0 := by
      funext K; simp [rowVec, rankContrib_top]
    rw [hz]; exact S.zero_mem
  suffices ∀ n (π : Setoid R), rank π = n → IsTightP 𝒦 x π → rowVec 𝒦 x π ∈ S from
    this (rank π) π rfl hπ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hrn hπ
    by_contra hnot
    have hπ_ne_top : π ≠ ⊤ := fun h => hnot (h ▸ htop_mem)
    have hπ_notC : π ∉ 𝒞 := fun h => hnot (hmem_of_C π h)
    let cross : Finset (Setoid R) := 𝒞.filter fun σ => ¬(π ≤ σ ∨ σ ≤ π)
    have hcross_ne : cross.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hcomp : ∀ σ ∈ 𝒞, π ≤ σ ∨ σ ≤ π := by
        intro σ hσ
        by_contra hnc
        have : σ ∈ cross := Finset.mem_filter.mpr ⟨hσ, hnc⟩
        rw [hemp] at this
        exact Finset.notMem_empty _ this
      exact hπ_notC (h𝒞.2.2 π hπ hπ_ne_top hcomp)
    obtain ⟨σ, hσ_cross, hσ_maxrank⟩ := cross.exists_max_image rank hcross_ne
    have hσ_mem : σ ∈ 𝒞 := (Finset.mem_filter.mp hσ_cross).1
    have hσ_nc : ¬(π ≤ σ ∨ σ ≤ π) := (Finset.mem_filter.mp hσ_cross).2
    have hσ_tight : IsTightP 𝒦 x σ := (h𝒞.2.1 σ hσ_mem).1
    have hqσ : Finite (Quotient σ) := Quotient.finite σ
    let _ : Fintype (Quotient σ) := Fintype.ofFinite _
    let cp : Finset (Quotient σ) :=
      Finset.univ.filter fun c : Quotient σ => mergePartition π (part σ c) ≠ π
    have hcp_ne : cp.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle : σ ≤ π := by
        intro a b hab
        let c := Quotient.mk σ a
        have hc_eq : mergePartition π (part σ c) = π := by
          by_contra hne
          have : c ∈ cp := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
          rw [hemp] at this
          exact Finset.notMem_empty _ this
        have ha : a ∈ part σ c := (mem_part σ c a).mpr rfl
        have hb : b ∈ part σ c := (mem_part σ c b).mpr (Quotient.sound (σ.symm hab))
        have hrel : (mergePartition π (part σ c)).r a b :=
          cliqueSetoid_le_mergePartition π (part σ c)
            ((cliqueSetoid_rel_iff (part σ c) a b).mpr (Or.inr ⟨ha, hb⟩))
        rw [hc_eq] at hrel
        exact hrel
      exact hσ_nc (Or.inr hle)
    have hmerge_mem : ∀ c ∈ cp, rowVec 𝒦 x (mergePartition π (part σ c)) ∈ S := by
      intro c hc
      have hne : mergePartition π (part σ c) ≠ π := (Finset.mem_filter.mp hc).2
      have hlt : π < mergePartition π (part σ c) := lt_of_le_of_ne (le_mergePartition π _) hne.symm
      have hrlt : rank (mergePartition π (part σ c)) < n := by
        rw [← hrn]; exact rank_lt_of_lt hlt
      exact ih _ hrlt _ rfl ((tight_inf_and_merge hx hσ_tight hπ).2.1 c)
    have hinf_mem : rowVec 𝒦 x (π ⊓ σ) ∈ S := by
      by_contra hinf_not
      have hinf_tight : IsTightP 𝒦 x (π ⊓ σ) := (tight_inf_and_merge hx hπ hσ_tight).1
      have hinf_ne_top : π ⊓ σ ≠ ⊤ := fun h => hinf_not (h ▸ htop_mem)
      have hinf_notC : π ⊓ σ ∉ 𝒞 := fun h => hinf_not (hmem_of_C _ h)
      have hex_cross : ∃ σ' ∈ 𝒞, ¬(π ⊓ σ ≤ σ' ∨ σ' ≤ π ⊓ σ) := by
        by_contra hall
        push Not at hall
        exact hinf_notC (h𝒞.2.2 (π ⊓ σ) hinf_tight hinf_ne_top hall)
      obtain ⟨σ', hσ'_mem, hσ'_nc⟩ := hex_cross
      have hσ'_lt_σ : σ' < σ := by
        rcases h𝒞.1 σ' hσ'_mem σ hσ_mem with hle | hge
        · refine lt_of_le_of_ne hle ?_
          intro heq
          subst heq
          exact hσ'_nc (Or.inl inf_le_right)
        · exact absurd (Or.inl (inf_le_right.trans hge)) hσ'_nc
      have hσ'_cross_π : σ' ∈ cross := by
        refine Finset.mem_filter.mpr ⟨hσ'_mem, fun hcomp => ?_⟩
        rcases hcomp with h1 | h2
        · exact hσ_nc (Or.inl (h1.trans hσ'_lt_σ.le))
        · exact hσ'_nc (Or.inr (le_inf h2 hσ'_lt_σ.le))
      have hrle := hσ_maxrank σ' hσ'_cross_π
      have hrlt := rank_lt_of_lt hσ'_lt_σ
      omega
    have hlin := eq_lincomb hx hσ_tight hπ
    have hsum_mem : ∑ c ∈ cp, rowVec 𝒦 x (mergePartition π (part σ c)) ∈ S :=
      S.sum_mem fun c hc => hmerge_mem c hc
    have hsmul_mem : (cp.card : ℝ) • rowVec 𝒦 x π ∈ S := by
      have heq : (cp.card : ℝ) • rowVec 𝒦 x π =
          rowVec 𝒦 x (π ⊓ σ) + (∑ c ∈ cp, rowVec 𝒦 x (mergePartition π (part σ c))) -
            rowVec 𝒦 x σ := by
        funext K
        have hK := congrFun hlin K
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hK ⊢
        linarith
      rw [heq]
      exact S.sub_mem (S.add_mem hinf_mem hsum_mem) (hmem_of_C σ hσ_mem)
    have hcp_pos : (cp.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hcp_ne)
    have hmem : rowVec 𝒦 x π ∈ S := by
      have := S.smul_mem (cp.card : ℝ)⁻¹ hsmul_mem
      rwa [inv_smul_smul₀ hcp_pos] at this
    exact hnot hmem

/-- A basic feasible solution (vertex / extreme point) of `(P)`: a feasible solution $x$ uniquely
determined on its support by its tight partition constraints. -/
def IsBasicFeasibleP (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) : Prop :=
  IsFeasibleP 𝒦 x ∧
    ∀ w : 𝒦 → ℝ, (∀ K, x K = 0 → w K = 0) →
      (∀ π : Setoid R, IsTightP 𝒦 x π → ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ) = 0) →
      w = 0

theorem isBasicFeasibleP_iff {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ} :
    IsBasicFeasibleP 𝒦 x ↔
      IsFeasibleP 𝒦 x ∧
        ∀ w : 𝒦 → ℝ, (∀ K, x K = 0 → w K = 0) →
          (∀ π : Setoid R, IsTightP 𝒦 x π → ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ) = 0) →
          w = 0 := by rfl

/-- Equivalence between `IsBasicFeasibleP` and being an extreme point of the feasible polyhedron
of `(P)`. -/
theorem isBasicFeasibleP_iff_extremePoint [Finite R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ} :
    IsBasicFeasibleP 𝒦 x ↔
      IsFeasibleP 𝒦 x ∧
        ∀ y z : 𝒦 → ℝ, IsFeasibleP 𝒦 y → IsFeasibleP 𝒦 z →
          (∀ K, (y K + z K) / 2 = x K) → y = x := by
  classical
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  rw [isBasicFeasibleP_iff]
  constructor
  · rintro ⟨hx, hker⟩
    refine ⟨hx, fun y z hy hz hmid => ?_⟩
    obtain ⟨hy0, hyP⟩ := isFeasibleP_iff.mp hy
    obtain ⟨hz0, hzP⟩ := isFeasibleP_iff.mp hz
    let w : 𝒦 → ℝ := fun K => y K - x K
    have hw0 : ∀ K, x K = 0 → w K = 0 := by
      intro K hxK
      have hm := hmid K
      have h1 := hy0 K
      have h2 := hz0 K
      simp only [w]
      linarith
    have hwt : ∀ π : Setoid R, IsTightP 𝒦 x π → ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ) = 0 := by
      intro π hπ
      have hty := hyP π
      have htz := hzP π
      have htx := isTightP_iff.mp hπ
      have hsum_mid : (∑ K : 𝒦, y K * (rankContrib π K.1 : ℝ)) +
          (∑ K : 𝒦, z K * (rankContrib π K.1 : ℝ)) =
          2 * (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        have := hmid K
        rw [← this]
        ring
      have hy_eq : ∑ K : 𝒦, y K * (rankContrib π K.1 : ℝ) = (rank π - 1 : ℝ) := by linarith
      calc ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)
          = (∑ K : 𝒦, y K * (rankContrib π K.1 : ℝ)) -
              (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) := by
            simp only [w, sub_mul, Finset.sum_sub_distrib]
        _ = 0 := by linarith
    have hw : w = 0 := hker w hw0 hwt
    funext K
    have := congrFun hw K
    simp only [w, Pi.zero_apply] at this
    linarith
  · rintro ⟨hx, hext⟩
    refine ⟨hx, fun w hw0 hwt => ?_⟩
    obtain ⟨hx0, hxP⟩ := isFeasibleP_iff.mp hx
    let S_pos : Finset 𝒦 := Finset.univ.filter fun K => x K ≠ 0
    let S_slack : Finset (Setoid R) := Finset.univ.filter fun π => ¬IsTightP 𝒦 x π
    have hpos_val : ∀ K ∈ S_pos, 0 < x K := fun K hK =>
      lt_of_le_of_ne (hx0 K) (Ne.symm (Finset.mem_filter.mp hK).2)
    have hslack_val : ∀ π ∈ S_slack,
        0 < (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) := by
      intro π hπ
      have hne := (Finset.mem_filter.mp hπ).2
      rw [isTightP_iff] at hne
      exact sub_pos.mpr (lt_of_le_of_ne (hxP π) (Ne.symm hne))
    have hε : ∃ ε : ℝ, 0 < ε ∧
        (∀ K, 0 ≤ x K + ε * w K ∧ 0 ≤ x K - ε * w K) ∧
        (∀ π : Setoid R,
          (rank π - 1 : ℝ) ≤ ∑ K : 𝒦, (x K + ε * w K) * (rankContrib π K.1 : ℝ) ∧
          (rank π - 1 : ℝ) ≤ ∑ K : 𝒦, (x K - ε * w K) * (rankContrib π K.1 : ℝ)) := by
      let M₁ : ℝ := 1 + ∑ K : 𝒦, |w K|
      let M₂ : ℝ := 1 + ∑ π : Setoid R, |∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)|
      have hM₁ : 0 < M₁ := by
        have : 0 ≤ ∑ K : 𝒦, |w K| := Finset.sum_nonneg fun K _ => abs_nonneg _
        linarith
      have hM₂ : 0 < M₂ := by
        have : 0 ≤ ∑ π : Setoid R, |∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)| :=
          Finset.sum_nonneg fun π _ => abs_nonneg _
        linarith
      let δ₁ : ℝ := if h : S_pos.Nonempty then S_pos.inf' h x else 1
      let δ₂ : ℝ := if h : S_slack.Nonempty then
        S_slack.inf' h fun π => (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ)
        else 1
      have hδ₁ : 0 < δ₁ := by
        dsimp only [δ₁]; split_ifs with h
        · exact (Finset.lt_inf'_iff h).mpr hpos_val
        · exact zero_lt_one
      have hδ₂ : 0 < δ₂ := by
        dsimp only [δ₂]; split_ifs with h
        · exact (Finset.lt_inf'_iff h).mpr hslack_val
        · exact zero_lt_one
      let ε : ℝ := min (δ₁ / M₁) (δ₂ / M₂)
      have hεpos : 0 < ε := lt_min (div_pos hδ₁ hM₁) (div_pos hδ₂ hM₂)
      refine ⟨ε, hεpos, fun K => ?_, fun π => ?_⟩
      · by_cases hxK : x K = 0
        · rw [hxK, hw0 K hxK]; simp
        · have hKmem : K ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ K, hxK⟩
          have hδK : δ₁ ≤ x K := by
            have hne : S_pos.Nonempty := ⟨K, hKmem⟩
            simp only [δ₁, hne, ↓reduceDIte]
            exact Finset.inf'_le x hKmem
          have hwM : |w K| ≤ M₁ := by
            have h1 : |w K| ≤ ∑ K' : 𝒦, |w K'| :=
              Finset.single_le_sum (fun K' _ => abs_nonneg (w K')) (Finset.mem_univ K)
            linarith
          have hεw : ε * |w K| ≤ x K := by
            calc ε * |w K| ≤ (δ₁ / M₁) * M₁ :=
                  mul_le_mul (min_le_left _ _) hwM (abs_nonneg _) (le_of_lt (div_pos hδ₁ hM₁))
              _ = δ₁ := div_mul_cancel₀ _ (ne_of_gt hM₁)
              _ ≤ x K := hδK
          have hle := neg_abs_le (w K)
          have hge := le_abs_self (w K)
          constructor <;> nlinarith
      · by_cases hπ : IsTightP 𝒦 x π
        · have h0 := hwt π hπ
          have htx := isTightP_iff.mp hπ
          constructor
          · have : ∑ K : 𝒦, (x K + ε * w K) * (rankContrib π K.1 : ℝ) =
                (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) +
                  ε * (∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)) := by
              simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            rw [this, h0, mul_zero, add_zero, htx]
          · have : ∑ K : 𝒦, (x K - ε * w K) * (rankContrib π K.1 : ℝ) =
                (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) -
                  ε * (∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)) := by
              simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            rw [this, h0, mul_zero, sub_zero, htx]
        · have hπmem : π ∈ S_slack := Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩
          have hδπ : δ₂ ≤ (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) := by
            have hne : S_slack.Nonempty := ⟨π, hπmem⟩
            simp only [δ₂, hne, ↓reduceDIte]
            exact Finset.inf'_le
              (fun π' => (∑ K : 𝒦, x K * (rankContrib π' K.1 : ℝ)) - (rank π' - 1 : ℝ)) hπmem
          let s : ℝ := ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)
          have hsM : |s| ≤ M₂ := by
            have h1 : |s| ≤ ∑ π' : Setoid R, |∑ K : 𝒦, w K * (rankContrib π' K.1 : ℝ)| :=
              Finset.single_le_sum (f := fun π' => |∑ K : 𝒦, w K * (rankContrib π' K.1 : ℝ)|)
                (fun π' _ => abs_nonneg _) (Finset.mem_univ π)
            linarith
          have hεs : ε * |s| ≤ (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) := by
            calc ε * |s| ≤ (δ₂ / M₂) * M₂ :=
                  mul_le_mul (min_le_right _ _) hsM (abs_nonneg _) (le_of_lt (div_pos hδ₂ hM₂))
              _ = δ₂ := div_mul_cancel₀ _ (ne_of_gt hM₂)
              _ ≤ _ := hδπ
          have hle := neg_abs_le s
          have hge := le_abs_self s
          constructor
          · have : ∑ K : 𝒦, (x K + ε * w K) * (rankContrib π K.1 : ℝ) =
                (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) + ε * s := by
              simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; rfl
            nlinarith
          · have : ∑ K : 𝒦, (x K - ε * w K) * (rankContrib π K.1 : ℝ) =
                (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) - ε * s := by
              simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; rfl
            nlinarith
    obtain ⟨ε, hεpos, hnn, hpart⟩ := hε
    let y : 𝒦 → ℝ := fun K => x K + ε * w K
    let z : 𝒦 → ℝ := fun K => x K - ε * w K
    have hy : IsFeasibleP 𝒦 y := isFeasibleP_iff.mpr ⟨fun K => (hnn K).1, fun π => (hpart π).1⟩
    have hz : IsFeasibleP 𝒦 z := isFeasibleP_iff.mpr ⟨fun K => (hnn K).2, fun π => (hpart π).2⟩
    have hmid : ∀ K, (y K + z K) / 2 = x K := fun K => by simp only [y, z]; ring
    have hyx : y = x := hext y z hy hz hmid
    funext K
    have hK := congrFun hyx K
    simp only [y] at hK
    have hmul : ε * w K = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hεpos)

/-- **Theorem 1 (`thm:1`)** (`main.tex:887-895`): let $x^*$ be a basic feasible solution of `(P)`,
and let $\mathcal{C}$ be an inclusion-maximal chain in $\mathrm{tight}(x^*) \setminus
\{\underline{\pi}\}$. Then $x^*$ is uniquely determined on its support by the chain equations
$\sum_{K \in \mathcal{K}} \mathrm{rc}_K^\pi x_K = r(\pi) - 1$ for all $\pi \in \mathcal{C}$. -/
theorem theorem_1 [Finite R] [Nonempty R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ}
    (hbfs : IsBasicFeasibleP 𝒦 x) {𝒞 : Finset (Setoid R)}
    (h𝒞 : IsMaximalTightChain 𝒦 x 𝒞) {x' : 𝒦 → ℝ}
    (hsupp : ∀ K, x K = 0 → x' K = 0)
    (hchain : ∀ π ∈ 𝒞, ∑ K : 𝒦, x' K * (rankContrib π K.1 : ℝ) = (rank π - 1 : ℝ)) :
    x' = x := by
  classical
  obtain ⟨hx, hker⟩ := isBasicFeasibleP_iff.mp hbfs
  let w : 𝒦 → ℝ := fun K => x' K - x K
  have hw0 : ∀ K, x K = 0 → w K = 0 := fun K hxK => by
    simp only [w, hxK, hsupp K hxK, sub_self]
  have hsub_all : ∀ π : Setoid R, ∑ K : {K : 𝒦 // x K ≠ 0}, w K.1 * (rankContrib π K.1.1 : ℝ) =
      ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ) := fun π => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun K : 𝒦 => x K ≠ 0)
      (p := fun K => x K ≠ 0) (by simp) (fun K => w K * (rankContrib π K.1 : ℝ))]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun K _ hK => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hK
    simp [hw0 K hK]
  have hw_chain : ∀ σ ∈ 𝒞, ∑ K : {K : 𝒦 // x K ≠ 0}, w K.1 * rowVec 𝒦 x σ K = 0 := by
    intro σ hσ
    change ∑ K : {K : 𝒦 // x K ≠ 0}, w K.1 * (rankContrib σ K.1.1 : ℝ) = 0
    rw [hsub_all σ]
    have h1 := hchain σ hσ
    have h2 := isTightP_iff.mp (h𝒞.2.1 σ hσ).1
    simp only [w, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hw_tight : ∀ π : Setoid R, IsTightP 𝒦 x π →
      ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ) = 0 := by
    intro π hπ
    have hspan := rowVec_mem_span_maximalTightChain hx h𝒞 hπ
    let L : ({K : 𝒦 // x K ≠ 0} → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ K : {K : 𝒦 // x K ≠ 0}, w K.1 * v K
        map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by simp [Finset.mul_sum, mul_left_comm] }
    have hL0 : L (rowVec 𝒦 x π) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨⟨σ, hσ⟩, rfl⟩; exact hw_chain σ hσ
      · simp
      · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
      · intro c u _ hu; rw [map_smul, hu, smul_zero]
    rw [← hsub_all π]
    exact hL0
  have hw : w = 0 := hker w hw0 hw_tight
  funext K
  have hK := congrFun hw K
  simp only [w, Pi.zero_apply] at hK
  linarith

/-- Any chain of partitions of $R$ not containing $\underline{\pi} = \top$ has size at most
$|R| - 1$ (`main.tex:897-898`). -/
theorem chain_card_le [Fintype R] [Nonempty R] {𝒞 : Finset (Setoid R)}
    (hchain : IsPartitionChain 𝒞) (hnotTop : ∀ π ∈ 𝒞, π ≠ ⊤) :
    𝒞.card ≤ Fintype.card R - 1 := by
  classical
  have hinj : Set.InjOn rank (𝒞 : Set (Setoid R)) := by
    intro π₁ h₁ π₂ h₂ heq
    rw [rank_eq_blocks, rank_eq_blocks] at heq
    rcases hchain π₁ h₁ π₂ h₂ with hle | hge
    · exact Cslib.SetPartition.eq_of_le_of_blocks_eq hle heq
    · exact (Cslib.SetPartition.eq_of_le_of_blocks_eq hge heq.symm).symm
  have hsub : 𝒞.image rank ⊆ Finset.Icc 2 (Fintype.card R) := by
    intro r hr
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_Icc]
    have hpos : 1 ≤ rank π := rank_pos π
    have hne1 : rank π ≠ 1 := fun h => hnotTop π hπ (rank_eq_one_iff.mp h)
    have hle : rank π ≤ Fintype.card R := by
      simpa [Nat.card_eq_fintype_card] using rank_le_card π
    exact ⟨by omega, hle⟩
  calc 𝒞.card
      = (𝒞.image rank).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 2 (Fintype.card R)).card := Finset.card_le_card hsub
    _ = Fintype.card R - 1 := by
        rw [Nat.card_Icc]
        have := Fintype.card_pos (α := R)
        omega

/-- Existence of an inclusion-maximal chain in $\mathrm{tight}(x) \setminus \{\underline{\pi}\}$. -/
theorem exists_maximalTightChain [Finite R] (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) :
    ∃ 𝒞 : Finset (Setoid R), IsMaximalTightChain 𝒦 x 𝒞 := by
  classical
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  let validChains : Finset (Finset (Setoid R)) :=
    Finset.univ.filter fun 𝒞 => IsPartitionChain 𝒞 ∧ ∀ π ∈ 𝒞, IsTightP 𝒦 x π ∧ π ≠ ⊤
  have hne : validChains.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  obtain ⟨𝒞, h𝒞_mem, h𝒞_max⟩ := validChains.exists_max_image Finset.card hne
  obtain ⟨hchain, htight⟩ := (Finset.mem_filter.mp h𝒞_mem).2
  refine ⟨𝒞, hchain, htight, fun π hπ htop hcomp => ?_⟩
  by_contra hnot
  have hins : insert π 𝒞 ∈ validChains := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro σ₁ h₁ σ₂ h₂
      simp only [Finset.mem_insert] at h₁ h₂
      rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
      · exact Or.inl le_rfl
      · exact hcomp σ₂ h₂
      · exact (hcomp σ₁ h₁).symm
      · exact hchain σ₁ h₁ σ₂ h₂
    · intro σ hσ
      simp only [Finset.mem_insert] at hσ
      rcases hσ with rfl | hσ
      · exact ⟨hπ, htop⟩
      · exact htight σ hσ
  have hle := h𝒞_max (insert π 𝒞) hins
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

/-- **Corollary `corollary:structure`** (`main.tex:902-904`): every basic feasible solution $x^*$
of `(P)` has at most $|R| - 1$ non-zero coordinates. -/
theorem corollary_structure [Fintype R] [Nonempty R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ}
    (hbfs : IsBasicFeasibleP 𝒦 x) :
    (Finset.univ.filter fun K : 𝒦 => x K ≠ 0).card ≤ Fintype.card R - 1 := by
  classical
  obtain ⟨𝒞, h𝒞⟩ := exists_maximalTightChain 𝒦 x
  let S := {K : 𝒦 // x K ≠ 0}
  let f : (S → ℝ) →ₗ[ℝ] (𝒞 → ℝ) :=
    { toFun := fun w σ => ∑ K : S, w K * rowVec 𝒦 x σ.1 K
      map_add' := fun u v => by
        funext σ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        funext σ; simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    let x' : 𝒦 → ℝ := fun K => x K + if h : x K ≠ 0 then w ⟨K, h⟩ else 0
    have hsupp : ∀ K, x K = 0 → x' K = 0 := fun K hxK => by simp [x', hxK]
    have hchain : ∀ π ∈ 𝒞, ∑ K : 𝒦, x' K * (rankContrib π K.1 : ℝ) = (rank π - 1 : ℝ) := by
      intro π hπ
      have h0 : ∑ K : S, w K * (rankContrib π K.1.1 : ℝ) = 0 :=
        congrFun (LinearMap.mem_ker.mp hw) ⟨π, hπ⟩
      have hsub : ∑ K : 𝒦, (if h : x K ≠ 0 then w ⟨K, h⟩ else 0) * (rankContrib π K.1 : ℝ) =
          ∑ K : S, w K * (rankContrib π K.1.1 : ℝ) := by
        calc ∑ K : 𝒦, (if h : x K ≠ 0 then w ⟨K, h⟩ else 0) * (rankContrib π K.1 : ℝ)
            = ∑ K ∈ Finset.univ.filter (fun K : 𝒦 => x K ≠ 0),
                (if h : x K ≠ 0 then w ⟨K, h⟩ else 0) * (rankContrib π K.1 : ℝ) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun K _ hK => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hK
              simp [hK]
          _ = ∑ K : S, (if h : x K.1 ≠ 0 then w ⟨K.1, h⟩ else 0) * (rankContrib π K.1.1 : ℝ) :=
              Finset.sum_subtype (Finset.univ.filter fun K : 𝒦 => x K ≠ 0)
                (p := fun K => x K ≠ 0) (by simp)
                (fun K => (if h : x K ≠ 0 then w ⟨K, h⟩ else 0) * (rankContrib π K.1 : ℝ))
          _ = ∑ K : S, w K * (rankContrib π K.1.1 : ℝ) :=
              Finset.sum_congr rfl fun K _ => by simp [K.2]
      have htx := isTightP_iff.mp (h𝒞.2.1 π hπ).1
      simp only [x', add_mul, Finset.sum_add_distrib]
      rw [htx, hsub, h0, add_zero]
    have hx'eq : x' = x := theorem_1 hbfs h𝒞 hsupp hchain
    funext K
    have hK := congrFun hx'eq K.1
    dsimp only [x'] at hK
    split_ifs at hK with h
    · change w K = 0
      linarith
    · exact absurd K.2 h
  have hfinrank : Module.finrank ℝ (S → ℝ) ≤ Module.finrank ℝ (𝒞 → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi] at hfinrank
  have hScard : Fintype.card S = (Finset.univ.filter fun K : 𝒦 => x K ≠ 0).card :=
    Fintype.card_subtype _
  have hCcard : Fintype.card 𝒞 = 𝒞.card := Fintype.card_coe 𝒞
  have hcle := chain_card_le h𝒞.1 fun π hπ => (h𝒞.2.1 π hπ).2
  omega

end Theorem1

end Papers.arxiv_0910_0281
