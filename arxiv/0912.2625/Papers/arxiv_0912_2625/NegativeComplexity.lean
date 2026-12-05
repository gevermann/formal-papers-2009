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
public import Papers.arxiv_0912_2625.OmegaSemigroup
public import Papers.arxiv_0912_2625.LanguageClasses
public import Papers.arxiv_0912_2625.AlmostDisjoint
public import Papers.arxiv_0912_2625.UncountableRamsey
public import Papers.arxiv_0912_2625.NegativeSierpinski
import Cslib.Computability.Automata.NA.Pair
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Complexity Lower Bounds for Homogeneous Sets in ω-Automatic Partitions

This module formalizes Section 3.3 of Dietrich Kuske, *"Is Ramsey's theorem ω-automatic?"*
(`arXiv:0912.2625`):

## Main results

- `sec33_two_homogeneous_cerCF`: the Section 3.3 `(2, 2)`-partition on `(1⁺0⁺)^ω` has
  continuum-sized `co-ωerCF` homogeneous sets of both colors.
- `not_homogeneous_of_inLangStar` (Unnumbered Lemma, `main.tex:939-942`): no uncountable
  `H ∈ LANG*` is homogeneous in the Section 3.3 partition.
- `theorem_complexity` (Theorem `T-complexity`): for all `k, ℓ ≥ 2` and `λ > ℵ₀`,
  `(𝔠, ωiA) ↛ (λ, LANG*)^k_ℓ`, `(𝔠, ωiA) ↛ (λ, ωCF)^k_ℓ`, and
  `(𝔠, ωiA) ↛ (λ, ωREG)^k_ℓ`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Set Filter
open scoped Cardinal

/-! ### Section 3.3: Complexity Lower Bounds for Homogeneous Sets -/

/-- The regular `ω`-language `L = (1⁺0⁺)^ω` from Section 3.3 (`main.tex:917-925`). -/
def sec33Dom : ωLanguage (Fin 2) := omegaPow' onePlusZeroPlus

theorem sec33Dom_regular : sec33Dom.IsRegular :=
  isRegular_omegaPow' onePlusZeroPlus_regular

/-- Binary relation `R₁(x, y) ↔ (supp(x) ∩ supp(y)).Finite ∨ x ∼_e y` from Section 3.3. -/
def sec33Rel (x y : ωSequence (Fin 2)) : Prop :=
  (support x ∩ support y).Finite ∨ ultimatelyEqual x y

theorem sec33Rel_iff {x y : ωSequence (Fin 2)} :
    sec33Rel x y ↔ (support x ∩ support y).Finite ∨ ultimatelyEqual x y :=
  Iff.rfl

/-- Finite support intersection `(supp(x) ∩ supp(y)).Finite` is `ω`-automatic. -/
private theorem finite_inter_support_isOmegaAutomatic :
    IsOmegaAutomaticBinRel fun x y : ωSequence (Fin 2) => (support x ∩ support y).Finite := by
  rw [isOmegaAutomaticBinRel_iff]
  let na : NA.Buchi Bool (Fin 2 × Fin 2) :=
    { Tr := fun s p t => match s, t with
        | false, false => True
        | false, true => ¬ (p.1 = 1 ∧ p.2 = 1)
        | true, false => False
        | true, true => ¬ (p.1 = 1 ∧ p.2 = 1)
      start := {false}
      accept := {true} }
  refine ⟨Bool, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext; intro z
  change (∃ ss, na.Run z ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
    (support (z.map Prod.fst) ∩ support (z.map Prod.snd)).Finite
  constructor
  · rintro ⟨ss, ⟨_, htr⟩, hacc⟩
    obtain ⟨N, _, hN⟩ := Filter.frequently_atTop.mp hacc 0
    have hstay : ∀ k ≥ N, ss k = true := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => exact hN
      | succ d ih =>
        have h := htr (N + d)
        dsimp only [na] at h
        rw [ih (Nat.le_add_right N d)] at h
        rw [show N + (d + 1) = N + d + 1 by omega]
        cases h' : ss (N + d + 1)
        · rw [h'] at h; exact absurd h id
        · rfl
    refine (Set.finite_lt_nat N).subset fun k hk => ?_
    by_contra hge
    have hkN : N ≤ k := Nat.le_of_not_lt hge
    have h := htr k
    dsimp only [na] at h
    rw [hstay k hkN, hstay (k + 1) (by omega)] at h
    exact h ⟨mem_support.mp hk.1, mem_support.mp hk.2⟩
  · intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    let ss : ωSequence Bool := ωSequence.mk fun k => decide (N + 2 ≤ k)
    refine ⟨ss, ⟨by simp [na, ss], fun i => ?_⟩, ?_⟩
    · change (match ss i, ss (i + 1) with
        | false, false => True
        | false, true => ¬ ((z i).1 = 1 ∧ (z i).2 = 1)
        | true, false => False
        | true, true => ¬ ((z i).1 = 1 ∧ (z i).2 = 1))
      by_cases h1 : N + 2 ≤ i
      · have h2 : N + 2 ≤ i + 1 := by omega
        have hs1 : ss i = true := decide_eq_true h1
        have hs2 : ss (i + 1) = true := decide_eq_true h2
        rw [hs1, hs2]
        rintro ⟨ha, hb⟩
        have hmem : i ∈ support (z.map Prod.fst) ∩ support (z.map Prod.snd) :=
          ⟨mem_support.mpr ha, mem_support.mpr hb⟩
        have := hN hmem; omega
      · by_cases h2 : N + 2 ≤ i + 1
        · have hs1 : ss i = false := decide_eq_false h1
          have hs2 : ss (i + 1) = true := decide_eq_true h2
          rw [hs1, hs2]
          rintro ⟨ha, hb⟩
          have hmem : i ∈ support (z.map Prod.fst) ∩ support (z.map Prod.snd) :=
            ⟨mem_support.mpr ha, mem_support.mpr hb⟩
          have := hN hmem; omega
        · have hs1 : ss i = false := decide_eq_false h1
          have hs2 : ss (i + 1) = false := decide_eq_false h2
          rw [hs1, hs2]; trivial
    · rw [Filter.frequently_atTop]
      intro M
      refine ⟨max M (N + 2), le_max_left _ _, ?_⟩
      change decide (N + 2 ≤ max M (N + 2)) = true
      exact decide_eq_true (le_max_right _ _)

theorem sec33Rel_isOmegaAutomatic : IsOmegaAutomaticBinRel sec33Rel :=
  finite_inter_support_isOmegaAutomatic.or (ultimatelyEqual_isOmegaAutomatic (Fin 2))

/-- The Section 3.3 `(2, 2)`-partition `G = (L, E₁, E₂)` on `L = (1⁺0⁺)^ω` (`main.tex:917-925`). -/
noncomputable def sec33Partition : Partition sec33Dom.toSet 2 2 := by
  classical
  exact Partition.ofColoring fun s =>
    if ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ sec33Rel x.1 y.1 then 0 else 1

/-- Both `L₁ = N` and `L₂ = H_{[], 10, 11}` are continuum-sized `co-ωerCF` homogeneous sets of
colors `0` and `1` respectively in the Section 3.3 `(2, 2)`-partition (`main.tex:926-937`). -/
theorem sec33_two_homogeneous_cerCF :
    ∃ L₁ L₂ : ωLanguage (Fin 2),
      L₁ ≤ sec33Dom ∧ L₂ ≤ sec33Dom ∧
      IsCoEventuallyRegCF L₁ ∧ IsCoEventuallyRegCF L₂ ∧
      #(L₁.toSet) = 𝔠 ∧ #(L₂.toSet) = 𝔠 ∧
      sec33Partition.IsHomogeneousFor 0 { x : sec33Dom.toSet | x.1 ∈ L₁ } ∧
      sec33Partition.IsHomogeneousFor 1 { x : sec33Dom.toSet | x.1 ∈ L₂ } := by
  classical
  let v10 : NonemptyWord (Fin 2) := ⟨[1, 0], by decide⟩
  let v11 : NonemptyWord (Fin 2) := ⟨[1, 1], by decide⟩
  have hv_len : v10.length = v11.length := by
    rw [NonemptyWord.length_eq, NonemptyWord.length_eq]; rfl
  have hv_ne : v10 ≠ v11 := by intro h; exact absurd (congrArg NonemptyWord.val h) (by decide)
  let L₁ : ωLanguage (Fin 2) := languageN
  let L₂ : ωLanguage (Fin 2) := languageH [] v10 v11
  have hL₁_sub : L₁ ≤ sec33Dom := lemma_almost_disjoint.1
  have hL₂_sub : L₂ ≤ sec33Dom := by
    intro z hz
    obtain ⟨x, hxN, rfl⟩ := mem_languageH_iff.mp hz
    change chiMap [] v10 v11 x ∈ omegaPow' onePlusZeroPlus
    rw [mem_omegaPow'_onePlusZeroPlus_iff]
    have hx10 := mem_omegaPow'_onePlusZeroPlus_iff.mp (lemma_almost_disjoint.1 hxN)
    have hv10_len : v10.val.length = 2 := rfl
    have heven : ∀ m, chiMap [] v10 v11 x (2 * m) = 1 := fun m => by
      have hb := chiMap_extract_block [] hv_len x m
      simp only [List.length_nil, hv10_len] at hb
      have h0 : 0 < (0 + (m + 1) * 2) - (0 + m * 2) := by omega
      have hget := ωSequence.get_extract (xs := chiMap [] v10 v11 x)
        (m := 0 + m * 2) (n := 0 + (m + 1) * 2) (k := 0) h0
      have h1 := congrArg (fun l => l[0]?) hb
      rw [List.getElem?_eq_getElem (by simp [ωSequence.length_extract])] at h1
      have h2 : (if x m = 0 then v10 else v11).val[0]? = some 1 := by
        split_ifs <;> rfl
      rw [h2] at h1
      have h3 := Option.some.inj h1
      have hidx : 0 + m * 2 + 0 = 2 * m := by omega
      rw [hidx] at hget
      exact hget.symm.trans h3
    have hodd : ∀ m, chiMap [] v10 v11 x (2 * m + 1) = x m := fun m => by
      have hb := chiMap_extract_block [] hv_len x m
      simp only [List.length_nil, hv10_len] at hb
      have h1_lt : 1 < (0 + (m + 1) * 2) - (0 + m * 2) := by omega
      have hget := ωSequence.get_extract (xs := chiMap [] v10 v11 x)
        (m := 0 + m * 2) (n := 0 + (m + 1) * 2) (k := 1) h1_lt
      have h1 := congrArg (fun l => l[1]?) hb
      rw [List.getElem?_eq_getElem (by simp [ωSequence.length_extract]; omega)] at h1
      have h2 : (if x m = 0 then v10 else v11).val[1]? = some (x m) := by
        rcases fin2_cases (x m) with hx | hx <;> simp [hx, v10, v11]
      rw [h2] at h1
      have h3 := Option.some.inj h1
      have hidx : 0 + m * 2 + 1 = 2 * m + 1 := by omega
      rw [hidx] at hget
      exact hget.symm.trans h3
    refine ⟨by simpa using heven 0, fun n => ⟨2 * n, by omega, heven n⟩, fun n => ?_⟩
    obtain ⟨m, hm, hxm⟩ := hx10.2.2 n
    exact ⟨2 * m + 1, by omega, by rw [hodd m, hxm]⟩
  have hL₂_cer : IsCoEventuallyRegCF L₂ ∧ InLambda L₂ :=
    languageH_mem_cerCF_inter_lambda_list [] hv_len hv_ne
  refine ⟨L₁, L₂, hL₁_sub, hL₂_sub, lemma_almost_disjoint.2.1, hL₂_cer.1,
    inLambda_card_continuum lemma_almost_disjoint.2.2.1,
    inLambda_card_continuum hL₂_cer.2, ?_, ?_⟩
  · rw [Partition.isHomogeneousFor_iff]
    intro s hs_card hs_sub
    rw [sec33Partition, Partition.mem_ofColoring_edges]
    refine ⟨hs_card, ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs_card
    have ha : a.1 ∈ languageN := hs_sub (by simp)
    have hb : b.1 ∈ languageN := hs_sub (by simp)
    have hfin : (support a.1 ∩ support b.1).Finite :=
      lemma_almost_disjoint.2.2.2 a.1 ha b.1 hb (fun h => hab (Subtype.ext h))
    have hex : ∃ x ∈ ({a, b} : Finset sec33Dom.toSet),
        ∃ y ∈ ({a, b} : Finset sec33Dom.toSet), x ≠ y ∧ sec33Rel x.1 y.1 :=
      ⟨a, by simp, b, by simp, hab, Or.inl hfin⟩
    change (if ∃ x ∈ ({a, b} : Finset sec33Dom.toSet),
        ∃ y ∈ ({a, b} : Finset sec33Dom.toSet), x ≠ y ∧
          sec33Rel x.1 y.1 then (0 : Fin 2) else 1) = 0
    simp only [hex, ↓reduceIte]
  · rw [Partition.isHomogeneousFor_iff]
    intro s hs_card hs_sub
    rw [sec33Partition, Partition.mem_ofColoring_edges]
    refine ⟨hs_card, ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs_card
    have ha : a.1 ∈ L₂ := hs_sub (by simp)
    have hb : b.1 ∈ L₂ := hs_sub (by simp)
    have hnot_ex : ¬ ∃ x ∈ ({a, b} : Finset sec33Dom.toSet),
        ∃ y ∈ ({a, b} : Finset sec33Dom.toSet), x ≠ y ∧ sec33Rel x.1 y.1 := by
      rintro ⟨p, hp, q, hq, hpq, hrel⟩
      have hp2 : p.1 ∈ L₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have hq2 : q.1 ∈ L₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      obtain ⟨x, hxN, hxEq⟩ := mem_languageH_iff.mp hp2
      obtain ⟨y, hyN, hyEq⟩ := mem_languageH_iff.mp hq2
      have hxy : x ≠ y := fun h => hpq (Subtype.ext (by rw [← hxEq, ← hyEq, h]))
      have hv10_len : v10.val.length = 2 := rfl
      have heven : ∀ z, ∀ m, chiMap [] v10 v11 z (2 * m) = 1 := fun z m => by
        have hb := chiMap_extract_block [] hv_len z m
        simp only [List.length_nil, hv10_len] at hb
        have h0 : 0 < (0 + (m + 1) * 2) - (0 + m * 2) := by omega
        have hget := ωSequence.get_extract (xs := chiMap [] v10 v11 z)
          (m := 0 + m * 2) (n := 0 + (m + 1) * 2) (k := 0) h0
        have h1 := congrArg (fun l => l[0]?) hb
        rw [List.getElem?_eq_getElem (by simp [ωSequence.length_extract])] at h1
        have h2 : (if z m = 0 then v10 else v11).val[0]? = some 1 := by split_ifs <;> rfl
        rw [h2] at h1
        have hidx : 0 + m * 2 + 0 = 2 * m := by omega
        rw [hidx] at hget
        exact hget.symm.trans (Option.some.inj h1)
      have hodd : ∀ z, ∀ m, chiMap [] v10 v11 z (2 * m + 1) = z m := fun z m => by
        have hb := chiMap_extract_block [] hv_len z m
        simp only [List.length_nil, hv10_len] at hb
        have h1_lt : 1 < (0 + (m + 1) * 2) - (0 + m * 2) := by omega
        have hget := ωSequence.get_extract (xs := chiMap [] v10 v11 z)
          (m := 0 + m * 2) (n := 0 + (m + 1) * 2) (k := 1) h1_lt
        have h1 := congrArg (fun l => l[1]?) hb
        rw [List.getElem?_eq_getElem (by simp [ωSequence.length_extract]; omega)] at h1
        have h2 : (if z m = 0 then v10 else v11).val[1]? = some (z m) := by
          rcases fin2_cases (z m) with hz | hz <;> simp [hz, v10, v11]
        rw [h2] at h1
        have hidx : 0 + m * 2 + 1 = 2 * m + 1 := by omega
        rw [hidx] at hget
        exact hget.symm.trans (Option.some.inj h1)
      rcases sec33Rel_iff.mp hrel with hfin | hue
      · have hinf : (support p.1 ∩ support q.1).Infinite := by
          refine Set.infinite_of_injective_forall_mem
            (f := fun m : ℕ => 2 * m) (fun a b h => by dsimp at h; omega) (fun m => ?_)
          rw [← hxEq, ← hyEq]
          exact ⟨mem_support.mpr (heven x m), mem_support.mpr (heven y m)⟩
        exact hinf hfin
      · obtain ⟨N, hN⟩ := ultimatelyEqual_iff.mp hue
        obtain ⟨hs1, _⟩ := languageN_support_sdiff_infinite hxN hyN hxy
        obtain ⟨m, hm, hm_gt⟩ := hs1.exists_gt N
        have hEq := hN (2 * m + 1) (by omega)
        rw [← hxEq, ← hyEq, hodd x m, hodd y m] at hEq
        have hxm : x m = 1 := mem_support.mp hm.1
        have hym : y m ≠ 1 := fun h => hm.2 (mem_support.mpr h)
        exact hym (hEq.symm.trans hxm)
    change (if ∃ x ∈ ({a, b} : Finset sec33Dom.toSet),
        ∃ y ∈ ({a, b} : Finset sec33Dom.toSet), x ≠ y ∧
          sec33Rel x.1 y.1 then (0 : Fin 2) else 1) = 1
    simp only [hnot_ex, ↓reduceIte]

/-- Core `LANG*` witness extraction for Section 3.3: any uncountable `H ∈ LANG*` contained in
`(1⁺0⁺)^ω` contains two pairs `x <_{lex} y` (`sec33Rel x y`) and `x' <_{lex} y'`
(`¬ sec33Rel x' y'`) plus an infinite strictly increasing chain strictly lex-greater than both
`y` and `y'`. -/
private theorem sec33_inLangStar_witnesses {H : ωLanguage (Fin 2)}
    (hsub : H ≤ sec33Dom) (hstar : InLangStar H) (hunc : ¬ H.toSet.Countable) :
    ∃ (x y x' y' : ωSequence (Fin 2)) (z : ℕ → ωSequence (Fin 2)),
      x ∈ H ∧ y ∈ H ∧ x' ∈ H ∧ y' ∈ H ∧ (∀ m, z m ∈ H) ∧
      omegaLexLT x y ∧ sec33Rel x y ∧
      omegaLexLT x' y' ∧ ¬ sec33Rel x' y' ∧
      (∀ m, omegaLexLT y (z m)) ∧ (∀ m, omegaLexLT y' (z m)) ∧
      (∀ m n, m < n → omegaLexLT (z m) (z n)) := by
  classical
  obtain ⟨n, U, V, rfl⟩ := inLangStar_iff.mp hstar
  -- Some `i : Fin n` has `(U i * omegaPow' (V i))` uncountable
  have hex_i : ∃ i : Fin n, ¬ (U i * omegaPow' (V i)).toSet.Countable := by
    by_contra hall; push Not at hall
    apply hunc
    have hEq : (⨆ i : Fin n, U i * omegaPow' (V i)).toSet =
        ⋃ i : Fin n, (U i * omegaPow' (V i)).toSet := by
      ext w
      change w ∈ ⨆ i : Fin n, U i * omegaPow' (V i) ↔ w ∈ ⋃ i : Fin n, (U i * omegaPow' (V i)).toSet
      rw [ωLanguage.mem_iSup, Set.mem_iUnion]
      rfl
    rw [hEq]; exact Set.countable_iUnion hall
  obtain ⟨i, hi_unc⟩ := hex_i
  have hmem_H : ∀ u ∈ U i, ∀ w ∈ omegaPow' (V i),
      u ++ω w ∈ ⨆ j : Fin n, U j * omegaPow' (V j) := fun u hu w hw =>
    ωLanguage.mem_iSup.mpr ⟨i, ωLanguage.mem_hmul.mpr ⟨u, hu, w, hw, rfl⟩⟩
  -- Since `U i` is countable, `omegaPow' (V i)` has at least two distinct elements, and `U i` is
  -- nonempty
  have hUi_ne : (U i : Set (List (Fin 2))).Nonempty := by
    by_contra hempty
    apply hi_unc
    have h0 : (U i * omegaPow' (V i)).toSet = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]
      intro hw; obtain ⟨u, hu, _, _, _⟩ := ωLanguage.mem_hmul.mp hw
      exact hempty ⟨u, hu⟩
    rw [h0]; exact Set.countable_empty
  obtain ⟨u, hu⟩ := hUi_ne
  have hVi_two : ∃ y₁ ∈ omegaPow' (V i), ∃ y₂ ∈ omegaPow' (V i), y₁ ≠ y₂ := by
    by_contra hsub1
    apply hi_unc
    have hsub_s : (omegaPow' (V i)).toSet.Subsingleton := fun y₁ hy₁ y₂ hy₂ => by
      by_contra hne; exact hsub1 ⟨y₁, hy₁, y₂, hy₂, hne⟩
    have himg : (U i * omegaPow' (V i)).toSet ⊆
        (fun p : List (Fin 2) × ωSequence (Fin 2) => p.1 ++ω p.2) ''
          ({ u : List (Fin 2) | u ∈ U i } ×ˢ (omegaPow' (V i)).toSet) := by
      intro w hw
      obtain ⟨p, hp, y, hy, rfl⟩ := ωLanguage.mem_hmul.mp hw
      exact ⟨(p, y), ⟨hp, hy⟩, rfl⟩
    exact ((Set.to_countable _).prod hsub_s.countable).image _ |>.mono himg
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := hVi_two
  obtain ⟨w₁, w₂, hw_len, hw_ne, hflat_mem⟩ :=
    omegaPow'_two_distinct_exists_pair hy₁ hy₂ hy_ne
  -- Order `v₁, v₂` so `v₁ <_{lex} v₂` at their first differing index `d < L`
  have hex_d : ∃ d : ℕ, ∃ hd : d < w₁.val.length,
      w₁.val[d]'hd ≠ w₂.val[d]'(by rw [← hw_len]; exact hd) := by
    by_contra hall; push Not at hall
    exact hw_ne (NonemptyWord.ext (List.ext_getElem hw_len fun k hk _ => hall k hk))
  let d := Nat.find hex_d
  have hd_spec := Nat.find_spec hex_d
  have hd_lt : d < w₁.val.length := hd_spec.1
  have hd_ne : w₁.val[d]'hd_lt ≠ w₂.val[d]'(by rw [← hw_len]; exact hd_lt) := hd_spec.2
  have hd_pref : ∀ j (hj : j < d),
      w₁.val[j]'(lt_trans hj hd_lt) = w₂.val[j]'(by rw [← hw_len]; exact lt_trans hj hd_lt) := by
    intro j hj; by_contra h; exact Nat.find_min hex_d hj ⟨lt_trans hj hd_lt, h⟩
  obtain ⟨v₁, v₂, hlen, hv_mem, hd_lt', hd_0, hd_1, hd_eq⟩ :
      ∃ (v₁ v₂ : NonemptyWord (Fin 2)) (hlen : v₁.val.length = v₂.val.length),
        (∀ seq : ωSequence (NonemptyWord (Fin 2)), (∀ m, seq m = v₁ ∨ seq m = v₂) →
          NonemptyWord.flatten seq ∈ omegaPow' (V i)) ∧
        ∃ hd : d < v₁.val.length,
          v₁.val[d]'hd = 0 ∧ v₂.val[d]'(by rw [← hlen]; exact hd) = 1 ∧
          ∀ j (hj : j < d),
            v₁.val[j]'(lt_trans hj hd) =
              v₂.val[j]'(by rw [← hlen]; exact lt_trans hj hd) := by
    rcases fin2_cases (w₁.val[d]'hd_lt) with h0 | h1 <;>
      rcases fin2_cases (w₂.val[d]'(by rw [← hw_len]; exact hd_lt)) with h0' | h1'
    · exact absurd (h0.trans h0'.symm) hd_ne
    · exact ⟨w₁, w₂, hw_len, hflat_mem, hd_lt, h0, h1', hd_pref⟩
    · exact ⟨w₂, w₁, hw_len.symm, fun seq hseq => hflat_mem seq fun m => (hseq m).symm,
        hw_len ▸ hd_lt, h0', h1, fun j hj => (hd_pref j hj).symm⟩
    · exact absurd (h1.trans h1'.symm) hd_ne
  set L := v₁.val.length
  have hL_pos : 0 < L := v₁.val_length_pos
  -- Helper: indexing into `u ++ω flatten (seq)` when all `seq m` have length `L`
  have hlen_if : ∀ (c : Bool), (if c then v₂ else v₁).val.length = L := fun c => by
    cases c <;> simp [L, hlen]
  have hmkWord : ∀ (b : ℕ → Bool),
      u ++ω NonemptyWord.flatten (ωSequence.mk fun m => if b m then v₂ else v₁) ∈
        ⨆ j : Fin n, U j * omegaPow' (V j) := fun b =>
    hmem_H u hu _ (hv_mem _ fun m => by
      cases h : b m <;> simp [h])
  have hget_word : ∀ (b : ℕ → Bool) (m r : ℕ) (hr : r < L),
      (u ++ω NonemptyWord.flatten (ωSequence.mk fun k => if b k then v₂ else v₁))
        (u.length + m * L + r) =
      (if b m then v₂ else v₁).val[r]'(by rw [hlen_if]; exact hr) := by
    intro b m r hr
    let seq : ωSequence (NonemptyWord (Fin 2)) := ωSequence.mk fun k => if b k then v₂ else v₁
    have hcum : ∀ k, NonemptyWord.cumLen seq k = k * L := by
      intro k; induction k with
      | zero => simp [NonemptyWord.cumLen_zero]
      | succ k ih =>
        rw [NonemptyWord.cumLen_succ, ih, Nat.succ_mul]
        congr 1; exact hlen_if (b k)
    have hrm : r < (seq m).val.length := by
      change r < (if b m then v₂ else v₁).val.length; rw [hlen_if]; exact hr
    rw [show u.length + m * L + r = u.length + (m * L + r) by omega,
      ωSequence.get_append_right (m * L + r) u, ← hcum m,
      NonemptyWord.flatten_get_add seq m r hrm]
    rfl
  have hlex_cmp : ∀ (b₁ b₂ : ℕ → Bool) (m : ℕ),
      (∀ k < m, b₁ k = b₂ k) → b₁ m = false → b₂ m = true →
      omegaLexLT
        (u ++ω NonemptyWord.flatten (ωSequence.mk fun k => if b₁ k then v₂ else v₁))
        (u ++ω NonemptyWord.flatten (ωSequence.mk fun k => if b₂ k then v₂ else v₁)) := by
    intro b₁ b₂ m hpref hbm1 hbm2
    rw [omegaLexLT_iff]
    refine ⟨u.length + m * L + d, fun j hj => ?_, ?_⟩
    · by_cases hju : j < u.length
      · rw [ωSequence.get_append_left _ _ _ hju, ωSequence.get_append_left _ _ _ hju]
      · set off := j - u.length
        set blk := off / L
        set rem := off % L
        have hrem : rem < L := Nat.mod_lt _ hL_pos
        have hdm : blk * L + rem = off := by rw [Nat.mul_comm]; exact Nat.div_add_mod off L
        have hj_eq : j = u.length + blk * L + rem := by omega
        rw [hj_eq, hget_word b₁ blk rem hrem, hget_word b₂ blk rem hrem]
        by_cases hbm : blk < m
        · simp only [hpref blk hbm]
        · have hblk_eq : blk = m := by
            have hle : blk * L ≤ off := Nat.div_mul_le_self _ _
            have hlt : blk < m + 1 := by
              by_contra hge; push Not at hge
              have h1 : (m + 1) * L ≤ blk * L := Nat.mul_le_mul_right L hge
              rw [Nat.succ_mul] at h1; omega
            omega
          have hrem_d : rem < d := by rw [hblk_eq] at hj_eq; omega
          simp only [hblk_eq, hbm1, hbm2, Bool.false_eq_true, ↓reduceIte]
          exact hd_eq rem hrem_d
    · rw [hget_word b₁ m d hd_lt', hget_word b₂ m d hd_lt']
      simp only [hbm1, hbm2, Bool.false_eq_true, ↓reduceIte]
      rw [hd_0, hd_1]; decide
  -- Check that `v₁` contains a `1` (since `u v₁^ω ∈ H ≤ (1⁺0⁺)^ω`)
  have hv₁_has1 : ∃ idx : ℕ, ∃ hidx : idx < L, v₁.val[idx]'hidx = 1 := by
    have hmem1 : u ++ω NonemptyWord.flatten (ωSequence.mk fun _ => if false then v₂ else v₁) ∈
        sec33Dom := hsub (hmkWord fun _ => false)
    have hinf1 := (mem_omegaPow'_onePlusZeroPlus_iff.mp hmem1).2.1 u.length
    obtain ⟨pos, hpos_ge, hpos_1⟩ := hinf1
    set off := pos - u.length
    set blk := off / L
    set rem := off % L
    have hrem : rem < L := Nat.mod_lt _ hL_pos
    have hdm : blk * L + rem = off := by rw [Nat.mul_comm]; exact Nat.div_add_mod off L
    have hpos_eq : pos = u.length + blk * L + rem := by omega
    rw [hpos_eq, hget_word (fun _ => false) blk rem hrem] at hpos_1
    exact ⟨rem, hrem, by simpa using hpos_1⟩
  obtain ⟨idx₁, hidx₁, hv₁_at⟩ := hv₁_has1
  -- Define our witnesses:
  -- `x = u v₁^ω`, `y = u v₁ v₂ v₁^ω` (`E₁`-pair),
  -- `x' = u v₁^ω`, `y' = u (v₁ v₂)^ω` (`E₂`-pair),
  -- `z m = u v₂^{m+1} v₁^ω` (`y < z 0`, `y' < z 0`, `z m < z n`).
  let bx : ℕ → Bool := fun _ => false
  let by1 : ℕ → Bool := fun k => decide (k = 1)
  let by2 : ℕ → Bool := fun k => decide (k % 2 = 1)
  let bz : ℕ → ℕ → Bool := fun m k => decide (k ≤ m)
  let mk : (ℕ → Bool) → ωSequence (Fin 2) := fun b =>
    u ++ω NonemptyWord.flatten (ωSequence.mk fun k => if b k then v₂ else v₁)
  refine ⟨mk bx, mk by1, mk bx, mk by2, fun m => mk (bz m),
    hmkWord bx, hmkWord by1, hmkWord bx, hmkWord by2, fun m => hmkWord (bz m),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlex_cmp bx by1 1 (fun k hk => by simp [bx, by1]; omega) rfl rfl
  · right
    rw [ultimatelyEqual_iff]
    refine ⟨u.length + 2 * L, fun j hj => ?_⟩
    set off := j - u.length
    set blk := off / L
    set rem := off % L
    have hrem : rem < L := Nat.mod_lt _ hL_pos
    have hdm : blk * L + rem = off := by rw [Nat.mul_comm]; exact Nat.div_add_mod off L
    have hj_eq : j = u.length + blk * L + rem := by omega
    have hblk2 : 2 ≤ blk := by
      by_contra hlt; push Not at hlt
      have h1 : blk * L ≤ 1 * L := Nat.mul_le_mul_right L (by omega)
      omega
    rw [hj_eq, hget_word bx blk rem hrem, hget_word by1 blk rem hrem]
    simp [bx, by1, show blk ≠ 1 by omega]
  · exact hlex_cmp bx by2 1 (fun k hk => by simp [bx, by2]; omega) rfl rfl
  · rintro (hfin | hue)
    · have hinf : (support (mk bx) ∩ support (mk by2)).Infinite := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun m : ℕ => u.length + (2 * m) * L + idx₁)
          (fun m₁ m₂ h => by
            dsimp only at h
            have : (2 * m₁) * L = (2 * m₂) * L := by omega
            have := Nat.eq_of_mul_eq_mul_right hL_pos this; omega)
          (fun m => ?_)
        have h1 : mk bx (u.length + (2 * m) * L + idx₁) = 1 := by
          rw [hget_word bx (2 * m) idx₁ hidx₁]; simpa [bx] using hv₁_at
        have h2 : mk by2 (u.length + (2 * m) * L + idx₁) = 1 := by
          rw [hget_word by2 (2 * m) idx₁ hidx₁]
          simpa [by2, show (2 * m) % 2 = 0 by omega] using hv₁_at
        exact ⟨mem_support.mpr h1, mem_support.mpr h2⟩
      exact hinf hfin
    · obtain ⟨N, hN⟩ := ultimatelyEqual_iff.mp hue
      let m := N + 1
      have hEq := hN (u.length + (2 * m + 1) * L + d) (by
        have h1 : 2 * m + 1 ≤ (2 * m + 1) * L := Nat.le_mul_of_pos_right _ hL_pos
        omega)
      rw [hget_word bx (2 * m + 1) d hd_lt', hget_word by2 (2 * m + 1) d hd_lt'] at hEq
      simp only [bx, by2, show (2 * m + 1) % 2 = 1 by omega, decide_true, Bool.false_eq_true,
        ↓reduceIte] at hEq
      rw [hd_0, hd_1] at hEq; exact absurd hEq (by decide)
  · intro m
    exact hlex_cmp by1 (bz m) 0 (fun _ h => by omega) rfl (by simp [bz])
  · intro m
    exact hlex_cmp by2 (bz m) 0 (fun _ h => by omega) rfl (by simp [bz])
  · intro m₁ m₂ hm
    exact hlex_cmp (bz m₁) (bz m₂) (m₁ + 1)
      (fun k hk => by simp [bz, show k ≤ m₁ by omega, show k ≤ m₂ by omega])
      (by simp [bz]) (by simp [bz]; omega)

/-- Unnumbered Lemma (`main.tex:939-942`):
No uncountable `H ∈ LANG*` contained in `L = (1⁺0⁺)^ω` is homogeneous in the Section 3.3
`(2, 2)`-partition `sec33Partition`. -/
theorem not_homogeneous_of_inLangStar {H : ωLanguage (Fin 2)}
    (hsub : H ≤ sec33Dom) (hstar : InLangStar H) (hunc : ℵ₀ < #(H.toSet)) :
    ¬ sec33Partition.IsHomogeneous { x : sec33Dom.toSet | x.1 ∈ H } := by
  classical
  have hH_unc : ¬ H.toSet.Countable := fun hc =>
    not_lt_of_ge (Cardinal.le_aleph0_iff_set_countable.mpr hc) hunc
  obtain ⟨x, y, x', y', _, hxH, hyH, hx'H, hy'H, _, hxy_lt, hxy_rel, hx'y'_lt, hx'y'_nrel,
    _, _, _⟩ := sec33_inLangStar_witnesses hsub hstar hH_unc
  intro hhom
  obtain ⟨i, hi⟩ := Partition.isHomogeneous_iff.mp hhom
  rw [Partition.isHomogeneousFor_iff] at hi
  have hne1 : (⟨x, hsub hxH⟩ : sec33Dom.toSet) ≠ ⟨y, hsub hyH⟩ := fun h => by
    have h' : x = y := congrArg Subtype.val h; rw [h'] at hxy_lt
    rw [omegaLexLT_iff] at hxy_lt; obtain ⟨_, _, h''⟩ := hxy_lt; exact lt_irrefl _ h''
  have hne2 : (⟨x', hsub hx'H⟩ : sec33Dom.toSet) ≠ ⟨y', hsub hy'H⟩ := fun h => by
    have h' : x' = y' := congrArg Subtype.val h; rw [h'] at hx'y'_lt
    rw [omegaLexLT_iff] at hx'y'_lt; obtain ⟨_, _, h''⟩ := hx'y'_lt; exact lt_irrefl _ h''
  have h1 := hi {⟨x, hsub hxH⟩, ⟨y, hsub hyH⟩} (Finset.card_pair hne1) (by
    intro w hw; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> assumption)
  have h2 := hi {⟨x', hsub hx'H⟩, ⟨y', hsub hy'H⟩} (Finset.card_pair hne2) (by
    intro w hw; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> assumption)
  rw [sec33Partition, Partition.mem_ofColoring_edges] at h1 h2
  have hex1 : ∃ a ∈ ({⟨x, hsub hxH⟩, ⟨y, hsub hyH⟩} : Finset sec33Dom.toSet),
      ∃ b ∈ ({⟨x, hsub hxH⟩, ⟨y, hsub hyH⟩} : Finset sec33Dom.toSet), a ≠ b ∧ sec33Rel a.1 b.1 :=
    ⟨⟨x, hsub hxH⟩, by simp, ⟨y, hsub hyH⟩, by simp, hne1, hxy_rel⟩
  have hnot2 : ¬ ∃ a ∈ ({⟨x', hsub hx'H⟩, ⟨y', hsub hy'H⟩} : Finset sec33Dom.toSet),
      ∃ b ∈ ({⟨x', hsub hx'H⟩, ⟨y', hsub hy'H⟩} : Finset sec33Dom.toSet),
      a ≠ b ∧ sec33Rel a.1 b.1 := by
    rintro ⟨a, ha, b, hb, hab, hrel⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hx'y'_nrel hrel
    · exact hx'y'_nrel (by
        rcases sec33Rel_iff.mp hrel with hfin | hue
        · exact Or.inl (by rwa [Set.inter_comm])
        · exact Or.inr ((ultimatelyEqual_equivalence _).symm hue))
    · exact hab rfl
  have hi0 : (0 : Fin 2) = i := by
    have h1' := h1.2
    simp only [hex1, ↓reduceIte] at h1'
    exact h1'
  have hi1 : (1 : Fin 2) = i := by
    have h2' := h2.2
    simp only [hnot2, ↓reduceIte] at h2'
    exact h2'
  exact absurd (hi0.trans hi1.symm) (by decide)

/-- Theorem `T-complexity` (strong form for `LANG*`, `main.tex:978-986`):
For all `k, ℓ ≥ 2` and `λ > ℵ₀`, we have `(𝔠, ωiA) ↛ (λ, LANG*)^k_ℓ`. -/
theorem theorem_complexity_langStar {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ)
    {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) :
    ¬ InjOmegaAutoPartitionArrow 𝔠 μ (fun _ _ _ H => InLangStar H) k ℓ := by
  classical
  intro harrow
  rw [injOmegaAutoPartitionArrow_iff] at harrow
  let V := sec33Dom.toSet
  -- Color a `k`-subset `s ⊆ sec33Dom` by `0` if its two lex-least elements satisfy `sec33Rel`
  let least2Rel : Finset V → Prop := fun s =>
    ∃ (e : Fin k ≃ s),
      (∀ i j : Fin k, i < j → omegaLexLT (e i).1.1 (e j).1.1) ∧
      sec33Rel (e ⟨0, by omega⟩).1.1 (e ⟨1, by omega⟩).1.1
  let c : Finset V → Fin ℓ := fun s =>
    if least2Rel s then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let G : Partition V k ℓ := Partition.ofColoring c
  have hG_edges : ∀ (i : Fin ℓ) (s : Finset V), s ∈ G.edges i ↔ s.card = k ∧ c s = i :=
    fun i s => Partition.mem_ofColoring_edges c i s
  have hV_card : #V = 𝔠 := by
    apply le_antisymm
    · calc #V ≤ #(ωSequence (Fin 2)) := Cardinal.mk_subtype_le _
        _ = 𝔠 := mk_omegaSequence_fin2
    · rw [← inLambda_card_continuum lemma_almost_disjoint.2.2.1]
      exact Cardinal.mk_le_mk_of_subset lemma_almost_disjoint.1
  have hV_ne : Nonempty V :=
    Cardinal.mk_ne_zero_iff.mp (by rw [hV_card]; exact ne_of_gt Cardinal.continuum_pos)
  let fallback : V := Classical.arbitrary V
  let idMap : ωSequence (Fin 2) → V := fun x => if hx : x ∈ sec33Dom then ⟨x, hx⟩ else fallback
  have hidMap : ∀ x (hx : x ∈ sec33Dom), (idMap x).1 = x := fun x hx => by simp [idMap, hx]
  have hid_eq : IsOmegaAutomaticBinRel fun x y => x ∈ sec33Dom ∧ y ∈ sec33Dom ∧
    idMap x = idMap y := by
    have hEq : (fun x y => x ∈ sec33Dom ∧ y ∈ sec33Dom ∧ idMap x = idMap y) =
        (fun x y => (x ∈ sec33Dom ∧ y ∈ sec33Dom) ∧ x = y) := by
      funext x y; apply propext
      constructor
      · rintro ⟨hx, hy, h⟩
        exact ⟨⟨hx, hy⟩, by simpa [idMap, hx, hy] using congrArg Subtype.val h⟩
      · rintro ⟨⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy, rfl⟩
    rw [hEq]
    exact (isOmegaAutomaticBinRel_prod sec33Dom_regular sec33Dom_regular).and
      (eq_isOmegaAutomatic (Fin 2))
  have hid_edge : ∀ i : Fin ℓ,
      IsOmegaAutomaticRel
        { xs : Fin k → ωSequence (Fin 2) | (∀ j, xs j ∈ sec33Dom) ∧
          ∃ s ∈ G.edges i, (↑s : Set V) = Set.range fun j => idMap (xs j) } := by
    intro i
    by_cases hi2 : 2 ≤ i.1
    · rw [isOmegaAutomaticRel_iff]
      have hempty : convolve '' { xs : Fin k → ωSequence (Fin 2) | (∀ j, xs j ∈ sec33Dom) ∧
          ∃ s ∈ G.edges i, (↑s : Set V) = Set.range fun j => idMap (xs j) } = ∅ := by
        ext z; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro xs ⟨_, s, hs, _⟩ _
        have hc := ((hG_edges i s).mp hs).2
        dsimp only [c] at hc
        split_ifs at hc <;> (have := congrArg Fin.val hc; dsimp at this; omega)
      rw [hempty]; exact ωLanguage.IsRegular.bot
    · have his01 : i.1 = 0 ∨ i.1 = 1 := by omega
      let flag : Bool := decide (i.1 = 0)
      have hunconv : ∀ (z : ωSequence (Fin k → Fin 2)) (idx : Fin k) (t : ℕ),
          unconvolve z idx t = z t idx := fun z idx t => by
        rw [← convolve_apply (unconvolve z) t idx, convolve_unconvolve]
      have hdom_all : (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
          ∀ j : Fin k, unconvolve z j ∈ sec33Dom }).IsRegular := by
        have hEq : ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
            ∀ j : Fin k, unconvolve z j ∈ sec33Dom } =
            (⨆ j ∈ (Set.univ : Set (Fin k)),
              (ωLanguage.ofSet (ωSequence.map (fun a : Fin k → Fin 2 => a j) ⁻¹'
                sec33Dom.toSet))ᶜ)ᶜ := by
          apply ωLanguage.mem_ext; intro z
          simp only [ωLanguage.mem_compl, ωLanguage.mem_iSup, not_exists, not_not, Set.mem_univ,
            forall_true_left]
          have hmap_eq : ∀ j : Fin k, z.map (fun a : Fin k → Fin 2 => a j) = unconvolve z j :=
            fun j => by apply ωSequence.ext; intro t; rw [ωSequence.get_map, hunconv]
          change (∀ j : Fin k, unconvolve z j ∈ sec33Dom) ↔
            ∀ j : Fin k, z.map (fun a : Fin k → Fin 2 => a j) ∈ sec33Dom
          constructor <;> intro h j
          · rw [hmap_eq j]; exact h j
          · rw [← hmap_eq j]; exact h j
        rw [hEq]
        exact isRegular_compl (ωLanguage.IsRegular.iSup fun j _ =>
          isRegular_compl (isRegular_preimage (fun a : Fin k → Fin 2 => a j) sec33Dom_regular))
      have hord_reg : ∀ σ : Equiv.Perm (Fin k),
          (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
            (∀ j : Fin k, unconvolve z j ∈ sec33Dom) ∧
            (∀ j : Fin (k - 1),
              omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                (unconvolve z (σ ⟨j.1 + 1, by omega⟩))) ∧
            (if flag then
              sec33Rel (unconvolve z (σ ⟨0, by omega⟩)) (unconvolve z (σ ⟨1, by omega⟩))
            else
              ¬ sec33Rel (unconvolve z (σ ⟨0, by omega⟩)) (unconvolve z (σ ⟨1,
                by omega⟩))) }).IsRegular := by
        intro σ
        have hlex_j : ∀ j : Fin (k - 1),
            (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
              omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                (unconvolve z (σ ⟨j.1 + 1, by omega⟩)) }).IsRegular := fun j => by
          let proj : (Fin k → Fin 2) → Fin 2 × Fin 2 :=
            fun a => (a (σ ⟨j.1, by omega⟩), a (σ ⟨j.1 + 1, by omega⟩))
          have hreg := isRegular_preimage proj
            ((isOmegaAutomaticBinRel_iff).mp (omegaLexLT_isOmegaAutomatic (Fin 2)))
          convert hreg using 1
          apply ωLanguage.mem_ext; intro z
          have hf : (z.map proj).map Prod.fst = unconvolve z (σ ⟨j.1, by omega⟩) := by
            apply ωSequence.ext; intro t; rw [ωSequence.get_map, ωSequence.get_map, hunconv]
          have hs : (z.map proj).map Prod.snd = unconvolve z (σ ⟨j.1 + 1, by omega⟩) := by
            apply ωSequence.ext; intro t; rw [ωSequence.get_map, ωSequence.get_map, hunconv]
          change omegaLexLT _ _ ↔ omegaLexLT ((z.map proj).map Prod.fst) ((z.map proj).map Prod.snd)
          rw [hf, hs]
        have hlex_all : (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
            ∀ j : Fin (k - 1),
              omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                (unconvolve z (σ ⟨j.1 + 1, by omega⟩)) }).IsRegular := by
          have hEq : ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
              ∀ j : Fin (k - 1),
                omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                  (unconvolve z (σ ⟨j.1 + 1, by omega⟩)) } =
              (⨆ j ∈ (Set.univ : Set (Fin (k - 1))),
                (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
                  omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                    (unconvolve z (σ ⟨j.1 + 1, by omega⟩)) })ᶜ)ᶜ := by
            apply ωLanguage.mem_ext; intro z
            simp only [ωLanguage.mem_compl, ωLanguage.mem_iSup, not_exists, not_not, Set.mem_univ,
              forall_true_left]
            rfl
          rw [hEq]
          exact isRegular_compl (ωLanguage.IsRegular.iSup fun j _ => isRegular_compl (hlex_j j))
        have hrel01 : (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
            if flag then
              sec33Rel (unconvolve z (σ ⟨0, by omega⟩)) (unconvolve z (σ ⟨1, by omega⟩))
            else
              ¬ sec33Rel (unconvolve z (σ ⟨0, by omega⟩)) (unconvolve z (σ ⟨1,
                by omega⟩)) }).IsRegular := by
          let proj : (Fin k → Fin 2) → Fin 2 × Fin 2 :=
            fun a => (a (σ ⟨0, by omega⟩), a (σ ⟨1, by omega⟩))
          have hbin : IsOmegaAutomaticBinRel
              (fun x y => if flag then sec33Rel x y else ¬ sec33Rel x y) := by
            cases flag
            · simpa using sec33Rel_isOmegaAutomatic.not
            · simpa using sec33Rel_isOmegaAutomatic
          have hreg := isRegular_preimage proj ((isOmegaAutomaticBinRel_iff).mp hbin)
          convert hreg using 1
          apply ωLanguage.mem_ext; intro z
          have hf : (z.map proj).map Prod.fst = unconvolve z (σ ⟨0, by omega⟩) := by
            apply ωSequence.ext; intro t; rw [ωSequence.get_map, ωSequence.get_map, hunconv]
          have hs : (z.map proj).map Prod.snd = unconvolve z (σ ⟨1, by omega⟩) := by
            apply ωSequence.ext; intro t; rw [ωSequence.get_map, ωSequence.get_map, hunconv]
          change (if flag then sec33Rel _ _ else ¬ sec33Rel _ _) ↔
            (if flag then sec33Rel ((z.map proj).map Prod.fst) ((z.map proj).map Prod.snd)
              else ¬ sec33Rel ((z.map proj).map Prod.fst) ((z.map proj).map Prod.snd))
          rw [hf, hs]
        exact hdom_all.inf (hlex_all.inf hrel01)
      rw [isOmegaAutomaticRel_iff]
      have hreg_u : (⨆ σ ∈ (Set.univ : Set (Equiv.Perm (Fin k))),
          ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
            (∀ j : Fin k, unconvolve z j ∈ sec33Dom) ∧
            (∀ j : Fin (k - 1),
              omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                (unconvolve z (σ ⟨j.1 + 1, by omega⟩))) ∧
            (if flag then
              sec33Rel (unconvolve z (σ ⟨0, by omega⟩)) (unconvolve z (σ ⟨1, by omega⟩))
            else
              ¬ sec33Rel (unconvolve z (σ ⟨0, by omega⟩)) (unconvolve z (σ ⟨1,
                by omega⟩))) }).IsRegular :=
        ωLanguage.IsRegular.iSup fun σ _ => hord_reg σ
      convert hreg_u using 1
      apply ωLanguage.mem_ext; intro z
      rw [ωLanguage.mem_iSup]
      have hadj_mono : ∀ (g : Fin k → ωSequence (Fin 2)),
          (∀ j : Fin (k - 1), omegaLexLT (g ⟨j.1, by omega⟩) (g ⟨j.1 + 1, by omega⟩)) →
          ∀ a b : Fin k, a < b → omegaLexLT (g a) (g b) := by
        intro g hadj a b hab
        have hsm : StrictMono (fun t : Fin k => OmegaLex.mk (g t)) := by
          intro p q hpq
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hpq
          induction d generalizing p q with
          | zero =>
            have hq : q = ⟨p.1 + 1, by omega⟩ := Fin.ext (by omega)
            rw [hq]; exact OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp (hadj ⟨p.1, by omega⟩))
          | succ d ih =>
            have hmid : (⟨p.1 + 1, by omega⟩ : Fin k) < q := by change p.1 + 1 < q.1; omega
            exact lt_trans (OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp (hadj ⟨p.1, by omega⟩)))
              (ih (p := ⟨p.1 + 1, by omega⟩) (q := q) hmid (by change q.1 = p.1 + 1 + d + 1; omega))
        exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp (hsm hab))
      have huniq_sub : ∀ (s : Finset V) (e₁ e₂ : Fin k ≃ s),
          (∀ a b : Fin k, a < b → omegaLexLT (e₁ a).1.1 (e₁ b).1.1) →
          (∀ a b : Fin k, a < b → omegaLexLT (e₂ a).1.1 (e₂ b).1.1) →
          e₁ = e₂ := by
        intro s e₁ e₂ h₁ h₂
        let sVal : Finset (ωSequence (Fin 2)) := s.image Subtype.val
        let liftEquiv : (Fin k ≃ s) → (Fin k ≃ sVal) := fun e =>
          { toFun := fun t => ⟨(e t).1.1, Finset.mem_image_of_mem Subtype.val (e t).2⟩
            invFun := fun a => e.symm ⟨⟨a.1, by
              obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp a.2; exact hEq ▸ v.2⟩, by
              obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp a.2
              exact (show v = (⟨a.1, _⟩ : V) from Subtype.ext hEq) ▸ hv⟩
            left_inv := fun t => by simp
            right_inv := fun a => by apply Subtype.ext; simp }
        have hEq := fin_strictMono_bijective_unique (liftEquiv e₁) (liftEquiv e₂) h₁ h₂
        exact Equiv.ext fun t => Subtype.ext (Subtype.ext (congrArg (fun f => (f t).1) hEq))
      constructor
      · rintro ⟨xs, ⟨hdom_xs, s, hs, hrange⟩, rfl⟩
        obtain ⟨hs_card, hcs⟩ := (hG_edges i s).mp hs
        let sVal : Finset (ωSequence (Fin 2)) := s.image Subtype.val
        have hsVal_card : sVal.card = k := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, hs_card]
        obtain ⟨eVal, heVal_mono⟩ := exists_omegaLex_sorted_equiv sVal hsVal_card
        let e : Fin k ≃ s :=
          { toFun := fun t => ⟨⟨(eVal t).1, by
              obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp (eVal t).2; exact hEq ▸ v.2⟩, by
              obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp (eVal t).2
              exact (show v = (⟨(eVal t).1, _⟩ : V) from Subtype.ext hEq) ▸ hv⟩
            invFun := fun a => eVal.symm ⟨a.1.1, Finset.mem_image_of_mem Subtype.val a.2⟩
            left_inv := fun t => by simp
            right_inv := fun a => by apply Subtype.ext; apply Subtype.ext; simp }
        have he_mono : ∀ a b : Fin k, a < b → omegaLexLT (e a).1.1 (e b).1.1 := heVal_mono
        have hxs_surj : ∀ a : s, ∃ j : Fin k, idMap (xs j) = a.1 := fun a => by
          have ha : a.1 ∈ Set.range (fun j => idMap (xs j)) := by rw [← hrange]; exact a.2
          exact ha
        let σfun : Fin k → Fin k := fun t => (hxs_surj (e t)).choose
        have hσ_spec : ∀ t, xs (σfun t) = (e t).1.1 := fun t => by
          have := (hxs_surj (e t)).choose_spec
          rw [← hidMap (xs (σfun t)) (hdom_xs _), this]
        have hσ_inj : Function.Injective σfun := fun t₁ t₂ h =>
          e.injective (Subtype.ext (Subtype.ext (by rw [← hσ_spec t₁, ← hσ_spec t₂, h])))
        let σ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
        refine ⟨σ, ?_⟩
        rw [ωLanguage.mem_iSup]
        refine ⟨Set.mem_univ σ, fun j => by rw [unconvolve_convolve]; exact hdom_xs j, ?_, ?_⟩
        · intro j
          rw [unconvolve_convolve, show σ ⟨j.1, by omega⟩ = σfun ⟨j.1, by omega⟩ from rfl,
            show σ ⟨j.1 + 1, by omega⟩ = σfun ⟨j.1 + 1, by omega⟩ from rfl, hσ_spec, hσ_spec]
          exact he_mono _ _ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
        · have hσ0 : unconvolve (convolve xs) (σ ⟨0, by omega⟩) = (e ⟨0, by omega⟩).1.1 := by
            rw [unconvolve_convolve]; exact hσ_spec _
          have hσ1 : unconvolve (convolve xs) (σ ⟨1, by omega⟩) = (e ⟨1, by omega⟩).1.1 := by
            rw [unconvolve_convolve]; exact hσ_spec _
          rw [hσ0, hσ1]
          have hl2_iff : least2Rel s ↔ sec33Rel (e ⟨0, by omega⟩).1.1 (e ⟨1, by omega⟩).1.1 := by
            constructor
            · rintro ⟨e', he'_mono, hrel'⟩
              have hee' : e' = e := huniq_sub s e' e he'_mono he_mono
              rwa [hee'] at hrel'
            · intro hrel; exact ⟨e, he_mono, hrel⟩
          rcases his01 with hi0 | hi1
          · have hfl : flag = true := decide_eq_true hi0
            simp only [hfl, ↓reduceIte]
            rw [← hl2_iff]
            by_contra hnot
            simp only [c, hnot, ↓reduceIte] at hcs
            have := congrArg Fin.val hcs; dsimp at this; omega
          · have hfl : flag = false := decide_eq_false (by omega)
            simp only [hfl, Bool.false_eq_true, ↓reduceIte]
            rw [← hl2_iff]
            intro hl2
            simp only [c, hl2, ↓reduceIte] at hcs
            have := congrArg Fin.val hcs; dsimp at this; omega
      · rintro ⟨σ, hσ⟩
        rw [ωLanguage.mem_iSup] at hσ
        obtain ⟨_, hdom_z, hadj, hrel⟩ := hσ
        let xs := unconvolve z
        have hmono : ∀ a b : Fin k, a < b → omegaLexLT (xs (σ a)) (xs (σ b)) :=
          hadj_mono (fun t => xs (σ t)) hadj
        have hxs_inj : Function.Injective xs := by
          intro a b hEq
          by_contra hne
          have hne' : σ.symm a ≠ σ.symm b := fun h => hne (σ.symm.injective h)
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · have h := hmono _ _ hlt; simp only [Equiv.apply_symm_apply, hEq] at h
            rw [omegaLexLT_iff] at h; obtain ⟨_, _, h'⟩ := h; exact lt_irrefl _ h'
          · have h := hmono _ _ hlt; simp only [Equiv.apply_symm_apply, hEq] at h
            rw [omegaLexLT_iff] at h; obtain ⟨_, _, h'⟩ := h; exact lt_irrefl _ h'
        have hid_inj : Function.Injective (fun j => idMap (xs j)) := fun a b hEq => by
          have h' := congrArg Subtype.val hEq
          rw [hidMap (xs a) (hdom_z a), hidMap (xs b) (hdom_z b)] at h'
          exact hxs_inj h'
        let s : Finset V := Finset.univ.image fun j => idMap (xs j)
        have hs_card : s.card = k := by
          rw [Finset.card_image_of_injective _ hid_inj, Finset.card_fin]
        let e : Fin k ≃ s :=
          Equiv.ofBijective
            (fun t => ⟨idMap (xs (σ t)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
            ⟨fun a b h => σ.injective (hid_inj (congrArg Subtype.val h)),
             fun ⟨v, hv⟩ => by
               obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
               exact ⟨σ.symm j, Subtype.ext (by simp)⟩⟩
        have he_val : ∀ t, (e t).1.1 = xs (σ t) := fun t => hidMap (xs (σ t)) (hdom_z (σ t))
        refine ⟨xs, ⟨hdom_z, s, (hG_edges i s).mpr ⟨hs_card, ?_⟩, by ext v; simp [s]⟩,
          convolve_unconvolve z⟩
        have hl2_iff : least2Rel s ↔ sec33Rel (xs (σ ⟨0, by omega⟩)) (xs (σ ⟨1, by omega⟩)) := by
          constructor
          · rintro ⟨e', he'_mono, hrel'⟩
            have hee' : e' = e :=
              huniq_sub s e' e he'_mono fun a b hab => by rw [he_val, he_val]; exact hmono a b hab
            rw [hee', he_val, he_val] at hrel'
            exact hrel'
          · intro hrel0
            exact ⟨e, fun a b hab => by rw [he_val, he_val]; exact hmono a b hab,
              by rw [he_val, he_val]; exact hrel0⟩
        rcases his01 with hi0 | hi1
        · have hfl : flag = true := decide_eq_true hi0
          simp only [hfl, ↓reduceIte] at hrel
          simp only [c, hl2_iff.mpr hrel, ↓reduceIte]
          exact Fin.ext hi0.symm
        · have hfl : flag = false := decide_eq_false (by omega)
          simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hrel
          have hnot : ¬ least2Rel s := fun hl => hrel (hl2_iff.mp hl)
          simp only [c, hnot, ↓reduceIte]
          exact Fin.ext hi1.symm
  let P : OmegaAutomaticPresentation (Fin 2) G :=
    ⟨sec33Dom, sec33Dom_regular, idMap,
      fun v => ⟨v.1, v.2, Subtype.ext (hidMap v.1 v.2)⟩, hid_eq, hid_edge⟩
  have hP_inj : P.IsInjective :=
    OmegaAutomaticPresentation.isInjective_iff.mpr fun x hx y hy hEq => by
      have := congrArg Subtype.val hEq
      rwa [hidMap x hx, hidMap y hy] at this
  obtain ⟨H, hH_sub, hH_star, hH_hom, hH_card⟩ := harrow V G (Fin 2) P hP_inj hV_card
  have hH_unc : ¬ H.toSet.Countable := by
    intro hc
    have hle : #(idMap '' H.toSet) ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr (hc.image idMap)
    exact not_lt_of_ge (hH_card ▸ hle) hμ
  obtain ⟨x, y, x', y', z, hxH, hyH, hx'H, hy'H, hzH, hxy_lt, hxy_rel, hx'y'_lt, hx'y'_nrel,
    hyz_lt, hy'z_lt, hz_mono⟩ := sec33_inLangStar_witnesses hH_sub hH_star hH_unc
  -- Build two `k`-subsets of `idMap '' H` with lex-least pairs `(x, y)` and `(x', y')`
  have hbuild_k : ∀ a b : ωSequence (Fin 2), a ∈ H → b ∈ H → omegaLexLT a b →
      (∀ m, omegaLexLT b (z m)) →
      ∃ s : Finset V, s.card = k ∧ (↑s : Set V) ⊆ idMap '' H.toSet ∧
        (least2Rel s ↔ sec33Rel a b) := by
    intro a b haH hbH hab_lt hbz_lt
    let seq : Fin k → ωSequence (Fin 2) := fun t =>
      if t.1 = 0 then a else if t.1 = 1 then b else z (t.1 - 2)
    have hseq_H : ∀ t, seq t ∈ H := fun t => by
      dsimp only [seq]; split_ifs
      · exact haH
      · exact hbH
      · exact hzH _
    have hseq_mono : ∀ p q : Fin k, p < q → omegaLexLT (seq p) (seq q) := by
      intro p q hpq
      have hlt : p.1 < q.1 := hpq
      have h0 : ∀ t : Fin k, t.1 = 0 → seq t = a := fun t ht => by simp [seq, ht]
      have h1 : ∀ t : Fin k, t.1 = 1 → seq t = b := fun t ht => by simp [seq, ht]
      have h2 : ∀ t : Fin k, 2 ≤ t.1 → seq t = z (t.1 - 2) := fun t ht => by
        have ht0 : t.1 ≠ 0 := by omega
        have ht1 : t.1 ≠ 1 := by omega
        simp [seq, ht0, ht1]
      have hp : p.1 = 0 ∨ p.1 = 1 ∨ 2 ≤ p.1 := by omega
      have hq : q.1 = 0 ∨ q.1 = 1 ∨ 2 ≤ q.1 := by omega
      rcases hp with hp0 | hp1 | hp2 <;> rcases hq with hq0 | hq1 | hq2
      all_goals try omega
      · rw [h0 p hp0, h1 q hq1]; exact hab_lt
      · rw [h0 p hp0, h2 q hq2]
        exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp
          (lt_trans (OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp hab_lt))
            (OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp (hbz_lt _)))))
      · rw [h1 p hp1, h2 q hq2]; exact hbz_lt _
      · rw [h2 p hp2, h2 q hq2]; exact hz_mono _ _ (by omega)
    have hid_seq_inj : Function.Injective (fun t => idMap (seq t)) := fun p q hEq => by
      by_contra hne
      have hseq_eq : seq p = seq q := by
        have := congrArg Subtype.val hEq
        rwa [hidMap _ (hH_sub (hseq_H p)), hidMap _ (hH_sub (hseq_H q))] at this
      rcases lt_or_gt_of_ne hne with h | h
      · have hlt := hseq_mono p q h; rw [hseq_eq, omegaLexLT_iff] at hlt
        obtain ⟨_, _, h'⟩ := hlt; exact lt_irrefl _ h'
      · have hlt := hseq_mono q p h; rw [hseq_eq, omegaLexLT_iff] at hlt
        obtain ⟨_, _, h'⟩ := hlt; exact lt_irrefl _ h'
    let s : Finset V := Finset.univ.image fun t => idMap (seq t)
    have hs_card : s.card = k := by
      rw [Finset.card_image_of_injective _ hid_seq_inj, Finset.card_fin]
    have hs_sub : (↑s : Set V) ⊆ idMap '' H.toSet := by
      intro v hv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨seq t, hseq_H t, rfl⟩
    let e : Fin k ≃ s :=
      Equiv.ofBijective (fun t => ⟨idMap (seq t), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        ⟨fun p q h => hid_seq_inj (congrArg Subtype.val h),
         fun ⟨v, hv⟩ => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨t, rfl⟩⟩
    have he_val : ∀ t, (e t).1.1 = seq t := fun t => hidMap (seq t) (hH_sub (hseq_H t))
    refine ⟨s, hs_card, hs_sub, ?_⟩
    constructor
    · rintro ⟨e', he'_mono, hrel'⟩
      let sVal : Finset (ωSequence (Fin 2)) := s.image Subtype.val
      let liftEquiv : (Fin k ≃ s) → (Fin k ≃ sVal) := fun f =>
        { toFun := fun t => ⟨(f t).1.1, Finset.mem_image_of_mem Subtype.val (f t).2⟩
          invFun := fun w => f.symm ⟨⟨w.1, by
            obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp w.2; exact hEq ▸ v.2⟩, by
            obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp w.2
            exact (show v = (⟨w.1, _⟩ : V) from Subtype.ext hEq) ▸ hv⟩
          left_inv := fun t => by simp
          right_inv := fun w => by apply Subtype.ext; simp }
      have hEq := fin_strictMono_bijective_unique (liftEquiv e') (liftEquiv e)
        he'_mono (fun p q hpq => by
          change omegaLexLT (e p).1.1 (e q).1.1
          rw [he_val, he_val]
          exact hseq_mono p q hpq)
      have he_eq : ∀ t, (e' t).1.1 = seq t := fun t =>
        (congrArg (fun f => (f t).1) hEq).trans (he_val t)
      rw [he_eq, he_eq] at hrel'
      simpa [seq] using hrel'
    · intro hrel
      exact ⟨e, fun p q hpq => by rw [he_val, he_val]; exact hseq_mono p q hpq,
        by rw [he_val, he_val]; simpa [seq] using hrel⟩
  obtain ⟨s₁, hs₁_card, hs₁_sub, hs₁_rel⟩ := hbuild_k x y hxH hyH hxy_lt hyz_lt
  obtain ⟨s₂, hs₂_card, hs₂_sub, hs₂_rel⟩ := hbuild_k x' y' hx'H hy'H hx'y'_lt hy'z_lt
  obtain ⟨col, hcol⟩ := Partition.isHomogeneous_iff.mp hH_hom
  rw [Partition.isHomogeneousFor_iff] at hcol
  have hc₁ := ((hG_edges col s₁).mp (hcol s₁ hs₁_card hs₁_sub)).2
  have hc₂ := ((hG_edges col s₂).mp (hcol s₂ hs₂_card hs₂_sub)).2
  have hl1 : least2Rel s₁ := hs₁_rel.mpr hxy_rel
  have hl2 : ¬ least2Rel s₂ := fun h => hx'y'_nrel (hs₂_rel.mp h)
  simp only [c, hl1, ↓reduceIte] at hc₁
  simp only [c, hl2, ↓reduceIte] at hc₂
  have := congrArg Fin.val (hc₁.trans hc₂.symm)
  dsimp at this; omega

/-- Theorem `T-complexity` (`main.tex:982-986`):
For all `k, ℓ ≥ 2` and `λ > ℵ₀`, we have
`(𝔠, ωiA) ↛ (λ, ωCF)^k_ℓ` and `(𝔠, ωiA) ↛ (λ, ωREG)^k_ℓ`. -/
theorem theorem_complexity {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ)
    {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) :
    ¬ InjOmegaAutoPartitionArrow 𝔠 μ (fun _ _ _ H => IsOmegaCF H) k ℓ ∧
    ¬ InjOmegaAutoPartitionArrow 𝔠 μ (fun _ _ _ H => H.IsRegular) k ℓ := by
  constructor
  · intro hCF
    apply theorem_complexity_langStar hk hℓ hμ
    rw [injOmegaAutoPartitionArrow_iff] at hCF ⊢
    intro V G Γ _ _ P hP hV
    obtain ⟨H, hsub, hH, hhom, hcard⟩ := hCF V G Γ P hP hV
    exact ⟨H, hsub, isOmegaCF_inLangStar hH, hhom, hcard⟩
  · intro hReg
    apply theorem_complexity_langStar hk hℓ hμ
    rw [injOmegaAutoPartitionArrow_iff] at hReg ⊢
    intro V G Γ _ _ P hP hV
    obtain ⟨H, hsub, hH, hhom, hcard⟩ := hReg V G Γ P hP hV
    exact ⟨H, hsub, isRegular_inLangStar hH, hhom, hcard⟩

end Papers.arxiv_0912_2625
