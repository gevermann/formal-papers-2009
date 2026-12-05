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
public import Papers.arxiv_0912_2625.AlmostDisjoint
public import Papers.arxiv_0912_2625.UncountableRamsey
public import Papers.arxiv_0912_2625.CountableAutomatic
public import Papers.arxiv_0912_2625.OrdinalAutomatic
import Mathlib.Order.Antichain
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# ω-Automatic Partial Orders and Scattered Linear Orders (Section 2.3)

This module formalizes Section 2.3 (`main.tex:746-814`) of Dietrich Kuske,
*"Is Ramsey's theorem ω-automatic?"* (`arXiv:0912.2625`):

## Main results

- `omegaAutomatic_partialOrder_uncountable`: Corollary 1 (`main.tex:757-764`): every `ω`-automatic
  partial order of cardinality `≥ ℵ₁` embeds either `(ℝ, ≤)` or an antichain of cardinality `𝔠`.
- `scattered_omegaAutomatic_linearOrder_countable`: Corollary 2, part 1 (`main.tex:797`): every
  scattered `ω`-automatic linear order is countable (`#V ≤ ℵ₀`).
- `scattered_linearOrder_omegaAutomatic_iff_automatic`: Corollary 2, bullet 1 (`main.tex:800-801`):
  a scattered linear order is `ω`-automatic if and only if it is automatic.
- `ordinal_isOmegaAutomatic_iff_lt_omega_pow_omega`: Corollary 2, bullet 2 (`main.tex:802-803`):
  an ordinal `α` is `ω`-automatic if and only if `α < ω ^ ω`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Set
open scoped Cardinal

/-! ### Corollary 1: Uncountable ω-automatic partial orders -/

/-- Corollary 1 (`main.tex:757-764`):
If `(V, ≤)` is an `ω`-automatic partial order with `|V| ≥ ℵ₁`, then either `(ℝ, ≤)` embeds into
`(V, ≤)` or `(V, ≤)` contains an antichain of cardinality `𝔠`. -/
theorem omegaAutomatic_partialOrder_uncountable {V : Type} [PartialOrder V]
    (hV_auto : IsOmegaAutomaticPartialOrder V) (hV_unc : Cardinal.aleph 1 ≤ #V) :
    Nonempty (ℝ ↪o V) ∨ ∃ A : Set V, IsAntichain (· ≤ ·) A ∧ #A = 𝔠 := by
  classical
  obtain ⟨Γ, hfinΓ, ⟨P⟩⟩ := isOmegaAutomaticPartialOrder_iff.mp hV_auto
  obtain ⟨nΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin Γ
  let : LinearOrder Γ := LinearOrder.lift' eΓ eΓ.injective
  have hV_card : #V = 𝔠 :=
    uncountable_omegaAutomatic_card_continuum P.dom_regular P.map P.map_surjective P.eq_automatic
      hV_unc
  let L := P.dom
  have hL_ne : Nonempty L.toSet := by
    have hV_ne : Nonempty V := by
      by_contra h
      have : IsEmpty V := not_nonempty_iff.mp h
      have h0 : #V = 0 := Cardinal.mk_eq_zero V
      rw [h0] at hV_card
      exact Cardinal.continuum_ne_zero hV_card.symm
    obtain ⟨v₀⟩ := hV_ne
    obtain ⟨x₀, hx₀, _⟩ := P.map_surjective v₀
    exact ⟨⟨x₀, hx₀⟩⟩
  -- Define the `(2, 4)`-partition `G = (L, E_0, E_1, E_2, E_3)` from the proof of Corollary 1
  let E : Fin 4 → Set (Finset L.toSet) := fun i =>
    match i.1 with
    | 0 => { s | s.card = 2 ∧ ∀ x ∈ s, ∀ y ∈ s, P.map x.1 = P.map y.1 }
    | 1 => { s | s.card = 2 ∧
        ∃ x ∈ s, ∃ y ∈ s, omegaLexLT x.1 y.1 ∧ P.map x.1 < P.map y.1 }
    | 2 => { s | s.card = 2 ∧
        ∃ x ∈ s, ∃ y ∈ s, omegaLexLT x.1 y.1 ∧ P.map y.1 < P.map x.1 }
    | _ => { s | s.card = 2 ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ P.map x.1 ≤ P.map y.1 }
  have hE_card : ∀ i s, s ∈ E i → s.card = 2 := fun i s hs => by
    fin_cases i <;> exact hs.1
  have hE_pair_unique : ∀ {x y : L.toSet}, omegaLexLT x.1 y.1 →
      ∀ a ∈ ({x, y} : Finset L.toSet), ∀ b ∈ ({x, y} : Finset L.toSet),
        omegaLexLT a.1 b.1 → a = x ∧ b = y := by
    intro x y hxy a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd ((OmegaLex.lt_iff (x := ⟨b.1⟩) (y := ⟨b.1⟩)).mpr (omegaLexLT_iff.mp hab))
        (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (((OmegaLex.lt_iff (x := ⟨b.1⟩) (y := ⟨a.1⟩)).mpr (omegaLexLT_iff.mp hxy)).trans
        ((OmegaLex.lt_iff (x := ⟨a.1⟩) (y := ⟨b.1⟩)).mpr (omegaLexLT_iff.mp hab))) (lt_irrefl _)
    · exact absurd ((OmegaLex.lt_iff (x := ⟨b.1⟩) (y := ⟨b.1⟩)).mpr (omegaLexLT_iff.mp hab))
        (lt_irrefl _)
  have hE_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro s hsi hsj
    obtain ⟨x, y, hxy_ne, rfl⟩ := Finset.card_eq_two.mp (hE_card i s hsi)
    have htrich : omegaLexLT x.1 y.1 ∨ omegaLexLT y.1 x.1 := by
      rcases lt_trichotomy (OmegaLex.mk x.1) (OmegaLex.mk y.1) with h1 | h2 | h3
      · exact Or.inl (omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp h1))
      · exact absurd (Subtype.ext (congrArg OmegaLex.val h2)) hxy_ne
      · exact Or.inr (omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp h3))
    wlog hlex : omegaLexLT x.1 y.1 generalizing x y
    · exact this y x (Ne.symm hxy_ne) (by rwa [Finset.pair_comm]) (by rwa [Finset.pair_comm])
        (htrich.symm) (htrich.resolve_left hlex)
    have h0 : {x, y} ∈ E 0 → P.map x.1 = P.map y.1 := fun h => h.2 x (by simp) y (by simp)
    have h1 : {x, y} ∈ E 1 → P.map x.1 < P.map y.1 := fun ⟨_, a, ha, b, hb, hab, hlt⟩ => by
      obtain ⟨rfl, rfl⟩ := hE_pair_unique hlex a ha b hb hab; exact hlt
    have h2 : {x, y} ∈ E 2 → P.map y.1 < P.map x.1 := fun ⟨_, a, ha, b, hb, hab, hlt⟩ => by
      obtain ⟨rfl, rfl⟩ := hE_pair_unique hlex a ha b hb hab; exact hlt
    have h3 : {x, y} ∈ E 3 → ¬ P.map x.1 ≤ P.map y.1 ∧ ¬ P.map y.1 ≤ P.map x.1 := fun h =>
      ⟨h.2 x (by simp) y (by simp) hxy_ne, h.2 y (by simp) x (by simp) (Ne.symm hxy_ne)⟩
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | exact ne_of_lt (h1 hsj) (h0 hsi)
      | exact ne_of_gt (h2 hsj) (h0 hsi)
      | exact (h3 hsj).1 (le_of_eq (h0 hsi))
      | exact ne_of_lt (h1 hsi) (h0 hsj)
      | exact lt_asymm (h1 hsi) (h2 hsj)
      | exact (h3 hsj).1 (le_of_lt (h1 hsi))
      | exact ne_of_gt (h2 hsi) (h0 hsj)
      | exact lt_asymm (h2 hsi) (h1 hsj)
      | exact (h3 hsj).2 (le_of_lt (h2 hsi))
      | exact (h3 hsi).1 (le_of_eq (h0 hsj))
      | exact (h3 hsi).1 (le_of_lt (h1 hsj))
      | exact (h3 hsi).2 (le_of_lt (h2 hsj))
  have hE_cov : ∀ s : Finset L.toSet, s.card = 2 → ∃ i : Fin 4, s ∈ E i := by
    intro s hs
    obtain ⟨x, y, hxy_ne, rfl⟩ := Finset.card_eq_two.mp hs
    have htrich : omegaLexLT x.1 y.1 ∨ omegaLexLT y.1 x.1 := by
      rcases lt_trichotomy (OmegaLex.mk x.1) (OmegaLex.mk y.1) with h1 | h2 | h3
      · exact Or.inl (omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp h1))
      · exact absurd (Subtype.ext (congrArg OmegaLex.val h2)) hxy_ne
      · exact Or.inr (omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp h3))
    wlog hlex : omegaLexLT x.1 y.1 generalizing x y
    · obtain ⟨i, hi⟩ := this y x (Ne.symm hxy_ne) (Finset.card_pair (Ne.symm hxy_ne))
        htrich.symm (htrich.resolve_left hlex)
      exact ⟨i, by rwa [Finset.pair_comm]⟩
    by_cases heq : P.map x.1 = P.map y.1
    · refine ⟨0, Finset.card_pair hxy_ne, fun a ha b hb => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [heq]
    · by_cases hle1 : P.map x.1 ≤ P.map y.1
      · exact ⟨1, Finset.card_pair hxy_ne, x, by simp, y, by simp, hlex, lt_of_le_of_ne hle1 heq⟩
      · by_cases hle2 : P.map y.1 ≤ P.map x.1
        · exact ⟨2, Finset.card_pair hxy_ne, x, by simp, y, by simp, hlex,
            lt_of_le_of_ne hle2 (Ne.symm heq)⟩
        · refine ⟨3, Finset.card_pair hxy_ne, fun a ha b hb hab => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hle1
          · exact hle2
          · exact absurd rfl hab
  let G : Partition L.toSet 2 (1 + 3) := ⟨E, hE_card, hE_disj, hE_cov⟩
  -- Build the injective `ω`-automatic presentation `P_L` of `G` with domain `L` and map `id`
  let fallback : L.toSet := Classical.choice hL_ne
  let mapL : ωSequence Γ → L.toSet := fun z => if hz : z ∈ L then ⟨z, hz⟩ else fallback
  have hmapL : ∀ z (hz : z ∈ L), (mapL z).1 = z := fun z hz => by simp [mapL, hz]
  have hP_L_eq : IsOmegaAutomaticBinRel (fun x y => x ∈ L ∧ y ∈ L ∧ mapL x = mapL y) := by
    have hEq : (fun x y => x ∈ L ∧ y ∈ L ∧ mapL x = mapL y) =
        (fun x y => (x ∈ L ∧ y ∈ L) ∧ x = y) := by
      funext x y; apply propext
      constructor
      · rintro ⟨hx, hy, hm⟩
        have := congrArg Subtype.val hm; rw [hmapL x hx, hmapL y hy] at this
        exact ⟨⟨hx, hy⟩, this⟩
      · rintro ⟨⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy, rfl⟩
    rw [hEq]
    exact (isOmegaAutomaticBinRel_prod P.dom_regular P.dom_regular).and (eq_isOmegaAutomatic Γ)
  have hP_L_edge : ∀ i : Fin (1 + 3),
      IsOmegaAutomaticRel
        { xs : Fin 2 → ωSequence Γ | (∀ j, xs j ∈ L) ∧
          ∃ s ∈ G.edges i, (↑s : Set L.toSet) = Set.range (fun j => mapL (xs j)) } := by
    intro i
    -- Reduce to binary relation `R_i (xs 0) (xs 1)` via `isOmegaAutomaticRel_fin2_of_bin`
    have hbin : ∀ (R : ωSequence Γ → ωSequence Γ → Prop),
        IsOmegaAutomaticBinRel R →
        (∀ x y : ωSequence Γ, R x y ↔
          x ∈ L ∧ y ∈ L ∧ ∃ s ∈ G.edges i, (↑s : Set L.toSet) = {mapL x, mapL y}) →
        IsOmegaAutomaticRel
          { xs : Fin 2 → ωSequence Γ | (∀ j, xs j ∈ L) ∧
            ∃ s ∈ G.edges i, (↑s : Set L.toSet) = Set.range (fun j => mapL (xs j)) } := by
      intro R hR hRiff
      have hEqSet : { xs : Fin 2 → ωSequence Γ | (∀ j, xs j ∈ L) ∧
            ∃ s ∈ G.edges i, (↑s : Set L.toSet) = Set.range (fun j => mapL (xs j)) } =
          { xs : Fin 2 → ωSequence Γ | R (xs 0) (xs 1) } := by
        ext xs
        change ((∀ j, xs j ∈ L) ∧
            ∃ s ∈ G.edges i, (↑s : Set L.toSet) = Set.range (fun j => mapL (xs j))) ↔
          R (xs 0) (xs 1)
        rw [hRiff (xs 0) (xs 1)]
        have hrng : Set.range (fun j : Fin 2 => mapL (xs j)) = {mapL (xs 0), mapL (xs 1)} := by
          ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨j, hj⟩ => by fin_cases j <;> [left; right] <;> exact hj.symm,
                 fun h => h.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)⟩
        rw [hrng]
        constructor
        · rintro ⟨hmem, s, hs, hEq⟩; exact ⟨hmem 0, hmem 1, s, hs, hEq⟩
        · rintro ⟨h0, h1, s, hs, hEq⟩
          exact ⟨fun j => by fin_cases j <;> assumption, s, hs, hEq⟩
      rw [hEqSet]; exact isOmegaAutomaticRel_fin2_of_bin hR
    have hpair_set : ∀ (x y : ωSequence Γ) (hx : x ∈ L) (hy : y ∈ L) (s : Finset L.toSet),
        (↑s : Set L.toSet) = {mapL x, mapL y} ↔ s = {⟨x, hx⟩, ⟨y, hy⟩} := by
      intro x y hx hy s
      have hmx : mapL x = ⟨x, hx⟩ := Subtype.ext (hmapL x hx)
      have hmy : mapL y = ⟨y, hy⟩ := Subtype.ext (hmapL y hy)
      rw [hmx, hmy]
      constructor
      · intro h; apply Finset.coe_injective; simpa using h
      · intro h; subst h; simp
    have hlt_auto : IsOmegaAutomaticBinRel
        (fun x y => x ∈ L ∧ y ∈ L ∧ P.map x < P.map y) := by
      have hEq : (fun x y => x ∈ L ∧ y ∈ L ∧ P.map x < P.map y) =
          (fun x y => (x ∈ L ∧ y ∈ L ∧ P.map x ≤ P.map y) ∧
            ¬ (x ∈ L ∧ y ∈ L ∧ P.map x = P.map y)) := by
        funext x y; apply propext
        exact ⟨fun ⟨hx, hy, hlt⟩ => ⟨⟨hx, hy, le_of_lt hlt⟩, fun h => ne_of_lt hlt h.2.2⟩,
               fun ⟨⟨hx, hy, hle⟩, hne⟩ =>
                 ⟨hx, hy, lt_of_le_of_ne hle fun h => hne ⟨hx, hy, h⟩⟩⟩
      rw [hEq]; exact P.le_automatic.and P.eq_automatic.not
    fin_cases i
    · refine hbin (fun x y => (x ∈ L ∧ y ∈ L ∧ P.map x = P.map y) ∧ ¬ x = y)
        (P.eq_automatic.and (eq_isOmegaAutomatic Γ).not) fun x y => ?_
      constructor
      · rintro ⟨⟨hx, hy, hmap⟩, hne⟩
        refine ⟨hx, hy, {⟨x, hx⟩, ⟨y, hy⟩}, ?_, (hpair_set x y hx hy _).mpr rfl⟩
        refine ⟨Finset.card_pair (fun h => hne (congrArg Subtype.val h)), fun a ha b hb => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hmap]
      · rintro ⟨hx, hy, s, hs, hEq⟩
        have hs_eq := (hpair_set x y hx hy s).mp hEq
        subst hs_eq
        have hne : x ≠ y := by
          intro h; subst h
          have hc : ({⟨x, hx⟩, ⟨x, hx⟩} : Finset L.toSet).card = 1 := by simp
          have hc2 := hs.1; omega
        exact ⟨⟨hx, hy, hs.2 ⟨x, hx⟩ (by simp) ⟨y, hy⟩ (by simp)⟩, hne⟩
    · let R1 : ωSequence Γ → ωSequence Γ → Prop := fun x y =>
        ((x ∈ L ∧ y ∈ L ∧ P.map x < P.map y) ∧ omegaLexLT x y) ∨
        ((y ∈ L ∧ x ∈ L ∧ P.map y < P.map x) ∧ omegaLexLT y x)
      refine hbin R1 ((hlt_auto.and (omegaLexLT_isOmegaAutomatic Γ)).or
        ((hlt_auto.swap).and (omegaLexLT_isOmegaAutomatic Γ).swap)) fun x y => ?_
      constructor
      · rintro (⟨⟨hx, hy, hlt⟩, hlex⟩ | ⟨⟨hy, hx, hlt⟩, hlex⟩)
        · have hne : (⟨x, hx⟩ : L.toSet) ≠ ⟨y, hy⟩ := fun h => by
            have hxy : x = y := congrArg Subtype.val h; subst hxy; exact lt_irrefl _ hlt
          exact ⟨hx, hy, {⟨x, hx⟩, ⟨y, hy⟩},
            ⟨Finset.card_pair hne, ⟨x, hx⟩, by simp, ⟨y, hy⟩, by simp, hlex, hlt⟩,
            (hpair_set x y hx hy _).mpr rfl⟩
        · have hne : (⟨x, hx⟩ : L.toSet) ≠ ⟨y, hy⟩ := fun h => by
            have hxy : x = y := congrArg Subtype.val h; subst hxy; exact lt_irrefl _ hlt
          exact ⟨hx, hy, {⟨x, hx⟩, ⟨y, hy⟩},
            ⟨Finset.card_pair hne, ⟨y, hy⟩, by simp, ⟨x, hx⟩, by simp, hlex, hlt⟩,
            (hpair_set x y hx hy _).mpr rfl⟩
      · rintro ⟨hx, hy, s, ⟨_, a, ha, b, hb, hlex, hlt⟩, hEq⟩
        have hs_eq := (hpair_set x y hx hy s).mp hEq
        subst hs_eq
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · exact Or.inl ⟨⟨hx, hy, hlt⟩, hlex⟩
        · exact Or.inr ⟨⟨hy, hx, hlt⟩, hlex⟩
        · exact absurd hlt (lt_irrefl _)
    · let R2 : ωSequence Γ → ωSequence Γ → Prop := fun x y =>
        ((y ∈ L ∧ x ∈ L ∧ P.map y < P.map x) ∧ omegaLexLT x y) ∨
        ((x ∈ L ∧ y ∈ L ∧ P.map x < P.map y) ∧ omegaLexLT y x)
      refine hbin R2 (((hlt_auto.swap).and (omegaLexLT_isOmegaAutomatic Γ)).or
        (hlt_auto.and (omegaLexLT_isOmegaAutomatic Γ).swap)) fun x y => ?_
      constructor
      · rintro (⟨⟨hy, hx, hlt⟩, hlex⟩ | ⟨⟨hx, hy, hlt⟩, hlex⟩)
        · have hne : (⟨x, hx⟩ : L.toSet) ≠ ⟨y, hy⟩ := fun h => by
            have hxy : x = y := congrArg Subtype.val h; subst hxy; exact lt_irrefl _ hlt
          exact ⟨hx, hy, {⟨x, hx⟩, ⟨y, hy⟩},
            ⟨Finset.card_pair hne, ⟨x, hx⟩, by simp, ⟨y, hy⟩, by simp, hlex, hlt⟩,
            (hpair_set x y hx hy _).mpr rfl⟩
        · have hne : (⟨x, hx⟩ : L.toSet) ≠ ⟨y, hy⟩ := fun h => by
            have hxy : x = y := congrArg Subtype.val h; subst hxy; exact lt_irrefl _ hlt
          exact ⟨hx, hy, {⟨x, hx⟩, ⟨y, hy⟩},
            ⟨Finset.card_pair hne, ⟨y, hy⟩, by simp, ⟨x, hx⟩, by simp, hlex, hlt⟩,
            (hpair_set x y hx hy _).mpr rfl⟩
      · rintro ⟨hx, hy, s, ⟨_, a, ha, b, hb, hlex, hlt⟩, hEq⟩
        have hs_eq := (hpair_set x y hx hy s).mp hEq
        subst hs_eq
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · exact Or.inl ⟨⟨hy, hx, hlt⟩, hlex⟩
        · exact Or.inr ⟨⟨hx, hy, hlt⟩, hlex⟩
        · exact absurd hlt (lt_irrefl _)
    · let R3 : ωSequence Γ → ωSequence Γ → Prop := fun x y =>
        (x ∈ L ∧ y ∈ L) ∧
        (¬ (x ∈ L ∧ y ∈ L ∧ P.map x ≤ P.map y) ∧ ¬ (y ∈ L ∧ x ∈ L ∧ P.map y ≤ P.map x))
      refine hbin R3 ((isOmegaAutomaticBinRel_prod P.dom_regular P.dom_regular).and
        (P.le_automatic.not.and P.le_automatic.swap.not)) fun x y => ?_
      constructor
      · rintro ⟨⟨hx, hy⟩, hn1, hn2⟩
        have hne : (⟨x, hx⟩ : L.toSet) ≠ ⟨y, hy⟩ := fun h => by
          have hxy : x = y := congrArg Subtype.val h; subst hxy
          exact hn1 ⟨hx, hy, le_rfl⟩
        refine ⟨hx, hy, {⟨x, hx⟩, ⟨y, hy⟩}, ⟨Finset.card_pair hne, fun a ha b hb hab => ?_⟩,
          (hpair_set x y hx hy _).mpr rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact fun hle => hn1 ⟨hx, hy, hle⟩
        · exact fun hle => hn2 ⟨hy, hx, hle⟩
        · exact absurd rfl hab
      · rintro ⟨hx, hy, s, ⟨hcard, hinc⟩, hEq⟩
        have hs_eq := (hpair_set x y hx hy s).mp hEq
        subst hs_eq
        have hne : (⟨x, hx⟩ : L.toSet) ≠ ⟨y, hy⟩ := by
          intro h; rw [h] at hcard; simp at hcard
        exact ⟨⟨hx, hy⟩,
          fun h => hinc ⟨x, hx⟩ (by simp) ⟨y, hy⟩ (by simp) hne h.2.2,
          fun h => hinc ⟨y, hy⟩ (by simp) ⟨x, hx⟩ (by simp) (Ne.symm hne) h.2.2⟩
  let P_L : OmegaAutomaticPresentation Γ G :=
    { dom := L
      dom_regular := P.dom_regular
      map := mapL
      map_surjective := fun x => ⟨x.1, x.2, Subtype.ext (hmapL x.1 x.2)⟩
      eq_automatic := hP_L_eq
      edge_automatic := hP_L_edge }
  -- Equivalence relation `Rapprox x y ↔ P.map x = P.map y` on `L` has `𝔠` classes
  let Rapprox : L.toSet → L.toSet → Prop := fun x y => P.map x.1 = P.map y.1
  have hRapprox_equiv : Equivalence Rapprox :=
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have hRapprox_def : ∀ x y : L.toSet,
      Rapprox x y ↔ x = y ∨ ∃ s ∈ G.edges 0, x ∈ s ∧ y ∈ s := by
    intro x y
    constructor
    · intro hEq
      by_cases hxy : x = y
      · exact Or.inl hxy
      · refine Or.inr ⟨{x, y}, ⟨Finset.card_pair hxy, fun a ha b hb => ?_⟩, by simp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact hEq
        · exact hEq.symm
        · rfl
    · rintro (rfl | ⟨s, hs, hx, hy⟩)
      · rfl
      · exact hs.2 x hx y hy
  have hcard_quot : #(Quotient (Setoid.mk Rapprox hRapprox_equiv)) = 𝔠 := by
    let eQuot : Quotient (Setoid.mk Rapprox hRapprox_equiv) ≃ V :=
      Equiv.ofBijective (Quotient.lift (fun x : L.toSet => P.map x.1) (fun _ _ h => h))
        ⟨fun q₁ q₂ h => by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
          obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
          exact Quotient.sound h,
         fun v => by
          obtain ⟨x, hx, hmap⟩ := P.map_surjective v
          exact ⟨Quotient.mk _ ⟨x, hx⟩, hmap⟩⟩
    rw [Cardinal.mk_congr eQuot, hV_card]
  obtain ⟨u, v, w, i, hlen, hne, hi_pos, hH_sub, hH_hom⟩ :=
    prop_ramsey G P_L rfl hmapL Rapprox hRapprox_def hRapprox_equiv hcard_quot
  rw [Partition.isHomogeneousFor_iff] at hH_hom
  obtain ⟨eR⟩ := inLambda_iff.mp (lemma_H u v w hlen hne).2
  have hpair_in : ∀ r₁ r₂ : ℝ, r₁ < r₂ →
      ({⟨(eR r₁).1.val, hH_sub (eR r₁).2⟩, ⟨(eR r₂).1.val, hH_sub (eR r₂).2⟩} :
        Finset L.toSet) ∈ G.edges i := by
    intro r₁ r₂ hlt
    have hlex : (eR r₁).1 < (eR r₂).1 := eR.strictMono hlt
    have hne_pair : (⟨(eR r₁).1.val, hH_sub (eR r₁).2⟩ : L.toSet) ≠
        ⟨(eR r₂).1.val, hH_sub (eR r₂).2⟩ := fun h =>
      ne_of_lt hlex (OmegaLex.ext (congrArg Subtype.val h))
    refine hH_hom _ (Finset.card_pair hne_pair) ?_
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (eR r₁).2
    · exact (eR r₂).2
  have hi_cases : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
  rcases hi_cases with hi1 | hi2 | hi3
  · have hi_eq : i = 1 := Fin.ext hi1
    subst hi_eq
    left
    refine ⟨OrderEmbedding.ofStrictMono (fun r : ℝ => P.map (eR r).1.val) fun r₁ r₂ hlt => ?_⟩
    have hmem := hpair_in r₁ r₂ hlt
    have hlex : omegaLexLT (eR r₁).1.val (eR r₂).1.val :=
      omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp (eR.strictMono hlt))
    obtain ⟨_, a, ha, b, hb, hab, hltV⟩ := hmem
    obtain ⟨rfl, rfl⟩ := hE_pair_unique hlex a ha b hb hab
    exact hltV
  · have hi_eq : i = 2 := Fin.ext hi2
    subst hi_eq
    left
    refine ⟨OrderEmbedding.ofStrictMono (fun r : ℝ => P.map (eR (-r)).1.val) fun r₁ r₂ hlt => ?_⟩
    have hneg : -r₂ < -r₁ := neg_lt_neg hlt
    have hmem := hpair_in (-r₂) (-r₁) hneg
    have hlex : omegaLexLT (eR (-r₂)).1.val (eR (-r₁)).1.val :=
      omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp (eR.strictMono hneg))
    obtain ⟨_, a, ha, b, hb, hab, hltV⟩ := hmem
    obtain ⟨rfl, rfl⟩ := hE_pair_unique hlex a ha b hb hab
    exact hltV
  · have hi_eq : i = 3 := Fin.ext hi3
    subst hi_eq
    right
    let f : ℝ → V := fun r => P.map (eR r).1.val
    have hnot_le : ∀ r₁ r₂ : ℝ, r₁ ≠ r₂ → ¬ f r₁ ≤ f r₂ := by
      intro r₁ r₂ hne_r
      rcases lt_or_gt_of_ne hne_r with hlt | hgt
      · have hmem := hpair_in r₁ r₂ hlt
        have hne_p : (⟨(eR r₁).1.val, hH_sub (eR r₁).2⟩ : L.toSet) ≠
            ⟨(eR r₂).1.val, hH_sub (eR r₂).2⟩ := fun h =>
          ne_of_lt (eR.strictMono hlt) (Subtype.ext (OmegaLex.ext (congrArg Subtype.val h)))
        exact hmem.2 _ (by simp) _ (by simp) hne_p
      · have hmem := hpair_in r₂ r₁ hgt
        have hne_p : (⟨(eR r₁).1.val, hH_sub (eR r₁).2⟩ : L.toSet) ≠
            ⟨(eR r₂).1.val, hH_sub (eR r₂).2⟩ := fun h =>
          ne_of_gt (eR.strictMono hgt) (Subtype.ext (OmegaLex.ext (congrArg Subtype.val h)))
        exact hmem.2 _ (by simp) _ (by simp) hne_p
    have hf_inj : Function.Injective f := fun r₁ r₂ hEq => by
      by_contra hne_r
      exact hnot_le r₁ r₂ hne_r (le_of_eq hEq)
    refine ⟨Set.range f, ?_, ?_⟩
    · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne_v
      exact hnot_le r₁ r₂ (fun h => hne_v (congrArg f h))
    · rw [Cardinal.mk_range_eq f hf_inj, Cardinal.mk_real]

/-! ### Corollary 2: Scattered ω-automatic linear orders and ordinals -/

/-- Corollary 2, part 1 (`main.tex:797`):
Every scattered `ω`-automatic linear order `(V, ≤)` is countable (`#V ≤ ℵ₀`). -/
theorem scattered_omegaAutomatic_linearOrder_countable {V : Type} [LinearOrder V]
    (hV_auto : IsOmegaAutomaticPartialOrder V) (hV_scat : IsScattered V) :
    #V ≤ ℵ₀ := by
  by_contra hnot
  have hunc : Cardinal.aleph 1 ≤ #V := Cardinal.aleph_one_le_iff.mpr (lt_of_not_ge hnot)
  rcases omegaAutomatic_partialOrder_uncountable hV_auto hunc with hR | ⟨A, hA_anti, hA_card⟩
  · obtain ⟨eR⟩ := hR
    exact (isScattered_iff.mp hV_scat).false (Rat.castOrderEmbedding.trans eR)
  · have hA_sub : A.Subsingleton := by
      intro x hx y hy
      by_contra hne
      rcases le_total x y with hxy | hyx
      · exact hA_anti hx hy hne hxy
      · exact hA_anti hy hx (Ne.symm hne) hyx
    have hA_le : #A ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr hA_sub
    rw [hA_card] at hA_le
    exact not_lt_of_ge hA_le (lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_continuum)

/-- Corollary 2, bullet 1 (`main.tex:800-801`):
A scattered linear order is `ω`-automatic if and only if it is automatic. -/
theorem scattered_linearOrder_omegaAutomatic_iff_automatic {V : Type} [LinearOrder V]
    (hV_scat : IsScattered V) :
    IsOmegaAutomaticPartialOrder V ↔ IsAutomaticPartialOrder V :=
  ⟨fun h => isAutomaticPartialOrder_of_countable_omegaAutomatic h
      (scattered_omegaAutomatic_linearOrder_countable h hV_scat),
   isOmegaAutomaticPartialOrder_of_isAutomatic⟩

/-- Every ordinal `(α.ToType, ≤)` is a scattered linear order (since `ℚ` has an infinite strictly
descending chain while `α.ToType` is well-founded). -/
theorem ordinal_isScattered (α : Ordinal.{0}) : IsScattered α.ToType := by
  rw [isScattered_iff]
  refine ⟨fun e => ?_⟩
  let S : Set α.ToType := Set.range fun n : ℕ => e (-(n : ℚ))
  have hS_ne : S.Nonempty := ⟨e 0, 0, by simp⟩
  let hwf : WellFounded (LT.lt : α.ToType → α.ToType → Prop) := wellFounded_lt
  obtain ⟨n, hn⟩ := hwf.min_mem S hS_ne
  have hlt_q : (-((n + 1 : ℕ) : ℚ)) < -(n : ℚ) := by
    have : (n : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.lt_succ_self n
    exact neg_lt_neg this
  have hlt_a : e (-((n + 1 : ℕ) : ℚ)) < hwf.min S hS_ne := by
    rw [← hn]; exact e.strictMono hlt_q
  exact hwf.not_lt_min S ⟨n + 1, rfl⟩ hlt_a

/-- Corollary 2, bullet 2 (`main.tex:802-803`):
An ordinal `α : Ordinal.{0}` is `ω`-automatic if and only if `α < ω ^ ω`. -/
theorem ordinal_isOmegaAutomatic_iff_lt_omega_pow_omega (α : Ordinal.{0}) :
    IsOmegaAutomaticPartialOrder α.ToType ↔ α < Ordinal.omega0.{0} ^ Ordinal.omega0.{0} :=
  (scattered_linearOrder_omegaAutomatic_iff_automatic (ordinal_isScattered α)).trans
    (ordinal_isAutomatic_iff_lt_omega_pow_omega α)

end Papers.arxiv_0912_2625
