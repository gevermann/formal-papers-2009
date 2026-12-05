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
public import Papers.arxiv_0912_2625.PartialOrders
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Intended-Domain Non-Vacuity Witnesses

This module provides unconditional, non-degenerate ground witnesses showing that the hypotheses of
every headline theorem and custom structure in `Papers.arxiv_0912_2625` are jointly inhabited on
intended-domain objects (never degenerate `∅`/`Fin 0`/`Fin 1`/`Subsingleton` instances).

## Main results

- `witness_omegaAutoPresentation_continuum`: a non-trivial `ω`-automatic `(2, 2)`-partition of
  `ωSequence (Fin 2)` (cardinality `𝔠`) in which both colors are nonempty.
- `witness_omegaAutoPresentation_countable`: a non-trivial `ω`-automatic `(2, 2)`-partition of `ℕ`
  (cardinality `ℵ₀`) in which both colors are nonempty.
- `witness_uncountable_omegaAutomatic_partialOrder`: `(OmegaLex (Fin 2), ≤)` is an uncountable
  `ω`-automatic partial order (`ℵ₁ ≤ #(OmegaLex (Fin 2))`).
- `witness_automatic_ordinal_omega_sq`: `(ω ^ 2).ToType` is an infinite scattered automatic and
  `ω`-automatic ordinal, whereas `(ω ^ ω).ToType` is scattered and neither automatic nor
  `ω`-automatic.
- `witness_languageN_and_languageH`: explicit distinct members of `languageN` and `languageH`.
- `witness_omegaCF_and_langStar`: explicit non-empty, non-universal `IsOmegaCF` / `InLangStar`
  witness.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Set Filter
open scoped Cardinal

/-- Binary `ω`-language of pairs `(x, y)` over `Fin 2` whose first letters satisfy predicate `p`. -/
private theorem isOmegaAutomaticBinRel_firstLetter (p : Fin 2 → Fin 2 → Prop) :
    IsOmegaAutomaticBinRel (fun x y : ωSequence (Fin 2) => p (x 0) (y 0)) := by
  classical
  rw [isOmegaAutomaticBinRel_iff]
  let B : NA.Buchi Bool (Fin 2 × Fin 2) :=
    { Tr := fun s a t =>
        match s with
        | false => p a.1 a.2 ∧ t = true
        | true => t = true
      start := {false}
      accept := {true} }
  refine ⟨Bool, inferInstance, B, ?_⟩
  apply ωLanguage.mem_ext
  intro z
  change (∃ r, B.Run z r ∧ ∃ᶠ k in atTop, r k ∈ B.accept) ↔ p (z.map Prod.fst 0) (z.map Prod.snd 0)
  rw [ωSequence.get_map, ωSequence.get_map]
  constructor
  · rintro ⟨r, hrun, _⟩
    have h0 : r 0 = false := by simpa [B] using hrun.1
    have hstep := hrun.2 0
    rw [h0] at hstep
    exact hstep.1
  · intro hp
    let r : ωSequence Bool := ωSequence.mk fun n => decide (0 < n)
    refine ⟨r, ⟨by simp [r, B], fun n => ?_⟩, ?_⟩
    · cases n with
      | zero => exact ⟨hp, rfl⟩
      | succ n => change decide (0 < n + 2) = true; simp
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨N + 1, by omega, ?_⟩
      change decide (0 < N + 1) ∈ ({true} : Set Bool)
      simp

/-- Cardinality of `ωSequence (Fin 2)` equals `𝔠`. -/
private theorem witness_mk_omegaSequence_fin2 : #(ωSequence (Fin 2)) = 𝔠 := by
  have e : ωSequence (Fin 2) ≃ (ℕ → Fin 2) :=
    ⟨fun x n => x n, fun f => ωSequence.mk f, fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fintype,
    Fintype.card_fin, Cardinal.mk_denumerable]
  simp

/-- Concrete non-degenerate `ω`-automatic `(2, 2)`-partition of `ωSequence (Fin 2)` (size `𝔠`)
coloring pairs by whether their initial bit agrees, with both colors nonempty. -/
theorem witness_omegaAutoPresentation_continuum :
    ∃ (G : Partition (ωSequence (Fin 2)) 2 2),
      Nonempty (OmegaAutomaticPresentation (Fin 2) G) ∧
      #(ωSequence (Fin 2)) = 𝔠 ∧
      (G.edges 0).Nonempty ∧ (G.edges 1).Nonempty := by
  classical
  let E : Fin 2 → Set (Finset (ωSequence (Fin 2))) := fun i =>
    if i = 0 then { s | s.card = 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x 0 = y 0 }
    else { s | s.card = 2 ∧ ∃ x ∈ s, ∃ y ∈ s, x 0 ≠ y 0 }
  have hcard : ∀ i s, s ∈ E i → s.card = 2 := fun i s hs => by
    fin_cases i <;> exact hs.1
  have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro s hsi hsj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · obtain ⟨_, x, hx, y, hy, hne⟩ := hsj
      exact hne (hsi.2 x hx y hy)
    · obtain ⟨_, x, hx, y, hy, hne⟩ := hsi
      exact hne (hsj.2 x hx y hy)
    · exact hij rfl
  have hcov : ∀ s : Finset (ωSequence (Fin 2)), s.card = 2 → ∃ i, s ∈ E i := by
    intro s hs
    by_cases hall : ∀ x ∈ s, ∀ y ∈ s, x 0 = y 0
    · exact ⟨0, hs, hall⟩
    · push Not at hall
      exact ⟨1, hs, hall⟩
  let G : Partition (ωSequence (Fin 2)) 2 2 := ⟨E, hcard, hdisj, hcov⟩
  have heq_auto : IsOmegaAutomaticBinRel
      (fun x y : ωSequence (Fin 2) => x ∈ (⊤ : ωLanguage (Fin 2)) ∧ y ∈ (⊤ : ωLanguage (Fin 2)) ∧
        x = y) := by
    have hEq : (fun x y : ωSequence (Fin 2) =>
        x ∈ (⊤ : ωLanguage (Fin 2)) ∧ y ∈ (⊤ : ωLanguage (Fin 2)) ∧ x = y) =
        (fun x y => x = y) := by
      funext x y; apply propext; exact ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩
    rw [hEq]; exact eq_isOmegaAutomatic (Fin 2)
  have hedge_auto : ∀ i : Fin 2, IsOmegaAutomaticRel
      { xs : Fin 2 → ωSequence (Fin 2) |
        (∀ j, xs j ∈ (⊤ : ωLanguage (Fin 2))) ∧
        ∃ s ∈ G.edges i, (s : Set (ωSequence (Fin 2))) = Set.range xs } := by
    intro i
    have hbin : ∀ (R : ωSequence (Fin 2) → ωSequence (Fin 2) → Prop),
        IsOmegaAutomaticBinRel R →
        (∀ x y, R x y ↔ ∃ s ∈ G.edges i, (s : Set (ωSequence (Fin 2))) = {x, y}) →
        IsOmegaAutomaticRel
          { xs : Fin 2 → ωSequence (Fin 2) |
            (∀ j, xs j ∈ (⊤ : ωLanguage (Fin 2))) ∧
            ∃ s ∈ G.edges i, (s : Set (ωSequence (Fin 2))) = Set.range xs } := by
      intro R hR hiff
      convert isOmegaAutomaticRel_fin2_of_bin hR using 1
      ext xs
      have hrng : Set.range xs = {xs 0, xs 1} := by
        ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨j, hj⟩ => ?_, fun h => h.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)⟩
        fin_cases j
        · exact Or.inl hj.symm
        · exact Or.inr hj.symm
      change ((∀ j, True) ∧ ∃ s ∈ G.edges i, (s : Set (ωSequence (Fin 2))) = Set.range xs) ↔
        R (xs 0) (xs 1)
      rw [hrng, hiff]; simp
    fin_cases i
    · refine hbin (fun x y => x ≠ y ∧ x 0 = y 0)
        ((eq_isOmegaAutomatic (Fin 2)).not.and
          (isOmegaAutomaticBinRel_firstLetter (fun a b => a = b))) fun x y => ?_
      constructor
      · rintro ⟨hne, h0⟩
        refine ⟨{x, y}, ⟨Finset.card_pair hne, fun a ha b hb => ?_⟩, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact h0
        · exact h0.symm
        · rfl
      · rintro ⟨s, ⟨hcs, hall⟩, hEq⟩
        have hs_eq : s = {x, y} := Finset.coe_injective (by simpa using hEq)
        subst hs_eq
        have hne : x ≠ y := fun h => by subst h; simp at hcs
        exact ⟨hne, hall x (by simp) y (by simp)⟩
    · refine hbin (fun x y => x 0 ≠ y 0)
        (isOmegaAutomaticBinRel_firstLetter (fun a b => a ≠ b)) fun x y => ?_
      constructor
      · intro hne0
        have hne : x ≠ y := fun h => hne0 (congrArg (fun z => z 0) h)
        exact ⟨{x, y}, ⟨Finset.card_pair hne, x, by simp, y, by simp, hne0⟩, by simp⟩
      · rintro ⟨s, ⟨_, a, ha, b, hb, hab⟩, hEq⟩
        have hs_eq : s = {x, y} := Finset.coe_injective (by simpa using hEq)
        subst hs_eq
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hab
        · exact hab.symm
        · exact absurd rfl hab
  let P : OmegaAutomaticPresentation (Fin 2) G :=
    ⟨⊤, ωLanguage.IsRegular.top, id, fun v => ⟨v, trivial, rfl⟩, heq_auto, hedge_auto⟩
  let z0 : ωSequence (Fin 2) := ωSequence.const 0
  let z01 : ωSequence (Fin 2) := ([0, 1] : List (Fin 2)) ++ω ωSequence.const 0
  let z1 : ωSequence (Fin 2) := ωSequence.const 1
  have hne01 : z0 ≠ z01 := fun h => by
    have h1 := congrArg (fun z : ωSequence (Fin 2) => z 1) h
    have hL : z0 1 = 0 := rfl
    have hR : z01 1 = 1 := by
      rw [ωSequence.get_append_left 1 _ _ (by decide)]; rfl
    rw [hL, hR] at h1; exact absurd h1 (by decide)
  have hne02 : z0 ≠ z1 := fun h => by
    have h0 := congrArg (fun z : ωSequence (Fin 2) => z 0) h
    exact absurd h0 (by decide)
  refine ⟨G, ⟨P⟩, witness_mk_omegaSequence_fin2, ⟨{z0, z01}, Finset.card_pair hne01, ?_⟩,
    ⟨{z0, z1}, Finset.card_pair hne02, z0, by simp, z1, by simp, by decide⟩⟩
  intro a ha b hb
  have hz01_0 : z01 0 = 0 := by rw [ωSequence.get_append_left 0 _ _ (by decide)]; rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact hz01_0.symm
  · exact hz01_0
  · rfl

/-- Concrete non-degenerate `ω`-automatic `(2, 2)`-partition of `ℕ` (size `ℵ₀`) coloring pairs
`{m, n}` by whether `0 ∈ {m, n}`, with both colors nonempty. -/
theorem witness_omegaAutoPresentation_countable :
    ∃ (G : Partition ℕ 2 2),
      Nonempty (OmegaAutomaticPresentation (Fin 2) G) ∧
      #ℕ = ℵ₀ ∧
      (G.edges 0).Nonempty ∧ (G.edges 1).Nonempty := by
  classical
  let enc : ℕ → ωSequence (Fin 2) := fun n =>
    ωSequence.mk fun i => if i = n then 1 else 0
  have henc_inj : Function.Injective enc := fun m n h => by
    have hm := congrArg (fun z : ωSequence (Fin 2) => z m) h
    change (if m = m then (1 : Fin 2) else 0) = (if m = n then 1 else 0) at hm
    simp only [↓reduceIte] at hm
    by_contra hne
    simp only [hne, ↓reduceIte] at hm
    exact absurd hm (by decide)
  let L : ωLanguage (Fin 2) := ωLanguage.ofSet (Set.range enc)
  have hL_reg : L.IsRegular := by
    let B : NA.Buchi (Fin 2) (Fin 2) :=
      { Tr := fun s a t =>
          match s.1, a with
          | 0, 0 => t = 0
          | 0, 1 => t = 1
          | 1, 0 => t = 1
          | _, _ => False
        start := {0}
        accept := {1} }
    refine ⟨Fin 2, inferInstance, B, ?_⟩
    apply ωLanguage.mem_ext; intro z
    change (∃ r, B.Run z r ∧ ∃ᶠ k in atTop, r k ∈ B.accept) ↔ ∃ n : ℕ, enc n = z
    constructor
    · rintro ⟨r, hrun, hinf⟩
      have h0 : r 0 = 0 := by simpa [B] using hrun.1
      have hex1 : ∃ k : ℕ, r k = 1 := by
        obtain ⟨k, _, hk⟩ := (Filter.frequently_atTop.mp hinf) 0
        exact ⟨k, by simpa [B] using hk⟩
      let n := Nat.find hex1
      have hn1 : r n = 1 := Nat.find_spec hex1
      have hn_pos : 0 < n := by
        by_contra h; have hn0 : n = 0 := by omega
        rw [hn0, h0] at hn1; exact absurd hn1 (by decide)
      have hfin2_eq : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by
        rcases b with ⟨v, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h0 | h1
        · left; exact Fin.ext (Nat.lt_one_iff.mp h0)
        · right; exact Fin.ext h1
      have hbefore : ∀ i < n, r i = 0 := fun i hi => by
        have hne1 : r i ≠ 1 := Nat.find_min hex1 hi
        rcases hfin2_eq (r i) with h0' | h1'
        · exact h0'
        · exact absurd h1' hne1
      have hafter : ∀ k, r (n + k) = 1 ∧ z (n + k) = 0 := fun k => by
        induction k with
        | zero =>
          refine ⟨hn1, ?_⟩
          have hs := hrun.2 n; rw [hn1] at hs
          rcases hfin2_eq (z n) with hz | hz
          · exact hz
          · rw [hz] at hs; exact hs.elim
        | succ k ih =>
          have hs1 := hrun.2 (n + k); rw [ih.1, ih.2] at hs1
          have hr1 : r (n + (k + 1)) = 1 := hs1
          refine ⟨hr1, ?_⟩
          have hs2 := hrun.2 (n + (k + 1)); rw [hr1] at hs2
          rcases hfin2_eq (z (n + (k + 1))) with hz | hz
          · exact hz
          · rw [hz] at hs2; exact hs2.elim
      refine ⟨n - 1, ωSequence.ext fun i => ?_⟩
      change (if i = n - 1 then (1 : Fin 2) else 0) = z i
      rcases lt_trichotomy i (n - 1) with hlt | rfl | hgt
      · simp only [ne_of_lt hlt, ↓reduceIte]
        have hs := hrun.2 i
        rw [hbefore i (by omega), hbefore (i + 1) (by omega)] at hs
        rcases hfin2_eq (z i) with hz | hz
        · exact hz.symm
        · rw [hz] at hs; change (0 : Fin 2) = 1 at hs; exact absurd hs (by decide)
      · simp only [↓reduceIte]
        have hs := hrun.2 (n - 1)
        rw [hbefore (n - 1) (by omega), show n - 1 + 1 = n by omega, hn1] at hs
        rcases hfin2_eq (z (n - 1)) with hz | hz
        · rw [hz] at hs; change (1 : Fin 2) = 0 at hs; exact absurd hs (by decide)
        · exact hz.symm
      · simp only [ne_of_gt hgt, ↓reduceIte]
        have heq : i = n + (i - n) := by omega
        rw [heq]; exact (hafter (i - n)).2.symm
    · rintro ⟨n, rfl⟩
      let r : ωSequence (Fin 2) := ωSequence.mk fun i => if i ≤ n then 0 else 1
      refine ⟨r, ⟨by simp [r, B], fun i => ?_⟩, ?_⟩
      · rcases lt_trichotomy i n with hlt | heq | hgt
        · change B.Tr (if i ≤ n then 0 else 1) (if i = n then 1 else 0)
            (if i + 1 ≤ n then 0 else 1)
          simp only [le_of_lt hlt, ne_of_lt hlt, show i + 1 ≤ n by omega, ↓reduceIte]; rfl
        · subst heq
          change B.Tr (if i ≤ i then 0 else 1) (if i = i then 1 else 0)
            (if i + 1 ≤ i then 0 else 1)
          simp only [le_refl, show ¬ i + 1 ≤ i by omega, ↓reduceIte]; rfl
        · change B.Tr (if i ≤ n then 0 else 1) (if i = n then 1 else 0)
            (if i + 1 ≤ n then 0 else 1)
          simp only [show ¬ i ≤ n by omega, ne_of_gt hgt, show ¬ i + 1 ≤ n by omega, ↓reduceIte]
          rfl
      · rw [Filter.frequently_atTop]
        intro N
        refine ⟨max N (n + 1), le_max_left _ _, ?_⟩
        change (if max N (n + 1) ≤ n then (0 : Fin 2) else 1) ∈ ({1} : Set (Fin 2))
        simp [show ¬ max N (n + 1) ≤ n by omega]
  let decN : ωSequence (Fin 2) → ℕ := fun z => if h : ∃ n, enc n = z then h.choose else 0
  have hdecN : ∀ n, decN (enc n) = n := fun n => by
    have hex : ∃ m, enc m = enc n := ⟨n, rfl⟩
    simp only [decN, hex, ↓reduceDIte]
    exact henc_inj hex.choose_spec
  let E : Fin 2 → Set (Finset ℕ) := fun i =>
    if i = 0 then { s | s.card = 2 ∧ 0 ∈ s } else { s | s.card = 2 ∧ 0 ∉ s }
  have hcard : ∀ i s, s ∈ E i → s.card = 2 := fun i s hs => by fin_cases i <;> exact hs.1
  have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij; rw [Set.disjoint_left]; intro s hsi hsj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hsj.2 hsi.2
    · exact hsi.2 hsj.2
    · exact hij rfl
  have hcov : ∀ s : Finset ℕ, s.card = 2 → ∃ i, s ∈ E i := fun s hs =>
    if h0 : 0 ∈ s then ⟨0, hs, h0⟩ else ⟨1, hs, h0⟩
  let G : Partition ℕ 2 2 := ⟨E, hcard, hdisj, hcov⟩
  have heq_auto : IsOmegaAutomaticBinRel (fun x y => x ∈ L ∧ y ∈ L ∧ decN x = decN y) := by
    have hEq : (fun x y => x ∈ L ∧ y ∈ L ∧ decN x = decN y) =
        (fun x y => (x ∈ L ∧ y ∈ L) ∧ x = y) := by
      funext x y; apply propext
      constructor
      · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩, h⟩
        rw [hdecN, hdecN] at h; subst h; exact ⟨⟨⟨m, rfl⟩, ⟨m, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy, rfl⟩
    rw [hEq]
    exact (isOmegaAutomaticBinRel_prod hL_reg hL_reg).and (eq_isOmegaAutomatic (Fin 2))
  have hedge_auto : ∀ i : Fin 2, IsOmegaAutomaticRel
      { xs : Fin 2 → ωSequence (Fin 2) |
        (∀ j, xs j ∈ L) ∧ ∃ s ∈ G.edges i, (s : Set ℕ) = Set.range (fun j => decN (xs j)) } := by
    intro i
    have hbin : ∀ (R : ωSequence (Fin 2) → ωSequence (Fin 2) → Prop),
        IsOmegaAutomaticBinRel R →
        (∀ x y, R x y ↔ x ∈ L ∧ y ∈ L ∧
          ∃ s ∈ G.edges i, (s : Set ℕ) = {decN x, decN y}) →
        IsOmegaAutomaticRel
          { xs : Fin 2 → ωSequence (Fin 2) |
            (∀ j, xs j ∈ L) ∧
            ∃ s ∈ G.edges i, (s : Set ℕ) = Set.range (fun j => decN (xs j)) } := by
      intro R hR hiff
      convert isOmegaAutomaticRel_fin2_of_bin hR using 1
      ext xs
      have hrng : Set.range (fun j => decN (xs j)) = {decN (xs 0), decN (xs 1)} := by
        ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨j, hj⟩ => ?_, fun h => h.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)⟩
        fin_cases j
        · exact Or.inl hj.symm
        · exact Or.inr hj.symm
      change ((∀ j, xs j ∈ L) ∧ ∃ s ∈ G.edges i, (s : Set ℕ) = Set.range (fun j => decN (xs j))) ↔
        R (xs 0) (xs 1)
      rw [hrng, hiff]
      exact ⟨fun ⟨hm, hs⟩ => ⟨hm 0, hm 1, hs⟩,
             fun ⟨h0, h1, hs⟩ => ⟨fun j => by fin_cases j <;> assumption, hs⟩⟩
    fin_cases i
    · refine hbin (fun x y => ((x ∈ L ∧ y ∈ L) ∧ x ≠ y) ∧ (x 0 = 1 ∨ y 0 = 1))
        (((isOmegaAutomaticBinRel_prod hL_reg hL_reg).and
          (eq_isOmegaAutomatic (Fin 2)).not).and
          (isOmegaAutomaticBinRel_firstLetter (fun a b => a = 1 ∨ b = 1))) fun x y => ?_
      constructor
      · rintro ⟨⟨⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, hne⟩, h01⟩
        have hmn : m ≠ n := fun h => hne (by subst h; rfl)
        have hzero : m = 0 ∨ n = 0 := by
          rcases h01 with h1 | h1
          · left; by_contra hm0
            change (if (0 : ℕ) = m then (1 : Fin 2) else 0) = 1 at h1
            simp [Ne.symm hm0] at h1
          · right; by_contra hn0
            change (if (0 : ℕ) = n then (1 : Fin 2) else 0) = 1 at h1
            simp [Ne.symm hn0] at h1
        refine ⟨⟨m, rfl⟩, ⟨n, rfl⟩, {m, n}, ⟨Finset.card_pair hmn, ?_⟩, ?_⟩
        · rcases hzero with rfl | rfl <;> simp
        · simp [hdecN]
      · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩, s, ⟨hcs, h0s⟩, hEq⟩
        rw [hdecN, hdecN] at hEq
        have hs_eq : s = {m, n} := Finset.coe_injective (by simpa using hEq)
        subst hs_eq
        have hmn : m ≠ n := fun h => by subst h; simp at hcs
        refine ⟨⟨⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, fun h => hmn (henc_inj h)⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0s
        rcases h0s with rfl | rfl
        · left; rfl
        · right; rfl
    · refine hbin (fun x y => ((x ∈ L ∧ y ∈ L) ∧ x ≠ y) ∧ (x 0 = 0 ∧ y 0 = 0))
        (((isOmegaAutomaticBinRel_prod hL_reg hL_reg).and
          (eq_isOmegaAutomatic (Fin 2)).not).and
          (isOmegaAutomaticBinRel_firstLetter (fun a b => a = 0 ∧ b = 0))) fun x y => ?_
      constructor
      · rintro ⟨⟨⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, hne⟩, hm0, hn0⟩
        have hmn : m ≠ n := fun h => hne (by subst h; rfl)
        have hm_ne : m ≠ 0 := fun h => by
          subst h; change (1 : Fin 2) = 0 at hm0; exact absurd hm0 (by decide)
        have hn_ne : n ≠ 0 := fun h => by
          subst h; change (1 : Fin 2) = 0 at hn0; exact absurd hn0 (by decide)
        refine ⟨⟨m, rfl⟩, ⟨n, rfl⟩, {m, n}, ⟨Finset.card_pair hmn, ?_⟩, ?_⟩
        · simp [Ne.symm hm_ne, Ne.symm hn_ne]
        · simp [hdecN]
      · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩, s, ⟨hcs, h0s⟩, hEq⟩
        rw [hdecN, hdecN] at hEq
        have hs_eq : s = {m, n} := Finset.coe_injective (by simpa using hEq)
        subst hs_eq
        have hmn : m ≠ n := fun h => by subst h; simp at hcs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0s
        refine ⟨⟨⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, fun h => hmn (henc_inj h)⟩, ?_, ?_⟩
        · change (if (0 : ℕ) = m then (1 : Fin 2) else 0) = 0; simp [h0s.1]
        · change (if (0 : ℕ) = n then (1 : Fin 2) else 0) = 0; simp [h0s.2]
  let P : OmegaAutomaticPresentation (Fin 2) G :=
    ⟨L, hL_reg, decN, fun n => ⟨enc n, ⟨n, rfl⟩, hdecN n⟩, heq_auto, hedge_auto⟩
  refine ⟨G, ⟨P⟩, Cardinal.mk_denumerable ℕ,
    ⟨{0, 1}, Finset.card_pair (by decide), by simp⟩,
    ⟨{1, 2}, Finset.card_pair (by decide), by simp⟩⟩

/-- Concrete non-degenerate uncountable `ω`-automatic partial order: `(OmegaLex (Fin 2), ≤)`
is `ω`-automatic and has cardinality `𝔠 ≥ ℵ₁`. -/
theorem witness_uncountable_omegaAutomatic_partialOrder :
    IsOmegaAutomaticPartialOrder (OmegaLex (Fin 2)) ∧
    Cardinal.aleph 1 ≤ #(OmegaLex (Fin 2)) := by
  have heq_auto : IsOmegaAutomaticBinRel
      (fun x y : ωSequence (Fin 2) =>
        x ∈ (⊤ : ωLanguage (Fin 2)) ∧ y ∈ (⊤ : ωLanguage (Fin 2)) ∧
        (⟨x⟩ : OmegaLex (Fin 2)) = ⟨y⟩) := by
    have hEq : (fun x y : ωSequence (Fin 2) =>
        x ∈ (⊤ : ωLanguage (Fin 2)) ∧ y ∈ (⊤ : ωLanguage (Fin 2)) ∧
        (⟨x⟩ : OmegaLex (Fin 2)) = ⟨y⟩) = (fun x y => x = y) := by
      funext x y; apply propext
      exact ⟨fun ⟨_, _, h⟩ => congrArg OmegaLex.val h, fun h => ⟨trivial, trivial, by rw [h]⟩⟩
    rw [hEq]; exact eq_isOmegaAutomatic (Fin 2)
  have hle_auto : IsOmegaAutomaticBinRel
      (fun x y : ωSequence (Fin 2) =>
        x ∈ (⊤ : ωLanguage (Fin 2)) ∧ y ∈ (⊤ : ωLanguage (Fin 2)) ∧
        (⟨x⟩ : OmegaLex (Fin 2)) ≤ ⟨y⟩) := by
    have hEq : (fun x y : ωSequence (Fin 2) =>
        x ∈ (⊤ : ωLanguage (Fin 2)) ∧ y ∈ (⊤ : ωLanguage (Fin 2)) ∧
        (⟨x⟩ : OmegaLex (Fin 2)) ≤ ⟨y⟩) =
        (fun x y : ωSequence (Fin 2) => x = y ∨ omegaLexLT x y) := by
      funext x y; apply propext
      rw [le_iff_eq_or_lt, OmegaLex.lt_iff]
      constructor
      · rintro ⟨_, _, h | h⟩
        · exact Or.inl (congrArg OmegaLex.val h)
        · exact Or.inr (omegaLexLT_iff.mpr h)
      · rintro (rfl | h)
        · exact ⟨trivial, trivial, Or.inl rfl⟩
        · exact ⟨trivial, trivial, Or.inr (omegaLexLT_iff.mp h)⟩
    rw [hEq]
    exact (eq_isOmegaAutomatic (Fin 2)).or (omegaLexLT_isOmegaAutomatic (Fin 2))
  let P : OmegaAutomaticPartialOrderPresentation (Fin 2) (OmegaLex (Fin 2)) :=
    ⟨⊤, ωLanguage.IsRegular.top, OmegaLex.mk, fun ⟨x⟩ => ⟨x, trivial, rfl⟩, heq_auto, hle_auto⟩
  have hcard : #(OmegaLex (Fin 2)) = 𝔠 := by
    have e : OmegaLex (Fin 2) ≃ ωSequence (Fin 2) :=
      ⟨OmegaLex.val, OmegaLex.mk, fun _ => rfl, fun _ => rfl⟩
    rw [Cardinal.mk_congr e, witness_mk_omegaSequence_fin2]
  exact ⟨isOmegaAutomaticPartialOrder_iff.mpr ⟨Fin 2, inferInstance, ⟨P⟩⟩,
    hcard.symm ▸ Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_continuum⟩

/-- Concrete non-degenerate scattered ordinal witness for Corollary 2 and Delhommé's
characterization: `(ω ^ 2).ToType` is infinite, scattered, automatic, and `ω`-automatic,
whereas `(ω ^ ω).ToType` is scattered and neither automatic nor `ω`-automatic. -/
theorem witness_automatic_ordinal_omega_sq :
    IsAutomaticPartialOrder (Ordinal.omega0.{0} ^ (2 : Ordinal.{0})).ToType ∧
    IsOmegaAutomaticPartialOrder (Ordinal.omega0.{0} ^ (2 : Ordinal.{0})).ToType ∧
    IsScattered (Ordinal.omega0.{0} ^ (2 : Ordinal.{0})).ToType ∧
    IsScattered (Ordinal.omega0.{0} ^ Ordinal.omega0.{0}).ToType ∧
    ¬ IsOmegaAutomaticPartialOrder (Ordinal.omega0.{0} ^ Ordinal.omega0.{0}).ToType ∧
    ¬ IsAutomaticPartialOrder (Ordinal.omega0.{0} ^ Ordinal.omega0.{0}).ToType := by
  have hlt : (Ordinal.omega0.{0} ^ (2 : Ordinal.{0})) <
      Ordinal.omega0.{0} ^ Ordinal.omega0.{0} :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
      (Ordinal.lt_omega0.mpr ⟨2, rfl⟩)
  refine ⟨(ordinal_isAutomatic_iff_lt_omega_pow_omega _).mpr hlt,
    (ordinal_isOmegaAutomatic_iff_lt_omega_pow_omega _).mpr hlt,
    ordinal_isScattered _,
    ordinal_isScattered _,
    fun h => lt_irrefl _ ((ordinal_isOmegaAutomatic_iff_lt_omega_pow_omega _).mp h),
    fun h => lt_irrefl _ ((ordinal_isAutomatic_iff_lt_omega_pow_omega _).mp h)⟩

/-- Concrete explicit distinct members of `languageN` and `languageH`, witnessing non-degeneracy
of Lemma `L-almost-disjoint` and Lemma `L-H`. -/
theorem witness_languageN_and_languageH :
    ∃ x₀ x₁ : ωSequence (Fin 2), x₀ ∈ languageN ∧ x₁ ∈ languageN ∧ x₀ ≠ x₁ ∧
      ∃ u v w : NonemptyWord (Fin 2), v.length = w.length ∧ v ≠ w ∧
        chiMap u.val v w x₀ ∈ languageH u.val v w ∧
        chiMap u.val v w x₁ ∈ languageH u.val v w ∧
        chiMap u.val v w x₀ ≠ chiMap u.val v w x₁ := by
  have hN_card : #(languageN.toSet) = 𝔠 :=
    inLambda_card_continuum lemma_almost_disjoint.2.2.1
  have hN_nontriv : languageN.toSet.Nontrivial := by
    by_contra hsub
    have hle : #(languageN.toSet) ≤ 1 :=
      Cardinal.mk_le_one_iff_set_subsingleton.mpr (Set.not_nontrivial_iff.mp hsub)
    rw [hN_card] at hle
    exact not_lt_of_ge hle (lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_continuum)
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hN_nontriv
  let u : NonemptyWord (Fin 2) := ⟨[0], by simp⟩
  let v : NonemptyWord (Fin 2) := ⟨[0], by simp⟩
  let w : NonemptyWord (Fin 2) := ⟨[1], by simp⟩
  have hlen : v.length = w.length := by rw [NonemptyWord.length_eq, NonemptyWord.length_eq]; rfl
  have hvw : v ≠ w := fun h => by
    have := congrArg (fun p : NonemptyWord (Fin 2) => p.val) h
    exact absurd (List.cons.inj this).1 (by decide)
  exact ⟨x₀, x₁, hx₀, hx₁, hne, u, v, w, hlen, hvw,
    mem_languageH_iff.mpr ⟨x₀, hx₀, rfl⟩,
    mem_languageH_iff.mpr ⟨x₁, hx₁, rfl⟩,
    fun h => hne (chiMap_injective u.val hlen hvw h)⟩

/-- Concrete non-empty, non-universal witness for `IsOmegaCF`, `IsEventuallyRegCF`,
and `InLangStar` via an explicit 2-state `BuchiPDA`. -/
theorem witness_omegaCF_and_langStar :
    ∃ L : ωLanguage (Fin 2),
      L.IsRegular ∧ IsEventuallyRegCF L ∧ IsOmegaCF L ∧ InLangStar L ∧
      ωSequence.const 1 ∈ L ∧ ωSequence.const 0 ∉ L := by
  classical
  let L : ωLanguage (Fin 2) := ωLanguage.ofSet { x | x 0 = 1 }
  have hL_reg : L.IsRegular := by
    let B : NA.Buchi Bool (Fin 2) :=
      { Tr := fun s a t =>
          match s with
          | false => a = 1 ∧ t = true
          | true => t = true
        start := {false}
        accept := {true} }
    refine ⟨Bool, inferInstance, B, ?_⟩
    apply ωLanguage.mem_ext; intro z
    change (∃ r, B.Run z r ∧ ∃ᶠ k in atTop, r k ∈ B.accept) ↔ z 0 = 1
    constructor
    · rintro ⟨r, hrun, _⟩
      have h0 : r 0 = false := by simpa [B] using hrun.1
      have hstep := hrun.2 0; rw [h0] at hstep; exact hstep.1
    · intro hz0
      let r : ωSequence Bool := ωSequence.mk fun n => decide (0 < n)
      refine ⟨r, ⟨by simp [r, B], fun n => ?_⟩, ?_⟩
      · cases n with
        | zero => exact ⟨hz0, rfl⟩
        | succ n => change decide (0 < n + 2) = true; simp
      · rw [Filter.frequently_atTop]; intro N
        refine ⟨N + 1, by omega, ?_⟩
        change decide (0 < N + 1) ∈ ({true} : Set Bool); simp
  have hL_cf : IsOmegaCF L := by
    let r0 : PDATransition Bool (Fin 2) Unit := ⟨false, some 1, (), true, [()]⟩
    let r1 : PDATransition Bool (Fin 2) Unit := ⟨true, some 0, (), true, [()]⟩
    let r2 : PDATransition Bool (Fin 2) Unit := ⟨true, some 1, (), true, [()]⟩
    let M : BuchiPDA Bool (Fin 2) Unit :=
      { initState := false
        initStack := ()
        accept := {true}
        rules := {r0, r1, r2} }
    refine isOmegaCF_iff.mpr ⟨Bool, Unit, inferInstance, inferInstance, M, ?_⟩
    apply ωLanguage.mem_ext; intro z
    rw [BuchiPDA.mem_language_iff, BuchiPDA.accepts_iff]
    change (∃ r : M.Run z, ∃ᶠ t in atTop, r.state t ∈ ({true} : Set Bool)) ↔ z 0 = 1
    constructor
    · rintro ⟨r, _⟩
      obtain ⟨top, rest, push, _, _, hstep⟩ := r.step_valid 0
      rw [r.init_state, r.init_pos] at hstep
      rcases hstep with ⟨_, hmem⟩ | ⟨_, hmem⟩
      · simp only [M, r0, r1, r2, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> cases h
      · simp only [M, r0, r1, r2, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact Option.some.inj (congrArg PDATransition.input h)
        · cases h
        · cases h
    · intro hz0
      let run : M.Run z :=
        { state := fun t => decide (0 < t)
          stack := fun _ => [()]
          pos := fun t => t
          init_state := rfl
          init_stack := rfl
          init_pos := rfl
          step_valid := fun t => by
            refine ⟨(), [], [()], rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩
            cases t with
            | zero =>
              simp only [Nat.lt_irrefl, decide_false, Nat.zero_lt_succ, decide_true, hz0]
              exact Finset.mem_insert_self r0 _
            | succ t =>
              simp only [Nat.zero_lt_succ, decide_true]
              rcases z (t + 1) with ⟨v, hv⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h0 | h1
              · have h0' : (⟨v, hv⟩ : Fin 2) = 0 := Fin.ext (Nat.lt_one_iff.mp h0)
                rw [h0']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self r1 _)
              · have h1' : (⟨v, hv⟩ : Fin 2) = 1 := Fin.ext h1
                rw [h1']
                exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self r2))
          reads_all := tendsto_id }
      refine ⟨run, Filter.frequently_atTop.mpr fun N => ⟨N + 1, by omega, ?_⟩⟩
      change decide (0 < N + 1) ∈ ({true} : Set Bool); simp
  refine ⟨L, hL_reg, isRegular_isEventuallyRegCF hL_reg, hL_cf, isRegular_inLangStar hL_reg,
    rfl, fun h => by change (0 : Fin 2) = 1 at h; exact absurd h (by decide)⟩

end Papers.arxiv_0912_2625
