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
public import Papers.arxiv_0912_2625.CountableInj
public import Papers.arxiv_0912_2625.CountableRamseyPos
public import Papers.arxiv_0912_2625.AutomaticRel
import Cslib.Computability.Automata.NA.Pair
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Countable ω-Automatic Partial Orders are Automatic

This module proves that a countable partial order is `ω`-automatic if and only if it is automatic
(Blumensath 1999; Bárány–Kaiser–Rubin 2008), used in Corollary 2 (`main.tex:796-814`) of
Dietrich Kuske, *"Is Ramsey's theorem ω-automatic?"* (`arXiv:0912.2625`).

## Main results

- `isOmegaAutomaticPartialOrder_of_isAutomatic`: every automatic partial order is `ω`-automatic.
- `isAutomaticPartialOrder_of_countable_omegaAutomatic`: every countable `ω`-automatic partial
  order is automatic.
- `countable_omegaAutomatic_partialOrder_iff_automatic`: equivalence for countable partial orders.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Set Filter
open scoped Cardinal

/-! ### Direction `(←)`: Automatic partial orders are ω-automatic -/

/-- Lift a DFA over an alphabet with padding symbol `pad` (whose accepted words never contain
`pad`) to a Büchi automaton accepting `L · pad^ω`. -/
private theorem dfa_to_buchi_pad {A : Type} (pad : A) (L : Language A)
    (hL : L.IsRegular) (hno : ∀ w ∈ L, pad ∉ w) :
    (ωLanguage.ofSet { z : ωSequence A |
      ∃ w ∈ L, z = w ++ω ωSequence.const pad }).IsRegular := by
  classical
  obtain ⟨Q, hfinQ, d, hd⟩ := Language.IsRegular.iff_dfa.mp hL
  let B : NA.Buchi (Option Q) A :=
    { Tr := fun s a t =>
        match s with
        | some q =>
          if a = pad then q ∈ d.accept ∧ t = none
          else t = some (d.tr q a)
        | none => a = pad ∧ t = none
      start := {some d.start}
      accept := {none} }
  refine ⟨Option Q, inferInstance, B, ?_⟩
  apply ωLanguage.mem_ext
  intro z
  change (∃ r, B.Run z r ∧ ∃ᶠ k in atTop, r k ∈ B.accept) ↔
    ∃ w ∈ L, z = w ++ω ωSequence.const pad
  constructor
  · rintro ⟨r, hrun, hinf⟩
    have h0 : r 0 = some d.start := by simpa [B] using hrun.1
    have hex : ∃ k : ℕ, r k = none := by
      obtain ⟨k, _, hk⟩ := (Filter.frequently_atTop.mp hinf) 0
      exact ⟨k, by simpa [B] using hk⟩
    let n := Nat.find hex
    have hn_none : r n = none := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h; have hn0 : n = 0 := by omega
      rw [hn0, h0] at hn_none; exact Option.some_ne_none _ hn_none
    have hpref : ∀ i ≤ n - 1, r i = some (d.mtr d.start (z.take i)) := by
      intro i hi
      induction i with
      | zero => simpa [ωSequence.take] using h0
      | succ i ih =>
        have hri := ih (by omega)
        have hstep := hrun.2 i
        rw [hri] at hstep
        change (if z i = pad then _ ∧ r (i + 1) = none else r (i + 1) = _) at hstep
        have hz_ne : z i ≠ pad := by
          intro hpad
          simp only [hpad, ↓reduceIte] at hstep
          exact Nat.find_min hex (show i + 1 < n by omega) hstep.2
        simp only [hz_ne, ↓reduceIte] at hstep
        have htake_get : ∀ (m : ℕ) (k : ℕ) (hk : k < (z.take m).length),
            (z.take m)[k]'hk = z k := fun m k hk => by
          have hk' : k < m := by rwa [ωSequence.length_take] at hk
          have h := ωSequence.get_extract (xs := z) (m := 0) (n := m) (k := k) (by omega)
          have heq : z.take m = z.extract 0 m := rfl
          have h1 : (z.take m)[k]'hk =
            (z.extract 0 m)[k]'(by rw [ωSequence.length_extract]; omega) :=
            by congr 1
          rw [h1, h, Nat.zero_add]
        have htake : z.take (i + 1) = z.take i ++ [z i] := by
          apply List.ext_getElem
          · simp [ωSequence.length_take]
          · intro k hk1 hk2
            rw [List.length_append, List.length_singleton, ωSequence.length_take] at hk2
            rw [htake_get (i + 1) k hk1]
            by_cases hki : k < i
            · rw [List.getElem_append_left (by rw [ωSequence.length_take]; exact hki)]
              exact (htake_get i k _).symm
            · have hkeq : k = i := by omega
              subst hkeq
              rw [List.getElem_append_right (by rw [ωSequence.length_take])]
              simp [ωSequence.length_take]
        rw [htake, FLTS.mtr_concat_eq]
        exact hstep
    have hstep_n := hrun.2 (n - 1)
    rw [hpref (n - 1) le_rfl, show n - 1 + 1 = n by omega, hn_none] at hstep_n
    change (if z (n - 1) = pad then _ ∧ none = none else none = some _) at hstep_n
    have hz_last : z (n - 1) = pad ∧ d.mtr d.start (z.take (n - 1)) ∈ d.accept := by
      by_cases hp : z (n - 1) = pad
      · simp only [hp, ↓reduceIte] at hstep_n; exact ⟨hp, hstep_n.1⟩
      · simp only [hp, ↓reduceIte] at hstep_n; exact absurd hstep_n.symm (Option.some_ne_none _)
    have htail : ∀ k, r (n + k) = none ∧ z (n + k) = pad := by
      intro k
      induction k with
      | zero =>
        refine ⟨hn_none, ?_⟩
        have hs := hrun.2 n
        rw [hn_none] at hs
        exact hs.1
      | succ k ih =>
        have hs1 := hrun.2 (n + k)
        rw [ih.1] at hs1
        have hr1 : r (n + (k + 1)) = none := hs1.2
        refine ⟨hr1, ?_⟩
        have hs2 := hrun.2 (n + (k + 1))
        rw [hr1] at hs2
        exact hs2.1
    refine ⟨z.take (n - 1), ?_, ?_⟩
    · rw [← hd]; exact hz_last.2
    · apply ωSequence.ext; intro t
      by_cases ht : t < n - 1
      · rw [ωSequence.get_append_left t _ _ (by rw [ωSequence.length_take]; exact ht)]
        have h := ωSequence.get_extract (xs := z) (m := 0) (n := n - 1) (k := t) (by omega)
        have h1 : (z.take (n - 1))[t]'(by rw [ωSequence.length_take]; exact ht) =
            (z.extract 0 (n - 1))[t]'(by rw [ωSequence.length_extract]; omega) := by congr 1
        rw [h1, h, Nat.zero_add]
      · conv_rhs => rw [show t = (z.take (n - 1)).length + (t - (n - 1)) by
          rw [ωSequence.length_take]; omega]
        rw [ωSequence.get_append_right]
        change z t = pad
        by_cases hteq : t = n - 1
        · rw [hteq]; exact hz_last.1
        · rw [show t = n + (t - n) by omega]; exact (htail (t - n)).2
  · rintro ⟨w, hwL, rfl⟩
    have hacc : d.mtr d.start w ∈ d.accept := by rw [← hd] at hwL; exact hwL
    have hpad_not : pad ∉ w := hno w hwL
    let r : ωSequence (Option Q) := ωSequence.mk fun i =>
      if i ≤ w.length then some (d.mtr d.start (w.take i)) else none
    refine ⟨r, ⟨by simp [r, B], fun i => ?_⟩, ?_⟩
    · by_cases hlt : i < w.length
      · have hle1 : i ≤ w.length := le_of_lt hlt
        have hle2 : i + 1 ≤ w.length := hlt
        have hne : w[i]'hlt ≠ pad := fun h => hpad_not (h ▸ List.getElem_mem hlt)
        rw [ωSequence.get_append_left i w _ hlt]
        change B.Tr (if i ≤ w.length then _ else _) (w[i]'hlt) (if i + 1 ≤ w.length then _ else _)
        simp only [hle1, hle2, ↓reduceIte, B, hne]
        rw [List.take_succ_eq_append_getElem hlt, FLTS.mtr_concat_eq]
      · by_cases heq : i = w.length
        · subst heq
          have hget : (w ++ω ωSequence.const pad) w.length = pad := by
            conv_lhs => rw [show w.length = w.length + 0 by omega]
            rw [ωSequence.get_append_right]; rfl
          rw [hget]
          change B.Tr (if w.length ≤ w.length then _ else _) pad
            (if w.length + 1 ≤ w.length then _ else _)
          simp only [le_refl, show ¬ w.length + 1 ≤ w.length by omega, ↓reduceIte, B,
            List.take_length, hacc, and_self]
        · have hget : (w ++ω ωSequence.const pad) i = pad := by
            conv_lhs => rw [show i = w.length + (i - w.length) by omega]
            rw [ωSequence.get_append_right]; rfl
          rw [hget]
          change B.Tr (if i ≤ w.length then _ else _) pad (if i + 1 ≤ w.length then _ else _)
          simp only [show ¬ i ≤ w.length by omega, show ¬ i + 1 ≤ w.length by omega,
            ↓reduceIte, B, and_self]
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N (w.length + 1), le_max_left _ _, ?_⟩
      change (if max N (w.length + 1) ≤ w.length then _ else none) ∈ ({none} : Set (Option Q))
      simp [show ¬ max N (w.length + 1) ≤ w.length by omega]

/-- Every automatic partial order is `ω`-automatic. -/
theorem isOmegaAutomaticPartialOrder_of_isAutomatic {V : Type*} [PartialOrder V]
    (hV : IsAutomaticPartialOrder V) : IsOmegaAutomaticPartialOrder V := by
  classical
  obtain ⟨Γ, hfinΓ, ⟨P⟩⟩ := isAutomaticPartialOrder_iff.mp hV
  rw [isOmegaAutomaticPartialOrder_iff]
  by_cases hneV : Nonempty V
  · let enc : List Γ → ωSequence (Option Γ) := fun u =>
      u.map some ++ω ωSequence.const none
    have henc_inj : Function.Injective enc := fun u₁ u₂ hEq => by
      apply List.ext_getElem?
      intro i
      have hi := congrArg (fun z : ωSequence (Option Γ) => z i) hEq
      have hget : ∀ u : List Γ, enc u i = u[i]? := fun u => by
        dsimp only [enc]
        by_cases h : i < u.length
        · rw [ωSequence.get_append_left i _ _ (by simp [h]), List.getElem_map,
            List.getElem?_eq_getElem h]
        · conv_lhs => rw [show i = (u.map some).length + (i - u.length) by simp; omega]
          rw [ωSequence.get_append_right, List.getElem?_eq_none (by omega)]; rfl
      rw [hget u₁, hget u₂] at hi; exact hi
    have hdom_reg : (ωLanguage.ofSet { z : ωSequence (Option Γ) |
        ∃ u ∈ P.dom, z = enc u }).IsRegular := by
      let Lsome : Language (Option Γ) := { w | ∃ u ∈ P.dom, w = u.map some }
      have hLsome_reg : Lsome.IsRegular := by
        obtain ⟨Q, hfinQ, d, hd⟩ := Language.IsRegular.iff_dfa.mp P.dom_regular
        let d' : DA.FinAcc (Option Q) (Option Γ) :=
          { tr := fun s o =>
              match s, o with
              | some q, some a => some (d.tr q a)
              | _, _ => none
            start := some d.start
            accept := { s | ∃ q ∈ d.accept, s = some q } }
        have hmtr : ∀ (w : List (Option Γ)) (q : Q),
            d'.mtr d'.start w = some q ↔
              ∃ u : List Γ, w = u.map some ∧ d.mtr d.start u = q := by
          intro w
          induction w using List.reverseRecOn with
          | nil =>
            intro q; simp only [FLTS.mtr_nil_eq, d', Option.some.injEq]
            constructor
            · rintro rfl; exact ⟨[], rfl, by simp⟩
            · rintro ⟨u, hu, rfl⟩
              have : u = [] := by cases u <;> simp at hu ⊢
              subst this; simp
          | append_singleton w o ih =>
            intro q; rw [FLTS.mtr_concat_eq]
            constructor
            · intro htr
              cases hprev : d'.mtr d'.start w with
              | none => rw [hprev] at htr; simp [d'] at htr
              | some p =>
                obtain ⟨u, rfl, rfl⟩ := (ih p).mp hprev
                rw [hprev] at htr
                cases o with
                | none => simp [d'] at htr
                | some a =>
                  simp only [d', Option.some.injEq] at htr
                  exact ⟨u ++ [a], by simp, by rw [FLTS.mtr_concat_eq, htr]⟩
            · rintro ⟨u, hu, rfl⟩
              rcases List.eq_nil_or_concat u with rfl | ⟨u', a, rfl⟩
              · simp at hu
              · rw [List.concat_eq_append] at *
                rw [List.map_append, List.map_singleton] at hu
                have h1 := List.append_inj_left' hu rfl
                have h2 : o = some a := by simpa [h1] using hu
                subst h1; subst h2
                rw [(ih (d.mtr d.start u')).mpr ⟨u', rfl, rfl⟩]
                simp [d', FLTS.mtr_concat_eq]
        rw [Language.IsRegular.iff_dfa]
        refine ⟨Option Q, inferInstance, d', ?_⟩
        ext w; change d'.mtr d'.start w ∈ d'.accept ↔ ∃ u ∈ P.dom, w = u.map some
        constructor
        · rintro ⟨q, hq, hst⟩
          obtain ⟨u, rfl, rfl⟩ := (hmtr w q).mp hst
          exact ⟨u, by rw [← hd]; exact hq, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          rw [← hd] at hu
          exact ⟨d.mtr d.start u, hu, (hmtr _ _).mpr ⟨u, rfl, rfl⟩⟩
      have hno : ∀ w ∈ Lsome, (none : Option Γ) ∉ w := by
        rintro _ ⟨u, _, rfl⟩ hmem
        obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
        exact Option.some_ne_none a ha
      have hEq : ωLanguage.ofSet { z : ωSequence (Option Γ) | ∃ u ∈ P.dom, z = enc u } =
          ωLanguage.ofSet { z : ωSequence (Option Γ) |
            ∃ w ∈ Lsome, z = w ++ω ωSequence.const none } := by
        apply ωLanguage.mem_ext; intro z
        change (∃ u ∈ P.dom, z = enc u) ↔ ∃ w ∈ Lsome, z = w ++ω ωSequence.const none
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u.map some, ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      rw [hEq]
      exact dfa_to_buchi_pad none Lsome hLsome_reg hno
    let Ldom : ωLanguage (Option Γ) := ωLanguage.ofSet { z | ∃ u ∈ P.dom, z = enc u }
    let fallback : V := Classical.choice hneV
    let map' : ωSequence (Option Γ) → V := fun z =>
      if h : ∃ u ∈ P.dom, z = enc u then P.map h.choose h.choose_spec.1 else fallback
    have hmap'_enc : ∀ (u : List Γ) (hu : u ∈ P.dom), map' (enc u) = P.map u hu := fun u hu => by
      have hex : ∃ u' ∈ P.dom, enc u = enc u' := ⟨u, hu, rfl⟩
      simp only [map', hex, ↓reduceDIte]
      have hu_eq : hex.choose = u := henc_inj hex.choose_spec.2.symm
      have hmap_congr : ∀ {u₁ u₂ : List Γ} (h1 : u₁ ∈ P.dom) (h2 : u₂ ∈ P.dom),
          u₁ = u₂ → P.map u₁ h1 = P.map u₂ h2 := fun _ _ h => by subst h; rfl
      exact hmap_congr _ hu hu_eq
    have hbin_lift : ∀ {R : List Γ → List Γ → Prop},
        IsAutomaticBinRel R →
        IsOmegaAutomaticBinRel (fun x y => ∃ u v, R u v ∧ x = enc u ∧ y = enc v) := by
      intro R hRauto
      rw [isAutomaticBinRel_iff] at hRauto
      have hno : ∀ w ∈ ({ w : List (Option Γ × Option Γ) |
          ∃ u v, R u v ∧ w = padConvolve u v } : Language (Option Γ × Option Γ)),
          (none, none) ∉ w := by
        rintro _ ⟨u, v, _, rfl⟩ hmem
        exact padConvolve_ne_none_none u v hmem rfl
      have hreg := dfa_to_buchi_pad (none, none) _ hRauto hno
      rw [isOmegaAutomaticBinRel_iff]
      have hEq : ωLanguage.ofSet { z : ωSequence (Option Γ × Option Γ) |
          ∃ u v, R u v ∧ z.map Prod.fst = enc u ∧ z.map Prod.snd = enc v } =
          ωLanguage.ofSet { z : ωSequence (Option Γ × Option Γ) |
            ∃ w ∈ ({ w | ∃ u v, R u v ∧ w = padConvolve u v } :
              Language (Option Γ × Option Γ)),
              z = w ++ω ωSequence.const (none, none) } := by
        apply ωLanguage.mem_ext; intro z
        change (∃ u v, R u v ∧ z.map Prod.fst = enc u ∧ z.map Prod.snd = enc v) ↔
          ∃ w, (∃ u v, R u v ∧ w = padConvolve u v) ∧ z = w ++ω ωSequence.const (none, none)
        have hconv : ∀ u v : List Γ,
            padConvolve u v ++ω ωSequence.const (none, none) =
              convolve₂ (enc u) (enc v) := fun u v => by
          apply ωSequence.ext; intro i
          have hget : ∀ w : List Γ, enc w i = w[i]? := fun w => by
            dsimp only [enc]
            by_cases h : i < w.length
            · rw [ωSequence.get_append_left i _ _ (by simp [h]), List.getElem_map,
                List.getElem?_eq_getElem h]
            · conv_lhs => rw [show i = (w.map some).length + (i - w.length) by simp; omega]
              rw [ωSequence.get_append_right, List.getElem?_eq_none (by omega)]; rfl
          rw [convolve₂_apply, hget u, hget v]
          by_cases hi : i < (padConvolve u v).length
          · rw [ωSequence.get_append_left i _ _ hi, padConvolve_getElem]
          · rw [padConvolve_length] at hi
            conv_lhs => rw [show i = (padConvolve u v).length + (i - (padConvolve u v).length) by
              rw [padConvolve_length]; omega]
            rw [ωSequence.get_append_right]
            change (none, none) = (u[i]?, v[i]?)
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        constructor
        · rintro ⟨u, v, hRuv, hf, hs⟩
          refine ⟨padConvolve u v, ⟨u, v, hRuv, rfl⟩, ?_⟩
          rw [hconv u v]
          apply ωSequence.ext; intro i
          rw [convolve₂_apply, ← hf, ← hs, ωSequence.get_map, ωSequence.get_map]
        · rintro ⟨_, ⟨u, v, hRuv, rfl⟩, rfl⟩
          refine ⟨u, v, hRuv, ?_, ?_⟩
          · rw [hconv u v]; apply ωSequence.ext; intro i; simp [ωSequence.get_map]
          · rw [hconv u v]; apply ωSequence.ext; intro i; simp [ωSequence.get_map]
      rw [hEq]; exact hreg
    have heq_auto : IsOmegaAutomaticBinRel (fun x y => x ∈ Ldom ∧ y ∈ Ldom ∧ map' x = map' y) := by
      have hEq : (fun x y => x ∈ Ldom ∧ y ∈ Ldom ∧ map' x = map' y) =
          (fun x y => ∃ u v, (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu = P.map v hv) ∧
            x = enc u ∧ y = enc v) := by
        funext x y; apply propext; constructor
        · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hmap⟩
          rw [hmap'_enc u hu, hmap'_enc v hv] at hmap
          exact ⟨u, v, ⟨hu, hv, hmap⟩, rfl, rfl⟩
        · rintro ⟨u, v, ⟨hu, hv, hmap⟩, rfl, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, by rw [hmap'_enc u hu, hmap'_enc v hv]; exact hmap⟩
      rw [hEq]
      exact hbin_lift P.eq_automatic
    have hle_auto : IsOmegaAutomaticBinRel (fun x y => x ∈ Ldom ∧ y ∈ Ldom ∧ map' x ≤ map' y) := by
      have hEq : (fun x y => x ∈ Ldom ∧ y ∈ Ldom ∧ map' x ≤ map' y) =
          (fun x y => ∃ u v, (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu ≤ P.map v hv) ∧
            x = enc u ∧ y = enc v) := by
        funext x y; apply propext; constructor
        · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hmap⟩
          rw [hmap'_enc u hu, hmap'_enc v hv] at hmap
          exact ⟨u, v, ⟨hu, hv, hmap⟩, rfl, rfl⟩
        · rintro ⟨u, v, ⟨hu, hv, hmap⟩, rfl, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, by rw [hmap'_enc u hu, hmap'_enc v hv]; exact hmap⟩
      rw [hEq]
      exact hbin_lift P.le_automatic
    refine ⟨Option Γ, inferInstance, ⟨⟨Ldom, hdom_reg, map', ?_, heq_auto, hle_auto⟩⟩⟩
    intro v
    obtain ⟨u, hu, rfl⟩ := P.map_surjective v
    exact ⟨enc u, ⟨u, hu, rfl⟩, hmap'_enc u hu⟩
  · have : IsEmpty V := not_nonempty_iff.mp hneV
    refine ⟨Empty, inferInstance, ⟨⟨⊥, ωLanguage.IsRegular.bot, fun x => (x 0).elim,
      fun v => (IsEmpty.false v).elim, ?_, ?_⟩⟩⟩
    · rw [isOmegaAutomaticBinRel_iff]
      convert ωLanguage.IsRegular.bot using 1
      apply ωLanguage.mem_ext; intro z; exact (z 0).1.elim
    · rw [isOmegaAutomaticBinRel_iff]
      convert ωLanguage.IsRegular.bot using 1
      apply ωLanguage.mem_ext; intro z; exact (z 0).1.elim

/-! ### Direction `(→)`: Countable ω-automatic partial orders are automatic -/

/-- Every countable `ω`-automatic partial order is automatic (Bárány–Kaiser–Rubin 2008). -/
theorem isAutomaticPartialOrder_of_countable_omegaAutomatic {V : Type} [PartialOrder V]
    (hV : IsOmegaAutomaticPartialOrder V) (hcard : #V ≤ ℵ₀) :
    IsAutomaticPartialOrder V := by
  classical
  rw [isAutomaticPartialOrder_iff]
  by_cases hneV : Nonempty V
  · obtain ⟨Γ, hfinΓ, ⟨P⟩⟩ := isOmegaAutomaticPartialOrder_iff.mp hV
    obtain ⟨nΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin Γ
    let : LinearOrder Γ := LinearOrder.lift' eΓ eΓ.injective
    obtain ⟨L', m, us, vs, hL'_reg, hL'_sub, _, hL'_surj, hL'_per⟩ :=
      countable_omegaAutomatic_inj_presentation P.dom_regular P.map P.map_surjective P.eq_automatic
        hcard
    have hm_pos : 0 < m := by
      obtain ⟨v₀⟩ := hneV
      obtain ⟨x₀, hx₀, _⟩ := hL'_surj v₀
      obtain ⟨j₀, _⟩ := hL'_per x₀ hx₀
      exact Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ j₀))
    let y : Fin m → ωSequence Γ := fun j => periodicWord (us j) (vs j)
    let C : Fin m → ωLanguage Γ := fun j =>
      L' ⊓ ωLanguage.ofSet { z | ∃ w ∈ ωLanguage.ofSet {y j}, ultimatelyEqual w z }
    have hC_reg : ∀ j, (C j).IsRegular := fun j =>
      hL'_reg.inf ((ultimatelyEqual_isOmegaAutomatic Γ).image_regular
        (isRegular_singleton_periodicWord (us j) (vs j)))
    have hC_iff : ∀ j z, z ∈ C j ↔ z ∈ L' ∧ ultimatelyEqual (y j) z := fun j z => by
      change (z ∈ L' ∧ ∃ w ∈ ({y j} : Set (ωSequence Γ)), ultimatelyEqual w z) ↔ _
      simp
    let D : Fin m → ωLanguage Γ := fun j =>
      C j ⊓ (⨆ i ∈ ({ i : Fin m | i < j } : Set (Fin m)), C i)ᶜ
    have hD_reg : ∀ j, (D j).IsRegular := fun j =>
      (hC_reg j).inf (isRegular_compl (ωLanguage.IsRegular.iSup fun i _ => hC_reg i))
    have hD_sub_C : ∀ j, D j ≤ C j := fun _ => inf_le_left
    have hD_sub_L' : ∀ j, D j ≤ L' := fun j z hz => ((hC_iff j z).mp (hD_sub_C j hz)).1
    have hD_cov : ∀ z ∈ L', ∃ j, z ∈ D j := by
      intro z hz
      have hex : ∃ n : ℕ, ∃ h : n < m, z ∈ C ⟨n, h⟩ := by
        obtain ⟨j, hj⟩ := hL'_per z hz
        exact ⟨j.1, j.2, (hC_iff j z).mpr ⟨hz, hj⟩⟩
      let j₀ : Fin m := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
      refine ⟨j₀, (Nat.find_spec hex).2, ?_⟩
      intro hmem
      obtain ⟨i, hi⟩ := ωLanguage.mem_iSup.mp hmem
      obtain ⟨hlt, hiC⟩ := ωLanguage.mem_iSup.mp hi
      exact Nat.find_min hex hlt ⟨i.2, hiC⟩
    let Pper : ℕ := ∏ j : Fin m, (vs j).val.length
    have hPper_pos : 0 < Pper := Finset.prod_pos fun j _ => (vs j).val_length_pos
    have hdvd_Pper : ∀ j : Fin m, (vs j).val.length ∣ Pper := fun j =>
      Finset.dvd_prod_of_mem (fun i => (vs i).val.length) (Finset.mem_univ j)
    let Mpre : ℕ := (Finset.univ.sup fun j : Fin m => (us j).length) + 1
    let Bnum : ℕ := Mpre / Pper + 1
    have hBnum_pos : 0 < Bnum := Nat.succ_pos _
    let Npre : ℕ := Bnum * Pper
    have hNpre_gt : ∀ j : Fin m, (us j).length < Npre := fun j => by
      have h1 : (us j).length ≤ Finset.univ.sup fun i : Fin m => (us i).length :=
        Finset.le_sup (f := fun i : Fin m => (us i).length) (Finset.mem_univ j)
      have h2 : Mpre < Bnum * Pper := by
        dsimp only [Bnum]
        rw [Nat.succ_mul]
        have hdm : Mpre / Pper * Pper + Mpre % Pper = Mpre := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod Mpre Pper
        have hmod := Nat.mod_lt Mpre hPper_pos
        omega
      omega
    have hy_per : ∀ (j : Fin m) (t : ℕ), Npre ≤ t → y j (t + Pper) = y j t := by
      intro j t ht
      have hu_lt := hNpre_gt j
      dsimp only [y]
      rw [periodicWord_eq]
      have h1 : t = (us j).length + (t - (us j).length) := by omega
      have h2 : t + Pper = (us j).length + (t - (us j).length + Pper) := by omega
      conv_lhs => rw [h2, ωSequence.get_append_right]
      conv_rhs => rw [h1, ωSequence.get_append_right]
      obtain ⟨q, hq⟩ := hdvd_Pper j
      rw [hq, show t - (us j).length + (vs j).val.length * q =
          q * (vs j).val.length + (t - (us j).length) by ring_nf]
      exact flatten_const_get_add_mul (vs j) q (t - (us j).length)
    let Block := Fin Pper → Γ
    let tailBlk : Fin m → Block := fun j r => y j (Npre + r.1)
    have hy_tail : ∀ (j : Fin m) (k : ℕ) (r : Fin Pper), Bnum ≤ k →
        y j (k * Pper + r.1) = tailBlk j r := by
      intro j k r hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => simp [tailBlk, Npre]
      | succ d ih =>
        rw [show (Bnum + (d + 1)) * Pper + r.1 = ((Bnum + d) * Pper + r.1) + Pper by ring_nf,
          hy_per j _ (by
            have : Npre ≤ (Bnum + d) * Pper := Nat.mul_le_mul_right Pper (Nat.le_add_right _ _)
            omega)]
        exact ih
    let tailWord : Fin m → NonemptyWord Γ := fun j =>
      ⟨List.ofFn (tailBlk j), by rw [← List.length_pos_iff, List.length_ofFn]; exact hPper_pos⟩
    let tailSeq : Fin m → ωSequence Γ := fun j =>
      NonemptyWord.flatten (ωSequence.const (tailWord j))
    have htailSeq_get : ∀ (j : Fin m) (n : ℕ) (r : Fin Pper),
        tailSeq j (n * Pper + r.1) = tailBlk j r := fun j n r => by
      dsimp only [tailSeq]
      have hlen : (tailWord j).val.length = Pper := List.length_ofFn
      have h1 := flatten_const_get_add_mul (tailWord j) n r.1
      rw [hlen] at h1
      rw [h1, flatten_const_get]
      simp [tailWord, hlen, Nat.mod_eq_of_lt r.2]
    let blkOf : ωSequence Γ → ℕ → Block := fun z n r => z (n * Pper + r.1)
    let flatBlks : List Block → List Γ := fun bs => bs.flatMap fun b => List.ofFn b
    have hflatBlks_len : ∀ bs : List Block, (flatBlks bs).length = bs.length * Pper := fun bs => by
      induction bs with
      | nil => simp [flatBlks]
      | cons b bs ih =>
        simp only [flatBlks, List.flatMap_cons, List.length_append, List.length_ofFn,
          List.length_cons, Nat.succ_mul, Nat.add_comm Pper]
        rw [ih]
    have hflatBlks_get : ∀ (bs : List Block) (n : ℕ) (hn : n < bs.length) (r : Fin Pper),
        (flatBlks bs)[n * Pper + r.1]'(by
          rw [hflatBlks_len]
          have := Nat.mul_le_mul_right Pper hn; rw [Nat.succ_mul] at this; omega) =
          (bs[n]'hn) r := by
      intro bs
      induction bs with
      | nil => intro _ hn; simp at hn
      | cons b bs ih =>
        intro n hn r
        cases n with
        | zero =>
          simp only [flatBlks, List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
            List.getElem_cons_zero]
          rw [List.getElem_append_left (by simp [r.2]), List.getElem_ofFn]
        | succ n =>
          simp only [flatBlks, List.flatMap_cons, List.getElem_cons_succ]
          have hge : (List.ofFn b).length ≤ (n + 1) * Pper + r.1 := by
            rw [List.length_ofFn, Nat.succ_mul]; omega
          rw [List.getElem_append_right hge]
          have hsub : (n + 1) * Pper + r.1 - (List.ofFn b).length = n * Pper + r.1 := by
            rw [List.length_ofFn, Nat.succ_mul]; omega
          have hn' : n < bs.length := by simpa using hn
          convert ih n hn' r using 2
    let dec : Fin m → List Block → ωSequence Γ := fun j bs => flatBlks bs ++ω tailSeq j
    have hdec_lt : ∀ (j : Fin m) (bs : List Block) (n : ℕ) (hn : n < bs.length) (r : Fin Pper),
        dec j bs (n * Pper + r.1) = (bs[n]'hn) r := fun j bs n hn r => by
      dsimp only [dec]
      rw [ωSequence.get_append_left _ _ _ (by
        rw [hflatBlks_len]; have := Nat.mul_le_mul_right Pper hn; rw [Nat.succ_mul] at this; omega)]
      exact hflatBlks_get bs n hn r
    have hdec_ge : ∀ (j : Fin m) (bs : List Block) (n : ℕ) (hn : bs.length ≤ n) (r : Fin Pper),
        dec j bs (n * Pper + r.1) = tailBlk j r := fun j bs n hn r => by
      dsimp only [dec]
      have hidx : n * Pper + r.1 = (flatBlks bs).length + ((n - bs.length) * Pper + r.1) := by
        rw [hflatBlks_len]
        have : bs.length + (n - bs.length) = n := by omega
        conv_lhs => rw [← this, Nat.add_mul]
        omega
      rw [hidx, ωSequence.get_append_right]
      exact htailSeq_get j (n - bs.length) r
    let Alph := Fin m ⊕ Block
    let K : Language Alph :=
      { w : List Alph | ∃ (j : Fin m) (bs : List Block),
          w = Sum.inl j :: bs.map Sum.inr ∧
          Bnum ≤ bs.length ∧
          (∀ hgt : Bnum < bs.length, bs[bs.length - 1]'(by omega) ≠ tailBlk j) ∧
          dec j bs ∈ D j }
    have hK_reg : K.IsRegular := by
      have hex_semi : ∀ j : Fin m,
          ∃ (S₁ Sω : Type) (_ : Finite S₁) (_ : Finite Sω)
            (S : OmegaSemigroup S₁ Sω) (A : Set Sω)
            (η : OmegaSemigroupHom (freeOmegaSemigroup Γ) S),
            ∀ z, η.toOmega z ∈ A ↔ z ∈ D j := fun j => by
        obtain ⟨S₁, Sω, h1, h2, S, A, η, hEq⟩ := (isRegular_iff_omegaSemigroup (D j)).mp (hD_reg j)
        exact ⟨S₁, Sω, h1, h2, S, A, η, fun z =>
          (iff_of_eq (congrArg (fun (L : ωLanguage Γ) => z ∈ L) hEq)).symm⟩
      choose S₁ Sω hfinS₁ hfinSω Sfam Afam ηfam hAfam using hex_semi
      let Q : Type := Option (Σ j : Fin m, Fin (Bnum + 2) × Bool × Option (S₁ j))
      have : Finite Q := by
        have : ∀ j : Fin m, Finite (Fin (Bnum + 2) × Bool × Option (S₁ j)) := fun _ =>
          inferInstance
        exact inferInstance
      let stepCnt : Fin (Bnum + 2) → Fin (Bnum + 2) := fun c =>
        if h : c.1 + 1 < Bnum + 2 then ⟨c.1 + 1, h⟩ else c
      let blkWord : Block → NonemptyWord Γ := fun b =>
        ⟨List.ofFn b, by rw [← List.length_pos_iff, List.length_ofFn]; exact hPper_pos⟩
      let dK : DA.FinAcc (Option Q) Alph :=
        { tr := fun st sym =>
            match st, sym with
            | some none, Sum.inl j => some (some ⟨j, ⟨0, by omega⟩, false, none⟩)
            | some (some ⟨j, c, _, optS⟩), Sum.inr b =>
              let s' := match optS with
                | none => (ηfam j).toPlus (blkWord b)
                | some s => (Sfam j).mul s ((ηfam j).toPlus (blkWord b))
              some (some ⟨j, stepCnt c, decide (b = tailBlk j), some s'⟩)
            | _, _ => none
          start := some none
          accept := { st | ∃ j c lastC s,
            st = some (some ⟨j, c, lastC, some s⟩) ∧
            ((c.1 = Bnum) ∨ (c.1 = Bnum + 1 ∧ lastC = false)) ∧
            (Sfam j).act s ((ηfam j).toOmega (tailSeq j)) ∈ Afam j } }
      have hmtr_bs : ∀ (j : Fin m) (bs : List Block),
          dK.mtr (some (some ⟨j, ⟨0, by omega⟩, false, none⟩)) (bs.map Sum.inr) =
            some (some ⟨j,
              ⟨min bs.length (Bnum + 1), by omega⟩,
              if h : bs.length = 0 then false
                else decide (bs[bs.length - 1]'(by omega) = tailBlk j),
              if h : bs = [] then none else some ((ηfam j).toPlus ⟨flatBlks bs, by
                rw [← List.length_pos_iff, hflatBlks_len]
                exact Nat.mul_pos (List.length_pos_of_ne_nil h) hPper_pos⟩)⟩) := by
        intro j bs
        induction bs using List.reverseRecOn with
        | nil => simp [dK]
        | append_singleton bs b ih =>
          rw [List.map_append, List.map_singleton, FLTS.mtr_concat_eq, ih]
          dsimp only [dK]
          congr 1; congr 1; congr 1
          refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
          · dsimp only [stepCnt]
            split_ifs <;> simp <;> omega
          · simp
          · have hne : bs ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
            simp only [hne, ↓reduceDIte]
            by_cases hbs : bs = []
            · subst hbs
              simp only [↓reduceDIte, Option.some.injEq]
              congr 1; apply NonemptyWord.ext; simp [blkWord, flatBlks]
            · simp only [hbs, ↓reduceDIte, Option.some.injEq]
              rw [← (ηfam j).map_mul]
              congr 1; apply NonemptyWord.ext
              rw [freeOmegaSemigroup_mul, NonemptyWord.append_val]
              simp [flatBlks, blkWord]
      have hmtr_none : ∀ w : List Alph, dK.mtr none w = none := fun w => by
        induction w using List.reverseRecOn with
        | nil => simp
        | append_singleton w a ih => rw [FLTS.mtr_concat_eq, ih]
      rw [Language.IsRegular.iff_dfa]
      refine ⟨Option Q, inferInstance, dK, ?_⟩
      ext w
      change dK.mtr dK.start w ∈ dK.accept ↔ w ∈ K
      cases w with
      | nil =>
        constructor
        · rintro ⟨_, _, _, _, h, _⟩; simp [dK] at h
        · rintro ⟨_, _, h, _⟩; simp at h
      | cons a rest =>
        cases a with
        | inr b =>
          rw [flts_mtr_cons]
          have h1 : dK.tr dK.start (Sum.inr b) = none := rfl
          rw [h1, hmtr_none]
          constructor
          · rintro ⟨_, _, _, _, h, _⟩; simp at h
          · rintro ⟨_, _, h, _⟩; simp at h
        | inl j =>
          rw [flts_mtr_cons]
          change dK.mtr (some (some ⟨j, ⟨0, by omega⟩, false, none⟩)) rest ∈ dK.accept ↔ _
          by_cases hrest : ∃ bs : List Block, rest = bs.map Sum.inr
          · obtain ⟨bs, rfl⟩ := hrest
            rw [hmtr_bs j bs]
            have hne_of_ge : ∀ hge : Bnum ≤ bs.length, bs ≠ [] := fun hge h => by
              subst h; simp [Bnum] at hge
            constructor
            · rintro ⟨j', c, lastC, s, hEq, hcond, hacc⟩
              have hEq' := Option.some.inj (Option.some.inj hEq)
              obtain ⟨rfl, hEq2⟩ := Sigma.mk.inj_iff.mp hEq'
              have hEq2 := eq_of_heq hEq2
              have h1 : c = ⟨min bs.length (Bnum + 1), by omega⟩ := (Prod.mk.inj hEq2).1.symm
              have h23 := (Prod.mk.inj hEq2).2
              have h2 : lastC = (if h : bs.length = 0 then false
                  else decide (bs[bs.length - 1]'(by omega) = tailBlk j)) :=
                (Prod.mk.inj h23).1.symm
              have hs_eq := (Prod.mk.inj h23).2
              subst h1; subst h2
              have hge : Bnum ≤ bs.length := by
                rcases hcond with h1 | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
              have hbs_ne : bs ≠ [] := hne_of_ge hge
              simp only [hbs_ne, ↓reduceDIte, Option.some.injEq] at hs_eq
              subst hs_eq
              refine ⟨j, bs, rfl, hge, ?_, ?_⟩
              · intro hgt
                rcases hcond with h1 | ⟨_, h2⟩
                · dsimp at h1; omega
                · have hne0 : bs.length ≠ 0 := by omega
                  simp only [hne0, ↓reduceDIte, decide_eq_false_iff_not] at h2
                  exact h2
              · rw [← hAfam j]
                dsimp only [dec]
                rw [← freeOmegaSemigroup_act (⟨flatBlks bs, by
                  rw [← List.length_pos_iff, hflatBlks_len]
                  exact Nat.mul_pos (List.length_pos_of_ne_nil hbs_ne) hPper_pos⟩ : NonemptyWord Γ),
                  (ηfam j).map_act]
                exact hacc
            · rintro ⟨j', bs', hEq, hge, hlast, hdec⟩
              have hj_eq : j = j' := Sum.inl.inj (List.cons.inj hEq).1
              have hbs_map : bs.map Sum.inr = bs'.map Sum.inr := (List.cons.inj hEq).2
              subst hj_eq
              have hbs_eq : bs = bs' := List.map_injective_iff.mpr Sum.inr_injective hbs_map
              subst hbs_eq
              have hbs_ne : bs ≠ [] := hne_of_ge hge
              refine ⟨j, ⟨min bs.length (Bnum + 1), by omega⟩,
                if h : bs.length = 0 then false
                  else decide (bs[bs.length - 1]'(by omega) = tailBlk j),
                (ηfam j).toPlus ⟨flatBlks bs, by
                  rw [← List.length_pos_iff, hflatBlks_len]
                  exact Nat.mul_pos (List.length_pos_of_ne_nil hbs_ne) hPper_pos⟩,
                by simp [hbs_ne], ?_, ?_⟩
              · by_cases heq : bs.length = Bnum
                · left; dsimp; omega
                · right
                  have hgt : Bnum < bs.length := by omega
                  refine ⟨by dsimp; omega, ?_⟩
                  have hne0 : bs.length ≠ 0 := by omega
                  simp only [hne0, ↓reduceDIte, decide_eq_false_iff_not]
                  exact hlast hgt
              · rw [← (ηfam j).map_act, freeOmegaSemigroup_act]
                exact (hAfam j _).mpr hdec
          · have hnone : dK.mtr (some (some ⟨j, ⟨0, by omega⟩, false, none⟩)) rest = none := by
              have hbad : ∃ (p q : List Alph) (j' : Fin m), rest = p ++ Sum.inl j' :: q := by
                have hex_inl : ∃ x ∈ rest, ∃ j' : Fin m, x = Sum.inl j' := by
                  by_contra hall; push Not at hall
                  apply hrest
                  refine ⟨rest.map (fun x => match x with
                    | Sum.inr b => b
                    | Sum.inl _ => tailBlk ⟨0, hm_pos⟩), ?_⟩
                  apply List.ext_getElem
                  · simp
                  · intro i hi1 hi2
                    rw [List.getElem_map, List.getElem_map]
                    cases h : rest[i]'hi1 with
                    | inr b => rfl
                    | inl j' => exact absurd h (hall _ (List.getElem_mem hi1) j')
                obtain ⟨_, hx, j', rfl⟩ := hex_inl
                obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
                exact ⟨p, q, j', rfl⟩
              obtain ⟨p, q, j', rfl⟩ := hbad
              rw [FLTS.mtr_append_eq, flts_mtr_cons]
              have htr_none : ∀ s : Option Q, s ≠ some none → dK.tr s (Sum.inl j') = none := by
                intro s hs; cases s with
                | none => rfl
                | some o => cases o with
                  | none => exact absurd rfl hs
                  | some _ => rfl
              have hp_ne : dK.mtr (some (some ⟨j, ⟨0, by omega⟩, false, none⟩)) p ≠ some none := by
                clear q hrest
                induction p using List.reverseRecOn with
                | nil => simp
                | append_singleton p x ih =>
                  rw [FLTS.mtr_concat_eq]
                  cases hst : dK.mtr _ p with
                  | none => simp [dK]
                  | some o => cases o with
                    | none => exact absurd hst ih
                    | some _ => cases x <;> simp [dK]
              rw [htr_none _ hp_ne, hmtr_none]
            rw [hnone]
            constructor
            · rintro ⟨_, _, _, _, h, _⟩; simp at h
            · rintro ⟨_, bs, hEq, _⟩; exact (hrest ⟨bs, (List.cons.inj hEq).2⟩).elim
    let decWord : List Alph → ωSequence Γ := fun w =>
      if h : ∃ (j : Fin m) (bs : List Block), w = Sum.inl j :: bs.map Sum.inr then
        dec h.choose h.choose_spec.choose
      else tailSeq ⟨0, hm_pos⟩
    have hdecWord_eq : ∀ (j : Fin m) (bs : List Block),
        decWord (Sum.inl j :: bs.map Sum.inr) = dec j bs := fun j bs => by
      dsimp only [decWord]
      split_ifs with hex
      · have hspec := hex.choose_spec.choose_spec
        have hj : hex.choose = j := (Sum.inl.inj (List.cons.inj hspec).1).symm
        have hbs : hex.choose_spec.choose = bs :=
          (List.map_injective_iff.mpr Sum.inr_injective (List.cons.inj hspec).2).symm
        congr 1
      · exact absurd ⟨j, bs, rfl⟩ hex
    let mapAuto : List Alph → V := fun w => P.map (decWord w)
    have hsurj_auto : ∀ v : V, ∃ w ∈ K, mapAuto w = v := by
      intro v
      obtain ⟨z, hzL', rfl⟩ := hL'_surj v
      obtain ⟨j, hzD⟩ := hD_cov z hzL'
      have hue : ultimatelyEqual (y j) z := ((hC_iff j z).mp (hD_sub_C j hzD)).2
      obtain ⟨M, hM⟩ := ultimatelyEqual_iff.mp hue
      have hex_k : ∃ k : ℕ, Bnum ≤ k ∧ ∀ n ≥ k, blkOf z n = tailBlk j := by
        refine ⟨max Bnum (M / Pper + 1), le_max_left _ _, fun n hn => ?_⟩
        funext r
        have hgeM : M ≤ n * Pper + r.1 := by
          have h1 : M / Pper + 1 ≤ n := le_trans (le_max_right _ _) hn
          have h2 : (M / Pper + 1) * Pper ≤ n * Pper := Nat.mul_le_mul_right Pper h1
          have h3 : M < (M / Pper + 1) * Pper := by
            rw [Nat.succ_mul]
            have hdm := Nat.div_add_mod M Pper
            have hml := Nat.mod_lt M hPper_pos
            rw [Nat.mul_comm] at hdm
            omega
          omega
        have hgeB : Bnum ≤ n := le_trans (le_max_left _ _) hn
        dsimp only [blkOf]
        rw [← hM _ hgeM, hy_tail j n r hgeB]
      let k := Nat.find hex_k
      have hk_spec := Nat.find_spec hex_k
      let bs : List Block := (List.range k).map (blkOf z)
      have hbs_len : bs.length = k := by simp [bs]
      have hdec_eq : dec j bs = z := by
        apply ωSequence.ext; intro t
        set n := t / Pper
        set r := t % Pper
        have hr : r < Pper := Nat.mod_lt t hPper_pos
        have ht : t = n * Pper + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t Pper).symm
        rw [ht]
        by_cases hlt : n < k
        · rw [hdec_lt j bs n (hbs_len.symm ▸ hlt) ⟨r, hr⟩]
          simp [bs, blkOf]
        · rw [hdec_ge j bs n (by rw [hbs_len]; omega) ⟨r, hr⟩, ← hk_spec.2 n (by omega)]
      refine ⟨Sum.inl j :: bs.map Sum.inr, ⟨j, bs, rfl, hbs_len.symm ▸ hk_spec.1, ?_,
        hdec_eq.symm ▸ hzD⟩, ?_⟩
      · intro hgt hlast
        have hprev : Bnum ≤ k - 1 ∧ ∀ n ≥ k - 1, blkOf z n = tailBlk j := by
          refine ⟨by omega, fun n hn => ?_⟩
          by_cases hne : n = k - 1
          · rw [hne]
            have hget : bs[bs.length - 1]'(by omega) = blkOf z (k - 1) := by
              simp [bs, hbs_len]
            exact hget.symm.trans hlast
          · exact hk_spec.2 n (by omega)
        exact Nat.find_min hex_k (show k - 1 < k by omega) hprev
      · dsimp only [mapAuto]; rw [hdecWord_eq, hdec_eq]
    have hlift_rel : ∀ (R : ωSequence Γ → ωSequence Γ → Prop),
        IsOmegaAutomaticBinRel R →
        IsAutomaticBinRel (fun u v => u ∈ K ∧ v ∈ K ∧ R (decWord u) (decWord v)) := by
      intro R hR
      obtain ⟨T₁, Tω, hfinT₁, hfinT₂, T, Bacc, δ, hBacc⟩ :=
        (isRegular_iff_omegaSemigroup _).mp ((isOmegaAutomaticBinRel_iff).mp hR)
      have hBacc_iff : ∀ x y : ωSequence Γ,
          δ.toOmega (convolve₂ x y) ∈ Bacc ↔ R x y := fun x y => by
        have h1 := iff_of_eq (congrArg (fun L : ωLanguage (Γ × Γ) => convolve₂ x y ∈ L) hBacc)
        have hf : (convolve₂ x y).map Prod.fst = x := by ext t; simp [ωSequence.get_map]
        have hs : (convolve₂ x y).map Prod.snd = y := by ext t; simp [ωSequence.get_map]
        change R ((convolve₂ x y).map Prod.fst) ((convolve₂ x y).map Prod.snd) ↔ _ at h1
        rw [hf, hs] at h1; exact h1.symm
      let pairWord : Block → Block → NonemptyWord (Γ × Γ) := fun b₁ b₂ =>
        ⟨List.ofFn fun r : Fin Pper => (b₁ r, b₂ r),
          by rw [← List.length_pos_iff, List.length_ofFn]; exact hPper_pos⟩
      let Qrel : Type := Option (Option (Fin m × Fin m × Option T₁))
      let dRel : DA.FinAcc Qrel (Option Alph × Option Alph) :=
        { tr := fun st sym =>
            match st, sym with
            | some none, (some (Sum.inl j₁), some (Sum.inl j₂)) =>
              some (some (j₁, j₂, none))
            | some (some (j₁, j₂, optT)), (o₁, o₂) =>
              let ob₁ : Option Block := match o₁ with
                | some (Sum.inr b) => some b
                | none => some (tailBlk j₁)
                | some (Sum.inl _) => none
              let ob₂ : Option Block := match o₂ with
                | some (Sum.inr b) => some b
                | none => some (tailBlk j₂)
                | some (Sum.inl _) => none
              match ob₁, ob₂ with
              | some b₁, some b₂ =>
                let w := δ.toPlus (pairWord b₁ b₂)
                let t' := match optT with | none => w | some t => T.mul t w
                some (some (j₁, j₂, some t'))
              | _, _ => none
            | _, _ => none
          start := some none
          accept := { st | ∃ j₁ j₂ t, st = some (some (j₁, j₂, some t)) ∧
            T.act t (δ.toOmega (convolve₂ (tailSeq j₁) (tailSeq j₂))) ∈ Bacc } }
      have hmtr_run : ∀ (j₁ j₂ : Fin m) (bs₁ bs₂ : List Block)
          (hpos : 0 < max bs₁.length bs₂.length),
          dRel.mtr dRel.start
            (padConvolve (Sum.inl j₁ :: bs₁.map Sum.inr) (Sum.inl j₂ :: bs₂.map Sum.inr)) =
            some (some (j₁, j₂, some (δ.toPlus
              ⟨(List.range (max bs₁.length bs₂.length)).flatMap fun n =>
                (pairWord (bs₁.getD n (tailBlk j₁)) (bs₂.getD n (tailBlk j₂))).val,
              by
                rw [← List.length_pos_iff, List.length_flatMap]
                have hmp : ((List.range (max bs₁.length bs₂.length)).map fun n =>
                    (pairWord (bs₁.getD n (tailBlk j₁))
                      (bs₂.getD n (tailBlk j₂))).val.length) =
                    List.replicate (max bs₁.length bs₂.length) Pper := by
                  apply List.ext_getElem <;> simp [pairWord]
                rw [hmp, List.sum_replicate, smul_eq_mul]
                exact Nat.mul_pos hpos hPper_pos⟩))) := by
        intro j₁ j₂ bs₁ bs₂ hpos
        simp only [padConvolve_cons_cons, flts_mtr_cons]
        change dRel.mtr (some (some (j₁, j₂, none)))
          (padConvolve (bs₁.map Sum.inr) (bs₂.map Sum.inr)) = _
        have hstep : ∀ (n : ℕ) (h : n ≤ max bs₁.length bs₂.length),
            dRel.mtr (some (some (j₁, j₂, none)))
              ((padConvolve (bs₁.map Sum.inr) (bs₂.map Sum.inr)).take n) =
              some (some (j₁, j₂,
                if hn : n = 0 then none
                else some (δ.toPlus
                  ⟨(List.range n).flatMap fun r =>
                    (pairWord (bs₁.getD r (tailBlk j₁)) (bs₂.getD r (tailBlk j₂))).val,
                  by
                    rw [← List.length_pos_iff, List.length_flatMap]
                    have hmp : ((List.range n).map fun r =>
                        (pairWord (bs₁.getD r (tailBlk j₁))
                          (bs₂.getD r (tailBlk j₂))).val.length) =
                        List.replicate n Pper := by
                      apply List.ext_getElem <;> simp [pairWord]
                    rw [hmp, List.sum_replicate, smul_eq_mul]
                    exact Nat.mul_pos (Nat.pos_of_ne_zero hn) hPper_pos⟩))) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro hle
            have hlt_pad : n < (padConvolve (bs₁.map (Sum.inr : Block → Alph))
                (bs₂.map (Sum.inr : Block → Alph))).length := by
              rw [padConvolve_length, List.length_map, List.length_map]; omega
            rw [List.take_succ_eq_append_getElem hlt_pad, FLTS.mtr_concat_eq, ih (by omega),
              padConvolve_getElem]
            have hget1 : (bs₁.map (Sum.inr : Block → Alph))[n]? =
                (bs₁[n]?).map (Sum.inr : Block → Alph) := List.getElem?_map
            have hget2 : (bs₂.map (Sum.inr : Block → Alph))[n]? =
                (bs₂[n]?).map (Sum.inr : Block → Alph) := List.getElem?_map
            rw [hget1, hget2]
            have htr_step : ∀ (optT : Option T₁) (o₁ o₂ : Option Block),
                dRel.tr (some (some (j₁, j₂, optT)))
                  (o₁.map (Sum.inr : Block → Alph), o₂.map (Sum.inr : Block → Alph)) =
                  some (some (j₁, j₂, some (match optT with
                    | none => δ.toPlus (pairWord (o₁.getD (tailBlk j₁)) (o₂.getD (tailBlk j₂)))
                    | some t =>
                      T.mul t (δ.toPlus (pairWord (o₁.getD (tailBlk j₁))
                        (o₂.getD (tailBlk j₂))))))) :=
              fun _ o₁ o₂ => by cases o₁ <;> cases o₂ <;> rfl
            rw [htr_step, ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
            simp only [Nat.succ_ne_zero, ↓reduceDIte]
            by_cases hn0 : n = 0
            · subst hn0
              simp only [↓reduceDIte]
              apply congrArg Option.some
              apply congrArg Option.some
              apply congrArg (fun x => (j₁, j₂, some (δ.toPlus x)))
              apply NonemptyWord.ext; simp
            · simp only [hn0, ↓reduceDIte]
              rw [← δ.map_mul]
              apply congrArg Option.some
              apply congrArg Option.some
              apply congrArg (fun x => (j₁, j₂, some (δ.toPlus x)))
              apply NonemptyWord.ext
              rw [freeOmegaSemigroup_mul, NonemptyWord.append_val]
              dsimp only
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlen_pad : (padConvolve (bs₁.map (Sum.inr : Block → Alph))
            (bs₂.map (Sum.inr : Block → Alph))).length = max bs₁.length bs₂.length := by
          rw [padConvolve_length, List.length_map, List.length_map]
        have hfin := hstep (max bs₁.length bs₂.length) le_rfl
        rw [← hlen_pad, List.take_length, hlen_pad] at hfin
        rw [hfin]; simp [show max bs₁.length bs₂.length ≠ 0 by omega]
      have hconv_eq : ∀ (j₁ j₂ : Fin m) (bs₁ bs₂ : List Block),
          ((List.range (max bs₁.length bs₂.length)).flatMap fun n =>
              (pairWord (bs₁.getD n (tailBlk j₁)) (bs₂.getD n (tailBlk j₂))).val) ++ω
            convolve₂ (tailSeq j₁) (tailSeq j₂) =
            convolve₂ (dec j₁ bs₁) (dec j₂ bs₂) := by
        intro j₁ j₂ bs₁ bs₂
        set N := max bs₁.length bs₂.length
        have hlen_pref : ((List.range N).flatMap fun n =>
            (pairWord (bs₁.getD n (tailBlk j₁)) (bs₂.getD n (tailBlk j₂))).val).length =
            N * Pper := by
          rw [List.length_flatMap]
          have hmap : ((List.range N).map fun n =>
              (pairWord (bs₁.getD n (tailBlk j₁)) (bs₂.getD n (tailBlk j₂))).val.length) =
              List.replicate N Pper := by
            apply List.ext_getElem <;> simp [pairWord]
          rw [hmap, List.sum_replicate, smul_eq_mul]
        apply ωSequence.ext; intro t
        set n := t / Pper
        set r := t % Pper
        have hr : r < Pper := Nat.mod_lt t hPper_pos
        have ht : t = n * Pper + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t Pper).symm
        rw [ht, convolve₂_apply]
        by_cases hn : n < N
        · have hlt : n * Pper + r < ((List.range N).flatMap fun n =>
              (pairWord (bs₁.getD n (tailBlk j₁)) (bs₂.getD n (tailBlk j₂))).val).length := by
            rw [hlen_pref]
            have := Nat.mul_le_mul_right Pper hn; rw [Nat.succ_mul] at this; omega
          rw [ωSequence.get_append_left _ _ _ hlt]
          have hget_f : ∀ (k : ℕ) (hk : n < k),
              (((List.range k).flatMap fun m =>
                (pairWord (bs₁.getD m (tailBlk j₁)) (bs₂.getD m (tailBlk j₂))).val)[
                  n * Pper + r]'(by
                rw [List.length_flatMap]
                have hmp : ((List.range k).map fun m =>
                    (pairWord (bs₁.getD m (tailBlk j₁)) (bs₂.getD m (tailBlk j₂))).val.length) =
                    List.replicate k Pper := by apply List.ext_getElem <;> simp [pairWord]
                rw [hmp, List.sum_replicate, smul_eq_mul]
                have := Nat.mul_le_mul_right Pper hk; rw [Nat.succ_mul] at this; omega)) =
              (bs₁.getD n (tailBlk j₁) ⟨r, hr⟩, bs₂.getD n (tailBlk j₂) ⟨r, hr⟩) := by
            intro k
            induction k with
            | zero => intro hk; simp at hk
            | succ k ih =>
              intro hk
              have hflat_eq : ((List.range (k + 1)).flatMap fun m =>
                    (pairWord (bs₁.getD m (tailBlk j₁)) (bs₂.getD m (tailBlk j₂))).val) =
                  ((List.range k).flatMap fun m =>
                    (pairWord (bs₁.getD m (tailBlk j₁)) (bs₂.getD m (tailBlk j₂))).val) ++
                  (pairWord (bs₁.getD k (tailBlk j₁)) (bs₂.getD k (tailBlk j₂))).val := by
                rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
              have hget_congr : ∀ (l₁ l₂ : List (Γ × Γ)) (hl : l₁ = l₂) (i : ℕ)
                  (h1 : i < l₁.length), l₁[i]'h1 = l₂[i]'(hl ▸ h1) := fun _ _ hl _ _ => by
                subst hl; rfl
              rw [hget_congr _ _ hflat_eq]
              have hlen_k : ((List.range k).flatMap fun m =>
                  (pairWord (bs₁.getD m (tailBlk j₁)) (bs₂.getD m (tailBlk j₂))).val).length =
                  k * Pper := by
                rw [List.length_flatMap]
                have hmp : ((List.range k).map fun m =>
                    (pairWord (bs₁.getD m (tailBlk j₁)) (bs₂.getD m (tailBlk j₂))).val.length) =
                    List.replicate k Pper := by apply List.ext_getElem <;> simp [pairWord]
                rw [hmp, List.sum_replicate, smul_eq_mul]
              by_cases hnk : n < k
              · rw [List.getElem_append_left (by
                  rw [hlen_k]; have := Nat.mul_le_mul_right Pper hnk; rw [Nat.succ_mul] at this
                  omega)]
                exact ih hnk
              · have hneq : n = k := by omega
                subst hneq
                rw [List.getElem_append_right (by rw [hlen_k]; omega)]
                simp [pairWord]
          rw [hget_f N hn]
          apply Prod.ext
          · dsimp only
            by_cases h1 : n < bs₁.length
            · rw [hdec_lt j₁ bs₁ n h1 ⟨r, hr⟩]
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
            · rw [hdec_ge j₁ bs₁ n (by omega) ⟨r, hr⟩,
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              rfl
          · dsimp only
            by_cases h2 : n < bs₂.length
            · rw [hdec_lt j₂ bs₂ n h2 ⟨r, hr⟩]
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
            · rw [hdec_ge j₂ bs₂ n (by omega) ⟨r, hr⟩,
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              rfl
        · have hge : N ≤ n := by omega
          have hidx : n * Pper + r =
              ((List.range N).flatMap fun m =>
                (pairWord (bs₁.getD m (tailBlk j₁)) (bs₂.getD m (tailBlk j₂))).val).length +
                ((n - N) * Pper + r) := by
            rw [hlen_pref]
            have : N + (n - N) = n := by omega
            conv_lhs => rw [← this, Nat.add_mul]
            omega
          conv_lhs => rw [hidx]
          rw [ωSequence.get_append_right, convolve₂_apply,
            htailSeq_get j₁ (n - N) ⟨r, hr⟩, htailSeq_get j₂ (n - N) ⟨r, hr⟩,
            hdec_ge j₁ bs₁ n (le_trans (le_max_left _ _) hge) ⟨r, hr⟩,
            hdec_ge j₂ bs₂ n (le_trans (le_max_right _ _) hge) ⟨r, hr⟩]
      have hRel_reg : (Acceptor.language dRel).IsRegular :=
        Language.IsRegular.iff_dfa.mpr ⟨Qrel, inferInstance, dRel, rfl⟩
      have hKK_reg : Language.IsRegular
          ({ w : List (Option Alph × Option Alph) |
            ∃ u v, (u ∈ K ∧ v ∈ K) ∧ w = padConvolve u v } :
              Language (Option Alph × Option Alph)) :=
        (isAutomaticBinRel_iff).mp (isAutomaticBinRel_prod hK_reg hK_reg)
      rw [isAutomaticBinRel_iff]
      have hEq_lang : ({ w : List (Option Alph × Option Alph) |
          ∃ u v, (u ∈ K ∧ v ∈ K ∧ R (decWord u) (decWord v)) ∧ w = padConvolve u v } :
          Language (Option Alph × Option Alph)) =
          { w | ∃ u v, (u ∈ K ∧ v ∈ K) ∧ w = padConvolve u v } ⊓ Acceptor.language dRel := by
        ext w
        change (∃ u v, (u ∈ K ∧ v ∈ K ∧ R (decWord u) (decWord v)) ∧ w = padConvolve u v) ↔
          (∃ u v, (u ∈ K ∧ v ∈ K) ∧ w = padConvolve u v) ∧ w ∈ Acceptor.language dRel
        have hmem_pair : ∀ u v, u ∈ K → v ∈ K →
            (padConvolve u v ∈ Acceptor.language dRel ↔ R (decWord u) (decWord v)) := by
          intro u v hu hv
          obtain ⟨j₁, bs₁, rfl, hge1, _, _⟩ := hu
          obtain ⟨j₂, bs₂, rfl, hge2, _, _⟩ := hv
          rw [hdecWord_eq, hdecWord_eq]
          change dRel.mtr dRel.start _ ∈ dRel.accept ↔ _
          rw [hmtr_run j₁ j₂ bs₁ bs₂ (by omega)]
          constructor
          · rintro ⟨j₁', j₂', t, hEq, hacc⟩
            have h1 := Option.some.inj (Option.some.inj hEq)
            have hj1 := (Prod.mk.inj h1).1.symm
            have h23 := (Prod.mk.inj h1).2
            have hj2 := (Prod.mk.inj h23).1.symm
            have ht := (Option.some.inj (Prod.mk.inj h23).2).symm
            subst hj1; subst hj2; subst ht
            rw [← δ.map_act, freeOmegaSemigroup_act, hconv_eq] at hacc
            exact (hBacc_iff _ _).mp hacc
          · intro hRdec
            refine ⟨j₁, j₂, _, rfl, ?_⟩
            rw [← δ.map_act, freeOmegaSemigroup_act, hconv_eq]
            exact (hBacc_iff _ _).mpr hRdec
        constructor
        · rintro ⟨u, v, ⟨hu, hv, hRuv⟩, rfl⟩
          exact ⟨⟨u, v, ⟨hu, hv⟩, rfl⟩, (hmem_pair u v hu hv).mpr hRuv⟩
        · rintro ⟨⟨u, v, ⟨hu, hv⟩, rfl⟩, hmem⟩
          exact ⟨u, v, ⟨hu, hv, (hmem_pair u v hu hv).mp hmem⟩, rfl⟩
      rw [hEq_lang]
      exact hKK_reg.inf hRel_reg
    have heq_auto : IsAutomaticBinRel (fun u v =>
        ∃ (_ : u ∈ K) (_ : v ∈ K), mapAuto u = mapAuto v) := by
      have hEq : (fun u v => ∃ (_ : u ∈ K) (_ : v ∈ K), mapAuto u = mapAuto v) =
          (fun u v => u ∈ K ∧ v ∈ K ∧
            (decWord u ∈ P.dom ∧ decWord v ∈ P.dom ∧ P.map (decWord u) = P.map (decWord v))) := by
        funext u v; apply propext
        have hmem_dom : ∀ w ∈ K, decWord w ∈ P.dom := by
          rintro _ ⟨j, bs, rfl, _, _, hdec⟩
          rw [hdecWord_eq]; exact hL'_sub (hD_sub_L' j hdec)
        constructor
        · rintro ⟨hu, hv, hm⟩; exact ⟨hu, hv, hmem_dom u hu, hmem_dom v hv, hm⟩
        · rintro ⟨hu, hv, _, _, hm⟩; exact ⟨hu, hv, hm⟩
      rw [hEq]; exact hlift_rel _ P.eq_automatic
    have hle_auto : IsAutomaticBinRel (fun u v =>
        ∃ (_ : u ∈ K) (_ : v ∈ K), mapAuto u ≤ mapAuto v) := by
      have hEq : (fun u v => ∃ (_ : u ∈ K) (_ : v ∈ K), mapAuto u ≤ mapAuto v) =
          (fun u v => u ∈ K ∧ v ∈ K ∧
            (decWord u ∈ P.dom ∧ decWord v ∈ P.dom ∧ P.map (decWord u) ≤ P.map (decWord v))) := by
        funext u v; apply propext
        have hmem_dom : ∀ w ∈ K, decWord w ∈ P.dom := by
          rintro _ ⟨j, bs, rfl, _, _, hdec⟩
          rw [hdecWord_eq]; exact hL'_sub (hD_sub_L' j hdec)
        constructor
        · rintro ⟨hu, hv, hm⟩; exact ⟨hu, hv, hmem_dom u hu, hmem_dom v hv, hm⟩
        · rintro ⟨hu, hv, _, _, hm⟩; exact ⟨hu, hv, hm⟩
      rw [hEq]; exact hlift_rel _ P.le_automatic
    exact ⟨Alph, inferInstance, ⟨⟨K, hK_reg, fun u _ => mapAuto u,
      fun v => let ⟨w, hw, hm⟩ := hsurj_auto v; ⟨w, hw, hm⟩,
      heq_auto, hle_auto⟩⟩⟩
  · have : IsEmpty V := not_nonempty_iff.mp hneV
    refine ⟨Empty, inferInstance, ⟨⟨⊥, isRegular_bot, fun _ hu => False.elim hu,
      fun v => (IsEmpty.false v).elim, ?_, ?_⟩⟩⟩
    · rw [isAutomaticBinRel_iff]
      refine Eq.mpr (congrArg Language.IsRegular ?_) isRegular_bot
      ext w; exact ⟨fun ⟨_, _, ⟨hu, _⟩, _⟩ => hu, fun hw => False.elim hw⟩
    · rw [isAutomaticBinRel_iff]
      refine Eq.mpr (congrArg Language.IsRegular ?_) isRegular_bot
      ext w; exact ⟨fun ⟨_, _, ⟨hu, _⟩, _⟩ => hu, fun hw => False.elim hw⟩

/-- A countable partial order is `ω`-automatic if and only if it is automatic
(Blumensath 1999; Bárány–Kaiser–Rubin 2008). -/
theorem countable_omegaAutomatic_partialOrder_iff_automatic {V : Type} [PartialOrder V]
    (hcard : #V ≤ ℵ₀) :
    IsOmegaAutomaticPartialOrder V ↔ IsAutomaticPartialOrder V :=
  ⟨fun h => isAutomaticPartialOrder_of_countable_omegaAutomatic h hcard,
   isOmegaAutomaticPartialOrder_of_isAutomatic⟩

end Papers.arxiv_0912_2625
