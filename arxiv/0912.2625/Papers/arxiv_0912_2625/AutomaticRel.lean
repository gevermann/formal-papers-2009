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
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset

/-!
# Closure Properties of Automatic Binary Relations

This module establishes basic properties of padded convolution (`padConvolve`) and closure of
automatic binary relations (`IsAutomaticBinRel`) under conjunction, set difference, Cartesian
product, right slicing, and right projection. These are used in `CountableAutomatic.lean` and
`OrdinalAutomatic.lean`.

## Main results

- `isRegular_bot`, `flts_mtr_singleton`, `flts_mtr_cons`.
- `padConvolve_getElem`, `padConvolve_ne_none_none`, `padConvolve_injective`.
- `IsAutomaticBinRel.and`, `IsAutomaticBinRel.diff`, `isAutomaticBinRel_prod`,
  `isAutomaticBinRel_slice_right`, `isAutomaticBinRel_proj_right`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Set

/-- The empty language `⊥` over any alphabet `A` is regular. -/
theorem isRegular_bot {A : Type} : (⊥ : Language A).IsRegular := by
  let d : DA.FinAcc Unit A := { tr := fun _ _ => (), start := (), accept := ∅ }
  refine Language.IsRegular.iff_dfa.mpr ⟨Unit, inferInstance, d, ?_⟩
  ext w; change d.mtr d.start w ∈ (∅ : Set Unit) ↔ False; simp

theorem flts_mtr_singleton {State Label : Type*} (d : DA.FinAcc State Label)
    (s : State) (a : Label) : d.mtr s [a] = d.tr s a := by
  have h : d.mtr s ([] ++ [a]) = d.tr (d.mtr s []) a := FLTS.mtr_concat_eq
  simpa [FLTS.mtr_nil_eq] using h

theorem flts_mtr_cons {State Label : Type*} (d : DA.FinAcc State Label)
    (s : State) (a : Label) (w : List Label) :
    d.mtr s (a :: w) = d.mtr (d.tr s a) w := by
  rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq, flts_mtr_singleton]

theorem padConvolve_getElem {Γ : Type*} (u v : List Γ) (i : ℕ)
    (hi : i < (padConvolve u v).length) :
    (padConvolve u v)[i]'hi = (u[i]?, v[i]?) := by
  induction u generalizing v i with
  | nil =>
    induction v generalizing i with
    | nil => simp at hi
    | cons b v ih =>
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < (padConvolve [] v).length := by simpa using hi
        simpa using ih i hi'
  | cons a u ih =>
    cases v with
    | nil =>
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < (padConvolve u []).length := by simpa using hi
        simpa using ih [] i hi'
    | cons b v =>
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < (padConvolve u v).length := by simpa using hi
        simpa using ih v i hi'

theorem padConvolve_ne_none_none {Γ : Type*} (u v : List Γ) {p : Option Γ × Option Γ}
    (hp : p ∈ padConvolve u v) : p ≠ (none, none) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [padConvolve_getElem u v i hi]
  rw [padConvolve_length] at hi
  intro hEq
  have h1 : u[i]? = none := congrArg Prod.fst hEq
  have h2 : v[i]? = none := congrArg Prod.snd hEq
  rw [List.getElem?_eq_none_iff] at h1 h2
  omega

theorem padConvolve_injective {Γ : Type*} {u₁ v₁ u₂ v₂ : List Γ}
    (h : padConvolve u₁ v₁ = padConvolve u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hget : ∀ i, (u₁[i]?, v₁[i]?) = (u₂[i]?, v₂[i]?) := fun i => by
    by_cases h1 : i < (padConvolve u₁ v₁).length
    · have h2 : i < (padConvolve u₂ v₂).length := h ▸ h1
      have hge : (padConvolve u₁ v₁)[i]'h1 = (padConvolve u₂ v₂)[i]'h2 := by congr 1
      rwa [padConvolve_getElem, padConvolve_getElem] at hge
    · have h2 : ¬ i < (padConvolve u₂ v₂).length := h ▸ h1
      rw [padConvolve_length] at h1 h2
      have hu1 : u₁[i]? = none := List.getElem?_eq_none (by omega)
      have hv1 : v₁[i]? = none := List.getElem?_eq_none (by omega)
      have hu2 : u₂[i]? = none := List.getElem?_eq_none (by omega)
      have hv2 : v₂[i]? = none := List.getElem?_eq_none (by omega)
      rw [hu1, hv1, hu2, hv2]
  constructor
  · exact List.ext_getElem? fun i => congrArg Prod.fst (hget i)
  · exact List.ext_getElem? fun i => congrArg Prod.snd (hget i)

theorem padConvolve_right_nil {Γ : Type*} (u : List Γ) :
    padConvolve u [] = u.map fun a => (some a, none) := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

theorem padConvolve_left_nil {Γ : Type*} (v : List Γ) :
    padConvolve [] v = v.map fun b => (none, some b) := by
  induction v with
  | nil => simp
  | cons b v ih => simp [ih]

theorem padConvolve_take_drop_right {Γ : Type*} (u v : List Γ) :
    padConvolve u v =
      padConvolve u (v.take u.length) ++ (v.drop u.length).map fun b => (none, some b) := by
  by_cases hle : u.length ≤ v.length
  · have hlen : u.length = (v.take u.length).length := by simp [hle]
    have h1 := padConvolve_append_of_length_eq hlen ([] : List Γ) (v.drop u.length)
    rw [List.append_nil, List.take_append_drop, padConvolve_left_nil] at h1
    exact h1
  · have hgt : v.length ≤ u.length := by omega
    rw [List.take_of_length_le hgt, List.drop_of_length_le hgt, List.map_nil, List.append_nil]

theorem padConvolve_take_drop_left {Γ : Type*} (u v : List Γ) :
    padConvolve u v =
      padConvolve (u.take v.length) v ++ (u.drop v.length).map fun a => (some a, none) := by
  by_cases hle : v.length ≤ u.length
  · have hlen : (u.take v.length).length = v.length := by simp [hle]
    have h1 := padConvolve_append_of_length_eq hlen (u.drop v.length) ([] : List Γ)
    rw [List.take_append_drop, List.append_nil, padConvolve_right_nil] at h1
    exact h1
  · have hgt : u.length ≤ v.length := by omega
    rw [List.take_of_length_le hgt, List.drop_of_length_le hgt, List.map_nil, List.append_nil]

theorem padConvolve_concat_left_of_le {Γ : Type*} {u v : List Γ} (h : v.length ≤ u.length)
    (a : Γ) :
    padConvolve (u ++ [a]) v = padConvolve u v ++ [(some a, none)] := by
  have h1 := padConvolve_take_drop_left (u ++ [a]) v
  have h2 := padConvolve_take_drop_left u v
  rw [List.take_append_of_le_length h, List.drop_append_of_le_length h, List.map_append,
    List.map_singleton, ← List.append_assoc, ← h2] at h1
  exact h1

theorem padConvolve_concat_right_of_le {Γ : Type*} {u v : List Γ} (h : u.length ≤ v.length)
    (b : Γ) :
    padConvolve u (v ++ [b]) = padConvolve u v ++ [(none, some b)] := by
  have h1 := padConvolve_take_drop_right u (v ++ [b])
  have h2 := padConvolve_take_drop_right u v
  rw [List.take_append_of_le_length h, List.drop_append_of_le_length h, List.map_append,
    List.map_singleton, ← List.append_assoc, ← h2] at h1
  exact h1

theorem IsAutomaticBinRel.and {Γ : Type} {R₁ R₂ : List Γ → List Γ → Prop}
    (h₁ : IsAutomaticBinRel R₁) (h₂ : IsAutomaticBinRel R₂) :
    IsAutomaticBinRel (fun u v => R₁ u v ∧ R₂ u v) := by
  rw [isAutomaticBinRel_iff] at h₁ h₂ ⊢
  have hEq : ({ w | ∃ u v, (R₁ u v ∧ R₂ u v) ∧ w = padConvolve u v } :
      Language (Option Γ × Option Γ)) =
      { w | ∃ u v, R₁ u v ∧ w = padConvolve u v } ⊓
      { w | ∃ u v, R₂ u v ∧ w = padConvolve u v } := by
    ext w
    change (∃ u v, (R₁ u v ∧ R₂ u v) ∧ w = padConvolve u v) ↔
      (∃ u v, R₁ u v ∧ w = padConvolve u v) ∧ (∃ u v, R₂ u v ∧ w = padConvolve u v)
    constructor
    · rintro ⟨u, v, ⟨hr1, hr2⟩, rfl⟩; exact ⟨⟨u, v, hr1, rfl⟩, ⟨u, v, hr2, rfl⟩⟩
    · rintro ⟨⟨u₁, v₁, hr1, rfl⟩, ⟨u₂, v₂, hr2, hEq⟩⟩
      obtain ⟨rfl, rfl⟩ := padConvolve_injective hEq
      exact ⟨u₁, v₁, ⟨hr1, hr2⟩, rfl⟩
  rw [hEq]
  exact h₁.inf h₂

theorem IsAutomaticBinRel.diff {Γ : Type} {R₁ R₂ : List Γ → List Γ → Prop}
    (h₁ : IsAutomaticBinRel R₁) (h₂ : IsAutomaticBinRel R₂) :
    IsAutomaticBinRel (fun u v => R₁ u v ∧ ¬ R₂ u v) := by
  rw [isAutomaticBinRel_iff] at h₁ h₂ ⊢
  have hEq : ({ w | ∃ u v, (R₁ u v ∧ ¬ R₂ u v) ∧ w = padConvolve u v } :
      Language (Option Γ × Option Γ)) =
      { w | ∃ u v, R₁ u v ∧ w = padConvolve u v } ⊓
      ({ w | ∃ u v, R₂ u v ∧ w = padConvolve u v } : Language (Option Γ × Option Γ))ᶜ := by
    ext w
    change (∃ u v, (R₁ u v ∧ ¬ R₂ u v) ∧ w = padConvolve u v) ↔
      (∃ u v, R₁ u v ∧ w = padConvolve u v) ∧ ¬ (∃ u v, R₂ u v ∧ w = padConvolve u v)
    constructor
    · rintro ⟨u, v, ⟨hr1, hnr2⟩, rfl⟩
      refine ⟨⟨u, v, hr1, rfl⟩, ?_⟩
      rintro ⟨u₂, v₂, hr2, hEq⟩
      obtain ⟨rfl, rfl⟩ := padConvolve_injective hEq
      exact hnr2 hr2
    · rintro ⟨⟨u, v, hr1, rfl⟩, hnr2⟩
      exact ⟨u, v, ⟨hr1, fun hr2 => hnr2 ⟨u, v, hr2, rfl⟩⟩, rfl⟩
  rw [hEq]
  exact h₁.inf h₂.compl

/-- The Cartesian product of two regular languages is an automatic binary relation. -/
theorem isAutomaticBinRel_prod {Γ : Type} {K₁ K₂ : Language Γ}
    (h₁ : K₁.IsRegular) (h₂ : K₂.IsRegular) :
    IsAutomaticBinRel (fun u v => u ∈ K₁ ∧ v ∈ K₂) := by
  classical
  obtain ⟨Q₁, hfin₁, d₁, hd₁⟩ := Language.IsRegular.iff_dfa.mp h₁
  obtain ⟨Q₂, hfin₂, d₂, hd₂⟩ := Language.IsRegular.iff_dfa.mp h₂
  let d : DA.FinAcc (Option (Q₁ × Q₂ × Bool × Bool)) (Option Γ × Option Γ) :=
    { tr := fun s p =>
        match s, p with
        | some (q₁, q₂, e₁, e₂), (some a, some b) =>
          if !e₁ && !e₂ then some (d₁.tr q₁ a, d₂.tr q₂ b, false, false) else none
        | some (q₁, q₂, e₁, _), (some a, none) =>
          if !e₁ then some (d₁.tr q₁ a, q₂, false, true) else none
        | some (q₁, q₂, _, e₂), (none, some b) =>
          if !e₂ then some (q₁, d₂.tr q₂ b, true, false) else none
        | _, _ => none
      start := some (d₁.start, d₂.start, false, false)
      accept := { s | ∃ q₁ q₂ e₁ e₂, s = some (q₁, q₂, e₁, e₂) ∧
        q₁ ∈ d₁.accept ∧ q₂ ∈ d₂.accept } }
  have hmtr : ∀ w : List (Option Γ × Option Γ),
      ∀ q₁ q₂ e₁ e₂, d.mtr d.start w = some (q₁, q₂, e₁, e₂) ↔
        ∃ u v : List Γ, w = padConvolve u v ∧
          q₁ = d₁.mtr d₁.start u ∧ q₂ = d₂.mtr d₂.start v ∧
          e₁ = decide (u.length < v.length) ∧ e₂ = decide (v.length < u.length) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro q₁ q₂ e₁ e₂
      rw [FLTS.mtr_nil_eq]
      constructor
      · intro h
        have h1 : d₁.start = q₁ := by simpa [d] using congrArg (·.map fun t => t.1) h
        have h2 : d₂.start = q₂ := by simpa [d] using congrArg (·.map fun t => t.2.1) h
        have h3 : false = e₁ := by simpa [d] using congrArg (·.map fun t => t.2.2.1) h
        have h4 : false = e₂ := by simpa [d] using congrArg (·.map fun t => t.2.2.2) h
        exact ⟨[], [], by simp, h1.symm, h2.symm, h3.symm, h4.symm⟩
      · rintro ⟨u, v, hpad, rfl, rfl, rfl, rfl⟩
        have hlen : max u.length v.length = 0 := by
          rw [← padConvolve_length, ← hpad]; rfl
        have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu; subst hv; simp [d]
    | append_singleton w p ih =>
      intro q₁ q₂ e₁ e₂
      rw [FLTS.mtr_concat_eq]
      constructor
      · intro htr
        cases hprev : d.mtr d.start w with
        | none => rw [hprev] at htr; simp [d] at htr
        | some st =>
          rcases st with ⟨p₁, p₂, f₁, f₂⟩
          obtain ⟨u, v, rfl, rfl, rfl, rfl, rfl⟩ := (ih p₁ p₂ f₁ f₂).mp hprev
          rw [hprev] at htr
          rcases p with ⟨oa, ob⟩
          cases oa with
          | none =>
            cases ob with
            | none => simp [d] at htr
            | some b =>
              dsimp only [d] at htr
              by_cases hf2 : decide (v.length < u.length) = true
              · simp [hf2] at htr
              · have hf2' : decide (v.length < u.length) = false := Bool.eq_false_iff.mpr hf2
                have hle : u.length ≤ v.length := by
                  simp only [decide_eq_false_iff_not, not_lt] at hf2'; exact hf2'
                simp only [hf2', Bool.not_false, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at htr
                rcases htr with ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨u, v ++ [b], (padConvolve_concat_right_of_le hle b).symm, rfl,
                  by rw [FLTS.mtr_concat_eq], ?_, ?_⟩
                · simp only [List.length_append, List.length_singleton]; symm; simp; omega
                · simp only [List.length_append, List.length_singleton]; symm; simp; omega
          | some a =>
            cases ob with
            | none =>
              dsimp only [d] at htr
              by_cases hf1 : decide (u.length < v.length) = true
              · simp [hf1] at htr
              · have hf1' : decide (u.length < v.length) = false := Bool.eq_false_iff.mpr hf1
                have hle : v.length ≤ u.length := by
                  simp only [decide_eq_false_iff_not, not_lt] at hf1'; exact hf1'
                simp only [hf1', Bool.not_false, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at htr
                rcases htr with ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨u ++ [a], v, (padConvolve_concat_left_of_le hle a).symm,
                  by rw [FLTS.mtr_concat_eq], rfl, ?_, ?_⟩
                · simp only [List.length_append, List.length_singleton]; symm; simp; omega
                · simp only [List.length_append, List.length_singleton]; symm; simp; omega
            | some b =>
              dsimp only [d] at htr
              by_cases hcond : (!decide (u.length < v.length) && !decide (v.length < u.length))
                = true
              · have heq_len : u.length = v.length := by
                  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                    not_lt] at hcond
                  omega
                simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
                rcases htr with ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨u ++ [a], v ++ [b],
                  by rw [padConvolve_append_of_length_eq heq_len [a] [b]]; simp,
                  by rw [FLTS.mtr_concat_eq], by rw [FLTS.mtr_concat_eq], ?_, ?_⟩
                · simp only [List.length_append, List.length_singleton]; symm; simp; omega
                · simp only [List.length_append, List.length_singleton]; symm; simp; omega
              · simp [hcond] at htr
      · rintro ⟨u, v, hpad, rfl, rfl, rfl, rfl⟩
        have hlen_pos : 0 < max u.length v.length := by
          rw [← padConvolve_length, ← hpad, List.length_append, List.length_singleton]; omega
        rcases lt_trichotomy u.length v.length with hlt | heq | hgt
        · rcases List.eq_nil_or_concat v with rfl | ⟨v', b, rfl⟩
          · simp at hlt
          · rw [List.concat_eq_append] at *
            have hle : u.length ≤ v'.length := by simp at hlt; omega
            rw [padConvolve_concat_right_of_le hle b] at hpad
            have h1 := List.append_inj_left' hpad rfl
            have h2 : p = (none, some b) := by simpa [h1] using hpad
            subst h1; subst h2
            rw [(ih (d₁.mtr d₁.start u) (d₂.mtr d₂.start v')
              (decide (u.length < v'.length)) (decide (v'.length < u.length))).mpr
              ⟨u, v', rfl, rfl, rfl, rfl, rfl⟩]
            have hf2 : decide (v'.length < u.length) = false := by simp; omega
            dsimp only [d]
            simp only [hf2, Bool.not_false, ↓reduceIte, FLTS.mtr_concat_eq, Option.some.injEq,
              Prod.mk.injEq, true_and]
            exact ⟨by simp; omega, by simp; omega⟩
        · rcases List.eq_nil_or_concat u with rfl | ⟨u', a, rfl⟩
          · simp at heq hlen_pos; omega
          · rcases List.eq_nil_or_concat v with rfl | ⟨v', b, rfl⟩
            · simp at heq
            · rw [List.concat_eq_append, List.concat_eq_append] at *
              have heq' : u'.length = v'.length := by simp at heq; omega
              rw [padConvolve_append_of_length_eq heq' [a] [b]] at hpad
              simp only [padConvolve_cons_cons, padConvolve_nil_nil] at hpad
              have h1 := List.append_inj_left' hpad rfl
              have h2 : p = (some a, some b) := by simpa [h1] using hpad
              subst h1; subst h2
              rw [(ih (d₁.mtr d₁.start u') (d₂.mtr d₂.start v')
                (decide (u'.length < v'.length)) (decide (v'.length < u'.length))).mpr
                ⟨u', v', rfl, rfl, rfl, rfl, rfl⟩]
              have hf1 : decide (u'.length < v'.length) = false := by simp; omega
              have hf2 : decide (v'.length < u'.length) = false := by simp; omega
              dsimp only [d]
              simp only [hf1, hf2, Bool.not_false, Bool.and_self, ↓reduceIte, FLTS.mtr_concat_eq,
                Option.some.injEq, Prod.mk.injEq, true_and]
              exact ⟨by simp; omega, by simp; omega⟩
        · rcases List.eq_nil_or_concat u with rfl | ⟨u', a, rfl⟩
          · simp at hgt
          · rw [List.concat_eq_append] at *
            have hle : v.length ≤ u'.length := by simp at hgt; omega
            rw [padConvolve_concat_left_of_le hle a] at hpad
            have h1 := List.append_inj_left' hpad rfl
            have h2 : p = (some a, none) := by simpa [h1] using hpad
            subst h1; subst h2
            rw [(ih (d₁.mtr d₁.start u') (d₂.mtr d₂.start v)
              (decide (u'.length < v.length)) (decide (v.length < u'.length))).mpr
              ⟨u', v, rfl, rfl, rfl, rfl, rfl⟩]
            have hf1 : decide (u'.length < v.length) = false := by simp; omega
            dsimp only [d]
            simp only [hf1, Bool.not_false, ↓reduceIte, FLTS.mtr_concat_eq, Option.some.injEq,
              Prod.mk.injEq, true_and]
            exact ⟨by simp; omega, by simp; omega⟩
  rw [isAutomaticBinRel_iff]
  refine Language.IsRegular.iff_dfa.mpr ⟨Option (Q₁ × Q₂ × Bool × Bool), inferInstance, d, ?_⟩
  ext w
  change d.mtr d.start w ∈ d.accept ↔ ∃ u v, (u ∈ K₁ ∧ v ∈ K₂) ∧ w = padConvolve u v
  constructor
  · rintro ⟨q₁, q₂, e₁, e₂, hst, hq1, hq2⟩
    obtain ⟨u, v, rfl, rfl, rfl, _, _⟩ := (hmtr w q₁ q₂ e₁ e₂).mp hst
    refine ⟨u, v, ⟨?_, ?_⟩, rfl⟩
    · rw [← hd₁]; exact hq1
    · rw [← hd₂]; exact hq2
  · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩
    refine ⟨d₁.mtr d₁.start u, d₂.mtr d₂.start v,
      decide (u.length < v.length), decide (v.length < u.length),
      (hmtr _ _ _ _ _).mpr ⟨u, v, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [← hd₁] at hu; exact hu
    · rw [← hd₂] at hv; exact hv

/-- Fixing the right coordinate of an automatic binary relation yields a regular language. -/
theorem isAutomaticBinRel_slice_right {Γ : Type} {R : List Γ → List Γ → Prop}
    (hR : IsAutomaticBinRel R) (v₀ : List Γ) :
    Language.IsRegular ({ u : List Γ | R u v₀ } : Language Γ) := by
  classical
  obtain ⟨Q, hfinQ, d, hd⟩ := Language.IsRegular.iff_dfa.mp ((isAutomaticBinRel_iff).mp hR)
  let d' : DA.FinAcc (Q × Fin (v₀.length + 1)) Γ :=
    { tr := fun s a =>
        if h : s.2.1 < v₀.length then
          (d.tr s.1 (some a, some (v₀[s.2.1]'h)), ⟨s.2.1 + 1, by omega⟩)
        else
          (d.tr s.1 (some a, none), s.2)
      start := (d.start, ⟨0, Nat.succ_pos _⟩)
      accept := { s | d.mtr s.1 ((v₀.drop s.2.1).map fun b => (none, some b)) ∈ d.accept } }
  have hmtr : ∀ u : List Γ,
      d'.mtr d'.start u =
        (d.mtr d.start (padConvolve u (v₀.take u.length)),
          ⟨min u.length v₀.length, by omega⟩) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [d']
    | append_singleton u a ih =>
      rw [FLTS.mtr_concat_eq, ih]
      change (if h : min u.length v₀.length < v₀.length then _ else _) = _
      by_cases hlt : u.length < v₀.length
      · have hmin : min u.length v₀.length = u.length := min_eq_left (le_of_lt hlt)
        have hcond : min u.length v₀.length < v₀.length := by omega
        simp only [hcond, ↓reduceDIte]
        apply Prod.ext
        · have htake : v₀.take (u ++ [a]).length = v₀.take u.length ++ [v₀[u.length]'hlt] := by
            rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlt]
          have hlen : u.length = (v₀.take u.length).length := by simp; omega
          rw [htake, padConvolve_append_of_length_eq hlen [a] [v₀[u.length]'hlt],
            FLTS.mtr_append_eq]
          simp only [padConvolve_cons_cons, padConvolve_nil_nil]
          change d.tr (d.mtr d.start (padConvolve u (v₀.take u.length)))
              (some a, some (v₀[min u.length v₀.length]'hcond)) =
            d.tr (d.mtr d.start (padConvolve u (v₀.take u.length))) (some a,
              some (v₀[u.length]'hlt))
          congr 3; congr 1
        · apply Fin.ext; simp; omega
      · have hge : v₀.length ≤ u.length := by omega
        have hcond : ¬ min u.length v₀.length < v₀.length := by omega
        simp only [hcond, ↓reduceDIte]
        apply Prod.ext
        · have htake1 : v₀.take (u ++ [a]).length = v₀ :=
            List.take_of_length_le (by simp; omega)
          have htake2 : v₀.take u.length = v₀ := List.take_of_length_le hge
          rw [htake1, htake2, padConvolve_concat_left_of_le hge a, FLTS.mtr_concat_eq]
        · apply Fin.ext; simp; omega
  refine Language.IsRegular.iff_dfa.mpr ⟨Q × Fin (v₀.length + 1), inferInstance, d', ?_⟩
  ext u
  change d'.mtr d'.start u ∈ d'.accept ↔ R u v₀
  rw [hmtr u]
  change d.mtr (d.mtr d.start (padConvolve u (v₀.take u.length)))
      ((v₀.drop (min u.length v₀.length)).map fun b => (none, some b)) ∈ d.accept ↔ R u v₀
  have hdrop : v₀.drop (min u.length v₀.length) = v₀.drop u.length := by
    by_cases h : u.length ≤ v₀.length
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), List.drop_of_length_le le_rfl,
        List.drop_of_length_le (by omega)]
  rw [hdrop, ← FLTS.mtr_append_eq, ← padConvolve_take_drop_right]
  have hmem : padConvolve u v₀ ∈ Acceptor.language d ↔
      ∃ u' v', R u' v' ∧ padConvolve u v₀ = padConvolve u' v' := by
    rw [hd]; rfl
  change padConvolve u v₀ ∈ Acceptor.language d ↔ R u v₀
  rw [hmem]
  constructor
  · rintro ⟨u', v', hR', hEq⟩
    obtain ⟨rfl, rfl⟩ := padConvolve_injective hEq
    exact hR'
  · intro hRu; exact ⟨u, v₀, hRu, rfl⟩

/-- Right projection `{ v | ∃ u, R u v }` of an automatic binary relation over a finite alphabet
is regular (via powerset DFA). -/
theorem isAutomaticBinRel_proj_right {Γ : Type} [Finite Γ] {R : List Γ → List Γ → Prop}
    (hR : IsAutomaticBinRel R) :
    Language.IsRegular ({ v : List Γ | ∃ u : List Γ, R u v } : Language Γ) := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨Q, hfinQ, d, hd⟩ := Language.IsRegular.iff_dfa.mp ((isAutomaticBinRel_iff).mp hR)
  have : Fintype Q := Fintype.ofFinite Q
  let step : Finset (Q × Bool) → Γ → Finset (Q × Bool) := fun S b =>
    S.biUnion fun p =>
      if p.2 then {(d.tr p.1 (none, some b), true)}
      else insert (d.tr p.1 (none, some b), true)
        (Finset.univ.image fun a : Γ => (d.tr p.1 (some a, some b), false))
  let d' : DA.FinAcc (Finset (Q × Bool)) Γ :=
    { tr := step
      start := {(d.start, false)}
      accept := { S | ∃ p ∈ S,
        (p.2 = true ∧ p.1 ∈ d.accept) ∨
        (p.2 = false ∧ ∃ w : List Γ, d.mtr p.1 (w.map fun a => (some a, none)) ∈ d.accept) } }
  have hmtr : ∀ (v : List Γ) (q : Q) (e : Bool),
      (q, e) ∈ d'.mtr d'.start v ↔
        (e = false ∧ ∃ u : List Γ, u.length = v.length ∧
          d.mtr d.start (padConvolve u v) = q) ∨
        (e = true ∧ ∃ u : List Γ, u.length < v.length ∧
          d.mtr d.start (padConvolve u v) = q) := by
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      intro q e
      simp only [FLTS.mtr_nil_eq, d', Finset.mem_singleton, Prod.mk.injEq, List.length_nil,
        List.length_eq_zero_iff, Nat.not_lt_zero, false_and, exists_false, and_false, or_false]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, [], rfl, by simp⟩
      · rintro ⟨rfl, _, rfl, rfl⟩; exact ⟨by simp, rfl⟩
    | append_singleton v b ih =>
      intro q e
      rw [FLTS.mtr_concat_eq]
      change (q, e) ∈ step (d'.mtr d'.start v) b ↔ _
      simp only [step, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨p, f⟩, hpf, hmem⟩
        rcases (ih p f).mp hpf with ⟨rfl, u, hlen, rfl⟩ | ⟨rfl, u, hlt, rfl⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
            Finset.mem_univ, true_and, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
          · right
            refine ⟨rfl, u, by simp [hlen], ?_⟩
            rw [padConvolve_concat_right_of_le (le_of_eq hlen) b, FLTS.mtr_concat_eq]
          · left
            refine ⟨rfl, u ++ [a], by simp [hlen], ?_⟩
            rw [padConvolve_append_of_length_eq hlen [a] [b], FLTS.mtr_append_eq]
            simp only [padConvolve_cons_cons, padConvolve_nil_nil]; rfl
        · simp only [↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          right
          refine ⟨rfl, u, by simp; omega, ?_⟩
          rw [padConvolve_concat_right_of_le (le_of_lt hlt) b, FLTS.mtr_concat_eq]
      · rintro (⟨rfl, u, hlen, rfl⟩ | ⟨rfl, u, hlt, rfl⟩)
        · rcases List.eq_nil_or_concat u with rfl | ⟨u', a, rfl⟩
          · simp at hlen
          · rw [List.concat_eq_append] at *
            have hlen' : u'.length = v.length := by simp at hlen; omega
            refine ⟨(d.mtr d.start (padConvolve u' v), false),
              (ih _ false).mpr (Or.inl ⟨rfl, u', hlen', rfl⟩), ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
              Finset.mem_univ, true_and, Prod.mk.injEq]
            right
            refine ⟨a, ?_, trivial⟩
            rw [padConvolve_append_of_length_eq hlen' [a] [b], FLTS.mtr_append_eq]
            simp only [padConvolve_cons_cons, padConvolve_nil_nil]; rfl
        · have hle : u.length ≤ v.length := by simp at hlt; omega
          rcases eq_or_lt_of_le hle with hlen | hlt'
          · refine ⟨(d.mtr d.start (padConvolve u v), false),
              (ih _ false).mpr (Or.inl ⟨rfl, u, hlen, rfl⟩), ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Prod.mk.injEq]
            left
            exact ⟨(by rw [padConvolve_concat_right_of_le hle b, FLTS.mtr_concat_eq]), trivial⟩
          · refine ⟨(d.mtr d.start (padConvolve u v), true),
              (ih _ true).mpr (Or.inr ⟨rfl, u, hlt', rfl⟩), ?_⟩
            simp only [↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
            exact ⟨(by rw [padConvolve_concat_right_of_le hle b, FLTS.mtr_concat_eq]), trivial⟩
  refine Language.IsRegular.iff_dfa.mpr ⟨Finset (Q × Bool), inferInstance, d', ?_⟩
  ext v
  change d'.mtr d'.start v ∈ d'.accept ↔ ∃ u, R u v
  have hmem_d : ∀ u v, d.mtr d.start (padConvolve u v) ∈ d.accept ↔ R u v := fun u v => by
    have h1 : padConvolve u v ∈ Acceptor.language d ↔
        ∃ u' v', R u' v' ∧ padConvolve u v = padConvolve u' v' := by
      rw [hd]; rfl
    change padConvolve u v ∈ Acceptor.language d ↔ R u v
    rw [h1]
    constructor
    · rintro ⟨u', v', hr, hEq⟩; obtain ⟨rfl, rfl⟩ := padConvolve_injective hEq; exact hr
    · intro hr; exact ⟨u, v, hr, rfl⟩
  constructor
  · rintro ⟨⟨q, e⟩, hmem, ⟨rfl, hacc⟩ | ⟨rfl, w, hacc⟩⟩
    · rcases (hmtr v q true).mp hmem with ⟨h, _⟩ | ⟨_, u, _, rfl⟩
      · simp at h
      · exact ⟨u, (hmem_d u v).mp hacc⟩
    · rcases (hmtr v q false).mp hmem with ⟨_, u, hlen, rfl⟩ | ⟨h, _⟩
      · rw [← FLTS.mtr_append_eq, ← padConvolve_right_nil,
          ← padConvolve_append_of_length_eq hlen w [], List.append_nil] at hacc
        exact ⟨u ++ w, (hmem_d (u ++ w) v).mp hacc⟩
      · simp at h
  · rintro ⟨u, hRuv⟩
    have hacc := (hmem_d u v).mpr hRuv
    by_cases hlt : u.length < v.length
    · refine ⟨(d.mtr d.start (padConvolve u v), true),
        (hmtr v _ true).mpr (Or.inr ⟨rfl, u, hlt, rfl⟩), Or.inl ⟨rfl, hacc⟩⟩
    · have hle : v.length ≤ u.length := by omega
      have hlen : (u.take v.length).length = v.length := by simp [hle]
      refine ⟨(d.mtr d.start (padConvolve (u.take v.length) v), false),
        (hmtr v _ false).mpr (Or.inl ⟨rfl, u.take v.length, hlen, rfl⟩),
        Or.inr ⟨rfl, u.drop v.length, ?_⟩⟩
      rw [← FLTS.mtr_append_eq, ← padConvolve_take_drop_left]
      exact hacc

end Papers.arxiv_0912_2625
