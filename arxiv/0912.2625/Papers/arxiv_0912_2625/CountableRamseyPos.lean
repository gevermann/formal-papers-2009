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
public import Papers.arxiv_0912_2625.BKRCore
public import Papers.arxiv_0912_2625.UncountableRamsey
public import Papers.arxiv_0912_2625.NegativeSierpinski
public import Papers.arxiv_0912_2625.CountableInj
import Cslib.Computability.Automata.DA.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Countably Infinite Regular Homogeneous Sets (Theorem `T-countable`, Part (a))

This module formalizes Part (a) of Theorem `T-countable` (`main.tex:404-428`) of Dietrich Kuske,
*"Is Ramsey's theorem ω-automatic?"* (`arXiv:0912.2625`), together with reusable regular-language
and `ω`-semigroup helper lemmas for Sections 2 and 3.

## Main results

- `isRegular_list_singleton`: every singleton finite language `{u}` is regular.
- `mem_kstar_singleton`, `mem_omegaPow'_singleton`, `isRegular_singleton_periodicWord`.
- `theorem_countable_a`: for all `k, ℓ ≥ 2`, `(ℵ₀, ωA) → (ℵ₀, ωREG)^k_ℓ`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Set Filter
open scoped Cardinal

/-! ### Auxiliary lemmas on regular languages, periodic words, pumping, and idempotent runs -/

/-- Associativity of finite-list append with `ω`-sequence prepend. -/
theorem list_append_ωappend {α : Type*} (u v : List α) (x : ωSequence α) :
    (u ++ v) ++ω x = u ++ω (v ++ω x) := by
  apply ωSequence.ext; intro n
  by_cases hu : n < u.length
  · rw [ωSequence.get_append_left n (u ++ v) x (by rw [List.length_append]; omega),
      List.getElem_append_left hu, ωSequence.get_append_left n u _ hu]
  · rw [show n = u.length + (n - u.length) by omega, ωSequence.get_append_right (n - u.length) u]
    by_cases hv : n - u.length < v.length
    · rw [ωSequence.get_append_left _ (u ++ v) x (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega), ωSequence.get_append_left _ v x hv]
      congr 1; omega
    · conv_lhs => rw [show u.length + (n - u.length) =
      (u ++ v).length + (n - u.length - v.length) by
          rw [List.length_append]; omega]
      rw [ωSequence.get_append_right _ (u ++ v)]
      conv_rhs => rw [show n - u.length = v.length + (n - u.length - v.length) by omega]
      rw [ωSequence.get_append_right _ v]

/-- Length of a flattened `List.replicate`. -/
theorem replicate_flatten_length {α : Type*} (n : ℕ) (w : List α) :
    (List.replicate n w).flatten.length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Indexing into a flattened `List.replicate`. -/
theorem replicate_flatten_get {α : Type*} (N : ℕ) (w : List α) (p q : ℕ)
    (hp : p < N) (hq : q < w.length) :
    ((List.replicate N w).flatten)[p * w.length + q]'(by
      rw [replicate_flatten_length]
      have := Nat.mul_le_mul_right w.length hp; rw [Nat.succ_mul] at this; omega) = w[q]'hq := by
  induction N generalizing p with
  | zero => omega
  | succ N ih =>
    cases p with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_succ, List.flatten_cons]
      exact List.getElem_append_left hq
    | succ p =>
      simp only [List.replicate_succ, List.flatten_cons]
      have hge : w.length ≤ (p + 1) * w.length + q := by rw [Nat.succ_mul]; omega
      rw [List.getElem_append_right hge]
      have hsub : (p + 1) * w.length + q - w.length = p * w.length + q := by
        rw [Nat.succ_mul]; omega
      have h1 := ih p (by omega)
      convert h1 using 2

/-- Every singleton finite language `{u}` is regular. -/
theorem isRegular_list_singleton {Γ : Type} (u : List Γ) : ({u} : Language Γ).IsRegular := by
  induction u with
  | nil =>
    have h1 : ({[]} : Language Γ) = 1 := rfl
    rw [h1]
    exact Language.IsRegular.one
  | cons a t ih =>
    have hmul : ({a :: t} : Language Γ) = ({[a]} : Language Γ) * ({t} : Language Γ) := by
      ext w
      simp only [Language.mem_mul]
      constructor
      · rintro rfl; exact ⟨[a], rfl, t, rfl, rfl⟩
      · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    rw [hmul]
    exact (Language.IsRegular.char a).mul ih

/-- Kleene star of a singleton word `{w}` consists of finite repetitions `w^n`. -/
theorem mem_kstar_singleton {Γ : Type*} (w x : List Γ) :
    x ∈ KStar.kstar ({w} : Language Γ) ↔ ∃ n : ℕ, x = (List.replicate n w).flatten := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    congr 1
    exact List.eq_replicate_iff.mpr ⟨rfl, fun y hy => hL y hy⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n w, rfl, fun y hy => (List.mem_replicate.mp hy).2⟩

/-- The `ω`-power of a singleton nonempty word `{v}` is the singleton `{v^ω}`. -/
theorem mem_omegaPow'_singleton {Γ : Type*} (v : NonemptyWord Γ) (y : ωSequence Γ) :
    y ∈ omegaPow' ({v.val} : Language Γ) ↔ y = NonemptyWord.flatten (ωSequence.const v) := by
  rw [mem_omegaPow']
  constructor
  · rintro ⟨f, hf_mono, hf0, hf_mem⟩
    have hf_eq : ∀ m, f m = m * v.val.length := by
      intro m
      induction m with
      | zero => simp [hf0]
      | succ m ih =>
        have h1 : y.extract (f m) (f (m + 1)) = v.val := hf_mem m
        have hlen := congrArg List.length h1
        rw [ωSequence.length_extract] at hlen
        have hlt : f m < f (m + 1) := hf_mono (Nat.lt_succ_self m)
        rw [Nat.succ_mul]; omega
    apply ωSequence.ext; intro k
    set q := k / v.val.length
    set r := k % v.val.length
    have hr : r < v.val.length := Nat.mod_lt k v.val_length_pos
    have hdm : q * v.val.length + r = k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k v.val.length
    have h1 : y.extract (f q) (f (q + 1)) = v.val := hf_mem q
    have hr' : r < f (q + 1) - f q := by
      rw [hf_eq q, hf_eq (q + 1), Nat.succ_mul]; omega
    have hget := ωSequence.get_extract (xs := y) (m := f q) (n := f (q + 1)) (k := r) hr'
    have hidx : f q + r = k := by rw [hf_eq q]; exact hdm
    rw [hidx] at hget
    rw [← hget, flatten_const_get]
    have hval := congrArg (fun l : List Γ => l[r]?) h1
    rw [List.getElem?_eq_getElem (by rw [ωSequence.length_extract]; exact hr'),
      List.getElem?_eq_getElem hr] at hval
    exact Option.some.inj hval
  · rintro rfl
    refine ⟨fun m => m * v.val.length,
      fun a b hab => Nat.mul_lt_mul_of_pos_right hab v.val_length_pos,
      by simp, fun m => ?_⟩
    change (NonemptyWord.flatten (ωSequence.const v)).extract
      (m * v.val.length) ((m + 1) * v.val.length) = v.val
    apply List.ext_getElem
    · rw [ωSequence.length_extract, Nat.succ_mul]; omega
    · intro r hr1 hr2
      rw [ωSequence.length_extract] at hr1
      rw [ωSequence.get_extract hr1, flatten_const_get_add_mul, flatten_const_get]
      simp [Nat.mod_eq_of_lt hr2]

/-- Every singleton ultimately periodic `ω`-language `{u ++ω v^ω}` is `ω`-regular. -/
theorem isRegular_singleton_periodicWord {Γ : Type} (u : List Γ) (v : NonemptyWord Γ) :
    (ωLanguage.ofSet {periodicWord u v}).IsRegular := by
  have hEq : ωLanguage.ofSet {periodicWord u v} =
      ({u} : Language Γ) * omegaPow' ({v.val} : Language Γ) := by
    apply ωLanguage.mem_ext; intro z
    rw [ωLanguage.mem_hmul]
    change z = periodicWord u v ↔ _
    constructor
    · rintro rfl
      exact ⟨u, rfl, NonemptyWord.flatten (ωSequence.const v),
        (mem_omegaPow'_singleton v _).mpr rfl, (periodicWord_eq u v).symm⟩
    · rintro ⟨_, rfl, y, hy, rfl⟩
      rw [(mem_omegaPow'_singleton v y).mp hy, ← periodicWord_eq]
  rw [hEq]
  exact ωLanguage.IsRegular.hmul (isRegular_list_singleton u)
    (isRegular_omegaPow' (isRegular_list_singleton v.val))

/-- Pumping lemma for any infinite regular language over a finite alphabet `Γ`. -/
private theorem regular_pumping_infinite {Γ : Type} [Finite Γ] {R : Language Γ}
    (hR : R.IsRegular) (hinf : (R : Set (List Γ)).Infinite) :
    ∃ a b c : List Γ, b ≠ [] ∧ ∀ n : ℕ, a ++ (List.replicate n b).flatten ++ c ∈ R := by
  classical
  obtain ⟨Q, hQ, dfa, hdfa⟩ := Language.IsRegular.iff_dfa.mp hR
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hshort_fin : { w : List Γ | w.length < Fintype.card Q }.Finite := by
    have hEq : { w : List Γ | w.length < Fintype.card Q } =
        ⋃ m ∈ Finset.range (Fintype.card Q), { w : List Γ | w.length = m } := by
      ext w; simp
    rw [hEq]
    refine (Finset.finite_toSet _).biUnion fun m _ => ?_
    have hsub : { w : List Γ | w.length = m } ⊆
        Set.range (List.ofFn : (Fin m → Γ) → List Γ) := by
      intro w hw
      refine ⟨fun i => w[i.1]'(hw.symm ▸ i.2), ?_⟩
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hw.symm
      · intro i hi1 hi2; simp
    exact (Set.finite_range _).subset hsub
  obtain ⟨x, hxR, hx_len⟩ := (hinf.sdiff hshort_fin).nonempty
  have hx_ge : Fintype.card Q ≤ x.length := by
    have : ¬ (x.length < Fintype.card Q) := hx_len
    omega
  let f : Fin (Fintype.card Q + 1) → Q := fun i => dfa.mtr dfa.start (x.take i.1)
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hle; omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  wlog hlt : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij_ne.symm)
  let a : List Γ := x.take i.1
  let b : List Γ := (x.drop i.1).take (j.1 - i.1)
  let c : List Γ := x.drop j.1
  have hab : a ++ b = x.take j.1 := by
    apply List.ext_getElem
    · simp only [a, b, List.length_append, List.length_take, List.length_drop]
      have := i.2; have := j.2; omega
    · intro k hk1 hk2
      simp only [List.length_take] at hk2
      have := i.2; have := j.2
      by_cases hki : k < i.1
      · rw [List.getElem_append_left (by simp [a]; omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp [a]; omega)]
        simp only [a, b, List.length_take, List.getElem_take, List.getElem_drop]
        congr 1; omega
  have habc : a ++ b ++ c = x := by rw [hab]; exact List.take_append_drop j.1 x
  have hb_ne : b ≠ [] := by
    rw [← List.length_pos_iff]
    simp only [b, List.length_take, List.length_drop]
    have := i.2; have := j.2; have : i.1 < j.1 := hlt; omega
  have hloop : dfa.mtr (dfa.mtr dfa.start a) b = dfa.mtr dfa.start a := by
    rw [← FLTS.mtr_append_eq, hab]; exact hij_eq.symm
  have hloop_n : ∀ n, dfa.mtr (dfa.mtr dfa.start a) (List.replicate n b).flatten =
      dfa.mtr dfa.start a := by
    intro n; induction n with
    | zero => simp [FLTS.mtr_nil_eq]
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, FLTS.mtr_append_eq, hloop, ih]
  have hx_acc : dfa.mtr dfa.start x ∈ dfa.accept := by
    rw [← hdfa] at hxR; exact hxR
  refine ⟨a, b, c, hb_ne, fun n => ?_⟩
  rw [← hdfa]
  change dfa.mtr dfa.start (a ++ (List.replicate n b).flatten ++ c) ∈ dfa.accept
  rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, hloop_n n]
  rw [← habc, FLTS.mtr_append_eq, FLTS.mtr_append_eq, hloop] at hx_acc
  exact hx_acc

/-- Peeling off a nonempty run of `n + 1` equal idempotents from `T.pi`. -/
private theorem pi_drop_idem_run {S₁ Sω : Type*} (T : OmegaSemigroup S₁ Sω)
    {e : S₁} (he : T.mul e e = e) :
    ∀ (n : ℕ) (s : ωSequence S₁), (∀ j ≤ n, s j = e) →
      T.pi s = T.act e (T.pi (s.drop (n + 1))) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [← T.act_pi s, hs 0 le_rfl]
  | succ n ih =>
    intro s hs
    rw [← T.act_pi s, hs 0 (Nat.zero_le _)]
    have h1 := ih (s.drop 1) (fun j hj => by
      rw [ωSequence.get_drop, Nat.add_comm]; exact hs (j + 1) (by omega))
    rw [h1, T.act_act, he]
    have hdrop : (s.drop 1).drop (n + 1) = s.drop (n + 1 + 1) := by
      apply ωSequence.ext; intro k
      rw [ωSequence.get_drop, ωSequence.get_drop, ωSequence.get_drop]
      congr 1; omega
    rw [hdrop]

/-- Helper: homomorphism image of a repeated nonempty word `w^{d + 1}` equals `spow1`. -/
private theorem hom_map_replicate {Γ : Type*} {S₁ Sω : Type*} {T : OmegaSemigroup S₁ Sω}
    (η : OmegaSemigroupHom (freeOmegaSemigroup Γ) T) (w : NonemptyWord Γ) :
    ∀ (d : ℕ),
      η.toPlus ⟨(List.replicate (d + 1) w.val).flatten, by
        rw [← List.length_pos_iff, replicate_flatten_length]
        exact Nat.mul_pos (Nat.succ_pos d) w.val_length_pos⟩ =
      spow1 T.mul (η.toPlus w) d := by
  intro d
  induction d with
  | zero =>
    have hw : (⟨(List.replicate 1 w.val).flatten, by
        rw [← List.length_pos_iff, replicate_flatten_length]
        exact Nat.mul_pos Nat.zero_lt_one w.val_length_pos⟩ : NonemptyWord Γ) = w := by
      apply NonemptyWord.ext; simp
    rw [hw, spow1_zero]
  | succ d ih =>
    have hne_prev : (List.replicate (d + 1) w.val).flatten ≠ [] := by
      rw [← List.length_pos_iff, replicate_flatten_length]
      exact Nat.mul_pos (Nat.succ_pos d) w.val_length_pos
    have hne_cur : (List.replicate (d + 1 + 1) w.val).flatten ≠ [] := by
      rw [← List.length_pos_iff, replicate_flatten_length]
      exact Nat.mul_pos (Nat.succ_pos _) w.val_length_pos
    have hEq : (⟨(List.replicate (d + 1 + 1) w.val).flatten, hne_cur⟩ : NonemptyWord Γ) =
        (freeOmegaSemigroup Γ).mul w ⟨(List.replicate (d + 1) w.val).flatten, hne_prev⟩ := by
      apply NonemptyWord.ext
      rw [freeOmegaSemigroup_mul, NonemptyWord.append_val]
      change (List.replicate (d + 1 + 1) w.val).flatten =
        w.val ++ (List.replicate (d + 1) w.val).flatten
      rw [List.replicate_succ, List.flatten_cons]
    rw [hEq, η.map_mul, ih, spow1_succ]

/-! ### Part (a): `(ℵ₀, ωA) → (ℵ₀, ωREG)^k_ℓ` -/

/-- Theorem `T-countable`, part (a) (`main.tex:407`):
For all `k ≥ 2` and `ℓ : ℕ`, `(ℵ₀, ωA) → (ℵ₀, ωREG)^k_ℓ`. -/
theorem theorem_countable_a {k ℓ : ℕ} (hk : 2 ≤ k) :
    OmegaAutoPartitionArrow ℵ₀ ℵ₀ (fun _ _ _ H => H.IsRegular) k ℓ := by
  classical
  rw [omegaAutoPartitionArrow_iff]
  intro V G Γ _ _ P hV_card
  -- Step 1: Pass to an injective ultimately-periodic presentation `(L', P.map)` via BKR
  obtain ⟨L', m, us, vs, hL'_reg, hL'_sub, hL'_inj, hL'_surj, hL'_per⟩ :=
    countable_omegaAutomatic_inj_presentation P.dom_regular P.map P.map_surjective P.eq_automatic
      (le_of_eq hV_card)
  have hL'_inf : L'.toSet.Infinite := by
    intro hfin
    have hV_fin : (Set.univ : Set V).Finite := by
      have hEq : P.map '' L'.toSet = Set.univ := by
        ext v; simp only [Set.mem_image, Set.mem_univ, iff_true]; exact hL'_surj v
      rw [← hEq]; exact hfin.image P.map
    have hlt : #V < ℵ₀ := by
      have : Finite V := Set.finite_univ_iff.mp hV_fin
      exact Cardinal.lt_aleph0_of_finite V
    exact ne_of_lt hlt hV_card
  -- Step 2: Pigeonhole on the `m` ultimately-periodic equivalence classes
  have hex_j : ∃ j : Fin m,
      (L'.toSet ∩ { z | ultimatelyEqual (periodicWord (us j) (vs j)) z }).Infinite := by
    by_contra hall; push Not at hall
    apply hL'_inf
    have hsub : L'.toSet ⊆ ⋃ j : Fin m,
        L'.toSet ∩ { z | ultimatelyEqual (periodicWord (us j) (vs j)) z } := fun z hz => by
      obtain ⟨j, hj⟩ := hL'_per z hz
      exact Set.mem_iUnion.mpr ⟨j, hz, hj⟩
    exact (Set.finite_iUnion hall).subset hsub
  obtain ⟨j₀, hj₀_inf⟩ := hex_j
  let u₀ : List Γ := us j₀
  let v₀ : NonemptyWord Γ := vs j₀
  let p₀ : ωSequence Γ := NonemptyWord.flatten (ωSequence.const v₀)
  let d₀ : ℕ := v₀.val.length
  have hd₀_pos : 0 < d₀ := v₀.val_length_pos
  -- Define `L'' = L' ∩ [u₀ v₀^ω]_{∼_e}`, which is `ω`-regular and infinite
  let L'' : ωLanguage Γ := L' ⊓
    ωLanguage.ofSet { z | ∃ w ∈ ωLanguage.ofSet {periodicWord u₀ v₀}, ultimatelyEqual w z }
  have hL''_reg : L''.IsRegular :=
    hL'_reg.inf ((ultimatelyEqual_isOmegaAutomatic Γ).image_regular
      (isRegular_singleton_periodicWord u₀ v₀))
  have hL''_iff : ∀ z, z ∈ L'' ↔ z ∈ L' ∧ ultimatelyEqual (periodicWord u₀ v₀) z := fun z => by
    change z ∈ L' ∧ (∃ w, w = periodicWord u₀ v₀ ∧ ultimatelyEqual w z) ↔ _
    simp
  have hL''_inf : L''.toSet.Infinite := by
    convert hj₀_inf using 1; ext z; exact hL''_iff z
  -- Step 3: Build the infinite regular language `R = { w | w ++ω p₀ ∈ L'' } \ (⊤ * {v₀.val})`
  let Rpre : Language Γ := { w : List Γ | w ++ω p₀ ∈ L'' }
  have hRpre_reg : Rpre.IsRegular := by
    obtain ⟨S₁, Sω, _, _, S, A, η, hA⟩ := (isRegular_iff_omegaSemigroup L'').mp hL''_reg
    let dfa : DA.FinAcc (Option S₁) Γ :=
      { tr := fun s a => match s with
          | none => some (η.toPlus ⟨[a], by simp⟩)
          | some x => some (S.mul x (η.toPlus ⟨[a], by simp⟩))
        start := none
        accept := { s | match s with
          | none => η.toOmega p₀ ∈ A
          | some x => S.act x (η.toOmega p₀) ∈ A } }
    have hmtr : ∀ w : List Γ,
        dfa.mtr dfa.start w = if hw : w = [] then none else some (η.toPlus ⟨w, hw⟩) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => simp [dfa, FLTS.mtr_nil_eq]
      | append_singleton w a ih =>
        have hne : w ++ [a] ≠ [] := by simp
        rw [FLTS.mtr_concat_eq, ih]
        by_cases hw : w = []
        · subst hw
          simp only [↓reduceDIte, List.nil_append, List.cons_ne_self, dfa]
        · simp only [hw, hne, ↓reduceDIte]
          change some (S.mul (η.toPlus ⟨w, hw⟩) (η.toPlus ⟨[a], by simp⟩)) =
            some (η.toPlus ⟨w ++ [a], hne⟩)
          congr 1
          rw [← η.map_mul]
          congr 1; apply NonemptyWord.ext
          rw [freeOmegaSemigroup_mul, NonemptyWord.append_val]
    rw [Language.IsRegular.iff_dfa]
    refine ⟨Option S₁, inferInstance, dfa, ?_⟩
    ext w
    change dfa.mtr dfa.start w ∈ dfa.accept ↔ w ++ω p₀ ∈ L''
    rw [hmtr w, hA]
    by_cases hw : w = []
    · subst hw
      change η.toOmega p₀ ∈ A ↔ η.toOmega p₀ ∈ A
      rfl
    · simp only [hw, ↓reduceDIte, dfa]
      change S.act (η.toPlus ⟨w, hw⟩) (η.toOmega p₀) ∈ A ↔ η.toOmega (w ++ω p₀) ∈ A
      rw [← η.map_act, freeOmegaSemigroup_act]
  let R : Language Γ := Rpre ⊓ ((⊤ : Language Γ) * ({v₀.val} : Language Γ))ᶜ
  have hR_reg : R.IsRegular :=
    hRpre_reg.inf (Language.IsRegular.compl
      (Language.IsRegular.top.mul (isRegular_list_singleton v₀.val)))
  have hR_inf : (R : Set (List Γ)).Infinite := by
    have hsurj_R : ∀ z ∈ L'', ∃ w ∈ R, w ++ω p₀ = z := by
      intro z hz
      have hue := ((hL''_iff z).mp hz).2
      obtain ⟨M, hM⟩ := ultimatelyEqual_iff.mp hue
      have hex_drop : ∃ n : ℕ, z.drop n = p₀ := by
        refine ⟨u₀.length + M * d₀, ?_⟩
        apply ωSequence.ext; intro t
        rw [ωSequence.get_drop]
        have hge : M ≤ u₀.length + M * d₀ + t := by
          have : M ≤ M * d₀ := Nat.le_mul_of_pos_right M hd₀_pos; omega
        rw [← hM _ hge, periodicWord_eq,
          show u₀.length + M * d₀ + t = u₀.length + (M * d₀ + t) by omega,
          ωSequence.get_append_right (M * d₀ + t) u₀]
        exact flatten_const_get_add_mul v₀ M t
      let n₀ := Nat.find hex_drop
      have hn₀_spec : z.drop n₀ = p₀ := Nat.find_spec hex_drop
      have hw_app : z.take n₀ ++ω p₀ = z := by
        rw [← hn₀_spec]; exact take_append_drop_eq z n₀
      refine ⟨z.take n₀, ⟨by change z.take n₀ ++ω p₀ ∈ L''; rw [hw_app]; exact hz, ?_⟩, hw_app⟩
      intro hmem_end
      change z.take n₀ ∈ ((⊤ : Language Γ) * ({v₀.val} : Language Γ)) at hmem_end
      rw [Language.mem_mul] at hmem_end
      obtain ⟨q, _, r, hr, hqr⟩ := hmem_end
      have hr_eq : r = v₀.val := hr
      rw [hr_eq] at hqr
      have hlen_n0 : n₀ = q.length + d₀ := by
        have := congrArg List.length hqr
        rw [List.length_append, ωSequence.length_take] at this; exact this.symm
      have hdrop_q : z.drop q.length = p₀ := by
        apply ωSequence.ext; intro t
        rw [ωSequence.get_drop, ← hw_app]
        by_cases ht : t < d₀
        · rw [ωSequence.get_append_left (q.length + t) (z.take n₀) p₀
            (by rw [ωSequence.length_take]; omega)]
          have h1 : (z.take n₀)[q.length + t]'(by rw [ωSequence.length_take]; omega) =
              (q ++ v₀.val)[q.length + t]'(by rw [List.length_append]; omega) := by
            congr 1; exact hqr.symm
          simp only [h1, List.getElem_append_right (Nat.le_add_right q.length t),
            Nat.add_sub_cancel_left]
          rw [show p₀ t = v₀.val[t % v₀.val.length]'(Nat.mod_lt t hd₀_pos) from
            flatten_const_get v₀ t]
          have ht' : t < v₀.val.length := ht
          simp [Nat.mod_eq_of_lt ht']
        · have hge : d₀ ≤ t := Nat.le_of_not_lt ht
          have hidx : q.length + t = (z.take n₀).length + (t - d₀) := by
            rw [ωSequence.length_take]; omega
          rw [hidx, ωSequence.get_append_right (t - d₀) (z.take n₀)]
          conv_rhs => rw [show t = 1 * d₀ + (t - d₀) by omega]
          exact (flatten_const_get_add_mul v₀ 1 (t - d₀)).symm
      exact Nat.find_min hex_drop (show q.length < n₀ by omega) hdrop_q
    intro hR_fin
    apply hL''_inf
    refine (hR_fin.image (fun w => w ++ω p₀)).subset fun z hz => ?_
    obtain ⟨w, hwR, hwEq⟩ := hsurj_R z hz
    exact ⟨w, hwR, hwEq⟩
  -- Step 4: Pump `R` to obtain `a, b, c` (`b ≠ []`) with `a ++ b^n ++ c ∈ R` for all `n`
  obtain ⟨a, b, c, hb_ne, hpump⟩ := regular_pumping_infinite hR_reg hR_inf
  have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb_ne
  have hinj_pump : Function.Injective (fun n : ℕ => a ++ (List.replicate n b).flatten ++ c ++ω p₀)
    := by
    intro m n hEq
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this hEq.symm (Ne.symm hne) (by omega)
    let q : List Γ := (List.replicate (n - m) b).flatten
    have hq_pos : 0 < q.length := by
      rw [replicate_flatten_length]; exact Nat.mul_pos (by omega) hb_pos
    have hsplit_bn : (List.replicate n b).flatten = (List.replicate m b).flatten ++ q := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    have hper_q : c ++ω p₀ = q ++ω (c ++ω p₀) := by
      have hdrop := congrArg (fun x => x.drop (a ++ (List.replicate m b).flatten).length) hEq
      have hL : (a ++ (List.replicate m b).flatten ++ c ++ω p₀).drop
          (a ++ (List.replicate m b).flatten).length = c ++ω p₀ := by
        rw [list_append_ωappend]
        apply ωSequence.ext; intro t
        rw [ωSequence.get_drop, ωSequence.get_append_right]
      have hR : (a ++ (List.replicate n b).flatten ++ c ++ω p₀).drop
          (a ++ (List.replicate m b).flatten).length = q ++ω (c ++ω p₀) := by
        rw [hsplit_bn, ← List.append_assoc, list_append_ωappend, list_append_ωappend]
        apply ωSequence.ext; intro t
        rw [ωSequence.get_drop, ωSequence.get_append_right]
      rw [hL, hR] at hdrop
      exact hdrop
    have hper_iter : ∀ r : ℕ, c ++ω p₀ = (List.replicate r q).flatten ++ω (c ++ω p₀) := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [List.replicate_succ, List.flatten_cons, list_append_ωappend, ← ih]
        exact hper_q
    let Qw : List Γ := (List.replicate d₀ q).flatten
    have hQw_eq : Qw = (List.replicate (d₀ * (n - m)) b).flatten := by
      dsimp only [Qw, q]
      induction d₀ with
      | zero => simp
      | succ t ih =>
        rw [List.replicate_succ, List.flatten_cons, ih, ← List.flatten_append, ← List.replicate_add,
          Nat.succ_mul, Nat.add_comm]
    let w : List Γ := a ++ (List.replicate (m + d₀ * (n - m)) b).flatten ++ c
    have hwR : w ∈ R := hpump (m + d₀ * (n - m))
    have hw_split : w = a ++ (List.replicate m b).flatten ++ Qw ++ c := by
      dsimp only [w]
      rw [List.replicate_add, List.flatten_append, ← hQw_eq]
      simp only [List.append_assoc]
    have hw_omega : w ++ω p₀ = a ++ (List.replicate m b).flatten ++ c ++ω p₀ := by
      rw [hw_split, list_append_ωappend, list_append_ωappend, ← hper_iter d₀,
        ← list_append_ωappend]
    have hQw_len : Qw.length = d₀ * q.length := replicate_flatten_length d₀ q
    have hw_len : w.length = (a ++ (List.replicate m b).flatten ++ c).length + d₀ * q.length := by
      rw [hw_split]; simp only [List.length_append, hQw_len]; omega
    have hw_ge : d₀ ≤ w.length := by
      have : d₀ ≤ d₀ * q.length := Nat.le_mul_of_pos_right d₀ hq_pos; omega
    have hw_end : w.drop (w.length - d₀) = v₀.val := by
      apply List.ext_getElem
      · rw [List.length_drop]; omega
      · intro s hs1 hs2
        rw [List.getElem_drop]
        have hlt_w : w.length - d₀ + s < w.length := by omega
        have h1 : (w ++ω p₀) (w.length - d₀ + s) = w[w.length - d₀ + s]'hlt_w :=
          ωSequence.get_append_left _ w p₀ hlt_w
        have hidx : w.length - d₀ + s =
            (a ++ (List.replicate m b).flatten ++ c).length + ((q.length - 1) * d₀ + s) := by
          have : d₀ ≤ d₀ * q.length := Nat.le_mul_of_pos_right d₀ hq_pos
          have hmul : (q.length - 1) * d₀ + d₀ = d₀ * q.length := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos, Nat.mul_comm]
          omega
        rw [← h1, hw_omega, hidx, ωSequence.get_append_right _ _,
          flatten_const_get_add_mul v₀ (q.length - 1) s, flatten_const_get]
        simp [Nat.mod_eq_of_lt hs2]
    apply hwR.2
    change w ∈ ((⊤ : Language Γ) * ({v₀.val} : Language Γ))
    rw [Language.mem_mul]
    exact ⟨w.take (w.length - d₀), trivial, v₀.val, rfl, by
      rw [← hw_end, List.take_append_drop]⟩
  -- Step 5: Build the finite product `ω`-semigroup recognizing all `ℓ` `k`-ary edge relations
  have hex_semi : ∀ i : Fin ℓ, ∃ (S₁ Sω : Type) (_ : Finite S₁) (_ : Finite Sω)
      (S : OmegaSemigroup S₁ Sω) (A : Set Sω)
      (η : OmegaSemigroupHom (freeOmegaSemigroup (Fin k → Γ)) S),
      ∀ z : ωSequence (Fin k → Γ),
        η.toOmega z ∈ A ↔
          z ∈ convolve '' { xs : Fin k → ωSequence Γ | (∀ j, xs j ∈ P.dom) ∧
            ∃ s ∈ G.edges i, (↑s : Set V) = Set.range (fun j => P.map (xs j)) } := by
    intro i
    have hreg := (isOmegaAutomaticRel_iff).mp (P.edge_automatic i)
    obtain ⟨S₁, Sω, h1, h2, S, A, η, hA⟩ := (isRegular_iff_omegaSemigroup _).mp hreg
    refine ⟨S₁, Sω, h1, h2, S, A, η, fun z => ?_⟩
    have hz : z ∈ ωLanguage.ofSet (convolve '' { xs : Fin k → ωSequence Γ | (∀ j, xs j ∈ P.dom) ∧
        ∃ s ∈ G.edges i, (↑s : Set V) = Set.range (fun j => P.map (xs j)) }) ↔
        z ∈ ωLanguage.ofSet (η.toOmega ⁻¹' A) := by
      rw [hA]
    exact hz.symm
  let S₁ : Fin ℓ → Type := fun i => (hex_semi i).choose
  let Sω : Fin ℓ → Type := fun i => (hex_semi i).choose_spec.choose
  let _ : ∀ i, Finite (S₁ i) := fun i => (hex_semi i).choose_spec.choose_spec.choose
  let _ : ∀ i, Finite (Sω i) := fun i => (hex_semi i).choose_spec.choose_spec.choose_spec.choose
  let Sfam : ∀ i : Fin ℓ, OmegaSemigroup (S₁ i) (Sω i) :=
    fun i => (hex_semi i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let Afam : ∀ i : Fin ℓ, Set (Sω i) :=
    fun i => (hex_semi i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let ηfam : ∀ i : Fin ℓ, OmegaSemigroupHom (freeOmegaSemigroup (Fin k → Γ)) (Sfam i) := fun i =>
    (hex_semi i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hAfam : ∀ (i : Fin ℓ) (z : ωSequence (Fin k → Γ)),
      (ηfam i).toOmega z ∈ Afam i ↔
        z ∈ convolve '' { xs : Fin k → ωSequence Γ | (∀ j, xs j ∈ P.dom) ∧
          ∃ s ∈ G.edges i, (↑s : Set V) = Set.range (fun j => P.map (xs j)) } := fun i =>
    (hex_semi i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let T : OmegaSemigroup (∀ i : Fin ℓ, S₁ i) (∀ i : Fin ℓ, Sω i) :=
    { mul := fun a b i => (Sfam i).mul (a i) (b i)
      act := fun a x i => (Sfam i).act (a i) (x i)
      pi := fun f i => (Sfam i).pi (f.map fun g => g i)
      mul_assoc := fun a b c => funext fun i => (Sfam i).mul_assoc _ _ _
      act_act := fun a b x => funext fun i => (Sfam i).act_act _ _ _
      act_pi := fun f => funext fun i => by
        have h := (Sfam i).act_pi (f.map fun g => g i)
        have hdrop : (f.map fun g => g i).drop 1 = (f.drop 1).map fun g => g i := by
          apply ωSequence.ext; intro n; rfl
        rw [hdrop] at h
        exact h
      pi_group := fun f g hg hg0 => funext fun i => by
        have h := (Sfam i).pi_group (f.map fun h => h i) g hg hg0
        convert h using 2
        apply ωSequence.ext; intro n
        have hpr : ∀ a m, semigroupProdRange (fun x y j => (Sfam j).mul (x j) (y j)) f a m i =
            semigroupProdRange (Sfam i).mul (f.map fun h => h i) a m := by
          intro a m; induction m generalizing a with
          | zero => simp [ωSequence.get_map]
          | succ m ih =>
            simp only [semigroupProdRange_succ, ωSequence.get_map]
            exact congrArg ((Sfam i).mul (f a i)) (ih (a + 1))
        exact hpr (g n) (g (n + 1) - g n - 1) }
  let η : OmegaSemigroupHom (freeOmegaSemigroup (Fin k → Γ)) T :=
    { toPlus := fun w i => (ηfam i).toPlus w
      toOmega := fun z i => (ηfam i).toOmega z
      map_mul := fun u v => funext fun i => (ηfam i).map_mul u v
      map_act := fun u z => funext fun i => (ηfam i).map_act u z
      map_pi := fun ws => funext fun i => by
        have h := (ηfam i).map_pi ws
        convert h using 2
        apply ωSequence.ext; intro n; rfl }
  have hη_toOmega : ∀ (z : ωSequence (Fin k → Γ)) (i : Fin ℓ),
      η.toOmega z i = (ηfam i).toOmega z := fun _ _ => rfl
  obtain ⟨Pexp, hPexp_pos, hPexp_idem⟩ := exists_idempotent_pow T.mul_assoc
  -- Step 6: Define block words `B = b^{d₀}`, `stepW = B^D`, `a' = a ++ stepW`, and `y t`
  let B : List Γ := (List.replicate d₀ b).flatten
  have hB_len : B.length = d₀ * b.length := replicate_flatten_length d₀ b
  have hB_pos : 0 < B.length := by rw [hB_len]; exact Nat.mul_pos hd₀_pos hb_pos
  let D : ℕ := (c.length + 1) * Pexp
  have hD_pos : 0 < D := Nat.mul_pos (Nat.succ_pos _) hPexp_pos
  let stepW : List Γ := (List.replicate D B).flatten
  have hstepW_len : stepW.length = D * B.length := replicate_flatten_length D B
  have hstepW_gt_c : c.length < stepW.length := by
    rw [hstepW_len]
    have h1 : c.length + 1 ≤ D := Nat.le_mul_of_pos_right _ hPexp_pos
    have h2 : D ≤ D * B.length := Nat.le_mul_of_pos_right _ hB_pos
    omega
  have hstepW_pos : 0 < stepW.length := by omega
  let a' : List Γ := a ++ stepW
  have ha'_ne : a' ≠ [] := by rw [← List.length_pos_iff, List.length_append]; omega
  have hrep_b : ∀ r : ℕ, (List.replicate r stepW).flatten =
      (List.replicate (r * (D * d₀)) b).flatten := by
    have hB_rep : B = (List.replicate d₀ b).flatten := rfl
    have hstep_b : stepW = (List.replicate (D * d₀) b).flatten := by
      dsimp only [stepW]
      induction D with
      | zero => simp
      | succ d ih =>
        rw [List.replicate_succ, List.flatten_cons, ih, hB_rep, ← List.flatten_append,
          ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, hstep_b, ← List.flatten_append,
        ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
  let y : ℕ → ωSequence Γ := fun t =>
    a' ++ (List.replicate (2 * (t + 1)) stepW).flatten ++ c ++ω p₀
  have hy_eq_pump : ∀ t : ℕ,
      y t = a ++ (List.replicate ((1 + 2 * (t + 1)) * (D * d₀)) b).flatten ++ c ++ω p₀ :=
        fun t => by
    dsimp only [y, a']
    congr 1; congr 1
    rw [List.append_assoc, show stepW ++ (List.replicate (2 * (t + 1)) stepW).flatten =
      (List.replicate (1 + 2 * (t + 1)) stepW).flatten from by
        rw [Nat.add_comm 1, List.replicate_succ, List.flatten_cons],
      hrep_b]
  have hy_mem_L' : ∀ t : ℕ, y t ∈ L' := fun t => by
    rw [hy_eq_pump t]
    have hRmem := (hpump ((1 + 2 * (t + 1)) * (D * d₀))).1
    exact ((hL''_iff _).mp hRmem).1
  have hy_inj : Function.Injective y := fun t₁ t₂ hEq => by
    rw [hy_eq_pump t₁, hy_eq_pump t₂] at hEq
    have hidx := hinj_pump hEq
    have hpos : 0 < D * d₀ := Nat.mul_pos hD_pos hd₀_pos
    have h1 := Nat.eq_of_mul_eq_mul_right hpos hidx
    omega
  -- Step 7: Define the `ω`-regular language `H = { y t | t ∈ ℕ }`
  let H : ωLanguage Γ :=
    (({a' ++ stepW ++ stepW} : Language Γ) * KStar.kstar ({stepW ++ stepW} : Language Γ) *
      ({c} : Language Γ)) * omegaPow' ({v₀.val} : Language Γ)
  have hH_reg : H.IsRegular :=
    ωLanguage.IsRegular.hmul
      (((isRegular_list_singleton (a' ++ stepW ++ stepW)).mul
        (Language.IsRegular.kstar (isRegular_list_singleton (stepW ++ stepW)))).mul
        (isRegular_list_singleton c))
      (isRegular_omegaPow' (isRegular_list_singleton v₀.val))
  have hH_eq_range : H.toSet = Set.range y := by
    ext z
    change z ∈ H ↔ z ∈ Set.range y
    simp only [H, ωLanguage.mem_hmul, Language.mem_mul,
      mem_kstar_singleton, mem_omegaPow'_singleton, Set.mem_range]
    have hrep2 : ∀ t : ℕ, stepW ++ stepW ++ (List.replicate t (stepW ++ stepW)).flatten =
        (List.replicate (2 * (t + 1)) stepW).flatten := by
      intro t
      induction t with
      | zero => simp [List.replicate_succ]
      | succ t ih =>
        rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc,
          show stepW ++ stepW ++ (stepW ++ stepW) ++ (List.replicate t (stepW ++ stepW)).flatten =
            stepW ++ stepW ++ (stepW ++ stepW ++ (List.replicate t (stepW ++ stepW)).flatten) by
            simp [List.append_assoc],
          ih, show 2 * (t + 1 + 1) = 2 * (t + 1) + 2 by omega,
          List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
          ← List.append_assoc]
    constructor
    · rintro ⟨w, ⟨w₁, ⟨w₀, hw₀, x, ⟨t, rfl⟩, rfl⟩, w₂, hw₂, rfl⟩, y₀, hy₀, rfl⟩
      have hw₀' : w₀ = a' ++ stepW ++ stepW := hw₀
      have hw₂' : w₂ = c := hw₂
      subst hw₀'; subst hw₂'
      refine ⟨t, ?_⟩
      dsimp only [y]
      rw [← hrep2 t, hy₀]
      simp [List.append_assoc, p₀]
    · rintro ⟨t, rfl⟩
      refine ⟨a' ++ stepW ++ stepW ++ (List.replicate t (stepW ++ stepW)).flatten ++ c,
        ⟨a' ++ stepW ++ stepW ++ (List.replicate t (stepW ++ stepW)).flatten,
          ⟨a' ++ stepW ++ stepW, rfl, (List.replicate t (stepW ++ stepW)).flatten, ⟨t, rfl⟩, rfl⟩,
          c, rfl, rfl⟩, p₀, rfl, ?_⟩
      dsimp only [y]
      rw [← hrep2 t]
      simp [List.append_assoc]
  have hH_sub : H ≤ P.dom := fun z hz => by
    have hz' : z ∈ Set.range y := hH_eq_range ▸ hz
    obtain ⟨t, rfl⟩ := hz'
    exact hL'_sub (hy_mem_L' t)
  -- Step 8: Show `η.toOmega (convolve (y ∘ t))` is constant across all `StrictMono (t : Fin k → ℕ)`
  let q₀ : List Γ := (p₀.drop (stepW.length - c.length)).take B.length
  have hq₀_len : q₀.length = B.length := ωSequence.length_take B.length _
  have hq₀_get : ∀ s (hs : s < B.length),
      q₀[s]'(hq₀_len.symm ▸ hs) = p₀ (stepW.length - c.length + s) := fun s hs => by
    dsimp only [q₀]
    change ((p₀.drop (stepW.length - c.length)).extract 0 B.length)[s]'(by
      simp [ωSequence.length_extract, hs]) = _
    rw [ωSequence.get_extract (by omega), Nat.zero_add, ωSequence.get_drop]
  have hy_block_lt : ∀ (t m u s : ℕ) (_ : m < 2 * (t + 1)) (_ : u < D) (hs : s < B.length),
      y t (a'.length + m * stepW.length + u * B.length + s) = B[s]'hs := by
    intro t m u s hm hu hs
    have hlt_step : u * B.length + s < stepW.length := by
      rw [hstepW_len]
      have := Nat.mul_le_mul_right B.length hu; rw [Nat.succ_mul] at this; omega
    have hlt_rep : m * stepW.length + u * B.length + s <
        ((List.replicate (2 * (t + 1)) stepW).flatten).length := by
      rw [replicate_flatten_length (2 * (t + 1)) stepW]
      have h1 : m * stepW.length + stepW.length ≤ 2 * (t + 1) * stepW.length := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right stepW.length hm
      rw [Nat.add_assoc]
      exact lt_of_lt_of_le (Nat.add_lt_add_left hlt_step (m * stepW.length)) h1
    dsimp only [y]
    rw [show a'.length + m * stepW.length + u * B.length + s =
        a'.length + (m * stepW.length + u * B.length + s) by omega,
      List.append_assoc, list_append_ωappend, ωSequence.get_append_right _ a',
      list_append_ωappend, ωSequence.get_append_left _ _ _ hlt_rep]
    have hstep1 := replicate_flatten_get (2 * (t + 1)) stepW m (u * B.length + s) hm hlt_step
    have hstep2 := replicate_flatten_get D B u s hu hs
    convert hstep1.trans hstep2 using 2; omega
  have hy_block_eq : ∀ (t j : ℕ) (hj : j < stepW.length),
      y t (a'.length + (2 * (t + 1)) * stepW.length + j) =
        (c ++ p₀.take (stepW.length - c.length))[j]'(by
          rw [List.length_append, ωSequence.length_take]; have := hstepW_gt_c; omega) := by
    intro t j hj
    dsimp only [y]
    have hlen_pref : (a' ++ (List.replicate (2 * (t + 1)) stepW).flatten).length =
        a'.length + (2 * (t + 1)) * stepW.length := by
      rw [List.length_append, replicate_flatten_length]
    rw [show a'.length + (2 * (t + 1)) * stepW.length + j =
        (a' ++ (List.replicate (2 * (t + 1)) stepW).flatten).length + j by rw [hlen_pref],
      list_append_ωappend, ωSequence.get_append_right j _]
    by_cases hjc : j < c.length
    · rw [ωSequence.get_append_left j c p₀ hjc, List.getElem_append_left hjc]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hjc)]
      conv_lhs => rw [show j = c.length + (j - c.length) by omega]
      rw [ωSequence.get_append_right (j - c.length) c]
      have htake : (p₀.extract 0 (stepW.length - c.length))[j - c.length]'(by
          rw [ωSequence.length_extract]; omega) = p₀ (j - c.length) := by
        rw [ωSequence.get_extract (by omega), Nat.zero_add]
      exact htake.symm
  have hy_block_gt : ∀ (t m u s : ℕ) (_ : 2 * (t + 1) < m) (_ : u < D) (hs : s < B.length),
      y t (a'.length + m * stepW.length + u * B.length + s) = q₀[s]'(hq₀_len.symm ▸ hs) := by
    intro t m u s hm hu hs
    dsimp only [y]
    have hlen_all : (a' ++ (List.replicate (2 * (t + 1)) stepW).flatten ++ c).length =
        a'.length + 2 * (t + 1) * stepW.length + c.length := by
      simp only [List.length_append, replicate_flatten_length]
    have hdiff_mul : m * stepW.length - 2 * (t + 1) * stepW.length - c.length + (u * B.length + s) =
        (((m - 2 * (t + 1) - 1) * D + u) * b.length) * d₀ + (stepW.length - c.length + s) := by
      have hm1 : m = 2 * (t + 1) + 1 + (m - 2 * (t + 1) - 1) := by omega
      have h1 : m * stepW.length = 2 * (t + 1) * stepW.length + stepW.length +
          (m - 2 * (t + 1) - 1) * stepW.length := by
        conv_lhs => rw [hm1]
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h2 : (m - 2 * (t + 1) - 1) * stepW.length + u * B.length =
          (((m - 2 * (t + 1) - 1) * D + u) * b.length) * d₀ := by
        rw [hstepW_len, hB_len]
        have hmul1 : (m - 2 * (t + 1) - 1) * (D * (d₀ * b.length)) =
            ((m - 2 * (t + 1) - 1) * D * b.length) * d₀ := by ring
        have hmul2 : u * (d₀ * b.length) = (u * b.length) * d₀ := by ring
        rw [hmul1, hmul2, ← Nat.add_mul, ← Nat.add_mul]
      omega
    have hidx : a'.length + m * stepW.length + u * B.length + s =
        (a' ++ (List.replicate (2 * (t + 1)) stepW).flatten ++ c).length +
          ((((m - 2 * (t + 1) - 1) * D + u) * b.length) * d₀ +
            (stepW.length - c.length + s)) := by
      rw [hlen_all]
      have hle : 2 * (t + 1) * stepW.length + c.length ≤ m * stepW.length := by
        have : (2 * (t + 1) + 1) * stepW.length ≤ m * stepW.length := Nat.mul_le_mul_right _ hm
        rw [Nat.succ_mul] at this; omega
      omega
    rw [hidx, ωSequence.get_append_right _ _, flatten_const_get_add_mul v₀ _ _, hq₀_get s hs]
  let blockSym : ℕ → NonemptyWord (Fin k → Γ) := fun r =>
    ⟨List.ofFn fun s : Fin B.length => fun j : Fin k =>
        if j.1 < r then q₀[s.1]'(hq₀_len.symm ▸ s.2) else B[s.1]'s.2,
     by rw [← List.length_pos_iff, List.length_ofFn]; exact hB_pos⟩
  let blockPow : ℕ → NonemptyWord (Fin k → Γ) := fun r =>
    ⟨(List.replicate D (blockSym r).val).flatten, by
      rw [← List.length_pos_iff, replicate_flatten_length]
      exact Nat.mul_pos hD_pos (blockSym r).val_length_pos⟩
  let e : ℕ → (∀ i : Fin ℓ, S₁ i) := fun r => η.toPlus (blockPow r)
  have he_idem : ∀ r, T.mul (e r) (e r) = e r := fun r => by
    have hD_eq : D = (D - 1) + 1 := (Nat.sub_add_cancel hD_pos).symm
    have h1 : e r = spow1 T.mul (η.toPlus (blockSym r)) (D - 1) := by
      have h := hom_map_replicate η (blockSym r) (D - 1)
      convert h using 2
      apply NonemptyWord.ext
      dsimp only [blockPow]
      rw [Nat.sub_add_cancel hD_pos]
    have h2 : spow1 T.mul (η.toPlus (blockSym r)) (D - 1) =
        spow1 T.mul (η.toPlus (blockSym r)) (Pexp - 1) := by
      have hmul := spow1_mul T.mul_assoc (η.toPlus (blockSym r)) (Pexp - 1) c.length
      rw [Nat.sub_add_cancel hPexp_pos] at hmul
      rw [← hmul]
      exact spow1_mul_self_of_idempotent (hPexp_idem _) c.length
    rw [h1, h2]
    exact hPexp_idem _
  let Winit : NonemptyWord (Fin k → Γ) :=
    ⟨List.ofFn fun s : Fin a'.length => fun _ : Fin k => a'[s.1]'s.2,
     by rw [← List.length_pos_iff, List.length_ofFn]; exact List.length_pos_of_ne_nil ha'_ne⟩
  let Wtrans : Fin k → NonemptyWord (Fin k → Γ) := fun r =>
    ⟨List.ofFn fun s : Fin stepW.length => fun j : Fin k =>
      if j.1 < r.1 then q₀[s.1 % B.length]'(hq₀_len.symm ▸ Nat.mod_lt _ hB_pos)
      else if j.1 = r.1 then
        (c ++ p₀.take (stepW.length - c.length))[s.1]'(by
          rw [List.length_append, ωSequence.length_take]; omega)
      else B[s.1 % B.length]'(Nat.mod_lt _ hB_pos),
     by rw [← List.length_pos_iff, List.length_ofFn]; exact hstepW_pos⟩
  let tailVal : ℕ → (∀ i : Fin ℓ, Sω i) :=
    Nat.rec (T.pi (ωSequence.const (e k))) fun d prev =>
      if h : k - 1 - d < k then
        T.act (e (k - 1 - d)) (T.act (η.toPlus (Wtrans ⟨k - 1 - d, h⟩)) prev)
      else prev
  let val₀ : ∀ i : Fin ℓ, Sω i :=
    T.act (η.toPlus Winit)
      (T.act (e 0) (T.act (η.toPlus (Wtrans ⟨0, by omega⟩)) (tailVal (k - 1))))
  have hconst_val : ∀ (t : Fin k → ℕ), StrictMono t → η.toOmega (convolve (y ∘ t)) = val₀ := by
    intro t ht_mono
    let seqFn : ℕ → NonemptyWord (Fin k → Γ) := fun m =>
      if hm0 : m < 2 * (t ⟨0, by omega⟩ + 1) then blockPow 0
      else if hmk : 2 * (t ⟨k - 1, by omega⟩ + 1) < m then blockPow k
      else if hex : ∃ r : Fin k, m = 2 * (t r + 1) then Wtrans hex.choose
      else
        have hex_gap : ∃ r : ℕ, 2 * (t ⟨0, by omega⟩ + 1) < m ∧
            ∃ hr : r < k, m < 2 * (t ⟨r, hr⟩ + 1) := by
          refine ⟨k - 1, ?_, by omega, ?_⟩
          · by_contra hle; apply hex; exact ⟨⟨0, by omega⟩, by omega⟩
          · by_contra hge; apply hex; exact ⟨⟨k - 1, by omega⟩, by omega⟩
        blockPow (Nat.find hex_gap)
    let seq : ωSequence (NonemptyWord (Fin k → Γ)) := ωSequence.mk seqFn
    have hseq_def : ∀ m, seq m = seqFn m := fun _ => rfl
    have hseq_len : ∀ m, (seq m).val.length = stepW.length := fun m => by
      rw [hseq_def]; dsimp only [seqFn]
      split_ifs
      · simp [blockPow, blockSym, hstepW_len]
      · simp [blockPow, blockSym, hstepW_len]
      · simp [Wtrans]
      · simp [blockPow, blockSym, hstepW_len]
    have hseq_cum : ∀ m, NonemptyWord.cumLen seq m = m * stepW.length := by
      intro m; induction m with
      | zero => simp [NonemptyWord.cumLen_zero]
      | succ m ih => rw [NonemptyWord.cumLen_succ, ih, hseq_len m, Nat.succ_mul]
    have hseq_at_trans : ∀ r : Fin k, seq (2 * (t r + 1)) = Wtrans r := fun r => by
      have h1 : ¬ (2 * (t r + 1) < 2 * (t ⟨0, by omega⟩ + 1)) := by
        have := ht_mono.monotone (show (⟨0, by omega⟩ : Fin k) ≤ r from Nat.zero_le r.1); omega
      have h2 : ¬ (2 * (t ⟨k - 1, by omega⟩ + 1) < 2 * (t r + 1)) := by
        have := ht_mono.monotone (show r ≤ ⟨k - 1, by omega⟩ from by change r.1 ≤ k - 1; omega)
        omega
      have hex : ∃ r' : Fin k, 2 * (t r + 1) = 2 * (t r' + 1) := ⟨r, rfl⟩
      rw [hseq_def]; dsimp only [seqFn]
      simp only [h1, h2, hex, ↓reduceDIte]
      congr 1
      have hspec := hex.choose_spec
      exact ht_mono.injective (by omega)
    have hseq_lt0 : ∀ m, m < 2 * (t ⟨0, by omega⟩ + 1) → seq m = blockPow 0 := fun m hm => by
      rw [hseq_def]; dsimp only [seqFn]; simp only [hm, ↓reduceDIte]
    have hseq_gtk : ∀ m, 2 * (t ⟨k - 1, by omega⟩ + 1) < m → seq m = blockPow k := fun m hm => by
      have h1 : ¬ (m < 2 * (t ⟨0, by omega⟩ + 1)) := by
        have := ht_mono.monotone (show (⟨0, by omega⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from
          Nat.zero_le _)
        omega
      rw [hseq_def]; dsimp only [seqFn]; simp only [h1, hm, ↓reduceDIte]
    have hseq_gap : ∀ (r : ℕ) (hr : r + 1 < k) (m : ℕ),
        2 * (t ⟨r, by omega⟩ + 1) < m → m < 2 * (t ⟨r + 1, by omega⟩ + 1) →
        seq m = blockPow (r + 1) := by
      intro r hr m hm1 hm2
      have h0r : t ⟨0, by omega⟩ ≤ t ⟨r, by omega⟩ :=
        ht_mono.monotone (show (⟨0, by omega⟩ : Fin k) ≤ ⟨r, by omega⟩ from Nat.zero_le _)
      have h1 : ¬ (m < 2 * (t ⟨0, by omega⟩ + 1)) := by omega
      have h2 : ¬ (2 * (t ⟨k - 1, by omega⟩ + 1) < m) := by
        have := ht_mono.monotone (show (⟨r + 1, hr⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from by
          change r + 1 ≤ k - 1; omega)
        omega
      have h3 : ¬ ∃ r' : Fin k, m = 2 * (t r' + 1) := by
        rintro ⟨r', hr'⟩
        by_cases hle : r'.1 ≤ r
        · have := ht_mono.monotone (show r' ≤ ⟨r, by omega⟩ from hle); omega
        · have := ht_mono.monotone (show (⟨r + 1, hr⟩ : Fin k) ≤ r' from by
            change r + 1 ≤ r'.1; omega)
          omega
      rw [hseq_def]; dsimp only [seqFn]
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 1
      apply le_antisymm
      · exact Nat.find_min' _ ⟨by omega, hr, hm2⟩
      · by_contra hlt; push Not at hlt
        have hspec := Nat.find_spec (show ∃ r' : ℕ, 2 * (t ⟨0, by omega⟩ + 1) < m ∧
          ∃ hr' : r' < k, m < 2 * (t ⟨r', hr'⟩ + 1) from ⟨r + 1, by omega, hr, hm2⟩)
        have hle := ht_mono.monotone (show (⟨Nat.find _, hspec.2.1⟩ : Fin k) ≤ ⟨r, by omega⟩ from by
          change Nat.find _ ≤ r; omega)
        have hm_lt' := hspec.2.2
        omega
    have hconv_eq : convolve (y ∘ t) = Winit.val ++ω NonemptyWord.flatten seq := by
      apply ωSequence.ext; intro pos
      funext j
      rw [convolve_apply]
      by_cases hpos : pos < a'.length
      · have hlen_W : Winit.val.length = a'.length := List.length_ofFn
        rw [ωSequence.get_append_left pos Winit.val _ (by rw [hlen_W]; exact hpos)]
        have hget_W : (Winit.val[pos]'(by rw [hlen_W]; exact hpos)) j = a'[pos]'hpos := by
          simp [Winit]
        rw [hget_W]
        change y (t j) pos = a'[pos]'hpos
        dsimp only [y]
        rw [List.append_assoc, list_append_ωappend, ωSequence.get_append_left pos a' _ hpos]
      · have hlen_W : Winit.val.length = a'.length := List.length_ofFn
        set off := pos - a'.length
        set m := off / stepW.length
        set rem := off % stepW.length
        have hrem : rem < stepW.length := Nat.mod_lt _ hstepW_pos
        have hdm : m * stepW.length + rem = off := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod off stepW.length
        have hpos_eq : pos = Winit.val.length + (NonemptyWord.cumLen seq m + rem) := by
          rw [hlen_W, hseq_cum m]; omega
        conv_rhs => rw [hpos_eq]
        rw [ωSequence.get_append_right _ Winit.val,
          NonemptyWord.flatten_get_add seq m rem (by rw [hseq_len m]; exact hrem)]
        have hpos_eq' : pos = a'.length + m * stepW.length + rem := by omega
        set u := rem / B.length
        set s := rem % B.length
        have hs : s < B.length := Nat.mod_lt _ hB_pos
        have hu : u < D := by
          by_contra hge; push Not at hge
          have h1 : D * B.length ≤ u * B.length := Nat.mul_le_mul_right _ hge
          have h2 : u * B.length ≤ rem := Nat.div_mul_le_self _ _
          rw [hstepW_len] at hrem; omega
        have hdm_rem : u * B.length + s = rem := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod rem B.length
        have hblockPow_get : ∀ (r : ℕ) (hrm : rem < (blockPow r).val.length),
            ((blockPow r).val[rem]'hrm) j =
              if j.1 < r then q₀[s]'(hq₀_len.symm ▸ hs) else B[s]'hs := by
          intro r hrm
          have hlen_bs : (blockSym r).val.length = B.length := List.length_ofFn
          have h1 := replicate_flatten_get D (blockSym r).val u s hu (hlen_bs.symm ▸ hs)
          have hidx_eq : u * (blockSym r).val.length + s = rem := by rw [hlen_bs]; exact hdm_rem
          have h2 : (blockPow r).val[rem]'hrm = (blockSym r).val[s]'(hlen_bs.symm ▸ hs) := by
            have hget_eq : ∀ (a b : ℕ) (hab : a = b) (ha : a < (blockPow r).val.length)
                (hb : b < (blockPow r).val.length),
                (blockPow r).val[a]'ha = (blockPow r).val[b]'hb := by
              rintro _ _ rfl _ _; rfl
            exact (hget_eq _ _ hidx_eq.symm hrm _).trans h1
          rw [h2]; simp [blockSym]
        have hlist_get : ∀ (l₁ l₂ : List (Fin k → Γ)) (hl : l₁ = l₂)
            (h1 : rem < l₁.length) (h2 : rem < l₂.length),
            (l₁[rem]'h1) j = (l₂[rem]'h2) j := by
          rintro _ _ rfl _ _; rfl
        have hpos_u : a'.length + m * stepW.length + rem =
            a'.length + m * stepW.length + u * B.length + s := by omega
        by_cases hm0 : m < 2 * (t ⟨0, by omega⟩ + 1)
        · have hseqm := hseq_lt0 m hm0
          have hm_lt_j : m < 2 * (t j + 1) := by
            have := ht_mono.monotone (show (⟨0, by omega⟩ : Fin k) ≤ j from Nat.zero_le j.1); omega
          have hL : y (t j) pos = B[s]'hs := by
            rw [hpos_eq', hpos_u]; exact hy_block_lt (t j) m u s hm_lt_j hu hs
          have hR : ((seq m).val[rem]'(by rw [hseq_len m]; exact hrem)) j = B[s]'hs := by
            have hget := hlist_get (seq m).val (blockPow 0).val
              (congrArg NonemptyWord.val hseqm) (by rw [hseq_len m]; exact hrem)
              (by rw [← congrArg (fun w => w.val.length) hseqm, hseq_len m]; exact hrem)
            rw [hget, hblockPow_get 0 _]; simp
          exact hL.trans hR.symm
        · by_cases hmk : 2 * (t ⟨k - 1, by omega⟩ + 1) < m
          · have hseqm := hseq_gtk m hmk
            have hm_gt_j : 2 * (t j + 1) < m := by
              have := ht_mono.monotone (show j ≤ ⟨k - 1, by omega⟩ from by
                change j.1 ≤ k - 1; omega)
              omega
            have hL : y (t j) pos = q₀[s]'(hq₀_len.symm ▸ hs) := by
              rw [hpos_eq', hpos_u]; exact hy_block_gt (t j) m u s hm_gt_j hu hs
            have hR : ((seq m).val[rem]'(by rw [hseq_len m]; exact hrem)) j =
                q₀[s]'(hq₀_len.symm ▸ hs) := by
              have hget := hlist_get (seq m).val (blockPow k).val
                (congrArg NonemptyWord.val hseqm) (by rw [hseq_len m]; exact hrem)
                (by rw [← congrArg (fun w => w.val.length) hseqm, hseq_len m]; exact hrem)
              rw [hget, hblockPow_get k _]; simp [j.2]
            exact hL.trans hR.symm
          · by_cases hex : ∃ r : Fin k, m = 2 * (t r + 1)
            · obtain ⟨r, hm_eq⟩ := hex
              have hseqm : seq m = Wtrans r := by rw [hm_eq]; exact hseq_at_trans r
              have hR := hlist_get (seq m).val (Wtrans r).val
                (congrArg NonemptyWord.val hseqm) (by rw [hseq_len m]; exact hrem)
                (by simp [Wtrans, hrem])
              rw [hR]; simp only [Wtrans, List.getElem_ofFn]
              rcases lt_trichotomy j.1 r.1 with hlt_jr | heq_jr | hgt_jr
              · simp only [hlt_jr, ↓reduceIte]
                have hgt_m : 2 * (t j + 1) < m := by
                  have := ht_mono (show j < r from hlt_jr); omega
                change y (t j) pos = _
                rw [hpos_eq', hpos_u]
                exact hy_block_gt (t j) m u s hgt_m hu hs
              · have hjr : j = r := Fin.ext heq_jr
                subst hjr
                simp only [lt_irrefl, ↓reduceIte]
                change y (t j) pos = _
                rw [hpos_eq', hm_eq]
                exact hy_block_eq (t j) rem hrem
              · have h1 : ¬ (j.1 < r.1) := by omega
                have h2 : j.1 ≠ r.1 := by omega
                simp only [h1, h2, ↓reduceIte]
                have hlt_m : m < 2 * (t j + 1) := by
                  have := ht_mono (show r < j from hgt_jr); omega
                change y (t j) pos = _
                rw [hpos_eq', hpos_u]
                exact hy_block_lt (t j) m u s hlt_m hu hs
            · have hex_r : ∃ r : ℕ, ∃ hr : r < k, m < 2 * (t ⟨r, hr⟩ + 1) :=
                ⟨k - 1, by omega, by
                  by_contra hge; apply hex; exact ⟨⟨k - 1, by omega⟩, by omega⟩⟩
              set r₁ := Nat.find hex_r
              have hr₁_spec := Nat.find_spec hex_r
              have hr₁_pos : 0 < r₁ := by
                by_contra h0; have hr₁_0 : r₁ = 0 := by omega
                have hlt0 : m < 2 * (t ⟨r₁, hr₁_spec.1⟩ + 1) := hr₁_spec.2
                have hfin0 : (⟨r₁, hr₁_spec.1⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hr₁_0
                rw [hfin0] at hlt0
                exact hm0 hlt0
              let r := r₁ - 1
              have hr_lt : r + 1 < k := by rw [Nat.sub_add_cancel hr₁_pos]; exact hr₁_spec.1
              have hm_gt : 2 * (t ⟨r, by omega⟩ + 1) < m := by
                have hnot : ¬ (m < 2 * (t ⟨r, by omega⟩ + 1)) := fun h =>
                  Nat.find_min hex_r (show r < r₁ by omega) ⟨by omega, h⟩
                have hne : m ≠ 2 * (t ⟨r, by omega⟩ + 1) := fun h => hex ⟨⟨r, by omega⟩, h⟩
                omega
              have hm_lt : m < 2 * (t ⟨r + 1, hr_lt⟩ + 1) := by
                have hfin : (⟨r + 1, hr_lt⟩ : Fin k) = ⟨r₁, hr₁_spec.1⟩ :=
                  Fin.ext (Nat.sub_add_cancel hr₁_pos)
                rw [hfin]; exact hr₁_spec.2
              have hseqm := hseq_gap r hr_lt m hm_gt hm_lt
              have hR : ((seq m).val[rem]'(by rw [hseq_len]; exact hrem)) j =
                  if j.1 < r + 1 then q₀[s]'(hq₀_len.symm ▸ hs) else B[s]'hs := by
                have hget := hlist_get (seq m).val (blockPow (r + 1)).val
                  (congrArg NonemptyWord.val hseqm) (by rw [hseq_len m]; exact hrem)
                  (by rw [← congrArg (fun w => w.val.length) hseqm, hseq_len m]; exact hrem)
                rw [hget]; exact hblockPow_get (r + 1) _
              rw [hR]
              by_cases hjr : j.1 < r + 1
              · simp only [hjr, ↓reduceIte]
                have hle := ht_mono.monotone (show j ≤ ⟨r, by omega⟩ from by
                  change j.1 ≤ r; omega)
                change y (t j) pos = _
                rw [hpos_eq', hpos_u]
                exact hy_block_gt (t j) m u s (by omega) hu hs
              · simp only [hjr, ↓reduceIte]
                have hle := ht_mono.monotone (show (⟨r + 1, hr_lt⟩ : Fin k) ≤ j from by
                  change r + 1 ≤ j.1; omega)
                change y (t j) pos = _
                rw [hpos_eq', hpos_u]
                exact hy_block_lt (t j) m u s (by omega) hu hs
    rw [hconv_eq, ← freeOmegaSemigroup_act, η.map_act, ← freeOmegaSemigroup_pi, η.map_pi]
    set s := seq.map η.toPlus
    have htail : ∀ d : ℕ, d ≤ k - 1 →
        T.pi (s.drop (2 * (t ⟨k - 1 - d, by omega⟩ + 1) + 1)) = tailVal d := by
      intro d
      induction d with
      | zero =>
        intro _
        have hconst : s.drop (2 * (t ⟨k - 1 - 0, by omega⟩ + 1) + 1) = ωSequence.const (e k) := by
          apply ωSequence.ext; intro n
          rw [ωSequence.get_drop, ωSequence.get_map]
          have hgt : 2 * (t ⟨k - 1, by omega⟩ + 1) < 2 * (t ⟨k - 1 - 0, by omega⟩ + 1) + 1 + n := by
            simp; omega
          rw [hseq_gtk _ hgt]; rfl
        rw [hconst]; rfl
      | succ d ih =>
        intro hd
        let r := k - 1 - (d + 1)
        have hr_lt : r + 1 < k := by omega
        have hr_eq : r + 1 = k - 1 - d := by omega
        have hgap_pos : 0 < 2 * (t ⟨r + 1, hr_lt⟩ + 1) - (2 * (t ⟨r, by omega⟩ + 1) + 1) := by
          have := ht_mono (show (⟨r, by omega⟩ : Fin k) < ⟨r + 1, hr_lt⟩ from
            Fin.mk_lt_mk.mpr (by omega))
          omega
        set g := 2 * (t ⟨r + 1, hr_lt⟩ + 1) - (2 * (t ⟨r, by omega⟩ + 1) + 1) - 1
        have hrun := pi_drop_idem_run T (he_idem (r + 1)) g
          (s.drop (2 * (t ⟨r, by omega⟩ + 1) + 1)) (fun j hj => by
            rw [ωSequence.get_drop, ωSequence.get_map]
            rw [hseq_gap r hr_lt _ (by omega) (by omega)])
        have hdrop_eq : (s.drop (2 * (t ⟨r, by omega⟩ + 1) + 1)).drop (g + 1) =
            s.drop (2 * (t ⟨r + 1, hr_lt⟩ + 1)) := by
          apply ωSequence.ext; intro n
          rw [ωSequence.get_drop, ωSequence.get_drop, ωSequence.get_drop]; congr 1; omega
        change T.pi (s.drop (2 * (t ⟨r, by omega⟩ + 1) + 1)) = tailVal (d + 1)
        rw [hrun, hdrop_eq, ← T.act_pi]
        have h0 : (s.drop (2 * (t ⟨r + 1, hr_lt⟩ + 1))) 0 = η.toPlus (Wtrans ⟨r + 1, hr_lt⟩) := by
          rw [ωSequence.get_drop, Nat.add_zero, ωSequence.get_map, hseq_at_trans ⟨r + 1, hr_lt⟩]
        have hdrop1 : (s.drop (2 * (t ⟨r + 1, hr_lt⟩ + 1))).drop 1 =
            s.drop (2 * (t ⟨k - 1 - d, by omega⟩ + 1) + 1) := by
          apply ωSequence.ext; intro n
          rw [ωSequence.get_drop, ωSequence.get_drop, ωSequence.get_drop]
          congr 1; simp only [← hr_eq]; omega
        rw [h0, hdrop1, ih (by omega)]
        change T.act (e (r + 1)) (T.act (η.toPlus (Wtrans ⟨r + 1, hr_lt⟩)) (tailVal d)) =
          if h : k - 1 - d < k then
            T.act (e (k - 1 - d)) (T.act (η.toPlus (Wtrans ⟨k - 1 - d, h⟩)) (tailVal d))
          else tailVal d
        have hlt_k : k - 1 - d < k := by omega
        simp only [hlt_k, ↓reduceDIte]
        congr 1
        · exact congrArg e hr_eq
        · congr 2; exact congrArg Wtrans (Fin.ext hr_eq)
    have hfront := pi_drop_idem_run T (he_idem 0) (2 * (t ⟨0, by omega⟩ + 1) - 1) s (fun j hj => by
      rw [ωSequence.get_map, hseq_lt0 j (by omega)])
    have hsub_add : 2 * (t ⟨0, by omega⟩ + 1) - 1 + 1 = 2 * (t ⟨0, by omega⟩ + 1) := by omega
    rw [hfront, hsub_add, ← T.act_pi]
    have h0 : (s.drop (2 * (t ⟨0, by omega⟩ + 1))) 0 = η.toPlus (Wtrans ⟨0, by omega⟩) := by
      rw [ωSequence.get_drop, Nat.add_zero, ωSequence.get_map, hseq_at_trans ⟨0, by omega⟩]
    have hdrop1 : (s.drop (2 * (t ⟨0, by omega⟩ + 1))).drop 1 =
        s.drop (2 * (t ⟨k - 1 - (k - 1), by omega⟩ + 1) + 1) := by
      apply ωSequence.ext; intro n
      rw [ωSequence.get_drop, ωSequence.get_drop, ωSequence.get_drop]
      congr 1; simp; omega
    rw [h0, hdrop1, htail (k - 1) le_rfl]
  -- Step 9: Deduce homogeneity and cardinality `ℵ₀` of `P.map '' H.toSet`
  have hy_map_inj : Function.Injective (fun t => P.map (y t)) := fun t₁ t₂ hEq =>
    hy_inj (hL'_inj (hy_mem_L' t₁) (hy_mem_L' t₂) hEq)
  have hH_card : #(P.map '' H.toSet) = ℵ₀ := by
    have hEq : P.map '' H.toSet = Set.range (fun t => P.map (y t)) := by
      rw [hH_eq_range]; ext v; simp
    rw [hEq, Cardinal.mk_range_eq _ hy_map_inj, Cardinal.mk_denumerable]
  let s₀ : Finset V := Finset.univ.image fun j : Fin k => P.map (y j.1)
  have hs₀_card : s₀.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (hy_map_inj h)), Finset.card_fin]
  obtain ⟨col, hcol_s₀⟩ := G.covers s₀ hs₀_card
  have hval₀_mem : val₀ col ∈ Afam col := by
    have hconv_mem : convolve (y ∘ fun j : Fin k => j.1) ∈
        convolve '' { xs : Fin k → ωSequence Γ | (∀ j, xs j ∈ P.dom) ∧
          ∃ s ∈ G.edges col, (↑s : Set V) = Set.range (fun j => P.map (xs j)) } :=
      ⟨y ∘ fun j : Fin k => j.1,
        ⟨fun j => hL'_sub (hy_mem_L' j.1), s₀, hcol_s₀, by ext v; simp [s₀]⟩, rfl⟩
    have hsm : StrictMono (fun j : Fin k => j.1) := fun _ _ h => h
    rw [← hconst_val (fun j : Fin k => j.1) hsm, hη_toOmega]
    exact (hAfam col _).mpr hconv_mem
  refine ⟨H, hH_sub, hH_reg, Partition.isHomogeneous_iff.mpr ⟨col, ?_⟩, hH_card⟩
  rw [Partition.isHomogeneousFor_iff]
  intro s hs_card hs_sub
  have hex_pre : ∀ v : s, ∃ n : ℕ, P.map (y n) = v.1 := fun v => by
    have hv := hs_sub v.2
    rw [hH_eq_range] at hv
    obtain ⟨_, ⟨n, rfl⟩, hmap⟩ := hv
    exact ⟨n, hmap⟩
  let preSet : Finset ℕ := s.attach.image fun v => (hex_pre v).choose
  have hpre_inj : Function.Injective (fun v : s => (hex_pre v).choose) := fun v₁ v₂ h => by
    have h1 := (hex_pre v₁).choose_spec
    have h2 := (hex_pre v₂).choose_spec
    change (hex_pre v₁).choose = (hex_pre v₂).choose at h
    rw [h] at h1
    exact Subtype.ext (h1.symm.trans h2)
  have hpre_card : preSet.card = k := by
    rw [Finset.card_image_of_injective _ hpre_inj, Finset.card_attach, hs_card]
  let iso : Fin k ≃o preSet := preSet.orderIsoOfFin hpre_card
  let t : Fin k → ℕ := fun j => (iso j).1
  have ht_mono : StrictMono t := fun a b hab => iso.strictMono hab
  have hs_eq_rng : (↑s : Set V) = Set.range (fun j => P.map (y (t j))) := by
    ext v
    constructor
    · intro hv
      let n := (hex_pre ⟨v, hv⟩).choose
      have hn : n ∈ preSet := Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv⟩)
      refine ⟨iso.symm ⟨n, hn⟩, ?_⟩
      change P.map (y (iso (iso.symm ⟨n, hn⟩)).1) = v
      simp only [OrderIso.apply_symm_apply]
      exact (hex_pre ⟨v, hv⟩).choose_spec
    · rintro ⟨j, rfl⟩
      obtain ⟨w, _, hEq⟩ := Finset.mem_image.mp (iso j).2
      have hspec := (hex_pre w).choose_spec
      rw [hEq] at hspec
      change P.map (y (t j)) ∈ (s : Set V)
      rw [show t j = (iso j).1 from rfl, hspec]
      exact w.2
  have hconv_in := (hAfam col (convolve (y ∘ t))).mp
    (by rw [← hη_toOmega, hconst_val t ht_mono]; exact hval₀_mem)
  obtain ⟨xs, ⟨_, s', hs'_mem, hs'_rng⟩, hxs_eq⟩ := hconv_in
  have hxs : xs = y ∘ t := by
    have := congrArg unconvolve hxs_eq
    simpa [unconvolve_convolve] using this
  subst hxs
  have hss' : s' = s := Finset.coe_injective (hs'_rng.trans hs_eq_rng.symm)
  rwa [← hss']

end Papers.arxiv_0912_2625
