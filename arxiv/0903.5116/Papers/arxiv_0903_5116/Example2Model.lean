module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Jun, Wu Junde, "Remarks on the
   sequential effect algebras", arXiv:0903.5116 (v1), https://arxiv.org/abs/0903.5116v1, DOI:
   https://doi.org/10.1016/S0034-4877(09)90015-5. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.EffectAlgebra.Defs
public import PaperLib.Algebra.EffectAlgebra.Sequential
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_0903_5116.Example2Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Positive-Cone Group Model and Sequential Effect Algebra Structure for Example 2 (`E₀`)

This module embeds `Papers.arxiv_0903_5116.Example2SEA` into the symmetric two-cone effect
algebra model built from the positive cone of `ℤ × ZMod n₀`, verifying axioms `(EA1)`–`(EA4)` and
`(SEA1)`–`(SEA5)` and equipping `Example2SEA n₀ hn₀` with canonical `EffectAlgebra` and
`SequentialEffectAlgebra` instances.

## Main declarations

- `Papers.arxiv_0903_5116.Example2SEA.instEffectAlgebra`: Foulis–Bennett effect algebra instance
  on `Example2SEA n₀ hn₀` via `EffectAlgebra.ofCore`.
- `Papers.arxiv_0903_5116.Example2SEA.instSequentialEffectAlgebra`: commutative sequential effect
  algebra instance on `Example2SEA n₀ hn₀` via `SequentialEffectAlgebra.ofCommAssoc`.
- `Papers.arxiv_0903_5116.Example2SEA.zero_eq`, `Papers.arxiv_0903_5116.Example2SEA.one_eq`,
  `Papers.arxiv_0903_5116.Example2SEA.oadd_eq`,
  `Papers.arxiv_0903_5116.Example2SEA.ocompl_eq`,
  `Papers.arxiv_0903_5116.Example2SEA.sprod_eq`, `Papers.arxiv_0903_5116.Example2SEA.ocompl_a`,
  `Papers.arxiv_0903_5116.Example2SEA.ocompl_b`,
  `Papers.arxiv_0903_5116.Example2SEA.sprod_comm`,
  `Papers.arxiv_0903_5116.Example2SEA.seqIndep_all`: equational normalization and commutativity
  API for `Example2SEA n₀ hn₀`.

## Source correspondence

Corresponds to the verification of `(EA1)`–`(EA4)` and `(SEA1)`–`(SEA5)` for $E_0$ in Section 3,
Example 2 (`main.tex:391–495`).
-/

public section

namespace Papers.arxiv_0903_5116

open QuantumLogic

namespace Example2SEA

section Model

private def IsPosCone (n₀ : ℕ) (p : ℤ × ZMod n₀) : Prop :=
  (p.2.val : ℤ) ≤ p.1 ∧ 0 < p.1

private instance (n₀ : ℕ) : DecidablePred (IsPosCone n₀) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private abbrev PosCone (n₀ : ℕ) : Type :=
  {p : ℤ × ZMod n₀ // IsPosCone n₀ p}

private abbrev ModelSEA (n₀ : ℕ) : Type :=
  Option (Option (PosCone n₀ ⊕ PosCone n₀))

private theorem isPosCone_add {n₀ : ℕ} [NeZero n₀] {p q : ℤ × ZMod n₀}
    (hp : IsPosCone n₀ p) (hq : IsPosCone n₀ q) : IsPosCone n₀ (p + q) := by
  refine ⟨?_, ?_⟩
  · have hmod : (p.2 + q.2).val ≤ p.2.val + q.2.val := by
      rw [ZMod.val_add]
      exact Nat.mod_le _ _
    have hmodZ : ((p.2 + q.2).val : ℤ) ≤ (p.2.val : ℤ) + (q.2.val : ℤ) := by
      exact_mod_cast hmod
    have hp1 := hp.1
    have hq1 := hq.1
    change ((p.2 + q.2).val : ℤ) ≤ p.1 + q.1
    omega
  · have hp2 := hp.2
    have hq2 := hq.2
    change 0 < p.1 + q.1
    omega

private theorem not_isPosCone_zero (n₀ : ℕ) : ¬ IsPosCone n₀ 0 := by
  rintro ⟨_, h⟩
  change (0 : ℤ) < 0 at h
  omega

private def embedPair (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
    (n m : ℕ) (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) : PosCone n₀ :=
  ⟨((n : ℤ) + (m : ℤ), (m : ZMod n₀)), by
    refine ⟨?_, ?_⟩
    · rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at hnm
      omega⟩

private def toModel {n₀ : ℕ} {hn₀ : 2 ≤ n₀} :
    Example2SEA n₀ hn₀ → ModelSEA n₀
  | .zero => none
  | .one => some none
  | .a n m hm hnm => some (some (Sum.inl (embedPair n₀ hn₀ n m hm hnm)))
  | .b n m hm hnm => some (some (Sum.inr (embedPair n₀ hn₀ n m hm hnm)))

private def fromModel {n₀ : ℕ} [NeZero n₀] (hn₀ : 2 ≤ n₀) :
    ModelSEA n₀ → Example2SEA n₀ hn₀
  | none => .zero
  | some none => .one
  | some (some (Sum.inl p)) =>
    let m := p.1.2.val
    let n := (p.1.1 - (m : ℤ)).toNat
    .a n m (by have := ZMod.val_lt p.1.2; omega)
      (by have hp1 := p.2.1; have hp2 := p.2.2
          rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)
  | some (some (Sum.inr p)) =>
    let m := p.1.2.val
    let n := (p.1.1 - (m : ℤ)).toNat
    .b n m (by have := ZMod.val_lt p.1.2; omega)
      (by have hp1 := p.2.1; have hp2 := p.2.2
          rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)

private theorem fromModel_toModel {n₀ : ℕ} [NeZero n₀] (hn₀ : 2 ≤ n₀)
    (x : Example2SEA n₀ hn₀) : fromModel hn₀ (toModel x) = x := by
  cases x with
  | zero => rfl
  | one => rfl
  | a n m hm hnm =>
    have hmval : (m : ZMod n₀).val = m := ZMod.val_natCast_of_lt (by omega)
    change Example2SEA.a ((n : ℤ) + (m : ℤ) - ((m : ZMod n₀).val : ℤ)).toNat
      (m : ZMod n₀).val _ _ = Example2SEA.a n m hm hnm
    congr 1
    omega
  | b n m hm hnm =>
    have hmval : (m : ZMod n₀).val = m := ZMod.val_natCast_of_lt (by omega)
    change Example2SEA.b ((n : ℤ) + (m : ℤ) - ((m : ZMod n₀).val : ℤ)).toNat
      (m : ZMod n₀).val _ _ = Example2SEA.b n m hm hnm
    congr 1
    omega

private theorem toModel_fromModel {n₀ : ℕ} [NeZero n₀] (hn₀ : 2 ≤ n₀)
    (y : ModelSEA n₀) : toModel (fromModel hn₀ y) = y := by
  rcases y with _ | _ | ⟨p | p⟩
  · rfl
  · rfl
  · apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inl x)) : ModelSEA n₀))
    ext
    · have hp1 := p.2.1
      change (((p.1.1 - (p.1.2.val : ℤ)).toNat : ℤ) + (p.1.2.val : ℤ)) = p.1.1
      omega
    · change (p.1.2.val : ZMod n₀) = p.1.2
      exact ZMod.natCast_zmod_val p.1.2
  · apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
    ext
    · have hp1 := p.2.1
      change (((p.1.1 - (p.1.2.val : ℤ)).toNat : ℤ) + (p.1.2.val : ℤ)) = p.1.1
      omega
    · change (p.1.2.val : ZMod n₀) = p.1.2
      exact ZMod.natCast_zmod_val p.1.2

private theorem toModel_injective {n₀ : ℕ} [NeZero n₀] {hn₀ : 2 ≤ n₀} :
    Function.Injective (toModel : Example2SEA n₀ hn₀ → ModelSEA n₀) := by
  intro x y h
  have h' := congrArg (fromModel hn₀) h
  rwa [fromModel_toModel, fromModel_toModel] at h'

private theorem toModel_surjective {n₀ : ℕ} [NeZero n₀] {hn₀ : 2 ≤ n₀} :
    Function.Surjective (toModel : Example2SEA n₀ hn₀ → ModelSEA n₀) :=
  fun y ↦ ⟨fromModel hn₀ y, toModel_fromModel hn₀ y⟩

private def mOAddAB {n₀ : ℕ} (p q : PosCone n₀) : Option (ModelSEA n₀) :=
  if _ : p.1 = q.1 then
    some (some none)
  else if h2 : IsPosCone n₀ (q.1 - p.1) then
    some (some (some (Sum.inr (⟨q.1 - p.1, h2⟩ : PosCone n₀))))
  else
    none

private theorem mOAddAB_eq_some {n₀ : ℕ} (p q : PosCone n₀) (y : ModelSEA n₀) :
    mOAddAB p q = some y ↔
      (p.1 = q.1 ∧ y = some none) ∨
      (∃ h : IsPosCone n₀ (q.1 - p.1),
        y = some (some (Sum.inr (⟨q.1 - p.1, h⟩ : PosCone n₀)))) := by
  dsimp only [mOAddAB]
  by_cases h1 : p.1 = q.1
  · rw [dite_eq_left h1, Option.some.injEq]
    refine ⟨fun hy ↦ Or.inl ⟨h1, hy.symm⟩, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨hpos, _⟩)
    · rfl
    · have h0 : q.1 - p.1 = 0 := sub_eq_zero.mpr h1.symm
      rw [h0] at hpos
      exact absurd hpos (not_isPosCone_zero n₀)
  · rw [dite_eq_right h1]
    by_cases h2 : IsPosCone n₀ (q.1 - p.1)
    · rw [dite_eq_left h2, Option.some.injEq]
      refine ⟨fun hy ↦ Or.inr ⟨h2, hy.symm⟩, ?_⟩
      rintro (⟨hpq, _⟩ | ⟨_, hy⟩)
      · exact absurd hpq h1
      · exact hy.symm
    · rw [dite_eq_right h2]
      refine ⟨fun hy ↦ (by cases hy), ?_⟩
      rintro (⟨hpq, _⟩ | ⟨hpos, _⟩)
      · exact absurd hpq h1
      · exact absurd hpos h2

private def mOAdd {n₀ : ℕ} [NeZero n₀] :
    ModelSEA n₀ → ModelSEA n₀ → Option (ModelSEA n₀)
  | none, y => some y
  | x, none => some x
  | some none, _ => none
  | _, some none => none
  | some (some (Sum.inl p)), some (some (Sum.inl q)) =>
    some (some (some (Sum.inl ⟨p.1 + q.1, isPosCone_add p.2 q.2⟩)))
  | some (some (Sum.inl p)), some (some (Sum.inr q)) => mOAddAB p q
  | some (some (Sum.inr q)), some (some (Sum.inl p)) => mOAddAB p q
  | some (some (Sum.inr _)), some (some (Sum.inr _)) => none

private def mSProd {n₀ : ℕ} [NeZero n₀] :
    ModelSEA n₀ → ModelSEA n₀ → ModelSEA n₀
  | none, _ => none
  | _, none => none
  | some none, y => y
  | x, some none => x
  | some (some (Sum.inl _)), some (some (Sum.inl _)) => none
  | some (some (Sum.inl p)), some (some (Sum.inr _)) => some (some (Sum.inl p))
  | some (some (Sum.inr _)), some (some (Sum.inl q)) => some (some (Sum.inl q))
  | some (some (Sum.inr p)), some (some (Sum.inr q)) =>
    some (some (Sum.inr ⟨p.1 + q.1, isPosCone_add p.2 q.2⟩))

private theorem embedPair_add_of_lt {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) (_ : m + s < n₀)
    (hm' : m + s ≤ n₀ - 1) (hnm' : (n + r) ^ 2 + (m + s) ^ 2 ≠ 0) :
    (embedPair n₀ hn₀ n m hm hnm).1 + (embedPair n₀ hn₀ r s hs hrs).1 =
      (embedPair n₀ hn₀ (n + r) (m + s) hm' hnm').1 := by
  ext
  · change ((n : ℤ) + (m : ℤ)) + ((r : ℤ) + (s : ℤ)) =
      ((n + r : ℕ) : ℤ) + ((m + s : ℕ) : ℤ)
    push_cast
    ring
  · change (m : ZMod n₀) + (s : ZMod n₀) = ((m + s : ℕ) : ZMod n₀)
    push_cast
    rfl

private theorem embedPair_add_of_le {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) (_ : n₀ ≤ m + s)
    (hm' : m + s - n₀ ≤ n₀ - 1) (hnm' : (n + r + n₀) ^ 2 + (m + s - n₀) ^ 2 ≠ 0) :
    (embedPair n₀ hn₀ n m hm hnm).1 + (embedPair n₀ hn₀ r s hs hrs).1 =
      (embedPair n₀ hn₀ (n + r + n₀) (m + s - n₀) hm' hnm').1 := by
  ext
  · change ((n : ℤ) + (m : ℤ)) + ((r : ℤ) + (s : ℤ)) =
      ((n + r + n₀ : ℕ) : ℤ) + ((m + s - n₀ : ℕ) : ℤ)
    omega
  · have hms : ((m + s : ℕ) : ZMod n₀) = ((m + s - n₀ : ℕ) : ZMod n₀) := by
      have h1 : m + s = (m + s - n₀) + n₀ := by omega
      nth_rw 1 [h1]
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    change (m : ZMod n₀) + (s : ZMod n₀) = ((m + s - n₀ : ℕ) : ZMod n₀)
    rw [← Nat.cast_add, hms]

private theorem toModel_oaddAB {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) :
    (oadd (.a n m hm hnm : Example2SEA n₀ hn₀) (.b r s hs hrs)).map toModel =
      mOAddAB (embedPair n₀ hn₀ n m hm hnm) (embedPair n₀ hn₀ r s hs hrs) := by
  set p := embedPair n₀ hn₀ n m hm hnm
  set q := embedPair n₀ hn₀ r s hs hrs
  by_cases h1 : n = r ∧ m = s
  · obtain ⟨rfl, rfl⟩ := h1
    rw [oadd_a_b_self_cons, Option.map_some]
    change some (some none) = mOAddAB p p
    exact ((mOAddAB_eq_some p p _).mpr (Or.inl ⟨rfl, rfl⟩)).symm
  · have hpq : p.1 ≠ q.1 := by
      intro heq
      have hval : m = s := by
        have hv : (m : ZMod n₀).val = (s : ZMod n₀).val :=
          congrArg ZMod.val (congrArg Prod.snd heq)
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      have hfst : (n : ℤ) + (m : ℤ) = (r : ℤ) + (s : ℤ) := congrArg Prod.fst heq
      exact h1 ⟨by omega, hval⟩
    by_cases hms : m ≤ s
    · have hsnd : (q.1 - p.1).2 = ((s - m : ℕ) : ZMod n₀) := by
        change (s : ZMod n₀) - (m : ZMod n₀) = ((s - m : ℕ) : ZMod n₀)
        have hs_eq : s = (s - m) + m := by omega
        nth_rw 1 [hs_eq]
        rw [Nat.cast_add, add_sub_cancel_right]
      have hval : (q.1 - p.1).2.val = s - m := by
        rw [hsnd, ZMod.val_natCast_of_lt (by omega)]
      by_cases hnr : n ≤ r
      · have hneq : (r - n) ^ 2 + (s - m) ^ 2 ≠ 0 := by
          rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega
        rw [oadd_a_b_of_le hm hnm hs hrs hnr hms hneq, Option.map_some]
        refine ((mOAddAB_eq_some p q _).mpr (Or.inr ⟨⟨
          by change ((q.1 - p.1).2.val : ℤ) ≤ ((r : ℤ) + (s : ℤ)) - ((n : ℤ) + (m : ℤ))
             rw [hval]; omega,
          by change 0 < ((r : ℤ) + (s : ℤ)) - ((n : ℤ) + (m : ℤ)); omega⟩, ?_⟩)).symm
        apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
        ext
        · change ((r - n : ℕ) : ℤ) + ((s - m : ℕ) : ℤ) =
            ((r : ℤ) + (s : ℤ)) - ((n : ℤ) + (m : ℤ))
          omega
        · exact hsnd.symm
      · rw [oadd_a_b_none hm hnm hs hrs h1 (by omega) (by omega), Option.map_none]
        dsimp only [mOAddAB]
        rw [dite_eq_right hpq, dite_eq_right (by
          rintro ⟨hle, _⟩
          change ((q.1 - p.1).2.val : ℤ) ≤ ((r : ℤ) + (s : ℤ)) - ((n : ℤ) + (m : ℤ)) at hle
          rw [hval] at hle; omega)]
    · have hsm : s < m := lt_of_not_ge hms
      have hsnd : (q.1 - p.1).2 = ((s + n₀ - m : ℕ) : ZMod n₀) := by
        change (s : ZMod n₀) - (m : ZMod n₀) = ((s + n₀ - m : ℕ) : ZMod n₀)
        have hsm_eq : s + n₀ = (s + n₀ - m) + m := by omega
        rw [← add_zero (s : ZMod n₀), ← ZMod.natCast_self n₀, ← Nat.cast_add]
        nth_rw 1 [hsm_eq]
        rw [Nat.cast_add, add_sub_cancel_right]
      have hval : (q.1 - p.1).2.val = s + n₀ - m := by
        rw [hsnd, ZMod.val_natCast_of_lt (by omega)]
      by_cases hnr : n + n₀ ≤ r
      · rw [oadd_a_b_of_gt hm hnm hs hrs hnr hsm, Option.map_some]
        refine ((mOAddAB_eq_some p q _).mpr (Or.inr ⟨⟨
          by change ((q.1 - p.1).2.val : ℤ) ≤ ((r : ℤ) + (s : ℤ)) - ((n : ℤ) + (m : ℤ))
             rw [hval]; omega,
          by change 0 < ((r : ℤ) + (s : ℤ)) - ((n : ℤ) + (m : ℤ)); omega⟩, ?_⟩)).symm
        apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
        ext
        · change ((r - n - n₀ : ℕ) : ℤ) + ((s + n₀ - m : ℕ) : ℤ) =
            ((r : ℤ) + (s : ℤ)) - ((n : ℤ) + (m : ℤ))
          omega
        · exact hsnd.symm
      · rw [oadd_a_b_none hm hnm hs hrs h1 (by omega) (by omega), Option.map_none]
        dsimp only [mOAddAB]
        rw [dite_eq_right hpq, dite_eq_right (by
          rintro ⟨hle, _⟩
          change ((q.1 - p.1).2.val : ℤ) ≤ ((r : ℤ) + (s : ℤ)) - ((n : ℤ) + (m : ℤ)) at hle
          rw [hval] at hle; omega)]

private theorem toModel_oadd {n₀ : ℕ} [NeZero n₀] (hn₀ : 2 ≤ n₀)
    (x y : Example2SEA n₀ hn₀) :
    (oadd x y).map toModel = mOAdd (toModel x) (toModel y) := by
  cases x with
  | zero => rw [oadd_zero_left_cons, Option.map_some]; rfl
  | one =>
    cases y with
    | zero => rw [oadd_zero_right_cons, Option.map_some]; rfl
    | one => rw [oadd_one_one_cons]; rfl
    | a _ _ _ _ => rw [oadd_one_a_cons]; rfl
    | b _ _ _ _ => rw [oadd_one_b_cons]; rfl
  | a n m hm hnm =>
    cases y with
    | zero => rw [oadd_zero_right_cons, Option.map_some]; rfl
    | one => rw [oadd_a_one_cons]; rfl
    | a r s hs hrs =>
      by_cases h : m + s < n₀
      · rw [oadd_a_a_of_lt hm hnm hs hrs h, Option.map_some]
        dsimp only [toModel, mOAdd]
        apply congrArg (fun x : PosCone n₀ ↦
          (some (some (some (Sum.inl x))) : Option (ModelSEA n₀)))
        exact Subtype.ext (embedPair_add_of_lt hn₀ hm hnm hs hrs h _ _).symm
      · have hge : n₀ ≤ m + s := le_of_not_gt h
        rw [oadd_a_a_of_le hm hnm hs hrs hge, Option.map_some]
        dsimp only [toModel, mOAdd]
        apply congrArg (fun x : PosCone n₀ ↦
          (some (some (some (Sum.inl x))) : Option (ModelSEA n₀)))
        exact Subtype.ext (embedPair_add_of_le hn₀ hm hnm hs hrs hge _ _).symm
    | b r s hs hrs => exact toModel_oaddAB hn₀ hm hnm hs hrs
  | b r s hs hrs =>
    cases y with
    | zero => rw [oadd_zero_right_cons, Option.map_some]; rfl
    | one => rw [oadd_b_one_cons]; rfl
    | a n m hm hnm => rw [oadd_b_a_eq]; exact toModel_oaddAB hn₀ hm hnm hs hrs
    | b _ _ _ _ => rw [oadd_b_b]; rfl

private theorem toModel_sprod {n₀ : ℕ} [NeZero n₀] (hn₀ : 2 ≤ n₀)
    (x y : Example2SEA n₀ hn₀) :
    toModel (sprod x y) = mSProd (toModel x) (toModel y) := by
  cases x with
  | zero => rw [sprod_zero_left_cons]; rfl
  | one =>
    rw [sprod_one_left_cons]
    cases y <;> rfl
  | a n m hm hnm =>
    cases y with
    | zero => rw [sprod_zero_right_cons]; rfl
    | one => rw [sprod_one_right_cons]; rfl
    | a _ _ _ _ => rw [sprod_a_a_cons]; rfl
    | b _ _ _ _ => rw [sprod_a_b]; rfl
  | b n m hm hnm =>
    cases y with
    | zero => rw [sprod_zero_right_cons]; rfl
    | one => rw [sprod_one_right_cons]; rfl
    | a _ _ _ _ => rw [sprod_b_a]; rfl
    | b r s hs hrs =>
      by_cases h : m + s < n₀
      · rw [sprod_b_b_of_lt hm hnm hs hrs h]
        dsimp only [toModel, mSProd]
        apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
        exact Subtype.ext (embedPair_add_of_lt hn₀ hm hnm hs hrs h _ _).symm
      · have hge : n₀ ≤ m + s := le_of_not_gt h
        rw [sprod_b_b_of_le hm hnm hs hrs hge]
        dsimp only [toModel, mSProd]
        apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
        exact Subtype.ext (embedPair_add_of_le hn₀ hm hnm hs hrs hge _ _).symm

private theorem mOAdd_none_right {n₀ : ℕ} [NeZero n₀] (x : ModelSEA n₀) :
    mOAdd x none = some x := by
  rcases x with _ | _ | ⟨p | p⟩ <;> rfl

private theorem mOAdd_comm {n₀ : ℕ} [NeZero n₀] (x y : ModelSEA n₀) :
    mOAdd x y = mOAdd y x := by
  rcases x with _ | _ | ⟨p | p⟩ <;> rcases y with _ | _ | ⟨q | q⟩
  all_goals first | rfl |
    (dsimp only [mOAdd]
     apply congrArg (fun v : PosCone n₀ ↦
       (some (some (some (Sum.inl v))) : Option (ModelSEA n₀)))
     exact Subtype.ext (add_comm p.1 q.1))

private theorem mOAdd_eq_some_none {n₀ : ℕ} [NeZero n₀] {y z : ModelSEA n₀}
    (h : mOAdd y z = some none) : y = none ∧ z = none := by
  rcases y with _ | _ | ⟨q | q⟩ <;> rcases z with _ | _ | ⟨r | r⟩
  all_goals first | exact ⟨rfl, rfl⟩ | (dsimp only [mOAdd] at h; cases h) |
    (change mOAddAB _ _ = some none at h
     rcases (mOAddAB_eq_some _ _ _).mp h with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)

private theorem mOAdd_assoc_inl_inl_inr {n₀ : ℕ} [NeZero n₀] (p q r : PosCone n₀)
    (w : ModelSEA n₀)
    (h : (mOAddAB q r).bind (mOAdd (some (some (Sum.inl p)))) = some w) :
    mOAddAB ⟨p.1 + q.1, isPosCone_add p.2 q.2⟩ r = some w := by
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, hyw⟩ := h
  rw [mOAddAB_eq_some] at hy
  rcases hy with ⟨_, rfl⟩ | ⟨hqr, rfl⟩
  · dsimp only [mOAdd] at hyw; cases hyw
  · change mOAddAB p ⟨r.1 - q.1, hqr⟩ = some w at hyw
    rw [mOAddAB_eq_some] at hyw ⊢
    rcases hyw with ⟨hp, rfl⟩ | ⟨hpqr, rfl⟩
    · exact Or.inl ⟨add_eq_of_eq_sub hp, rfl⟩
    · have hsub : (r.1 - q.1) - p.1 = r.1 - (p.1 + q.1) := by abel
      have hpos : IsPosCone n₀ (r.1 - (p.1 + q.1)) := by rw [← hsub]; exact hpqr
      refine Or.inr ⟨hpos, ?_⟩
      apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
      exact Subtype.ext hsub

private theorem mOAdd_assoc_inl_inr_inl {n₀ : ℕ} [NeZero n₀] (p q r : PosCone n₀)
    (w : ModelSEA n₀)
    (h : (mOAddAB r q).bind (mOAdd (some (some (Sum.inl p)))) = some w) :
    (mOAddAB p q).bind (fun xy ↦ mOAdd xy (some (some (Sum.inl r)))) = some w := by
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, hyw⟩ := h
  rw [mOAddAB_eq_some] at hy
  rcases hy with ⟨_, rfl⟩ | ⟨hqr, rfl⟩
  · dsimp only [mOAdd] at hyw; cases hyw
  · change mOAddAB p ⟨q.1 - r.1, hqr⟩ = some w at hyw
    rw [mOAddAB_eq_some] at hyw
    rw [Option.bind_eq_some_iff]
    rcases hyw with ⟨hp, rfl⟩ | ⟨hpqr, rfl⟩
    · have hqp : q.1 - p.1 = r.1 := by rw [hp, sub_sub_self]
      have hpos : IsPosCone n₀ (q.1 - p.1) := by rw [hqp]; exact r.2
      refine ⟨some (some (Sum.inr (⟨q.1 - p.1, hpos⟩ : PosCone n₀))),
        (mOAddAB_eq_some p q _).mpr (Or.inr ⟨hpos, rfl⟩), ?_⟩
      change mOAddAB r ⟨q.1 - p.1, hpos⟩ = some (some none)
      exact (mOAddAB_eq_some r ⟨q.1 - p.1, hpos⟩ _).mpr (Or.inl ⟨hqp.symm, rfl⟩)
    · have hqp : q.1 - p.1 = ((q.1 - r.1) - p.1) + r.1 := by abel
      have hpos : IsPosCone n₀ (q.1 - p.1) := by rw [hqp]; exact isPosCone_add hpqr r.2
      have hsub : (q.1 - r.1) - p.1 = (q.1 - p.1) - r.1 := sub_right_comm q.1 r.1 p.1
      have hpos' : IsPosCone n₀ ((q.1 - p.1) - r.1) := by rw [← hsub]; exact hpqr
      refine ⟨some (some (Sum.inr (⟨q.1 - p.1, hpos⟩ : PosCone n₀))),
        (mOAddAB_eq_some p q _).mpr (Or.inr ⟨hpos, rfl⟩), ?_⟩
      change mOAddAB r ⟨q.1 - p.1, hpos⟩ =
        some (some (some (Sum.inr (⟨(q.1 - r.1) - p.1, hpqr⟩ : PosCone n₀))))
      refine (mOAddAB_eq_some r ⟨q.1 - p.1, hpos⟩ _).mpr (Or.inr ⟨hpos', ?_⟩)
      apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
      exact Subtype.ext hsub

private theorem mOAdd_assoc_inr_inl_inl {n₀ : ℕ} [NeZero n₀] (p q r : PosCone n₀)
    (w : ModelSEA n₀)
    (h : mOAddAB ⟨q.1 + r.1, isPosCone_add q.2 r.2⟩ p = some w) :
    (mOAddAB q p).bind (fun xy ↦ mOAdd xy (some (some (Sum.inl r)))) = some w := by
  rw [mOAddAB_eq_some] at h
  rw [Option.bind_eq_some_iff]
  rcases h with ⟨hqrp, rfl⟩ | ⟨hqrp, rfl⟩
  · have hpq : p.1 - q.1 = r.1 := (eq_sub_of_add_eq' hqrp).symm
    have hpos : IsPosCone n₀ (p.1 - q.1) := by rw [hpq]; exact r.2
    refine ⟨some (some (Sum.inr (⟨p.1 - q.1, hpos⟩ : PosCone n₀))),
      (mOAddAB_eq_some q p _).mpr (Or.inr ⟨hpos, rfl⟩), ?_⟩
    change mOAddAB r ⟨p.1 - q.1, hpos⟩ = some (some none)
    exact (mOAddAB_eq_some r ⟨p.1 - q.1, hpos⟩ _).mpr (Or.inl ⟨hpq.symm, rfl⟩)
  · have hpq : p.1 - q.1 = (p.1 - (q.1 + r.1)) + r.1 := by abel
    have hpos : IsPosCone n₀ (p.1 - q.1) := by rw [hpq]; exact isPosCone_add hqrp r.2
    have hsub : p.1 - (q.1 + r.1) = (p.1 - q.1) - r.1 := sub_add_eq_sub_sub p.1 q.1 r.1
    have hpos' : IsPosCone n₀ ((p.1 - q.1) - r.1) := by rw [← hsub]; exact hqrp
    refine ⟨some (some (Sum.inr (⟨p.1 - q.1, hpos⟩ : PosCone n₀))),
      (mOAddAB_eq_some q p _).mpr (Or.inr ⟨hpos, rfl⟩), ?_⟩
    change mOAddAB r ⟨p.1 - q.1, hpos⟩ =
      some (some (some (Sum.inr (⟨p.1 - (q.1 + r.1), hqrp⟩ : PosCone n₀))))
    refine (mOAddAB_eq_some r ⟨p.1 - q.1, hpos⟩ _).mpr (Or.inr ⟨hpos', ?_⟩)
    apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
    exact Subtype.ext hsub

private theorem mOAdd_assoc_of_some {n₀ : ℕ} [NeZero n₀] (x y z w : ModelSEA n₀)
    (h : (mOAdd y z).bind (mOAdd x) = some w) :
    (mOAdd x y).bind (fun xy ↦ mOAdd xy z) = some w := by
  rcases x with _ | _ | ⟨p | p⟩
  · cases hyz : mOAdd y z with
    | none => rw [hyz] at h; cases h
    | some yz =>
      rw [hyz, Option.bind_some] at h
      obtain rfl : yz = w := Option.some.inj h
      change (some y).bind (fun xy ↦ mOAdd xy z) = some yz
      rw [Option.bind_some, hyz]
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨u, hyz, huw⟩ := h
    rcases u with _ | _ | ⟨_ | _⟩
    · obtain ⟨rfl, rfl⟩ := mOAdd_eq_some_none hyz
      exact huw
    · dsimp only [mOAdd] at huw; cases huw
    · dsimp only [mOAdd] at huw; cases huw
    · dsimp only [mOAdd] at huw; cases huw
  · rcases y with _ | _ | ⟨q | q⟩
    · exact h
    · rcases z with _ | _ | ⟨r | r⟩ <;> (dsimp only [mOAdd] at h; cases h)
    · rcases z with _ | _ | ⟨r | r⟩
      · exact h
      · dsimp only [mOAdd] at h; cases h
      · dsimp only [mOAdd] at h ⊢
        rw [Option.bind_some] at h ⊢
        obtain rfl := Option.some.inj h
        apply congrArg (fun v : PosCone n₀ ↦
          (some (some (some (Sum.inl v))) : Option (ModelSEA n₀)))
        exact Subtype.ext (add_assoc p.1 q.1 r.1)
      · exact mOAdd_assoc_inl_inl_inr p q r w h
    · rcases z with _ | _ | ⟨r | r⟩
      · have h1 : mOAddAB p q = some w := h
        change (mOAddAB p q).bind (fun xy ↦ mOAdd xy none) = some w
        rw [h1, Option.bind_some, mOAdd_none_right]
      · dsimp only [mOAdd] at h; cases h
      · exact mOAdd_assoc_inl_inr_inl p q r w h
      · dsimp only [mOAdd] at h; cases h
  · rcases y with _ | _ | ⟨q | q⟩
    · exact h
    · rcases z with _ | _ | ⟨r | r⟩ <;> (dsimp only [mOAdd] at h; cases h)
    · rcases z with _ | _ | ⟨r | r⟩
      · have h1 : mOAddAB q p = some w := h
        change (mOAddAB q p).bind (fun xy ↦ mOAdd xy none) = some w
        rw [h1, Option.bind_some, mOAdd_none_right]
      · dsimp only [mOAdd] at h; cases h
      · exact mOAdd_assoc_inr_inl_inl p q r w h
      · rw [Option.bind_eq_some_iff] at h
        obtain ⟨u, hy, huw⟩ := h
        rcases (mOAddAB_eq_some q r u).mp hy with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
          (rw [hu] at huw; dsimp only [mOAdd] at huw; cases huw)
    · rcases z with _ | _ | ⟨r | r⟩
      · dsimp only [mOAdd] at h; cases h
      · dsimp only [mOAdd] at h; cases h
      · rw [Option.bind_eq_some_iff] at h
        obtain ⟨u, hy, huw⟩ := h
        rcases (mOAddAB_eq_some r q u).mp hy with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
          (rw [hu] at huw; dsimp only [mOAdd] at huw; cases huw)
      · dsimp only [mOAdd] at h; cases h

private theorem mOAdd_bind_assoc {n₀ : ℕ} [NeZero n₀] (x y z : ModelSEA n₀) :
    (mOAdd x y).bind (mOAdd · z) = (mOAdd y z).bind (mOAdd x) := by
  refine Option.ext fun w ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfn1 : (fun xy ↦ mOAdd xy z) = mOAdd z := funext fun xy ↦ mOAdd_comm xy z
    have h' : (mOAdd y x).bind (mOAdd z) = some w := by
      rw [mOAdd_comm y x, ← hfn1]
      exact h
    have h'' := mOAdd_assoc_of_some z y x w h'
    have hfn2 : (fun zy ↦ mOAdd zy x) = mOAdd x := funext fun zy ↦ mOAdd_comm zy x
    rw [mOAdd_comm z y, hfn2] at h''
    exact h''
  · exact mOAdd_assoc_of_some x y z w h

private theorem mOAdd_existsUnique_one {n₀ : ℕ} [NeZero n₀] (x : ModelSEA n₀) :
    ∃! y : ModelSEA n₀, mOAdd x y = some (some none) := by
  rcases x with _ | _ | ⟨p | p⟩
  · refine ⟨some none, rfl, fun y hy ↦ ?_⟩
    rcases y with _ | _ | ⟨q | q⟩ <;> (dsimp only [mOAdd] at hy; cases hy)
    rfl
  · refine ⟨none, rfl, fun y hy ↦ ?_⟩
    rcases y with _ | _ | ⟨q | q⟩ <;> (dsimp only [mOAdd] at hy; cases hy)
    rfl
  · refine ⟨some (some (Sum.inr p)),
      (mOAddAB_eq_some p p _).mpr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
    rcases y with _ | _ | ⟨q | q⟩
    · dsimp only [mOAdd] at hy; cases hy
    · dsimp only [mOAdd] at hy; cases hy
    · dsimp only [mOAdd] at hy; cases hy
    · change mOAddAB p q = some (some none) at hy
      rcases (mOAddAB_eq_some p q _).mp hy with ⟨hpq, _⟩ | ⟨_, heq⟩
      · apply congrArg (fun v : PosCone n₀ ↦ (some (some (Sum.inr v)) : ModelSEA n₀))
        exact Subtype.ext hpq.symm
      · cases heq
  · refine ⟨some (some (Sum.inl p)),
      (mOAddAB_eq_some p p _).mpr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
    rcases y with _ | _ | ⟨q | q⟩
    · dsimp only [mOAdd] at hy; cases hy
    · dsimp only [mOAdd] at hy; cases hy
    · change mOAddAB q p = some (some none) at hy
      rcases (mOAddAB_eq_some q p _).mp hy with ⟨hqp, _⟩ | ⟨_, heq⟩
      · apply congrArg (fun v : PosCone n₀ ↦ (some (some (Sum.inl v)) : ModelSEA n₀))
        exact Subtype.ext hqp
      · cases heq
    · dsimp only [mOAdd] at hy; cases hy

private theorem mSProd_comm {n₀ : ℕ} [NeZero n₀] (x y : ModelSEA n₀) :
    mSProd x y = mSProd y x := by
  rcases x with _ | _ | ⟨p | p⟩ <;> rcases y with _ | _ | ⟨q | q⟩
  all_goals first | rfl |
    (dsimp only [mSProd]
     apply congrArg (fun v : PosCone n₀ ↦ (some (some (Sum.inr v)) : ModelSEA n₀))
     exact Subtype.ext (add_comm p.1 q.1))

private theorem mSProd_one_left {n₀ : ℕ} [NeZero n₀] (x : ModelSEA n₀) :
    mSProd (some none) x = x := by
  rcases x with _ | _ | ⟨p | p⟩ <;> rfl

private theorem mSProd_assoc {n₀ : ℕ} [NeZero n₀] (x y z : ModelSEA n₀) :
    mSProd (mSProd x y) z = mSProd x (mSProd y z) := by
  rcases x with _ | _ | ⟨p | p⟩ <;> rcases y with _ | _ | ⟨q | q⟩ <;>
    rcases z with _ | _ | ⟨r | r⟩
  all_goals first | rfl |
    (dsimp only [mSProd]
     apply congrArg (fun v : PosCone n₀ ↦ (some (some (Sum.inr v)) : ModelSEA n₀))
     exact Subtype.ext (add_assoc p.1 q.1 r.1))

private theorem mSProd_add_inl {n₀ : ℕ} [NeZero n₀] (p : PosCone n₀)
    (y z s : ModelSEA n₀) (h : mOAdd y z = some s) :
    mOAdd (mSProd (some (some (Sum.inl p))) y) (mSProd (some (some (Sum.inl p))) z) =
      some (mSProd (some (some (Sum.inl p))) s) := by
  rcases y with _ | _ | ⟨q | q⟩ <;> rcases z with _ | _ | ⟨r | r⟩
  all_goals first | (obtain rfl := Option.some.inj h; rfl) | (dsimp only [mOAdd] at h; cases h) |
    (change mOAddAB _ _ = some s at h
     rcases (mOAddAB_eq_some _ _ s).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)

private theorem mSProd_add_inr_inl_inr {n₀ : ℕ} [NeZero n₀] (p q r : PosCone n₀)
    (s : ModelSEA n₀) (h : mOAddAB q r = some s) :
    mOAddAB q ⟨p.1 + r.1, isPosCone_add p.2 r.2⟩ =
      some (mSProd (some (some (Sum.inr p))) s) := by
  rcases (mOAddAB_eq_some q r s).mp h with ⟨hqr, rfl⟩ | ⟨hpos, rfl⟩
  · have hsub : (p.1 + r.1) - q.1 = p.1 := by rw [hqr]; abel
    have hpos' : IsPosCone n₀ ((p.1 + r.1) - q.1) := by rw [hsub]; exact p.2
    refine (mOAddAB_eq_some q ⟨p.1 + r.1, isPosCone_add p.2 r.2⟩ _).mpr (Or.inr ⟨hpos', ?_⟩)
    apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
    exact Subtype.ext hsub.symm
  · have hsub : (p.1 + r.1) - q.1 = p.1 + (r.1 - q.1) := by abel
    have hpos' : IsPosCone n₀ ((p.1 + r.1) - q.1) := by
      rw [hsub]; exact isPosCone_add p.2 hpos
    refine (mOAddAB_eq_some q ⟨p.1 + r.1, isPosCone_add p.2 r.2⟩ _).mpr (Or.inr ⟨hpos', ?_⟩)
    apply congrArg (fun x : PosCone n₀ ↦ (some (some (Sum.inr x)) : ModelSEA n₀))
    exact Subtype.ext hsub.symm

private theorem mSProd_add_inr {n₀ : ℕ} [NeZero n₀] (p : PosCone n₀)
    (y z s : ModelSEA n₀) (h : mOAdd y z = some s) :
    mOAdd (mSProd (some (some (Sum.inr p))) y) (mSProd (some (some (Sum.inr p))) z) =
      some (mSProd (some (some (Sum.inr p))) s) := by
  rcases y with _ | _ | ⟨q | q⟩ <;> rcases z with _ | _ | ⟨r | r⟩
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; rfl
  · dsimp only [mOAdd] at h; cases h
  · dsimp only [mOAdd] at h; cases h
  · dsimp only [mOAdd] at h; cases h
  · obtain rfl := Option.some.inj h; rfl
  · dsimp only [mOAdd] at h; cases h
  · obtain rfl := Option.some.inj h; rfl
  · dsimp only [mOAdd, mSProd]
    exact mSProd_add_inr_inl_inr p q r s h
  · obtain rfl := Option.some.inj h; rfl
  · dsimp only [mOAdd] at h; cases h
  · have hs : mOAdd (some (some (Sum.inr q))) (some (some (Sum.inl r))) = some s := h
    rw [mOAdd_comm] at hs
    dsimp only [mOAdd, mSProd]
    exact mSProd_add_inr_inl_inr p r q s hs
  · dsimp only [mOAdd] at h; cases h

private theorem mSProd_add {n₀ : ℕ} [NeZero n₀] (x y z s : ModelSEA n₀)
    (h : mOAdd y z = some s) :
    mOAdd (mSProd x y) (mSProd x z) = some (mSProd x s) := by
  rcases x with _ | _ | ⟨p | p⟩
  · rfl
  · simp only [mSProd_one_left]; exact h
  · exact mSProd_add_inl p y z s h
  · exact mSProd_add_inr p y z s h

private theorem toModel_bind_oadd {n₀ : ℕ} [NeZero n₀] (hn₀ : 2 ≤ n₀)
    (x : Example2SEA n₀ hn₀) (o : Option (Example2SEA n₀ hn₀)) :
    (o.bind (oadd x)).map toModel = (o.map toModel).bind (mOAdd (toModel x)) := by
  cases o with
  | none => rfl
  | some y => exact toModel_oadd hn₀ x y

private theorem toModel_oadd_bind {n₀ : ℕ} [NeZero n₀] (hn₀ : 2 ≤ n₀)
    (o : Option (Example2SEA n₀ hn₀)) (z : Example2SEA n₀ hn₀) :
    (o.bind (fun xy ↦ oadd xy z)).map toModel =
      (o.map toModel).bind (fun xy ↦ mOAdd xy (toModel z)) := by
  cases o with
  | none => rfl
  | some xy => exact toModel_oadd hn₀ xy z

private theorem oadd_comm_proof {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    (a b : Example2SEA n₀ hn₀) : oadd a b = oadd b a := by
  have hnz : NeZero n₀ := ⟨by omega⟩
  exact Option.map_injective toModel_injective (by
    rw [toModel_oadd, toModel_oadd, mOAdd_comm])

private theorem oadd_bind_assoc_proof {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    (a b c : Example2SEA n₀ hn₀) :
    (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a) := by
  have hnz : NeZero n₀ := ⟨by omega⟩
  apply Option.map_injective toModel_injective
  rw [toModel_oadd_bind, toModel_bind_oadd, toModel_oadd, toModel_oadd]
  exact mOAdd_bind_assoc (toModel a) (toModel b) (toModel c)

private theorem oadd_ocompl_proof {n₀ : ℕ} {hn₀ : 2 ≤ n₀}
    (a : Example2SEA n₀ hn₀) : oadd a (ocompl a) = some .one := by
  cases a with
  | zero => rw [ocompl_zero_cons, oadd_zero_left_cons]
  | one => rw [ocompl_one_cons, oadd_zero_right_cons]
  | a n m hm hnm => rw [ocompl_a_cons, oadd_a_b_self_cons]
  | b n m hm hnm => rw [ocompl_b_cons, oadd_b_a_self_cons]

private theorem eq_ocompl_of_oadd_eq_one_proof {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {a b : Example2SEA n₀ hn₀} (h : oadd a b = some .one) : b = ocompl a := by
  have hnz : NeZero n₀ := ⟨by omega⟩
  obtain ⟨_, _, hu⟩ := mOAdd_existsUnique_one (toModel a)
  have hb : mOAdd (toModel a) (toModel b) = some (some none) := by
    rw [← toModel_oadd, h, Option.map_some]; rfl
  have hc : mOAdd (toModel a) (toModel (ocompl a)) = some (some none) := by
    rw [← toModel_oadd, oadd_ocompl_proof, Option.map_some]; rfl
  exact toModel_injective ((hu _ hb).trans (hu _ hc).symm)

private theorem eq_zero_of_oadd_one_isSome_proof {n₀ : ℕ} {hn₀ : 2 ≤ n₀}
    {a : Example2SEA n₀ hn₀} (h : (oadd a .one).isSome) : a = .zero := by
  cases a with
  | zero => rfl
  | one => rw [oadd_one_one_cons] at h; cases h
  | a n m hm hnm => rw [oadd_a_one_cons hm hnm] at h; cases h
  | b n m hm hnm => rw [oadd_b_one_cons hm hnm] at h; cases h

private theorem sprod_add_proof {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {a b c s : Example2SEA n₀ hn₀} (h : oadd b c = some s) :
    oadd (sprod a b) (sprod a c) = some (sprod a s) := by
  have hnz : NeZero n₀ := ⟨by omega⟩
  apply Option.map_injective toModel_injective
  rw [toModel_oadd, toModel_sprod, toModel_sprod, Option.map_some, toModel_sprod]
  apply mSProd_add
  have h' : (oadd b c).map toModel = some (toModel s) := by
    rw [h, Option.map_some]
  rwa [toModel_oadd] at h'

private theorem sprod_comm_proof {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    (a b : Example2SEA n₀ hn₀) : sprod a b = sprod b a := by
  have hnz : NeZero n₀ := ⟨by omega⟩
  exact toModel_injective
    ((toModel_sprod hn₀ a b).trans ((mSProd_comm (toModel a) (toModel b)).trans
      (toModel_sprod hn₀ b a).symm))

private theorem sprod_assoc_proof {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    (a b c : Example2SEA n₀ hn₀) : sprod (sprod a b) c = sprod a (sprod b c) := by
  have hnz : NeZero n₀ := ⟨by omega⟩
  exact toModel_injective
    ((toModel_sprod hn₀ (sprod a b) c).trans
      ((congrArg (fun u ↦ mSProd u (toModel c)) (toModel_sprod hn₀ a b)).trans
      ((mSProd_assoc (toModel a) (toModel b) (toModel c)).trans
      ((congrArg (mSProd (toModel a)) (toModel_sprod hn₀ b c).symm).trans
        (toModel_sprod hn₀ a (sprod b c)).symm))))

end Model

section Instances

variable {n₀ : ℕ} {hn₀ : 2 ≤ n₀}

/-- Foulis–Bennett effect algebra instance on `Example2SEA n₀ hn₀`. -/
instance instEffectAlgebra (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    EffectAlgebra (Example2SEA n₀ hn₀) :=
  EffectAlgebra.ofCore .zero .one oadd ocompl
    (fun h ↦ by cases h)
    (by exact oadd_comm_proof hn₀)
    (by exact oadd_bind_assoc_proof hn₀)
    (by exact oadd_ocompl_proof)
    (by exact eq_ocompl_of_oadd_eq_one_proof hn₀)
    (by exact eq_zero_of_oadd_one_isSome_proof)

/-- Commutative sequential effect algebra instance on `Example2SEA n₀ hn₀`. -/
instance instSequentialEffectAlgebra (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    SequentialEffectAlgebra (Example2SEA n₀ hn₀) :=
  SequentialEffectAlgebra.ofCommAssoc sprod
    (by exact fun {a _ _ _} h ↦ sprod_add_proof hn₀ h)
    sprod_one_left_cons
    (by exact sprod_comm_proof hn₀)
    (by exact sprod_assoc_proof hn₀)

/-- Normalization of `(0 : Example2SEA n₀ hn₀)` to `Example2SEA.zero`. -/
theorem zero_eq (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    (0 : Example2SEA n₀ hn₀) = .zero := by rfl

/-- Normalization of `(1 : Example2SEA n₀ hn₀)` to `Example2SEA.one`. -/
theorem one_eq (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    (1 : Example2SEA n₀ hn₀) = .one := by rfl

/-- Identification of `EffectAlgebra.oadd` with `Example2SEA.oadd`. -/
theorem oadd_eq (x y : Example2SEA n₀ hn₀) :
    EffectAlgebra.oadd x y = oadd x y := by rfl

/-- Identification of `EffectAlgebra.ocompl` with `Example2SEA.ocompl`. -/
theorem ocompl_eq (x : Example2SEA n₀ hn₀) :
    EffectAlgebra.ocompl x = ocompl x := by rfl

/-- Identification of `SequentialEffectAlgebra.sprod` with `Example2SEA.sprod`. -/
theorem sprod_eq (x y : Example2SEA n₀ hn₀) :
    SequentialEffectAlgebra.sprod x y = sprod x y := by rfl

/-- Orthocomplement of `a_{n,m}` in `Example2SEA n₀ hn₀` is `b_{n,m}`. -/
@[simp]
theorem ocompl_a {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    EffectAlgebra.ocompl (.a n m hm hnm : Example2SEA n₀ hn₀) = .b n m hm hnm := by
  rw [ocompl_eq, ocompl_a_cons]

/-- Orthocomplement of `b_{n,m}` in `Example2SEA n₀ hn₀` is `a_{n,m}`. -/
@[simp]
theorem ocompl_b {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    EffectAlgebra.ocompl (.b n m hm hnm : Example2SEA n₀ hn₀) = .a n m hm hnm := by
  rw [ocompl_eq, ocompl_b_cons]

/-- Sequential multiplication in `Example2SEA n₀ hn₀` is commutative. -/
theorem sprod_comm (x y : Example2SEA n₀ hn₀) :
    SequentialEffectAlgebra.sprod x y = SequentialEffectAlgebra.sprod y x :=
  sprod_comm_proof hn₀ x y

/-- Every pair of elements in `Example2SEA n₀ hn₀` is sequentially independent. -/
theorem seqIndep_all (x y : Example2SEA n₀ hn₀) :
    SequentialEffectAlgebra.SeqIndep x y :=
  (SequentialEffectAlgebra.seqIndep_iff).mpr (sprod_comm x y)

end Instances

end Example2SEA

end Papers.arxiv_0903_5116

end
