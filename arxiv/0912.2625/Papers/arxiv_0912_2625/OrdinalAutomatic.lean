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
public import Papers.arxiv_0912_2625.AutomaticRel
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Data.List.Lex
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Characterization of Automatic Ordinals (Delhommé 2004)

This module proves Delhommé's characterization (`Del04`): an ordinal `α` admits an automatic
presentation if and only if `α < ω ^ ω`. This result is invoked in Corollary 2
(`main.tex:796-814`) of Dietrich Kuske, *"Is Ramsey's theorem ω-automatic?"* (`arXiv:0912.2625`).

## Main results

- `omegaPow_toType_orderIso_lexFin`: `(ω ^ n).ToType ≃o Lex (Fin n → ℕ)`.
- `lexFin_indivisible`: finite-coloring indivisibility of `Lex (Fin m → ℕ)`.
- `ordinal_isAutomatic_iff_lt_omega_pow_omega`: for any `α : Ordinal.{0}`,
  `IsAutomaticPartialOrder α.ToType ↔ α < Ordinal.omega0 ^ Ordinal.omega0`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Set

/-! ### Order isomorphism `(ω ^ n).ToType ≃o Lex (Fin n → ℕ)` and indivisibility -/

private theorem lexFin_cons_lt_iff {n : ℕ} (a b : ℕ) (f g : Fin n → ℕ) :
    (toLex (Fin.cons (α := fun _ => ℕ) a f) : Lex (Fin (n + 1) → ℕ)) <
      toLex (Fin.cons (α := fun _ => ℕ) b g) ↔
      a < b ∨ (a = b ∧ (toLex f : Lex (Fin n → ℕ)) < toLex g) := by
  change Pi.Lex (· < ·) (fun {_} a b => a < b) (Fin.cons (α := fun _ => ℕ) a f)
    (Fin.cons (α := fun _ => ℕ) b g) ↔ _
  constructor
  · rintro ⟨i, hi_eq, hi_lt⟩
    cases i using Fin.cases with
    | zero => left; simpa using hi_lt
    | succ j =>
      right
      refine ⟨by simpa using hi_eq 0 (Fin.succ_pos j), j, fun k hk => ?_, by simpa using hi_lt⟩
      simpa using hi_eq k.succ (Fin.succ_lt_succ_iff.mpr hk)
  · rintro (hab | ⟨rfl, ⟨j, hj_eq, hj_lt⟩⟩)
    · refine ⟨0, fun k hk => (Fin.not_lt_zero k hk).elim, by simpa using hab⟩
    · refine ⟨j.succ, fun k hk => ?_, by simpa using hj_lt⟩
      cases k using Fin.cases with
      | zero => simp
      | succ k' => simpa using hj_eq k' (Fin.succ_lt_succ_iff.mp hk)

/-- The ordinal `ω ^ n` is order-isomorphic to `Lex (Fin n → ℕ)`. -/
theorem omegaPow_toType_orderIso_lexFin (n : ℕ) :
    Nonempty ((Ordinal.omega0.{0} ^ (n : Ordinal.{0})).ToType ≃o Lex (Fin n → ℕ)) := by
  induction n with
  | zero =>
    have htype : Ordinal.type (α := (Ordinal.omega0.{0} ^ (0 : Ordinal.{0})).ToType) LT.lt = 1 := by
      rw [Ordinal.type_toType, Ordinal.opow_zero]
    obtain ⟨huniq⟩ := Ordinal.type_eq_one_iff_unique.mp htype
    let e : (Ordinal.omega0.{0} ^ (0 : Ordinal.{0})).ToType ≃o Lex (Fin 0 → ℕ) :=
      { toFun := fun _ => toLex Fin.elim0
        invFun := fun _ => huniq.default
        left_inv := fun x => (huniq.uniq x).symm
        right_inv := fun y => by apply Equiv.injective ofLex; funext i; exact Fin.elim0 i
        map_rel_iff' := fun {x y} => by
          have hx : x = y := (huniq.uniq x).trans (huniq.uniq y).symm
          subst hx; simp }
    exact ⟨e⟩
  | succ n ih =>
    obtain ⟨en⟩ := ih
    have htype_eq : Ordinal.type (α := (Ordinal.omega0.{0} ^ ((n + 1 : ℕ) : Ordinal.{0})).ToType)
        LT.lt = Ordinal.type (Prod.Lex (LT.lt : ℕ → ℕ → Prop)
          (LT.lt : (Ordinal.omega0.{0} ^ (n : Ordinal.{0})).ToType → _ → Prop)) := by
      rw [Ordinal.type_toType, Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_nat_lt,
        Nat.cast_succ, Ordinal.opow_add_one]
    obtain ⟨rIso⟩ := Ordinal.type_eq.mp htype_eq
    let φ : ℕ × (Ordinal.omega0.{0} ^ (n : Ordinal.{0})).ToType ≃ Lex (Fin (n + 1) → ℕ) :=
      { toFun := fun p => toLex (Fin.cons (α := fun _ => ℕ) p.1 (ofLex (en p.2)))
        invFun := fun f => (ofLex f 0, en.symm (toLex (fun i => ofLex f i.succ)))
        left_inv := fun ⟨a, x⟩ => Prod.ext (by simp) (by
          dsimp only
          simp only [ofLex_toLex]
          have h : (toLex (fun i : Fin n =>
              (Fin.cons (α := fun _ => ℕ) a (ofLex (en x))) i.succ) : Lex (Fin n → ℕ)) = en x := by
            apply Equiv.injective ofLex; funext i; simp
          rw [h, en.symm_apply_apply])
        right_inv := fun f => by
          apply Equiv.injective ofLex
          funext i
          cases i using Fin.cases with
          | zero => simp
          | succ j => simp }
    have hφ_lt : ∀ p q : ℕ × (Ordinal.omega0.{0} ^ (n : Ordinal.{0})).ToType,
        Prod.Lex (· < ·) (· < ·) p q ↔ φ p < φ q := fun ⟨a, x⟩ ⟨b, y⟩ => by
      rw [Prod.lex_def]
      change (a < b ∨ a = b ∧ x < y) ↔
        (toLex (Fin.cons (α := fun _ => ℕ) a (ofLex (en x))) : Lex (Fin (n + 1) → ℕ)) <
          toLex (Fin.cons (α := fun _ => ℕ) b (ofLex (en y)))
      rw [lexFin_cons_lt_iff, toLex_ofLex, toLex_ofLex]
      exact or_congr_right (and_congr_right fun _ => (en.lt_iff_lt).symm)
    let rφ : RelIso (Prod.Lex (LT.lt : ℕ → ℕ → Prop)
        (LT.lt : (Ordinal.omega0.{0} ^ (n : Ordinal.{0})).ToType → _ → Prop))
        (LT.lt : Lex (Fin (n + 1) → ℕ) → _ → Prop) :=
      ⟨φ, fun {p q} => (hφ_lt p q).symm⟩
    exact ⟨OrderIso.ofRelIsoLT (rIso.trans rφ)⟩

/-- Finite-coloring indivisibility of `Lex (Fin m → ℕ)`. -/
theorem lexFin_indivisible {β : Type*} [Finite β] (m : ℕ) (c : Lex (Fin m → ℕ) → β) :
    ∃ b : β, ∃ g : Lex (Fin m → ℕ) ↪o Lex (Fin m → ℕ), ∀ x, c (g x) = b := by
  induction m with
  | zero =>
    refine ⟨c (toLex Fin.elim0), OrderEmbedding.ofStrictMono id strictMono_id,
      fun x => congrArg c ?_⟩
    apply Equiv.injective ofLex; funext i; exact Fin.elim0 i
  | succ m ih =>
    have hstep : ∀ t : ℕ, ∃ b : β, ∃ g : Lex (Fin m → ℕ) ↪o Lex (Fin m → ℕ),
        ∀ h, c (toLex (Fin.cons (α := fun _ => ℕ) t (ofLex (g h)))) = b := fun t =>
      ih (fun h => c (toLex (Fin.cons (α := fun _ => ℕ) t (ofLex h))))
    choose b g hb using hstep
    obtain ⟨b₀, hinf_fiber⟩ := Finite.exists_infinite_fiber b
    have hinf : ({ t : ℕ | b t = b₀ }).Infinite := Set.infinite_coe_iff.mp hinf_fiber
    let e : ℕ → ℕ := Nat.nth (fun t => b t = b₀)
    have he_mono : StrictMono e := Nat.nth_strictMono hinf
    have he_mem : ∀ k, b (e k) = b₀ := fun k => Nat.nth_mem_of_infinite hinf k
    let G : Lex (Fin (m + 1) → ℕ) → Lex (Fin (m + 1) → ℕ) := fun x =>
      toLex (Fin.cons (α := fun _ => ℕ) (e (ofLex x 0))
        (ofLex (g (e (ofLex x 0)) (toLex (fun i => ofLex x i.succ)))))
    have hG_mono : StrictMono G := by
      intro x y hxy
      have hx : toLex (Fin.cons (α := fun _ => ℕ) (ofLex x 0) (fun i => ofLex x i.succ)) = x := by
        apply Equiv.injective ofLex; funext i; cases i using Fin.cases <;> rfl
      have hy : toLex (Fin.cons (α := fun _ => ℕ) (ofLex y 0) (fun i => ofLex y i.succ)) = y := by
        apply Equiv.injective ofLex; funext i; cases i using Fin.cases <;> rfl
      have hxy' : (toLex (Fin.cons (α := fun _ => ℕ) (ofLex x 0) (fun i => ofLex x i.succ)) :
          Lex (Fin (m + 1) → ℕ)) <
          toLex (Fin.cons (α := fun _ => ℕ) (ofLex y 0) (fun i => ofLex y i.succ)) := by
        rwa [hx, hy]
      have hxy'' := (lexFin_cons_lt_iff _ _ _ _).mp hxy'
      dsimp only [G]
      apply (lexFin_cons_lt_iff _ _ _ _).mpr
      rcases hxy'' with hlt | ⟨heq, htail⟩
      · left; exact he_mono hlt
      · right; rw [heq]; exact ⟨rfl, (g (e (ofLex y 0))).strictMono htail⟩
    exact ⟨b₀, OrderEmbedding.ofStrictMono G hG_mono, fun x =>
      (hb (e (ofLex x 0)) _).trans (he_mem (ofLex x 0))⟩

/-! ### Direction `(←)`: Every ordinal `α < ω ^ ω` is automatic -/

/-- Unary-with-separators encoding of `Fin n → ℕ` over `Fin 2`:
`f ↦ 0^{f 0} 1 0^{f 1} 1 … 1 0^{f (n - 1)}` for `n ≥ 1`. -/
private def encFin : ∀ {n : ℕ}, (Fin n → ℕ) → List (Fin 2)
  | 0, _ => []
  | 1, f => List.replicate (f 0) 0
  | _ + 2, f => List.replicate (f 0) 0 ++ (1 :: encFin (fun i => f i.succ))

private theorem encFin_count_one : ∀ {n : ℕ}, 1 ≤ n → ∀ (f : Fin n → ℕ),
    (encFin f).count (1 : Fin 2) = n - 1
  | 0, hn, _ => by omega
  | 1, _, f => by
    simp only [encFin, Nat.sub_self]
    rw [List.count_replicate]
    simp
  | m + 2, _, f => by
    simp only [encFin, List.count_append, List.count_cons, List.count_replicate, beq_self_eq_true,
      show ((0 : Fin 2) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [encFin_count_one (by omega) (fun i => f i.succ)]
    omega

private theorem encFin_surj_count : ∀ {n : ℕ}, 1 ≤ n → ∀ (w : List (Fin 2)),
    w.count (1 : Fin 2) = n - 1 → ∃ f : Fin n → ℕ, encFin f = w
  | 0, hn, _, _ => by omega
  | 1, _, w, hcnt => by
    simp only [Nat.sub_self] at hcnt
    have hall0 : ∀ a ∈ w, a = (0 : Fin 2) := fun a ha => by
      fin_cases a
      · rfl
      · exfalso
        have hpos : 0 < w.count (1 : Fin 2) := List.count_pos_iff.mpr ha
        omega
    refine ⟨fun _ => w.length, ?_⟩
    simp only [encFin]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_replicate]
      exact (hall0 _ (List.getElem_mem hi2)).symm
  | m + 2, _, w, hcnt => by
    have h1mem : (1 : Fin 2) ∈ w := List.count_pos_iff.mp (by omega)
    have hex_split : ∀ l : List (Fin 2), (1 : Fin 2) ∈ l →
        ∃ k : ℕ, ∃ rest : List (Fin 2), l = List.replicate k 0 ++ (1 :: rest) := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons a ws ih =>
        intro hmem
        fin_cases a
        · have h1ws : (1 : Fin 2) ∈ ws := by
            simp only [List.mem_cons] at hmem
            exact hmem.resolve_left (by decide)
          obtain ⟨k, rest, rfl⟩ := ih h1ws
          exact ⟨k + 1, rest, by simp [List.replicate_succ]⟩
        · exact ⟨0, ws, by simp⟩
    obtain ⟨k, rest, rfl⟩ := hex_split w h1mem
    have hrest_cnt : rest.count (1 : Fin 2) = m := by
      simp only [List.count_append, List.count_cons, List.count_replicate, beq_self_eq_true,
        show ((0 : Fin 2) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hcnt
      omega
    obtain ⟨f', hf'⟩ := encFin_surj_count (n := m + 1) (by omega) rest hrest_cnt
    refine ⟨Fin.cons (α := fun _ => ℕ) k f', ?_⟩
    simp only [encFin, Fin.cons_zero]
    have hsucc : (fun i : Fin (m + 1) => Fin.cons (α := fun _ => ℕ) k f' i.succ) = f' := by
      funext i; simp
    rw [hsucc, hf']

private theorem encFin_inj : ∀ {n : ℕ}, 1 ≤ n → ∀ {f g : Fin n → ℕ},
    encFin f = encFin g → f = g
  | 0, hn, _, _, _ => by omega
  | 1, _, f, g, hEq => by
    simp only [encFin] at hEq
    have hlen : f 0 = g 0 := by
      have := congrArg List.length hEq; simpa using this
    funext i; fin_cases i; exact hlen
  | m + 2, _, f, g, hEq => by
    simp only [encFin] at hEq
    have h0 : f 0 = g 0 := by
      by_contra hne
      have hlt_contra : ∀ (p q : Fin (m + 2) → ℕ),
          List.replicate (p 0) (0 : Fin 2) ++ 1 :: encFin (fun i => p i.succ) =
            List.replicate (q 0) (0 : Fin 2) ++ 1 :: encFin (fun i => q i.succ) →
          p 0 < q 0 → False := by
        intro p q hpq hlt
        have hget := congrArg (fun l => l[p 0]?) hpq
        have hL : (List.replicate (p 0) (0 : Fin 2) ++ 1 :: encFin (fun i => p i.succ))[p 0]? =
            some 1 := by
          rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
        have hR : (List.replicate (q 0) (0 : Fin 2) ++ 1 :: encFin (fun i => q i.succ))[p 0]? =
            some 0 := by
          rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
          simp [hlt]
        rw [hL, hR] at hget
        exact absurd (Option.some.inj hget) (by decide)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_contra f g hEq hlt
      · exact hlt_contra g f hEq.symm hgt
    rw [h0] at hEq
    have hrest := List.append_cancel_left hEq
    have htl := List.cons.inj hrest |>.2
    have hfg := encFin_inj (n := m + 1) (by omega) htl
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hfg j

/-- 3-state comparison DFA (`0 = eq`, `1 = lt`, `2 = gt`) comparing `encFin f` and `encFin g`. -/
private def cmpDFA : DA.FinAcc (Fin 3) (Option (Fin 2) × Option (Fin 2)) where
  tr s p :=
    if s = 0 then
      match p with
      | (some 0, some 0) | (some 1, some 1) => 0
      | (some 1, some 0) | (none, some 0) | (none, some 1) => 1
      | _ => 2
    else s
  start := 0
  accept := {0, 1}

private theorem cmpDFA_absorb {s : Fin 3} (hs : s ≠
    0) (w : List (Option (Fin 2) × Option (Fin 2))) :
    cmpDFA.mtr s w = s := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w p ih =>
    rw [FLTS.mtr_concat_eq, ih]
    change (if s = 0 then _ else s) = s
    simp [hs]

private theorem cmpDFA_padConvolve_replicate_zero (k : ℕ) :
    cmpDFA.mtr 0 (padConvolve (List.replicate k (0 : Fin 2)) (List.replicate k 0)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, padConvolve_cons_cons, flts_mtr_cons]
    have h0 : cmpDFA.tr 0 (some 0, some 0) = 0 := by decide
    rw [h0]; exact ih

private theorem cmpDFA_encFin : ∀ {n : ℕ}, 1 ≤ n → ∀ (f g : Fin n → ℕ),
    (cmpDFA.mtr 0 (padConvolve (encFin f) (encFin g)) = 0 ↔ toLex f = toLex g) ∧
    (cmpDFA.mtr 0 (padConvolve (encFin f) (encFin g)) = 1 ↔ (toLex f : Lex (Fin n → ℕ)) < toLex g)
  | 0, hn, _, _ => by omega
  | 1, _, f, g => by
    simp only [encFin]
    have hlex_eq : toLex f = toLex g ↔ f 0 = g 0 := by
      constructor
      · intro h; exact congrFun (congrArg ofLex h) 0
      · intro h; apply Equiv.injective ofLex; funext i; fin_cases i; exact h
    have hlex_lt : (toLex f : Lex (Fin 1 → ℕ)) < toLex g ↔ f 0 < g 0 := by
      change Pi.Lex (· < ·) (fun {_} a b => a < b) f g ↔ f 0 < g 0
      constructor
      · rintro ⟨i, _, hi⟩; fin_cases i; exact hi
      · intro h; exact ⟨0, fun k hk => (Fin.not_lt_zero k hk).elim, h⟩
    rcases lt_trichotomy (f 0) (g 0) with hlt | heq | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, show f 0 + d + 1 = f 0 + (d + 1) by omega, List.replicate_add, List.replicate_succ]
      have hlen : (List.replicate (f 0) (0 : Fin 2)).length =
          (List.replicate (f 0) (0 : Fin 2)).length := rfl
      have hpad := padConvolve_append_of_length_eq hlen ([] : List (Fin 2))
        (0 :: List.replicate d 0)
      rw [List.append_nil] at hpad
      rw [hpad, FLTS.mtr_append_eq, cmpDFA_padConvolve_replicate_zero, padConvolve_nil_cons,
        flts_mtr_cons]
      have htr1 : cmpDFA.tr 0 (none, some 0) = 1 := by decide
      rw [htr1, cmpDFA_absorb (by decide)]
      exact ⟨by simp [hlex_eq, ne_of_lt hlt], by simp [hlex_lt, hlt]⟩
    · rw [heq, cmpDFA_padConvolve_replicate_zero]
      exact ⟨by simp [hlex_eq, heq], by simp [hlex_lt, heq]⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
      rw [hd, show g 0 + d + 1 = g 0 + (d + 1) by omega, List.replicate_add, List.replicate_succ]
      have hlen : (List.replicate (g 0) (0 : Fin 2)).length =
          (List.replicate (g 0) (0 : Fin 2)).length := rfl
      have hpad := padConvolve_append_of_length_eq hlen (0 :: List.replicate d 0)
        ([] : List (Fin 2))
      rw [List.append_nil] at hpad
      rw [hpad, FLTS.mtr_append_eq, cmpDFA_padConvolve_replicate_zero, padConvolve_cons_nil,
        flts_mtr_cons]
      have htr2 : cmpDFA.tr 0 (some 0, none) = 2 := by decide
      rw [htr2, cmpDFA_absorb (by decide)]
      exact ⟨by simp [hlex_eq, ne_of_gt hgt], by simp [hlex_lt, not_lt_of_gt hgt]⟩
  | m + 2, _, f, g => by
    simp only [encFin]
    let f' : Fin (m + 1) → ℕ := fun i => f i.succ
    let g' : Fin (m + 1) → ℕ := fun i => g i.succ
    have hf_cons : toLex f = toLex (Fin.cons (α := fun _ => ℕ) (f 0) f') := by
      apply Equiv.injective ofLex; funext i; cases i using Fin.cases <;> rfl
    have hg_cons : toLex g = toLex (Fin.cons (α := fun _ => ℕ) (g 0) g') := by
      apply Equiv.injective ofLex; funext i; cases i using Fin.cases <;> rfl
    rcases lt_trichotomy (f 0) (g 0) with hlt | heq | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, show f 0 + d + 1 = f 0 + (d + 1) by omega, List.replicate_add, List.replicate_succ,
        List.append_assoc]
      have hlen : (List.replicate (f 0) (0 : Fin 2)).length =
          (List.replicate (f 0) (0 : Fin 2)).length := rfl
      rw [padConvolve_append_of_length_eq hlen, FLTS.mtr_append_eq,
        cmpDFA_padConvolve_replicate_zero, List.cons_append, padConvolve_cons_cons,
        flts_mtr_cons]
      have htr1 : cmpDFA.tr 0 (some 1, some 0) = 1 := by decide
      rw [htr1, cmpDFA_absorb (by decide)]
      have hne : toLex f ≠ toLex g := fun h => by
        have := congrFun (congrArg ofLex h) 0; simp only [ofLex_toLex] at this; omega
      have hlt_lex : (toLex f : Lex (Fin (m + 2) → ℕ)) < toLex g := by
        rw [hf_cons, hg_cons, lexFin_cons_lt_iff]; left; exact hlt
      exact ⟨by simp [hne], by simp [hlt_lex]⟩
    · rw [heq]
      have hlen : (List.replicate (g 0) (0 : Fin 2)).length =
          (List.replicate (g 0) (0 : Fin 2)).length := rfl
      rw [padConvolve_append_of_length_eq hlen, FLTS.mtr_append_eq,
        cmpDFA_padConvolve_replicate_zero, padConvolve_cons_cons, flts_mtr_cons]
      have htr0 : cmpDFA.tr 0 (some 1, some 1) = 0 := by decide
      rw [htr0]
      have ih := cmpDFA_encFin (n := m + 1) (by omega) f' g'
      have heq_iff : toLex f = toLex g ↔ toLex f' = toLex g' := by
        constructor
        · intro h; apply Equiv.injective ofLex; funext i
          exact congrFun (congrArg ofLex h) i.succ
        · intro h; apply Equiv.injective ofLex; funext i
          cases i using Fin.cases with
          | zero => exact heq
          | succ j => exact congrFun (congrArg ofLex h) j
      have hlt_iff : (toLex f : Lex (Fin (m + 2) → ℕ)) < toLex g ↔
          (toLex f' : Lex (Fin (m + 1) → ℕ)) < toLex g' := by
        rw [hf_cons, hg_cons, lexFin_cons_lt_iff, heq]; simp
      exact ⟨ih.1.trans heq_iff.symm, ih.2.trans hlt_iff.symm⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
      rw [hd, show g 0 + d + 1 = g 0 + (d + 1) by omega, List.replicate_add, List.replicate_succ,
        List.append_assoc]
      have hlen : (List.replicate (g 0) (0 : Fin 2)).length =
          (List.replicate (g 0) (0 : Fin 2)).length := rfl
      rw [padConvolve_append_of_length_eq hlen, FLTS.mtr_append_eq,
        cmpDFA_padConvolve_replicate_zero, List.cons_append, padConvolve_cons_cons,
        flts_mtr_cons]
      have htr2 : cmpDFA.tr 0 (some 0, some 1) = 2 := by decide
      rw [htr2, cmpDFA_absorb (by decide)]
      have hne : toLex f ≠ toLex g := fun h => by
        have := congrFun (congrArg ofLex h) 0; simp only [ofLex_toLex] at this; omega
      have hnlt : ¬ (toLex f : Lex (Fin (m + 2) → ℕ)) < toLex g := by
        rw [hf_cons, hg_cons, lexFin_cons_lt_iff]; push Not; exact ⟨by omega, fun h => by omega⟩
      exact ⟨by simp [hne], by simp [hnlt]⟩

/-- `Lex (Fin n → ℕ)` is an automatic linear order for every `n : ℕ`. -/
theorem lexFin_isAutomatic (n : ℕ) : IsAutomaticPartialOrder (Lex (Fin n → ℕ)) := by
  classical
  rw [isAutomaticPartialOrder_iff]
  by_cases hn : n = 0
  · subst hn
    let K : Language (Fin 2) := {[]}
    have hK_reg : K.IsRegular := by
      let d : DA.FinAcc Bool (Fin 2) := { tr := fun _ _ => false, start := true, accept := {true} }
      refine Language.IsRegular.iff_dfa.mpr ⟨Bool, inferInstance, d, ?_⟩
      ext w; cases w with
      | nil => change d.mtr d.start [] ∈ d.accept ↔ [] ∈ K; simp [d, K]
      | cons a ws =>
        have hfalse : ∀ l : List (Fin 2), d.mtr false l = false := fun l => by
          induction l using List.reverseRecOn with
          | nil => rfl
          | append_singleton l x ih => rw [FLTS.mtr_concat_eq, ih]
        change d.mtr d.start (a :: ws) ∈ d.accept ↔ a :: ws ∈ K
        rw [flts_mtr_cons]; change d.mtr false ws ∈ ({true} : Set Bool) ↔ _
        rw [hfalse]; simp [K]
    have hrel : IsAutomaticBinRel (fun u v : List (Fin 2) => ∃ (_ : u ∈ K) (_ : v ∈ K),
        (toLex Fin.elim0 : Lex (Fin 0 → ℕ)) = toLex Fin.elim0) := by
      convert isAutomaticBinRel_prod hK_reg hK_reg using 1; ext u v; simp
    have hle : IsAutomaticBinRel (fun u v : List (Fin 2) => ∃ (_ : u ∈ K) (_ : v ∈ K),
        (toLex Fin.elim0 : Lex (Fin 0 → ℕ)) ≤ toLex Fin.elim0) := by
      convert isAutomaticBinRel_prod hK_reg hK_reg using 1; ext u v; simp
    refine ⟨Fin 2, inferInstance, ⟨⟨K, hK_reg, fun _ _ => toLex Fin.elim0, fun v =>
      ⟨[], rfl, by apply Equiv.injective ofLex; funext i; exact Fin.elim0 i⟩, hrel, hle⟩⟩⟩
  · have hn1 : 1 ≤ n := by omega
    let K : Language (Fin 2) := { w | w.count (1 : Fin 2) = n - 1 }
    have hK_reg : K.IsRegular := by
      let d : DA.FinAcc (Fin (n + 1)) (Fin 2) :=
        { tr := fun s a =>
            if a = 1 then if h : s.1 + 1 < n + 1 then ⟨s.1 + 1, h⟩ else s else s
          start := ⟨0, by omega⟩
          accept := {⟨n - 1, by omega⟩} }
      have hmtr : ∀ w : List (Fin 2),
          d.mtr d.start w = ⟨min (w.count 1) n, by omega⟩ := fun w => by
        induction w using List.reverseRecOn with
        | nil => simp [d]
        | append_singleton w a ih =>
          rw [FLTS.mtr_concat_eq, ih]
          apply Fin.ext
          by_cases ha : a = 1
          · subst ha
            dsimp only [d]
            by_cases hlt : min (w.count 1) n + 1 < n + 1
            · simp only [↓reduceIte, hlt, ↓reduceDIte, List.count_append, List.count_singleton,
                beq_self_eq_true]
              omega
            · simp only [↓reduceIte, hlt, ↓reduceDIte, List.count_append, List.count_singleton,
                beq_self_eq_true]
              omega
          · dsimp only [d]
            simp [ha, List.count_append]
      refine Language.IsRegular.iff_dfa.mpr ⟨Fin (n + 1), inferInstance, d, ?_⟩
      ext w
      change d.mtr d.start w ∈ d.accept ↔ w.count 1 = n - 1
      rw [hmtr w]
      simp only [d, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    let mapFn : List (Fin 2) → Lex (Fin n → ℕ) := fun w =>
      if h : w ∈ K then toLex (encFin_surj_count hn1 w h).choose else toLex (fun _ => 0)
    have hmap_enc : ∀ f : Fin n → ℕ, mapFn (encFin f) = toLex f := fun f => by
      have hmem : encFin f ∈ K := encFin_count_one hn1 f
      simp only [mapFn, hmem, ↓reduceDIte]
      exact congrArg toLex (encFin_inj hn1 (encFin_surj_count hn1 (encFin f) hmem).choose_spec)
    have hKK_reg := (isAutomaticBinRel_iff).mp (isAutomaticBinRel_prod hK_reg hK_reg)
    have hle_auto : IsAutomaticBinRel (fun u v => ∃ (_ : u ∈ K) (_ : v ∈ K),
        mapFn u ≤ mapFn v) := by
      have hcmp_reg : (Acceptor.language cmpDFA).IsRegular :=
        Language.IsRegular.iff_dfa.mpr ⟨Fin 3, inferInstance, cmpDFA, rfl⟩
      rw [isAutomaticBinRel_iff]
      have hEq : ({ w | ∃ u v, (∃ (_ : u ∈ K) (_ : v ∈ K), mapFn u ≤ mapFn v) ∧
            w = padConvolve u v } : Language (Option (Fin 2) × Option (Fin 2))) =
          { w | ∃ u v, (u ∈ K ∧ v ∈ K) ∧ w = padConvolve u v } ⊓ Acceptor.language cmpDFA := by
        ext w
        change (∃ u v, (∃ (_ : u ∈ K) (_ : v ∈ K), mapFn u ≤ mapFn v) ∧ w = padConvolve u v) ↔
          (∃ u v, (u ∈ K ∧ v ∈ K) ∧ w = padConvolve u v) ∧ w ∈ Acceptor.language cmpDFA
        have hpair : ∀ u v, u ∈ K → v ∈ K →
            (padConvolve u v ∈ Acceptor.language cmpDFA ↔ mapFn u ≤ mapFn v) := by
          intro u v hu hv
          obtain ⟨f, rfl⟩ := encFin_surj_count hn1 u hu
          obtain ⟨g, rfl⟩ := encFin_surj_count hn1 v hv
          rw [hmap_enc, hmap_enc]
          change cmpDFA.mtr 0 (padConvolve (encFin f) (encFin g)) ∈ ({0, 1} : Set (Fin 3)) ↔
            toLex f ≤ toLex g
          rw [Set.mem_insert_iff, Set.mem_singleton_iff, le_iff_eq_or_lt,
            (cmpDFA_encFin hn1 f g).1, (cmpDFA_encFin hn1 f g).2]
          rfl
        constructor
        · rintro ⟨u, v, ⟨hu, hv, hle⟩, rfl⟩
          exact ⟨⟨u, v, ⟨hu, hv⟩, rfl⟩, (hpair u v hu hv).mpr hle⟩
        · rintro ⟨⟨u, v, ⟨hu, hv⟩, rfl⟩, hmem⟩
          exact ⟨u, v, ⟨hu, hv, (hpair u v hu hv).mp hmem⟩, rfl⟩
      rw [hEq]; exact hKK_reg.inf hcmp_reg
    have heq_auto : IsAutomaticBinRel (fun u v => ∃ (_ : u ∈ K) (_ : v ∈ K),
        mapFn u = mapFn v) := by
      let eqDFA : DA.FinAcc (Fin 3) (Option (Fin 2) × Option (Fin 2)) :=
        { tr := cmpDFA.tr, start := 0, accept := {0} }
      have heq_reg : (Acceptor.language eqDFA).IsRegular :=
        Language.IsRegular.iff_dfa.mpr ⟨Fin 3, inferInstance, eqDFA, rfl⟩
      rw [isAutomaticBinRel_iff]
      have hEq : ({ w | ∃ u v, (∃ (_ : u ∈ K) (_ : v ∈ K), mapFn u = mapFn v) ∧
            w = padConvolve u v } : Language (Option (Fin 2) × Option (Fin 2))) =
          { w | ∃ u v, (u ∈ K ∧ v ∈ K) ∧ w = padConvolve u v } ⊓ Acceptor.language eqDFA := by
        ext w
        change (∃ u v, (∃ (_ : u ∈ K) (_ : v ∈ K), mapFn u = mapFn v) ∧ w = padConvolve u v) ↔
          (∃ u v, (u ∈ K ∧ v ∈ K) ∧ w = padConvolve u v) ∧ w ∈ Acceptor.language eqDFA
        have hpair : ∀ u v, u ∈ K → v ∈ K →
            (padConvolve u v ∈ Acceptor.language eqDFA ↔ mapFn u = mapFn v) := by
          intro u v hu hv
          obtain ⟨f, rfl⟩ := encFin_surj_count hn1 u hu
          obtain ⟨g, rfl⟩ := encFin_surj_count hn1 v hv
          rw [hmap_enc, hmap_enc]
          change cmpDFA.mtr 0 (padConvolve (encFin f) (encFin g)) ∈ ({0} : Set (Fin 3)) ↔
            toLex f = toLex g
          rw [Set.mem_singleton_iff, (cmpDFA_encFin hn1 f g).1]
        constructor
        · rintro ⟨u, v, ⟨hu, hv, heq⟩, rfl⟩
          exact ⟨⟨u, v, ⟨hu, hv⟩, rfl⟩, (hpair u v hu hv).mpr heq⟩
        · rintro ⟨⟨u, v, ⟨hu, hv⟩, rfl⟩, hmem⟩
          exact ⟨u, v, ⟨hu, hv, (hpair u v hu hv).mp hmem⟩, rfl⟩
      rw [hEq]; exact hKK_reg.inf heq_reg
    refine ⟨Fin 2, inferInstance, ⟨⟨K, hK_reg, fun u _ => mapFn u, fun v =>
      ⟨encFin (ofLex v), encFin_count_one hn1 (ofLex v), hmap_enc (ofLex v)⟩,
      heq_auto, hle_auto⟩⟩⟩

/-- Transport `IsAutomaticPartialOrder` along an order isomorphism. -/
private theorem isAutomaticPartialOrder_of_orderIso {V W : Type*} [PartialOrder V] [PartialOrder W]
    (e : V ≃o W) (hV : IsAutomaticPartialOrder V) : IsAutomaticPartialOrder W := by
  obtain ⟨Γ, hfinΓ, ⟨P⟩⟩ := isAutomaticPartialOrder_iff.mp hV
  rw [isAutomaticPartialOrder_iff]
  refine ⟨Γ, hfinΓ, ⟨⟨P.dom, P.dom_regular, fun u hu => e (P.map u hu), ?_, ?_, ?_⟩⟩⟩
  · intro w
    obtain ⟨u, hu, hmap⟩ := P.map_surjective (e.symm w)
    exact ⟨u, hu, by rw [hmap, e.apply_symm_apply]⟩
  · convert P.eq_automatic using 1; ext u v; simp [e.injective.eq_iff]
  · convert P.le_automatic using 1; ext u v; simp [e.le_iff_le]

/-- Every ordinal `α < ω ^ ω` admits an automatic presentation. -/
theorem lt_omega_pow_omega_isAutomatic {α : Ordinal.{0}}
    (hα : α < Ordinal.omega0.{0} ^ Ordinal.omega0.{0}) :
    IsAutomaticPartialOrder α.ToType := by
  classical
  have hlt_c := (Order.IsNormal.lt_iff_exists_lt (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
    Ordinal.isSuccLimit_omega0).mp hα
  obtain ⟨c, hc_lt, hα_lt⟩ := hlt_c
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hc_lt
  obtain ⟨eLex⟩ := omegaPow_toType_orderIso_lexFin n
  have hPowAuto : IsAutomaticPartialOrder (Ordinal.omega0.{0} ^ (n : Ordinal.{0})).ToType :=
    isAutomaticPartialOrder_of_orderIso eLex.symm (lexFin_isAutomatic n)
  obtain ⟨Γ, hfinΓ, ⟨P⟩⟩ := isAutomaticPartialOrder_iff.mp hPowAuto
  have hα_lt' : α < Ordinal.type (α := (Ordinal.omega0.{0} ^ (n : Ordinal.{0})).ToType) LT.lt := by
    rwa [Ordinal.type_toType]
  let x₀ : (Ordinal.omega0.{0} ^ (n : Ordinal.{0})).ToType := Ordinal.enum LT.lt ⟨α, hα_lt'⟩
  have hx₀_type : Ordinal.type (α := Set.Iio x₀) LT.lt = α := by
    rw [Ordinal.type_Iio_lt x₀, Ordinal.typein_enum]
  obtain ⟨rIso⟩ := Ordinal.type_eq.mp (hx₀_type.trans (Ordinal.type_toType α).symm)
  let eSeg : α.ToType ≃o Set.Iio x₀ := (OrderIso.ofRelIsoLT rIso).symm
  suffices hIio : IsAutomaticPartialOrder (Set.Iio x₀) from
    isAutomaticPartialOrder_of_orderIso eSeg.symm hIio
  obtain ⟨u₀, hu₀, hmap_u₀⟩ := P.map_surjective x₀
  have hlt_rel : IsAutomaticBinRel (fun u v =>
      ∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu < P.map v hv) := by
    have hEq : (fun u v => ∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu < P.map v hv) =
        (fun u v => (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu ≤ P.map v hv) ∧
          ¬ (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu = P.map v hv)) := by
      funext u v; apply propext
      constructor
      · rintro ⟨hu, hv, hlt⟩
        exact ⟨⟨hu, hv, le_of_lt hlt⟩, fun ⟨_, _, h⟩ => ne_of_lt hlt h⟩
      · rintro ⟨⟨hu, hv, hle⟩, hneq⟩
        exact ⟨hu, hv, lt_of_le_of_ne hle fun h => hneq ⟨hu, hv, h⟩⟩
    rw [hEq]; exact P.le_automatic.diff P.eq_automatic
  let K' : Language Γ :=
    { u | ∃ (hu : u ∈ P.dom) (hv : u₀ ∈ P.dom), P.map u hu < P.map u₀ hv }
  have hK'_reg : K'.IsRegular := isAutomaticBinRel_slice_right hlt_rel u₀
  have hK'_iff : ∀ u, u ∈ K' ↔ ∃ (hu : u ∈ P.dom), P.map u hu < x₀ := fun u => by
    change (∃ (hu : u ∈ P.dom) (hv : u₀ ∈ P.dom), P.map u hu < P.map u₀ hv) ↔ _
    constructor
    · rintro ⟨hu, _, hlt⟩; exact ⟨hu, hmap_u₀ ▸ hlt⟩
    · rintro ⟨hu, hlt⟩; exact ⟨hu, hu₀, hmap_u₀.symm ▸ hlt⟩
  let map' : ∀ u : List Γ, u ∈ K' → Set.Iio x₀ := fun u hu =>
    ⟨P.map u ((hK'_iff u).mp hu).1, ((hK'_iff u).mp hu).2⟩
  rw [isAutomaticPartialOrder_iff]
  refine ⟨Γ, hfinΓ, ⟨⟨K', hK'_reg, map', ?_, ?_, ?_⟩⟩⟩
  · intro v
    obtain ⟨u, hu, hmu⟩ := P.map_surjective v.1
    have huK' : u ∈ K' := (hK'_iff u).mpr ⟨hu, hmu.symm ▸ v.2⟩
    exact ⟨u, huK', Subtype.ext hmu⟩
  · have hEq : (fun u v => ∃ (hu : u ∈ K') (hv : v ∈ K'), map' u hu = map' v hv) =
        (fun u v => (u ∈ K' ∧ v ∈ K') ∧
          (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu = P.map v hv)) := by
      funext u v; apply propext
      constructor
      · rintro ⟨hu, hv, h⟩
        exact ⟨⟨hu, hv⟩, ((hK'_iff u).mp hu).1, ((hK'_iff v).mp hv).1, congrArg Subtype.val h⟩
      · rintro ⟨⟨hu, hv⟩, _, _, h⟩
        exact ⟨hu, hv, Subtype.ext h⟩
    rw [hEq]; exact (isAutomaticBinRel_prod hK'_reg hK'_reg).and P.eq_automatic
  · have hEq : (fun u v => ∃ (hu : u ∈ K') (hv : v ∈ K'), map' u hu ≤ map' v hv) =
        (fun u v => (u ∈ K' ∧ v ∈ K') ∧
          (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu ≤ P.map v hv)) := by
      funext u v; apply propext
      constructor
      · rintro ⟨hu, hv, h⟩
        exact ⟨⟨hu, hv⟩, ((hK'_iff u).mp hu).1, ((hK'_iff v).mp hv).1, h⟩
      · rintro ⟨⟨hu, hv⟩, _, _, h⟩
        exact ⟨hu, hv, h⟩
    rw [hEq]; exact (isAutomaticBinRel_prod hK'_reg hK'_reg).and P.le_automatic

/-! ### Direction `(→)`: Automatic ordinals satisfy `α < ω ^ ω` -/

private theorem list_lex_irrefl {Γ : Type*} [LinearOrder Γ] :
    ∀ u : List Γ, ¬ List.Lex (· < ·) u u
  | [], h => by cases h
  | a :: u, h => by
    cases h with
    | rel hlt => exact lt_irrefl a hlt
    | cons htl => exact list_lex_irrefl u htl

private theorem list_lex_trans {Γ : Type*} [LinearOrder Γ] :
    ∀ {a b c : List Γ}, List.Lex (· < ·) a b → List.Lex (· < ·) b c → List.Lex (· < ·) a c
  | [], _, _, h1, h2 => by
    cases h1
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    cases h1 with
    | rel hxy =>
      cases h2 with
      | rel hyz => exact List.Lex.rel (lt_trans hxy hyz)
      | cons _ => exact List.Lex.rel hxy
    | cons hxs =>
      cases h2 with
      | rel hyz => exact List.Lex.rel hyz
      | cons hys => exact List.Lex.cons (list_lex_trans hxs hys)

/-- Strict length-lexicographic order on finite words over a linearly ordered alphabet `Γ`. -/
private def llLT {Γ : Type} [LinearOrder Γ] (u v : List Γ) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ List.Lex (· < ·) u v)

private theorem llLT_wf {Γ : Type} [LinearOrder Γ] [Finite Γ] : WellFounded (@llLT Γ _) := by
  have hacc : ∀ n : ℕ, ∀ u : List Γ, u.length = n → Acc llLT u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hlen_wf : WellFounded (fun a b : { u : List Γ // u.length = n } =>
          List.Lex (· < ·) a.1 b.1) := by
        have hfin : Finite { u : List Γ // u.length = n } :=
          Finite.of_equiv (Fin n → Γ)
            ⟨fun f => ⟨List.ofFn f, List.length_ofFn⟩,
             fun u i => u.1[i.1]'(u.2.symm ▸ i.2),
             fun f => by funext i; simp,
             fun ⟨u, hu⟩ => Subtype.ext (by apply List.ext_getElem <;> simp [hu])⟩
        have : Finite { u : List Γ // u.length = n } := hfin
        have : IsStrictOrder { u : List Γ // u.length = n }
            (fun a b => List.Lex (· < ·) a.1 b.1) :=
          { irrefl := fun a h => list_lex_irrefl a.1 h
            trans := fun _ _ _ h1 h2 => list_lex_trans h1 h2 }
        exact Finite.wellFounded_of_trans_of_irrefl _
      suffices hsub_all : ∀ x : { u : List Γ // u.length = n }, Acc llLT x.1 by
        intro u hu; exact hsub_all ⟨u, hu⟩
      intro x
      induction hlen_wf.apply x with
      | intro x _ ihx =>
        refine Acc.intro x.1 fun y hy => ?_
        rcases hy with hlt | ⟨heq, hlex⟩
        · exact ih y.length (x.2 ▸ hlt) y rfl
        · exact ihx ⟨y, heq.trans x.2⟩ hlex
  exact ⟨fun u => hacc u.length u rfl⟩

private theorem llLT_isAutomatic {Γ : Type} [LinearOrder Γ] : IsAutomaticBinRel (@llLT Γ _) := by
  classical
  -- States: 0 = eq so far, 1 = same-len & u < v, 2 = same-len & u > v,
  --         3 = u ended first (|u| < |v|), 4 = v ended first or dead
  let d : DA.FinAcc (Fin 5) (Option Γ × Option Γ) :=
    { tr := fun s p =>
        match s.1, p with
        | 0, (some a, some b) => if a = b then 0 else if a < b then 1 else 2
        | 0, (none, some _) => 3
        | 1, (some _, some _) => 1
        | 1, (none, some _) => 3
        | 2, (some _, some _) => 2
        | 2, (none, some _) => 3
        | 3, (none, some _) => 3
        | _, _ => 4
      start := 0
      accept := {1, 3} }
  have htr_dead : ∀ w : List (Option Γ × Option Γ), d.mtr 4 w = 4 := fun w => by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w p ih => rw [FLTS.mtr_concat_eq, ih]; rfl
  have hmtr_eqlen : ∀ (u v : List Γ), u.length = v.length →
      d.mtr 0 (padConvolve u v) =
        if u = v then 0 else if List.Lex (· < ·) u v then 1 else 2 := by
    intro u
    induction u with
    | nil =>
      intro v hv
      cases v with
      | nil => simp [d]
      | cons _ _ => simp at hv
    | cons a u ih =>
      intro v hv
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.length_cons, Nat.succ.injEq] at hv
        simp only [padConvolve_cons_cons, flts_mtr_cons]
        have hstep1 : ∀ (q : Fin 5), (q = 1 ∨ q = 2) → ∀ u' v' : List Γ,
            u'.length = v'.length → d.mtr q (padConvolve u' v') = q := by
          intro q hq u'
          induction u' with
          | nil =>
            intro v' hv'; cases v' with
            | nil => simp
            | cons _ _ => simp at hv'
          | cons a' u' ih' =>
            intro v' hv'; cases v' with
            | nil => simp at hv'
            | cons b' v' =>
              simp only [List.length_cons, Nat.succ.injEq] at hv'
              simp only [padConvolve_cons_cons, flts_mtr_cons]
              have htrq : d.tr q (some a', some b') = q := by
                rcases hq with rfl | rfl
                · rfl
                · rfl
              rw [htrq]; exact ih' v' hv'
        rcases lt_trichotomy a b with hab | rfl | hba
        · have htr : d.tr 0 (some a, some b) = 1 := by
            change (if a = b then 0 else if a < b then 1 else 2) = 1
            simp [ne_of_lt hab, hab]
          rw [htr, hstep1 1 (Or.inl rfl) u v hv]
          have hne : a :: u ≠ b :: v := fun h => ne_of_lt hab (List.cons.inj h).1
          have hlex : List.Lex (· < ·) (a :: u) (b :: v) := List.Lex.rel hab
          simp [hne, hlex]
        · have htr : d.tr 0 (some a, some a) = 0 := by
            change (if a = a then 0 else if a < a then 1 else 2) = 0; simp
          rw [htr, ih v hv]
          have hlex_iff : List.Lex (· < ·) (a :: u) (a :: v) ↔ List.Lex (· < ·) u v := by
            constructor
            · intro h; cases h with
              | rel hlt => exact (lt_irrefl a hlt).elim
              | cons htl => exact htl
            · exact List.Lex.cons
          simp [hlex_iff]
        · have htr : d.tr 0 (some a, some b) = 2 := by
            change (if a = b then 0 else if a < b then 1 else 2) = 2
            simp [ne_of_gt hba, not_lt_of_gt hba]
          rw [htr, hstep1 2 (Or.inr rfl) u v hv]
          have hne : a :: u ≠ b :: v := fun h => ne_of_gt hba (List.cons.inj h).1
          have hnlex : ¬ List.Lex (· < ·) (a :: u) (b :: v) := by
            intro h; cases h with
            | rel hlt => exact not_lt_of_gt hba hlt
            | cons _ => exact lt_irrefl a hba
          simp [hne, hnlex]
  have hmtr_pad : ∀ u v : List Γ,
      d.mtr 0 (padConvolve u v) ∈ ({1, 3} : Set (Fin 5)) ↔ llLT u v := fun u v => by
    rcases lt_trichotomy u.length v.length with hlt | heq | hgt
    · rw [padConvolve_take_drop_right, FLTS.mtr_append_eq]
      have hlen : u.length = (v.take u.length).length := by simp; omega
      have hq : d.mtr 0 (padConvolve u (v.take u.length)) ∈ ({0, 1, 2} : Set (Fin 5)) := by
        rw [hmtr_eqlen u _ hlen]; split_ifs <;> simp
      have hdrop_ne : v.drop u.length ≠ [] := by
        rw [← List.length_pos_iff, List.length_drop]; omega
      cases hd : v.drop u.length with
      | nil => exact absurd hd hdrop_ne
      | cons b rest =>
        simp only [List.map_cons, flts_mtr_cons]
        have hto3 : d.tr (d.mtr 0 (padConvolve u (v.take u.length))) (none, some b) = 3 := by
          rcases hq with h | h | h <;> rw [h] <;> rfl
        have hstay3 : ∀ l : List Γ, d.mtr 3 (l.map fun c => (none, some c)) = 3 := fun l => by
          induction l with
          | nil => rfl
          | cons c l ih => rw [List.map_cons, flts_mtr_cons]; exact ih
        rw [hto3, hstay3]
        simp [llLT, hlt]
    · rw [hmtr_eqlen u v heq]
      dsimp only [llLT]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, lt_irrefl, false_or, true_and, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (list_lex_irrefl u)⟩
      · by_cases hlex : List.Lex (· < ·) u v
        · simp [huv, hlex, heq]
        · simp [huv, hlex, heq]
    · rw [padConvolve_take_drop_left, FLTS.mtr_append_eq]
      have hlen : (u.take v.length).length = v.length := by simp; omega
      have hq : d.mtr 0 (padConvolve (u.take v.length) v) ∈ ({0, 1, 2} : Set (Fin 5)) := by
        rw [hmtr_eqlen _ v hlen]; split_ifs <;> simp
      have hdrop_ne : u.drop v.length ≠ [] := by
        rw [← List.length_pos_iff, List.length_drop]; omega
      cases hd : u.drop v.length with
      | nil => exact absurd hd hdrop_ne
      | cons a rest =>
        simp only [List.map_cons, flts_mtr_cons]
        have hto4 : d.tr (d.mtr 0 (padConvolve (u.take v.length) v)) (some a, none) = 4 := by
          rcases hq with h | h | h <;> rw [h] <;> rfl
        rw [hto4, htr_dead]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, llLT,
          show ¬ u.length < v.length by omega, show u.length ≠ v.length by omega, false_and,
          or_self, iff_false]
        decide
  have htop := (isAutomaticBinRel_iff).mp (isAutomaticBinRel_prod
    (Language.IsRegular.top : (⊤ : Language Γ).IsRegular)
    (Language.IsRegular.top : (⊤ : Language Γ).IsRegular))
  have hd_reg : (Acceptor.language d).IsRegular :=
    Language.IsRegular.iff_dfa.mpr ⟨Fin 5, inferInstance, d, rfl⟩
  rw [isAutomaticBinRel_iff]
  have hEq : ({ w | ∃ u v, llLT u v ∧ w = padConvolve u v } : Language (Option Γ × Option Γ)) =
      { w | ∃ u v, (u ∈ (⊤ : Language Γ) ∧ v ∈ (⊤ : Language Γ)) ∧ w = padConvolve u v } ⊓
        Acceptor.language d := by
    ext w
    change (∃ u v, llLT u v ∧ w = padConvolve u v) ↔
      (∃ u v, (True ∧ True) ∧ w = padConvolve u v) ∧ w ∈ Acceptor.language d
    constructor
    · rintro ⟨u, v, hll, rfl⟩
      exact ⟨⟨u, v, ⟨trivial, trivial⟩, rfl⟩, (hmtr_pad u v).mpr hll⟩
    · rintro ⟨⟨u, v, _, rfl⟩, hmem⟩
      exact ⟨u, v, (hmtr_pad u v).mp hmem, rfl⟩
  rw [hEq]; exact htop.inf hd_reg

/-- Injectivize any automatic presentation of a partial order over a finite alphabet. -/
private theorem automatic_partialOrder_injectivize {Γ : Type} [Finite Γ]
    {V : Type*} [PartialOrder V] (P : AutomaticPartialOrderPresentation Γ V) :
    ∃ (K' : Language Γ) (hsub : K' ≤ P.dom), K'.IsRegular ∧
      (∀ u (hu : u ∈ K') v (hv : v ∈ K'), P.map u (hsub hu) = P.map v (hsub hv) → u = v) ∧
      (∀ v : V, ∃ (u : List Γ) (hu : u ∈ K'), P.map u (hsub hu) = v) := by
  classical
  obtain ⟨nΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin Γ
  let : LinearOrder Γ := LinearOrder.lift' eΓ eΓ.injective
  have hR : IsAutomaticBinRel (fun u v =>
      (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu = P.map v hv) ∧ llLT u v) :=
    P.eq_automatic.and llLT_isAutomatic
  have hproj : Language.IsRegular ({ v : List Γ |
      ∃ u : List Γ, (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu = P.map v hv) ∧
        llLT u v } : Language Γ) :=
    isAutomaticBinRel_proj_right hR
  let K' : Language Γ := P.dom ⊓
    ({ v : List Γ | ∃ u : List Γ,
      (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu = P.map v hv) ∧ llLT u v } :
      Language Γ)ᶜ
  refine ⟨K', inf_le_left, P.dom_regular.inf hproj.compl, ?_, ?_⟩
  · intro u hu v hv hmap
    by_contra hne
    have htrich : llLT u v ∨ llLT v u := by
      rcases lt_trichotomy u.length v.length with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · have hlex_tot : ∀ u v : List Γ, u.length = v.length → u ≠ v →
            List.Lex (· < ·) u v ∨ List.Lex (· < ·) v u := by
          intro u
          induction u with
          | nil =>
            intro v hv hne'
            cases v with
            | nil => exact absurd rfl hne'
            | cons _ _ => simp at hv
          | cons a u ih =>
            intro v hv hne'
            cases v with
            | nil => simp at hv
            | cons b v =>
              simp only [List.length_cons, Nat.succ.injEq] at hv
              rcases lt_trichotomy a b with hab | rfl | hba
              · exact Or.inl (List.Lex.rel hab)
              · have huv : u ≠ v := fun h => hne' (by rw [h])
                rcases ih v hv huv with h1 | h2
                · exact Or.inl (List.Lex.cons h1)
                · exact Or.inr (List.Lex.cons h2)
              · exact Or.inr (List.Lex.rel hba)
        rcases hlex_tot u v heq hne with h1 | h2
        · exact Or.inl (Or.inr ⟨heq, h1⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
      · exact Or.inr (Or.inl hgt)
    rcases htrich with huv | hvu
    · exact hv.2 ⟨u, ⟨hu.1, hv.1, hmap⟩, huv⟩
    · exact hu.2 ⟨v, ⟨hv.1, hu.1, hmap.symm⟩, hvu⟩
  · intro v
    have hex : ({ u : List Γ | ∃ hu : u ∈ P.dom, P.map u hu = v }).Nonempty := by
      obtain ⟨u, hu, hm⟩ := P.map_surjective v; exact ⟨u, hu, hm⟩
    let u₀ := llLT_wf.min _ hex
    have hu₀_mem : ∃ hu : u₀ ∈ P.dom, P.map u₀ hu = v := llLT_wf.min_mem _ hex
    obtain ⟨hu₀_dom, hu₀_map⟩ := hu₀_mem
    refine ⟨u₀, ⟨hu₀_dom, ?_⟩, hu₀_map⟩
    rintro ⟨u, ⟨hu_dom, _, hmap⟩, hlt⟩
    exact llLT_wf.not_lt_min { w : List Γ | ∃ hw : w ∈ P.dom, P.map w hw = v }
      ⟨hu_dom, hmap.trans hu₀_map⟩ hlt

/-- Every automatic ordinal satisfies `α < ω ^ ω` (Delhommé 2004). -/
theorem isAutomatic_ordinal_lt_omega_pow_omega {α : Ordinal.{0}}
    (hα : IsAutomaticPartialOrder α.ToType) :
    α < Ordinal.omega0.{0} ^ Ordinal.omega0.{0} := by
  classical
  by_contra hnot
  have hge : Ordinal.omega0.{0} ^ Ordinal.omega0.{0} ≤ α := le_of_not_gt hnot
  obtain ⟨Γ, hfinΓ, ⟨P⟩⟩ := isAutomaticPartialOrder_iff.mp hα
  obtain ⟨K', hK'_sub, hK'_reg, hK'_inj, hK'_surj⟩ := automatic_partialOrder_injectivize P
  have hα_pos : (0 : Ordinal.{0}) < Ordinal.type (α := α.ToType) LT.lt := by
    rw [Ordinal.type_toType]
    exact lt_of_lt_of_le (Ordinal.opow_pos _ Ordinal.omega0_pos) hge
  let fallback : α.ToType := Ordinal.enum LT.lt ⟨0, hα_pos⟩
  let mapP : List Γ → α.ToType := fun u => if h : u ∈ P.dom then P.map u h else fallback
  have hmapP_eq : ∀ (u : List Γ) (hu : u ∈ P.dom), mapP u = P.map u hu := fun u hu => by
    simp only [mapP, hu, ↓reduceDIte]
  have hK'_eq : IsAutomaticBinRel (fun u v => u ∈ K' ∧ v ∈ K' ∧ mapP u = mapP v) := by
    have hEq : (fun u v => u ∈ K' ∧ v ∈ K' ∧ mapP u = mapP v) =
        (fun u v => (u ∈ K' ∧ v ∈ K') ∧
          (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu = P.map v hv)) := by
      funext u v; apply propext
      constructor
      · rintro ⟨hu, hv, hm⟩
        exact ⟨⟨hu, hv⟩, hK'_sub hu, hK'_sub hv,
          by rwa [hmapP_eq u (hK'_sub hu), hmapP_eq v (hK'_sub hv)] at hm⟩
      · rintro ⟨⟨hu, hv⟩, hu', hv', hm⟩
        exact ⟨hu, hv, by rw [hmapP_eq u hu', hmapP_eq v hv']; exact hm⟩
    rw [hEq]; exact (isAutomaticBinRel_prod hK'_reg hK'_reg).and P.eq_automatic
  have hK'_le : IsAutomaticBinRel (fun u v => u ∈ K' ∧ v ∈ K' ∧ mapP u ≤ mapP v) := by
    have hEq : (fun u v => u ∈ K' ∧ v ∈ K' ∧ mapP u ≤ mapP v) =
        (fun u v => (u ∈ K' ∧ v ∈ K') ∧
          (∃ (hu : u ∈ P.dom) (hv : v ∈ P.dom), P.map u hu ≤ P.map v hv)) := by
      funext u v; apply propext
      constructor
      · rintro ⟨hu, hv, hm⟩
        exact ⟨⟨hu, hv⟩, hK'_sub hu, hK'_sub hv,
          by rwa [hmapP_eq u (hK'_sub hu), hmapP_eq v (hK'_sub hv)] at hm⟩
      · rintro ⟨⟨hu, hv⟩, hu', hv', hm⟩
        exact ⟨hu, hv, by rw [hmapP_eq u hu', hmapP_eq v hv']; exact hm⟩
    rw [hEq]; exact (isAutomaticBinRel_prod hK'_reg hK'_reg).and P.le_automatic
  have hK'_lt : IsAutomaticBinRel (fun u v => u ∈ K' ∧ v ∈ K' ∧ mapP u < mapP v) := by
    have hEq : (fun u v => u ∈ K' ∧ v ∈ K' ∧ mapP u < mapP v) =
        (fun u v => (u ∈ K' ∧ v ∈ K' ∧ mapP u ≤ mapP v) ∧
          ¬ (u ∈ K' ∧ v ∈ K' ∧ mapP u = mapP v)) := by
      funext u v; apply propext
      exact ⟨fun ⟨hu, hv, hlt⟩ => ⟨⟨hu, hv, le_of_lt hlt⟩, fun h => ne_of_lt hlt h.2.2⟩,
             fun ⟨⟨hu, hv, hle⟩, hneq⟩ =>
               ⟨hu, hv, lt_of_le_of_ne hle fun h => hneq ⟨hu, hv, h⟩⟩⟩
    rw [hEq]; exact hK'_le.diff hK'_eq
  obtain ⟨QK, hfinQK, DK, hDK⟩ := Language.IsRegular.iff_dfa.mp hK'_reg
  obtain ⟨Qlt, hfinQlt, Dlt, hDlt⟩ :=
    Language.IsRegular.iff_dfa.mp ((isAutomaticBinRel_iff).mp hK'_lt)
  obtain ⟨Qle, hfinQle, Dle, hDle⟩ :=
    Language.IsRegular.iff_dfa.mp ((isAutomaticBinRel_iff).mp hK'_le)
  have hDlt_iff : ∀ u v : List Γ, Dlt.mtr Dlt.start (padConvolve u v) ∈ Dlt.accept ↔
      u ∈ K' ∧ v ∈ K' ∧ mapP u < mapP v := fun u v => by
    have h1 : padConvolve u v ∈ Acceptor.language Dlt ↔
        ∃ u' v', (u' ∈ K' ∧ v' ∈ K' ∧ mapP u' < mapP v') ∧
          padConvolve u v = padConvolve u' v' := by rw [hDlt]; rfl
    change padConvolve u v ∈ Acceptor.language Dlt ↔ _
    rw [h1]
    exact ⟨fun ⟨_, _, hr, hEq⟩ => by obtain ⟨rfl, rfl⟩ := padConvolve_injective hEq; exact hr,
           fun hr => ⟨u, v, hr, rfl⟩⟩
  have hDle_iff : ∀ u v : List Γ, Dle.mtr Dle.start (padConvolve u v) ∈ Dle.accept ↔
      u ∈ K' ∧ v ∈ K' ∧ mapP u ≤ mapP v := fun u v => by
    have h1 : padConvolve u v ∈ Acceptor.language Dle ↔
        ∃ u' v', (u' ∈ K' ∧ v' ∈ K' ∧ mapP u' ≤ mapP v') ∧
          padConvolve u v = padConvolve u' v' := by rw [hDle]; rfl
    change padConvolve u v ∈ Acceptor.language Dle ↔ _
    rw [h1]
    exact ⟨fun ⟨_, _, hr, hEq⟩ => by obtain ⟨rfl, rfl⟩ := padConvolve_injective hEq; exact hr,
           fun hr => ⟨u, v, hr, rfl⟩⟩
  have : Fintype (QK × Qlt × Qle) := Fintype.ofFinite _
  let M : ℕ := Fintype.card (QK × Qlt × Qle)
  let rep : α.ToType → List Γ := fun v => (hK'_surj v).choose
  have hrep_mem : ∀ v : α.ToType, rep v ∈ K' := fun v => (hK'_surj v).choose_spec.choose
  have hrep_map : ∀ v : α.ToType, mapP (rep v) = v := fun v => by
    rw [hmapP_eq _ (hK'_sub (hrep_mem v))]
    exact (hK'_surj v).choose_spec.choose_spec
  have hrep_eq : ∀ u ∈ K', rep (mapP u) = u := fun u hu => by
    apply hK'_inj (rep (mapP u)) (hrep_mem (mapP u)) u hu
    rw [← hmapP_eq _ (hK'_sub (hrep_mem (mapP u))), ← hmapP_eq u (hK'_sub hu)]
    exact hrep_map (mapP u)
  -- For each `k : Fin (M + 1)`, find a prefix `w_k` of length `|rep a_k|` whose cone `B_k`
  -- inside `Iio a_k` has order type `ω ^ (k + 1)`.
  have hpow_lt : ∀ k : ℕ,
      Ordinal.omega0.{0} ^ ((k + 1 : ℕ) : Ordinal.{0}) <
        Ordinal.type (α := α.ToType) LT.lt := fun k => by
    rw [Ordinal.type_toType]
    have hlt_w : Ordinal.omega0.{0} ^ ((k + 1 : ℕ) : Ordinal.{0}) <
        Ordinal.omega0.{0} ^ Ordinal.omega0.{0} :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
        (Ordinal.lt_omega0.mpr ⟨k + 1, rfl⟩)
    exact lt_of_lt_of_le hlt_w hge
  let a : Fin (M + 1) → α.ToType := fun k =>
    Ordinal.enum LT.lt ⟨Ordinal.omega0.{0} ^ ((k.1 + 1 : ℕ) : Ordinal.{0}), hpow_lt k.1⟩
  have htype_Iio : ∀ k : Fin (M + 1),
      Ordinal.type (α := Set.Iio (a k)) LT.lt =
        Ordinal.omega0.{0} ^ ((k.1 + 1 : ℕ) : Ordinal.{0}) := fun k => by
    rw [Ordinal.type_Iio_lt (a k), Ordinal.typein_enum]
  have hex_pref : ∀ k : Fin (M + 1), ∃ w : List Γ, w.length = (rep (a k)).length ∧
      Ordinal.type (α := ({ v : α.ToType | v < a k ∧ w <+: rep v } : Set α.ToType)) LT.lt =
        Ordinal.omega0.{0} ^ ((k.1 + 1 : ℕ) : Ordinal.{0}) := by
    intro k
    let xk : List Γ := rep (a k)
    obtain ⟨rIso⟩ := Ordinal.type_eq.mp ((Ordinal.type_toType _).trans (htype_Iio k).symm)
    obtain ⟨eLex⟩ := omegaPow_toType_orderIso_lexFin (k.1 + 1)
    let eIio : Lex (Fin (k.1 + 1) → ℕ) ≃o Set.Iio (a k) :=
      eLex.symm.trans (OrderIso.ofRelIsoLT rIso)
    let color : Lex (Fin (k.1 + 1) → ℕ) → Option (Fin xk.length → Γ) := fun z =>
      let u := rep (eIio z).1
      if h : xk.length ≤ u.length then some (fun i => u[i.1]'(lt_of_lt_of_le i.2 h)) else none
    obtain ⟨piece, g, hg_col⟩ := lexFin_indivisible (k.1 + 1) color
    cases piece with
    | none =>
      exfalso
      -- Every `z` has `(rep (eIio (g z)).1).length < xk.length`, contradicting infinitude!
      have hfin_short : ({ u : List Γ | u.length < xk.length }).Finite := by
        have hEq : { u : List Γ | u.length < xk.length } =
            ⋃ r : Fin xk.length, Set.range (fun f : Fin r.1 → Γ => List.ofFn f) := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
          constructor
          · intro hlt
            refine ⟨⟨u.length, hlt⟩, fun i => u[i.1]'i.2, ?_⟩
            apply List.ext_getElem <;> simp
          · rintro ⟨r, f, rfl⟩; simp [r.2]
        rw [hEq]
        exact Set.finite_iUnion fun r => Set.finite_range _
      let emb : ℕ → { u : List Γ // u.length < xk.length } := fun t =>
        let z : Lex (Fin (k.1 + 1) → ℕ) := toLex (fun _ => t)
        ⟨rep (eIio (g z)).1, by
          have hc := hg_col z
          dsimp only [color] at hc
          by_contra hge'; push Not at hge'
          simp only [hge', ↓reduceDIte] at hc; exact Option.some_ne_none _ hc⟩
      have hemb_inj : Function.Injective emb := fun t₁ t₂ hEq => by
        have h1 : rep (eIio (g (toLex (fun _ => t₁)))).1 =
            rep (eIio (g (toLex (fun _ => t₂)))).1 := congrArg Subtype.val hEq
        have h2 : (eIio (g (toLex (fun _ => t₁)))).1 = (eIio (g (toLex (fun _ => t₂)))).1 := by
          rw [← hrep_map (eIio (g (toLex (fun _ => t₁)))).1,
              ← hrep_map (eIio (g (toLex (fun _ => t₂)))).1, h1]
        have h3 : (toLex (fun _ : Fin (k.1 + 1) => t₁) : Lex (Fin (k.1 + 1) → ℕ)) =
            toLex (fun _ => t₂) := g.injective (eIio.injective (Subtype.ext h2))
        exact congrFun (congrArg ofLex h3) ⟨0, Nat.succ_pos k.1⟩
      have : Finite { u : List Γ // u.length < xk.length } := hfin_short.to_subtype
      have : Finite ℕ := Finite.of_injective emb hemb_inj
      exact not_finite ℕ
    | some p =>
      let w : List Γ := List.ofFn p
      have hw_len : w.length = xk.length := List.length_ofFn
      refine ⟨w, hw_len, le_antisymm ?_ ?_⟩
      · -- `typeLT B_k ≤ typeLT (Iio (a k)) = ω ^ (k + 1)`
        rw [← htype_Iio k]
        exact Ordinal.type_le_iff'.mpr ⟨⟨⟨fun v => ⟨v.1, v.2.1⟩,
          fun _ _ h => Subtype.ext (congrArg (Subtype.val : Set.Iio (a k) → α.ToType) h)⟩,
          Iff.rfl⟩⟩
      · -- `ω ^ (k + 1) ≤ typeLT B_k` via `eIio ∘ g ∘ eLex`
        have hg_in : ∀ z : Lex (Fin (k.1 + 1) → ℕ),
            (eIio (g z)).1 ∈ ({ v : α.ToType | v < a k ∧ w <+: rep v } : Set α.ToType) := by
          intro z
          refine ⟨(eIio (g z)).2, ?_⟩
          have hc := hg_col z
          dsimp only [color] at hc
          by_cases hle : xk.length ≤ (rep (eIio (g z)).1).length
          · simp only [hle, ↓reduceDIte] at hc
            have hp_eq := Option.some.inj hc
            refine ⟨(rep (eIio (g z)).1).drop xk.length, ?_⟩
            have htake : (rep (eIio (g z)).1).take xk.length = w := by
              apply List.ext_getElem
              · simp [hw_len, hle]
              · intro i hi1 hi2
                rw [List.getElem_take]
                have hp_i := congrFun hp_eq ⟨i, by rw [hw_len] at hi2; exact hi2⟩
                dsimp only [w]
                rw [List.getElem_ofFn, ← hp_i]
            rw [← htake, List.take_append_drop]
          · simp only [hle, ↓reduceDIte] at hc; exact absurd hc (Option.some_ne_none _).symm
        let emb : (Ordinal.omega0.{0} ^ ((k.1 + 1 : ℕ) : Ordinal.{0})).ToType →
            ({ v : α.ToType | v < a k ∧ w <+: rep v } : Set α.ToType) := fun t =>
          ⟨(eIio (g (eLex t))).1, hg_in (eLex t)⟩
        have hemb_rel : ∀ t₁ t₂, emb t₁ < emb t₂ ↔ t₁ < t₂ := fun t₁ t₂ => by
          change (eIio (g (eLex t₁))).1 < (eIio (g (eLex t₂))).1 ↔ t₁ < t₂
          have h1 : (eIio (g (eLex t₁))).1 < (eIio (g (eLex t₂))).1 ↔
              eIio (g (eLex t₁)) < eIio (g (eLex t₂)) := Iff.rfl
          rw [h1, eIio.lt_iff_lt, g.lt_iff_lt, eLex.lt_iff_lt]
        have hemb_inj : Function.Injective emb := fun t₁ t₂ h => by
          rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
          · exact absurd ((hemb_rel t₁ t₂).mpr hlt) (by rw [h]; exact lt_irrefl _)
          · rfl
          · exact absurd ((hemb_rel t₂ t₁).mpr hgt) (by rw [h]; exact lt_irrefl _)
        rw [← Ordinal.type_toType (Ordinal.omega0.{0} ^ ((k.1 + 1 : ℕ) : Ordinal.{0}))]
        exact Ordinal.type_le_iff'.mpr ⟨⟨⟨emb, hemb_inj⟩, fun {t₁ t₂} => hemb_rel t₁ t₂⟩⟩
  choose w hw_len hw_type using hex_pref
  -- Pigeonhole on DFA state triples `(DK(w_k), Dlt(w_k ⊗ x_k), Dle(w_k ⊗ w_k))`
  let sig : Fin (M + 1) → QK × Qlt × Qle := fun k =>
    (DK.mtr DK.start (w k),
     Dlt.mtr Dlt.start (padConvolve (w k) (rep (a k))),
     Dle.mtr Dle.start (padConvolve (w k) (w k)))
  have hcard_lt : Fintype.card (QK × Qlt × Qle) < Fintype.card (Fin (M + 1)) := by
    simp [M]
  obtain ⟨k₁, k₂, hk_ne, hsig_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hcard_lt
  have hDK_eq : DK.mtr DK.start (w k₁) = DK.mtr DK.start (w k₂) := congrArg Prod.fst hsig_eq
  have hDlt_eq : Dlt.mtr Dlt.start (padConvolve (w k₁) (rep (a k₁))) =
      Dlt.mtr Dlt.start (padConvolve (w k₂) (rep (a k₂))) :=
    congrArg (fun p => p.2.1) hsig_eq
  have hDle_eq : Dle.mtr Dle.start (padConvolve (w k₁) (w k₁)) =
      Dle.mtr Dle.start (padConvolve (w k₂) (w k₂)) :=
    congrArg (fun p => p.2.2) hsig_eq
  -- Suffix invariance across `k₁` and `k₂`
  have hsuf_K : ∀ s : List Γ, w k₁ ++ s ∈ K' ↔ w k₂ ++ s ∈ K' := fun s => by
    rw [← hDK]
    change DK.mtr DK.start (w k₁ ++ s) ∈ DK.accept ↔ DK.mtr DK.start (w k₂ ++ s) ∈ DK.accept
    rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, hDK_eq]
  have hsuf_lt : ∀ s : List Γ,
      (w k₁ ++ s ∈ K' ∧ mapP (w k₁ ++ s) < a k₁) ↔
      (w k₂ ++ s ∈ K' ∧ mapP (w k₂ ++ s) < a k₂) := fun s => by
    have h1 := hDlt_iff (w k₁ ++ s) (rep (a k₁))
    have h2 := hDlt_iff (w k₂ ++ s) (rep (a k₂))
    rw [hrep_map (a k₁)] at h1
    rw [hrep_map (a k₂)] at h2
    have hpad1 : padConvolve (w k₁ ++ s) (rep (a k₁)) =
        padConvolve (w k₁) (rep (a k₁)) ++ padConvolve s [] := by
      have h := padConvolve_append_of_length_eq (hw_len k₁) s []
      rwa [List.append_nil] at h
    have hpad2 : padConvolve (w k₂ ++ s) (rep (a k₂)) =
        padConvolve (w k₂) (rep (a k₂)) ++ padConvolve s [] := by
      have h := padConvolve_append_of_length_eq (hw_len k₂) s []
      rwa [List.append_nil] at h
    have hacc_eq : Dlt.mtr Dlt.start (padConvolve (w k₁ ++ s) (rep (a k₁))) ∈ Dlt.accept ↔
        Dlt.mtr Dlt.start (padConvolve (w k₂ ++ s) (rep (a k₂))) ∈ Dlt.accept := by
      rw [hpad1, hpad2, FLTS.mtr_append_eq, FLTS.mtr_append_eq, hDlt_eq]
    rw [h1, h2] at hacc_eq
    constructor
    · rintro ⟨hmem, hlt⟩
      obtain ⟨h2a, _, h2c⟩ := hacc_eq.mp ⟨hmem, hrep_mem (a k₁), hlt⟩
      exact ⟨h2a, h2c⟩
    · rintro ⟨hmem, hlt⟩
      obtain ⟨h1a, _, h1c⟩ := hacc_eq.mpr ⟨hmem, hrep_mem (a k₂), hlt⟩
      exact ⟨h1a, h1c⟩
  have hsuf_le : ∀ s₁ s₂ : List Γ, w k₁ ++ s₁ ∈ K' → w k₁ ++ s₂ ∈ K' →
      (mapP (w k₁ ++ s₁) ≤ mapP (w k₁ ++ s₂) ↔ mapP (w k₂ ++ s₁) ≤ mapP (w k₂ ++ s₂)) := by
    intro s₁ s₂ hm1 hm2
    have h1 := hDle_iff (w k₁ ++ s₁) (w k₁ ++ s₂)
    have h2 := hDle_iff (w k₂ ++ s₁) (w k₂ ++ s₂)
    have hacc_eq : Dle.mtr Dle.start (padConvolve (w k₁ ++ s₁) (w k₁ ++ s₂)) ∈ Dle.accept ↔
        Dle.mtr Dle.start (padConvolve (w k₂ ++ s₁) (w k₂ ++ s₂)) ∈ Dle.accept := by
      rw [padConvolve_append_of_length_eq rfl s₁ s₂, padConvolve_append_of_length_eq rfl s₁ s₂,
        FLTS.mtr_append_eq, FLTS.mtr_append_eq, hDle_eq]
    rw [h1, h2] at hacc_eq
    have hm1' := (hsuf_K s₁).mp hm1
    have hm2' := (hsuf_K s₂).mp hm2
    exact ⟨fun h => (hacc_eq.mp ⟨hm1, hm2, h⟩).2.2, fun h => (hacc_eq.mpr ⟨hm1', hm2', h⟩).2.2⟩
  -- Build an order isomorphism `B_{k₁} ≃o B_{k₂}`
  let B₁ : Set α.ToType := { v | v < a k₁ ∧ w k₁ <+: rep v }
  let B₂ : Set α.ToType := { v | v < a k₂ ∧ w k₂ <+: rep v }
  have hrep_drop : ∀ (k : Fin (M + 1)) (v : α.ToType), w k <+: rep v →
      w k ++ (rep v).drop (w k).length = rep v := by
    rintro k v ⟨s, hs⟩
    rw [← hs, List.drop_left]
  let toB₂ : B₁ → B₂ := fun v =>
    let s := (rep v.1).drop (w k₁).length
    have hws : w k₁ ++ s = rep v.1 := hrep_drop k₁ v.1 v.2.2
    have h1 : w k₁ ++ s ∈ K' ∧ mapP (w k₁ ++ s) < a k₁ := by
      rw [hws, hrep_map]; exact ⟨hrep_mem v.1, v.2.1⟩
    have h2 := (hsuf_lt s).mp h1
    ⟨mapP (w k₂ ++ s), h2.2, by rw [hrep_eq _ h2.1]; exact List.prefix_append _ _⟩
  let toB₁ : B₂ → B₁ := fun v =>
    let s := (rep v.1).drop (w k₂).length
    have hws : w k₂ ++ s = rep v.1 := hrep_drop k₂ v.1 v.2.2
    have h2 : w k₂ ++ s ∈ K' ∧ mapP (w k₂ ++ s) < a k₂ := by
      rw [hws, hrep_map]; exact ⟨hrep_mem v.1, v.2.1⟩
    have h1 := (hsuf_lt s).mpr h2
    ⟨mapP (w k₁ ++ s), h1.2, by rw [hrep_eq _ h1.1]; exact List.prefix_append _ _⟩
  have hleft : Function.LeftInverse toB₁ toB₂ := fun v => by
    apply Subtype.ext
    dsimp only [toB₁, toB₂]
    set s := (rep v.1).drop (w k₁).length
    have hws : w k₁ ++ s = rep v.1 := hrep_drop k₁ v.1 v.2.2
    have h2mem : w k₂ ++ s ∈ K' := (hsuf_K s).mp (hws ▸ hrep_mem v.1)
    rw [hrep_eq _ h2mem, List.drop_left, hws, hrep_map]
  have hright : Function.RightInverse toB₁ toB₂ := fun v => by
    apply Subtype.ext
    dsimp only [toB₁, toB₂]
    set s := (rep v.1).drop (w k₂).length
    have hws : w k₂ ++ s = rep v.1 := hrep_drop k₂ v.1 v.2.2
    have h1mem : w k₁ ++ s ∈ K' := (hsuf_K s).mpr (hws ▸ hrep_mem v.1)
    rw [hrep_eq _ h1mem, List.drop_left, hws, hrep_map]
  have hmono : ∀ v₁ v₂ : B₁, toB₂ v₁ ≤ toB₂ v₂ ↔ v₁ ≤ v₂ := fun v₁ v₂ => by
    change mapP (w k₂ ++ (rep v₁.1).drop (w k₁).length) ≤
        mapP (w k₂ ++ (rep v₂.1).drop (w k₁).length) ↔ v₁.1 ≤ v₂.1
    have h1 : w k₁ ++ (rep v₁.1).drop (w k₁).length = rep v₁.1 := hrep_drop k₁ v₁.1 v₁.2.2
    have h2 : w k₁ ++ (rep v₂.1).drop (w k₁).length = rep v₂.1 := hrep_drop k₁ v₂.1 v₂.2.2
    have hm1 : w k₁ ++ (rep v₁.1).drop (w k₁).length ∈ K' := by rw [h1]; exact hrep_mem v₁.1
    have hm2 : w k₁ ++ (rep v₂.1).drop (w k₁).length ∈ K' := by rw [h2]; exact hrep_mem v₂.1
    rw [← hsuf_le _ _ hm1 hm2, h1, h2, hrep_map, hrep_map]
  let isoB : B₁ ≃o B₂ := ⟨⟨toB₂, toB₁, hleft, hright⟩, fun {v₁ v₂} => hmono v₁ v₂⟩
  have htype_eq : Ordinal.type (α := B₁) LT.lt = Ordinal.type (α := B₂) LT.lt :=
    Ordinal.type_eq.mpr ⟨isoB.toRelIsoLT⟩
  rw [hw_type k₁, hw_type k₂] at htype_eq
  have hnat_eq := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective htype_eq
  have hval_eq : k₁.1 + 1 = k₂.1 + 1 := Nat.cast_injective hnat_eq
  exact hk_ne (Fin.ext (by omega))

/-- Delhommé's characterization (`Del04`): an ordinal `α : Ordinal.{0}` is automatic if and only
if `α < ω ^ ω`. -/
theorem ordinal_isAutomatic_iff_lt_omega_pow_omega (α : Ordinal.{0}) :
    IsAutomaticPartialOrder α.ToType ↔ α < Ordinal.omega0.{0} ^ Ordinal.omega0.{0} :=
  ⟨isAutomatic_ordinal_lt_omega_pow_omega, lt_omega_pow_omega_isAutomatic⟩

end Papers.arxiv_0912_2625
