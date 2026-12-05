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
public import Papers.arxiv_0912_2625.LanguageClasses
public import Papers.arxiv_0912_2625.OmegaSemigroup
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Disjoint Language `N` and Homomorphic Images `H_{u,v,w}`

This module formalizes the concrete `ω`-language constructions from Section 2.1 of Kuske
(`arXiv:0912.2625`):

- `real_embed_omegaLex_fin2`: order embedding `(ℝ, ≤) ↪o ({0,1}^ω, ≤_lex)` and
  `inLambda_card_continuum` (`L ∈ Λ → |L| = 𝔠`).
- `onePlusZeroPlus`, `languageN`, and `lemma_almost_disjoint` (Lemma `L-almost-disjoint`).
- Definition `D-H` (`binaryHom`, `chiMap`, `languageH`) and Lemma `L-H` (`lemma_H`:
  `H_{u,v,w} ∈ co-ωerCF ∩ Λ`).
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Filter Set
open scoped Cardinal Language

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem fin2_lt_iff {a b : Fin 2} : a < b ↔ a = 0 ∧ b = 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-! ### Order embedding `(ℝ, ≤) ↪o ({0,1}^ω, ≤_lex)` -/

/-- Binary expansion bit `n` of a real number `t ∈ [0, 1)`. -/
private noncomputable def binBit (t : ℝ) (n : ℕ) : Fin 2 :=
  if ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ = 2 * ⌊(2 : ℝ) ^ n * t⌋₊ then 0 else 1

private theorem floor_two_pow_succ_bounds {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) :
    2 * ⌊(2 : ℝ) ^ n * t⌋₊ ≤ ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ ∧
    ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ ≤ 2 * ⌊(2 : ℝ) ^ n * t⌋₊ + 1 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ n * t := by positivity
  have h1 : (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * t := Nat.floor_le hpow
  have h2 : (2 : ℝ) ^ n * t < ⌊(2 : ℝ) ^ n * t⌋₊ + 1 := Nat.lt_floor_add_one _
  have heq : (2 : ℝ) ^ (n + 1) * t = 2 * ((2 : ℝ) ^ n * t) := by ring
  constructor
  · exact Nat.le_floor (by rw [heq]; push_cast; linarith)
  · have hlt : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ < 2 * ⌊(2 : ℝ) ^ n * t⌋₊ + 2 := by
      rw [Nat.floor_lt (by positivity), heq]
      push_cast
      linarith
    omega

/-- `(ℝ, ≤)` order-embeds into `({0,1}^ω, ≤_lex)` (used in Lemma `L-almost-disjoint`). -/
theorem real_embed_omegaLex_fin2 : Nonempty (ℝ ↪o OmegaLex (Fin 2)) := by
  let squash : ℝ → ℝ := fun r => (1 + r / (1 + |r|)) / 2
  have hsq_pos : ∀ r : ℝ, 0 < squash r := fun r => by
    have hden : 0 < 1 + |r| := by linarith [abs_nonneg r]
    have hgt : -1 < r / (1 + |r|) := by
      rw [lt_div_iff₀ hden]
      linarith [neg_abs_le r]
    dsimp only [squash]; linarith
  have hsq_lt_one : ∀ r : ℝ, squash r < 1 := fun r => by
    have hden : 0 < 1 + |r| := by linarith [abs_nonneg r]
    have hlt : r / (1 + |r|) < 1 := by
      rw [div_lt_iff₀ hden]
      linarith [le_abs_self r]
    dsimp only [squash]; linarith
  have hsq_strict : StrictMono squash := by
    intro r s hrs
    dsimp only [squash]
    have hr : 0 < 1 + |r| := by linarith [abs_nonneg r]
    have hs : 0 < 1 + |s| := by linarith [abs_nonneg s]
    suffices r / (1 + |r|) < s / (1 + |s|) by linarith
    rw [div_lt_div_iff₀ hr hs]
    rcases le_or_gt 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0, abs_of_nonneg (le_trans hr0 hrs.le)]; nlinarith
    · rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_neg hr0, abs_of_nonneg hs0]; nlinarith
      · rw [abs_of_neg hr0, abs_of_neg hs0]; nlinarith
  let emb : ℝ → OmegaLex (Fin 2) := fun r =>
    OmegaLex.mk (ωSequence.mk (binBit (squash r)))
  have hemb_strict : StrictMono emb := by
    intro r s hrs
    set t₁ := squash r
    set t₂ := squash s
    have ht12 : t₁ < t₂ := hsq_strict hrs
    have ht1_0 : 0 ≤ t₁ := (hsq_pos r).le
    have ht2_0 : 0 ≤ t₂ := (hsq_pos s).le
    have ht1_1 : t₁ < 1 := hsq_lt_one r
    have ht2_1 : t₂ < 1 := hsq_lt_one s
    have hdiff_pos : 0 < t₂ - t₁ := sub_pos.mpr ht12
    -- Find `N` where `⌊2^N t₁⌋₊ < ⌊2^N t₂⌋₊`
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t₂ - t₁))
    have h2N : (N : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast Nat.lt_two_pow_self (n := N)
    have hgt1 : 1 < (2 : ℝ) ^ N * (t₂ - t₁) := by
      have h1 : 1 / (t₂ - t₁) < (2 : ℝ) ^ N := lt_trans hN h2N
      rwa [div_lt_iff₀ hdiff_pos] at h1
    have hne_N : ⌊(2 : ℝ) ^ N * t₁⌋₊ ≠ ⌊(2 : ℝ) ^ N * t₂⌋₊ := by
      intro heq
      have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N * t₁)
      have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ N * t₂)
      rw [heq] at h1
      linarith
    have hex : ∃ m, ⌊(2 : ℝ) ^ m * t₁⌋₊ ≠ ⌊(2 : ℝ) ^ m * t₂⌋₊ := ⟨N, hne_N⟩
    let m := Nat.find hex
    have hm_ne : ⌊(2 : ℝ) ^ m * t₁⌋₊ ≠ ⌊(2 : ℝ) ^ m * t₂⌋₊ := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_ne
      simp [Nat.floor_eq_zero.mpr ht1_1, Nat.floor_eq_zero.mpr ht2_1] at hm_ne
    set n := m - 1
    have hmn : m = n + 1 := by omega
    have hle_eq : ∀ k ≤ n, ⌊(2 : ℝ) ^ k * t₁⌋₊ = ⌊(2 : ℝ) ^ k * t₂⌋₊ := fun k hk => by
      by_contra hne
      exact Nat.find_min hex (show k < m by omega) hne
    rw [OmegaLex.lt_iff]
    refine ⟨n, fun i hi => ?_, ?_⟩
    · change binBit t₁ i = binBit t₂ i
      simp only [binBit, hle_eq i (le_of_lt hi), hle_eq (i + 1) hi]
    · change binBit t₁ n < binBit t₂ n
      have hfn : ⌊(2 : ℝ) ^ n * t₁⌋₊ = ⌊(2 : ℝ) ^ n * t₂⌋₊ := hle_eq n le_rfl
      have hle_succ : ⌊(2 : ℝ) ^ (n + 1) * t₁⌋₊ ≤ ⌊(2 : ℝ) ^ (n + 1) * t₂⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht12.le (by positivity))
      have hlt_succ : ⌊(2 : ℝ) ^ (n + 1) * t₁⌋₊ < ⌊(2 : ℝ) ^ (n + 1) * t₂⌋₊ :=
        lt_of_le_of_ne hle_succ (by rwa [← hmn])
      have hb1 := floor_two_pow_succ_bounds ht1_0 n
      have hb2 := floor_two_pow_succ_bounds ht2_0 n
      rw [← hfn] at hb2
      have h1_eq : ⌊(2 : ℝ) ^ (n + 1) * t₁⌋₊ = 2 * ⌊(2 : ℝ) ^ n * t₁⌋₊ := by omega
      have h2_ne : ⌊(2 : ℝ) ^ (n + 1) * t₂⌋₊ ≠ 2 * ⌊(2 : ℝ) ^ n * t₂⌋₊ := by omega
      simp [binBit, h1_eq, h2_ne]
  exact ⟨OrderEmbedding.ofStrictMono emb hemb_strict⟩

/-- Every `ω`-language `L ∈ Λ` over a finite alphabet has cardinality `𝔠`. -/
theorem inLambda_card_continuum {Γ : Type} [Finite Γ] [LinearOrder Γ]
    {L : ωLanguage Γ} (hL : InLambda L) : #L.toSet = 𝔠 := by
  rw [inLambda_iff] at hL
  apply le_antisymm
  · have hsub : #L.toSet ≤ #(ωSequence Γ) := Cardinal.mk_le_of_injective Subtype.val_injective
    have hseq : #(ωSequence Γ) ≤ 𝔠 := by
      have hbij : (ωSequence Γ) ≃ (ℕ → Γ) := ⟨fun x n => x n, fun f => ωSequence.mk f,
        fun _ => rfl, fun _ => rfl⟩
      rw [Cardinal.mk_congr hbij, Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id,
        Cardinal.lift_id]
      have hΓ : #Γ ≤ 𝔠 := le_trans (Cardinal.lt_aleph0_of_finite Γ).le Cardinal.aleph0_le_continuum
      calc (#Γ) ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hΓ
        _ = 𝔠 := by
          rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
    exact le_trans hsub hseq
  · obtain ⟨e⟩ := hL
    have hinj : Function.Injective (fun r : ℝ => (⟨(e r).val.val, (e r).property⟩ : L.toSet)) := by
      intro r s hrs
      apply e.injective
      apply Subtype.ext
      exact OmegaLex.ext (congrArg Subtype.val hrs)
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective hinj

/-! ### The language `(1⁺0⁺)^ω` and the almost-disjoint language `N` (Lemma `L-almost-disjoint`) -/

/-- The finite-word language `1⁺ 0⁺ ⊆ {0, 1}*`. -/
def onePlusZeroPlus : Language (Fin 2) :=
  { w | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ w = List.replicate m 1 ++ List.replicate n 0 }

theorem mem_onePlusZeroPlus {w : List (Fin 2)} :
    w ∈ onePlusZeroPlus ↔
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ w = List.replicate m 1 ++ List.replicate n 0 :=
  Iff.rfl

theorem onePlusZeroPlus_regular : onePlusZeroPlus.IsRegular := by
  have hEq : onePlusZeroPlus =
      ({[1]} * KStar.kstar ({[1]} : Language (Fin 2))) *
      ({[0]} * KStar.kstar ({[0]} : Language (Fin 2))) := by
    ext w
    simp only [mem_onePlusZeroPlus, Language.mem_mul, Language.mem_kstar]
    have hkstar : ∀ (b : Fin 2) (u : List (Fin 2)),
        (∃ L : List (List (Fin 2)), u = L.flatten ∧ ∀ y ∈ L, y ∈ ({[b]} : Language (Fin 2))) ↔
        ∃ k : ℕ, u = List.replicate k b := by
      intro b u
      constructor
      · rintro ⟨L, rfl, hL⟩
        refine ⟨L.length, ?_⟩
        induction L with
        | nil => rfl
        | cons x xs ih =>
          have hx : x = [b] := hL x (List.mem_cons_self ..)
          rw [List.flatten_cons, hx, ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
          rfl
      · rintro ⟨k, rfl⟩
        refine ⟨List.replicate k [b], ?_, fun y hy => (List.mem_replicate.mp hy).2⟩
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ih,
            List.singleton_append]
    constructor
    · rintro ⟨m, n, hm, hn, rfl⟩
      refine ⟨List.replicate m 1, ⟨[1], rfl, List.replicate (m - 1) 1,
        (hkstar 1 _).mpr ⟨m - 1, rfl⟩, by
          cases m with
          | zero => omega
          | succ m => simp [List.replicate_succ]⟩,
        List.replicate n 0, ⟨[0], rfl, List.replicate (n - 1) 0,
        (hkstar 0 _).mpr ⟨n - 1, rfl⟩, by
          cases n with
          | zero => omega
          | succ n => simp [List.replicate_succ]⟩, rfl⟩
    · rintro ⟨u, ⟨u0, hu0, u', hu', rfl⟩, v, ⟨v0, hv0, v', hv', rfl⟩, rfl⟩
      have hu0' : u0 = [1] := hu0
      have hv0' : v0 = [0] := hv0
      subst hu0' hv0'
      obtain ⟨k₁, rfl⟩ := (hkstar 1 u').mp hu'
      obtain ⟨k₂, rfl⟩ := (hkstar 0 v').mp hv'
      exact ⟨k₁ + 1, k₂ + 1, Nat.succ_pos _, Nat.succ_pos _, by simp [List.replicate_succ]⟩
  rw [hEq]
  exact ((Cslib.Language.IsRegular.char 1).mul (Cslib.Language.IsRegular.char 1).kstar).mul
    ((Cslib.Language.IsRegular.char 0).mul (Cslib.Language.IsRegular.char 0).kstar)

/-- Characterization of `(1⁺0⁺)^ω`: starts with `1` and has infinitely many `1`s and `0`s. -/
theorem mem_omegaPow'_onePlusZeroPlus_iff {x : ωSequence (Fin 2)} :
    x ∈ omegaPow' onePlusZeroPlus ↔
      x 0 = 1 ∧ (∀ n, ∃ m ≥ n, x m = 1) ∧ (∀ n, ∃ m ≥ n, x m = 0) := by
  rw [mem_omegaPow']
  constructor
  · rintro ⟨f, hf_mono, hf0, hf_mem⟩
    refine ⟨?_, fun n => ?_, fun n => ?_⟩
    · obtain ⟨m, k, hm, _, heq⟩ := hf_mem 0
      have h0 : 0 < (x.extract (f 0) (f 1)).length := by
        rw [heq]; simp; omega
      have hget := congrArg (fun l => l[0]?) heq
      rw [List.getElem?_eq_getElem h0,
        ωSequence.get_extract (by rw [ωSequence.length_extract] at h0; omega),
        hf0, Nat.zero_add] at hget
      cases m with
      | zero => omega
      | succ m =>
        simp only [List.replicate_succ, List.cons_append, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        exact hget
    · obtain ⟨m, k, hm, _, heq⟩ := hf_mem n
      refine ⟨f n, hf_mono.id_le n, ?_⟩
      have h0 : 0 < (x.extract (f n) (f (n + 1))).length := by rw [heq]; simp; omega
      have hget := congrArg (fun l => l[0]?) heq
      rw [List.getElem?_eq_getElem h0,
        ωSequence.get_extract (by rw [ωSequence.length_extract] at h0; omega),
        Nat.add_zero] at hget
      cases m with
      | zero => omega
      | succ m =>
        simp only [List.replicate_succ, List.cons_append, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        exact hget
    · obtain ⟨m, k, hm, hk, heq⟩ := hf_mem n
      have hlt : m < (x.extract (f n) (f (n + 1))).length := by rw [heq]; simp; omega
      refine ⟨f n + m, le_trans (hf_mono.id_le n) (Nat.le_add_right _ _), ?_⟩
      have hget := congrArg (fun l => l[m]?) heq
      rw [List.getElem?_eq_getElem hlt,
        ωSequence.get_extract (by rw [ωSequence.length_extract] at hlt; omega),
        List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at hget
      cases k with
      | zero => omega
      | succ k =>
        simp only [List.replicate_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
        exact hget
  · rintro ⟨hx0, hinf1, hinf0⟩
    -- Build breakpoints `f m` where `x (f m) = 1`, each `[f m, f (m + 1))` is `1^+ 0^+`
    have hstep : ∀ a : ℕ, x a = 1 →
        ∃ b c : ℕ, a < b ∧ b < c ∧
          (∀ i, a ≤ i → i < b → x i = 1) ∧
          (∀ i, b ≤ i → i < c → x i = 0) ∧
          x c = 1 := by
      intro a ha
      have hex0 : ∃ j, a < j ∧ x j = 0 := by
        obtain ⟨j, hj, hxj⟩ := hinf0 (a + 1)
        exact ⟨j, by omega, hxj⟩
      let b := Nat.find hex0
      have hb_spec : a < b ∧ x b = 0 := Nat.find_spec hex0
      have hb_ones : ∀ i, a ≤ i → i < b → x i = 1 := by
        intro i hi1 hi2
        by_cases hia : i = a
        · exact hia ▸ ha
        · have hnot0 : x i ≠ 0 := fun h0 => Nat.find_min hex0 hi2 ⟨by omega, h0⟩
          rcases fin2_eq_zero_or_one (x i) with hx | hx
          · exact absurd hx hnot0
          · exact hx
      have hex1 : ∃ j, b < j ∧ x j = 1 := by
        obtain ⟨j, hj, hxj⟩ := hinf1 (b + 1)
        exact ⟨j, by omega, hxj⟩
      let c := Nat.find hex1
      have hc_spec : b < c ∧ x c = 1 := Nat.find_spec hex1
      have hc_zeros : ∀ i, b ≤ i → i < c → x i = 0 := by
        intro i hi1 hi2
        by_cases hib : i = b
        · exact hib ▸ hb_spec.2
        · have hnot1 : x i ≠ 1 := fun h1 => Nat.find_min hex1 hi2 ⟨by omega, h1⟩
          rcases fin2_eq_zero_or_one (x i) with hx | hx
          · exact hx
          · exact absurd hx hnot1
      exact ⟨b, c, hb_spec.1, hc_spec.1, hb_ones, hc_zeros, hc_spec.2⟩
    let pair : ℕ → { a : ℕ // x a = 1 } :=
      Nat.rec ⟨0, hx0⟩ fun _ prev =>
        ⟨(hstep prev.1 prev.2).choose_spec.choose,
          (hstep prev.1 prev.2).choose_spec.choose_spec.2.2.2.2⟩
    let f : ℕ → ℕ := fun m => (pair m).1
    have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun m => by
      have hs := (hstep (pair m).1 (pair m).2).choose_spec.choose_spec
      exact lt_trans hs.1 hs.2.1
    refine ⟨f, hf_mono, rfl, fun m => ?_⟩
    set b := (hstep (pair m).1 (pair m).2).choose
    have hs := (hstep (pair m).1 (pair m).2).choose_spec.choose_spec
    have hfm : f m = (pair m).1 := rfl
    have hfm1 : f (m + 1) = (hstep (pair m).1 (pair m).2).choose_spec.choose := rfl
    refine ⟨b - f m, f (m + 1) - b, by omega, by omega, ?_⟩
    apply List.ext_getElem
    · simp only [ωSequence.length_extract, List.length_append, List.length_replicate]
      omega
    · intro k hk1 hk2
      rw [ωSequence.length_extract] at hk1
      rw [ωSequence.get_extract hk1]
      by_cases hkb : k < b - f m
      · rw [List.getElem_append_left (by simp [hkb]), List.getElem_replicate]
        exact hs.2.2.1 (f m + k) (Nat.le_add_right _ _) (by omega)
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        exact hs.2.2.2.1 (f m + k) (by omega) (by omega)

/-- The almost-disjoint `ω`-language `N ⊆ {0, 1}^ω` from Section 2.1 of `arXiv:0912.2625`
(`main.tex:478-485`). -/
def languageN : ωLanguage (Fin 2) :=
  ωLanguage.ofSet { x : ωSequence (Fin 2) |
    x 0 = 1 ∧
    (∀ n, x n = 0 → x (2 * n + 1) = 0 ∧ x (2 * n + 2) = 0) ∧
    (∀ n, x n = 1 → (x (2 * n + 1) = 0 ∧ x (2 * n + 2) = 1) ∨
      (x (2 * n + 1) = 1 ∧ x (2 * n + 2) = 0)) }

theorem mem_languageN_iff {x : ωSequence (Fin 2)} :
    x ∈ languageN ↔
      x 0 = 1 ∧
      (∀ n, x n = 0 → x (2 * n + 1) = 0 ∧ x (2 * n + 2) = 0) ∧
      (∀ n, x n = 1 → (x (2 * n + 1) = 0 ∧ x (2 * n + 2) = 1) ∨
        (x (2 * n + 1) = 1 ∧ x (2 * n + 2) = 0)) :=
  Iff.rfl

/-- Tree invariant of `N`: at every depth `d`, the interval `[2^d - 1, 2^{d+1} - 2]` contains a
unique index `p` with `x p = 1`, which also implies Kuske's explicit `1 0^n {01, 10}` gap
condition `∀ n, x n = 1 → ∀ j, n < j → j ≤ 2 * n → x j = 0`. -/
private theorem languageN_level_unique {x : ωSequence (Fin 2)} (hx : x ∈ languageN) :
    ∀ d : ℕ, ∃! p : ℕ, 2 ^ d - 1 ≤ p ∧ p + 1 < 2 ^ (d + 1) ∧ x p = 1 := by
  obtain ⟨hx0, h0, h1⟩ := mem_languageN_iff.mp hx
  intro d
  induction d with
  | zero =>
    refine ⟨0, ⟨by norm_num, by norm_num, hx0⟩, fun p ⟨_, hp2, _⟩ => by omega⟩
  | succ d ih =>
    obtain ⟨p, ⟨hp1, hp2, hxp⟩, hp_uniq⟩ := ih
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hpow2 : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
    rcases h1 p hxp with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · refine ⟨2 * p + 2, ⟨by omega, by omega, hc2⟩, fun q ⟨hq1, hq2, hxq⟩ => ?_⟩
      set par := (q - 1) / 2
      have hpar_eq : q = 2 * par + 1 ∨ q = 2 * par + 2 := by omega
      have hpar_x : x par = 1 := by
        by_contra hne
        have hpar0 : x par = 0 := (fin2_eq_zero_or_one (x par)).resolve_right hne
        have ⟨hpa, hpb⟩ := h0 par hpar0
        rcases hpar_eq with hq | hq <;> simp [hq, hpa, hpb] at hxq
      have hpar_eq_p : par = p := hp_uniq par ⟨by omega, by omega, hpar_x⟩
      rw [hpar_eq_p] at hpar_eq
      rcases hpar_eq with hq | hq
      · simp [hq, hc1] at hxq
      · exact hq
    · refine ⟨2 * p + 1, ⟨by omega, by omega, hc1⟩, fun q ⟨hq1, hq2, hxq⟩ => ?_⟩
      set par := (q - 1) / 2
      have hpar_eq : q = 2 * par + 1 ∨ q = 2 * par + 2 := by omega
      have hpar_x : x par = 1 := by
        by_contra hne
        have hpar0 : x par = 0 := (fin2_eq_zero_or_one (x par)).resolve_right hne
        have ⟨hpa, hpb⟩ := h0 par hpar0
        rcases hpar_eq with hq | hq <;> simp [hq, hpa, hpb] at hxq
      have hpar_eq_p : par = p := hp_uniq par ⟨by omega, by omega, hpar_x⟩
      rw [hpar_eq_p] at hpar_eq
      rcases hpar_eq with hq | hq
      · exact hq
      · simp [hq, hc2] at hxq

/-- Explicit gap property from `main.tex:480`: if `x ∈ N` and `x n = 1`, then `x j = 0` for all
`n < j ≤ 2 * n`. -/
theorem languageN_gap_zero {x : ωSequence (Fin 2)} (hx : x ∈ languageN) {n j : ℕ}
    (hxn : x n = 1) (hj1 : n < j) (hj2 : j ≤ 2 * n) : x j = 0 := by
  set d := Nat.log 2 (n + 1)
  have hlog1 : 2 ^ d ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hlog2 : n + 1 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  obtain ⟨p, ⟨hp1, hp2, hxp⟩, hp_uniq⟩ := languageN_level_unique hx d
  have hnp : n = p := hp_uniq n ⟨by omega, hlog2, hxn⟩
  by_cases hjd : j + 1 < 2 ^ (d + 1)
  · by_contra hne
    have hxj : x j = 1 := (fin2_eq_zero_or_one (x j)).resolve_left hne
    have hjp := hp_uniq j ⟨by omega, hjd, hxj⟩
    omega
  · set par := (j - 1) / 2
    have hpar_eq : j = 2 * par + 1 ∨ j = 2 * par + 2 := by omega
    have hpar_lt : par < p := by omega
    have hpar_0 : x par = 0 := by
      by_contra hne
      have hpar1 : x par = 1 := (fin2_eq_zero_or_one (x par)).resolve_left hne
      have := hp_uniq par ⟨by omega, by omega, hpar1⟩
      omega
    have ⟨hpa, hpb⟩ := (mem_languageN_iff.mp hx).2.1 par hpar_0
    rcases hpar_eq with hj | hj <;> rw [hj] <;> assumption

/-- The complement prefix language `C = 0 ∪ ⋃_n {0,1}^n (0 {0,1}^n {01,10,11} ∪ 1 {0,1}^n {00,11})`
from `main.tex:506-508`. -/
private def langC : Language (Fin 2) :=
  { w | w = [0] ∨
    (∃ u v : List (Fin 2), u.length = v.length ∧
      ((w = u ++ [0] ++ v ++ [0, 1] ∨ w = u ++ [0] ++ v ++ [1, 0] ∨ w = u ++ [0] ++ v ++ [1, 1]) ∨
       (w = u ++ [1] ++ v ++ [0, 0] ∨ w = u ++ [1] ++ v ++ [1, 1]))) }

private theorem langC_isContextFree : langC.IsContextFree := by
  -- Nonterminals: `0 = S`, `1 = C0`, `2 = C1`
  let mkWrap : Fin 3 → Fin 2 → Fin 2 → ContextFreeRule (Fin 2) (Fin 3) :=
    fun nt a b => ⟨nt, [.terminal a, .nonterminal nt, .terminal b]⟩
  let rules : Finset (ContextFreeRule (Fin 2) (Fin 3)) :=
    { ⟨0, [.terminal 0]⟩,
      ⟨0, [.nonterminal 1, .terminal 0, .terminal 1]⟩,
      ⟨0, [.nonterminal 1, .terminal 1, .terminal 0]⟩,
      ⟨0, [.nonterminal 1, .terminal 1, .terminal 1]⟩,
      ⟨0, [.nonterminal 2, .terminal 0, .terminal 0]⟩,
      ⟨0, [.nonterminal 2, .terminal 1, .terminal 1]⟩,
      ⟨1, [.terminal 0]⟩,
      mkWrap 1 0 0, mkWrap 1 0 1, mkWrap 1 1 0, mkWrap 1 1 1,
      ⟨2, [.terminal 1]⟩,
      mkWrap 2 0 0, mkWrap 2 0 1, mkWrap 2 1 0, mkWrap 2 1 1 }
  let g : ContextFreeGrammar (Fin 2) := ⟨Fin 3, 0, rules⟩
  refine ⟨g, ?_⟩
  -- Helper characterization for `C0` (`1`) and `C1` (`2`)
  have hwrap_mem : ∀ (b : Fin 2) (a c : Fin 2),
      mkWrap (if b = 0 then 1 else 2) a c ∈ g.rules := by
    decide
  have hbase_mem : ∀ b : Fin 2,
      (⟨if b = 0 then 1 else 2, [.terminal b]⟩ : ContextFreeRule (Fin 2) (Fin 3)) ∈ g.rules := by
    decide
  have hC_bwd : ∀ (b : Fin 2) (u v : List (Fin 2)), u.length = v.length →
      g.Derives [.nonterminal (if b = 0 then 1 else 2)] ((u ++ [b] ++ v).map .terminal) := by
    intro b u
    induction u with
    | nil =>
      intro v hv
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero hv.symm
      subst hv0
      exact ContextFreeGrammar.Produces.single
        ⟨_, hbase_mem b, ContextFreeRule.Rewrites.input_output⟩
    | cons a u ih =>
      intro v hv
      cases v using List.reverseRecOn with
      | nil => simp at hv
      | append_singleton v' c =>
        have hv' : u.length = v'.length := by simp at hv; omega
        have hstep : g.Produces [.nonterminal (if b = 0 then 1 else 2)]
            [.terminal a, .nonterminal (if b = 0 then 1 else 2), .terminal c] :=
          ⟨mkWrap _ a c, hwrap_mem b a c, ContextFreeRule.Rewrites.input_output⟩
        have hmid := ((ih v' hv').append_left [.terminal a]).append_right [.terminal c]
        have hcomb := hstep.trans_derives hmid
        simpa [List.map_append, List.append_assoc] using hcomb
  have hC_fwd : ∀ (b : Fin 2) (sf : List (Symbol (Fin 2) (Fin 3))),
      g.Derives [.nonterminal (if b = 0 then 1 else 2)] sf →
      (∃ u v : List (Fin 2), u.length = v.length ∧
        sf = u.map .terminal ++ [.nonterminal (if b = 0 then 1 else 2)] ++ v.map .terminal) ∨
      (∃ u v : List (Fin 2), u.length = v.length ∧ sf = (u ++ [b] ++ v).map .terminal) := by
    intro b sf hder
    set nt : Fin 3 := if b = 0 then 1 else 2
    induction hder with
    | refl => exact Or.inl ⟨[], [], rfl, rfl⟩
    | tail _ hprod ih =>
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, hpq_u, hpq_v⟩ := hrw.exists_parts
      rcases ih with ⟨u, v, huv, hsf⟩ | ⟨u, v, _, hsf⟩
      · -- The unique nonterminal in `sf` is `nt` at position `u.length`
        have hlen : p.length = u.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hget := congrArg (fun l => l[p.length]?) (hsf.symm.trans hpq_u)
            rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
              List.getElem?_eq_getElem hlt] at hget
            rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
            simp at hget
          · have hget := congrArg (fun l => l[p.length]?) (hsf.symm.trans hpq_u)
            rw [List.getElem?_append_right (by simp; omega)] at hget
            rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
            simp only [Nat.sub_self] at hget
            have hmem : Symbol.nonterminal r.input ∈ v.map .terminal :=
              List.mem_of_getElem? hget
            simp at hmem
        have hp_eq : p = u.map .terminal := by
          have ht := congrArg (List.take u.length) (hsf.symm.trans hpq_u)
          rw [List.append_assoc, List.take_append_of_le_length (by simp),
            List.take_of_length_le (by simp)] at ht
          rw [List.append_assoc, List.take_append_of_le_length (by omega),
            ← hlen, List.take_of_length_le le_rfl] at ht
          exact ht.symm
        have htail_eq : [.nonterminal nt] ++ v.map .terminal =
            [.nonterminal r.input] ++ q := by
          have hd := congrArg (List.drop u.length) (hsf.symm.trans hpq_u)
          rw [List.append_assoc, List.drop_append_of_le_length (by simp),
            List.drop_of_length_le (by simp), List.nil_append] at hd
          rw [List.append_assoc, List.drop_append_of_le_length (by omega),
            ← hlen, List.drop_of_length_le le_rfl, List.nil_append] at hd
          exact hd
        simp only [List.singleton_append, List.cons.injEq, Symbol.nonterminal.injEq] at htail_eq
        rcases htail_eq with ⟨hrin, hq_eq⟩
        subst hp_eq
        rw [← hq_eq] at hpq_v
        have hr_cases : r = ⟨nt, [.terminal b]⟩ ∨ ∃ a c : Fin 2, r = mkWrap nt a c := by
          rcases fin2_eq_zero_or_one b with rfl | rfl
          · simp only [nt, ↓reduceIte] at hrin ⊢
            simp only [g, rules, Finset.mem_insert, Finset.mem_singleton, mkWrap] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd hrin (by decide) | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩
          · simp only [nt, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hrin ⊢
            simp only [g, rules, Finset.mem_insert, Finset.mem_singleton, mkWrap] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd hrin (by decide) | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩
        rcases hr_cases with rfl | ⟨a, c, rfl⟩
        · right
          refine ⟨u, v, huv, ?_⟩
          simpa [List.map_append] using hpq_v
        · left
          refine ⟨u ++ [a], c :: v, by simp [huv], ?_⟩
          simpa [mkWrap, List.map_append, List.append_assoc] using hpq_v
      · exfalso
        have hmem := hrw.nonterminal_input_mem
        rw [hsf] at hmem
        simp at hmem
  -- Helper: deriving `[.nonterminal nt, .terminal a, .terminal b]` to terminals
  have hC_tail_fwd : ∀ (b x y : Fin 2) (w : List (Fin 2)),
      g.Derives ([.nonterminal (if b = 0 then 1 else 2)] ++ [.terminal x, .terminal y])
        (w.map .terminal) →
      ∃ u v : List (Fin 2), u.length = v.length ∧ w = u ++ [b] ++ v ++ [x, y] := by
    intro b x y w hder
    have hsplit : ∀ sf,
        g.Derives ([.nonterminal (if b = 0 then 1 else 2)] ++ [.terminal x, .terminal y]) sf →
        ∃ s₀, g.Derives [.nonterminal (if b = 0 then 1 else 2)] s₀ ∧
          sf = s₀ ++ [.terminal x, .terminal y] := by
      intro sf hd
      induction hd with
      | refl => exact ⟨_, .refl _, rfl⟩
      | tail _ hprod ih =>
        obtain ⟨s₀, hs₀, rfl⟩ := ih
        obtain ⟨r, hr, hrw⟩ := hprod
        obtain ⟨p, q, hpq_u, hpq_v⟩ := hrw.exists_parts
        have hlen : p.length < s₀.length := by
          by_contra hge
          push Not at hge
          have hget := congrArg (fun l => l[p.length]?) hpq_u
          rw [List.getElem?_append_right hge] at hget
          rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
          simp only [Nat.sub_self] at hget
          have hmem : Symbol.nonterminal r.input ∈ ([.terminal x, .terminal y] :
              List (Symbol (Fin 2) (Fin 3))) := List.mem_of_getElem? hget
          simp at hmem
        have hq_suf : ∃ q₀, q = q₀ ++ [.terminal x, .terminal y] ∧
            s₀ = p ++ [.nonterminal r.input] ++ q₀ := by
          have hp1 : (p ++ [Symbol.nonterminal r.input]).length ≤ s₀.length := by simp; omega
          have htake := congrArg (List.take s₀.length) hpq_u
          rw [List.take_left, List.take_append, List.take_of_length_le hp1] at htake
          have hdrop := congrArg (List.drop s₀.length) hpq_u
          rw [List.drop_left, List.drop_append, List.drop_of_length_le hp1,
            List.nil_append] at hdrop
          have hq_eq :=
            (List.take_append_drop (s₀.length - (p ++ [Symbol.nonterminal r.input]).length) q).symm
          rw [← hdrop] at hq_eq
          exact ⟨_, hq_eq, htake⟩
        obtain ⟨q₀, hq_eq, hs₀_eq⟩ := hq_suf
        refine ⟨p ++ r.output ++ q₀, hs₀.trans_produces ⟨r, hr, by
          rw [hs₀_eq]; exact ContextFreeRule.rewrites_of_exists_parts r p q₀⟩, ?_⟩
        rw [hpq_v, hq_eq]
        simp [List.append_assoc]
    obtain ⟨s₀, hs₀, hsf⟩ := hsplit _ hder
    rcases hC_fwd b s₀ hs₀ with ⟨u, v, _, hs₀_eq⟩ | ⟨u, v, huv, hs₀_eq⟩
    · exfalso
      have hmem : Symbol.nonterminal (if b = 0 then 1 else 2) ∈
          w.map (Symbol.terminal : Fin 2 → Symbol (Fin 2) g.NT) := by
        rw [hsf]
        exact List.mem_append_left _ (by rw [hs₀_eq]; simp)
      simp at hmem
    · refine ⟨u, v, huv, ?_⟩
      have hmap : w.map (.terminal : Fin 2 → Symbol (Fin 2) (Fin 3)) =
          (u ++ [b] ++ v ++ [x, y]).map .terminal := by
        rw [hsf, hs₀_eq]
        simp [List.map_append]
      exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change g.Derives [.nonterminal 0] (w.map .terminal) ↔ w ∈ langC
  constructor
  · intro hder
    rcases hder.eq_or_head with heq | ⟨v, ⟨r, hr, hrw⟩, hder'⟩
    · have := congrArg (·.head?) heq
      cases w <;> simp at this
    · obtain ⟨p, q, hpq_u, hpq_v⟩ := hrw.exists_parts
      have hp0 : p = [] ∧ q = [] ∧ r.input = 0 := by
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hpq_u
          exact ⟨rfl, hpq_u.2.symm, hpq_u.1.symm⟩
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hpq_u
          have := congrArg List.length hpq_u.2
          simp at this
      rcases hp0 with ⟨rfl, rfl, hrin⟩
      simp only [List.nil_append, List.append_nil] at hpq_v
      subst hpq_v
      simp only [g, rules, Finset.mem_insert, Finset.mem_singleton, mkWrap] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · rcases hder'.eq_or_head with heq | ⟨_, ⟨_, _, hrw'⟩, _⟩
        · left
          have hmap : ([0] : List (Fin 2)).map (.terminal : Fin 2 → Symbol (Fin 2) (Fin 3)) =
              w.map .terminal := heq
          exact (List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap).symm
        · exfalso; have := hrw'.nonterminal_input_mem; simp at this
      · obtain ⟨u, v, huv, rfl⟩ := hC_tail_fwd 0 0 1 w hder'
        exact Or.inr ⟨u, v, huv, Or.inl (Or.inl rfl)⟩
      · obtain ⟨u, v, huv, rfl⟩ := hC_tail_fwd 0 1 0 w hder'
        exact Or.inr ⟨u, v, huv, Or.inl (Or.inr (Or.inl rfl))⟩
      · obtain ⟨u, v, huv, rfl⟩ := hC_tail_fwd 0 1 1 w hder'
        exact Or.inr ⟨u, v, huv, Or.inl (Or.inr (Or.inr rfl))⟩
      · obtain ⟨u, v, huv, rfl⟩ := hC_tail_fwd 1 0 0 w hder'
        exact Or.inr ⟨u, v, huv, Or.inr (Or.inl rfl)⟩
      · obtain ⟨u, v, huv, rfl⟩ := hC_tail_fwd 1 1 1 w hder'
        exact Or.inr ⟨u, v, huv, Or.inr (Or.inr rfl)⟩
      all_goals exact absurd hrin (by decide)
  · rintro (rfl | ⟨u, v, huv, (rfl | rfl | rfl) | (rfl | rfl)⟩)
    · exact ContextFreeGrammar.Produces.single
        ⟨⟨0, [.terminal 0]⟩, by decide, ContextFreeRule.Rewrites.input_output⟩
    · have h1 : g.Produces [.nonterminal 0] [.nonterminal 1, .terminal 0, .terminal 1] :=
        ⟨⟨0, [.nonterminal 1, .terminal 0, .terminal 1]⟩, by decide,
          ContextFreeRule.Rewrites.input_output⟩
      simpa [List.map_append] using
        h1.trans_derives ((hC_bwd 0 u v huv).append_right [.terminal 0, .terminal 1])
    · have h1 : g.Produces [.nonterminal 0] [.nonterminal 1, .terminal 1, .terminal 0] :=
        ⟨⟨0, [.nonterminal 1, .terminal 1, .terminal 0]⟩, by decide,
          ContextFreeRule.Rewrites.input_output⟩
      simpa [List.map_append] using
        h1.trans_derives ((hC_bwd 0 u v huv).append_right [.terminal 1, .terminal 0])
    · have h1 : g.Produces [.nonterminal 0] [.nonterminal 1, .terminal 1, .terminal 1] :=
        ⟨⟨0, [.nonterminal 1, .terminal 1, .terminal 1]⟩, by decide,
          ContextFreeRule.Rewrites.input_output⟩
      simpa [List.map_append] using
        h1.trans_derives ((hC_bwd 0 u v huv).append_right [.terminal 1, .terminal 1])
    · have h1 : g.Produces [.nonterminal 0] [.nonterminal 2, .terminal 0, .terminal 0] :=
        ⟨⟨0, [.nonterminal 2, .terminal 0, .terminal 0]⟩, by decide,
          ContextFreeRule.Rewrites.input_output⟩
      simpa [List.map_append] using
        h1.trans_derives ((hC_bwd 1 u v huv).append_right [.terminal 0, .terminal 0])
    · have h1 : g.Produces [.nonterminal 0] [.nonterminal 2, .terminal 1, .terminal 1] :=
        ⟨⟨0, [.nonterminal 2, .terminal 1, .terminal 1]⟩, by decide,
          ContextFreeRule.Rewrites.input_output⟩
      simpa [List.map_append] using
        h1.trans_derives ((hC_bwd 1 u v huv).append_right [.terminal 1, .terminal 1])

/-- Complement characterization of `N`: `{0,1}^ω \ N = C · {0,1}^ω`. -/
private theorem languageN_compl_eq :
    languageNᶜ = langC * omegaPow' ({[0], [1]} : Language (Fin 2)) := by
  have hall : omegaPow' ({[0], [1]} : Language (Fin 2)) = ⊤ := by
    apply ωLanguage.mem_ext
    intro y
    rw [mem_omegaPow']
    refine ⟨fun _ => trivial, fun _ => ⟨id, strictMono_id, rfl, fun m => ?_⟩⟩
    have hextr : y.extract m (m + 1) = [y m] := by
      apply List.ext_getElem
      · simp [ωSequence.length_extract]
      · intro k hk1 hk2
        have hk0 : k = 0 := by
          simp only [List.length_singleton, Nat.lt_one_iff] at hk2
          exact hk2
        subst hk0
        simp [ωSequence.get_extract (show 0 < m + 1 - m by omega)]
    dsimp only [id]
    rw [hextr]
    change [y m] ∈ ({[0], [1]} : Set (List (Fin 2)))
    rcases fin2_eq_zero_or_one (y m) with h | h <;> simp [h]
  apply ωLanguage.mem_ext
  intro x
  rw [ωLanguage.mem_compl, mem_languageN_iff, ωLanguage.mem_hmul, hall]
  constructor
  · intro hnot
    push Not at hnot
    have hsplit_gen : ∀ (n : ℕ) (c : Fin 2), x n = c →
        x.take (2 * n + 3) =
          x.extract 0 n ++ [c] ++ x.extract (n + 1) (2 * n + 1) ++
            [x (2 * n + 1), x (2 * n + 2)] := by
      intro n c hxn
      apply List.ext_getElem
      · simp [ωSequence.length_take, ωSequence.length_extract]; omega
      · intro k hk1 hk2
        rw [ωSequence.length_take] at hk1
        have htk :
            (x.take (2 * n + 3))[k]'(by rw [ωSequence.length_take]; exact hk1) = x k := by
          change (x.extract 0 (2 * n + 3))[k]'(by simp [ωSequence.length_extract, hk1]) = x k
          rw [ωSequence.get_extract (by omega), Nat.zero_add]
        rw [htk]
        simp only [List.append_assoc]
        by_cases hk_n : k < n
        · rw [List.getElem_append_left (by simp [ωSequence.length_extract, hk_n]),
            ωSequence.get_extract (by omega), Nat.zero_add]
        · rw [List.getElem_append_right (by simp [ωSequence.length_extract]; omega)]
          simp only [ωSequence.length_extract, Nat.sub_zero]
          by_cases hk_eq : k = n
          · subst hk_eq
            simp only [Nat.sub_self, List.cons_append, List.getElem_cons_zero]
            exact hxn
          · obtain ⟨j, hj⟩ : ∃ j, k - n = j + 1 := ⟨k - n - 1, by omega⟩
            simp only [hj, List.cons_append, List.nil_append, List.getElem_cons_succ]
            by_cases hk_2n : k < 2 * n + 1
            · rw [List.getElem_append_left (by simp [ωSequence.length_extract]; omega),
                ωSequence.get_extract (by omega)]
              congr 1; omega
            · rw [List.getElem_append_right (by simp [ωSequence.length_extract]; omega)]
              simp only [ωSequence.length_extract]
              have hrem : j - (2 * n + 1 - (n + 1)) = 0 ∨
                  j - (2 * n + 1 - (n + 1)) = 1 := by omega
              rcases hrem with h0 | h1
              · simp only [h0, List.getElem_cons_zero]; congr 1; omega
              · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
    by_cases hx0 : x 0 = 1
    · by_cases h2 : ∀ n, x n = 0 → x (2 * n + 1) = 0 ∧ x (2 * n + 2) = 0
      · obtain ⟨n, hxn, hbad1, hbad2⟩ := hnot hx0 h2
        refine ⟨x.take (2 * n + 3), ?_, x.drop (2 * n + 3), trivial, take_append_drop_eq x _⟩
        right
        refine ⟨x.extract 0 n, x.extract (n + 1) (2 * n + 1),
          by simp [ωSequence.length_extract]; omega, Or.inr ?_⟩
        rw [hsplit_gen n 1 hxn]
        rcases fin2_eq_zero_or_one (x (2 * n + 1)) with ha | ha <;>
          rcases fin2_eq_zero_or_one (x (2 * n + 2)) with hb | hb
        · exact Or.inl (by rw [ha, hb])
        · exact absurd hb (hbad1 ha)
        · exact absurd hb (hbad2 ha)
        · exact Or.inr (by rw [ha, hb])
      · push Not at h2
        obtain ⟨n, hxn, hbad⟩ := h2
        refine ⟨x.take (2 * n + 3), ?_, x.drop (2 * n + 3), trivial, take_append_drop_eq x _⟩
        right
        refine ⟨x.extract 0 n, x.extract (n + 1) (2 * n + 1),
          by simp [ωSequence.length_extract]; omega, Or.inl ?_⟩
        rw [hsplit_gen n 0 hxn]
        rcases fin2_eq_zero_or_one (x (2 * n + 1)) with ha | ha <;>
          rcases fin2_eq_zero_or_one (x (2 * n + 2)) with hb | hb
        · exact absurd hb (hbad ha)
        · exact Or.inl (by rw [ha, hb])
        · exact Or.inr (Or.inl (by rw [ha, hb]))
        · exact Or.inr (Or.inr (by rw [ha, hb]))
    · have hx0' : x 0 = 0 := (fin2_eq_zero_or_one (x 0)).resolve_right hx0
      refine ⟨[0], Or.inl rfl, x.drop 1, trivial, ?_⟩
      apply ωSequence.ext
      intro k
      cases k with
      | zero =>
        rw [ωSequence.get_append_left 0 [0] (x.drop 1) (by simp), hx0']
        rfl
      | succ k =>
        rw [show k + 1 = ([0] : List (Fin 2)).length + k by simp; omega,
          ωSequence.get_append_right, ωSequence.get_drop]
        simp
  · rintro ⟨p, hp, y, _, rfl⟩ ⟨hx0, h0, h1⟩
    rcases hp with rfl | ⟨u, v, huv, hcases⟩
    · simp at hx0
    · set n := u.length
      have hget : ∀ (c a b : Fin 2),
          let w := u ++ [c] ++ v ++ [a, b]
          (w ++ω y) n = c ∧ (w ++ω y) (2 * n + 1) = a ∧ (w ++ω y) (2 * n + 2) = b := by
        intro c a b w
        have hlen : w.length = 2 * n + 3 := by simp [w, n, huv]; omega
        have hlen1 : (u ++ [c] ++ v).length = 2 * n + 1 := by simp [n, huv]; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [ωSequence.get_append_left _ _ _ (by omega)]
          simp [w, List.append_assoc, n]
        · rw [ωSequence.get_append_left _ _ _ (by omega)]
          dsimp only [w]
          rw [List.getElem_append_right (by omega)]
          have h0' : 2 * n + 1 - (u ++ [c] ++ v).length = 0 := by omega
          simp only [h0', List.getElem_cons_zero]
        · rw [ωSequence.get_append_left _ _ _ (by omega)]
          dsimp only [w]
          rw [List.getElem_append_right (by omega)]
          have h1' : 2 * n + 2 - (u ++ [c] ++ v).length = 1 := by omega
          simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]
      rcases hcases with (rfl | rfl | rfl) | (rfl | rfl)
      · obtain ⟨hc, ha, hb⟩ := hget 0 0 1
        have := h0 n hc; rw [ha, hb] at this; exact absurd this.2 (by decide)
      · obtain ⟨hc, ha, hb⟩ := hget 0 1 0
        have := h0 n hc; rw [ha, hb] at this; exact absurd this.1 (by decide)
      · obtain ⟨hc, ha, hb⟩ := hget 0 1 1
        have := h0 n hc; rw [ha, hb] at this; exact absurd this.1 (by decide)
      · obtain ⟨hc, ha, hb⟩ := hget 1 0 0
        have := h1 n hc; rw [ha, hb] at this
        rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · obtain ⟨hc, ha, hb⟩ := hget 1 1 1
        have := h1 n hc; rw [ha, hb] at this
        rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

/-- Position sequence for embedding `{0, 1}^ω` into `N`: `a_d = 0 ↦ 2*p_d + 2` (`01`),
`a_d = 1 ↦ 2*p_d + 1` (`10`). -/
private def posSeqN (a : ωSequence (Fin 2)) : ℕ → ℕ
  | 0 => 0
  | d + 1 => if a d = 0 then 2 * posSeqN a d + 2 else 2 * posSeqN a d + 1

private theorem posSeqN_bounds (a : ωSequence (Fin 2)) (d : ℕ) :
    2 ^ d - 1 ≤ posSeqN a d ∧ posSeqN a d + 1 < 2 ^ (d + 1) := by
  induction d with
  | zero => simp [posSeqN]
  | succ d ih =>
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have h2 : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
    dsimp only [posSeqN]
    split_ifs <;> omega

/-- Order embedding `({0,1}^ω, ≤_lex) ↪o (N, ≤_lex)`. -/
private def embedN (a : ωSequence (Fin 2)) : ωSequence (Fin 2) :=
  ωSequence.mk fun n => if n = posSeqN a (Nat.log 2 (n + 1)) then 1 else 0

private theorem embedN_mem (a : ωSequence (Fin 2)) : embedN a ∈ languageN := by
  rw [mem_languageN_iff]
  have hlog_child : ∀ n, Nat.log 2 (2 * n + 2) = Nat.log 2 (n + 1) + 1 ∧
      Nat.log 2 (2 * n + 3) = Nat.log 2 (n + 1) + 1 := by
    intro n
    set d := Nat.log 2 (n + 1)
    have hd1 : 2 ^ d ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    have hd2 : n + 1 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
    have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have h2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
    constructor
    · exact (Nat.log_eq_iff (b := 2) (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, by omega⟩
    · exact (Nat.log_eq_iff (b := 2) (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, by omega⟩
  refine ⟨by simp [embedN, posSeqN], fun n hn => ?_, fun n hn => ?_⟩
  · have hne : n ≠ posSeqN a (Nat.log 2 (n + 1)) := by
      intro heq
      change (if n = posSeqN a (Nat.log 2 (n + 1)) then (1 : Fin 2) else 0) = 0 at hn
      rw [ite_eq_left_iff.mpr (fun h => absurd heq h)] at hn
      exact absurd hn (by decide)
    have ⟨hl1, hl2⟩ := hlog_child n
    have hne1 : 2 * n + 1 ≠ posSeqN a (Nat.log 2 (n + 1) + 1) := by
      dsimp only [posSeqN]; split_ifs <;> omega
    have hne2 : 2 * n + 2 ≠ posSeqN a (Nat.log 2 (n + 1) + 1) := by
      dsimp only [posSeqN]; split_ifs <;> omega
    refine ⟨?_, ?_⟩
    · change (if 2 * n + 1 = posSeqN a (Nat.log 2 (2 * n + 1 + 1)) then (1 : Fin 2) else 0) = 0
      rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, hl1]
      simp only [hne1, ↓reduceIte]
    · change (if 2 * n + 2 = posSeqN a (Nat.log 2 (2 * n + 2 + 1)) then (1 : Fin 2) else 0) = 0
      rw [show 2 * n + 2 + 1 = 2 * n + 3 by omega, hl2]
      simp only [hne2, ↓reduceIte]
  · have heq : n = posSeqN a (Nat.log 2 (n + 1)) := by
      by_contra hne
      change (if n = posSeqN a (Nat.log 2 (n + 1)) then (1 : Fin 2) else 0) = 1 at hn
      simp only [hne, ↓reduceIte] at hn
      exact absurd hn (by decide)
    have ⟨hl1, hl2⟩ := hlog_child n
    rcases fin2_eq_zero_or_one (a (Nat.log 2 (n + 1))) with ha | ha
    · left
      have h1 : embedN a (2 * n + 1) = 0 := by
        change (if 2 * n + 1 = posSeqN a (Nat.log 2 (2 * n + 1 + 1)) then (1 : Fin 2) else 0) = 0
        rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, hl1, posSeqN]
        simp only [ha, ↓reduceIte, ← heq, show 2 * n + 1 ≠ 2 * n + 2 by omega]
      have h2 : embedN a (2 * n + 2) = 1 := by
        change (if 2 * n + 2 = posSeqN a (Nat.log 2 (2 * n + 2 + 1)) then (1 : Fin 2) else 0) = 1
        rw [show 2 * n + 2 + 1 = 2 * n + 3 by omega, hl2, posSeqN]
        simp only [ha, ↓reduceIte, ← heq]
      exact ⟨h1, h2⟩
    · right
      have h1 : embedN a (2 * n + 1) = 1 := by
        change (if 2 * n + 1 = posSeqN a (Nat.log 2 (2 * n + 1 + 1)) then (1 : Fin 2) else 0) = 1
        rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, hl1, posSeqN]
        simp only [ha, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ← heq]
      have h2 : embedN a (2 * n + 2) = 0 := by
        change (if 2 * n + 2 = posSeqN a (Nat.log 2 (2 * n + 2 + 1)) then (1 : Fin 2) else 0) = 0
        rw [show 2 * n + 2 + 1 = 2 * n + 3 by omega, hl2, posSeqN]
        simp only [ha, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ← heq,
          show 2 * n + 2 ≠ 2 * n + 1 by omega]
      exact ⟨h1, h2⟩

private theorem embedN_strictMono :
    StrictMono fun a : OmegaLex (Fin 2) => OmegaLex.mk (embedN a.val) := by
  intro a b hab
  rw [OmegaLex.lt_iff] at hab ⊢
  obtain ⟨d, hd_eq, hd_lt⟩ := hab
  obtain ⟨ha0, hb1⟩ := fin2_lt_iff.mp hd_lt
  have hpos_eq : ∀ k ≤ d, posSeqN a.val k = posSeqN b.val k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [posSeqN, ih (by omega), hd_eq k (by omega)]
  set p := posSeqN a.val d
  have hp_b := posSeqN_bounds a.val d
  have hlog_p : Nat.log 2 (2 * p + 1 + 1) = d + 1 := by
    have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have h2 : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    exact (Nat.log_eq_iff (b := 2) (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, by omega⟩
  refine ⟨2 * p + 1, fun i hi => ?_, ?_⟩
  · change embedN a.val i = embedN b.val i
    set di := Nat.log 2 (i + 1)
    have hdi1 : 2 ^ di ≤ i + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)
    have hdi2 : i + 1 < 2 ^ (di + 1) := Nat.lt_pow_succ_log_self (by norm_num) (i + 1)
    by_cases hle : di ≤ d
    · change (if i = posSeqN a.val di then (1 : Fin 2) else 0) =
        (if i = posSeqN b.val di then (1 : Fin 2) else 0)
      rw [hpos_eq di hle]
    · have hdi_eq : di = d + 1 := by
        have hlt2 : i + 1 < 2 ^ (d + 2) := by
          have : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
          omega
        have : di < d + 2 := (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.succ_ne_zero i)).mpr hlt2
        omega
      have hne_a : i ≠ posSeqN a.val di := by
        rw [hdi_eq]; simp only [posSeqN, ha0, ↓reduceIte]; omega
      have hne_b : i ≠ posSeqN b.val di := by
        rw [hdi_eq]; simp only [posSeqN, ← hpos_eq d le_rfl, hb1, show (1 : Fin 2) ≠ 0 by decide,
          ↓reduceIte]; omega
      change (if i = posSeqN a.val di then (1 : Fin 2) else 0) =
        (if i = posSeqN b.val di then (1 : Fin 2) else 0)
      simp only [hne_a, hne_b, ↓reduceIte]
  · change (if 2 * p + 1 = posSeqN a.val (Nat.log 2 (2 * p + 1 + 1)) then (1 : Fin 2) else 0) <
      (if 2 * p + 1 = posSeqN b.val (Nat.log 2 (2 * p + 1 + 1)) then (1 : Fin 2) else 0)
    rw [hlog_p]
    have hne : 2 * posSeqN a.val d + 1 ≠ 2 * posSeqN a.val d + 2 := by omega
    simp only [p, posSeqN, ← hpos_eq d le_rfl, ha0, hb1, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, hne]
    decide

/-- Lemma `L-almost-disjoint` (`main.tex:487-491`):
the `ω`-language `N` is contained in `(1⁺0⁺)^ω`, belongs to `co-ωerCF ∩ Λ`, and
`supp(x) ∩ supp(y)` is finite for any distinct `x, y ∈ N`. -/
theorem lemma_almost_disjoint :
    languageN ≤ omegaPow' onePlusZeroPlus ∧
    IsCoEventuallyRegCF languageN ∧
    InLambda languageN ∧
    (∀ x ∈ languageN, ∀ y ∈ languageN, x ≠ y → (support x ∩ support y).Finite) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `N ⊆ (1⁺0⁺)^ω`
    intro x hx
    change x ∈ languageN at hx
    change x ∈ omegaPow' onePlusZeroPlus
    rw [mem_omegaPow'_onePlusZeroPlus_iff]
    refine ⟨(mem_languageN_iff.mp hx).1, fun n => ?_, fun n => ?_⟩
    · obtain ⟨p, ⟨hp1, _, hxp⟩, _⟩ := languageN_level_unique hx (n + 1)
      have hpow : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      exact ⟨p, by omega, hxp⟩
    · obtain ⟨p, ⟨hp1, _, hxp⟩, _⟩ := languageN_level_unique hx (n + 1)
      have hpow : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      rcases (mem_languageN_iff.mp hx).2.2 p hxp with ⟨h0, _⟩ | ⟨_, h0⟩
      · exact ⟨2 * p + 1, by omega, h0⟩
      · exact ⟨2 * p + 2, by omega, h0⟩
  · -- `N ∈ co-ωerCF`
    rw [isCoEventuallyRegCF_iff, languageN_compl_eq, isEventuallyRegCF_iff]
    have hreg : ({[0], [1]} : Language (Fin 2)).IsRegular := by
      have hEq : ({[0], [1]} : Language (Fin 2)) = ({[0]} : Language (Fin 2)) + {[1]} := by
        ext w
        change w ∈ ({[0], [1]} : Set (List (Fin 2))) ↔
          w ∈ ({[0]} : Language (Fin 2)) ∨ w ∈ ({[1]} : Language (Fin 2))
        simp
      rw [hEq]
      exact (Cslib.Language.IsRegular.char 0).add (Cslib.Language.IsRegular.char 1)
    refine ⟨1, fun _ => langC, fun _ => {[0], [1]}, fun _ => ⟨langC_isContextFree, hreg⟩, ?_⟩
    simp
  · -- `N ∈ Λ`
    rw [inLambda_iff]
    obtain ⟨eR⟩ := real_embed_omegaLex_fin2
    let eN : OmegaLex (Fin 2) ↪o { x : OmegaLex (Fin 2) // x.val ∈ languageN } :=
      OrderEmbedding.ofStrictMono
        (fun a => ⟨OmegaLex.mk (embedN a.val), embedN_mem a.val⟩)
        (fun a b hab => embedN_strictMono hab)
    exact ⟨eR.trans eN⟩
  · -- Almost disjointness
    intro x hx y hy hne
    by_contra hinf
    apply hne
    have hagree_level : ∀ d m, 2 ^ d - 1 ≤ m → m + 1 < 2 ^ (d + 1) →
        x m = 1 → y m = 1 → ∀ k < 2 ^ (d + 1) - 1, x k = y k := by
      intro d
      induction d with
      | zero =>
        intro m hm1 hm2 hxm hym k hk
        have hm0 : m = 0 := by omega
        have hk0 : k = 0 := by omega
        rw [hk0, ← hm0, hxm, hym]
      | succ d ih =>
        intro m hm1 hm2 hxm hym k hk
        have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have h2 : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
        set par := (m - 1) / 2
        have hpar_eq : m = 2 * par + 1 ∨ m = 2 * par + 2 := by omega
        have hpar_x : x par = 1 := by
          by_contra h
          have h0 : x par = 0 := (fin2_eq_zero_or_one (x par)).resolve_right h
          have ⟨ha, hb⟩ := (mem_languageN_iff.mp hx).2.1 par h0
          rcases hpar_eq with hm | hm <;> simp [hm, ha, hb] at hxm
        have hpar_y : y par = 1 := by
          by_contra h
          have h0 : y par = 0 := (fin2_eq_zero_or_one (y par)).resolve_right h
          have ⟨ha, hb⟩ := (mem_languageN_iff.mp hy).2.1 par h0
          rcases hpar_eq with hm | hm <;> simp [hm, ha, hb] at hym
        by_cases hk_prev : k < 2 ^ (d + 1) - 1
        · exact ih par (by omega) (by omega) hpar_x hpar_y k hk_prev
        · obtain ⟨px, ⟨hpx1, hpx2, hpxm⟩, hpx_u⟩ := languageN_level_unique hx (d + 1)
          obtain ⟨py, ⟨hpy1, hpy2, hpym⟩, hpy_u⟩ := languageN_level_unique hy (d + 1)
          have hpx_eq : m = px := hpx_u m ⟨hm1, hm2, hxm⟩
          have hpy_eq : m = py := hpy_u m ⟨hm1, hm2, hym⟩
          by_cases hkm : k = m
          · rw [hkm, hxm, hym]
          · have hxk : x k = 0 := by
              by_contra h
              have hxk1 : x k = 1 := (fin2_eq_zero_or_one (x k)).resolve_left h
              exact hkm ((hpx_u k ⟨by omega, by omega, hxk1⟩).trans hpx_eq.symm)
            have hyk : y k = 0 := by
              by_contra h
              have hyk1 : y k = 1 := (fin2_eq_zero_or_one (y k)).resolve_left h
              exact hkm ((hpy_u k ⟨by omega, by omega, hyk1⟩).trans hpy_eq.symm)
            rw [hxk, hyk]
    apply ωSequence.ext
    intro k
    have hinf' : (support x ∩ support y).Infinite := hinf
    obtain ⟨m, hm_mem, hm_ge⟩ := hinf'.exists_gt k
    have hxm : x m = 1 := mem_support.mp hm_mem.1
    have hym : y m = 1 := mem_support.mp hm_mem.2
    set d := Nat.log 2 (m + 1)
    have hlog1 : 2 ^ d ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
    have hlog2 : m + 1 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m + 1)
    exact hagree_level d m (by omega) hlog2 hxm hym k (by omega)

/-! ### Definition `D-H` and Lemma `L-H`: `H_{u,v,w} ∈ co-ωerCF ∩ Λ` -/

/-- The `ω`-semigroup homomorphism `h : {0, 1}^∞ → Γ^∞` mapping `0 ↦ v` and `1 ↦ w`. -/
def binaryHom {Γ : Type*} (v w : NonemptyWord Γ) :
    OmegaSemigroupHom (freeOmegaSemigroup (Fin 2)) (freeOmegaSemigroup Γ) :=
  freeOmegaSemigroupHom fun b => if b = 0 then v else w

/-- The map `χ_{u,v,w}(x) = u · h(x)` from Definition `D-H` (`main.tex:562-571`), allowed for
arbitrary prefix `u : List Γ` (used with nonempty `u` in Section 2.1 and `u = []` in §3.3). -/
def chiMap {Γ : Type*} (u : List Γ) (v w : NonemptyWord Γ) (x : ωSequence (Fin 2)) :
    ωSequence Γ :=
  u ++ω (binaryHom v w).toOmega x

theorem chiMap_eq {Γ : Type*} (u : List Γ) (v w : NonemptyWord Γ) (x : ωSequence (Fin 2)) :
    chiMap u v w x = u ++ω NonemptyWord.flatten (x.map fun b => if b = 0 then v else w) := by
  rw [chiMap, binaryHom, freeOmegaSemigroupHom_toOmega]

/-- The `ω`-language `H_{u,v,w} = u · h(N)` from Definition `D-H` (`main.tex:562-571`). -/
def languageH {Γ : Type*} (u : List Γ) (v w : NonemptyWord Γ) : ωLanguage Γ :=
  ωLanguage.ofSet (chiMap u v w '' languageN.toSet)

theorem mem_languageH_iff {Γ : Type*} {u : List Γ} {v w : NonemptyWord Γ} {z : ωSequence Γ} :
    z ∈ languageH u v w ↔ ∃ x ∈ languageN, chiMap u v w x = z :=
  Iff.rfl

/-- Factor extraction of `chiMap u v w x` when `v.length = w.length`. -/
theorem chiMap_extract_block {Γ : Type*} (u : List Γ) {v w : NonemptyWord Γ}
    (hlen : v.length = w.length) (x : ωSequence (Fin 2)) (m : ℕ) :
    (chiMap u v w x).extract (u.length + m * v.val.length) (u.length + (m + 1) * v.val.length) =
      (if x m = 0 then v else w).val := by
  simp only [NonemptyWord.length_eq] at hlen
  let f : Fin 2 → NonemptyWord Γ := fun b => if b = 0 then v else w
  have hcum : ∀ j, NonemptyWord.cumLen (x.map f) j = j * v.val.length := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [NonemptyWord.cumLen_succ, ih, Nat.succ_mul]
      have hfl : (f (x j)).val.length = v.val.length := by
        dsimp only [f]; split_ifs
        · rfl
        · exact hlen.symm
      simpa [ωSequence.get_map] using hfl
  have hdrop : (chiMap u v w x).drop u.length = NonemptyWord.flatten (x.map f) := by
    ext k
    rw [ωSequence.get_drop]
    change (u ++ω (binaryHom v w).toOmega x) (u.length + k) = _
    rw [ωSequence.get_append_right, binaryHom, freeOmegaSemigroupHom_toOmega]
  rw [← ωSequence.extract_drop, hdrop, ← hcum m, ← hcum (m + 1), NonemptyWord.flatten_extract]
  simp [ωSequence.get_map, f]

/-- `chiMap u v w` is injective whenever `v` and `w` are distinct of equal length. -/
theorem chiMap_injective {Γ : Type*} (u : List Γ) {v w : NonemptyWord Γ}
    (hlen : v.length = w.length) (hne : v ≠ w) :
    Function.Injective (chiMap u v w) := by
  intro x y hxy
  ext m
  have hb := congrArg (fun z => z.extract (u.length + m * v.val.length)
    (u.length + (m + 1) * v.val.length)) hxy
  rw [chiMap_extract_block u hlen x m, chiMap_extract_block u hlen y m] at hb
  rcases fin2_eq_zero_or_one (x m) with hx | hx <;>
    rcases fin2_eq_zero_or_one (y m) with hy | hy
  · rw [hx, hy]
  · simp only [hx, hy, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hb
    exact absurd (NonemptyWord.ext hb) hne
  · simp only [hx, hy, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hb
    exact absurd (NonemptyWord.ext hb.symm) hne
  · rw [hx, hy]

/-- Action of `chiMap` on a finite prefix prepended to an `ω`-word. -/
theorem chiMap_append {Γ : Type*} (u : List Γ) (v w : NonemptyWord Γ)
    (p : List (Fin 2)) (z : ωSequence (Fin 2)) :
    chiMap u v w (p ++ω z) =
      (u ++ p.flatMap fun b => (if b = 0 then v else w).val) ++ω (binaryHom v w).toOmega z := by
  cases p with
  | nil => simp [chiMap]
  | cons a p' =>
    have hne : a :: p' ≠ [] := List.cons_ne_nil _ _
    have hact := (binaryHom v w).map_act ⟨a :: p', hne⟩ z
    have hleft : (binaryHom v w).toOmega ((a :: p') ++ω z) =
        ((a :: p').flatMap fun b => (if b = 0 then v else w).val) ++ω
          (binaryHom v w).toOmega z := by
      rw [← freeOmegaSemigroup_act ⟨a :: p', hne⟩ z, hact, freeOmegaSemigroup_act,
        binaryHom, freeOmegaSemigroupHom_toPlus_val]
    simp only [chiMap, hleft, ωSequence.append_append_ωSequence]

/-- Range of `chiMap u v w` on `{0, 1}^ω` equals `{u} · {v, w}^ω`. -/
private theorem chiMap_range {Γ : Type*} (u : List Γ) {v w : NonemptyWord Γ}
    (hlen : v.length = w.length) :
    Set.range (chiMap u v w) =
      (({u} : Language Γ) * omegaPow' ({v.val, w.val} : Language Γ)).toSet := by
  classical
  have hlen' : v.val.length = w.val.length := by simpa only [NonemptyWord.length_eq] using hlen
  ext z
  change (∃ x, chiMap u v w x = z) ↔
    z ∈ ({u} : Language Γ) * omegaPow' ({v.val, w.val} : Language Γ)
  rw [ωLanguage.mem_hmul]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨u, rfl, (binaryHom v w).toOmega x, ?_, rfl⟩
    rw [mem_omegaPow']
    refine ⟨fun m => m * v.val.length,
      fun a b hab => Nat.mul_lt_mul_of_pos_right hab v.val_length_pos, by simp, fun m => ?_⟩
    dsimp only
    have hb := chiMap_extract_block [] hlen x m
    have hnil : ([] ++ω (binaryHom v w).toOmega x) = (binaryHom v w).toOmega x := by
      ext k; simp
    simp only [List.length_nil, Nat.zero_add, chiMap, hnil] at hb
    rw [hb]
    change (if x m = 0 then v else w).val ∈ ({v.val, w.val} : Set (List Γ))
    split_ifs <;> simp
  · rintro ⟨_, rfl, y, hy, rfl⟩
    rw [mem_omegaPow'] at hy
    obtain ⟨f, hf_mono, hf0, hf_mem⟩ := hy
    have hf_eq : ∀ m, f m = m * v.val.length := by
      intro m
      induction m with
      | zero => simp [hf0]
      | succ m ih =>
        have hlen_m : (y.extract (f m) (f (m + 1))).length = v.val.length := by
          rcases hf_mem m with h1 | h2
          · rw [h1]
          · rw [h2]; exact hlen'.symm
        rw [ωSequence.length_extract, ih] at hlen_m
        have hlt : f m < f (m + 1) := hf_mono (Nat.lt_succ_self m)
        rw [ih] at hlt
        rw [Nat.succ_mul]
        omega
    let x : ωSequence (Fin 2) := ωSequence.mk fun m =>
      if y.extract (m * v.val.length) ((m + 1) * v.val.length) = v.val then 0 else 1
    refine ⟨x, ?_⟩
    have hy_eq : (binaryHom v w).toOmega x = y := by
      have hflat := drop_eq_flatten_extract y hf_mono
      rw [hf0, ωSequence.drop_zero] at hflat
      rw [hflat, binaryHom, freeOmegaSemigroupHom_toOmega]
      congr 1
      apply ωSequence.ext
      intro m
      change (if x m = 0 then v else w) = ⟨y.extract (f m) (f (m + 1)), _⟩
      apply NonemptyWord.ext
      change (if x m = 0 then v else w).val = y.extract (f m) (f (m + 1))
      have hfm := hf_mem m
      rw [hf_eq m, hf_eq (m + 1)] at hfm ⊢
      by_cases hv : y.extract (m * v.val.length) ((m + 1) * v.val.length) = v.val
      · have hxm : x m = 0 := by change (if _ then (0 : Fin 2) else 1) = 0; simp [hv]
        simp only [hxm, ↓reduceIte]
        exact hv.symm
      · have hxm : x m = 1 := by change (if _ then (0 : Fin 2) else 1) = 1; simp [hv]
        simp only [hxm, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rcases hfm with h1 | h2
        · exact absurd h1 hv
        · exact h2.symm
    simp [chiMap, hy_eq]

/-- Generalized Lemma `L-H` allowing any `u : List Γ` (including `u = []`, needed in §3.3). -/
theorem languageH_mem_cerCF_inter_lambda_list {Γ : Type} [Finite Γ] [LinearOrder Γ]
    (u : List Γ) {v w : NonemptyWord Γ} (hlen : v.length = w.length) (hne : v ≠ w) :
    IsCoEventuallyRegCF (languageH u v w) ∧ InLambda (languageH u v w) := by
  have hlen' : v.val.length = w.val.length := by simpa only [NonemptyWord.length_eq] using hlen
  have hinj := chiMap_injective u hlen hne
  constructor
  · -- `H_{u,v,w} ∈ co-ωerCF`
    rw [isCoEventuallyRegCF_iff]
    let V : Language Γ := {v.val, w.val}
    let h : Fin 2 → List Γ := fun b => (if b = 0 then v else w).val
    have hsing : ∀ l : List Γ, ({l} : Language Γ).IsRegular := by
      intro l
      induction l with
      | nil => exact Cslib.Language.IsRegular.one
      | cons a l ih =>
        have hEq : ({a :: l} : Language Γ) = {[a]} * {l} := by
          ext z; simp [Language.mem_mul, eq_comm]
        rw [hEq]
        exact (Cslib.Language.IsRegular.char a).mul ih
    have hV_reg : V.IsRegular := by
      have hEq : V = ({v.val} : Language Γ) + {w.val} := by
        ext z
        change z ∈ ({v.val, w.val} : Set (List Γ)) ↔
          z ∈ ({v.val} : Language Γ) ∨ z ∈ ({w.val} : Language Γ)
        simp
      rw [hEq]
      exact (hsing v.val).add (hsing w.val)
    have hu_reg : ({u} : Language Γ).IsRegular := hsing u
    have hcomp_eq : (languageH u v w)ᶜ =
        (({u} : Language Γ) * omegaPow' V)ᶜ ⊔
          ((({u} : Language Γ) * homImage h langC) * omegaPow' V) := by
      apply ωLanguage.mem_ext
      intro z
      rw [ωLanguage.mem_compl, ωLanguage.mem_sup, ωLanguage.mem_compl, mem_languageH_iff]
      have hrange : ∀ z', z' ∈ (({u} : Language Γ) * omegaPow' V) ↔ ∃ x, chiMap u v w x = z' := by
        intro z'
        have hEq := congrArg (z' ∈ ·) (chiMap_range u hlen)
        exact (iff_of_eq hEq.symm).trans Set.mem_range
      have himg_compl : z ∈ (({u} : Language Γ) * homImage h langC) * omegaPow' V ↔
          ∃ x ∈ languageNᶜ, chiMap u v w x = z := by
        constructor
        · intro hz
          rw [ωLanguage.mem_hmul] at hz
          obtain ⟨q, hq, y, hy, rfl⟩ := hz
          rw [Language.mem_mul] at hq
          obtain ⟨u', hu', s, hs, hq_eq⟩ := hq
          have hu'eq : u' = u := hu'
          rw [hu'eq] at hq_eq
          subst hq_eq
          obtain ⟨p, hpC, rfl⟩ := mem_homImage.mp hs
          have hy_rng : u ++ω y ∈ (({u} : Language Γ) * omegaPow' V) :=
            ωLanguage.mem_hmul.mpr ⟨u, rfl, y, hy, rfl⟩
          obtain ⟨x0, hx0⟩ := (hrange (u ++ω y)).mp hy_rng
          have hy_eq : y = (binaryHom v w).toOmega x0 := by
            apply ωSequence.ext
            intro k
            have hk := congrArg (· (u.length + k)) hx0
            simpa [chiMap, ωSequence.get_append_right] using hk.symm
          refine ⟨p ++ω x0, ?_, ?_⟩
          · rw [languageN_compl_eq, ωLanguage.mem_hmul]
            refine ⟨p, hpC, x0, ?_, rfl⟩
            rw [mem_omegaPow']
            refine ⟨id, strictMono_id, rfl, fun m => ?_⟩
            have hextr : x0.extract m (m + 1) = [x0 m] := by
              apply List.ext_getElem
              · simp [ωSequence.length_extract]
              · intro k hk1 hk2
                have hk0 : k = 0 := by
                  simp only [List.length_singleton, Nat.lt_one_iff] at hk2
                  exact hk2
                subst hk0
                simp [ωSequence.get_extract (show 0 < m + 1 - m by omega)]
            dsimp only [id]
            rw [hextr]
            rcases fin2_eq_zero_or_one (x0 m) with hv | hv
            · rw [hv]; exact Or.inl rfl
            · rw [hv]; exact Or.inr rfl
          · rw [chiMap_append, ← hy_eq]
        · rintro ⟨x, hxN, rfl⟩
          rw [languageN_compl_eq, ωLanguage.mem_hmul] at hxN
          obtain ⟨p, hpC, x0, _, rfl⟩ := hxN
          rw [chiMap_append, ωLanguage.mem_hmul]
          refine ⟨u ++ p.flatMap h,
            Language.mem_mul.mpr ⟨u, rfl, p.flatMap h, mem_homImage.mpr ⟨p, hpC, rfl⟩, rfl⟩,
            (binaryHom v w).toOmega x0, ?_, rfl⟩
          have hx0_mem : chiMap [] v w x0 ∈ (({[]} : Language Γ) * omegaPow' V) := by
            have := congrArg (chiMap [] v w x0 ∈ ·) (chiMap_range [] hlen)
            exact this.mp ⟨x0, rfl⟩
          rw [ωLanguage.mem_hmul] at hx0_mem
          obtain ⟨u0, hu0, y, hy, heq⟩ := hx0_mem
          have hu0_eq : u0 = [] := hu0
          subst hu0_eq
          have hy' : y = (binaryHom v w).toOmega x0 := by
            simpa [chiMap] using heq
          exact hy' ▸ hy
      rw [hrange z, himg_compl]
      constructor
      · intro hnot
        by_cases hmem : ∃ x, chiMap u v w x = z
        · right
          obtain ⟨x, rfl⟩ := hmem
          refine ⟨x, fun hxN => hnot ⟨x, hxN, rfl⟩, rfl⟩
        · exact Or.inl hmem
      · rintro (hnot | ⟨x, hxN, rfl⟩)
        · rintro ⟨x, _, rfl⟩; exact hnot ⟨x, rfl⟩
        · rintro ⟨x', hx'N, heq⟩
          exact hxN (hinj heq ▸ hx'N)
    rw [hcomp_eq]
    have h1 : IsEventuallyRegCF (({u} : Language Γ) * omegaPow' V)ᶜ := by
      apply isRegular_isEventuallyRegCF
      apply isRegular_compl
      by_cases hΓ : IsEmpty Γ
      · rw [ωLanguage.eq_bot_ofIsEmpty (p := ({u} : Language Γ) * omegaPow' V)]
        exact ωLanguage.IsRegular.bot
      · rw [not_isEmpty_iff] at hΓ
        have : Inhabited Γ := Classical.inhabited_of_nonempty hΓ
        rw [omegaPow'_eq_omegaPow]
        exact ωLanguage.IsRegular.hmul hu_reg (ωLanguage.IsRegular.omegaPow hV_reg)
    have h2 : IsEventuallyRegCF ((({u} : Language Γ) * homImage h langC) * omegaPow' V) := by
      rw [isEventuallyRegCF_iff]
      refine ⟨1, fun _ => {u} * homImage h langC, fun _ => V, fun _ =>
        ⟨isContextFree_mul (isContextFree_singleton u)
          (isContextFree_homImage h langC_isContextFree), hV_reg⟩, ?_⟩
      simp
    exact h1.sup h2
  · -- `H_{u,v,w} ∈ Λ`
    rw [inLambda_iff]
    -- Find first index `k < v.val.length` where `v.val[k] ≠ w.val[k]`
    have hex_k : ∃ k : ℕ, ∃ h : k < v.val.length,
        v.val[k]'h ≠ w.val[k]'(by rw [← hlen']; exact h) := by
      by_contra hall
      push Not at hall
      apply hne
      apply NonemptyWord.ext
      apply List.ext_getElem hlen'
      intro k hk1 hk2
      exact hall k hk1
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_lt : k < v.val.length := hk_spec.1
    have hk_ne : v.val[k]'hk_lt ≠ w.val[k]'(by rw [← hlen']; exact hk_lt) := hk_spec.2
    have hk_eq : ∀ j (hj : j < k),
        v.val[j]'(lt_trans hj hk_lt) = w.val[j]'(by rw [← hlen']; exact lt_trans hj hk_lt) := by
      intro j hj
      by_contra hne_j
      exact Nat.find_min hex_k hj ⟨lt_trans hj hk_lt, hne_j⟩
    have hchi_cmp : ∀ x y : ωSequence (Fin 2), OmegaLex.mk x < OmegaLex.mk y →
        (v.val[k]'hk_lt < w.val[k]'(by rw [← hlen']; exact hk_lt) →
          OmegaLex.mk (chiMap u v w x) < OmegaLex.mk (chiMap u v w y)) ∧
        (w.val[k]'(by rw [← hlen']; exact hk_lt) < v.val[k]'hk_lt →
          OmegaLex.mk (chiMap u v w y) < OmegaLex.mk (chiMap u v w x)) := by
      intro x y hxy
      rw [OmegaLex.lt_iff] at hxy
      obtain ⟨m, hm_eq, hm_lt⟩ := hxy
      obtain ⟨hxm0, hym1⟩ := fin2_lt_iff.mp hm_lt
      have hpref : ∀ i < u.length + m * v.val.length + k,
          chiMap u v w x i = chiMap u v w y i := by
        intro i hi
        by_cases hiu : i < u.length
        · simp only [chiMap, ωSequence.get_append_left _ _ _ hiu]
        · set off := i - u.length
          set blk := off / v.val.length
          set rem := off % v.val.length
          have hrem : rem < v.val.length := Nat.mod_lt _ v.val_length_pos
          have hi_eq : i = u.length + blk * v.val.length + rem := by
            have hdm := Nat.div_add_mod off v.val.length
            rw [Nat.mul_comm] at hdm
            change blk * v.val.length + rem = off at hdm
            omega
          have hget : ∀ z : ωSequence (Fin 2),
              chiMap u v w z i = (if z blk = 0 then v else w).val[rem]'(by
                by_cases hz : z blk = 0 <;> simp [hz, ← hlen', hrem]) := by
            intro z
            have hb := chiMap_extract_block u hlen z blk
            have hrem' : rem < (u.length + (blk + 1) * v.val.length) -
                (u.length + blk * v.val.length) := by
              rw [Nat.succ_mul]; omega
            have hget_ex := ωSequence.get_extract (xs := chiMap u v w z)
              (m := u.length + blk * v.val.length) (n := u.length + (blk + 1) * v.val.length)
              (k := rem) hrem'
            rw [← hi_eq] at hget_ex
            have := congrArg (fun l => l[rem]?) hb
            rw [List.getElem?_eq_getElem (by rw [ωSequence.length_extract]; exact hrem'),
              List.getElem?_eq_getElem (by
                by_cases hz : z blk = 0 <;> simp [hz, ← hlen', hrem])] at this
            exact hget_ex.symm.trans (Option.some.inj this)
          rw [hget x, hget y]
          by_cases hbm : blk < m
          · simp only [hm_eq blk hbm]
          · have hbm_eq : blk = m := by
              have hle : blk * v.val.length ≤ off := Nat.div_mul_le_self _ _
              have : blk < m + 1 := by
                by_contra hge
                push Not at hge
                have h1 : (m + 1) * v.val.length ≤ blk * v.val.length :=
                  Nat.mul_le_mul_right _ hge
                rw [Nat.succ_mul] at h1
                omega
              omega
            have hrem_k : rem < k := by rw [hbm_eq] at hi_eq; omega
            simp only [hbm_eq, hxm0, hym1, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
            exact hk_eq rem hrem_k
      have hat_k : chiMap u v w x (u.length + m * v.val.length + k) = v.val[k]'hk_lt ∧
          chiMap u v w y (u.length + m * v.val.length + k) =
            w.val[k]'(by rw [← hlen']; exact hk_lt) := by
        have hget_at : ∀ z : ωSequence (Fin 2),
            chiMap u v w z (u.length + m * v.val.length + k) =
              (if z m = 0 then v else w).val[k]'(by
                by_cases hz : z m = 0 <;> simp [hz, ← hlen', hk_lt]) := by
          intro z
          have hb := chiMap_extract_block u hlen z m
          have hk' : k < (u.length + (m + 1) * v.val.length) -
              (u.length + m * v.val.length) := by rw [Nat.succ_mul]; omega
          have hget_ex := ωSequence.get_extract (xs := chiMap u v w z)
            (m := u.length + m * v.val.length) (n := u.length + (m + 1) * v.val.length)
            (k := k) hk'
          have := congrArg (fun l => l[k]?) hb
          rw [List.getElem?_eq_getElem (by rw [ωSequence.length_extract]; exact hk'),
            List.getElem?_eq_getElem (by
              by_cases hz : z m = 0 <;> simp [hz, ← hlen', hk_lt])] at this
          exact hget_ex.symm.trans (Option.some.inj this)
        exact ⟨by simpa [hxm0] using hget_at x,
          by simpa [hym1, show (1 : Fin 2) ≠ 0 by decide] using hget_at y⟩
      constructor
      · intro hlt
        rw [OmegaLex.lt_iff]
        exact ⟨u.length + m * v.val.length + k, hpref, by rw [hat_k.1, hat_k.2]; exact hlt⟩
      · intro hlt
        rw [OmegaLex.lt_iff]
        exact ⟨u.length + m * v.val.length + k, fun i hi => (hpref i hi).symm,
          by rw [hat_k.1, hat_k.2]; exact hlt⟩
    obtain ⟨eN⟩ := inLambda_iff.mp lemma_almost_disjoint.2.2.1
    rcases lt_or_gt_of_ne hk_ne with hvw | hwv
    · refine ⟨OrderEmbedding.ofStrictMono
        (fun r : ℝ => ⟨OmegaLex.mk (chiMap u v w (eN r).val.val),
          ⟨(eN r).val.val, (eN r).property, rfl⟩⟩) ?_⟩
      intro r s hrs
      exact (hchi_cmp _ _ (eN.strictMono hrs)).1 hvw
    · refine ⟨OrderEmbedding.ofStrictMono
        (fun r : ℝ => ⟨OmegaLex.mk (chiMap u v w (eN (-r)).val.val),
          ⟨(eN (-r)).val.val, (eN (-r)).property, rfl⟩⟩) ?_⟩
      intro r s hrs
      have hneg : -s < -r := neg_lt_neg hrs
      exact (hchi_cmp _ _ (eN.strictMono hneg)).2 hwv

/-- Lemma `L-H` (`main.tex:573-577`):
for nonempty words `u, v, w` with `|v| = |w|` and `v ≠ w`, the language `H_{u,v,w}` belongs to
`co-ωerCF ∩ Λ`. -/
theorem lemma_H {Γ : Type} [Finite Γ] [LinearOrder Γ]
    (u v w : NonemptyWord Γ) (hlen : v.length = w.length) (hne : v ≠ w) :
    IsCoEventuallyRegCF (languageH u.val v w) ∧ InLambda (languageH u.val v w) :=
  languageH_mem_cerCF_inter_lambda_list u.val hlen hne

end Papers.arxiv_0912_2625
