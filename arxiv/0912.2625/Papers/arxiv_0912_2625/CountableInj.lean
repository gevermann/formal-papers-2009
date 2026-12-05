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
public import Papers.arxiv_0912_2625.UncountableRamsey
import Cslib.Computability.Automata.NA.Pair
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Injective Ultimately-Periodic Presentations for Countable ω-Automatic Structures

This module proves the Bárány–Kaiser–Rubin injective-presentation theorem for countable
`ω`-automatic structures (`main.tex:419-420`, `main.tex:811`):

## Main results

- `periodicWord`: the ultimately periodic `ω`-word `u ++ω v^ω`.
- `periodicWord_get_add_mul`: periodicity of `NonemptyWord.flatten (ωSequence.const v)`.
- `countable_omegaAutomatic_inj_presentation`: every countable `ω`-automatic quotient `(L, h)`
  admits an `ω`-regular subdomain `L' ≤ L` on which `h` is bijective and every word in `L'` is
  ultimately equal to one of finitely many ultimately periodic words `u_j ++ω v_j^ω`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Set Filter
open scoped Cardinal

/-- The ultimately periodic `ω`-word `u ++ω v^ω`. -/
def periodicWord {Γ : Type*} (u : List Γ) (v : NonemptyWord Γ) : ωSequence Γ :=
  u ++ω NonemptyWord.flatten (ωSequence.const v)

theorem periodicWord_eq {Γ : Type*} (u : List Γ) (v : NonemptyWord Γ) :
    periodicWord u v = u ++ω NonemptyWord.flatten (ωSequence.const v) := by
  rfl

/-- Indexing into the purely periodic `ω`-word `v^ω` reduces modulo `|v|`. -/
theorem flatten_const_get {Γ : Type*} (v : NonemptyWord Γ) (k : ℕ) :
    NonemptyWord.flatten (ωSequence.const v) k =
      v.val[k % v.val.length]'(Nat.mod_lt k v.val_length_pos) := by
  have hcum : ∀ m, NonemptyWord.cumLen (ωSequence.const v) m = m * v.val.length := by
    intro m; induction m with
    | zero => simp [NonemptyWord.cumLen_zero]
    | succ m ih => rw [NonemptyWord.cumLen_succ, ih, Nat.succ_mul]; rfl
  set q := k / v.val.length
  set r := k % v.val.length
  have hr : r < v.val.length := Nat.mod_lt k v.val_length_pos
  have hk_eq : k = NonemptyWord.cumLen (ωSequence.const v) q + r := by
    rw [hcum q]
    have hdm := Nat.div_add_mod k v.val.length
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  rw [hk_eq, NonemptyWord.flatten_get_add (ωSequence.const v) q r hr]
  congr 1
  rw [hcum q, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Periodicity of `v^ω`: shifting by any multiple of `|v|` leaves `v^ω` unchanged. -/
theorem flatten_const_get_add_mul {Γ : Type*} (v : NonemptyWord Γ) (m k : ℕ) :
    NonemptyWord.flatten (ωSequence.const v) (m * v.val.length + k) =
      NonemptyWord.flatten (ωSequence.const v) k := by
  rw [flatten_const_get, flatten_const_get]
  congr 1
  rw [Nat.mul_add_mod']

/-- The strict agreement-threshold comparison
`∃ n, (∀ k ≥ n, z₁ k = y₀ k) ∧ (∃ k ≥ n, z₂ k ≠ y₀ k)` against a fixed ultimately periodic word
`y₀ = u ++ω v^ω` is `ω`-automatic. -/
private theorem agreeIndex_lt_isOmegaAutomatic {Γ : Type} (u : List Γ) (v : NonemptyWord Γ) :
    IsOmegaAutomaticBinRel fun z₁ z₂ : ωSequence Γ =>
      ∃ n : ℕ, (∀ k ≥ n, z₁ k = periodicWord u v k) ∧
        (∃ k ≥ n, z₂ k ≠ periodicWord u v k) := by
  rw [isOmegaAutomaticBinRel_iff]
  set N := u.length + v.val.length
  have hN_pos : 0 < N := by have := v.val_length_pos; omega
  let step : Fin N → Fin N := fun t =>
    if h : t.1 + 1 < N then ⟨t.1 + 1, h⟩ else ⟨u.length, by have := v.val_length_pos; omega⟩
  let sym : Fin N → Γ := fun t =>
    if h : t.1 < u.length then u[t.1]'h else v.val[t.1 - u.length]'(by omega)
  let posOf : ℕ → Fin N := fun k => step^[k] ⟨0, hN_pos⟩
  have hpos_succ : ∀ k, posOf (k + 1) = step (posOf k) :=
    fun k => Function.iterate_succ_apply' step k _
  have hpos_val : ∀ k, (posOf k).1 =
      if k < u.length then k else u.length + (k - u.length) % v.val.length := by
    intro k
    induction k with
    | zero =>
      simp only [posOf, Function.iterate_zero, id_eq]
      split_ifs with h
      · rfl
      · have hu0 : u.length = 0 := by omega
        simp [hu0]
    | succ k ih =>
      rw [hpos_succ]
      dsimp only [step]
      by_cases h1 : k < u.length
      · simp only [h1, ↓reduceIte] at ih
        by_cases h2 : k + 1 < u.length
        · have hlt : (posOf k).1 + 1 < N := by have := v.val_length_pos; omega
          have hstep : (if h : (posOf k).1 + 1 < N then (⟨(posOf k).1 + 1, h⟩ : Fin N)
              else ⟨u.length, by have := v.val_length_pos; omega⟩).1 = (posOf k).1 + 1 := by
            simp only [hlt, ↓reduceDIte]
          simp only [h2, ↓reduceIte]
          rw [hstep, ih]
        · have hkeq : k + 1 = u.length := by omega
          have hlt : (posOf k).1 + 1 < N := by have := v.val_length_pos; omega
          have hstep : (if h : (posOf k).1 + 1 < N then (⟨(posOf k).1 + 1, h⟩ : Fin N)
              else ⟨u.length, by have := v.val_length_pos; omega⟩).1 = (posOf k).1 + 1 := by
            simp only [hlt, ↓reduceDIte]
          simp only [hkeq, lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
          rw [hstep]; omega
      · simp only [h1, ↓reduceIte] at ih
        have h2 : ¬ (k + 1 < u.length) := by omega
        simp only [h2, ↓reduceIte]
        have hrem_lt : (k - u.length) % v.val.length < v.val.length :=
          Nat.mod_lt _ v.val_length_pos
        have hsub : k + 1 - u.length = (k - u.length) + 1 := by omega
        rw [hsub]
        by_cases hwrap : (posOf k).1 + 1 < N
        · have hstep : (if h : (posOf k).1 + 1 < N then (⟨(posOf k).1 + 1, h⟩ : Fin N)
              else ⟨u.length, by have := v.val_length_pos; omega⟩).1 = (posOf k).1 + 1 := by
            simp only [hwrap, ↓reduceDIte]
          rw [hstep]
          have hlt_v : (k - u.length) % v.val.length + 1 < v.val.length := by omega
          have hv_gt1 : 1 < v.val.length := by omega
          have hmod : ((k - u.length) + 1) % v.val.length = (k - u.length) % v.val.length + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hv_gt1, Nat.mod_eq_of_lt hlt_v]
          rw [ih, hmod]; omega
        · have hstep : (if h : (posOf k).1 + 1 < N then (⟨(posOf k).1 + 1, h⟩ : Fin N)
              else ⟨u.length, by have := v.val_length_pos; omega⟩).1 = u.length := by
            simp only [hwrap, ↓reduceDIte]
          rw [hstep]
          have heq_v : (k - u.length) % v.val.length + 1 = v.val.length := by omega
          have hmod : ((k - u.length) + 1) % v.val.length = 0 := by
            by_cases hv1 : v.val.length = 1
            · rw [hv1, Nat.mod_one]
            · have hv_gt1 : 1 < v.val.length := by have := v.val_length_pos; omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt hv_gt1, heq_v, Nat.mod_self]
          rw [hmod, Nat.add_zero]
  have hsym_eq : ∀ k, sym (posOf k) = periodicWord u v k := fun k => by
    dsimp only [sym, periodicWord]
    by_cases hk : k < u.length
    · have hp : (posOf k).1 = k := by rw [hpos_val]; simp only [hk, ↓reduceIte]
      have hlt : (posOf k).1 < u.length := hp.symm ▸ hk
      simp only [hlt, ↓reduceDIte, ωSequence.get_append_left k u _ hk]
      congr 1
    · have hp : (posOf k).1 = u.length + (k - u.length) % v.val.length := by
        rw [hpos_val]; simp only [hk, ↓reduceIte]
      have hge : ¬ ((posOf k).1 < u.length) := by omega
      simp only [hge, ↓reduceDIte]
      have hk_eq : k = u.length + (k - u.length) := by omega
      conv_rhs => rw [hk_eq, ωSequence.get_append_right (k - u.length) u]
      rw [flatten_const_get]
      congr 1; omega
  let na : NA.Buchi (Fin N × Fin 3) (Γ × Γ) :=
    { Tr := fun s p t =>
        t.1 = step s.1 ∧
          ((s.2 = 0 ∧ t.2 = 0) ∨
           (s.2 = 0 ∧ t.2 = 1 ∧ p.1 = sym s.1 ∧ p.2 = sym s.1) ∨
           (s.2 = 0 ∧ t.2 = 2 ∧ p.1 = sym s.1 ∧ p.2 ≠ sym s.1) ∨
           (s.2 = 1 ∧ t.2 = 1 ∧ p.1 = sym s.1 ∧ p.2 = sym s.1) ∨
           (s.2 = 1 ∧ t.2 = 2 ∧ p.1 = sym s.1 ∧ p.2 ≠ sym s.1) ∨
           (s.2 = 2 ∧ t.2 = 2 ∧ p.1 = sym s.1))
      start := {(⟨0, hN_pos⟩, 0)}
      accept := { s | s.2 = 2 } }
  refine ⟨Fin N × Fin 3, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext; intro z
  change (∃ ss, na.Run z ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
    ∃ n : ℕ, (∀ k ≥ n, (z.map Prod.fst) k = periodicWord u v k) ∧
      (∃ k ≥ n, (z.map Prod.snd) k ≠ periodicWord u v k)
  have hfin3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := fun s => by
    have hs := s.2
    by_cases h0' : s.1 = 0
    · left; exact Fin.ext h0'
    · by_cases h1' : s.1 = 1
      · right; left; exact Fin.ext h1'
      · right; right; exact Fin.ext (by omega)
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
    have hpos_ss : ∀ k, (ss k).1 = posOf k := by
      intro k; induction k with
      | zero => exact congrArg Prod.fst h0
      | succ k ih => rw [(htr k).1, ih, hpos_succ]
    have hmono : ∀ k, (ss k).2 ≤ (ss (k + 1)).2 := fun k => by
      have h := (htr k).2
      rcases hfin3 (ss k).2 with h1 | h1 | h1 <;> rcases hfin3 (ss (k + 1)).2 with h2 | h2 | h2 <;>
        simp_all
    have hss_mono : Monotone (fun k => (ss k).2) := monotone_nat_of_le_succ hmono
    obtain ⟨k₂, _, hk₂⟩ := Filter.frequently_atTop.mp hacc 0
    have hex_pos : ∃ k, 0 < (ss k).2 := ⟨k₂, by rw [show (ss k₂).2 = 2 from hk₂]; decide⟩
    classical
    let n₁ := Nat.find hex_pos
    have hn₁_pos : 0 < (ss n₁).2 := Nat.find_spec hex_pos
    have hn₁_gt0 : 0 < n₁ := by
      by_contra h; have : n₁ = 0 := by omega
      rw [this, show (ss 0).2 = 0 from congrArg Prod.snd h0] at hn₁_pos
      exact absurd hn₁_pos (by decide)
    have hn₁_prev : (ss (n₁ - 1)).2 = 0 := by
      have hnot := Nat.find_min hex_pos (Nat.sub_lt hn₁_gt0 Nat.zero_lt_one)
      rcases hfin3 (ss (n₁ - 1)).2 with h | h | h
      · exact h
      · rw [h] at hnot; exact absurd (by decide) hnot
      · rw [h] at hnot; exact absurd (by decide) hnot
    refine ⟨n₁ - 1, fun k hk => ?_, ?_⟩
    · have htr_k := (htr k).2
      have hge1 : 1 ≤ (ss (k + 1)).2 := by
        have hle : (ss n₁).2 ≤ (ss (k + 1)).2 := hss_mono (by omega)
        rcases hfin3 (ss n₁).2 with h | h | h
        · rw [h] at hn₁_pos; exact absurd hn₁_pos (by decide)
        · rwa [h] at hle
        · rw [h] at hle; exact le_trans (by decide) hle
      have h1 : (z k).1 = sym (ss k).1 := by
        rcases hfin3 (ss k).2 with ha | ha | ha <;> rcases hfin3 (ss (k +
          1)).2 with hb | hb | hb <;>
          simp_all
      simpa [ωSequence.get_map, hpos_ss k, hsym_eq k] using h1
    · -- Find the first index `k₃` where `(ss k₃).2 = 2`; then `k₃ - 1 ≥ n₁ - 1` has `z₂ ≠ y₀`
      have hex2 : ∃ k, (ss k).2 = 2 := ⟨k₂, hk₂⟩
      let k₃ := Nat.find hex2
      have hk₃ : (ss k₃).2 = 2 := Nat.find_spec hex2
      have hk₃_ge : n₁ ≤ k₃ := Nat.find_min' hex_pos (by rw [hk₃]; decide)
      have hk₃_pos : 0 < k₃ := by omega
      have hprev3 : (ss (k₃ - 1)).2 ≠ 2 := Nat.find_min hex2 (Nat.sub_lt hk₃_pos Nat.zero_lt_one)
      have htr3 := (htr (k₃ - 1)).2
      rw [Nat.sub_add_cancel hk₃_pos, hk₃] at htr3
      have hneq : (z (k₃ - 1)).2 ≠ sym (ss (k₃ - 1)).1 := by
        rcases hfin3 (ss (k₃ - 1)).2 with ha | ha | ha <;> simp_all
      refine ⟨k₃ - 1, by omega, ?_⟩
      simpa [ωSequence.get_map, hpos_ss (k₃ - 1), hsym_eq (k₃ - 1)] using hneq
  · rintro ⟨n, h1, ⟨m, hm_ge, hm_ne⟩⟩
    classical
    have hex_ne : ∃ k, n ≤ k ∧ (z.map Prod.snd) k ≠ periodicWord u v k := ⟨m, hm_ge, hm_ne⟩
    let m₀ := Nat.find hex_ne
    have hm₀_ge : n ≤ m₀ := (Nat.find_spec hex_ne).1
    have hm₀_ne : (z m₀).2 ≠ sym (posOf m₀) := by
      have hspec := (Nat.find_spec hex_ne).2
      rw [ωSequence.get_map, ← hsym_eq m₀] at hspec
      exact hspec
    have hm₀_min : ∀ k, n ≤ k → k < m₀ → (z k).2 = sym (posOf k) := fun k hk1 hk2 => by
      by_contra hne
      exact Nat.find_min hex_ne hk2 ⟨hk1, by simpa [ωSequence.get_map, hsym_eq k] using hne⟩
    let ss : ωSequence (Fin N × Fin 3) := ωSequence.mk fun k =>
      (posOf k, if k ≤ n then 0 else if k ≤ m₀ then 1 else 2)
    refine ⟨ss, ⟨?_, fun k => ⟨by simp [ss, hpos_succ], ?_⟩⟩, ?_⟩
    · change (posOf 0, if 0 ≤ n then (0 : Fin 3) else if 0 ≤ m₀ then 1 else 2) = (⟨0, hN_pos⟩, 0)
      simp [posOf]
    · have h1k : ∀ k ≥ n, (z k).1 = sym (posOf k) := fun k hk => by
        simpa [ωSequence.get_map, hsym_eq k] using h1 k hk
      by_cases hk1 : k < n
      · have hs1 : (ss k).2 = 0 := by simp [ss, hk1.le]
        have hs2 : (ss (k + 1)).2 = 0 := by simp [ss, show k + 1 ≤ n by omega]
        rw [hs1, hs2]; left; exact ⟨rfl, rfl⟩
      · by_cases hk2 : k = n
        · subst hk2
          have hs1 : (ss k).2 = 0 := by simp [ss]
          by_cases hkm : k = m₀
          · have hs2 : (ss (k + 1)).2 = 2 := by
              simp [ss, show ¬ (k + 1 ≤ k) by omega, show ¬ (k + 1 ≤ m₀) by omega]
            rw [hs1, hs2]; right; right; left
            exact ⟨rfl, rfl, h1k k le_rfl, hkm ▸ hm₀_ne⟩
          · have hs2 : (ss (k + 1)).2 = 1 := by
              simp [ss, show ¬ (k + 1 ≤ k) by omega, show k + 1 ≤ m₀ by omega]
            rw [hs1, hs2]; right; left
            exact ⟨rfl, rfl, h1k k le_rfl, hm₀_min k le_rfl (by omega)⟩
        · by_cases hk3 : k < m₀
          · have hs1 : (ss k).2 = 1 := by simp [ss, show ¬ (k ≤ n) by omega, hk3.le]
            have hs2 : (ss (k + 1)).2 = 1 := by
              simp [ss, show ¬ (k + 1 ≤ n) by omega, show k + 1 ≤ m₀ by omega]
            rw [hs1, hs2]; right; right; right; left
            exact ⟨rfl, rfl, h1k k (by omega), hm₀_min k (by omega) hk3⟩
          · by_cases hk4 : k = m₀
            · have hs1 : (ss k).2 = 1 := by
                simp [ss, show ¬ (k ≤ n) by omega, show k ≤ m₀ by omega]
              have hs2 : (ss (k + 1)).2 = 2 := by
                simp [ss, show ¬ (k + 1 ≤ n) by omega, show ¬ (k + 1 ≤ m₀) by omega]
              rw [hs1, hs2]; right; right; right; right; left
              exact ⟨rfl, rfl, h1k k (by omega), hk4 ▸ hm₀_ne⟩
            · have hs1 : (ss k).2 = 2 := by
                simp [ss, show ¬ (k ≤ n) by omega, show ¬ (k ≤ m₀) by omega]
              have hs2 : (ss (k + 1)).2 = 2 := by
                simp [ss, show ¬ (k + 1 ≤ n) by omega, show ¬ (k + 1 ≤ m₀) by omega]
              rw [hs1, hs2]; right; right; right; right; right
              exact ⟨rfl, rfl, h1k k (by omega)⟩
    · rw [Filter.frequently_atTop]
      intro M
      refine ⟨max M (m₀ + 1), le_max_left _ _, ?_⟩
      have hge : m₀ + 1 ≤ max M (m₀ + 1) := le_max_right _ _
      change (ss (max M (m₀ + 1))).2 = 2
      simp [ss, show ¬ (max M (m₀ + 1) ≤ n) by omega, show ¬ (max M (m₀ + 1) ≤ m₀) by omega]

/-- Bárány–Kaiser–Rubin injective-presentation theorem for countable `ω`-automatic structures:
every countable `ω`-automatic quotient `(L, h)` admits an `ω`-regular subdomain `L' ≤ L` on which
`h` is bijective and every word in `L'` is ultimately equal to one of finitely many ultimately
periodic words `periodicWord (us j) (vs j)`. -/
theorem countable_omegaAutomatic_inj_presentation {Γ : Type} [Finite Γ] {V : Type}
    {L : ωLanguage Γ} (hL : L.IsRegular)
    (h : ωSequence Γ → V) (hsurj : ∀ v : V, ∃ x ∈ L, h x = v)
    (heq : IsOmegaAutomaticBinRel fun x y => x ∈ L ∧ y ∈ L ∧ h x = h y)
    (hcount : #V ≤ ℵ₀) :
    ∃ (L' : ωLanguage Γ) (m : ℕ) (us : Fin m → List Γ) (vs : Fin m → NonemptyWord Γ),
      L'.IsRegular ∧ L' ≤ L ∧ Set.InjOn h L'.toSet ∧
      (∀ v : V, ∃ x ∈ L', h x = v) ∧
      (∀ x ∈ L', ∃ j : Fin m, ultimatelyEqual (periodicWord (us j) (vs j)) x) := by
  classical
  -- Step 1: By BKR dichotomy, finitely many ultimately periodic `∼_e`-classes hit every `h`-class
  have hcov : ∃ (m : ℕ) (us : Fin m → List Γ) (vs : Fin m → NonemptyWord Γ),
      ∀ y ∈ L, ∃ j : Fin m, ∃ z ∈ L, ultimatelyEqual (periodicWord (us j) (vs j)) z ∧
        h z = h y := by
    rcases omegaAutomatic_equiv_dichotomy hL heq
        (fun _ _ => rfl) (fun _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) with
      ⟨m, us, vs, _, hc⟩ | ⟨u, v, w, hlen, hne, _, hdist⟩
    · exact ⟨m, us, vs, hc⟩
    · exfalso
      have hN_card : #(languageN.toSet) = 𝔠 :=
        inLambda_card_continuum lemma_almost_disjoint.2.2.1
      have hinj : Function.Injective (fun x : languageN.toSet => h (chiMap u.val v w x.1)) := by
        intro x₁ x₂ hEq
        by_contra hne_x
        have hne_chi : chiMap u.val v w x₁.1 ≠ chiMap u.val v w x₂.1 := fun h' =>
          hne_x (Subtype.ext (chiMap_injective u.val hlen hne h'))
        exact hdist _ (mem_languageH_iff.mpr ⟨x₁.1, x₁.2, rfl⟩)
          _ (mem_languageH_iff.mpr ⟨x₂.1, x₂.2, rfl⟩) hne_chi hEq
      have hle : 𝔠 ≤ #V := hN_card ▸ Cardinal.mk_le_of_injective hinj
      exact not_lt_of_ge (le_trans hle hcount) Cardinal.aleph0_lt_continuum
  obtain ⟨m, us, vs, hcov⟩ := hcov
  let ys : Fin m → ωSequence Γ := fun j => periodicWord (us j) (vs j)
  -- Step 2: Partition `K = ⋃_j (L ∩ [ys j]_{∼_e})` into disjoint `ω`-regular pieces `D j`
  let C : Fin m → ωLanguage Γ := fun j =>
    L ⊓ ωLanguage.ofSet { z | ∃ w ∈ ωLanguage.ofSet {ys j}, ultimatelyEqual w z }
  have hC_reg : ∀ j : Fin m, (C j).IsRegular := fun j =>
    hL.inf ((ultimatelyEqual_isOmegaAutomatic Γ).image_regular
      (isRegular_singleton_ultimately_periodic (us j) (vs j)))
  have hC_iff : ∀ j z, z ∈ C j ↔ z ∈ L ∧ ultimatelyEqual (ys j) z := fun j z => by
    change (z ∈ L ∧ ∃ w, w = ys j ∧ ultimatelyEqual w z) ↔ _
    constructor
    · rintro ⟨hzL, _, rfl, hue⟩; exact ⟨hzL, hue⟩
    · rintro ⟨hzL, hue⟩; exact ⟨hzL, ys j, rfl, hue⟩
  let D : Fin m → ωLanguage Γ := fun j =>
    C j ⊓ (⨆ i ∈ { i : Fin m | i < j }, C i)ᶜ
  have hD_reg : ∀ j : Fin m, (D j).IsRegular := fun j =>
    (hC_reg j).inf (isRegular_compl (ωLanguage.IsRegular.iSup fun i _ => hC_reg i))
  have hD_iff : ∀ j z, z ∈ D j ↔ z ∈ C j ∧ ∀ i < j, z ∉ C i := fun j z => by
    simp only [D, ωLanguage.mem_inf, ωLanguage.mem_compl, ωLanguage.mem_iSup, not_exists]
    rfl
  let K : ωLanguage Γ := ⨆ j ∈ (Set.univ : Set (Fin m)), D j
  have hK_reg : K.IsRegular := ωLanguage.IsRegular.iSup fun j _ => hD_reg j
  have hK_iff : ∀ z, z ∈ K ↔ ∃ j : Fin m, z ∈ C j := by
    intro z
    simp only [K, ωLanguage.mem_iSup, Set.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, (hD_iff j z).mp hj |>.1⟩
    · rintro ⟨j, hj⟩
      have hex : ∃ n : ℕ, ∃ hn : n < m, z ∈ C ⟨n, hn⟩ := ⟨j.1, j.2, hj⟩
      let n₀ := Nat.find hex
      have hn₀ := Nat.find_spec hex
      refine ⟨⟨n₀, hn₀.1⟩, (hD_iff _ z).mpr ⟨hn₀.2, fun i hi hiC => ?_⟩⟩
      exact Nat.find_min hex hi ⟨i.2, hiC⟩
  have hD_disj : ∀ j₁ j₂ z, z ∈ D j₁ → z ∈ D j₂ → j₁ = j₂ := by
    intro j₁ j₂ z h1 h2
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · exact absurd ((hD_iff j₁ z).mp h1).1 (((hD_iff j₂ z).mp h2).2 j₁ hlt)
    · exact heq
    · exact absurd ((hD_iff j₂ z).mp h2).1 (((hD_iff j₁ z).mp h1).2 j₂ hgt)
  -- Step 3: Put a `LinearOrder` on `Γ` (from `[Finite Γ]`) and define the `ω`-automatic well-order
  -- `prec`
  obtain ⟨NΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin Γ
  let _ : LinearOrder Γ := LinearOrder.lift' eΓ eΓ.injective
  let agreeLT : Fin m → ωSequence Γ → ωSequence Γ → Prop := fun j z₁ z₂ =>
    ∃ n : ℕ, (∀ k ≥ n, z₁ k = ys j k) ∧ (∃ k ≥ n, z₂ k ≠ ys j k)
  let prec : ωSequence Γ → ωSequence Γ → Prop := fun z₁ z₂ =>
    (∃ j₁ : Fin m, ∃ j₂ : Fin m, j₁ < j₂ ∧ z₁ ∈ D j₁ ∧ z₂ ∈ D j₂) ∨
    (∃ j : Fin m, z₁ ∈ D j ∧ z₂ ∈ D j ∧
      (agreeLT j z₁ z₂ ∨ (¬ agreeLT j z₂ z₁ ∧ omegaLexLT z₁ z₂)))
  -- Show `prec` is `ω`-automatic
  have hprec_auto : IsOmegaAutomaticBinRel prec := by
    have h1 : IsOmegaAutomaticBinRel fun z₁ z₂ =>
        ∃ p : { p : Fin m × Fin m // p.1 < p.2 }, z₁ ∈ D p.1.1 ∧ z₂ ∈ D p.1.2 := by
      rw [isOmegaAutomaticBinRel_iff]
      have hEq : ωLanguage.ofSet { z : ωSequence (Γ × Γ) |
          ∃ p : { p : Fin m × Fin m // p.1 < p.2 },
            z.map Prod.fst ∈ D p.1.1 ∧ z.map Prod.snd ∈ D p.1.2 } =
          ⨆ p ∈ (Set.univ : Set { p : Fin m × Fin m // p.1 < p.2 }),
            ωLanguage.ofSet { z : ωSequence (Γ × Γ) |
              z.map Prod.fst ∈ D p.1.1 ∧ z.map Prod.snd ∈ D p.1.2 } := by
        apply ωLanguage.mem_ext; intro z
        simp only [ωLanguage.mem_iSup, Set.mem_univ, exists_prop, true_and]; rfl
      rw [hEq]
      exact ωLanguage.IsRegular.iSup fun p _ =>
        (isOmegaAutomaticBinRel_iff).mp (isOmegaAutomaticBinRel_prod (hD_reg p.1.1) (hD_reg p.1.2))
    have h2 : IsOmegaAutomaticBinRel fun z₁ z₂ =>
        ∃ j : Fin m, z₁ ∈ D j ∧ z₂ ∈ D j ∧
          (agreeLT j z₁ z₂ ∨ (¬ agreeLT j z₂ z₁ ∧ omegaLexLT z₁ z₂)) := by
      rw [isOmegaAutomaticBinRel_iff]
      have hEq : ωLanguage.ofSet { z : ωSequence (Γ × Γ) |
          ∃ j : Fin m, z.map Prod.fst ∈ D j ∧ z.map Prod.snd ∈ D j ∧
            (agreeLT j (z.map Prod.fst) (z.map Prod.snd) ∨
              (¬ agreeLT j (z.map Prod.snd) (z.map Prod.fst) ∧
                omegaLexLT (z.map Prod.fst) (z.map Prod.snd))) } =
          ⨆ j ∈ (Set.univ : Set (Fin m)),
            ωLanguage.ofSet { z : ωSequence (Γ × Γ) |
              (z.map Prod.fst ∈ D j ∧ z.map Prod.snd ∈ D j) ∧
              (agreeLT j (z.map Prod.fst) (z.map Prod.snd) ∨
                (¬ agreeLT j (z.map Prod.snd) (z.map Prod.fst) ∧
                  omegaLexLT (z.map Prod.fst) (z.map Prod.snd))) } := by
        apply ωLanguage.mem_ext; intro z
        simp only [ωLanguage.mem_iSup, Set.mem_univ, exists_prop, true_and]
        exact exists_congr fun j => and_assoc.symm
      rw [hEq]
      refine ωLanguage.IsRegular.iSup fun j _ => ?_
      have hag := agreeIndex_lt_isOmegaAutomatic (us j) (vs j)
      have hbin := (isOmegaAutomaticBinRel_prod (hD_reg j) (hD_reg j)).and
        (hag.or (hag.swap.not.and (omegaLexLT_isOmegaAutomatic Γ)))
      exact (isOmegaAutomaticBinRel_iff).mp hbin
    have h1' : IsOmegaAutomaticBinRel fun z₁ z₂ =>
        ∃ j₁ : Fin m, ∃ j₂ : Fin m, j₁ < j₂ ∧ z₁ ∈ D j₁ ∧ z₂ ∈ D j₂ := by
      convert h1 using 1
      funext z₁ z₂; apply propext
      exact ⟨fun ⟨j₁, j₂, hlt, h⟩ => ⟨⟨(j₁, j₂), hlt⟩, h⟩, fun ⟨⟨⟨j₁, j₂⟩, hlt⟩, h⟩ => ⟨j₁, j₂, hlt,
        h⟩⟩
    exact h1'.or h2
  -- Show `prec` is a strict well-order on `K`: characterize via the key `(j, M_j(z), OmegaLex z)`
  have hagree_iff : ∀ (j : Fin m) (z₁ z₂ : ωSequence Γ),
      (h₁ : ultimatelyEqual (ys j) z₁) → (h₂ : ultimatelyEqual (ys j) z₂) →
      (agreeLT j z₁ z₂ ↔
        Nat.find (ultimatelyEqual_iff.mp h₁) < Nat.find (ultimatelyEqual_iff.mp h₂)) := by
    intro j z₁ z₂ h₁ h₂
    set n₁ := Nat.find (ultimatelyEqual_iff.mp h₁)
    set n₂ := Nat.find (ultimatelyEqual_iff.mp h₂)
    have hn₁ : ∀ k ≥ n₁, ys j k = z₁ k := Nat.find_spec (ultimatelyEqual_iff.mp h₁)
    have hn₂ : ∀ k ≥ n₂, ys j k = z₂ k := Nat.find_spec (ultimatelyEqual_iff.mp h₂)
    constructor
    · rintro ⟨n, h1, ⟨k, hk_ge, hk_ne⟩⟩
      have hle1 : n₁ ≤ n := Nat.find_min' (ultimatelyEqual_iff.mp h₁) (fun t ht => (h1 t ht).symm)
      have hlt2 : n < n₂ := by
        by_contra hge; push Not at hge
        exact hk_ne (hn₂ k (le_trans hge hk_ge)).symm
      exact lt_of_le_of_lt hle1 hlt2
    · intro hlt
      refine ⟨n₁, fun k hk => (hn₁ k hk).symm, ?_⟩
      have hnot : ¬ ∀ k ≥ n₁, ys j k = z₂ k := Nat.find_min (ultimatelyEqual_iff.mp h₂) hlt
      push Not at hnot
      obtain ⟨k, hk, hne⟩ := hnot
      exact ⟨k, hk, hne.symm⟩
  -- For any nonempty subset `S ⊆ K`, `S` has a unique `prec`-minimum!
  have hex_min : ∀ S : Set (ωSequence Γ), S.Nonempty → S ⊆ K.toSet →
      ∃ x ∈ S, (∀ y ∈ S, ¬ prec y x) ∧ (∀ y ∈ S, y ≠ x → prec x y) := by
    intro S hS_ne hS_sub
    have hex_j : ∃ n : ℕ, ∃ hn : n < m, ∃ x ∈ S, x ∈ D ⟨n, hn⟩ := by
      obtain ⟨x, hxS⟩ := hS_ne
      obtain ⟨j, hj⟩ := (hK_iff x).mp (hS_sub hxS)
      have hjD : ∃ j', x ∈ D j' := by
        have hxK : x ∈ K := (hK_iff x).mpr ⟨j, hj⟩
        simpa [K, ωLanguage.mem_iSup] using hxK
      obtain ⟨j', hj'⟩ := hjD
      exact ⟨j'.1, j'.2, x, hxS, hj'⟩
    let j₀_val := Nat.find hex_j
    have hj₀_spec := Nat.find_spec hex_j
    let j₀ : Fin m := ⟨j₀_val, hj₀_spec.1⟩
    have hj₀_min : ∀ x ∈ S, ∀ j : Fin m, x ∈ D j → j₀ ≤ j := fun x hxS j hj => by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_j hlt ⟨j.2, x, hxS, hj⟩
    let S₁ : Set (ωSequence Γ) := { x ∈ S | x ∈ D j₀ }
    have hS₁_ne : S₁.Nonempty := hj₀_spec.2
    have hS₁_ue : ∀ x ∈ S₁, ultimatelyEqual (ys j₀) x := fun x hx =>
      ((hC_iff j₀ x).mp ((hD_iff j₀ x).mp hx.2).1).2
    have hex_M : ∃ M : ℕ, ∃ x ∈ S₁, ∀ k ≥ M, ys j₀ k = x k := by
      obtain ⟨x, hx⟩ := hS₁_ne
      obtain ⟨M, hM⟩ := ultimatelyEqual_iff.mp (hS₁_ue x hx)
      exact ⟨M, x, hx, hM⟩
    let M₀ := Nat.find hex_M
    have hM₀_spec := Nat.find_spec hex_M
    let S₂ : Set (ωSequence Γ) := { x ∈ S₁ | ∀ k ≥ M₀, ys j₀ k = x k }
    have hS₂_ne : S₂.Nonempty := hM₀_spec
    have hS₂_M : ∀ x (hx : x ∈ S₂), Nat.find (ultimatelyEqual_iff.mp (hS₁_ue x hx.1)) = M₀ := by
      intro x hx
      apply le_antisymm
      · exact Nat.find_min' _ hx.2
      · exact Nat.find_min' hex_M ⟨x, hx.1, Nat.find_spec (ultimatelyEqual_iff.mp (hS₁_ue x hx.1))⟩
    have hS₁_M_ge : ∀ x (hx : x ∈ S₁), M₀ ≤ Nat.find (ultimatelyEqual_iff.mp (hS₁_ue x hx)) :=
      fun x hx => Nat.find_min' hex_M ⟨x, hx, Nat.find_spec (ultimatelyEqual_iff.mp (hS₁_ue x hx))⟩
    -- `S₂` is finite (determined by its length-`M₀` prefix `x.take M₀ : Fin M₀ → Γ`)!
    have hS₂_fin : S₂.Finite := by
      let proj : S₂ → (Fin M₀ → Γ) := fun x i => x.1 i.1
      have hproj_inj : Function.Injective proj := by
        intro x₁ x₂ hEq
        apply Subtype.ext; ext k
        by_cases hk : k < M₀
        · exact congrFun hEq ⟨k, hk⟩
        · have hk' : M₀ ≤ k := Nat.le_of_not_lt hk
          rw [← x₁.2.2 k hk', x₂.2.2 k hk']
      exact Set.finite_coe_iff.mp (Finite.of_injective proj hproj_inj)
    let F₂ : Finset (OmegaLex Γ) := (hS₂_fin.toFinset).image OmegaLex.mk
    have hF₂_ne : F₂.Nonempty := by
      obtain ⟨x, hx⟩ := hS₂_ne
      exact ⟨OmegaLex.mk x, Finset.mem_image_of_mem _ (hS₂_fin.mem_toFinset.mpr hx)⟩
    let xmin_lex := F₂.min' hF₂_ne
    have hxmin_mem : xmin_lex ∈ F₂ := Finset.min'_mem F₂ hF₂_ne
    obtain ⟨x, hx_to, hx_eq⟩ := Finset.mem_image.mp hxmin_mem
    have hxS₂ : x ∈ S₂ := hS₂_fin.mem_toFinset.mp hx_to
    have hxS : x ∈ S := hxS₂.1.1
    have hxD : x ∈ D j₀ := hxS₂.1.2
    have hx_le : ∀ y ∈ S₂, OmegaLex.mk x ≤ OmegaLex.mk y := fun y hy => by
      rw [hx_eq]
      exact Finset.min'_le F₂ (OmegaLex.mk y)
        (Finset.mem_image_of_mem _ (hS₂_fin.mem_toFinset.mpr hy))
    refine ⟨x, hxS, ?_, ?_⟩
    · intro y hyS hpyx
      rcases hpyx with ⟨j₁, j₂, hlt, hyD1, hxD2⟩ | ⟨j, hyDj, hxDj, hcmp⟩
      · have hj₂ : j₂ = j₀ := hD_disj j₂ j₀ x hxD2 hxD
        subst hj₂
        exact not_lt_of_ge (hj₀_min y hyS j₁ hyD1) hlt
      · have hj : j = j₀ := hD_disj j j₀ x hxDj hxD
        subst hj
        have hyS₁ : y ∈ S₁ := ⟨hyS, hyDj⟩
        have hMy_ge : M₀ ≤ Nat.find (ultimatelyEqual_iff.mp (hS₁_ue y hyS₁)) := hS₁_M_ge y hyS₁
        have hMx_eq : Nat.find (ultimatelyEqual_iff.mp (hS₁_ue x hxS₂.1)) = M₀ := hS₂_M x hxS₂
        rcases hcmp with hag | ⟨hnag, hlex⟩
        · have hlt := (hagree_iff j₀ y x (hS₁_ue y hyS₁) (hS₁_ue x hxS₂.1)).mp hag
          omega
        · have hle_yx : ¬ M₀ < Nat.find (ultimatelyEqual_iff.mp (hS₁_ue y hyS₁)) := by
            intro hlt; apply hnag
            rw [hagree_iff j₀ x y (hS₁_ue x hxS₂.1) (hS₁_ue y hyS₁), hMx_eq]; exact hlt
          have hMy_eq : Nat.find (ultimatelyEqual_iff.mp (hS₁_ue y hyS₁)) = M₀ := by omega
          have hyS₂ : y ∈ S₂ :=
            ⟨hyS₁, hMy_eq ▸ Nat.find_spec (ultimatelyEqual_iff.mp (hS₁_ue y hyS₁))⟩
          exact not_lt_of_ge (hx_le y hyS₂) (OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp hlex))
    · intro y hyS hyx
      have hyK : y ∈ K := hS_sub hyS
      obtain ⟨jy, hyDj⟩ : ∃ jy, y ∈ D jy := by
        simpa [K, ωLanguage.mem_iSup] using hyK
      have hj_le : j₀ ≤ jy := hj₀_min y hyS jy hyDj
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · right
        refine ⟨j₀, hxD, hyDj, ?_⟩
        have hyS₁ : y ∈ S₁ := ⟨hyS, hyDj⟩
        have hMy_ge : M₀ ≤ Nat.find (ultimatelyEqual_iff.mp (hS₁_ue y hyS₁)) := hS₁_M_ge y hyS₁
        have hMx_eq : Nat.find (ultimatelyEqual_iff.mp (hS₁_ue x hxS₂.1)) = M₀ := hS₂_M x hxS₂
        rcases eq_or_lt_of_le hMy_ge with hMy_eq | hMy_gt
        · right
          refine ⟨?_, ?_⟩
          · rw [hagree_iff j₀ y x (hS₁_ue y hyS₁) (hS₁_ue x hxS₂.1), hMx_eq, ← hMy_eq]
            exact lt_irrefl _
          · have hyS₂ : y ∈ S₂ :=
              ⟨hyS₁, hMy_eq ▸ Nat.find_spec (ultimatelyEqual_iff.mp (hS₁_ue y hyS₁))⟩
            have hlt_lex : OmegaLex.mk x < OmegaLex.mk y :=
              lt_of_le_of_ne (hx_le y hyS₂) (fun h => hyx (congrArg OmegaLex.val h).symm)
            exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp hlt_lex)
        · left
          rw [hagree_iff j₀ x y (hS₁_ue x hxS₂.1) (hS₁_ue y hyS₁), hMx_eq]
          exact hMy_gt
      · left; exact ⟨j₀, jy, hlt, hxD, hyDj⟩
  -- Step 4: Define `L' := K ∩ { x | ¬ ∃ y ∈ K, h y = h x ∧ prec y x }`
  let R : ωSequence Γ → ωSequence Γ → Prop := fun y x =>
    (y ∈ L ∧ x ∈ L ∧ h y = h x) ∧ prec y x
  have hR_auto : IsOmegaAutomaticBinRel R := heq.and hprec_auto
  let L' : ωLanguage Γ := K ⊓ (ωLanguage.ofSet { x | ∃ y ∈ K, R y x })ᶜ
  have hL'_reg : L'.IsRegular := hK_reg.inf (isRegular_compl (hR_auto.image_regular hK_reg))
  have hK_sub : K ≤ L := fun z hz => by
    obtain ⟨j, hj⟩ := (hK_iff z).mp hz
    exact ((hC_iff j z).mp hj).1
  refine ⟨L', m, us, vs, hL'_reg, le_trans inf_le_left hK_sub, ?_, ?_, ?_⟩
  · -- Injectivity of `h` on `L'`
    intro x hx y hy hEq
    by_contra hne
    let S : Set (ωSequence Γ) := { z ∈ K.toSet | h z = h x }
    obtain ⟨z₀, hz₀S, _, hz₀_lt⟩ := hex_min S ⟨x, hx.1, rfl⟩ (fun z hz => hz.1)
    by_cases hxz : x = z₀
    · subst hxz
      exact hy.2 ⟨x, hx.1, ⟨hK_sub hx.1, hK_sub hy.1, hEq⟩, hz₀_lt y ⟨hy.1, hEq.symm⟩ (Ne.symm hne)⟩
    · exact hx.2 ⟨z₀, hz₀S.1, ⟨hK_sub hz₀S.1, hK_sub hx.1, hz₀S.2⟩,
        hz₀_lt x ⟨hx.1, rfl⟩ hxz⟩
  · -- Surjectivity of `h` on `L'`
    intro v
    obtain ⟨y, hyL, rfl⟩ := hsurj v
    obtain ⟨j, z, hzL, hue, hzy⟩ := hcov y hyL
    have hzK : z ∈ K := (hK_iff z).mpr ⟨j, (hC_iff j z).mpr ⟨hzL, hue⟩⟩
    let S : Set (ωSequence Γ) := { w ∈ K.toSet | h w = h y }
    obtain ⟨x, hxS, hx_min, _⟩ := hex_min S ⟨z, hzK, hzy⟩ (fun w hw => hw.1)
    refine ⟨x, ⟨hxS.1, ?_⟩, hxS.2⟩
    rintro ⟨w, hwK, ⟨_, _, hwx⟩, hprec⟩
    exact hx_min w ⟨hwK, hwx.trans hxS.2⟩ hprec
  · -- Every word in `L'` is ultimately equal to some `ys j`
    intro x hx
    obtain ⟨j, hj⟩ := (hK_iff x).mp hx.1
    exact ⟨j, ((hC_iff j x).mp hj).2⟩

end Papers.arxiv_0912_2625
