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
public import Papers.arxiv_0912_2625.RamseyBasic
public import Papers.arxiv_0912_2625.OmegaSemigroup
public import Papers.arxiv_0912_2625.AlmostDisjoint
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-!
# Bárány–Kaiser–Rubin ω-Semigroup Ramsey Core

This module formalizes the Bárány–Kaiser–Rubin algebraic Ramsey extraction (BKR 2008, Sections
3.1–3.5) used in Section 2.1 of Dietrich Kuske, *"Is Ramsey's theorem ω-automatic?"*
(`arXiv:0912.2625`):

## Main results

- `ultimatelyEqual_class_countable`: every `∼_e`-equivalence class over a finite alphabet is
  countable.
- `alt01`, `alt10`: the alternating binary `ω`-words `(01)^ω` and `(10)^ω`.
- `bkr_core`: given finite `ω`-semigroups recognizing `L` and an equivalence relation `E` on `L`,
  plus `|S_+| · |T_+| + 1` separated words in `L`, extracts nonempty words `u, v, w` (`|v| = |w|`,
  `v ≠ w`) satisfying `chiMap u.val v w x ∈ L`, `¬ E (χ(01^ω)) (χ(10^ω))` (BKR Lemma 3.5), and
  the two-value collapse of `δ_ω(χ(x) ⊗ χ(y))` (BKR Lemma 3.4).
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Set

/-! ### Countability of `∼_e`-classes and convolution helpers -/

private theorem get_take_eq {Γ : Type*} (y : ωSequence Γ) (n k : ℕ) (hk : k < n) :
    (y.take n)[k]'(by simp [ωSequence.length_take, hk]) = y k := by
  have htake : y.take n = y.extract 0 n := rfl
  simp only [htake, ωSequence.get_extract (show k < n - 0 by omega), Nat.zero_add]

/-- Every `∼_e`-equivalence class over a finite alphabet `Γ` is countable. -/
theorem ultimatelyEqual_class_countable {Γ : Type} [Finite Γ] (x : ωSequence Γ) :
    { y : ωSequence Γ | ultimatelyEqual x y }.Countable := by
  classical
  have : Countable Γ := Finite.to_countable
  have hmem : ∀ y : { z : ωSequence Γ // ultimatelyEqual x z },
      ∃ n : ℕ, ∀ k ≥ n, x k = y.1 k := fun y => ultimatelyEqual_iff.mp y.2
  let f : { z : ωSequence Γ // ultimatelyEqual x z } → ℕ × List Γ :=
    fun y => ((hmem y).choose, y.1.take (hmem y).choose)
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ hEq
    have hn : (hmem y₁).choose = (hmem y₂).choose := congrArg Prod.fst hEq
    have htake : y₁.1.take (hmem y₁).choose = y₂.1.take (hmem y₂).choose := congrArg Prod.snd hEq
    apply Subtype.ext
    ext k
    by_cases hk : k < (hmem y₁).choose
    · have hk2 : k < (hmem y₂).choose := hn ▸ hk
      have hget := congrArg (fun l => l[k]?) htake
      rw [List.getElem?_eq_getElem (by simp [ωSequence.length_take, hk]),
        List.getElem?_eq_getElem (by simp [ωSequence.length_take, hk2])] at hget
      have hv := Option.some.inj hget
      rwa [get_take_eq y₁.1 _ k hk, get_take_eq y₂.1 _ k hk2] at hv
    · have hk1 : (hmem y₁).choose ≤ k := Nat.le_of_not_lt hk
      have hk2 : (hmem y₂).choose ≤ k := hn ▸ hk1
      rw [← (hmem y₁).choose_spec k hk1, (hmem y₂).choose_spec k hk2]
  exact Set.countable_coe_iff.mp (Function.Injective.countable hf_inj)

/-- Pairing two equal-length nonempty words into a nonempty word over `Γ × Γ`. -/
private def zipWord {Γ : Type*} (u v : NonemptyWord Γ) (hlen : u.val.length = v.val.length) :
    NonemptyWord (Γ × Γ) :=
  ⟨u.val.zip v.val, by
    rw [← List.length_pos_iff, List.length_zip, hlen, min_self]
    exact v.val_length_pos⟩

private theorem zipWord_val {Γ : Type*} (u v : NonemptyWord Γ)
    (hlen : u.val.length = v.val.length) :
    (zipWord u v hlen).val = u.val.zip v.val :=
  rfl

private theorem zipWord_append {Γ : Type*} {u₁ v₁ u₂ v₂ : NonemptyWord Γ}
    (h₁ : u₁.val.length = v₁.val.length) (h₂ : u₂.val.length = v₂.val.length) :
    zipWord (u₁.append u₂) (v₁.append v₂)
      (by simp only [NonemptyWord.append_val, List.length_append, h₁, h₂]) =
    (zipWord u₁ v₁ h₁).append (zipWord u₂ v₂ h₂) := by
  apply NonemptyWord.ext
  rw [zipWord_val, NonemptyWord.append_val, NonemptyWord.append_val, NonemptyWord.append_val,
    zipWord_val, zipWord_val]
  exact List.zip_append h₁

private theorem extract_convolve₂ {Γ : Type*} (x y : ωSequence Γ) (m n : ℕ) :
    (convolve₂ x y).extract m n = (x.extract m n).zip (y.extract m n) := by
  apply List.ext_getElem
  · simp [ωSequence.length_extract]
  · intro i hi₁ hi₂
    simp only [ωSequence.length_extract] at hi₁
    rw [List.getElem_zip, ωSequence.get_extract hi₁, ωSequence.get_extract hi₁,
      ωSequence.get_extract hi₁, convolve₂_apply]

private theorem convolve₂_append_of_length_eq {Γ : Type*} {u v : List Γ}
    (hlen : u.length = v.length) (x y : ωSequence Γ) :
    convolve₂ (u ++ω x) (v ++ω y) = (u.zip v) ++ω convolve₂ x y := by
  apply ωSequence.ext
  intro k
  have hzl : (u.zip v).length = u.length := by simp [List.length_zip, hlen]
  by_cases hk : k < u.length
  · have hkv : k < v.length := hlen ▸ hk
    have hkz : k < (u.zip v).length := hzl.symm ▸ hk
    rw [convolve₂_apply, ωSequence.get_append_left _ _ _ hk,
      ωSequence.get_append_left _ _ _ hkv, ωSequence.get_append_left _ _ _ hkz,
      List.getElem_zip]
  · have hk_ge : u.length ≤ k := Nat.le_of_not_lt hk
    have hk_eq : k = u.length + (k - u.length) := (Nat.add_sub_cancel' hk_ge).symm
    have hkv_eq : k = v.length + (k - u.length) := by omega
    have hkz_eq : k = (u.zip v).length + (k - u.length) := by omega
    have h1 : (u ++ω x) k = x (k - u.length) := by
      conv_lhs => rw [hk_eq]
      exact ωSequence.get_append_right (k - u.length) u x
    have h2 : (v ++ω y) k = y (k - u.length) := by
      conv_lhs => rw [hkv_eq]
      exact ωSequence.get_append_right (k - u.length) v y
    have h3 : ((u.zip v) ++ω convolve₂ x y) k = convolve₂ x y (k - u.length) := by
      conv_lhs => rw [hkz_eq]
      exact ωSequence.get_append_right (k - u.length) (u.zip v) (convolve₂ x y)
    rw [convolve₂_apply, h1, h2, h3, convolve₂_apply]

private theorem exists_cumLen_le_lt {Γ : Type*} (ws : ωSequence (NonemptyWord Γ)) (k : ℕ) :
    ∃ m, NonemptyWord.cumLen ws m ≤ k ∧ k < NonemptyWord.cumLen ws (m + 1) := by
  classical
  have hex : ∃ m, k < NonemptyWord.cumLen ws m :=
    ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) (NonemptyWord.id_le_cumLen ws (k + 1))⟩
  let m₁ := Nat.find hex
  have hm₁ : k < NonemptyWord.cumLen ws m₁ := Nat.find_spec hex
  have hm₁_pos : 0 < m₁ := by
    by_contra h0
    have : m₁ = 0 := by omega
    rw [this, NonemptyWord.cumLen_zero] at hm₁
    omega
  refine ⟨m₁ - 1, ?_, by rwa [Nat.sub_add_cancel hm₁_pos]⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min hex (Nat.sub_lt hm₁_pos Nat.zero_lt_one) hlt

private theorem convolve₂_flatten_of_length_eq {Γ : Type*}
    (f g : ωSequence (NonemptyWord Γ)) (hlen : ∀ m, (f m).val.length = (g m).val.length) :
    convolve₂ (NonemptyWord.flatten f) (NonemptyWord.flatten g) =
      NonemptyWord.flatten (ωSequence.mk fun m => zipWord (f m) (g m) (hlen m)) := by
  let fg : ωSequence (NonemptyWord (Γ × Γ)) :=
    ωSequence.mk fun m => zipWord (f m) (g m) (hlen m)
  have hlen_fg : ∀ m, (fg m).val.length = (f m).val.length := fun m => by
    change ((f m).val.zip (g m).val).length = (f m).val.length
    rw [List.length_zip, hlen m, min_self]
  have hcum_g : ∀ m, NonemptyWord.cumLen g m = NonemptyWord.cumLen f m := by
    intro m
    induction m with
    | zero => rw [NonemptyWord.cumLen_zero, NonemptyWord.cumLen_zero]
    | succ m ih => simp [NonemptyWord.cumLen_succ, ih, hlen m]
  have hcum_fg : ∀ m, NonemptyWord.cumLen fg m = NonemptyWord.cumLen f m := by
    intro m
    induction m with
    | zero => rw [NonemptyWord.cumLen_zero, NonemptyWord.cumLen_zero]
    | succ m ih => simp [NonemptyWord.cumLen_succ, ih, hlen_fg m]
  apply ωSequence.ext
  intro k
  obtain ⟨m, hm₁, hm₂⟩ := exists_cumLen_le_lt f k
  set j := k - NonemptyWord.cumLen f m
  have hj : j < (f m).val.length := by
    rw [NonemptyWord.cumLen_succ] at hm₂; omega
  have hk_eq : k = NonemptyWord.cumLen f m + j := (Nat.add_sub_cancel' hm₁).symm
  have hjg : j < (g m).val.length := hlen m ▸ hj
  have hjfg : j < (fg m).val.length := (hlen_fg m).symm ▸ hj
  have h1 : NonemptyWord.flatten f k = (f m).val[j]'hj := by
    rw [hk_eq, NonemptyWord.flatten_get_add f m j hj]
  have h2 : NonemptyWord.flatten g k = (g m).val[j]'hjg := by
    rw [hk_eq, ← hcum_g m, NonemptyWord.flatten_get_add g m j hjg]
  have h3 : NonemptyWord.flatten fg k = (fg m).val[j]'hjfg := by
    rw [hk_eq, ← hcum_fg m, NonemptyWord.flatten_get_add fg m j hjfg]
  rw [convolve₂_apply, h1, h2, h3]
  change ((f m).val[j]'hj, (g m).val[j]'hjg) =
    ((f m).val.zip (g m).val)[j]'(by rw [List.length_zip, hlen m, min_self]; exact hjg)
  simp [List.getElem_zip]

private theorem extractWord_append {Γ : Type*} (x : ωSequence Γ) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) :
    (⟨x.extract a b, by rw [← List.length_pos_iff, ωSequence.length_extract]; omega⟩ :
        NonemptyWord Γ).append
      ⟨x.extract b c, by rw [← List.length_pos_iff, ωSequence.length_extract]; omega⟩ =
    ⟨x.extract a c, by rw [← List.length_pos_iff, ωSequence.length_extract]; omega⟩ := by
  apply NonemptyWord.ext
  rw [NonemptyWord.append_val]
  apply List.ext_getElem
  · simp [ωSequence.length_extract]; omega
  · intro i hi₁ hi₂
    simp only [ωSequence.length_extract] at hi₂
    rw [ωSequence.get_extract hi₂]
    by_cases hlt : i < (x.extract a b).length
    · rw [List.getElem_append_left hlt, ωSequence.get_extract (by
        simp only [ωSequence.length_extract] at hlt; omega)]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simp only [ωSequence.length_extract] at hlt ⊢
      rw [ωSequence.get_extract (by omega)]
      congr 1; omega

private theorem spow1_nonemptyWord_length {Γ : Type*} (v : NonemptyWord Γ) (n : ℕ) :
    (spow1 NonemptyWord.append v n).val.length = (n + 1) * v.val.length := by
  induction n with
  | zero => rw [spow1_zero, Nat.one_mul]
  | succ n ih =>
    rw [spow1_succ, NonemptyWord.append_val, List.length_append, ih, Nat.succ_mul (n + 1)]
    omega

private theorem spow1_zipWord {Γ : Type*} {v w : NonemptyWord Γ}
    (hlen : v.val.length = w.val.length) (n : ℕ) :
    zipWord (spow1 NonemptyWord.append v n) (spow1 NonemptyWord.append w n)
      (by rw [spow1_nonemptyWord_length, spow1_nonemptyWord_length, hlen]) =
    spow1 NonemptyWord.append (zipWord v w hlen) n := by
  induction n with
  | zero =>
    apply NonemptyWord.ext
    rw [zipWord_val, spow1_zero, spow1_zero, spow1_zero, zipWord_val]
  | succ n ih =>
    apply NonemptyWord.ext
    rw [zipWord_val, spow1_succ, spow1_succ, spow1_succ, NonemptyWord.append_val,
      NonemptyWord.append_val, NonemptyWord.append_val, List.zip_append hlen,
      ← zipWord_val v w hlen, ← zipWord_val (spow1 NonemptyWord.append v n)
        (spow1 NonemptyWord.append w n)
        (by rw [spow1_nonemptyWord_length, spow1_nonemptyWord_length, hlen]), ih]

private theorem hom_map_append {Γ S₁ S₂ : Type*} {S : OmegaSemigroup S₁ S₂}
    (η : OmegaSemigroupHom (freeOmegaSemigroup Γ) S) (u v : NonemptyWord Γ) :
    η.toPlus (u.append v) = S.mul (η.toPlus u) (η.toPlus v) := by
  rw [← freeOmegaSemigroup_mul, η.map_mul]

private theorem hom_map_act_append {Γ S₁ S₂ : Type*} {S : OmegaSemigroup S₁ S₂}
    (η : OmegaSemigroupHom (freeOmegaSemigroup Γ) S) (u : NonemptyWord Γ) (x : ωSequence Γ) :
    η.toOmega (u.val ++ω x) = S.act (η.toPlus u) (η.toOmega x) := by
  rw [← freeOmegaSemigroup_act, η.map_act]

private theorem hom_map_flatten {Γ S₁ S₂ : Type*} {S : OmegaSemigroup S₁ S₂}
    (η : OmegaSemigroupHom (freeOmegaSemigroup Γ) S) (ws : ωSequence (NonemptyWord Γ)) :
    η.toOmega (NonemptyWord.flatten ws) = S.pi (ws.map η.toPlus) := by
  rw [← freeOmegaSemigroup_pi, η.map_pi]

private theorem hom_map_spow1_append {Γ S₁ S₂ : Type*} {S : OmegaSemigroup S₁ S₂}
    (η : OmegaSemigroupHom (freeOmegaSemigroup Γ) S) (v : NonemptyWord Γ) (n : ℕ) :
    η.toPlus (spow1 NonemptyWord.append v n) = spow1 S.mul (η.toPlus v) n := by
  induction n with
  | zero => rw [spow1_zero, spow1_zero]
  | succ n ih => rw [spow1_succ, spow1_succ, hom_map_append, ih]

/-! ### Algebraic helpers on finite ω-semigroups (BKR Sections 3.2–3.5) -/

/-- If `d₀` is idempotent and `α = d₀ · p₀ · d₀`, then any sequence consisting of `r` copies of `d₀`
followed by the 4-periodic pattern `d₀, p₀, d₀, d₀, ...` has `π`-value `α^ω`. -/
private theorem pi_four_block_eq {T₁ T₂ : Type*} (T : OmegaSemigroup T₁ T₂)
    {d₀ p₀ : T₁} (hd₀ : T.mul d₀ d₀ = d₀)
    (r : ℕ) (seq : ωSequence T₁)
    (hpref : ∀ k < r, seq k = d₀)
    (htail : ∀ k, seq (r + k) = if k % 4 = 1 then p₀ else d₀) :
    T.pi seq = T.pi (ωSequence.const (T.mul d₀ (T.mul p₀ d₀))) := by
  set α := T.mul d₀ (T.mul p₀ d₀)
  have hdα : T.mul d₀ α = α := by
    dsimp only [α]
    rw [← T.mul_assoc, hd₀]
  have hact_dα : T.act d₀ (T.pi (ωSequence.const α)) = T.pi (ωSequence.const α) := by
    have hpi : T.act α (T.pi (ωSequence.const α)) = T.pi (ωSequence.const α) := by
      have h := T.act_pi (ωSequence.const α)
      have hdrop : (ωSequence.const α).drop 1 = ωSequence.const α := by ext k; rfl
      simpa [hdrop] using h
    calc T.act d₀ (T.pi (ωSequence.const α))
        = T.act d₀ (T.act α (T.pi (ωSequence.const α))) := by rw [hpi]
      _ = T.act (T.mul d₀ α) (T.pi (ωSequence.const α)) := T.act_act d₀ α _
      _ = T.act α (T.pi (ωSequence.const α)) := by rw [hdα]
      _ = T.pi (ωSequence.const α) := hpi
  induction r generalizing seq with
  | zero =>
    rw [← T.pi_group seq (fun i => 4 * i) (fun a b hab => by dsimp only; omega) rfl]
    congr 1
    ext i
    have hsub : 4 * (i + 1) - 4 * i - 1 = 3 := by omega
    change semigroupProdRange T.mul seq (4 * i) (4 * (i + 1) - 4 * i - 1) = α
    rw [hsub]
    simp only [semigroupProdRange_succ, semigroupProdRange_zero]
    have h0 : seq (4 * i) = d₀ := by simpa using htail (4 * i)
    have h1 : seq (4 * i + 1) = p₀ := by simpa [Nat.add_mod] using htail (4 * i + 1)
    have h2 : seq (4 * i + 1 + 1) = d₀ := by
      have := htail (4 * i + 2)
      rw [Nat.zero_add, show (4 * i + 2) % 4 = 2 by omega] at this
      simpa [Nat.add_assoc] using this
    have h3 : seq (4 * i + 1 + 1 + 1) = d₀ := by
      have := htail (4 * i + 3)
      rw [Nat.zero_add, show (4 * i + 3) % 4 = 3 by omega] at this
      simpa [Nat.add_assoc] using this
    rw [h0, h1, h2, h3, hd₀]
  | succ r ih =>
    rw [← T.act_pi seq, hpref 0 (Nat.succ_pos r)]
    rw [ih (seq.drop 1)
      (fun k hk => by rw [ωSequence.get_drop]; exact hpref (1 + k) (by omega))
      (fun k => by
        rw [ωSequence.get_drop, show 1 + (r + k) = r + 1 + k by omega]
        exact htail k)]
    exact hact_dα

/-- Helper for BKR Lemma 3.4: product of a nonempty range taking values in `{d₀, p}` with at least
one occurrence of `p` equals `p`. -/
private theorem prod_of_mem_dp {T₁ T₂ : Type*} (T : OmegaSemigroup T₁ T₂)
    {d₀ p : T₁} (hd₀ : T.mul d₀ d₀ = d₀) (hp : T.mul p p = p)
    (hdp : T.mul d₀ p = p) (hpd : T.mul p d₀ = p)
    (seq : ωSequence T₁) (a n : ℕ)
    (hmem : ∀ j, a ≤ j → j ≤ a + n → seq j = d₀ ∨ seq j = p)
    (hex : ∃ j, a ≤ j ∧ j ≤ a + n ∧ seq j = p) :
    semigroupProdRange T.mul seq a n = p := by
  induction n generalizing a with
  | zero =>
    obtain ⟨j, hj1, hj2, hjp⟩ := hex
    have hja : j = a := by omega
    rw [semigroupProdRange_zero, ← hja, hjp]
  | succ n ih =>
    rw [semigroupProdRange_succ]
    by_cases htail : ∃ j, a + 1 ≤ j ∧ j ≤ a + 1 + n ∧ seq j = p
    · rw [ih (a + 1) (fun j h1 h2 => hmem j (by omega) (by omega)) htail]
      rcases hmem a le_rfl (by omega) with h | h <;> rw [h]
      · exact hdp
      · exact hp
    · push Not at htail
      have ha_p : seq a = p := by
        obtain ⟨j, hj1, hj2, hjp⟩ := hex
        have : j = a := by
          by_contra hne
          exact htail j (by omega) (by omega) hjp
        rwa [← this]
      have hrest : semigroupProdRange T.mul seq (a + 1) n = d₀ := by
        have hall_d : ∀ m b, (∀ j, b ≤ j → j ≤ b + m → seq j = d₀) →
            semigroupProdRange T.mul seq b m = d₀ := by
          intro m
          induction m with
          | zero => intro b hb; rw [semigroupProdRange_zero]; exact hb b le_rfl (by omega)
          | succ m ihm =>
            intro b hb
            rw [semigroupProdRange_succ, hb b le_rfl (by omega),
              ihm (b + 1) (fun j h1 h2 => hb j (by omega) (by omega)), hd₀]
        apply hall_d
        intro j h1 h2
        exact (hmem j (by omega) (by omega)).resolve_right (htail j h1 h2)
      rw [ha_p, hrest, hpd]

/-- BKR Lemma 3.4 (one branch): if `seq` takes values in `{d₀, p, q}`, both `p` and `q` appear
infinitely often, and the first non-`d₀` entry is `p`, then `π(seq) = (p · q)^ω`. -/
private theorem bkr_lemma34_branch {T₁ T₂ : Type*} (T : OmegaSemigroup T₁ T₂)
    {d₀ p q : T₁} (hd₀ : T.mul d₀ d₀ = d₀)
    (hp : T.mul p p = p) (hq : T.mul q q = q)
    (hdp : T.mul d₀ p = p) (hpd : T.mul p d₀ = p)
    (hdq : T.mul d₀ q = q) (hqd : T.mul q d₀ = q)
    (seq : ωSequence T₁)
    (hval : ∀ n, seq n = d₀ ∨ seq n = p ∨ seq n = q)
    (hp_inf : { n | seq n = p }.Infinite) (hq_inf : { n | seq n = q }.Infinite)
    (n₀ : ℕ) (hn₀_p : seq n₀ = p) (hn₀_lt : ∀ j < n₀, seq j = d₀) :
    T.pi seq = T.pi (ωSequence.const (T.mul p q)) := by
  classical
  have hex_q : ∀ m, ∃ j, m < j ∧ seq j = q := fun m => by
    obtain ⟨j, hj, hgt⟩ := hq_inf.exists_gt m
    exact ⟨j, hgt, hj⟩
  have hex_p : ∀ m, ∃ j, m < j ∧ seq j = p := fun m => by
    obtain ⟨j, hj, hgt⟩ := hp_inf.exists_gt m
    exact ⟨j, hgt, hj⟩
  let nextQ : ℕ → ℕ := fun m => Nat.find (hex_q m)
  let nextP : ℕ → ℕ := fun m => Nat.find (hex_p m)
  let idx : ℕ → ℕ := fun k =>
    Nat.rec 0
      (fun m prev => if m % 2 = 0 then nextQ (if m = 0 then n₀ else prev) else nextP prev) k
  have hidx_zero : idx 0 = 0 := rfl
  have hidx_odd : ∀ m, idx (2 * m + 1) = nextQ (if m = 0 then n₀ else idx (2 * m)) := by
    intro m
    change (if (2 * m) % 2 = 0 then nextQ (if 2 * m = 0 then n₀ else idx (2 * m))
      else nextP (idx (2 * m))) = _
    simp [Nat.mul_mod_right]
  have hidx_even_succ : ∀ m, idx (2 * m + 2) = nextP (idx (2 * m + 1)) := by
    intro m
    change (if (2 * m + 1) % 2 = 0 then nextQ (if 2 * m + 1 = 0 then n₀ else idx (2 * m + 1))
      else nextP (idx (2 * m + 1))) = _
    simp [Nat.add_mod]
  have hnextQ_gt : ∀ m, m < nextQ m := fun m => (Nat.find_spec (hex_q m)).1
  have hnextQ_val : ∀ m, seq (nextQ m) = q := fun m => (Nat.find_spec (hex_q m)).2
  have hnextQ_min : ∀ m j, m < j → j < nextQ m → seq j ≠ q := fun m j h1 h2 hq' =>
    Nat.find_min (hex_q m) h2 ⟨h1, hq'⟩
  have hnextP_gt : ∀ m, m < nextP m := fun m => (Nat.find_spec (hex_p m)).1
  have hnextP_val : ∀ m, seq (nextP m) = p := fun m => (Nat.find_spec (hex_p m)).2
  have hnextP_min : ∀ m j, m < j → j < nextP m → seq j ≠ p := fun m j h1 h2 hp' =>
    Nat.find_min (hex_p m) h2 ⟨h1, hp'⟩
  have hstep1 : ∀ m, idx (2 * m) < idx (2 * m + 1) := by
    intro m
    rw [hidx_odd]
    by_cases hm : m = 0
    · subst hm; simp only [Nat.mul_zero, hidx_zero, ↓reduceIte]
      exact lt_of_le_of_lt (Nat.zero_le n₀) (hnextQ_gt n₀)
    · simp only [hm, ↓reduceIte]; exact hnextQ_gt _
  have hstep2 : ∀ m, idx (2 * m + 1) < idx (2 * m + 2) := by
    intro m
    rw [hidx_even_succ]
    exact hnextP_gt _
  let k : ℕ → ℕ := fun m => idx (2 * m)
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun m =>
    lt_trans (hstep1 m) (hstep2 m)
  rw [← T.pi_group seq k hk_mono hidx_zero]
  congr 1
  ext m
  change semigroupProdRange T.mul seq (idx (2 * m)) (idx (2 * m + 2) - idx (2 * m) - 1) =
    T.mul p q
  have hlt1 : idx (2 * m) < idx (2 * m + 1) := hstep1 m
  have hlt2 : idx (2 * m + 1) < idx (2 * m + 2) := hstep2 m
  set len1 := idx (2 * m + 1) - idx (2 * m) - 1
  set len2 := idx (2 * m + 2) - idx (2 * m + 1) - 1
  have hsum : idx (2 * m + 2) - idx (2 * m) - 1 = len1 + len2 + 1 := by omega
  have hmid : idx (2 * m) + len1 + 1 = idx (2 * m + 1) := by omega
  rw [hsum, ← semigroupProdRange_add T.mul_assoc, hmid]
  have hpart1 : semigroupProdRange T.mul seq (idx (2 * m)) len1 = p := by
    apply prod_of_mem_dp T hd₀ hp hdp hpd
    · intro j hj1 hj2
      have hj_lt : j < idx (2 * m + 1) := by omega
      rw [hidx_odd] at hj_lt
      by_cases hm : m = 0
      · subst hm; simp only [↓reduceIte] at hj_lt
        rcases lt_trichotomy j n₀ with hlt | rfl | hgt
        · exact Or.inl (hn₀_lt j hlt)
        · exact Or.inr hn₀_p
        · rcases hval j with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (hnextQ_min n₀ j hgt hj_lt)
      · simp only [hm, ↓reduceIte] at hj_lt
        rcases eq_or_ne j (idx (2 * m)) with hjeq | hjeq
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
          right
          rw [hjeq, show 2 * m'.succ = 2 * m' + 2 by omega, hidx_even_succ]
          exact hnextP_val _
        · rcases hval j with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (hnextQ_min (idx (2 * m)) j (by omega) hj_lt)
    · by_cases hm : m = 0
      · subst hm
        refine ⟨n₀, by simp [hidx_zero], ?_, hn₀_p⟩
        have := hnextQ_gt n₀
        rw [hidx_odd] at *
        simp only [↓reduceIte] at *
        omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        refine ⟨idx (2 * m' + 2), by rw [show 2 * m'.succ = 2 * m' + 2 by omega], ?_, ?_⟩
        · have : 2 * m'.succ = 2 * m' + 2 := by omega
          rw [this]; omega
        · rw [hidx_even_succ]; exact hnextP_val _
  have hpart2 : semigroupProdRange T.mul seq (idx (2 * m + 1)) len2 = q := by
    apply prod_of_mem_dp T hd₀ hq hdq hqd
    · intro j hj1 hj2
      have hj_lt : j < idx (2 * m + 2) := by omega
      by_cases hjeq : j = idx (2 * m + 1)
      · right; rw [hjeq, hidx_odd]; exact hnextQ_val _
      · rcases hval j with h | h | h
        · exact Or.inl h
        · exfalso; rw [hidx_even_succ] at hj_lt
          exact hnextP_min (idx (2 * m + 1)) j (by omega) hj_lt h
        · exact Or.inr h
    · refine ⟨idx (2 * m + 1), le_rfl, by omega, ?_⟩
      rw [hidx_odd]; exact hnextQ_val _
  rw [hpart1, hpart2]

/-- BKR Lemma 3.4: if `seq` takes values in `{d₀, p, q}` and both `p` and `q` occur infinitely
often, then `π(seq) ∈ {(p · q)^ω, (q · p)^ω}`. -/
private theorem bkr_lemma34 {T₁ T₂ : Type*} (T : OmegaSemigroup T₁ T₂)
    {d₀ p q : T₁} (hd₀ : T.mul d₀ d₀ = d₀)
    (hp : T.mul p p = p) (hq : T.mul q q = q)
    (hdp : T.mul d₀ p = p) (hpd : T.mul p d₀ = p)
    (hdq : T.mul d₀ q = q) (hqd : T.mul q d₀ = q)
    (seq : ωSequence T₁)
    (hval : ∀ n, seq n = d₀ ∨ seq n = p ∨ seq n = q)
    (hp_inf : { n | seq n = p }.Infinite) (hq_inf : { n | seq n = q }.Infinite) :
    T.pi seq = T.pi (ωSequence.const (T.mul p q)) ∨
      T.pi seq = T.pi (ωSequence.const (T.mul q p)) := by
  classical
  have hcollapse : ∀ (r : T₁), T.mul r r = r → T.mul d₀ r = r → T.mul r d₀ = r →
      (∀ n, seq n = d₀ ∨ seq n = r) → { n | seq n = r }.Infinite →
      T.pi seq = T.pi (ωSequence.const r) := by
    intro r hr hdr hrd hvr hr_inf
    classical
    have hex_r : ∀ m, ∃ j, m < j ∧ seq j = r := fun m => by
      obtain ⟨j, hj, hgt⟩ := hr_inf.exists_gt m; exact ⟨j, hgt, hj⟩
    let nextR : ℕ → ℕ := fun m => Nat.find (hex_r m)
    have hnextR : ∀ m, m < nextR m ∧ seq (nextR m) = r := fun m => Nat.find_spec (hex_r m)
    let k : ℕ → ℕ := Nat.rec 0 (fun _ prev => nextR prev + 1)
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun m => by
      have := (hnextR (k m)).1
      change k m < nextR (k m) + 1; omega
    rw [← T.pi_group seq k hk_mono rfl]
    congr 1; ext m
    change semigroupProdRange T.mul seq (k m) (k (m + 1) - k m - 1) = r
    apply prod_of_mem_dp T hd₀ hr hdr hrd
    · intro j _ _; exact hvr j
    · have hs := hnextR (k m)
      exact ⟨nextR (k m), by omega, by
        change nextR (k m) ≤ k m + (nextR (k m) + 1 - k m - 1); omega,
        hs.2⟩
  by_cases hpd0 : p = d₀
  · left
    rw [hpd0, hdq]
    refine hcollapse q hq hdq hqd ?_ hq_inf
    intro n
    rcases hval n with h | h | h
    · exact Or.inl h
    · exact Or.inl (h.trans hpd0)
    · exact Or.inr h
  by_cases hqd0 : q = d₀
  · right
    rw [hqd0, hdp]
    refine hcollapse p hp hdp hpd ?_ hp_inf
    intro n
    rcases hval n with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (h.trans hqd0)
  have hex_ne : ∃ n, seq n ≠ d₀ := by
    obtain ⟨n, hn⟩ := hp_inf.nonempty
    exact ⟨n, fun h => hpd0 (hn.symm.trans h)⟩
  let n₀ := Nat.find hex_ne
  have hn₀_ne : seq n₀ ≠ d₀ := Nat.find_spec hex_ne
  have hn₀_lt : ∀ j < n₀, seq j = d₀ := fun j hj => by
    by_contra hne; exact Nat.find_min hex_ne hj hne
  rcases hval n₀ with h | hp0 | hq0
  · exact absurd h hn₀_ne
  · left
    exact bkr_lemma34_branch T hd₀ hp hq hdp hpd hdq hqd seq hval hp_inf hq_inf n₀ hp0 hn₀_lt
  · right
    refine bkr_lemma34_branch T hd₀ hq hp hdq hqd hdp hpd seq ?_ hq_inf hp_inf n₀ hq0 hn₀_lt
    intro n
    rcases hval n with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-! ### Bárány–Kaiser–Rubin Core Extraction (BKR 2008, Sections 3.1–3.5) -/

/-- Periodic binary `ω`-word `(01)^ω` used in BKR Lemmas 3.4–3.5. -/
def alt01 : ωSequence (Fin 2) := ωSequence.mk fun n => if n % 2 = 0 then 0 else 1

/-- Periodic binary `ω`-word `(10)^ω` used in BKR Lemmas 3.4–3.5. -/
def alt10 : ωSequence (Fin 2) := ωSequence.mk fun n => if n % 2 = 0 then 1 else 0

@[simp]
theorem alt01_apply (n : ℕ) : alt01 n = if n % 2 = 0 then 0 else 1 := by rfl

@[simp]
theorem alt10_apply (n : ℕ) : alt10 n = if n % 2 = 0 then 1 else 0 := by rfl

/-- Bárány–Kaiser–Rubin algebraic core: given finite `ω`-semigroups `S, T` recognizing `L` and an
equivalence relation `E` on `L`, plus `|S_+| · |T_+| + 1` words in `L` with
`[x_i]_{∼_e} ∩ [x_j]_E = ∅` for all `i < j`, there exist nonempty words `u, v, w` with `|v| = |w|`
and `v ≠ w` such that:
1. `chiMap u.val v w x ∈ L` for every `x ∈ {0, 1}^ω`,
2. `¬ E (chiMap u.val v w alt01) (chiMap u.val v w alt10)`, and
3. whenever `supp(x) \ supp(y)` and `supp(y) \ supp(x)` are both infinite,
   `δ_ω(χ(x) ⊗ χ(y)) ∈ {δ_ω(χ(01^ω) ⊗ χ(10^ω)), δ_ω(χ(10^ω) ⊗ χ(01^ω))}`. -/
theorem bkr_core {Γ S₁ S₂ T₁ T₂ : Type} [Finite S₁] [Finite T₁]
    {S : OmegaSemigroup S₁ S₂} {T : OmegaSemigroup T₁ T₂}
    (γ : OmegaSemigroupHom (freeOmegaSemigroup Γ) S)
    (δ : OmegaSemigroupHom (freeOmegaSemigroup (Γ × Γ)) T)
    {L : ωLanguage Γ} {E : ωSequence Γ → ωSequence Γ → Prop}
    (hE_refl : ∀ x ∈ L, E x x)
    (hE_trans : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, E x y → E y z → E x z)
    (hγ : ∀ x ∈ L, ∀ y, γ.toOmega x = γ.toOmega y → y ∈ L)
    (hδ : ∀ x x' y y', x ∈ L → x' ∈ L → y ∈ L → y' ∈ L →
      E x x' → δ.toOmega (convolve₂ x x') = δ.toOmega (convolve₂ y y') → E y y')
    {C : ℕ} (hC : Nat.card S₁ * Nat.card T₁ ≤ C)
    (xs : Fin (C + 1) → ωSequence Γ)
    (hxs_mem : ∀ i, xs i ∈ L)
    (hxs_sep : ∀ i j : Fin (C + 1), i < j →
      ∀ z ∈ L, ultimatelyEqual (xs i) z → ¬ E z (xs j)) :
    ∃ u v w : NonemptyWord Γ, v.length = w.length ∧ v ≠ w ∧
      (∀ x : ωSequence (Fin 2), chiMap u.val v w x ∈ L) ∧
      ¬ E (chiMap u.val v w alt01) (chiMap u.val v w alt10) ∧
      ∀ x y : ωSequence (Fin 2),
        (support x \ support y).Infinite → (support y \ support x).Infinite →
        δ.toOmega (convolve₂ (chiMap u.val v w x) (chiMap u.val v w y)) =
          δ.toOmega (convolve₂ (chiMap u.val v w alt01) (chiMap u.val v w alt10)) ∨
        δ.toOmega (convolve₂ (chiMap u.val v w x) (chiMap u.val v w y)) =
          δ.toOmega (convolve₂ (chiMap u.val v w alt10) (chiMap u.val v w alt01)) := by
  classical
  have : Fintype S₁ := Fintype.ofFinite S₁
  have : Fintype T₁ := Fintype.ofFinite T₁
  -- Step 1: Ramseyan factorization of `xs` on `{ n : ℕ | 1 ≤ n }`
  let mkExt : ωSequence Γ → ∀ m n, m < n → NonemptyWord Γ := fun z m n hlt =>
    ⟨z.extract m n, by rw [← List.length_pos_iff, ωSequence.length_extract]; omega⟩
  let mkExt2 : ωSequence (Γ × Γ) → ∀ m n, m < n → NonemptyWord (Γ × Γ) := fun z m n hlt =>
    ⟨z.extract m n, by rw [← List.length_pos_iff, ωSequence.length_extract]; omega⟩
  let Color := (Fin (C + 1) → S₁) × (Fin (C + 1) → Fin (C + 1) → T₁)
  have hfin_col : Finite Color := inferInstance
  let defCol : Color :=
    (fun i => γ.toPlus (mkExt (xs i) 0 1 Nat.zero_lt_one),
     fun i j => δ.toPlus (mkExt2 (convolve₂ (xs i) (xs j)) 0 1 Nat.zero_lt_one))
  let col : Finset ℕ → Color := fun s =>
    if hs : s.card = 2 then
      let m := s.min' (Finset.card_pos.mp (by omega))
      let n := s.max' (Finset.card_pos.mp (by omega))
      if hlt : m < n then
        (fun i => γ.toPlus (mkExt (xs i) m n hlt),
         fun i j => δ.toPlus (mkExt2 (convolve₂ (xs i) (xs j)) m n hlt))
      else defCol
    else defCol
  have hpos_inf : { n : ℕ | 1 ≤ n }.Infinite :=
    Set.infinite_of_injective_forall_mem (fun _ _ h => Nat.succ.inj h) (fun n => Nat.succ_pos n)
  obtain ⟨⟨e, d⟩, H, hH_inf, hH_sub, hH_col⟩ :=
    infinite_hypergraph_ramsey 2 col { n : ℕ | 1 ≤ n } hpos_inf
  let f : ℕ → ℕ := Nat.nth (· ∈ H)
  have hf_mono : StrictMono f := Nat.nth_strictMono hH_inf
  have hf_mem : ∀ m, f m ∈ H := fun m => Nat.nth_mem_of_infinite hH_inf m
  have hf_ge1 : 1 ≤ f 0 := hH_sub (hf_mem 0)
  have hpair_col : ∀ m n (hmn : m < n),
      (∀ i, γ.toPlus (mkExt (xs i) (f m) (f n) (hf_mono hmn)) = e i) ∧
      (∀ i j, δ.toPlus (mkExt2 (convolve₂ (xs i) (xs j)) (f m) (f n) (hf_mono hmn)) =
        d i j) := by
    intro m n hmn
    have hlt : f m < f n := hf_mono hmn
    let s : Finset ℕ := {f m, f n}
    have hs_card : s.card = 2 := Finset.card_pair (ne_of_lt hlt)
    have hs_sub : (↑s : Set ℕ) ⊆ H := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, s] at hx
      rcases hx with rfl | rfl <;> exact hf_mem _
    have hmin : s.min' (Finset.card_pos.mp (by omega)) = f m := by
      apply le_antisymm (Finset.min'_le _ _ (by simp [s]))
      exact Finset.le_min' _ _ _ fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, s] at hx
        rcases hx with rfl | rfl
        · exact le_rfl
        · exact hlt.le
    have hmax : s.max' (Finset.card_pos.mp (by omega)) = f n := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton, s] at hx
          rcases hx with rfl | rfl
          · exact hlt.le
          · exact le_rfl
      · exact Finset.le_max' _ _ (by simp [s])
    have heq := hH_col s hs_card hs_sub
    have hcol_s : col s =
        (fun i => γ.toPlus (mkExt (xs i) (f m) (f n) hlt),
         fun i j => δ.toPlus (mkExt2 (convolve₂ (xs i) (xs j)) (f m) (f n) hlt)) := by
      simp only [col, hs_card, ↓reduceDIte, hmin, hmax, hlt]
    rw [hcol_s] at heq
    exact ⟨fun i => congrFun (congrArg Prod.fst heq) i,
      fun i j => congrFun (congrFun (congrArg Prod.snd heq) i) j⟩
  have he_idem : ∀ i, S.mul (e i) (e i) = e i := fun i => by
    have h01 := (hpair_col 0 1 (by omega)).1 i
    have h12 := (hpair_col 1 2 (by omega)).1 i
    have h02 := (hpair_col 0 2 (by omega)).1 i
    calc S.mul (e i) (e i)
        = S.mul (γ.toPlus (mkExt (xs i) (f 0) (f 1) (hf_mono (by omega))))
            (γ.toPlus (mkExt (xs i) (f 1) (f 2) (hf_mono (by omega)))) := by rw [h01, h12]
      _ = γ.toPlus ((mkExt (xs i) (f 0) (f 1) (hf_mono (by omega))).append
            (mkExt (xs i) (f 1) (f 2) (hf_mono (by omega)))) := (hom_map_append γ _ _).symm
      _ = γ.toPlus (mkExt (xs i) (f 0) (f 2) (hf_mono (by omega))) := by
            rw [extractWord_append (xs i) (hf_mono (by omega)) (hf_mono (by omega))]
      _ = e i := h02
  have hd_idem : ∀ i j, T.mul (d i j) (d i j) = d i j := fun i j => by
    have h01 := (hpair_col 0 1 (by omega)).2 i j
    have h12 := (hpair_col 1 2 (by omega)).2 i j
    have h02 := (hpair_col 0 2 (by omega)).2 i j
    calc T.mul (d i j) (d i j)
        = T.mul (δ.toPlus (mkExt2 (convolve₂ (xs i) (xs j)) (f 0) (f 1) (hf_mono (by omega))))
            (δ.toPlus (mkExt2 (convolve₂ (xs i) (xs j)) (f 1) (f 2) (hf_mono (by omega)))) := by
            rw [h01, h12]
      _ = δ.toPlus ((mkExt2 (convolve₂ (xs i) (xs j)) (f 0) (f 1) (hf_mono (by omega))).append
            (mkExt2 (convolve₂ (xs i) (xs j)) (f 1) (f 2) (hf_mono (by omega)))) :=
            (hom_map_append δ _ _).symm
      _ = δ.toPlus (mkExt2 (convolve₂ (xs i) (xs j)) (f 0) (f 2) (hf_mono (by omega))) := by
            rw [extractWord_append (convolve₂ (xs i) (xs j))
              (hf_mono (by omega)) (hf_mono (by omega))]
      _ = d i j := h02
  -- Step 2: Pigeonhole to find `a < b` with `e a = e b` and `d a a = d b b`
  have hcard_lt : Fintype.card (S₁ × T₁) < Fintype.card (Fin (C + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨a₀, b₀, hne_ab0, hmap_eq0⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (C + 1) => (e i, d i i)) hcard_lt
  obtain ⟨a, b, hab, hea_eq, hda_eq⟩ :
      ∃ a b : Fin (C + 1), a < b ∧ e a = e b ∧ d a a = d b b := by
    rcases lt_or_gt_of_ne hne_ab0 with hlt | hlt
    · exact ⟨a₀, b₀, hlt, congrArg Prod.fst hmap_eq0, congrArg Prod.snd hmap_eq0⟩
    · exact ⟨b₀, a₀, hlt, (congrArg Prod.fst hmap_eq0).symm, (congrArg Prod.snd hmap_eq0).symm⟩
  set e₀ := e b
  set d₀ := d b b
  set p₀ := d a b
  set q₀ := d b a
  have he₀_idem : S.mul e₀ e₀ = e₀ := he_idem b
  have hd₀_idem : T.mul d₀ d₀ = d₀ := hd_idem b b
  -- Step 3: Coarsen `f` to `g` so `(xs a)[g 1, g 2) ≠ (xs b)[g 1, g 2)`
  have hnot_ue : ¬ ultimatelyEqual (xs a) (xs b) := fun hue =>
    hxs_sep a b hab (xs b) (hxs_mem b) hue (hE_refl (xs b) (hxs_mem b))
  rw [ultimatelyEqual_iff] at hnot_ue
  push Not at hnot_ue
  obtain ⟨N, hN_ge, hN_ne⟩ := hnot_ue (f 1)
  have hM_gt1 : 1 < N + 2 := by
    have hid : N + 2 ≤ f (N + 2) := hf_mono.id_le (N + 2)
    have h1 : f 1 < f (N + 2) := by omega
    exact hf_mono.lt_iff_lt.mp h1
  let r : ℕ → ℕ := fun m => match m with
    | 0 => 0
    | 1 => 1
    | m + 2 => N + 2 + m
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun m => by
    cases m with
    | zero => exact Nat.zero_lt_one
    | succ m =>
      cases m with
      | zero => exact hM_gt1
      | succ m => change N + 2 + m < N + 2 + (m + 1); omega
  let g : ℕ → ℕ := fun m => f (r m)
  have hg_mono : StrictMono g := hf_mono.comp hr_mono
  have hg0 : g 0 = f 0 := rfl
  have hg1 : g 1 = f 1 := rfl
  have hg2_gt : N < g 2 := lt_of_lt_of_le (show N < N + 2 by omega) (hf_mono.id_le (N + 2))
  have hg_ge1 : 1 ≤ g 0 := hf_ge1
  have hpair_g : ∀ m n (hmn : m < n),
      (∀ i, γ.toPlus (mkExt (xs i) (g m) (g n) (hg_mono hmn)) = e i) ∧
      (∀ i j, δ.toPlus (mkExt2 (convolve₂ (xs i) (xs j)) (g m) (g n) (hg_mono hmn)) =
        d i j) := fun m n hmn => hpair_col (r m) (r n) (hr_mono hmn)
  -- Block constructor `blk c m` on `[g m, g (m + 1))`
  let blk : Bool → ℕ → NonemptyWord Γ := fun c m =>
    mkExt (if c then xs b else xs a) (g m) (g (m + 1)) (hg_mono (Nat.lt_succ_self m))
  have hblk_len : ∀ c₁ c₂ m, (blk c₁ m).val.length = (blk c₂ m).val.length := fun c₁ c₂ m => by
    simp only [blk, mkExt, ωSequence.length_extract]
  have hblk1_ne : blk false 1 ≠ blk true 1 := by
    intro hEq
    have hv := congrArg (fun (z : NonemptyWord Γ) => z.val[N - g 1]?) hEq
    have hltN : N - g 1 < g 2 - g 1 := by omega
    rw [List.getElem?_eq_getElem (by simp [blk, mkExt, ωSequence.length_extract, hltN]),
      List.getElem?_eq_getElem (by simp [blk, mkExt, ωSequence.length_extract, hltN])] at hv
    have hv' := Option.some.inj hv
    change ((xs a).extract (g 1) (g 2))[N - g 1]'_ = ((xs b).extract (g 1) (g 2))[N - g 1]'_ at hv'
    rw [ωSequence.get_extract hltN, ωSequence.get_extract hltN,
      Nat.add_sub_cancel' hN_ge] at hv'
    exact hN_ne hv'
  have hγ_blk : ∀ c m, γ.toPlus (blk c m) = e₀ := fun c m => by
    cases c
    · simpa [blk, hea_eq] using (hpair_g m (m + 1) (Nat.lt_succ_self m)).1 a
    · simpa [blk] using (hpair_g m (m + 1) (Nat.lt_succ_self m)).1 b
  let pairVal : Bool → Bool → T₁ := fun c₁ c₂ =>
    match c₁, c₂ with
    | false, false => d₀
    | false, true => p₀
    | true, false => q₀
    | true, true => d₀
  have hδ_blk : ∀ c₁ c₂ m,
      δ.toPlus (zipWord (blk c₁ m) (blk c₂ m) (hblk_len c₁ c₂ m)) = pairVal c₁ c₂ := by
    intro c₁ c₂ m
    have hzip : zipWord (blk c₁ m) (blk c₂ m) (hblk_len c₁ c₂ m) =
        mkExt2 (convolve₂ (if c₁ then xs b else xs a) (if c₂ then xs b else xs a))
          (g m) (g (m + 1)) (hg_mono (Nat.lt_succ_self m)) := by
      apply NonemptyWord.ext
      exact (extract_convolve₂ _ _ _ _).symm
    rw [hzip]
    cases c₁ <;> cases c₂
    · simpa [pairVal, hda_eq] using (hpair_g m (m + 1) (Nat.lt_succ_self m)).2 a a
    · simpa [pairVal] using (hpair_g m (m + 1) (Nat.lt_succ_self m)).2 a b
    · simpa [pairVal] using (hpair_g m (m + 1) (Nat.lt_succ_self m)).2 b a
    · simpa [pairVal] using (hpair_g m (m + 1) (Nat.lt_succ_self m)).2 b b
  -- Prefix `u` and its images `s₀`, `t₀`
  let u : NonemptyWord Γ := ⟨(xs b).take (g 0), by
    rw [← List.length_pos_iff, ωSequence.length_take]; omega⟩
  set s₀ := γ.toPlus u
  set t₀ := δ.toPlus (zipWord u u rfl)
  -- `mixWord mask` agrees with `xs b` on `[0, g 0)` and uses `blk (mask m) m` on `[g m, g (m+1))`
  let mixWord : (ℕ → Bool) → ωSequence Γ := fun mask =>
    u.val ++ω NonemptyWord.flatten (ωSequence.mk fun m => blk (mask m) m)
  have hmix_true : mixWord (fun _ => true) = xs b := by
    have hdrop := drop_eq_flatten_extract (xs b) hg_mono
    have htake := take_append_drop_eq (xs b) (g 0)
    rw [← htake, hdrop]
    rfl
  have hγ_mix : ∀ mask, γ.toOmega (mixWord mask) = S.act s₀ (S.pi (ωSequence.const e₀)) := by
    intro mask
    dsimp only [mixWord]
    rw [hom_map_act_append, hom_map_flatten]
    congr 2; ext m
    exact hγ_blk (mask m) m
  have hmix_mem : ∀ mask, mixWord mask ∈ L := fun mask =>
    hγ (xs b) (hxs_mem b) (mixWord mask) (by rw [← hmix_true, hγ_mix, hγ_mix])
  have hδ_mix : ∀ mask₁ mask₂,
      δ.toOmega (convolve₂ (mixWord mask₁) (mixWord mask₂)) =
        T.act t₀ (T.pi (ωSequence.mk fun m => pairVal (mask₁ m) (mask₂ m))) := by
    intro mask₁ mask₂
    dsimp only [mixWord]
    rw [convolve₂_append_of_length_eq rfl,
      convolve₂_flatten_of_length_eq _ _ (fun m => hblk_len (mask₁ m) (mask₂ m) m),
      ← zipWord_val u u rfl, hom_map_act_append, hom_map_flatten]
    congr 2; ext m
    exact hδ_blk (mask₁ m) (mask₂ m) m
  -- Step 4: 5-word chain proving `T.act t₀ (T.pi (const α)) ∉ δ(E)`
  set α := T.mul d₀ (T.mul p₀ d₀)
  set β := T.mul d₀ (T.mul q₀ d₀)
  have hnot_E_alpha : ∀ x ∈ L, ∀ y ∈ L,
      δ.toOmega (convolve₂ x y) = T.act t₀ (T.pi (ωSequence.const α)) → ¬ E x y := by
    intro x hx y hy hxy hExy
    let m0 : ℕ → Bool := fun k => decide (k = 0)
    let m1 : ℕ → Bool := fun k => decide (k = 0 ∨ k % 4 = 1)
    let m2 : ℕ → Bool := fun k => decide (k = 0 ∨ k % 4 = 1 ∨ k % 4 = 3)
    let m3 : ℕ → Bool := fun k => decide (k = 0 ∨ k % 4 ≠ 0)
    let m4 : ℕ → Bool := fun _ => true
    have h01 : δ.toOmega (convolve₂ (mixWord m0) (mixWord m1)) =
        T.act t₀ (T.pi (ωSequence.const α)) := by
      rw [hδ_mix]; congr 1
      refine pi_four_block_eq T hd₀_idem 0 _ (fun k hk => by omega) (fun k => ?_)
      rw [Nat.zero_add]
      change pairVal (m0 k) (m1 k) = if k % 4 = 1 then p₀ else d₀
      by_cases hk0 : k = 0
      · subst hk0; simp [m0, m1, pairVal]
      · by_cases hk1 : k % 4 = 1
        · simp [m0, m1, hk0, hk1, pairVal]
        · simp [m0, m1, hk0, hk1, pairVal]
    have h12 : δ.toOmega (convolve₂ (mixWord m1) (mixWord m2)) =
        T.act t₀ (T.pi (ωSequence.const α)) := by
      rw [hδ_mix]; congr 1
      refine pi_four_block_eq T hd₀_idem 2 _ (fun k hk => ?_) (fun k => ?_)
      · change pairVal (m1 k) (m2 k) = d₀
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> simp [m1, m2, pairVal]
      · change pairVal (m1 (2 + k)) (m2 (2 + k)) = if k % 4 = 1 then p₀ else d₀
        by_cases hk1 : k % 4 = 1
        · have hm3 : (2 + k) % 4 = 3 := by omega
          simp [m1, m2, hm3, hk1, pairVal]
        · have hm3 : (2 + k) % 4 ≠ 3 := by omega
          by_cases hm1 : (2 + k) % 4 = 1 <;> simp [m1, m2, hm1, hm3, hk1, pairVal]
    have h23 : δ.toOmega (convolve₂ (mixWord m2) (mixWord m3)) =
        T.act t₀ (T.pi (ωSequence.const α)) := by
      rw [hδ_mix]; congr 1
      refine pi_four_block_eq T hd₀_idem 1 _ (fun k hk => ?_) (fun k => ?_)
      · have hk0 : k = 0 := by omega
        subst hk0; simp [m2, m3, pairVal]
      · change pairVal (m2 (1 + k)) (m3 (1 + k)) = if k % 4 = 1 then p₀ else d₀
        by_cases hk1 : k % 4 = 1
        · have hm2 : (1 + k) % 4 = 2 := by omega
          simp [m2, m3, hm2, hk1, pairVal]
        · have hm2 : (1 + k) % 4 ≠ 2 := by omega
          have hcas : (1 + k) % 4 = 0 ∨ (1 + k) % 4 = 1 ∨ (1 + k) % 4 = 3 := by omega
          rcases hcas with hc | hc | hc <;> simp [m2, m3, hc, hk1, pairVal]
    have h34 : δ.toOmega (convolve₂ (mixWord m3) (mixWord m4)) =
        T.act t₀ (T.pi (ωSequence.const α)) := by
      rw [hδ_mix]; congr 1
      refine pi_four_block_eq T hd₀_idem 3 _ (fun k hk => ?_) (fun k => ?_)
      · change pairVal (m3 k) (m4 k) = d₀
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [m3, m4, pairVal]
      · change pairVal (m3 (3 + k)) (m4 (3 + k)) = if k % 4 = 1 then p₀ else d₀
        by_cases hk1 : k % 4 = 1
        · have hm0 : (3 + k) % 4 = 0 := by omega
          simp [m3, m4, hm0, hk1, pairVal]
        · have hm0 : (3 + k) % 4 ≠ 0 := by omega
          simp [m3, m4, hm0, hk1, pairVal]
    have hE01 : E (mixWord m0) (mixWord m1) :=
      hδ x y _ _ hx hy (hmix_mem m0) (hmix_mem m1) hExy (hxy.trans h01.symm)
    have hE12 : E (mixWord m1) (mixWord m2) :=
      hδ x y _ _ hx hy (hmix_mem m1) (hmix_mem m2) hExy (hxy.trans h12.symm)
    have hE23 : E (mixWord m2) (mixWord m3) :=
      hδ x y _ _ hx hy (hmix_mem m2) (hmix_mem m3) hExy (hxy.trans h23.symm)
    have hE34 : E (mixWord m3) (mixWord m4) :=
      hδ x y _ _ hx hy (hmix_mem m3) (hmix_mem m4) hExy (hxy.trans h34.symm)
    have hE04 : E (mixWord m0) (xs b) := by
      rw [← hmix_true]
      exact hE_trans _ (hmix_mem m0) _ (hmix_mem m3) _ (hmix_mem m4)
        (hE_trans _ (hmix_mem m0) _ (hmix_mem m2) _ (hmix_mem m3)
          (hE_trans _ (hmix_mem m0) _ (hmix_mem m1) _ (hmix_mem m2) hE01 hE12) hE23) hE34
    -- `mixWord m0` is ultimately equal to `xs a` (they agree from `g 1` onwards)
    have hue0 : ultimatelyEqual (xs a) (mixWord m0) := by
      rw [ultimatelyEqual_iff]
      refine ⟨g 1, fun k hk => ?_⟩
      have hdrop_a := drop_eq_flatten_extract (xs a) hg_mono
      have hflat_m0 : (mixWord m0).drop (g 0) =
          NonemptyWord.flatten (ωSequence.mk fun m => blk (m0 m) m) := by
        ext j
        rw [ωSequence.get_drop]
        have hu_len : u.val.length = g 0 := by simp [u, ωSequence.length_take]
        simpa [mixWord, hu_len] using
          ωSequence.get_append_right (n := j) u.val
            (NonemptyWord.flatten (ωSequence.mk fun m => blk (m0 m) m))
      have hk0 : g 0 ≤ k := le_trans (hg_mono (show 0 < 1 by omega)).le hk
      set j := k - g 0
      have hkj : k = g 0 + j := (Nat.add_sub_cancel' hk0).symm
      rw [hkj, ← ωSequence.get_drop (s := xs a) (m := g 0) (n := j),
        ← ωSequence.get_drop (s := mixWord m0) (m := g 0) (n := j), hdrop_a, hflat_m0]
      let fa : ωSequence (NonemptyWord Γ) := ωSequence.mk fun m => blk false m
      let fm0 : ωSequence (NonemptyWord Γ) := ωSequence.mk fun m => blk (m0 m) m
      have hcum_eq : ∀ m, NonemptyWord.cumLen fm0 m = NonemptyWord.cumLen fa m := by
        intro m; induction m with
        | zero => rw [NonemptyWord.cumLen_zero, NonemptyWord.cumLen_zero]
        | succ m ih =>
          simp only [NonemptyWord.cumLen_succ, ih, fa, fm0]
          exact congrArg (NonemptyWord.cumLen fa m + ·) (hblk_len (m0 m) false m)
      have hcum_fa : ∀ m, NonemptyWord.cumLen fa m = g m - g 0 := by
        intro m; induction m with
        | zero => simp [NonemptyWord.cumLen_zero]
        | succ m ih =>
          rw [NonemptyWord.cumLen_succ, ih]
          change g m - g 0 + ((xs a).extract (g m) (g (m + 1))).length = g (m + 1) - g 0
          rw [ωSequence.length_extract]
          have h1 : g 0 ≤ g m := hg_mono.monotone (Nat.zero_le m)
          have h2 : g m < g (m + 1) := hg_mono (Nat.lt_succ_self m)
          omega
      obtain ⟨m, hm₁, hm₂⟩ := exists_cumLen_le_lt fa j
      have hm_pos : 1 ≤ m := by
        by_contra hlt
        have hm0 : m = 0 := by omega
        subst hm0
        rw [hcum_fa 1] at hm₂
        omega
      have hm0_false : m0 m = false := by simp [m0]; omega
      set off := j - NonemptyWord.cumLen fa m
      have hoff : off < (fa m).val.length := by rw [NonemptyWord.cumLen_succ] at hm₂; omega
      have hj_eq : j = NonemptyWord.cumLen fa m + off := (Nat.add_sub_cancel' hm₁).symm
      change NonemptyWord.flatten fa j = NonemptyWord.flatten fm0 j
      rw [hj_eq, NonemptyWord.flatten_get_add fa m off hoff, ← hcum_eq m,
        NonemptyWord.flatten_get_add fm0 m off (by simpa [fm0, fa, hm0_false] using hoff)]
      simp [fa, fm0, hm0_false]
    exact hxs_sep a b hab (mixWord m0) (hmix_mem m0) hue0 hE04
  -- Step 5: Construct `v`, `w` via universal idempotent exponent `P ≥ 1` of `T₁`
  obtain ⟨P, hP_pos, hP_idem⟩ := exists_idempotent_pow T.mul_assoc
  let v₁ : NonemptyWord Γ := (blk true 0).append ((blk false 1).append (blk true 2))
  let w₁ : NonemptyWord Γ := (blk true 0).append ((blk true 1).append (blk true 2))
  have hv₁w₁_len : v₁.val.length = w₁.val.length := by
    simp only [v₁, w₁, NonemptyWord.append_val, List.length_append, hblk_len true false 1]
  have hv₁w₁_ne : v₁ ≠ w₁ := by
    intro hEq
    have hval := congrArg NonemptyWord.val hEq
    simp only [v₁, w₁, NonemptyWord.append_val] at hval
    have h1 := List.append_cancel_left hval
    have h2 := List.append_cancel_right h1
    exact hblk1_ne (NonemptyWord.ext h2)
  let v : NonemptyWord Γ := spow1 NonemptyWord.append v₁ (P - 1)
  let w : NonemptyWord Γ := spow1 NonemptyWord.append w₁ (P - 1)
  have hvw_len : v.val.length = w.val.length := by
    rw [spow1_nonemptyWord_length, spow1_nonemptyWord_length, hv₁w₁_len]
  have hvw_ne : v ≠ w := by
    intro hEq
    have hval := congrArg NonemptyWord.val hEq
    have htake := congrArg (List.take v₁.val.length) hval
    have hpref : ∀ (z : NonemptyWord Γ) n, (spow1 NonemptyWord.append z n).val.take z.val.length =
        z.val := fun z n => by
      cases n with
      | zero => rw [spow1_zero, List.take_length]
      | succ n => rw [spow1_succ, NonemptyWord.append_val, List.take_left]
    rw [hpref v₁ (P - 1), hv₁w₁_len, hpref w₁ (P - 1)] at htake
    exact hv₁w₁_ne (NonemptyWord.ext htake)
  have hγ_v₁ : γ.toPlus v₁ = e₀ := by
    dsimp only [v₁]
    rw [hom_map_append, hom_map_append, hγ_blk true 0, hγ_blk false 1, hγ_blk true 2,
      he₀_idem, he₀_idem]
  have hγ_w₁ : γ.toPlus w₁ = e₀ := by
    dsimp only [w₁]
    rw [hom_map_append, hom_map_append, hγ_blk true 0, hγ_blk true 1, hγ_blk true 2,
      he₀_idem, he₀_idem]
  have hγ_v : γ.toPlus v = e₀ := by
    dsimp only [v]
    rw [hom_map_spow1_append, hγ_v₁, spow1_mul_self_of_idempotent he₀_idem]
  have hγ_w : γ.toPlus w = e₀ := by
    dsimp only [w]
    rw [hom_map_spow1_append, hγ_w₁, spow1_mul_self_of_idempotent he₀_idem]
  have hchi_mem : ∀ x : ωSequence (Fin 2), chiMap u.val v w x ∈ L := by
    intro x
    apply hγ (xs b) (hxs_mem b)
    rw [← hmix_true, hγ_mix, chiMap_eq, hom_map_act_append, hom_map_flatten]
    congr 2; ext m
    change e₀ = γ.toPlus (if x m = 0 then v else w)
    split_ifs <;> symm <;> assumption
  -- Images of `(v, v)`, `(w, w)`, `(v, w)`, `(w, v)` under `δ`
  set p := spow1 T.mul α (P - 1)
  set q := spow1 T.mul β (P - 1)
  have hp_idem : T.mul p p = p := hP_idem α
  have hq_idem : T.mul q q = q := hP_idem β
  have hdα_l : T.mul d₀ α = α := by dsimp only [α]; rw [← T.mul_assoc, hd₀_idem]
  have hdα_r : T.mul α d₀ = α := by dsimp only [α]; rw [T.mul_assoc, T.mul_assoc, hd₀_idem]
  have hdβ_l : T.mul d₀ β = β := by dsimp only [β]; rw [← T.mul_assoc, hd₀_idem]
  have hdβ_r : T.mul β d₀ = β := by dsimp only [β]; rw [T.mul_assoc, T.mul_assoc, hd₀_idem]
  have hspow_abs : ∀ (z : T₁), T.mul d₀ z = z → T.mul z d₀ = z → ∀ n,
      T.mul d₀ (spow1 T.mul z n) = spow1 T.mul z n ∧
      T.mul (spow1 T.mul z n) d₀ = spow1 T.mul z n := by
    intro z hl hr n
    induction n with
    | zero => rw [spow1_zero]; exact ⟨hl, hr⟩
    | succ n ih =>
      rw [spow1_succ]
      exact ⟨by rw [← T.mul_assoc, hl], by rw [T.mul_assoc, ih.2]⟩
  have hdp : T.mul d₀ p = p := (hspow_abs α hdα_l hdα_r (P - 1)).1
  have hpd : T.mul p d₀ = p := (hspow_abs α hdα_l hdα_r (P - 1)).2
  have hdq : T.mul d₀ q = q := (hspow_abs β hdβ_l hdβ_r (P - 1)).1
  have hqd : T.mul q d₀ = q := (hspow_abs β hdβ_l hdβ_r (P - 1)).2
  have hpi_p_eq_α : T.pi (ωSequence.const p) = T.pi (ωSequence.const α) := by
    rw [← T.pi_group (ωSequence.const α) (fun i => i * P)
      (fun i j hij => Nat.mul_lt_mul_of_pos_right hij hP_pos) (by simp)]
    congr 1; ext i
    change p = semigroupProdRange T.mul (ωSequence.const α) (i * P) ((i + 1) * P - i * P - 1)
    rw [show (i + 1) * P - i * P - 1 = P - 1 by rw [Nat.succ_mul]; omega]
    exact (semigroupProdRange_const T.mul α (i * P) (P - 1)).symm
  have hδ_vv : δ.toPlus (zipWord v v rfl) = d₀ := by
    have h1 : δ.toPlus (zipWord v₁ v₁ rfl) = d₀ := by
      dsimp only [v₁]
      rw [zipWord_append (hblk_len true true 0) (by simp [NonemptyWord.append_val]),
        zipWord_append (hblk_len false false 1) (hblk_len true true 2),
        hom_map_append, hom_map_append, hδ_blk true true 0, hδ_blk false false 1,
        hδ_blk true true 2]
      simp [pairVal, hd₀_idem]
    dsimp only [v]
    rw [spow1_zipWord rfl, hom_map_spow1_append, h1, spow1_mul_self_of_idempotent hd₀_idem]
  have hδ_ww : δ.toPlus (zipWord w w rfl) = d₀ := by
    have h1 : δ.toPlus (zipWord w₁ w₁ rfl) = d₀ := by
      dsimp only [w₁]
      rw [zipWord_append (hblk_len true true 0) (by simp [NonemptyWord.append_val]),
        zipWord_append (hblk_len true true 1) (hblk_len true true 2),
        hom_map_append, hom_map_append, hδ_blk true true 0, hδ_blk true true 1,
        hδ_blk true true 2]
      simp [pairVal, hd₀_idem]
    dsimp only [w]
    rw [spow1_zipWord rfl, hom_map_spow1_append, h1, spow1_mul_self_of_idempotent hd₀_idem]
  have hδ_vw : δ.toPlus (zipWord v w hvw_len) = p := by
    have h1 : δ.toPlus (zipWord v₁ w₁ hv₁w₁_len) = α := by
      dsimp only [v₁, w₁]
      rw [zipWord_append (hblk_len true true 0)
        (by simp [NonemptyWord.append_val, hblk_len true false 1]),
        zipWord_append (hblk_len false true 1) (hblk_len true true 2),
        hom_map_append, hom_map_append, hδ_blk true true 0, hδ_blk false true 1,
        hδ_blk true true 2]
    dsimp only [v, w]
    rw [spow1_zipWord hv₁w₁_len, hom_map_spow1_append, h1]
  have hδ_wv : δ.toPlus (zipWord w v hvw_len.symm) = q := by
    have h1 : δ.toPlus (zipWord w₁ v₁ hv₁w₁_len.symm) = β := by
      dsimp only [v₁, w₁]
      rw [zipWord_append (hblk_len true true 0)
        (by simp [NonemptyWord.append_val, hblk_len true false 1]),
        zipWord_append (hblk_len true false 1) (hblk_len true true 2),
        hom_map_append, hom_map_append, hδ_blk true true 0, hδ_blk true false 1,
        hδ_blk true true 2]
    dsimp only [v, w]
    rw [spow1_zipWord hv₁w₁_len.symm, hom_map_spow1_append, h1]
  -- Evaluate `δ_ω(χ(x) ⊗ χ(y))` in terms of `T.act t₀ (T.pi (seqOf x y))`
  let bitPair : Fin 2 → Fin 2 → T₁ := fun c₁ c₂ =>
    if c₁ = 0 then (if c₂ = 0 then d₀ else p) else (if c₂ = 0 then q else d₀)
  have hδ_chi : ∀ x y : ωSequence (Fin 2),
      δ.toOmega (convolve₂ (chiMap u.val v w x) (chiMap u.val v w y)) =
        T.act t₀ (T.pi (ωSequence.mk fun m => bitPair (x m) (y m))) := by
    intro x y
    have hlen_xy : ∀ m, ((x.map fun c => if c = 0 then v else w) m).val.length =
        ((y.map fun c => if c = 0 then v else w) m).val.length := fun m => by
      simp only [ωSequence.get_map]
      split_ifs <;> simp [hvw_len]
    rw [chiMap_eq, chiMap_eq, convolve₂_append_of_length_eq rfl,
      convolve₂_flatten_of_length_eq _ _ hlen_xy, ← zipWord_val u u rfl,
      hom_map_act_append, hom_map_flatten]
    congr 2; ext m
    change δ.toPlus
        (zipWord (if x m = 0 then v else w) (if y m = 0 then v else w) (hlen_xy m)) =
      bitPair (x m) (y m)
    dsimp only [bitPair]
    split_ifs
    · exact hδ_vv
    · exact hδ_vw
    · exact hδ_wv
    · exact hδ_ww
  have hδ_01_10 :
      δ.toOmega (convolve₂ (chiMap u.val v w alt01) (chiMap u.val v w alt10)) =
        T.act t₀ (T.pi (ωSequence.const (T.mul p q))) := by
    rw [hδ_chi]; congr 1
    rw [← T.pi_group _ (fun i => 2 * i) (fun _ _ h => by dsimp only; omega) rfl]
    congr 1; ext i
    change semigroupProdRange T.mul _ (2 * i) (2 * (i + 1) - 2 * i - 1) = T.mul p q
    rw [show 2 * (i + 1) - 2 * i - 1 = 1 by omega, semigroupProdRange_succ,
      semigroupProdRange_zero]
    have h0 : bitPair (alt01 (2 * i)) (alt10 (2 * i)) = p := by
      simp [alt01_apply, alt10_apply, bitPair, Nat.mul_mod_right]
    have h1 : bitPair (alt01 (2 * i + 1)) (alt10 (2 * i + 1)) = q := by
      simp [alt01_apply, alt10_apply, bitPair, Nat.add_mod]
    exact congrArg₂ T.mul h0 h1
  have hδ_10_01 :
      δ.toOmega (convolve₂ (chiMap u.val v w alt10) (chiMap u.val v w alt01)) =
        T.act t₀ (T.pi (ωSequence.const (T.mul q p))) := by
    rw [hδ_chi]; congr 1
    rw [← T.pi_group _ (fun i => 2 * i) (fun _ _ h => by dsimp only; omega) rfl]
    congr 1; ext i
    change semigroupProdRange T.mul _ (2 * i) (2 * (i + 1) - 2 * i - 1) = T.mul q p
    rw [show 2 * (i + 1) - 2 * i - 1 = 1 by omega, semigroupProdRange_succ,
      semigroupProdRange_zero]
    have h0 : bitPair (alt10 (2 * i)) (alt01 (2 * i)) = q := by
      simp [alt01_apply, alt10_apply, bitPair, Nat.mul_mod_right]
    have h1 : bitPair (alt10 (2 * i + 1)) (alt01 (2 * i + 1)) = p := by
      simp [alt01_apply, alt10_apply, bitPair, Nat.add_mod]
    exact congrArg₂ T.mul h0 h1
  -- Step 6: BKR Lemma 3.5 (`¬ E (χ(alt01)) (χ(alt10))`)
  have hnot_E_alt : ¬ E (chiMap u.val v w alt01) (chiMap u.val v w alt10) := by
    intro hEalt
    let wa : ωSequence (Fin 2) := ωSequence.mk fun n => if n % 4 = 3 then 1 else 0
    let wb : ωSequence (Fin 2) := ωSequence.mk fun n => if n % 2 = 0 then 1 else 0
    let wc : ωSequence (Fin 2) := ωSequence.mk fun n => if n % 4 = 2 then 0 else 1
    have hδ_ab : δ.toOmega (convolve₂ (chiMap u.val v w wa) (chiMap u.val v w wb)) =
        T.act t₀ (T.pi (ωSequence.const (T.mul p q))) := by
      rw [hδ_chi]; congr 1
      rw [← T.pi_group _ (fun i => 4 * i) (fun _ _ h => by dsimp only; omega) rfl]
      congr 1; ext i
      change semigroupProdRange T.mul _ (4 * i) (4 * (i + 1) - 4 * i - 1) = T.mul p q
      rw [show 4 * (i + 1) - 4 * i - 1 = 3 by omega]
      simp only [semigroupProdRange_succ, semigroupProdRange_zero]
      have h0 : bitPair (wa (4 * i)) (wb (4 * i)) = p := by
        simp [wa, wb, bitPair, show (4 * i) % 4 = 0 by omega, show (4 * i) % 2 = 0 by omega]
      have h1 : bitPair (wa (4 * i + 1)) (wb (4 * i + 1)) = d₀ := by
        simp [wa, wb, bitPair, show (4 * i + 1) % 4 = 1 by omega,
          show (4 * i + 1) % 2 = 1 by omega]
      have h2 : bitPair (wa (4 * i + 1 + 1)) (wb (4 * i + 1 + 1)) = p := by
        simp [wa, wb, bitPair, show (4 * i + 1 + 1) % 4 = 2 by omega,
          show (4 * i + 1 + 1) % 2 = 0 by omega]
      have h3 : bitPair (wa (4 * i + 1 + 1 + 1)) (wb (4 * i + 1 + 1 + 1)) = q := by
        simp [wa, wb, bitPair, show (4 * i + 1 + 1 + 1) % 4 = 3 by omega,
          show (4 * i + 1 + 1 + 1) % 2 = 1 by omega]
      change T.mul (bitPair (wa (4 * i)) (wb (4 * i)))
        (T.mul (bitPair (wa (4 * i + 1)) (wb (4 * i + 1)))
          (T.mul (bitPair (wa (4 * i + 1 + 1)) (wb (4 * i + 1 + 1)))
            (bitPair (wa (4 * i + 1 + 1 + 1)) (wb (4 * i + 1 + 1 + 1))))) = T.mul p q
      rw [h0, h1, h2, h3, ← T.mul_assoc, ← T.mul_assoc, hpd, hp_idem]
    have hδ_bc : δ.toOmega (convolve₂ (chiMap u.val v w wb) (chiMap u.val v w wc)) =
        T.act t₀ (T.pi (ωSequence.const (T.mul p q))) := by
      rw [hδ_chi]; congr 1
      let kg : ℕ → ℕ := fun i => match i with | 0 => 0 | i + 1 => 4 * i + 3
      have hkg : StrictMono kg := strictMono_nat_of_lt_succ fun i => by
        cases i <;> simp [kg]
      rw [← T.pi_group _ kg hkg rfl]
      congr 1; ext i
      cases i with
      | zero =>
        change semigroupProdRange T.mul _ 0 (3 - 0 - 1) = T.mul p q
        simp only [show 3 - 0 - 1 = 2 by omega, semigroupProdRange_succ, semigroupProdRange_zero]
        have h0 : bitPair (wb 0) (wc 0) = d₀ := by simp [wb, wc, bitPair]
        have h1 : bitPair (wb 1) (wc 1) = p := by simp [wb, wc, bitPair]
        have h2 : bitPair (wb 2) (wc 2) = q := by simp [wb, wc, bitPair]
        change T.mul (bitPair (wb 0) (wc 0))
          (T.mul (bitPair (wb 1) (wc 1)) (bitPair (wb 2) (wc 2))) = _
        rw [h0, h1, h2, ← T.mul_assoc, hdp]
      | succ i =>
        change semigroupProdRange T.mul _ (4 * i + 3) ((4 * (i + 1) + 3) - (4 * i + 3) - 1) =
          T.mul p q
        rw [show 4 * (i + 1) + 3 - (4 * i + 3) - 1 = 3 by omega]
        simp only [semigroupProdRange_succ, semigroupProdRange_zero]
        have h0 : bitPair (wb (4 * i + 3)) (wc (4 * i + 3)) = p := by
          simp [wb, wc, bitPair, show (4 * i + 3) % 2 = 1 by omega,
            show (4 * i + 3) % 4 = 3 by omega]
        have h1 : bitPair (wb (4 * i + 3 + 1)) (wc (4 * i + 3 + 1)) = d₀ := by
          simp [wb, wc, bitPair, show (4 * i + 3 + 1) % 2 = 0 by omega,
            show (4 * i + 3 + 1) % 4 = 0 by omega]
        have h2 : bitPair (wb (4 * i + 3 + 1 + 1)) (wc (4 * i + 3 + 1 + 1)) = p := by
          simp [wb, wc, bitPair, show (4 * i + 3 + 1 + 1) % 2 = 1 by omega,
            show (4 * i + 3 + 1 + 1) % 4 = 1 by omega]
        have h3 : bitPair (wb (4 * i + 3 + 1 + 1 + 1)) (wc (4 * i + 3 + 1 + 1 + 1)) = q := by
          simp [wb, wc, bitPair, show (4 * i + 3 + 1 + 1 + 1) % 2 = 0 by omega,
            show (4 * i + 3 + 1 + 1 + 1) % 4 = 2 by omega]
        change T.mul (bitPair (wb (4 * i + 3)) (wc (4 * i + 3)))
          (T.mul (bitPair (wb (4 * i + 3 + 1)) (wc (4 * i + 3 + 1)))
            (T.mul (bitPair (wb (4 * i + 3 + 1 + 1)) (wc (4 * i + 3 + 1 + 1)))
              (bitPair (wb (4 * i + 3 + 1 + 1 + 1)) (wc (4 * i + 3 + 1 + 1 + 1))))) = T.mul p q
        rw [h0, h1, h2, h3, ← T.mul_assoc, ← T.mul_assoc, hpd, hp_idem]
    have hδ_ac : δ.toOmega (convolve₂ (chiMap u.val v w wa) (chiMap u.val v w wc)) =
        T.act t₀ (T.pi (ωSequence.const α)) := by
      rw [hδ_chi, ← hpi_p_eq_α]; congr 1
      rw [← T.pi_group _ (fun i => 4 * i) (fun _ _ h => by dsimp only; omega) rfl]
      congr 1; ext i
      change semigroupProdRange T.mul _ (4 * i) (4 * (i + 1) - 4 * i - 1) = p
      rw [show 4 * (i + 1) - 4 * i - 1 = 3 by omega]
      simp only [semigroupProdRange_succ, semigroupProdRange_zero]
      have h0 : bitPair (wa (4 * i)) (wc (4 * i)) = p := by
        simp [wa, wc, bitPair, show (4 * i) % 4 = 0 by omega]
      have h1 : bitPair (wa (4 * i + 1)) (wc (4 * i + 1)) = p := by
        simp [wa, wc, bitPair, show (4 * i + 1) % 4 = 1 by omega]
      have h2 : bitPair (wa (4 * i + 1 + 1)) (wc (4 * i + 1 + 1)) = d₀ := by
        simp [wa, wc, bitPair, show (4 * i + 1 + 1) % 4 = 2 by omega]
      have h3 : bitPair (wa (4 * i + 1 + 1 + 1)) (wc (4 * i + 1 + 1 + 1)) = d₀ := by
        simp [wa, wc, bitPair, show (4 * i + 1 + 1 + 1) % 4 = 3 by omega]
      change T.mul (bitPair (wa (4 * i)) (wc (4 * i)))
        (T.mul (bitPair (wa (4 * i + 1)) (wc (4 * i + 1)))
          (T.mul (bitPair (wa (4 * i + 1 + 1)) (wc (4 * i + 1 + 1)))
            (bitPair (wa (4 * i + 1 + 1 + 1)) (wc (4 * i + 1 + 1 + 1))))) = p
      rw [h0, h1, h2, h3, hd₀_idem, hpd, hp_idem]
    have hE_ab : E (chiMap u.val v w wa) (chiMap u.val v w wb) :=
      hδ _ _ _ _ (hchi_mem alt01) (hchi_mem alt10) (hchi_mem wa) (hchi_mem wb)
        hEalt (hδ_01_10.trans hδ_ab.symm)
    have hE_bc : E (chiMap u.val v w wb) (chiMap u.val v w wc) :=
      hδ _ _ _ _ (hchi_mem alt01) (hchi_mem alt10) (hchi_mem wb) (hchi_mem wc)
        hEalt (hδ_01_10.trans hδ_bc.symm)
    have hE_ac : E (chiMap u.val v w wa) (chiMap u.val v w wc) :=
      hE_trans _ (hchi_mem wa) _ (hchi_mem wb) _ (hchi_mem wc) hE_ab hE_bc
    exact hnot_E_alpha _ (hchi_mem wa) _ (hchi_mem wc) hδ_ac hE_ac
  -- Assemble the final conclusion
  refine ⟨u, v, w, by simp only [NonemptyWord.length_eq, hvw_len], hvw_ne, hchi_mem, hnot_E_alt, ?_⟩
  intro x y hxy hyx
  rw [hδ_chi, hδ_01_10, hδ_10_01]
  have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c => by
    have hlt := c.2
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with h1 | h0
    · right; exact Fin.ext h1
    · left; exact Fin.ext (by omega)
  have hp_inf : { n | bitPair (x n) (y n) = p }.Infinite := by
    refine hyx.mono fun n hn => ?_
    have hyn : y n = 1 := mem_support.mp hn.1
    have hxn : x n = 0 := (hfin2 (x n)).resolve_right fun h => hn.2 (mem_support.mpr h)
    simp [bitPair, hxn, hyn]
  have hq_inf : { n | bitPair (x n) (y n) = q }.Infinite := by
    refine hxy.mono fun n hn => ?_
    have hxn : x n = 1 := mem_support.mp hn.1
    have hyn : y n = 0 := (hfin2 (y n)).resolve_right fun h => hn.2 (mem_support.mpr h)
    simp [bitPair, hxn, hyn]
  have hval : ∀ n, bitPair (x n) (y n) = d₀ ∨ bitPair (x n) (y n) = p ∨
      bitPair (x n) (y n) = q := fun n => by
    dsimp only [bitPair]
    split_ifs <;> simp
  rcases bkr_lemma34 T hd₀_idem hp_idem hq_idem hdp hpd hdq hqd
      (ωSequence.mk fun n => bitPair (x n) (y n)) hval hp_inf hq_inf with h1 | h2
  · left; exact congrArg (T.act t₀) h1
  · right; exact congrArg (T.act t₀) h2

end Papers.arxiv_0912_2625
