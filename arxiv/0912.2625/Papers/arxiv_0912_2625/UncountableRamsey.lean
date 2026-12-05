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
public import Papers.arxiv_0912_2625.BKRCore
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Uncountable Ramsey Theory for ω-Automatic Partitions

This module formalizes Section 2.1 of Dietrich Kuske, *"Is Ramsey's theorem ω-automatic?"*
(`arXiv:0912.2625`), together with the Bárány–Kaiser–Rubin dichotomy for `ω`-automatic
equivalence relations:

## Main results

- `omegaAutomatic_equiv_dichotomy`: every `ω`-automatic equivalence relation `E` on an `ω`-regular
  language `L` either has all classes hit by finitely many ultimately periodic `∼_e`-classes or
  admits a continuum-sized family `H_{u,v,w}` of pairwise inequivalent words.
- `uncountable_omegaAutomatic_card_continuum`: every uncountable `ω`-automatic quotient has
  cardinality `𝔠`.
- `prop_ramsey` (Proposition `P-ramsey`): injective `(2, 1 + ℓ)`-partition with `𝔠` equivalence
  classes in `E_0` admits `i`-homogeneous `H_{u,v,w}` (`1 ≤ i ≤ ℓ`).
- `prop_ramsey2` (Proposition `P-ramsey2`): any `ω`-automatic `(2, ℓ)`-partition of size `𝔠`
  admits `u, v, w` with `h(H_{u,v,w})` homogeneous of size `𝔠`.
- `theorem_uncountable` (Theorem `T-uncountable`):
  `(𝔠, ωA) → (𝔠, co-ωerCF ∩ Λ)^2_ℓ` for all `ℓ ≥ 2`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Set
open scoped Cardinal

/-! ### BKR Dichotomy and Continuum Cardinality Theorem -/

/-- Helper: every word in `languageN` has infinite support. -/
theorem languageN_support_infinite {x : ωSequence (Fin 2)} (hx : x ∈ languageN) :
    (support x).Infinite := by
  have h10 := (mem_omegaPow'_onePlusZeroPlus_iff.mp (lemma_almost_disjoint.1 hx)).2.1
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨m, hm, hxm⟩ := h10 (n + 1)
  exact ⟨m, mem_support.mpr hxm, by omega⟩

/-- Helper: distinct words in `languageN` have both symmetric support differences infinite. -/
theorem languageN_support_sdiff_infinite {x y : ωSequence (Fin 2)}
    (hx : x ∈ languageN) (hy : y ∈ languageN) (hne : x ≠ y) :
    (support x \ support y).Infinite ∧ (support y \ support x).Infinite := by
  have hfin := lemma_almost_disjoint.2.2.2 x hx y hy hne
  constructor
  · have hEq : support x \ support y = support x \ (support x ∩ support y) := by
      ext n; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [hEq]; exact (languageN_support_infinite hx).sdiff hfin
  · have hEq : support y \ support x = support y \ (support x ∩ support y) := by
      ext n; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [hEq]; exact (languageN_support_infinite hy).sdiff hfin

/-- Singleton of an ultimately periodic `ω`-word `u ++ω v^ω` is `ω`-regular. -/
theorem isRegular_singleton_ultimately_periodic {Γ : Type} (u : List Γ) (v : NonemptyWord Γ) :
    (ωLanguage.ofSet {u ++ω NonemptyWord.flatten (ωSequence.const v)}).IsRegular := by
  have hsing : ∀ l : List Γ, ({l} : Language Γ).IsRegular := by
    intro l
    induction l with
    | nil => exact Cslib.Language.IsRegular.one
    | cons a l ih =>
      have hEq : ({a :: l} : Language Γ) = {[a]} * {l} := by
        ext z; simp [Language.mem_mul, eq_comm]
      rw [hEq]; exact (Cslib.Language.IsRegular.char a).mul ih
  have hEq : ωLanguage.ofSet {u ++ω NonemptyWord.flatten (ωSequence.const v)} =
      ({u} : Language Γ) * omegaPow' ({v.val} : Language Γ) := by
    apply ωLanguage.mem_ext
    intro z
    rw [ωLanguage.mem_hmul]
    change z = u ++ω NonemptyWord.flatten (ωSequence.const v) ↔
      ∃ p, p = u ∧ ∃ y ∈ omegaPow' ({v.val} : Language Γ), p ++ω y = z
    constructor
    · rintro rfl
      refine ⟨u, rfl, NonemptyWord.flatten (ωSequence.const v), ?_, rfl⟩
      rw [mem_omegaPow']
      refine ⟨fun k => k * v.val.length,
        fun a b hab => Nat.mul_lt_mul_of_pos_right hab v.val_length_pos, by simp, fun k => ?_⟩
      have hcum : ∀ j, NonemptyWord.cumLen (ωSequence.const v) j = j * v.val.length := by
        intro j; induction j with
        | zero => simp [NonemptyWord.cumLen_zero]
        | succ j ih => rw [NonemptyWord.cumLen_succ, ih, Nat.succ_mul]; rfl
      dsimp only
      rw [← hcum k, ← hcum (k + 1), NonemptyWord.flatten_extract]
      rfl
    · rintro ⟨_, rfl, y, hy, rfl⟩
      congr 1
      rw [mem_omegaPow'] at hy
      obtain ⟨f, hf_mono, hf0, hf_mem⟩ := hy
      have hflat := drop_eq_flatten_extract y hf_mono
      rw [hf0, ωSequence.drop_zero] at hflat
      rw [hflat]
      congr 1; apply ωSequence.ext; intro m
      exact NonemptyWord.ext (hf_mem m)
  rw [hEq]
  exact ωLanguage.IsRegular.hmul (hsing u) (isRegular_omegaPow' (hsing v.val))

/-- BKR Dichotomy: for any `ω`-regular language `L` and `ω`-automatic equivalence relation `E`
restricted to `L`, EITHER:
1. finitely many ultimately periodic words `ys : Fin m → ωSequence Γ` in `L` cover every `E`-class
   via their `∼_e`-classes (`∀ y ∈ L, ∃ j, ∃ z ∈ L, ultimatelyEqual (ys j) z ∧ E z y`), OR
2. there exist nonempty words `u, v, w` (`|v| = |w|`, `v ≠ w`) such that `H_{u,v,w} ⊆ L` and
   distinct words in `H_{u,v,w}` lie in distinct `E`-classes (so `#(L / E) = 𝔠`). -/
theorem omegaAutomatic_equiv_dichotomy {Γ : Type}
    {L : ωLanguage Γ} (hL : L.IsRegular)
    {E : ωSequence Γ → ωSequence Γ → Prop}
    (hE_auto : IsOmegaAutomaticBinRel fun x y => x ∈ L ∧ y ∈ L ∧ E x y)
    (hE_refl : ∀ x ∈ L, E x x)
    (hE_symm : ∀ x ∈ L, ∀ y ∈ L, E x y → E y x)
    (hE_trans : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, E x y → E y z → E x z) :
    (∃ (m : ℕ) (us : Fin m → List Γ) (vs : Fin m → NonemptyWord Γ),
      (∀ j, us j ++ω NonemptyWord.flatten (ωSequence.const (vs j)) ∈ L) ∧
      ∀ y ∈ L, ∃ j : Fin m, ∃ z ∈ L,
        ultimatelyEqual (us j ++ω NonemptyWord.flatten (ωSequence.const (vs j))) z ∧ E z y) ∨
    (∃ u v w : NonemptyWord Γ, v.length = w.length ∧ v ≠ w ∧
      languageH u.val v w ≤ L ∧
      ∀ x ∈ languageH u.val v w, ∀ y ∈ languageH u.val v w, x ≠ y → ¬ E x y) := by
  classical
  obtain ⟨S₁, S₂, hfinS₁, hfinS₂, S, TS, γ, hγEq⟩ := (isRegular_iff_omegaSemigroup L).mp hL
  rw [isOmegaAutomaticBinRel_iff] at hE_auto
  obtain ⟨T₁, T₂, hfinT₁, hfinT₂, T, TT, δ, hδEq⟩ := (isRegular_iff_omegaSemigroup _).mp hE_auto
  have hE_auto' : IsOmegaAutomaticBinRel fun x y => x ∈ L ∧ y ∈ L ∧ E x y := by
    rw [isOmegaAutomaticBinRel_iff, hδEq]
    exact (isRegular_iff_omegaSemigroup _).mpr ⟨T₁, T₂, hfinT₁, hfinT₂, T, TT, δ, rfl⟩
  have hγ : ∀ x ∈ L, ∀ y, γ.toOmega x = γ.toOmega y → y ∈ L := by
    intro x hx y hxy
    have hiff : ∀ z, z ∈ L ↔ γ.toOmega z ∈ TS := fun z =>
      iff_of_eq (congrArg (z ∈ ·) hγEq)
    exact (hiff y).mpr (hxy ▸ (hiff x).mp hx)
  have hδ : ∀ x x' y y', x ∈ L → x' ∈ L → y ∈ L → y' ∈ L →
      E x x' → δ.toOmega (convolve₂ x x') = δ.toOmega (convolve₂ y y') → E y y' := by
    intro x x' y y' hx hx' hy hy' hExx' hEq
    have hmem : ∀ a b : ωSequence Γ,
        (a ∈ L ∧ b ∈ L ∧ E a b) ↔ δ.toOmega (convolve₂ a b) ∈ TT := fun a b => by
      have h1 : convolve₂ a b ∈ ωLanguage.ofSet { z : ωSequence (Γ × Γ) |
          z.map Prod.fst ∈ L ∧ z.map Prod.snd ∈ L ∧ E (z.map Prod.fst) (z.map Prod.snd) } ↔
          convolve₂ a b ∈ ωLanguage.ofSet (δ.toOmega ⁻¹' TT) :=
        iff_of_eq (congrArg (convolve₂ a b ∈ ·) hδEq)
      have hf : (convolve₂ a b).map Prod.fst = a := by ext n; simp [ωSequence.get_map]
      have hs : (convolve₂ a b).map Prod.snd = b := by ext n; simp [ωSequence.get_map]
      change (convolve₂ a b).map Prod.fst ∈ L ∧ (convolve₂ a b).map Prod.snd ∈ L ∧
        E ((convolve₂ a b).map Prod.fst) ((convolve₂ a b).map Prod.snd) ↔
        δ.toOmega (convolve₂ a b) ∈ TT at h1
      rwa [hf, hs] at h1
    have hxx' : δ.toOmega (convolve₂ x x') ∈ TT := (hmem x x').mp ⟨hx, hx', hExx'⟩
    exact ((hmem y y').mpr (hEq ▸ hxx')).2.2
  let C := Nat.card S₁ * Nat.card T₁
  have hgreedy : ∀ k : ℕ,
      (∃ (m : ℕ) (us : Fin m → List Γ) (vs : Fin m → NonemptyWord Γ),
        (∀ j, us j ++ω NonemptyWord.flatten (ωSequence.const (vs j)) ∈ L) ∧
        ∀ y ∈ L, ∃ j : Fin m, ∃ z ∈ L,
          ultimatelyEqual (us j ++ω NonemptyWord.flatten (ωSequence.const (vs j))) z ∧ E z y) ∨
      (∃ (us : Fin k → List Γ) (vs : Fin k → NonemptyWord Γ),
        let xs : Fin k → ωSequence Γ := fun i =>
          us i ++ω NonemptyWord.flatten (ωSequence.const (vs i))
        (∀ i, xs i ∈ L) ∧
        ∀ i j : Fin k, i < j → ∀ z ∈ L, ultimatelyEqual (xs i) z → ¬ E z (xs j)) := by
    intro k
    induction k with
    | zero =>
      right
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      rcases ih with hcov | ⟨us, vs, hmem_k, hsep_k⟩
      · exact Or.inl hcov
      · let xs : Fin k → ωSequence Γ := fun i =>
          us i ++ω NonemptyWord.flatten (ωSequence.const (vs i))
        let covSet : Fin k → ωLanguage Γ := fun i =>
          ωLanguage.ofSet { y | ∃ z ∈ (ωLanguage.ofSet { z | ∃ w ∈
              ωLanguage.ofSet {xs i}, ultimatelyEqual w z } ⊓ L),
            z ∈ L ∧ y ∈ L ∧ E z y }
        have hcov_reg : ∀ i : Fin k, (covSet i).IsRegular := fun i => by
          apply hE_auto'.image_regular
          apply ωLanguage.IsRegular.inf _ hL
          exact (ultimatelyEqual_isOmegaAutomatic Γ).image_regular
            (isRegular_singleton_ultimately_periodic (us i) (vs i))
        let covAll : ωLanguage Γ := ⨆ i ∈ (Set.univ : Set (Fin k)), covSet i
        have hcovAll_reg : covAll.IsRegular := ωLanguage.IsRegular.iSup fun i _ => hcov_reg i
        let rem : ωLanguage Γ := L ⊓ covAllᶜ
        have hrem_reg : rem.IsRegular := hL.inf (isRegular_compl hcovAll_reg)
        by_cases hne : rem.toSet.Nonempty
        · obtain ⟨u', v', huv_mem⟩ := isRegular_exists_ultimately_periodic hrem_reg hne
          have hmem' : u' ++ω NonemptyWord.flatten (ωSequence.const v') ∈ L := huv_mem.1
          have hnot_cov : u' ++ω NonemptyWord.flatten (ωSequence.const v') ∉ covAll := huv_mem.2
          right
          refine ⟨Fin.snoc us u', Fin.snoc vs v', ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa using hmem'
            · intro j; simpa using hmem_k j
          · intro i j hij z hzL hue hEz
            refine Fin.lastCases ?_ ?_ j hij hEz
            · intro hi_lt hEz_last
              have hi_ne : i ≠ Fin.last k := ne_of_lt hi_lt
              obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi_ne
              apply hnot_cov
              rw [ωLanguage.mem_iSup]
              refine ⟨i', ?_⟩
              rw [ωLanguage.mem_iSup]
              refine ⟨Set.mem_univ i', ?_⟩
              change ∃ z' ∈ (ωLanguage.ofSet { z' | ∃ w ∈ ωLanguage.ofSet {xs i'},
                ultimatelyEqual w z' } ⊓ L),
                z' ∈ L ∧ (u' ++ω NonemptyWord.flatten (ωSequence.const v')) ∈ L ∧
                  E z' (u' ++ω NonemptyWord.flatten (ωSequence.const v'))
              refine ⟨z, ⟨⟨xs i', rfl, by simpa [xs] using hue⟩, hzL⟩, hzL, hmem',
                by simpa using hEz_last⟩
            · intro j' hij' hEz'
              have hi_lt : i < j'.castSucc := hij'
              have hi_ne : i ≠ Fin.last k := ne_of_lt (lt_trans hi_lt (Fin.castSucc_lt_last j'))
              obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi_ne
              have hi'j' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hi_lt
              exact hsep_k i' j' hi'j' z hzL (by simpa [xs] using hue) (by simpa [xs] using hEz')
        · left
          rw [Set.not_nonempty_iff_eq_empty] at hne
          refine ⟨k, us, vs, hmem_k, fun y hyL => ?_⟩
          have hy_cov : y ∈ covAll := by
            by_contra hnc
            have : y ∈ rem.toSet := ⟨hyL, hnc⟩
            rw [hne] at this
            exact this
          rw [ωLanguage.mem_iSup] at hy_cov
          obtain ⟨j, hj⟩ := hy_cov
          rw [ωLanguage.mem_iSup] at hj
          obtain ⟨_, z, ⟨⟨w, hw, hue⟩, hzL⟩, _, _, hEzy⟩ := hj
          have hweq : w = xs j := hw
          subst hweq
          exact ⟨j, z, hzL, hue, hEzy⟩
  rcases hgreedy (C + 1) with hcov | ⟨us, vs, hmem, hsep⟩
  · exact Or.inl hcov
  · right
    let xs : Fin (C + 1) → ωSequence Γ := fun i =>
      us i ++ω NonemptyWord.flatten (ωSequence.const (vs i))
    obtain ⟨u, v, w, hlen, hne, hchi_mem, hnot_alt, hlem34⟩ :=
      bkr_core γ δ hE_refl hE_trans hγ hδ le_rfl xs hmem hsep
    refine ⟨u, v, w, hlen, hne, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_languageH_iff.mp hz
      exact hchi_mem x
    · intro a ha b hb hab hEab
      obtain ⟨x, hxN, rfl⟩ := mem_languageH_iff.mp ha
      obtain ⟨y, hyN, rfl⟩ := mem_languageH_iff.mp hb
      have hxy : x ≠ y := fun h => hab (congrArg (chiMap u.val v w) h)
      obtain ⟨hs1, hs2⟩ := languageN_support_sdiff_infinite hxN hyN hxy
      rcases hlem34 x y hs1 hs2 with h1 | h2
      · exact hnot_alt (hδ _ _ _ _ (hchi_mem x) (hchi_mem y)
          (hchi_mem alt01) (hchi_mem alt10) hEab h1)
      · exact hnot_alt (hE_symm _ (hchi_mem alt10) _ (hchi_mem alt01)
          (hδ _ _ _ _ (hchi_mem x) (hchi_mem y)
            (hchi_mem alt10) (hchi_mem alt01) hEab h2))

/-- Every uncountable `ω`-automatic quotient has cardinality `𝔠` (Bárány–Kaiser–Rubin 2008). -/
theorem uncountable_omegaAutomatic_card_continuum {Γ : Type} [Finite Γ] {V : Type}
    {L : ωLanguage Γ} (hL : L.IsRegular)
    (h : ωSequence Γ → V) (hsurj : ∀ v : V, ∃ x ∈ L, h x = v)
    (heq : IsOmegaAutomaticBinRel fun x y => x ∈ L ∧ y ∈ L ∧ h x = h y)
    (hunc : Cardinal.aleph 1 ≤ #V) :
    #V = 𝔠 := by
  have hle_c : #V ≤ 𝔠 := by
    have hsurj' : Function.Surjective (fun x : L.toSet => h x.1) := fun v => by
      obtain ⟨x, hx, rfl⟩ := hsurj v; exact ⟨⟨x, hx⟩, rfl⟩
    calc #V ≤ #L.toSet := Cardinal.mk_le_of_surjective hsurj'
      _ ≤ #(ωSequence Γ) := Cardinal.mk_subtype_le _
      _ = #(ℕ → Γ) := Cardinal.mk_congr
          ⟨fun x => x.get, ωSequence.mk, fun _ => rfl, fun _ => rfl⟩
      _ = #Γ ^ ℵ₀ := by simp
      _ ≤ ℵ₀ ^ ℵ₀ := Cardinal.power_le_power_right (Cardinal.lt_aleph0_of_finite Γ).le
      _ = 𝔠 := Cardinal.aleph0_power_aleph0
  apply le_antisymm hle_c
  rcases omegaAutomatic_equiv_dichotomy hL heq
      (fun _ _ => rfl) (fun _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) with
    ⟨m, us, vs, _, hcov⟩ | ⟨u, v, w, hlen, hne, hsub, hdist⟩
  · exfalso
    let ys : Fin m → ωSequence Γ := fun j =>
      us j ++ω NonemptyWord.flatten (ωSequence.const (vs j))
    let U : Set (ωSequence Γ) := ⋃ j : Fin m, { z | ultimatelyEqual (ys j) z }
    have hU_count : U.Countable :=
      Set.countable_iUnion fun j => ultimatelyEqual_class_countable (ys j)
    have hV_sub : (Set.univ : Set V) ⊆ h '' U := by
      intro v _
      obtain ⟨y, hyL, rfl⟩ := hsurj v
      obtain ⟨j, z, _, hue, hzy⟩ := hcov y hyL
      exact ⟨z, Set.mem_iUnion.mpr ⟨j, hue⟩, hzy⟩
    have hV_count : (Set.univ : Set V).Countable := (hU_count.image h).mono hV_sub
    have hV_le : #V ≤ ℵ₀ := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.le_aleph0_iff_set_countable.mpr hV_count
    have hlt : ℵ₀ < Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
    exact not_lt_of_ge (le_trans hunc hV_le) hlt
  · have hN_card : #(languageN.toSet) = 𝔠 :=
      inLambda_card_continuum lemma_almost_disjoint.2.2.1
    have hinj : Function.Injective (fun x : languageN.toSet => h (chiMap u.val v w x.1)) := by
      intro x₁ x₂ hEq
      by_contra hne_x
      have hne_val : x₁.1 ≠ x₂.1 := fun h => hne_x (Subtype.ext h)
      have hne_chi : chiMap u.val v w x₁.1 ≠ chiMap u.val v w x₂.1 :=
        fun h => hne_val (chiMap_injective u.val hlen hne h)
      exact hdist _ (mem_languageH_iff.mpr ⟨x₁.1, x₁.2, rfl⟩)
        _ (mem_languageH_iff.mpr ⟨x₂.1, x₂.2, rfl⟩) hne_chi hEq
    rw [← hN_card]
    exact Cardinal.mk_le_of_injective hinj

/-! ### Propositions `P-ramsey`, `P-ramsey2`, and Theorem `T-uncountable` -/

/-- Proposition `P-ramsey` (`main.tex:607-616`):
Let `G = (L, E_0, E_1, …, E_ℓ)` be a `(2, 1 + ℓ)`-partition with injective `ω`-automatic
presentation `(L, id)` such that `x ≈ y ↔ x = y ∨ {x, y} ∈ E_0` is an equivalence relation on `L`
with `𝔠` equivalence classes. Then there exist nonempty words `u, v, w` with `|v| = |w|` and
`v ≠ w` such that `H_{u,v,w} ⊆ L` is `i`-homogeneous for some `1 ≤ i ≤ ℓ`. -/
theorem prop_ramsey {Γ : Type} [Finite Γ] {ℓ : ℕ}
    {L : ωLanguage Γ} (G : Partition L.toSet 2 (1 + ℓ))
    (P : OmegaAutomaticPresentation Γ G)
    (hdom : P.dom = L)
    (hmap : ∀ x : ωSequence Γ, (hx : x ∈ L) → (P.map x).1 = x)
    (Rapprox : L.toSet → L.toSet → Prop)
    (hRapprox_def : ∀ x y : L.toSet, Rapprox x y ↔ x = y ∨ ∃ s ∈ G.edges 0, x ∈ s ∧ y ∈ s)
    (hRapprox_equiv : Equivalence Rapprox)
    (hcard : #(Quotient (Setoid.mk Rapprox hRapprox_equiv)) = 𝔠) :
    ∃ (u v w : NonemptyWord Γ) (i : Fin (1 + ℓ)),
      v.length = w.length ∧ v ≠ w ∧ 0 < i.1 ∧
      languageH u.val v w ≤ L ∧
      G.IsHomogeneousFor i { x : L.toSet | x.1 ∈ languageH u.val v w } := by
  classical
  have hL_reg : L.IsRegular := hdom ▸ P.dom_regular
  obtain ⟨S₁, S₂, hfinS₁, hfinS₂, S, TS, γ, hγEq⟩ := (isRegular_iff_omegaSemigroup L).mp hL_reg
  have hγ : ∀ x ∈ L, ∀ y, γ.toOmega x = γ.toOmega y → y ∈ L := by
    intro x hx y hxy
    have hiff : ∀ z, z ∈ L ↔ γ.toOmega z ∈ TS := fun z =>
      iff_of_eq (congrArg (z ∈ ·) hγEq)
    exact (hiff y).mpr (hxy ▸ (hiff x).mp hx)
  -- Recognize each `E_i` (as a binary relation on `L²`) and equality on `Γ^ω` via `ω`-semigroups
  have hedge_bin : ∀ i : Fin (1 + ℓ),
      IsOmegaAutomaticBinRel fun x y =>
        ∃ hx : x ∈ L, ∃ hy : y ∈ L, ({⟨x, hx⟩, ⟨y, hy⟩} : Finset L.toSet) ∈ G.edges i := by
    intro i
    have hbin := isOmegaAutomaticBinRel_of_fin2 (P.edge_automatic i)
    rw [isOmegaAutomaticBinRel_iff] at hbin ⊢
    convert hbin using 1
    apply ωLanguage.mem_ext
    intro z
    set x := z.map Prod.fst
    set y := z.map Prod.snd
    change (∃ hx : x ∈ L, ∃ hy : y ∈ L, ({⟨x, hx⟩, ⟨y, hy⟩} : Finset L.toSet) ∈ G.edges i) ↔
      (∀ j : Fin 2, (![x, y] : Fin 2 → ωSequence Γ) j ∈ P.dom) ∧
        ∃ s ∈ G.edges i, (↑s : Set L.toSet) = Set.range fun j : Fin 2 => P.map (![x, y] j)
    constructor
    · rintro ⟨hx, hy, hs⟩
      refine ⟨fun j => by fin_cases j <;> simpa [hdom] using ‹_›, {⟨x, hx⟩, ⟨y, hy⟩}, hs, ?_⟩
      ext w
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, Subtype.ext (hmap x hx)⟩
        · exact ⟨1, Subtype.ext (hmap y hy)⟩
      · rintro ⟨j, rfl⟩
        fin_cases j
        · left; exact Subtype.ext (hmap x hx)
        · right; exact Subtype.ext (hmap y hy)
    · rintro ⟨hmem, s, hs, hrange⟩
      have hx : x ∈ L := by simpa [hdom] using hmem 0
      have hy : y ∈ L := by simpa [hdom] using hmem 1
      refine ⟨hx, hy, ?_⟩
      have hs_eq : s = {⟨x, hx⟩, ⟨y, hy⟩} := by
        apply Finset.coe_injective
        rw [hrange]
        ext w
        simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, rfl⟩
          fin_cases j
          · left; exact Subtype.ext (hmap x hx)
          · right; exact Subtype.ext (hmap y hy)
        · rintro (rfl | rfl)
          · exact ⟨0, Subtype.ext (hmap x hx)⟩
          · exact ⟨1, Subtype.ext (hmap y hy)⟩
      rwa [← hs_eq]
  have hrec_i : ∀ i : Fin (1 + ℓ),
      ∃ (P₁ P₂ : Type) (_ : Finite P₁) (_ : Finite P₂)
        (M : OmegaSemigroup P₁ P₂) (A : Set P₂)
        (η : OmegaSemigroupHom (freeOmegaSemigroup (Γ × Γ)) M),
        ωLanguage.ofSet { z : ωSequence (Γ × Γ) |
          ∃ hx : z.map Prod.fst ∈ L, ∃ hy : z.map Prod.snd ∈ L,
            ({⟨z.map Prod.fst, hx⟩, ⟨z.map Prod.snd, hy⟩} : Finset L.toSet) ∈ G.edges i } =
          ωLanguage.ofSet (η.toOmega ⁻¹' A) := fun i =>
    (isRegular_iff_omegaSemigroup _).mp ((isOmegaAutomaticBinRel_iff).mp (hedge_bin i))
  choose P₁ P₂ hfinP₁ hfinP₂ M A η hηEq using hrec_i
  obtain ⟨Eq₁, Eq₂, hfinEq₁, hfinEq₂, MEq, AEq, ηEq, hEqEq⟩ :=
    (isRegular_iff_omegaSemigroup _).mp ((isOmegaAutomaticBinRel_iff).mp (eq_isOmegaAutomatic Γ))
  let TProd : OmegaSemigroup ((∀ i, P₁ i) × Eq₁) ((∀ i, P₂ i) × Eq₂) :=
    { mul := fun a b => (fun i => (M i).mul (a.1 i) (b.1 i), MEq.mul a.2 b.2)
      act := fun a x => (fun i => (M i).act (a.1 i) (x.1 i), MEq.act a.2 x.2)
      pi := fun f =>
        (fun i => (M i).pi (f.map fun g => g.1 i), MEq.pi (f.map Prod.snd))
      mul_assoc := fun a b c =>
        Prod.ext (funext fun i => (M i).mul_assoc _ _ _) (MEq.mul_assoc _ _ _)
      act_act := fun a b x =>
        Prod.ext (funext fun i => (M i).act_act _ _ _) (MEq.act_act _ _ _)
      act_pi := fun f =>
        Prod.ext
          (funext fun i => by simpa [ωSequence.drop_map] using (M i).act_pi (f.map fun g => g.1 i))
          (by simpa [ωSequence.drop_map] using MEq.act_pi (f.map Prod.snd))
      pi_group := fun f k hk hk0 => by
        have hprod : ∀ a n,
            semigroupProdRange (fun (x y : (∀ j, P₁ j) × Eq₁) =>
              (fun j => (M j).mul (x.1 j) (y.1 j), MEq.mul x.2 y.2)) f a n =
              (fun j => semigroupProdRange (M j).mul (f.map fun g => g.1 j) a n,
               semigroupProdRange MEq.mul (f.map Prod.snd) a n) := by
          intro a n
          induction n generalizing a with
          | zero => simp
          | succ n ih => simp only [semigroupProdRange_succ, ih]; rfl
        apply Prod.ext
        · funext i
          convert (M i).pi_group (f.map fun g => g.1 i) k hk hk0 using 2
          ext m; exact congrFun (congrArg Prod.fst (hprod (k m) (k (m + 1) - k m - 1))) i
        · convert MEq.pi_group (f.map Prod.snd) k hk hk0 using 2
          ext m; exact congrArg Prod.snd (hprod (k m) (k (m + 1) - k m - 1)) }
  let δ : OmegaSemigroupHom (freeOmegaSemigroup (Γ × Γ)) TProd :=
    { toPlus := fun w => (fun i => (η i).toPlus w, ηEq.toPlus w)
      toOmega := fun z => (fun i => (η i).toOmega z, ηEq.toOmega z)
      map_mul := fun u v =>
        Prod.ext (funext fun i => (η i).map_mul u v) (ηEq.map_mul u v)
      map_act := fun u z =>
        Prod.ext (funext fun i => (η i).map_act u z) (ηEq.map_act u z)
      map_pi := fun f =>
        Prod.ext
          (funext fun i => by
            change (η i).toOmega _ = (M i).pi ((f.map _).map fun (g : (∀ j, P₁ j) × Eq₁) => g.1 i)
            rw [ωSequence.map_map]; exact (η i).map_pi f)
          (by
            change ηEq.toOmega _ = MEq.pi ((f.map _).map Prod.snd)
            rw [ωSequence.map_map]; exact ηEq.map_pi f) }
  have : Finite (∀ i, P₁ i) := inferInstance
  have : Finite (∀ i, P₂ i) := inferInstance
  have : Finite ((∀ i, P₁ i) × Eq₁) := inferInstance
  have : Finite ((∀ i, P₂ i) × Eq₂) := inferInstance
  let E : ωSequence Γ → ωSequence Γ → Prop := fun x y =>
    ∃ hx : x ∈ L, ∃ hy : y ∈ L, Rapprox ⟨x, hx⟩ ⟨y, hy⟩
  have hE_refl : ∀ x ∈ L, E x x := fun x hx => ⟨hx, hx, hRapprox_equiv.refl ⟨x, hx⟩⟩
  have hE_trans : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, E x y → E y z → E x z :=
    fun x hx y hy z hz ⟨_, _, h1⟩ ⟨_, _, h2⟩ => ⟨hx, hz, hRapprox_equiv.trans h1 h2⟩
  have hδ_edge : ∀ (i : Fin (1 + ℓ)) (x x' y y' : ωSequence Γ),
      (hx : x ∈ L) → (hx' : x' ∈ L) → (hy : y ∈ L) → (hy' : y' ∈ L) →
      ({⟨x, hx⟩, ⟨x', hx'⟩} : Finset L.toSet) ∈ G.edges i →
      δ.toOmega (convolve₂ x x') = δ.toOmega (convolve₂ y y') →
      ({⟨y, hy⟩, ⟨y', hy'⟩} : Finset L.toSet) ∈ G.edges i := by
    intro i x x' y y' hx hx' hy hy' hmem hEq
    have hη_eq : (η i).toOmega (convolve₂ x x') = (η i).toOmega (convolve₂ y y') :=
      congrFun (congrArg Prod.fst hEq) i
    have hiff : ∀ a b : ωSequence Γ,
        (∃ ha : a ∈ L, ∃ hb : b ∈ L, ({⟨a, ha⟩, ⟨b, hb⟩} : Finset L.toSet) ∈ G.edges i) ↔
          (η i).toOmega (convolve₂ a b) ∈ A i := fun a b => by
      have h1 := iff_of_eq (congrArg (convolve₂ a b ∈ ·) (hηEq i))
      have hf : (convolve₂ a b).map Prod.fst = a := by ext n; simp [ωSequence.get_map]
      have hs : (convolve₂ a b).map Prod.snd = b := by ext n; simp [ωSequence.get_map]
      change (∃ ha : (convolve₂ a b).map Prod.fst ∈ L, ∃ hb : (convolve₂ a b).map Prod.snd ∈ L,
        ({⟨(convolve₂ a b).map Prod.fst, ha⟩, ⟨(convolve₂ a b).map Prod.snd, hb⟩} :
          Finset L.toSet) ∈ G.edges i) ↔ (η i).toOmega (convolve₂ a b) ∈ A i at h1
      rwa [hf, hs] at h1
    have hA : (η i).toOmega (convolve₂ x x') ∈ A i := (hiff x x').mp ⟨hx, hx', hmem⟩
    obtain ⟨_, _, hyy'⟩ := (hiff y y').mpr (hη_eq ▸ hA)
    exact hyy'
  have hδ_eq : ∀ x x' y y' : ωSequence Γ, x = x' →
      δ.toOmega (convolve₂ x x') = δ.toOmega (convolve₂ y y') → y = y' := by
    intro x x' y y' hxx' hEq
    have hη_eq : ηEq.toOmega (convolve₂ x x') = ηEq.toOmega (convolve₂ y y') :=
      congrArg Prod.snd hEq
    have hiff : ∀ a b : ωSequence Γ, a = b ↔ ηEq.toOmega (convolve₂ a b) ∈ AEq := fun a b => by
      have h1 := iff_of_eq (congrArg (convolve₂ a b ∈ ·) hEqEq)
      have hf : (convolve₂ a b).map Prod.fst = a := by ext n; simp [ωSequence.get_map]
      have hs : (convolve₂ a b).map Prod.snd = b := by ext n; simp [ωSequence.get_map]
      change (convolve₂ a b).map Prod.fst = (convolve₂ a b).map Prod.snd ↔
        ηEq.toOmega (convolve₂ a b) ∈ AEq at h1
      rwa [hf, hs] at h1
    exact (hiff y y').mpr (hη_eq ▸ (hiff x x').mp hxx')
  have hδ_E : ∀ x x' y y', x ∈ L → x' ∈ L → y ∈ L → y' ∈ L →
      E x x' → δ.toOmega (convolve₂ x x') = δ.toOmega (convolve₂ y y') → E y y' := by
    intro x x' y y' hx hx' hy hy' ⟨_, _, hR⟩ hEq
    refine ⟨hy, hy', (hRapprox_def _ _).mpr ?_⟩
    rcases (hRapprox_def _ _).mp hR with hsub | ⟨s, hs0, hxs, hx's⟩
    · left; exact Subtype.ext (hδ_eq x x' y y' (congrArg Subtype.val hsub) hEq)
    · by_cases hxx' : x = x'
      · left; exact Subtype.ext (hδ_eq x x' y y' hxx' hEq)
      · right
        have hs_eq : s = {⟨x, hx⟩, ⟨x', hx'⟩} := by
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (G.card_eq 0 s hs0)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxs hx's
          rcases hxs with h1 | h1 <;> rcases hx's with h2 | h2
          · exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hxx'
          · rw [h1, h2]
          · rw [h1, h2, Finset.pair_comm]
          · exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hxx'
        rw [hs_eq] at hs0
        exact ⟨{⟨y, hy⟩, ⟨y', hy'⟩}, hδ_edge 0 x x' y y' hx hx' hy hy' hs0 hEq, by simp, by simp⟩
  let R₁ : L.toSet → L.toSet → Prop := fun x y => ultimatelyEqual x.1 y.1
  have hR₁_count : ∀ x : L.toSet, { y : L.toSet | R₁ x y }.Countable := fun x => by
    have hinj : Function.Injective (Subtype.val : L.toSet → ωSequence Γ) := Subtype.val_injective
    exact (ultimatelyEqual_class_countable x.1).preimage hinj
  let C := Nat.card S₁ * Nat.card ((∀ i, P₁ i) × Eq₁)
  obtain ⟨xsSub, hxsSub_sep⟩ :=
    listing_lemma_fin hRapprox_equiv hR₁_count hcard (C + 1)
  have hxs_sep : ∀ i j : Fin (C + 1), i < j →
      ∀ z ∈ L, ultimatelyEqual (xsSub i).1 z → ¬ E z (xsSub j).1 := by
    intro i j hij z hzL hue ⟨_, _, hEz⟩
    have hdisj := hxsSub_sep i j hij
    exact Set.disjoint_left.mp hdisj hue (hRapprox_equiv.symm hEz)
  obtain ⟨u, v, w, hlen, hne, hchi_mem, hnot_alt, hlem34⟩ :=
    bkr_core γ δ hE_refl hE_trans hγ hδ_E le_rfl (fun i => (xsSub i).1)
      (fun i => (xsSub i).2) hxs_sep
  let a01 : L.toSet := ⟨chiMap u.val v w alt01, hchi_mem alt01⟩
  let a10 : L.toSet := ⟨chiMap u.val v w alt10, hchi_mem alt10⟩
  have ha_ne : a01 ≠ a10 := fun h =>
    hnot_alt ⟨a01.2, a10.2, by change Rapprox a01 a10; rw [← h]; exact hRapprox_equiv.refl a01⟩
  have hcard2 : ({a01, a10} : Finset L.toSet).card = 2 := Finset.card_pair ha_ne
  obtain ⟨i, hi_mem⟩ := G.covers {a01, a10} hcard2
  have hi_pos : 0 < i.1 := by
    by_contra h0
    have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hi0
    exact hnot_alt ⟨a01.2, a10.2,
      (hRapprox_def a01 a10).mpr (Or.inr ⟨{a01, a10}, hi_mem, by simp, by simp⟩)⟩
  refine ⟨u, v, w, i, hlen, hne, hi_pos, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_languageH_iff.mp hz
    exact hchi_mem x
  · rw [Partition.isHomogeneousFor_iff]
    intro s hs_card hs_sub
    obtain ⟨p₁, p₂, hp_ne, rfl⟩ := Finset.card_eq_two.mp hs_card
    have hp₁H : p₁.1 ∈ languageH u.val v w := hs_sub (by simp)
    have hp₂H : p₂.1 ∈ languageH u.val v w := hs_sub (by simp)
    obtain ⟨x, hxN, hxEq⟩ := mem_languageH_iff.mp hp₁H
    obtain ⟨y, hyN, hyEq⟩ := mem_languageH_iff.mp hp₂H
    have hxy : x ≠ y := fun h => hp_ne (Subtype.ext (by rw [← hxEq, ← hyEq, h]))
    obtain ⟨hs1, hs2⟩ := languageN_support_sdiff_infinite hxN hyN hxy
    have hpair_eq : ({p₁, p₂} : Finset L.toSet) = {⟨p₁.1, p₁.2⟩, ⟨p₂.1, p₂.2⟩} := rfl
    rw [hpair_eq]
    rcases hlem34 x y hs1 hs2 with h1 | h2
    · exact hδ_edge i a01.1 a10.1 p₁.1 p₂.1 a01.2 a10.2 p₁.2 p₂.2 hi_mem
        (by rw [← hxEq, ← hyEq]; exact h1.symm)
    · have hi_swap : ({a10, a01} : Finset L.toSet) ∈ G.edges i := by
        rwa [Finset.pair_comm]
      exact hδ_edge i a10.1 a01.1 p₁.1 p₂.1 a10.2 a01.2 p₁.2 p₂.2 hi_swap
        (by rw [← hxEq, ← hyEq]; exact h2.symm)

/-- Proposition `P-ramsey2` (`main.tex:681-686`):
For any `(2, ℓ)`-partition `G = (V, E₁, …, E_ℓ)` of size `𝔠` with an `ω`-automatic presentation
`(L, h)`, there exist nonempty words `u, v, w` with `|v| = |w|` and `v ≠ w` such that
`H_{u,v,w} ⊆ L` and `h(H_{u,v,w})` is homogeneous in `G` and of size `𝔠`. -/
theorem prop_ramsey2 {Γ : Type} [Finite Γ] {V : Type} {ℓ : ℕ}
    (G : Partition V 2 ℓ) (P : OmegaAutomaticPresentation Γ G) (hV : #V = 𝔠) :
    ∃ u v w : NonemptyWord Γ, v.length = w.length ∧ v ≠ w ∧
      languageH u.val v w ≤ P.dom ∧
      G.IsHomogeneous (P.map '' (languageH u.val v w).toSet) ∧
      #(P.map '' (languageH u.val v w).toSet) = 𝔠 := by
  classical
  let L := P.dom
  let E' : Fin (1 + ℓ) → Set (Finset L.toSet) := fun i =>
    if hi : i.1 = 0 then
      { s : Finset L.toSet | s.card = 2 ∧ ∀ x ∈ s, ∀ y ∈ s, P.map x.1 = P.map y.1 }
    else
      { s : Finset L.toSet | s.card = 2 ∧
        (s.image fun x => P.map x.1) ∈ G.edges ⟨i.1 - 1, by omega⟩ }
  have hE'_card : ∀ i s, s ∈ E' i → s.card = 2 := fun i s hs => by
    dsimp only [E'] at hs; split_ifs at hs <;> exact hs.1
  have hE'_disj : ∀ i j, i ≠ j → Disjoint (E' i) (E' j) := fun i j hij => by
    rw [Set.disjoint_left]
    intro s hsi hsj
    dsimp only [E'] at hsi hsj
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · exact hij (Fin.ext (by omega))
      · simp only [hi0, ↓reduceDIte] at hsi
        simp only [hj0, ↓reduceDIte] at hsj
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hsi.1
        have hEq : P.map x.1 = P.map y.1 := hsi.2 x (by simp) y (by simp)
        have hcard1 : (({x, y} : Finset L.toSet).image fun z => P.map z.1).card = 1 := by
          simp [hEq]
        have hcard2 := G.card_eq ⟨j.1 - 1, by omega⟩ _ hsj.2
        omega
    · by_cases hj0 : j.1 = 0
      · simp only [hi0, ↓reduceDIte] at hsi
        simp only [hj0, ↓reduceDIte] at hsj
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hsj.1
        have hEq : P.map x.1 = P.map y.1 := hsj.2 x (by simp) y (by simp)
        have hcard1 : (({x, y} : Finset L.toSet).image fun z => P.map z.1).card = 1 := by
          simp [hEq]
        have hcard2 := G.card_eq ⟨i.1 - 1, by omega⟩ _ hsi.2
        omega
      · simp only [hi0, ↓reduceDIte] at hsi
        simp only [hj0, ↓reduceDIte] at hsj
        have hne' : (⟨i.1 - 1, by omega⟩ : Fin ℓ) ≠ ⟨j.1 - 1, by omega⟩ := fun h =>
          hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        exact Set.disjoint_left.mp (G.pairwise_disjoint hne') hsi.2 hsj.2
  have hE'_cov : ∀ s : Finset L.toSet, s.card = 2 → ∃ i, s ∈ E' i := by
    intro s hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
    by_cases hEq : P.map x.1 = P.map y.1
    · refine ⟨0, ?_⟩
      simp only [E', Fin.val_zero, ↓reduceDIte, Set.mem_ofPred_eq]
      refine ⟨Finset.card_pair hxy, fun a ha b hb => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hEq]
    · have himg_card : (({x, y} : Finset L.toSet).image fun z => P.map z.1).card = 2 := by
        simpa [Finset.image_insert, Finset.image_singleton] using Finset.card_pair hEq
      obtain ⟨j, hj⟩ := G.covers _ himg_card
      refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
      simp only [E', show j.1 + 1 ≠ 0 by omega, ↓reduceDIte, Set.mem_ofPred_eq]
      exact ⟨Finset.card_pair hxy, by simpa using hj⟩
  let G' : Partition L.toSet 2 (1 + ℓ) := ⟨E', hE'_card, hE'_disj, hE'_cov⟩
  have hL_ne : L.toSet.Nonempty := by
    have hV_ne : Nonempty V :=
      Cardinal.mk_ne_zero_iff.mp (by rw [hV]; exact ne_of_gt Cardinal.continuum_pos)
    obtain ⟨x, hx, _⟩ := P.map_surjective (Classical.arbitrary V)
    exact ⟨x, hx⟩
  let fallback : L.toSet := ⟨hL_ne.choose, hL_ne.choose_spec⟩
  let idMap : ωSequence Γ → L.toSet := fun x => if hx : x ∈ L then ⟨x, hx⟩ else fallback
  have hidMap : ∀ x (hx : x ∈ L), (idMap x).1 = x := fun x hx => by simp [idMap, hx]
  have hid_eq : IsOmegaAutomaticBinRel fun x y => x ∈ L ∧ y ∈ L ∧ idMap x = idMap y := by
    have hEq : (fun x y => x ∈ L ∧ y ∈ L ∧ idMap x = idMap y) =
        (fun x y => (x ∈ L ∧ y ∈ L) ∧ x = y) := by
      funext x y; apply propext
      constructor
      · rintro ⟨hx, hy, h⟩
        exact ⟨⟨hx, hy⟩, by simpa [idMap, hx, hy] using congrArg Subtype.val h⟩
      · rintro ⟨⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy, rfl⟩
    rw [hEq]
    exact (isOmegaAutomaticBinRel_prod P.dom_regular P.dom_regular).and (eq_isOmegaAutomatic Γ)
  have hid_edge : ∀ i : Fin (1 + ℓ),
      IsOmegaAutomaticRel
        { xs : Fin 2 → ωSequence Γ |
          (∀ j, xs j ∈ L) ∧
            ∃ s ∈ G'.edges i, (↑s : Set L.toSet) = Set.range fun j => idMap (xs j) } := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      have hbin : IsOmegaAutomaticBinRel fun x y =>
          (x ∈ L ∧ y ∈ L ∧ P.map x = P.map y) ∧ ¬ (x = y) :=
        P.eq_automatic.and (eq_isOmegaAutomatic Γ).not
      have hrel := isOmegaAutomaticRel_fin2_of_bin hbin
      convert hrel using 1
      ext xs
      constructor
      · rintro ⟨hmem, s, hs, hrange⟩
        have hx0 := hmem 0
        have hx1 := hmem 1
        simp only [G', E', Fin.val_zero, ↓reduceDIte, Set.mem_ofPred_eq] at hs
        have h0s : idMap (xs 0) ∈ s := by rw [← Finset.mem_coe, hrange]; exact ⟨0, rfl⟩
        have h1s : idMap (xs 1) ∈ s := by rw [← Finset.mem_coe, hrange]; exact ⟨1, rfl⟩
        have hne_01 : xs 0 ≠ xs 1 := by
          intro heq
          have hsub : (↑s : Set L.toSet) = {idMap (xs 0)} := by
            rw [hrange]; ext w; simp only [Set.mem_range, Set.mem_singleton_iff]
            exact ⟨fun ⟨j, hj⟩ => by fin_cases j <;> simp [← hj, heq], fun hw => ⟨0, hw.symm⟩⟩
          have : s = {idMap (xs 0)} := Finset.coe_injective (by simpa using hsub)
          rw [this, Finset.card_singleton] at hs
          omega
        have hmap_eq : P.map (xs 0) = P.map (xs 1) := by
          have := hs.2 _ h0s _ h1s
          rwa [hidMap (xs 0) hx0, hidMap (xs 1) hx1] at this
        exact ⟨⟨hx0, hx1, hmap_eq⟩, hne_01⟩
      · rintro ⟨⟨hx0, hx1, hmap_eq⟩, hne_01⟩
        refine ⟨fun j => by fin_cases j <;> assumption, {idMap (xs 0), idMap (xs 1)}, ?_, ?_⟩
        · simp only [G', E', Fin.val_zero, ↓reduceDIte, Set.mem_ofPred_eq]
          have hne_id : idMap (xs 0) ≠ idMap (xs 1) := fun h =>
            hne_01 (by simpa [hidMap (xs 0) hx0, hidMap (xs 1) hx1] using congrArg Subtype.val h)
          refine ⟨Finset.card_pair hne_id, fun a ha b hb => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp [hidMap (xs 0) hx0, hidMap (xs 1) hx1, hmap_eq]
        · ext w
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_range]
          exact ⟨fun h => h.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩),
            fun ⟨j, hj⟩ => by
              fin_cases j
              · exact Or.inl hj.symm
              · exact Or.inr hj.symm⟩
    · let j₀ : Fin ℓ := ⟨i.1 - 1, by omega⟩
      have hrel := P.edge_automatic j₀
      convert hrel using 1
      ext xs
      constructor
      · rintro ⟨hmem, s, hs, hrange⟩
        simp only [G', E', hi0, ↓reduceDIte, Set.mem_ofPred_eq] at hs
        refine ⟨hmem, s.image fun z => P.map z.1, hs.2, ?_⟩
        ext v
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
        constructor
        · rintro ⟨z, hzs, rfl⟩
          have hz_rng : z ∈ Set.range fun j => idMap (xs j) := hrange ▸ hzs
          obtain ⟨k, rfl⟩ := hz_rng
          exact ⟨k, congrArg P.map (hidMap (xs k) (hmem k)).symm⟩
        · rintro ⟨k, rfl⟩
          refine ⟨idMap (xs k), ?_, congrArg P.map (hidMap (xs k) (hmem k))⟩
          rw [← Finset.mem_coe, hrange]; exact ⟨k, rfl⟩
      · rintro ⟨hmem, t, ht, htrange⟩
        have ht_card : t.card = 2 := G.card_eq j₀ t ht
        have hne_map : P.map (xs 0) ≠ P.map (xs 1) := by
          intro heq
          have hsub : (↑t : Set V) = {P.map (xs 0)} := by
            rw [htrange]; ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
            exact ⟨fun ⟨k, hk⟩ => by fin_cases k <;> simp [← hk, heq], fun hv => ⟨0, hv.symm⟩⟩
          have : t = {P.map (xs 0)} := Finset.coe_injective (by simpa using hsub)
          rw [this, Finset.card_singleton] at ht_card
          omega
        have hne_id : idMap (xs 0) ≠ idMap (xs 1) := fun h => hne_map (by
          have := congrArg Subtype.val h
          rw [hidMap (xs 0) (hmem 0), hidMap (xs 1) (hmem 1)] at this
          exact congrArg P.map this)
        refine ⟨hmem, {idMap (xs 0), idMap (xs 1)}, ?_, ?_⟩
        · simp only [G', E', hi0, ↓reduceDIte, Set.mem_ofPred_eq]
          refine ⟨Finset.card_pair hne_id, ?_⟩
          have himg_eq : ({idMap (xs 0), idMap (xs 1)} : Finset L.toSet).image
              (fun z => P.map z.1) = t := by
            apply Finset.coe_injective
            rw [htrange]
            ext v
            simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
              Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
            constructor
            · rintro ⟨z, rfl | rfl, rfl⟩
              · exact ⟨0, congrArg P.map (hidMap (xs 0) (hmem 0)).symm⟩
              · exact ⟨1, congrArg P.map (hidMap (xs 1) (hmem 1)).symm⟩
            · rintro ⟨k, rfl⟩
              fin_cases k
              · exact ⟨idMap (xs 0), Or.inl rfl, congrArg P.map (hidMap (xs 0) (hmem 0))⟩
              · exact ⟨idMap (xs 1), Or.inr rfl, congrArg P.map (hidMap (xs 1) (hmem 1))⟩
          rwa [himg_eq]
        · ext w
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_range]
          exact ⟨fun h => h.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩),
            fun ⟨k, hk⟩ => by
              fin_cases k
              · exact Or.inl hk.symm
              · exact Or.inr hk.symm⟩
  let P' : OmegaAutomaticPresentation Γ G' :=
    ⟨L, P.dom_regular, idMap, fun x => ⟨x.1, x.2, Subtype.ext (hidMap x.1 x.2)⟩, hid_eq, hid_edge⟩
  let Rapprox : L.toSet → L.toSet → Prop := fun x y => P.map x.1 = P.map y.1
  have hRapprox_equiv : Equivalence Rapprox :=
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have hRapprox_def : ∀ x y : L.toSet,
      Rapprox x y ↔ x = y ∨ ∃ s ∈ G'.edges 0, x ∈ s ∧ y ∈ s := by
    intro x y
    simp only [Rapprox, G', E', Fin.val_zero, ↓reduceDIte, Set.mem_ofPred_eq]
    constructor
    · intro hEq
      by_cases hxy : x = y
      · exact Or.inl hxy
      · right
        refine ⟨{x, y}, ⟨Finset.card_pair hxy, fun a ha b hb => ?_⟩, by simp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hEq]
    · rintro (rfl | ⟨s, ⟨_, hall⟩, hxs, hys⟩)
      · rfl
      · exact hall x hxs y hys
  have hquot_card : #(Quotient (Setoid.mk Rapprox hRapprox_equiv)) = 𝔠 := by
    let q : Quotient (Setoid.mk Rapprox hRapprox_equiv) → V :=
      Quotient.lift (fun x : L.toSet => P.map x.1) fun _ _ h => h
    have hq_bij : Function.Bijective q := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        obtain ⟨x, rfl⟩ := Quotient.exists_rep a
        obtain ⟨y, rfl⟩ := Quotient.exists_rep b
        exact Quotient.sound hab
      · intro v
        obtain ⟨x, hx, rfl⟩ := P.map_surjective v
        exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
    rw [Cardinal.mk_congr (Equiv.ofBijective q hq_bij), hV]
  obtain ⟨u, v, w, i, hlen, hne, hi_pos, hH_sub, hH_hom⟩ :=
    prop_ramsey G' P' rfl hidMap Rapprox hRapprox_def hRapprox_equiv hquot_card
  have hi_ne0 : i.1 ≠ 0 := by omega
  let j₀ : Fin ℓ := ⟨i.1 - 1, by omega⟩
  have hinj_H : Set.InjOn P.map (languageH u.val v w).toSet := by
    intro x hx y hy hEq
    by_contra hxy
    have hpair : ({⟨x, hH_sub hx⟩, ⟨y, hH_sub hy⟩} : Finset L.toSet) ∈ G'.edges i := by
      apply (Partition.isHomogeneousFor_iff.mp hH_hom)
      · exact Finset.card_pair fun h => hxy (congrArg Subtype.val h)
      · intro z hz
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption
    simp only [G', E', hi_ne0, ↓reduceDIte, Set.mem_ofPred_eq] at hpair
    have hcard1 : (({⟨x, hH_sub hx⟩, ⟨y, hH_sub hy⟩} : Finset L.toSet).image
        fun z => P.map z.1).card = 1 := by simp [hEq]
    have hcard2 := G.card_eq j₀ _ hpair.2
    omega
  refine ⟨u, v, w, hlen, hne, hH_sub, ?_, ?_⟩
  · rw [Partition.isHomogeneous_iff]
    refine ⟨j₀, Partition.isHomogeneousFor_iff.mpr fun t ht_card ht_sub => ?_⟩
    obtain ⟨v₁, v₂, hv_ne, rfl⟩ := Finset.card_eq_two.mp ht_card
    obtain ⟨x₁, hx₁, hv₁⟩ := ht_sub (show v₁ ∈ (↑({v₁, v₂} : Finset V) : Set V) by simp)
    obtain ⟨x₂, hx₂, hv₂⟩ := ht_sub (show v₂ ∈ (↑({v₁, v₂} : Finset V) : Set V) by simp)
    subst hv₁; subst hv₂
    have hx_ne : x₁ ≠ x₂ := fun h => hv_ne (congrArg P.map h)
    have hpair : ({⟨x₁, hH_sub hx₁⟩, ⟨x₂, hH_sub hx₂⟩} : Finset L.toSet) ∈ G'.edges i := by
      apply (Partition.isHomogeneousFor_iff.mp hH_hom)
      · exact Finset.card_pair fun h => hx_ne (congrArg Subtype.val h)
      · intro z hz
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption
    simp only [G', E', hi_ne0, ↓reduceDIte, Set.mem_ofPred_eq] at hpair
    simpa [j₀, Finset.image_insert, Finset.image_singleton] using hpair.2
  · have hH_card : #(languageH u.val v w).toSet = 𝔠 := by
      have hN_card : #(languageN.toSet) = 𝔠 :=
        inLambda_card_continuum lemma_almost_disjoint.2.2.1
      have hImg : (languageH u.val v w).toSet = chiMap u.val v w '' languageN.toSet := by
        ext z; exact mem_languageH_iff
      rw [hImg, Cardinal.mk_image_eq (chiMap_injective u.val hlen hne), hN_card]
    rw [Cardinal.mk_image_eq_of_injOn P.map _ hinj_H, hH_card]

/-- Theorem `T-uncountable` (`main.tex:467-470`):
For every `ℓ : ℕ` (in particular every `ℓ ≥ 2`), `(𝔠, ωA) → (𝔠, co-ωerCF ∩ Λ)^2_ℓ`. -/
theorem theorem_uncountable {ℓ : ℕ} :
    OmegaAutoPartitionArrow 𝔠 𝔠
      (fun _ _ _ L => IsCoEventuallyRegCF L ∧ InLambda L) 2 ℓ := by
  rw [omegaAutoPartitionArrow_iff]
  intro V G _ _ _ P hV
  obtain ⟨u, v, w, hlen, hne, hsub, hhom, hcard⟩ := prop_ramsey2 G P hV
  exact ⟨languageH u.val v w, hsub, lemma_H u v w hlen hne, hhom, hcard⟩

/-- Remark (`main.tex:341-355`):
For any `ω`-automatic presentation `(L, h)` and `H ≤ L`, the full preimage `L ∩ h⁻¹(h(H))`
equals the image of `H` under the `ω`-automatic equality relation `R_≈`. -/
theorem preimage_image_eq_relImage {Γ : Type} [Finite Γ] {V : Type*} {k ℓ : ℕ}
    {G : Partition V k ℓ} (P : OmegaAutomaticPresentation Γ G) {H : ωLanguage Γ}
    (hH : H ≤ P.dom) :
    ωLanguage.ofSet { y : ωSequence Γ | y ∈ P.dom ∧ P.map y ∈ P.map '' H.toSet } =
      ωLanguage.ofSet { y : ωSequence Γ |
        ∃ x ∈ H, x ∈ P.dom ∧ y ∈ P.dom ∧ P.map x = P.map y } := by
  apply ωLanguage.mem_ext; intro y
  change (y ∈ P.dom ∧ ∃ x ∈ H.toSet, P.map x = P.map y) ↔
    ∃ x ∈ H, x ∈ P.dom ∧ y ∈ P.dom ∧ P.map x = P.map y
  constructor
  · rintro ⟨hy, x, hx, hmap⟩; exact ⟨x, hx, hH hx, hy, hmap⟩
  · rintro ⟨x, hx, _, hy, hmap⟩; exact ⟨hy, x, hx, hmap⟩

/-- Remark (`main.tex:341-355`), `ω`-regular case:
If `H ≤ P.dom` is `ω`-regular, then the saturated preimage `L ∩ h⁻¹(h(H))` is also `ω`-regular. -/
theorem preimage_image_isRegular {Γ : Type} [Finite Γ] {V : Type*} {k ℓ : ℕ}
    {G : Partition V k ℓ} (P : OmegaAutomaticPresentation Γ G) {H : ωLanguage Γ}
    (hH : H ≤ P.dom) (hH_reg : H.IsRegular) :
    (ωLanguage.ofSet { y : ωSequence Γ | y ∈ P.dom ∧ P.map y ∈ P.map '' H.toSet }).IsRegular := by
  rw [preimage_image_eq_relImage P hH]
  exact P.eq_automatic.image_regular hH_reg

end Papers.arxiv_0912_2625
