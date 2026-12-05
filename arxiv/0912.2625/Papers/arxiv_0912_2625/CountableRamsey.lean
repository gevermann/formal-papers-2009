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
public import Papers.arxiv_0912_2625.UncountableRamsey
public import Papers.arxiv_0912_2625.NegativeSierpinski
public import Papers.arxiv_0912_2625.CountableInj
public import Papers.arxiv_0912_2625.CountableRamseyPos
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Countably Infinite Homogeneous Sets (Theorem `T-countable`, Parts (b) and (c))

This module completes the formalization of Section 2 (`main.tex:404-457`) of Dietrich Kuske,
*"Is Ramsey's theorem ω-automatic?"* (`arXiv:0912.2625`):

## Main results

- `theorem_countable_b`: for all `k, ℓ ≥ 2`, `(𝔠, ωiA) → (ℵ₀, ωREG)^k_ℓ`.
- `theorem_countable_c`: for all `k, ℓ ≥ 2`, `(𝔠, ωA) ↛ (ℵ₀, LANG*)^k_ℓ`,
  `(𝔠, ωA) ↛ (ℵ₀, ωCF)^k_ℓ`, and `(𝔠, ωA) ↛ (ℵ₀, ωREG)^k_ℓ`.
- `theorem_countable`: combined statement of Theorem `T-countable` (`main.tex:404-414`).
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Set Filter
open scoped Cardinal

/-! ### Part (b): `(𝔠, ωiA) → (ℵ₀, ωREG)^k_ℓ` -/

/-- Theorem `T-countable`, part (b) (`main.tex:408`):
For all `k ≥ 2` and `ℓ : ℕ`, `(𝔠, ωiA) → (ℵ₀, ωREG)^k_ℓ`. -/
theorem theorem_countable_b {k ℓ : ℕ} (hk : 2 ≤ k) :
    InjOmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => H.IsRegular) k ℓ := by
  classical
  rw [injOmegaAutoPartitionArrow_iff]
  intro V G Γ _ _ P hP_inj hV_card
  have hP_inj' : Set.InjOn P.map P.dom.toSet :=
    OmegaAutomaticPresentation.isInjective_iff.mp hP_inj
  have hdom_unc : ¬ P.dom.toSet.Countable := by
    intro hc
    have hV_c : (Set.univ : Set V).Countable := by
      have hEq : P.map '' P.dom.toSet = Set.univ := by
        ext v; simp only [Set.mem_image, Set.mem_univ, iff_true]; exact P.map_surjective v
      rw [← hEq]; exact hc.image P.map
    have hle : #V ≤ ℵ₀ := by
      rw [← Cardinal.mk_univ]; exact Cardinal.le_aleph0_iff_set_countable.mpr hV_c
    exact not_lt_of_ge (hV_card ▸ hle) Cardinal.aleph0_lt_continuum
  obtain ⟨n, U, W, hdom_eq⟩ := inLangStar_iff.mp (isRegular_inLangStar P.dom_regular)
  have hex_i : ∃ i : Fin n, ¬ (U i * omegaPow' (W i)).toSet.Countable := by
    by_contra hall; push Not at hall
    apply hdom_unc
    rw [hdom_eq]
    have hEq : (⨆ i : Fin n, U i * omegaPow' (W i)).toSet =
        ⋃ i : Fin n, (U i * omegaPow' (W i)).toSet := by
      ext z
      change z ∈ (⨆ i : Fin n, U i * omegaPow' (W i)) ↔
        z ∈ ⋃ i : Fin n, (U i * omegaPow' (W i)).toSet
      rw [ωLanguage.mem_iSup, Set.mem_iUnion]; rfl
    rw [hEq]; exact Set.countable_iUnion hall
  obtain ⟨i, hi_unc⟩ := hex_i
  have hUi_ne : (U i : Set (List Γ)).Nonempty := by
    by_contra hempty
    apply hi_unc
    have h0 : (U i * omegaPow' (W i)).toSet = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      intro hz; obtain ⟨u, hu, _, _, _⟩ := ωLanguage.mem_hmul.mp hz
      exact hempty ⟨u, hu⟩
    rw [h0]; exact Set.countable_empty
  obtain ⟨u, hu⟩ := hUi_ne
  have hWi_two : ∃ y₁ ∈ omegaPow' (W i), ∃ y₂ ∈ omegaPow' (W i), y₁ ≠ y₂ := by
    by_contra hsub1
    apply hi_unc
    have hsub_s : (omegaPow' (W i)).toSet.Subsingleton := fun y₁ hy₁ y₂ hy₂ => by
      by_contra hne; exact hsub1 ⟨y₁, hy₁, y₂, hy₂, hne⟩
    have himg : (U i * omegaPow' (W i)).toSet ⊆
        (fun p : List Γ × ωSequence Γ => p.1 ++ω p.2) ''
          ({ w : List Γ | w ∈ U i } ×ˢ (omegaPow' (W i)).toSet) := by
      intro z hz
      obtain ⟨p, hp, y, hy, rfl⟩ := ωLanguage.mem_hmul.mp hz
      exact ⟨(p, y), ⟨hp, hy⟩, rfl⟩
    exact ((Set.to_countable _).prod hsub_s.countable).image _ |>.mono himg
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := hWi_two
  obtain ⟨v₁, v₂, hv_len, hv_ne, hv_mem⟩ := omegaPow'_two_distinct_exists_pair hy₁ hy₂ hy_ne
  let Lsub : ωLanguage Γ :=
    (({u} : Language Γ) * KStar.kstar ({v₁.val} : Language Γ) * ({v₂.val} : Language Γ)) *
      omegaPow' ({v₁.val} : Language Γ)
  have hLsub_reg : Lsub.IsRegular :=
    ωLanguage.IsRegular.hmul
      (((isRegular_list_singleton u).mul
        (Language.IsRegular.kstar (isRegular_list_singleton v₁.val))).mul
        (isRegular_list_singleton v₂.val))
      (isRegular_omegaPow' (isRegular_list_singleton v₁.val))
  let seqW : ℕ → ωSequence Γ := fun r =>
    u ++ω NonemptyWord.flatten (ωSequence.mk fun m => if m = r then v₂ else v₁)
  have hseqW_eq : ∀ r : ℕ,
      seqW r = u ++ (List.replicate r v₁.val).flatten ++ v₂.val ++ω
        NonemptyWord.flatten (ωSequence.const v₁) := fun r => by
    let sw : ωSequence (NonemptyWord Γ) := ωSequence.mk fun m => if m = r then v₂ else v₁
    have hcum : ∀ m, NonemptyWord.cumLen sw m = m * v₁.val.length := by
      intro m; induction m with
      | zero => simp [NonemptyWord.cumLen_zero]
      | succ m ih =>
        rw [NonemptyWord.cumLen_succ, ih, Nat.succ_mul]; congr 1
        dsimp [sw]; split_ifs
        · exact hv_len.symm
        · rfl
    apply ωSequence.ext; intro pos
    by_cases hpu : pos < u.length
    · dsimp only [seqW]
      rw [ωSequence.get_append_left pos u _ hpu, List.append_assoc, list_append_ωappend,
        ωSequence.get_append_left pos u _ hpu]
    · set off := pos - u.length
      set blk := off / v₁.val.length
      set rem := off % v₁.val.length
      have hrem : rem < v₁.val.length := Nat.mod_lt _ v₁.val_length_pos
      have hdm : blk * v₁.val.length + rem = off := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod off v₁.val.length
      have hpos_eq : pos = u.length + (NonemptyWord.cumLen sw blk + rem) := by
        rw [hcum blk]; omega
      dsimp only [seqW]
      have hsw_len : ∀ m, (sw m).val.length = v₁.val.length := fun m => by
        change (if m = r then v₂ else v₁).val.length = v₁.val.length
        by_cases hm : m = r <;> simp [hm, hv_len]
      rw [hpos_eq, ωSequence.get_append_right _ u,
        NonemptyWord.flatten_get_add sw blk rem (by rw [hsw_len]; exact hrem)]
      rw [List.append_assoc, list_append_ωappend, ωSequence.get_append_right _ u]
      have hcum_eq : NonemptyWord.cumLen sw blk = blk * v₁.val.length := hcum blk
      rw [hcum_eq]
      rcases lt_trichotomy blk r with hlt | rfl | hgt
      · have hne : blk ≠ r := ne_of_lt hlt
        change (if blk = r then v₂ else v₁).val[rem]'_ = _
        simp only [hne, ↓reduceIte]
        have hlt_rep : blk * v₁.val.length + rem < (List.replicate r v₁.val).flatten.length := by
          rw [replicate_flatten_length]
          have := Nat.mul_le_mul_right v₁.val.length hlt; rw [Nat.succ_mul] at this; omega
        rw [list_append_ωappend, ωSequence.get_append_left _ _ _ hlt_rep]
        exact (replicate_flatten_get r v₁.val blk rem hlt hrem).symm
      · change (if blk = blk then v₂ else v₁).val[rem]'_ = _
        simp only [↓reduceIte]
        have hlen_r : (List.replicate blk v₁.val).flatten.length = blk * v₁.val.length :=
          replicate_flatten_length blk v₁.val
        rw [list_append_ωappend, ← hlen_r, ωSequence.get_append_right rem _,
          ωSequence.get_append_left rem v₂.val _ (by rw [← hv_len]; exact hrem)]
      · have hne : blk ≠ r := ne_of_gt hgt
        change (if blk = r then v₂ else v₁).val[rem]'_ = _
        simp only [hne, ↓reduceIte]
        have hlen_both : ((List.replicate r v₁.val).flatten ++ v₂.val).length =
            (r + 1) * v₁.val.length := by
          rw [List.length_append, replicate_flatten_length, ← hv_len, Nat.succ_mul]
        have hidx : blk * v₁.val.length + rem =
            ((List.replicate r v₁.val).flatten ++ v₂.val).length +
              ((blk - (r + 1)) * v₁.val.length + rem) := by
          rw [hlen_both]
          have : (r + 1) + (blk - (r + 1)) = blk := by omega
          conv_lhs => rw [← this, Nat.add_mul]
          omega
        rw [hidx, ωSequence.get_append_right _ _, flatten_const_get_add_mul v₁ (blk - (r + 1)) rem,
          flatten_const_get]
        simp [Nat.mod_eq_of_lt hrem]
  have hLsub_eq : Lsub.toSet = Set.range seqW := by
    ext z
    change z ∈ Lsub ↔ z ∈ Set.range seqW
    simp only [Lsub, ωLanguage.mem_hmul, Language.mem_mul,
      mem_kstar_singleton, mem_omegaPow'_singleton, Set.mem_range]
    constructor
    · rintro ⟨w, ⟨w₁, ⟨_, rfl, x, ⟨r, rfl⟩, rfl⟩, _, rfl, rfl⟩, y₀, rfl, rfl⟩
      exact ⟨r, hseqW_eq r⟩
    · rintro ⟨r, rfl⟩
      exact ⟨u ++ (List.replicate r v₁.val).flatten ++ v₂.val,
        ⟨u ++ (List.replicate r v₁.val).flatten,
          ⟨u, rfl, (List.replicate r v₁.val).flatten, ⟨r, rfl⟩, rfl⟩, v₂.val, rfl, rfl⟩,
        NonemptyWord.flatten (ωSequence.const v₁), rfl, (hseqW_eq r).symm⟩
  have hmem_Lsub_iff : ∀ z, z ∈ Lsub ↔ z ∈ Set.range seqW := fun z =>
    iff_of_eq (congrArg (fun S : Set (ωSequence Γ) => z ∈ S) hLsub_eq)
  have hLsub_sub : Lsub ≤ P.dom := fun z hz => by
    obtain ⟨r, rfl⟩ := (hmem_Lsub_iff z).mp hz
    rw [hdom_eq]
    refine ωLanguage.mem_iSup.mpr ⟨i, ωLanguage.mem_hmul.mpr ⟨u, hu, _,
      hv_mem _ fun m => ?_, rfl⟩⟩
    change (if m = r then v₂ else v₁) = v₁ ∨ (if m = r then v₂ else v₁) = v₂
    by_cases hm : m = r <;> simp [hm]
  have hseqW_inj : Function.Injective seqW := fun r₁ r₂ hEq => by
    by_contra hne
    have hdiff : ∃ d : ℕ, ∃ hd : d < v₁.val.length,
        v₁.val[d]'hd ≠ v₂.val[d]'(hv_len ▸ hd) := by
      by_contra hall; push Not at hall
      exact hv_ne (NonemptyWord.ext (List.ext_getElem hv_len fun d hd _ => hall d hd))
    obtain ⟨d, hd, hne_d⟩ := hdiff
    have hval := congrArg (fun f : ωSequence Γ => f (u.length + r₁ * v₁.val.length + d)) hEq
    have hget_at : ∀ r m, seqW r (u.length + m * v₁.val.length + d) =
        (if m = r then v₂ else v₁).val[d]'(by
          by_cases hm : m = r <;> simp [hm, ← hv_len, hd]) := by
      intro r m
      let sw : ωSequence (NonemptyWord Γ) := ωSequence.mk fun t => if t = r then v₂ else v₁
      have hsw_len : ∀ t, (sw t).val.length = v₁.val.length := fun t => by
        change (if t = r then v₂ else v₁).val.length = v₁.val.length
        by_cases ht : t = r <;> simp [ht, hv_len]
      have hcum : ∀ t, NonemptyWord.cumLen sw t = t * v₁.val.length := by
        intro t; induction t with
        | zero => simp [NonemptyWord.cumLen_zero]
        | succ t ih => rw [NonemptyWord.cumLen_succ, ih, hsw_len t, Nat.succ_mul]
      dsimp only [seqW]
      rw [show u.length + m * v₁.val.length + d = u.length + (NonemptyWord.cumLen sw m + d) by
          rw [hcum m]; omega,
        ωSequence.get_append_right _ u,
        NonemptyWord.flatten_get_add sw m d (by rw [hsw_len]; exact hd)]
      rfl
    rw [hget_at r₁ r₁, hget_at r₂ r₁] at hval
    simp only [↓reduceIte, hne] at hval
    exact hne_d hval.symm
  let V' : Type := (P.map '' Lsub.toSet : Set V)
  have hV'_card : #V' = ℵ₀ := by
    have hEq : P.map '' Lsub.toSet = Set.range (fun r => P.map (seqW r)) := by
      rw [hLsub_eq]; ext v; simp
    have hinj : Function.Injective (fun r => P.map (seqW r)) := fun r₁ r₂ h =>
      hseqW_inj (hP_inj' (hLsub_sub ((hmem_Lsub_iff _).mpr (Set.mem_range_self r₁)))
        (hLsub_sub ((hmem_Lsub_iff _).mpr (Set.mem_range_self r₂))) h)
    change #(P.map '' Lsub.toSet) = ℵ₀
    rw [hEq, Cardinal.mk_range_eq _ hinj, Cardinal.mk_denumerable]
  let G' : Partition V' k ℓ :=
    { edges := fun i => { s : Finset V' | s.image Subtype.val ∈ G.edges i }
      card_eq := fun i s hs => by
        have h := G.card_eq i _ hs
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h
      pairwise_disjoint := fun i j hne => Set.disjoint_left.mpr fun s hs₁ hs₂ =>
        Set.disjoint_left.mp (G.pairwise_disjoint hne) hs₁ hs₂
      covers := fun s hs => by
        have hs' : (s.image Subtype.val).card = k := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, hs]
        exact G.covers _ hs' }
  have hV'_ne : Nonempty V' :=
    ⟨⟨P.map (seqW 0), Set.mem_image_of_mem P.map (hLsub_eq ▸ Set.mem_range_self 0)⟩⟩
  let fallback : V' := Classical.choice hV'_ne
  let map' : ωSequence Γ → V' := fun z =>
    if hz : z ∈ Lsub then ⟨P.map z, Set.mem_image_of_mem P.map hz⟩ else fallback
  have hmap'_val : ∀ z (hz : z ∈ Lsub), (map' z).1 = P.map z := fun z hz => by
    simp [map', hz]
  have hP'_eq : IsOmegaAutomaticBinRel fun x y => x ∈ Lsub ∧ y ∈ Lsub ∧ map' x = map' y := by
    have hEq : (fun x y => x ∈ Lsub ∧ y ∈ Lsub ∧ map' x = map' y) =
        (fun x y => (x ∈ Lsub ∧ y ∈ Lsub) ∧ (x ∈ P.dom ∧ y ∈ P.dom ∧ P.map x = P.map y)) := by
      funext x y; apply propext
      constructor
      · rintro ⟨hx, hy, h⟩
        have h' := congrArg Subtype.val h
        rw [hmap'_val x hx, hmap'_val y hy] at h'
        exact ⟨⟨hx, hy⟩, hLsub_sub hx, hLsub_sub hy, h'⟩
      · rintro ⟨⟨hx, hy⟩, _, _, h⟩
        exact ⟨hx, hy, Subtype.ext (by rw [hmap'_val x hx, hmap'_val y hy, h])⟩
    rw [hEq]
    exact (isOmegaAutomaticBinRel_prod hLsub_reg hLsub_reg).and P.eq_automatic
  have hP'_edge : ∀ i : Fin ℓ,
      IsOmegaAutomaticRel
        { xs : Fin k → ωSequence Γ | (∀ j, xs j ∈ Lsub) ∧
          ∃ s ∈ G'.edges i, (↑s : Set V') = Set.range (fun j => map' (xs j)) } := by
    intro i
    rw [isOmegaAutomaticRel_iff]
    have hunconv : ∀ (z : ωSequence (Fin k → Γ)) (j : Fin k) (t : ℕ),
        unconvolve z j t = z t j := fun z j t => by
      rw [← convolve_apply (unconvolve z) t j, convolve_unconvolve]
    have hdom_all : (ωLanguage.ofSet { z : ωSequence (Fin k → Γ) |
        ∀ j : Fin k, unconvolve z j ∈ Lsub }).IsRegular := by
      have hEq : ωLanguage.ofSet { z : ωSequence (Fin k → Γ) |
          ∀ j : Fin k, unconvolve z j ∈ Lsub } =
          (⨆ j ∈ (Set.univ : Set (Fin k)),
            (ωLanguage.ofSet (ωSequence.map (fun a : Fin k → Γ => a j) ⁻¹' Lsub.toSet))ᶜ)ᶜ := by
        apply ωLanguage.mem_ext; intro z
        simp only [ωLanguage.mem_compl, ωLanguage.mem_iSup, not_exists, not_not, Set.mem_univ,
          forall_true_left]
        have hmap_eq : ∀ j : Fin k, z.map (fun a : Fin k → Γ => a j) = unconvolve z j :=
          fun j => by apply ωSequence.ext; intro t; rw [ωSequence.get_map, hunconv]
        change (∀ j : Fin k, unconvolve z j ∈ Lsub) ↔
          ∀ j : Fin k, z.map (fun a : Fin k → Γ => a j) ∈ Lsub
        constructor <;> intro h j
        · rw [hmap_eq j]; exact h j
        · rw [← hmap_eq j]; exact h j
      rw [hEq]
      exact isRegular_compl (ωLanguage.IsRegular.iSup fun j _ =>
        isRegular_compl (isRegular_preimage (fun a : Fin k → Γ => a j) hLsub_reg))
    have hEq_edge : ωLanguage.ofSet (convolve '' { xs : Fin k → ωSequence Γ |
        (∀ j, xs j ∈ Lsub) ∧
          ∃ s ∈ G'.edges i, (↑s : Set V') = Set.range (fun j => map' (xs j)) }) =
        ωLanguage.ofSet { z : ωSequence (Fin k → Γ) | ∀ j : Fin k, unconvolve z j ∈ Lsub } ⊓
          ωLanguage.ofSet (convolve '' { xs : Fin k → ωSequence Γ |
            (∀ j, xs j ∈ P.dom) ∧
              ∃ s ∈ G.edges i, (↑s : Set V) = Set.range (fun j => P.map (xs j)) }) := by
      apply ωLanguage.mem_ext; intro z
      rw [ωLanguage.mem_inf]
      constructor
      · rintro ⟨xs, ⟨hxs_L, s, hsG', hs_rng⟩, rfl⟩
        refine ⟨fun j => by rw [unconvolve_convolve]; exact hxs_L j,
          xs, ⟨fun j => hLsub_sub (hxs_L j), s.image Subtype.val, hsG', ?_⟩, rfl⟩
        ext v
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' : w ∈ Set.range (fun j => map' (xs j)) := hs_rng ▸ hw
          obtain ⟨j, rfl⟩ := hw'
          exact ⟨j, (hmap'_val (xs j) (hxs_L j)).symm⟩
        · rintro ⟨j, rfl⟩
          refine ⟨map' (xs j), ?_, hmap'_val (xs j) (hxs_L j)⟩
          exact Finset.mem_coe.mp (hs_rng.symm ▸ Set.mem_range_self j)
      · rintro ⟨hz_L, xs, ⟨_, s, hsG, hs_rng⟩, hconv_eq⟩
        have hxs_L : ∀ j, xs j ∈ Lsub := fun j => by
          have := hz_L j; rw [← hconv_eq, unconvolve_convolve] at this; exact this
        let s' : Finset V' := Finset.univ.image fun j => map' (xs j)
        have hs'_img : s'.image Subtype.val = s := by
          apply Finset.coe_injective
          rw [Finset.coe_image, hs_rng]
          ext v; simp only [s', Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Set.mem_image, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, (hmap'_val (xs j) (hxs_L j)).symm⟩
          · rintro ⟨j, rfl⟩; exact ⟨map' (xs j), ⟨j, rfl⟩, hmap'_val (xs j) (hxs_L j)⟩
        refine ⟨xs, ⟨hxs_L, s', ?_, by ext w; simp [s']⟩, hconv_eq⟩
        change s'.image Subtype.val ∈ G.edges i
        rwa [hs'_img]
    rw [hEq_edge]
    exact hdom_all.inf ((isOmegaAutomaticRel_iff).mp (P.edge_automatic i))
  let P' : OmegaAutomaticPresentation Γ G' :=
    ⟨Lsub, hLsub_reg, map', fun v => by
      obtain ⟨z, hz, hzEq⟩ := v.2
      exact ⟨z, hz, Subtype.ext (by rw [hmap'_val z hz, hzEq])⟩, hP'_eq, hP'_edge⟩
  have ha := (omegaAutoPartitionArrow_iff).mp (theorem_countable_a (ℓ := ℓ) hk)
  obtain ⟨H, hH_sub, hH_reg, hH_hom, hH_card⟩ := ha V' G' Γ P' hV'_card
  refine ⟨H, le_trans hH_sub hLsub_sub, hH_reg, ?_, ?_⟩
  · obtain ⟨col, hcol⟩ := Partition.isHomogeneous_iff.mp hH_hom
    rw [Partition.isHomogeneousFor_iff] at hcol
    refine Partition.isHomogeneous_iff.mpr ⟨col, ?_⟩
    rw [Partition.isHomogeneousFor_iff]
    intro s hs_card hs_sub
    have hmem_V' : ∀ v : s, v.1 ∈ P.map '' Lsub.toSet := fun v => by
      obtain ⟨z, hzH, hzEq⟩ := hs_sub v.2
      exact ⟨z, hH_sub hzH, hzEq⟩
    let s' : Finset V' := s.attach.image fun v => ⟨v.1, hmem_V' v⟩
    have hs'_card : s'.card = k := by
      have hinj : Function.Injective (fun v : s => (⟨v.1, hmem_V' v⟩ : V')) := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : V' → V) h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hs_card]
    have hs'_sub : (↑s' : Set V') ⊆ P'.map '' H.toSet := by
      intro w hw
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨z, hzH, hzEq⟩ := hs_sub v.2
      exact ⟨z, hzH, Subtype.ext (by rw [hmap'_val z (hH_sub hzH), hzEq])⟩
    have hmem' := hcol s' hs'_card hs'_sub
    have hs'_img : s'.image Subtype.val = s := by
      ext v; simp only [s', Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact a.2
      · intro hv; exact ⟨⟨v, hmem_V' ⟨v, hv⟩⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
    change s'.image Subtype.val ∈ G.edges col at hmem'
    rwa [hs'_img] at hmem'
  · have hEq : P.map '' H.toSet = Subtype.val '' (P'.map '' H.toSet) := by
      ext v; simp only [Set.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨map' z, ⟨z, hz, rfl⟩, hmap'_val z (hH_sub hz)⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, (hmap'_val z (hH_sub hz)).symm⟩
    rw [hEq, Cardinal.mk_image_eq Subtype.val_injective]
    exact hH_card

/-! ### Part (c): `(𝔠, ωA) ↛ (ℵ₀, LANG*)^k_ℓ` -/

/-- Theorem `T-countable`, part (c) (`main.tex:409-412`):
For all `k : ℕ` and `ℓ ≥ 2`, `(𝔠, ωA) ↛ (ℵ₀, LANG*)^k_ℓ`, and therefore in particular
`(𝔠, ωA) ↛ (ℵ₀, ωCF)^k_ℓ` and `(𝔠, ωA) ↛ (ℵ₀, ωREG)^k_ℓ`. -/
theorem theorem_countable_c {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ¬ OmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => InLangStar H) k ℓ ∧
    ¬ OmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => IsOmegaCF H) k ℓ ∧
    ¬ OmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => H.IsRegular) k ℓ := by
  classical
  have hmain : ¬ OmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => InLangStar H) k ℓ := by
    intro harrow
    rw [omegaAutoPartitionArrow_iff] at harrow
    let sEq : Setoid (ωSequence (Fin 2)) := ⟨ultimatelyEqual, ultimatelyEqual_equivalence (Fin 2)⟩
    let V : Type := Quotient sEq
    let h : ωSequence (Fin 2) → V := Quotient.mk sEq
    have hh_eq : ∀ x y : ωSequence (Fin 2), h x = h y ↔ ultimatelyEqual x y := fun x y =>
      @Quotient.eq _ sEq x y
    have hV_card : #V = 𝔠 := by
      apply le_antisymm
      · calc #V ≤ #(ωSequence (Fin 2)) := Cardinal.mk_le_of_surjective Quotient.exists_rep
          _ = 𝔠 := mk_omegaSequence_fin2
      · rw [← inLambda_card_continuum lemma_almost_disjoint.2.2.1]
        have hinj : Function.Injective (fun x : languageN.toSet => h x.1) := fun x y hEq => by
          by_contra hne
          have hue := (hh_eq x.1 y.1).mp hEq
          obtain ⟨N, hN⟩ := ultimatelyEqual_iff.mp hue
          obtain ⟨hs1, _⟩ :=
            languageN_support_sdiff_infinite x.2 y.2 (fun h' => hne (Subtype.ext h'))
          obtain ⟨m, hm, hm_gt⟩ := hs1.exists_gt N
          have hEqm := hN m (le_of_lt hm_gt)
          have hxm : x.1 m = 1 := mem_support.mp hm.1
          have hym : y.1 m ≠ 1 := fun h1 => hm.2 (mem_support.mpr h1)
          exact hym (hEqm.symm.trans hxm)
        exact Cardinal.mk_le_of_injective hinj
    let G : Partition V k ℓ := Partition.ofColoring fun _ => ⟨0, by omega⟩
    have hedge_auto : ∀ i : Fin ℓ,
        IsOmegaAutomaticRel
          { xs : Fin k → ωSequence (Fin 2) | (∀ j, xs j ∈ (⊤ : ωLanguage (Fin 2))) ∧
            ∃ s ∈ G.edges i, (↑s : Set V) = Set.range (fun j => h (xs j)) } := by
      intro i
      rw [isOmegaAutomaticRel_iff]
      by_cases hi0 : i.1 = 0
      · have hunconv : ∀ (z : ωSequence (Fin k → Fin 2)) (j : Fin k) (t : ℕ),
            unconvolve z j t = z t j := fun z j t => by
          rw [← convolve_apply (unconvolve z) t j, convolve_unconvolve]
        have hEq : ωLanguage.ofSet (convolve '' { xs : Fin k → ωSequence (Fin 2) |
            (∀ j, xs j ∈ (⊤ : ωLanguage (Fin 2))) ∧
              ∃ s ∈ G.edges i, (↑s : Set V) = Set.range (fun j => h (xs j)) }) =
            (⨆ p ∈ ({ p : Fin k × Fin k | p.1 < p.2 } : Set (Fin k × Fin k)),
              ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
                ultimatelyEqual (unconvolve z p.1) (unconvolve z p.2) })ᶜ := by
          apply ωLanguage.mem_ext; intro z
          rw [ωLanguage.mem_compl, ωLanguage.mem_iSup]
          push Not
          constructor
          · rintro ⟨xs, ⟨_, s, hs, hs_rng⟩, rfl⟩ p hp
            rw [ωLanguage.mem_iSup] at hp
            obtain ⟨hp', hue⟩ := hp
            have hs_card : s.card = k := ((Partition.mem_ofColoring_edges _ i s).mp hs).1
            have hcard_rng : (Finset.univ.image fun j => h (xs j)).card = k := by
              have hcoe : (↑(Finset.univ.image fun j => h (xs j)) : Set V) = (↑s : Set V) := by
                rw [hs_rng]; simp
              rw [Finset.coe_injective hcoe, hs_card]
            have hinjOn := Finset.card_image_iff.mp (by rw [hcard_rng, Finset.card_fin])
            change ultimatelyEqual (unconvolve (convolve xs) p.1)
              (unconvolve (convolve xs) p.2) at hue
            rw [unconvolve_convolve] at hue
            have hEq_p := hinjOn (Finset.mem_univ p.1) (Finset.mem_univ p.2) ((hh_eq _ _).mpr hue)
            exact ne_of_lt hp' hEq_p
          · intro hall
            let xs := unconvolve z
            have hxs_inj : Function.Injective (fun j => h (xs j)) := fun a b hEq => by
              by_contra hne
              have hue := (hh_eq _ _).mp hEq
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have h1 := hall (a, b); rw [ωLanguage.mem_iSup] at h1; push Not at h1
                exact h1 hlt hue
              · have h1 := hall (b, a); rw [ωLanguage.mem_iSup] at h1; push Not at h1
                exact h1 hlt ((ultimatelyEqual_equivalence _).symm hue)
            let s : Finset V := Finset.univ.image fun j => h (xs j)
            refine ⟨xs, ⟨fun _ => trivial, s, (Partition.mem_ofColoring_edges _ i s).mpr
              ⟨by rw [Finset.card_image_of_injective _ hxs_inj, Finset.card_fin],
                Fin.ext hi0.symm⟩, by ext v; simp [s]⟩, convolve_unconvolve z⟩
        rw [hEq]
        refine isRegular_compl (ωLanguage.IsRegular.iSup fun p _ => ?_)
        let proj : (Fin k → Fin 2) → Fin 2 × Fin 2 := fun a => (a p.1, a p.2)
        have hreg := isRegular_preimage proj
          ((isOmegaAutomaticBinRel_iff).mp (ultimatelyEqual_isOmegaAutomatic (Fin 2)))
        convert hreg using 1
        apply ωLanguage.mem_ext; intro z
        have hf : (z.map proj).map Prod.fst = unconvolve z p.1 := by
          apply ωSequence.ext; intro t; rw [ωSequence.get_map, ωSequence.get_map, hunconv]
        have hs : (z.map proj).map Prod.snd = unconvolve z p.2 := by
          apply ωSequence.ext; intro t; rw [ωSequence.get_map, ωSequence.get_map, hunconv]
        change ultimatelyEqual _ _ ↔
          ultimatelyEqual ((z.map proj).map Prod.fst) ((z.map proj).map Prod.snd)
        rw [hf, hs]
      · have hempty : convolve '' { xs : Fin k → ωSequence (Fin 2) |
            (∀ j, xs j ∈ (⊤ : ωLanguage (Fin 2))) ∧
              ∃ s ∈ G.edges i, (↑s : Set V) = Set.range (fun j => h (xs j)) } = ∅ := by
          ext z; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro xs ⟨_, s, hs, _⟩ _
          have hc := ((Partition.mem_ofColoring_edges _ i s).mp hs).2
          exact hi0 (congrArg Fin.val hc.symm)
        rw [hempty]; exact ωLanguage.IsRegular.bot
    let P : OmegaAutomaticPresentation (Fin 2) G :=
      { dom := ⊤
        dom_regular := ωLanguage.IsRegular.top
        map := h
        map_surjective := fun v => by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep v
          exact ⟨x, trivial, rfl⟩
        eq_automatic := by
          have hEq : (fun x y : ωSequence (Fin 2) =>
              x ∈ (⊤ : ωLanguage (Fin 2)) ∧ y ∈ (⊤ : ωLanguage (Fin 2)) ∧ h x = h y) =
              ultimatelyEqual := by
            funext x y; apply propext
            simp only [ωLanguage.mem_top, true_and]; exact hh_eq x y
          rw [hEq]; exact ultimatelyEqual_isOmegaAutomatic (Fin 2)
        edge_automatic := hedge_auto }
    obtain ⟨H, _, hH_star, _, hH_card⟩ := harrow V G (Fin 2) P hV_card
    obtain ⟨n, U, W, rfl⟩ := inLangStar_iff.mp hH_star
    have hex_i : ∃ i : Fin n, (U i : Set (List (Fin 2))).Nonempty ∧
        ∃ y₁ ∈ omegaPow' (W i), ∃ y₂ ∈ omegaPow' (W i), y₁ ≠ y₂ := by
      by_contra hall; push Not at hall
      have hfin_i : ∀ i : Fin n, (h '' (U i * omegaPow' (W i)).toSet).Finite := fun i => by
        by_cases hUi : (U i : Set (List (Fin 2))).Nonempty
        · by_cases hWi : (omegaPow' (W i)).toSet.Nonempty
          · obtain ⟨y₀, hy₀⟩ := hWi
            have hsub : ∀ y ∈ omegaPow' (W i), y = y₀ := fun y hy =>
              hall i hUi y hy y₀ hy₀
            obtain ⟨f, hf_mono, hf0, hf_mem⟩ := mem_omegaPow'.mp hy₀
            let w₀ : NonemptyWord (Fin 2) := ⟨y₀.extract (f 0) (f 1), by
              rw [← List.length_pos_iff, ωSequence.length_extract]
              have : f 0 < f 1 := hf_mono Nat.zero_lt_one; omega⟩
            have hw₀_mem : w₀.val ∈ W i := hf_mem 0
            have hw₀_pow : NonemptyWord.flatten (ωSequence.const w₀) ∈ omegaPow' (W i) := by
              rw [mem_omegaPow']
              refine ⟨fun m => m * w₀.val.length,
                fun a b hab => Nat.mul_lt_mul_of_pos_right hab w₀.val_length_pos,
                by simp, fun m => ?_⟩
              have hEq : (NonemptyWord.flatten (ωSequence.const w₀)).extract
                  (m * w₀.val.length) ((m + 1) * w₀.val.length) = w₀.val := by
                apply List.ext_getElem
                · rw [ωSequence.length_extract, Nat.succ_mul]; omega
                · intro r hr1 hr2
                  rw [ωSequence.length_extract] at hr1
                  rw [ωSequence.get_extract hr1, flatten_const_get_add_mul, flatten_const_get]
                  simp [Nat.mod_eq_of_lt hr2]
              rw [hEq]; exact hw₀_mem
            have hy₀_eq : y₀ = NonemptyWord.flatten (ωSequence.const w₀) :=
              (hsub _ hw₀_pow).symm
            let d := w₀.val.length
            have hd_pos : 0 < d := w₀.val_length_pos
            let shifts : Fin d → V := fun r =>
              h ((NonemptyWord.flatten (ωSequence.const w₀)).drop r.1)
            refine (Set.finite_range shifts).subset ?_
            rintro _ ⟨z, hz, rfl⟩
            obtain ⟨u, _, y, hy, rfl⟩ := ωLanguage.mem_hmul.mp hz
            rw [hsub y hy, hy₀_eq]
            let r : Fin d := ⟨(d - u.length % d) % d, Nat.mod_lt _ hd_pos⟩
            refine ⟨r, (hh_eq _ _).mpr ?_⟩
            rw [ultimatelyEqual_iff]
            refine ⟨u.length, fun t ht => ?_⟩
            rw [ωSequence.get_drop, show t = u.length + (t - u.length) by omega,
              ωSequence.get_append_right (t - u.length) u, flatten_const_get, flatten_const_get]
            congr 1
            have hrem_lt : u.length % d < d := Nat.mod_lt _ hd_pos
            have hmod : (r.1 + (u.length + (t - u.length))) % d = (t - u.length) % d := by
              have h1 : (r.1 + u.length) % d = 0 := by
                dsimp only [r]
                rw [Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod,
                  Nat.sub_add_cancel (le_of_lt hrem_lt), Nat.mod_self]
              rw [← Nat.add_assoc, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod]
            exact hmod
          · have h0 : (U i * omegaPow' (W i)).toSet = ∅ := by
              ext z; simp only [Set.mem_empty_iff_false, iff_false]
              intro hz; obtain ⟨_, _, y, hy, _⟩ := ωLanguage.mem_hmul.mp hz
              exact hWi ⟨y, hy⟩
            rw [h0, Set.image_empty]; exact Set.finite_empty
        · have h0 : (U i * omegaPow' (W i)).toSet = ∅ := by
            ext z; simp only [Set.mem_empty_iff_false, iff_false]
            intro hz; obtain ⟨u, hu, _, _, _⟩ := ωLanguage.mem_hmul.mp hz
            exact hUi ⟨u, hu⟩
          rw [h0, Set.image_empty]; exact Set.finite_empty
      have hH_fin : (h '' (⨆ i : Fin n, U i * omegaPow' (W i)).toSet).Finite := by
        have hEq : h '' (⨆ i : Fin n, U i * omegaPow' (W i)).toSet =
            ⋃ i : Fin n, h '' (U i * omegaPow' (W i)).toSet := by
          ext v; simp only [Set.mem_image, Set.mem_iUnion]
          constructor
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨i, hi⟩ := ωLanguage.mem_iSup.mp hz
            exact ⟨i, z, hi, rfl⟩
          · rintro ⟨i, z, hz, rfl⟩
            exact ⟨z, ωLanguage.mem_iSup.mpr ⟨i, hz⟩, rfl⟩
        rw [hEq]; exact Set.finite_iUnion hfin_i
      have hlt : #(h '' (⨆ i : Fin n, U i * omegaPow' (W i)).toSet) < ℵ₀ := by
        have := hH_fin.to_subtype
        exact Cardinal.lt_aleph0_of_finite _
      exact ne_of_lt hlt hH_card
    obtain ⟨i, ⟨u, hu⟩, y₁, hy₁, y₂, hy₂, hy_ne⟩ := hex_i
    obtain ⟨v₁, v₂, hv_len, hv_ne, hv_mem⟩ := omegaPow'_two_distinct_exists_pair hy₁ hy₂ hy_ne
    have hdiff : ∃ d : ℕ, ∃ hd : d < v₁.val.length,
        v₁.val[d]'hd ≠ v₂.val[d]'(hv_len ▸ hd) := by
      by_contra hall; push Not at hall
      exact hv_ne (NonemptyWord.ext (List.ext_getElem hv_len fun d hd _ => hall d hd))
    obtain ⟨d, hd, hne_d⟩ := hdiff
    have hv_len' : v₁.length = v₂.length := by
      rw [NonemptyWord.length_eq, NonemptyWord.length_eq]; exact hv_len
    have hchi_in : ∀ x ∈ languageN, chiMap u v₁ v₂ x ∈ ⨆ j : Fin n, U j * omegaPow' (W j) := by
      intro x _
      rw [ωLanguage.mem_iSup]
      refine ⟨i, ωLanguage.mem_hmul.mpr ⟨u, hu,
        NonemptyWord.flatten (ωSequence.mk fun m => if x m = 0 then v₁ else v₂),
        hv_mem _ fun m => ?_, (chiMap_eq u v₁ v₂ x).symm⟩⟩
      change (if x m = 0 then v₁ else v₂) = v₁ ∨ (if x m = 0 then v₁ else v₂) = v₂
      by_cases hm : x m = 0 <;> simp [hm]
    have hchi_inj : Function.Injective (fun x : languageN.toSet =>
        (⟨h (chiMap u v₁ v₂ x.1), ⟨chiMap u v₁ v₂ x.1, hchi_in x.1 x.2, rfl⟩⟩ :
          (h '' (⨆ j : Fin n, U j * omegaPow' (W j)).toSet : Set V))) := by
      intro x y hEq
      by_contra hne
      have hue := (hh_eq _ _).mp (congrArg Subtype.val hEq)
      obtain ⟨N, hN⟩ := ultimatelyEqual_iff.mp hue
      obtain ⟨hs1, _⟩ := languageN_support_sdiff_infinite x.2 y.2 (fun h' => hne (Subtype.ext h'))
      obtain ⟨m, hm, hm_gt⟩ := hs1.exists_gt N
      have hxm : x.1 m = 1 := mem_support.mp hm.1
      have hym : y.1 m = 0 := by
        rcases fin2_cases (y.1 m) with h0 | h1
        · exact h0
        · exact absurd (mem_support.mpr h1) hm.2
      have hpos_ge : N ≤ u.length + m * v₁.val.length + d := by
        have : m ≤ m * v₁.val.length := Nat.le_mul_of_pos_right m v₁.val_length_pos; omega
      have hEq_at := hN (u.length + m * v₁.val.length + d) hpos_ge
      have hblk_x := chiMap_extract_block u hv_len' x.1 m
      have hblk_y := chiMap_extract_block u hv_len' y.1 m
      have hd_ext : d < (u.length + (m + 1) * v₁.val.length) - (u.length + m * v₁.val.length) := by
        rw [Nat.succ_mul]; omega
      have hgx := ωSequence.get_extract (xs := chiMap u v₁ v₂ x.1)
        (m := u.length + m * v₁.val.length) (n := u.length + (m + 1) * v₁.val.length) (k :=
          d) hd_ext
      have hgy := ωSequence.get_extract (xs := chiMap u v₁ v₂ y.1)
        (m := u.length + m * v₁.val.length) (n := u.length + (m + 1) * v₁.val.length) (k :=
          d) hd_ext
      have hbx := congrArg (fun l => l[d]?) hblk_x
      have hby := congrArg (fun l => l[d]?) hblk_y
      rw [List.getElem?_eq_getElem (by rw [ωSequence.length_extract]; exact hd_ext),
        List.getElem?_eq_getElem (by
          by_cases h0 : x.1 m = 0 <;> simp [h0, ← hv_len, hd])] at hbx
      rw [List.getElem?_eq_getElem (by rw [ωSequence.length_extract]; exact hd_ext),
        List.getElem?_eq_getElem (by
          by_cases h0 : y.1 m = 0 <;> simp [h0, ← hv_len, hd])] at hby
      have hvx : chiMap u v₁ v₂ x.1 (u.length + m * v₁.val.length + d) =
          v₂.val[d]'(hv_len ▸ hd) := by
        rw [← hgx, Option.some.inj hbx]; simp [hxm]
      have hvy : chiMap u v₁ v₂ y.1 (u.length + m * v₁.val.length + d) = v₁.val[d]'hd := by
        rw [← hgy, Option.some.inj hby]; simp [hym]
      rw [hvx, hvy] at hEq_at
      exact hne_d hEq_at.symm
    have hcard_le : 𝔠 ≤ ℵ₀ := by
      rw [← inLambda_card_continuum lemma_almost_disjoint.2.2.1, ← hH_card]
      exact Cardinal.mk_le_of_injective hchi_inj
    exact not_lt_of_ge hcard_le Cardinal.aleph0_lt_continuum
  refine ⟨hmain, ?_, ?_⟩
  · intro hCF
    apply hmain
    rw [omegaAutoPartitionArrow_iff] at hCF ⊢
    intro V G Γ _ _ P hV
    obtain ⟨H, hsub, hH, hhom, hcard⟩ := hCF V G Γ P hV
    exact ⟨H, hsub, isOmegaCF_inLangStar hH, hhom, hcard⟩
  · intro hReg
    apply hmain
    rw [omegaAutoPartitionArrow_iff] at hReg ⊢
    intro V G Γ _ _ P hV
    obtain ⟨H, hsub, hH, hhom, hcard⟩ := hReg V G Γ P hV
    exact ⟨H, hsub, isRegular_inLangStar hH, hhom, hcard⟩

/-- Theorem `T-countable` (`main.tex:404-414`):
For all `k, ℓ ≥ 2`:
(a) `(ℵ₀, ωA) → (ℵ₀, ωREG)^k_ℓ`,
(b) `(𝔠, ωiA) → (ℵ₀, ωREG)^k_ℓ`,
(c) `(𝔠, ωA) ↛ (ℵ₀, LANG*)^k_ℓ`, `(𝔠, ωA) ↛ (ℵ₀, ωCF)^k_ℓ`, and `(𝔠, ωA) ↛ (ℵ₀, ωREG)^k_ℓ`. -/
theorem theorem_countable {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) :
    OmegaAutoPartitionArrow ℵ₀ ℵ₀ (fun _ _ _ H => H.IsRegular) k ℓ ∧
    InjOmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => H.IsRegular) k ℓ ∧
    ¬ OmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => InLangStar H) k ℓ ∧
    ¬ OmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => IsOmegaCF H) k ℓ ∧
    ¬ OmegaAutoPartitionArrow 𝔠 ℵ₀ (fun _ _ _ H => H.IsRegular) k ℓ :=
  let ⟨hc1, hc2, hc3⟩ := theorem_countable_c (k := k) hℓ
  ⟨theorem_countable_a hk, theorem_countable_b hk, hc1, hc2, hc3⟩

end Papers.arxiv_0912_2625
