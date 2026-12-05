module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiansheng Yang and Yunying Zhang, "On the
   Upper Bounds of MDS Codes", arXiv:0904.4094 (v1), https://arxiv.org/abs/0904.4094. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_0904_4094.Defs
import PaperLib.InformationTheory.Coding.ReedSolomon
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# New Upper Bounds for Nonlinear MDS Codes via Partition Weight Enumerators

This module formalizes the combinatorial upper bounds on nonlinear MDS code lengths
`InformationTheory.maxMDSLength q k` (`M_q(k)`) proved in Jiansheng Yang and Yunying Zhang,
*On the Upper Bounds of MDS Codes* (`main.tex`, `arXiv:0904.4094v1`).

## Main declarations

* `Papers.«arxiv-0904.4094».maxMDSLength_sub_one_le_add_one_of_odd` (Section 1, Theorem 1.3 [11]):
  For odd `q`, `InformationTheory.maxMDSLength q (q - 1) ≤ q + 1`.
* `Papers.«arxiv-0904.4094».maxMDSLength_sub_one_le_add_two_of_mod_six` (Section 2, Theorem 2.1):
  If `q ≡ 4 [MOD 6]`, then `InformationTheory.maxMDSLength q (q - 1) ≤ q + 2`.
* `Papers.«arxiv-0904.4094».maxMDSLength_sub_two_le_add_of_even` (Section 2, Theorem 2.2):
  If `Even q`, `1 ≤ l`, and `¬ (l + 2)! ∣ fallingProduct q l`, then
  `InformationTheory.maxMDSLength q (q - 2) ≤ q + l`.
* `Papers.«arxiv-0904.4094».maxMDSLength_sub_two_le_add_one_of_mod_six` (Corollary 2.2.1):
  If `q ≡ 4 [MOD 6]`, then `InformationTheory.maxMDSLength q (q - 2) ≤ q + 1`.
* `Papers.«arxiv-0904.4094».maxMDSLength_sub_two_le_add_three_of_mod_thirty` (Corollary 2.2.2):
  If `q ≡ 6 [MOD 30] ∨ q ≡ 26 [MOD 30]`, then `InformationTheory.maxMDSLength q (q - 2) ≤ q + 3`.
* `Papers.«arxiv-0904.4094».maxMDSLength_sub_two_le_add_five_of_mod_fortyTwo` (Corollary 2.2.3):
  If `q ≡ 8 [MOD 42] ∨ q ≡ 36 [MOD 42]`, then `InformationTheory.maxMDSLength q (q - 2) ≤ q + 5`.
* `Papers.«arxiv-0904.4094».maxMDSLength_le_add_sub_three_of_even` (Section 2, Theorem 2.3):
  If `Even q`, `4 ≤ k`, and `¬ (k - 1)! ∣ fallingProduct q (k - 3)`, then
  `InformationTheory.maxMDSLength q k ≤ q + k - 3`.
* `Papers.«arxiv-0904.4094».maxMDSLength_le_add_sub_three_of_thirtySix_mul` (Corollary 2.3.1):
  If `q = 36 * (5 * s + 1)` and `k = 6 ∨ k = 7`, then
  `InformationTheory.maxMDSLength q k ≤ q + k - 3`.
* Intended-domain non-vacuity and sharpness witnesses verifying joint hypothesis satisfiability
  on concrete code parameters (`q = 3, 4, 6, 8, 10, 36`).

## Source correspondence

* `main.tex` (`arXiv:0904.4094v1`):
  - Section 1: Theorem 1.3 (`M_q(q - 1) ≤ q + 1` for odd `q`), alongside Theorem 1.4
    (`InformationTheory.IsNonlinearMDSCode.partitionWeightCount_mul_choose_eq`) and the weight
    distribution (`InformationTheory.IsNonlinearMDSCode.int_weightDistribution_eq`) in
    `PaperLib.InformationTheory.Coding.NonlinearMDS`.
  - Section 2: Theorem 2.1, Theorem 2.2, Corollaries 2.2.1–2.2.3, Theorem 2.3, Corollary 2.3.1.
-/

public section

open Finset

open scoped Nat

namespace Papers.arxiv_0904_4094

open InformationTheory

/-! ### Shared packing, normalization, and averaging helpers -/

private lemma supportFinset_inter_eq_of_fix_two_and_weight {n q k d : ℕ} [NeZero q]
    {C : Finset (Fin n → Fin q)} (hC : IsNonlinearMDSCode C k)
    (hd : n - k + 1 = d) {B : Finset (Fin n → Fin q)} {R : Finset (Fin n)}
    {i₀ i₁ : Fin n} (hi01 : i₀ ≠ i₁) {a₀ a₁ : Fin q}
    {w : ℕ} (h2w : 2 * w ≤ R.card + d + 2)
    (hBC : B ⊆ C) (hfix : ∀ c ∈ B, c i₀ = a₀ ∧ c i₁ = a₁)
    (hwt : ∀ c ∈ B, (supportFinset c).card = w)
    (hR : ∀ c ∈ B, R ⊆ supportFinset c)
    (hi01R : ({i₀, i₁} : Finset (Fin n)) ⊆ R) :
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      supportFinset u ∩ supportFinset v ⊆ R := by
  intro u hu v hv huv x hx
  by_contra hxR
  have huC : u ∈ C := hBC hu
  have hvC : v ∈ C := hBC hv
  have huab := hfix u hu
  have hvab := hfix v hv
  have hwt_u : (supportFinset u).card = w := hwt u hu
  have hwt_v : (supportFinset v).card = w := hwt v hv
  have hx_inter : insert x R ⊆ supportFinset u ∩ supportFinset v := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyR
    · exact hx
    · exact Finset.mem_inter.mpr ⟨hR u hu hyR, hR v hv hyR⟩
  have hcard_inter : R.card + 1 ≤ (supportFinset u ∩ supportFinset v).card := by
    have hcard_ins : (insert x R).card = R.card + 1 := Finset.card_insert_of_notMem hxR
    have hle := Finset.card_le_card hx_inter
    omega
  have hunion : (supportFinset u ∪ supportFinset v).card + (R.card + 1) ≤
      2 * w := by
    have huc := Finset.card_union_add_card_inter (supportFinset u)
      (supportFinset v)
    omega
  have hdiff_sub : Finset.univ.filter (fun m : Fin n ↦ u m ≠ v m) ⊆
      (supportFinset u ∪ supportFinset v) \ {i₀, i₁} := by
    intro m hm
    have hne : u m ≠ v m := (Finset.mem_filter.mp hm).2
    have hm_not : m ∉ ({i₀, i₁} : Finset (Fin n)) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hne (huab.1.trans hvab.1.symm)
      · exact hne (huab.2.trans hvab.2.symm)
    have hmun : m ∈ supportFinset u ∪ supportFinset v := by
      by_contra hnot
      simp only [Finset.mem_union, mem_supportFinset, not_or, not_not] at hnot
      exact hne (hnot.1.trans hnot.2.symm)
    exact Finset.mem_sdiff.mpr ⟨hmun, hm_not⟩
  have h01_sub : ({i₀, i₁} : Finset (Fin n)) ⊆
      supportFinset u ∪ supportFinset v :=
    hi01R.trans ((hR u hu).trans Finset.subset_union_left)
  have hdist_le : hammingDist u v ≤ d - 1 := by
    have hcard_le := Finset.card_le_card hdiff_sub
    rw [Finset.card_sdiff_of_subset h01_sub, Finset.card_pair hi01] at hcard_le
    have hhd : hammingDist u v = (Finset.univ.filter (fun m : Fin n ↦ u m ≠ v m)).card := rfl
    omega
  have hmin := Set.hammingMinDist_le (Finset.mem_coe.mpr huC) (Finset.mem_coe.mpr hvC) huv
  rw [hC.hammingMinDist_eq, Fintype.card_fin, hd] at hmin
  omega

private lemma compl_supportFinset_inter_eq_of_fix_two {n q k : ℕ} [NeZero q]
    (hq : 2 ≤ q) {C : Finset (Fin n → Fin q)} (hC : IsNonlinearMDSCode C k)
    {B : Finset (Fin n → Fin q)} {R : Finset (Fin n)} {i₀ i₁ : Fin n} (hi01 : i₀ ≠ i₁)
    (hRcard : R.card = k - 3) (hk3 : 3 ≤ k)
    (hBC : B ⊆ C) (hfix : ∀ c ∈ B, c i₀ = 1 ∧ c i₁ = 1)
    (hR : ∀ c ∈ B, R ⊆ (supportFinset c)ᶜ) :
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      (supportFinset u)ᶜ ∩ (supportFinset v)ᶜ ⊆ R := by
  intro u hu v hv huv x hx
  by_contra hxR
  have huC : u ∈ C := hBC hu
  have hvC : v ∈ C := hBC hv
  have huab := hfix u hu
  have hvab := hfix v hv
  have hRsub_u := hR u hu
  have hRsub_v := hR v hv
  have hzero_agree : ∀ m ∈ insert x R, u m = 0 ∧ v m = 0 := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hmR
    · rw [Finset.mem_inter, Finset.mem_compl, Finset.mem_compl,
        mem_supportFinset, mem_supportFinset, not_not, not_not] at hx
      exact hx
    · exact ⟨by simpa [mem_supportFinset] using hRsub_u hmR,
        by simpa [mem_supportFinset] using hRsub_v hmR⟩
  let agree := ({i₀, i₁} : Finset (Fin n)) ∪ insert x R
  have hdisj_agree : Disjoint ({i₀, i₁} : Finset (Fin n)) (insert x R) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hmz := hzero_agree m hm2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have h1ne0 : (1 : Fin q) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      have hq1 : (1 : Fin q).val = 1 := Fin.val_one' q ▸ Nat.mod_eq_of_lt (by omega)
      rw [hq1, Fin.val_zero] at hv
      omega
    rcases hm1 with rfl | rfl
    · exact h1ne0 (huab.1.symm.trans hmz.1)
    · exact h1ne0 (huab.2.symm.trans hmz.1)
  have hagree_card : agree.card = k := by
    rw [Finset.card_union_of_disjoint hdisj_agree, Finset.card_pair hi01,
      Finset.card_insert_of_notMem hxR, hRcard]
    omega
  have hagree_eq : ∀ m ∈ agree, u m = v m := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm01 | hmR
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm01
      rcases hm01 with rfl | rfl
      · exact huab.1.trans hvab.1.symm
      · exact huab.2.trans hvab.2.symm
    · exact (hzero_agree m hmR).1.trans (hzero_agree m hmR).2.symm
  have hdiff_sub : Finset.univ.filter (fun m : Fin n ↦ u m ≠ v m) ⊆ agreeᶜ := by
    intro m hm
    rw [Finset.mem_compl]
    intro hma
    exact (Finset.mem_filter.mp hm).2 (hagree_eq m hma)
  have hdist_le : hammingDist u v ≤ n - k := by
    have hle := Finset.card_le_card hdiff_sub
    rw [Finset.card_compl, Fintype.card_fin, hagree_card] at hle
    exact hle
  have hmin := Set.hammingMinDist_le (Finset.mem_coe.mpr huC) (Finset.mem_coe.mpr hvC) huv
  rw [hC.hammingMinDist_eq, Fintype.card_fin] at hmin
  omega

private lemma fallingProduct_dvd_false_of_lt_four {q m : ℕ} (hqeven : Even q)
    (hdvd : ¬ (m + 2)! ∣ fallingProduct q m) : 4 ≤ q := by
  by_contra hlt
  rcases hqeven with ⟨t, rfl⟩
  have hq2 : t + t = 0 ∨ t + t = 2 := by omega
  rw [fallingProduct_def] at hdvd
  rcases hq2 with h0 | h2
  · simp [h0] at hdvd
  · simp [h2] at hdvd

private lemma supportFinset_inter_card_hammingIsometry_coord {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [Zero α] [DecidableEq α] (e : ι ≃ ι) {T : Finset ι}
    (he : ∀ x, e x ∈ T ↔ x ∈ T) (x : ι → α) :
    (supportFinset (TauCeti.hammingIsometry e (fun _ ↦ Equiv.refl α) x) ∩ T).card =
      (supportFinset x ∩ T).card := by
  refine Finset.card_bij (fun y _ ↦ e y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_inter] at hy
    refine Finset.mem_inter.mpr ⟨(mem_supportFinset).mpr ?_, (he y).mpr hy.2⟩
    simpa [TauCeti.hammingIsometry_apply] using (mem_supportFinset).mp hy.1
  · intro _ _ _ _ h
    exact e.injective h
  · intro z hz
    rw [Finset.mem_inter] at hz
    refine ⟨e.symm z, Finset.mem_inter.mpr ⟨(mem_supportFinset).mpr ?_, ?_⟩,
      e.apply_symm_apply z⟩
    · simpa [TauCeti.hammingIsometry_apply] using (mem_supportFinset).mp hz.1
    · rw [← he (e.symm z), e.apply_symm_apply z]
      exact hz.2

private lemma exists_zero_coord_index_mod_six {q : ℕ} [NeZero q]
    {C : Finset (Fin (3 + q) → Fin q)}
    {S : Finset (Fin (3 + q) → Fin q)}
    (hS_eq : S = C.filter fun c ↦ ∀ i : Fin 2,
      (supportFinset c ∩ twoPartPartition 3 q i).card = twoWeight 2 3 i) :
    ∃ j₀ : Fin 3,
      S.card ≤ 3 * (S.filter fun c ↦ c (Fin.castAdd q j₀) = 0).card := by
  let T := twoPartPartition 3 q
  let S_zero (j : Fin 3) : Finset (Fin (3 + q) → Fin q) :=
    S.filter fun c ↦ c (Fin.castAdd q j) = 0
  have hS_part : S = (Finset.univ : Finset (Fin 3)).biUnion S_zero := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_zero, Finset.mem_filter]
    constructor
    · intro hc
      have hcard2 : (supportFinset c ∩ T 0).card = 2 := by
        rw [hS_eq] at hc
        simpa [T] using (Finset.mem_filter.mp hc).2 0
      have hne_eq : supportFinset c ∩ T 0 ≠ T 0 := by
        intro heq
        rw [heq, card_twoPartPartition_zero] at hcard2
        omega
      obtain ⟨x, hxT, hxnot⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne_eq⟩)
      have hxT' : x ∈ Finset.univ.image (Fin.castAdd q : Fin 3 → Fin (3 + q)) := by
        simpa [T, twoPartPartition_zero] using hxT
      rcases Finset.mem_image.mp hxT' with ⟨j, _, rfl⟩
      have hc0 : c (Fin.castAdd q j) = 0 := by
        by_contra hne0
        exact hxnot (Finset.mem_inter.mpr ⟨(mem_supportFinset).mpr hne0, hxT⟩)
      exact ⟨j, hc, hc0⟩
    · rintro ⟨_, hc, _⟩
      exact hc
  have hS_disj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S_zero := by
    intro j₁ _ j₂ _ hj
    change Disjoint (S_zero j₁) (S_zero j₂)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have hc := (Finset.mem_filter.mp hc1).1
    have hcard2 : (supportFinset c ∩ T 0).card = 2 := by
      rw [hS_eq] at hc
      simpa [T] using (Finset.mem_filter.mp hc).2 0
    have hsub : supportFinset c ∩ T 0 ⊆
        T 0 \ {Fin.castAdd q j₁, Fin.castAdd q j₂} := by
      intro x hx
      rw [Finset.mem_inter] at hx
      refine Finset.mem_sdiff.mpr ⟨hx.2, ?_⟩
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact (mem_supportFinset).mp hx.1 (Finset.mem_filter.mp hc1).2
      · exact (mem_supportFinset).mp hx.1 (Finset.mem_filter.mp hc2).2
    have hpair_sub : ({Fin.castAdd q j₁, Fin.castAdd q j₂} : Finset (Fin (3 + q))) ⊆ T 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_twoPartPartition_zero.mpr (by simp)
    have hpair_ne : Fin.castAdd q j₁ ≠ Fin.castAdd q j₂ := fun h ↦ hj (Fin.castAdd_injective 3 q h)
    have hle := Finset.card_le_card hsub
    rw [hcard2, Finset.card_sdiff_of_subset hpair_sub, card_twoPartPartition_zero,
      Finset.card_pair hpair_ne] at hle
    omega
  have hsum_zero : S.card = ∑ j : Fin 3, (S_zero j).card := by
    conv_lhs => rw [hS_part]
    exact Finset.card_biUnion hS_disj
  obtain ⟨j₀, _, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j ↦ (S_zero j).card) Finset.univ_nonempty
  refine ⟨j₀, ?_⟩
  have hle := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin 3))
    (fun j ↦ (S_zero j).card) (S_zero j₀).card (fun j _ ↦ hjmax j (Finset.mem_univ j))
  rw [← hsum_zero, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma exists_zero_coord_mod_six_subcode {q : ℕ} [NeZero q]
    {C : Finset (Fin (3 + q) → Fin q)} (hC : IsNonlinearMDSCode C (q - 1))
    (h0 : (0 : Fin (3 + q) → Fin q) ∈ C)
    {S : Finset (Fin (3 + q) → Fin q)}
    (hS_eq : S = C.filter fun c ↦ ∀ i : Fin 2,
      (supportFinset c ∩ twoPartPartition 3 q i).card = twoWeight 2 3 i) :
    ∃ C₂ : Finset (Fin (3 + q) → Fin q),
      IsNonlinearMDSCode C₂ (q - 1) ∧ (0 : Fin (3 + q) → Fin q) ∈ C₂ ∧
      let T := twoPartPartition 3 q
      let w := twoWeight 2 3
      let i₂ : Fin (3 + q) := ⟨2, by omega⟩
      let S₂ := C₂.filter fun c ↦
        (∀ i : Fin 2, (supportFinset c ∩ T i).card = w i) ∧ c i₂ = 0
      S.card ≤ 3 * S₂.card := by
  let T := twoPartPartition 3 q
  let w := twoWeight 2 3
  let i₂ : Fin (3 + q) := ⟨2, by omega⟩
  obtain ⟨j₀, hSj0_ge⟩ := exists_zero_coord_index_mod_six hS_eq
  let permBlock : Fin (3 + q) ≃ Fin (3 + q) := Equiv.swap (Fin.castAdd q j₀) i₂
  let Φ := TauCeti.hammingIsometry permBlock (fun _ ↦ Equiv.refl (Fin q))
  let C₂ := C.image Φ
  have hC₂ : IsNonlinearMDSCode C₂ (q - 1) := hC.image_hammingIsometry _ _
  have h0₂ : (0 : Fin (3 + q) → Fin q) ∈ C₂ := by
    have hmap0 : Φ 0 = 0 := by ext i; simp [Φ]
    exact hmap0 ▸ Finset.mem_image_of_mem _ h0
  have hpermT0 : ∀ x : Fin (3 + q), permBlock x ∈ T 0 ↔ x ∈ T 0 := by
    intro x
    have hj0T : Fin.castAdd q j₀ ∈ T 0 :=
      mem_twoPartPartition_zero.mpr (by simp only [Fin.val_castAdd]; exact j₀.isLt)
    have hi2T : i₂ ∈ T 0 := mem_twoPartPartition_zero.mpr (by dsimp [i₂]; omega)
    by_cases hx1 : x = Fin.castAdd q j₀
    · subst hx1; simp [permBlock, hj0T, hi2T]
    · by_cases hx2 : x = i₂
      · subst hx2; simp [permBlock, hj0T, hi2T]
      · simp [permBlock, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hpermT1 : ∀ x : Fin (3 + q), permBlock x ∈ T 1 ↔ x ∈ T 1 := by
    intro x
    have hnot0 : ∀ y : Fin (3 + q), y ∈ T 1 ↔ y ∉ T 0 := by
      intro y; simp only [T, mem_twoPartPartition_one, mem_twoPartPartition_zero]; omega
    rw [hnot0, hnot0, hpermT0 x]
  have hperm_inv : ∀ c (i : Fin 2),
      (supportFinset (Φ c) ∩ T i).card = (supportFinset c ∩ T i).card := by
    intro c i
    fin_cases i
    · exact supportFinset_inter_card_hammingIsometry_coord permBlock hpermT0 c
    · exact supportFinset_inter_card_hammingIsometry_coord permBlock hpermT1 c
  let S₂ := C₂.filter fun c ↦
    (∀ i : Fin 2, (supportFinset c ∩ T i).card = w i) ∧ c i₂ = 0
  have hS₂_card : S₂.card = (S.filter fun c ↦ c (Fin.castAdd q j₀) = 0).card := by
    refine Finset.card_bij (fun c _ ↦ Φ.symm c) ?_ ?_ ?_
    · intro c hc
      simp only [S₂, Finset.mem_filter, Finset.mem_image, C₂] at hc
      rcases hc with ⟨⟨x, hx, rfl⟩, hwt, hxi₂⟩
      rw [Φ.symm_apply_apply x]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [hS_eq]
        exact Finset.mem_filter.mpr ⟨hx, fun i ↦ (hperm_inv x i).symm.trans (hwt i)⟩
      · simpa [Φ, TauCeti.hammingIsometry_apply, permBlock] using hxi₂
    · intro _ _ _ _ h; exact Φ.symm.injective h
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxS := Finset.mem_filter.mp (by rw [← hS_eq]; exact hx'.1)
      refine ⟨Φ x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Φ hxS.1,
        fun i ↦ (hperm_inv x i).trans (hxS.2 i),
        by simpa [Φ, TauCeti.hammingIsometry_apply, permBlock] using hx'.2⟩,
        Φ.symm_apply_apply x⟩
  dsimp only [S₂, T, w, i₂] at hS₂_card
  exact ⟨C₂, hC₂, h0₂, by dsimp only; omega⟩

/-! ### Odd-alphabet upper bound `M_q(q - 1) ≤ q + 1` -/

/-- For every odd `q`, the maximum nonlinear MDS code length for parameter `k = q - 1` satisfies
`InformationTheory.maxMDSLength q (q - 1) ≤ q + 1`. -/
theorem maxMDSLength_sub_one_le_add_one_of_odd {q : ℕ} (hq : Odd q) :
    maxMDSLength q (q - 1) ≤ q + 1 := by
  by_cases hq1 : q ≤ 1
  · have hqeq : q = 1 := by rcases hq with ⟨t, rfl⟩; omega
    subst hqeq
    rw [maxMDSLength_def]
    apply csSup_le'
    rintro n ⟨C, hC⟩
    have hq2 := hC.two_le_card_alphabet
    rw [Fintype.card_fin] at hq2
    omega
  · have hq3 : 3 ≤ q := by rcases hq with ⟨t, rfl⟩; omega
    have : NeZero q := ⟨by omega⟩
    apply maxMDSLength_le_of_not_exists (by omega)
    rintro ⟨C₀, hC₀⟩
    obtain ⟨C₁, hC₁, h0₁⟩ := hC₀.exists_zero_mem_equiv
    have hn_eq : q + 1 + 1 = 2 + q := by omega
    let eCoord : Fin (2 + q) ≃ Fin (q + 1 + 1) := finCongr hn_eq.symm
    let C := C₁.image (TauCeti.hammingIsometry eCoord (fun _ ↦ Equiv.refl (Fin q)))
    have hC : IsNonlinearMDSCode C (q - 1) := hC₁.image_hammingIsometry _ _
    have h0 : (0 : Fin (2 + q) → Fin q) ∈ C := by
      have hmap0 : TauCeti.hammingIsometry eCoord (fun _ ↦ Equiv.refl (Fin q)) 0 = 0 := by
        ext i; simp
      exact hmap0 ▸ Finset.mem_image_of_mem _ h0₁
    let T := twoPartPartition 2 q
    have hT : IsCoordPartition T := isCoordPartition_twoPartPartition 2 q
    let w := twoWeight 2 2
    have hw_sum : ∑ i : Fin 2, w i = Fintype.card (Fin (2 + q)) - (q - 1) + 1 := by
      rw [sum_twoWeight, Fintype.card_fin]
      omega
    have hA : partitionWeightCount C T w =
        (q - 1) * ((2 : ℕ).choose 2 * q.choose 2) := by
      have hpwe := hC.partitionWeightCount_minDist h0 hT w hw_sum
      dsimp only [T, w] at hpwe
      rw [Fintype.card_fin, Fin.prod_univ_two, twoWeight_zero, twoWeight_one,
        card_twoPartPartition_zero, card_twoPartPartition_one] at hpwe
      exact hpwe
    let S := C.filter fun c ↦ ∀ i : Fin 2, (supportFinset c ∩ T i).card = w i
    have hS_card : S.card = (q - 1) * q.choose 2 := by
      rw [← partitionWeightCount_def C T w, hA]; simp
    let i₀ : Fin (2 + q) := ⟨0, by omega⟩
    let i₁ : Fin (2 + q) := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by
      intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
    have hS_pos : ∀ c ∈ S, c i₀ ≠ 0 ∧ c i₁ ≠ 0 := by
      intro c hc
      have h0w : (supportFinset c ∩ T 0).card = 2 := by
        simpa [w] using (Finset.mem_filter.mp hc).2 0
      have heq : supportFinset c ∩ T 0 = T 0 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [h0w, card_twoPartPartition_zero])
      have hm0 : i₀ ∈ T 0 := mem_twoPartPartition_zero.mpr (by dsimp [i₀]; omega)
      have hm1 : i₁ ∈ T 0 := mem_twoPartPartition_zero.mpr (by dsimp [i₁]; omega)
      exact ⟨(mem_supportFinset).mp (Finset.mem_inter.mp (heq ▸ hm0)).1,
        (mem_supportFinset).mp (Finset.mem_inter.mp (heq ▸ hm1)).1⟩
    obtain ⟨a, b, _, _, havg⟩ :=
      exists_pair_nonzero_card_mul_sq_ge (by omega : 2 ≤ q) S i₀ i₁ hS_pos
    let C_ab := S.filter fun c ↦ c i₀ = a ∧ c i₁ = b
    have hCab_bound : q ≤ 2 * C_ab.card := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose q 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
        Nat.factorial_two, Nat.sub_zero, mul_one] at hdesc
      have hS2 : 2 * S.card = (q - 1) ^ 2 * q := by
        have hmul : 2 * q.choose 2 = q * (q - 1) := by rw [← hdesc, mul_comm]
        rw [hS_card]
        calc 2 * ((q - 1) * q.choose 2) = (q - 1) * (2 * q.choose 2) := by ring
          _ = (q - 1) * (q * (q - 1)) := by rw [hmul]
          _ = (q - 1) ^ 2 * q := by ring
      have hmul2 : (q - 1) ^ 2 * q ≤ (q - 1) ^ 2 * (2 * C_ab.card) := by
        calc (q - 1) ^ 2 * q = 2 * S.card := hS2.symm
          _ ≤ 2 * ((q - 1) ^ 2 * C_ab.card) := Nat.mul_le_mul_left 2 havg
          _ = (q - 1) ^ 2 * (2 * C_ab.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul2 (Nat.pow_pos (by omega))
    let R : Finset (Fin (2 + q)) := {i₀, i₁}
    have hR_card : R.card = 2 := Finset.card_pair hi01
    have hCab_wt : ∀ c ∈ C_ab, (supportFinset c).card = 4 := by
      intro c hc
      have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      rw [IsCoordPartition.card_eq_sum_inter hT, Fin.sum_univ_two, hw 0, hw 1]
      simp [w]
    have hCab_R : ∀ c ∈ C_ab, R ⊆ supportFinset c := by
      intro c hc i hi
      have hposc := hS_pos c (Finset.mem_filter.mp hc).1
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact (mem_supportFinset).mpr hposc.1
      · exact (mem_supportFinset).mpr hposc.2
    have hCab_disj := supportFinset_inter_eq_of_fix_two_and_weight hC
      (by omega : 2 + q - (q - 1) + 1 = 4) hi01 (w := 4) (by rw [hR_card])
      (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1)
      (fun c hc ↦ (Finset.mem_filter.mp hc).2) hCab_wt hCab_R Subset.rfl
    have hpack := card_mul_sub_le_of_pairwise_disjoint_sdiff C_ab R 4 hCab_wt hCab_R hCab_disj
    rw [hR_card] at hpack
    rcases hq with ⟨t, rfl⟩
    omega

/-! ### Even-alphabet mod-6 bound `M_q(q - 1) ≤ q + 2` -/

private lemma mod_six_packing_contradiction {q : ℕ} [NeZero q] (hqeven : Even q) (hq4 : 4 ≤ q)
    {C₃ : Finset (Fin (3 + q) → Fin q)} (hC₃ : IsNonlinearMDSCode C₃ (q - 1))
    {C_110 : Finset (Fin (3 + q) → Fin q)}
    (hC110_eq : C_110 = C₃.filter fun c ↦
      ((∀ i : Fin 2, (supportFinset c ∩ twoPartPartition 3 q i).card = twoWeight 2 3 i) ∧
        c ⟨2, by omega⟩ = 0) ∧ c ⟨0, by omega⟩ = 1 ∧ c ⟨1, by omega⟩ = 1)
    (hmul6_gt : q * (q - 2) < 6 * C_110.card) : False := by
  let T := twoPartPartition 3 q
  let i₀ : Fin (3 + q) := ⟨0, by omega⟩
  let i₁ : Fin (3 + q) := ⟨1, by omega⟩
  let i₂ : Fin (3 + q) := ⟨2, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hi02 : i₀ ≠ i₂ := by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega
  have hi12 : i₁ ≠ i₂ := by intro h; have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  have hC110_mem : ∀ c ∈ C_110, c ∈ C₃ ∧
      (∀ i : Fin 2, (supportFinset c ∩ T i).card = twoWeight 2 3 i) ∧
      c i₂ = 0 ∧ c i₀ = 1 ∧ c i₁ = 1 := by
    intro c hc
    rw [hC110_eq] at hc
    obtain ⟨hc3, ⟨hwt, hi2⟩, hi0, hi1⟩ := Finset.mem_filter.mp hc
    exact ⟨hc3, hwt, hi2, hi0, hi1⟩
  have hST : ∀ c ∈ C_110, supportFinset c ∩ T 1 ⊆ T 1 := fun _ _ ↦
    Finset.inter_subset_right
  have hScard : ∀ c ∈ C_110, (supportFinset c ∩ T 1).card = 3 := fun c hc ↦ by
    simpa using (hC110_mem c hc).2.1 1
  obtain ⟨R1, hR1, havgR1⟩ := exists_subset_card_mul_choose_ge C_110 (T 1)
    (fun c ↦ supportFinset c ∩ T 1) 1 3 hST hScard
    (by rw [card_twoPartPartition_one]; omega)
  rw [Finset.mem_powersetCard] at hR1
  obtain ⟨hR1T, hR1c⟩ := hR1
  rw [Finset.card_eq_one] at hR1c
  obtain ⟨i₃, rfl⟩ := hR1c
  have hi₃T1 : i₃ ∈ T 1 := hR1T (Finset.mem_singleton_self i₃)
  have hi₃_val : 3 ≤ i₃.val := mem_twoPartPartition_one.mp hi₃T1
  have h3not : i₃ ≠ i₀ ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have hv := congrArg Fin.val h; dsimp [i₀, i₁, i₂] at hv; omega
  let C_4 := C_110.filter fun c ↦ i₃ ∈ supportFinset c
  have hC4_eq : C_4.card = (C_110.filter fun c ↦ {i₃} ⊆ supportFinset c ∩ T 1).card := by
    congr 1; ext c
    simp only [C_4, Finset.mem_filter, Finset.singleton_subset_iff, Finset.mem_inter, hi₃T1,
      and_true]
  rw [card_twoPartPartition_one, Nat.choose_one_right, Nat.choose_one_right, ← hC4_eq] at havgR1
  have hC4_gt : q - 2 < 2 * C_4.card := by
    have hmulq : q * (q - 2) < q * (2 * C_4.card) := by
      calc q * (q - 2) < 6 * C_110.card := hmul6_gt
        _ = 2 * (C_110.card * 3) := by ring
        _ ≤ 2 * (q * C_4.card) := Nat.mul_le_mul_left 2 havgR1
        _ = q * (2 * C_4.card) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmulq
  let R : Finset (Fin (3 + q)) := {i₀, i₁, i₃}
  have hR_card : R.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h3not.2.1.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hi01 h
    · exact h3not.1 h.symm
  have hC4_wt : ∀ c ∈ C_4, (supportFinset c).card = 5 := by
    intro c hc
    have hw := (hC110_mem c (Finset.mem_filter.mp hc).1).2.1
    rw [IsCoordPartition.card_eq_sum_inter (isCoordPartition_twoPartPartition 3 q),
      Fin.sum_univ_two]
    have h0 := hw 0
    have h1 := hw 1
    change (supportFinset c ∩ T 0).card + (supportFinset c ∩ T 1).card = 5
    rw [h0, h1]
    simp
  have hC4_R : ∀ c ∈ C_4, R ⊆ supportFinset c := by
    intro c hc j hj
    have hc11 := (hC110_mem c (Finset.mem_filter.mp hc).1).2.2.2
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact (mem_supportFinset).mpr (by
        rw [hc11.1]; intro h; have hv := congrArg Fin.val h; simp at hv
        have := Nat.mod_eq_of_lt (by omega : 1 < q); omega)
    · exact (mem_supportFinset).mpr (by
        rw [hc11.2]; intro h; have hv := congrArg Fin.val h; simp at hv
        have := Nat.mod_eq_of_lt (by omega : 1 < q); omega)
    · exact (Finset.mem_filter.mp hc).2
  have hi01R : ({i₀, i₁} : Finset (Fin (3 + q))) ⊆ R := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hC4_disj := supportFinset_inter_eq_of_fix_two_and_weight hC₃
    (by omega : 3 + q - (q - 1) + 1 = 5) hi01 (w := 5) (by rw [hR_card])
    (fun c hc ↦ (hC110_mem c (Finset.mem_filter.mp hc).1).1)
    (fun c hc ↦ (hC110_mem c (Finset.mem_filter.mp hc).1).2.2.2)
    hC4_wt hC4_R hi01R
  have hdisj_sdiff : (C_4 : Set (Fin (3 + q) → Fin q)).PairwiseDisjoint
      (fun c ↦ supportFinset c \ R) := by
    intro u hu v hv huv
    change Disjoint (supportFinset u \ R) (supportFinset v \ R)
    rw [Finset.disjoint_left]
    intro i hiu hiv
    rw [Finset.mem_sdiff] at hiu hiv
    exact hiu.2 (hC4_disj u hu v hv huv (Finset.mem_inter.mpr ⟨hiu.1, hiv.1⟩))
  have hsub_pack : C_4.biUnion (fun c ↦ supportFinset c \ R) ⊆
      (Finset.univ : Finset (Fin (3 + q))) \ insert i₂ R := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨c, hc, hci⟩
    rw [Finset.mem_sdiff] at hci
    have hci2 : c i₂ = 0 := (hC110_mem c (Finset.mem_filter.mp hc).1).2.2.1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro him
    rcases Finset.mem_insert.mp him with rfl | hiR
    · exact (mem_supportFinset).mp hci.1 hci2
    · exact hci.2 hiR
  have hi2_not_R : i₂ ∉ R := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hi02 h.symm
    · exact hi12 h.symm
    · exact h3not.2.2 h.symm
  have hpack := Finset.card_le_card hsub_pack
  rw [Finset.card_biUnion hdisj_sdiff,
    Finset.card_sdiff_of_subset (Finset.subset_univ (insert i₂ R)), Finset.card_univ,
    Fintype.card_fin, Finset.card_insert_of_notMem hi2_not_R, hR_card] at hpack
  have hterm : ∀ c ∈ C_4, (supportFinset c \ R).card = 2 := by
    intro c hc; rw [Finset.card_sdiff_of_subset (hC4_R c hc), hC4_wt c hc, hR_card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm] at hpack
  rcases hqeven with ⟨t, rfl⟩
  omega

/-- For every `q ≡ 4 [MOD 6]`, the maximum nonlinear MDS code length for parameter `k = q - 1`
satisfies `InformationTheory.maxMDSLength q (q - 1) ≤ q + 2`. -/
theorem maxMDSLength_sub_one_le_add_two_of_mod_six {q : ℕ} (hqmod : q % 6 = 4) :
    maxMDSLength q (q - 1) ≤ q + 2 := by
  have hq4 : 4 ≤ q := by omega
  have hqeven : Even q := ⟨q / 2, by omega⟩
  have : NeZero q := ⟨by omega⟩
  apply maxMDSLength_le_of_not_exists (by omega)
  rintro ⟨C₀, hC₀⟩
  obtain ⟨C₁, hC₁, h0₁⟩ := hC₀.exists_zero_mem_equiv
  have hn_eq : q + 2 + 1 = 3 + q := by omega
  let eCoord : Fin (3 + q) ≃ Fin (q + 2 + 1) := finCongr hn_eq.symm
  let C := C₁.image (TauCeti.hammingIsometry eCoord (fun _ ↦ Equiv.refl (Fin q)))
  have hC : IsNonlinearMDSCode C (q - 1) := hC₁.image_hammingIsometry _ _
  have h0 : (0 : Fin (3 + q) → Fin q) ∈ C := by
    have hmap0 : TauCeti.hammingIsometry eCoord (fun _ ↦ Equiv.refl (Fin q)) 0 = 0 := by
      ext i; simp
    exact hmap0 ▸ Finset.mem_image_of_mem _ h0₁
  let T := twoPartPartition 3 q
  have hT : IsCoordPartition T := isCoordPartition_twoPartPartition 3 q
  let w := twoWeight 2 3
  have hw_sum : ∑ i : Fin 2, w i = Fintype.card (Fin (3 + q)) - (q - 1) + 1 := by
    rw [sum_twoWeight, Fintype.card_fin]; omega
  have hA : partitionWeightCount C T w =
      (q - 1) * ((3 : ℕ).choose 2 * q.choose 3) := by
    have hpwe := hC.partitionWeightCount_minDist h0 hT w hw_sum
    dsimp only [T, w] at hpwe
    rw [Fintype.card_fin, Fin.prod_univ_two, twoWeight_zero, twoWeight_one,
      card_twoPartPartition_zero, card_twoPartPartition_one] at hpwe
    exact hpwe
  let S := C.filter fun c ↦ ∀ i : Fin 2, (supportFinset c ∩ T i).card = w i
  have hS_card : S.card = (q - 1) * (3 * q.choose 3) := by
    rw [← partitionWeightCount_def C T w, hA]; rfl
  obtain ⟨C₂, hC₂, h0₂, hSj0_ge⟩ := exists_zero_coord_mod_six_subcode hC h0 (S := S) rfl
  let i₀ : Fin (3 + q) := ⟨0, by omega⟩
  let i₁ : Fin (3 + q) := ⟨1, by omega⟩
  let i₂ : Fin (3 + q) := ⟨2, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  let S₂ := C₂.filter fun c ↦
    (∀ i : Fin 2, (supportFinset c ∩ T i).card = w i) ∧ c i₂ = 0
  have hS₂_pos : ∀ c ∈ S₂, c i₀ ≠ 0 ∧ c i₁ ≠ 0 := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    have hcard2 : (supportFinset c ∩ T 0).card = 2 := by
      simpa [w] using hc'.2.1 0
    have hsub : supportFinset c ∩ T 0 ⊆ {i₀, i₁} := by
      intro x hx
      rw [Finset.mem_inter] at hx
      have hxT0 : x.val < 3 := mem_twoPartPartition_zero.mp hx.2
      have hxnot2 : x ≠ i₂ := by
        intro h; subst h; exact (mem_supportFinset).mp hx.1 hc'.2.2
      have hval2 : x.val ≠ 2 := fun h ↦ hxnot2 (Fin.ext h)
      have hx_or : x.val = 0 ∨ x.val = 1 := by omega
      rcases hx_or with h0x | h1x
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0x))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1x)))
    have heq : supportFinset c ∩ T 0 = {i₀, i₁} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair hi01])
    have hs0 := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self i₀ {i₁})).1
    have hs1 :=
      (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁))).1
    exact ⟨(mem_supportFinset).mp hs0, (mem_supportFinset).mp hs1⟩
  obtain ⟨a, b, ha, hb, havg⟩ :=
    exists_pair_nonzero_card_mul_sq_ge (by omega : 2 ≤ q) S₂ i₀ i₁ hS₂_pos
  let P_pred : (Fin (3 + q) → Fin q) → Prop :=
    fun c ↦ (∀ i : Fin 2, (supportFinset c ∩ T i).card = w i) ∧ c i₂ = 0
  have hP_inv : ∀ c (σ : Fin (3 + q) → Fin q ≃ Fin q), (∀ i, σ i 0 = 0) →
      (P_pred (TauCeti.hammingIsometry (Equiv.refl (Fin (3 + q))) σ c) ↔ P_pred c) := by
    intro c σ hσ0
    simp only [P_pred, supportFinset_hammingIsometry σ hσ0, TauCeti.hammingIsometry_apply,
      Equiv.refl_apply]
    exact and_congr_right fun _ ↦ (σ i₂).injective.eq_iff' (hσ0 i₂)
  obtain ⟨C₃, hC₃, _, hC₃_eq⟩ :=
    exists_mds_normalize_pair_one (by omega : 2 ≤ q) hC₂ h0₂ hi01 ha hb P_pred hP_inv
  let C_110 := C₃.filter fun c ↦ P_pred c ∧ c i₀ = 1 ∧ c i₁ = 1
  have hmul6_ge : q * (q - 2) ≤ 6 * C_110.card := by
    have hdesc3 := Nat.descFactorial_eq_factorial_mul_choose q 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero] at hdesc3
    have hf3 : 3! = 6 := by decide
    rw [hf3] at hdesc3
    have hq3_mul : 6 * q.choose 3 = q * (q - 1) * (q - 2) := by
      rw [← hdesc3, Nat.sub_zero]; ring
    have hC110_eq : C_110.card = (S₂.filter fun c ↦ c i₀ = a ∧ c i₁ = b).card := by
      rw [hC₃_eq]; congr 1; ext c; simp only [S₂, P_pred, Finset.mem_filter]; tauto
    have hmul_tot : (q - 1) ^ 2 * (q * (q - 2)) ≤ (q - 1) ^ 2 * (6 * C_110.card) := by
      calc (q - 1) ^ 2 * (q * (q - 2)) = (q - 1) * (6 * q.choose 3) := by rw [hq3_mul]; ring
        _ = 2 * ((q - 1) * (3 * q.choose 3)) := by ring
        _ = 2 * S.card := by rw [hS_card]
        _ ≤ 2 * (3 * S₂.card) := Nat.mul_le_mul_left 2 hSj0_ge
        _ = 6 * S₂.card := by ring
        _ ≤ 6 * ((q - 1) ^ 2 * (S₂.filter fun c ↦ c i₀ = a ∧ c i₁ = b).card) :=
              Nat.mul_le_mul_left 6 havg
        _ = (q - 1) ^ 2 * (6 * C_110.card) := by rw [← hC110_eq]; ring
    exact Nat.le_of_mul_le_mul_left hmul_tot (Nat.pow_pos (by omega))
  have hnot_div : ¬ 6 ∣ q * (q - 2) := by
    intro hdiv
    have hm : (q * (q - 2)) % 6 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hmod_mul : (q * (q - 2)) % 6 = ((q % 6) * ((q - 2) % 6)) % 6 := Nat.mul_mod q (q - 2) 6
    have hq2mod : (q - 2) % 6 = 2 := by omega
    rw [hqmod, hq2mod] at hmod_mul; omega
  have hmul6_gt : q * (q - 2) < 6 * C_110.card := by
    rcases eq_or_lt_of_le hmul6_ge with heq | hlt
    · exact (hnot_div ⟨C_110.card, heq⟩).elim
    · exact hlt
  exact mod_six_packing_contradiction hqeven hq4 hC₃ rfl hmul6_gt

/-! ### Even-alphabet bounds `M_q(q - 2) ≤ q + l` and specializations -/

private lemma two_block_normalize_pair_one {q k w₁ b : ℕ} [NeZero q] (hq : 2 ≤ q)
    {C : Finset (Fin (2 + b) → Fin q)} (hC : IsNonlinearMDSCode C k)
    (h0 : (0 : Fin (2 + b) → Fin q) ∈ C) {M : ℕ}
    (hA : partitionWeightCount C (twoPartPartition 2 b) (twoWeight 2 w₁) =
      (q - 1) * M) :
    ∃ C' : Finset (Fin (2 + b) → Fin q),
      IsNonlinearMDSCode C' k ∧ (0 : Fin (2 + b) → Fin q) ∈ C' ∧
      M ≤ (q - 1) *
        (C'.filter fun c ↦
          (∀ i : Fin 2, (supportFinset c ∩ twoPartPartition 2 b i).card =
            twoWeight 2 w₁ i) ∧
          c ⟨0, by omega⟩ = 1 ∧ c ⟨1, by omega⟩ = 1).card := by
  let T := twoPartPartition 2 b
  let w := twoWeight 2 w₁
  let S := C.filter fun c ↦ ∀ i : Fin 2, (supportFinset c ∩ T i).card = w i
  let i₀ : Fin (2 + b) := ⟨0, by omega⟩
  let i₁ : Fin (2 + b) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hS_pos : ∀ c ∈ S, c i₀ ≠ 0 ∧ c i₁ ≠ 0 := by
    intro c hc
    have hcard2 : (supportFinset c ∩ T 0).card = 2 := by
      simpa [w] using (Finset.mem_filter.mp hc).2 0
    have heq : supportFinset c ∩ T 0 = T 0 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hcard2, card_twoPartPartition_zero])
    have hm0 : i₀ ∈ T 0 := mem_twoPartPartition_zero.mpr (by dsimp [i₀]; omega)
    have hm1 : i₁ ∈ T 0 := mem_twoPartPartition_zero.mpr (by dsimp [i₁]; omega)
    exact ⟨(mem_supportFinset).mp (Finset.mem_inter.mp (heq ▸ hm0)).1,
      (mem_supportFinset).mp (Finset.mem_inter.mp (heq ▸ hm1)).1⟩
  obtain ⟨a, b', ha, hb', havg⟩ := exists_pair_nonzero_card_mul_sq_ge hq S i₀ i₁ hS_pos
  let P_pred : (Fin (2 + b) → Fin q) → Prop :=
    fun c ↦ ∀ i : Fin 2, (supportFinset c ∩ T i).card = w i
  have hP_inv : ∀ c (σ : Fin (2 + b) → Fin q ≃ Fin q), (∀ i, σ i 0 = 0) →
      (P_pred (TauCeti.hammingIsometry (Equiv.refl (Fin (2 + b))) σ c) ↔ P_pred c) := by
    intro c σ hσ0; simp only [P_pred, supportFinset_hammingIsometry σ hσ0]
  obtain ⟨C', hC', h0', hC'_eq⟩ :=
    exists_mds_normalize_pair_one hq hC h0 hi01 ha hb' P_pred hP_inv
  let C_11 := C'.filter fun c ↦ P_pred c ∧ c i₀ = 1 ∧ c i₁ = 1
  have hC11_eq : C_11.card = (S.filter fun c ↦ c i₀ = a ∧ c i₁ = b').card := by
    rw [hC'_eq]; congr 1; ext c; simp only [S, P_pred, Finset.mem_filter, and_assoc]
  have hS_card : S.card = (q - 1) * M := by
    rw [← partitionWeightCount_def C T w]; exact hA
  have hmul : (q - 1) * M ≤ (q - 1) * ((q - 1) * C_11.card) := by
    calc (q - 1) * M = S.card := hS_card.symm
      _ ≤ (q - 1) ^ 2 * (S.filter fun c ↦ c i₀ = a ∧ c i₁ = b').card := havg
      _ = (q - 1) * ((q - 1) * C_11.card) := by rw [← hC11_eq]; ring
  refine ⟨C', hC', h0', Nat.le_of_mul_le_mul_left hmul (by omega)⟩

private lemma maxMDSLength_sub_two_packing_contradiction {q l : ℕ} [NeZero q] (hqeven : Even q)
    (hq4 : 4 ≤ q) (hl : 1 ≤ l)
    {C' : Finset (Fin (2 + (q + l - 1)) → Fin q)}
    (hC' : IsNonlinearMDSCode C' (q - 2))
    {C_11 : Finset (Fin (2 + (q + l - 1)) → Fin q)}
    (hC11_eq : C_11 = C'.filter fun c ↦
      (∀ i : Fin 2,
        (supportFinset c ∩ twoPartPartition 2 (q + l - 1) i).card =
          twoWeight 2 (l + 2) i) ∧
      c ⟨0, by omega⟩ = 1 ∧ c ⟨1, by omega⟩ = 1)
    (hC11_gt : (q + l - 1).choose (l + 2) < (q - 1) * C_11.card) : False := by
  let T := twoPartPartition 2 (q + l - 1)
  let w := twoWeight 2 (l + 2)
  let i₀ : Fin (2 + (q + l - 1)) := ⟨0, by omega⟩
  let i₁ : Fin (2 + (q + l - 1)) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hC11_mem : ∀ c ∈ C_11, c ∈ C' ∧
      (∀ i : Fin 2, (supportFinset c ∩ T i).card = w i) ∧ c i₀ = 1 ∧ c i₁ = 1 := by
    intro c hc
    rw [hC11_eq] at hc
    exact Finset.mem_filter.mp hc
  have hST : ∀ c ∈ C_11, supportFinset c ∩ T 1 ⊆ T 1 := fun _ _ ↦
    Finset.inter_subset_right
  have hScard : ∀ c ∈ C_11, (supportFinset c ∩ T 1).card = l + 2 := fun c hc ↦ by
    simpa [w] using (hC11_mem c hc).2.1 1
  obtain ⟨R₁, hR₁, havgR₁⟩ := exists_subset_card_mul_choose_ge C_11 (T 1)
    (fun c ↦ supportFinset c ∩ T 1) l (l + 2) hST hScard
    (by rw [card_twoPartPartition_one]; omega)
  rw [Finset.mem_powersetCard] at hR₁
  obtain ⟨hR₁T, hR₁card⟩ := hR₁
  let B := C_11.filter fun c ↦ R₁ ⊆ supportFinset c ∩ T 1
  have hB_gt : q - 2 < 2 * B.card := by
    have hid_ch : (q + l - 1).choose (l + 2) * (l + 2).choose l =
        (q + l - 1).choose l * (q - 1).choose 2 := by
      have hmul := Nat.choose_mul (n := q + l - 1) (k := l + 2) (s := l) (by omega)
      rw [show q + l - 1 - l = q - 1 by omega, show l + 2 - l = 2 by omega] at hmul
      exact hmul
    have h2ch2 : 2 * (q - 1).choose 2 = (q - 1) * (q - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (q - 1) 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
        Nat.factorial_two] at hdesc
      rw [← hdesc, Nat.sub_zero, show (q - 1) - 1 = q - 2 by omega]; ring
    have hmul_tot : ((q + l - 1).choose l * (q - 1)) * (q - 2) <
        ((q + l - 1).choose l * (q - 1)) * (2 * B.card) := by
      calc ((q + l - 1).choose l * (q - 1)) * (q - 2)
          = (q + l - 1).choose l * ((q - 1) * (q - 2)) := by ring
        _ = 2 * ((q + l - 1).choose l * (q - 1).choose 2) := by rw [← h2ch2]; ring
        _ = 2 * ((q + l - 1).choose (l + 2) * (l + 2).choose l) := by rw [← hid_ch]
        _ < 2 * ((q - 1) * C_11.card * (l + 2).choose l) := by
              have hpos_ch : 0 < (l + 2).choose l := Nat.choose_pos (by omega)
              nlinarith [hC11_gt]
        _ = 2 * (q - 1) * (C_11.card * (l + 2).choose l) := by ring
        _ ≤ 2 * (q - 1) * ((T 1).card.choose l * B.card) :=
              Nat.mul_le_mul_left (2 * (q - 1)) havgR₁
        _ = ((q + l - 1).choose l * (q - 1)) * (2 * B.card) := by
              rw [card_twoPartPartition_one]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul_tot
  let R : Finset (Fin (2 + (q + l - 1))) := {i₀, i₁} ∪ R₁
  have hdisj_01_R1 : Disjoint ({i₀, i₁} : Finset (Fin (2 + (q + l - 1)))) R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hxR1
    have hx_ge : 2 ≤ x.val := mem_twoPartPartition_one.mp (hR₁T hxR1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> · dsimp [i₀, i₁] at hx_ge; omega
  have hR_card : R.card = l + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_01_R1, Finset.card_pair hi01, hR₁card]; ring
  have hB_wt : ∀ c ∈ B, (supportFinset c).card = l + 4 := by
    intro c hc
    have hw := (hC11_mem c (Finset.mem_filter.mp hc).1).2.1
    rw [IsCoordPartition.card_eq_sum_inter
        (isCoordPartition_twoPartPartition 2 (q + l - 1)),
      Fin.sum_univ_two, hw 0, hw 1]
    dsimp only [w]; rw [twoWeight_zero, twoWeight_one]; ring
  have hB_R : ∀ c ∈ B, R ⊆ supportFinset c := by
    intro c hc x hx
    have h11 := (hC11_mem c (Finset.mem_filter.mp hc).1).2.2
    have hsub1 : R₁ ⊆ supportFinset c ∩ T 1 := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp hx with hx01 | hxR1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx01
      rcases hx01 with rfl | rfl
      · exact (mem_supportFinset).mpr (by
          rw [h11.1]; intro h; have hv := congrArg Fin.val h; simp at hv
          have := Nat.mod_eq_of_lt (by omega : 1 < q); omega)
      · exact (mem_supportFinset).mpr (by
          rw [h11.2]; intro h; have hv := congrArg Fin.val h; simp at hv
          have := Nat.mod_eq_of_lt (by omega : 1 < q); omega)
    · exact (Finset.mem_inter.mp (hsub1 hxR1)).1
  have hB_disj := supportFinset_inter_eq_of_fix_two_and_weight hC'
    (by omega : 2 + (q + l - 1) - (q - 2) + 1 = l + 4) hi01 (w := l + 4)
    (by rw [hR_card]; omega)
    (fun c hc ↦ (hC11_mem c (Finset.mem_filter.mp hc).1).1)
    (fun c hc ↦ (hC11_mem c (Finset.mem_filter.mp hc).1).2.2)
    hB_wt hB_R (fun _ hx ↦ Finset.mem_union_left R₁ hx)
  have hpack := card_mul_sub_le_of_pairwise_disjoint_sdiff B R (l + 4) hB_wt hB_R hB_disj
  rw [hR_card, show l + 4 - (l + 2) = 2 by omega, mul_comm] at hpack
  rcases hqeven with ⟨t, rfl⟩
  omega

/-- For even `q`, `l ≥ 1`, and `(l + 2)! ∤ fallingProduct q l = (q + l - 1) ⋯ (q + 1) q (q - 2)`,
the maximum nonlinear MDS code length for parameter `k = q - 2` satisfies
`InformationTheory.maxMDSLength q (q - 2) ≤ q + l`. -/
theorem maxMDSLength_sub_two_le_add_of_even {q l : ℕ} (hqeven : Even q) (hl : 1 ≤ l)
    (hndvd : ¬ (l + 2)! ∣ fallingProduct q l) :
    maxMDSLength q (q - 2) ≤ q + l := by
  have hq4 : 4 ≤ q := fallingProduct_dvd_false_of_lt_four hqeven hndvd
  have : NeZero q := ⟨by omega⟩
  apply maxMDSLength_le_of_not_exists (by omega)
  rintro ⟨C₀, hC₀⟩
  obtain ⟨C₁, hC₁, h0₁⟩ := hC₀.exists_zero_mem_equiv
  have hn_eq : q + l + 1 = 2 + (q + l - 1) := by omega
  let eCoord : Fin (2 + (q + l - 1)) ≃ Fin (q + l + 1) := finCongr hn_eq.symm
  let C := C₁.image (TauCeti.hammingIsometry eCoord (fun _ ↦ Equiv.refl (Fin q)))
  have hC : IsNonlinearMDSCode C (q - 2) := hC₁.image_hammingIsometry _ _
  have h0 : (0 : Fin (2 + (q + l - 1)) → Fin q) ∈ C := by
    have hmap0 : TauCeti.hammingIsometry eCoord (fun _ ↦ Equiv.refl (Fin q)) 0 = 0 := by
      ext i; simp
    exact hmap0 ▸ Finset.mem_image_of_mem _ h0₁
  let T := twoPartPartition 2 (q + l - 1)
  have hT : IsCoordPartition T := isCoordPartition_twoPartPartition 2 (q + l - 1)
  let w := twoWeight 2 (l + 2)
  have hw_sum : ∑ i : Fin 2, w i = Fintype.card (Fin (2 + (q + l - 1))) - (q - 2) + 1 := by
    rw [sum_twoWeight, Fintype.card_fin]; omega
  have hA : partitionWeightCount C T w = (q - 1) * (q + l - 1).choose (l + 2) := by
    have hpwe := hC.partitionWeightCount_minDist h0 hT w hw_sum
    dsimp only [T, w] at hpwe
    rw [Fintype.card_fin, Fin.prod_univ_two, twoWeight_zero, twoWeight_one,
      card_twoPartPartition_zero, card_twoPartPartition_one, Nat.choose_self, one_mul] at hpwe
    exact hpwe
  obtain ⟨C', hC', _, hC11_ge⟩ := two_block_normalize_pair_one (by omega : 2 ≤ q) hC h0 hA
  let C_11 := C'.filter fun c ↦
    (∀ i : Fin 2, (supportFinset c ∩ T i).card = w i) ∧
      c ⟨0, by omega⟩ = 1 ∧ c ⟨1, by omega⟩ = 1
  have hC11_gt : (q + l - 1).choose (l + 2) < (q - 1) * C_11.card := by
    rcases eq_or_lt_of_le hC11_ge with heq | hlt
    · exfalso
      apply hndvd
      have hid := sub_one_mul_fallingProduct_eq_choose_mul_factorial (by omega : 2 ≤ q) l
      rw [heq] at hid
      have hmul : (q - 1) * fallingProduct q l = (q - 1) * ((l + 2)! * C_11.card) := by
        calc (q - 1) * fallingProduct q l = (q - 1) * C_11.card * (l + 2)! := hid
          _ = (q - 1) * ((l + 2)! * C_11.card) := by ring
      exact ⟨C_11.card, Nat.eq_of_mul_eq_mul_left (by omega) hmul⟩
    · exact hlt
  exact maxMDSLength_sub_two_packing_contradiction hqeven hq4 hl hC' rfl hC11_gt

/-- For every `q ≡ 4 [MOD 6]`, the maximum nonlinear MDS code length for parameter `k = q - 2`
satisfies `InformationTheory.maxMDSLength q (q - 2) ≤ q + 1`. -/
theorem maxMDSLength_sub_two_le_add_one_of_mod_six {q : ℕ} (hqmod : q % 6 = 4) :
    maxMDSLength q (q - 2) ≤ q + 1 := by
  have hqeven : Even q := ⟨q / 2, by omega⟩
  have hndvd : ¬ 3! ∣ fallingProduct q 1 := by
    intro hdiv
    have hfp : fallingProduct q 1 = (q - 2) * q := by rw [fallingProduct_def]; simp
    rw [hfp] at hdiv
    have hf3 : 3! = 6 := by decide
    rw [hf3] at hdiv
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    rw [Nat.mul_mod] at hmod
    have hq2 : (q - 2) % 6 = 2 := by omega
    rw [hq2, hqmod] at hmod
    omega
  exact maxMDSLength_sub_two_le_add_of_even hqeven (l := 1) le_rfl hndvd

/-- For every `q ≡ 6 [MOD 30] ∨ q ≡ 26 [MOD 30]`, the maximum nonlinear MDS code length for
parameter `k = q - 2` satisfies `InformationTheory.maxMDSLength q (q - 2) ≤ q + 3`. -/
theorem maxMDSLength_sub_two_le_add_three_of_mod_thirty {q : ℕ}
    (hqmod : q % 30 = 6 ∨ q % 30 = 26) :
    maxMDSLength q (q - 2) ≤ q + 3 := by
  have hqeven : Even q := ⟨q / 2, by omega⟩
  have hndvd : ¬ 5! ∣ fallingProduct q 3 := by
    intro hdiv
    have h5 : 5 ∣ 5! := by decide
    have h5div : 5 ∣ fallingProduct q 3 := dvd_trans h5 hdiv
    have hfp : fallingProduct q 3 = (q - 2) * q * (q + 1) * (q + 2) := by
      rw [fallingProduct_def]; simp [Finset.prod_range_succ]; ring
    rw [hfp] at h5div
    have hmod := Nat.mod_eq_zero_of_dvd h5div
    have hq5 : q % 5 = 1 := by omega
    have hm1 : (q - 2) % 5 = 4 := by omega
    have hm2 : (q + 1) % 5 = 2 := by omega
    have hm3 : (q + 2) % 5 = 3 := by omega
    rw [Nat.mul_mod ((q - 2) * q * (q + 1)) (q + 2) 5, Nat.mul_mod ((q - 2) * q) (q + 1) 5,
      Nat.mul_mod (q - 2) q 5, hm1, hq5, hm2, hm3] at hmod
    omega
  exact maxMDSLength_sub_two_le_add_of_even hqeven (l := 3) (by omega) hndvd

/-- For every `q ≡ 8 [MOD 42] ∨ q ≡ 36 [MOD 42]`, the maximum nonlinear MDS code length for
parameter `k = q - 2` satisfies `InformationTheory.maxMDSLength q (q - 2) ≤ q + 5`. -/
theorem maxMDSLength_sub_two_le_add_five_of_mod_fortyTwo {q : ℕ}
    (hqmod : q % 42 = 8 ∨ q % 42 = 36) :
    maxMDSLength q (q - 2) ≤ q + 5 := by
  have hqeven : Even q := ⟨q / 2, by omega⟩
  have hndvd : ¬ 7! ∣ fallingProduct q 5 := by
    intro hdiv
    have h7 : 7 ∣ 7! := by decide
    have h7div : 7 ∣ fallingProduct q 5 := dvd_trans h7 hdiv
    have hfp : fallingProduct q 5 = (q - 2) * q * (q + 1) * (q + 2) * (q + 3) * (q + 4) := by
      rw [fallingProduct_def]; simp [Finset.prod_range_succ]; ring
    rw [hfp] at h7div
    have hmod := Nat.mod_eq_zero_of_dvd h7div
    have hq7 : q % 7 = 1 := by omega
    have hm0 : (q - 2) % 7 = 6 := by omega
    have hm1 : (q + 1) % 7 = 2 := by omega
    have hm2 : (q + 2) % 7 = 3 := by omega
    have hm3 : (q + 3) % 7 = 4 := by omega
    have hm4 : (q + 4) % 7 = 5 := by omega
    have hnot5 : 0 < ((q - 2) * q * (q + 1) * (q + 2) * (q + 3) * (q + 4)) % 7 := by
      rw [Nat.mul_mod, Nat.mul_mod ((q - 2) * q * (q + 1) * (q + 2)) (q + 3) 7,
        Nat.mul_mod ((q - 2) * q * (q + 1)) (q + 2) 7,
        Nat.mul_mod ((q - 2) * q) (q + 1) 7,
        Nat.mul_mod (q - 2) q 7, hm0, hq7, hm1, hm2, hm3, hm4]
      decide
    omega
  exact maxMDSLength_sub_two_le_add_of_even hqeven (l := 5) (by omega) hndvd

/-! ### General-dimension even-alphabet bound `M_q(k) ≤ q + k - 3` -/

private lemma maxMDSLength_le_add_sub_three_packing_contradiction {q k : ℕ} [NeZero q]
    (hqeven : Even q) (hq4 : 4 ≤ q) (hk : 4 ≤ k)
    {C' : Finset (Fin (2 + (q + k - 4)) → Fin q)} (hC' : IsNonlinearMDSCode C' k)
    {C_11 : Finset (Fin (2 + (q + k - 4)) → Fin q)}
    (hC11_eq : C_11 = C'.filter fun c ↦
      (∀ i : Fin 2,
        (supportFinset c ∩ twoPartPartition 2 (q + k - 4) i).card = twoWeight 2 (q - 3) i) ∧
      c ⟨0, by omega⟩ = 1 ∧ c ⟨1, by omega⟩ = 1)
    (hC11_gt : (q + k - 4).choose (q - 3) < (q - 1) * C_11.card) : False := by
  let T := twoPartPartition 2 (q + k - 4)
  let i₀ : Fin (2 + (q + k - 4)) := ⟨0, by omega⟩
  let i₁ : Fin (2 + (q + k - 4)) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hC11_mem : ∀ c ∈ C_11, c ∈ C' ∧
      (∀ i : Fin 2, (supportFinset c ∩ T i).card = twoWeight 2 (q - 3) i) ∧
      c i₀ = 1 ∧ c i₁ = 1 := by
    intro c hc
    rw [hC11_eq] at hc
    exact Finset.mem_filter.mp hc
  have hC11_compl_sub : ∀ c ∈ C_11, (supportFinset c)ᶜ ⊆ T 1 := by
    intro c hc x hx
    have hcard2 : (supportFinset c ∩ T 0).card = 2 := by
      simpa using (hC11_mem c hc).2.1 0
    have heq : supportFinset c ∩ T 0 = T 0 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hcard2, card_twoPartPartition_zero])
    by_contra hxT1
    have hxT0 : x ∈ T 0 := by
      simp only [T, mem_twoPartPartition_one, mem_twoPartPartition_zero] at hxT1 ⊢; omega
    exact (Finset.mem_compl.mp hx) (Finset.mem_inter.mp (heq ▸ hxT0)).1
  have hC11_compl_card : ∀ c ∈ C_11, (supportFinset c)ᶜ.card = k - 1 := by
    intro c hc
    have hw := (hC11_mem c hc).2.1
    have hsupp_card : (supportFinset c).card = q - 1 := by
      rw [IsCoordPartition.card_eq_sum_inter
          (isCoordPartition_twoPartPartition 2 (q + k - 4)),
        Fin.sum_univ_two, hw 0, hw 1, twoWeight_zero, twoWeight_one]
      omega
    rw [Finset.card_compl, Fintype.card_fin, hsupp_card]
    omega
  obtain ⟨R, hR, havgR⟩ := exists_subset_card_mul_choose_ge C_11 (T 1)
    (fun c ↦ (supportFinset c)ᶜ) (k - 3) (k - 1) hC11_compl_sub hC11_compl_card
    (by rw [card_twoPartPartition_one]; omega)
  rw [Finset.mem_powersetCard] at hR
  obtain ⟨hRT1, hRcard⟩ := hR
  let B := C_11.filter fun c ↦ R ⊆ (supportFinset c)ᶜ
  have hB_gt : q - 2 < 2 * B.card := by
    have hsym_T1 : (q + k - 4).choose (q - 3) = (q + k - 4).choose (k - 1) := by
      have hsym := Nat.choose_symm (by omega : q - 3 ≤ q + k - 4)
      rw [show q + k - 4 - (q - 3) = k - 1 by omega] at hsym; exact hsym.symm
    have hid_ch : (q + k - 4).choose (k - 1) * (k - 1).choose (k - 3) =
        (q + k - 4).choose (k - 3) * (q - 1).choose 2 := by
      have hmul := Nat.choose_mul (n := q + k - 4) (k := k - 1) (s := k - 3) (by omega)
      rw [show q + k - 4 - (k - 3) = q - 1 by omega, show (k - 1) - (k - 3) = 2 by omega] at hmul
      exact hmul
    have h2ch2 : 2 * (q - 1).choose 2 = (q - 1) * (q - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (q - 1) 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
        Nat.factorial_two] at hdesc
      rw [← hdesc, Nat.sub_zero, show (q - 1) - 1 = q - 2 by omega]; ring
    have hmul_tot : ((q + k - 4).choose (k - 3) * (q - 1)) * (q - 2) <
        ((q + k - 4).choose (k - 3) * (q - 1)) * (2 * B.card) := by
      calc ((q + k - 4).choose (k - 3) * (q - 1)) * (q - 2)
          = (q + k - 4).choose (k - 3) * ((q - 1) * (q - 2)) := by ring
        _ = 2 * ((q + k - 4).choose (k - 3) * (q - 1).choose 2) := by rw [← h2ch2]; ring
        _ = 2 * ((q + k - 4).choose (k - 1) * (k - 1).choose (k - 3)) := by rw [← hid_ch]
        _ = 2 * ((q + k - 4).choose (q - 3) * (k - 1).choose (k - 3)) := by rw [← hsym_T1]
        _ < 2 * ((q - 1) * C_11.card * (k - 1).choose (k - 3)) := by
              have hpos_ch : 0 < (k - 1).choose (k - 3) := Nat.choose_pos (by omega)
              nlinarith [hC11_gt]
        _ = 2 * (q - 1) * (C_11.card * (k - 1).choose (k - 3)) := by ring
        _ ≤ 2 * (q - 1) * ((T 1).card.choose (k - 3) * B.card) :=
              Nat.mul_le_mul_left (2 * (q - 1)) havgR
        _ = ((q + k - 4).choose (k - 3) * (q - 1)) * (2 * B.card) := by
              rw [card_twoPartPartition_one]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul_tot
  have hB_compl_disj := compl_supportFinset_inter_eq_of_fix_two (by omega : 2 ≤ q) hC' hi01 hRcard
    (by omega)
    (fun c hc ↦ (hC11_mem c (Finset.mem_filter.mp hc).1).1)
    (fun c hc ↦ (hC11_mem c (Finset.mem_filter.mp hc).1).2.2)
    (fun c hc ↦ (Finset.mem_filter.mp hc).2)
  have hdisjT0 : ∀ c ∈ B, Disjoint (supportFinset c)ᶜ (T 0) := by
    intro c hc; rw [Finset.disjoint_left]; intro x hcx hx0
    have hsub := hC11_compl_sub c (Finset.mem_filter.mp hc).1 hcx
    have : x.val < 2 ∧ 2 ≤ x.val :=
      ⟨mem_twoPartPartition_zero.mp hx0, mem_twoPartPartition_one.mp hsub⟩
    omega
  have hRT0 : Disjoint R (T 0) := by
    rw [Finset.disjoint_left]; intro x hxR hx0
    have hsub := hRT1 hxR
    have : x.val < 2 ∧ 2 ≤ x.val :=
      ⟨mem_twoPartPartition_zero.mp hx0, mem_twoPartPartition_one.mp hsub⟩
    omega
  have hpack := card_mul_sub_le_of_pairwise_disjoint_compl_sdiff B R (T 0) (k - 1)
    (fun c hc ↦ hC11_compl_card c (Finset.mem_filter.mp hc).1)
    (fun c hc ↦ (Finset.mem_filter.mp hc).2) hdisjT0 hRT0 hB_compl_disj
  rw [card_twoPartPartition_zero, hRcard, show k - 1 - (k - 3) = 2 by omega, mul_comm] at hpack
  rcases hqeven with ⟨t, rfl⟩
  omega

/-- For even `q`, `k ≥ 4`, and `(k - 1)! ∤ fallingProduct q (k - 3) = (q + k - 4) ⋯ q (q - 2)`,
the maximum nonlinear MDS code length satisfies `InformationTheory.maxMDSLength q k ≤ q + k - 3`. -/
theorem maxMDSLength_le_add_sub_three_of_even {q k : ℕ} (hqeven : Even q) (hk : 4 ≤ k)
    (hndvd : ¬ (k - 1)! ∣ fallingProduct q (k - 3)) :
    maxMDSLength q k ≤ q + k - 3 := by
  have hq4 : 4 ≤ q := by
    have hndvd' : ¬ ((k - 3) + 2)! ∣ fallingProduct q (k - 3) := by
      rwa [show k - 3 + 2 = k - 1 by omega]
    exact fallingProduct_dvd_false_of_lt_four hqeven hndvd'
  have : NeZero q := ⟨by omega⟩
  apply maxMDSLength_le_of_not_exists (by omega)
  rintro ⟨C₀, hC₀⟩
  obtain ⟨C₁, hC₁, h0₁⟩ := hC₀.exists_zero_mem_equiv
  have hn_eq : q + k - 3 + 1 = 2 + (q + k - 4) := by omega
  let eCoord : Fin (2 + (q + k - 4)) ≃ Fin (q + k - 3 + 1) := finCongr hn_eq.symm
  let C := C₁.image (TauCeti.hammingIsometry eCoord (fun _ ↦ Equiv.refl (Fin q)))
  have hC : IsNonlinearMDSCode C k := hC₁.image_hammingIsometry _ _
  have h0 : (0 : Fin (2 + (q + k - 4)) → Fin q) ∈ C := by
    have hmap0 : TauCeti.hammingIsometry eCoord (fun _ ↦ Equiv.refl (Fin q)) 0 = 0 := by
      ext i; simp
    exact hmap0 ▸ Finset.mem_image_of_mem _ h0₁
  let T := twoPartPartition 2 (q + k - 4)
  have hT : IsCoordPartition T := isCoordPartition_twoPartPartition 2 (q + k - 4)
  let w := twoWeight 2 (q - 3)
  have hw_sum : ∑ i : Fin 2, w i = Fintype.card (Fin (2 + (q + k - 4))) - k + 1 := by
    rw [sum_twoWeight, Fintype.card_fin]; omega
  have hA : partitionWeightCount C T w = (q - 1) * (q + k - 4).choose (q - 3) := by
    have hpwe := hC.partitionWeightCount_minDist h0 hT w hw_sum
    dsimp only [T, w] at hpwe
    rw [Fintype.card_fin, Fin.prod_univ_two, twoWeight_zero, twoWeight_one,
      card_twoPartPartition_zero, card_twoPartPartition_one, Nat.choose_self, one_mul] at hpwe
    exact hpwe
  obtain ⟨C', hC', _, hC11_ge⟩ := two_block_normalize_pair_one (by omega : 2 ≤ q) hC h0 hA
  let C_11 := C'.filter fun c ↦
    (∀ i : Fin 2, (supportFinset c ∩ T i).card = w i) ∧
      c ⟨0, by omega⟩ = 1 ∧ c ⟨1, by omega⟩ = 1
  have hC11_gt : (q + k - 4).choose (q - 3) < (q - 1) * C_11.card := by
    rcases eq_or_lt_of_le hC11_ge with heq | hlt
    · exfalso
      apply hndvd
      have hid := sub_one_mul_fallingProduct_eq_choose_sub_mul_factorial (by omega : 3 ≤ q)
        (by omega : 3 ≤ k)
      rw [heq] at hid
      have hmul : (q - 1) * fallingProduct q (k - 3) = (q - 1) * ((k - 1)! * C_11.card) := by
        calc (q - 1) * fallingProduct q (k - 3) = (q - 1) * C_11.card * (k - 1)! := hid
          _ = (q - 1) * ((k - 1)! * C_11.card) := by ring
      exact ⟨C_11.card, Nat.eq_of_mul_eq_mul_left (by omega) hmul⟩
    · exact hlt
  exact maxMDSLength_le_add_sub_three_packing_contradiction hqeven hq4 hk hC' rfl hC11_gt

/-- For `q = 36 * (5 * s + 1)` with any `s : ℕ` and `k = 6 ∨ k = 7`, the maximum nonlinear MDS
code length satisfies `InformationTheory.maxMDSLength q k ≤ q + k - 3`. -/
theorem maxMDSLength_le_add_sub_three_of_thirtySix_mul {s k : ℕ} (hk : k = 6 ∨ k = 7) :
    maxMDSLength (36 * (5 * s + 1)) k ≤ 36 * (5 * s + 1) + k - 3 := by
  have hqeven : Even (36 * (5 * s + 1)) := ⟨18 * (5 * s + 1), by ring⟩
  have hq5 : (36 * (5 * s + 1)) % 5 = 1 := by omega
  rcases hk with rfl | rfl
  · have hndvd : ¬ (6 - 1)! ∣ fallingProduct (36 * (5 * s + 1)) (6 - 3) := by
      intro hdiv
      have h5 : 5 ∣ (6 - 1)! := by decide
      have h5div : 5 ∣ fallingProduct (36 * (5 * s + 1)) (6 - 3) := dvd_trans h5 hdiv
      have hfp : fallingProduct (36 * (5 * s + 1)) 3 =
          (36 * (5 * s + 1) - 2) * (36 * (5 * s + 1)) *
            (36 * (5 * s + 1) + 1) * (36 * (5 * s + 1) + 2) := by
        rw [fallingProduct_def]
        simp [Finset.prod_range_succ]
        ring
      have h3 : 6 - 3 = 3 := rfl
      rw [h3, hfp] at h5div
      have hmod := Nat.mod_eq_zero_of_dvd h5div
      have hnot : 0 < ((36 * (5 * s + 1) - 2) * (36 * (5 * s + 1)) *
          (36 * (5 * s + 1) + 1) * (36 * (5 * s + 1) + 2)) % 5 := by
        rw [Nat.mul_mod, Nat.mul_mod ((36 * (5 * s + 1) - 2) * (36 * (5 * s + 1)))
            (36 * (5 * s + 1) + 1) 5,
          Nat.mul_mod (36 * (5 * s + 1) - 2) (36 * (5 * s + 1)) 5]
        have hm0 : (36 * (5 * s + 1) - 2) % 5 = 4 := by omega
        have hm1 : (36 * (5 * s + 1) + 1) % 5 = 2 := by omega
        have hm2 : (36 * (5 * s + 1) + 2) % 5 = 3 := by omega
        rw [hm0, hq5, hm1, hm2]
        decide
      omega
    exact maxMDSLength_le_add_sub_three_of_even hqeven (by omega) hndvd
  · have hndvd : ¬ (7 - 1)! ∣ fallingProduct (36 * (5 * s + 1)) (7 - 3) := by
      intro hdiv
      have h5 : 5 ∣ (7 - 1)! := by decide
      have h5div : 5 ∣ fallingProduct (36 * (5 * s + 1)) (7 - 3) := dvd_trans h5 hdiv
      have hfp : fallingProduct (36 * (5 * s + 1)) 4 =
          (36 * (5 * s + 1) - 2) * (36 * (5 * s + 1)) *
            (36 * (5 * s + 1) + 1) * (36 * (5 * s + 1) + 2) *
            (36 * (5 * s + 1) + 3) := by
        rw [fallingProduct_def]
        simp [Finset.prod_range_succ]
        ring
      have h4 : 7 - 3 = 4 := rfl
      rw [h4, hfp] at h5div
      have hmod := Nat.mod_eq_zero_of_dvd h5div
      have hnot : 0 < ((36 * (5 * s + 1) - 2) * (36 * (5 * s + 1)) *
          (36 * (5 * s + 1) + 1) * (36 * (5 * s + 1) + 2) *
          (36 * (5 * s + 1) + 3)) % 5 := by
        rw [Nat.mul_mod,
          Nat.mul_mod ((36 * (5 * s + 1) - 2) * (36 * (5 * s + 1)) *
            (36 * (5 * s + 1) + 1)) (36 * (5 * s + 1) + 2) 5,
          Nat.mul_mod ((36 * (5 * s + 1) - 2) * (36 * (5 * s + 1)))
            (36 * (5 * s + 1) + 1) 5,
          Nat.mul_mod (36 * (5 * s + 1) - 2) (36 * (5 * s + 1)) 5]
        have hm0 : (36 * (5 * s + 1) - 2) % 5 = 4 := by omega
        have hm1 : (36 * (5 * s + 1) + 1) % 5 = 2 := by omega
        have hm2 : (36 * (5 * s + 1) + 2) % 5 = 3 := by omega
        have hm3 : (36 * (5 * s + 1) + 3) % 5 = 4 := by omega
        rw [hm0, hq5, hm1, hm2, hm3]
        decide
      omega
    exact maxMDSLength_le_add_sub_three_of_even hqeven (by omega) hndvd

/-! ### Intended-domain non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness at `q = 3`: the odd-alphabet hypotheses hold for `q = 3`, giving
`InformationTheory.maxMDSLength 3 2 ≤ 4`, while the single-parity-check code of length `3` over
`ZMod 3` witnesses an explicit `(3, 3^2, 2)` nonlinear MDS code. -/
theorem witness_maxMDSLength_three_two :
    Odd 3 ∧ maxMDSLength 3 (3 - 1) ≤ 3 + 1 ∧
      ∃ C : Finset (Fin 3 → ZMod 3), IsNonlinearMDSCode C 2 := by
  refine ⟨by decide, maxMDSLength_sub_one_le_add_one_of_odd (by decide), ?_⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨C, _, hC⟩ := @isNonlinearMDSCode_singleParityCheckCode_fin_three
    (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance inferInstance
  exact ⟨C, hC⟩

/-- Non-vacuity witness at `q = 4`: the congruence and non-divisibility hypotheses hold jointly at
`q = 4`, yielding `InformationTheory.maxMDSLength 4 3 ≤ 6` and
`InformationTheory.maxMDSLength 4 2 ≤ 5`. -/
theorem witness_thm21_and_cor221_four :
    4 % 6 = 4 ∧ Even 4 ∧ ¬ 3! ∣ fallingProduct 4 1 ∧
      maxMDSLength 4 (4 - 1) ≤ 4 + 2 ∧
      maxMDSLength 4 (4 - 2) ≤ 4 + 1 :=
  ⟨rfl, ⟨2, rfl⟩, by rw [fallingProduct_def]; decide,
    maxMDSLength_sub_one_le_add_two_of_mod_six rfl,
    maxMDSLength_sub_two_le_add_one_of_mod_six rfl⟩

/-- Explicit non-triviality lower bounds at `q = 4`: Reed–Solomon codes of length `4` over
`GaloisField 2 2` (size `4`) give `4 ≤ InformationTheory.maxMDSLength 4 3 ≤ 6` and
`4 ≤ InformationTheory.maxMDSLength 4 2 ≤ 5` (confirming non-degeneracy of
`InformationTheory.maxMDSLength`). -/
theorem witness_reedSolomon_gf4 :
    4 ≤ maxMDSLength 4 2 ∧ maxMDSLength 4 2 ≤ 5 ∧
      4 ≤ maxMDSLength 4 3 ∧ maxMDSLength 4 3 ≤ 6 := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  let e : Fin 4 ≃ GaloisField 2 2 := (Fintype.equivFinOfCardEq hcard).symm
  have hmds2 := TauCeti.isMDS_reedSolomonCode e.injective (k := 2) (by decide)
    (by rw [Fintype.card_fin]; decide)
  have hdim2 := TauCeti.finrank_reedSolomonCode e.injective (k := 2)
    (by rw [Fintype.card_fin]; decide)
  rw [TauCeti.LinearCode.isMDS_iff_isNonlinearMDSCode, hdim2] at hmds2
  obtain ⟨C2, _, hC2⟩ := hmds2
  have hle2 := hC2.length_le_maxMDSLength (by decide)
  rw [Fintype.card_fin, hcard] at hle2
  have hmds3 := TauCeti.isMDS_reedSolomonCode e.injective (k := 3) (by decide)
    (by rw [Fintype.card_fin]; decide)
  have hdim3 := TauCeti.finrank_reedSolomonCode e.injective (k := 3)
    (by rw [Fintype.card_fin]; decide)
  rw [TauCeti.LinearCode.isMDS_iff_isNonlinearMDSCode, hdim3] at hmds3
  obtain ⟨C3, _, hC3⟩ := hmds3
  have hle3 := hC3.length_le_maxMDSLength (by decide)
  rw [Fintype.card_fin, hcard] at hle3
  exact ⟨hle2, maxMDSLength_sub_two_le_add_one_of_mod_six rfl, hle3,
    maxMDSLength_sub_one_le_add_two_of_mod_six rfl⟩

/-- Non-vacuity witness verifying joint satisfiability of the congruence and non-divisibility
hypotheses on concrete intended-domain parameters (`q = 6`, `q = 8`, and `s = 0 ↦ q = 36`,
`k = 6, 7`). -/
theorem witness_corollaries_six_eight_thirtySix :
    ((6 % 30 = 6 ∨ 6 % 30 = 26) ∧ ¬ 5! ∣ fallingProduct 6 3 ∧
      maxMDSLength 6 (6 - 2) ≤ 6 + 3) ∧
    ((8 % 42 = 8 ∨ 8 % 42 = 36) ∧ ¬ 7! ∣ fallingProduct 8 5 ∧
      maxMDSLength 8 (8 - 2) ≤ 8 + 5) ∧
    (¬ (6 - 1)! ∣ fallingProduct (36 * (5 * 0 + 1)) (6 - 3) ∧
      maxMDSLength 36 6 ≤ 39) ∧
    (¬ (7 - 1)! ∣ fallingProduct (36 * (5 * 0 + 1)) (7 - 3) ∧
      maxMDSLength 36 7 ≤ 40) := by
  refine ⟨⟨Or.inl rfl, by rw [fallingProduct_def]; decide,
      maxMDSLength_sub_two_le_add_three_of_mod_thirty (Or.inl rfl)⟩,
    ⟨Or.inl rfl, by rw [fallingProduct_def]; decide,
      maxMDSLength_sub_two_le_add_five_of_mod_fortyTwo (Or.inl rfl)⟩,
    ⟨by rw [fallingProduct_def]; decide, ?_⟩,
    ⟨by rw [fallingProduct_def]; decide, ?_⟩⟩
  · simpa using maxMDSLength_le_add_sub_three_of_thirtySix_mul (s := 0) (Or.inl rfl)
  · simpa using maxMDSLength_le_add_sub_three_of_thirtySix_mul (s := 0) (Or.inr rfl)

end Papers.arxiv_0904_4094
