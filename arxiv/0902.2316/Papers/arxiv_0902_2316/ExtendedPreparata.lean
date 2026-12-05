module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Yu. Mogilnykh, "On weak isometries of
   Preparata codes", arXiv:0902.2316 (v1), https://arxiv.org/abs/0902.2316. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0902_2316.PuncturedPreparata

/-!
# Section 3: Weak Isometry of Preparata Codes

This module formalizes Section 3 of Ivan Yu. Mogilnykh, *"On weak isometries of Preparata codes"*
(`arXiv:0902.2316v1`):

1. **Unique common zero coordinate for weight-6 blocks through $\{r, s, k\}$**
   (`existsUnique_zero_coord_preparata`): for any reduced Preparata code `C` of length `n = 2 ^ m`
   (`Even m`, `4 ≤ m`) and any three pairwise distinct coordinates `r, s, k`, there exists a unique
   fourth coordinate `t` where all weight-`6` codewords of `C` having ones at `r, s, k` have a
   zero.
2. **Lemma 6** (`lemma6_adjWeightShell_counts`): for any codeword `x ∈ C` of a Preparata code `C`
   of weight `i`, any vector in $D_{i,i-2}(x)$, $D_{i,i-4}(x)$, or $D_{i,i-6}(x)$ has `4`, `5`, or
   `6` zero coordinates in $\mathrm{supp}(x)$ and `2`, `1`, or `0` nonzero coordinates outside
   $\mathrm{supp}(x)$, respectively.
3. **Lemma 7** (`lemma7_disjoint_zero_and_one_coords`): distinct codewords `u, v ∈ C` at distance
   `6` from `x` with zeros at pairwise distinct coordinates `r, s, k ∈ supp(x)` share neither zero
   coordinates in `supp(x) \ {r, s, k}` nor one-coordinates outside `supp(x)`.
4. **Lemma 8** (`lemma8_adjWeightShell_bounds`): for any codeword `x ∈ C` of weight `i`,
   $$\binom{i}{3}(i - 4) \le 4 |D_{i,i-2}(x)| + 20 |D_{i,i-4}(x)| + 60 |D_{i,i-6}(x)|
     \le \binom{i}{3}(i - 3).$$
5. **Theorem 3** (`theorem3_minDistGraph_iso_iff_areIsometricCodes`): the minimal distance graphs
   of two Preparata codes are isomorphic if and only if the codes are isometric.
6. **Corollary 3** (`corollary3_areEquivalentCodes_iff_minDistGraph_iso`): for `n ≥ 2 ^ 12`, two
   Preparata codes of length `n` are equivalent if and only if their minimal distance graphs are
   isomorphic, together with a concrete non-vacuity witness at `n = 2 ^ 12 = 4096`.

## Main declarations

- `Papers.«arxiv-0902.2316».existsUnique_zero_coord_preparata`
- `Papers.«arxiv-0902.2316».lemma6_adjWeightShell_counts`
- `Papers.«arxiv-0902.2316».lemma7_disjoint_zero_and_one_coords`
- `Papers.«arxiv-0902.2316».lemma8_adjWeightShell_bounds`
- `Papers.«arxiv-0902.2316».isCodeIsometry_of_isWeakIsometry_preparata`
- `Papers.«arxiv-0902.2316».theorem3_minDistGraph_iso_iff_areIsometricCodes`
- `Papers.«arxiv-0902.2316».isMetricallyRigid_of_isPreparataCode`
- `Papers.«arxiv-0902.2316».corollary3_areEquivalentCodes_iff_minDistGraph_iso`
- `Papers.«arxiv-0902.2316».exists_preparataCode_witness_4096`

## Source correspondence

- `main.tex`, Section 3 (lines 397–446):
  - Lemma 5 (`main.tex` lines 402–405): `lemma5_preparata_weightSix_isTDesign` (in
    `PreparataCode.lean`) and `existsUnique_zero_coord_preparata`.
  - Lemma 6 (`main.tex` lines 407–413): `lemma6_adjWeightShell_counts`.
  - Lemma 7 (`main.tex` lines 417–423): `lemma7_disjoint_zero_and_one_coords`.
  - Lemma 8 (`main.tex` lines 426–434): `lemma8_adjWeightShell_bounds`.
  - Theorem 3 (`main.tex` line 439): `theorem3_minDistGraph_iso_iff_areIsometricCodes`.
  - Corollary 3 (`main.tex` lines 442–445): `corollary3_areEquivalentCodes_iff_minDistGraph_iso`.
-/

public section

namespace Papers.arxiv_0902_2316

open Finset Function SimpleGraph TauCeti PaperLib.InformationTheory.Coding

/-! ### 1. Unique Common Zero Coordinate for Weight-6 Blocks through $\{r, s, k\}$ -/

section UniqueZeroCoordPreparata

variable {n : ℕ}

/-- For every even `m ≥ 4` and `n = 2 ^ m`, we have `16 ≤ n`, `3 ∣ (n - 4)`, and
`0 < (n - 4) / 3`. -/
theorem preparata_length_props {m n : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hn : n = 2 ^ m) :
    16 ≤ n ∧ 3 ∣ (n - 4) ∧ 0 < (n - 4) / 3 := by
  have hn16 : 16 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm4
  have hN : n - 1 = 2 ^ m - 1 := by omega
  rcases punctured_length_props hm hm4 hN with ⟨_, _, hdvd, hpos⟩
  have hsub : n - 4 = n - 1 - 3 := by omega
  exact ⟨hn16, hsub ▸ hdvd, hsub ▸ hpos⟩

/-- In a binary code `C` with pairwise distance at least `6`, any two distinct weight-`6`
support blocks `β₁, β₂ ∈ weightSupportBlocks C 6` intersect in at most `3` coordinates. -/
theorem card_inter_le_three_of_mem_weightSupportBlocks_six {C : Finset (BinaryWord n)}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y)
    {β₁ β₂ : Finset (Fin n)} (hβ₁ : β₁ ∈ weightSupportBlocks C 6)
    (hβ₂ : β₂ ∈ weightSupportBlocks C 6) (hne : β₁ ≠ β₂) :
    #(β₁ ∩ β₂) ≤ 3 := by
  rcases mem_weightSupportBlocks.mp hβ₁ with ⟨u₁, hu₁, rfl⟩
  rcases mem_weightSupportBlocks.mp hβ₂ with ⟨u₂, hu₂, rfl⟩
  rcases mem_weightSubcode.mp hu₁ with ⟨hu₁C, hw₁⟩
  rcases mem_weightSubcode.mp hu₂ with ⟨hu₂C, hw₂⟩
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (h ▸ rfl)
  have hd := hdist u₁ hu₁C u₂ hu₂C hu_ne
  have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter u₁ u₂
  omega

/-- Analogue of Corollary 1 for Preparata codes: let `C` be a reduced Preparata code of length
`n = 2 ^ m` (`Even m`, `4 ≤ m`) and let `r, s, k : Fin n` be three pairwise distinct coordinates
(`r ≠ s`, `r ≠ k`, `s ≠ k`). Then there exists a unique coordinate `t : Fin n` such that every
weight-`6` codeword `u ∈ weightSubcode C 6` with ones at `r`, `s`, and `k`
(`u r = 1 ∧ u s = 1 ∧ u k = 1`) has zero at `t` (`u t = 0`). -/
theorem existsUnique_zero_coord_preparata {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (hred : IsReducedCode C)
    {r s k : Fin n} (hrs : r ≠ s) (hrk : r ≠ k) (hsk : s ≠ k) :
    ∃! t : Fin n, ∀ u ∈ weightSubcode C 6, u r = 1 ∧ u s = 1 ∧ u k = 1 → u t = 0 := by
  have hdes := lemma5_preparata_weightSix_isTDesign hC hred
  rcases isPreparataCode_iff_card_eq.mp hC with ⟨m, hm, hm4, hn, hd, _⟩
  rcases preparata_length_props hm hm4 hn with ⟨hn16, hdvd3, hpos_l⟩
  have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y := by
    intro x hx y hy hxy
    rw [← hd]
    exact Set.hammingMinDist_le hx hy hxy
  let T : Finset (Fin n) := {r, s, k}
  have hT3 : #T = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simp [hrs, hrk]), Finset.card_pair hsk]
  let F := (weightSupportBlocks C 6).filter (T ⊆ ·)
  have hF_card : #F = (n - 4) / 3 := hdes.card_filter_subset_eq hT3
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint (· \ T) := by
    intro β₁ hβ₁ β₂ hβ₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hβ₁ hβ₂
    simp only [Function.onFun]
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hsub : (β₁ \ T) ∩ (β₂ \ T) = (β₁ ∩ β₂) \ T := by ext i; simp; tauto
    rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_inter hβ₁.2 hβ₂.2), hT3]
    have hle := card_inter_le_three_of_mem_weightSupportBlocks_six hdist hβ₁.1 hβ₂.1 hne
    omega
  have hcard_sdiff : ∀ β ∈ F, #(β \ T) = 3 := by
    intro β hβ
    rcases Finset.mem_filter.mp hβ with ⟨hβW, hTβ⟩
    rcases mem_weightSupportBlocks.mp hβW with ⟨u, hu, rfl⟩
    rw [Finset.card_sdiff_of_subset hTβ, card_wordSupport, (mem_weightSubcode.mp hu).2, hT3]
  let U := F.biUnion (· \ T)
  have hU_sub : U ⊆ Finset.univ \ T := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨β, _, hiβ⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hiβ).2⟩
  have hU_card : #U = n - 4 := by
    dsimp [U]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_sdiff, Finset.sum_const,
      smul_eq_mul, hF_card]
    rcases hdvd3 with ⟨q, hq⟩
    omega
  have hrem_card : #((Finset.univ \ T) \ U) = 1 := by
    rw [Finset.card_sdiff_of_subset hU_sub,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
      hT3, hU_card]
    omega
  obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hT_sub_iff : ∀ u : BinaryWord n,
      T ⊆ wordSupport u ↔ u r = 1 ∧ u s = 1 ∧ u k = 1 := by
    intro u
    simp [T, Finset.insert_subset_iff]
  have hmem_rem : ∀ x : Fin n,
      x ∈ (Finset.univ \ T) \ U ↔
        ∀ u ∈ weightSubcode C 6, u r = 1 ∧ u s = 1 ∧ u k = 1 → u x = 0 := by
    intro x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U, Finset.mem_biUnion, not_exists,
      not_and, F, Finset.mem_filter, mem_weightSupportBlocks]
    refine ⟨fun ⟨hxT, hxU⟩ u hu hursk ↦ ?_, fun hall ↦ ⟨?_, ?_⟩⟩
    · rw [← notMem_wordSupport_iff_eq_zero]
      intro hxu
      exact hxU (wordSupport u) ⟨⟨u, hu, rfl⟩, (hT_sub_iff u).mpr hursk⟩ hxu hxT
    · obtain ⟨β, hβF⟩ := Finset.card_pos.mp (by omega : 0 < #F)
      rcases Finset.mem_filter.mp hβF with ⟨hβW, hTβ⟩
      rcases mem_weightSupportBlocks.mp hβW with ⟨u, hu, hsupp⟩
      have hursk : u r = 1 ∧ u s = 1 ∧ u k = 1 := (hT_sub_iff u).mp (hsupp ▸ hTβ)
      have hux0 : u x = 0 := hall u hu hursk
      intro hxT
      have hxu1 : u x = 1 := mem_wordSupport_iff_eq_one.mp (hsupp ▸ hTβ hxT)
      rw [hux0] at hxu1
      exact zero_ne_one hxu1
    · rintro β ⟨⟨u, hu, rfl⟩, hTu⟩ hxu _
      have hux0 := hall u hu ((hT_sub_iff u).mp hTu)
      exact notMem_wordSupport_iff_eq_zero.mpr hux0 hxu
  refine ⟨t, (hmem_rem t).mp (ht_eq ▸ Finset.mem_singleton_self t), fun t' ht' ↦ ?_⟩
  have ht'_mem : t' ∈ (Finset.univ \ T) \ U := (hmem_rem t').mpr ht'
  rw [ht_eq, Finset.mem_singleton] at ht'_mem
  exact ht'_mem

end UniqueZeroCoordPreparata

/-! ### 2. Lemma 6 and Lemma 7 for Preparata Codes -/

section Lemma6AndLemma7

variable {n : ℕ}

/-- **Lemma 6** (`main.tex` line 407): Let `C` be a Preparata code and `x ∈ C` a codeword of weight
`i`. Then:
1. Every `y ∈ adjWeightShell C i (i - 2) x` ($D_{i,i-2}(x)$) has `4` zero coordinates in
   `wordSupport x` (`#(wordSupport x \ wordSupport y) = 4`) and `2` nonzero coordinates outside
   `wordSupport x` (`#(wordSupport y \ wordSupport x) = 2`).
2. Every `y ∈ adjWeightShell C i (i - 4) x` ($D_{i,i-4}(x)$) has `5` zero coordinates in
   `wordSupport x` and `1` nonzero coordinate outside `wordSupport x`.
3. Every `y ∈ adjWeightShell C i (i - 6) x` ($D_{i,i-6}(x)$) has `6` zero coordinates in
   `wordSupport x` and `0` nonzero coordinates outside `wordSupport x`. -/
theorem lemma6_adjWeightShell_counts {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) {i : ℕ} {x : BinaryWord n} :
    (∀ y ∈ adjWeightShell C i (i - 2) x,
      #(wordSupport x \ wordSupport y) = 4 ∧ #(wordSupport y \ wordSupport x) = 2) ∧
    (∀ y ∈ adjWeightShell C i (i - 4) x,
      #(wordSupport x \ wordSupport y) = 5 ∧ #(wordSupport y \ wordSupport x) = 1) ∧
    (∀ y ∈ adjWeightShell C i (i - 6) x,
      #(wordSupport x \ wordSupport y) = 6 ∧ #(wordSupport y \ wordSupport x) = 0) := by
  have hd : (C : Set (BinaryWord n)).hammingMinDist = 6 := hC.hammingMinDist_eq
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩ <;>
    · rcases mem_adjWeightShell.mp hy with ⟨hxi, _, hyj, hxy⟩
      rw [hd] at hxy
      have h1 := card_sdiff_add_card_sdiff_eq_hammingDist x y
      have h2 := hammingNorm_add_card_sdiff_eq x y
      have h3 : #(wordSupport x \ wordSupport y) ≤ i := by
        rw [← hxi, ← card_wordSupport]
        exact Finset.card_le_card Finset.sdiff_subset
      omega

/-- **Lemma 7** (`main.tex` line 417): Let `x : BinaryWord n` be a binary vector, let
`r, s, k ∈ wordSupport x` be pairwise distinct coordinates (`r ≠ s`, `r ≠ k`, `s ≠ k`), and let
`u, v ∈ C` be distinct codewords (`u ≠ v`) of a Preparata code `C` at Hamming distance `6` from `x`
with zeros at `r`, `s`, and `k` (`u r = 0, u s = 0, u k = 0, v r = 0, v s = 0, v k = 0`). Then:
1. `u` and `v` do not share zero coordinates in `wordSupport x \ {r, s, k}`:
   `Disjoint ((wordSupport x \ {r, s, k}) \ wordSupport u)
     ((wordSupport x \ {r, s, k}) \ wordSupport v)`.
2. `u` and `v` do not share coordinates equal to `1` in `Finset.univ \ wordSupport x`:
   `Disjoint (wordSupport u \ wordSupport x) (wordSupport v \ wordSupport x)`. -/
theorem lemma7_disjoint_zero_and_one_coords {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) {x u v : BinaryWord n}
    (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    {r s k : Fin n} (hr : r ∈ wordSupport x) (hs : s ∈ wordSupport x) (hk : k ∈ wordSupport x)
    (hrs : r ≠ s) (hrk : r ≠ k) (hsk : s ≠ k)
    (hur : u r = 0) (hus : u s = 0) (huk : u k = 0)
    (hvr : v r = 0) (hvs : v s = 0) (hvk : v k = 0)
    (hdxu : hammingDist x u = 6) (hdxv : hammingDist x v = 6) :
    Disjoint ((wordSupport x \ {r, s, k}) \ wordSupport u)
        ((wordSupport x \ {r, s, k}) \ wordSupport v) ∧
      Disjoint (wordSupport u \ wordSupport x) (wordSupport v \ wordSupport x) := by
  have hduv : 6 ≤ hammingDist u v := hC.le_hammingDist hu hv huv
  have hwxu : hammingNorm (x + u) = 6 := by
    rw [← hammingDist_eq_hammingNorm_add, hdxu]
  have hwxv : hammingNorm (x + v) = 6 := by
    rw [← hammingDist_eq_hammingNorm_add, hdxv]
  have hdist_add : hammingDist (x + u) (x + v) = hammingDist u v := by
    rw [add_comm x u, add_comm x v, hammingDist_add_right]
  have hinter_le : #(wordSupport (x + u) ∩ wordSupport (x + v)) ≤ 3 := by
    have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter (x + u) (x + v)
    omega
  have hr_inter : r ∈ wordSupport (x + u) ∩ wordSupport (x + v) := by
    rw [Finset.mem_inter, mem_wordSupport_iff_eq_one, mem_wordSupport_iff_eq_one]
    have hxr : x r = 1 := mem_wordSupport_iff_eq_one.mp hr
    exact ⟨by simp [hxr, hur], by simp [hxr, hvr]⟩
  have hs_inter : s ∈ wordSupport (x + u) ∩ wordSupport (x + v) := by
    rw [Finset.mem_inter, mem_wordSupport_iff_eq_one, mem_wordSupport_iff_eq_one]
    have hxs : x s = 1 := mem_wordSupport_iff_eq_one.mp hs
    exact ⟨by simp [hxs, hus], by simp [hxs, hvs]⟩
  have hk_inter : k ∈ wordSupport (x + u) ∩ wordSupport (x + v) := by
    rw [Finset.mem_inter, mem_wordSupport_iff_eq_one, mem_wordSupport_iff_eq_one]
    have hxk : x k = 1 := mem_wordSupport_iff_eq_one.mp hk
    exact ⟨by simp [hxk, huk], by simp [hxk, hvk]⟩
  have hno_fourth : ∀ t : Fin n, t ≠ r → t ≠ s → t ≠ k →
      t ∉ wordSupport (x + u) ∩ wordSupport (x + v) := by
    intro t htr hts htk ht_mem
    have hsub : ({r, s, k, t} : Finset (Fin n)) ⊆ wordSupport (x + u) ∩ wordSupport (x + v) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact hr_inter
      · exact hs_inter
      · exact hk_inter
      · exact ht_mem
    have hcard4 : #({r, s, k, t} : Finset (Fin n)) = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hrs, hrk, htr.symm]),
        Finset.card_insert_of_notMem (by simp [hsk, hts.symm]),
        Finset.card_pair htk.symm]
    have hle := Finset.card_le_card hsub
    omega
  refine ⟨Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_,
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_⟩
  · rcases Finset.mem_sdiff.mp ht1 with ⟨htx_rsk, htu⟩
    rcases Finset.mem_sdiff.mp ht2 with ⟨_, htv⟩
    rcases Finset.mem_sdiff.mp htx_rsk with ⟨htx, htrsk⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htrsk
    have hxt1 : x t = 1 := mem_wordSupport_iff_eq_one.mp htx
    have hut0 : u t = 0 := notMem_wordSupport_iff_eq_zero.mp htu
    have hvt0 : v t = 0 := notMem_wordSupport_iff_eq_zero.mp htv
    apply hno_fourth t htrsk.1 htrsk.2.1 htrsk.2.2
    rw [Finset.mem_inter, mem_wordSupport_iff_eq_one, mem_wordSupport_iff_eq_one]
    exact ⟨by simp [hxt1, hut0], by simp [hxt1, hvt0]⟩
  · rcases Finset.mem_sdiff.mp ht1 with ⟨htu, htx⟩
    rcases Finset.mem_sdiff.mp ht2 with ⟨htv, _⟩
    have htr : t ≠ r := fun h ↦ htx (h ▸ hr)
    have hts : t ≠ s := fun h ↦ htx (h ▸ hs)
    have htk : t ≠ k := fun h ↦ htx (h ▸ hk)
    have hxt0 : x t = 0 := notMem_wordSupport_iff_eq_zero.mp htx
    have hut1 : u t = 1 := mem_wordSupport_iff_eq_one.mp htu
    have hvt1 : v t = 1 := mem_wordSupport_iff_eq_one.mp htv
    apply hno_fourth t htr hts htk
    rw [Finset.mem_inter, mem_wordSupport_iff_eq_one, mem_wordSupport_iff_eq_one]
    exact ⟨by simp [hxt0, hut1], by simp [hxt0, hvt1]⟩

end Lemma6AndLemma7

/-! ### 3. Lemma 8: Linear Combination Bounds on $|D_{i,i-2}(x)|, |D_{i,i-4}(x)|, |D_{i,i-6}(x)|$ -/

section Lemma8

variable {n : ℕ}

private lemma sum_powersetCard_three_sdiff_card {α : Type*} [DecidableEq α] (Z : Finset α) :
    (∑ T ∈ Z.powersetCard 3, #(Z \ T)) = (#Z).choose 3 * (#Z - 3) := by
  have h1 : ∀ T ∈ Z.powersetCard 3, #(Z \ T) = #Z - 3 := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTZ, hT3⟩
    rw [Finset.card_sdiff_of_subset hTZ, hT3]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- **Lemma 8** (`main.tex` line 426): Let `x ∈ C` be an arbitrary codeword of weight `i`
(`hammingNorm x = i`) from a Preparata code `C`. Then:
$$\binom{i}{3}(i - 4) \le 4 |D_{i,i-2}(x)| + 20 |D_{i,i-4}(x)| + 60 |D_{i,i-6}(x)|
  \le \binom{i}{3}(i - 3).$$ -/
theorem lemma8_adjWeightShell_bounds {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) {x : BinaryWord n} (hx : x ∈ C)
    {i : ℕ} (hxi : hammingNorm x = i) :
    i.choose 3 * (i - 4) ≤
        4 * #(adjWeightShell C i (i - 2) x) +
          20 * #(adjWeightShell C i (i - 4) x) +
          60 * #(adjWeightShell C i (i - 6) x) ∧
      4 * #(adjWeightShell C i (i - 2) x) +
          20 * #(adjWeightShell C i (i - 4) x) +
          60 * #(adjWeightShell C i (i - 6) x) ≤
        i.choose 3 * (i - 3) := by
  let Cx := C.image (· + x)
  have hCx : IsPreparataCode Cx := hC.translate x
  have hredCx : IsReducedCode Cx :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨x, hx, binaryWord_add_self x⟩)
  rcases isPreparataCode_iff_card_eq.mp hC with ⟨m, hm, hm4, hn, hdC, _⟩
  rcases preparata_length_props hm hm4 hn with ⟨hn16, hdvd3, hpos_l⟩
  have hdistCx : ∀ u ∈ Cx, ∀ v ∈ Cx, u ≠ v → 6 ≤ hammingDist u v := fun _ hu _ hv huv ↦
    hCx.le_hammingDist hu hv huv
  have hdesCx := lemma5_preparata_weightSix_isTDesign hCx hredCx
  let S := wordSupport x
  have hS_card : #S = i := by rw [card_wordSupport, hxi]
  let N6 := C.filter fun y ↦ hammingDist x y = 6
  let Z : BinaryWord n → Finset (Fin n) := fun y ↦ S \ wordSupport y
  have hZ_eq_inter : ∀ y : BinaryWord n, Z y = S ∩ wordSupport (y + x) := by
    intro y
    ext j
    simp only [Z, S, Finset.mem_sdiff, Finset.mem_inter, mem_wordSupport_iff_eq_one, Pi.add_apply]
    generalize x j = a, y j = b
    revert a b
    decide
  have hper_T : ∀ T ∈ S.powersetCard 3,
      i - 4 ≤ ∑ y ∈ N6 with T ⊆ Z y, #(Z y \ T) ∧
        (∑ y ∈ N6 with T ⊆ Z y, #(Z y \ T)) ≤ i - 3 := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hT3⟩
    have hdisj_Z : ((N6.filter (fun y ↦ T ⊆ Z y)) : Set (BinaryWord n)).PairwiseDisjoint
        (fun y ↦ Z y \ T) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      rcases Finset.mem_filter.mp hu.1 with ⟨huC, hdxu⟩
      rcases Finset.mem_filter.mp hv.1 with ⟨hvC, hdxv⟩
      rcases Finset.card_eq_three.mp hT3 with ⟨r, s, k, hrs, hrk, hsk, rfl⟩
      have hrS : r ∈ S := hTS (by simp)
      have hsS : s ∈ S := hTS (by simp)
      have hkS : k ∈ S := hTS (by simp)
      have hur : u r = 0 :=
        notMem_wordSupport_iff_eq_zero.mp (Finset.mem_sdiff.mp (hu.2 (by simp))).2
      have hus : u s = 0 :=
        notMem_wordSupport_iff_eq_zero.mp (Finset.mem_sdiff.mp (hu.2 (by simp))).2
      have huk : u k = 0 :=
        notMem_wordSupport_iff_eq_zero.mp (Finset.mem_sdiff.mp (hu.2 (by simp))).2
      have hvr : v r = 0 :=
        notMem_wordSupport_iff_eq_zero.mp (Finset.mem_sdiff.mp (hv.2 (by simp))).2
      have hvs : v s = 0 :=
        notMem_wordSupport_iff_eq_zero.mp (Finset.mem_sdiff.mp (hv.2 (by simp))).2
      have hvk : v k = 0 :=
        notMem_wordSupport_iff_eq_zero.mp (Finset.mem_sdiff.mp (hv.2 (by simp))).2
      simp only [Function.onFun]
      have h1 := (lemma7_disjoint_zero_and_one_coords hC huC hvC huv hrS hsS hkS hrs hrk hsk
        hur hus huk hvr hvs hvk hdxu hdxv).1
      have hrew : ∀ w : BinaryWord n,
          (wordSupport x \ {r, s, k}) \ wordSupport w = Z w \ {r, s, k} := by
        intro w; ext j; simp [Z, S]; tauto
      rwa [← hrew u, ← hrew v]
    let U_Z := (N6.filter (fun y ↦ T ⊆ Z y)).biUnion (fun y ↦ Z y \ T)
    have hUZ_card : #U_Z = ∑ y ∈ N6 with T ⊆ Z y, #(Z y \ T) :=
      Finset.card_biUnion hdisj_Z
    have hUZ_sub : U_Z ⊆ S \ T := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨y, _, hjy⟩
      rcases Finset.mem_sdiff.mp hjy with ⟨hjZ, hjT⟩
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hjZ).1, hjT⟩
    have hST_card : #(S \ T) = i - 3 := by
      rw [Finset.card_sdiff_of_subset hTS, hS_card, hT3]
    have hub : (∑ y ∈ N6 with T ⊆ Z y, #(Z y \ T)) ≤ i - 3 := by
      rw [← hUZ_card, ← hST_card]
      exact Finset.card_le_card hUZ_sub
    rcases Finset.card_eq_three.mp hT3 with ⟨r, s, k, hrs, hrk, hsk, hT_triple⟩
    obtain ⟨t₀, ht₀, _⟩ := existsUnique_zero_coord_preparata hCx hredCx hrs hrk hsk
    have hST_diff_sub : (S \ T) \ U_Z ⊆ {t₀} := by
      intro j hj
      rcases Finset.mem_sdiff.mp hj with ⟨hjST, hjUZ⟩
      rcases Finset.mem_sdiff.mp hjST with ⟨hjS, hjT⟩
      rw [Finset.mem_singleton]
      by_contra hjt₀
      have hF_pos : 0 < #((weightSupportBlocks Cx 6).filter (T ⊆ ·)) := by
        have := hdesCx.card_filter_subset_eq hT3
        omega
      obtain ⟨β, hβF⟩ := Finset.card_pos.mp hF_pos
      have hcov : ∃ y ∈ N6.filter (fun y ↦ T ⊆ Z y), j ∈ Z y \ T := by
        let F := (weightSupportBlocks Cx 6).filter (T ⊆ ·)
        have hF_card : #F = (n - 4) / 3 := hdesCx.card_filter_subset_eq hT3
        have hdisjF : (F : Set (Finset (Fin n))).PairwiseDisjoint (· \ T) := by
          intro β₁ hβ₁ β₂ hβ₂ hne
          rw [Finset.mem_coe, Finset.mem_filter] at hβ₁ hβ₂
          simp only [Function.onFun]
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
          have hsub : (β₁ \ T) ∩ (β₂ \ T) = (β₁ ∩ β₂) \ T := by ext a; simp; tauto
          rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_inter hβ₁.2 hβ₂.2), hT3]
          have hle := card_inter_le_three_of_mem_weightSupportBlocks_six hdistCx hβ₁.1 hβ₂.1 hne
          omega
        have hcardF3 : ∀ γ ∈ F, #(γ \ T) = 3 := by
          intro γ hγ
          rcases Finset.mem_filter.mp hγ with ⟨hγW, hTγ⟩
          rcases mem_weightSupportBlocks.mp hγW with ⟨u, hu, rfl⟩
          rw [Finset.card_sdiff_of_subset hTγ, card_wordSupport, (mem_weightSubcode.mp hu).2, hT3]
        let UF := F.biUnion (· \ T)
        have ht₀_not_UF : t₀ ∉ UF := by
          simp only [UF, Finset.mem_biUnion, F, Finset.mem_filter, mem_weightSupportBlocks,
            not_exists, not_and]
          rintro γ ⟨⟨w, hw, rfl⟩, hTw⟩ hswt₀
          rcases Finset.mem_sdiff.mp hswt₀ with ⟨ht₀w, _⟩
          rw [hT_triple, Finset.insert_subset_iff, Finset.insert_subset_iff,
            Finset.singleton_subset_iff] at hTw
          have h0 := ht₀ w hw ⟨mem_wordSupport_iff_eq_one.mp hTw.1,
            mem_wordSupport_iff_eq_one.mp hTw.2.1, mem_wordSupport_iff_eq_one.mp hTw.2.2⟩
          exact notMem_wordSupport_iff_eq_zero.mpr h0 ht₀w
        have ht₀_not_T : t₀ ∉ T := by
          rcases Finset.mem_filter.mp hβF with ⟨hβW, hTβ⟩
          rcases mem_weightSupportBlocks.mp hβW with ⟨w, hw, hsupp⟩
          have hTw : T ⊆ wordSupport w := hsupp ▸ hTβ
          rw [hT_triple, Finset.insert_subset_iff, Finset.insert_subset_iff,
            Finset.singleton_subset_iff] at hTw
          have h0 := ht₀ w hw ⟨mem_wordSupport_iff_eq_one.mp hTw.1,
            mem_wordSupport_iff_eq_one.mp hTw.2.1, mem_wordSupport_iff_eq_one.mp hTw.2.2⟩
          intro ht₀T
          apply notMem_wordSupport_iff_eq_zero.mpr h0
          rw [hsupp]
          exact hTβ ht₀T
        have hUF_sub : UF ⊆ (Finset.univ \ T).erase t₀ := by
          intro a ha
          refine Finset.mem_erase.mpr ⟨fun hat₀ ↦ ht₀_not_UF (hat₀ ▸ ha), ?_⟩
          rcases Finset.mem_biUnion.mp ha with ⟨γ, _, haγ⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp haγ).2⟩
        have hUF_card : #UF = #((Finset.univ \ T).erase t₀) := by
          have h1 : #UF = n - 4 := by
            dsimp [UF]
            rw [Finset.card_biUnion hdisjF, Finset.sum_congr rfl hcardF3, Finset.sum_const,
              smul_eq_mul, hF_card]
            rcases hdvd3 with ⟨q, hq⟩
            omega
          have ht₀_mem : t₀ ∈ Finset.univ \ T :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ t₀, ht₀_not_T⟩
          rw [h1, Finset.card_erase_of_mem ht₀_mem,
            Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
            Fintype.card_fin, hT3]
          omega
        have hUF_eq : UF = (Finset.univ \ T).erase t₀ :=
          Finset.eq_of_subset_of_card_le hUF_sub (Nat.le_of_eq hUF_card.symm)
        have hj_UF : j ∈ UF := by
          rw [hUF_eq]
          exact Finset.mem_erase.mpr ⟨hjt₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjT⟩⟩
        rcases Finset.mem_biUnion.mp hj_UF with ⟨γ, hγF, hjγT⟩
        rcases Finset.mem_filter.mp hγF with ⟨hγW, hTγ⟩
        rcases mem_weightSupportBlocks.mp hγW with ⟨w, hwW, rfl⟩
        rcases mem_weightSubcode.mp hwW with ⟨hwCx, hww6⟩
        rcases Finset.mem_image.mp hwCx with ⟨y, hyC, rfl⟩
        have hdy : hammingDist x y = 6 := by
          rw [hammingDist_comm, hammingDist_eq_hammingNorm_add, hww6]
        have hyN6 : y ∈ N6 := Finset.mem_filter.mpr ⟨hyC, hdy⟩
        have hTZy : T ⊆ Z y := by
          rw [hZ_eq_inter]
          exact Finset.subset_inter hTS hTγ
        refine ⟨y, Finset.mem_filter.mpr ⟨hyN6, hTZy⟩, ?_⟩
        rw [hZ_eq_inter]
        rcases Finset.mem_sdiff.mp hjγT with ⟨hjw, hjT'⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hjS, hjw⟩, hjT'⟩
      rcases hcov with ⟨y, hyF, hjZy⟩
      exact hjUZ (Finset.mem_biUnion.mpr ⟨y, hyF, hjZy⟩)
    have hdiff_le1 : #((S \ T) \ U_Z) ≤ 1 :=
      (Finset.card_le_card hST_diff_sub).trans (by simp)
    rw [Finset.card_sdiff_of_subset hUZ_sub, hST_card, hUZ_card] at hdiff_le1
    exact ⟨by omega, hub⟩
  have hsum_T_eq :
      (∑ T ∈ S.powersetCard 3, ∑ y ∈ N6 with T ⊆ Z y, #(Z y \ T)) =
        4 * #(adjWeightShell C i (i - 2) x) +
          20 * #(adjWeightShell C i (i - 4) x) +
          60 * #(adjWeightShell C i (i - 6) x) := by
    have hswap :
        (∑ T ∈ S.powersetCard 3, ∑ y ∈ N6 with T ⊆ Z y, #(Z y \ T)) =
          ∑ y ∈ N6, ∑ T ∈ (Z y).powersetCard 3, #(Z y \ T) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hpow_eq : (S.powersetCard 3).filter (fun T ↦ T ⊆ Z y) = (Z y).powersetCard 3 := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        have hZS : Z y ⊆ S := Finset.sdiff_subset
        exact ⟨fun ⟨⟨_, hT3⟩, hTZ⟩ ↦ ⟨hTZ, hT3⟩, fun ⟨hTZ, hT3⟩ ↦ ⟨⟨hTZ.trans hZS, hT3⟩, hTZ⟩⟩
      rw [← Finset.sum_filter, hpow_eq]
    rw [hswap]
    simp_rw [sum_powersetCard_three_sdiff_card]
    have hsplit : ∀ y ∈ N6,
        (#(Z y)).choose 3 * (#(Z y) - 3) =
          (if y ∈ adjWeightShell C i (i - 2) x then 4 else 0) +
            (if y ∈ adjWeightShell C i (i - 4) x then 20 else 0) +
            (if y ∈ adjWeightShell C i (i - 6) x then 60 else 0) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyC, hdy⟩
      have h1 := card_sdiff_add_card_sdiff_eq_hammingDist x y
      have h2 := hammingNorm_add_card_sdiff_eq x y
      change #(Z y) + #(wordSupport y \ wordSupport x) = hammingDist x y at h1
      change hammingNorm y + #(Z y) = hammingNorm x + #(wordSupport y \ wordSupport x) at h2
      have hZ_le_i : #(Z y) ≤ i := by
        rw [← hS_card]; exact Finset.card_le_card Finset.sdiff_subset
      have hZ_le6 : #(Z y) ≤ 6 := by omega
      have hmem2 : y ∈ adjWeightShell C i (i - 2) x ↔ #(Z y) = 4 := by
        rw [mem_adjWeightShell, hdC]
        refine ⟨fun ⟨_, _, hyw, _⟩ ↦ by omega, fun hZ4 ↦ ⟨hxi, hyC, by omega, hdy⟩⟩
      have hmem4 : y ∈ adjWeightShell C i (i - 4) x ↔ #(Z y) = 5 := by
        rw [mem_adjWeightShell, hdC]
        refine ⟨fun ⟨_, _, hyw, _⟩ ↦ by omega, fun hZ5 ↦ ⟨hxi, hyC, by omega, hdy⟩⟩
      have hmem6 : y ∈ adjWeightShell C i (i - 6) x ↔ #(Z y) = 6 := by
        rw [mem_adjWeightShell, hdC]
        refine ⟨fun ⟨_, _, hyw, _⟩ ↦ by omega, fun hZ6 ↦ ⟨hxi, hyC, by omega, hdy⟩⟩
      simp only [hmem2, hmem4, hmem6]
      rcases (by omega : #(Z y) = 0 ∨ #(Z y) = 1 ∨ #(Z y) = 2 ∨ #(Z y) = 3 ∨
          #(Z y) = 4 ∨ #(Z y) = 5 ∨ #(Z y) = 6) with h | h | h | h | h | h | h <;>
        · rw [h]; decide
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum_shell : ∀ (j c : ℕ),
        (∑ y ∈ N6, if y ∈ adjWeightShell C i j x then c else 0) =
          c * #(adjWeightShell C i j x) := by
      intro j c
      rw [← Finset.sum_filter]
      have hsub : N6.filter (fun y ↦ y ∈ adjWeightShell C i j x) = adjWeightShell C i j x := by
        ext y
        simp only [Finset.mem_filter, N6, mem_adjWeightShell, hdC]
        tauto
      rw [hsub, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum_shell (i - 2) 4, hsum_shell (i - 4) 20, hsum_shell (i - 6) 60]
  have hlb := Finset.sum_le_sum fun T hT ↦ (hper_T T hT).1
  have hub := Finset.sum_le_sum fun T hT ↦ (hper_T T hT).2
  simp only [Finset.sum_const, Finset.card_powersetCard, hS_card,
    smul_eq_mul, hsum_T_eq] at hlb hub
  exact ⟨hlb, hub⟩

end Lemma8

/-! ### 4. Constant-Weight Bound $A(12, 6, 6) \le 30$ and Theorem 3 -/

section Theorem3

variable {n : ℕ}

/-- Constant-weight code bound $A(12, 6, 6) \le 30$: any family `B` of `6`-element subsets of a
`12`-element set `S` with pairwise intersection at most `3` has `#B ≤ 30`. -/
theorem card_le_thirty_of_weight_six_in_twelve {α : Type*} [DecidableEq α]
    {S : Finset α} {B : Finset (Finset α)} (hS : #S = 12)
    (hBS : ∀ β ∈ B, β ⊆ S ∧ #β = 6)
    (hinter : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → #(β₁ ∩ β₂) ≤ 3) :
    #B ≤ 30 := by
  have h3 : ∀ T₃ ⊆ S, #T₃ = 3 → #(B.filter (T₃ ⊆ ·)) ≤ 3 := by
    intro T₃ hT₃S hT₃
    have := card_filter_subset_le_of_inter_le hBS hinter hT₃S hT₃
    omega
  have h2 : ∀ T₂ ⊆ S, #T₂ = 2 → #(B.filter (T₂ ⊆ ·)) ≤ 7 := by
    intro T₂ hT₂S hT₂
    have := card_filter_subset_le_of_succ hBS h3 hT₂S hT₂
    omega
  have h1 : ∀ T₁ ⊆ S, #T₁ = 1 → #(B.filter (T₁ ⊆ ·)) ≤ 15 := by
    intro T₁ hT₁S hT₁
    have := card_filter_subset_le_of_succ hBS h2 hT₁S hT₁
    omega
  have h0 := card_filter_subset_le_of_succ hBS h1 (Finset.empty_subset S) Finset.card_empty
  have hfilter_empty : B.filter (∅ ⊆ ·) = B := by ext β; simp
  rw [hfilter_empty] at h0
  omega

/-- Every nonzero codeword `x ∈ C` of a reduced Preparata code `C` has weight `≥ 6` and has a
$6$-adjacent neighbor `y ∈ C` of strictly smaller weight (`hammingNorm y < hammingNorm x`). -/
theorem exists_smaller_weight_neighbor_preparata {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (hred : IsReducedCode C)
    {x : BinaryWord n} (hx : x ∈ C) (hx0 : x ≠ 0) :
    6 ≤ hammingNorm x ∧
      ∃ y ∈ C, hammingDist x y = 6 ∧ hammingNorm y < hammingNorm x := by
  have hdC : (C : Set (BinaryWord n)).hammingMinDist = 6 := hC.hammingMinDist_eq
  have hwx6 : 6 ≤ hammingNorm x := by
    rw [← hammingDist_zero_left]
    exact hC.le_hammingDist (isReducedCode_iff.mp hred) hx hx0.symm
  have hlb := (lemma8_adjWeightShell_bounds hC hx rfl).1
  have hchoose_pos : 0 < (hammingNorm x).choose 3 := Nat.choose_pos (by omega : 3 ≤ hammingNorm x)
  have hpos_prod : 0 < (hammingNorm x).choose 3 * (hammingNorm x - 4) :=
    Nat.mul_pos hchoose_pos (by omega)
  have hcard_pos : 0 < #(adjWeightShell C (hammingNorm x) (hammingNorm x - 2) x) ∨
      0 < #(adjWeightShell C (hammingNorm x) (hammingNorm x - 4) x) ∨
      0 < #(adjWeightShell C (hammingNorm x) (hammingNorm x - 6) x) := by
    omega
  refine ⟨hwx6, ?_⟩
  rcases hcard_pos with hpos | hpos | hpos <;>
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      rcases mem_adjWeightShell.mp hy with ⟨_, hyC, hyw, hdy⟩
      rw [hdC] at hdy
      exact ⟨y, hyC, hdy, by omega⟩

/-- Every codeword `x ∈ C` of a reduced Preparata code `C` has even Hamming weight. -/
theorem even_hammingNorm_of_isPreparataCode {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (hred : IsReducedCode C)
    {x : BinaryWord n} (hx : x ∈ C) :
    Even (hammingNorm x) := by
  suffices ∀ k : ℕ, ∀ u ∈ C, hammingNorm u = k → Even (hammingNorm u) by
    exact this (hammingNorm x) x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu huk
    by_cases hu0 : u = 0
    · rw [hu0, hammingNorm_zero]
      exact Even.zero
    · obtain ⟨_, y, hyC, hduy, hy_lt⟩ :=
        exists_smaller_weight_neighbor_preparata hC hred hu hu0
      have hy_even := ih (hammingNorm y) (huk ▸ hy_lt) y hyC rfl
      have hpar := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter u y
      rw [hduy] at hpar
      have heven_sum : Even (hammingNorm u + hammingNorm y) :=
        ⟨3 + #(wordSupport u ∩ wordSupport y), by omega⟩
      rwa [Nat.even_add, iff_true_right hy_even] at heven_sum

/-- Every weak isometry `J : C₁ → C₂` between Preparata codes is injective. -/
theorem injective_of_isWeakIsometry_preparata
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁)
    {J : C₁ → C₂} (hJ : IsWeakIsometry C₁ C₂ J) :
    Function.Injective J := by
  intro x y hJxy
  by_contra hne
  let C₁' := C₁.image (· + x.1)
  have hC₁' : IsPreparataCode C₁' := hC₁.translate x.1
  have hred₁' : IsReducedCode C₁' :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨x.1, x.2, binaryWord_add_self x.1⟩)
  let y' : BinaryWord n := y.1 + x.1
  have hy'P : y' ∈ C₁' := Finset.mem_image_of_mem _ y.2
  have hy'0 : y' ≠ 0 := by
    intro h0
    apply hne
    ext1
    have := congrArg (· + x.1) h0
    simpa [y', add_assoc, eq_comm] using this
  let i : ℕ := hammingNorm y'
  have hi6 : 6 ≤ i := by
    simpa [i, hammingDist_zero_left] using
      hC₁'.le_hammingDist (isReducedCode_iff.mp hred₁') hy'P hy'0.symm
  have hdes := lemma5_preparata_weightSix_isTDesign hC₁' hred₁'
  rcases hC₁'.exists_params with ⟨m, hm, hm4, hn⟩
  rcases preparata_length_props hm hm4 hn with ⟨hn16, hdvd3, _⟩
  have hcard_blocks := hdes.card_mul_choose_eq
  rw [card_weightSupportBlocks] at hcard_blocks
  have hchoose6 : (6 : ℕ).choose 3 = 20 := by decide
  rw [hchoose6] at hcard_blocks
  have h6n : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have hch3 : n.choose 3 = n * (n - 1) * (n - 2) / 6 := by
      rw [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
        Nat.descFactorial_succ, Nat.descFactorial_one]
      have : Nat.factorial 3 = 6 := by decide
      rw [this]
      ring_nf
    have hdvd6 : 6 ∣ n * (n - 1) * (n - 2) := by
      have : Nat.factorial 3 ∣ n.descFactorial 3 := Nat.factorial_dvd_descFactorial n 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at this
      have hf : Nat.factorial 3 = 6 := by decide
      rw [hf] at this
      convert this using 1
      ring
    rw [hch3]
    exact Nat.mul_div_cancel' hdvd6
  have hb_ge112 : 112 ≤ #(weightSubcode C₁' 6) := by
    have hmul : 360 * #(weightSubcode C₁' 6) = (n - 4) * (n * (n - 1) * (n - 2)) := by
      calc
        360 * #(weightSubcode C₁' 6) = 3 * (6 * (#(weightSubcode C₁' 6) * 20)) := by ring
        _ = 3 * (6 * ((n - 4) / 3 * n.choose 3)) := by rw [hcard_blocks]
        _ = 3 * ((n - 4) / 3) * (6 * n.choose 3) := by ring
        _ = (n - 4) * (n * (n - 1) * (n - 2)) := by rw [h6n, Nat.mul_div_cancel' hdvd3]
    have h12 : 12 ≤ n - 4 := by omega
    have h15 : 15 ≤ n - 1 := by omega
    have h14 : 14 ≤ n - 2 := by omega
    have hprod : 12 * (16 * 15 * 14) ≤ (n - 4) * (n * (n - 1) * (n - 2)) :=
      Nat.mul_le_mul h12 (Nat.mul_le_mul (Nat.mul_le_mul hn16 h15) h14)
    omega
  have hdist_y' : ∀ u ∈ weightSubcode C₁' 6, hammingDist y' u = 6 := by
    intro u hu
    rcases mem_weightSubcode.mp hu with ⟨huC₁', hu6⟩
    rcases Finset.mem_image.mp huC₁' with ⟨z, hzC₁, rfl⟩
    let z' : C₁ := ⟨z, hzC₁⟩
    have hdxz : hammingDist x.1 z'.1 = (C₁ : Set (BinaryWord n)).hammingMinDist := by
      rw [hC₁.hammingMinDist_eq, hammingDist_comm, hammingDist_eq_hammingNorm_add, hu6]
    have hdJxz : hammingDist (J x).1 (J z').1 = (C₁ : Set (BinaryWord n)).hammingMinDist :=
      (isWeakIsometry_iff.mp hJ x z').mp hdxz
    have hdJyz : hammingDist (J y).1 (J z').1 = (C₁ : Set (BinaryWord n)).hammingMinDist := by
      rwa [← hJxy]
    have hdyz : hammingDist y.1 z'.1 = (C₁ : Set (BinaryWord n)).hammingMinDist :=
      (isWeakIsometry_iff.mp hJ y z').mpr hdJyz
    rw [hC₁.hammingMinDist_eq] at hdyz
    simpa [y', hammingDist_add_right] using hdyz
  have hi_ne6 : i ≠ 6 := by
    intro hi6_eq
    have hy'_mem : y' ∈ weightSubcode C₁' 6 := mem_weightSubcode.mpr ⟨hy'P, hi6_eq⟩
    have h0 := hdist_y' y' hy'_mem
    rw [hammingDist_self] at h0
    omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #(weightSubcode C₁' 6))
  have hu₀6 : hammingNorm u₀ = 6 := (mem_weightSubcode.mp hu₀).2
  have hdy'u₀ : hammingDist y' u₀ = 6 := hdist_y' u₀ hu₀
  have hpar := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter y' u₀
  have hinter_le : #(wordSupport y' ∩ wordSupport u₀) ≤ 6 := by
    rw [← hu₀6, ← card_wordSupport]
    exact Finset.card_le_card Finset.inter_subset_right
  have hi_cases : i = 8 ∨ i = 10 ∨ i = 12 := by
    change i + hammingNorm u₀ = hammingDist y' u₀ + 2 * #(wordSupport y' ∩ wordSupport u₀) at hpar
    omega
  have hsub_shell : weightSubcode C₁' 6 ⊆ adjWeightShell C₁' i 6 y' := by
    intro u hu
    rcases mem_weightSubcode.mp hu with ⟨huC₁', hu6⟩
    rw [mem_adjWeightShell, hC₁'.hammingMinDist_eq]
    exact ⟨rfl, huC₁', hu6, hdist_y' u hu⟩
  have h112_le : 112 ≤ #(adjWeightShell C₁' i 6 y') :=
    hb_ge112.trans (Finset.card_le_card hsub_shell)
  have hub := (lemma8_adjWeightShell_bounds hC₁' hy'P (rfl : hammingNorm y' = i)).2
  change 4 * #(adjWeightShell C₁' i (i - 2) y') +
      20 * #(adjWeightShell C₁' i (i - 4) y') +
      60 * #(adjWeightShell C₁' i (i - 6) y') ≤
    i.choose 3 * (i - 3) at hub
  rcases hi_cases with hi_eq | hi_eq | hi_eq
  · rw [hi_eq] at h112_le hub
    have hch : (8 : ℕ).choose 3 = 56 := by decide
    have h62 : (6 : ℕ) = 8 - 2 := by decide
    rw [h62] at h112_le
    omega
  · rw [hi_eq] at h112_le hub
    have hch : (10 : ℕ).choose 3 = 120 := by decide
    have h64 : (6 : ℕ) = 10 - 4 := by decide
    rw [h64] at h112_le
    omega
  · rw [hi_eq] at h112_le hub
    have hch : (12 : ℕ).choose 3 = 220 := by decide
    have h66 : (6 : ℕ) = 12 - 6 := by decide
    rw [h66] at h112_le
    omega

/-- Every weak isometry `J : C₁ → C₂` between Preparata codes of the same length `n` is
bijective. -/
theorem bijective_of_isWeakIsometry_preparata
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁) (hC₂ : IsPreparataCode C₂)
    {J : C₁ → C₂} (hJ : IsWeakIsometry C₁ C₂ J) :
    Function.Bijective J := by
  have hcard : C₁.card = C₂.card :=
    le_antisymm (hC₂.card_le hC₁.hammingMinDist_eq) (hC₁.card_le hC₂.hammingMinDist_eq)
  exact (Fintype.bijective_iff_injective_and_card J).mpr
    ⟨injective_of_isWeakIsometry_preparata hC₁ hJ, by simpa using hcard⟩

private lemma card_adjWeightShell_eq_of_critical_preparata
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁) (hC₂ : IsPreparataCode C₂)
    (J : C₁ ≃ C₂) (hJ : IsWeakIsometry C₁ C₂ J)
    (z : C₁) {i j : ℕ} (hzi : hammingNorm z.1 = i) (hji : j < i)
    (hcrit₁ : ∀ u : C₁, hammingNorm u.1 < i → hammingNorm (J u).1 = hammingNorm u.1)
    (hcrit₂ : ∀ v : C₂, hammingNorm v.1 < i → hammingNorm (J.symm v).1 = hammingNorm v.1) :
    #(adjWeightShell C₁ i j z.1) =
      #(adjWeightShell C₂ (hammingNorm (J z).1) j (J z).1) := by
  have hd₁ : (C₁ : Set (BinaryWord n)).hammingMinDist = 6 := hC₁.hammingMinDist_eq
  have hd₂ : (C₂ : Set (BinaryWord n)).hammingMinDist = 6 := hC₂.hammingMinDist_eq
  refine Finset.card_bij (fun u hu ↦ (J ⟨u, (mem_adjWeightShell.mp hu).2.1⟩).1)
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun v hv ↦ ?_)
  · rcases mem_adjWeightShell.mp hu with ⟨_, huC₁, huj, hdu⟩
    rw [hd₁] at hdu
    let u' : C₁ := ⟨u, huC₁⟩
    rw [mem_adjWeightShell, hd₂]
    refine ⟨rfl, (J u').2, ?_, ?_⟩
    · rw [hcrit₁ u' (by simp [u', huj, hji]), huj]
    · rw [← hd₁, ← (isWeakIsometry_iff.mp hJ z u'), hd₁]
      exact hdu
  · have hsub : (⟨u₁, (mem_adjWeightShell.mp hu₁).2.1⟩ : C₁) =
        ⟨u₂, (mem_adjWeightShell.mp hu₂).2.1⟩ :=
      J.injective (Subtype.ext heq)
    exact congrArg Subtype.val hsub
  · rcases mem_adjWeightShell.mp hv with ⟨_, hvC₂, hvj, hdv⟩
    rw [hd₂] at hdv
    let v' : C₂ := ⟨v, hvC₂⟩
    let u' : C₁ := J.symm v'
    have hu'_norm : hammingNorm u'.1 = j := by
      rw [hcrit₂ v' (by simp [v', hvj, hji]), hvj]
    have hJu' : J u' = v' := J.apply_symm_apply v'
    have hdu' : hammingDist z.1 u'.1 = 6 := by
      rw [← hd₁, isWeakIsometry_iff.mp hJ z u', hd₁, hJu']
      exact hdv
    refine ⟨u'.1, ?_, by simp [u', v']⟩
    rw [mem_adjWeightShell, hd₁]
    exact ⟨hzi, u'.2, hu'_norm, hdu'⟩

private lemma six_mul_choose_three (k : ℕ) :
    6 * (k + 3).choose 3 = (k + 3) * (k + 2) * (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h2 : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := by
      rw [Nat.choose_two_right, mul_comm,
        Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 3)).two_dvd]
      rfl
    have hstep : (k + 1 + 3).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 :=
      Nat.choose_succ_succ (k + 3) 2
    rw [hstep, mul_add]
    nlinarith

private lemma preparata_case_add_two_bounds {i d₂ d₄ : ℕ}
    (hlb : i.choose 3 * (i - 4) ≤ 4 * d₂ + 20 * d₄)
    (hub : 4 * d₂ + 20 * d₄ ≤ i.choose 3 * (i - 3))
    (hubJ : 20 * d₂ + 60 * d₄ ≤ (i + 2).choose 3 * (i - 1)) :
    (i = 7 → 0 < d₄) ∧
      (i = 8 → 0 < d₄) ∧
      (i = 9 → 0 < d₄) ∧
      (i = 10 → 41 ≤ d₄) ∧
      ¬ (11 ≤ i) := by
  have hcomb : 5 * (i.choose 3 * (i - 4)) ≤ (i + 2).choose 3 * (i - 1) + 40 * d₄ := by omega
  have hd4_le : 20 * d₄ ≤ i.choose 3 * (i - 3) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    have h1 : (7 : ℕ).choose 3 = 35 := by decide
    have h2 : (7 + 2 : ℕ).choose 3 = 84 := by decide
    omega
  · rintro rfl
    have h1 : (8 : ℕ).choose 3 = 56 := by decide
    have h2 : (8 + 2 : ℕ).choose 3 = 120 := by decide
    omega
  · rintro rfl
    have h1 : (9 : ℕ).choose 3 = 84 := by decide
    have h2 : (9 + 2 : ℕ).choose 3 = 165 := by decide
    omega
  · rintro rfl
    have h1 : (10 : ℕ).choose 3 = 120 := by decide
    have h2 : (10 + 2 : ℕ).choose 3 = 220 := by decide
    omega
  · intro hi11
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 11 := ⟨i - 11, by omega⟩
    have hsub4 : k + 11 - 4 = k + 7 := by omega
    have hsub3 : k + 11 - 3 = k + 8 := by omega
    have hsub1 : k + 11 - 1 = k + 10 := by omega
    rw [hsub4] at hcomb
    rw [hsub3] at hd4_le
    rw [hsub1] at hcomb
    have h6_1 : 6 * (k + 11).choose 3 = (k + 11) * (k + 10) * (k + 9) := by
      simpa [Nat.add_assoc] using six_mul_choose_three (k + 8)
    have h6_2 : 6 * (k + 11 + 2).choose 3 = (k + 13) * (k + 12) * (k + 11) := by
      simpa [Nat.add_assoc] using six_mul_choose_three (k + 10)
    have hpoly : 5 * ((6 * (k + 11).choose 3) * (k + 7)) ≤
        (6 * (k + 11 + 2).choose 3) * (k + 10) +
          2 * ((6 * (k + 11).choose 3) * (k + 8)) := by
      linarith
    rw [h6_1, h6_2] at hpoly
    have hpos : 0 < (k + 11) * (k + 10) * (2 * k ^ 2 + 21 * k + 15) := by positivity
    linarith

private lemma preparata_case_add_four_false {i d₂ : ℕ} (hi : 7 ≤ i)
    (hlb : i.choose 3 * (i - 4) ≤ 4 * d₂)
    (hubJ : 60 * d₂ ≤ (i + 4).choose 3 * (i + 1)) :
    False := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 7 := ⟨i - 7, by omega⟩
  have hsub4 : k + 7 - 4 = k + 3 := by omega
  have hadd1 : k + 7 + 1 = k + 8 := by omega
  rw [hsub4] at hlb
  rw [hadd1] at hubJ
  have h6_1 : 6 * (k + 7).choose 3 = (k + 7) * (k + 6) * (k + 5) := by
    simpa [Nat.add_assoc] using six_mul_choose_three (k + 4)
  have h6_2 : 6 * (k + 7 + 4).choose 3 = (k + 11) * (k + 10) * (k + 9) := by
    simpa [Nat.add_assoc] using six_mul_choose_three (k + 8)
  have hpoly : 15 * ((6 * (k + 7).choose 3) * (k + 3)) ≤
      (6 * (k + 7 + 4).choose 3) * (k + 8) := by
    linarith
  rw [h6_1, h6_2] at hpoly
  have hpos : 0 < 14 * k ^ 4 + 277 * k ^ 3 + 1876 * k ^ 2 + 4583 * k + 1530 := by positivity
  linarith

private lemma no_critical_word_preparata
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁) (hC₂ : IsPreparataCode C₂)
    (hred₁ : IsReducedCode C₁) (hred₂ : IsReducedCode C₂)
    (J : C₁ ≃ C₂) (hJ : IsWeakIsometry C₁ C₂ J)
    (hJ0 : (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 0)
    (z : C₁) {i : ℕ} (hzi : hammingNorm z.1 = i)
    (hcrit₁ : ∀ u : C₁, hammingNorm u.1 < i → hammingNorm (J u).1 = hammingNorm u.1)
    (hcrit₂ : ∀ v : C₂, hammingNorm v.1 < i → hammingNorm (J.symm v).1 = hammingNorm v.1) :
    ¬ (i < hammingNorm (J z).1) := by
  intro hlt
  have hd₁ : (C₁ : Set (BinaryWord n)).hammingMinDist = 6 := hC₁.hammingMinDist_eq
  have hd₂ : (C₂ : Set (BinaryWord n)).hammingMinDist = 6 := hC₂.hammingMinDist_eq
  have hz0 : z.1 ≠ 0 := by
    intro h0
    have hi0 : i = 0 := by rw [← hzi, h0, hammingNorm_zero]
    have hz_eq : z = ⟨0, isReducedCode_iff.mp hred₁⟩ := Subtype.ext h0
    rw [hz_eq, hJ0, hammingNorm_zero, hi0] at hlt
    exact lt_irrefl 0 hlt
  have hi6 : 6 ≤ i := by
    rw [← hzi]
    exact (exists_smaller_weight_neighbor_preparata hC₁ hred₁ z.2 hz0).1
  have hi7 : 7 ≤ i := by
    by_contra hlt7
    have hi_eq6 : i = 6 := by omega
    have hdz0 : hammingDist z.1 (⟨0, isReducedCode_iff.mp hred₁⟩ : C₁).1 = 6 := by
      rw [hammingDist_zero_right, hzi, hi_eq6]
    have hdJz : hammingDist (J z).1 (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 6 := by
      rw [← hd₁, ← (isWeakIsometry_iff.mp hJ z ⟨0, isReducedCode_iff.mp hred₁⟩), hd₁]
      exact hdz0
    rw [hJ0, hammingDist_zero_right] at hdJz
    omega
  obtain ⟨_, y, hyC₁, hdzy, hy_lt⟩ :=
    exists_smaller_weight_neighbor_preparata hC₁ hred₁ z.2 hz0
  let y' : C₁ := ⟨y, hyC₁⟩
  have hJy_norm : hammingNorm (J y').1 = hammingNorm y := hcrit₁ y' (hzi ▸ hy_lt)
  have hdJzJy : hammingDist (J z).1 (J y').1 = 6 := by
    rw [← hd₁, ← (isWeakIsometry_iff.mp hJ z y'), hd₁]
    exact hdzy
  have heven_z : Even i := hzi ▸ even_hammingNorm_of_isPreparataCode hC₁ hred₁ z.2
  have heven_y : Even (hammingNorm y) := even_hammingNorm_of_isPreparataCode hC₁ hred₁ hyC₁
  have heven_Jz : Even (hammingNorm (J z).1) :=
    even_hammingNorm_of_isPreparataCode hC₂ hred₂ (J z).2
  have hy_le_i2 : hammingNorm y ≤ i - 2 := by
    rcases heven_z with ⟨kz, hkz⟩
    rcases heven_y with ⟨ky, hky⟩
    omega
  have hJz_le : hammingNorm (J z).1 ≤ i + 4 := by
    have htri : hammingNorm (J z).1 ≤ hammingNorm (J y').1 + hammingDist (J z).1 (J y').1 := by
      simpa [hammingDist_zero_left, hammingDist_comm (J z).1 (J y').1] using
        hammingDist_triangle (0 : BinaryWord n) (J y').1 (J z).1
    omega
  have hJz_cases : hammingNorm (J z).1 = i + 2 ∨ hammingNorm (J z).1 = i + 4 := by
    rcases heven_z with ⟨kz, hkz⟩
    rcases heven_Jz with ⟨kJz, hkJz⟩
    omega
  have hbij2 : #(adjWeightShell C₁ i (i - 2) z.1) =
      #(adjWeightShell C₂ (hammingNorm (J z).1) (i - 2) (J z).1) :=
    card_adjWeightShell_eq_of_critical_preparata hC₁ hC₂ J hJ z hzi (by omega)
      hcrit₁ hcrit₂
  have hbij4 : #(adjWeightShell C₁ i (i - 4) z.1) =
      #(adjWeightShell C₂ (hammingNorm (J z).1) (i - 4) (J z).1) :=
    card_adjWeightShell_eq_of_critical_preparata hC₁ hC₂ J hJ z hzi (by omega)
      hcrit₁ hcrit₂
  have hbij6 : #(adjWeightShell C₁ i (i - 6) z.1) =
      #(adjWeightShell C₂ (hammingNorm (J z).1) (i - 6) (J z).1) :=
    card_adjWeightShell_eq_of_critical_preparata hC₁ hC₂ J hJ z hzi (by omega)
      hcrit₁ hcrit₂
  let d₂ := #(adjWeightShell C₁ i (i - 2) z.1)
  let d₄ := #(adjWeightShell C₁ i (i - 4) z.1)
  let d₆ := #(adjWeightShell C₁ i (i - 6) z.1)
  rcases lemma8_adjWeightShell_bounds hC₁ z.2 hzi with ⟨hlb_z, hub_z⟩
  change i.choose 3 * (i - 4) ≤ 4 * d₂ + 20 * d₄ + 60 * d₆ at hlb_z
  change 4 * d₂ + 20 * d₄ + 60 * d₆ ≤ i.choose 3 * (i - 3) at hub_z
  rcases hJz_cases with hJz2 | hJz4
  · rw [hJz2] at hbij2 hbij4 hbij6
    have hd₆0 : d₆ = 0 := by
      dsimp [d₆]
      rw [hbij6, adjWeightShell_eq_empty_of_lt _ (by omega), Finset.card_empty]
    rw [hd₆0] at hlb_z hub_z
    have hub_Jz := (lemma8_adjWeightShell_bounds hC₂ (J z).2 hJz2).2
    have hsub1 : i + 2 - 4 = i - 2 := by omega
    have hsub2 : i + 2 - 6 = i - 4 := by omega
    have hsub3 : i + 2 - 3 = i - 1 := by omega
    rw [hsub1, hsub2, hsub3, ← hbij2, ← hbij4] at hub_Jz
    change 4 * #(adjWeightShell C₂ (i + 2) (i + 2 - 2) (J z).1) +
      20 * d₂ + 60 * d₄ ≤ (i + 2).choose 3 * (i - 1) at hub_Jz
    have hbounds := preparata_case_add_two_bounds
      (by omega : i.choose 3 * (i - 4) ≤ 4 * d₂ + 20 * d₄)
      (by omega : 4 * d₂ + 20 * d₄ ≤ i.choose 3 * (i - 3))
      (by omega : 20 * d₂ + 60 * d₄ ≤ (i + 2).choose 3 * (i - 1))
    rcases (by omega : i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ 11 ≤ i) with
      hi_eq | hi_eq | hi_eq | hi_eq | hi11
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (hbounds.1 hi_eq)
      rcases mem_adjWeightShell.mp hy₀ with ⟨_, hy₀C, hy₀w, _⟩
      have hy₀_ne0 : y₀ ≠ 0 := by rintro rfl; simp [hi_eq] at hy₀w
      have := (exists_smaller_weight_neighbor_preparata hC₁ hred₁ hy₀C hy₀_ne0).1
      omega
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (hbounds.2.1 hi_eq)
      rcases mem_adjWeightShell.mp hy₀ with ⟨_, hy₀C, hy₀w, _⟩
      have hy₀_ne0 : y₀ ≠ 0 := by rintro rfl; simp [hi_eq] at hy₀w
      have := (exists_smaller_weight_neighbor_preparata hC₁ hred₁ hy₀C hy₀_ne0).1
      omega
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (hbounds.2.2.1 hi_eq)
      rcases mem_adjWeightShell.mp hy₀ with ⟨_, hy₀C, hy₀w, _⟩
      have hy₀_ne0 : y₀ ≠ 0 := by rintro rfl; simp [hi_eq] at hy₀w
      have := (exists_smaller_weight_neighbor_preparata hC₁ hred₁ hy₀C hy₀_ne0).1
      omega
    · have hd₄_ge41 : 41 ≤ #(adjWeightShell C₂ 12 6 (J z).1) := by
        have h41 := hbounds.2.2.2.1 hi_eq
        dsimp [d₄] at h41
        rw [hbij4] at h41
        simpa [hi_eq] using h41
      let S := wordSupport (J z).1
      have hS12 : #S = 12 := by rw [card_wordSupport, hJz2, hi_eq]
      let B := (adjWeightShell C₂ 12 6 (J z).1).image wordSupport
      have hB_card : #B = #(adjWeightShell C₂ 12 6 (J z).1) :=
        Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp
      have hBS : ∀ β ∈ B, β ⊆ S ∧ #β = 6 := by
        intro β hβ
        rcases Finset.mem_image.mp hβ with ⟨u, hu, rfl⟩
        have hcounts := (lemma6_adjWeightShell_counts hC₂ (i := 12) (x := (J z).1)).2.2 u hu
        rcases mem_adjWeightShell.mp hu with ⟨_, _, huw, _⟩
        refine ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcounts.2), ?_⟩
        rw [card_wordSupport, huw]
      have hinter : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → #(β₁ ∩ β₂) ≤ 3 := by
        intro β₁ hβ₁ β₂ hβ₂ hne
        rcases Finset.mem_image.mp hβ₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hβ₂ with ⟨u₂, hu₂, rfl⟩
        rcases mem_adjWeightShell.mp hu₁ with ⟨_, hu₁C, hw₁, _⟩
        rcases mem_adjWeightShell.mp hu₂ with ⟨_, hu₂C, hw₂, _⟩
        have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (h ▸ rfl)
        have hdu : 6 ≤ hammingDist u₁ u₂ := hC₂.le_hammingDist hu₁C hu₂C hu_ne
        have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter u₁ u₂
        omega
      have hB_le30 := card_le_thirty_of_weight_six_in_twelve hS12 hBS hinter
      omega
    · exact hbounds.2.2.2.2 hi11
  · rw [hJz4] at hbij2 hbij4 hbij6
    have hd₄0 : d₄ = 0 := by
      dsimp [d₄]
      rw [hbij4, adjWeightShell_eq_empty_of_lt _ (by omega), Finset.card_empty]
    have hd₆0 : d₆ = 0 := by
      dsimp [d₆]
      rw [hbij6, adjWeightShell_eq_empty_of_lt _ (by omega), Finset.card_empty]
    rw [hd₄0, hd₆0] at hlb_z
    have hub_Jz := (lemma8_adjWeightShell_bounds hC₂ (J z).2 hJz4).2
    have hsub1 : i + 4 - 6 = i - 2 := by omega
    have hsub2 : i + 4 - 3 = i + 1 := by omega
    rw [hsub1, hsub2, ← hbij2] at hub_Jz
    change 4 * #(adjWeightShell C₂ (i + 4) (i + 4 - 2) (J z).1) +
      20 * #(adjWeightShell C₂ (i + 4) (i + 4 - 4) (J z).1) +
      60 * d₂ ≤ (i + 4).choose 3 * (i + 1) at hub_Jz
    exact preparata_case_add_four_false hi7 (by omega) (by omega)

private lemma hammingNorm_eq_of_isWeakIsometry_equiv_preparata
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁) (hC₂ : IsPreparataCode C₂)
    (hred₁ : IsReducedCode C₁) (hred₂ : IsReducedCode C₂)
    (J : C₁ ≃ C₂) (hJ : IsWeakIsometry C₁ C₂ J)
    (hJ0 : (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 0) :
    ∀ x : C₁, hammingNorm (J x).1 = hammingNorm x.1 := by
  have hd₁ : (C₁ : Set (BinaryWord n)).hammingMinDist = 6 := hC₁.hammingMinDist_eq
  have hd₂ : (C₂ : Set (BinaryWord n)).hammingMinDist = 6 := hC₂.hammingMinDist_eq
  have hJsymm : IsWeakIsometry C₂ C₁ J.symm := by
    rw [isWeakIsometry_iff]
    intro u v
    rw [hd₂, ← hd₁, isWeakIsometry_iff.mp hJ (J.symm u) (J.symm v),
      J.apply_symm_apply, J.apply_symm_apply, Iff.comm]
  have hJsymm0 : (J.symm ⟨0, isReducedCode_iff.mp hred₂⟩).1 = 0 := by
    have h1 : J ⟨0, isReducedCode_iff.mp hred₁⟩ = ⟨0, isReducedCode_iff.mp hred₂⟩ :=
      Subtype.ext hJ0
    rw [← h1, J.symm_apply_apply]
  suffices ∀ i : ℕ,
      (∀ u : C₁, hammingNorm u.1 = i → hammingNorm (J u).1 = i) ∧
      (∀ v : C₂, hammingNorm v.1 = i → hammingNorm (J.symm v).1 = i) by
    intro x
    exact (this (hammingNorm x.1)).1 x rfl
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hcrit₁ : ∀ u : C₁, hammingNorm u.1 < i → hammingNorm (J u).1 = hammingNorm u.1 :=
      fun u hu ↦ (ih (hammingNorm u.1) hu).1 u rfl
    have hcrit₂ : ∀ v : C₂, hammingNorm v.1 < i → hammingNorm (J.symm v).1 = hammingNorm v.1 :=
      fun v hv ↦ (ih (hammingNorm v.1) hv).2 v rfl
    refine ⟨fun u hui ↦ ?_, fun v hvi ↦ ?_⟩
    · apply le_antisymm
      · by_contra hgt
        exact no_critical_word_preparata hC₁ hC₂ hred₁ hred₂ J hJ hJ0 u hui hcrit₁ hcrit₂
          (Nat.lt_of_not_ge hgt)
      · by_contra hlt
        have hlt' : hammingNorm (J u).1 < i := Nat.lt_of_not_ge hlt
        have hback := hcrit₂ (J u) hlt'
        rw [J.symm_apply_apply, hui] at hback
        omega
    · apply le_antisymm
      · by_contra hgt
        exact no_critical_word_preparata hC₂ hC₁ hred₂ hred₁ J.symm hJsymm hJsymm0 v hvi
          hcrit₂ (by simpa using hcrit₁) (Nat.lt_of_not_ge hgt)
      · by_contra hlt
        have hlt' : hammingNorm (J.symm v).1 < i := Nat.lt_of_not_ge hlt
        have hback := hcrit₁ (J.symm v) hlt'
        rw [J.apply_symm_apply, hvi] at hback
        omega

/-- Every weak isometry `J : C₁ → C₂` between reduced Preparata codes with `J 0 = 0` preserves
the Hamming weight of every codeword: `hammingNorm (J x).1 = hammingNorm x.1`. -/
theorem hammingNorm_eq_of_isWeakIsometry_preparata
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁) (hC₂ : IsPreparataCode C₂)
    (hred₁ : IsReducedCode C₁) (hred₂ : IsReducedCode C₂)
    {J : C₁ → C₂} (hJ : IsWeakIsometry C₁ C₂ J)
    (hJ0 : (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 0) :
    ∀ x : C₁, hammingNorm (J x).1 = hammingNorm x.1 := by
  let J' : C₁ ≃ C₂ :=
    Equiv.ofBijective J (bijective_of_isWeakIsometry_preparata hC₁ hC₂ hJ)
  exact hammingNorm_eq_of_isWeakIsometry_equiv_preparata hC₁ hC₂ hred₁ hred₂ J' hJ hJ0

/-- Every weak isometry `J : C₁ → C₂` between two Preparata codes `C₁` and `C₂` is a code
isometry (`IsCodeIsometry C₁ C₂ J`). -/
theorem isCodeIsometry_of_isWeakIsometry_preparata
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁) (hC₂ : IsPreparataCode C₂)
    {J : C₁ → C₂} (hJ : IsWeakIsometry C₁ C₂ J) :
    IsCodeIsometry C₁ C₂ J := by
  rw [isCodeIsometry_iff]
  intro x y
  let C₁' := C₁.image (· + x.1)
  let C₂' := C₂.image (· + (J x).1)
  have hC₁' : IsPreparataCode C₁' := hC₁.translate x.1
  have hC₂' : IsPreparataCode C₂' := hC₂.translate (J x).1
  have hred₁' : IsReducedCode C₁' :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨x.1, x.2, binaryWord_add_self x.1⟩)
  have hred₂' : IsReducedCode C₂' :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨(J x).1, (J x).2, binaryWord_add_self (J x).1⟩)
  let e₁ : C₁ ≃ C₁' :=
    { toFun := fun u ↦ ⟨u.1 + x.1, Finset.mem_image_of_mem _ u.2⟩
      invFun := fun u' ↦ ⟨u'.1 + x.1, by
        rcases Finset.mem_image.mp u'.2 with ⟨w, hw, hw_eq⟩
        have : u'.1 + x.1 = w := by
          rw [← hw_eq, add_assoc, binaryWord_add_self, add_zero]
        rwa [this]⟩
      left_inv := fun u ↦ by ext1; simp [add_assoc]
      right_inv := fun u' ↦ by ext1; simp [add_assoc] }
  let e₂ : C₂ ≃ C₂' :=
    { toFun := fun v ↦ ⟨v.1 + (J x).1, Finset.mem_image_of_mem _ v.2⟩
      invFun := fun v' ↦ ⟨v'.1 + (J x).1, by
        rcases Finset.mem_image.mp v'.2 with ⟨w, hw, hw_eq⟩
        have : v'.1 + (J x).1 = w := by
          rw [← hw_eq, add_assoc, binaryWord_add_self, add_zero]
        rwa [this]⟩
      left_inv := fun v ↦ by ext1; simp [add_assoc]
      right_inv := fun v' ↦ by ext1; simp [add_assoc] }
  let J' : C₁' → C₂' := fun u' ↦ e₂ (J (e₁.symm u'))
  have hd₁ : (C₁ : Set (BinaryWord n)).hammingMinDist = 6 := hC₁.hammingMinDist_eq
  have hd₁' : (C₁' : Set (BinaryWord n)).hammingMinDist = 6 := hC₁'.hammingMinDist_eq
  have hJ' : IsWeakIsometry C₁' C₂' J' := by
    rw [isWeakIsometry_iff]
    intro u' v'
    rw [hd₁', ← hd₁]
    have h1 : hammingDist u'.1 v'.1 = hammingDist (e₁.symm u').1 (e₁.symm v').1 := by
      dsimp [e₁]
      rw [hammingDist_add_right]
    have h2 : hammingDist (J' u').1 (J' v').1 =
        hammingDist (J (e₁.symm u')).1 (J (e₁.symm v')).1 := by
      dsimp [J', e₂]
      rw [hammingDist_add_right]
    rw [h1, h2]
    exact isWeakIsometry_iff.mp hJ (e₁.symm u') (e₁.symm v')
  have hJ'0 : (J' ⟨0, isReducedCode_iff.mp hred₁'⟩).1 = 0 := by
    have he₁0 : e₁.symm ⟨0, isReducedCode_iff.mp hred₁'⟩ = x := by
      ext1
      dsimp [e₁]
      exact zero_add x.1
    dsimp [J']
    rw [he₁0]
    dsimp [e₂]
    exact binaryWord_add_self (J x).1
  have hnorm := hammingNorm_eq_of_isWeakIsometry_preparata hC₁' hC₂' hred₁' hred₂'
    hJ' hJ'0 (e₁ y)
  have hJy' : (J' (e₁ y)).1 = (J y).1 + (J x).1 := by
    dsimp [J']
    rw [e₁.symm_apply_apply]
    rfl
  rw [hJy'] at hnorm
  dsimp [e₁] at hnorm
  rw [hammingDist_comm (J x).1 (J y).1, hammingDist_eq_hammingNorm_add,
    hammingDist_comm x.1 y.1, hammingDist_eq_hammingNorm_add]
  exact hnorm

/-- **Theorem 3** (`main.tex` line 439): The minimal distance graphs of two Preparata codes `C₁`
and `C₂` are isomorphic if and only if `C₁` and `C₂` are isometric. -/
theorem theorem3_minDistGraph_iso_iff_areIsometricCodes
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁) (hC₂ : IsPreparataCode C₂) :
    Nonempty (minDistGraph C₁ ≃g minDistGraph C₂) ↔ AreIsometricCodes C₁ C₂ := by
  have hd₁ : (C₁ : Set (BinaryWord n)).hammingMinDist = 6 := hC₁.hammingMinDist_eq
  have hd₂ : (C₂ : Set (BinaryWord n)).hammingMinDist = 6 := hC₂.hammingMinDist_eq
  have hd_eq : (C₁ : Set (BinaryWord n)).hammingMinDist =
      (C₂ : Set (BinaryWord n)).hammingMinDist := hd₁.trans hd₂.symm
  have hpos : 0 < (C₁ : Set (BinaryWord n)).hammingMinDist := by rw [hd₁]; decide
  rw [← areWeaklyIsometricCodes_iff_nonempty_minDistGraph_iso hd_eq hpos,
    areWeaklyIsometricCodes_iff, areIsometricCodes_iff]
  refine ⟨fun ⟨_, J, hJ⟩ ↦ ⟨J, isCodeIsometry_of_isWeakIsometry_preparata hC₁ hC₂ hJ⟩,
    fun ⟨I, hI⟩ ↦ ⟨hd_eq, I, hI.isWeakIsometry⟩⟩

end Theorem3

/-! ### 5. Corollary 3 and Intended-Domain Non-Vacuity Witness at $n = 2^{12}$ -/

section Corollary3

variable {n : ℕ}

/-- By Lemma 5 and double counting over `3`-subsets containing a given `2`-subset, the weight-`6`
codewords of any reduced Preparata code `C` of length `n = 2 ^ m` (`Even m`, `4 ≤ m`) also form a
`2`-(n, 6, (n - 2) * ((n - 4) / 3) / 4)-design. -/
theorem preparata_weightSix_isTwoDesign {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (hred : IsReducedCode C) :
    (weightSupportBlocks C 6).IsTDesign 2 n 6 ((n - 2) * ((n - 4) / 3) / 4) := by
  have hdes3 := lemma5_preparata_weightSix_isTDesign hC hred
  rcases isPreparataCode_iff_card_eq.mp hC with ⟨m, hm, hm4, hn, _, _⟩
  rcases preparata_length_props hm hm4 hn with ⟨hn16, _, hpos3⟩
  let B := weightSupportBlocks C 6
  have hB6 : ∀ β ∈ B, #β = 6 := fun β hβ ↦ hdes3.card_block hβ
  have hcount : ∀ T : Finset (Fin n), #T = 2 →
      4 * #(B.filter (T ⊆ ·)) = (n - 2) * ((n - 4) / 3) := by
    intro T hT2
    let F := B.filter (T ⊆ ·)
    have h1 : (∑ β ∈ F, #(β \ T)) = 4 * #F := by
      have hcard : ∀ β ∈ F, #(β \ T) = 4 := by
        intro β hβ
        rcases Finset.mem_filter.mp hβ with ⟨hβB, hTβ⟩
        rw [Finset.card_sdiff_of_subset hTβ, hB6 β hβB, hT2]
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ β ∈ F, #(β \ T)) = ∑ a ∈ Finset.univ \ T, #(B.filter (insert a T ⊆ ·)) := by
      have hrew : ∀ β ∈ F, #(β \ T) = ∑ a ∈ Finset.univ \ T, if a ∈ β then 1 else 0 := by
        intro β _
        rw [← Finset.card_filter]
        congr 1
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.card_filter]
      congr 1
      ext β
      simp only [Finset.mem_filter, F, Finset.insert_subset_iff]
      tauto
    have h3 : (∑ a ∈ Finset.univ \ T, #(B.filter (insert a T ⊆ ·))) =
        (n - 2) * ((n - 4) / 3) := by
      have hper_a : ∀ a ∈ Finset.univ \ T, #(B.filter (insert a T ⊆ ·)) = (n - 4) / 3 := by
        intro a ha
        have haT : a ∉ T := (Finset.mem_sdiff.mp ha).2
        have hcard3 : #(insert a T) = 3 := by rw [Finset.card_insert_of_notMem haT, hT2]
        exact hdes3.card_filter_subset_eq hcard3
      rw [Finset.sum_congr rfl hper_a, Finset.sum_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hT2, smul_eq_mul]
    exact h1.symm.trans (h2.trans h3)
  rw [Finset.isTDesign_iff]
  refine ⟨Fintype.card_fin n, ?_, hB6, fun T hT2 ↦ ?_⟩
  · have hmul : 4 ≤ (n - 2) * ((n - 4) / 3) := by
      simpa using Nat.mul_le_mul (by omega : 4 ≤ n - 2) (by omega : 1 ≤ (n - 4) / 3)
    omega
  · have hc := hcount T hT2
    rw [← hc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

/-- Every Preparata code `C` of length `n ≥ 2 ^ 12` (`6 ^ 4 ≤ n`) is metrically rigid. -/
theorem isMetricallyRigid_of_isPreparataCode {C : Finset (BinaryWord n)}
    (hC : IsPreparataCode C) (hn : 2 ^ 12 ≤ n) :
    IsMetricallyRigid C := by
  have hne : C.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hC.two_le_card)
  obtain ⟨c₀, hc₀⟩ := hne
  let C₀ := C.image (· + c₀)
  have hC₀ : IsPreparataCode C₀ := hC.translate c₀
  have hred₀ : IsReducedCode C₀ :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨c₀, hc₀, binaryWord_add_self c₀⟩)
  rcases isPreparataCode_iff_card_eq.mp hC with ⟨m, hm, hm4, hn_eq, _, _⟩
  rcases preparata_length_props hm hm4 hn_eq with ⟨hn16, _, _⟩
  have hdes2 := containsTDesign_of_weightSupportBlocks (by decide) (by omega)
    (preparata_weightSix_isTwoDesign hC₀ hred₀)
  have hrig₀ : IsMetricallyRigid C₀ :=
    theorem2_isMetricallyRigid_of_containsTDesign hred₀ hdes2 (by omega : 6 ^ 4 ≤ n)
  rcases areEquivalentCodes_iff.mp (areEquivalentCodes_translate C c₀).symm with ⟨F, hF, hFC⟩
  exact hFC ▸ hrig₀.image_spaceAutomorphism hF

/-- **Corollary 3** (`main.tex` line 442): Let `n ≥ 2 ^ 12`. Two Preparata codes `C₁` and `C₂` of
length `n` are equivalent if and only if their minimal distance graphs are isomorphic. -/
theorem corollary3_areEquivalentCodes_iff_minDistGraph_iso
    {C₁ C₂ : Finset (BinaryWord n)}
    (hC₁ : IsPreparataCode C₁) (hC₂ : IsPreparataCode C₂)
    (hn : 2 ^ 12 ≤ n) :
    AreEquivalentCodes C₁ C₂ ↔ Nonempty (minDistGraph C₁ ≃g minDistGraph C₂) := by
  rw [theorem3_minDistGraph_iso_iff_areIsometricCodes hC₁ hC₂]
  refine ⟨fun h ↦ h.areIsometricCodes,
    fun hiso ↦ areEquivalentCodes_of_isMetricallyRigid
      (isMetricallyRigid_of_isPreparataCode hC₁ hn) hiso⟩

/-- Concrete non-vacuity witness for **Theorem 3** and **Corollary 3** at `m = 12`,
`n = 2 ^ 12 = 4096`: there exists a reduced Preparata code `C` of length `4096` satisfying all
hypotheses of Lemma 5, Lemma 8, Theorem 3, and Corollary 3. -/
theorem exists_preparataCode_witness_4096 :
    ∃ C : Finset (BinaryWord (2 ^ 12)),
      IsReducedCode C ∧ IsPreparataCode C ∧
        IsMetricallyRigid C ∧
        (weightSupportBlocks C 6).IsTDesign 3 (2 ^ 12) 6 1364 := by
  have hm : Even 12 := ⟨6, rfl⟩
  have hm4 : 4 ≤ 12 := by decide
  obtain ⟨C, hred, hd, hcard⟩ := exists_preparataCode_of_even hm hm4 rfl
  have hC : IsPreparataCode C :=
    isPreparataCode_iff_card_eq.mpr ⟨12, hm, hm4, rfl, hd, hcard⟩
  refine ⟨C, hred, hC, isMetricallyRigid_of_isPreparataCode hC (le_refl _), ?_⟩
  simpa using lemma5_preparata_weightSix_isTDesign hC hred

end Corollary3

end Papers.arxiv_0902_2316
