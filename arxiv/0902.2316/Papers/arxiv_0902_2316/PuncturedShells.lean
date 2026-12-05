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

public import Papers.arxiv_0902_2316.PreparataCode

/-!
# Section 2 (Part I): Corollary 1, Weight Shells, and Lemmas 2–4 for Punctured Preparata Codes

This module formalizes the first part of Section 2 of Ivan Yu. Mogilnykh, *"On weak isometries of
Preparata codes"* (`arXiv:0902.2316v1`):

1. **Corollary 1** (`corollary1_existsUnique_zero_coord`): for any reduced punctured Preparata code
   `P^n` and any two distinct coordinates `r ≠ s`, there exists a unique coordinate `t` where all
   weight-`5` codewords of `P^n` having ones at `r` and `s` have a zero.
2. **Distance-$d$ weight shells $D_{i,j}(x)$ and Lemma 2** (`adjWeightShell`,
   `lemma2_adjWeightShell_counts`): for any codeword `x ∈ P^n` of weight `i`, any vector in
   $D_{i,i-1}(x)$, $D_{i,i-3}(x)$, or $D_{i,i-5}(x)$ has `3`, `4`, or `5` zero coordinates in
   $\mathrm{supp}(x)$ and `2`, `1`, or `0` nonzero coordinates outside $\mathrm{supp}(x)$,
   respectively.
3. **Zero-pair subshells $A_{m,l}(x), B_{m,l}(x), C_{m,l}(x)$ and Lemma 3** (`shellPairZeroA`,
   `shellPairZeroB`, `shellPairZeroC`, `lemma3_disjoint_zero_and_one_coords`): distinct codewords
   `u, v ∈ P^n` at distance `5` from `x` with zeros at distinct coordinates `r, s ∈ supp(x)` share
   neither zero coordinates in `supp(x) \ {r, s}` nor one-coordinates outside `supp(x)`.
4. **Lemma 4** (`shellPairZero_card_bounds`, `lemma4_adjWeightShell_bounds`): for any codeword
   `x ∈ P^n` of weight `i`,
   $$(i - 3) \binom{i}{2} \le 3 |D_{i,i-1}(x)| + 12 |D_{i,i-3}(x)| + 30 |D_{i,i-5}(x)|
     \le (i - 2) \binom{i}{2}.$$

## Main declarations

- `Papers.«arxiv-0902.2316».corollary1_existsUnique_zero_coord`
- `Papers.«arxiv-0902.2316».adjWeightShell`
- `Papers.«arxiv-0902.2316».lemma2_adjWeightShell_counts`
- `Papers.«arxiv-0902.2316».shellPairZeroA`
- `Papers.«arxiv-0902.2316».shellPairZeroB`
- `Papers.«arxiv-0902.2316».shellPairZeroC`
- `Papers.«arxiv-0902.2316».lemma3_disjoint_zero_and_one_coords`
- `Papers.«arxiv-0902.2316».shellPairZero_card_bounds`
- `Papers.«arxiv-0902.2316».lemma4_adjWeightShell_bounds`

## Source correspondence

- `main.tex`, Section 2 (lines 189–292):
  - Corollary 1 (`main.tex` lines 200–204): `corollary1_existsUnique_zero_coord`.
  - Distance-$d$ weight shells $D_{i,j}(x)$ (`main.tex` lines 209–212): `adjWeightShell`.
  - Lemma 2 (`main.tex` lines 215–220): `lemma2_adjWeightShell_counts`.
  - Zero-pair subshells (`main.tex` lines 229–232): `shellPairZeroA`, `shellPairZeroB`,
    `shellPairZeroC`.
  - Lemma 3 (`main.tex` lines 234–239): `lemma3_disjoint_zero_and_one_coords`.
  - Lemma 4 (`main.tex` lines 246–254): `shellPairZero_card_bounds` and
    `lemma4_adjWeightShell_bounds`.
-/

public section

namespace Papers.arxiv_0902_2316

open Finset Function SimpleGraph TauCeti PaperLib.InformationTheory.Coding

/-! ### 1. Corollary 1: Unique Common Zero Coordinate for Weight-5 Blocks through $\{r, s\}$ -/

section Corollary1

variable {n : ℕ}

/-- **Corollary 1** (`main.tex` line 200): Let `P` be a reduced punctured Preparata code of length
`n = 2 ^ m - 1` (`Even m`, `4 ≤ m`) and let `r, s : Fin n` be two distinct coordinates (`r ≠ s`).
Then there exists a unique coordinate `t : Fin n` such that every weight-`5` codeword
`u ∈ weightSubcode P 5` with ones at `r` and `s` (`u r = 1 ∧ u s = 1`) has zero at `t`
(`u t = 0`). -/
theorem corollary1_existsUnique_zero_coord {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) (hred : IsReducedCode P)
    {r s : Fin n} (hrs : r ≠ s) :
    ∃! t : Fin n, ∀ u ∈ weightSubcode P 5, u r = 1 ∧ u s = 1 → u t = 0 := by
  have hdes := lemma1_puncturedPreparata_weightFive_isTDesign hP hred
  rcases isPuncturedPreparataCode_iff_card_eq.mp hP with ⟨m, hm, hm4, hn, hd, _⟩
  rcases punctured_length_props hm hm4 hn with ⟨hn15, _, hdvd3, hpos_l⟩
  have hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y := by
    intro x hx y hy hxy
    rw [← hd]
    exact Set.hammingMinDist_le hx hy hxy
  let T : Finset (Fin n) := {r, s}
  have hT2 : #T = 2 := Finset.card_pair hrs
  let F := (weightSupportBlocks P 5).filter (T ⊆ ·)
  have hF_card : #F = (n - 3) / 3 := hdes.card_filter_subset_eq hT2
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint (· \ T) := by
    intro β₁ hβ₁ β₂ hβ₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hβ₁ hβ₂
    simp only [Function.onFun]
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hsub : (β₁ \ T) ∩ (β₂ \ T) = (β₁ ∩ β₂) \ T := by ext i; simp; tauto
    rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_inter hβ₁.2 hβ₂.2), hT2]
    have hle := card_inter_le_two_of_mem_weightSupportBlocks_five hdist hβ₁.1 hβ₂.1 hne
    omega
  have hcard_sdiff : ∀ β ∈ F, #(β \ T) = 3 := by
    intro β hβ
    rcases Finset.mem_filter.mp hβ with ⟨hβW, hTβ⟩
    rcases mem_weightSupportBlocks.mp hβW with ⟨u, hu, rfl⟩
    rw [Finset.card_sdiff_of_subset hTβ, card_wordSupport, (mem_weightSubcode.mp hu).2, hT2]
  let U := F.biUnion (· \ T)
  have hU_sub : U ⊆ Finset.univ \ T := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨β, _, hiβ⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hiβ).2⟩
  have hU_card : #U = n - 3 := by
    dsimp [U]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_sdiff, Finset.sum_const,
      smul_eq_mul, hF_card]
    rcases hdvd3 with ⟨q, hq⟩
    omega
  have hrem_card : #((Finset.univ \ T) \ U) = 1 := by
    rw [Finset.card_sdiff_of_subset hU_sub,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
      hT2, hU_card]
    omega
  obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hmem_rem : ∀ x : Fin n,
      x ∈ (Finset.univ \ T) \ U ↔
        ∀ u ∈ weightSubcode P 5, u r = 1 ∧ u s = 1 → u x = 0 := by
    intro x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U, Finset.mem_biUnion, not_exists,
      not_and, F, Finset.mem_filter, mem_weightSupportBlocks]
    have hT_sub_iff : ∀ u : BinaryWord n, T ⊆ wordSupport u ↔ u r = 1 ∧ u s = 1 := by
      intro u
      simp [T, Finset.insert_subset_iff]
    refine ⟨fun ⟨hxT, hxU⟩ u hu ⟨hur, hus⟩ ↦ ?_, fun hall ↦ ⟨?_, ?_⟩⟩
    · rw [← notMem_wordSupport_iff_eq_zero]
      intro hxu
      exact hxU (wordSupport u) ⟨⟨u, hu, rfl⟩, (hT_sub_iff u).mpr ⟨hur, hus⟩⟩ hxu hxT
    · obtain ⟨β, hβF⟩ := Finset.card_pos.mp (by omega : 0 < #F)
      rcases Finset.mem_filter.mp hβF with ⟨hβW, hTβ⟩
      rcases mem_weightSupportBlocks.mp hβW with ⟨u, hu, hsupp⟩
      have hru_su : u r = 1 ∧ u s = 1 := (hT_sub_iff u).mp (hsupp ▸ hTβ)
      have hux0 : u x = 0 := hall u hu hru_su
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

end Corollary1

/-! ### 2. Distance-$d$ Weight Shells $D_{i,j}(x)$ and Lemma 2 -/

section ShellsAndLemma2

variable {n : ℕ}

/-- For a binary code `C ⊆ E^n`, weights `i, j : ℕ`, and a word `x : BinaryWord n`,
`adjWeightShell C i j x` ($D_{i,j}(x)$ in `main.tex` line 209) is the finset of codewords of `C`
of weight `j` that are $d$-adjacent to `x` (when `hammingNorm x = i`, and `∅` otherwise). -/
noncomputable def adjWeightShell (C : Finset (BinaryWord n)) (i j : ℕ)
    (x : BinaryWord n) : Finset (BinaryWord n) :=
  if hammingNorm x = i then
    (weightSubcode C j).filter fun y ↦
      hammingDist x y = (C : Set (BinaryWord n)).hammingMinDist
  else ∅

/-- Definitional expansion of `adjWeightShell`. -/
theorem adjWeightShell_def (C : Finset (BinaryWord n)) (i j : ℕ) (x : BinaryWord n) :
    adjWeightShell C i j x =
      if hammingNorm x = i then
        (weightSubcode C j).filter fun y ↦
          hammingDist x y = (C : Set (BinaryWord n)).hammingMinDist
      else ∅ := by
  rfl

/-- Membership in `adjWeightShell C i j x`. -/
@[simp, grind =]
theorem mem_adjWeightShell {C : Finset (BinaryWord n)} {i j : ℕ} {x y : BinaryWord n} :
    y ∈ adjWeightShell C i j x ↔
      hammingNorm x = i ∧ y ∈ C ∧ hammingNorm y = j ∧
        hammingDist x y = (C : Set (BinaryWord n)).hammingMinDist := by
  unfold adjWeightShell
  by_cases hx : hammingNorm x = i <;> simp [hx, and_assoc]

/-- When `j + (C : Set (BinaryWord n)).hammingMinDist < i`, the shell `adjWeightShell C i j x`
is empty. -/
theorem adjWeightShell_eq_empty_of_lt {C : Finset (BinaryWord n)} {i j : ℕ}
    (x : BinaryWord n) (hlt : j + (C : Set (BinaryWord n)).hammingMinDist < i) :
    adjWeightShell C i j x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rcases mem_adjWeightShell.mp hy with ⟨hxi, _, hyj, hd⟩
  have htri : hammingNorm x ≤ hammingNorm y + hammingDist x y := by
    simpa [hammingDist_zero_left, hammingDist_comm x y] using
      hammingDist_triangle (0 : BinaryWord n) y x
  omega

/-- **Lemma 2** (`main.tex` line 215): Let `P` be a punctured Preparata code and `x ∈ P` a codeword
of weight `i`. Then:
1. Every `y ∈ adjWeightShell P i (i - 1) x` ($D_{i,i-1}(x)$) has exactly `3` zero coordinates in
   `wordSupport x` (`#(wordSupport x \ wordSupport y) = 3`) and `2` nonzero coordinates outside
   `wordSupport x` (`#(wordSupport y \ wordSupport x) = 2`).
2. Every `y ∈ adjWeightShell P i (i - 3) x` ($D_{i,i-3}(x)$) has exactly `4` zero coordinates in
   `wordSupport x` and `1` nonzero coordinate outside `wordSupport x`.
3. Every `y ∈ adjWeightShell P i (i - 5) x` ($D_{i,i-5}(x)$) has exactly `5` zero coordinates in
   `wordSupport x` and `0` nonzero coordinates outside `wordSupport x`. -/
theorem lemma2_adjWeightShell_counts {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) {i : ℕ} {x : BinaryWord n} :
    (∀ y ∈ adjWeightShell P i (i - 1) x,
      #(wordSupport x \ wordSupport y) = 3 ∧ #(wordSupport y \ wordSupport x) = 2) ∧
    (∀ y ∈ adjWeightShell P i (i - 3) x,
      #(wordSupport x \ wordSupport y) = 4 ∧ #(wordSupport y \ wordSupport x) = 1) ∧
    (∀ y ∈ adjWeightShell P i (i - 5) x,
      #(wordSupport x \ wordSupport y) = 5 ∧ #(wordSupport y \ wordSupport x) = 0) := by
  have hd : (P : Set (BinaryWord n)).hammingMinDist = 5 := hP.hammingMinDist_eq
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩ <;>
    · rcases mem_adjWeightShell.mp hy with ⟨hxi, _, hyj, hxy⟩
      rw [hd] at hxy
      have h1 := card_sdiff_add_card_sdiff_eq_hammingDist x y
      have h2 := hammingNorm_add_card_sdiff_eq x y
      have h3 : #(wordSupport x \ wordSupport y) ≤ i := by
        rw [← hxi, ← card_wordSupport]
        exact Finset.card_le_card Finset.sdiff_subset
      omega

end ShellsAndLemma2

/-! ### 3. Zero-Pair Subshells $A_{m,l}(x), B_{m,l}(x), C_{m,l}(x)$ and Lemma 3 -/

section SubshellsAndLemma3

variable {n : ℕ}

/-- The subshell $A_{r,s}(x)$ (`main.tex` line 229) of words in $D_{i,i-1}(x)$ having zeros at
coordinates `r` and `s`. -/
noncomputable def shellPairZeroA (P : Finset (BinaryWord n)) (i : ℕ) (r s : Fin n)
    (x : BinaryWord n) : Finset (BinaryWord n) :=
  (adjWeightShell P i (i - 1) x).filter fun y ↦ y r = 0 ∧ y s = 0

/-- Definitional expansion of `shellPairZeroA`. -/
theorem shellPairZeroA_def (P : Finset (BinaryWord n)) (i : ℕ) (r s : Fin n)
    (x : BinaryWord n) :
    shellPairZeroA P i r s x =
      (adjWeightShell P i (i - 1) x).filter fun y ↦ y r = 0 ∧ y s = 0 := by
  rfl

/-- Membership in `shellPairZeroA P i r s x`. -/
@[simp, grind =]
theorem mem_shellPairZeroA {P : Finset (BinaryWord n)} {i : ℕ} {r s : Fin n}
    {x y : BinaryWord n} :
    y ∈ shellPairZeroA P i r s x ↔
      y ∈ adjWeightShell P i (i - 1) x ∧ y r = 0 ∧ y s = 0 := by
  simp [shellPairZeroA]

/-- The subshell $B_{r,s}(x)$ (`main.tex` line 229) of words in $D_{i,i-3}(x)$ having zeros at
coordinates `r` and `s`. -/
noncomputable def shellPairZeroB (P : Finset (BinaryWord n)) (i : ℕ) (r s : Fin n)
    (x : BinaryWord n) : Finset (BinaryWord n) :=
  (adjWeightShell P i (i - 3) x).filter fun y ↦ y r = 0 ∧ y s = 0

/-- Definitional expansion of `shellPairZeroB`. -/
theorem shellPairZeroB_def (P : Finset (BinaryWord n)) (i : ℕ) (r s : Fin n)
    (x : BinaryWord n) :
    shellPairZeroB P i r s x =
      (adjWeightShell P i (i - 3) x).filter fun y ↦ y r = 0 ∧ y s = 0 := by
  rfl

/-- Membership in `shellPairZeroB P i r s x`. -/
@[simp, grind =]
theorem mem_shellPairZeroB {P : Finset (BinaryWord n)} {i : ℕ} {r s : Fin n}
    {x y : BinaryWord n} :
    y ∈ shellPairZeroB P i r s x ↔
      y ∈ adjWeightShell P i (i - 3) x ∧ y r = 0 ∧ y s = 0 := by
  simp [shellPairZeroB]

/-- The subshell $C_{r,s}(x)$ (`main.tex` line 229) of words in $D_{i,i-5}(x)$ having zeros at
coordinates `r` and `s`. -/
noncomputable def shellPairZeroC (P : Finset (BinaryWord n)) (i : ℕ) (r s : Fin n)
    (x : BinaryWord n) : Finset (BinaryWord n) :=
  (adjWeightShell P i (i - 5) x).filter fun y ↦ y r = 0 ∧ y s = 0

/-- Definitional expansion of `shellPairZeroC`. -/
theorem shellPairZeroC_def (P : Finset (BinaryWord n)) (i : ℕ) (r s : Fin n)
    (x : BinaryWord n) :
    shellPairZeroC P i r s x =
      (adjWeightShell P i (i - 5) x).filter fun y ↦ y r = 0 ∧ y s = 0 := by
  rfl

/-- Membership in `shellPairZeroC P i r s x`. -/
@[simp, grind =]
theorem mem_shellPairZeroC {P : Finset (BinaryWord n)} {i : ℕ} {r s : Fin n}
    {x y : BinaryWord n} :
    y ∈ shellPairZeroC P i r s x ↔
      y ∈ adjWeightShell P i (i - 5) x ∧ y r = 0 ∧ y s = 0 := by
  simp [shellPairZeroC]

/-- **Lemma 3** (`main.tex` line 234): Let `x : BinaryWord n` be a binary vector, let
`r, s ∈ wordSupport x` be distinct coordinates (`r ≠ s`), and let `u, v ∈ P` be distinct
codewords (`u ≠ v`) of a punctured Preparata code `P` at Hamming distance `5` from `x` with zeros
at `r` and `s` (`u r = 0, u s = 0, v r = 0, v s = 0`). Then:
1. `u` and `v` do not share zero coordinates in `wordSupport x \ {r, s}`:
   `Disjoint ((wordSupport x \ {r, s}) \ wordSupport u) ((wordSupport x \ {r, s}) \ wordSupport v)`.
2. `u` and `v` do not share coordinates equal to `1` in `Finset.univ \ wordSupport x`:
   `Disjoint (wordSupport u \ wordSupport x) (wordSupport v \ wordSupport x)`. -/
theorem lemma3_disjoint_zero_and_one_coords {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) {x u v : BinaryWord n}
    (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v)
    {r s : Fin n} (hr : r ∈ wordSupport x) (hs : s ∈ wordSupport x) (hrs : r ≠ s)
    (hur : u r = 0) (hus : u s = 0) (hvr : v r = 0) (hvs : v s = 0)
    (hdxu : hammingDist x u = 5) (hdxv : hammingDist x v = 5) :
    Disjoint ((wordSupport x \ {r, s}) \ wordSupport u)
        ((wordSupport x \ {r, s}) \ wordSupport v) ∧
      Disjoint (wordSupport u \ wordSupport x) (wordSupport v \ wordSupport x) := by
  have hduv : 5 ≤ hammingDist u v := hP.le_hammingDist hu hv huv
  have hwxu : hammingNorm (x + u) = 5 := by
    rw [← hammingDist_eq_hammingNorm_add, hdxu]
  have hwxv : hammingNorm (x + v) = 5 := by
    rw [← hammingDist_eq_hammingNorm_add, hdxv]
  have hdist_add : hammingDist (x + u) (x + v) = hammingDist u v := by
    rw [add_comm x u, add_comm x v, hammingDist_add_right]
  have hinter_le : #(wordSupport (x + u) ∩ wordSupport (x + v)) ≤ 2 := by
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
  have hno_third : ∀ t : Fin n, t ≠ r → t ≠ s →
      t ∉ wordSupport (x + u) ∩ wordSupport (x + v) := by
    intro t htr hts ht_mem
    have hsub : ({r, s, t} : Finset (Fin n)) ⊆ wordSupport (x + u) ∩ wordSupport (x + v) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hr_inter
      · exact hs_inter
      · exact ht_mem
    have hcard3 : #({r, s, t} : Finset (Fin n)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hrs, htr.symm]),
        Finset.card_pair hts.symm]
    have hle := Finset.card_le_card hsub
    omega
  refine ⟨Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_,
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_⟩
  · rcases Finset.mem_sdiff.mp ht1 with ⟨htx_rs, htu⟩
    rcases Finset.mem_sdiff.mp ht2 with ⟨_, htv⟩
    rcases Finset.mem_sdiff.mp htx_rs with ⟨htx, htrs⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htrs
    have hxt1 : x t = 1 := mem_wordSupport_iff_eq_one.mp htx
    have hut0 : u t = 0 := notMem_wordSupport_iff_eq_zero.mp htu
    have hvt0 : v t = 0 := notMem_wordSupport_iff_eq_zero.mp htv
    apply hno_third t htrs.1 htrs.2
    rw [Finset.mem_inter, mem_wordSupport_iff_eq_one, mem_wordSupport_iff_eq_one]
    exact ⟨by simp [hxt1, hut0], by simp [hxt1, hvt0]⟩
  · rcases Finset.mem_sdiff.mp ht1 with ⟨htu, htx⟩
    rcases Finset.mem_sdiff.mp ht2 with ⟨htv, _⟩
    have htr : t ≠ r := fun h ↦ htx (h ▸ hr)
    have hts : t ≠ s := fun h ↦ htx (h ▸ hs)
    have hxt0 : x t = 0 := notMem_wordSupport_iff_eq_zero.mp htx
    have hut1 : u t = 1 := mem_wordSupport_iff_eq_one.mp htu
    have hvt1 : v t = 1 := mem_wordSupport_iff_eq_one.mp htv
    apply hno_third t htr hts
    rw [Finset.mem_inter, mem_wordSupport_iff_eq_one, mem_wordSupport_iff_eq_one]
    exact ⟨by simp [hxt0, hut1], by simp [hxt0, hvt1]⟩

end SubshellsAndLemma3

/-! ### 4. Lemma 4: Linear Combination Bounds on $|D_{i,i-1}(x)|, |D_{i,i-3}(x)|, |D_{i,i-5}(x)|$ -/

section Lemma4

variable {n : ℕ}

/-- Per-pair bound in the proof of **Lemma 4** (`main.tex` lines 256–274): for a codeword `x ∈ P`
of weight `i` and distinct coordinates `r, s ∈ wordSupport x`, the zero-pair subshells satisfy
`i - 3 ≤ #A + 2 * #B + 3 * #C ≤ i - 2`, where `A = shellPairZeroA P i r s x`,
`B = shellPairZeroB P i r s x`, and `C = shellPairZeroC P i r s x`. -/
theorem shellPairZero_card_bounds {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) {x : BinaryWord n} (hx : x ∈ P)
    {i : ℕ} (hxi : hammingNorm x = i)
    {r s : Fin n} (hr : r ∈ wordSupport x) (hs : s ∈ wordSupport x) (hrs : r ≠ s) :
    i - 3 ≤ #(shellPairZeroA P i r s x) + 2 * #(shellPairZeroB P i r s x) +
        3 * #(shellPairZeroC P i r s x) ∧
      #(shellPairZeroA P i r s x) + 2 * #(shellPairZeroB P i r s x) +
        3 * #(shellPairZeroC P i r s x) ≤ i - 2 := by
  let Px := P.image (· + x)
  have hPx : IsPuncturedPreparataCode Px := hP.translate x
  have hredPx : IsReducedCode Px :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨x, hx, binaryWord_add_self x⟩)
  rcases isPuncturedPreparataCode_iff_card_eq.mp hP with ⟨m, hm, hm4, hn, hdP, _⟩
  rcases punctured_length_props hm hm4 hn with ⟨hn15, _, hdvd3, hpos_l⟩
  have hdistPx : ∀ u ∈ Px, ∀ v ∈ Px, u ≠ v → 5 ≤ hammingDist u v := fun _ hu _ hv huv ↦
    hPx.le_hammingDist hu hv huv
  have hdesPx := lemma1_puncturedPreparata_weightFive_isTDesign hPx hredPx
  let S := wordSupport x
  have hS_card : #S = i := by rw [card_wordSupport, hxi]
  let T : Finset (Fin n) := {r, s}
  have hT2 : #T = 2 := Finset.card_pair hrs
  have hTS : T ⊆ S := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hs)
  have hi2 : 2 ≤ i := by rw [← hS_card, ← hT2]; exact Finset.card_le_card hTS
  have hST_card : #(S \ T) = i - 2 := by rw [Finset.card_sdiff_of_subset hTS, hS_card, hT2]
  let A := shellPairZeroA P i r s x
  let B := shellPairZeroB P i r s x
  let C := shellPairZeroC P i r s x
  let ABC := A ∪ (B ∪ C)
  have hABC_props : ∀ y ∈ ABC,
      y ∈ P ∧ hammingDist x y = 5 ∧ y r = 0 ∧ y s = 0 ∧
        ((y ∈ A → #((S \ T) \ wordSupport y) = 1) ∧
          (y ∈ B → #((S \ T) \ wordSupport y) = 2) ∧
          (y ∈ C → #((S \ T) \ wordSupport y) = 3)) := by
    have hcounts := lemma2_adjWeightShell_counts hP (i := i) (x := x)
    intro y hy
    have hfrom_shell : ∀ {j k : ℕ}, y ∈ adjWeightShell P i j x → y r = 0 → y s = 0 →
        #(S \ wordSupport y) = k →
        y ∈ P ∧ hammingDist x y = 5 ∧ y r = 0 ∧ y s = 0 ∧
          #((S \ T) \ wordSupport y) = k - 2 := by
      intro j k hy_sh hyr hys hk
      rcases mem_adjWeightShell.mp hy_sh with ⟨_, hyP, _, hdy⟩
      rw [hdP] at hdy
      have hTy : T ⊆ S \ wordSupport y := Finset.insert_subset
        (Finset.mem_sdiff.mpr ⟨hr, notMem_wordSupport_iff_eq_zero.mpr hyr⟩)
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_sdiff.mpr ⟨hs, notMem_wordSupport_iff_eq_zero.mpr hys⟩))
      have hrew : (S \ T) \ wordSupport y = (S \ wordSupport y) \ T := by ext a; simp; tauto
      refine ⟨hyP, hdy, hyr, hys, ?_⟩
      rw [hrew, Finset.card_sdiff_of_subset hTy, hk, hT2]
    rcases Finset.mem_union.mp hy with hyA | hyBC
    · rcases mem_shellPairZeroA.mp hyA with ⟨hy_sh, hyr, hys⟩
      obtain ⟨hyP, hdy, _, _, hcard⟩ := hfrom_shell hy_sh hyr hys (hcounts.1 y hy_sh).1
      refine ⟨hyP, hdy, hyr, hys, fun _ ↦ hcard, fun hyB ↦ ?_, fun hyC ↦ ?_⟩
      · exfalso
        have hc3 := (hcounts.1 y hy_sh).1
        have hc4 := (hcounts.2.1 y (mem_shellPairZeroB.mp hyB).1).1
        omega
      · exfalso
        have hc3 := (hcounts.1 y hy_sh).1
        have hc5 := (hcounts.2.2 y (mem_shellPairZeroC.mp hyC).1).1
        omega
    · rcases Finset.mem_union.mp hyBC with hyB | hyC
      · rcases mem_shellPairZeroB.mp hyB with ⟨hy_sh, hyr, hys⟩
        obtain ⟨hyP, hdy, _, _, hcard⟩ := hfrom_shell hy_sh hyr hys (hcounts.2.1 y hy_sh).1
        refine ⟨hyP, hdy, hyr, hys, fun hyA ↦ ?_, fun _ ↦ hcard, fun hyC ↦ ?_⟩
        · exfalso
          have hc4 := (hcounts.2.1 y hy_sh).1
          have hc3 := (hcounts.1 y (mem_shellPairZeroA.mp hyA).1).1
          omega
        · exfalso
          have hc4 := (hcounts.2.1 y hy_sh).1
          have hc5 := (hcounts.2.2 y (mem_shellPairZeroC.mp hyC).1).1
          omega
      · rcases mem_shellPairZeroC.mp hyC with ⟨hy_sh, hyr, hys⟩
        obtain ⟨hyP, hdy, _, _, hcard⟩ := hfrom_shell hy_sh hyr hys (hcounts.2.2 y hy_sh).1
        refine ⟨hyP, hdy, hyr, hys, fun hyA ↦ ?_, fun hyB ↦ ?_, fun _ ↦ hcard⟩
        · exfalso
          have hc5 := (hcounts.2.2 y hy_sh).1
          have hc3 := (hcounts.1 y (mem_shellPairZeroA.mp hyA).1).1
          omega
        · exfalso
          have hc5 := (hcounts.2.2 y hy_sh).1
          have hc4 := (hcounts.2.1 y (mem_shellPairZeroB.mp hyB).1).1
          omega
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    have := (hABC_props y (Finset.mem_union_left _ hyA)).2.2.2.2
    have h1 := this.1 hyA
    have h2 := this.2.1 hyB
    omega
  have hdisj_AC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro y hyA hyC
    have := (hABC_props y (Finset.mem_union_left _ hyA)).2.2.2.2
    have h1 := this.1 hyA
    have h3 := this.2.2 hyC
    omega
  have hdisj_BC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro y hyB hyC
    have := (hABC_props y (Finset.mem_union_right _ (Finset.mem_union_left _ hyB))).2.2.2.2
    have h2 := this.2.1 hyB
    have h3 := this.2.2 hyC
    omega
  have hdisj_ABC : (ABC : Set (BinaryWord n)).PairwiseDisjoint
      (fun y ↦ (S \ T) \ wordSupport y) := by
    intro u hu v hv huv
    rw [Finset.mem_coe] at hu hv
    rcases hABC_props u hu with ⟨huP, hdxu, hur, hus, _⟩
    rcases hABC_props v hv with ⟨hvP, hdxv, hvr, hvs, _⟩
    simp only [Function.onFun, T, S]
    exact (lemma3_disjoint_zero_and_one_coords hP huP hvP huv hr hs hrs
      hur hus hvr hvs hdxu hdxv).1
  let U := ABC.biUnion (fun y ↦ (S \ T) \ wordSupport y)
  have hU_card : #U = #A + 2 * #B + 3 * #C := by
    dsimp [U]
    rw [Finset.card_biUnion hdisj_ABC,
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_AB, hdisj_AC⟩),
      Finset.sum_union hdisj_BC]
    have hsumA : ∑ y ∈ A, #((S \ T) \ wordSupport y) = #A := by
      have h1 : ∀ y ∈ A, #((S \ T) \ wordSupport y) = 1 := fun y hy ↦
        (hABC_props y (Finset.mem_union_left _ hy)).2.2.2.2.1 hy
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hsumB : ∑ y ∈ B, #((S \ T) \ wordSupport y) = 2 * #B := by
      have h2 : ∀ y ∈ B, #((S \ T) \ wordSupport y) = 2 := fun y hy ↦
        (hABC_props y (Finset.mem_union_right _ (Finset.mem_union_left _ hy))).2.2.2.2.2.1 hy
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumC : ∑ y ∈ C, #((S \ T) \ wordSupport y) = 3 * #C := by
      have h3 : ∀ y ∈ C, #((S \ T) \ wordSupport y) = 3 := fun y hy ↦
        (hABC_props y (Finset.mem_union_right _ (Finset.mem_union_right _ hy))).2.2.2.2.2.2 hy
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsumA, hsumB, hsumC, add_assoc]
  have hU_sub : U ⊆ S \ T := by
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨y, _, hjy⟩
    exact (Finset.mem_sdiff.mp hjy).1
  have hub : #A + 2 * #B + 3 * #C ≤ i - 2 := by
    rw [← hU_card, ← hST_card]
    exact Finset.card_le_card hU_sub
  obtain ⟨t₀, ht₀, _⟩ := corollary1_existsUnique_zero_coord hPx hredPx hrs
  have hST_diff_sub : (S \ T) \ U ⊆ {t₀} := by
    intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hjST, hjU⟩
    rcases Finset.mem_sdiff.mp hjST with ⟨hjS, hjT⟩
    rw [Finset.mem_singleton]
    by_contra hjt₀
    let F := (weightSupportBlocks Px 5).filter (T ⊆ ·)
    have hF_card : #F = (n - 3) / 3 := hdesPx.card_filter_subset_eq hT2
    obtain ⟨β, hβF⟩ := Finset.card_pos.mp (by omega : 0 < #F)
    have hdisjF : (F : Set (Finset (Fin n))).PairwiseDisjoint (· \ T) := by
      intro β₁ hβ₁ β₂ hβ₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at hβ₁ hβ₂
      simp only [Function.onFun]
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have hsub : (β₁ \ T) ∩ (β₂ \ T) = (β₁ ∩ β₂) \ T := by ext a; simp; tauto
      rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_inter hβ₁.2 hβ₂.2), hT2]
      have hle := card_inter_le_two_of_mem_weightSupportBlocks_five hdistPx hβ₁.1 hβ₂.1 hne
      omega
    have hcardF3 : ∀ γ ∈ F, #(γ \ T) = 3 := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγW, hTγ⟩
      rcases mem_weightSupportBlocks.mp hγW with ⟨u, hu, rfl⟩
      rw [Finset.card_sdiff_of_subset hTγ, card_wordSupport, (mem_weightSubcode.mp hu).2, hT2]
    let UF := F.biUnion (· \ T)
    have ht₀_not_UF : t₀ ∉ UF := by
      simp only [UF, Finset.mem_biUnion, F, Finset.mem_filter, mem_weightSupportBlocks,
        not_exists, not_and]
      rintro γ ⟨⟨w, hw, rfl⟩, hTw⟩ hswt₀
      rcases Finset.mem_sdiff.mp hswt₀ with ⟨ht₀w, _⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hTw
      have h0 := ht₀ w hw ⟨mem_wordSupport_iff_eq_one.mp hTw.1,
        mem_wordSupport_iff_eq_one.mp hTw.2⟩
      exact notMem_wordSupport_iff_eq_zero.mpr h0 ht₀w
    have ht₀_not_T : t₀ ∉ T := by
      rcases Finset.mem_filter.mp hβF with ⟨hβW, hTβ⟩
      rcases mem_weightSupportBlocks.mp hβW with ⟨w, hw, hsupp⟩
      have hTw : T ⊆ wordSupport w := hsupp ▸ hTβ
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hTw
      have h0 := ht₀ w hw ⟨mem_wordSupport_iff_eq_one.mp hTw.1,
        mem_wordSupport_iff_eq_one.mp hTw.2⟩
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
      have h1 : #UF = n - 3 := by
        dsimp [UF]
        rw [Finset.card_biUnion hdisjF, Finset.sum_congr rfl hcardF3, Finset.sum_const,
          smul_eq_mul, hF_card]
        rcases hdvd3 with ⟨q, hq⟩
        omega
      have ht₀_mem : t₀ ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t₀, ht₀_not_T⟩
      rw [h1, Finset.card_erase_of_mem ht₀_mem,
        Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT2]
      omega
    have hUF_eq : UF = (Finset.univ \ T).erase t₀ :=
      Finset.eq_of_subset_of_card_le hUF_sub (Nat.le_of_eq hUF_card.symm)
    have hj_UF : j ∈ UF := by
      rw [hUF_eq]
      exact Finset.mem_erase.mpr ⟨hjt₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjT⟩⟩
    rcases Finset.mem_biUnion.mp hj_UF with ⟨γ, hγF, hjγT⟩
    rcases Finset.mem_filter.mp hγF with ⟨hγW, hTγ⟩
    rcases mem_weightSupportBlocks.mp hγW with ⟨w, hwW, rfl⟩
    rcases mem_weightSubcode.mp hwW with ⟨hwPx, hww5⟩
    rcases Finset.mem_image.mp hwPx with ⟨y, hyP, rfl⟩
    have hdy : hammingDist x y = 5 := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm_add, hww5]
    have hcoord0 : ∀ a ∈ S, a ∈ wordSupport (y + x) → y a = 0 := by
      intro a haS haw
      have hxa : x a = 1 := mem_wordSupport_iff_eq_one.mp haS
      have hwa : (y + x) a = 1 := mem_wordSupport_iff_eq_one.mp haw
      change y a + x a = 1 at hwa
      generalize y a = ya at hwa
      rw [hxa] at hwa
      revert ya hwa
      decide
    have hyr : y r = 0 := hcoord0 r hr (hTγ (by simp [T]))
    have hys : y s = 0 := hcoord0 s hs (hTγ (by simp [T]))
    have hyj : y j = 0 := hcoord0 j hjS (Finset.mem_sdiff.mp hjγT).1
    have hsub_Z : ({r, s, j} : Finset (Fin n)) ⊆ S \ wordSupport y := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hr, notMem_wordSupport_iff_eq_zero.mpr hyr⟩
      · exact Finset.mem_sdiff.mpr ⟨hs, notMem_wordSupport_iff_eq_zero.mpr hys⟩
      · exact Finset.mem_sdiff.mpr ⟨hjS, notMem_wordSupport_iff_eq_zero.mpr hyj⟩
    have hj_not_rs : j ≠ r ∧ j ≠ s := by
      simpa [T, Finset.mem_insert, Finset.mem_singleton, not_or] using hjT
    have hcard_rsj : #({r, s, j} : Finset (Fin n)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hrs, hj_not_rs.1.symm]),
        Finset.card_pair hj_not_rs.2.symm]
    have h1 := card_sdiff_add_card_sdiff_eq_hammingDist x y
    have h2 := hammingNorm_add_card_sdiff_eq x y
    change #(S \ wordSupport y) + #(wordSupport y \ wordSupport x) = hammingDist x y at h1
    change hammingNorm y + #(S \ wordSupport y) =
      hammingNorm x + #(wordSupport y \ wordSupport x) at h2
    have hZ_le_i : #(S \ wordSupport y) ≤ i := by
      rw [← hS_card]
      exact Finset.card_le_card Finset.sdiff_subset
    have h3 : 3 ≤ #(S \ wordSupport y) := hcard_rsj ▸ Finset.card_le_card hsub_Z
    have h5 : #(S \ wordSupport y) ≤ 5 := by omega
    have hy_ABC : y ∈ ABC := by
      rcases (by omega :
          #(S \ wordSupport y) = 3 ∨ #(S \ wordSupport y) = 4 ∨ #(S \ wordSupport y) = 5) with
        hZ3 | hZ4 | hZ5
      · refine Finset.mem_union_left _ (mem_shellPairZeroA.mpr ⟨?_, hyr, hys⟩)
        rw [mem_adjWeightShell, hdP]
        exact ⟨hxi, hyP, by omega, hdy⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_left _
          (mem_shellPairZeroB.mpr ⟨?_, hyr, hys⟩))
        rw [mem_adjWeightShell, hdP]
        exact ⟨hxi, hyP, by omega, hdy⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_right _
          (mem_shellPairZeroC.mpr ⟨?_, hyr, hys⟩))
        rw [mem_adjWeightShell, hdP]
        exact ⟨hxi, hyP, by omega, hdy⟩
    exact hjU (Finset.mem_biUnion.mpr ⟨y, hy_ABC,
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hjS, hjT⟩,
        notMem_wordSupport_iff_eq_zero.mpr hyj⟩⟩)
  have hdiff_le1 : #((S \ T) \ U) ≤ 1 := (Finset.card_le_card hST_diff_sub).trans (by simp)
  rw [Finset.card_sdiff_of_subset hU_sub, hST_card, hU_card] at hdiff_le1
  have hlb : i - 3 ≤ #A + 2 * #B + 3 * #C := by omega
  exact ⟨hlb, hub⟩

/-- **Lemma 4** (`main.tex` line 246): Let `x ∈ P` be an arbitrary codeword of weight `i`
(`hammingNorm x = i`) from a punctured Preparata code `P`. Then:
$$(i - 3) \binom{i}{2} \le 3 |D_{i,i-1}(x)| + 12 |D_{i,i-3}(x)| + 30 |D_{i,i-5}(x)|
  \le (i - 2) \binom{i}{2}.$$ -/
theorem lemma4_adjWeightShell_bounds {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) {x : BinaryWord n} (hx : x ∈ P)
    {i : ℕ} (hxi : hammingNorm x = i) :
    (i - 3) * i.choose 2 ≤
        3 * #(adjWeightShell P i (i - 1) x) +
          12 * #(adjWeightShell P i (i - 3) x) +
          30 * #(adjWeightShell P i (i - 5) x) ∧
      3 * #(adjWeightShell P i (i - 1) x) +
          12 * #(adjWeightShell P i (i - 3) x) +
          30 * #(adjWeightShell P i (i - 5) x) ≤
        (i - 2) * i.choose 2 := by
  let S := wordSupport x
  have hS_card : #S = i := by rw [card_wordSupport, hxi]
  let Z : BinaryWord n → Finset (Fin n) := fun y ↦ S \ wordSupport y
  have hsum_shell : ∀ (j k : ℕ),
      (∀ y ∈ adjWeightShell P i j x, #(Z y) = k) →
      (∑ T ∈ S.powersetCard 2, #((adjWeightShell P i j x).filter fun y ↦ T ⊆ Z y)) =
        k.choose 2 * #(adjWeightShell P i j x) := by
    intro j k hcard
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hper_y : ∀ y ∈ adjWeightShell P i j x,
        (∑ T ∈ S.powersetCard 2, if T ⊆ Z y then (1 : ℕ) else 0) = k.choose 2 := by
      intro y hy
      rw [← Finset.card_filter]
      have hpow_eq : (S.powersetCard 2).filter (fun T ↦ T ⊆ Z y) = (Z y).powersetCard 2 := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        have hZS : Z y ⊆ S := Finset.sdiff_subset
        exact ⟨fun ⟨⟨_, hT2⟩, hTZ⟩ ↦ ⟨hTZ, hT2⟩, fun ⟨hTZ, hT2⟩ ↦ ⟨⟨hTZ.trans hZS, hT2⟩, hTZ⟩⟩
      rw [hpow_eq, Finset.card_powersetCard, hcard y hy]
    rw [Finset.sum_congr rfl hper_y, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcounts := lemma2_adjWeightShell_counts hP (i := i) (x := x)
  have hsumA := hsum_shell (i - 1) 3 fun y hy ↦ (hcounts.1 y hy).1
  have hsumB := hsum_shell (i - 3) 4 fun y hy ↦ (hcounts.2.1 y hy).1
  have hsumC := hsum_shell (i - 5) 5 fun y hy ↦ (hcounts.2.2 y hy).1
  have hchoose3 : (3 : ℕ).choose 2 = 3 := by decide
  have hchoose4 : (4 : ℕ).choose 2 = 6 := by decide
  have hchoose5 : (5 : ℕ).choose 2 = 10 := by decide
  rw [hchoose3] at hsumA
  rw [hchoose4] at hsumB
  rw [hchoose5] at hsumC
  have hper_T : ∀ T ∈ S.powersetCard 2,
      i - 3 ≤
          #((adjWeightShell P i (i - 1) x).filter fun y ↦ T ⊆ Z y) +
            2 * #((adjWeightShell P i (i - 3) x).filter fun y ↦ T ⊆ Z y) +
            3 * #((adjWeightShell P i (i - 5) x).filter fun y ↦ T ⊆ Z y) ∧
        #((adjWeightShell P i (i - 1) x).filter fun y ↦ T ⊆ Z y) +
            2 * #((adjWeightShell P i (i - 3) x).filter fun y ↦ T ⊆ Z y) +
            3 * #((adjWeightShell P i (i - 5) x).filter fun y ↦ T ⊆ Z y) ≤
          i - 2 := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hT2⟩
    rcases Finset.card_eq_two.mp hT2 with ⟨r, s, hrs, rfl⟩
    have hr : r ∈ wordSupport x := hTS (by simp)
    have hs : s ∈ wordSupport x := hTS (by simp)
    have hfilt_eq : ∀ j : ℕ,
        ((adjWeightShell P i j x).filter fun y ↦ {r, s} ⊆ Z y) =
          (adjWeightShell P i j x).filter fun y ↦ y r = 0 ∧ y s = 0 := by
      intro j
      ext y
      simp only [Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff, Z, S,
        Finset.mem_sdiff, hr, hs, true_and, notMem_wordSupport_iff_eq_zero]
    rw [hfilt_eq (i - 1), hfilt_eq (i - 3), hfilt_eq (i - 5)]
    exact shellPairZero_card_bounds hP hx hxi hr hs hrs
  have hlb := Finset.sum_le_sum fun T hT ↦ (hper_T T hT).1
  have hub := Finset.sum_le_sum fun T hT ↦ (hper_T T hT).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsumA, hsumB, hsumC,
    Finset.sum_const, Finset.card_powersetCard, hS_card, smul_eq_mul, mul_comm (i.choose 2)]
    at hlb hub
  omega

end Lemma4

end Papers.arxiv_0902_2316
