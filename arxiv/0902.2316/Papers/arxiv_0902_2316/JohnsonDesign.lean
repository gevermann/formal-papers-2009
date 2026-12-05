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

public import Papers.arxiv_0902_2316.Defs

/-!
# Johnson Sphere-Packing Bound and Semakov–Zinoviev–Zaitsev Design Theorems

Double-counting proof of the Johnson / Semakov–Zinoviev–Zaitsev optimality bound and minimal-weight
design theorems ([1], Semakov–Zinoviev–Zaitsev 1971) for punctured Preparata codes ($d = 5$,
$n = 2^m - 1$, $m \ge 4$ even) and Preparata codes ($d = 6$, $n = 2^m$, $m \ge 4$ even):

1. **Disjointness of weight-5 supports above a pair**: in any reduced binary code `P` of length `n`
   with pairwise distance at least `5`, for every `2`-element subset `T ⊆ Fin n`, the sets `β \ T`
   for `β ∈ weightSupportBlocks P 5` with `T ⊆ β` are pairwise disjoint `3`-element subsets of
   `Finset.univ \ T`, so `3 * #((weightSupportBlocks P 5).filter (T ⊆ ·)) ≤ n - 2`.
2. **Pointwise and global Johnson weight inequality**: for every `y : BinaryWord n`,
   `johnsonWeight P n y = n * (a 0 y + a 1 y) + 3 * a 2 y + 3 * a 3 y ≤ n` whenever `3 ∣ n` and
   `3 ≤ n`. Summing over all `y ∈ E^n` yields `P.card * (n + 1) ^ 2 ≤ 2 ^ (n + 1)`, so for
   `n = 2 ^ m - 1` (`4 ≤ m`), `P.card ≤ 2 ^ (n + 1 - 2 * m)`.
3. **Semakov–Zinoviev–Zaitsev Theorem for $d = 5$ (Lemma 1)**: when equality
   `P.card = 2 ^ (n + 1 - 2 * m)` holds and `0 ∈ P`, `johnsonWeight P n y = n` holds for every
   weight-`2` word `y`, forcing `#((weightSupportBlocks P 5).filter (T ⊆ ·)) = (n - 3) / 3` for
   every `2`-subset `T`, so `weightSupportBlocks P 5` forms a `2`-(n, 5, (n - 3) / 3)-design.
4. **Puncturing and Semakov–Zinoviev–Zaitsev Theorem for $d = 6$ (Lemma 5)**: puncturing any
   reduced binary code `C` of length `n = 2 ^ m` (`Even m`, `4 ≤ m`) and pairwise distance at
   least `6` at coordinate `p : Fin n` yields a code of length `n - 1 = 2 ^ m - 1` of the same
   cardinality and pairwise distance at least `5`, giving `C.card ≤ 2 ^ (n - 2 * m)`; when
   `C.card = 2 ^ (n - 2 * m)` and `0 ∈ C`, the weight-`6` supports of `C` containing `{p, r, s}`
   biject onto the weight-`5` supports of the `p`-punctured code containing `{r', s'}`, so
   `weightSupportBlocks C 6` forms a `3`-(n, 6, (n - 4) / 3)-design.

## Main declarations

- `Papers.«arxiv-0902.2316».three_dvd_two_pow_sub_one_of_even`
- `Papers.«arxiv-0902.2316».card_filter_weightSupportBlocks_five_le`
- `Papers.«arxiv-0902.2316».card_mul_sq_succ_le_two_pow_of_five_le_dist`
- `Papers.«arxiv-0902.2316».card_le_puncturedPreparata_bound`
- `Papers.«arxiv-0902.2316».isTDesign_weightSupportBlocks_five_of_card_eq`
- `Papers.«arxiv-0902.2316».punctureCodeAt`
- `Papers.«arxiv-0902.2316».extendParityCode`
- `Papers.«arxiv-0902.2316».card_le_preparata_bound`
- `Papers.«arxiv-0902.2316».isTDesign_weightSupportBlocks_six_of_card_eq`

## Source correspondence

- `main.tex`, Section 1 (lines 174–186), Section 2 Lemma 1
  (lines 194–196), and Section 3 Lemma 5 (lines 402–405).
-/

public section

namespace Papers.arxiv_0902_2316

open Finset Function TauCeti PaperLib.InformationTheory.Coding

/-! ### 1. Arithmetic Divisibility and Binomial Identities -/

section ArithmeticHelpers

/-- For every even natural number `m`, `3` divides `2 ^ m - 1`. -/
theorem three_dvd_two_pow_sub_one_of_even {m : ℕ} (hm : Even m) :
    3 ∣ 2 ^ m - 1 := by
  rcases hm with ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    have hpow : 2 ^ (k + 1 + (k + 1)) = 4 * 2 ^ (k + k) := by ring
    have hpos : 1 ≤ 2 ^ (k + k) := Nat.one_le_two_pow
    refine ⟨4 * q + 1, ?_⟩
    omega

/-- For every even `m ≥ 4` and `n = 2 ^ m - 1`, we have `15 ≤ n`, `3 ∣ n`, and `3 ∣ (n - 3)`. -/
theorem punctured_length_props {m n : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hn : n = 2 ^ m - 1) :
    15 ≤ n ∧ 3 ∣ n ∧ 3 ∣ (n - 3) ∧ 0 < (n - 3) / 3 := by
  have h16 : 16 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm4
  have hdvd : 3 ∣ n := hn ▸ three_dvd_two_pow_sub_one_of_even hm
  rcases hdvd with ⟨q, hq⟩
  refine ⟨by omega, ⟨q, hq⟩, ⟨q - 1, by omega⟩, by omega⟩

/-- For every `m ≥ 4`, `2 * m ≤ 2 ^ m`. -/
theorem two_mul_le_two_pow {m : ℕ} (hm4 : 4 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m, hm4 using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    linarith

/-- The cardinality of the binary Hamming space `BinaryWord n` is `2 ^ n`. -/
theorem card_binaryWord (n : ℕ) : Fintype.card (BinaryWord n) = 2 ^ n := by
  simp

/-- Binomial combination identity: for `2 ≤ n`,
`2 * (n * (1 + n) + 3 * n.choose 2 + 3 * n.choose 3) = n * (n + 1) ^ 2`. -/
theorem two_mul_johnson_sphere_sum_eq {n : ℕ} (hn : 2 ≤ n) :
    2 * (n * (1 + n) + 3 * n.choose 2 + 3 * n.choose 3) = n * (n + 1) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right, mul_comm,
        Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 2)).two_dvd]
      rfl
    rw [Nat.choose_succ_succ (m + 2) 1, Nat.choose_succ_succ (m + 2) 2, Nat.choose_one_right]
    nlinarith

end ArithmeticHelpers

/-! ### 2. Weight-5 Support Packing and the Johnson Bound for $d = 5$ -/

section JohnsonBoundFive

variable {n : ℕ}

/-- In a binary code `P` with pairwise distance at least `5`, any two distinct weight-`5`
support blocks `β₁, β₂ ∈ weightSupportBlocks P 5` intersect in at most `2` coordinates. -/
theorem card_inter_le_two_of_mem_weightSupportBlocks_five {P : Finset (BinaryWord n)}
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    {β₁ β₂ : Finset (Fin n)} (hβ₁ : β₁ ∈ weightSupportBlocks P 5)
    (hβ₂ : β₂ ∈ weightSupportBlocks P 5) (hne : β₁ ≠ β₂) :
    #(β₁ ∩ β₂) ≤ 2 := by
  rcases mem_weightSupportBlocks.mp hβ₁ with ⟨u₁, hu₁, rfl⟩
  rcases mem_weightSupportBlocks.mp hβ₂ with ⟨u₂, hu₂, rfl⟩
  rcases mem_weightSubcode.mp hu₁ with ⟨hu₁P, hw₁⟩
  rcases mem_weightSubcode.mp hu₂ with ⟨hu₂P, hw₂⟩
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (h ▸ rfl)
  have hd := hdist u₁ hu₁P u₂ hu₂P hu_ne
  have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter u₁ u₂
  omega

/-- For any `2`-element subset `T ⊆ Fin n` and any binary code `P` with pairwise distance at least
`5`, the sets `β \ T` for `β ∈ (weightSupportBlocks P 5).filter (T ⊆ ·)` are pairwise disjoint
`3`-element subsets of `Finset.univ \ T`, so
`3 * #((weightSupportBlocks P 5).filter (T ⊆ ·)) ≤ n - 2`. -/
theorem three_mul_card_filter_weightSupportBlocks_five_le {P : Finset (BinaryWord n)}
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    {T : Finset (Fin n)} (hT : #T = 2) :
    3 * #((weightSupportBlocks P 5).filter (T ⊆ ·)) ≤ n - 2 := by
  let F := (weightSupportBlocks P 5).filter (T ⊆ ·)
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint (· \ T) := by
    intro β₁ hβ₁ β₂ hβ₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hβ₁ hβ₂
    simp only [Function.onFun]
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hsub : (β₁ \ T) ∩ (β₂ \ T) = (β₁ ∩ β₂) \ T := by
      ext i; simp; tauto
    rw [hsub]
    have hT_sub : T ⊆ β₁ ∩ β₂ := Finset.subset_inter hβ₁.2 hβ₂.2
    rw [Finset.card_sdiff_of_subset hT_sub, hT]
    have hle := card_inter_le_two_of_mem_weightSupportBlocks_five hdist hβ₁.1 hβ₂.1 hne
    omega
  have hcard_sdiff : ∀ β ∈ F, #(β \ T) = 3 := by
    intro β hβ
    rcases Finset.mem_filter.mp hβ with ⟨hβW, hTβ⟩
    rcases mem_weightSupportBlocks.mp hβW with ⟨u, hu, rfl⟩
    have hw : #(wordSupport u) = 5 := by
      rw [card_wordSupport]; exact (mem_weightSubcode.mp hu).2
    rw [Finset.card_sdiff_of_subset hTβ, hw, hT]
  have hbiUnion_card : #(F.biUnion (· \ T)) = 3 * #F := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_sdiff, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hsub_univ : F.biUnion (· \ T) ⊆ Finset.univ \ T := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨β, _, hiβ⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hiβ).2⟩
  have hle := Finset.card_le_card hsub_univ
  rw [hbiUnion_card, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
    Fintype.card_fin, hT] at hle
  exact hle

/-- When `3 ∣ (n - 3)`, for every `2`-element subset `T ⊆ Fin n` and every binary code `P` with
pairwise distance at least `5`, `#((weightSupportBlocks P 5).filter (T ⊆ ·)) ≤ (n - 3) / 3`. -/
theorem card_filter_weightSupportBlocks_five_le {P : Finset (BinaryWord n)}
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    (hdvd : 3 ∣ n - 3) {T : Finset (Fin n)} (hT : #T = 2) :
    #((weightSupportBlocks P 5).filter (T ⊆ ·)) ≤ (n - 3) / 3 := by
  have h1 := three_mul_card_filter_weightSupportBlocks_five_le hdist hT
  have h2 : 2 ≤ n := by
    have := Finset.card_le_univ T
    simpa [hT] using this
  rcases hdvd with ⟨q, hq⟩
  omega

private def sphereCount (P : Finset (BinaryWord n)) (r : ℕ) (y : BinaryWord n) : ℕ :=
  #(P.filter fun c ↦ hammingDist y c = r)

private def johnsonWeight (P : Finset (BinaryWord n)) (y : BinaryWord n) : ℕ :=
  n * (sphereCount P 0 y + sphereCount P 1 y) + 3 * sphereCount P 2 y + 3 * sphereCount P 3 y

private lemma sphereCount_two_zero_eq_card_filter {P : Finset (BinaryWord n)}
    (h0 : (0 : BinaryWord n) ∈ P)
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    {y : BinaryWord n} (hy : hammingNorm y = 2) :
    sphereCount P 3 y = #((weightSupportBlocks P 5).filter (wordSupport y ⊆ ·)) := by
  unfold sphereCount
  have heq : P.filter (fun c ↦ hammingDist y c = 3) =
      (weightSubcode P 5).filter (fun c ↦ wordSupport y ⊆ wordSupport c) := by
    ext c
    simp only [Finset.mem_filter, mem_weightSubcode]
    refine ⟨fun ⟨hcP, hdyc⟩ ↦ ⟨⟨hcP, ?_⟩, ?_⟩, fun ⟨⟨hcP, hwc⟩, hsub⟩ ↦ ⟨hcP, ?_⟩⟩
    · have hc0 : c ≠ 0 := by
        rintro rfl
        rw [hammingDist_zero_right, hy] at hdyc
        omega
      have hd0 : 5 ≤ hammingNorm c := by
        simpa [hammingDist_zero_left] using hdist 0 h0 c hcP hc0.symm
      have htri : hammingNorm c ≤ hammingNorm y + hammingDist y c := by
        simpa [hammingDist_zero_left] using hammingDist_triangle (0 : BinaryWord n) y c
      omega
    · have hwc : hammingNorm c = 5 := by
        have hc0 : c ≠ 0 := by
          rintro rfl; rw [hammingDist_zero_right, hy] at hdyc; omega
        have hd0 : 5 ≤ hammingNorm c := by
          simpa [hammingDist_zero_left] using hdist 0 h0 c hcP hc0.symm
        have htri : hammingNorm c ≤ hammingNorm y + hammingDist y c := by
          simpa [hammingDist_zero_left] using hammingDist_triangle (0 : BinaryWord n) y c
        omega
      have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter y c
      rw [hy, hwc, hdyc] at h1
      have hinter : #(wordSupport y ∩ wordSupport c) = #(wordSupport y) := by
        rw [card_wordSupport, hy]; omega
      have heq_inter : wordSupport y ∩ wordSupport c = wordSupport y :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact heq_inter ▸ Finset.inter_subset_right
    · have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter y c
      rw [Finset.inter_eq_left.mpr hsub, card_wordSupport, hy, hwc] at h1
      omega
  rw [heq, weightSupportBlocks_def, Finset.filter_image,
    Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp]

private lemma sphereCount_translate (P : Finset (BinaryWord n)) (r : ℕ)
    (y c₀ : BinaryWord n) :
    sphereCount (P.image (· + c₀)) r (y + c₀) = sphereCount P r y := by
  unfold sphereCount
  rw [Finset.filter_image]
  have hinj : Function.Injective (fun x : BinaryWord n ↦ x + c₀) := by
    intro x₁ x₂ h
    have := congrArg (· + c₀) h
    simpa [add_assoc] using this
  rw [Finset.card_image_of_injective _ hinj]
  congr 1
  ext c
  simp [hammingDist_add_right]

private lemma johnsonWeight_le_of_five_le_dist {P : Finset (BinaryWord n)}
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    (hn3 : 3 ≤ n) (hdvd : 3 ∣ n) (y : BinaryWord n) :
    johnsonWeight P y ≤ n := by
  by_cases h01 : ∃ c₀ ∈ P, hammingDist y c₀ ≤ 1
  · rcases h01 with ⟨c₀, hc₀P, hdc₀⟩
    have hother : ∀ c ∈ P, c ≠ c₀ → 4 ≤ hammingDist y c := by
      intro c hcP hne
      have hd5 := hdist c₀ hc₀P c hcP hne.symm
      have htri := hammingDist_triangle c₀ y c
      rw [hammingDist_comm c₀ y] at htri
      omega
    have ha2 : sphereCount P 2 y = 0 := by
      rw [sphereCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hcP hc2
      by_cases hcc₀ : c = c₀
      · subst hcc₀; omega
      · have := hother c hcP hcc₀; omega
    have ha3 : sphereCount P 3 y = 0 := by
      rw [sphereCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hcP hc3
      by_cases hcc₀ : c = c₀
      · subst hcc₀; omega
      · have := hother c hcP hcc₀; omega
    have ha01 : sphereCount P 0 y + sphereCount P 1 y ≤ 1 := by
      unfold sphereCount
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (by omega))]
      refine (Finset.card_le_card (s := _ ∪ _) (t := {c₀}) (fun c hc ↦ ?_)).trans
        (by simp)
      rw [Finset.mem_singleton]
      by_contra hne
      have := hother c (by
        rcases Finset.mem_union.mp hc with h | h <;> exact (Finset.mem_filter.mp h).1) hne
      rcases Finset.mem_union.mp hc with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    unfold johnsonWeight
    rw [ha2, ha3]
    have : n * (sphereCount P 0 y + sphereCount P 1 y) ≤ n * 1 :=
      Nat.mul_le_mul_left n ha01
    omega
  · push Not at h01
    have ha0 : sphereCount P 0 y = 0 := by
      rw [sphereCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hcP; have := h01 c hcP; omega
    have ha1 : sphereCount P 1 y = 0 := by
      rw [sphereCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hcP; have := h01 c hcP; omega
    by_cases h2 : ∃ c₀ ∈ P, hammingDist y c₀ = 2
    · rcases h2 with ⟨c₀, hc₀P, hdc₀⟩
      have hother : ∀ c ∈ P, c ≠ c₀ → 3 ≤ hammingDist y c := by
        intro c hcP hne
        have hd5 := hdist c₀ hc₀P c hcP hne.symm
        have htri := hammingDist_triangle c₀ y c
        rw [hammingDist_comm c₀ y] at htri
        omega
      have ha2 : sphereCount P 2 y = 1 := by
        unfold sphereCount
        have heq : P.filter (fun c ↦ hammingDist y c = 2) = {c₀} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hcP, hc2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hc₀P, hdc₀⟩⟩
          by_contra hne
          have := hother c hcP hne
          omega
        rw [heq, Finset.card_singleton]
      let P' := P.image (· + c₀)
      have h0' : (0 : BinaryWord n) ∈ P' := by
        refine Finset.mem_image.mpr ⟨c₀, hc₀P, binaryWord_add_self c₀⟩
      have hdist' : ∀ x ∈ P', ∀ z ∈ P', x ≠ z → 5 ≤ hammingDist x z := by
        intro x hx z hz hxz
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
        rw [hammingDist_add_right]
        exact hdist u hu v hv (fun h ↦ hxz (h ▸ rfl))
      have hy' : hammingNorm (y + c₀) = 2 := by
        rw [← hammingDist_eq_hammingNorm_add, hdc₀]
      have ha3_eq : sphereCount P 3 y =
          #((weightSupportBlocks P' 5).filter (wordSupport (y + c₀) ⊆ ·)) := by
        rw [← sphereCount_translate P 3 y c₀]
        exact sphereCount_two_zero_eq_card_filter h0' hdist' hy'
      have hT' : #(wordSupport (y + c₀)) = 2 := by
        rw [card_wordSupport, hy']
      have h3_mul := three_mul_card_filter_weightSupportBlocks_five_le hdist' hT'
      unfold johnsonWeight
      rw [ha0, ha1, ha2, ha3_eq]
      rcases hdvd with ⟨q, hq⟩
      omega
    · push Not at h2
      have ha2 : sphereCount P 2 y = 0 := by
        rw [sphereCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hcP; exact h2 c hcP
      let F := P.filter fun c ↦ hammingDist y c = 3
      have hdisj : (F : Set (BinaryWord n)).PairwiseDisjoint (fun c ↦ wordSupport (c + y)) := by
        intro c₁ hc₁ c₂ hc₂ hne
        rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
        simp only [Function.onFun]
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        have hd5 := hdist c₁ hc₁.1 c₂ hc₂.1 hne
        have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter (c₁ + y) (c₂ + y)
        have hw1 : hammingNorm (c₁ + y) = 3 := by
          rw [← hammingDist_eq_hammingNorm_add, hammingDist_comm, hc₁.2]
        have hw2 : hammingNorm (c₂ + y) = 3 := by
          rw [← hammingDist_eq_hammingNorm_add, hammingDist_comm, hc₂.2]
        have hd12 : hammingDist (c₁ + y) (c₂ + y) = hammingDist c₁ c₂ := hammingDist_add_right _ _ _
        omega
      have hcard3 : ∀ c ∈ F, #(wordSupport (c + y)) = 3 := by
        intro c hc
        rw [card_wordSupport, ← hammingDist_eq_hammingNorm_add, hammingDist_comm,
          (Finset.mem_filter.mp hc).2]
      have hbi : #(F.biUnion (fun c ↦ wordSupport (c + y))) = 3 * sphereCount P 3 y := by
        unfold sphereCount
        rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard3, Finset.sum_const,
          smul_eq_mul, mul_comm]
      have hle := Finset.card_le_univ (F.biUnion (fun c ↦ wordSupport (c + y)))
      rw [hbi, Fintype.card_fin] at hle
      unfold johnsonWeight
      rw [ha0, ha1, ha2]
      omega

private lemma sum_sphereCount_eq (P : Finset (BinaryWord n)) (r : ℕ) :
    ∑ y : BinaryWord n, sphereCount P r y = P.card * n.choose r := by
  unfold sphereCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ c ∈ P, (∑ y : BinaryWord n, if hammingDist y c = r then 1 else 0) = n.choose r := by
    intro c _
    rw [← Finset.card_filter]
    have hsph : (Finset.univ.filter fun y : BinaryWord n ↦ hammingDist y c = r) =
        TauCeti.hammingSphere c r := by
      ext y
      simp [TauCeti.mem_hammingSphere, hammingDist_comm]
    rw [hsph, TauCeti.card_hammingSphere]
    simp [TauCeti.hammingSphereVolume_def]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

private lemma two_mul_sum_johnsonWeight_eq (P : Finset (BinaryWord n)) (hn : 2 ≤ n) :
    2 * ∑ y : BinaryWord n, johnsonWeight P y = P.card * (n * (n + 1) ^ 2) := by
  have hsum : ∑ y : BinaryWord n, johnsonWeight P y =
      P.card * (n * (1 + n) + 3 * n.choose 2 + 3 * n.choose 3) := by
    unfold johnsonWeight
    simp_rw [Nat.mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sphereCount_eq]
    simp only [Nat.choose_zero_right, Nat.choose_one_right]
    ring
  rw [hsum]
  calc
    2 * (P.card * (n * (1 + n) + 3 * n.choose 2 + 3 * n.choose 3))
      = P.card * (2 * (n * (1 + n) + 3 * n.choose 2 + 3 * n.choose 3)) := by ring
    _ = P.card * (n * (n + 1) ^ 2) := by rw [two_mul_johnson_sphere_sum_eq hn]

/-- Johnson sphere-packing inequality for binary codes of minimum distance at least `5`:
whenever `3 ≤ n` and `3 ∣ n`, every binary code `P ⊆ E^n` with pairwise distance at least `5`
satisfies `P.card * (n + 1) ^ 2 ≤ 2 ^ (n + 1)`. -/
theorem card_mul_sq_succ_le_two_pow_of_five_le_dist {P : Finset (BinaryWord n)}
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    (hn3 : 3 ≤ n) (hdvd : 3 ∣ n) :
    P.card * (n + 1) ^ 2 ≤ 2 ^ (n + 1) := by
  have hsum_le : ∑ y : BinaryWord n, johnsonWeight P y ≤ 2 ^ n * n := by
    calc
      ∑ y : BinaryWord n, johnsonWeight P y
        ≤ ∑ _y : BinaryWord n, n :=
          Finset.sum_le_sum fun y _ ↦ johnsonWeight_le_of_five_le_dist hdist hn3 hdvd y
      _ = 2 ^ n * n := by simp
  have h2 := two_mul_sum_johnsonWeight_eq P (by omega)
  have hmul : P.card * (n + 1) ^ 2 * n ≤ 2 ^ (n + 1) * n := by
    calc
      P.card * (n + 1) ^ 2 * n = P.card * (n * (n + 1) ^ 2) := by ring
      _ = 2 * ∑ y : BinaryWord n, johnsonWeight P y := h2.symm
      _ ≤ 2 * (2 ^ n * n) := Nat.mul_le_mul_left 2 hsum_le
      _ = 2 ^ (n + 1) * n := by ring
  exact (Nat.mul_le_mul_right_iff (by omega : 0 < n)).mp hmul

/-- For `n = 2 ^ m - 1` with `Even m` and `4 ≤ m`, every binary code `P ⊆ E^n` with pairwise
Hamming distance at least `5` satisfies `P.card ≤ 2 ^ (n + 1 - 2 * m)`. -/
theorem card_le_puncturedPreparata_bound {m : ℕ} {P : Finset (BinaryWord n)}
    (hm : Even m) (hm4 : 4 ≤ m) (hn : n = 2 ^ m - 1)
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y) :
    P.card ≤ 2 ^ (n + 1 - 2 * m) := by
  rcases punctured_length_props hm hm4 hn with ⟨hn15, hdvd, _, _⟩
  have h1 := card_mul_sq_succ_le_two_pow_of_five_le_dist hdist (by omega) hdvd
  have hn1 : n + 1 = 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hsq : (n + 1) ^ 2 = 2 ^ (2 * m) := by
    rw [hn1, ← pow_mul, mul_comm]
  have h2m_le : 2 * m ≤ n + 1 := hn1 ▸ two_mul_le_two_pow hm4
  have hpow : 2 ^ (n + 1) = 2 ^ (n + 1 - 2 * m) * 2 ^ (2 * m) := by
    rw [← pow_add, Nat.sub_add_cancel h2m_le]
  rw [hsq, hpow] at h1
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < 2 ^ (2 * m))).mp h1

/-- **Semakov–Zinoviev–Zaitsev Design Theorem for $d = 5$ (Lemma 1)**: if `P ⊆ E^n` is a reduced
binary code of length `n = 2 ^ m - 1` (`Even m`, `4 ≤ m`) with pairwise distance at least `5` and
maximal cardinality `P.card = 2 ^ (n + 1 - 2 * m)`, then the weight-`5` codewords of `P` form a
`2`-(n, 5, (n - 3) / 3)-design. -/
theorem isTDesign_weightSupportBlocks_five_of_card_eq {m : ℕ} {P : Finset (BinaryWord n)}
    (hm : Even m) (hm4 : 4 ≤ m) (hn : n = 2 ^ m - 1) (hred : IsReducedCode P)
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    (hcard : P.card = 2 ^ (n + 1 - 2 * m)) :
    (weightSupportBlocks P 5).IsTDesign 2 n 5 ((n - 3) / 3) := by
  rcases punctured_length_props hm hm4 hn with ⟨hn15, hdvd, hdvd3, hpos⟩
  rw [Finset.isTDesign_iff]
  refine ⟨Fintype.card_fin n, hpos, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_weightSupportBlocks.mp hβ with ⟨u, hu, rfl⟩
    rw [card_wordSupport]
    exact (mem_weightSubcode.mp hu).2
  · have hsum_eq : ∑ y : BinaryWord n, johnsonWeight P y = ∑ _y : BinaryWord n, n := by
      have h2 := two_mul_sum_johnsonWeight_eq P (by omega)
      have hn1 : n + 1 = 2 ^ m := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      have hsq : (n + 1) ^ 2 = 2 ^ (2 * m) := by rw [hn1, ← pow_mul, mul_comm]
      have h2m_le : 2 * m ≤ n + 1 := hn1 ▸ two_mul_le_two_pow hm4
      have hpow : P.card * (n + 1) ^ 2 = 2 ^ (n + 1) := by
        rw [hcard, hsq, ← pow_add, Nat.sub_add_cancel h2m_le]
      have hmul : 2 * ∑ y : BinaryWord n, johnsonWeight P y = 2 * (2 ^ n * n) := by
        calc
          2 * ∑ y : BinaryWord n, johnsonWeight P y
            = P.card * (n + 1) ^ 2 * n := by linarith
          _ = 2 ^ (n + 1) * n := by rw [hpow]
          _ = 2 * (2 ^ n * n) := by ring
      have hconst : (∑ _y : BinaryWord n, n) = 2 ^ n * n := by
        simp
      rw [hconst]
      omega
    have hpt_eq : ∀ y : BinaryWord n, johnsonWeight P y = n := by
      intro y
      by_contra hne
      have hlt : johnsonWeight P y < n :=
        lt_of_le_of_ne (johnsonWeight_le_of_five_le_dist hdist (by omega) hdvd y) hne
      have hsum_lt : ∑ z : BinaryWord n, johnsonWeight P z < ∑ _z : BinaryWord n, n :=
        Finset.sum_lt_sum (fun z _ ↦ johnsonWeight_le_of_five_le_dist hdist (by omega) hdvd z)
          ⟨y, Finset.mem_univ y, hlt⟩
      exact hsum_lt.ne hsum_eq
    let y := (Coding.binarySupportEquiv (Fin n)).symm T
    have hy_norm : hammingNorm y = 2 := by
      simp [y, Coding.hammingNorm_binarySupportEquiv_symm, hT]
    have hy0 : hammingDist y 0 = 2 := by
      rw [hammingDist_zero_right, hy_norm]
    have h0P : (0 : BinaryWord n) ∈ P := isReducedCode_iff.mp hred
    have hother : ∀ c ∈ P, c ≠ 0 → 3 ≤ hammingDist y c := by
      intro c hcP hne
      have hd5 := hdist 0 h0P c hcP hne.symm
      have htri := hammingDist_triangle (0 : BinaryWord n) y c
      rw [hammingDist_comm 0 y] at htri
      simp only [hammingDist_zero_left] at hd5 htri
      omega
    have ha0 : sphereCount P 0 y = 0 := by
      rw [sphereCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hcP hc0
      by_cases hc : c = 0
      · subst hc; omega
      · have := hother c hcP hc; omega
    have ha1 : sphereCount P 1 y = 0 := by
      rw [sphereCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hcP hc1
      by_cases hc : c = 0
      · subst hc; omega
      · have := hother c hcP hc; omega
    have ha2 : sphereCount P 2 y = 1 := by
      unfold sphereCount
      have heq : P.filter (fun c ↦ hammingDist y c = 2) = {0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hcP, hc2⟩ ↦ ?_, fun h ↦ h ▸ ⟨h0P, hy0⟩⟩
        by_contra hne
        have := hother c hcP hne
        omega
      rw [heq, Finset.card_singleton]
    have ha3 := sphereCount_two_zero_eq_card_filter h0P hdist hy_norm
    rw [Coding.wordSupport_binarySupportEquiv_symm] at ha3
    have hjy := hpt_eq y
    unfold johnsonWeight at hjy
    rw [ha0, ha1, ha2, ha3] at hjy
    rcases hdvd3 with ⟨q, hq⟩
    omega

end JohnsonBoundFive

/-! ### 3. Puncturing, Parity Extension, and the Semakov–Zinoviev–Zaitsev Theorem for $d = 6$ -/

section PuncturingAndSixDesign

/-- Puncturing a binary code `C ⊆ E^{n+1}` at coordinate `p : Fin (n + 1)` by deleting `p` via
`p.succAbove`. -/
def punctureWordAt {n : ℕ} (p : Fin (n + 1)) (x : BinaryWord (n + 1)) : BinaryWord n :=
  fun i ↦ x (p.succAbove i)

/-- Definitional expansion of `punctureWordAt`. -/
theorem punctureWordAt_def {n : ℕ} (p : Fin (n + 1)) (x : BinaryWord (n + 1)) :
    punctureWordAt p x = fun i ↦ x (p.succAbove i) := by
  rfl

/-- Evaluation of `punctureWordAt p x` at coordinate `i`. -/
@[simp, grind =]
theorem punctureWordAt_apply {n : ℕ} (p : Fin (n + 1)) (x : BinaryWord (n + 1)) (i : Fin n) :
    punctureWordAt p x i = x (p.succAbove i) := by
  rfl

/-- Puncturing a code `C ⊆ E^{n+1}` at coordinate `p : Fin (n + 1)`. -/
def punctureCodeAt {n : ℕ} (p : Fin (n + 1)) (C : Finset (BinaryWord (n + 1))) :
    Finset (BinaryWord n) :=
  C.image (punctureWordAt p)

/-- Definitional expansion of `punctureCodeAt`. -/
theorem punctureCodeAt_def {n : ℕ} (p : Fin (n + 1)) (C : Finset (BinaryWord (n + 1))) :
    punctureCodeAt p C = C.image (punctureWordAt p) := by
  rfl

/-- Membership in `punctureCodeAt p C`. -/
@[simp, grind =]
theorem mem_punctureCodeAt {n : ℕ} {p : Fin (n + 1)} {C : Finset (BinaryWord (n + 1))}
    {y : BinaryWord n} :
    y ∈ punctureCodeAt p C ↔ ∃ x ∈ C, punctureWordAt p x = y := by
  simp [punctureCodeAt]

/-- Puncturing at `p` maps `0` to `0`. -/
@[simp]
theorem punctureWordAt_zero {n : ℕ} (p : Fin (n + 1)) :
    punctureWordAt p (0 : BinaryWord (n + 1)) = 0 := by
  rfl

/-- Puncturing distributes over word addition. -/
@[simp]
theorem punctureWordAt_add {n : ℕ} (p : Fin (n + 1)) (x y : BinaryWord (n + 1)) :
    punctureWordAt p (x + y) = punctureWordAt p x + punctureWordAt p y := by
  ext i
  rfl

/-- Puncturing commutes with code translation. -/
theorem punctureCodeAt_translate {n : ℕ} (p : Fin (n + 1)) (C : Finset (BinaryWord (n + 1)))
    (c₀ : BinaryWord (n + 1)) :
    punctureCodeAt p (C.image (· + c₀)) =
      (punctureCodeAt p C).image (· + punctureWordAt p c₀) := by
  ext y
  simp only [mem_punctureCodeAt, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨punctureWordAt p x, ⟨x, hx, rfl⟩, (punctureWordAt_add p x c₀).symm⟩
  · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x + c₀, ⟨x, hx, rfl⟩, punctureWordAt_add p x c₀⟩

/-- Puncturing a reduced code yields a reduced code. -/
theorem IsReducedCode.punctureCodeAt {n : ℕ} {C : Finset (BinaryWord (n + 1))}
    (hC : IsReducedCode C) (p : Fin (n + 1)) :
    IsReducedCode (punctureCodeAt p C) := by
  rw [isReducedCode_iff, mem_punctureCodeAt]
  exact ⟨0, isReducedCode_iff.mp hC, punctureWordAt_zero p⟩

/-- Splitting Hamming distance at a deleted coordinate `p : Fin (n + 1)`:
`hammingDist x y = hammingDist (punctureWordAt p x) (punctureWordAt p y) +
  (if x p ≠ y p then 1 else 0)`. -/
theorem hammingDist_eq_hammingDist_punctureWordAt_add {n : ℕ} (p : Fin (n + 1))
    (x y : BinaryWord (n + 1)) :
    hammingDist x y =
      hammingDist (punctureWordAt p x) (punctureWordAt p y) +
        (if x p ≠ y p then 1 else 0) := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_succAbove _ p, add_comm]
  rfl

/-- Splitting Hamming weight at a deleted coordinate `p : Fin (n + 1)`:
`hammingNorm x = hammingNorm (punctureWordAt p x) + (if x p = 1 then 1 else 0)`. -/
theorem hammingNorm_eq_hammingNorm_punctureWordAt_add {n : ℕ} (p : Fin (n + 1))
    (x : BinaryWord (n + 1)) :
    hammingNorm x =
      hammingNorm (punctureWordAt p x) + (if x p = 1 then 1 else 0) := by
  have := hammingDist_eq_hammingDist_punctureWordAt_add p x 0
  simpa [hammingDist_zero_right] using this

/-- On any code `C ⊆ E^{n+1}` with pairwise distance at least `2`, `punctureWordAt p` is
injective on `C`. -/
theorem injective_on_punctureWordAt_of_two_le_dist {n : ℕ} (p : Fin (n + 1))
    {C : Finset (BinaryWord (n + 1))}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ hammingDist x y) :
    Set.InjOn (punctureWordAt p) (C : Set (BinaryWord (n + 1))) := by
  intro x hx y hy hxy
  by_contra hne
  have hd := hdist x hx y hy hne
  have hsplit := hammingDist_eq_hammingDist_punctureWordAt_add p x y
  rw [hxy, hammingDist_self, zero_add] at hsplit
  by_cases hxp : x p = y p <;>
    simp only [ne_eq, hxp, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hsplit <;>
    omega

/-- Puncturing a code `C ⊆ E^{n+1}` with pairwise distance at least `2` preserves its
cardinality. -/
theorem card_punctureCodeAt_eq_of_two_le_dist {n : ℕ} (p : Fin (n + 1))
    {C : Finset (BinaryWord (n + 1))}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ hammingDist x y) :
    (punctureCodeAt p C).card = C.card :=
  Finset.card_image_of_injOn (injective_on_punctureWordAt_of_two_le_dist p hdist)

/-- If `C ⊆ E^{n+1}` has pairwise distance at least `6`, then `punctureCodeAt p C` has pairwise
distance at least `5`. -/
theorem five_le_dist_punctureCodeAt_of_six_le_dist {n : ℕ} (p : Fin (n + 1))
    {C : Finset (BinaryWord (n + 1))}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y) :
    ∀ u ∈ punctureCodeAt p C, ∀ v ∈ punctureCodeAt p C, u ≠ v → 5 ≤ hammingDist u v := by
  intro u hu v hv huv
  rcases mem_punctureCodeAt.mp hu with ⟨x, hx, rfl⟩
  rcases mem_punctureCodeAt.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h ↦ huv (h ▸ rfl)
  have hd := hdist x hx y hy hxy
  have hsplit := hammingDist_eq_hammingDist_punctureWordAt_add p x y
  by_cases hxp : x p = y p <;> simp [hxp] at hsplit <;> omega

/-- For `n = 2 ^ m` with `Even m` and `4 ≤ m`, every binary code `C ⊆ E^n` with pairwise Hamming
distance at least `6` satisfies `C.card ≤ 2 ^ (n - 2 * m)`. -/
theorem card_le_preparata_bound {m n : ℕ} {C : Finset (BinaryWord n)}
    (hm : Even m) (hm4 : 4 ≤ m) (hn : n = 2 ^ m)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y) :
    C.card ≤ 2 ^ (n - 2 * m) := by
  have hpos : 1 ≤ n := by
    rw [hn]; exact Nat.one_le_two_pow
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  let p : Fin (N + 1) := 0
  have hcard : C.card = (punctureCodeAt p C).card :=
    (card_punctureCodeAt_eq_of_two_le_dist p fun x hx y hy hxy ↦
      le_trans (by decide) (hdist x hx y hy hxy)).symm
  rw [hcard]
  exact card_le_puncturedPreparata_bound hm hm4 (by omega)
    (five_le_dist_punctureCodeAt_of_six_le_dist p hdist)

/-- Extending a word `x : BinaryWord n` by a relative overall parity bit at the last coordinate
`Fin.last n` with respect to a reference word `x₀ : BinaryWord n`. -/
def extendParityWord {n : ℕ} (x₀ x : BinaryWord n) : BinaryWord (n + 1) :=
  Fin.snoc x (if Even (hammingDist x x₀) then 0 else 1)

/-- Definitional expansion of `extendParityWord`. -/
theorem extendParityWord_def {n : ℕ} (x₀ x : BinaryWord n) :
    extendParityWord x₀ x = Fin.snoc x (if Even (hammingDist x x₀) then 0 else 1) := by
  rfl

/-- Evaluation of `extendParityWord x₀ x` on embedded coordinates `i.castSucc`. -/
@[simp]
theorem extendParityWord_castSucc {n : ℕ} (x₀ x : BinaryWord n) (i : Fin n) :
    extendParityWord x₀ x i.castSucc = x i := by
  simp [extendParityWord]

/-- Evaluation of `extendParityWord x₀ x` at the appended parity coordinate `Fin.last n`. -/
@[simp]
theorem extendParityWord_last {n : ℕ} (x₀ x : BinaryWord n) :
    extendParityWord x₀ x (Fin.last n) = if Even (hammingDist x x₀) then 0 else 1 := by
  simp [extendParityWord]

/-- Extending `0` relative to `0` produces `0`. -/
@[simp]
theorem extendParityWord_zero {n : ℕ} :
    extendParityWord (0 : BinaryWord n) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

/-- Extending a code `P ⊆ E^n` by appending a parity-check coordinate relative to `x₀`. -/
def extendParityCode {n : ℕ} (x₀ : BinaryWord n) (P : Finset (BinaryWord n)) :
    Finset (BinaryWord (n + 1)) :=
  P.image (extendParityWord x₀)

/-- Definitional expansion of `extendParityCode`. -/
theorem extendParityCode_def {n : ℕ} (x₀ : BinaryWord n) (P : Finset (BinaryWord n)) :
    extendParityCode x₀ P = P.image (extendParityWord x₀) := by
  rfl

/-- Membership in `extendParityCode x₀ P`. -/
@[simp, grind =]
theorem mem_extendParityCode {n : ℕ} {x₀ : BinaryWord n} {P : Finset (BinaryWord n)}
    {y : BinaryWord (n + 1)} :
    y ∈ extendParityCode x₀ P ↔ ∃ x ∈ P, extendParityWord x₀ x = y := by
  simp [extendParityCode]

/-- Parity extension at `0` maps reduced codes to reduced codes. -/
theorem IsReducedCode.extendParityCode {n : ℕ} {P : Finset (BinaryWord n)}
    (hP : IsReducedCode P) : IsReducedCode (extendParityCode 0 P) := by
  rw [isReducedCode_iff, mem_extendParityCode]
  exact ⟨0, isReducedCode_iff.mp hP, extendParityWord_zero⟩

/-- Puncturing `extendParityWord x₀ x` at `Fin.last n` recovers `x`. -/
@[simp]
theorem punctureWordAt_last_extendParityWord {n : ℕ} (x₀ x : BinaryWord n) :
    punctureWordAt (Fin.last n) (extendParityWord x₀ x) = x := by
  ext i
  simp [punctureWordAt, extendParityWord, Fin.succAbove_last]

/-- Puncturing `extendParityCode x₀ P` at `Fin.last n` recovers `P`. -/
@[simp]
theorem punctureCodeAt_last_extendParityCode {n : ℕ} (x₀ : BinaryWord n)
    (P : Finset (BinaryWord n)) :
    punctureCodeAt (Fin.last n) (extendParityCode x₀ P) = P := by
  ext x
  simp [mem_punctureCodeAt, mem_extendParityCode]

/-- The cardinality of `extendParityCode x₀ P` equals `P.card`. -/
@[simp]
theorem card_extendParityCode {n : ℕ} (x₀ : BinaryWord n) (P : Finset (BinaryWord n)) :
    (extendParityCode x₀ P).card = P.card := by
  refine Finset.card_image_of_injective _ fun x y h ↦ ?_
  have := congrArg (punctureWordAt (Fin.last n)) h
  simpa using this

/-- For any `x, y, x₀ : BinaryWord n`, `hammingDist x y` is even if and only if
`hammingDist x x₀` and `hammingDist y x₀` have the same parity. -/
theorem even_hammingDist_iff_even_iff_even {n : ℕ} (x y x₀ : BinaryWord n) :
    Even (hammingDist x y) ↔ (Even (hammingDist x x₀) ↔ Even (hammingDist y x₀)) := by
  rw [← hammingDist_add_right x y x₀, ← even_hammingNorm_add_iff_even_hammingDist,
    ← hammingDist_eq_hammingNorm_add x x₀, ← hammingDist_eq_hammingNorm_add y x₀,
    Nat.even_add]

/-- If `P ⊆ E^n` has pairwise distance at least `5`, then `extendParityCode x₀ P ⊆ E^{n+1}` has
pairwise distance at least `6`. -/
theorem six_le_dist_extendParityCode_of_five_le_dist {n : ℕ} (x₀ : BinaryWord n)
    {P : Finset (BinaryWord n)}
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y) :
    ∀ u ∈ extendParityCode x₀ P, ∀ v ∈ extendParityCode x₀ P, u ≠ v → 6 ≤ hammingDist u v := by
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h ↦ huv (h ▸ rfl)
  have hd := hdist x hx y hy hxy
  have hsplit := hammingDist_eq_hammingDist_punctureWordAt_add (Fin.last n)
    (extendParityWord x₀ x) (extendParityWord x₀ y)
  rw [punctureWordAt_last_extendParityWord, punctureWordAt_last_extendParityWord] at hsplit
  rcases eq_or_lt_of_le hd with hd5 | hd6
  · have hnot_even : ¬ Even (hammingDist x y) := by rw [← hd5]; decide
    have hpar := mt (even_hammingDist_iff_even_iff_even x y x₀).mpr hnot_even
    have hlast_ne : extendParityWord x₀ x (Fin.last n) ≠ extendParityWord x₀ y (Fin.last n) := by
      simp only [extendParityWord, Fin.snoc_last]
      by_cases hx0 : Even (hammingDist x x₀) <;> by_cases hy0 : Even (hammingDist y x₀)
      · exact False.elim (hpar (iff_of_true hx0 hy0))
      · simp [hx0, hy0]
      · simp [hx0, hy0]
      · exact False.elim (hpar (iff_of_false hx0 hy0))
    simp only [ne_eq, hlast_ne, not_false_eq_true, ↓reduceIte] at hsplit
    omega
  · omega

/-- **Semakov–Zinoviev–Zaitsev Design Theorem for $d = 6$ (Lemma 5)**: if `C ⊆ E^n` is a reduced
binary code of length `n = 2 ^ m` (`Even m`, `4 ≤ m`) with pairwise distance at least `6` and
maximal cardinality `C.card = 2 ^ (n - 2 * m)`, then the weight-`6` codewords of `C` form a
`3`-(n, 6, (n - 4) / 3)-design. -/
theorem isTDesign_weightSupportBlocks_six_of_card_eq {m n : ℕ} {C : Finset (BinaryWord n)}
    (hm : Even m) (hm4 : 4 ≤ m) (hn : n = 2 ^ m) (hred : IsReducedCode C)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y)
    (hcard : C.card = 2 ^ (n - 2 * m)) :
    (weightSupportBlocks C 6).IsTDesign 3 n 6 ((n - 4) / 3) := by
  have hpos_n : 1 ≤ n := by rw [hn]; exact Nat.one_le_two_pow
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : N = 2 ^ m - 1 := by omega
  rcases punctured_length_props hm hm4 hN with ⟨hN15, _, _, hpos_l⟩
  rw [Finset.isTDesign_iff]
  have hl_eq : (N + 1 - 4) / 3 = (N - 3) / 3 := by rfl
  refine ⟨Fintype.card_fin (N + 1), hl_eq ▸ hpos_l, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_weightSupportBlocks.mp hβ with ⟨u, hu, rfl⟩
    rw [card_wordSupport]
    exact (mem_weightSubcode.mp hu).2
  · have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hpT⟩ := hT_ne
    let T' : Finset (Fin N) := Finset.univ.filter fun i ↦ p.succAbove i ∈ T
    have hT_eq : T = insert p (T'.image p.succAbove) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, T']
      refine ⟨fun hj ↦ ?_, ?_⟩
      · by_cases hjp : j = p
        · exact Or.inl hjp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjp
          exact Or.inr ⟨i, hj, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact hpT
        · exact hi
    have hp_not_img : p ∉ T'.image p.succAbove := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro i _
      exact Fin.succAbove_ne p i
    have hT'_card : #T' = 2 := by
      have h1 := congrArg Finset.card hT_eq
      rw [hT, Finset.card_insert_of_notMem hp_not_img,
        Finset.card_image_of_injective _ (Fin.succAbove_right_injective)] at h1
      omega
    let P := punctureCodeAt p C
    have hredP : IsReducedCode P := hred.punctureCodeAt p
    have hdistP := five_le_dist_punctureCodeAt_of_six_le_dist p hdist
    have hcardP : P.card = 2 ^ (N + 1 - 2 * m) := by
      rw [card_punctureCodeAt_eq_of_two_le_dist p fun x hx y hy hxy ↦
        le_trans (by decide) (hdist x hx y hy hxy), hcard]
    have hdesP := isTDesign_weightSupportBlocks_five_of_card_eq hm hm4 hN hredP hdistP hcardP
    have hcountP := hdesP.card_filter_subset_eq hT'_card
    rw [hl_eq, ← hcountP]
    have hcard_C6 : #((weightSupportBlocks C 6).filter (T ⊆ ·)) =
        #((C.filter fun x ↦ hammingNorm x = 6 ∧ T ⊆ wordSupport x)) := by
      rw [weightSupportBlocks_def, weightSubcode_def, Finset.filter_image,
        Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp, Finset.filter_filter]
    have hcard_P5 : #((weightSupportBlocks P 5).filter (T' ⊆ ·)) =
        #((P.filter fun y ↦ hammingNorm y = 5 ∧ T' ⊆ wordSupport y)) := by
      rw [weightSupportBlocks_def, weightSubcode_def, Finset.filter_image,
        Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp, Finset.filter_filter]
    rw [hcard_C6, hcard_P5]
    have himg : P.filter (fun y ↦ hammingNorm y = 5 ∧ T' ⊆ wordSupport y) =
        (C.filter fun x ↦ hammingNorm x = 6 ∧ T ⊆ wordSupport x).image (punctureWordAt p) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, P, punctureCodeAt]
      constructor
      · rintro ⟨⟨x, hxC, rfl⟩, hwy, hT'y⟩
        refine ⟨x, ⟨hxC, ?_, ?_⟩, rfl⟩
        · have hx0 : x ≠ 0 := by
            rintro rfl
            simp [punctureWordAt_zero] at hwy
          have hwx6 : 6 ≤ hammingNorm x := by
            simpa [hammingDist_zero_left] using hdist 0 (isReducedCode_iff.mp hred) x hxC hx0.symm
          have hsplit := hammingNorm_eq_hammingNorm_punctureWordAt_add p x
          by_cases hxp : x p = 1 <;> simp [hxp, hwy] at hsplit <;> omega
        · have hxp1 : x p = 1 := by
            have hx0 : x ≠ 0 := by
              rintro rfl; simp [punctureWordAt_zero] at hwy
            have hwx6 : 6 ≤ hammingNorm x := by
              simpa [hammingDist_zero_left] using hdist 0 (isReducedCode_iff.mp hred) x hxC hx0.symm
            have hsplit := hammingNorm_eq_hammingNorm_punctureWordAt_add p x
            by_cases hxp : x p = 1
            · exact hxp
            · simp [hxp, hwy] at hsplit; omega
          rw [hT_eq, Finset.insert_subset_iff]
          refine ⟨mem_wordSupport_iff_eq_one.mpr hxp1, fun j hj ↦ ?_⟩
          rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          have hi_supp := hT'y hi
          simpa [punctureWordAt] using hi_supp
      · rintro ⟨x, ⟨hxC, hwx, hTx⟩, rfl⟩
        refine ⟨⟨x, hxC, rfl⟩, ?_, ?_⟩
        · have hxp1 : x p = 1 := mem_wordSupport_iff_eq_one.mp (hTx hpT)
          have hsplit := hammingNorm_eq_hammingNorm_punctureWordAt_add p x
          simp only [hxp1, ↓reduceIte] at hsplit
          omega
        · intro i hi
          have hip : p.succAbove i ∈ T := (Finset.mem_filter.mp hi).2
          have hx_ip := hTx hip
          simpa [punctureWordAt] using hx_ip
    rw [himg]
    refine (Finset.card_image_of_injOn ?_).symm
    exact (injective_on_punctureWordAt_of_two_le_dist p fun x hx y hy hxy ↦
      le_trans (by decide) (hdist x hx y hy hxy)).mono (Finset.coe_subset.mpr (filter_subset _ C))

end PuncturingAndSixDesign

end Papers.arxiv_0902_2316
