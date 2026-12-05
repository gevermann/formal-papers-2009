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

public import Papers.arxiv_0902_2316.PuncturedShells

/-!
# Section 2 (Part II): Theorem 1 and Corollary 2 for Punctured Preparata Codes

This module formalizes the second part of Section 2 of Ivan Yu. Mogilnykh, *"On weak isometries of
Preparata codes"* (`arXiv:0902.2316v1`):

1. **Constant-weight code double-counting bounds**: $A(10, 6, 5) \le 8$ and $A(11, 6, 6) \le 14$
   (`card_le_eight_of_weight_five_in_ten`, `card_le_fourteen_of_weight_six_in_eleven`).
2. **Theorem 1** (`injective_of_isWeakIsometry_puncturedPreparata`,
   `bijective_of_isWeakIsometry_puncturedPreparata`,
   `even_hammingNorm_iff_of_isWeakIsometry_puncturedPreparata`,
   `hammingNorm_eq_of_isWeakIsometry_puncturedPreparata`,
   `isCodeIsometry_of_isWeakIsometry_puncturedPreparata`,
   `theorem1_minDistGraph_iso_iff_areIsometricCodes`): every weak isometry `J : P₁ → P₂` between
   two punctured Preparata codes is bijective and a code isometry, and their minimal distance
   graphs are isomorphic if and only if the codes are isometric.
3. **Corollary 2** (`corollary2_areEquivalentCodes_iff_minDistGraph_iso`): for `n ≥ 2 ^ 10 - 1`,
   two punctured Preparata codes of length `n` are equivalent if and only if their minimal distance
   graphs are isomorphic, together with a concrete non-vacuity witness at `n = 2 ^ 10 - 1`.

## Main declarations

- `Papers.«arxiv-0902.2316».card_filter_subset_le_of_succ`
- `Papers.«arxiv-0902.2316».card_filter_subset_le_of_inter_le`
- `Papers.«arxiv-0902.2316».card_le_eight_of_weight_five_in_ten`
- `Papers.«arxiv-0902.2316».card_le_fourteen_of_weight_six_in_eleven`
- `Papers.«arxiv-0902.2316».exists_smaller_weight_neighbor_puncturedPreparata`
- `Papers.«arxiv-0902.2316».injective_of_isWeakIsometry_puncturedPreparata`
- `Papers.«arxiv-0902.2316».bijective_of_isWeakIsometry_puncturedPreparata`
- `Papers.«arxiv-0902.2316».even_hammingNorm_iff_of_isWeakIsometry_puncturedPreparata`
- `Papers.«arxiv-0902.2316».hammingNorm_eq_of_isWeakIsometry_puncturedPreparata`
- `Papers.«arxiv-0902.2316».isCodeIsometry_of_isWeakIsometry_puncturedPreparata`
- `Papers.«arxiv-0902.2316».theorem1_minDistGraph_iso_iff_areIsometricCodes`
- `Papers.«arxiv-0902.2316».isMetricallyRigid_of_isPuncturedPreparataCode`
- `Papers.«arxiv-0902.2316».corollary2_areEquivalentCodes_iff_minDistGraph_iso`
- `Papers.«arxiv-0902.2316».exists_puncturedPreparataCode_witness_1023`

## Source correspondence

- `main.tex`, Section 2 (lines 293–394):
  - Theorem 1 (`main.tex` lines 293–296, plus line 158):
    `injective_of_isWeakIsometry_puncturedPreparata`,
    `bijective_of_isWeakIsometry_puncturedPreparata`,
    `isCodeIsometry_of_isWeakIsometry_puncturedPreparata`, and
    `theorem1_minDistGraph_iso_iff_areIsometricCodes`.
  - Corollary 2 (`main.tex` lines 391–393): `corollary2_areEquivalentCodes_iff_minDistGraph_iso`.
    (Note: `main.tex` line 388 has a minor prose typo `2-(n,5,(n-3)/4)-design` when
    back-referencing Lemma 1's `2-(n,5,(n-3)/3)-design`; Corollary 2 depends only on Theorem 2
    for `k = 5`, `n ≥ 5 ^ 4`, which holds for all `n ≥ 2 ^ 10 - 1`.)
-/

public section

namespace Papers.arxiv_0902_2316

open Finset Function SimpleGraph TauCeti PaperLib.InformationTheory.Coding

/-! ### 1. Constant-Weight Code Double-Counting Bounds and Theorem 1 -/

section Theorem1

variable {n : ℕ}

/-- One step of the Johnson constant-weight bound: if every block `β ∈ B` is a `k`-element subset
of `S` and every `(t + 1)`-element subset `T' ⊆ S` is contained in at most `M` blocks of `B`,
then every `t`-element subset `T ⊆ S` satisfies
`(k - t) * #(B.filter (T ⊆ ·)) ≤ M * (#S - t)`. -/
theorem card_filter_subset_le_of_succ {α : Type*} [DecidableEq α]
    {S : Finset α} {B : Finset (Finset α)} {k t M : ℕ}
    (hBS : ∀ β ∈ B, β ⊆ S ∧ #β = k)
    (hsucc : ∀ T' ⊆ S, #T' = t + 1 → #(B.filter (T' ⊆ ·)) ≤ M)
    {T : Finset α} (hTS : T ⊆ S) (hT : #T = t) :
    (k - t) * #(B.filter (T ⊆ ·)) ≤ M * (#S - t) := by
  let F := B.filter (T ⊆ ·)
  have h1 : (∑ β ∈ F, #(β \ T)) = (k - t) * #F := by
    have hcard : ∀ β ∈ F, #(β \ T) = k - t := by
      intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨hβB, hTβ⟩
      rw [Finset.card_sdiff_of_subset hTβ, (hBS β hβB).2, hT]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ β ∈ F, #(β \ T)) = ∑ a ∈ S \ T, #(B.filter (insert a T ⊆ ·)) := by
    have hrew : ∀ β ∈ F, #(β \ T) = ∑ a ∈ S \ T, if a ∈ β then 1 else 0 := by
      intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨hβB, _⟩
      rw [← Finset.card_filter]
      congr 1
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨haβ, haT⟩ ↦ ⟨⟨(hBS β hβB).1 haβ, haT⟩, haβ⟩, fun ⟨⟨_, haT⟩, haβ⟩ ↦ ⟨haβ, haT⟩⟩
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext β
    simp only [Finset.mem_filter, F, Finset.insert_subset_iff]
    tauto
  have h3 : (∑ a ∈ S \ T, #(B.filter (insert a T ⊆ ·))) ≤ (#S - t) * M := by
    calc
      (∑ a ∈ S \ T, #(B.filter (insert a T ⊆ ·)))
        ≤ ∑ _a ∈ S \ T, M := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          rcases Finset.mem_sdiff.mp ha with ⟨haS, haT⟩
          exact hsucc (insert a T) (Finset.insert_subset haS hTS)
            (by rw [Finset.card_insert_of_notMem haT, hT])
      _ = (#S - t) * M := by
        rw [Finset.sum_const, Finset.card_sdiff_of_subset hTS, hT, smul_eq_mul]
  linarith

/-- Base step of the Johnson constant-weight bound for pairwise intersection `≤ t`: if every block
`β ∈ B` is a `k`-element subset of `S` and any two distinct blocks `β₁, β₂ ∈ B` satisfy
`#(β₁ ∩ β₂) ≤ t`, then for every `t`-element subset `T ⊆ S`,
`(k - t) * #(B.filter (T ⊆ ·)) ≤ #S - t`. -/
theorem card_filter_subset_le_of_inter_le {α : Type*} [DecidableEq α]
    {S : Finset α} {B : Finset (Finset α)} {k t : ℕ}
    (hBS : ∀ β ∈ B, β ⊆ S ∧ #β = k)
    (hinter : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → #(β₁ ∩ β₂) ≤ t)
    {T : Finset α} (hTS : T ⊆ S) (hT : #T = t) :
    (k - t) * #(B.filter (T ⊆ ·)) ≤ #S - t := by
  let F := B.filter (T ⊆ ·)
  have hdisj : (F : Set (Finset α)).PairwiseDisjoint (· \ T) := by
    intro β₁ hβ₁ β₂ hβ₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hβ₁ hβ₂
    simp only [Function.onFun]
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hsub : (β₁ \ T) ∩ (β₂ \ T) = (β₁ ∩ β₂) \ T := by ext a; simp; tauto
    rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_inter hβ₁.2 hβ₂.2), hT]
    have := hinter β₁ hβ₁.1 β₂ hβ₂.1 hne
    omega
  have hcard : ∀ β ∈ F, #(β \ T) = k - t := by
    intro β hβ
    rcases Finset.mem_filter.mp hβ with ⟨hβB, hTβ⟩
    rw [Finset.card_sdiff_of_subset hTβ, (hBS β hβB).2, hT]
  have hbi : #(F.biUnion (· \ T)) = (k - t) * #F := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hsub : F.biUnion (· \ T) ⊆ S \ T := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨β, hβF, haβT⟩
    rcases Finset.mem_filter.mp hβF with ⟨hβB, _⟩
    rcases Finset.mem_sdiff.mp haβT with ⟨haβ, haT⟩
    exact Finset.mem_sdiff.mpr ⟨(hBS β hβB).1 haβ, haT⟩
  have hle := Finset.card_le_card hsub
  rw [hbi, Finset.card_sdiff_of_subset hTS, hT] at hle
  exact hle

/-- Constant-weight code bound $A(10, 6, 5) \le 8$: any family `B` of `5`-element subsets of a
`10`-element set `S` with pairwise intersection at most `2` has `#B ≤ 8`. -/
theorem card_le_eight_of_weight_five_in_ten {α : Type*} [DecidableEq α]
    {S : Finset α} {B : Finset (Finset α)} (hS : #S = 10)
    (hBS : ∀ β ∈ B, β ⊆ S ∧ #β = 5)
    (hinter : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → #(β₁ ∩ β₂) ≤ 2) :
    #B ≤ 8 := by
  have h2 : ∀ T₂ ⊆ S, #T₂ = 2 → #(B.filter (T₂ ⊆ ·)) ≤ 2 := by
    intro T₂ hT₂S hT₂
    have := card_filter_subset_le_of_inter_le hBS hinter hT₂S hT₂
    omega
  have h1 : ∀ T₁ ⊆ S, #T₁ = 1 → #(B.filter (T₁ ⊆ ·)) ≤ 4 := by
    intro T₁ hT₁S hT₁
    have := card_filter_subset_le_of_succ hBS h2 hT₁S hT₁
    omega
  have h0 := card_filter_subset_le_of_succ hBS h1 (Finset.empty_subset S) Finset.card_empty
  have hfilter_empty : B.filter (∅ ⊆ ·) = B := by ext β; simp
  rw [hfilter_empty] at h0
  omega

/-- Constant-weight code bound $A(11, 6, 6) \le 14$: any family `B` of `6`-element subsets of an
`11`-element set `S` with pairwise intersection at most `3` has `#B ≤ 14`. -/
theorem card_le_fourteen_of_weight_six_in_eleven {α : Type*} [DecidableEq α]
    {S : Finset α} {B : Finset (Finset α)} (hS : #S = 11)
    (hBS : ∀ β ∈ B, β ⊆ S ∧ #β = 6)
    (hinter : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → #(β₁ ∩ β₂) ≤ 3) :
    #B ≤ 14 := by
  have h3 : ∀ T₃ ⊆ S, #T₃ = 3 → #(B.filter (T₃ ⊆ ·)) ≤ 2 := by
    intro T₃ hT₃S hT₃
    have := card_filter_subset_le_of_inter_le hBS hinter hT₃S hT₃
    omega
  have h2 : ∀ T₂ ⊆ S, #T₂ = 2 → #(B.filter (T₂ ⊆ ·)) ≤ 4 := by
    intro T₂ hT₂S hT₂
    have := card_filter_subset_le_of_succ hBS h3 hT₂S hT₂
    omega
  have h1 : ∀ T₁ ⊆ S, #T₁ = 1 → #(B.filter (T₁ ⊆ ·)) ≤ 8 := by
    intro T₁ hT₁S hT₁
    have := card_filter_subset_le_of_succ hBS h2 hT₁S hT₁
    omega
  have h0 := card_filter_subset_le_of_succ hBS h1 (Finset.empty_subset S) Finset.card_empty
  have hfilter_empty : B.filter (∅ ⊆ ·) = B := by ext β; simp
  rw [hfilter_empty] at h0
  omega

/-- Every nonzero codeword `x ∈ P` of a reduced punctured Preparata code `P` has weight `≥ 5`
and has a $5$-adjacent neighbor `y ∈ P` of strictly smaller weight
(`hammingNorm y < hammingNorm x`). -/
theorem exists_smaller_weight_neighbor_puncturedPreparata {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) (hred : IsReducedCode P)
    {x : BinaryWord n} (hx : x ∈ P) (hx0 : x ≠ 0) :
    5 ≤ hammingNorm x ∧
      ∃ y ∈ P, hammingDist x y = 5 ∧ hammingNorm y < hammingNorm x := by
  have hdP : (P : Set (BinaryWord n)).hammingMinDist = 5 := hP.hammingMinDist_eq
  have hwx5 : 5 ≤ hammingNorm x := by
    rw [← hammingDist_zero_left]
    exact hP.le_hammingDist (isReducedCode_iff.mp hred) hx hx0.symm
  have hlb := (lemma4_adjWeightShell_bounds hP hx rfl).1
  have hchoose_pos : 0 < (hammingNorm x).choose 2 := Nat.choose_pos (by omega : 2 ≤ hammingNorm x)
  have hpos_prod : 0 < (hammingNorm x - 3) * (hammingNorm x).choose 2 :=
    Nat.mul_pos (by omega) hchoose_pos
  have hcard_pos : 0 < #(adjWeightShell P (hammingNorm x) (hammingNorm x - 1) x) ∨
      0 < #(adjWeightShell P (hammingNorm x) (hammingNorm x - 3) x) ∨
      0 < #(adjWeightShell P (hammingNorm x) (hammingNorm x - 5) x) := by
    omega
  refine ⟨hwx5, ?_⟩
  rcases hcard_pos with hpos | hpos | hpos <;>
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      rcases mem_adjWeightShell.mp hy with ⟨_, hyP, hyw, hdy⟩
      rw [hdP] at hdy
      exact ⟨y, hyP, hdy, by omega⟩

/-- Every weak isometry `J : P₁ → P₂` between punctured Preparata codes is injective. -/
theorem injective_of_isWeakIsometry_puncturedPreparata
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁)
    {J : P₁ → P₂} (hJ : IsWeakIsometry P₁ P₂ J) :
    Function.Injective J := by
  intro x y hJxy
  by_contra hne
  let P₁' := P₁.image (· + x.1)
  have hP₁' : IsPuncturedPreparataCode P₁' := hP₁.translate x.1
  have hred₁' : IsReducedCode P₁' :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨x.1, x.2, binaryWord_add_self x.1⟩)
  let y' : BinaryWord n := y.1 + x.1
  have hy'P : y' ∈ P₁' := Finset.mem_image_of_mem _ y.2
  have hy'0 : y' ≠ 0 := by
    intro h0
    apply hne
    ext1
    have := congrArg (· + x.1) h0
    simpa [y', add_assoc, eq_comm] using this
  let i : ℕ := hammingNorm y'
  have hi5 : 5 ≤ i := by
    simpa [i, hammingDist_zero_left] using
      hP₁'.le_hammingDist (isReducedCode_iff.mp hred₁') hy'P hy'0.symm
  have hdes := lemma1_puncturedPreparata_weightFive_isTDesign hP₁' hred₁'
  rcases hP₁'.exists_params with ⟨m, hm, hm4, hn⟩
  rcases punctured_length_props hm hm4 hn with ⟨hn15, _, hdvd3, _⟩
  have hcard_blocks := hdes.card_mul_choose_eq
  rw [card_weightSupportBlocks] at hcard_blocks
  have hchoose5 : (5 : ℕ).choose 2 = 10 := by decide
  rw [hchoose5] at hcard_blocks
  have h2n : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, mul_comm,
      Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have hb_ge42 : 42 ≤ #(weightSubcode P₁' 5) := by
    have hmul : 60 * #(weightSubcode P₁' 5) = (n - 3) * (n * (n - 1)) := by
      calc
        60 * #(weightSubcode P₁' 5) = 3 * (2 * (#(weightSubcode P₁' 5) * 10)) := by ring
        _ = 3 * (2 * ((n - 3) / 3 * n.choose 2)) := by rw [hcard_blocks]
        _ = 3 * ((n - 3) / 3) * (2 * n.choose 2) := by ring
        _ = (n - 3) * (n * (n - 1)) := by rw [h2n, Nat.mul_div_cancel' hdvd3]
    have h12 : 12 ≤ n - 3 := by omega
    have h14 : 14 ≤ n - 1 := by omega
    have hprod : 12 * (15 * 14) ≤ (n - 3) * (n * (n - 1)) :=
      Nat.mul_le_mul h12 (Nat.mul_le_mul hn15 h14)
    omega
  have hdist_y' : ∀ u ∈ weightSubcode P₁' 5, hammingDist y' u = 5 := by
    intro u hu
    rcases mem_weightSubcode.mp hu with ⟨huP₁', hu5⟩
    rcases Finset.mem_image.mp huP₁' with ⟨z, hzP₁, rfl⟩
    let z' : P₁ := ⟨z, hzP₁⟩
    have hdxz : hammingDist x.1 z'.1 = (P₁ : Set (BinaryWord n)).hammingMinDist := by
      rw [hP₁.hammingMinDist_eq, hammingDist_comm, hammingDist_eq_hammingNorm_add, hu5]
    have hdJxz : hammingDist (J x).1 (J z').1 = (P₁ : Set (BinaryWord n)).hammingMinDist :=
      (isWeakIsometry_iff.mp hJ x z').mp hdxz
    have hdJyz : hammingDist (J y).1 (J z').1 = (P₁ : Set (BinaryWord n)).hammingMinDist := by
      rwa [← hJxy]
    have hdyz : hammingDist y.1 z'.1 = (P₁ : Set (BinaryWord n)).hammingMinDist :=
      (isWeakIsometry_iff.mp hJ y z').mpr hdJyz
    rw [hP₁.hammingMinDist_eq] at hdyz
    simpa [y', hammingDist_add_right] using hdyz
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #(weightSubcode P₁' 5))
  have hu₀5 : hammingNorm u₀ = 5 := (mem_weightSubcode.mp hu₀).2
  have hdy'u₀ : hammingDist y' u₀ = 5 := hdist_y' u₀ hu₀
  have hpar := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter y' u₀
  have hinter_le : #(wordSupport y' ∩ wordSupport u₀) ≤ 5 := by
    rw [← hu₀5, ← card_wordSupport]
    exact Finset.card_le_card Finset.inter_subset_right
  have hi_cases : i = 6 ∨ i = 8 ∨ i = 10 := by
    change i + hammingNorm u₀ = hammingDist y' u₀ + 2 * #(wordSupport y' ∩ wordSupport u₀) at hpar
    omega
  have hsub_shell : weightSubcode P₁' 5 ⊆ adjWeightShell P₁' i 5 y' := by
    intro u hu
    rcases mem_weightSubcode.mp hu with ⟨huP₁', hu5⟩
    rw [mem_adjWeightShell, hP₁'.hammingMinDist_eq]
    exact ⟨rfl, huP₁', hu5, hdist_y' u hu⟩
  have h42_le : 42 ≤ #(adjWeightShell P₁' i 5 y') :=
    hb_ge42.trans (Finset.card_le_card hsub_shell)
  have hub := (lemma4_adjWeightShell_bounds hP₁' hy'P (rfl : hammingNorm y' = i)).2
  change 3 * #(adjWeightShell P₁' i (i - 1) y') +
      12 * #(adjWeightShell P₁' i (i - 3) y') +
      30 * #(adjWeightShell P₁' i (i - 5) y') ≤
    (i - 2) * i.choose 2 at hub
  rcases hi_cases with hi_eq | hi_eq | hi_eq
  · rw [hi_eq] at h42_le hub
    have hch : (6 : ℕ).choose 2 = 15 := by decide
    have h51 : (5 : ℕ) = 6 - 1 := by decide
    rw [h51] at h42_le
    omega
  · rw [hi_eq] at h42_le hub
    have hch : (8 : ℕ).choose 2 = 28 := by decide
    have h53 : (5 : ℕ) = 8 - 3 := by decide
    rw [h53] at h42_le
    omega
  · rw [hi_eq] at h42_le hub
    have hch : (10 : ℕ).choose 2 = 45 := by decide
    have h55 : (5 : ℕ) = 10 - 5 := by decide
    rw [h55] at h42_le
    omega

/-- Every weak isometry `J : P₁ → P₂` between punctured Preparata codes of the same length `n`
is bijective. -/
theorem bijective_of_isWeakIsometry_puncturedPreparata
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hP₂ : IsPuncturedPreparataCode P₂)
    {J : P₁ → P₂} (hJ : IsWeakIsometry P₁ P₂ J) :
    Function.Bijective J := by
  have hcard : P₁.card = P₂.card :=
    le_antisymm (hP₂.card_le hP₁.hammingMinDist_eq) (hP₁.card_le hP₂.hammingMinDist_eq)
  exact (Fintype.bijective_iff_injective_and_card J).mpr
    ⟨injective_of_isWeakIsometry_puncturedPreparata hP₁ hJ, by simpa using hcard⟩

/-- A weak isometry `J : P₁ → P₂` between reduced punctured Preparata codes with `J 0 = 0`
preserves the weight parity of every codeword:
`Even (hammingNorm (J x).1) ↔ Even (hammingNorm x.1)`. -/
theorem even_hammingNorm_iff_of_isWeakIsometry_puncturedPreparata
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hred₁ : IsReducedCode P₁)
    {J : P₁ → P₂} (hJ : IsWeakIsometry P₁ P₂ J)
    (hJ0 : (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 0)
    (x : P₁) :
    Even (hammingNorm (J x).1) ↔ Even (hammingNorm x.1) := by
  suffices ∀ k : ℕ, ∀ u : P₁, hammingNorm u.1 = k →
      (Even (hammingNorm (J u).1) ↔ Even (hammingNorm u.1)) by
    exact this (hammingNorm x.1) x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u huk
    by_cases hu0 : u.1 = 0
    · have hu_eq : u = ⟨0, isReducedCode_iff.mp hred₁⟩ := Subtype.ext hu0
      rw [hu_eq, hJ0]
    · obtain ⟨_, y, hyP₁, hduy, hy_lt⟩ :=
        exists_smaller_weight_neighbor_puncturedPreparata hP₁ hred₁ u.2 hu0
      let y' : P₁ := ⟨y, hyP₁⟩
      have hy'_even := ih (hammingNorm y'.1) (huk ▸ hy_lt) y' rfl
      have hd1 : (P₁ : Set (BinaryWord n)).hammingMinDist = 5 := hP₁.hammingMinDist_eq
      have hdJ : hammingDist (J u).1 (J y').1 = 5 := by
        rw [← hd1, ← (isWeakIsometry_iff.mp hJ u y'), hd1]
        exact hduy
      have hpar1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter u.1 y'.1
      have hpar2 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter (J u).1 (J y').1
      rw [hduy] at hpar1
      rw [hdJ] at hpar2
      have hodd1 : ¬ Even (hammingNorm u.1 + hammingNorm y'.1) := by
        rw [hpar1]
        rintro ⟨r, hr⟩
        omega
      have hodd2 : ¬ Even (hammingNorm (J u).1 + hammingNorm (J y').1) := by
        rw [hpar2]
        rintro ⟨r, hr⟩
        omega
      rw [Nat.even_add] at hodd1 hodd2
      tauto

private lemma card_adjWeightShell_eq_of_critical_puncturedPreparata
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hP₂ : IsPuncturedPreparataCode P₂)
    (J : P₁ ≃ P₂) (hJ : IsWeakIsometry P₁ P₂ J)
    (z : P₁) {i j : ℕ} (hzi : hammingNorm z.1 = i) (hji : j < i)
    (hcrit₁ : ∀ u : P₁, hammingNorm u.1 < i → hammingNorm (J u).1 = hammingNorm u.1)
    (hcrit₂ : ∀ v : P₂, hammingNorm v.1 < i → hammingNorm (J.symm v).1 = hammingNorm v.1) :
    #(adjWeightShell P₁ i j z.1) =
      #(adjWeightShell P₂ (hammingNorm (J z).1) j (J z).1) := by
  have hd₁ : (P₁ : Set (BinaryWord n)).hammingMinDist = 5 := hP₁.hammingMinDist_eq
  have hd₂ : (P₂ : Set (BinaryWord n)).hammingMinDist = 5 := hP₂.hammingMinDist_eq
  refine Finset.card_bij (fun u hu ↦ (J ⟨u, (mem_adjWeightShell.mp hu).2.1⟩).1)
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun v hv ↦ ?_)
  · rcases mem_adjWeightShell.mp hu with ⟨_, huP₁, huj, hdu⟩
    rw [hd₁] at hdu
    let u' : P₁ := ⟨u, huP₁⟩
    rw [mem_adjWeightShell, hd₂]
    refine ⟨rfl, (J u').2, ?_, ?_⟩
    · rw [hcrit₁ u' (by simp [u', huj, hji]), huj]
    · rw [← hd₁, ← (isWeakIsometry_iff.mp hJ z u'), hd₁]
      exact hdu
  · have hsub : (⟨u₁, (mem_adjWeightShell.mp hu₁).2.1⟩ : P₁) =
        ⟨u₂, (mem_adjWeightShell.mp hu₂).2.1⟩ :=
      J.injective (Subtype.ext heq)
    exact congrArg Subtype.val hsub
  · rcases mem_adjWeightShell.mp hv with ⟨_, hvP₂, hvj, hdv⟩
    rw [hd₂] at hdv
    let v' : P₂ := ⟨v, hvP₂⟩
    let u' : P₁ := J.symm v'
    have hu'_norm : hammingNorm u'.1 = j := by
      rw [hcrit₂ v' (by simp [v', hvj, hji]), hvj]
    have hJu' : J u' = v' := J.apply_symm_apply v'
    have hdu' : hammingDist z.1 u'.1 = 5 := by
      rw [← hd₁, isWeakIsometry_iff.mp hJ z u', hd₁, hJu']
      exact hdv
    refine ⟨u'.1, ?_, by simp [u', v']⟩
    rw [mem_adjWeightShell, hd₁]
    exact ⟨hzi, u'.2, hu'_norm, hdu'⟩

private lemma punctured_case_add_two_bounds {i d₁ d₃ : ℕ}
    (hlb : (i - 3) * i.choose 2 ≤ 3 * d₁ + 12 * d₃)
    (hub : 3 * d₁ + 12 * d₃ ≤ (i - 2) * i.choose 2)
    (hubJ : 12 * d₁ + 30 * d₃ ≤ i * (i + 2).choose 2) :
    (i = 6 → 0 < d₃) ∧
      (i = 7 → 0 < d₃) ∧
      (i = 8 → 12 ≤ d₃) ∧
      (i = 9 → 21 ≤ d₃) ∧
      ¬ (10 ≤ i) := by
  have hcomb : 4 * ((i - 3) * i.choose 2) ≤ i * (i + 2).choose 2 + 18 * d₃ := by omega
  have hd3_le : 12 * d₃ ≤ (i - 2) * i.choose 2 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    have h1 : (6 : ℕ).choose 2 = 15 := by decide
    have h2 : (6 + 2 : ℕ).choose 2 = 28 := by decide
    omega
  · rintro rfl
    have h1 : (7 : ℕ).choose 2 = 21 := by decide
    have h2 : (7 + 2 : ℕ).choose 2 = 36 := by decide
    omega
  · rintro rfl
    have h1 : (8 : ℕ).choose 2 = 28 := by decide
    have h2 : (8 + 2 : ℕ).choose 2 = 45 := by decide
    omega
  · rintro rfl
    have h1 : (9 : ℕ).choose 2 = 36 := by decide
    have h2 : (9 + 2 : ℕ).choose 2 = 55 := by decide
    omega
  · intro hi10
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 10 := ⟨i - 10, by omega⟩
    have hsub3 : k + 10 - 3 = k + 7 := by omega
    have hsub2 : k + 10 - 2 = k + 8 := by omega
    rw [hsub3] at hcomb
    rw [hsub2] at hd3_le
    have h2_1 : 2 * (k + 10).choose 2 = (k + 10) * (k + 9) := by
      rw [Nat.choose_two_right, mul_comm,
        Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 10)).two_dvd]
      rfl
    have h2_2 : 2 * (k + 10 + 2).choose 2 = (k + 12) * (k + 11) := by
      rw [Nat.choose_two_right, mul_comm,
        Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 12)).two_dvd]
      rfl
    have hpoly : 8 * ((k + 7) * (2 * (k + 10).choose 2)) ≤
        2 * (k + 10) * (2 * (k + 10 + 2).choose 2) +
          3 * ((k + 8) * (2 * (k + 10).choose 2)) := by
      linarith
    rw [h2_1, h2_2] at hpoly
    nlinarith

private lemma punctured_case_add_four_false {i d₁ : ℕ} (hi : 6 ≤ i)
    (hlb : (i - 3) * i.choose 2 ≤ 3 * d₁)
    (hubJ : 30 * d₁ ≤ (i + 2) * (i + 4).choose 2) :
    False := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩
  have hsub3 : k + 6 - 3 = k + 3 := by omega
  have hadd2 : k + 6 + 2 = k + 8 := by omega
  rw [hsub3] at hlb
  rw [hadd2] at hubJ
  have h2_1 : 2 * (k + 6).choose 2 = (k + 6) * (k + 5) := by
    rw [Nat.choose_two_right, mul_comm,
      Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 6)).two_dvd]
    rfl
  have h2_2 : 2 * (k + 6 + 4).choose 2 = (k + 10) * (k + 9) := by
    rw [Nat.choose_two_right, mul_comm,
      Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 10)).two_dvd]
    rfl
  have hpoly : 10 * ((k + 3) * (2 * (k + 6).choose 2)) ≤
      (k + 8) * (2 * (k + 6 + 4).choose 2) := by
    linarith
  rw [h2_1, h2_2] at hpoly
  nlinarith

private lemma no_critical_word_puncturedPreparata
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hP₂ : IsPuncturedPreparataCode P₂)
    (hred₁ : IsReducedCode P₁)
    (J : P₁ ≃ P₂) (hJ : IsWeakIsometry P₁ P₂ J)
    (hJ0 : (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 0)
    (z : P₁) {i : ℕ} (hzi : hammingNorm z.1 = i)
    (hcrit₁ : ∀ u : P₁, hammingNorm u.1 < i → hammingNorm (J u).1 = hammingNorm u.1)
    (hcrit₂ : ∀ v : P₂, hammingNorm v.1 < i → hammingNorm (J.symm v).1 = hammingNorm v.1) :
    ¬ (i < hammingNorm (J z).1) := by
  intro hlt
  have hd₁ : (P₁ : Set (BinaryWord n)).hammingMinDist = 5 := hP₁.hammingMinDist_eq
  have hd₂ : (P₂ : Set (BinaryWord n)).hammingMinDist = 5 := hP₂.hammingMinDist_eq
  have hz0 : z.1 ≠ 0 := by
    intro h0
    have hi0 : i = 0 := by rw [← hzi, h0, hammingNorm_zero]
    have hz_eq : z = ⟨0, isReducedCode_iff.mp hred₁⟩ := Subtype.ext h0
    rw [hz_eq, hJ0, hammingNorm_zero, hi0] at hlt
    exact lt_irrefl 0 hlt
  have hi5 : 5 ≤ i := by
    rw [← hzi]
    exact (exists_smaller_weight_neighbor_puncturedPreparata hP₁ hred₁ z.2 hz0).1
  have hi6 : 6 ≤ i := by
    by_contra hlt6
    have hi_eq5 : i = 5 := by omega
    have hdz0 : hammingDist z.1 (⟨0, isReducedCode_iff.mp hred₁⟩ : P₁).1 = 5 := by
      rw [hammingDist_zero_right, hzi, hi_eq5]
    have hdJz : hammingDist (J z).1 (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 5 := by
      rw [← hd₁, ← (isWeakIsometry_iff.mp hJ z ⟨0, isReducedCode_iff.mp hred₁⟩), hd₁]
      exact hdz0
    rw [hJ0, hammingDist_zero_right] at hdJz
    omega
  obtain ⟨_, y, hyP₁, hdzy, hy_lt⟩ :=
    exists_smaller_weight_neighbor_puncturedPreparata hP₁ hred₁ z.2 hz0
  let y' : P₁ := ⟨y, hyP₁⟩
  have hJy_norm : hammingNorm (J y').1 = hammingNorm y := hcrit₁ y' (hzi ▸ hy_lt)
  have hdJzJy : hammingDist (J z).1 (J y').1 = 5 := by
    rw [← hd₁, ← (isWeakIsometry_iff.mp hJ z y'), hd₁]
    exact hdzy
  have hJz_le : hammingNorm (J z).1 ≤ i + 4 := by
    have htri : hammingNorm (J z).1 ≤ hammingNorm (J y').1 + hammingDist (J z).1 (J y').1 := by
      simpa [hammingDist_zero_left, hammingDist_comm (J z).1 (J y').1] using
        hammingDist_triangle (0 : BinaryWord n) (J y').1 (J z).1
    omega
  have hpar := even_hammingNorm_iff_of_isWeakIsometry_puncturedPreparata hP₁ hred₁ hJ hJ0 z
  rw [hzi] at hpar
  have hJz_cases : hammingNorm (J z).1 = i + 2 ∨ hammingNorm (J z).1 = i + 4 := by
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : Even (hammingNorm (J z).1) := hpar.mpr ⟨k, hk⟩
      rcases h1 with ⟨r, hr⟩
      omega
    · have h1 : ¬ Even (hammingNorm (J z).1) := by
        rw [hpar, Nat.not_even_iff_odd]
        exact ⟨k, hk⟩
      rw [Nat.not_even_iff_odd] at h1
      rcases h1 with ⟨r, hr⟩
      omega
  have hbij1 : #(adjWeightShell P₁ i (i - 1) z.1) =
      #(adjWeightShell P₂ (hammingNorm (J z).1) (i - 1) (J z).1) :=
    card_adjWeightShell_eq_of_critical_puncturedPreparata hP₁ hP₂ J hJ z hzi (by omega)
      hcrit₁ hcrit₂
  have hbij3 : #(adjWeightShell P₁ i (i - 3) z.1) =
      #(adjWeightShell P₂ (hammingNorm (J z).1) (i - 3) (J z).1) :=
    card_adjWeightShell_eq_of_critical_puncturedPreparata hP₁ hP₂ J hJ z hzi (by omega)
      hcrit₁ hcrit₂
  have hbij5 : #(adjWeightShell P₁ i (i - 5) z.1) =
      #(adjWeightShell P₂ (hammingNorm (J z).1) (i - 5) (J z).1) :=
    card_adjWeightShell_eq_of_critical_puncturedPreparata hP₁ hP₂ J hJ z hzi (by omega)
      hcrit₁ hcrit₂
  let d₁ := #(adjWeightShell P₁ i (i - 1) z.1)
  let d₃ := #(adjWeightShell P₁ i (i - 3) z.1)
  let d₅ := #(adjWeightShell P₁ i (i - 5) z.1)
  rcases lemma4_adjWeightShell_bounds hP₁ z.2 hzi with ⟨hlb_z, hub_z⟩
  change (i - 3) * i.choose 2 ≤ 3 * d₁ + 12 * d₃ + 30 * d₅ at hlb_z
  change 3 * d₁ + 12 * d₃ + 30 * d₅ ≤ (i - 2) * i.choose 2 at hub_z
  rcases hJz_cases with hJz2 | hJz4
  · rw [hJz2] at hbij1 hbij3 hbij5
    have hd₅0 : d₅ = 0 := by
      dsimp [d₅]
      rw [hbij5, adjWeightShell_eq_empty_of_lt _ (by omega), Finset.card_empty]
    rw [hd₅0] at hlb_z hub_z
    have hub_Jz := (lemma4_adjWeightShell_bounds hP₂ (J z).2 hJz2).2
    have hsub1 : i + 2 - 3 = i - 1 := by omega
    have hsub2 : i + 2 - 5 = i - 3 := by omega
    have hsub3 : i + 2 - 2 = i := by omega
    rw [hsub1, hsub2, hsub3, ← hbij1, ← hbij3] at hub_Jz
    change 3 * #(adjWeightShell P₂ (i + 2) (i + 2 - 1) (J z).1) +
      12 * d₁ + 30 * d₃ ≤ i * (i + 2).choose 2 at hub_Jz
    have hbounds := punctured_case_add_two_bounds
      (by omega : (i - 3) * i.choose 2 ≤ 3 * d₁ + 12 * d₃)
      (by omega : 3 * d₁ + 12 * d₃ ≤ (i - 2) * i.choose 2)
      (by omega : 12 * d₁ + 30 * d₃ ≤ i * (i + 2).choose 2)
    rcases (by omega : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ 10 ≤ i) with
      hi_eq | hi_eq | hi_eq | hi_eq | hi10
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (hbounds.1 hi_eq)
      rcases mem_adjWeightShell.mp hy₀ with ⟨_, hy₀P, hy₀w, _⟩
      have hy₀_ne0 : y₀ ≠ 0 := by rintro rfl; simp [hi_eq] at hy₀w
      have := (exists_smaller_weight_neighbor_puncturedPreparata hP₁ hred₁ hy₀P hy₀_ne0).1
      omega
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (hbounds.2.1 hi_eq)
      rcases mem_adjWeightShell.mp hy₀ with ⟨_, hy₀P, hy₀w, _⟩
      have hy₀_ne0 : y₀ ≠ 0 := by rintro rfl; simp [hi_eq] at hy₀w
      have := (exists_smaller_weight_neighbor_puncturedPreparata hP₁ hred₁ hy₀P hy₀_ne0).1
      omega
    · have hd₃_ge12 : 12 ≤ #(adjWeightShell P₂ 10 5 (J z).1) := by
        have h12 := hbounds.2.2.1 hi_eq
        dsimp [d₃] at h12
        rw [hbij3] at h12
        simpa [hi_eq] using h12
      let S := wordSupport (J z).1
      have hS10 : #S = 10 := by rw [card_wordSupport, hJz2, hi_eq]
      let B := (adjWeightShell P₂ 10 5 (J z).1).image wordSupport
      have hB_card : #B = #(adjWeightShell P₂ 10 5 (J z).1) :=
        Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp
      have hBS : ∀ β ∈ B, β ⊆ S ∧ #β = 5 := by
        intro β hβ
        rcases Finset.mem_image.mp hβ with ⟨u, hu, rfl⟩
        have hcounts := (lemma2_adjWeightShell_counts hP₂ (i := 10) (x := (J z).1)).2.2 u hu
        rcases mem_adjWeightShell.mp hu with ⟨_, _, huw, _⟩
        refine ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcounts.2), ?_⟩
        rw [card_wordSupport, huw]
      have hinter : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → #(β₁ ∩ β₂) ≤ 2 := by
        intro β₁ hβ₁ β₂ hβ₂ hne
        rcases Finset.mem_image.mp hβ₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hβ₂ with ⟨u₂, hu₂, rfl⟩
        rcases mem_adjWeightShell.mp hu₁ with ⟨_, hu₁P, hw₁, _⟩
        rcases mem_adjWeightShell.mp hu₂ with ⟨_, hu₂P, hw₂, _⟩
        have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (h ▸ rfl)
        have hdu : 5 ≤ hammingDist u₁ u₂ := hP₂.le_hammingDist hu₁P hu₂P hu_ne
        have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter u₁ u₂
        omega
      have hB_le8 := card_le_eight_of_weight_five_in_ten hS10 hBS hinter
      omega
    · have hd₃_ge21 : 21 ≤ #(adjWeightShell P₂ 11 6 (J z).1) := by
        have h21 := hbounds.2.2.2.1 hi_eq
        dsimp [d₃] at h21
        rw [hbij3] at h21
        simpa [hi_eq] using h21
      let S := wordSupport (J z).1
      have hS11 : #S = 11 := by rw [card_wordSupport, hJz2, hi_eq]
      let B := (adjWeightShell P₂ 11 6 (J z).1).image wordSupport
      have hB_card : #B = #(adjWeightShell P₂ 11 6 (J z).1) :=
        Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp
      have hBS : ∀ β ∈ B, β ⊆ S ∧ #β = 6 := by
        intro β hβ
        rcases Finset.mem_image.mp hβ with ⟨u, hu, rfl⟩
        have hcounts := (lemma2_adjWeightShell_counts hP₂ (i := 11) (x := (J z).1)).2.2 u hu
        rcases mem_adjWeightShell.mp hu with ⟨_, _, huw, _⟩
        refine ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcounts.2), ?_⟩
        rw [card_wordSupport, huw]
      have hinter : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → #(β₁ ∩ β₂) ≤ 3 := by
        intro β₁ hβ₁ β₂ hβ₂ hne
        rcases Finset.mem_image.mp hβ₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hβ₂ with ⟨u₂, hu₂, rfl⟩
        rcases mem_adjWeightShell.mp hu₁ with ⟨_, hu₁P, hw₁, _⟩
        rcases mem_adjWeightShell.mp hu₂ with ⟨_, hu₂P, hw₂, _⟩
        have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (h ▸ rfl)
        have hdu : 5 ≤ hammingDist u₁ u₂ := hP₂.le_hammingDist hu₁P hu₂P hu_ne
        have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter u₁ u₂
        omega
      have hB_le14 := card_le_fourteen_of_weight_six_in_eleven hS11 hBS hinter
      omega
    · exact hbounds.2.2.2.2 hi10
  · rw [hJz4] at hbij1 hbij3 hbij5
    have hd₃0 : d₃ = 0 := by
      dsimp [d₃]
      rw [hbij3, adjWeightShell_eq_empty_of_lt _ (by omega), Finset.card_empty]
    have hd₅0 : d₅ = 0 := by
      dsimp [d₅]
      rw [hbij5, adjWeightShell_eq_empty_of_lt _ (by omega), Finset.card_empty]
    rw [hd₃0, hd₅0] at hlb_z
    have hub_Jz := (lemma4_adjWeightShell_bounds hP₂ (J z).2 hJz4).2
    have hsub1 : i + 4 - 5 = i - 1 := by omega
    have hsub2 : i + 4 - 2 = i + 2 := by omega
    rw [hsub1, hsub2, ← hbij1] at hub_Jz
    change 3 * #(adjWeightShell P₂ (i + 4) (i + 4 - 1) (J z).1) +
      12 * #(adjWeightShell P₂ (i + 4) (i + 4 - 3) (J z).1) +
      30 * d₁ ≤ (i + 2) * (i + 4).choose 2 at hub_Jz
    exact punctured_case_add_four_false hi6 (by omega) (by omega)

private lemma hammingNorm_eq_of_isWeakIsometry_equiv_puncturedPreparata
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hP₂ : IsPuncturedPreparataCode P₂)
    (hred₁ : IsReducedCode P₁) (hred₂ : IsReducedCode P₂)
    (J : P₁ ≃ P₂) (hJ : IsWeakIsometry P₁ P₂ J)
    (hJ0 : (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 0) :
    ∀ x : P₁, hammingNorm (J x).1 = hammingNorm x.1 := by
  have hd₁ : (P₁ : Set (BinaryWord n)).hammingMinDist = 5 := hP₁.hammingMinDist_eq
  have hd₂ : (P₂ : Set (BinaryWord n)).hammingMinDist = 5 := hP₂.hammingMinDist_eq
  have hJsymm : IsWeakIsometry P₂ P₁ J.symm := by
    rw [isWeakIsometry_iff]
    intro u v
    rw [hd₂, ← hd₁, isWeakIsometry_iff.mp hJ (J.symm u) (J.symm v),
      J.apply_symm_apply, J.apply_symm_apply, Iff.comm]
  have hJsymm0 : (J.symm ⟨0, isReducedCode_iff.mp hred₂⟩).1 = 0 := by
    have h1 : J ⟨0, isReducedCode_iff.mp hred₁⟩ = ⟨0, isReducedCode_iff.mp hred₂⟩ :=
      Subtype.ext hJ0
    rw [← h1, J.symm_apply_apply]
  suffices ∀ i : ℕ,
      (∀ u : P₁, hammingNorm u.1 = i → hammingNorm (J u).1 = i) ∧
      (∀ v : P₂, hammingNorm v.1 = i → hammingNorm (J.symm v).1 = i) by
    intro x
    exact (this (hammingNorm x.1)).1 x rfl
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hcrit₁ : ∀ u : P₁, hammingNorm u.1 < i → hammingNorm (J u).1 = hammingNorm u.1 :=
      fun u hu ↦ (ih (hammingNorm u.1) hu).1 u rfl
    have hcrit₂ : ∀ v : P₂, hammingNorm v.1 < i → hammingNorm (J.symm v).1 = hammingNorm v.1 :=
      fun v hv ↦ (ih (hammingNorm v.1) hv).2 v rfl
    refine ⟨fun u hui ↦ ?_, fun v hvi ↦ ?_⟩
    · apply le_antisymm
      · by_contra hgt
        exact no_critical_word_puncturedPreparata hP₁ hP₂ hred₁ J hJ hJ0 u hui hcrit₁
          hcrit₂ (Nat.lt_of_not_ge hgt)
      · by_contra hlt
        have hlt' : hammingNorm (J u).1 < i := Nat.lt_of_not_ge hlt
        have hback := hcrit₂ (J u) hlt'
        rw [J.symm_apply_apply, hui] at hback
        omega
    · apply le_antisymm
      · by_contra hgt
        exact no_critical_word_puncturedPreparata hP₂ hP₁ hred₂ J.symm hJsymm hJsymm0 v hvi
          hcrit₂ (by simpa using hcrit₁) (Nat.lt_of_not_ge hgt)
      · by_contra hlt
        have hlt' : hammingNorm (J.symm v).1 < i := Nat.lt_of_not_ge hlt
        have hback := hcrit₁ (J.symm v) hlt'
        rw [J.apply_symm_apply, hvi] at hback
        omega

/-- Every weak isometry `J : P₁ → P₂` between reduced punctured Preparata codes with `J 0 = 0`
preserves the Hamming weight of every codeword: `hammingNorm (J x).1 = hammingNorm x.1`. -/
theorem hammingNorm_eq_of_isWeakIsometry_puncturedPreparata
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hP₂ : IsPuncturedPreparataCode P₂)
    (hred₁ : IsReducedCode P₁) (hred₂ : IsReducedCode P₂)
    {J : P₁ → P₂} (hJ : IsWeakIsometry P₁ P₂ J)
    (hJ0 : (J ⟨0, isReducedCode_iff.mp hred₁⟩).1 = 0) :
    ∀ x : P₁, hammingNorm (J x).1 = hammingNorm x.1 := by
  let J' : P₁ ≃ P₂ :=
    Equiv.ofBijective J (bijective_of_isWeakIsometry_puncturedPreparata hP₁ hP₂ hJ)
  exact hammingNorm_eq_of_isWeakIsometry_equiv_puncturedPreparata hP₁ hP₂ hred₁ hred₂ J' hJ hJ0

/-- Every weak isometry `J : P₁ → P₂` between two punctured Preparata codes `P₁` and `P₂` is a
code isometry (`IsCodeIsometry P₁ P₂ J`). -/
theorem isCodeIsometry_of_isWeakIsometry_puncturedPreparata
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hP₂ : IsPuncturedPreparataCode P₂)
    {J : P₁ → P₂} (hJ : IsWeakIsometry P₁ P₂ J) :
    IsCodeIsometry P₁ P₂ J := by
  rw [isCodeIsometry_iff]
  intro x y
  let P₁' := P₁.image (· + x.1)
  let P₂' := P₂.image (· + (J x).1)
  have hP₁' : IsPuncturedPreparataCode P₁' := hP₁.translate x.1
  have hP₂' : IsPuncturedPreparataCode P₂' := hP₂.translate (J x).1
  have hred₁' : IsReducedCode P₁' :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨x.1, x.2, binaryWord_add_self x.1⟩)
  have hred₂' : IsReducedCode P₂' :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨(J x).1, (J x).2, binaryWord_add_self (J x).1⟩)
  let e₁ : P₁ ≃ P₁' :=
    { toFun := fun u ↦ ⟨u.1 + x.1, Finset.mem_image_of_mem _ u.2⟩
      invFun := fun u' ↦ ⟨u'.1 + x.1, by
        rcases Finset.mem_image.mp u'.2 with ⟨w, hw, hw_eq⟩
        have : u'.1 + x.1 = w := by
          rw [← hw_eq, add_assoc, binaryWord_add_self, add_zero]
        rwa [this]⟩
      left_inv := fun u ↦ by ext1; simp [add_assoc]
      right_inv := fun u' ↦ by ext1; simp [add_assoc] }
  let e₂ : P₂ ≃ P₂' :=
    { toFun := fun v ↦ ⟨v.1 + (J x).1, Finset.mem_image_of_mem _ v.2⟩
      invFun := fun v' ↦ ⟨v'.1 + (J x).1, by
        rcases Finset.mem_image.mp v'.2 with ⟨w, hw, hw_eq⟩
        have : v'.1 + (J x).1 = w := by
          rw [← hw_eq, add_assoc, binaryWord_add_self, add_zero]
        rwa [this]⟩
      left_inv := fun v ↦ by ext1; simp [add_assoc]
      right_inv := fun v' ↦ by ext1; simp [add_assoc] }
  let J' : P₁' → P₂' := fun u' ↦ e₂ (J (e₁.symm u'))
  have hd₁ : (P₁ : Set (BinaryWord n)).hammingMinDist = 5 := hP₁.hammingMinDist_eq
  have hd₁' : (P₁' : Set (BinaryWord n)).hammingMinDist = 5 := hP₁'.hammingMinDist_eq
  have hJ' : IsWeakIsometry P₁' P₂' J' := by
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
  have hnorm := hammingNorm_eq_of_isWeakIsometry_puncturedPreparata hP₁' hP₂' hred₁' hred₂'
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

/-- **Theorem 1** (`main.tex` line 293): The minimal distance graphs of two punctured Preparata
codes `P₁` and `P₂` are isomorphic if and only if `P₁` and `P₂` are isometric. -/
theorem theorem1_minDistGraph_iso_iff_areIsometricCodes
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hP₂ : IsPuncturedPreparataCode P₂) :
    Nonempty (minDistGraph P₁ ≃g minDistGraph P₂) ↔ AreIsometricCodes P₁ P₂ := by
  have hd₁ : (P₁ : Set (BinaryWord n)).hammingMinDist = 5 := hP₁.hammingMinDist_eq
  have hd₂ : (P₂ : Set (BinaryWord n)).hammingMinDist = 5 := hP₂.hammingMinDist_eq
  have hd_eq : (P₁ : Set (BinaryWord n)).hammingMinDist =
      (P₂ : Set (BinaryWord n)).hammingMinDist := hd₁.trans hd₂.symm
  have hpos : 0 < (P₁ : Set (BinaryWord n)).hammingMinDist := by rw [hd₁]; decide
  rw [← areWeaklyIsometricCodes_iff_nonempty_minDistGraph_iso hd_eq hpos,
    areWeaklyIsometricCodes_iff, areIsometricCodes_iff]
  refine ⟨fun ⟨_, J, hJ⟩ ↦ ⟨J, isCodeIsometry_of_isWeakIsometry_puncturedPreparata hP₁ hP₂ hJ⟩,
    fun ⟨I, hI⟩ ↦ ⟨hd_eq, I, hI.isWeakIsometry⟩⟩

end Theorem1

/-! ### 2. Corollary 2 and Intended-Domain Non-Vacuity Witness at $n = 2^{10} - 1$ -/

section Corollary2

variable {n : ℕ}

/-- Every translate `C.image (· + c₀)` of a binary code `C` is equivalent to `C`. -/
theorem areEquivalentCodes_translate (C : Finset (BinaryWord n)) (c₀ : BinaryWord n) :
    AreEquivalentCodes C (C.image (· + c₀)) :=
  areEquivalentCodes_iff.mpr ⟨spaceAutomorphismOfPermAdd (Equiv.refl _) c₀,
    isSpaceAutomorphism_spaceAutomorphismOfPermAdd _ _,
    congrArg (fun f ↦ C.image f) (funext fun x ↦ by simp)⟩

/-- Every punctured Preparata code `P` of length `n ≥ 2 ^ 10 - 1` (`5 ^ 4 ≤ n`) is metrically
rigid. -/
theorem isMetricallyRigid_of_isPuncturedPreparataCode {P : Finset (BinaryWord n)}
    (hP : IsPuncturedPreparataCode P) (hn : 2 ^ 10 - 1 ≤ n) :
    IsMetricallyRigid P := by
  have hne : P.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hP.two_le_card)
  obtain ⟨c₀, hc₀⟩ := hne
  let P₀ := P.image (· + c₀)
  have hP₀ : IsPuncturedPreparataCode P₀ := hP.translate c₀
  have hred₀ : IsReducedCode P₀ :=
    isReducedCode_iff.mpr (Finset.mem_image.mpr ⟨c₀, hc₀, binaryWord_add_self c₀⟩)
  have hdes₀ := lemma1_puncturedPreparata_containsTDesign hP₀ hred₀
  have hrig₀ : IsMetricallyRigid P₀ :=
    theorem2_isMetricallyRigid_of_containsTDesign hred₀ hdes₀ (by omega : 5 ^ 4 ≤ n)
  rcases areEquivalentCodes_iff.mp (areEquivalentCodes_translate P c₀).symm with ⟨F, hF, hFP⟩
  exact hFP ▸ hrig₀.image_spaceAutomorphism hF

/-- **Corollary 2** (`main.tex` line 391): Let `n ≥ 2 ^ 10 - 1`. Two punctured Preparata codes
`P₁` and `P₂` of length `n` are equivalent if and only if their minimal distance graphs are
isomorphic. -/
theorem corollary2_areEquivalentCodes_iff_minDistGraph_iso
    {P₁ P₂ : Finset (BinaryWord n)}
    (hP₁ : IsPuncturedPreparataCode P₁) (hP₂ : IsPuncturedPreparataCode P₂)
    (hn : 2 ^ 10 - 1 ≤ n) :
    AreEquivalentCodes P₁ P₂ ↔ Nonempty (minDistGraph P₁ ≃g minDistGraph P₂) := by
  rw [theorem1_minDistGraph_iso_iff_areIsometricCodes hP₁ hP₂]
  refine ⟨fun h ↦ h.areIsometricCodes,
    fun hiso ↦ areEquivalentCodes_of_isMetricallyRigid
      (isMetricallyRigid_of_isPuncturedPreparataCode hP₁ hn) hiso⟩

/-- Concrete non-vacuity witness for **Theorem 1** and **Corollary 2** at `m = 10`,
`n = 2 ^ 10 - 1 = 1023`: there exists a reduced punctured Preparata code `P` of length `1023`
satisfying all hypotheses of Lemma 1, Corollary 1, Lemma 4, Theorem 1, and Corollary 2. -/
theorem exists_puncturedPreparataCode_witness_1023 :
    ∃ P : Finset (BinaryWord (2 ^ 10 - 1)),
      IsReducedCode P ∧ IsPuncturedPreparataCode P ∧
        IsMetricallyRigid P ∧
        (weightSupportBlocks P 5).IsTDesign 2 (2 ^ 10 - 1) 5 340 := by
  have hm : Even 10 := ⟨5, rfl⟩
  have hm4 : 4 ≤ 10 := by decide
  obtain ⟨P, hred, hd, hcard⟩ := exists_puncturedPreparataCode_of_even hm hm4 rfl
  have hP : IsPuncturedPreparataCode P :=
    isPuncturedPreparataCode_iff_card_eq.mpr ⟨10, hm, hm4, rfl, hd, hcard⟩
  refine ⟨P, hred, hP, isMetricallyRigid_of_isPuncturedPreparataCode hP (le_refl _), ?_⟩
  simpa using lemma1_puncturedPreparata_weightFive_isTDesign hP hred

end Corollary2

end Papers.arxiv_0902_2316
