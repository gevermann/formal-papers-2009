module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiansheng Yang and Yunying Zhang, "On the
   Upper Bounds of MDS Codes", arXiv:0904.4094 (v1), https://arxiv.org/abs/0904.4094. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.NonlinearMDS

/-!
# Definitions and Shared Counting Infrastructure for MDS Upper Bounds

This module provides shared combinatorial partitions, Hamming-isometric pair normalization,
pigeonhole averaging, disjoint-support packing bounds, and binomial-factorial identities used to
prove the upper bounds on `InformationTheory.maxMDSLength` in `Papers.«arxiv-0904.4094»`.

## Main declarations

* `Papers.«arxiv-0904.4094».twoPartPartition`: canonical `2`-block coordinate partition of
  `Fin (a + b)` into left block `0` of size `a` and right block `1` of size `b`, together with
  `Papers.«arxiv-0904.4094».isCoordPartition_twoPartPartition`.
* `Papers.«arxiv-0904.4094».twoWeight`: canonical weight profile `(w₀, w₁) : Fin 2 → ℕ`.
* `Papers.«arxiv-0904.4094».exists_mds_normalize_pair_one`: zero-preserving coordinatewise
  Hamming isometry sending a fixed nonzero pair `(a, b)` at two coordinates `(i₀, i₁)` to
  `(1, 1)`.
* `Papers.«arxiv-0904.4094».exists_pair_nonzero_card_mul_sq_ge`: pigeonhole averaging over
  `(q - 1)^2` nonzero coordinate pairs `(a, b)` in a subset of codewords supported on `{i₀, i₁}`.
* `Papers.«arxiv-0904.4094».exists_subset_card_mul_choose_ge`: double-counting averaging over
  `r`-element subsets `R ⊆ T` of a coordinate block `T`.
* `Papers.«arxiv-0904.4094».card_mul_sub_le_of_pairwise_disjoint_sdiff` and
  `Papers.«arxiv-0904.4094».card_mul_sub_le_of_pairwise_disjoint_compl_sdiff`: disjoint-support
  and disjoint-zero-support packing inequalities.
* `Papers.«arxiv-0904.4094».fallingProduct`: falling product
  `(q - 2) * ∏ i ∈ range m, (q + i)` and its combinatorial factorial identity
  `Papers.«arxiv-0904.4094».sub_one_mul_fallingProduct_eq_choose_mul_factorial`.

## Source correspondence

* `main.tex` (`arXiv:0904.4094v1`), Section 1 (definitions of code
  equivalence, zero normalization, $M_q(k)$, support/complement support, and partition weight
  enumerator) and the common double-counting arguments in Section 2.
-/

public section

open Finset

open scoped Nat

namespace Papers.arxiv_0904_4094

open InformationTheory

/-! ### Two-block coordinate partitions and weight profiles -/

/-- Split `Fin (a + b)` into two disjoint coordinate blocks: the left `a` indices (`Fin.castAdd b`)
and the right `b` indices (`Fin.natAdd a`). -/
def twoPartPartition (a b : ℕ) : Fin 2 → Finset (Fin (a + b))
  | 0 => Finset.univ.image (Fin.castAdd b)
  | 1 => Finset.univ.image (Fin.natAdd a)

/-- Definitional expansion of `Papers.«arxiv-0904.4094».twoPartPartition`. -/
theorem twoPartPartition_def (a b : ℕ) :
    twoPartPartition a b =
      fun i : Fin 2 ↦ match i with
        | 0 => Finset.univ.image (Fin.castAdd b)
        | 1 => Finset.univ.image (Fin.natAdd a) := by
  funext i
  fin_cases i <;> rfl

/-- Left block of `twoPartPartition a b`. -/
theorem twoPartPartition_zero (a b : ℕ) :
    twoPartPartition a b 0 = Finset.univ.image (Fin.castAdd b) :=
  (rfl)

/-- Right block of `twoPartPartition a b`. -/
theorem twoPartPartition_one (a b : ℕ) :
    twoPartPartition a b 1 = Finset.univ.image (Fin.natAdd a) :=
  (rfl)

/-- Cardinality of block `0` of `twoPartPartition a b`. -/
@[simp]
theorem card_twoPartPartition_zero (a b : ℕ) : (twoPartPartition a b 0).card = a := by
  rw [twoPartPartition_zero, Finset.card_image_of_injective _ (Fin.castAdd_injective a b),
    Finset.card_univ, Fintype.card_fin]

/-- Cardinality of block `1` of `twoPartPartition a b`. -/
@[simp]
theorem card_twoPartPartition_one (a b : ℕ) : (twoPartPartition a b 1).card = b := by
  rw [twoPartPartition_one, Finset.card_image_of_injective _ (Fin.natAdd_injective b a),
    Finset.card_univ, Fintype.card_fin]

/-- `twoPartPartition a b` is an `InformationTheory.IsCoordPartition` of `Fin (a + b)`. -/
theorem isCoordPartition_twoPartPartition (a b : ℕ) :
    IsCoordPartition (twoPartPartition a b) := by
  rw [isCoordPartition_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨v, _, hv⟩
      have hval := congrArg Fin.val hv
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨v, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨u, _, hu⟩
      have hval := congrArg Fin.val hu
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · exact (hij rfl).elim
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x.val < a
    · refine ⟨0, Finset.mem_image.mpr ⟨⟨x.val, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩⟩
    · refine ⟨1, Finset.mem_image.mpr ⟨⟨x.val - a, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩⟩
      simp only [Fin.val_natAdd]
      omega

/-- Membership criterion in block `0` of `twoPartPartition a b`. -/
@[simp]
theorem mem_twoPartPartition_zero {a b : ℕ} {x : Fin (a + b)} :
    x ∈ twoPartPartition a b 0 ↔ x.val < a := by
  simp only [twoPartPartition_zero, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro hx
    exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩

/-- Membership criterion in block `1` of `twoPartPartition a b`. -/
@[simp]
theorem mem_twoPartPartition_one {a b : ℕ} {x : Fin (a + b)} :
    x ∈ twoPartPartition a b 1 ↔ a ≤ x.val := by
  simp only [twoPartPartition_one, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    simp only [Fin.val_natAdd]
    omega
  · intro hx
    refine ⟨⟨x.val - a, by omega⟩, Fin.ext ?_⟩
    simp only [Fin.val_natAdd]
    omega

/-- Weight profile `(w₀, w₁)` represented as a map `Fin 2 → ℕ`. -/
def twoWeight (w₀ w₁ : ℕ) : Fin 2 → ℕ
  | 0 => w₀
  | 1 => w₁

/-- Definitional expansion of `Papers.«arxiv-0904.4094».twoWeight`. -/
theorem twoWeight_def (w₀ w₁ : ℕ) :
    twoWeight w₀ w₁ = fun i : Fin 2 ↦ match i with | 0 => w₀ | 1 => w₁ := by
  funext i
  fin_cases i <;> rfl

/-- Evaluation of `twoWeight` at index `0`. -/
@[simp]
theorem twoWeight_zero (w₀ w₁ : ℕ) : twoWeight w₀ w₁ 0 = w₀ :=
  (rfl)

/-- Evaluation of `twoWeight` at index `1`. -/
@[simp]
theorem twoWeight_one (w₀ w₁ : ℕ) : twoWeight w₀ w₁ 1 = w₁ :=
  (rfl)

/-- Total weight of `twoWeight w₀ w₁`. -/
theorem sum_twoWeight (w₀ w₁ : ℕ) : ∑ i : Fin 2, twoWeight w₀ w₁ i = w₀ + w₁ := by
  simp [Fin.sum_univ_two]

/-! ### Pair normalization and pigeonhole averaging -/

/-- Support membership invariance under zero-preserving coordinatewise Hamming isometries. -/
theorem mem_supportFinset_hammingIsometry_iff {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (σ : ι → α ≃ α) (hσ : ∀ i, σ i 0 = 0) (c : ι → α) (i : ι) :
    i ∈ supportFinset (TauCeti.hammingIsometry (Equiv.refl ι) σ c) ↔
      i ∈ supportFinset c := by
  simp only [mem_supportFinset, TauCeti.hammingIsometry_apply, Equiv.refl_apply, ne_eq]
  constructor
  · intro h hc
    exact h (by rw [hc, hσ i])
  · intro h hσc
    apply h
    apply (σ i).injective
    rw [hσc, hσ i]

/-- Support finset invariance under zero-preserving coordinatewise Hamming isometries. -/
theorem supportFinset_hammingIsometry {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (σ : ι → α ≃ α) (hσ : ∀ i, σ i 0 = 0) (c : ι → α) :
    supportFinset (TauCeti.hammingIsometry (Equiv.refl ι) σ c) =
      supportFinset c := by
  ext i
  exact mem_supportFinset_hammingIsometry_iff σ hσ c i

/-- Zero-preserving coordinatewise Hamming isometry normalizing any fixed nonzero pair `(a, b)` at
distinct coordinates `i₀ ≠ i₁` to `(1, 1)` while preserving the MDS property, membership of `0`, and
every coordinate-zero/support predicate `P`. -/
theorem exists_mds_normalize_pair_one {n q k : ℕ} [NeZero q] (hq : 2 ≤ q)
    {C : Finset (Fin n → Fin q)} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    (P : (Fin n → Fin q) → Prop)
    (hP : ∀ c (σ : Fin n → Fin q ≃ Fin q), (∀ i, σ i 0 = 0) →
      (P (TauCeti.hammingIsometry (Equiv.refl (Fin n)) σ c) ↔ P c))
    [DecidablePred P] :
    ∃ C' : Finset (Fin n → Fin q), IsNonlinearMDSCode C' k ∧ (0 : Fin n → Fin q) ∈ C' ∧
      (C'.filter fun c ↦ P c ∧ c i₀ = 1 ∧ c i₁ = 1).card =
        (C.filter fun c ↦ P c ∧ c i₀ = a ∧ c i₁ = b).card := by
  classical
  have h1 : (1 : Fin q) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    have h1q : (1 : Fin q).val = 1 := Fin.val_one' q ▸ Nat.mod_eq_of_lt (by omega)
    rw [h1q, Fin.val_zero] at hval
    omega
  let σ : Fin n → Fin q ≃ Fin q := fun j ↦
    if j = i₀ then Equiv.swap a 1 else if j = i₁ then Equiv.swap b 1 else Equiv.refl (Fin q)
  have hσ0 : ∀ j, σ j 0 = 0 := by
    intro j
    by_cases hj0 : j = i₀
    · simp [σ, hj0, Equiv.swap_apply_of_ne_of_ne ha.symm h1.symm]
    · by_cases hj1 : j = i₁
      · subst hj1
        simp [σ, hi.symm, Equiv.swap_apply_of_ne_of_ne hb.symm h1.symm]
      · simp [σ, hj0, hj1]
  let Φ := TauCeti.hammingIsometry (Equiv.refl (Fin n)) σ
  have hΦ0 : Φ 0 = 0 := by
    ext j
    simp [Φ, hσ0 j]
  refine ⟨C.image Φ, hC.image_hammingIsometry _ _, hΦ0 ▸ Finset.mem_image_of_mem Φ h0, ?_⟩
  have hcard_eq : ((C.image Φ).filter fun c ↦ P c ∧ c i₀ = 1 ∧ c i₁ = 1).card =
      (C.filter fun c ↦ P c ∧ c i₀ = a ∧ c i₁ = b).card := by
    refine Finset.card_bij (fun c _ ↦ Φ.symm c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_image] at hc
      rcases hc with ⟨⟨x, hx, rfl⟩, hxP, hxi₀, hxi₁⟩
      rw [Φ.symm_apply_apply x]
      refine Finset.mem_filter.mpr ⟨hx, (hP x σ hσ0).mp hxP, ?_, ?_⟩
      · change σ i₀ (x i₀) = 1 at hxi₀
        have hσi0 : σ i₀ = Equiv.swap a 1 := by simp [σ]
        rw [hσi0, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hxi₀
        exact hxi₀
      · change σ i₁ (x i₁) = 1 at hxi₁
        have hσi1 : σ i₁ = Equiv.swap b 1 := by simp [σ, hi.symm]
        rw [hσi1, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hxi₁
        exact hxi₁
    · intro _ _ _ _ h
      exact Φ.symm.injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨Φ x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Φ hx.1,
        (hP x σ hσ0).mpr hx.2.1, ?_, ?_⟩, Φ.symm_apply_apply x⟩
      · change σ i₀ (x i₀) = 1
        have hσi0 : σ i₀ = Equiv.swap a 1 := by simp [σ]
        rw [hσi0, hx.2.2.1, Equiv.swap_apply_left]
      · change σ i₁ (x i₁) = 1
        have hσi1 : σ i₁ = Equiv.swap b 1 := by simp [σ, hi.symm]
        rw [hσi1, hx.2.2.2, Equiv.swap_apply_left]
  convert hcard_eq

/-- Pigeonhole averaging over the `(q - 1)^2` nonzero coordinate pairs at `(i₀, i₁)`:
if `2 ≤ q` and every `c ∈ S` satisfies `c i₀ ≠ 0 ∧ c i₁ ≠ 0`, then some nonzero pair `(a, b)`
attains at least `S.card` divided by `(q - 1)^2` elements in multiplicative form. -/
theorem exists_pair_nonzero_card_mul_sq_ge {n q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (S : Finset (Fin n → Fin q)) (i₀ i₁ : Fin n)
    (hS : ∀ c ∈ S, c i₀ ≠ 0 ∧ c i₁ ≠ 0) :
    ∃ a b : Fin q, a ≠ 0 ∧ b ≠ 0 ∧
      S.card ≤ (q - 1) ^ 2 * (S.filter fun c ↦ c i₀ = a ∧ c i₁ = b).card := by
  classical
  let nz : Finset (Fin q) := Finset.univ.filter (· ≠ 0)
  have hnz_card : nz.card = q - 1 := by
    have hnz_eq : nz = (Finset.univ : Finset (Fin q)) \ {0} := by
      ext x
      simp [nz]
    rw [hnz_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]
  have hpart : S = (nz ×ˢ nz).biUnion fun p ↦ S.filter fun c ↦ c i₀ = p.1 ∧ c i₁ = p.2 := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, nz, Finset.mem_univ,
      true_and]
    constructor
    · intro hc
      exact ⟨(c i₀, c i₁), ⟨(hS c hc).1, (hS c hc).2⟩, hc, rfl, rfl⟩
    · rintro ⟨_, _, hc, _, _⟩
      exact hc
  have hdisj : ((nz ×ˢ nz : Finset (Fin q × Fin q)) : Set (Fin q × Fin q)).PairwiseDisjoint
      fun p ↦ S.filter fun c ↦ c i₀ = p.1 ∧ c i₁ = p.2 := by
    intro p _ q' _ hpq
    change Disjoint (S.filter fun c ↦ c i₀ = p.1 ∧ c i₁ = p.2)
      (S.filter fun c ↦ c i₀ = q'.1 ∧ c i₁ = q'.2)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hsum : S.card = ∑ p ∈ nz ×ˢ nz, (S.filter fun c ↦ c i₀ = p.1 ∧ c i₁ = p.2).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion hdisj
  have hne : (nz ×ˢ nz).Nonempty := by
    rw [← Finset.card_pos, Finset.card_product, hnz_card]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (nz ×ˢ nz)
    (fun p ↦ (S.filter fun c ↦ c i₀ = p.1 ∧ c i₁ = p.2).card) hne
  refine ⟨p.1, p.2, (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2,
    (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2, ?_⟩
  have hle := Finset.sum_le_card_nsmul (nz ×ˢ nz)
    (fun p ↦ (S.filter fun c ↦ c i₀ = p.1 ∧ c i₁ = p.2).card)
    (S.filter fun c ↦ c i₀ = p.1 ∧ c i₁ = p.2).card (fun q' hq' ↦ hpmax q' hq')
  rw [← hsum, smul_eq_mul, Finset.card_product, hnz_card, ← sq] at hle
  exact hle

/-- Double-counting averaging over `r`-element subsets of a coordinate block `T`:
if `B : Finset (Fin n → Fin q)` is a collection of codewords each satisfying `(S c).card = r'` for
some coordinate-subset map `S : (Fin n → Fin q) → Finset (Fin n)` with `S c ⊆ T`, and `r ≤ T.card`,
then there exists `R ∈ T.powersetCard r` such that
`B.card * r'.choose r ≤ T.card.choose r * (B.filter fun c ↦ R ⊆ S c).card`. -/
theorem exists_subset_card_mul_choose_ge {n q : ℕ}
    (B : Finset (Fin n → Fin q)) (T : Finset (Fin n))
    (S : (Fin n → Fin q) → Finset (Fin n)) (r r' : ℕ)
    (hST : ∀ c ∈ B, S c ⊆ T) (hScard : ∀ c ∈ B, (S c).card = r') (hrT : r ≤ T.card) :
    ∃ R ∈ T.powersetCard r,
      B.card * r'.choose r ≤ T.card.choose r * (B.filter fun c ↦ R ⊆ S c).card := by
  classical
  have hne : (T.powersetCard r).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hrT
  have hsum : ∑ R ∈ T.powersetCard r, (B.filter fun c ↦ R ⊆ S c).card =
      B.card * r'.choose r := by
    have h0 : ∑ R ∈ T.powersetCard r, (B.filter fun c ↦ R ⊆ S c).card =
        ∑ R ∈ T.powersetCard r, ∑ c ∈ B, if R ⊆ S c then 1 else 0 := by
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h0, Finset.sum_comm]
    have hinner : ∀ c ∈ B, (∑ R ∈ T.powersetCard r, if R ⊆ S c then (1 : ℕ) else 0) =
        r'.choose r := by
      intro c hc
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hflt : (T.powersetCard r).filter (fun R ↦ R ⊆ S c) = (S c).powersetCard r := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨_, hcard⟩, hRS⟩ ↦ ⟨hRS, hcard⟩,
          fun ⟨hRS, hcard⟩ ↦ ⟨⟨hRS.trans (hST c hc), hcard⟩, hRS⟩⟩
      rw [hflt, Finset.card_powersetCard, hScard c hc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  obtain ⟨R, hR, hRmax⟩ := Finset.exists_max_image (T.powersetCard r)
    (fun R ↦ (B.filter fun c ↦ R ⊆ S c).card) hne
  refine ⟨R, hR, ?_⟩
  have hle := Finset.sum_le_card_nsmul (T.powersetCard r)
    (fun R ↦ (B.filter fun c ↦ R ⊆ S c).card)
    (B.filter fun c ↦ R ⊆ S c).card (fun R' hR' ↦ hRmax R' hR')
  rw [hsum, smul_eq_mul, Finset.card_powersetCard] at hle
  exact hle

/-! ### Disjoint-support and disjoint-zero-support packing bounds -/

/-- Disjoint-support packing bound: if every `c ∈ B` has weight `w`, contains `R` in its support,
and any two distinct `u, v ∈ B` satisfy `supp(u) ∩ supp(v) ⊆ R`, then `B.card * (w - R.card) ≤
n - R.card`. -/
theorem card_mul_sub_le_of_pairwise_disjoint_sdiff {n q : ℕ} [NeZero q]
    (B : Finset (Fin n → Fin q)) (R : Finset (Fin n)) (w : ℕ)
    (hwt : ∀ c ∈ B, (supportFinset c).card = w)
    (hR : ∀ c ∈ B, R ⊆ supportFinset c)
    (hdisj : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      supportFinset u ∩ supportFinset v ⊆ R) :
    B.card * (w - R.card) ≤ n - R.card := by
  have hdisj_sdiff : (B : Set (Fin n → Fin q)).PairwiseDisjoint
      (fun c ↦ supportFinset c \ R) := by
    intro u hu v hv huv
    change Disjoint (supportFinset u \ R) (supportFinset v \ R)
    rw [Finset.disjoint_left]
    intro i hiu hiv
    rw [Finset.mem_sdiff] at hiu hiv
    exact hiu.2 (hdisj u hu v hv huv (Finset.mem_inter.mpr ⟨hiu.1, hiv.1⟩))
  have hsub : B.biUnion (fun c ↦ supportFinset c \ R) ⊆
      (Finset.univ : Finset (Fin n)) \ R := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨c, _, hc⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hc).2⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ R),
    Finset.card_univ, Fintype.card_fin] at hcard_le
  have hterm : ∀ c ∈ B, (supportFinset c \ R).card = w - R.card := by
    intro c hc
    rw [Finset.card_sdiff_of_subset (hR c hc), hwt c hc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hcard_le
  exact hcard_le

/-- Disjoint-zero-support packing bound: if every `c ∈ B` has zero-support
`(supportFinset c)ᶜ` of cardinality `z`, contains `R` in its zero-support, and any two distinct
`u, v ∈ B` satisfy `(supportFinset u)ᶜ ∩ (supportFinset v)ᶜ ⊆ R`, while `T₁` is disjoint from
all `(supportFinset c)ᶜ` and from `R`, then `B.card * (z - R.card) ≤ (n - T₁.card) - R.card`. -/
theorem card_mul_sub_le_of_pairwise_disjoint_compl_sdiff {n q : ℕ} [NeZero q]
    (B : Finset (Fin n → Fin q)) (R T₁ : Finset (Fin n)) (z : ℕ)
    (hz : ∀ c ∈ B, (supportFinset c)ᶜ.card = z)
    (hR : ∀ c ∈ B, R ⊆ (supportFinset c)ᶜ)
    (hdisjT : ∀ c ∈ B, Disjoint (supportFinset c)ᶜ T₁)
    (hRT : Disjoint R T₁)
    (hdisj : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      (supportFinset u)ᶜ ∩ (supportFinset v)ᶜ ⊆ R) :
    B.card * (z - R.card) ≤ n - T₁.card - R.card := by
  have hdisj_sdiff : (B : Set (Fin n → Fin q)).PairwiseDisjoint
      (fun c ↦ (supportFinset c)ᶜ \ R) := by
    intro u hu v hv huv
    change Disjoint ((supportFinset u)ᶜ \ R) ((supportFinset v)ᶜ \ R)
    rw [Finset.disjoint_left]
    intro i hiu hiv
    rw [Finset.mem_sdiff] at hiu hiv
    exact hiu.2 (hdisj u hu v hv huv (Finset.mem_inter.mpr ⟨hiu.1, hiv.1⟩))
  have hsub : B.biUnion (fun c ↦ (supportFinset c)ᶜ \ R) ⊆
      ((Finset.univ : Finset (Fin n)) \ T₁) \ R := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨c, hc, hci⟩
    rw [Finset.mem_sdiff] at hci
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hdisjT c hc) hci.1⟩,
        hci.2⟩
  have hcard_le := Finset.card_le_card hsub
  have hRsub : R ⊆ (Finset.univ : Finset (Fin n)) \ T₁ := fun i hi ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hRT hi⟩
  rw [Finset.card_biUnion hdisj_sdiff, Finset.card_sdiff_of_subset hRsub,
    Finset.card_sdiff_of_subset (Finset.subset_univ T₁), Finset.card_univ, Fintype.card_fin]
    at hcard_le
  have hterm : ∀ c ∈ B, ((supportFinset c)ᶜ \ R).card = z - R.card := by
    intro c hc
    rw [Finset.card_sdiff_of_subset (hR c hc), hz c hc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hcard_le
  exact hcard_le

/-! ### Falling product and binomial-factorial identity -/

/-- Falling product `(q - 2) * ∏ i ∈ Finset.range m, (q + i)` representing the product
`(q + m - 1) ⋯ (q + 1) q (q - 2)` in divisibility criteria for MDS upper bounds. -/
def fallingProduct (q m : ℕ) : ℕ :=
  (q - 2) * ∏ i ∈ Finset.range m, (q + i)

/-- Definitional expansion of `Papers.«arxiv-0904.4094».fallingProduct`. -/
theorem fallingProduct_def (q m : ℕ) :
    fallingProduct q m = (q - 2) * ∏ i ∈ Finset.range m, (q + i) :=
  (rfl)

/-- Base case of `fallingProduct` at `m = 0`. -/
@[simp]
theorem fallingProduct_zero (q : ℕ) : fallingProduct q 0 = q - 2 := by
  simp [fallingProduct]

/-- Inductive step of `fallingProduct`. -/
theorem fallingProduct_succ (q m : ℕ) :
    fallingProduct q (m + 1) = fallingProduct q m * (q + m) := by
  simp only [fallingProduct, Finset.prod_range_succ]
  ring

/-- Core combinatorial identity connecting `(q - 1)` times `fallingProduct q l` with binomial
coefficients `(q + l - 1).choose (l + 2) * (l + 2)!`: for all `q ≥ 2` and `l : ℕ`,
`(q - 1) * fallingProduct q l = (q + l - 1).choose (l + 2) * (l + 2)!`. -/
theorem sub_one_mul_fallingProduct_eq_choose_mul_factorial {q : ℕ} (hq : 2 ≤ q) (l : ℕ) :
    (q - 1) * fallingProduct q l = (q + l - 1).choose (l + 2) * (l + 2)! := by
  induction l with
  | zero =>
    have hch : (q - 1).choose 2 * 2! = (q - 1) * (q - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (q - 1) 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero] at hdesc
      rw [mul_comm, ← hdesc, Nat.sub_zero, show (q - 1) - 1 = q - 2 by omega]
      ring
    simpa [fallingProduct_zero] using hch.symm
  | succ l ih =>
    have h1 : (q + (l + 1) - 1) = (q + l - 1) + 1 := by omega
    have hdesc0 := Nat.descFactorial_eq_factorial_mul_choose (q + l - 1) (l + 2)
    have hsucc := Nat.succ_descFactorial_succ (q + l - 1) (l + 2)
    have hid : (q + (l + 1) - 1).choose ((l + 1) + 2) * ((l + 1) + 2)! =
        ((q + l - 1).choose (l + 2) * (l + 2)!) * (q + l) := by
      rw [h1]
      calc ((q + l - 1) + 1).choose (l + 2 + 1) * (l + 2 + 1)!
          = ((q + l - 1) + 1).descFactorial (l + 2 + 1) := by
              rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
        _ = ((q + l - 1) + 1) * (q + l - 1).descFactorial (l + 2) := hsucc
        _ = (q + l) * ((l + 2)! * (q + l - 1).choose (l + 2)) := by
              rw [hdesc0, show (q + l - 1) + 1 = q + l by omega]
        _ = ((q + l - 1).choose (l + 2) * (l + 2)!) * (q + l) := by ring
    rw [fallingProduct_succ, ← mul_assoc, ih, hid]

/-- Dual-indexed form of `sub_one_mul_fallingProduct_eq_choose_mul_factorial`:
for `q ≥ 3` and `k ≥ 3`,
`(q - 1) * fallingProduct q (k - 3) = (q + k - 4).choose (q - 3) * (k - 1)!`. -/
theorem sub_one_mul_fallingProduct_eq_choose_sub_mul_factorial {q k : ℕ}
    (hq : 3 ≤ q) (hk : 3 ≤ k) :
    (q - 1) * fallingProduct q (k - 3) = (q + k - 4).choose (q - 3) * (k - 1)! := by
  have h1 := sub_one_mul_fallingProduct_eq_choose_mul_factorial (by omega : 2 ≤ q) (k - 3)
  have hsub1 : q + (k - 3) - 1 = q + k - 4 := by omega
  have hsub2 : k - 3 + 2 = k - 1 := by omega
  have hle : k - 1 ≤ q + k - 4 := by omega
  have hsym := Nat.choose_symm hle
  have hsub3 : (q + k - 4) - (k - 1) = q - 3 := by omega
  rw [hsub1, hsub2, ← hsym, hsub3] at h1
  exact h1

end Papers.arxiv_0904_4094
