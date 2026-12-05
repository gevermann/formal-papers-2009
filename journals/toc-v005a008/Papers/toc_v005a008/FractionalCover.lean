module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Holenstein, "Parallel Repetition:
   Simplifications and the No-Signaling Case", toc-v005a008, DOI:
   https://doi.org/10.4086/toc.2009.v005a008. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v005a008.Defs
public import Papers.toc_v005a008.Preliminaries
public import Papers.toc_v005a008.ParallelRepetition
import CslibFrontier.Computability.PCP.ParallelRepetition.CoordinateModel
import CslibFrontier.Computability.PCP.ParallelRepetition.Embedding
import CslibFrontier.Probability.CorrelatedSampling.Embeddability
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Improving the Rate via Exact Fractional Product Covers (Sections 8 & 10.2)

Formalizes Section 8 and Section 10.2 of Thomas Holenstein's *Parallel Repetition:
Simplifications and the No-Signaling Case* (Theory of Computing, 2009;
`doi:10.4086/toc.2009.v005a008`).

## Main results

* `lemma_8_3`: any channel of the product form `P_{Z | A = a, B = b}(z) = f(a, z) g(b, z)`
  satisfies the Markov condition `A ↔ Z ↔ B` for every product distribution `P_A P_B`
  (Lemma 8.3).
* `lemma_10_1`: converse of Lemma 8.3 — any channel satisfying `A ↔ Z ↔ B` for all product
  distributions `P_A P_B` factors as `f(a, z) g(b, z)` with `f, g ∈ [0, 1]` (Lemma 10.1,
  Section 10.2).
* `lemma_8_4`: an exact fractional product cover of size `α` for `Q` yields a conditional
  distribution `P_{Z | A B}` over `Fin α ⊕ (A × B)` satisfying `A ↔ Z ↔ B` on every product
  distribution and `Q a b ↔ z.isLeft` on its support (Lemma 8.4).
* `claim_8_5`: strengthening of Claim 6.2 to arbitrary Markov-preserving channels (Claim 8.5).
* `lemma_8_6`: recursion bound `p_n ≤ (1 - (1 - v)² / (10 c))^n` for `v < 1` and `c > 5`
  (Lemma 8.6, accounting for integer rounding).
* `theorem_8_2_gt_one`, `theorem_8_2_eq_one`: rate-improved Parallel Repetition Theorem for
  games admitting exact fractional product covers of size `α > 1` (Equation (8.1)) and `α = 1`
  (Equation (8.2)) (Theorem 8.2).
-/

public section

namespace Papers.toc_v005a008

open Finset
open Cslib.PCP
open Cslib.PCP.ParallelRepetition
open Cslib.Probability.PMF
  (pi conditionalSnd sideJoint uniformOfFintype uniformOfFinset dist_map_le
   toOuterMeasure_toReal_pos_iff toOuterMeasure_toReal_le_one)
open Cslib.Probability.CorrelatedSampling
  (condX condY withKernel isEmbeddable_map_fst_of_apply_eq_mul
   dist_withKernel_condX_le dist_withKernel_condY_le)
open scoped ENNReal Cslib.Probability.PMF

/-! ### Sections 8 & 10.2: Product Channels and Markov Chains (Lemmas 8.3, 10.1, 8.4, Claim 8.5) -/

/-- **Lemma 8.3**: if a channel `K : A → B → PMF Z` factors as `K a b z = f a z * g b z` with
nonnegative `f`, then for every product distribution `pA ⊗ pB`, the joint distribution of
`(A, Z, B)` satisfies the Markov condition `A ↔ Z ↔ B`. -/
theorem lemma_8_3 {A B Z : Type*} (pA : PMF A) (pB : PMF B) (K : A → B → PMF Z)
    (f : A → Z → ℝ) (g : B → Z → ℝ)
    (hf0 : ∀ a z, 0 ≤ f a z)
    (hK : ∀ a b z, (K a b z).toReal = f a z * g b z) :
    IsMarkovChain (pA.bind fun a ↦ pB.bind fun b ↦ (K a b).map fun z ↦ (a, z, b)) := by
  classical
  refine isMarkovChain_of_apply_eq_mul _
    (fun z a ↦ pA a * ENNReal.ofReal (f a z))
    (fun z b ↦ pB b * ENNReal.ofReal (g b z)) fun a z b ↦ ?_
  have hK_eq : K a b z = ENNReal.ofReal (f a z) * ENNReal.ofReal (g b z) := by
    rw [← ENNReal.ofReal_mul (hf0 a z), ← hK a b z, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.bind_apply, tsum_eq_single b]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp only [↓reduceIte, hK_eq]; ring
      · intro z' hz'; simp [Ne.symm hz']
    · intro b' hb'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro z'; simp [Ne.symm hb']
  · intro a' ha'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro b'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro z'; simp [Ne.symm ha']

/-- Helper: cross-ratio identity (Equation (10.4)) from the Markov condition on `2 × 2` uniform
product distributions. -/
private theorem channel_cross_mul_eq {A B Z : Type*} [Finite A] [Finite B]
    (K : A → B → PMF Z)
    (hM : ∀ (pA : PMF A) (pB : PMF B),
      IsMarkovChain (pA.bind fun a ↦ pB.bind fun b ↦ (K a b).map fun z ↦ (a, z, b)))
    (z : Z) (a a' : A) (b b' : B) :
    (K a b z).toReal * (K a' b' z).toReal = (K a b' z).toReal * (K a' b z).toReal := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  by_cases ha : a = a'
  · subst ha; ring
  by_cases hb : b = b'
  · subst hb; ring
  let sA : Finset A := {a, a'}
  let sB : Finset B := {b, b'}
  have hsA : sA.Nonempty := ⟨a, by simp [sA]⟩
  have hsB : sB.Nonempty := ⟨b, by simp [sB]⟩
  have hcardA : sA.card = 2 := Finset.card_pair ha
  have hcardB : sB.card = 2 := Finset.card_pair hb
  let pA : PMF A := uniformOfFinset sA hsA
  let pB : PMF B := uniformOfFinset sB hsB
  have hpA_apply : ∀ x, pA x = if x = a ∨ x = a' then (2 : ENNReal)⁻¹ else 0 := fun x ↦ by
    simp [pA, sA, Cslib.Probability.PMF.uniformOfFinset_apply, hcardA]
  have hpB_apply : ∀ y, pB y = if y = b ∨ y = b' then (2 : ENNReal)⁻¹ else 0 := fun y ↦ by
    simp [pB, sB, Cslib.Probability.PMF.uniformOfFinset_apply, hcardB]
  set P := pA.bind fun x ↦ pB.bind fun y ↦ (K x y).map fun w ↦ (x, w, y)
  have hP_apply : ∀ x w y, P (x, w, y) = pA x * pB y * K x y w := fun x w y ↦ by
    rw [PMF.bind_apply, tsum_eq_single x]
    · rw [PMF.bind_apply, tsum_eq_single y]
      · rw [PMF.map_apply, tsum_eq_single w]
        · simp [mul_assoc]
        · intro w' hw'; simp [Ne.symm hw']
      · intro y' hy'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
        intro w'; simp [Ne.symm hy']
    · intro x' hx'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro y'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro w'; simp [Ne.symm hx']
  have hm := (isMarkovChain_iff_mul P).mp (hM pA pB) a z b
  have hsumA : ∀ F : A → ENNReal, ∑ x : A, pA x * F x = (2 : ENNReal)⁻¹ * (F a + F a') :=
    fun F ↦ by
      have hsub : ∑ x : A, pA x * F x = ∑ x ∈ sA, pA x * F x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
        have h0 : pA x = 0 := by simp [pA, Cslib.Probability.PMF.uniformOfFinset_apply, hx]
        simp [h0]
      rw [hsub, Finset.sum_pair ha]
      simp only [hpA_apply, true_or, or_true, ↓reduceIte, mul_add]
  have hsumB : ∀ F : B → ENNReal, ∑ y : B, pB y * F y = (2 : ENNReal)⁻¹ * (F b + F b') :=
    fun F ↦ by
      have hsub : ∑ y : B, pB y * F y = ∑ y ∈ sB, pB y * F y := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
        have h0 : pB y = 0 := by simp [pB, Cslib.Probability.PMF.uniformOfFinset_apply, hy]
        simp [h0]
      rw [hsub, Finset.sum_pair hb]
      simp only [hpB_apply, true_or, or_true, ↓reduceIte, mul_add]
  have h4 : (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ = (4 : ENNReal)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have hPZ : (P.map fun t ↦ t.2.1) z =
      (4 : ENNReal)⁻¹ * (K a b z + K a b' z + K a' b z + K a' b' z) := by
    rw [PMF.map_apply, tsum_prod', tsum_fintype]
    have hinner : ∀ x : A, (∑' wy : Z × B, if z = wy.1 then P (x, wy) else 0) =
        pA x * ((2 : ENNReal)⁻¹ * (K x b z + K x b' z)) := fun x ↦ by
      rw [tsum_prod', tsum_eq_single z]
      · simp only [↓reduceIte, tsum_fintype, hP_apply, mul_assoc, ← Finset.mul_sum, hsumB]
      · intro w' hw'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hw']
    simp_rw [hinner]
    rw [hsumA]
    calc (2 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ * (K a b z + K a b' z) +
          (2 : ENNReal)⁻¹ * (K a' b z + K a' b' z))
        = ((2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹) *
            (K a b z + K a b' z + K a' b z + K a' b' z) := by ring
      _ = _ := by rw [h4]
  have hPZA : (P.map fun t ↦ (t.2.1, t.1)) (z, a) = (4 : ENNReal)⁻¹ * (K a b z + K a b' z) := by
    rw [PMF.map_apply, tsum_prod', tsum_eq_single a]
    · rw [tsum_prod', tsum_eq_single z]
      · simp only [↓reduceIte, tsum_fintype, hP_apply, mul_assoc, ← Finset.mul_sum, hsumB]
        rw [hpA_apply, ite_eq_left (Or.inl rfl), ← mul_assoc, h4]
      · intro w' hw'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hw']
    · intro x' hx'
      exact tsum_eq_zero_iff.mpr fun wy ↦ by
        rw [ite_eq_right]; intro heq; exact hx' (congrArg Prod.snd heq).symm
  have hPZB : (P.map fun t ↦ (t.2.1, t.2.2)) (z, b) = (4 : ENNReal)⁻¹ * (K a b z + K a' b z) := by
    rw [PMF.map_apply, tsum_prod', tsum_fintype]
    trans ∑ x : A, pA x * ((2 : ENNReal)⁻¹ * K x b z)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [tsum_eq_single (z, b)]
      · simp only [↓reduceIte, hP_apply, hpB_apply, true_or, mul_assoc]
      · rintro ⟨w', y'⟩ hwy; exact ite_eq_right (Ne.symm hwy)
    · rw [hsumA]
      calc (2 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ * K a b z + (2 : ENNReal)⁻¹ * K a' b z)
          = ((2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹) * (K a b z + K a' b z) := by ring
        _ = _ := by rw [h4]
  have hP0 : P (a, z, b) = (4 : ENNReal)⁻¹ * K a b z := by
    rw [hP_apply, hpA_apply, hpB_apply, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl), h4]
  rw [hP0, hPZ, hPZA, hPZB] at hm
  have hreal := congrArg ENNReal.toReal hm
  have hnt : ∀ x y, K x y z ≠ ⊤ := fun x y ↦ PMF.apply_ne_top _ _
  have h2nt : ∀ x₁ y₁ x₂ y₂, K x₁ y₁ z + K x₂ y₂ z ≠ ⊤ := fun _ _ _ _ ↦
    ENNReal.add_ne_top.mpr ⟨hnt _ _, hnt _ _⟩
  have h3nt : K a b z + K a b' z + K a' b z ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h2nt _ _ _ _, hnt _ _⟩
  have h4r : ((4 : ENNReal)⁻¹).toReal = 1 / 4 := by norm_num
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add h3nt (hnt _ _), ENNReal.toReal_add (h2nt _ _ _ _) (hnt _ _),
    ENNReal.toReal_add (hnt _ _) (hnt _ _), ENNReal.toReal_add (hnt _ _) (hnt _ _),
    h4r] at hreal
  linarith

/-- **Lemma 10.1 (Converse of Lemma 8.3, Section 10.2)**:
if a conditional distribution `K : A → B → PMF Z` over finite sets `A, B, Z` satisfies
`A ↔ Z ↔ B` for every product distribution `P_A P_B`, then there exist functions
`f : A → Z → [0, 1]` and `g : B → Z → [0, 1]` such that `K a b z = f a z * g b z`. -/
theorem lemma_10_1 {A B Z : Type*} [Finite A] [Finite B]
    (K : A → B → PMF Z)
    (hM : ∀ (pA : PMF A) (pB : PMF B),
      IsMarkovChain (pA.bind fun a ↦ pB.bind fun b ↦ (K a b).map fun z ↦ (a, z, b))) :
    ∃ (f : A → Z → ℝ) (g : B → Z → ℝ),
      (∀ a z, 0 ≤ f a z ∧ f a z ≤ 1) ∧
      (∀ b z, 0 ≤ g b z ∧ g b z ≤ 1) ∧
      ∀ a b z, (K a b z).toReal = f a z * g b z := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hcross := channel_cross_mul_eq K hM
  have hex : ∀ z : Z, ∃ (fz : A → ℝ) (gz : B → ℝ),
      (∀ a, 0 ≤ fz a ∧ fz a ≤ 1) ∧ (∀ b, 0 ≤ gz b ∧ gz b ≤ 1) ∧
      ∀ a b, (K a b z).toReal = fz a * gz b := by
    intro z
    by_cases hpos : ∃ a b, 0 < (K a b z).toReal
    · obtain ⟨a₀, b₀, h0⟩ := hpos
      have hBne : (univ : Finset B).Nonempty := ⟨b₀, mem_univ b₀⟩
      obtain ⟨bStar, -, hbmax⟩ :=
        Finset.exists_max_image (univ : Finset B) (fun b ↦ (K a₀ b z).toReal) hBne
      have hstar_pos : 0 < (K a₀ bStar z).toReal :=
        lt_of_lt_of_le h0 (hbmax b₀ (mem_univ b₀))
      refine ⟨fun a ↦ (K a bStar z).toReal,
        fun b ↦ (K a₀ b z).toReal / (K a₀ bStar z).toReal,
        fun a ↦ ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩,
        fun b ↦ ⟨div_nonneg ENNReal.toReal_nonneg hstar_pos.le,
          (div_le_one hstar_pos).mpr (hbmax b (mem_univ b))⟩,
        fun a b ↦ ?_⟩
      rw [mul_div_assoc', eq_div_iff hstar_pos.ne', hcross z a a₀ b bStar]
    · push Not at hpos
      refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
        fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun a b ↦ ?_⟩
      rw [mul_zero]
      exact le_antisymm (hpos a b) ENNReal.toReal_nonneg
  choose f' g' hf' hg' hfg' using hex
  exact ⟨fun a z ↦ f' z a, fun b z ↦ g' z b,
    fun a z ↦ hf' z a, fun b z ↦ hg' z b, fun a b z ↦ hfg' z a b⟩

/-- Alice's factor in the channel built from an exact fractional product cover `C`. -/
private noncomputable def coverAliceWeight {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) (a : A) : Fin α ⊕ (A × B) → ℝ
  | .inl i => C.f a i
  | .inr (a₀, b₀) => by classical exact if ¬ Q a₀ b₀ ∧ a = a₀ then 1 else 0

/-- Bob's factor in the channel built from an exact fractional product cover `C`. -/
private noncomputable def coverBobWeight {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) (b : B) : Fin α ⊕ (A × B) → ℝ
  | .inl i => C.g b i
  | .inr (_, b₀) => by classical exact if b = b₀ then 1 else 0

private theorem coverAliceWeight_nonneg {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) (a : A) (z : Fin α ⊕ (A × B)) :
    0 ≤ coverAliceWeight C a z := by
  cases z with
  | inl i => exact C.f_nonneg a i
  | inr p => dsimp only [coverAliceWeight]; split_ifs <;> norm_num

private theorem coverBobWeight_nonneg {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) (b : B) (z : Fin α ⊕ (A × B)) :
    0 ≤ coverBobWeight C b z := by
  cases z with
  | inl i => exact C.g_nonneg b i
  | inr p => dsimp only [coverBobWeight]; split_ifs <;> norm_num

/-- The conditional distribution `P_{Z | A = a, B = b}` constructed from an exact fractional
product cover `C` of size `α` for `Q` (Lemma 8.4). -/
noncomputable def coverChannel {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) (a : A) (b : B) : PMF (Fin α ⊕ (A × B)) := by
  classical
  let w : Fin α ⊕ (A × B) → ENNReal := fun z ↦ match z with
    | .inl i => ENNReal.ofReal (C.f a i * C.g b i)
    | .inr p => if ¬ Q a b ∧ p = (a, b) then 1 else 0
  refine ⟨w, ?_⟩
  by_cases hQ : Q a b
  · have hsupp : ∀ z ∉ (univ : Finset (Fin α)).image Sum.inl, w z = 0 := fun z hz ↦ by
      cases z with
      | inl i => exact absurd (Finset.mem_image_of_mem Sum.inl (mem_univ i)) hz
      | inr p => simp [w, hQ]
    have hsum : ∑ z ∈ (univ : Finset (Fin α)).image Sum.inl, w z = 1 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      simp only [w]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ C.mul_nonneg a b i), C.sum_eq_one a b hQ,
        ENNReal.ofReal_one]
    exact hsum ▸ hasSum_sum_of_ne_finset_zero hsupp
  · have hweq : w = fun z ↦ if z = Sum.inr (a, b) then (1 : ENNReal) else 0 := by
      funext z
      cases z with
      | inl i => simp [w, C.mul_eq_zero_of_not hQ i]
      | inr p => simp [w, hQ]
    rw [hweq]
    exact hasSum_ite_eq (Sum.inr (a, b)) (1 : ENNReal)

/-- Pointwise factorization of `coverChannel` into Alice and Bob factors. -/
private theorem coverChannel_apply_eq_mul {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) (a : A) (b : B) (z : Fin α ⊕ (A × B)) :
    coverChannel C a b z =
      ENNReal.ofReal (coverAliceWeight C a z) * ENNReal.ofReal (coverBobWeight C b z) := by
  classical
  cases z with
  | inl i =>
    change ENNReal.ofReal (C.f a i * C.g b i) =
      ENNReal.ofReal (C.f a i) * ENNReal.ofReal (C.g b i)
    exact ENNReal.ofReal_mul (C.f_nonneg a i)
  | inr p =>
    rcases p with ⟨a₀, b₀⟩
    change (if ¬ Q a b ∧ (a₀, b₀) = (a, b) then (1 : ENNReal) else 0) =
      ENNReal.ofReal (if ¬ Q a₀ b₀ ∧ a = a₀ then 1 else 0) *
        ENNReal.ofReal (if b = b₀ then 1 else 0)
    by_cases h1 : a = a₀
    · subst h1
      by_cases h2 : b = b₀
      · subst h2
        by_cases hQ : Q a b <;> simp [hQ]
      · have hne : (a, b₀) ≠ (a, b) := fun h ↦ h2 (congrArg Prod.snd h).symm
        simp [h2, hne]
    · have hne : (a₀, b₀) ≠ (a, b) := fun h ↦ h1 (congrArg Prod.fst h).symm
      simp [h1, hne]

/-- **Lemma 8.4**: given an exact fractional product cover `C` of size `α` for `Q : A → B → Prop`,
`coverChannel C` is a conditional distribution over `Fin α ⊕ (A × B)` such that:
1. for every product distribution `pA ⊗ pB`, `A ↔ Z ↔ B` holds;
2. on the support of `coverChannel C a b`, `Q a b ↔ z.isLeft`. -/
theorem lemma_8_4 {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) :
    (∀ (pA : PMF A) (pB : PMF B),
      IsMarkovChain (pA.bind fun a ↦ pB.bind fun b ↦ (coverChannel C a b).map fun z ↦ (a, z, b))) ∧
    (∀ a b z, z ∈ (coverChannel C a b).support → (Q a b ↔ z.isLeft = true)) := by
  constructor
  · intro pA pB
    refine lemma_8_3 pA pB (coverChannel C) (coverAliceWeight C) (coverBobWeight C)
      (coverAliceWeight_nonneg C) fun a b z ↦ ?_
    rw [coverChannel_apply_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (coverAliceWeight_nonneg C a z),
      ENNReal.toReal_ofReal (coverBobWeight_nonneg C b z)]
  · intro a b z hz
    rw [PMF.mem_support_iff, coverChannel_apply_eq_mul] at hz
    cases z with
    | inl i =>
      simp only [Sum.isLeft_inl, iff_true]
      by_contra hnot
      apply hz
      simp only [coverAliceWeight, coverBobWeight, ← ENNReal.ofReal_mul (C.f_nonneg a i),
        C.mul_eq_zero_of_not hnot i, ENNReal.ofReal_zero]
    | inr p =>
      rcases p with ⟨a₀, b₀⟩
      simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false]
      intro hQ
      apply hz
      classical
      by_cases h1 : a = a₀
      · subst h1
        by_cases h2 : b = b₀
        · subst h2; simp [coverAliceWeight, coverBobWeight, hQ]
        · simp [coverAliceWeight, coverBobWeight, h2]
      · simp [coverAliceWeight, coverBobWeight, h1]

/-- **Claim 8.5**: for independent `P₀` on `X₀ × Y₀` and `P₁` on `X₁ × Y₁`, arbitrary
`f : X₀ × X₁ → A`, `g : Y₀ × Y₁ → B`, and any channel `K : A → B → PMF Z` preserving
`A ↔ Z ↔ B` on all product distributions `P_A P_B`, we have
`(X₀, X₁) ↔ (X₀, Z, Y₁) ↔ (Y₀, Y₁)`. -/
theorem claim_8_5 {X₀ Y₀ X₁ Y₁ A B Z : Type*} [Finite A] [Finite B]
    (P₀ : PMF (X₀ × Y₀)) (P₁ : PMF (X₁ × Y₁))
    (f : X₀ × X₁ → A) (g : Y₀ × Y₁ → B) (K : A → B → PMF Z)
    (hM : ∀ (pA : PMF A) (pB : PMF B),
      IsMarkovChain (pA.bind fun a ↦ pB.bind fun b ↦ (K a b).map fun z ↦ (a, z, b))) :
    IsMarkovChain (P₀.bind fun p₀ ↦ P₁.bind fun p₁ ↦
      (K (f (p₀.1, p₁.1)) (g (p₀.2, p₁.2))).map fun z ↦
        ((p₀.1, p₁.1), (p₀.1, z, p₁.2), (p₀.2, p₁.2))) := by
  classical
  obtain ⟨u, v, hu, hv, huv⟩ := lemma_10_1 K hM
  let fA : X₀ × Z × Y₁ → X₀ × X₁ → ENNReal := fun (x₀, z, y₁) (x₀', x₁) ↦
    if x₀' = x₀ then P₁ (x₁, y₁) * ENNReal.ofReal (u (f (x₀, x₁)) z) else 0
  let gB : X₀ × Z × Y₁ → Y₀ × Y₁ → ENNReal := fun (x₀, z, y₁) (y₀, y₁') ↦
    if y₁' = y₁ then P₀ (x₀, y₀) * ENNReal.ofReal (v (g (y₀, y₁)) z) else 0
  refine isMarkovChain_of_apply_eq_mul _ fA gB fun ⟨x₀', x₁⟩ ⟨x₀, z, y₁⟩ ⟨y₀, y₁'⟩ ↦ ?_
  rw [PMF.bind_apply, tsum_eq_single (x₀', y₀)]
  · rw [PMF.bind_apply, tsum_eq_single (x₁, y₁')]
    · rw [PMF.map_apply, tsum_eq_single z]
      · dsimp only [fA, gB]
        by_cases hx : x₀' = x₀
        · subst hx
          by_cases hy : y₁' = y₁
          · subst hy
            have hK : K (f (x₀', x₁)) (g (y₀, y₁')) z =
                ENNReal.ofReal (u (f (x₀', x₁)) z) * ENNReal.ofReal (v (g (y₀, y₁')) z) := by
              rw [← ENNReal.ofReal_mul (hu _ _).1, ← huv,
                ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
            simp only [↓reduceIte, hK]
            ring
          · rw [ite_eq_right, mul_zero, mul_zero, ite_eq_right hy, mul_zero]
            intro heq; exact hy (congrArg (·.2.1.2.2) heq).symm
        · rw [ite_eq_right, mul_zero, mul_zero, ite_eq_right hx, zero_mul]
          intro heq; exact hx (congrArg (·.2.1.1) heq).symm
      · intro z' hz'
        rw [ite_eq_right]; intro heq; exact hz' (congrArg (·.2.1.2.1) heq).symm
    · intro p₁ hp₁
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro z'
      rw [ite_eq_right]; intro heq
      exact hp₁ (Prod.ext (congrArg (·.1.2) heq).symm (congrArg (·.2.2.2) heq).symm)
  · intro p₀ hp₀
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro p₁
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro z'
    rw [ite_eq_right]; intro heq
    exact hp₀ (Prod.ext (congrArg (·.1.1) heq).symm (congrArg (·.2.2.1) heq).symm)

/-! ### Section 8: Recursion for `α = 1` and No-Signaling (Lemma 8.6) -/

/-- Induction helper for Lemma 8.6 with base-2 logarithms and arbitrary ratio `b ≥ v`. -/
private theorem le_pow_of_step_logb_zero {v c b : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hb : 0 < b) (hvb : v ≤ b) (hc : 0 ≤ c) (hp0 : p 0 = 1)
    (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + Real.sqrt (c / (n - m)) * Real.sqrt (Real.logb 2 (1 / p m))))
    {M : ℕ} (hMn : M ≤ n)
    (hcond : ∀ m : ℕ, 0 < m → m < M → b ^ (m + 1) ≤ p m →
      c * ((m + 1) * Real.logb 2 (1 / b)) ≤ (b - v) ^ 2 * (n - m)) :
    p M ≤ b ^ M := by
  induction M with
  | zero => simp [hp0]
  | succ m ih =>
    have hmn : m < n := by omega
    have IH := ih (by omega) fun k hk hkm ↦ hcond k hk (by omega)
    by_cases hsmall : p m < b ^ (m + 1)
    · exact (hmono m).trans hsmall.le
    push Not at hsmall
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hp1 : p 1 ≤ v := by simpa [hp0, Real.logb_one] using hstep 0 (by omega)
      simpa using hp1.trans hvb
    have hnm : (0 : ℝ) < n - m := sub_pos.2 (Nat.cast_lt.2 hmn)
    have hlog : Real.logb 2 (1 / p m) ≤ (m + 1) * Real.logb 2 (1 / b) := by
      have h1 : Real.logb 2 (b ^ (m + 1)) ≤ Real.logb 2 (p m) :=
        Real.logb_le_logb_of_le one_lt_two (pow_pos hb _) hsmall
      rw [one_div, one_div, Real.logb_inv, Real.logb_inv, Real.logb_pow] at *
      push_cast at h1 ⊢
      linarith
    have herr : Real.sqrt (c / (n - m)) * Real.sqrt (Real.logb 2 (1 / p m)) ≤ b - v := by
      calc Real.sqrt (c / (n - m)) * Real.sqrt (Real.logb 2 (1 / p m))
          ≤ Real.sqrt (c / (n - m)) * Real.sqrt ((m + 1) * Real.logb 2 (1 / b)) := by gcongr
        _ = Real.sqrt (c / (n - m) * ((m + 1) * Real.logb 2 (1 / b))) :=
            (Real.sqrt_mul (div_nonneg hc hnm.le) _).symm
        _ ≤ Real.sqrt ((b - v) ^ 2) := by
            gcongr
            rw [div_mul_eq_mul_div, div_le_iff₀ hnm]
            exact hcond m hm (by omega) hsmall
        _ = b - v := Real.sqrt_sq (sub_nonneg.2 hvb)
    calc p (m + 1)
        ≤ p m * (v + Real.sqrt (c / (n - m)) * Real.sqrt (Real.logb 2 (1 / p m))) := hstep m hmn
      _ ≤ p m * b := mul_le_mul_of_nonneg_left (by linarith only [herr]) (hnn m)
      _ ≤ b ^ m * b := mul_le_mul_of_nonneg_right IH hb.le
      _ = b ^ (m + 1) := (pow_succ _ _).symm

/-- **Lemma 8.6**: fix `v < 1`, `c > 5`, and let `p₀, …, p_n` be a non-increasing sequence of
nonnegative reals with `p₀ = 1` and
`p_{m+1} ≤ p_m (v + √(c / (n - m)) √(log₂ (1 / p_m)))` for all `m < n`.
Then `p_n ≤ (1 - (1 - v)² / (10 c))^n`. -/
theorem lemma_8_6 {v c : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hv1 : v < 1) (hc : 5 < c)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + Real.sqrt (c / (n - m)) * Real.sqrt (Real.logb 2 (1 / p m)))) :
    p n ≤ (1 - (1 - v) ^ 2 / (10 * c)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp0]
  have hanti : Antitone p := antitone_nat_of_succ_le hmono
  have hp1 : p 1 ≤ v := by simpa [hp0, Real.logb_one] using hstep 0 hn
  have hv0 : 0 ≤ v := (hnn 1).trans hp1
  set u := 1 - v with hu
  have hu0 : 0 < u := sub_pos.2 hv1
  have hu1 : u ≤ 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hr0 : 0 < 1 - u ^ 2 / (10 * c) := by
    have h1 : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have h2 : u ^ 2 / (10 * c) ≤ 1 / (10 * 5) := by gcongr
    linarith
  rcases le_or_gt (u * n) (10 * c) with hA | hB
  · -- Few steps: `p_n ≤ p_1 ≤ 1 - u` already lies below `(1 - u² / (10 c))^n`.
    calc p n ≤ p 1 := hanti hn
      _ ≤ 1 - u := by linarith only [hp1, hu]
      _ ≤ (1 - u ^ 2 / (10 * c)) ^ n := by
        have hbern := one_add_mul_le_pow (a := -(u ^ 2 / (10 * c))) (by linarith only [hr0]) n
        rw [← sub_eq_add_neg] at hbern
        have hdiv : u * n / (10 * c) ≤ 1 := (div_le_one (by positivity)).2 hA
        have : (n : ℝ) * (u ^ 2 / (10 * c)) ≤ u := by
          calc (n : ℝ) * (u ^ 2 / (10 * c)) = u * (u * n / (10 * c)) := by ring
            _ ≤ u * 1 := mul_le_mul_of_nonneg_left hdiv hu0.le
            _ = u := mul_one u
        linarith only [hbern, this]
  -- Many steps: run the induction with ratio `b = 1 - u / 4` and `M = ⌊u n / (2 c)⌋₊`.
  set b := 1 - u / 4 with hb
  have hb0 : 0 < b := by linarith only [hb, hu1]
  have hb1 : b < 1 := by linarith only [hb, hu0]
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogb : Real.logb 2 (1 / b) ≤ 2 / 3 * u := by
    have h1b : 1 / b - 1 ≤ u / 3 := by
      have hb34 : 3 / 4 ≤ b := by linarith only [hb, hu1]
      rw [sub_le_iff_le_add, div_le_iff₀ hb0]
      nlinarith only [hb, hb34, hu0]
    have hln : Real.log (1 / b) ≤ u / 3 :=
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr hb0)).trans h1b
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith only [hln, hln2, hu0]
  set M := ⌊u * n / (2 * c)⌋₊
  have hMle : (M : ℝ) ≤ u * n / (2 * c) := Nat.floor_le (by positivity)
  have hMgt : u * n / (2 * c) < M + 1 := Nat.lt_floor_add_one _
  have hMc : 2 * c * (M : ℝ) ≤ u * n := by
    have := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * c)).1 hMle
    linarith only [this]
  have hMn : M ≤ n := Nat.cast_le (α := ℝ).1 <| by
    have h1 : (M : ℝ) ≤ n / 10 := by
      have : u * n / (2 * c) ≤ 1 * n / (2 * 5) := by gcongr
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpM := le_pow_of_step_logb_zero hb0 (by linarith only [hu, hb, hu0]) hc0.le hp0 hnn hmono
    hstep hMn fun m _ hmM _ ↦ by
      have hm1 : ((m : ℝ) + 1) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hmM
      have hcm : c * ((m : ℝ) + 1) ≤ u * n / 2 := by
        have h1 : 2 * c * ((m : ℝ) + 1) ≤ 2 * c * M := by gcongr
        linarith only [h1, hMc]
      have hm_le : (m : ℝ) ≤ n / 10 := by
        have h1 : (m : ℝ) ≤ M := by exact_mod_cast hmM.le
        have h2 : u * n / (2 * c) ≤ 1 * n / (2 * 5) := by gcongr
        linarith only [h1, hMle, h2]
      have hbv : (b - v) ^ 2 * (n - m) = 9 / 16 * (u ^ 2 * (n - m)) := by
        simp only [b, u]; ring
      calc c * ((m + 1) * Real.logb 2 (1 / b))
          = (c * (m + 1)) * Real.logb 2 (1 / b) := by ring
        _ ≤ (u * n / 2) * (2 / 3 * u) := by
            refine mul_le_mul hcm hlogb ?_ (by positivity)
            exact Real.logb_nonneg one_lt_two ((one_le_div hb0).mpr hb1.le)
        _ = 1 / 3 * (u ^ 2 * n) := by ring
        _ ≤ 9 / 16 * (u ^ 2 * (n - m)) := by
            have hnm' : 9 / 10 * (n : ℝ) ≤ n - m := by linarith only [hm_le]
            have hnn_u2 : 0 ≤ u ^ 2 := sq_nonneg u
            nlinarith only [hnm', hnn_u2, Nat.cast_nonneg (α := ℝ) n]
        _ = (b - v) ^ 2 * (n - m) := hbv.symm
  -- Since `u n > 10 c`, `M ≥ (2 / 5) (u n / c)`.
  have hMx : 2 * u / (5 * c) * n ≤ M := by
    have hgt1 : 1 < u * n / (10 * c) := (one_lt_div (by positivity)).2 hB
    have hdiff : u * n / (2 * c) - u * n / (10 * c) = 2 * u / (5 * c) * n := by
      field_simp [hc0.ne']; ring
    linarith only [hMgt, hgt1, hdiff]
  have hexp0 : 0 ≤ 2 * u / (5 * c) := by positivity
  have hexp1 : 2 * u / (5 * c) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [hu1, hc]
  have hbern : b ^ (2 * u / (5 * c)) ≤ 1 - u ^ 2 / (10 * c) := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(u / 4)) (by linarith only [hu1])
      hexp0 hexp1
    rw [← sub_eq_add_neg, ← hb] at h
    exact h.trans_eq (by ring)
  calc p n ≤ p M := hanti hMn
    _ ≤ b ^ M := hpM
    _ = b ^ (M : ℝ) := (Real.rpow_natCast b M).symm
    _ ≤ b ^ (2 * u / (5 * c) * n) := Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hMx
    _ = (b ^ (2 * u / (5 * c))) ^ (n : ℝ) := Real.rpow_mul hb0.le _ _
    _ = (b ^ (2 * u / (5 * c))) ^ n := Real.rpow_natCast _ n
    _ ≤ (1 - u ^ 2 / (10 * c)) ^ n :=
        pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) hbern n

/-! ### Section 8: Rate-Improved Embedding and Theorem 8.2 -/

section FractionalCoverEmbedding

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  (G : Game X Y A B) {α n : ℕ}
  (cover : ∀ x y, ExactFractionalProductCover (G.accepts x y) α)
  (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B)
  (C : Finset (Fin n))

/-- Shared information for the fractional-cover embedding at free coordinate `j ∉ C`:
replaces raw answers `(A_i, B_i)` on `C` by the channel outputs `Z_i ∈ Fin α ⊕ (A × B)`. -/
private structure CoverShared (j : {i // i ∉ C}) where
  questions : C → X × Y
  halves : {i : {i // i ∉ C} // i ≠ j} → X ⊕ Y
  z : C → Fin α ⊕ (A × B)
  deriving Fintype

private def CoverShared.ofRevealed (j : {i // i ∉ C}) (t : Revealed X Y C)
    (v : C → Fin α ⊕ (A × B)) : CoverShared (X := X) (Y := Y) (A := A) (B := B) (α := α) C j :=
  ⟨t.questions, fun i ↦ t.halves i, v⟩

/-- Product of the per-coordinate cover channels on `C`. -/
private noncomputable def coverChanPi (q : Fin n → X × Y) : PMF (C → Fin α ⊕ (A × B)) :=
  pi fun i : C ↦ coverChannel (cover (q i).1 (q i).2) (ha (Prod.fst ∘ q) i) (hb (Prod.snd ∘ q) i)

/-- Augmented sample space `Sample X Y C × (C → Fin α ⊕ (A × B))`. -/
private noncomputable def coverSampleLaw : PMF (Sample X Y C × (C → Fin α ⊕ (A × B))) :=
  (sampleLaw G C).bind fun ω ↦ (coverChanPi G cover ha hb C ω.2).map (ω, ·)

private def coverWins : Set (Sample X Y C × (C → Fin α ⊕ (A × B))) :=
  Prod.fst ⁻¹' winsOnSample G C ha hb

private theorem exists_mem_coverWins_support
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∃ ξ ∈ coverWins G ha hb C, ξ ∈ (coverSampleLaw G cover ha hb C).support := by
  obtain ⟨ω, hω, hsupp⟩ := exists_mem_winsOnSample_support hC
  obtain ⟨v, hv⟩ := (coverChanPi G cover ha hb C ω.2).support_nonempty
  refine ⟨(ω, v), hω, ?_⟩
  rw [PMF.mem_support_iff, coverSampleLaw, Cslib.Probability.PMF.bind_map_prodMk_apply]
  exact mul_ne_zero ((PMF.mem_support_iff _ _).mp hsupp) ((PMF.mem_support_iff _ _).mp hv)

/-- Conditioned augmented sample law `P_{Ω, Z_C | W_C}`. -/
private noncomputable def coverCondLaw
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    PMF (Sample X Y C × (C → Fin α ⊕ (A × B))) :=
  (coverSampleLaw G cover ha hb C).filter (coverWins G ha hb C)
    (exists_mem_coverWins_support G cover ha hb C hC)

private theorem coverCondLaw_eq_bind
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    coverCondLaw G cover ha hb C hC =
      (condLaw G C ha hb hC).bind fun ω ↦ (coverChanPi G cover ha hb C ω.2).map (ω, ·) :=
  Cslib.Probability.PMF.filter_bind_pair (sampleLaw G C)
    (fun ω ↦ coverChanPi G cover ha hb C ω.2) (winsOnSample G C ha hb)
    (exists_mem_coverWins_support G cover ha hb C hC) (exists_mem_winsOnSample_support hC)

private theorem map_fst_coverCondLaw
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    (coverCondLaw G cover ha hb C hC).map Prod.fst = condLaw G C ha hb hC := by
  rw [coverCondLaw_eq_bind, Cslib.Probability.PMF.map_fst_bind_pair]

private theorem toOuterMeasure_coverSampleLaw_coverWins :
    ((coverSampleLaw G cover ha hb C).toOuterMeasure (coverWins G ha hb C)).toReal =
      G.winProbOn ha hb C := by
  rw [coverWins, ← PMF.toOuterMeasure_map_apply, coverSampleLaw,
    Cslib.Probability.PMF.map_fst_bind_pair, toOuterMeasure_sampleLaw_winsOnSample]

private theorem map_filter_coverCondLaw_bit
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (j : {i // i ∉ C}) (b : Bool) {W : Type*}
    (F : Sample X Y C × (C → Fin α ⊕ (A × B)) → W)
    (hF : ∀ d c q v, F ((Function.update d j c, q), v) = F ((d, q), v))
    (h : ∃ ξ ∈ {ξ : Sample X Y C × (C → Fin α ⊕ (A × B)) | ξ.1.1 j = b},
      ξ ∈ (coverCondLaw G cover ha hb C hC).support) :
    ((coverCondLaw G cover ha hb C hC).filter {ξ | ξ.1.1 j = b} h).map F =
      (coverCondLaw G cover ha hb C hC).map F := by
  have hbit : ∃ ω ∈ {ω : Sample X Y C | ω.1 j = b}, ω ∈ (condLaw G C ha hb hC).support := by
    obtain ⟨ξ, hξ, hsupp⟩ := h
    rw [← map_fst_coverCondLaw G cover ha hb C hC]
    exact ⟨ξ.1, hξ, (PMF.mem_support_map_iff _ _ _).mpr ⟨ξ, hsupp, rfl⟩⟩
  have hfil : (coverCondLaw G cover ha hb C hC).filter {ξ | ξ.1.1 j = b} h =
      ((condLaw G C ha hb hC).filter {ω | ω.1 j = b} hbit).bind fun ω ↦
        (coverChanPi G cover ha hb C ω.2).map (ω, ·) := by
    have h' : ∃ ξ ∈ Prod.fst ⁻¹' {ω : Sample X Y C | ω.1 j = b},
        ξ ∈ ((condLaw G C ha hb hC).bind fun ω ↦
          (coverChanPi G cover ha hb C ω.2).map (ω, ·)).support := by
      rwa [← coverCondLaw_eq_bind]
    have hf := Cslib.Probability.PMF.filter_bind_pair (condLaw G C ha hb hC)
      (fun ω ↦ coverChanPi G cover ha hb C ω.2) {ω | ω.1 j = b} h' hbit
    have hset : Prod.fst ⁻¹' {ω : Sample X Y C | ω.1 j = b} =
        {ξ : Sample X Y C × (C → Fin α ⊕ (A × B)) | ξ.1.1 j = b} := rfl
    simpa only [← coverCondLaw_eq_bind, hset] using hf
  rw [hfil, coverCondLaw_eq_bind, PMF.map_bind, PMF.map_bind]
  -- Both sides are `bind` over a function of `ω` that ignores `ω.1 j`; apply
  -- `map_filter_condLaw_bit`.
  let Gf : Sample X Y C → PMF W := fun ω ↦ (coverChanPi G cover ha hb C ω.2).map fun v ↦ F (ω, v)
  have hGf : ∀ d c q, Gf (Function.update d j c, q) = Gf (d, q) := fun d c q ↦ by
    dsimp only [Gf]
    congr 1; funext v; exact hF d c q v
  have hstep := map_filter_condLaw_bit hC j b Gf hGf hbit
  have hbind : ∀ p : PMF (Sample X Y C),
      (p.bind fun ω ↦ ((coverChanPi G cover ha hb C ω.2).map (ω, ·)).map F) =
      (p.map Gf).bind id := fun p ↦ by
    rw [PMF.bind_map]
    congr 1; funext ω; rw [PMF.map_comp]; rfl
  rw [hbind, hbind, hstep]

private def coverShared (j : {i // i ∉ C})
    (ξ : Sample X Y C × (C → Fin α ⊕ (A × B))) :
    CoverShared (X := X) (Y := Y) (A := A) (B := B) (α := α) C j :=
  CoverShared.ofRevealed C j (revealed C ξ.1) ξ.2

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem coverShared_update (j : {i // i ∉ C})
    (d : {i // i ∉ C} → Bool) (c : Bool) (q : Fin n → X × Y) (v : C → Fin α ⊕ (A × B)) :
    coverShared C j ((Function.update d j c, q), v) = coverShared C j ((d, q), v) := by
  simp only [coverShared, CoverShared.ofRevealed, revealed, CoverShared.mk.injEq, true_and,
    and_true]
  funext i
  rw [Function.update_of_ne i.2]

/-- Equation (8.11): Corollary 4.3 with support `V* = {v | ∀ i, (v i).isLeft}` (`#V* = α ^ #C`). -/
private theorem sum_dist_coverCondLaw_le
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∑ j : {i // i ∉ C}, dist
        ((coverCondLaw G cover ha hb C hC).map fun ξ ↦ ((revealed C ξ.1, ξ.2), ξ.1.2 j))
        (((coverCondLaw G cover ha hb C hC).map fun ξ ↦ (revealed C ξ.1, ξ.2)).bind
          fun s ↦ (pairGiven G (s.1.halves j)).map (s, ·)) ≤
      Real.sqrt (#Cᶜ * (#C * Real.log α + Real.log (1 / G.winProbOn ha hb C)) / 2) := by
  classical
  set μ := (sampleLaw G C).map (revealed C)
  let J : Revealed X Y C → PMF (({i // i ∉ C} → X × Y) × (C → Fin α ⊕ (A × B))) := fun t ↦
    (pi fun i ↦ pairGiven G (t.halves i)).bind fun u ↦
      (coverChanPi G cover ha hb C (t.combine u)).map (u, ·)
  have hJ : ∀ t, (J t).map Prod.fst = pi fun i ↦ pairGiven G (t.halves i) := fun t ↦
    Cslib.Probability.PMF.map_fst_bind_pair _ _
  let F : Sample X Y C × (C → Fin α ⊕ (A × B)) →
      (Revealed X Y C × (C → Fin α ⊕ (A × B))) × ({i // i ∉ C} → X × Y) :=
    fun ξ ↦ ((revealed C ξ.1, ξ.2), fun i : {i // i ∉ C} ↦ ξ.1.2 i)
  let W : Set ((Revealed X Y C × (C → Fin α ⊕ (A × B))) × ({i // i ∉ C} → X × Y)) :=
    (fun z ↦ z.1.1.combine z.2) ⁻¹' winsOnPairs G C ha hb
  have hFW : F ⁻¹' W = coverWins G ha hb C := by
    ext ξ; simp only [F, W, coverWins, winsOnSample, Set.mem_preimage, combine_revealed]
  have hside : (coverSampleLaw G cover ha hb C).map F = sideJoint μ J := by
    have h1 : (coverSampleLaw G cover ha hb C).map F =
        ((sampleLaw G C).map fun ω ↦ (revealed C ω, fun i : {i // i ∉ C} ↦ ω.2 i)).bind
          fun (t, u) ↦ (coverChanPi G cover ha hb C (t.combine u)).map fun v ↦ ((t, v), u) := by
      rw [coverSampleLaw, PMF.map_bind, PMF.bind_map]
      congr 1; funext ω
      simp only [PMF.map_comp, Function.comp_def, F, combine_revealed]
    rw [h1, map_sampleLaw_revealed_pairs, PMF.bind_bind, sideJoint]
    congr 1; funext t
    simp only [J, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hξ := exists_mem_coverWins_support G cover ha hb C hC
  have hW : ∃ x ∈ W, x ∈ (sideJoint μ J).support := by
    obtain ⟨ξ, hξW, hsupp⟩ := hξ
    exact ⟨F ξ, show ξ ∈ F ⁻¹' W from hFW ▸ hξW,
      hside ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨ξ, hsupp, rfl⟩⟩
  have hfil : (sideJoint μ J).filter W hW = (coverCondLaw G cover ha hb C hC).map F := by
    simp only [← hside]
    rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hFW ▸ hξ)]
    simp only [coverCondLaw, hFW]
  have hprob : ((sideJoint μ J).toOuterMeasure W).toReal = G.winProbOn ha hb C := by
    rw [← hside, PMF.toOuterMeasure_map_apply, hFW, toOuterMeasure_coverSampleLaw_coverWins]
  -- Support `Vstar` consists of tuples `v : C → Fin α ⊕ (A × B)` with all entries `.inl`.
  set Vstar : Finset (C → Fin α ⊕ (A × B)) := univ.filter fun v ↦ ∀ i : C, (v i).isLeft = true
  have hVstar : ∀ v, v ∈ (((sideJoint μ J).filter W hW).map fun z ↦ z.1.2).support →
      v ∈ Vstar := by
    intro v hv
    rw [hfil, PMF.map_comp, PMF.mem_support_map_iff] at hv
    obtain ⟨⟨ω, v'⟩, hsupp, hveq⟩ := hv
    dsimp only [Function.comp_apply, F] at hveq
    subst hveq
    rw [coverCondLaw, PMF.support_filter] at hsupp
    obtain ⟨hwin, hcsupp⟩ := hsupp
    rw [PMF.mem_support_iff, coverSampleLaw, Cslib.Probability.PMF.bind_map_prodMk_apply] at hcsupp
    have hvsupp : v' ∈ (coverChanPi G cover ha hb C ω.2).support :=
      (PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul hcsupp)
    rw [coverChanPi, Cslib.Probability.PMF.mem_support_pi_iff] at hvsupp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    exact ((lemma_8_4 (cover (ω.2 i).1 (ω.2 i).2)).2 _ _ _ (hvsupp i)).mp (hwin i i.2)
  have hcard_Vstar : #Vstar = α ^ #C := by
    have hbij : #Vstar = #(univ : Finset (C → Fin α)) := by
      refine Finset.card_bij
        (fun v hv i ↦ match hvi : v i with
          | .inl r => r
          | .inr _ => absurd (hvi ▸ (Finset.mem_filter.mp hv).2 i) (by simp))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ h ↦ by
          funext i
          have h1 := (Finset.mem_filter.mp hv₁).2 i
          have h2 := (Finset.mem_filter.mp hv₂).2 i
          cases hv1 : v₁ i with
          | inr _ => simp [hv1] at h1
          | inl r₁ =>
            cases hv2 : v₂ i with
            | inr _ => simp [hv2] at h2
            | inl r₂ =>
              have hi := congrFun h i
              split at hi <;> split at hi <;> simp_all)
        (fun f _ ↦ ⟨fun i ↦ .inl (f i),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩, by funext i; rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hcor := sum_dist_filter_sideJoint_support_le μ (fun i t ↦ pairGiven G (t.halves i))
    J hJ W hW Vstar hVstar
  rw [hfil, hprob] at hcor
  simp only [PMF.map_comp, Function.comp_def, F] at hcor
  refine hcor.trans (Real.sqrt_le_sqrt (le_of_eq ?_))
  have hfree : Fintype.card {i // i ∉ C} = #Cᶜ := by
    simp only [← Finset.mem_compl, Fintype.card_coe]
  have hVpos : (0 : ℝ) < #Vstar := by
    have ⟨x, hxW, hxS⟩ := hW
    have hxQ : x ∈ ((sideJoint μ J).filter W hW).support := by
      rw [PMF.support_filter]; exact ⟨hxW, hxS⟩
    have hv : x.1.2 ∈ Vstar := hVstar x.1.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxQ, rfl⟩)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x.1.2, hv⟩)
  have hp : 0 < G.winProbOn ha hb C :=
    hprob ▸ (toOuterMeasure_toReal_pos_iff _ _).mpr hW
  rw [hfree, Real.log_div hVpos.ne' hp.ne', hcard_Vstar, Nat.cast_pow, Real.log_pow,
    one_div, Real.log_inv]
  ring

/-- Stage 1 (Equations (8.14)–(8.15)) for the fractional-cover embedding. -/
private theorem dist_map_coverCondLaw_shared_le
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (j : {i // i ∉ C}) (b : Bool) :
    dist ((coverCondLaw G cover ha hb C hC).map fun ξ ↦ (ξ.1.2 j, coverShared C j ξ))
        (((coverCondLaw G cover ha hb C hC).map fun ξ ↦
          (reveal b (ξ.1.2 j), coverShared C j ξ)).bind fun (r, s) ↦ (pairGiven G r).map (·, s)) ≤
      2 * dist ((coverCondLaw G cover ha hb C hC).map fun ξ ↦ ((revealed C ξ.1, ξ.2), ξ.1.2 j))
        (((coverCondLaw G cover ha hb C hC).map fun ξ ↦ (revealed C ξ.1, ξ.2)).bind
          fun s ↦ (pairGiven G (s.1.halves j)).map (s, ·)) := by
  classical
  set P := coverCondLaw G cover ha hb C hC
  set TV : Sample X Y C × (C → Fin α ⊕ (A × B)) → Revealed X Y C × (C → Fin α ⊕ (A × B)) :=
    fun ξ ↦ (revealed C ξ.1, ξ.2)
  set κ : Revealed X Y C × (C → Fin α ⊕ (A × B)) →
      PMF ((Revealed X Y C × (C → Fin α ⊕ (A × B))) × (X × Y)) :=
    fun s ↦ (pairGiven G (s.1.halves j)).map (s, ·)
  set Eμ : Set (Revealed X Y C × (C → Fin α ⊕ (A × B))) := {s | s.1.bit j = b}
  set ES : Set (Sample X Y C × (C → Fin α ⊕ (A × B))) := {ξ | ξ.1.1 j = b}
  have hTV : TV ⁻¹' Eμ = ES :=
    Set.ext fun _ ↦ by simp only [TV, Eμ, ES, Set.mem_preimage, Set.mem_ofPred_eq, bit_revealed]
  have hhalf : (P.toOuterMeasure ES).toReal = 1 / 2 := by
    have hpre : ES = Prod.fst ⁻¹' {ω : Sample X Y C | ω.1 j = b} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, map_fst_coverCondLaw]
    exact toOuterMeasure_condLaw_bit hC j b
  have hES : ∃ ξ ∈ ES, ξ ∈ P.support :=
    (toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hhalf]; norm_num)
  have hp : ((P.map fun ξ ↦ (TV ξ, ξ.1.2 j)).toOuterMeasure (Prod.fst ⁻¹' Eμ)).toReal = 1 / 2 := by
    rw [PMF.toOuterMeasure_map_apply]; exact hTV.symm ▸ hhalf
  have hq : (((P.map TV).bind κ).toOuterMeasure (Prod.fst ⁻¹' Eμ)).toReal = 1 / 2 := by
    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.map_fst_bind_pair,
      PMF.toOuterMeasure_map_apply, hTV, hhalf]
  have hpE := (toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hp]; norm_num)
  have hqE := (toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hq]; norm_num)
  have hμE : ∃ s ∈ Eμ, s ∈ (P.map TV).support := by
    obtain ⟨ξ, hξ, hsupp⟩ := hES
    exact ⟨TV ξ, (Set.ext_iff.mp hTV ξ).mpr hξ,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ξ, hsupp, rfl⟩⟩
  have h61 := claim_6_1 _ _ _ hp hq hpE hqE
  have hleft : (P.map fun ξ ↦ (TV ξ, ξ.1.2 j)).filter (Prod.fst ⁻¹' Eμ) hpE =
      (P.filter ES hES).map fun ξ ↦ (TV ξ, ξ.1.2 j) := by
    have hpre : (fun ξ ↦ (TV ξ, ξ.1.2 j)) ⁻¹' Prod.fst ⁻¹' Eμ = ES := hTV
    rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hpre ▸ hES)]
    simp only [hpre]
  have hright : ((P.map TV).bind κ).filter (Prod.fst ⁻¹' Eμ) hqE =
      ((P.filter ES hES).map TV).bind κ := by
    rw [Cslib.Probability.PMF.filter_bind_pair _ _ _ _ hμE,
      Cslib.Probability.PMF.filter_map _ _ _ _ (hTV ▸ hES)]
    simp only [hTV]; rfl
  let Φ : (Revealed X Y C × (C → Fin α ⊕ (A × B))) × (X × Y) →
      (X × Y) × CoverShared (X := X) (Y := Y) (A := A) (B := B) (α := α) C j :=
    fun ((t, v), u) ↦ (u, CoverShared.ofRevealed C j t v)
  have h1 := (dist_map_le _ _ Φ).trans h61
  rw [hleft, hright] at h1
  have hL : ((P.filter ES hES).map fun ξ ↦ (TV ξ, ξ.1.2 j)).map Φ =
      P.map fun ξ ↦ (ξ.1.2 j, coverShared C j ξ) := by
    rw [PMF.map_comp]
    exact map_filter_coverCondLaw_bit G cover ha hb C hC j b
      (fun ξ ↦ (ξ.1.2 j, coverShared C j ξ))
      (fun _ _ _ _ ↦ by simp only [coverShared_update]) hES
  have hsupp : (P.filter ES hES).map (fun ξ ↦ ((revealed C ξ.1).halves j, coverShared C j ξ)) =
      (P.filter ES hES).map (fun ξ ↦ (reveal b (ξ.1.2 j), coverShared C j ξ)) := by
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ξ hξ ↦ ?_
    rw [PMF.support_filter] at hξ
    simp only [revealed, show ξ.1.1 j = b from hξ.1]
  have hR : (((P.filter ES hES).map TV).bind κ).map Φ =
      (P.map fun ξ ↦ (reveal b (ξ.1.2 j), coverShared C j ξ)).bind
        fun (r, s) ↦ (pairGiven G r).map (·, s) := by
    calc _ = ((P.filter ES hES).map fun ξ ↦ ((revealed C ξ.1).halves j, coverShared C j ξ)).bind
          fun (r, s) ↦ (pairGiven G r).map (·, s) := by
          simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, κ, TV, Φ]; rfl
      _ = _ := by
          rw [hsupp, map_filter_coverCondLaw_bit G cover ha hb C hC j b _
            (fun _ _ _ _ ↦ by simp only [coverShared_update]) hES]
  rwa [hL, hR] at h1

/-- Stage 2 (Factorization) for the fractional-cover embedding: exact local embedding from
`((x_j, S), (y_j, S))` to `(x^n, y^n)`. -/
private theorem isEmbeddable_filter_questions_of_coverShared
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (j : {i // i ∉ C}) {P₀ : PMF (X × Y)} {ε : ℝ}
    (h : IsEmbeddable P₀
      ((coverCondLaw G cover ha hb C hC).map fun ξ ↦
        (ξ.1.2 j, (coverShared C j ξ, coverShared C j ξ))) ε) :
    IsEmbeddable P₀
      (((G.pow n).questions.filter (G.winsOn ha hb C) hC).map fun (x, y) ↦ ((x j, y j), (x, y)))
      ε := by
  classical
  -- Reuse the same Alice/Bob half-weights as `Factorization.lean`, multiplying by the cover
  -- channel factors on `C`.
  let aliceHalf : X ⊕ Y → X → ENNReal
    | .inl x', x => if x = x' then 1 else 0
    | .inr y', x => G.questions (x, y')
  let bobHalf : X ⊕ Y → Y → ENNReal
    | .inl x', y => G.questions (x', y)
    | .inr y', y => if y = y' then 1 else 0
  let fA : X × CoverShared (X := X) (Y := Y) (A := A) (B := B) (α := α) C j →
      (Fin n → X) → ENNReal := fun (x, s) xs ↦
    if xs j = x ∧ ∀ i : C, (s.questions i).1 = xs i then
      (∏ i : {i : {i // i ∉ C} // i ≠ j}, aliceHalf (s.halves i) (xs i)) *
        ∏ i : C, ENNReal.ofReal
          (coverAliceWeight (cover (s.questions i).1 (s.questions i).2) (ha xs i) (s.z i))
    else 0
  let gB : Y × CoverShared (X := X) (Y := Y) (A := A) (B := B) (α := α) C j →
      (Fin n → Y) → ENNReal := fun (y, t) ys ↦
    if ys j = y ∧ ∀ i : C, (t.questions i).2 = ys i then
      (∏ i : {i : {i // i ∉ C} // i ≠ j}, bobHalf (t.halves i) (ys i)) *
        ∏ i : C, ENNReal.ofReal
          (coverBobWeight (cover (t.questions i).1 (t.questions i).2) (hb ys i) (t.z i))
    else 0
  let cAB : X × CoverShared (X := X) (Y := Y) (A := A) (B := B) (α := α) C j →
      Y × CoverShared (X := X) (Y := Y) (A := A) (B := B) (α := α) C j → ENNReal :=
    fun (x, s) (y, t) ↦
      if s = t ∧ ∀ i : C, (s.z i).isLeft = true then
        2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          G.questions (x, y) * ∏ i : C, G.questions (s.questions i)
      else 0
  have hfA_nt : ∀ a xs, fA a xs ≠ ∞ := fun ⟨x, s⟩ xs ↦ by
    dsimp only [fA]
    split_ifs
    · refine ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ ↦ ?_)
        (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
      cases s.halves i with
      | inl x' => dsimp only [aliceHalf]; split_ifs <;> simp
      | inr y' => exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top
  have hgB_nt : ∀ b ys, gB b ys ≠ ∞ := fun ⟨y, t⟩ ys ↦ by
    dsimp only [gB]
    split_ifs
    · refine ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ ↦ ?_)
        (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
      cases t.halves i with
      | inl x' => exact PMF.apply_ne_top _ _
      | inr y' => dsimp only [bobHalf]; split_ifs <;> simp
    · exact ENNReal.zero_ne_top
  have hmul_rev : ∀ (h : X ⊕ Y) (p : X × Y),
      G.questions p * (∑ b : Bool, if h = reveal b p then (1 : ENNReal) else 0) =
        aliceHalf h p.1 * bobHalf h p.2 := fun h ⟨x, y⟩ ↦ by
    rw [mul_comm, Fintype.sum_bool, reveal_true, reveal_false]
    cases h with
    | inl x' =>
      simp only [aliceHalf, bobHalf, Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
      by_cases hx : x' = x
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    | inr y' =>
      simp only [aliceHalf, bobHalf, Sum.inr.injEq, reduceCtorEq, ite_false, zero_add]
      by_cases hy : y' = y
      · subst hy; simp
      · simp [hy, Ne.symm hy]
  -- Pointwise factorization of the target distribution.
  set Target := (coverCondLaw G cover ha hb C hC).map fun ξ ↦
    ((((ξ.1.2 j).1, coverShared C j ξ), ((ξ.1.2 j).2, coverShared C j ξ)),
      (Prod.fst ∘ ξ.1.2, Prod.snd ∘ ξ.1.2))
  have hTarget_apply : ∀ a b xs ys, Target ((a, b), (xs, ys)) = cAB a b * fA a xs * gB b ys := by
    rintro ⟨x, ⟨sq, sh, sz⟩⟩ ⟨y, t⟩ xs ys
    obtain ⟨q, rfl, rfl⟩ : ∃ q : Fin n → X × Y, Prod.fst ∘ q = xs ∧ Prod.snd ∘ q = ys :=
      ⟨fun i ↦ (xs i, ys i), rfl, rfl⟩
    have hcond_apply : ∀ d v, coverCondLaw G cover ha hb C hC ((d, q), v) =
        (if q ∈ winsOnPairs G C ha hb then (2 ^ #Cᶜ)⁻¹ * ∏ i, G.questions (q i) else 0) *
          (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          coverChanPi G cover ha hb C q v := fun d v ↦ by
      rw [coverCondLaw_eq_bind, Cslib.Probability.PMF.bind_map_prodMk_apply, condLaw,
        PMF.filter_apply, Set.indicator_apply, sampleLaw_apply]
      rfl
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    -- Collapse the sum over `(d, q')` and `v` to `q' = q` and `v = sz`.
    trans ∑ d : {i // i ∉ C} → Bool,
        if (((x, ⟨sq, sh, sz⟩), (y, t)) =
            (((q j).1, coverShared C j ((d, q), sz)), ((q j).2, coverShared C j ((d, q), sz))))
        then coverCondLaw G cover ha hb C hC ((d, q), sz) else 0
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine (Finset.sum_eq_single_of_mem q (mem_univ _) fun q' _ hq' ↦ ?_).trans ?_
      · refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun heq ↦ ?_
        have h1 : Prod.fst ∘ q = Prod.fst ∘ q' := congrArg (·.2.1) heq
        have h2 : Prod.snd ∘ q = Prod.snd ∘ q' := congrArg (·.2.2) heq
        exact hq' (funext fun i ↦ Prod.ext (congrFun h1 i).symm (congrFun h2 i).symm)
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        refine (Finset.sum_eq_single_of_mem sz (mem_univ _) fun v _ hv ↦ ?_).trans ?_
        · refine ite_eq_right fun heq ↦ hv ?_
          have hsh : (⟨sq, sh, sz⟩ : CoverShared C j) = coverShared C j ((d, q), v) :=
            congrArg (·.1.1.2) heq
          exact (congrArg CoverShared.z hsh).symm
        · simp only [Prod.mk.injEq, and_true]
    dsimp only [cAB, fA, gB]
    simp only [Function.comp_apply]
    by_cases hA : (q j).1 = x ∧ ∀ i : C, (sq i).1 = (q i).1
    swap
    · rw [ite_eq_right hA, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun heq ↦ hA ?_
      have hx : x = (q j).1 := congrArg (·.1.1) heq
      have hs : (⟨sq, sh, sz⟩ : CoverShared C j) = coverShared C j ((d, q), sz) :=
        congrArg (·.1.2) heq
      exact ⟨hx.symm, fun i ↦ congrArg (fun u ↦ (u.questions i).1) hs⟩
    by_cases hB : (q j).2 = y ∧ ∀ i : C, (t.questions i).2 = (q i).2
    swap
    · rw [ite_eq_right hB, mul_zero]
      refine Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun heq ↦ hB ?_
      have hy : y = (q j).2 := congrArg (·.2.1) heq
      have ht : t = coverShared C j ((d, q), sz) := congrArg (·.2.2) heq
      exact ⟨hy.symm, fun i ↦ congrArg (fun u ↦ (u.questions i).2) ht⟩
    obtain ⟨rfl, hAC⟩ := hA
    obtain ⟨rfl, hBC⟩ := hB
    by_cases hst : (⟨sq, sh, sz⟩ : CoverShared C j) = t
    swap
    · rw [ite_eq_right (fun h ↦ hst h.1), zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun heq ↦ hst ?_
      exact (congrArg (·.1.2) heq).trans (congrArg (·.2.2) heq).symm
    subst hst
    have hsq : sq = fun i : C ↦ q i := funext fun i ↦ Prod.ext (hAC i) (hBC i)
    subst hsq
    have hW : q ∈ winsOnPairs G C ha hb ↔
        ∀ i : C, G.accepts (q i).1 (q i).2 (ha (Prod.fst ∘ q) i) (hb (Prod.snd ∘ q) i) :=
      ⟨fun h i ↦ h i i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
    by_cases hleft : ∀ i : C, (sz i).isLeft = true
    swap
    · rw [ite_eq_right (fun h ↦ hleft h.2), zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases heq : ((q j).1, (⟨fun i ↦ q i, sh, sz⟩ : CoverShared C j)) =
          ((q j).1, coverShared C j ((d, q), sz)) ∧
          ((q j).2, (⟨fun i ↦ q i, sh, sz⟩ : CoverShared C j)) =
          ((q j).2, coverShared C j ((d, q), sz))
      · rw [ite_eq_left (Prod.ext heq.1 heq.2), hcond_apply]
        by_cases hwin : q ∈ winsOnPairs G C ha hb
        · push Not at hleft
          obtain ⟨i₀, hi₀⟩ := hleft
          have hch0 : coverChannel (cover (q i₀).1 (q i₀).2)
              (ha (Prod.fst ∘ q) i₀) (hb (Prod.snd ∘ q) i₀) (sz i₀) = 0 := by
            by_contra hne
            have hsup : sz i₀ ∈ (coverChannel (cover (q i₀).1 (q i₀).2)
                (ha (Prod.fst ∘ q) i₀) (hb (Prod.snd ∘ q) i₀)).support :=
              (PMF.mem_support_iff _ _).mpr hne
            exact hi₀ (((lemma_8_4 _).2 _ _ _ hsup).mp (hW.mp hwin i₀))
          have hpi0 : coverChanPi G cover ha hb C q sz = 0 := by
            rw [coverChanPi, Cslib.Probability.PMF.pi_apply]
            exact Finset.prod_eq_zero (mem_univ i₀) hch0
          simp [hpi0]
        · simp [hwin]
      · exact ite_eq_right fun h ↦ heq ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    -- Now `∀ i, (sz i).isLeft = true`.
    rw [ite_eq_left ⟨rfl, hleft⟩, ite_eq_left ⟨rfl, fun _ ↦ rfl⟩, ite_eq_left ⟨rfl, fun _ ↦ rfl⟩]
    by_cases hwin : q ∈ winsOnPairs G C ha hb
    · -- Winning case: `coverChanPi q sz` factors via `coverChannel_apply_eq_mul`.
      have hchan : coverChanPi G cover ha hb C q sz =
          (∏ i : C, ENNReal.ofReal
            (coverAliceWeight (cover (q i).1 (q i).2) (ha (Prod.fst ∘ q) i) (sz i))) *
          (∏ i : C, ENNReal.ofReal
            (coverBobWeight (cover (q i).1 (q i).2) (hb (Prod.snd ∘ q) i) (sz i))) := by
        rw [coverChanPi, Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ coverChannel_apply_eq_mul _ _ _ _
      simp only [hcond_apply, hwin, ↓reduceIte, hchan, coverShared, CoverShared.ofRevealed,
        revealed, Prod.mk.injEq, CoverShared.mk.injEq, true_and, and_true, and_self, funext_iff]
      have hbits (φ : {i : {i // i ∉ C} // i ≠ j} → Bool → ENNReal) :
          ∑ d : {i // i ∉ C} → Bool, ∏ i, φ i (d i) = 2 * ∏ i, ∑ b, φ i b := by
        rw [Fintype.sum_equiv (Equiv.piSplitAt j fun _ ↦ Bool) (fun d ↦ ∏ i, φ i (d i))
          (fun e ↦ ∏ i, φ i (e.2 i)) fun _ ↦ rfl, Fintype.sum_prod_type]
        dsimp only
        rw [Fintype.prod_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
          Nat.cast_ofNat]
      have hsum_d (c₀ : ENNReal) : ∑ d : {i // i ∉ C} → Bool,
          (if ∀ i : {i : {i // i ∉ C} // i ≠ j}, sh i = reveal (d i) (q i) then c₀ else 0) =
            2 * (∏ i, ∑ b : Bool, if sh i = reveal b (q i) then 1 else 0) * c₀ := by
        simp only [← boole_mul _ c₀, ← Finset.sum_mul, ← Fintype.prod_boole]
        exact congrArg (· * c₀) (hbits fun i b ↦ if sh i = reveal b (q i) then 1 else 0)
      rw [hsum_d]
      have hprod : (∏ i, G.questions (q i)) *
          ∏ i : {i : {i // i ∉ C} // i ≠ j}, (∑ b : Bool, if sh i = reveal b (q i) then 1 else 0) =
            (∏ i : C, G.questions (q i)) * G.questions (q j) *
              ((∏ i, aliceHalf (sh i) (q i).1) * ∏ i, bobHalf (sh i) (q i).2) := by
        rw [← Finset.prod_mul_prod_compl C, ← Finset.prod_coe_sort C,
          Finset.prod_subtype Cᶜ (fun _ ↦ Finset.mem_compl) fun i ↦ G.questions (q i),
          Fintype.prod_eq_mul_prod_subtype_ne (fun i : {i // i ∉ C} ↦ G.questions (q i)) j,
          ← Finset.prod_mul_distrib, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, mul_assoc]
        simp only [hmul_rev]
      calc 2 * (∏ i, ∑ b : Bool, if sh i = reveal b (q i) then 1 else 0) *
            ((2 ^ #Cᶜ)⁻¹ * (∏ i, G.questions (q i)) *
              (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
              ((∏ i : C, ENNReal.ofReal
                (coverAliceWeight (cover (q i).1 (q i).2) (ha (Prod.fst ∘ q) i) (sz i))) *
               (∏ i : C, ENNReal.ofReal
                (coverBobWeight (cover (q i).1 (q i).2) (hb (Prod.snd ∘ q) i) (sz i)))))
          = 2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
              ((∏ i, G.questions (q i)) *
                ∏ i : {i : {i // i ∉ C} // i ≠ j},
                  ∑ b : Bool, if sh i = reveal b (q i) then 1 else 0) *
              ((∏ i : C, ENNReal.ofReal
                (coverAliceWeight (cover (q i).1 (q i).2) (ha (Prod.fst ∘ q) i) (sz i))) *
               (∏ i : C, ENNReal.ofReal
                (coverBobWeight (cover (q i).1 (q i).2) (hb (Prod.snd ∘ q) i) (sz i)))) := by
            ring
        _ = _ := by rw [hprod]; ring
    · -- Non-winning case: LHS is `0`; on RHS, some `i₀ : C` fails `G.accepts`, so the cover
      -- product vanishes since `(sz i₀).isLeft = true`.
      simp only [hcond_apply, hwin, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero]
      rw [hW] at hwin
      push Not at hwin
      obtain ⟨i₀, hi₀⟩ := hwin
      have hprod0 :
          (∏ i : C, ENNReal.ofReal
            (coverAliceWeight (cover (q i).1 (q i).2) (ha (Prod.fst ∘ q) i) (sz i))) *
          (∏ i : C, ENNReal.ofReal
            (coverBobWeight (cover (q i).1 (q i).2) (hb (Prod.snd ∘ q) i) (sz i))) = 0 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_zero (mem_univ i₀) ?_
        have hl := hleft i₀
        cases hsz : sz i₀ with
        | inr _ => simp [hsz] at hl
        | inl r =>
          simp only [coverAliceWeight, coverBobWeight]
          rw [← ENNReal.ofReal_mul (ExactFractionalProductCover.f_nonneg _ _ _),
            ExactFractionalProductCover.mul_eq_zero_of_not _ hi₀ r, ENNReal.ofReal_zero]
      have hrhs0 : (2 * (2 ^ #Cᶜ)⁻¹ *
            (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
            G.questions (q j) * ∏ i : C, G.questions (q i)) *
          ((∏ i : {i : {i // i ∉ C} // i ≠ j}, aliceHalf (sh i) (q i).1) *
            ∏ i : C, ENNReal.ofReal
              (coverAliceWeight (cover (q i).1 (q i).2) (ha (Prod.fst ∘ q) i) (sz i))) *
          ((∏ i : {i : {i // i ∉ C} // i ≠ j}, bobHalf (sh i) (q i).2) *
            ∏ i : C, ENNReal.ofReal
              (coverBobWeight (cover (q i).1 (q i).2) (hb (Prod.snd ∘ q) i) (sz i))) = 0 := by
        calc _ = (2 * (2 ^ #Cᶜ)⁻¹ *
              (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
              G.questions (q j) * (∏ i : C, G.questions (q i)) *
              (∏ i : {i : {i // i ∉ C} // i ≠ j}, aliceHalf (sh i) (q i).1) *
              (∏ i : {i : {i // i ∉ C} // i ≠ j}, bobHalf (sh i) (q i).2)) *
            ((∏ i : C, ENNReal.ofReal
              (coverAliceWeight (cover (q i).1 (q i).2) (ha (Prod.fst ∘ q) i) (sz i))) *
             (∏ i : C, ENNReal.ofReal
              (coverBobWeight (cover (q i).1 (q i).2) (hb (Prod.snd ∘ q) i) (sz i)))) := by ring
          _ = 0 := by rw [hprod0, mul_zero]
      exact hrhs0.symm
  -- Apply Lemma 5.4 (`isEmbeddable_map_fst_of_apply_eq_mul`) and compose with Stage 1.
  have h₂ : IsEmbeddable (((coverCondLaw G cover ha hb C hC).map fun ξ ↦
      (ξ.1.2 j, (coverShared C j ξ, coverShared C j ξ))).map
        fun ((x, y), (s, t)) ↦ ((x, s), (y, t))) Target 0 := by
    have hemb := isEmbeddable_map_fst_of_apply_eq_mul Target cAB fA gB hfA_nt hgB_nt hTarget_apply
    rw [PMF.map_comp] at hemb
    rw [PMF.map_comp]
    exact hemb
  have h₃ := (h.trans h₂).map
    (fun (_ : X) (su : CoverShared C j × (Fin n → X)) ↦ su.2)
    (fun (_ : Y) (tv : CoverShared C j × (Fin n → Y)) ↦ tv.2)
  rw [add_zero] at h₃
  convert h₃ using 2
  rw [← map_condLaw_questions hC, ← map_fst_coverCondLaw G cover ha hb C hC]
  simp only [Target, PMF.map_comp]
  rfl

end FractionalCoverEmbedding

/-- Equation (8.9): fractional-cover embedding bound with exact constant `15` and `log₂ α`. -/
private theorem exists_isEmbeddable_fractionalCover {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Finite A] [Finite B]
    (G : Game X Y A B) {α n : ℕ}
    (cover : ∀ x y, ExactFractionalProductCover (G.accepts x y) α)
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) (C : Finset (Fin n))
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) (hα : 1 ≤ α) :
    ∃ ε : {i // i ∉ C} → ℝ,
      (∀ j, 0 ≤ ε j) ∧
      (∀ j, IsEmbeddable G.questions
        (((G.pow n).questions.filter (G.winsOn ha hb C) hC).map
          fun (x, y) ↦ ((x j, y j), (x, y)))
        (ε j)) ∧
      ∑ j, ε j ≤ 15 * Real.sqrt (#Cᶜ) *
        Real.sqrt (#C * Real.logb 2 α + Real.logb 2 (1 / G.winProbOn ha hb C)) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  set P := coverCondLaw G cover ha hb C hC
  set J : ∀ j : {i // i ∉ C},
      PMF ((X × Y) × CoverShared (X := X) (Y := Y) (A := A) (B := B) (α := α) C j) :=
    fun j ↦ P.map fun ξ ↦ (ξ.1.2 j, coverShared C j ξ)
  set E := Real.sqrt (#Cᶜ * (#C * Real.log α + Real.log (1 / G.winProbOn ha hb C)) / 2)
  have hpair : ∑ j : {i // i ∉ C}, dist (P.map fun ξ ↦ ξ.1.2 j) G.questions ≤ E := by
    have h1 : ∀ j : {i // i ∉ C}, P.map (fun ξ ↦ ξ.1.2 j) =
        (condLaw G C ha hb hC).map fun ω ↦ ω.2 j := fun j ↦ by
      rw [← map_fst_coverCondLaw G cover ha hb C hC, PMF.map_comp]; rfl
    simp_rw [h1]
    refine (sum_dist_map_condLaw_pair_le hC).trans (Real.sqrt_le_sqrt ?_)
    have hlogα : 0 ≤ Real.log (α : ℝ) := Real.log_natCast_nonneg α
    have : (0 : ℝ) ≤ #Cᶜ * (#C * Real.log α) := by positivity
    linarith
  have hshared : ∀ b : Bool,
      ∑ j : {i // i ∉ C}, dist (J j)
        ((P.map fun ξ ↦ (reveal b (ξ.1.2 j), coverShared C j ξ)).bind
          fun (r, s) ↦ (pairGiven G r).map (·, s)) ≤ 2 * E := fun b ↦ by
    refine (Finset.sum_le_sum fun j _ ↦
      dist_map_coverCondLaw_shared_le G cover ha hb C hC j b).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_dist_coverCondLaw_le G cover ha hb C hC) zero_le_two
  have hY : ∑ j : {i // i ∉ C}, dist (J j) (withKernel G.questions fun xy ↦ condY (J j) xy.2) ≤
      3 * E := by
    have hpt : ∀ j : {i // i ∉ C},
        dist (J j) (withKernel G.questions fun xy ↦ condY (J j) xy.2) ≤
          dist (J j) ((P.map fun ξ ↦ (reveal false (ξ.1.2 j), coverShared C j ξ)).bind
            fun (r, s) ↦ (pairGiven G r).map (·, s)) +
            dist (P.map fun ξ ↦ ξ.1.2 j) G.questions := fun j ↦ by
      have h := dist_withKernel_condY_le (J j) G.questions
        (fun y ↦ conditionalSnd (G.questions.map Prod.swap) y) (bind_pairGiven_inr G)
      have hR : (((J j).map (Prod.map Prod.snd id)).bind fun (y, s) ↦
            (conditionalSnd (G.questions.map Prod.swap) y).map fun x ↦ ((x, y), s)) =
          (P.map fun ξ ↦ (reveal false (ξ.1.2 j), coverShared C j ξ)).bind
            fun (r, s) ↦ (pairGiven G r).map (·, s) := by
        simp only [J, PMF.map_comp, PMF.bind_map, Function.comp_def, reveal_false, pairGiven]; rfl
      have hJfst : (J j).map Prod.fst = P.map fun ξ ↦ ξ.1.2 j := PMF.map_comp _ _ _
      rw [hR, hJfst] at h
      exact h.trans (add_le_add_right (dist_map_le _ _ _) _)
    refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [hshared false, hpair]
  have hX : ∑ j : {i // i ∉ C}, dist (J j) (withKernel G.questions fun xy ↦ condX (J j) xy.1) ≤
      3 * E := by
    have hpt : ∀ j : {i // i ∉ C},
        dist (J j) (withKernel G.questions fun xy ↦ condX (J j) xy.1) ≤
          dist (J j) ((P.map fun ξ ↦ (reveal true (ξ.1.2 j), coverShared C j ξ)).bind
            fun (r, s) ↦ (pairGiven G r).map (·, s)) +
            dist (P.map fun ξ ↦ ξ.1.2 j) G.questions := fun j ↦ by
      have h := dist_withKernel_condX_le (J j) G.questions
        (fun x ↦ conditionalSnd G.questions x) (bind_pairGiven_inl G)
      have hR : (((J j).map (Prod.map Prod.fst id)).bind fun (x, s) ↦
            (conditionalSnd G.questions x).map fun y ↦ ((x, y), s)) =
          (P.map fun ξ ↦ (reveal true (ξ.1.2 j), coverShared C j ξ)).bind
            fun (r, s) ↦ (pairGiven G r).map (·, s) := by
        simp only [J, PMF.map_comp, PMF.bind_map, Function.comp_def, reveal_true, pairGiven]; rfl
      have hJfst : (J j).map Prod.fst = P.map fun ξ ↦ ξ.1.2 j := PMF.map_comp _ _ _
      rw [hR, hJfst] at h
      exact h.trans (add_le_add_right (dist_map_le _ _ _) _)
    refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [hshared true, hpair]
  set ε : {i // i ∉ C} → ℝ := fun j ↦
    3 * dist (J j) (withKernel G.questions fun xy ↦ condX (J j) xy.1) +
      2 * dist (J j) (withKernel G.questions fun xy ↦ condY (J j) xy.2)
  refine ⟨ε, fun j ↦ by positivity, fun j ↦ ?_, ?_⟩
  · have h1 := corollary_5_3 (J j) G.questions le_rfl le_rfl
    rw [PMF.map_comp] at h1
    exact isEmbeddable_filter_questions_of_coverShared G cover ha hb C hC j h1
  · have hsum_E : ∑ j, ε j ≤ 15 * E := by
      simp only [ε, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hp0 : 0 < G.winProbOn ha hb C := (toOuterMeasure_toReal_pos_iff _ _).mpr hC
    have hp1 : G.winProbOn ha hb C ≤ 1 := toOuterMeasure_toReal_le_one _ _
    have hlogp : Real.log (1 / G.winProbOn ha hb C) ≤ Real.logb 2 (1 / G.winProbOn ha hb C) :=
      log_le_logb_two ((one_le_div hp0).mpr hp1)
    have hlogα : Real.log (α : ℝ) ≤ Real.logb 2 (α : ℝ) :=
      log_le_logb_two (by exact_mod_cast hα)
    have hnn : 0 ≤ #C * Real.log (α : ℝ) + Real.log (1 / G.winProbOn ha hb C) := by
      have h1 : 0 ≤ Real.log (α : ℝ) := Real.log_natCast_nonneg α
      have h2 : 0 ≤ Real.log (1 / G.winProbOn ha hb C) :=
        Real.log_nonneg ((one_le_div hp0).mpr hp1)
      positivity
    refine hsum_E.trans ?_
    rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    calc (#Cᶜ : ℝ) * (#C * Real.log α + Real.log (1 / G.winProbOn ha hb C)) / 2
        ≤ (#Cᶜ : ℝ) * (#C * Real.log α + Real.log (1 / G.winProbOn ha hb C)) :=
          half_le_self (mul_nonneg (Nat.cast_nonneg _) hnn)
      _ ≤ (#Cᶜ : ℝ) * (#C * Real.logb 2 α + Real.logb 2 (1 / G.winProbOn ha hb C)) := by
          gcongr

/-- Coordinate-selection step for Theorem 8.2: some free coordinate `j ∉ C` satisfies
`Pr[W_{insert j C}] ≤ Pr[W_C] * (v(G) + 15 √(1 / (n - #C)) √(#C log₂ α + log₂ (1 / Pr[W_C])))`. -/
private theorem exists_winProbOn_insert_le_fractionalCover {X Y A B : Type*}
    [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) {α n : ℕ} (hα : 1 ≤ α)
    (cover : ∀ x y, ExactFractionalProductCover (G.accepts x y) α)
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) {C : Finset (Fin n)}
    (hCu : C ≠ univ) :
    ∃ j ∉ C, G.winProbOn ha hb (insert j C) ≤ G.winProbOn ha hb C *
      (gameValue G + 15 * Real.sqrt (1 / (n - #C)) *
        Real.sqrt (#C * Real.logb 2 α + Real.logb 2 (1 / G.winProbOn ha hb C))) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hne : Cᶜ.Nonempty := (Finset.compl_ne_univ_iff_nonempty Cᶜ).mp (by rwa [compl_compl])
  rcases (G.winProbOn_nonneg ha hb C).eq_or_lt with hp | hp
  · obtain ⟨j, hj⟩ := hne
    refine ⟨j, Finset.mem_compl.mp hj, ?_⟩
    rw [← hp, zero_mul]
    exact hp ▸ G.winProbOn_anti ha hb (Finset.subset_insert j C)
  have hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support :=
    (toOuterMeasure_toReal_pos_iff _ _).mp hp
  obtain ⟨ε, -, hemb, hsum⟩ := exists_isEmbeddable_fractionalCover G cover ha hb C hC hα
  set Z := #C * Real.logb 2 α + Real.logb 2 (1 / G.winProbOn ha hb C)
  have hcompl : (#Cᶜ : ℝ) = n - #C := by
    rw [Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_univ C)]
  have hk : (0 : ℝ) < #Cᶜ := by exact_mod_cast Finset.card_pos.mpr hne
  have hcard : Fintype.card {i // i ∉ C} = #Cᶜ := by
    simp only [← Finset.mem_compl, Fintype.card_coe]
  have hfree : (univ : Finset {i // i ∉ C}).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (hcard ▸ Finset.card_pos.mpr hne))
  have hsqrt : (#Cᶜ : ℝ) * Real.sqrt (1 / #Cᶜ) = Real.sqrt (#Cᶜ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div,
      div_eq_iff (Real.sqrt_pos.mpr hk).ne', Real.mul_self_sqrt hk.le]
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hfree (f := ε)
    (g := fun _ ↦ 15 * Real.sqrt (1 / #Cᶜ) * Real.sqrt Z) (by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      calc ∑ i : {i // i ∉ C}, ε i ≤ 15 * Real.sqrt (#Cᶜ) * Real.sqrt Z := hsum
        _ = #Cᶜ * (15 * Real.sqrt (1 / #Cᶜ) * Real.sqrt Z) := by rw [← hsqrt]; ring)
  refine ⟨j, j.2, ?_⟩
  rw [← hcompl]
  exact G.winProbOn_insert_le ha hb C j hC ((hemb j).mono hj)

/-- Helper: build the greedy coordinate chain `p : ℕ → ℝ` satisfying the cover recursion. -/
private theorem exists_chain_fractionalCover {X Y A B : Type*}
    [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) {α n : ℕ} (hα : 1 ≤ α)
    (cover : ∀ x y, ExactFractionalProductCover (G.accepts x y) α)
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) :
    ∃ p : ℕ → ℝ, p 0 = 1 ∧ p n = (G.pow n).winProb ha hb ∧
      (∀ m, 0 ≤ p m) ∧ (∀ m, p (m + 1) ≤ p m) ∧
      ∀ m < n, p (m + 1) ≤ p m * (gameValue G + Real.sqrt (225 / (n - m)) *
        Real.sqrt (m * Real.logb 2 α + Real.logb 2 (1 / p m))) := by
  classical
  let next : Finset (Fin n) → Finset (Fin n) := fun C ↦
    if hC : C = univ then C
    else insert (exists_winProbOn_insert_le_fractionalCover G hα cover ha hb hC).choose C
  have hnext : ∀ (C : Finset (Fin n)) (hC : C ≠ univ),
      ∃ j ∉ C, next C = insert j C ∧ G.winProbOn ha hb (insert j C) ≤ G.winProbOn ha hb C *
        (gameValue G + 15 * Real.sqrt (1 / (n - #C)) *
          Real.sqrt (#C * Real.logb 2 α + Real.logb 2 (1 / G.winProbOn ha hb C))) := fun C hC ↦ by
    obtain ⟨hj, hle⟩ := (exists_winProbOn_insert_le_fractionalCover G hα cover ha hb hC).choose_spec
    exact ⟨_, hj, dite_eq_right hC, hle⟩
  have hsub : ∀ C, C ⊆ next C := fun C ↦ by
    by_cases hC : C = univ
    · rw [show next C = C from dite_eq_left hC]
    · obtain ⟨j, -, he, -⟩ := hnext C hC
      exact he ▸ Finset.subset_insert j C
  let Cs : ℕ → Finset (Fin n) := fun m ↦ next^[m] ∅
  have hCs : ∀ m, Cs (m + 1) = next (Cs m) := fun m ↦ Function.iterate_succ_apply' next m ∅
  have hcard : ∀ m ≤ n, #(Cs m) = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      obtain ⟨j, hj, he, -⟩ := hnext (Cs m) ((Finset.card_lt_iff_ne_univ _).mp
        (by rw [ih (by omega), Fintype.card_fin]; omega))
      rw [hCs, he, Finset.card_insert_of_notMem hj, ih (by omega)]
  refine ⟨fun m ↦ G.winProbOn ha hb (Cs m), by simp [Cs], ?_,
    fun m ↦ G.winProbOn_nonneg ha hb _,
    fun m ↦ by dsimp only; rw [hCs]; exact G.winProbOn_anti ha hb (hsub (Cs m)), fun m hm ↦ ?_⟩
  · have hn : Cs n = univ := Finset.eq_univ_of_card _ (by rw [hcard n le_rfl, Fintype.card_fin])
    dsimp only
    rw [hn, G.winProbOn_univ]
  · obtain ⟨j, -, he, hle⟩ := hnext (Cs m) ((Finset.card_lt_iff_ne_univ _).mp
      (by rwa [hcard m hm.le, Fintype.card_fin]))
    have hnm : (0 : ℝ) < n - m := sub_pos.2 (Nat.cast_lt.2 hm)
    have h15 : 15 * Real.sqrt (1 / ((n : ℝ) - m)) = Real.sqrt (225 / ((n : ℝ) - m)) := by
      have hs : (15 : ℝ) = Real.sqrt 225 := by
        rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs, ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    dsimp only
    rw [hCs, he]
    simpa only [hcard m hm.le, h15] using hle

/-- **Theorem 8.2, Equation (8.1)** (rate-improved Parallel Repetition Theorem for `α > 1`):
if every acceptance predicate `Q_{x,y}(a, b) = Q(x, y, a, b)` admits an exact fractional product
cover of size `α > 1`, then
`v(G^n) ≤ (1 - (1 - v(G))³ / 6000)^{n / log₂(α)}`. -/
theorem theorem_8_2_gt_one {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) {α : ℕ} (hα : 1 < α)
    (hcov : ∀ x y, Nonempty (ExactFractionalProductCover (G.accepts x y) α)) (n : ℕ) :
    gameValue (parallelRep G n) ≤
      (1 - (1 - gameValue G) ^ 3 / 6000) ^ ((n : ℝ) / Real.logb 2 α) := by
  classical
  have cover : ∀ x y, ExactFractionalProductCover (G.accepts x y) α := fun x y ↦ (hcov x y).some
  have hα2 : (2 : ℝ) ≤ α := by exact_mod_cast hα
  have hℓ : 1 ≤ Real.logb 2 (α : ℝ) := by
    rwa [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
  have hexp0 : 0 ≤ (n : ℝ) / Real.logb 2 (α : ℝ) := div_nonneg (Nat.cast_nonneg n) (by linarith)
  refine ciSup_le fun ha ↦ ciSup_le fun hb ↦ ?_
  obtain ⟨p, hp0, hpn, hnn, hmono, hstep⟩ :=
    exists_chain_fractionalCover G (by omega) cover ha hb
  rw [← hpn]
  have hle1_v : gameValue G ≤ 1 := G.value_le_one
  rcases hle1_v.eq_or_lt with hv1 | hv1
  · rw [hv1]
    have hle1 : p n ≤ 1 := by
      simpa only [hp0] using antitone_nat_of_succ_le hmono (Nat.zero_le n)
    simpa only [sub_self, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero, Real.one_rpow]
      using hle1
  have hnn_v : 0 ≤ gameValue G := G.value_nonneg
  rcases hnn_v.eq_or_lt with hv0 | hv0
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hp0]
    · have hp1 : p 1 ≤ 0 := by simpa [hp0, ← hv0, Real.logb_one] using hstep 0 hn
      have hpn0 : p n ≤ 0 := (antitone_nat_of_succ_le hmono hn).trans hp1
      exact hpn0.trans (Real.rpow_nonneg (by rw [← hv0]; norm_num) _)
  have h71 := lemma_7_1 hv0 hv1 (by norm_num : (12 : ℝ) ≤ 225) hℓ hp0 hnn hmono hstep
  refine h71.trans (Real.rpow_le_rpow ?_ ?_ hexp0)
  · have hu3 : (1 - gameValue G) ^ 3 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.2 hv1.le) (by linarith)
    linarith
  · have hu3 : 0 ≤ (1 - gameValue G) ^ 3 := pow_nonneg (sub_nonneg.2 hv1.le) 3
    have hdiv : (1 - gameValue G) ^ 3 / 6000 ≤ (1 - gameValue G) ^ 3 / (26 * 225) := by
      gcongr; norm_num
    linarith

/-- **Theorem 8.2, Equation (8.2)** (rate-improved Parallel Repetition Theorem for `α = 1`):
if every acceptance predicate `Q_{x,y}(a, b) = Q(x, y, a, b)` admits an exact fractional product
cover of size `1`, then
`v(G^n) ≤ (1 - (1 - v(G))² / 6000)^n`. -/
theorem theorem_8_2_eq_one {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B)
    (hcov : ∀ x y, Nonempty (ExactFractionalProductCover (G.accepts x y) 1)) (n : ℕ) :
    gameValue (parallelRep G n) ≤ (1 - (1 - gameValue G) ^ 2 / 6000) ^ n := by
  classical
  have cover : ∀ x y, ExactFractionalProductCover (G.accepts x y) 1 := fun x y ↦ (hcov x y).some
  refine ciSup_le fun ha ↦ ciSup_le fun hb ↦ ?_
  obtain ⟨p, hp0, hpn, hnn, hmono, hstep⟩ :=
    exists_chain_fractionalCover G le_rfl cover ha hb
  rw [← hpn]
  have hle1_v : gameValue G ≤ 1 := G.value_le_one
  rcases hle1_v.eq_or_lt with hv1 | hv1
  · rw [hv1]
    have hle1 : p n ≤ 1 := by
      simpa only [hp0] using antitone_nat_of_succ_le hmono (Nat.zero_le n)
    simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, one_pow] using hle1
  have hstep' : ∀ m < n, p (m + 1) ≤
      p m * (gameValue G + Real.sqrt (225 / (n - m)) * Real.sqrt (Real.logb 2 (1 / p m))) :=
    fun m hm ↦ by simpa only [Nat.cast_one, Real.logb_one, mul_zero, zero_add] using hstep m hm
  have h86 := lemma_8_6 hv1 (by norm_num : (5 : ℝ) < 225) hp0 hnn hmono hstep'
  refine h86.trans (pow_le_pow_left₀ ?_ ?_ n)
  · have hu2 : (1 - gameValue G) ^ 2 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.2 hv1.le) (by linarith [G.value_nonneg])
    linarith
  · have hu2 : 0 ≤ (1 - gameValue G) ^ 2 := sq_nonneg _
    have hdiv : (1 - gameValue G) ^ 2 / 6000 ≤ (1 - gameValue G) ^ 2 / (10 * 225) := by
      gcongr; norm_num
    linarith

end Papers.toc_v005a008
