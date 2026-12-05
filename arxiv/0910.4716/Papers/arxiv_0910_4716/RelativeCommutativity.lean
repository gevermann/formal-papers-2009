module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rashid Rezaei, Francesco G. Russo, "Bounds
   for the relative n-th nilpotency degree in compact groups", arXiv:0910.4716 (v4),
   https://arxiv.org/abs/0910.4716, DOI: https://doi.org/10.1142/S1793557111000411. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Papers.arxiv_0910_4716.Defs

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.Index.Basic

/-!
# Relative Commutativity Degree Bounds and Quotient Rigidity in Compact Groups

Bounds, monotonicity relations, central-measure inequalities, quotient product estimates, and
rigidity characterizations for the commutativity degree `d(G)` and relative commutativity degree
`d(H, G)` of a closed subgroup `H` of a compact Hausdorff group `G`. All results are proved under
standard Lean axioms.

## Main declarations

- Dominance & central bounds: `centralizer_measure_le_subgroup`,
  `commutativityDegree_le_relCommutativityDegree`,
  `relCommutativityDegree_le_commutativityDegree_subgroup`,
  `commutativityDegree_le_rel_and_le_subgroup`, `commutativityDegree_le_half_add_half_center`,
  `relCommutativityDegree_le_half_add_half_inf_center`,
  `center_measure_le_quarter_of_not_isMulCommutative`,
  `commutativityDegree_le_five_eighths_of_not_isMulCommutative`,
  `rel_center_measure_le_quarter_of_not_isMulCommutative`.
- Trichotomy, rigidity & nested chains: `relCommutativityDegree_eq_one_of_le_center`,
  `relCommutativityDegree_le_three_fourths_of_not_le_center`,
  `relCommutativityDegree_le_five_eighths_of_not_isMulCommutative`,
  `isCyclic_and_card_quotient_eq_two_of_relCommutativityDegree_eq_three_fourths`,
  `card_quotient_eq_four_and_not_isCyclic_of_relCommutativityDegree_eq_five_eighths`,
  `isElemAbelian_two_rank_two_of_relCommutativityDegree_eq_five_eighths`,
  `relCommutativityDegree_le_of_le`, `relCommutativityDegree_le_subgroupOf`,
  `relCommutativityDegree_antitone_chain`.
- Normal subgroup product formulas: `centralizer_inf_map_quotientMk_le`,
  `centralizer_inf_map_quotientMk_eq_of_inf_commutator_eq_bot`,
  `relCommutativityDegree_le_quotient_mul`,
  `relCommutativityDegree_eq_quotient_mul_of_inf_commutator_eq_bot`.

## Source correspondence

`main.tex` (arXiv:0910.4716v4, Section 2, lines 198–374):
- Theorem 2.4 (lines 204–234):
  `isCyclic_and_card_quotient_eq_two_of_relCommutativityDegree_eq_three_fourths`,
  `card_quotient_eq_four_and_not_isCyclic_of_relCommutativityDegree_eq_five_eighths`,
  `isElemAbelian_two_rank_two_of_relCommutativityDegree_eq_five_eighths`.
- Lemma 2.5 (lines 241–248) & Theorem 2.6 (lines 251–261): `centralizer_measure_le_subgroup`,
  `commutativityDegree_le_relCommutativityDegree`,
  `relCommutativityDegree_le_commutativityDegree_subgroup`,
  `commutativityDegree_le_rel_and_le_subgroup`.
- Theorem 2.7 (lines 263–284) & Gustafson's `5 / 8` bound (Gustafson 1973, lines 230–231, 307):
  `commutativityDegree_le_half_add_half_center`,
  `relCommutativityDegree_le_half_add_half_inf_center`,
  `center_measure_le_quarter_of_not_isMulCommutative`,
  `commutativityDegree_le_five_eighths_of_not_isMulCommutative`,
  `rel_center_measure_le_quarter_of_not_isMulCommutative`.
- Corollary 2.8 (lines 291–308) & Corollary 2.9 (lines 313–324):
  `relCommutativityDegree_eq_one_of_le_center`,
  `relCommutativityDegree_le_three_fourths_of_not_le_center`,
  `relCommutativityDegree_le_five_eighths_of_not_isMulCommutative`,
  `relCommutativityDegree_le_of_le`, `relCommutativityDegree_le_subgroupOf`,
  `relCommutativityDegree_antitone_chain`.
- Lemma 2.10 (lines 330–333) & Theorem 2.11 (lines 338–373):
  `centralizer_inf_map_quotientMk_le`,
  `centralizer_inf_map_quotientMk_eq_of_inf_commutator_eq_bot`,
  `relCommutativityDegree_le_quotient_mul`,
  `relCommutativityDegree_eq_quotient_mul_of_inf_commutator_eq_bot`.
-/

public section
namespace Papers.arxiv_0910_4716
open MeasureTheory Set
open scoped commutatorElement ENNReal

/-! ### 1. Internal measure, integration, and subgroup helpers -/

private lemma compactSpace_of_isClosed {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) : CompactSpace H :=
  isCompact_iff_compactSpace.mp hH.isCompact

private lemma integral_borelHaar_mono {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] {f g : X → ℝ}
    (hf : @Measurable X ℝ (borel X) _ f) (hbdd_f : ∃ C : ℝ, ∀ x : X, ‖f x‖ ≤ C)
    (hg : @Measurable X ℝ (borel X) _ g) (hbdd_g : ∃ C : ℝ, ∀ x : X, ‖g x‖ ≤ C)
    (hle : ∀ x : X, f x ≤ g x) :
    (∫ x : X, f x ∂borelHaar X) ≤ ∫ x : X, g x ∂borelHaar X := by
  let _ : MeasurableSpace X := borel X; obtain ⟨Cf, hCf⟩ := hbdd_f; obtain ⟨Cg, hCg⟩ := hbdd_g
  exact integral_mono
    (Integrable.of_bound hf.aestronglyMeasurable Cf (Filter.Eventually.of_forall hCf))
    (Integrable.of_bound hg.aestronglyMeasurable Cg (Filter.Eventually.of_forall hCg)) hle

private lemma borelHaar_real_norm_le_one {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] (s : Set X) : ‖(borelHaar X).real s‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (borelHaar_real_nonneg _)]; exact borelHaar_real_le_one _

private lemma borelHaar_real_mono {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] {s t : Set X} (hst : s ⊆ t) :
    (borelHaar X).real s ≤ (borelHaar X).real t := by
  let _ : MeasurableSpace X := borel X
  exact measureReal_mono hst (measure_ne_top (borelHaar X) t)

private lemma measurable_subgroup_centralizer_measure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    @Measurable G ℝ (borel G) _
      (fun g : G ↦
        (borelHaar H).real ((Subgroup.centralizer ({g} : Set G)).subgroupOf H : Set H)) := by
  intro _
  have hslice : (fun g : G ↦
      (borelHaar H).real ((Subgroup.centralizer ({g} : Set G)).subgroupOf H : Set H)) =
      fun g : G ↦ (borelHaar H).real {h : H | (h, g) ∈ relCommutingPairs H} := by
    ext g; congr 1; ext h
    simp [commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  rw [hslice]; exact measurable_borelHaar_real_prod_mk_right (measurableSet_relCommutingPairs H)

private lemma measure_le_of_quotient_injective {A B : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] {KA : Subgroup A} {KB : Subgroup B} (hKA : IsClosed (KA : Set A))
    (hKB : IsClosed (KB : Set B)) {f : A ⧸ KA → B ⧸ KB} (hf : Function.Injective f) :
    (borelHaar B).real (KB : Set B) ≤ (borelHaar A).real (KA : Set A) := by
  let _ : MeasurableSpace A := borel A; let _ : MeasurableSpace B := borel B
  have hcard : ((ENat.card (A ⧸ KA) : ℕ∞) : ℝ≥0∞) ≤ ((ENat.card (B ⧸ KB) : ℕ∞) : ℝ≥0∞) := by
    exact_mod_cast ENat.card_le_card_of_injective hf
  have hinv : borelHaar B (KB : Set B) ≤ borelHaar A (KA : Set A) := by
    rw [borelHaar_subgroup_eq_inv_enatCard KB hKB, borelHaar_subgroup_eq_inv_enatCard KA hKA]
    exact ENNReal.inv_le_inv.mpr hcard
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top (borelHaar A) _) hinv

private lemma subgroupOf_measure_le_of_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {A B : Subgroup G} (hA : IsClosed (A : Set G))
    (hB : IsClosed (B : Set G)) (hAB : A ≤ B) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
    let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
    (borelHaar B).real (K.subgroupOf B : Set B) ≤
      (borelHaar A).real (K.subgroupOf A : Set A) := by
  intro _ _
  let f : A ⧸ K.subgroupOf A → B ⧸ K.subgroupOf B :=
    Quotient.map' (Subgroup.inclusion hAB) fun x y hxy ↦ by
      rw [QuotientGroup.leftRel_apply] at hxy ⊢; exact hxy
  have hf : Function.Injective f := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun x y hxy ↦ by
    change Quotient.mk'' (Subgroup.inclusion hAB x) =
      Quotient.mk'' (Subgroup.inclusion hAB y) at hxy
    have hex := QuotientGroup.leftRel_apply.mp (Quotient.exact' hxy)
    exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr hex)
  exact measure_le_of_quotient_injective (isClosed_subgroupOf hK) (isClosed_subgroupOf hK) hf

/-! ### 2. Centralizer monotonicity and dominance `d(G) ≤ d(H, G) ≤ d(H)` -/

section Dominance
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- For a closed subgroup `H` of a compact Hausdorff group `G` and any `x : G`, the normalized
Haar measure of `C_G(x)` in `G` is at most that of `C_H(x) = C_G(x) ∩ H` in `H`. -/
theorem centralizer_measure_le_subgroup (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : G) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    (borelHaar G).real (Subgroup.centralizer ({x} : Set G) : Set G) ≤
      (borelHaar H).real ((Subgroup.centralizer ({x} : Set G)).subgroupOf H : Set H) := by
  intro _
  let CG := Subgroup.centralizer ({x} : Set G); let CH := CG.subgroupOf H
  let f : H ⧸ CH → G ⧸ CG := Quotient.map' (Subtype.val : H → G) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢; exact hab
  have hf : Function.Injective f := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun a b hab ↦ by
    change Quotient.mk'' (a : G) = Quotient.mk'' (b : G) at hab
    have hex := QuotientGroup.leftRel_apply.mp (Quotient.exact' hab)
    exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr hex)
  exact measure_le_of_quotient_injective (isClosed_subgroupOf (isClosed_centralizer_singleton x))
    (isClosed_centralizer_singleton x) hf

/-- For any closed subgroup `H` of a compact Hausdorff group `G`, `d(G) ≤ d(H, G)`. -/
theorem commutativityDegree_le_relCommutativityDegree (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    commutativityDegree G ≤ relCommutativityDegree H hH := by
  let _ := compactSpace_of_isClosed hH
  rw [commutativityDegree_eq_integral_centralizer G,
    relCommutativityDegree_eq_integral_centralizer_right H hH]
  exact integral_borelHaar_mono (measurable_centralizer_measure G)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ (measurable_subgroup_centralizer_measure H hH)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ (centralizer_measure_le_subgroup H hH)

/-- For any closed subgroup `H` of a compact Hausdorff group `G`, `d(H, G) ≤ d(H)`. -/
theorem relCommutativityDegree_le_commutativityDegree_subgroup (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relCommutativityDegree H hH ≤ commutativityDegree H := by
  intro _
  let _ : MeasurableSpace G := borel G; let _ : MeasurableSpace H := borel H
  have : BorelSpace G := ⟨rfl⟩; have : BorelSpace H := ⟨rfl⟩
  rw [relCommutativityDegree_eq_integral_centralizer_left H hH,
    commutativityDegree_eq_integral_centralizer H]
  refine integral_borelHaar_mono
    ((measurable_centralizer_measure G).comp continuous_subtype_val.measurable)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ (measurable_centralizer_measure H)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ fun h ↦ ?_
  have hsub : ((Subgroup.centralizer ({(h : G)} : Set G)).subgroupOf H : Set H) =
      (Subgroup.centralizer ({h} : Set H) : Set H) := by
    ext y
    simp [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq,
      Subtype.ext_iff]
  simpa only [hsub] using centralizer_measure_le_subgroup H hH (h : G)

/-- Two-sided dominance `d(G) ≤ d(H, G) ≤ d(H)` for a closed subgroup `H ≤ G`. -/
theorem commutativityDegree_le_rel_and_le_subgroup (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    commutativityDegree G ≤ relCommutativityDegree H hH ∧
      relCommutativityDegree H hH ≤ commutativityDegree H :=
  ⟨commutativityDegree_le_relCommutativityDegree H hH,
    relCommutativityDegree_le_commutativityDegree_subgroup H hH⟩

end Dominance

/-! ### 3. Central-measure upper bounds and Gustafson's `5 / 8` bound -/

section CenterBounds
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

private lemma centralizer_measure_le_indicator_center {x : G} :
    (borelHaar G).real (Subgroup.centralizer ({x} : Set G) : Set G) ≤
      1 / 2 + (1 / 2) * (Subgroup.center G : Set G).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ (Subgroup.center G : Set G)
  · have htop : Subgroup.centralizer ({x} : Set G) = ⊤ := eq_top_iff.mpr fun g _ ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hx g)
    have h1 := (closedSubgroup_measure_eq_one_iff _ (isClosed_centralizer_singleton x)).mpr htop
    simp [hx, h1]; norm_num
  · have hne : Subgroup.centralizer ({x} : Set G) ≠ ⊤ := fun htop ↦ hx <|
      Subgroup.mem_center_iff.mpr fun g ↦
        Subgroup.mem_centralizer_singleton_iff.mp (by rw [htop]; trivial)
    simpa [hx] using closedSubgroup_measure_le_half_of_ne_top _
      (isClosed_centralizer_singleton x) hne

private lemma integral_le_half_add_half_of_indicator {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] {f : X → ℝ} {S : Set X} (hS : IsClosed S)
    (hf : @Measurable X ℝ (borel X) _ f) (hbdd : ∀ x : X, ‖f x‖ ≤ 1)
    (hle : ∀ x : X, f x ≤ 1 / 2 + (1 / 2) * S.indicator (fun _ ↦ (1 : ℝ)) x) :
    (∫ x : X, f x ∂borelHaar X) ≤ 1 / 2 + (1 / 2) * (borelHaar X).real S := by
  let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  have hSm : MeasurableSet S := hS.measurableSet
  let rhs : X → ℝ := fun x ↦ 1 / 2 + (1 / 2) * S.indicator (fun _ ↦ (1 : ℝ)) x
  have hrhs_meas : Measurable rhs :=
    measurable_const.add (measurable_const.mul (measurable_const.indicator hSm))
  have hrhs_bdd : ∀ x : X, ‖rhs x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [rhs, hx] <;> norm_num
  have h1 : Integrable (fun _ : X ↦ (1 / 2 : ℝ)) (borelHaar X) := integrable_const _
  have h2 : Integrable (fun x : X ↦ (1 / 2 : ℝ) * S.indicator (fun _ ↦ (1 : ℝ)) x)
      (borelHaar X) := ((integrable_indicator_iff hSm).mpr (integrable_const _)).const_mul _
  have hint : (∫ x : X, rhs x ∂borelHaar X) = 1 / 2 + (1 / 2) * (borelHaar X).real S := by
    change (∫ x : X, (1 / 2 : ℝ) + (1 / 2 : ℝ) * S.indicator (fun _ ↦ (1 : ℝ)) x ∂borelHaar X) = _
    rw [integral_add h1 h2, integral_const, borelHaar_real_univ, one_smul, integral_const_mul,
      integral_indicator_const (1 : ℝ) hSm, smul_eq_mul, mul_one]
  exact (integral_borelHaar_mono hf ⟨1, hbdd⟩ hrhs_meas ⟨1, hrhs_bdd⟩ hle).trans_eq hint

variable (G) in
/-- Upper bound `d(G) ≤ 1 / 2 + (1 / 2) * μ_G(Z(G))` on a compact Hausdorff group `G`. -/
theorem commutativityDegree_le_half_add_half_center :
    commutativityDegree G ≤ 1 / 2 + (1 / 2) * (borelHaar G).real (Subgroup.center G : Set G) := by
  rw [commutativityDegree_eq_integral_centralizer G]
  exact integral_le_half_add_half_of_indicator (isClosed_center G)
    (measurable_centralizer_measure G) (fun _ ↦ borelHaar_real_norm_le_one _)
    fun _ ↦ centralizer_measure_le_indicator_center

/-- Upper bound `d(H, G) ≤ 1 / 2 + (1 / 2) * μ_H(H ∩ Z(G))` for a closed subgroup `H ≤ G`. -/
theorem relCommutativityDegree_le_half_add_half_inf_center (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relCommutativityDegree H hH ≤
      1 / 2 + (1 / 2) * (borelHaar H).real ((Subgroup.center G).subgroupOf H : Set H) := by
  intro _
  let _ : MeasurableSpace G := borel G; let _ : MeasurableSpace H := borel H
  have : BorelSpace G := ⟨rfl⟩; have : BorelSpace H := ⟨rfl⟩
  rw [relCommutativityDegree_eq_integral_centralizer_left H hH]
  refine integral_le_half_add_half_of_indicator (isClosed_subgroupOf (isClosed_center G))
    ((measurable_centralizer_measure G).comp continuous_subtype_val.measurable)
    (fun _ ↦ borelHaar_real_norm_le_one _) fun h ↦ ?_
  have hEq : ((Subgroup.center G).subgroupOf H : Set H).indicator (fun _ ↦ (1 : ℝ)) h =
      (Subgroup.center G : Set G).indicator (fun _ ↦ (1 : ℝ)) (h : G) := by
    by_cases hh : (h : G) ∈ Subgroup.center G <;> simp [hh, Subgroup.mem_subgroupOf]
  rw [hEq]; exact centralizer_measure_le_indicator_center

private lemma isCyclic_of_natCard_lt_four {Q : Type*} [Group Q] [Finite Q]
    (hlt : Nat.card Q < 4) : IsCyclic Q := by
  have hpos : 0 < Nat.card Q := Nat.card_pos
  interval_cases hcard : Nat.card Q
  · obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hcard
    exact ⟨⟨1, fun x ↦ ⟨0, hsub.elim _ _⟩⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card hcard
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact isCyclic_of_prime_card hcard

/-- In any noncommutative compact Hausdorff group `G`, the center has Haar measure at most
`1 / 4`. -/
theorem center_measure_le_quarter_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) :
    (borelHaar G).real (Subgroup.center G : Set G) ≤ 1 / 4 := by
  by_contra hgt; push Not at hgt
  have hlt_enat : ENat.card (G ⧸ Subgroup.center G) < (4 : ℕ∞) := by
    by_contra hge; push Not at hge
    have hle := closedSubgroup_measure_le_inv_of_le_index (Subgroup.center G)
      (isClosed_center G) (by decide : 4 ≠ 0) hge
    norm_num at hle; linarith
  have hfin : Finite (G ⧸ Subgroup.center G) := by
    by_contra hinf
    have : Infinite (G ⧸ Subgroup.center G) := not_finite_iff_infinite.mp hinf
    rw [ENat.card_eq_top_of_infinite] at hlt_enat; exact not_top_lt hlt_enat
  rw [ENat.card_eq_coe_natCard] at hlt_enat
  have hcyc : IsCyclic (G ⧸ Subgroup.center G) :=
    isCyclic_of_natCard_lt_four (by exact_mod_cast hlt_enat)
  exact hG (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
    (QuotientGroup.mk' (Subgroup.center G)) (by rw [QuotientGroup.ker_mk']))

/-- Gustafson's upper bound for compact groups: if `G` is noncommutative, `d(G) ≤ 5 / 8`. -/
theorem commutativityDegree_le_five_eighths_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) :
    commutativityDegree G ≤ 5 / 8 := by
  linarith [commutativityDegree_le_half_add_half_center G,
    center_measure_le_quarter_of_not_isMulCommutative hG]

/-- For a closed noncommutative subgroup `H ≤ G`, `H ∩ Z(G)` has `H`-Haar measure at most
`1 / 4`. -/
theorem rel_center_measure_le_quarter_of_not_isMulCommutative (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hH_nc : ¬ IsMulCommutative H) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    (borelHaar H).real ((Subgroup.center G).subgroupOf H : Set H) ≤ 1 / 4 := by
  intro _
  have hle_sub : ((Subgroup.center G).subgroupOf H : Set H) ⊆ (Subgroup.center H : Set H) :=
    fun _ hh ↦ Subgroup.mem_center_iff.mpr fun x ↦
      Subtype.ext (Subgroup.mem_center_iff.mp hh (x : G))
  exact (borelHaar_real_mono hle_sub).trans
    (center_measure_le_quarter_of_not_isMulCommutative hH_nc)

end CenterBounds

/-! ### 4. Relative commutativity degree trichotomy and rigidity at `3 / 4` and `5 / 8` -/

section TrichotomyAndRigidity
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- If a closed subgroup `H ≤ G` is central (`H ≤ Z(G)`), then `d(H, G) = 1`. -/
theorem relCommutativityDegree_eq_one_of_le_center (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hHZ : H ≤ Subgroup.center G) : relCommutativityDegree H hH = 1 := by
  let _ := compactSpace_of_isClosed hH
  have huniv : relCommutingPairs H = Set.univ := by
    ext ⟨h, g⟩
    simp only [mem_relCommutingPairs_iff, mem_univ, iff_true,
      commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hHZ h.2) g).symm
  rw [relCommutativityDegree_def, huniv, borelHaar_real_univ]

variable [T2Space G]

/-- If a closed subgroup `H ≤ G` is not contained in `Z(G)`, then `d(H, G) ≤ 3 / 4` (holding
without assuming `H` is commutative, hence covering both parts of the paper's bound). -/
theorem relCommutativityDegree_le_three_fourths_of_not_le_center (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hHZ : ¬ H ≤ Subgroup.center G) :
    relCommutativityDegree H hH ≤ 3 / 4 := by
  let _ := compactSpace_of_isClosed hH
  let K := (Subgroup.center G).subgroupOf H
  have hKne : K ≠ ⊤ := fun htop ↦ hHZ fun x hx ↦
    Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : H))
  have hKle := closedSubgroup_measure_le_half_of_ne_top K
    (isClosed_subgroupOf (isClosed_center G)) hKne
  linarith [relCommutativityDegree_le_half_add_half_inf_center H hH]

/-- For any noncommutative closed subgroup `H ≤ G`, `d(H, G) ≤ 5 / 8`. -/
theorem relCommutativityDegree_le_five_eighths_of_not_isMulCommutative (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hH_nc : ¬ IsMulCommutative H) :
    relCommutativityDegree H hH ≤ 5 / 8 := by
  let _ := compactSpace_of_isClosed hH
  exact (relCommutativityDegree_le_commutativityDegree_subgroup H hH).trans
    (commutativityDegree_le_five_eighths_of_not_isMulCommutative hH_nc)

private lemma natCard_eq_of_enatCard_eq {α : Type*} {n : ℕ}
    (hcard : ENat.card α = (n : ℕ∞)) : Finite α ∧ Nat.card α = n := by
  have hfin : Finite α := by
    by_contra hinf
    have : Infinite α := not_finite_iff_infinite.mp hinf
    rw [ENat.card_eq_top_of_infinite] at hcard; exact ENat.natCast_ne_top n hcard.symm
  rw [ENat.card_eq_coe_natCard] at hcard; exact ⟨hfin, Nat.cast_inj.mp hcard⟩

/-- If `d(H, G) = 3 / 4` for a closed subgroup `H ≤ G`, then `H ⧸ (Z(G) ∩ H)` is cyclic of
order `2`. -/
theorem isCyclic_and_card_quotient_eq_two_of_relCommutativityDegree_eq_three_fourths
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (hd : relCommutativityDegree H hH = 3 / 4) :
    IsCyclic (H ⧸ (Subgroup.center G).subgroupOf H) ∧
      Nat.card (H ⧸ (Subgroup.center G).subgroupOf H) = 2 := by
  let _ := compactSpace_of_isClosed hH; let K := (Subgroup.center G).subgroupOf H
  have hK : IsClosed (K : Set H) := isClosed_subgroupOf (isClosed_center G)
  have hge : 1 / 2 ≤ (borelHaar H).real (K : Set H) := by
    linarith [relCommutativityDegree_le_half_add_half_inf_center H hH]
  have hHZ : ¬ H ≤ Subgroup.center G := fun hle ↦ by
    linarith [relCommutativityDegree_eq_one_of_le_center H hH hle]
  have hKne : K ≠ ⊤ := fun htop ↦ hHZ fun x hx ↦
    Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : H))
  have heq : (borelHaar H).real (K : Set H) = 1 / 2 :=
    le_antisymm (closedSubgroup_measure_le_half_of_ne_top K hK hKne) hge
  have hen : ENat.card (H ⧸ K) = (2 : ℕ∞) :=
    (closedSubgroup_index_eq_iff_measure_eq_inv K hK two_ne_zero).mpr (by simpa using heq)
  obtain ⟨_, hcard⟩ := natCard_eq_of_enatCard_eq hen
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨isCyclic_of_prime_card hcard, hcard⟩

/-- If `d(H, G) = 5 / 8` and `H` is noncommutative, then `H ⧸ (Z(G) ∩ H)` has order `4` and is
not cyclic. -/
theorem card_quotient_eq_four_and_not_isCyclic_of_relCommutativityDegree_eq_five_eighths
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (hd : relCommutativityDegree H hH = 5 / 8)
    (hH_nc : ¬ IsMulCommutative H) :
    Nat.card (H ⧸ (Subgroup.center G).subgroupOf H) = 4 ∧
      ¬ IsCyclic (H ⧸ (Subgroup.center G).subgroupOf H) := by
  let _ := compactSpace_of_isClosed hH; let K := (Subgroup.center G).subgroupOf H
  have hK : IsClosed (K : Set H) := isClosed_subgroupOf (isClosed_center G)
  have hge : 1 / 4 ≤ (borelHaar H).real (K : Set H) := by
    linarith [relCommutativityDegree_le_half_add_half_inf_center H hH]
  have heq : (borelHaar H).real (K : Set H) = 1 / 4 :=
    le_antisymm (rel_center_measure_le_quarter_of_not_isMulCommutative H hH hH_nc) hge
  have hen : ENat.card (H ⧸ K) = (4 : ℕ∞) :=
    (closedSubgroup_index_eq_iff_measure_eq_inv K hK (by decide : 4 ≠ 0)).mpr (by simpa using heq)
  obtain ⟨_, hcard⟩ := natCard_eq_of_enatCard_eq hen
  refine ⟨hcard, fun hcyc ↦ hH_nc ?_⟩
  have hker : (QuotientGroup.mk' K).ker ≤ Subgroup.center H := by
    rw [QuotientGroup.ker_mk']
    exact fun _ hh ↦ Subgroup.mem_center_iff.mpr fun x ↦
      Subtype.ext (Subgroup.mem_center_iff.mp hh (x : G))
  exact MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' K) hker

private lemma isElemAbelian_two_rank_two_of_card_eq_four_not_isCyclic {Q : Type*} [Group Q]
    (hcard : Nat.card Q = 4) (hnc : ¬ IsCyclic Q) :
    ∃ hE : (⊤ : Subgroup Q).IsElemAbelian 2, (⊤ : Subgroup Q).elemAbelianRank 2 hE = 2 := by
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  have hsq : ∀ q : Q, q ^ 2 = 1 := fun q ↦ by
    have hdvd : orderOf q ∣ 4 := hcard ▸ orderOf_dvd_natCard q
    have hpos : 0 < orderOf q := orderOf_pos q
    have hle : orderOf q ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hne4 : orderOf q ≠ 4 := fun h4 ↦ hnc <| by
      have hmul := (Subgroup.zpowers q).card_mul_index
      rw [Nat.card_zpowers, h4, hcard] at hmul
      exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨q, Subgroup.index_eq_one.mp (by omega)⟩
    interval_cases hord : orderOf q
    · rw [orderOf_eq_one_iff.mp hord, one_pow]
    · rw [← hord, pow_orderOf_eq_one]
    · omega
    · exact absurd rfl hne4
  have hinv : ∀ q : Q, q⁻¹ = q := fun q ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq q)
  have hcomm : ∀ a b : Q, a * b = b * a := fun a b ↦ by
    calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv b, hinv a]
  have hE : (⊤ : Subgroup Q).IsElemAbelian 2 :=
    ⟨⟨⟨fun a b ↦ Subtype.ext (hcomm a.1 b.1)⟩⟩, fun q _ ↦ hsq q⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow := hE.natCard_eq_pow_elemAbelianRank
  rw [Nat.card_congr (Subgroup.topEquiv (G := Q)).toEquiv, hcard] at hpow
  exact ⟨hE, Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hpow.symm)⟩

/-- If `d(H, G) = 5 / 8` and `H` is noncommutative, then `H ⧸ (Z(G) ∩ H)` is `2`-elementary
abelian of rank `2`. -/
theorem isElemAbelian_two_rank_two_of_relCommutativityDegree_eq_five_eighths
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (hd : relCommutativityDegree H hH = 5 / 8)
    (hH_nc : ¬ IsMulCommutative H) :
    ∃ hE : (⊤ : Subgroup (H ⧸ (Subgroup.center G).subgroupOf H)).IsElemAbelian 2,
      (⊤ : Subgroup (H ⧸ (Subgroup.center G).subgroupOf H)).elemAbelianRank 2 hE = 2 := by
  obtain ⟨hcard, hnc⟩ :=
    card_quotient_eq_four_and_not_isCyclic_of_relCommutativityDegree_eq_five_eighths H hH hd hH_nc
  exact isElemAbelian_two_rank_two_of_card_eq_four_not_isCyclic hcard hnc

end TrichotomyAndRigidity

/-! ### 5. Antitonicity along nested closed subgroups `A ≤ B ≤ G` -/

section NestedSubgroups
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- If `A ≤ B` are closed subgroups of `G`, then `d(B, G) ≤ d(A, G)`. -/
theorem relCommutativityDegree_le_of_le {A B : Subgroup G} (hA : IsClosed (A : Set G))
    (hB : IsClosed (B : Set G)) (hAB : A ≤ B) :
    relCommutativityDegree B hB ≤ relCommutativityDegree A hA := by
  let _ := compactSpace_of_isClosed hA; let _ := compactSpace_of_isClosed hB
  rw [relCommutativityDegree_eq_integral_centralizer_right B hB,
    relCommutativityDegree_eq_integral_centralizer_right A hA]
  exact integral_borelHaar_mono (measurable_subgroup_centralizer_measure B hB)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ (measurable_subgroup_centralizer_measure A hA)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ fun g ↦
    subgroupOf_measure_le_of_le hA hB hAB (isClosed_centralizer_singleton g)

private def subgroupOfContinuousMulEquiv {A B : Subgroup G} (hAB : A ≤ B) :
    A ≃ₜ* A.subgroupOf B where
  toFun a := ⟨⟨(a : G), hAB a.2⟩, a.2⟩
  invFun a := ⟨(a.1 : G), a.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- If `A ≤ B` are closed subgroups of `G`, then `d(A, G) ≤ d(A, B)`. -/
theorem relCommutativityDegree_le_subgroupOf {A B : Subgroup G} (hA : IsClosed (A : Set G))
    (hB : IsClosed (B : Set G)) (hAB : A ≤ B) :
    let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
    relCommutativityDegree A hA ≤
      relCommutativityDegree (A.subgroupOf B) (isClosed_subgroupOf hA) := by
  intro _; let _ := compactSpace_of_isClosed hA
  have hAB_cl : IsClosed (A.subgroupOf B : Set B) := isClosed_subgroupOf hA
  let _ := compactSpace_of_isClosed hAB_cl
  let _ : MeasurableSpace G := borel G; let _ : MeasurableSpace B := borel B
  let _ : MeasurableSpace A := borel A
  have : BorelSpace G := ⟨rfl⟩; have : BorelSpace B := ⟨rfl⟩; have : BorelSpace A := ⟨rfl⟩
  let e := subgroupOfContinuousMulEquiv hAB
  have hmeas_rhs : Measurable (fun a : A ↦
      (borelHaar B).real (Subgroup.centralizer ({(e a : B)} : Set B) : Set B)) :=
    (measurable_centralizer_measure B).comp (continuous_subtype_val.comp e.continuous).measurable
  rw [relCommutativityDegree_eq_integral_centralizer_left A hA,
    relCommutativityDegree_eq_integral_centralizer_left (A.subgroupOf B) hAB_cl,
    ← integral_borelHaar_comp_continuousMulEquiv e]
  refine integral_borelHaar_mono
    ((measurable_centralizer_measure G).comp continuous_subtype_val.measurable)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ hmeas_rhs
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ fun a ↦ ?_
  have hsub : ((Subgroup.centralizer ({(a : G)} : Set G)).subgroupOf B : Set B) =
      (Subgroup.centralizer ({(e a : B)} : Set B) : Set B) := by
    ext b; simp [e, subgroupOfContinuousMulEquiv, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, Subtype.ext_iff]
  simpa only [hsub] using centralizer_measure_le_subgroup B hB (a : G)

/-- Chain `d(B, G) ≤ d(A, G) ≤ d(A, B)` for nested closed subgroups `A ≤ B ≤ G`. -/
theorem relCommutativityDegree_antitone_chain {A B : Subgroup G} (hA : IsClosed (A : Set G))
    (hB : IsClosed (B : Set G)) (hAB : A ≤ B) :
    let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
    relCommutativityDegree B hB ≤ relCommutativityDegree A hA ∧
      relCommutativityDegree A hA ≤
        relCommutativityDegree (A.subgroupOf B) (isClosed_subgroupOf hA) :=
  ⟨relCommutativityDegree_le_of_le hA hB hAB, relCommutativityDegree_le_subgroupOf hA hB hAB⟩

end NestedSubgroups

/-! ### 6. Normal subgroup centralizer quotients and product formulas -/

section NormalSubgroupProduct

/-- For any subgroup `H ≤ G`, normal subgroup `N ⊴ G`, and `x : G`, the quotient image of
`C_H(x) = H ∩ C_G(x)` in `G ⧸ N` is contained in `(H / N) ∩ C_{G / N}(xN)`. -/
theorem centralizer_inf_map_quotientMk_le {G : Type*} [Group G] (H N : Subgroup G) [N.Normal]
    (x : G) :
    (H ⊓ Subgroup.centralizer ({x} : Set G)).map (QuotientGroup.mk' N) ≤
      H.map (QuotientGroup.mk' N) ⊓
        Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N)) := by
  rintro _ ⟨h, ⟨hhH, hhC⟩, rfl⟩
  refine ⟨⟨h, hhH, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  exact (Subgroup.mem_centralizer_singleton_iff.mp hhC).map (QuotientGroup.mk' N)

/-- When `N ∩ [H, G] = ⊥`, the quotient image of `H ∩ C_G(x)` equals `(H / N) ∩ C_{G / N}(xN)`. -/
theorem centralizer_inf_map_quotientMk_eq_of_inf_commutator_eq_bot {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] (x : G) (hdisj : N ⊓ ⁅H, (⊤ : Subgroup G)⁆ = ⊥) :
    (H ⊓ Subgroup.centralizer ({x} : Set G)).map (QuotientGroup.mk' N) =
      H.map (QuotientGroup.mk' N) ⊓
        Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N)) := by
  refine le_antisymm (centralizer_inf_map_quotientMk_le H N x) ?_
  rintro _ ⟨⟨h, hhH, rfl⟩, hhC⟩
  have hcomm_q : QuotientGroup.mk' N ⁅h, x⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_centralizer_singleton_iff.mp hhC).eq
  have hmemN : ⁅h, x⁆ ∈ N := by rwa [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]
  have hmemC : ⁅h, x⁆ ∈ ⁅H, (⊤ : Subgroup G)⁆ := Subgroup.commutator_mem_commutator hhH trivial
  have htriv : ⁅h, x⁆ = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hmemN, hmemC⟩)
  exact ⟨h, ⟨hhH, Subgroup.mem_centralizer_singleton_iff.mpr
    (commutatorElement_eq_one_iff_mul_comm.mp htriv)⟩, rfl⟩

private lemma borelHaar_real_subgroup_eq_inv_index {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] (K : Subgroup A) (hK : IsClosed (K : Set A)) :
    (borelHaar A).real (K : Set A) = (K.index : ℝ)⁻¹ := by
  rcases finite_or_infinite (A ⧸ K) with _ | _
  · have : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact borelHaar_real_subgroup_of_finiteIndex K hK
  · rw [borelHaar_real_subgroup_of_infinite_quotient K hK, Subgroup.index_eq_card,
      Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero]

section CompactNormalProduct
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

private lemma centralizer_subgroupOf_measure_eq_sup_mul {H N : Subgroup G} [N.Normal]
    (hH : IsClosed (H : Set G)) (hN : IsClosed (N : Set G)) (hNH : N ≤ H) (g : G) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
    let _ : CompactSpace (H.map (QuotientGroup.mk' N)) :=
      isCompact_iff_compactSpace.mp (isClosed_map_quotientMk hH hN).isCompact
    (borelHaar H).real ((Subgroup.centralizer ({g} : Set G)).subgroupOf H : Set H) =
      (borelHaar (H.map (QuotientGroup.mk' N))).real
        (((H ⊓ Subgroup.centralizer ({g} : Set G)).map (QuotientGroup.mk' N)).subgroupOf
          (H.map (QuotientGroup.mk' N)) : Set (H.map (QuotientGroup.mk' N))) *
      (borelHaar N).real ((Subgroup.centralizer ({g} : Set G)).subgroupOf N : Set N) := by
  intro _ _ _
  let π := QuotientGroup.mk' N; let Q := H.map π
  let CH := (Subgroup.centralizer ({g} : Set G)).subgroupOf H
  let CN := (Subgroup.centralizer ({g} : Set G)).subgroupOf N
  let M := N.subgroupOf H; have : M.Normal := Subgroup.normal_subgroupOf
  let ψ : H →* Q :=
    { toFun := fun h ↦ ⟨π (h : G), ⟨(h : G), h.2, rfl⟩⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hψ_cont : Continuous ψ :=
    ((QuotientGroup.continuous_mk (N := N)).comp continuous_subtype_val).subtype_mk _
  have hψ_surj : Function.Surjective ψ := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  let L := ((H ⊓ Subgroup.centralizer ({g} : Set G)).map π).subgroupOf Q
  have hL_cl : IsClosed (L : Set Q) := isClosed_subgroupOf
    (isClosed_map_quotientMk (hH.inter (isClosed_centralizer_singleton g)) hN)
  have hcomap : L.comap ψ = CH ⊔ M := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro h ⟨c, ⟨hcH, hcC⟩, hπ⟩
      have hc_mem : (⟨c, hcH⟩ : H) ∈ CH := hcC
      have hm_mem : (⟨c, hcH⟩ : H)⁻¹ * h ∈ M := by
        change c⁻¹ * (h : G) ∈ N; exact QuotientGroup.eq.mp hπ
      simpa using mul_mem (Subgroup.mem_sup_left hc_mem) (Subgroup.mem_sup_right hm_mem)
    · exact fun h hh ↦ ⟨(h : G), ⟨h.2, hh⟩, rfl⟩
    · intro m hm
      have hπm : π (m : G) = 1 := by rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact ⟨1, ⟨H.one_mem, Subgroup.one_mem _⟩, hπm.symm⟩
  have hCHM_cl : IsClosed ((CH ⊔ M : Subgroup H) : Set H) := hcomap ▸ hL_cl.preimage hψ_cont
  have hpre :
      (borelHaar H).real ((CH ⊔ M : Subgroup H) : Set H) = (borelHaar Q).real (L : Set Q) := by
    let _ : MeasurableSpace Q := borel Q; have : BorelSpace Q := ⟨rfl⟩
    rw [← hcomap]
    exact borelHaar_real_preimage_of_surjective ψ hψ_cont hψ_surj hL_cl.measurableSet
  let eNM : N ≃* M :=
    { toFun := fun n ↦ ⟨⟨(n : G), hNH n.2⟩, n.2⟩, invFun := fun m ↦ ⟨(m.1 : G), m.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hmap_CN : CN.map eNM.toMonoidHom = CH.subgroupOf M := by
    ext m; refine ⟨fun ⟨n, hn, hm⟩ ↦ hm ▸ hn, fun hm ↦ ⟨⟨(m.1 : G), m.2⟩, hm, rfl⟩⟩
  have hnorm_M : CH ≤ Subgroup.normalizer M := by
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]; exact le_top
  have hrel_idx : CH.relIndex (CH ⊔ M) = CN.index := by
    rw [Subgroup.relIndex_sup_of_le_normalizer hnorm_M, Subgroup.relIndex, ← hmap_CN,
      Subgroup.index_map_of_bijective eNM.bijective CN]
  have hmul_idx : CN.index * (CH ⊔ M).index = CH.index := by
    rw [← hrel_idx, Subgroup.relIndex_mul_index le_sup_left]
  rw [borelHaar_real_subgroup_eq_inv_index CH
      (isClosed_subgroupOf (isClosed_centralizer_singleton g)),
    ← hpre, borelHaar_real_subgroup_eq_inv_index (CH ⊔ M) hCHM_cl,
    borelHaar_real_subgroup_eq_inv_index CN
      (isClosed_subgroupOf (isClosed_centralizer_singleton g)),
    ← hmul_idx, Nat.cast_mul, mul_inv, mul_comm]

private lemma integral_coset_centralizer_le_commutativityDegree {N : Subgroup G}
    (hN : IsClosed (N : Set G)) (g : G) :
    let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
    (∫ x : N, (borelHaar N).real
      ((Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N : Set N) ∂borelHaar N) ≤
      commutativityDegree N := by
  intro _
  let C₂ : Set (N × N) := {p : N × N | ⁅g * (p.1 : G), (p.2 : G)⁆ = 1}
  have hC₂_cl : IsClosed C₂ := by
    have hcont : Continuous (fun p : N × N ↦ commutatorPairMap G (g * (p.1 : G), (p.2 : G))) :=
      (continuous_commutatorPairMap G).comp
        (((continuous_const_mul g).comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))
    convert (isClosed_singleton (x := (1 : G))).preimage hcont using 1; ext p; simp [C₂]
  have hC₂_meas : @MeasurableSet (N × N) (borel (N × N)) C₂ := by
    let _ : MeasurableSpace (N × N) := borel (N × N); have : BorelSpace (N × N) := ⟨rfl⟩
    exact hC₂_cl.measurableSet
  have hlhs : (∫ x : N, (borelHaar N).real
      ((Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N : Set N) ∂borelHaar N) =
      (borelHaar (N × N)).real C₂ := by
    rw [borelHaar_real_prod_apply hC₂_meas]; congr with x; congr 1; ext y
    simp [C₂, commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]
  rw [hlhs, borelHaar_real_prod_apply_symm hC₂_meas,
    commutativityDegree_eq_integral_centralizer N]
  refine integral_borelHaar_mono (measurable_borelHaar_real_prod_mk_right hC₂_meas)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ (measurable_centralizer_measure N)
    ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ fun y ↦ ?_
  by_cases hne : ({x : N | (x, y) ∈ C₂}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_comm : g * (x₀ : G) * (y : G) = (y : G) * (g * (x₀ : G)) :=
      commutatorElement_eq_one_iff_mul_comm.mp hx₀
    have hcoset : {x : N | (x, y) ∈ C₂} =
        (x₀⁻¹ * ·) ⁻¹' (Subgroup.centralizer ({y} : Set N) : Set N) := by
      ext x
      change ⁅g * (x : G), (y : G)⁆ = 1 ↔ x₀⁻¹ * x ∈ Subgroup.centralizer ({y} : Set N)
      rw [commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_centralizer_singleton_iff,
        commute_iff_eq, Subtype.ext_iff]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      refine ⟨fun hx ↦ mul_left_cancel (a := g * (x₀ : G)) ?_, fun hx ↦ ?_⟩
      · calc g * (x₀ : G) * ((x₀ : G)⁻¹ * (x : G) * (y : G))
            = g * (x : G) * (y : G) := by group
          _ = (y : G) * (g * (x : G)) := hx
          _ = (y : G) * (g * (x₀ : G)) * ((x₀ : G)⁻¹ * (x : G)) := by group
          _ = g * (x₀ : G) * (y : G) * ((x₀ : G)⁻¹ * (x : G)) := by rw [← hx₀_comm]
          _ = g * (x₀ : G) * ((y : G) * ((x₀ : G)⁻¹ * (x : G))) := by group
      · calc g * (x : G) * (y : G)
            = g * (x₀ : G) * ((x₀ : G)⁻¹ * (x : G) * (y : G)) := by group
          _ = g * (x₀ : G) * ((y : G) * ((x₀ : G)⁻¹ * (x : G))) := by rw [hx]
          _ = (g * (x₀ : G) * (y : G)) * ((x₀ : G)⁻¹ * (x : G)) := by group
          _ = (y : G) * (g * (x₀ : G)) * ((x₀ : G)⁻¹ * (x : G)) := by rw [hx₀_comm]
          _ = (y : G) * (g * (x : G)) := by group
    rw [hcoset, borelHaar_real_preimage_mul]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp [measureReal_def]

omit [CompactSpace G] [T2Space G] in
private lemma measurable_comp_const_mul_coe {N : Subgroup G} {f : G → ℝ}
    (hf : @Measurable G ℝ (borel G) _ f) (g : G) :
    @Measurable N ℝ (borel N) _ (fun x : N ↦ f (g * (x : G))) := by
  let _ : MeasurableSpace G := borel G; let _ : MeasurableSpace N := borel N
  have : BorelSpace G := ⟨rfl⟩; have : BorelSpace N := ⟨rfl⟩
  exact hf.comp ((continuous_const_mul g).comp continuous_subtype_val).measurable

/-- For closed subgroups `N ≤ H` of `G` with `N` normal in `G`,
`d(H, G) ≤ d(H / N, G / N) * d(N)`. -/
theorem relCommutativityDegree_le_quotient_mul (H N : Subgroup G) [N.Normal]
    (hH : IsClosed (H : Set G)) (hN : IsClosed (N : Set G)) (hNH : N ≤ H) :
    let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
    relCommutativityDegree H hH ≤
      relCommutativityDegree (H.map (QuotientGroup.mk' N)) (isClosed_map_quotientMk hH hN) *
        commutativityDegree N := by
  intro _; let _ := compactSpace_of_isClosed hH; have : T2Space (G ⧸ N) := t2Space_quotient hN
  let π := QuotientGroup.mk' N; let Q := H.map π
  have hQ : IsClosed (Q : Set (G ⧸ N)) := isClosed_map_quotientMk hH hN
  let _ := compactSpace_of_isClosed hQ
  let f : G → ℝ := fun g ↦
    (borelHaar H).real ((Subgroup.centralizer ({g} : Set G)).subgroupOf H : Set H)
  have hf_meas : @Measurable G ℝ (borel G) _ f := measurable_subgroup_centralizer_measure H hH
  have hf_abs : ∀ g : G, |f g| ≤ 1 := fun _ ↦ by
    simpa [Real.norm_eq_abs] using borelHaar_real_norm_le_one _
  let c : G ⧸ N → ℝ := fun q ↦
    (borelHaar Q).real ((Subgroup.centralizer ({q} : Set (G ⧸ N))).subgroupOf Q : Set Q)
  have hc_meas : @Measurable (G ⧸ N) ℝ (borel (G ⧸ N)) _ c :=
    measurable_subgroup_centralizer_measure Q hQ
  rw [relCommutativityDegree_eq_integral_centralizer_right H hH,
    integral_borelHaar_quotient N hf_meas ⟨1, hf_abs⟩,
    relCommutativityDegree_eq_integral_centralizer_right Q hQ]
  have hrhs_eq : (∫ q : G ⧸ N, c q ∂borelHaar (G ⧸ N)) * commutativityDegree N =
      ∫ q : G ⧸ N, c q * commutativityDegree N ∂borelHaar (G ⧸ N) := by
    let _ : MeasurableSpace (G ⧸ N) := borel (G ⧸ N)
    exact (integral_mul_const (commutativityDegree N) c).symm
  change _ ≤ (∫ q : G ⧸ N, c q ∂borelHaar (G ⧸ N)) * commutativityDegree N; rw [hrhs_eq]
  refine integral_borelHaar_mono (measurable_integral_borelHaar_quotient N hf_meas ⟨1, hf_abs⟩)
    ⟨1, fun q ↦ by rw [Real.norm_eq_abs]; exact abs_integral_borelHaar_quotient_le N hf_abs q⟩
    (hc_meas.mul_const _) ⟨1, fun q ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (borelHaar_real_nonneg _),
        abs_of_nonneg (commutativityDegree_nonneg N)]
      nlinarith [borelHaar_real_le_one ((Subgroup.centralizer ({q} : Set (G ⧸ N))).subgroupOf Q :
        Set Q), commutativityDegree_nonneg N, commutativityDegree_le_one N]⟩
    fun q ↦ Quotient.inductionOn' q fun g ↦ ?_
  change (∫ x : N, f (g * (x : G)) ∂borelHaar N) ≤ c (π g) * commutativityDegree N
  have hpt : ∀ x : N, f (g * (x : G)) ≤ c (π g) * (borelHaar N).real
      ((Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N : Set N) := fun x ↦ by
    rw [show f (g * (x : G)) = _ from centralizer_subgroupOf_measure_eq_sup_mul hH hN hNH (g * x)]
    refine mul_le_mul_of_nonneg_right ?_ (borelHaar_real_nonneg _)
    have hx1 : π (x : G) = 1 := by rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact x.2
    rw [← (by rw [map_mul, hx1, mul_one] : π (g * (x : G)) = π g)]
    exact borelHaar_real_mono fun u hu ↦
      (centralizer_inf_map_quotientMk_le H N (g * (x : G)) hu).2
  have hN_meas :=
    measurable_comp_const_mul_coe (N := N) (measurable_subgroup_centralizer_measure N hN) g
  have hint_le : (∫ x : N, f (g * (x : G)) ∂borelHaar N) ≤
      ∫ x : N, c (π g) * (borelHaar N).real
        ((Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N : Set N) ∂borelHaar N :=
    integral_borelHaar_mono (measurable_comp_const_mul_coe hf_meas g)
      ⟨1, fun _ ↦ borelHaar_real_norm_le_one _⟩ (hN_meas.const_mul _)
      ⟨1, fun x ↦ by
        rw [norm_mul]
        nlinarith [borelHaar_real_norm_le_one ((Subgroup.centralizer ({π g} :
          Set (G ⧸ N))).subgroupOf Q : Set Q), norm_nonneg ((borelHaar N).real
          ((Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N : Set N)),
          borelHaar_real_norm_le_one
            ((Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N : Set N)]⟩ hpt
  have hconst_mul : (∫ x : N, c (π g) * (borelHaar N).real
      ((Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N : Set N) ∂borelHaar N) =
      c (π g) * ∫ x : N, (borelHaar N).real
        ((Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N : Set N) ∂borelHaar N := by
    let _ : MeasurableSpace N := borel N; exact integral_const_mul (c (π g)) _
  exact (hconst_mul ▸ hint_le).trans (mul_le_mul_of_nonneg_left
    (integral_coset_centralizer_le_commutativityDegree hN g) (borelHaar_real_nonneg _))

/-- If `N ≤ H` are closed subgroups with `N ⊴ G` and `N ∩ [H, G] = ⊥`, then
`d(H, G) = d(H / N, G / N) * d(N)`. -/
theorem relCommutativityDegree_eq_quotient_mul_of_inf_commutator_eq_bot (H N : Subgroup G)
    [N.Normal] (hH : IsClosed (H : Set G)) (hN : IsClosed (N : Set G)) (hNH : N ≤ H)
    (hdisj : N ⊓ ⁅H, (⊤ : Subgroup G)⁆ = ⊥) :
    let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
    relCommutativityDegree H hH =
      relCommutativityDegree (H.map (QuotientGroup.mk' N)) (isClosed_map_quotientMk hH hN) *
        commutativityDegree N := by
  intro _; let _ := compactSpace_of_isClosed hH; have : T2Space (G ⧸ N) := t2Space_quotient hN
  let π := QuotientGroup.mk' N; let Q := H.map π
  have hQ : IsClosed (Q : Set (G ⧸ N)) := isClosed_map_quotientMk hH hN
  let _ := compactSpace_of_isClosed hQ
  have hNZ : N ≤ Subgroup.center G := fun y hy ↦ Subgroup.mem_center_iff.mpr fun z ↦ by
    have hconj : z * y⁻¹ * z⁻¹ ∈ N := ‹N.Normal›.conj_mem y⁻¹ (N.inv_mem hy) z
    have hmemN : ⁅y, z⁆ ∈ N := by
      simpa only [commutatorElement_def, mul_assoc] using N.mul_mem hy hconj
    exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp
      (hdisj ▸ ⟨hmemN, Subgroup.commutator_mem_commutator (hNH hy) trivial⟩))).symm
  have : IsMulCommutative N :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hNZ b.2) (a : G))⟩⟩
  let f : G → ℝ := fun g ↦
    (borelHaar H).real ((Subgroup.centralizer ({g} : Set G)).subgroupOf H : Set H)
  have hf_meas : @Measurable G ℝ (borel G) _ f := measurable_subgroup_centralizer_measure H hH
  have hf_abs : ∀ g : G, |f g| ≤ 1 := fun _ ↦ by
    simpa [Real.norm_eq_abs] using borelHaar_real_norm_le_one _
  let c : G ⧸ N → ℝ := fun q ↦
    (borelHaar Q).real ((Subgroup.centralizer ({q} : Set (G ⧸ N))).subgroupOf Q : Set Q)
  rw [commutativityDegree_eq_one_of_isMulCommutative N, mul_one,
    relCommutativityDegree_eq_integral_centralizer_right H hH,
    integral_borelHaar_quotient N hf_meas ⟨1, hf_abs⟩,
    relCommutativityDegree_eq_integral_centralizer_right Q hQ]
  congr 1; ext q; refine Quotient.inductionOn' q fun g ↦ ?_
  change (∫ x : N, f (g * (x : G)) ∂borelHaar N) = c (π g)
  have hpt : ∀ x : N, f (g * (x : G)) = c (π g) := fun x ↦ by
    rw [show f (g * (x : G)) = _ from centralizer_subgroupOf_measure_eq_sup_mul hH hN hNH (g * x)]
    have hCN_top : (Subgroup.centralizer ({g * (x : G)} : Set G)).subgroupOf N = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_center_iff.mp (hNZ y.2) (g * (x : G))).symm
    have hCN_one := (closedSubgroup_measure_eq_one_iff _
      (isClosed_subgroupOf (isClosed_centralizer_singleton _))).mpr hCN_top
    have hx1 : π (x : G) = 1 := by rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact x.2
    have hπx : π (g * (x : G)) = π g := by rw [map_mul, hx1, mul_one]
    have hL_eq : ((H ⊓ Subgroup.centralizer ({g * (x : G)} : Set G)).map π).subgroupOf Q =
        (Subgroup.centralizer ({π g} : Set (G ⧸ N))).subgroupOf Q := by
      ext u; rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
        centralizer_inf_map_quotientMk_eq_of_inf_commutator_eq_bot H N (g * (x : G)) hdisj,
        hπx, Subgroup.mem_inf]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨u.2, h⟩⟩
    rw [hCN_one, mul_one, hL_eq]
  let _ : MeasurableSpace N := borel N
  rw [show (fun x : N ↦ f (g * (x : G))) = fun _ : N ↦ c (π g) from funext hpt,
    integral_const, borelHaar_real_univ, one_smul]

end CompactNormalProduct
end NormalSubgroupProduct
end Papers.arxiv_0910_4716
