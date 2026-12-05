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

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_0910_4716.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Relative `n`-th Nilpotency Degrees, Central Series Bounds, and Quotient Monotonicity

Bounds and structural relations for the relative `n`-th nilpotency degree `d^{(n)}(H, G)` and
absolute `n`-th nilpotency degree `d^{(n)}(G)` on compact topological groups: dominance by
`d^{(n)}(H)` and monotonicity in `n`, upper bounds via `H / (H ∩ Z(G))`, `G / Z(G)`, and
`G / Z_n(G)` along the upper central series, quotient monotonicity and commutator-disjoint
invariance modulo closed normal subgroups `N ⊴ G`, and product formulas with infinite compact
commutative factors instantiated on `Circle × DihedralGroup 4`. All results are proved under
standard Lean axioms.

## Main declarations

- Subgroup dominance and monotonicity in `n`:
  `relNilpotencyDegree_le_nilpotencyDegree_subgroup`,
  `nilpotencyDegree_subgroup_le_relNilpotencyDegree_succ`, `relNilpotencyDegree_le_succ`,
  `relNilpotencyDegree_mono`, `nilpotencyDegree_le_succ`, `nilpotencyDegree_mono`.
- Central quotient and upper central series bounds:
  `relNilpotencyDegree_succ_le_half_add_quotient`,
  `nilpotencyDegree_succ_le_half_add_quotient_center`,
  `nilpotencyDegree_succ_le_quotient_upperCentralSeries`.
- Normal quotient monotonicity and commutator-disjoint invariance:
  `closedSubgroup_measure_eq_sup_normal_mul_subgroupOf`,
  `centralizer_sup_normal_measure_eq_quotient`, `centralizer_measure_le_quotient`,
  `relNilpotencyDegree_le_quotient`,
  `relNilpotencyDegree_eq_quotient_of_inf_iteratedCommutator_eq_bot`,
  `nilpotencyDegree_le_quotient`.
- Infinite compact product groups:
  `nilpotencyDegree_succ_prod_of_isMulCommutative_left`,
  `commutativityDegree_prod_of_isMulCommutative_left`,
  `circle_prod_dihedralFour_upperCentralSeries_bound`.

## Source correspondence

`main.tex` (arXiv:0910.4716v4, Section 3, lines 377–483):
- Theorem 3.1 (lines 382–393): `relNilpotencyDegree_le_nilpotencyDegree_subgroup`.
- Monotonicity remark (lines 395–397): `nilpotencyDegree_subgroup_le_relNilpotencyDegree_succ`,
  `relNilpotencyDegree_le_succ`, `relNilpotencyDegree_mono`, `nilpotencyDegree_le_succ`,
  `nilpotencyDegree_mono`.
- Theorem 3.2 (lines 403–417): `relNilpotencyDegree_succ_le_half_add_quotient`.
- Corollary 3.3 (lines 426–431): `nilpotencyDegree_succ_le_half_add_quotient_center`.
- Theorem 3.4 (lines 435–443): `nilpotencyDegree_succ_le_quotient_upperCentralSeries`.
- Product group remarks (lines 421–423, 447–449):
  `nilpotencyDegree_succ_prod_of_isMulCommutative_left`,
  `commutativityDegree_prod_of_isMulCommutative_left`,
  `circle_prod_dihedralFour_upperCentralSeries_bound`.
- Theorem 3.5 (lines 451–473): `closedSubgroup_measure_eq_sup_normal_mul_subgroupOf`,
  `centralizer_sup_normal_measure_eq_quotient`, `centralizer_measure_le_quotient`,
  `relNilpotencyDegree_le_quotient`,
  `relNilpotencyDegree_eq_quotient_of_inf_iteratedCommutator_eq_bot`.
- Corollary 3.6 (lines 477–482): `nilpotencyDegree_le_quotient`.
-/

public section
namespace Papers.arxiv_0910_4716
open MeasureTheory Set
open scoped commutatorElement ENNReal

/-! ### 1. Subgroup dominance and monotonicity in the nilpotency step -/

private lemma compactSpace_subgroup_aux {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) : CompactSpace H :=
  isCompact_iff_compactSpace.mp hH.isCompact

private lemma subgroup_measure_le_subgroupOf_aux {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H K : Subgroup G) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    (borelHaar G).real (K : Set G) ≤ (borelHaar H).real (K.subgroupOf H : Set H) := by
  let _ : CompactSpace H := compactSpace_subgroup_aux hH; let _ : MeasurableSpace H := borel H
  let ι : H ⧸ K.subgroupOf H → G ⧸ K :=
    Quotient.map' (fun h : H ↦ (h : G)) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢; exact hab
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂' q₁ q₂ (fun a b hab ↦ by
      have hab' : (QuotientGroup.mk (a : G) : G ⧸ K) = QuotientGroup.mk (b : G) := hab
      apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
      rw [QuotientGroup.eq] at hab'; exact hab') hq
  have hcard_enn :
      ((ENat.card (H ⧸ K.subgroupOf H) : ℕ∞) : ℝ≥0∞) ≤ ((ENat.card (G ⧸ K) : ℕ∞) : ℝ≥0∞) := by
    exact_mod_cast ENat.card_le_card_of_injective hι_inj
  have hle : borelHaar G (K : Set G) ≤ borelHaar H (K.subgroupOf H : Set H) := by
    rw [borelHaar_subgroup_eq_inv_enatCard K hK,
      borelHaar_subgroup_eq_inv_enatCard (K.subgroupOf H) (isClosed_subgroupOf hK)]
    exact ENNReal.inv_le_inv.mpr hcard_enn
  exact ENNReal.toReal_mono (measure_ne_top (borelHaar H) _) hle

private lemma centralizer_measure_le_subgroup_aux {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (x : G) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    (borelHaar G).real (Subgroup.centralizer ({x} : Set G) : Set G) ≤
      (borelHaar H).real ((Subgroup.centralizer ({x} : Set G)).subgroupOf H : Set H) :=
  subgroup_measure_le_subgroupOf_aux H _ hH (isClosed_centralizer_singleton x)

private lemma centralizer_subgroupOf_eq_centralizer_aux {G : Type*} [Group G] (H : Subgroup G)
    (x : H) :
    (Subgroup.centralizer ({(x : G)} : Set G)).subgroupOf H =
      Subgroup.centralizer ({x} : Set H) := by
  ext y
  simp [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq,
    Subtype.ext_iff]

private def finZeroProdContinuousMulEquiv_aux (H G : Type*) [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] : ((Fin 0 → H) × G) ≃ₜ* G where
  toFun p := p.2; invFun g := (Fin.elim0, g); right_inv _ := rfl; map_mul' _ _ := rfl
  left_inv _ := by ext i; exacts [Fin.elim0 i, rfl]
  continuous_toFun := continuous_snd
  continuous_invFun := (continuous_pi fun i ↦ Fin.elim0 i).prodMk continuous_id

private def finOneContinuousMulEquiv_aux (A : Type*) [Group A] [TopologicalSpace A] :
    (Fin 1 → A) ≃ₜ* A where
  toFun f := f 0; invFun a _ := a; right_inv _ := rfl; map_mul' _ _ := rfl
  left_inv f := by ext i; rw [Fin.eq_zero i]
  continuous_toFun := continuous_apply 0; continuous_invFun := continuous_pi fun _ ↦ continuous_id

private lemma integrable_centralizer_iterated_aux {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (m : ℕ) (φ : H →* G) (hφ : Continuous φ) :
    let _ : MeasurableSpace (Fin (m + 1) → H) := borel (Fin (m + 1) → H)
    Integrable
      (fun h : Fin (m + 1) → H ↦ (borelHaar G).real
        (Subgroup.centralizer ({Group.leftIteratedComm m (fun i ↦ φ (h i))} : Set G) : Set G))
      (borelHaar (Fin (m + 1) → H)) := by
  let _ : MeasurableSpace (Fin (m + 1) → H) := borel (Fin (m + 1) → H)
  have : BorelSpace (Fin (m + 1) → H) := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  have hcont : Continuous (fun h : Fin (m + 1) → H ↦
      Group.leftIteratedComm m (fun i ↦ φ (h i))) :=
    (continuous_leftIteratedComm m G).comp (continuous_pi fun i ↦ hφ.comp (continuous_apply i))
  have hmeas := (measurable_centralizer_measure G).comp hcont.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (borelHaar_real_nonneg _)]; exact borelHaar_real_le_one _

section DominanceAndMonotonicity
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- For any closed subgroup `H` of a compact Hausdorff group `G`, the relative `n`-th nilpotency
degree of `H` in `G` is bounded above by the `n`-th nilpotency degree of `H`. -/
theorem relNilpotencyDegree_le_nilpotencyDegree_subgroup (n : ℕ) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relNilpotencyDegree n H hH ≤ nilpotencyDegree n H := by
  intro
  cases n with
  | zero =>
    have hbotG : IsClosed ((⊥ : Subgroup G) : Set G) := by
      rw [Subgroup.coe_bot]; exact isClosed_singleton
    have hrel : relNilpotencyDegree 0 H hH = (borelHaar G).real ((⊥ : Subgroup G) : Set G) := by
      rw [relNilpotencyDegree_def,
        ← borelHaar_real_preimage_continuousMulEquiv (finZeroProdContinuousMulEquiv_aux H G)]
      congr 1; ext ⟨f, g⟩
      simp [finZeroProdContinuousMulEquiv_aux, Group.iteratedElemCommutator_zero]
    have habs : nilpotencyDegree 0 H =
        (borelHaar H).real (((⊥ : Subgroup G).subgroupOf H : Subgroup H) : Set H) := by
      rw [nilpotencyDegree_def,
        ← borelHaar_real_preimage_continuousMulEquiv (finOneContinuousMulEquiv_aux H)]
      congr 1; ext f; simp [finOneContinuousMulEquiv_aux, Group.leftIteratedComm_zero]
    rw [hrel, habs]; exact subgroup_measure_le_subgroupOf_aux H ⊥ hH hbotG
  | succ m =>
    rw [relNilpotencyDegree_succ_eq_integral_centralizer m H hH,
      nilpotencyDegree_succ_eq_integral_centralizer m H]
    let _ : MeasurableSpace (Fin (m + 1) → H) := borel (Fin (m + 1) → H)
    refine integral_mono
      (integrable_centralizer_iterated_aux m H.subtype continuous_subtype_val)
      (integrable_centralizer_iterated_aux m (MonoidHom.id H) continuous_id) fun h ↦ ?_
    dsimp only
    have hcomm : Group.leftIteratedComm m (fun i ↦ (h i : G)) =
        ((Group.leftIteratedComm m h : H) : G) :=
      (MonoidHom.map_leftIteratedComm H.subtype m h).symm
    rw [hcomm, ← centralizer_subgroupOf_eq_centralizer_aux H (Group.leftIteratedComm m h)]
    exact centralizer_measure_le_subgroup_aux H hH _

/-- The `n`-th nilpotency degree of a closed subgroup `H ≤ G` is at most the `(n + 1)`-st
relative nilpotency degree `relNilpotencyDegree (n + 1) H hH`. -/
theorem nilpotencyDegree_subgroup_le_relNilpotencyDegree_succ (n : ℕ) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    nilpotencyDegree n H ≤ relNilpotencyDegree (n + 1) H hH := by
  intro
  let _ : MeasurableSpace ((Fin (n + 1) → H) × G) := borel ((Fin (n + 1) → H) × G)
  have hsub : commutingTuples n H ×ˢ (Set.univ : Set G) ⊆ relCommutingTuples (n + 1) H := by
    rintro ⟨h, g⟩ ⟨hh, -⟩; rw [mem_commutingTuples_iff] at hh; rw [mem_relCommutingTuples_iff]
    dsimp only
    have hcomm : Group.leftIteratedComm n (fun i ↦ (h i : G)) =
        ((Group.leftIteratedComm n h : H) : G) :=
      (MonoidHom.map_leftIteratedComm H.subtype n h).symm
    rw [Group.iteratedElemCommutator_succ, hcomm, hh, OneMemClass.coe_one,
      commutatorElement_one_left]
  have hprod : (borelHaar ((Fin (n + 1) → H) × G)).real
      (commutingTuples n H ×ˢ (Set.univ : Set G)) = nilpotencyDegree n H := by
    rw [borelHaar_real_prod_prod (measurableSet_commutingTuples n H) MeasurableSet.univ,
      borelHaar_real_univ, mul_one, nilpotencyDegree_def]
  rw [← hprod, relNilpotencyDegree_def]; exact measureReal_mono hsub

/-- Stepwise monotonicity `d^{(n)}(H, G) ≤ d^{(n + 1)}(H, G)` for a closed subgroup `H ≤ G`. -/
theorem relNilpotencyDegree_le_succ (n : ℕ) (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    relNilpotencyDegree n H hH ≤ relNilpotencyDegree (n + 1) H hH :=
  (relNilpotencyDegree_le_nilpotencyDegree_subgroup n H hH).trans
    (nilpotencyDegree_subgroup_le_relNilpotencyDegree_succ n H hH)

/-- The sequence `n ↦ relNilpotencyDegree n H hH` is monotone on `ℕ`. -/
theorem relNilpotencyDegree_mono (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Monotone (fun n : ℕ ↦ relNilpotencyDegree n H hH) :=
  monotone_nat_of_le_succ fun n ↦ relNilpotencyDegree_le_succ n H hH

variable (G) in
/-- Stepwise monotonicity `d^{(n)}(G) ≤ d^{(n + 1)}(G)` for a compact Hausdorff group `G`. -/
theorem nilpotencyDegree_le_succ (n : ℕ) :
    nilpotencyDegree n G ≤ nilpotencyDegree (n + 1) G := by
  simpa only [relNilpotencyDegree_top] using
    relNilpotencyDegree_le_succ n (⊤ : Subgroup G) isClosed_univ

variable (G) in
/-- The sequence `n ↦ nilpotencyDegree n G` is monotone on `ℕ`. -/
theorem nilpotencyDegree_mono : Monotone (fun n : ℕ ↦ nilpotencyDegree n G) :=
  monotone_nat_of_le_succ (nilpotencyDegree_le_succ G)

end DominanceAndMonotonicity

/-! ### 2. Central quotient bounds and the upper central series inequality -/

private def topQuotientSubgroupOfContinuousMulEquiv_aux {G : Type*} [Group G]
    [TopologicalSpace G] (N : Subgroup G) [N.Normal] :
    (⊤ : Subgroup G) ⧸ N.subgroupOf ⊤ ≃ₜ* G ⧸ N where
  toFun := QuotientGroup.map (N.subgroupOf ⊤) N (Subgroup.topEquiv (G := G)).toMonoidHom
    fun _ hx ↦ hx
  invFun := QuotientGroup.map N (N.subgroupOf ⊤) (Subgroup.topEquiv (G := G)).symm.toMonoidHom
    fun _ hx ↦ hx
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    change QuotientGroup.mk ⟨(x : G), trivial⟩ = QuotientGroup.mk x; rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  map_mul' := map_mul _
  continuous_toFun := (QuotientGroup.isQuotientMap_mk (N.subgroupOf ⊤)).continuous_iff.mpr <|
    (QuotientGroup.continuous_mk (N := N)).comp continuous_subtype_val
  continuous_invFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr <|
    (QuotientGroup.continuous_mk (N := N.subgroupOf ⊤)).comp
      (continuous_id.subtype_mk fun _ ↦ trivial)

private def quotientBotContinuousMulEquiv_aux (G : Type*) [Group G] [TopologicalSpace G] :
    G ⧸ (⊥ : Subgroup G) ≃ₜ* G where
  toFun := QuotientGroup.lift (⊥ : Subgroup G) (MonoidHom.id G) fun _ hx ↦ Subgroup.mem_bot.mp hx
  invFun := QuotientGroup.mk' (⊥ : Subgroup G)
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv _ := rfl; map_mul' := map_mul _
  continuous_toFun := (QuotientGroup.isQuotientMap_mk (⊥ : Subgroup G)).continuous_iff.mpr
    continuous_id
  continuous_invFun := QuotientGroup.continuous_mk

private lemma comap_upperCentralSeries_quotient_center_aux (G : Type*) [Group G] (n : ℕ) :
    (Subgroup.upperCentralSeries (G ⧸ Subgroup.center G) n).comap
      (QuotientGroup.mk' (Subgroup.center G)) = Subgroup.upperCentralSeries G (n + 1) := by
  induction n with
  | zero =>
    rw [Subgroup.upperCentralSeries_zero, Subgroup.upperCentralSeries_one]
    exact QuotientGroup.ker_mk' (Subgroup.center G)
  | succ n ih =>
    ext x
    rw [Subgroup.mem_comap, Subgroup.mem_upperCentralSeries_succ_iff,
      (QuotientGroup.mk'_surjective (Subgroup.center G)).forall,
      Subgroup.mem_upperCentralSeries_succ_iff]
    exact forall_congr' fun y ↦ by
      rw [← map_commutatorElement (QuotientGroup.mk' (Subgroup.center G)) x y,
        ← Subgroup.mem_comap, ih]

section CentralQuotientBounds
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- Upper bound `d^{(n + 1)}(H, G) ≤ (1 / 2) * (1 + d^{(n)}(H / (H ∩ Z(G))))` for any closed
subgroup `H` of a compact Hausdorff group `G`. -/
theorem relNilpotencyDegree_succ_le_half_add_quotient (n : ℕ) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relNilpotencyDegree (n + 1) H hH ≤
      (1 / 2) * (1 + nilpotencyDegree n (H ⧸ (Subgroup.center G).subgroupOf H)) := by
  intro
  let K : Subgroup H := (Subgroup.center G).subgroupOf H
  have hK : IsClosed (K : Set H) := isClosed_subgroupOf (isClosed_center G)
  have : T2Space (H ⧸ K) := t2Space_quotient hK
  let A : Set (Fin (n + 1) → H) := {h | Group.leftIteratedComm n h ∈ K}
  let _ : MeasurableSpace (Fin (n + 1) → H) := borel (Fin (n + 1) → H)
  have : BorelSpace (Fin (n + 1) → H) := ⟨rfl⟩
  have hA_meas : MeasurableSet A := (hK.preimage (continuous_leftIteratedComm n H)).measurableSet
  have hpt : ∀ h : Fin (n + 1) → H,
      (borelHaar G).real
        (Subgroup.centralizer ({Group.leftIteratedComm n (fun i ↦ (h i : G))} : Set G) : Set G) ≤
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) h := fun h ↦ by
    have hcomm : Group.leftIteratedComm n (fun i ↦ (h i : G)) =
        ((Group.leftIteratedComm n h : H) : G) :=
      (MonoidHom.map_leftIteratedComm H.subtype n h).symm
    by_cases hh : h ∈ A
    · have hcent : Subgroup.centralizer
          ({Group.leftIteratedComm n (fun i ↦ (h i : G))} : Set G) = ⊤ := eq_top_iff.mpr fun g _ ↦
        by
          rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, hcomm]
          exact Subgroup.mem_center_iff.mp hh g
      rw [hcent, Subgroup.coe_top, borelHaar_real_univ, indicator_of_mem hh]; norm_num
    · have hne : Subgroup.centralizer
          ({Group.leftIteratedComm n (fun i ↦ (h i : G))} : Set G) ≠ ⊤ := fun htop ↦ hh <| by
        change ((Group.leftIteratedComm n h : H) : G) ∈ Subgroup.center G
        rw [Subgroup.mem_center_iff]; intro g
        have hg : g ∈ Subgroup.centralizer
            ({Group.leftIteratedComm n (fun i ↦ (h i : G))} : Set G) := htop ▸ Subgroup.mem_top g
        rwa [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, hcomm] at hg
      rw [indicator_of_notMem hh, mul_zero, add_zero]
      exact closedSubgroup_measure_le_half_of_ne_top _ (isClosed_centralizer_singleton _) hne
  have hint_rhs : Integrable
      (fun h : Fin (n + 1) → H ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) h)
      (borelHaar (Fin (n + 1) → H)) :=
    (integrable_const (1 / 2 : ℝ)).add
      (((integrable_const (1 : ℝ)).indicator hA_meas).const_mul (1 / 2 : ℝ))
  have hle_int : relNilpotencyDegree (n + 1) H hH ≤
      (1 / 2 : ℝ) * (1 + (borelHaar (Fin (n + 1) → H)).real A) := by
    rw [relNilpotencyDegree_succ_eq_integral_centralizer n H hH]
    refine (integral_mono
      (integrable_centralizer_iterated_aux n H.subtype continuous_subtype_val) hint_rhs hpt).trans
      ?_
    rw [integral_add (integrable_const (1 / 2 : ℝ))
      (((integrable_const (1 : ℝ)).indicator hA_meas).const_mul (1 / 2 : ℝ)),
      integral_const, borelHaar_real_univ, one_smul, integral_const_mul,
      integral_indicator_const (1 : ℝ) hA_meas, smul_eq_mul, mul_one]
    linarith
  let Φ : (Fin (n + 1) → H) →* (Fin (n + 1) → H ⧸ K) :=
    { toFun := fun h i ↦ QuotientGroup.mk' K (h i), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun i ↦ (QuotientGroup.continuous_mk (N := K)).comp (continuous_apply i)
  have hΦ_surj : Function.Surjective Φ := fun q ↦
    ⟨fun i ↦ Quotient.out (q i), funext fun i ↦ Quotient.out_eq (q i)⟩
  have hA_pre : A = Φ ⁻¹' commutingTuples n (H ⧸ K) := by
    ext h; rw [Set.mem_preimage, mem_commutingTuples_iff]
    change Group.leftIteratedComm n h ∈ K ↔
      Group.leftIteratedComm n (fun i ↦ QuotientGroup.mk' K (h i)) = 1
    rw [← MonoidHom.map_leftIteratedComm (QuotientGroup.mk' K) n h, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  rwa [hA_pre, borelHaar_real_preimage_of_surjective Φ hΦ_cont hΦ_surj
    (measurableSet_commutingTuples n (H ⧸ K)), ← nilpotencyDegree_def] at hle_int

variable (G) in
/-- Central quotient upper bound `d^{(n + 1)}(G) ≤ (1 / 2) * (1 + d^{(n)}(G / Z(G)))` for a
compact Hausdorff group `G`. -/
theorem nilpotencyDegree_succ_le_half_add_quotient_center (n : ℕ) :
    nilpotencyDegree (n + 1) G ≤
      (1 / 2) * (1 + nilpotencyDegree n (G ⧸ Subgroup.center G)) := by
  have htop := relNilpotencyDegree_succ_le_half_add_quotient n (⊤ : Subgroup G) isClosed_univ
  dsimp only at htop
  let _ : CompactSpace (⊤ : Subgroup G) := isCompact_iff_compactSpace.mp isClosed_univ.isCompact
  rwa [relNilpotencyDegree_top,
    nilpotencyDegree_congr n (topQuotientSubgroupOfContinuousMulEquiv_aux (Subgroup.center G))]
    at htop

variable (G) in
/-- Upper central series bound
`d^{(n + 1)}(G) ≤ (1 / 2 ^ n) * (2 ^ n - 1 + d(G / Z_n(G)))` for a compact Hausdorff group `G`. -/
theorem nilpotencyDegree_succ_le_quotient_upperCentralSeries (n : ℕ) :
    nilpotencyDegree (n + 1) G ≤
      (1 / (2 : ℝ) ^ n) *
        ((2 : ℝ) ^ n - 1 + commutativityDegree (G ⧸ Subgroup.upperCentralSeries G n)) := by
  induction n generalizing G with
  | zero =>
    rw [nilpotencyDegree_one, commutativityDegree_congr
      ((Subgroup.quotientContinuousMulEquivOfEq (Subgroup.upperCentralSeries_zero G)).trans
        (quotientBotContinuousMulEquiv_aux G))]
    norm_num
  | succ n ih =>
    have : T2Space (G ⧸ Subgroup.center G) := t2Space_quotient (isClosed_center G)
    have hstep := nilpotencyDegree_succ_le_half_add_quotient_center G (n + 1)
    have hih := ih (G ⧸ Subgroup.center G)
    let e : (G ⧸ Subgroup.center G) ⧸ Subgroup.upperCentralSeries (G ⧸ Subgroup.center G) n ≃ₜ*
        G ⧸ Subgroup.upperCentralSeries G (n + 1) :=
      (Subgroup.quotientComapMk'ContinuousMulEquiv (Subgroup.center G)
        (Subgroup.upperCentralSeries (G ⧸ Subgroup.center G) n)).trans
        (Subgroup.quotientContinuousMulEquivOfEq
          (comap_upperCentralSeries_quotient_center_aux G n))
    rw [commutativityDegree_congr e] at hih
    have hcomb : nilpotencyDegree (n + 2) G ≤ (1 / 2 : ℝ) * (1 + (1 / (2 : ℝ) ^ n) *
        ((2 : ℝ) ^ n - 1 + commutativityDegree (G ⧸ Subgroup.upperCentralSeries G (n + 1)))) := by
      linarith
    refine hcomb.trans_eq ?_
    have : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp; ring

end CentralQuotientBounds

/-! ### 3. Normal subgroup quotients and commutator-disjoint invariance -/

private lemma comap_map_quotientMk_eq_sup_aux {G : Type*} [Group G] (C N : Subgroup G)
    [N.Normal] : (C.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = C ⊔ N := by
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']

private def relQuotientTupleHom_aux {G : Type*} [Group G] (n : ℕ) (H N : Subgroup G)
    [N.Normal] : ((Fin n → H) × G) →* ((Fin n → H.map (QuotientGroup.mk' N)) × (G ⧸ N)) where
  toFun p := (fun i ↦ ⟨QuotientGroup.mk' N (p.1 i : G), ⟨(p.1 i : G), (p.1 i).2, rfl⟩⟩,
    QuotientGroup.mk' N p.2)
  map_one' := Prod.ext (funext fun _ ↦ Subtype.ext (map_one _)) (map_one _)
  map_mul' _ _ := Prod.ext (funext fun _ ↦ Subtype.ext (map_mul _ _ _)) (map_mul _ _ _)

private lemma continuous_relQuotientTupleHom_aux {G : Type*} [Group G] [TopologicalSpace G]
    (n : ℕ) (H N : Subgroup G) [N.Normal] : Continuous (relQuotientTupleHom_aux n H N) := by
  refine (continuous_pi fun i ↦ ?_).prodMk
    ((QuotientGroup.continuous_mk (N := N)).comp continuous_snd)
  exact (((QuotientGroup.continuous_mk (N := N)).comp continuous_subtype_val).comp
    ((continuous_apply i).comp continuous_fst)).subtype_mk _

private lemma surjective_relQuotientTupleHom_aux {G : Type*} [Group G] (n : ℕ)
    (H N : Subgroup G) [N.Normal] : Function.Surjective (relQuotientTupleHom_aux n H N) := by
  rintro ⟨qTuple, qG⟩
  have hlift : ∀ i : Fin n, ∃ h : H,
      (⟨QuotientGroup.mk' N (h : G), ⟨(h : G), h.2, rfl⟩⟩ : H.map (QuotientGroup.mk' N)) =
        qTuple i := fun i ↦ by
    rcases (qTuple i).2 with ⟨g, hgH, hgEq⟩; exact ⟨⟨g, hgH⟩, Subtype.ext hgEq⟩
  choose hTuple hhTuple using hlift
  exact ⟨(hTuple, Quotient.out qG), Prod.ext (funext hhTuple) (Quotient.out_eq qG)⟩

private lemma preimage_relCommutingTuples_quotient_aux {G : Type*} [Group G] (n : ℕ)
    (H N : Subgroup G) [N.Normal] :
    relQuotientTupleHom_aux n H N ⁻¹' relCommutingTuples n (H.map (QuotientGroup.mk' N)) =
      {p : (Fin n → H) × G |
        Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 ∈ N} := by
  ext ⟨h, g⟩; rw [Set.mem_preimage, mem_relCommutingTuples_iff]
  change Group.iteratedElemCommutator n (fun i ↦ QuotientGroup.mk' N (h i : G))
      (QuotientGroup.mk' N g) = 1 ↔ Group.iteratedElemCommutator n (fun i ↦ (h i : G)) g ∈ N
  rw [← MonoidHom.map_iteratedElemCommutator (QuotientGroup.mk' N) n (fun i ↦ (h i : G)) g,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

section NormalQuotientBounds
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Weil disintegration factorization `μ_G(C) = μ_G(C ⊔ N) * μ_N(C ∩ N)` for a closed subgroup
`C` and closed normal subgroup `N` of a compact group `G`. -/
theorem closedSubgroup_measure_eq_sup_normal_mul_subgroupOf (C N : Subgroup G) [N.Normal]
    (hC : IsClosed (C : Set G)) (hN : IsClosed (N : Set G)) :
    let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
    (borelHaar G).real (C : Set G) =
      (borelHaar G).real ((C ⊔ N : Subgroup G) : Set G) *
        (borelHaar N).real (C.subgroupOf N : Set N) := by
  intro
  have hC_meas : @MeasurableSet G (borel G) (C : Set G) := by
    let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩; exact hC.measurableSet
  have hslice : ∀ g : G,
      (borelHaar N).real {x : N | g * (x : G) ∈ (C : Set G)} =
        (C.map (QuotientGroup.mk' N) : Set (G ⧸ N)).indicator
          (fun _ ↦ (borelHaar N).real (C.subgroupOf N : Set N)) (QuotientGroup.mk' N g) :=
    fun g ↦ by
      by_cases hg : QuotientGroup.mk' N g ∈ (C.map (QuotientGroup.mk' N) : Set (G ⧸ N))
      · rw [indicator_of_mem hg]; rcases Subgroup.mem_map.mp hg with ⟨c, hc, hcg⟩
        let x₀ : N := ⟨g⁻¹ * c, QuotientGroup.eq.mp hcg.symm⟩
        have hcoset : {x : N | g * (x : G) ∈ (C : Set G)} =
            (x₀⁻¹ * ·) ⁻¹' (C.subgroupOf N : Set N) := by
          ext x; change g * (x : G) ∈ C ↔ (g⁻¹ * c)⁻¹ * (x : G) ∈ C
          rw [mul_inv_rev, inv_inv, mul_assoc]
          exact ⟨fun hx ↦ C.mul_mem (C.inv_mem hc) hx,
            fun hx ↦ by simpa [mul_assoc] using C.mul_mem hc hx⟩
        rw [hcoset, borelHaar_real_preimage_mul]
      · rw [indicator_of_notMem hg]
        have hempty : {x : N | g * (x : G) ∈ (C : Set G)} = ∅ := by
          ext x; simp only [mem_ofPred_eq, SetLike.mem_coe, mem_empty_iff_false, iff_false]
          refine fun hx ↦ hg (Subgroup.mem_map.mpr ⟨g * (x : G), hx, ?_⟩)
          have hx1 : QuotientGroup.mk' N (x : G) = 1 :=
            (QuotientGroup.eq_one_iff (x : G)).mpr x.2
          rw [map_mul, hx1, mul_one]
        rw [hempty]; let _ : MeasurableSpace N := borel N; simp
  rw [borelHaar_real_quotient_apply N hC_meas]
  have hquot_fn : (fun q : G ⧸ N ↦ Quotient.liftOn' q
      (fun g ↦ (borelHaar N).real {x : N | g * (x : G) ∈ (C : Set G)})
      (borelHaar_real_coset_congr N (C : Set G))) =
      (C.map (QuotientGroup.mk' N) : Set (G ⧸ N)).indicator
        (fun _ ↦ (borelHaar N).real (C.subgroupOf N : Set N)) :=
    funext fun q ↦ Quotient.inductionOn' q hslice
  let _ : MeasurableSpace (G ⧸ N) := borel (G ⧸ N); have : BorelSpace (G ⧸ N) := ⟨rfl⟩
  have hmap_closed := isClosed_map_quotientMk hC hN
  rw [hquot_fn, integral_indicator_const _ hmap_closed.measurableSet, smul_eq_mul,
    ← borelHaar_real_preimage_of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.continuous_mk (N := N)) (QuotientGroup.mk'_surjective N)
      hmap_closed.measurableSet, ← Subgroup.coe_comap, comap_map_quotientMk_eq_sup_aux]

/-- Equality of Haar measures `μ_G(C_G(x) ⊔ N) = μ_{G/N}(C_G(x) N / N)` along `G → G ⧸ N`. -/
theorem centralizer_sup_normal_measure_eq_quotient [T2Space G] (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) (x : G) :
    (borelHaar G).real ((Subgroup.centralizer ({x} : Set G) ⊔ N : Subgroup G) : Set G) =
      (borelHaar (G ⧸ N)).real
        (((Subgroup.centralizer ({x} : Set G)).map (QuotientGroup.mk' N)) : Set (G ⧸ N)) := by
  let _ : MeasurableSpace (G ⧸ N) := borel (G ⧸ N); have : BorelSpace (G ⧸ N) := ⟨rfl⟩
  have hmap_meas := (isClosed_map_quotientMk (isClosed_centralizer_singleton x) hN).measurableSet
  rw [← borelHaar_real_preimage_of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.continuous_mk (N := N)) (QuotientGroup.mk'_surjective N) hmap_meas,
    ← Subgroup.coe_comap, comap_map_quotientMk_eq_sup_aux]

/-- Pointwise centralizer-quotient Haar measure bound `μ_G(C_G(x)) ≤ μ_{G/N}(C_{G/N}(xN))` for any
closed normal subgroup `N` of a compact Hausdorff group `G`. -/
theorem centralizer_measure_le_quotient [T2Space G] (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) (x : G) :
    (borelHaar G).real (Subgroup.centralizer ({x} : Set G) : Set G) ≤
      (borelHaar (G ⧸ N)).real
        (Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N)) : Set (G ⧸ N)) := by
  let _ : MeasurableSpace G := borel G; let _ : MeasurableSpace (G ⧸ N) := borel (G ⧸ N)
  have hle₁ : (borelHaar G).real (Subgroup.centralizer ({x} : Set G) : Set G) ≤
      (borelHaar G).real ((Subgroup.centralizer ({x} : Set G) ⊔ N : Subgroup G) : Set G) :=
    measureReal_mono (le_sup_left :
      Subgroup.centralizer ({x} : Set G) ≤ Subgroup.centralizer ({x} : Set G) ⊔ N)
  have hsub : (Subgroup.centralizer ({x} : Set G)).map (QuotientGroup.mk' N) ≤
      Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N)) := by
    rintro _ ⟨g, hg, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hg
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hg.map (QuotientGroup.mk' N))
  exact hle₁.trans ((centralizer_sup_normal_measure_eq_quotient N hN x).trans_le
    (measureReal_mono hsub))

/-- Quotient monotonicity `d^{(n)}(H, G) ≤ d^{(n)}(HN / N, G / N)` modulo any closed normal
subgroup `N` of a compact group `G`. -/
theorem relNilpotencyDegree_le_quotient (n : ℕ) (H N : Subgroup G) [N.Normal]
    (hH : IsClosed (H : Set G)) (hN : IsClosed (N : Set G)) :
    relNilpotencyDegree n H hH ≤
      relNilpotencyDegree n (H.map (QuotientGroup.mk' N)) (isClosed_map_quotientMk hH hN) := by
  let _ : CompactSpace H := compactSpace_subgroup_aux hH
  have : T2Space (G ⧸ N) := t2Space_quotient hN
  let _ : CompactSpace (H.map (QuotientGroup.mk' N)) :=
    compactSpace_subgroup_aux (isClosed_map_quotientMk hH hN)
  let _ : MeasurableSpace ((Fin n → H) × G) := borel ((Fin n → H) × G)
  rw [relNilpotencyDegree_def, relNilpotencyDegree_def,
    ← borelHaar_real_preimage_of_surjective (relQuotientTupleHom_aux n H N)
      (continuous_relQuotientTupleHom_aux n H N) (surjective_relQuotientTupleHom_aux n H N)
      (measurableSet_relCommutingTuples n (H.map (QuotientGroup.mk' N))),
    preimage_relCommutingTuples_quotient_aux]
  refine measureReal_mono fun p hp ↦ ?_
  rw [mem_relCommutingTuples_iff] at hp
  change Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 ∈ N
  rw [hp]; exact N.one_mem

/-- Equality `d^{(n)}(H, G) = d^{(n)}(HN / N, G / N)` when `N ∩ [_n H, G]` is trivial. -/
theorem relNilpotencyDegree_eq_quotient_of_inf_iteratedCommutator_eq_bot (n : ℕ)
    (H N : Subgroup G) [N.Normal] (hH : IsClosed (H : Set G)) (hN : IsClosed (N : Set G))
    (hdisj : N ⊓ Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : Subgroup G) = ⊥) :
    relNilpotencyDegree n H hH =
      relNilpotencyDegree n (H.map (QuotientGroup.mk' N)) (isClosed_map_quotientMk hH hN) := by
  let _ : CompactSpace H := compactSpace_subgroup_aux hH
  have : T2Space (G ⧸ N) := t2Space_quotient hN
  let _ : CompactSpace (H.map (QuotientGroup.mk' N)) :=
    compactSpace_subgroup_aux (isClosed_map_quotientMk hH hN)
  rw [relNilpotencyDegree_def, relNilpotencyDegree_def,
    ← borelHaar_real_preimage_of_surjective (relQuotientTupleHom_aux n H N)
      (continuous_relQuotientTupleHom_aux n H N) (surjective_relQuotientTupleHom_aux n H N)
      (measurableSet_relCommutingTuples n (H.map (QuotientGroup.mk' N))),
    preimage_relCommutingTuples_quotient_aux]
  congr 1; ext ⟨h, g⟩; rw [mem_relCommutingTuples_iff]; change _ = 1 ↔ _ ∈ N
  refine ⟨fun h1 ↦ h1 ▸ N.one_mem, fun hmemN ↦ ?_⟩
  have hmemComm := Group.iteratedElemCommutator_mem_iteratedCommutator
    (L := fun _ : Fin n ↦ H) (fun i ↦ (h i).2) (Subgroup.mem_top g)
  exact Subgroup.mem_bot.mp (hdisj ▸ ⟨hmemN, hmemComm⟩)

/-- Quotient monotonicity `d^{(n)}(G) ≤ d^{(n)}(G / N)` for any closed normal subgroup `N` of a
compact group `G`. -/
theorem nilpotencyDegree_le_quotient (n : ℕ) (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) :
    nilpotencyDegree n G ≤ nilpotencyDegree n (G ⧸ N) := by
  have htop_map : (⊤ : Subgroup G).map (QuotientGroup.mk' N) = ⊤ :=
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
  have hle := relNilpotencyDegree_le_quotient n (⊤ : Subgroup G) N isClosed_univ hN
  have hcongr : ∀ (K₁ K₂ : Subgroup (G ⧸ N)) (_ : K₁ = K₂)
      (h₁ : IsClosed (K₁ : Set (G ⧸ N))) (h₂ : IsClosed (K₂ : Set (G ⧸ N))),
      relNilpotencyDegree n K₁ h₁ = relNilpotencyDegree n K₂ h₂ := by rintro K _ rfl _ _; rfl
  rwa [relNilpotencyDegree_top, (hcongr _ ⊤ htop_map _ isClosed_univ).trans
    (relNilpotencyDegree_top n (G ⧸ N))] at hle

end NormalQuotientBounds

/-! ### 4. Product groups with a compact commutative factor and `Circle × DihedralGroup 4` -/

section ProductGroups

/-- Taking the direct product with any compact commutative group `A` leaves the `(n + 1)`-st
nilpotency degree of a compact Hausdorff group `B` unchanged. -/
theorem nilpotencyDegree_succ_prod_of_isMulCommutative_left (A B : Type*) [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [IsMulCommutative A] [Group B]
    [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B] (n : ℕ) :
    nilpotencyDegree (n + 1) (A × B) = nilpotencyDegree (n + 1) B := by
  let π₂ : (Fin (n + 2) → A × B) →* (Fin (n + 2) → B) :=
    { toFun := fun p i ↦ (p i).2, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hπ_cont : Continuous π₂ := continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)
  have hπ_surj : Function.Surjective π₂ := fun q ↦ ⟨fun i ↦ (1, q i), rfl⟩
  rw [nilpotencyDegree_def, nilpotencyDegree_def, ← borelHaar_real_preimage_of_surjective π₂
    hπ_cont hπ_surj (measurableSet_commutingTuples (n + 1) B)]
  congr 1; ext p; rw [mem_commutingTuples_iff, Set.mem_preimage, mem_commutingTuples_iff]
  have hfst : (Group.leftIteratedComm (n + 1) p).1 = 1 := by
    change MonoidHom.fst A B (Group.leftIteratedComm (n + 1) p) = 1
    rw [MonoidHom.map_leftIteratedComm (MonoidHom.fst A B) (n + 1) p,
      Group.leftIteratedComm_succ, commutatorElement_eq_one_iff_mul_comm, mul_comm']
  have hsnd : (Group.leftIteratedComm (n + 1) p).2 = Group.leftIteratedComm (n + 1) (π₂ p) :=
    MonoidHom.map_leftIteratedComm (MonoidHom.snd A B) (n + 1) p
  exact ⟨fun hp ↦ by rw [← hsnd, hp]; rfl, fun hp ↦ Prod.ext hfst (hsnd.trans hp)⟩

/-- Taking the direct product with any compact commutative group `A` leaves the commutativity
degree of a compact Hausdorff group `B` unchanged. -/
theorem commutativityDegree_prod_of_isMulCommutative_left (A B : Type*) [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [IsMulCommutative A] [Group B]
    [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B] :
    commutativityDegree (A × B) = commutativityDegree B := by
  rw [← nilpotencyDegree_one (A × B), ← nilpotencyDegree_one B]
  exact nilpotencyDegree_succ_prod_of_isMulCommutative_left A B 0

private lemma dihedralFour_leftIteratedComm_two_eq_one (x : Fin 3 → DihedralGroup 4) :
    Group.leftIteratedComm 2 x = 1 := by
  have hstep1 : ∀ a b : DihedralGroup 4,
      ⁅a, b⁆ = DihedralGroup.r 0 ∨ ⁅a, b⁆ = DihedralGroup.r 2 := fun a b ↦ by
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [commutatorElement_def, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r,
        DihedralGroup.inv_sr, DihedralGroup.r.injEq] <;>
      revert i j <;> decide
  have hr2 : ∀ c : DihedralGroup 4, ⁅(DihedralGroup.r 2 : DihedralGroup 4), c⁆ = 1 := fun c ↦ by
    rcases c with k | k <;>
      simp only [commutatorElement_def, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r,
        DihedralGroup.inv_sr, DihedralGroup.one_def, DihedralGroup.r.injEq] <;>
      revert k <;> decide
  have h2 : Group.leftIteratedComm 2 x = ⁅⁅x 0, x 1⁆, x 2⁆ := by
    rw [Group.leftIteratedComm_succ, Group.leftIteratedComm_one]; rfl
  rw [h2]; rcases hstep1 (x 0) (x 1) with h0 | h2'
  · rw [h0, DihedralGroup.r_zero, commutatorElement_one_left]
  · rw [h2', hr2]

/-- On the infinite noncommutative compact Hausdorff product group `Circle × DihedralGroup 4`
(with the discrete topology on `DihedralGroup 4`), the upper central series bound holds for
every `n : ℕ` and attains `d^{(2)}(Circle × DihedralGroup 4) = 1`. -/
theorem circle_prod_dihedralFour_upperCentralSeries_bound (n : ℕ) :
    let _ : TopologicalSpace (DihedralGroup 4) := ⊥
    let _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 4) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    Infinite (Circle × DihedralGroup 4) ∧
      ¬ IsMulCommutative (Circle × DihedralGroup 4) ∧
      nilpotencyDegree (n + 1) (Circle × DihedralGroup 4) ≤
        (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n - 1 +
          commutativityDegree ((Circle × DihedralGroup 4) ⧸
            Subgroup.upperCentralSeries (Circle × DihedralGroup 4) n)) ∧
      nilpotencyDegree 2 (Circle × DihedralGroup 4) = 1 := by
  intro _ _ _
  have harg_inv : ∀ k : ℕ,
      Complex.arg ((Circle.exp (1 / ((k : ℝ) + 1)) : Circle) : ℂ) = 1 / ((k : ℝ) + 1) := fun k ↦
    Circle.arg_exp (by linarith [Real.pi_pos, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      (by linarith [Real.two_le_pi,
        (div_le_one_of_le₀ (by linarith) (by positivity) : 1 / ((k : ℝ) + 1) ≤ 1)])
  have hinf_circle : Infinite Circle :=
    Infinite.of_injective (fun k : ℕ ↦ Circle.exp (1 / ((k : ℝ) + 1))) fun a b hab ↦ by
      have harg := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) hab
      rw [harg_inv a, harg_inv b, one_div, one_div, inv_inj] at harg
      exact_mod_cast add_right_cancel harg
  have : Infinite (Circle × DihedralGroup 4) :=
    @Prod.infinite_of_left Circle (DihedralGroup 4) hinf_circle _
  have hnc_D4 : ¬ IsMulCommutative (DihedralGroup 4) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  have hnc_prod : ¬ IsMulCommutative (Circle × DihedralGroup 4) := fun _ ↦
    hnc_D4 ⟨⟨fun a b ↦ (Prod.ext_iff.mp (mul_comm' ((1 : Circle), a) ((1 : Circle), b))).2⟩⟩
  have hd2_D4 : nilpotencyDegree 2 (DihedralGroup 4) = 1 := by
    rw [nilpotencyDegree_def, show commutingTuples 2 (DihedralGroup 4) = Set.univ by
      ext x; simp [dihedralFour_leftIteratedComm_two_eq_one x], borelHaar_real_univ]
  refine ⟨inferInstance, hnc_prod,
    nilpotencyDegree_succ_le_quotient_upperCentralSeries (Circle × DihedralGroup 4) n, ?_⟩
  rw [nilpotencyDegree_succ_prod_of_isMulCommutative_left Circle (DihedralGroup 4) 1, hd2_D4]

end ProductGroups
end Papers.arxiv_0910_4716
